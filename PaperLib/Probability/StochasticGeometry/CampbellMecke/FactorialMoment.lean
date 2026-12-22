module

public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Lebesgue.Dirac
import TauCeti.MeasureTheory.MeasurableSpace.Graph
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Multivariate Factorial Moment Integrals and $q$-Variate Campbell Formulas

For a point configuration or measure `ξ` on a measurable space `X` and an order `q : ℕ`, the
`q`-fold distinct-tuple Lebesgue functional `MeasureTheory.factorialLIntegral q ξ f` integrates a
nonnegative function `f : (Fin q → X) → ℝ≥0∞` iteratively while restricting each inner integral to
the complement of the previously selected points. On any finite simple sum of Dirac masses
`∑ i ∈ s, Measure.dirac (x i)`, `factorialLIntegral q` coincides with the exact finite sum over all
injective maps `Fin q ↪ {i // i ∈ s}` (ordered pairwise-distinct `q`-tuples from `x '' s`).

Iterating the forward Slivnyak–Mecke insertion identity for a Poisson random measure `N` whose
intensity `Λ` is sigma-finite and atomless (`[NullSingletonClass Λ]`) yields the multivariate
Campbell–Mecke factorial moment formula
`∫⁻ ω, factorialLIntegral q (N ω) f ∂P = ∫⁻ y, f y ∂(Measure.pi fun _ : Fin q ↦ Λ)`,
together with a signed Bochner counterpart `MeasureTheory.factorialIntegral` via positive and
negative parts, inhomogeneous Lebesgue density specializations on `(Fin d → ℝ)` and `ℝ`, and
univariate (`q = 1`) and bivariate (`q = 2`) corollaries on `ℝ`.

## Main declarations

- `MeasureTheory.factorialLIntegral`: `q`-fold distinct-tuple Lebesgue functional on `Measure X`,
  with `factorialLIntegral_zero`, `factorialLIntegral_succ`, `factorialLIntegral_one`,
  `factorialLIntegral_two`, `factorialLIntegral_zero_measure`, and
  `factorialLIntegral_finsetSum_dirac`.
- `MeasureTheory.factorialIntegral`: signed `ℝ`-valued `q`-fold distinct-tuple functional defined
  via positive and negative parts, with `factorialIntegral_def`, `factorialIntegral_zero`,
  `factorialIntegral_zero_measure`, `factorialIntegral_eq_toReal_of_nonneg`,
  `factorialIntegral_one`, `factorialIntegral_two_of_lt_top`, and
  `factorialIntegral_finsetSum_dirac`.
- `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_factorialLIntegral`: multivariate
  Campbell–Mecke $q$-th factorial moment identity for nonnegative measurable functions under
  sigma-finite atomless intensity `Λ` on any space with measurable diagonal (`[MeasurableEq X]`).
- `TauCeti.Probability.IsPoissonRandomMeasure.integrable_factorialIntegral`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_factorialIntegral`: `L¹(P)` integrability
  and signed Bochner $q$-th factorial moment identity under `Measure.pi (fun _ : Fin q ↦ Λ)`.
- `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_factorialLIntegral_withDensity`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integrable_factorialIntegral_withDensity`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_factorialIntegral_withDensity`:
  inhomogeneous density Campbell formulas on any sigma-finite atomless space.
- `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_factorialLIntegral_euclidean`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integrable_factorialIntegral_euclidean`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_factorialIntegral_euclidean`:
  Euclidean `(Fin d → ℝ)` inhomogeneous Poisson point process Campbell formulas.
- `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_withDensity_real`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integrable_integral_withDensity_real`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_withDensity_real`,
  `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_bivariate_compl_withDensity_real`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integrable_bivariate_compl_withDensity_real`,
  `TauCeti.Probability.IsPoissonRandomMeasure.integral_bivariate_compl_withDensity_real`:
  explicit `q = 1` and `q = 2` inhomogeneous Campbell corollaries on `ℝ`.
- `TauCeti.Probability.exists_poisson_bivariate_factorialIntegral_real`,
  `TauCeti.Probability.lintegral_factorialLIntegral_smul_dirac_ne_pi_real`: domain-authentic
  positive witness on `ℝ` and `[NullSingletonClass]` sharpness counterexample for atomic intensity.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### Factorial moment Lebesgue and Bochner functionals on measures -/

namespace MeasureTheory

section FactorialFunctional

variable {X : Type*} [MeasurableSpace X]

/-- The `q`-fold distinct-tuple Lebesgue integral of `f : (Fin q → X) → ℝ≥0∞` against a measure
`ξ : Measure X`, defined recursively by restricting each inner measure to `{x}ᶜ`. -/
def factorialLIntegral : (q : ℕ) → Measure X → ((Fin q → X) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, f => f Fin.elim0
  | q + 1, ξ, f => ∫⁻ x, factorialLIntegral q (ξ.restrict {x}ᶜ) (fun y ↦ f (Fin.cons x y)) ∂ξ

/-- At order `q = 0`, `factorialLIntegral` evaluates `f` at the empty tuple `Fin.elim0`. -/
@[simp]
theorem factorialLIntegral_zero (ξ : Measure X) (f : (Fin 0 → X) → ℝ≥0∞) :
    factorialLIntegral 0 ξ f = f Fin.elim0 :=
  rfl

/-- Recursive step for `factorialLIntegral` at order `q + 1`. -/
@[simp]
theorem factorialLIntegral_succ (q : ℕ) (ξ : Measure X) (f : (Fin (q + 1) → X) → ℝ≥0∞) :
    factorialLIntegral (q + 1) ξ f =
      ∫⁻ x, factorialLIntegral q (ξ.restrict {x}ᶜ) (fun y ↦ f (Fin.cons x y)) ∂ξ :=
  rfl

/-- At order `q = 1`, `factorialLIntegral` is the ordinary univariate Lebesgue integral. -/
theorem factorialLIntegral_one (ξ : Measure X) (f : (Fin 1 → X) → ℝ≥0∞) :
    factorialLIntegral 1 ξ f = ∫⁻ x, f (fun _ ↦ x) ∂ξ := by
  rw [factorialLIntegral_succ]
  refine lintegral_congr fun x ↦ ?_
  rw [factorialLIntegral_zero]
  congr 1
  ext i
  exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i

/-- At order `q = 2`, `factorialLIntegral` integrates over `x` and `y ∈ {x}ᶜ`. -/
theorem factorialLIntegral_two (ξ : Measure X) (f : (Fin 2 → X) → ℝ≥0∞) :
    factorialLIntegral 2 ξ f =
      ∫⁻ x, ∫⁻ y in {x}ᶜ, f ![x, y] ∂ξ ∂ξ := by
  rw [factorialLIntegral_succ]
  refine lintegral_congr fun x ↦ ?_
  rw [factorialLIntegral_one]
  refine lintegral_congr fun y ↦ ?_
  congr 1
  ext i
  fin_cases i <;> rfl

/-- For `1 ≤ q`, `factorialLIntegral q` against the zero measure vanishes. -/
@[simp]
theorem factorialLIntegral_zero_measure {q : ℕ} (hq : 1 ≤ q) (f : (Fin q → X) → ℝ≥0∞) :
    factorialLIntegral q (0 : Measure X) f = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := Nat.exists_eq_add_of_le' hq
  rw [factorialLIntegral_succ, lintegral_zero_measure]

private lemma factorialLIntegral_zero_fun (q : ℕ) (ξ : Measure X) :
    factorialLIntegral q ξ (fun _ ↦ 0) = 0 := by
  induction q generalizing ξ with
  | zero => simp
  | succ m ih => simp [ih]

private lemma factorialLIntegral_mono {q : ℕ} {ξ : Measure X} {f g : (Fin q → X) → ℝ≥0∞}
    (hfg : ∀ y, f y ≤ g y) :
    factorialLIntegral q ξ f ≤ factorialLIntegral q ξ g := by
  induction q generalizing ξ with
  | zero => exact hfg Fin.elim0
  | succ m ih =>
    rw [factorialLIntegral_succ, factorialLIntegral_succ]
    exact lintegral_mono fun x ↦ ih fun y ↦ hfg (Fin.cons x y)

private lemma restrict_compl_singleton_finsetSum_dirac {ι : Type*} [DecidableEq ι]
    [MeasurableSingletonClass X] {s : Finset ι} {x : ι → X} (hinj : Set.InjOn x s)
    {i : ι} (hi : i ∈ s) :
    (∑ j ∈ s, Measure.dirac (x j)).restrict {x i}ᶜ =
      ∑ j ∈ s.erase i, Measure.dirac (x j) := by
  ext A hA
  have hAc : MeasurableSet (A ∩ {x i}ᶜ) := hA.inter (measurableSet_singleton _).compl
  rw [Measure.restrict_apply hA, _root_.sum_apply, _root_.sum_apply,
    ← Finset.add_sum_erase s _ hi]
  have hhead : Measure.dirac (x i) (A ∩ {x i}ᶜ) = 0 := by
    rw [Measure.dirac_apply' _ hAc]; simp
  rw [hhead, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hxi : x j ≠ x i := fun h ↦ hji (hinj (Finset.mem_of_mem_erase hj) hi h)
  rw [Measure.dirac_apply' _ hAc, Measure.dirac_apply' _ hA]
  have hmem : x j ∈ A ∩ {x i}ᶜ ↔ x j ∈ A :=
    and_iff_left (mem_compl_singleton_iff.mpr hxi)
  by_cases hxj : x j ∈ A
  · rw [indicator_of_mem (hmem.mpr hxj), indicator_of_mem hxj]
  · rw [indicator_of_notMem (mt hmem.mp hxj), indicator_of_notMem hxj]

/-- On any finite simple configuration `∑ i ∈ s, Measure.dirac (x i)` with `Set.InjOn x s`,
`factorialLIntegral q` equals the sum over all injective maps `Fin q ↪ {i // i ∈ s}` (ordered
pairwise-distinct `q`-tuples from `x '' s`), without requiring measurability of `f`. -/
theorem factorialLIntegral_finsetSum_dirac {ι : Type*} [MeasurableSingletonClass X] (q : ℕ)
    {s : Finset ι} {x : ι → X} (hinj : Set.InjOn x s) (f : (Fin q → X) → ℝ≥0∞) :
    factorialLIntegral q (∑ i ∈ s, Measure.dirac (x i)) f =
      ∑ e : Fin q ↪ {i : ι // i ∈ s}, f (fun k ↦ x (e k).val) := by
  induction q generalizing s with
  | zero =>
    have huniq : Unique (Fin 0 ↪ {i : ι // i ∈ s}) :=
      ⟨⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩⟩, fun e ↦ by ext a; exact Fin.elim0 a⟩
    rw [factorialLIntegral_zero, Fintype.sum_unique]
    congr 1; ext a; exact Fin.elim0 a
  | succ q ih =>
    classical
    rw [factorialLIntegral_succ, lintegral_finsetSum_measure]
    have hstep (i : ι) (hi : i ∈ s) :
        ∫⁻ z, factorialLIntegral q
            ((∑ j ∈ s, Measure.dirac (x j)).restrict {z}ᶜ) (fun y ↦ f (Fin.cons z y))
            ∂Measure.dirac (x i) =
          ∑ e' : Fin q ↪ {j : ι // j ∈ s.erase i},
            f (Fin.cons (x i) (fun k ↦ x (e' k).val)) := by
      rw [lintegral_dirac, restrict_compl_singleton_finsetSum_dirac hinj hi,
        ih (hinj.mono (Finset.erase_subset i s))]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_coe_sort s]
    symm
    have hpart : (Finset.univ : Finset (Fin (q + 1) ↪ {i : ι // i ∈ s})) =
        Finset.biUnion Finset.univ (fun a : {i : ι // i ∈ s} ↦
          Finset.univ.filter (fun e : Fin (q + 1) ↪ {i : ι // i ∈ s} ↦ e 0 = a)) := by
      ext e; simp
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_bij
        (fun e he ↦
          ⟨fun k ↦ ⟨(e k.succ).val, Finset.mem_erase.mpr
            ⟨fun hval ↦ (Fin.succ_ne_zero k) (e.injective (Subtype.ext
              (hval.trans (congrArg Subtype.val (Finset.mem_filter.mp he).2.symm)))),
              (e k.succ).property⟩⟩,
            fun k₁ k₂ hk ↦ Fin.succ_injective _ (e.injective (Subtype.ext
              (congrArg (Subtype.val : {j : ι // j ∈ s.erase a.val} → ι) hk)))⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro e₁ he₁ e₂ he₂ heq
        apply Function.Embedding.ext
        intro k
        refine Fin.cases ?_ ?_ k
        · exact (Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm
        · intro m
          exact Subtype.ext (congrArg (fun g : Fin q ↪ _ ↦ (g m).val) heq)
      · intro e' _
        let g : Fin (q + 1) → {i : ι // i ∈ s} :=
          Fin.cons a (fun m ↦ ⟨(e' m).val, Finset.mem_of_mem_erase (e' m).property⟩)
        have hginj : Function.Injective g := by
          intro k₁ k₂ hk
          induction k₁ using Fin.cases with
          | zero =>
            induction k₂ using Fin.cases with
            | zero => rfl
            | succ m₂ =>
              exfalso
              have hv : a.val = (e' m₂).val := congrArg Subtype.val hk
              exact (Finset.mem_erase.mp (e' m₂).property).1 hv.symm
          | succ m₁ =>
            induction k₂ using Fin.cases with
            | zero =>
              exfalso
              have hv : (e' m₁).val = a.val := congrArg Subtype.val hk
              exact (Finset.mem_erase.mp (e' m₁).property).1 hv
            | succ m₂ =>
              have hv : (e' m₁).val = (e' m₂).val := by simpa [g] using congrArg Subtype.val hk
              exact congrArg Fin.succ (e'.injective (Subtype.ext hv))
        refine ⟨⟨g, hginj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
        apply Function.Embedding.ext
        intro m
        rfl
      · intro e he
        congr 1
        ext k
        refine Fin.cases ?_ ?_ k
        · simp [(Finset.mem_filter.mp he).2]
        · intro m; rfl
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e hea heb
      exact hab ((Finset.mem_filter.mp hea).2.symm.trans (Finset.mem_filter.mp heb).2)

/-- The signed `q`-fold distinct-tuple Bochner functional of `f : (Fin q → X) → ℝ` against a
measure `ξ : Measure X`, defined via positive and negative parts as
`(factorialLIntegral q ξ (fun y ↦ ENNReal.ofReal (f y))).toReal -
  (factorialLIntegral q ξ (fun y ↦ ENNReal.ofReal (-f y))).toReal`. -/
def factorialIntegral (q : ℕ) (ξ : Measure X) (f : (Fin q → X) → ℝ) : ℝ :=
  (factorialLIntegral q ξ (fun y ↦ ENNReal.ofReal (f y))).toReal -
    (factorialLIntegral q ξ (fun y ↦ ENNReal.ofReal (-f y))).toReal

/-- Defining equation for `MeasureTheory.factorialIntegral`. -/
lemma factorialIntegral_def (q : ℕ) (ξ : Measure X) (f : (Fin q → X) → ℝ) :
    factorialIntegral q ξ f =
      (factorialLIntegral q ξ (fun y ↦ ENNReal.ofReal (f y))).toReal -
        (factorialLIntegral q ξ (fun y ↦ ENNReal.ofReal (-f y))).toReal :=
  rfl

omit [MeasurableSpace X] in
private lemma toReal_ofReal_sub_neg (r : ℝ) :
    (ENNReal.ofReal r).toReal - (ENNReal.ofReal (-r)).toReal = r := by
  by_cases h : 0 ≤ r
  · rw [ENNReal.toReal_ofReal h, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h),
      ENNReal.toReal_zero, sub_zero]
  · push Not at h
    rw [ENNReal.ofReal_eq_zero.mpr h.le, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (neg_nonneg.mpr h.le), zero_sub, neg_neg]

omit [MeasurableSpace X] in
private lemma ofReal_le_enorm_self (r : ℝ) : ENNReal.ofReal r ≤ ‖r‖ₑ := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self r).trans_eq (Real.norm_eq_abs r).symm)

/-- At order `q = 0`, `factorialIntegral` evaluates `f` at `Fin.elim0`. -/
@[simp]
theorem factorialIntegral_zero (ξ : Measure X) (f : (Fin 0 → X) → ℝ) :
    factorialIntegral 0 ξ f = f Fin.elim0 := by
  rw [factorialIntegral_def, factorialLIntegral_zero, factorialLIntegral_zero,
    toReal_ofReal_sub_neg]

/-- For `1 ≤ q`, `factorialIntegral q` against the zero measure vanishes. -/
@[simp]
theorem factorialIntegral_zero_measure {q : ℕ} (hq : 1 ≤ q) (f : (Fin q → X) → ℝ) :
    factorialIntegral q (0 : Measure X) f = 0 := by
  simp [factorialIntegral_def, hq]

/-- For a nonnegative function `f`, `factorialIntegral q ξ f` reduces to `.toReal` of
`factorialLIntegral q ξ (fun y ↦ ENNReal.ofReal (f y))`. -/
theorem factorialIntegral_eq_toReal_of_nonneg (q : ℕ) (ξ : Measure X)
    {f : (Fin q → X) → ℝ} (hf : ∀ y, 0 ≤ f y) :
    factorialIntegral q ξ f =
      (factorialLIntegral q ξ (fun y ↦ ENNReal.ofReal (f y))).toReal := by
  have hneg : (fun y ↦ ENNReal.ofReal (-f y)) = fun _ ↦ 0 :=
    funext fun y ↦ ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (hf y))
  rw [factorialIntegral_def, hneg, factorialLIntegral_zero_fun, ENNReal.toReal_zero, sub_zero]

/-- At order `q = 1`, `factorialIntegral` coincides with the univariate Bochner integral whenever
`x ↦ f (fun _ ↦ x)` is `ξ`-integrable. -/
theorem factorialIntegral_one (ξ : Measure X) {f : (Fin 1 → X) → ℝ}
    (hint : Integrable (fun x ↦ f (fun _ ↦ x)) ξ) :
    factorialIntegral 1 ξ f = ∫ x, f (fun _ ↦ x) ∂ξ := by
  rw [factorialIntegral_def, factorialLIntegral_one, factorialLIntegral_one,
    ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]

private lemma measurable_setLIntegral_compl_singleton [MeasurableEq X] (ξ : Measure X) [SFinite ξ]
    {g : (Fin 2 → X) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun x : X ↦ ∫⁻ y in {x}ᶜ, g ![x, y] ∂ξ := by
  let S : Set (X × X) := {p | p.1 ≠ p.2}
  have hS : MeasurableSet S := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hpair : Measurable fun p : X × X ↦ g ![p.1, p.2] :=
    hg.comp (measurable_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨measurable_fst, measurable_snd⟩))
  have heq : (fun x : X ↦ ∫⁻ y in {x}ᶜ, g ![x, y] ∂ξ) =
      fun x : X ↦ ∫⁻ y, S.indicator (fun p ↦ g ![p.1, p.2]) (x, y) ∂ξ := by
    ext x
    rw [← lintegral_indicator (measurableSet_singleton x).compl]
    refine lintegral_congr fun y ↦ ?_
    by_cases hxy : y = x
    · subst hxy; simp [S]
    · rw [indicator_of_mem (hxy : y ∈ ({x}ᶜ : Set X)), indicator_of_mem (Ne.symm hxy : (x, y) ∈ S)]
  rw [heq]
  exact (hpair.indicator hS).lintegral_prod_right'

/-- At order `q = 2` on a space with measurable diagonal (`[MeasurableEq X]`) and an s-finite
measure `ξ`, if `f` is measurable and `factorialLIntegral 2 ξ (fun z ↦ ‖f z‖ₑ) < ∞`, then
`factorialIntegral 2 ξ f` equals the iterated Bochner integral
`∫ x, (∫ y in {x}ᶜ, f ![x, y] ∂ξ) ∂ξ`. -/
theorem factorialIntegral_two_of_lt_top [MeasurableEq X] (ξ : Measure X) [SFinite ξ]
    {f : (Fin 2 → X) → ℝ} (hf : Measurable f)
    (hfin : factorialLIntegral 2 ξ (fun z ↦ ‖f z‖ₑ) < ∞) :
    factorialIntegral 2 ξ f = ∫ x, (∫ y in {x}ᶜ, f ![x, y] ∂ξ) ∂ξ := by
  have hpos_lt : factorialLIntegral 2 ξ (fun z ↦ ENNReal.ofReal (f z)) < ∞ :=
    (factorialLIntegral_mono fun z ↦ ofReal_le_enorm_self (f z)).trans_lt hfin
  have hneg_lt : factorialLIntegral 2 ξ (fun z ↦ ENNReal.ofReal (-f z)) < ∞ :=
    (factorialLIntegral_mono fun z ↦
      (ofReal_le_enorm_self (-f z)).trans_eq (eNorm_neg (f z))).trans_lt hfin
  have hm_slice (x : X) : Measurable fun y : X ↦ f ![x, y] :=
    hf.comp (measurable_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨measurable_const, measurable_id⟩))
  let Gpos : X → ℝ≥0∞ := fun x ↦ ∫⁻ y in {x}ᶜ, ENNReal.ofReal (f ![x, y]) ∂ξ
  let Gneg : X → ℝ≥0∞ := fun x ↦ ∫⁻ y in {x}ᶜ, ENNReal.ofReal (-f ![x, y]) ∂ξ
  have hG_m : Measurable fun x ↦ ∫⁻ y in {x}ᶜ, ‖f ![x, y]‖ₑ ∂ξ :=
    measurable_setLIntegral_compl_singleton ξ hf.eNorm
  have hGp_m : Measurable Gpos := measurable_setLIntegral_compl_singleton ξ hf.ennreal_ofReal
  have hGn_m : Measurable Gneg := measurable_setLIntegral_compl_singleton ξ hf.neg.ennreal_ofReal
  rw [factorialLIntegral_two] at hfin hpos_lt hneg_lt
  have hGp_int : Integrable (fun x ↦ (Gpos x).toReal) ξ :=
    integrable_toReal_of_lintegral_ne_top hGp_m.aemeasurable hpos_lt.ne
  have hGn_int : Integrable (fun x ↦ (Gneg x).toReal) ξ :=
    integrable_toReal_of_lintegral_ne_top hGn_m.aemeasurable hneg_lt.ne
  have hae_inner : (fun x ↦ ∫ y in {x}ᶜ, f ![x, y] ∂ξ) =ᵐ[ξ]
      fun x ↦ (Gpos x).toReal - (Gneg x).toReal := by
    filter_upwards [MeasureTheory.ae_lt_top hG_m hfin.ne] with x hx
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      ⟨(hm_slice x).aestronglyMeasurable, hx⟩
  rw [integral_congr_ae hae_inner, integral_sub hGp_int hGn_int,
    integral_toReal hGp_m.aemeasurable (MeasureTheory.ae_lt_top hGp_m hpos_lt.ne),
    integral_toReal hGn_m.aemeasurable (MeasureTheory.ae_lt_top hGn_m hneg_lt.ne),
    factorialIntegral_def, factorialLIntegral_two, factorialLIntegral_two]

/-- On any finite simple configuration `∑ i ∈ s, Measure.dirac (x i)` with `Set.InjOn x s`,
`factorialIntegral q` equals the exact real sum over injective maps `Fin q ↪ {i // i ∈ s}`. -/
theorem factorialIntegral_finsetSum_dirac {ι : Type*} [MeasurableSingletonClass X]
    (q : ℕ) {s : Finset ι} {x : ι → X} (hinj : Set.InjOn x s) (f : (Fin q → X) → ℝ) :
    factorialIntegral q (∑ i ∈ s, Measure.dirac (x i)) f =
      ∑ e : Fin q ↪ {i : ι // i ∈ s}, f (fun k ↦ x (e k).val) := by
  rw [factorialIntegral_def, factorialLIntegral_finsetSum_dirac q hinj,
    factorialLIntegral_finsetSum_dirac q hinj,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ toReal_ofReal_sub_neg _

end FactorialFunctional

end MeasureTheory

/-! ### Multivariate Campbell–Mecke factorial moment formulas -/

namespace TauCeti.Probability

section IteratedHelpers

universe u
variable {Ω : Type*} {X : Type u} [MeasurableSpace Ω] [MeasurableSpace X]

private def iteratedLIntegral : (q : ℕ) → Measure X → ((Fin q → X) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, g => g Fin.elim0
  | q + 1, ξ, g => ∫⁻ x, iteratedLIntegral q ξ (fun y ↦ g (Fin.cons x y)) ∂ξ

private lemma factorialLIntegral_restrict_compl_singleton [MeasurableSingletonClass X]
    (q : ℕ) (ξ : Measure X) (x : X) (g : (Fin q → X) → ℝ≥0∞) :
    factorialLIntegral q (ξ.restrict {x}ᶜ) g =
      factorialLIntegral q ξ ({y : Fin q → X | ∀ i, y i ≠ x}.indicator g) := by
  induction q generalizing ξ with
  | zero =>
    have hmem : (Fin.elim0 : Fin 0 → X) ∈ {y : Fin 0 → X | ∀ i, y i ≠ x} :=
      fun i ↦ Fin.elim0 i
    rw [factorialLIntegral_zero, factorialLIntegral_zero, indicator_of_mem hmem]
  | succ q ih =>
    rw [factorialLIntegral_succ, factorialLIntegral_succ,
      ← lintegral_indicator (measurableSet_singleton x).compl]
    refine lintegral_congr fun z ↦ ?_
    by_cases hzx : z = x
    · subst hzx
      have hnot : z ∉ ({z}ᶜ : Set X) := by simp
      rw [indicator_of_notMem hnot]
      have hzero : (fun y : Fin q → X ↦
          {w : Fin (q + 1) → X | ∀ j, w j ≠ z}.indicator g (Fin.cons z y)) = fun _ ↦ 0 := by
        ext y
        have hnot' : (Fin.cons z y : Fin (q + 1) → X) ∉ {w : Fin (q + 1) → X | ∀ j, w j ≠ z} :=
          fun h ↦ h 0 rfl
        exact indicator_of_notMem hnot' g
      change 0 = factorialLIntegral q (ξ.restrict {z}ᶜ)
        (fun y ↦ {w : Fin (q + 1) → X | ∀ j, w j ≠ z}.indicator g (Fin.cons z y))
      rw [hzero, MeasureTheory.factorialLIntegral_zero_fun]
    · rw [indicator_of_mem (mem_compl_singleton_iff.mpr hzx),
        Measure.restrict_comm (measurableSet_singleton z).compl,
        ih (ξ.restrict {z}ᶜ) (fun y ↦ g (Fin.cons z y))]
      congr 1; ext y
      have hiff : (∀ i : Fin q, y i ≠ x) ↔
          ∀ j : Fin (q + 1), (Fin.cons z y : Fin (q + 1) → X) j ≠ x :=
        ⟨fun hy j ↦ Fin.cases hzx hy j, fun hj i ↦ hj i.succ⟩
      by_cases hy : ∀ i : Fin q, y i ≠ x
      · rw [indicator_of_mem hy, indicator_of_mem (hiff.mp hy)]
      · rw [indicator_of_notMem hy, indicator_of_notMem (mt hiff.mpr hy)]

omit [MeasurableSpace X] in
private lemma injective_finCons_iff {q : ℕ} {x : X} {y : Fin q → X} :
    Function.Injective (Fin.cons x y : Fin (q + 1) → X) ↔
      (∀ i : Fin q, y i ≠ x) ∧ Function.Injective y := by
  refine ⟨fun hinj ↦ ⟨fun i hi ↦ Fin.succ_ne_zero i (hinj (by simpa using hi)),
    fun i j hij ↦ Fin.succ_injective _ (hinj (by simpa using hij))⟩, ?_⟩
  rintro ⟨hne, hinj⟩ a b hab
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => rfl
    | succ j => exact False.elim (hne j (by simpa using hab.symm))
  | succ i =>
    induction b using Fin.cases with
    | zero => exact False.elim (hne i (by simpa using hab))
    | succ j => exact congrArg Fin.succ (hinj (by simpa using hab))

omit [MeasurableSpace X] in
private lemma indicator_injective_finCons {q : ℕ} (x : X) (y : Fin q → X)
    (f : (Fin (q + 1) → X) → ℝ≥0∞) :
    ({y' : Fin q → X | Function.Injective y'}.indicator
      ({y'' : Fin q → X | ∀ i, y'' i ≠ x}.indicator (fun y'' ↦ f (Fin.cons x y''))) y) =
      {z : Fin (q + 1) → X | Function.Injective z}.indicator f (Fin.cons x y) := by
  by_cases h : Function.Injective (Fin.cons x y : Fin (q + 1) → X)
  · obtain ⟨hx, hy⟩ := injective_finCons_iff.mp h
    rw [indicator_of_mem hy, indicator_of_mem hx, indicator_of_mem h]
  · conv_rhs => rw [indicator_of_notMem h]
    rw [injective_finCons_iff, not_and_or] at h
    rcases h with hx | hy
    · by_cases hy' : Function.Injective y
      · rw [indicator_of_mem hy', indicator_of_notMem hx]
      · rw [indicator_of_notMem hy']
    · rw [indicator_of_notMem hy]

private lemma factorialLIntegral_eq_iteratedLIntegral_injective [MeasurableSingletonClass X]
    (q : ℕ) (ξ : Measure X) (f : (Fin q → X) → ℝ≥0∞) :
    factorialLIntegral q ξ f =
      iteratedLIntegral q ξ ({y : Fin q → X | Function.Injective y}.indicator f) := by
  induction q generalizing ξ with
  | zero =>
    have hinj : Function.Injective (Fin.elim0 : Fin 0 → X) := fun a ↦ Fin.elim0 a
    simp [iteratedLIntegral, hinj]
  | succ q ih =>
    rw [factorialLIntegral_succ]
    dsimp [iteratedLIntegral]
    refine lintegral_congr fun x ↦ ?_
    rw [factorialLIntegral_restrict_compl_singleton, ih]
    congr 1; ext y
    exact indicator_injective_finCons x y f

private lemma measurableSet_injective_fin [MeasurableEq X] (q : ℕ) :
    MeasurableSet {y : Fin q → X | Function.Injective y} := by
  have heq : {y : Fin q → X | Function.Injective y} =
      ⋂ i : Fin q, ⋂ j : Fin q, if i = j then univ else {y : Fin q → X | y i ≠ y j} := by
    ext y; simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hinj i j ↦ ?_, fun h i j hij ↦ ?_⟩
    · by_cases heij : i = j <;> simp only [heij, ↓reduceIte, mem_univ, mem_ofPred_eq]
      exact fun hy ↦ heij (hinj hy)
    · by_contra hne
      have hmem := h i j
      simp only [hne, ↓reduceIte, mem_ofPred_eq] at hmem
      exact hmem hij
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

private def lintegralTruncParam {α : Type u} (Λ : Measure X) [SigmaFinite Λ]
    (h : α × X × Measure X → ℝ≥0∞) (p : α × Measure X) : ℝ≥0∞ :=
  ∑' n, {q : α × Measure X | q.2 (disjointed (spanningSets Λ) n) < ∞}.indicator
    (fun q ↦ ∫⁻ y in disjointed (spanningSets Λ) n, h (q.1, y, q.2) ∂q.2) p

private lemma measurable_lintegralTruncParam {α : Type u} [MeasurableSpace α] (Λ : Measure X)
    [SigmaFinite Λ] {h : α × X × Measure X → ℝ≥0∞} (hh : Measurable h) :
    Measurable (lintegralTruncParam Λ h) :=
  Measurable.tsum fun n ↦ Measure.measurable_indicator_lt_top_setLIntegral_param
    (MeasurableSet.disjointed (measurableSet_spanningSets Λ) n) hh

private lemma lintegralTruncParam_eq_of_lt_top {α : Type u} (Λ : Measure X)
    [SigmaFinite Λ] (h : α × X × Measure X → ℝ≥0∞) (a : α) (μ : Measure X)
    (hfin : ∀ n, μ (disjointed (spanningSets Λ) n) < ∞) :
    lintegralTruncParam Λ h (a, μ) = ∫⁻ y, h (a, y, μ) ∂μ := by
  have hterm (n : ℕ) :
      {q : α × Measure X | q.2 (disjointed (spanningSets Λ) n) < ∞}.indicator
        (fun q ↦ ∫⁻ y in disjointed (spanningSets Λ) n, h (q.1, y, q.2) ∂q.2) (a, μ) =
        ∫⁻ y in disjointed (spanningSets Λ) n, h (a, y, μ) ∂μ := by simp [hfin n]
  dsimp [lintegralTruncParam]
  simp_rw [hterm]
  rw [← lintegral_sum_measure,
    ← Measure.restrict_iUnion (disjoint_disjointed _)
      (MeasurableSet.disjointed (measurableSet_spanningSets Λ)),
    iUnion_disjointed, iUnion_spanningSets, Measure.restrict_univ]

private def iteratedTruncParam (Λ : Measure X) [SigmaFinite Λ] :
    (q : ℕ) → ∀ {α : Type u}, (α × (Fin q → X) → ℝ≥0∞) → α × Measure X → ℝ≥0∞
  | 0, _, h, p => h (p.1, Fin.elim0)
  | q + 1, α, h, p =>
      lintegralTruncParam Λ
        (fun r : α × X × Measure X ↦
          iteratedTruncParam Λ q
            (fun s : (α × X) × (Fin q → X) ↦ h (s.1.1, Fin.cons s.1.2 s.2))
            ((r.1, r.2.1), r.2.2)) p

private lemma measurable_iteratedTruncParam (Λ : Measure X) [SigmaFinite Λ] :
    ∀ (q : ℕ) {α : Type u} [MeasurableSpace α] {h : α × (Fin q → X) → ℝ≥0∞},
      Measurable h → Measurable (iteratedTruncParam Λ q h)
  | 0, _, _, h, hh => by
      change Measurable (h ∘ fun p : _ × Measure X ↦ (p.1, Fin.elim0))
      exact hh.comp (measurable_fst.prodMk measurable_const)
  | q + 1, α, _, h, hh => by
      have hcons : Measurable fun p : X × (Fin q → X) ↦ (Fin.cons p.1 p.2 : Fin (q + 1) → X) :=
        measurable_pi_iff.mpr (Fin.cases measurable_fst
          fun i ↦ (measurable_pi_apply i).comp measurable_snd)
      have hcons_s : Measurable fun s : (α × X) × (Fin q → X) ↦
          (Fin.cons s.1.2 s.2 : Fin (q + 1) → X) :=
        hcons.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have hm_cons : Measurable fun s : (α × X) × (Fin q → X) ↦
          (s.1.1, (Fin.cons s.1.2 s.2 : Fin (q + 1) → X)) :=
        (measurable_fst.comp measurable_fst).prodMk hcons_s
      have hm_ih : Measurable (iteratedTruncParam Λ q
          (fun s : (α × X) × (Fin q → X) ↦ h (s.1.1, Fin.cons s.1.2 s.2))) :=
        measurable_iteratedTruncParam Λ q (by simpa [Function.comp_def] using hh.comp hm_cons)
      change Measurable (lintegralTruncParam Λ
        (iteratedTruncParam Λ q (fun s : (α × X) × (Fin q → X) ↦ h (s.1.1, Fin.cons s.1.2 s.2)) ∘
          fun r : α × X × Measure X ↦ ((r.1, r.2.1), r.2.2)))
      exact measurable_lintegralTruncParam Λ
        (hm_ih.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))

private lemma iteratedTruncParam_eq_of_lt_top (Λ : Measure X) [SigmaFinite Λ] :
    ∀ (q : ℕ) {α : Type u} (h : α × (Fin q → X) → ℝ≥0∞) (a : α) (μ : Measure X),
      (∀ n, μ (disjointed (spanningSets Λ) n) < ∞) →
        iteratedTruncParam Λ q h (a, μ) = iteratedLIntegral q μ (fun y ↦ h (a, y))
  | 0, _, _, _, _, _ => by dsimp [iteratedTruncParam, iteratedLIntegral]
  | q + 1, _, h, a, μ, hfin => by
      dsimp [iteratedTruncParam, iteratedLIntegral]
      rw [lintegralTruncParam_eq_of_lt_top Λ _ a μ hfin]
      exact lintegral_congr fun x ↦
        iteratedTruncParam_eq_of_lt_top Λ q _ (a, x) μ hfin

private lemma ae_disjointed_spanningSets_lt_top {P : Measure Ω} {N : Ω → Measure X}
    {Λ : Measure X} [SigmaFinite Λ] (hp : IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, ∀ n, N ω (disjointed (spanningSets Λ) n) < ∞ :=
  ae_all_iff.mpr fun n ↦ hp.ae_lt_top (MeasurableSet.disjointed (measurableSet_spanningSets Λ) n)
    ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top Λ n))

private lemma aemeasurable_factorialLIntegral [MeasurableEq X] {P : Measure Ω}
    {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) (q : ℕ) {f : (Fin q → X) → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (fun ω ↦ factorialLIntegral q (N ω) f) P := by
  let h0 : (Fin 0 → X) × (Fin q → X) → ℝ≥0∞ :=
    fun p ↦ {y : Fin q → X | Function.Injective y}.indicator f p.2
  have hh0 : Measurable h0 := (hf.indicator (measurableSet_injective_fin q)).comp measurable_snd
  refine ⟨fun ω ↦ iteratedTruncParam Λ q h0 (Fin.elim0, N ω),
    (measurable_iteratedTruncParam Λ q hh0).comp (measurable_const.prodMk hp.measurable), ?_⟩
  filter_upwards [ae_disjointed_spanningSets_lt_top hp] with ω hω
  rw [factorialLIntegral_eq_iteratedLIntegral_injective]
  exact (iteratedTruncParam_eq_of_lt_top Λ q h0 Fin.elim0 (N ω) hω).symm

end IteratedHelpers

section MultivariateCampbell

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableEq X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- **Multivariate Campbell–Mecke factorial moment formula** (nonnegative measurable form).
For any Poisson random measure `N` with sigma-finite atomless intensity `Λ`
(`[NullSingletonClass Λ]`) on a space with measurable diagonal (`[MeasurableEq X]`), the
expectation of the `q`-fold distinct-tuple Lebesgue functional `factorialLIntegral q (N ω) f`
equals the integral of `f` against the `q`-fold product measure `Measure.pi (fun _ : Fin q ↦ Λ)`. -/
theorem IsPoissonRandomMeasure.lintegral_factorialLIntegral [SigmaFinite Λ]
    [NullSingletonClass Λ] (hp : IsPoissonRandomMeasure P N Λ) (q : ℕ)
    {f : (Fin q → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, factorialLIntegral q (N ω) f ∂P =
      ∫⁻ y, f y ∂(Measure.pi fun _ : Fin q ↦ Λ) := by
  let := hp.isProbabilityMeasure
  induction q with
  | zero =>
    rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ Λ) Fin.elim0]
    simp [factorialLIntegral_zero]
  | succ q ih =>
    let finj : (Fin (q + 1) → X) → ℝ≥0∞ :=
      {z : Fin (q + 1) → X | Function.Injective z}.indicator f
    let hparam : X × (Fin q → X) → ℝ≥0∞ := fun p ↦ finj (Fin.cons p.1 p.2)
    have hhparam : Measurable hparam :=
      (hf.indicator (measurableSet_injective_fin (q + 1))).comp_finCons
    let g : X × Measure X → ℝ≥0∞ := iteratedTruncParam Λ q hparam
    have hg : Measurable g := measurable_iteratedTruncParam Λ q hhparam
    have hae_fin := ae_disjointed_spanningSets_lt_top hp
    have hinner_eq (μ : Measure X) (x : X)
        (hμ : ∀ n, μ (disjointed (spanningSets Λ) n) < ∞) :
        g (x, μ) = factorialLIntegral q (μ.restrict {x}ᶜ) (fun y ↦ f (Fin.cons x y)) := by
      dsimp only [g]
      rw [iteratedTruncParam_eq_of_lt_top Λ q hparam x μ hμ,
        factorialLIntegral_restrict_compl_singleton,
        factorialLIntegral_eq_iteratedLIntegral_injective]
      congr 1; ext y
      exact (indicator_injective_finCons x y f).symm
    have hlhs : (∫⁻ ω, factorialLIntegral (q + 1) (N ω) f ∂P) =
        ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P := by
      refine lintegral_congr_ae (hae_fin.mono fun ω hω ↦ ?_)
      dsimp only
      rw [factorialLIntegral_succ]
      exact lintegral_congr fun x ↦ (hinner_eq (N ω) x hω).symm
    rw [hlhs, hp.lintegral_mecke hg]
    have hrhs (x : X) :
        (∫⁻ ω, g (x, N ω + Measure.dirac x) ∂P) =
          ∫⁻ y, f (Fin.cons x y) ∂Measure.pi (fun _ : Fin q ↦ Λ) := by
      have hNx_zero : ∀ᵐ ω ∂P, N ω {x} = 0 := by
        have hint0 : ∫⁻ ω, N ω {x} ∂P = 0 := by
          rw [← Measure.bind_apply (measurableSet_singleton x) hp.measurable.aemeasurable,
            hp.bind_eq, measure_singleton]
        exact (lintegral_eq_zero_iff
          ((Measure.measurable_coe (measurableSet_singleton x)).comp hp.measurable)).mp hint0
      have hae_add : (fun ω ↦ g (x, N ω + Measure.dirac x)) =ᵐ[P]
          fun ω ↦ factorialLIntegral q (N ω) (fun y ↦ f (Fin.cons x y)) := by
        filter_upwards [hae_fin, hNx_zero] with ω hω hωx
        have hfin_add (n : ℕ) :
            (N ω + Measure.dirac x) (disjointed (spanningSets Λ) n) < ∞ := by
          rw [add_apply]
          exact ENNReal.add_lt_top.mpr ⟨hω n, (measure_mono (subset_univ _)).trans_lt (by simp)⟩
        rw [hinner_eq (N ω + Measure.dirac x) x hfin_add, Measure.restrict_add]
        have hdirac_zero : (Measure.dirac x).restrict {x}ᶜ = 0 := by
          ext A hA
          rw [Measure.restrict_apply hA,
            Measure.dirac_apply' _ (hA.inter (measurableSet_singleton x).compl)]
          simp
        have hrestrict_self : (N ω).restrict {x}ᶜ = N ω := by
          ext A hA
          rw [Measure.restrict_apply hA, ← Set.sdiff_eq]
          have hsplit := (measure_inter_add_sdiff A (measurableSet_singleton x) (μ := N ω)).symm
          have hnull : N ω (A ∩ {x}) = 0 :=
            nonpos_iff_eq_zero.mp ((measure_mono inter_subset_right).trans_eq hωx)
          rw [hnull, zero_add] at hsplit
          exact hsplit.symm
        rw [hdirac_zero, add_zero, hrestrict_self]
      have hm_slice : Measurable fun y : Fin q → X ↦ f (Fin.cons x y) :=
        hf.comp (measurable_pi_iff.mpr fun j ↦
          Fin.cases measurable_const (fun k ↦ measurable_pi_apply k) j)
      rw [lintegral_congr_ae hae_add, ih hm_slice]
    simp_rw [hrhs]
    calc
      (∫⁻ x, ∫⁻ y, f (Fin.cons x y) ∂Measure.pi (fun _ : Fin q ↦ Λ) ∂Λ)
        = ∫⁻ p : X × (Fin q → X), f (Fin.cons p.1 p.2)
            ∂(Λ.prod (Measure.pi fun _ : Fin q ↦ Λ)) :=
          (lintegral_prod _ hf.comp_finCons.aemeasurable).symm
      _ = ∫⁻ p : X × (Fin q → X),
            f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) ↦ X) 0).symm p)
            ∂(Λ.prod (Measure.pi fun _ : Fin q ↦ Λ)) :=
          lintegral_congr fun ⟨x, y⟩ ↦
            congrArg f (MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons
              (α := fun _ : Fin (q + 1) ↦ X) x y).symm
      _ = ∫⁻ z : Fin (q + 1) → X, f z ∂Measure.pi (fun _ : Fin (q + 1) ↦ Λ) :=
          ((measurePreserving_piFinSuccAbove (fun _ : Fin (q + 1) ↦ Λ) 0).symm).lintegral_comp_emb
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) ↦ X) 0).symm.measurableEmbedding f

private lemma integrable_and_integral_factorialIntegral [SigmaFinite Λ] [NullSingletonClass Λ]
    (hp : IsPoissonRandomMeasure P N Λ) (q : ℕ) {f : (Fin q → X) → ℝ} (hf : Measurable f)
    (hint : Integrable f (Measure.pi fun _ : Fin q ↦ Λ)) :
    Integrable (fun ω ↦ factorialIntegral q (N ω) f) P ∧
      ∫ ω, factorialIntegral q (N ω) f ∂P =
        ∫ y, f y ∂(Measure.pi fun _ : Fin q ↦ Λ) := by
  let Fpos : Ω → ℝ≥0∞ := fun ω ↦ factorialLIntegral q (N ω) (fun y ↦ ENNReal.ofReal (f y))
  let Fneg : Ω → ℝ≥0∞ := fun ω ↦ factorialLIntegral q (N ω) (fun y ↦ ENNReal.ofReal (-f y))
  have hFp_m : AEMeasurable Fpos P := aemeasurable_factorialLIntegral hp q hf.ennreal_ofReal
  have hFn_m : AEMeasurable Fneg P := aemeasurable_factorialLIntegral hp q hf.neg.ennreal_ofReal
  have hFp_eq : ∫⁻ ω, Fpos ω ∂P =
      ∫⁻ y, ENNReal.ofReal (f y) ∂(Measure.pi fun _ : Fin q ↦ Λ) :=
    hp.lintegral_factorialLIntegral q hf.ennreal_ofReal
  have hFn_eq : ∫⁻ ω, Fneg ω ∂P =
      ∫⁻ y, ENNReal.ofReal (-f y) ∂(Measure.pi fun _ : Fin q ↦ Λ) :=
    hp.lintegral_factorialLIntegral q hf.neg.ennreal_ofReal
  have hFp_lt : ∫⁻ ω, Fpos ω ∂P < ∞ := by
    rw [hFp_eq]
    refine (lintegral_mono fun y ↦ ?_).trans_lt hint.2
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm)
  have hFn_lt : ∫⁻ ω, Fneg ω ∂P < ∞ := by
    rw [hFn_eq]
    refine (lintegral_mono fun y ↦ ?_).trans_lt hint.2
    rw [← ofReal_norm, ← norm_neg]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm)
  have hFp_int := integrable_toReal_of_lintegral_ne_top hFp_m hFp_lt.ne
  have hFn_int := integrable_toReal_of_lintegral_ne_top hFn_m hFn_lt.ne
  refine ⟨hFp_int.sub hFn_int, ?_⟩
  simp_rw [factorialIntegral_def]
  rw [integral_sub hFp_int hFn_int, integral_toReal hFp_m (ae_lt_top' hFp_m hFp_lt.ne),
    integral_toReal hFn_m (ae_lt_top' hFn_m hFn_lt.ne), hFp_eq, hFn_eq,
    ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]

/-- **`L¹(P)` integrability of the `q`-th factorial moment functional** for a Poisson random
measure with sigma-finite atomless intensity `Λ`. -/
theorem IsPoissonRandomMeasure.integrable_factorialIntegral [SigmaFinite Λ] [NullSingletonClass Λ]
    (hp : IsPoissonRandomMeasure P N Λ) (q : ℕ) {f : (Fin q → X) → ℝ} (hf : Measurable f)
    (hint : Integrable f (Measure.pi fun _ : Fin q ↦ Λ)) :
    Integrable (fun ω ↦ factorialIntegral q (N ω) f) P :=
  (integrable_and_integral_factorialIntegral hp q hf hint).1

/-- **Signed Bochner multivariate Campbell–Mecke factorial moment formula.** Under
`Integrable f (Measure.pi fun _ : Fin q ↦ Λ)` and sigma-finite atomless intensity `Λ`, the
expectation of `factorialIntegral q (N ω) f` equals `∫ y, f y ∂(Measure.pi fun _ : Fin q ↦ Λ)`. -/
theorem IsPoissonRandomMeasure.integral_factorialIntegral [SigmaFinite Λ] [NullSingletonClass Λ]
    (hp : IsPoissonRandomMeasure P N Λ) (q : ℕ) {f : (Fin q → X) → ℝ} (hf : Measurable f)
    (hint : Integrable f (Measure.pi fun _ : Fin q ↦ Λ)) :
    ∫ ω, factorialIntegral q (N ω) f ∂P = ∫ y, f y ∂(Measure.pi fun _ : Fin q ↦ Λ) :=
  (integrable_and_integral_factorialIntegral hp q hf hint).2

end MultivariateCampbell

/-! ### Inhomogeneous `withDensity`, Euclidean `(Fin d → ℝ)`, and `ℝ` Campbell corollaries -/

section InhomogeneousCampbell

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}

/-- Inhomogeneous nonnegative multivariate Campbell formula for a Poisson random measure with
intensity `μ.withDensity ρ` on any sigma-finite atomless space with measurable diagonal. -/
theorem IsPoissonRandomMeasure.lintegral_factorialLIntegral_withDensity [MeasurableEq X]
    {μ : Measure X} [SigmaFinite μ] [NullSingletonClass μ] {ρ : X → ℝ≥0∞}
    [SigmaFinite (μ.withDensity ρ)] (hρ : Measurable ρ) {N : Ω → Measure X}
    (hp : IsPoissonRandomMeasure P N (μ.withDensity ρ)) (q : ℕ)
    {f : (Fin q → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, factorialLIntegral q (N ω) f ∂P =
      ∫⁻ y, f y * (∏ i, ρ (y i)) ∂(Measure.pi fun _ : Fin q ↦ μ) := by
  have hprod_m : Measurable fun y : Fin q → X ↦ ∏ i, ρ (y i) :=
    Finset.measurable_prod _ fun i _ ↦ hρ.comp (measurable_pi_apply i)
  rw [hp.lintegral_factorialLIntegral q hf,
    TauCeti.pi_withDensity (fun _ : Fin q ↦ μ) (fun _ ↦ hρ),
    lintegral_withDensity_eq_lintegral_mul _ hprod_m hf]
  exact lintegral_congr fun y ↦ mul_comm _ _

private lemma integrable_and_integral_withDensity_pi {μ : Measure X} [SigmaFinite μ]
    {ρ : X → ℝ} (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) (q : ℕ)
    {f : (Fin q → X) → ℝ} (hint : Integrable (fun y ↦ f y * ∏ i, ρ (y i))
      (Measure.pi fun _ : Fin q ↦ μ)) :
    Integrable f (Measure.pi fun _ : Fin q ↦ μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) ∧
      ∫ y, f y ∂(Measure.pi fun _ : Fin q ↦ μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) =
        ∫ y, f y * (∏ i, ρ (y i)) ∂(Measure.pi fun _ : Fin q ↦ μ) := by
  let w : (Fin q → X) → ℝ≥0∞ := fun y ↦ ∏ i, ENNReal.ofReal (ρ (y i))
  have hw_m : Measurable w :=
    Finset.measurable_prod _ fun i _ ↦ hρ.ennreal_ofReal.comp (measurable_pi_apply i)
  have hw_lt : ∀ᵐ y ∂(Measure.pi fun _ : Fin q ↦ μ), w y < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  have hw_toReal (y : Fin q → X) : (w y).toReal = ∏ i, ρ (y i) := by
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (hρ₀ (y i))
  rw [TauCeti.pi_withDensity (fun _ : Fin q ↦ μ) (fun _ ↦ hρ.ennreal_ofReal)]
  refine ⟨(integrable_withDensity_iff hw_m hw_lt).mpr (by simpa only [hw_toReal] using hint), ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hw_m hw_lt]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [smul_eq_mul, hw_toReal, mul_comm]

/-- Inhomogeneous `L¹(P)` integrability of `factorialIntegral q (N ω) f` under intensity
`μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x))`. -/
theorem IsPoissonRandomMeasure.integrable_factorialIntegral_withDensity [MeasurableEq X]
    {μ : Measure X} [SigmaFinite μ] [NullSingletonClass μ] {ρ : X → ℝ}
    (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) {N : Ω → Measure X}
    (hp : IsPoissonRandomMeasure P N (μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))) (q : ℕ)
    {f : (Fin q → X) → ℝ} (hf : Measurable f)
    (hint : Integrable (fun y ↦ f y * ∏ i, ρ (y i)) (Measure.pi fun _ : Fin q ↦ μ)) :
    Integrable (fun ω ↦ factorialIntegral q (N ω) f) P :=
  hp.integrable_factorialIntegral q hf (integrable_and_integral_withDensity_pi hρ hρ₀ q hint).1

/-- Inhomogeneous signed Bochner multivariate Campbell formula under intensity
`μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x))`. -/
theorem IsPoissonRandomMeasure.integral_factorialIntegral_withDensity [MeasurableEq X]
    {μ : Measure X} [SigmaFinite μ] [NullSingletonClass μ] {ρ : X → ℝ}
    (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) {N : Ω → Measure X}
    (hp : IsPoissonRandomMeasure P N (μ.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))) (q : ℕ)
    {f : (Fin q → X) → ℝ} (hf : Measurable f)
    (hint : Integrable (fun y ↦ f y * ∏ i, ρ (y i)) (Measure.pi fun _ : Fin q ↦ μ)) :
    ∫ ω, factorialIntegral q (N ω) f ∂P =
      ∫ y, f y * (∏ i, ρ (y i)) ∂(Measure.pi fun _ : Fin q ↦ μ) := by
  rw [hp.integral_factorialIntegral q hf (integrable_and_integral_withDensity_pi hρ hρ₀ q hint).1,
    (integrable_and_integral_withDensity_pi hρ hρ₀ q hint).2]

/-- Euclidean `(Fin d → ℝ)` (`[NeZero d]`) nonnegative `q`-variate inhomogeneous Campbell
formula against `volume.withDensity ρ`. -/
theorem IsPoissonRandomMeasure.lintegral_factorialLIntegral_euclidean {d : ℕ} [NeZero d]
    {ρ : (Fin d → ℝ) → ℝ≥0∞} [SigmaFinite (volume.withDensity ρ)] (hρ : Measurable ρ)
    {N : Ω → Measure (Fin d → ℝ)} (hp : IsPoissonRandomMeasure P N (volume.withDensity ρ))
    (q : ℕ) {f : (Fin q → Fin d → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, factorialLIntegral q (N ω) f ∂P =
      ∫⁻ y, f y * (∏ i, ρ (y i)) ∂(Measure.pi fun _ : Fin q ↦ (volume : Measure (Fin d → ℝ))) :=
  hp.lintegral_factorialLIntegral_withDensity hρ q hf

/-- Euclidean `(Fin d → ℝ)` (`[NeZero d]`) `L¹(P)` integrability of the `q`-th factorial moment
for an inhomogeneous Poisson point process with density `ρ : (Fin d → ℝ) → ℝ`. -/
theorem IsPoissonRandomMeasure.integrable_factorialIntegral_euclidean {d : ℕ} [NeZero d]
    {ρ : (Fin d → ℝ) → ℝ} (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x)
    {N : Ω → Measure (Fin d → ℝ)}
    (hp : IsPoissonRandomMeasure P N (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))) (q : ℕ)
    {f : (Fin q → Fin d → ℝ) → ℝ} (hf : Measurable f)
    (hint : Integrable (fun y ↦ f y * ∏ i, ρ (y i))
      (Measure.pi fun _ : Fin q ↦ (volume : Measure (Fin d → ℝ)))) :
    Integrable (fun ω ↦ factorialIntegral q (N ω) f) P :=
  hp.integrable_factorialIntegral_withDensity hρ hρ₀ q hf hint

/-- Euclidean `(Fin d → ℝ)` (`[NeZero d]`) signed Bochner `q`-variate inhomogeneous Campbell
formula with density `ρ : (Fin d → ℝ) → ℝ`. -/
theorem IsPoissonRandomMeasure.integral_factorialIntegral_euclidean {d : ℕ} [NeZero d]
    {ρ : (Fin d → ℝ) → ℝ} (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x)
    {N : Ω → Measure (Fin d → ℝ)}
    (hp : IsPoissonRandomMeasure P N (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)))) (q : ℕ)
    {f : (Fin q → Fin d → ℝ) → ℝ} (hf : Measurable f)
    (hint : Integrable (fun y ↦ f y * ∏ i, ρ (y i))
      (Measure.pi fun _ : Fin q ↦ (volume : Measure (Fin d → ℝ)))) :
    ∫ ω, factorialIntegral q (N ω) f ∂P =
      ∫ y, f y * (∏ i, ρ (y i)) ∂(Measure.pi fun _ : Fin q ↦ (volume : Measure (Fin d → ℝ))) :=
  hp.integral_factorialIntegral_withDensity hρ hρ₀ q hf hint

/-- Univariate (`q = 1`) nonnegative inhomogeneous Campbell formula on `ℝ`. -/
theorem IsPoissonRandomMeasure.lintegral_withDensity_real {ρ : ℝ → ℝ≥0∞} (hρ : Measurable ρ)
    {N : Ω → Measure ℝ} (hp : IsPoissonRandomMeasure P N (volume.withDensity ρ))
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ x, f x ∂N ω) ∂P = ∫⁻ x, f x * ρ x := by
  rw [hp.lintegral_lintegral_eq hf, lintegral_withDensity_eq_lintegral_mul _ hρ hf]
  exact lintegral_congr fun x ↦ mul_comm _ _

private lemma integrable_withDensity_ofReal_real {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hρ₀ : ∀ x, 0 ≤ ρ x) {f : ℝ → ℝ} (hint : Integrable (fun x ↦ f x * ρ x)) :
    Integrable f (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) := by
  refine (integrable_withDensity_iff hρ.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr (hint.congr (ae_of_all _ fun x ↦ ?_))
  dsimp only; rw [ENNReal.toReal_ofReal (hρ₀ x)]

/-- Univariate (`q = 1`) `L¹(P)` integrability for an inhomogeneous Poisson random measure on `ℝ`
with density `ρ : ℝ → ℝ`. -/
theorem IsPoissonRandomMeasure.integrable_integral_withDensity_real {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) {N : Ω → Measure ℝ}
    (hp : IsPoissonRandomMeasure P N (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))))
    {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable (fun x ↦ f x * ρ x)) :
    Integrable (fun ω ↦ ∫ x, f x ∂N ω) P :=
  hp.integrable_integral hf (integrable_withDensity_ofReal_real hρ hρ₀ hint)

/-- Univariate (`q = 1`) signed Bochner inhomogeneous Campbell formula on `ℝ`. -/
theorem IsPoissonRandomMeasure.integral_withDensity_real {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) {N : Ω → Measure ℝ}
    (hp : IsPoissonRandomMeasure P N (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))))
    {f : ℝ → ℝ} (hf : Measurable f) (hint : Integrable (fun x ↦ f x * ρ x)) :
    ∫ ω, (∫ x, f x ∂N ω) ∂P = ∫ x, f x * ρ x := by
  rw [hp.integral_integral_eq hf (integrable_withDensity_ofReal_real hρ hρ₀ hint),
    integral_withDensity_eq_integral_toReal_smul hρ.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hρ₀ x), mul_comm]

/-- Bivariate (`q = 2`) nonnegative inhomogeneous off-diagonal Campbell formula on `ℝ`. -/
theorem IsPoissonRandomMeasure.lintegral_bivariate_compl_withDensity_real {ρ : ℝ → ℝ≥0∞}
    [SigmaFinite (volume.withDensity ρ)] (hρ : Measurable ρ) {N : Ω → Measure ℝ}
    (hp : IsPoissonRandomMeasure P N (volume.withDensity ρ))
    {f : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ ω, (∫⁻ x, ∫⁻ y in {x}ᶜ, f x y ∂N ω ∂N ω) ∂P = ∫⁻ x, ∫⁻ y, f x y * ρ x * ρ y := by
  let F : (Fin 2 → ℝ) → ℝ≥0∞ := Function.uncurry f ∘ MeasurableEquiv.finTwoArrow
  have hF : Measurable F := hf.comp MeasurableEquiv.finTwoArrow.measurable
  have hlhs : (fun ω ↦ ∫⁻ x, ∫⁻ y in {x}ᶜ, f x y ∂N ω ∂N ω) =
      fun ω ↦ factorialLIntegral 2 (N ω) F := funext fun ω ↦ (factorialLIntegral_two (N ω) F).symm
  rw [hlhs, hp.lintegral_factorialLIntegral_withDensity hρ 2 hF]
  have hmeas_pair : Measurable fun p : ℝ × ℝ ↦ f p.1 p.2 * ρ p.1 * ρ p.2 :=
    (hf.mul (hρ.comp measurable_fst)).mul (hρ.comp measurable_snd)
  calc
    (∫⁻ z : Fin 2 → ℝ, F z * (∏ i, ρ (z i)) ∂Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))
      = ∫⁻ z : Fin 2 → ℝ,
          (fun p : ℝ × ℝ ↦ f p.1 p.2 * ρ p.1 * ρ p.2) (MeasurableEquiv.finTwoArrow z)
          ∂Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ) :=
        lintegral_congr fun z ↦ by simp [F, Fin.prod_univ_two, mul_assoc]
    _ = ∫⁻ p : ℝ × ℝ, f p.1 p.2 * ρ p.1 * ρ p.2 ∂(volume.prod volume) :=
        (measurePreserving_finTwoArrow (volume : Measure ℝ)).lintegral_comp_emb
          MeasurableEquiv.finTwoArrow.measurableEmbedding
          (fun p : ℝ × ℝ ↦ f p.1 p.2 * ρ p.1 * ρ p.2)
    _ = ∫⁻ x, ∫⁻ y, f x y * ρ x * ρ y := lintegral_prod _ hmeas_pair.aemeasurable

private lemma integrable_finTwoArrow_prod_real {ρ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hint : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2 * ρ p.1 * ρ p.2)) :
    Integrable (fun z : Fin 2 → ℝ ↦
      (Function.uncurry f ∘ MeasurableEquiv.finTwoArrow) z * ∏ i, ρ (z i))
      (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) :=
  ((measurePreserving_finTwoArrow (volume : Measure ℝ)).integrable_comp_of_integrable hint).congr
    (ae_of_all _ fun z ↦ by simp [Fin.prod_univ_two, mul_assoc])

private lemma ae_factorialIntegral_two_eq_bivariate_compl {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) {N : Ω → Measure ℝ}
    (hp : IsPoissonRandomMeasure P N (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))))
    {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (hint : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2 * ρ p.1 * ρ p.2)) :
    (fun ω ↦ ∫ x, (∫ y in {x}ᶜ, f x y ∂N ω) ∂N ω) =ᵐ[P]
      fun ω ↦ factorialIntegral 2 (N ω) (Function.uncurry f ∘ MeasurableEquiv.finTwoArrow) := by
  let F : (Fin 2 → ℝ) → ℝ := Function.uncurry f ∘ MeasurableEquiv.finTwoArrow
  have hF : Measurable F := hf.comp MeasurableEquiv.finTwoArrow.measurable
  have hint_wd := (integrable_and_integral_withDensity_pi hρ hρ₀ 2
    (integrable_finTwoArrow_prod_real hint)).1
  have hlt : ∫⁻ ω, factorialLIntegral 2 (N ω) (fun z ↦ ‖F z‖ₑ) ∂P < ∞ :=
    (hp.lintegral_factorialLIntegral 2 hF.eNorm).trans_lt hint_wd.2
  have hae_fin := ae_lt_top' (aemeasurable_factorialLIntegral hp 2 hF.eNorm) hlt.ne
  let Λ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))
  filter_upwards [ae_disjointed_spanningSets_lt_top hp, hae_fin] with ω hω_sp hω_fin
  let : SigmaFinite (N ω) :=
    ⟨⟨⟨fun n ↦ disjointed (spanningSets Λ) n, fun _ ↦ trivial, hω_sp,
      by rw [iUnion_disjointed, iUnion_spanningSets]⟩⟩⟩
  exact (factorialIntegral_two_of_lt_top (N ω) hF hω_fin).symm

/-- Bivariate (`q = 2`) `L¹(P)` integrability of the off-diagonal double integral
`ω ↦ ∫ x, (∫ y in {x}ᶜ, f x y ∂N ω) ∂N ω` for an inhomogeneous Poisson random measure on `ℝ`. -/
theorem IsPoissonRandomMeasure.integrable_bivariate_compl_withDensity_real {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) {N : Ω → Measure ℝ}
    (hp : IsPoissonRandomMeasure P N (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))))
    {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (hint : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2 * ρ p.1 * ρ p.2)) :
    Integrable (fun ω ↦ ∫ x, (∫ y in {x}ᶜ, f x y ∂N ω) ∂N ω) P :=
  (hp.integrable_factorialIntegral_withDensity hρ hρ₀ 2
    (hf.comp MeasurableEquiv.finTwoArrow.measurable)
    (integrable_finTwoArrow_prod_real hint)).congr
    (ae_factorialIntegral_two_eq_bivariate_compl hρ hρ₀ hp hf hint).symm

/-- Bivariate (`q = 2`) signed Bochner off-diagonal inhomogeneous Campbell formula on `ℝ`:
`∫ ω, (∫ x, (∫ y in {x}ᶜ, f x y ∂N ω) ∂N ω) ∂P = ∫ x, ∫ y, f x y * ρ x * ρ y`. -/
theorem IsPoissonRandomMeasure.integral_bivariate_compl_withDensity_real {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) {N : Ω → Measure ℝ}
    (hp : IsPoissonRandomMeasure P N (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))))
    {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (hint : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2 * ρ p.1 * ρ p.2)) :
    ∫ ω, (∫ x, (∫ y in {x}ᶜ, f x y ∂N ω) ∂N ω) ∂P = ∫ x, ∫ y, f x y * ρ x * ρ y := by
  let F : (Fin 2 → ℝ) → ℝ := Function.uncurry f ∘ MeasurableEquiv.finTwoArrow
  rw [integral_congr_ae (ae_factorialIntegral_two_eq_bivariate_compl hρ hρ₀ hp hf hint),
    hp.integral_factorialIntegral_withDensity hρ hρ₀ 2
      (hf.comp MeasurableEquiv.finTwoArrow.measurable) (integrable_finTwoArrow_prod_real hint)]
  let gpair : ℝ × ℝ → ℝ := fun p ↦ f p.1 p.2 * ρ p.1 * ρ p.2
  calc
    (∫ z : Fin 2 → ℝ, F z * (∏ i, ρ (z i)) ∂Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))
      = ∫ z : Fin 2 → ℝ, gpair (MeasurableEquiv.finTwoArrow z)
          ∂Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ) :=
        integral_congr_ae (ae_of_all _ fun z ↦ by simp [F, gpair, Fin.prod_univ_two, mul_assoc])
    _ = ∫ p : ℝ × ℝ, gpair p ∂(volume.prod volume) :=
        (measurePreserving_finTwoArrow (volume : Measure ℝ)).integral_comp
          MeasurableEquiv.finTwoArrow.measurableEmbedding gpair
    _ = ∫ x, ∫ y, f x y * ρ x * ρ y := integral_prod _ hint

end InhomogeneousCampbell

/-! ### Domain-authentic non-vacuity and sharpness witnesses on `ℝ` -/

section Witnesses

/-- Domain-authentic positive witness on `ℝ`: under the unit-rate homogeneous Poisson random
measure `(volume : Measure ℝ).poissonLaw`, the bivariate factorial moment of the indicator of
`[0, 1] × [0, 1]` is integrable with expectation `1`. -/
theorem exists_poisson_bivariate_factorialIntegral_real :
    ∃ P : Measure (Measure ℝ),
      IsPoissonRandomMeasure P id (volume : Measure ℝ) ∧
        Integrable (fun ω ↦ factorialIntegral 2 ω
          (fun z ↦ (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) (z 0) *
            (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) (z 1))) P ∧
        ∫ ω, factorialIntegral 2 ω
          (fun z ↦ (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) (z 0) *
            (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) (z 1)) ∂P = 1 := by
  let ind1 : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator 1
  have hind1_m : Measurable ind1 := measurable_const.indicator measurableSet_Icc
  have hind1_int : Integrable ind1 (volume : Measure ℝ) :=
    (integrableOn_const (by simp [Real.volume_Icc]) (by simp)).integrable_indicator
      measurableSet_Icc
  let F : (Fin 2 → ℝ) → ℝ := fun z ↦ ind1 (z 0) * ind1 (z 1)
  have hF_m : Measurable F :=
    (hind1_m.comp (measurable_pi_apply 0)).mul (hind1_m.comp (measurable_pi_apply 1))
  have hF_prod : F = fun z ↦ ∏ i : Fin 2, ind1 (z i) :=
    funext fun z ↦ by simp [F, Fin.prod_univ_two]
  have hF_int : Integrable F (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) :=
    hF_prod ▸ Integrable.fintype_prod fun _ ↦ hind1_int
  have hlaw := isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)
  refine ⟨(volume : Measure ℝ).poissonLaw, hlaw,
    hlaw.integrable_factorialIntegral 2 hF_m hF_int, ?_⟩
  change ∫ ω, factorialIntegral 2 (id ω) F ∂(volume : Measure ℝ).poissonLaw = 1
  rw [hlaw.integral_factorialIntegral 2 hF_m hF_int, hF_prod]
  change (∫ z : Fin 2 → ℝ, ∏ i, ind1 (z i)) = 1
  rw [integral_fintype_prod_volume_eq_pow ind1]
  have h1 : ∫ x : ℝ, ind1 x = 1 := by
    dsimp [ind1]
    rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le zero_le_one, sub_zero]
  rw [h1, one_pow]

/-- Hypothesis-sharpness witness on `ℝ`: without `[NullSingletonClass Λ]`, the atomic Poisson
random measure `k ↦ k • Measure.dirac 0` under `poissonMeasure 1` has sigma-finite intensity
`Measure.dirac 0`, yet its bivariate factorial moment of `1` vanishes (`0`) whereas the product
intensity `Measure.pi (fun _ : Fin 2 ↦ Measure.dirac 0)` assigns mass `1`. -/
theorem lintegral_factorialLIntegral_smul_dirac_ne_pi_real :
    IsPoissonRandomMeasure (poissonMeasure 1)
        (fun k : ℕ ↦ (k : ℝ≥0∞) • Measure.dirac (0 : ℝ)) (Measure.dirac (0 : ℝ)) ∧
      ∫⁻ k : ℕ, factorialLIntegral 2 ((k : ℝ≥0∞) • Measure.dirac (0 : ℝ)) (fun _ ↦ 1)
          ∂poissonMeasure 1 = 0 ∧
      ∫⁻ _ : Fin 2 → ℝ, (1 : ℝ≥0∞) ∂(Measure.pi fun _ : Fin 2 ↦ Measure.dirac (0 : ℝ)) = 1 := by
  refine ⟨by simpa using isPoissonRandomMeasure_smul_dirac 1 (0 : ℝ), ?_, by simp⟩
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun k ↦ ?_)
  dsimp only
  rw [factorialLIntegral_two, lintegral_smul_measure, lintegral_dirac]
  have hrest : ((k : ℝ≥0∞) • Measure.dirac (0 : ℝ)).restrict {(0 : ℝ)}ᶜ = 0 := by
    ext A hA
    rw [Measure.restrict_apply hA, smul_apply,
      Measure.dirac_apply' _ (hA.inter (measurableSet_singleton (0 : ℝ)).compl)]
    simp
  rw [hrest, lintegral_zero_measure, smul_zero]
  rfl

end Witnesses

end TauCeti.Probability

