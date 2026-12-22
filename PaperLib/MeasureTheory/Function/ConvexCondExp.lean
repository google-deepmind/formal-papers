module

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.MeasureTheory.Function.ConditionalExpectation.WithDensity

/-!
# Convex Membership and Equivalent-Measure Conditional Expectation Bridges

This module removes closedness assumptions from expectation and conditional-expectation
membership in finite-dimensional real normed spaces, and establishes Radon--Nikodym and Bayes
comparison principles for conditional expectations under mutually equivalent bounded-ratio measures.

1. **Unclosed finite-dimensional convex expectation membership**:
   `Convex.integral_mem_of_isProbabilityMeasure` shows that if `ν` is a probability measure on `Ω`
   and `f : Ω → E` is `ν`-integrable into a finite-dimensional real normed space `E` with
   `f ω ∈ S` `ν`-almost everywhere for an arbitrary (not necessarily closed or measurable) convex
   set `S : Set E`, then `∫ ω, f ω ∂ν ∈ S`. The proof proceeds by strong induction on
   `Module.finrank ℝ E`: if `affineSpan ℝ S ≠ ⊤`, shifting by a point of `S` reduces to
   `vectorSpan ℝ S`; if `affineSpan ℝ S = ⊤`, then `interior S` is nonempty with
   `closure (interior S) = closure S`, and if `x₀ := ∫ f ∂ν ∉ S`, Hahn--Banach separation yields a
   nonzero continuous linear functional supporting `S` at `x₀`, forcing `f - x₀` into `ker L` a.e.
   and reducing dimension.

2. **Finite-dimensional conditional expectation membership without closedness**:
   Via regular conditional distributions (`ProbabilityTheory.condDistrib`) and
   `Convex.integral_mem_of_isProbabilityMeasure`, `Convex.condExp_mem_of_nullMeasurableSet`,
   `Convex.condExp_mem_of_finiteDimensional`, `Convex.condExp_mem_of_isOpen`, and the
   unconstrained 1D theorem `Convex.condExp_mem_real` establish `∀ᵐ ω ∂μ, μ[f | m] ω ∈ S`
   for `σ`-finite sub-`σ`-algebras `m ≤ m₀` whenever `S` is Borel/null-measurable (in `ℝ`, every
   convex set is order-connected and hence Borel).

3. **Radon--Nikodym bounds and Bayes' formula under bounded density ratios**:
   When `c₁ • μ ≤ ν` (`0 < c₁`) and `ν ≤ c₂ • μ` on a finite measure space, `μ` and `ν` are
   mutually absolutely continuous (`MeasureTheory.Measure.absolutelyContinuous_of_pos_smul_le`),
   the Radon--Nikodym derivative `(ν.rnDeriv μ ω).toReal` and its conditional expectation lie
   `μ`-a.e. in `[c₁, c₂]` (`MeasureTheory.Measure.toReal_rnDeriv_ae_mem_Icc`,
   `MeasureTheory.condExp_toReal_rnDeriv_ae_mem_Icc`), and Bayes' formula holds `μ`-a.e.
   (`MeasureTheory.condExp_pos_smul_ae_eq_of_le_smul`), yielding sharp two-sided scaling bounds
   for nonnegative conditional expectations (`MeasureTheory.condExp_smul_ae_le_of_le_smul`,
   `MeasureTheory.le_condExp_smul_ae_of_le_smul`).

4. **Cone invariance and equivalent-measure convex/cone bridges**:
   `ProperCone.condExp_mem` (arbitrary Banach spaces),
   `PointedCone.condExp_mem_of_nullMeasurableSet`, and
   `PointedCone.condExp_mem_of_finiteDimensional` propagate pointed-cone membership under
   conditional expectation; `ProperCone.condExp_smul_mem_of_le_smul` and
   `PointedCone.condExp_smul_mem_of_le_smul` prove bidirectional cone comparison
   `(c₁ / c₂) • μ[f | m] ≤_C ν[f | m] ≤_C (c₂ / c₁) • μ[f | m]` a.e.; and
   `Convex.ae_condExp_mem_of_measure_equiv`, `Convex.ae_condExp_mem_of_le_smul`, and
   `Convex.ae_condExp_mem_real_of_le_smul` transport convex membership across equivalent measures.

5. **Filtration inclusions and `L¹` bounded-ratio conditional expectation operators**:
   `MeasureTheory.mem_lpMeas_const`, `MeasureTheory.lpMeasConst`, `MeasureTheory.lpMeasIncl`,
   and `MeasureTheory.condExpLpEquivCLM` package constant functions, isometric inclusions
   `lpMeas E ℝ m₁ p μ →L[ℝ] lpMeas E ℝ m₂ p μ`, and the continuous linear operator
   `Lp E 1 P →L[ℝ] lpMeas E ℝ m₀ 1 P` sending `X` to `Q[X | m₀]` under `c₁ • P ≤ Q ≤ c₂ • P`
   (`0 < c₁`), with operator norm at most `c₂ / c₁`, constant preservation, tower property, and
   cone invariance.

## Main declarations

* `Convex.integral_mem_of_isProbabilityMeasure`
* `Convex.average_mem_of_finiteDimensional`
* `Convex.condExp_mem_of_nullMeasurableSet`
* `Convex.condExp_mem_of_finiteDimensional`
* `Convex.condExp_mem_of_isOpen`
* `Convex.condExp_mem_real`
* `MeasureTheory.Measure.absolutelyContinuous_of_pos_smul_le`
* `MeasureTheory.Measure.rnDeriv_ae_le_of_le_smul`
* `MeasureTheory.Measure.smul_le_rnDeriv_ae_of_le`
* `MeasureTheory.Measure.toReal_rnDeriv_ae_mem_Icc`
* `MeasureTheory.condExp_toReal_rnDeriv_ae_mem_Icc`
* `MeasureTheory.condExp_pos_smul_ae_eq_of_le_smul`
* `MeasureTheory.condExp_smul_ae_le_of_le_smul`
* `MeasureTheory.le_condExp_smul_ae_of_le_smul`
* `ProperCone.condExp_mem`
* `PointedCone.condExp_mem_of_nullMeasurableSet`
* `PointedCone.condExp_mem_of_finiteDimensional`
* `ProperCone.condExp_smul_mem_of_le_smul`
* `PointedCone.condExp_smul_mem_of_le_smul`
* `Convex.ae_condExp_mem_of_measure_equiv`
* `Convex.ae_condExp_mem_of_le_smul`
* `Convex.ae_condExp_mem_real_of_le_smul`
* `MeasureTheory.mem_lpMeas_const`
* `MeasureTheory.lpMeasConst`
* `MeasureTheory.lpMeasConst_def`
* `MeasureTheory.lpMeasIncl`
* `MeasureTheory.lpMeasIncl_def`
* `MeasureTheory.condExpLpEquivCLM`

## References

* Igor Cialenco, Gabriela Kováčová, *Vector-valued robust stochastic control*, arXiv:2407.00266
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section UnclosedIntegral

private lemma integrable_to_submodule_of_ae_mem {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ν : Measure Ω}
    (V : Submodule ℝ E) {g : Ω → E} (hg_int : Integrable g ν) (hgV : ∀ᵐ ω ∂ν, g ω ∈ V) :
    ∃ gV : Ω → V, Integrable gV ν ∧ (V.subtypeL ∘ gV =ᵐ[ν] g) := by
  classical
  borelize E
  let gV : Ω → V := fun ω ↦ if h : g ω ∈ V then ⟨g ω, h⟩ else 0
  have hV_closed : IsClosed (V : Set E) := V.isClosed_of_finiteDimensional
  have hV_meas : MeasurableSet (V : Set E) := hV_closed.measurableSet
  have haesm : AEStronglyMeasurable gV ν := by
    obtain ⟨g₀, hg₀_sm, hg₀_range, hg₀_ae⟩ :=
      hg_int.1.exists_stronglyMeasurable_range_subset hV_meas ⟨0, V.zero_mem⟩ hgV
    refine ⟨codRestrict g₀ V hg₀_range, ?_, ?_⟩
    · exact (hg₀_sm.measurable.codRestrict hg₀_range).stronglyMeasurable
    · filter_upwards [hg₀_ae, hgV] with ω hω₁ hω₂
      simp only [gV, codRestrict]
      split_ifs
      exact Subtype.ext hω₁
  have hgV_int : Integrable gV ν := by
    refine hg_int.norm.mono' haesm ?_
    filter_upwards with ω
    by_cases hω : g ω ∈ V
    · simp [gV, hω]
    · simp [gV, hω]
  have hcomp : V.subtypeL ∘ gV =ᵐ[ν] g := by
    filter_upwards [hgV] with ω hω
    simp [gV, hω]
  exact ⟨gV, hgV_int, hcomp⟩

private lemma integral_mem_of_isProbabilityMeasure_aux (n : ℕ) :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E ≤ n →
        ∀ {Ω : Type*} {_mΩ : MeasurableSpace Ω} {ν : Measure Ω} [IsProbabilityMeasure ν]
          {S : Set E}, Convex ℝ S →
            ∀ {f : Ω → E}, Integrable f ν → (∀ᵐ ω ∂ν, f ω ∈ S) →
              (∫ ω, f ω ∂ν) ∈ S := by
  induction n with
  | zero =>
    intro E _ _ _ hfin Ω mΩ ν _ S _ f _ hf
    have hfin0 : Module.finrank ℝ E = 0 := Nat.le_zero.mp hfin
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hfin0
    obtain ⟨ω₀, hω₀⟩ := hf.exists
    rwa [Subsingleton.elim (∫ ω, f ω ∂ν) (f ω₀)]
  | succ n ih =>
    intro E _ _ _ hfin Ω mΩ ν _ S hS f hf_int hf
    rcases le_or_gt (Module.finrank ℝ E) n with hle | hgt
    · exact ih hle hS hf_int hf
    have hdim : Module.finrank ℝ E = n + 1 := Nat.le_antisymm hfin hgt
    have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    set x₀ : E := ∫ ω, f ω ∂ν
    by_cases hx₀ : x₀ ∈ S
    · exact hx₀
    obtain ⟨ω₀, hω₀⟩ := hf.exists
    set s₀ : E := f ω₀
    have hs₀ : s₀ ∈ S := hω₀
    by_cases hspan : affineSpan ℝ S = ⊤
    · have hint_ne : (interior S).Nonempty :=
        hS.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
      have hx₀_not_int : x₀ ∉ interior S := fun h ↦ hx₀ (interior_subset h)
      obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hS.interior isOpen_interior hx₀_not_int
      have hL_ne : L ≠ 0 := by
        intro hzero
        obtain ⟨y, hy⟩ := hint_ne
        have hy_lt := hL y hy
        simp [hzero] at hy_lt
      have hL_le : ∀ y ∈ S, L x₀ ≤ L y := by
        intro y hy
        have hcl : closure (interior S) = closure S :=
          hS.closure_interior_eq_closure_of_nonempty_interior hint_ne
        have hy_cl : y ∈ closure (interior S) := hcl ▸ subset_closure hy
        have hclosed : IsClosed {z : E | L x₀ ≤ L z} := isClosed_Ici.preimage L.continuous
        exact closure_minimal (fun z hz ↦ (hL z hz).le) hclosed hy_cl
      have hdiff_nonneg : 0 ≤ᵐ[ν] fun ω ↦ L (f ω) - L x₀ := by
        filter_upwards [hf] with ω hω
        exact sub_nonneg.mpr (hL_le (f ω) hω)
      have hdiff_int : Integrable (fun ω ↦ L (f ω) - L x₀) ν :=
        (L.integrable_comp hf_int).sub (integrable_const (L x₀))
      have hdiff_integral : ∫ ω, (L (f ω) - L x₀) ∂ν = 0 := by
        rw [integral_sub (L.integrable_comp hf_int) (integrable_const (L x₀)),
          L.integral_comp_comm hf_int, integral_const, probReal_univ, one_smul, sub_self]
      have hdiff_ae_zero : (fun ω ↦ L (f ω) - L x₀) =ᵐ[ν] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp hdiff_integral
      set K : Submodule ℝ E := LinearMap.ker (L : E →ₗ[ℝ] ℝ)
      have hK_ne_top : K ≠ ⊤ := by
        intro htop
        apply hL_ne
        ext x
        have hx : x ∈ K := htop ▸ Submodule.mem_top
        simpa [K] using hx
      have hK_fin : Module.finrank ℝ K ≤ n := by
        have hlt := Submodule.finrank_lt hK_ne_top
        omega
      have hg_int : Integrable (fun ω ↦ f ω - x₀) ν := hf_int.sub (integrable_const x₀)
      have hgK : ∀ᵐ ω ∂ν, f ω - x₀ ∈ K := by
        filter_upwards [hdiff_ae_zero] with ω hω
        have hsub : L (f ω) - L x₀ = 0 := hω
        change L (f ω - x₀) = 0
        rw [map_sub, hsub]
      obtain ⟨gK, hgK_int, hgK_comp⟩ := integrable_to_submodule_of_ae_mem K hg_int hgK
      set SK : Set K := {u : K | x₀ + (u : E) ∈ S}
      have hSK : Convex ℝ SK := by
        intro u₁ hu₁ u₂ hu₂ a b ha hb hab
        have hmem := hS hu₁ hu₂ ha hb hab
        have hcomb : a • (x₀ + (u₁ : E)) + b • (x₀ + (u₂ : E)) =
            x₀ + ((a • u₁ + b • u₂ : K) : E) := by
          simp only [smul_add, Submodule.coe_add, Submodule.coe_smul]
          calc a • x₀ + a • (u₁ : E) + (b • x₀ + b • (u₂ : E))
              = (a + b) • x₀ + (a • (u₁ : E) + b • (u₂ : E)) := by
                  rw [add_smul]; abel
            _ = x₀ + (a • (u₁ : E) + b • (u₂ : E)) := by rw [hab, one_smul]
        change x₀ + ((a • u₁ + b • u₂ : K) : E) ∈ S
        rw [← hcomb]
        exact hmem
      have hgK_mem : ∀ᵐ ω ∂ν, gK ω ∈ SK := by
        filter_upwards [hf, hgK_comp] with ω hω₁ hω₂
        have hcomp : (gK ω : E) = f ω - x₀ := hω₂
        change x₀ + (gK ω : E) ∈ S
        simpa [hcomp, add_sub_cancel] using hω₁
      have h_int_mem : (∫ ω, gK ω ∂ν) ∈ SK := ih hK_fin hSK hgK_int hgK_mem
      have h_int_K : K.subtypeL (∫ ω, gK ω ∂ν) = 0 := by
        have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
        rw [← K.subtypeL.integral_comp_comm hgK_int]
        change ∫ ω, (K.subtypeL ∘ gK) ω ∂ν = 0
        rw [integral_congr_ae hgK_comp, integral_sub hf_int (integrable_const x₀),
          integral_const, probReal_univ, one_smul, sub_self]
      have h_int_zero : ∫ ω, gK ω ∂ν = 0 := Subtype.ext h_int_K
      have h0_mem : (0 : K) ∈ SK := h_int_zero ▸ h_int_mem
      have hx₀_mem : x₀ ∈ S := by simpa [SK] using h0_mem
      exact absurd hx₀_mem hx₀
    · set V : Submodule ℝ E := vectorSpan ℝ S
      have hV_ne_top : V ≠ ⊤ := by
        intro htop
        apply hspan
        rw [eq_top_iff]
        intro x _
        have hxV : x - s₀ ∈ V := htop ▸ Submodule.mem_top
        have hx_dir : x - s₀ ∈ (affineSpan ℝ S).direction := by
          simpa [V, direction_affineSpan] using hxV
        have hs₀_aff : s₀ ∈ affineSpan ℝ S := subset_affineSpan ℝ S hs₀
        simpa [vadd_eq_add, sub_add_cancel] using
          AffineSubspace.vadd_mem_of_mem_direction hx_dir hs₀_aff
      have hV_fin : Module.finrank ℝ V ≤ n := by
        have hlt := Submodule.finrank_lt hV_ne_top
        omega
      have hg_int : Integrable (fun ω ↦ f ω - s₀) ν := hf_int.sub (integrable_const s₀)
      have hgV : ∀ᵐ ω ∂ν, f ω - s₀ ∈ V := by
        filter_upwards [hf] with ω hω
        exact vsub_mem_vectorSpan ℝ hω hs₀
      obtain ⟨gV, hgV_int, hgV_comp⟩ := integrable_to_submodule_of_ae_mem V hg_int hgV
      set SV : Set V := {u : V | s₀ + (u : E) ∈ S}
      have hSV : Convex ℝ SV := by
        intro u₁ hu₁ u₂ hu₂ a b ha hb hab
        have hmem := hS hu₁ hu₂ ha hb hab
        have hcomb : a • (s₀ + (u₁ : E)) + b • (s₀ + (u₂ : E)) =
            s₀ + ((a • u₁ + b • u₂ : V) : E) := by
          simp only [smul_add, Submodule.coe_add, Submodule.coe_smul]
          calc a • s₀ + a • (u₁ : E) + (b • s₀ + b • (u₂ : E))
              = (a + b) • s₀ + (a • (u₁ : E) + b • (u₂ : E)) := by
                  rw [add_smul]; abel
            _ = s₀ + (a • (u₁ : E) + b • (u₂ : E)) := by rw [hab, one_smul]
        change s₀ + ((a • u₁ + b • u₂ : V) : E) ∈ S
        rw [← hcomb]
        exact hmem
      have hgV_mem : ∀ᵐ ω ∂ν, gV ω ∈ SV := by
        filter_upwards [hf, hgV_comp] with ω hω₁ hω₂
        have hcomp : (gV ω : E) = f ω - s₀ := hω₂
        change s₀ + (gV ω : E) ∈ S
        simpa [hcomp, add_sub_cancel] using hω₁
      have h_int_mem : (∫ ω, gV ω ∂ν) ∈ SV := ih hV_fin hSV hgV_int hgV_mem
      have h_int_V : V.subtypeL (∫ ω, gV ω ∂ν) = x₀ - s₀ := by
        have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
        rw [← V.subtypeL.integral_comp_comm hgV_int]
        change ∫ ω, (V.subtypeL ∘ gV) ω ∂ν = x₀ - s₀
        rw [integral_congr_ae hgV_comp, integral_sub hf_int (integrable_const s₀),
          integral_const, probReal_univ, one_smul]
      have hx₀_eq : s₀ + ((∫ ω, gV ω ∂ν : V) : E) = x₀ := by
        have : ((∫ ω, gV ω ∂ν : V) : E) = x₀ - s₀ := h_int_V
        rw [this, add_sub_cancel]
      change s₀ + ((∫ ω, gV ω ∂ν : V) : E) ∈ S at h_int_mem
      rwa [hx₀_eq] at h_int_mem

/-- In a finite-dimensional real normed space `E`, the Bochner integral of an integrable
function `f` with respect to a probability measure `ν` belongs to any convex set `S`
containing `f ω` almost everywhere, with no closedness or measurability assumption on `S`. -/
theorem Convex.integral_mem_of_isProbabilityMeasure {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {S : Set E} (hS : Convex ℝ S) {f : Ω → E}
    (hf_int : Integrable f ν) (hf : ∀ᵐ ω ∂ν, f ω ∈ S) : (∫ ω, f ω ∂ν) ∈ S :=
  integral_mem_of_isProbabilityMeasure_aux (Module.finrank ℝ E) le_rfl hS hf_int hf

/-- In a finite-dimensional real normed space `E`, the average value `⨍ ω, f ω ∂μ` of an
integrable function `f` with respect to a nonzero finite measure `μ` belongs to any convex set `S`
containing `f ω` almost everywhere, with no closedness or measurability assumption on `S`. -/
theorem Convex.average_mem_of_finiteDimensional {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NeZero μ] {S : Set E} (hS : Convex ℝ S) {f : Ω → E}
    (hf_int : Integrable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ S) : (⨍ ω, f ω ∂μ) ∈ S :=
  hS.integral_mem_of_isProbabilityMeasure hf_int.to_average
    (Measure.smul_absolutelyContinuous.ae_le hf)

end UnclosedIntegral

section FiniteDimensionalCondExp

private lemma condExp_comap_mem_of_isFiniteMeasure {Ω β E : Type*}
    {mΩ : MeasurableSpace Ω} {mβ : MeasurableSpace β} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → β} (hX : Measurable X) {S B : Set E} (hS : Convex ℝ S)
    (hBm : MeasurableSet B) (hBS : B ⊆ S) {f : Ω → E} (hf_int : Integrable f μ)
    (hf : ∀ᵐ ω ∂μ, f ω ∈ B) : ∀ᵐ ω ∂μ, μ[f | mβ.comap X] ω ∈ S := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hf_meas : AEMeasurable f μ := hf_int.1.aemeasurable
  have hce : μ[f | mβ.comap X] =ᵐ[μ] fun ω ↦ ∫ y : E, y ∂(condDistrib f X μ (X ω)) :=
    condExp_ae_eq_integral_condDistrib' hX hf_int
  have h_ae_int : ∀ᵐ ω ∂μ, Integrable (fun y : E ↦ y) (condDistrib f X μ (X ω)) := by
    have hmap : Integrable (Prod.snd : β × E → E) (μ.map fun ω ↦ (X ω, f ω)) := by
      rw [integrable_map_measure]
      · exact hf_int
      · exact measurable_snd.stronglyMeasurable.aestronglyMeasurable
      · exact hX.aemeasurable.prodMk hf_meas
    exact Integrable.condDistrib_ae hX.aemeasurable hf_meas hmap
  have h_lint : ∫⁻ ω, condDistrib f X μ (X ω) Bᶜ ∂μ = 0 := by
    have hset := setLIntegral_preimage_condDistrib (Y := f) hX hf_meas hBm.compl
      MeasurableSet.univ
    simp only [Set.preimage_univ, Set.univ_inter] at hset
    rw [setLIntegral_univ] at hset
    rw [hset]
    exact ae_iff.mp hf
  have h_ae_null : ∀ᵐ ω ∂μ, condDistrib f X μ (X ω) Bᶜ = 0 := by
    refine (lintegral_eq_zero_iff ?_).mp h_lint
    exact (Kernel.measurable_coe _ hBm.compl).comp hX
  filter_upwards [hce, h_ae_int, h_ae_null] with ω hceω hintω hnullω
  rw [hceω]
  have hyS : ∀ᵐ y ∂(condDistrib f X μ (X ω)), y ∈ S :=
    (ae_iff.mpr hnullω).mono fun _ hyB ↦ hBS hyB
  exact hS.integral_mem_of_isProbabilityMeasure hintω hyS

/-- In a finite-dimensional real normed space `E`, if `f` is integrable and takes values almost
everywhere in a convex set `S` that is null-measurable for `μ.map f`, then `μ[f | m] ω ∈ S`
almost everywhere. -/
theorem Convex.condExp_mem_of_nullMeasurableSet {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} (hm : m ≤ m₀)
    [SigmaFinite (μ.trim hm)] {S : Set E} (hS : Convex ℝ S) {f : Ω → E}
    (hf_int : Integrable f μ) (hSm : NullMeasurableSet S (μ.map f))
    (hf : ∀ᵐ ω ∂μ, f ω ∈ S) : ∀ᵐ ω ∂μ, μ[f | m] ω ∈ S := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨B, hB_meas, hSB⟩ := hSm
  have h_null : (μ.map f) (B \ S) = 0 := (ae_eq_set.mp hSB).2
  obtain ⟨N, hSN, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null h_null
  set B' : Set E := B \ N
  have hB'_meas : MeasurableSet B' := hB_meas.diff hN_meas
  have hB'_sub : B' ⊆ S := fun x hx ↦ by
    by_contra hxS
    exact hx.2 (hSN ⟨hx.1, hxS⟩)
  have hfB' : ∀ᵐ ω ∂μ, f ω ∈ B' := by
    have h_fN : μ (f ⁻¹' N) = 0 := by
      have hmap : (μ.map f) N = μ (f ⁻¹' N) := by
        obtain ⟨f₀, hf₀_m, hf₀_ae⟩ := hf_int.1.aemeasurable
        rw [Measure.map_congr hf₀_ae, Measure.map_apply hf₀_m hN_meas]
        exact measure_congr (hf₀_ae.symm.preimage N)
      rwa [hmap] at hN_zero
    have h_fB : ∀ᵐ ω ∂μ, f ω ∈ B := by
      have h_SB_null : (μ.map f) (S \ B) = 0 := (ae_eq_set.mp hSB).1
      obtain ⟨M, hSM, hM_meas, hM_zero⟩ := exists_measurable_superset_of_null h_SB_null
      have h_fM : μ (f ⁻¹' M) = 0 := by
        obtain ⟨f₀, hf₀_m, hf₀_ae⟩ := hf_int.1.aemeasurable
        have hmap : (μ.map f) M = μ (f ⁻¹' M) := by
          rw [Measure.map_congr hf₀_ae, Measure.map_apply hf₀_m hM_meas]
          exact measure_congr (hf₀_ae.symm.preimage M)
        rwa [hmap] at hM_zero
      have h_not_fM : ∀ᵐ ω ∂μ, f ω ∉ M := by
        rw [ae_iff]
        exact measure_mono_null (fun _ h ↦ by simpa using h) h_fM
      filter_upwards [hf, h_not_fM] with ω hωS hωM
      by_contra hωB
      exact hωM (hSM ⟨hωS, hωB⟩)
    have h_not_fN : ∀ᵐ ω ∂μ, f ω ∉ N := by
      rw [ae_iff]
      exact measure_mono_null (fun _ h ↦ by simpa using h) h_fN
    filter_upwards [h_fB, h_not_fN] with ω hωB hωN
    exact ⟨hωB, hωN⟩
  apply (isCountablySpanning_spanningSets (μ.trim hm)).null_of_forall_restrict_null
  · rintro - ⟨n, rfl⟩
    exact hm _ (measurableSet_spanningSets (μ.trim hm) n)
  · rintro - ⟨n, rfl⟩
    have h1 := condExp_restrict_ae_eq_restrict hm (measurableSet_spanningSets (μ.trim hm) n)
      hf_int
    have hfin_r : IsFiniteMeasure (μ.restrict (spanningSets (μ.trim hm) n)) :=
      isFiniteMeasure_restrict.2
        ((le_trim hm).trans_lt (measure_spanningSets_lt_top (μ.trim hm) n)).ne
    have hid_meas : @Measurable Ω Ω m₀ m id := fun _ hs ↦ hm _ hs
    have h2 := condExp_comap_mem_of_isFiniteMeasure (mΩ := m₀) (mβ := m)
      (μ := μ.restrict (spanningSets (μ.trim hm) n)) hid_meas hS hB'_meas hB'_sub
      hf_int.restrict (ae_restrict_of_ae hfB')
    have h2' : ∀ᵐ ω ∂μ.restrict (spanningSets (μ.trim hm) n),
        (μ.restrict (spanningSets (μ.trim hm) n))[f | m] ω ∈ S := by
      simpa only [MeasurableSpace.comap_id] using h2
    have h1' : ∀ᵐ ω ∂μ.restrict (spanningSets (μ.trim hm) n),
        (μ.restrict (spanningSets (μ.trim hm) n))[f | m] ω = μ[f | m] ω := h1
    change μ.restrict (spanningSets (μ.trim hm) n) {ω | μ[f | m] ω ∈ S}ᶜ = 0
    rw [Set.compl_ofPred, ← ae_iff]
    filter_upwards [h1', h2'] with ω hω₁ hω₂
    rwa [← hω₁]

/-- In a finite-dimensional real normed space `E`, if `f` is integrable and takes values almost
everywhere in a measurable convex set `S`, then `μ[f | m] ω ∈ S` almost everywhere. -/
theorem Convex.condExp_mem_of_finiteDimensional {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} (hm : m ≤ m₀)
    [SigmaFinite (μ.trim hm)] {S : Set E} (hS : Convex ℝ S) (hSm : MeasurableSet S)
    {f : Ω → E} (hf_int : Integrable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ S) :
    ∀ᵐ ω ∂μ, μ[f | m] ω ∈ S :=
  hS.condExp_mem_of_nullMeasurableSet hm hf_int hSm.nullMeasurableSet hf

/-- In a finite-dimensional real normed space `E`, if `f` is integrable and takes values almost
everywhere in an open convex set `S`, then `μ[f | m] ω ∈ S` almost everywhere. -/
theorem Convex.condExp_mem_of_isOpen {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure Ω}
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] {S : Set E} (hS : Convex ℝ S) (hSo : IsOpen S)
    {f : Ω → E} (hf_int : Integrable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ S) :
    ∀ᵐ ω ∂μ, μ[f | m] ω ∈ S := by
  borelize E
  exact hS.condExp_mem_of_finiteDimensional hm hSo.measurableSet hf_int hf

/-- In `ℝ`, every convex set is order-connected and hence Borel measurable, so if `f : Ω → ℝ` is
integrable and `f ω ∈ S` almost everywhere for any convex set `S : Set ℝ`, then
`μ[f | m] ω ∈ S` almost everywhere. -/
theorem Convex.condExp_mem_real {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] {S : Set ℝ} (hS : Convex ℝ S) {f : Ω → ℝ}
    (hf_int : Integrable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ S) : ∀ᵐ ω ∂μ, μ[f | m] ω ∈ S :=
  hS.condExp_mem_of_finiteDimensional hm hS.ordConnected.measurableSet hf_int hf

end FiniteDimensionalCondExp

section RadonNikodymAndBayes

namespace MeasureTheory

namespace Measure

/-- If `c • μ ≤ ν` with `0 < c`, then `μ` is absolutely continuous with respect to `ν`. -/
theorem absolutelyContinuous_of_pos_smul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ ν : Measure Ω} {c : ℝ≥0} (hc : 0 < c) (h : c • μ ≤ ν) : μ ≪ ν :=
  (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.mpr hc.ne')).trans
    (Measure.absolutelyContinuous_of_le h)

/-- If `ν ≤ c • μ` on a `σ`-finite measure space `μ`, then `ν.rnDeriv μ ≤ c` `μ`-a.e. -/
theorem rnDeriv_ae_le_of_le_smul {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω}
    [SigmaFinite μ] {c : ℝ≥0} (h : ν ≤ c • μ) :
    ν.rnDeriv μ ≤ᵐ[μ] fun _ ↦ (c : ℝ≥0∞) := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv ν μ)
    fun s _ _ ↦ ?_
  calc ∫⁻ ω in s, ν.rnDeriv μ ω ∂μ
      ≤ ν s := Measure.setLIntegral_rnDeriv_le s
    _ ≤ (c • μ) s := h s
    _ = (c : ℝ≥0∞) * μ s := by simp [smul_apply]
    _ = ∫⁻ _ in s, (c : ℝ≥0∞) ∂μ := by simp

/-- If `ν ≪ μ` and `c • μ ≤ ν` on `σ`-finite `μ`, then `c ≤ ν.rnDeriv μ` `μ`-a.e. -/
theorem smul_le_rnDeriv_ae_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω}
    [SigmaFinite μ] [ν.HaveLebesgueDecomposition μ] (hνμ : ν ≪ μ) {c : ℝ≥0}
    (h : c • μ ≤ ν) : (fun _ ↦ (c : ℝ≥0∞)) ≤ᵐ[μ] ν.rnDeriv μ := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun s _ _ ↦ ?_
  calc ∫⁻ _ in s, (c : ℝ≥0∞) ∂μ
      = (c : ℝ≥0∞) * μ s := by simp
    _ = (c • μ) s := by simp [smul_apply]
    _ ≤ ν s := h s
    _ = ∫⁻ ω in s, ν.rnDeriv μ ω ∂μ := (Measure.setLIntegral_rnDeriv hνμ s).symm

/-- Under two-sided bounds `c₁ • μ ≤ ν` and `ν ≤ c₂ • μ` on a finite measure space `μ`,
the real Radon--Nikodym density `(ν.rnDeriv μ ω).toReal` lies in `[c₁, c₂]` `μ`-a.e. -/
theorem toReal_rnDeriv_ae_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω}
    [IsFiniteMeasure μ] {c₁ c₂ : ℝ≥0} (h₁ : c₁ • μ ≤ ν) (h₂ : ν ≤ c₂ • μ) :
    ∀ᵐ ω ∂μ, (ν.rnDeriv μ ω).toReal ∈ Set.Icc (c₁ : ℝ) (c₂ : ℝ) := by
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_of_le (c₂ • μ) h₂
  have hνμ : ν ≪ μ :=
    Measure.absolutelyContinuous_of_le_smul (c := (c₂ : ℝ≥0∞)) (by simpa using h₂)
  have hle := Measure.rnDeriv_ae_le_of_le_smul h₂
  have hge := Measure.smul_le_rnDeriv_ae_of_le hνμ h₁
  filter_upwards [hle, hge, Measure.rnDeriv_lt_top ν μ] with ω hω_le hω_ge hω_top
  refine ⟨?_, ?_⟩
  · simpa [ENNReal.coe_toReal] using ENNReal.toReal_mono hω_top.ne hω_ge
  · simpa [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hω_le

end Measure

/-- Under `c₁ • μ ≤ ν` and `ν ≤ c₂ • μ` on a finite measure space `μ`, the conditional density
`μ[fun ω ↦ (ν.rnDeriv μ ω).toReal | m]` lies in `[c₁, c₂]` `μ`-a.e. -/
theorem condExp_toReal_rnDeriv_ae_mem_Icc {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ ν : Measure Ω} (hm : m ≤ m₀) [IsFiniteMeasure μ] {c₁ c₂ : ℝ≥0}
    (h₁ : c₁ • μ ≤ ν) (h₂ : ν ≤ c₂ • μ) :
    ∀ᵐ ω ∂μ, μ[fun y ↦ (ν.rnDeriv μ y).toReal | m] ω ∈ Set.Icc (c₁ : ℝ) (c₂ : ℝ) := by
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_of_le (c₂ • μ) h₂
  exact (convex_Icc (c₁ : ℝ) c₂).condExp_mem hm (Measure.integrable_toReal_rnDeriv)
    isClosed_Icc (Measure.toReal_rnDeriv_ae_mem_Icc h₁ h₂)

private lemma integrable_toReal_rnDeriv_smul_of_le_smul {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ ν : Measure Ω} [IsFiniteMeasure μ] {c₂ : ℝ≥0}
    (h₂ : ν ≤ c₂ • μ) {f : Ω → E} (hf : Integrable f μ) :
    Integrable (fun ω ↦ (ν.rnDeriv μ ω).toReal • f ω) μ := by
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_of_le (c₂ • μ) h₂
  have haesm : AEStronglyMeasurable (fun ω ↦ (ν.rnDeriv μ ω).toReal • f ω) μ :=
    (Measure.measurable_rnDeriv ν μ).ennreal_toReal.aestronglyMeasurable.smul hf.1
  refine (hf.norm.const_mul (c₂ : ℝ)).mono' haesm ?_
  filter_upwards [Measure.rnDeriv_ae_le_of_le_smul h₂] with ω hω
  rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_right
    (by simpa [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hω)
    (norm_nonneg _)

/-- **Bayes' formula under bounded-ratio equivalence.** When `c₁ • μ ≤ ν` (`0 < c₁`) and
`ν ≤ c₂ • μ` on a finite measure space `μ`, `ν[f | m]` equals `μ`-a.e. the ratio of the
density-weighted conditional expectation `μ[(ν.rnDeriv μ).toReal • f | m]` to the conditional
density `μ[(ν.rnDeriv μ).toReal | m]`. -/
theorem condExp_pos_smul_ae_eq_of_le_smul {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ ν : Measure Ω}
    (hm : m ≤ m₀) [IsFiniteMeasure μ] {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁)
    (h₁ : c₁ • μ ≤ ν) (h₂ : ν ≤ c₂ • μ) {f : Ω → E} (hf : Integrable f μ) :
    ν[f | m] =ᵐ[μ] fun ω ↦ (μ[fun y ↦ (ν.rnDeriv μ y).toReal | m] ω)⁻¹ •
      μ[fun y ↦ (ν.rnDeriv μ y).toReal • f y | m] ω := by
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_of_le (c₂ • μ) h₂
  have hνμ : ν ≪ μ :=
    Measure.absolutelyContinuous_of_le_smul (c := (c₂ : ℝ≥0∞)) (by simpa using h₂)
  have hμν : μ ≪ ν := Measure.absolutelyContinuous_of_pos_smul_le hc₁ h₁
  have hwd : μ.withDensity (ν.rnDeriv μ) = ν := Measure.withDensity_rnDeriv_eq ν μ hνμ
  have hf_ν : Integrable f ν :=
    (hf.smul_measure (ENNReal.coe_ne_top : (c₂ : ℝ≥0∞) ≠ ∞)).mono_measure h₂
  have hbayes := condExp_withDensity hm (Measure.measurable_rnDeriv ν μ).aemeasurable
    (μ := μ) (w := ν.rnDeriv μ) (f := f) (hwd.symm ▸ hf_ν)
  rw [hwd] at hbayes
  exact hμν.ae_eq hbayes

/-- Under `c₁ • μ ≤ ν` (`0 < c₁`) and `ν ≤ c₂ • μ`, any `μ`-integrable `f : Ω → ℝ` with
`0 ≤ᵐ[μ] f` satisfies `(c₁ / c₂) • μ[f | m] ≤ᵐ[μ] ν[f | m]`. -/
theorem condExp_smul_ae_le_of_le_smul {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ ν : Measure Ω} (hm : m ≤ m₀) [IsFiniteMeasure μ] {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁)
    (h₁ : c₁ • μ ≤ ν) (h₂ : ν ≤ c₂ • μ) {f : Ω → ℝ} (hf : Integrable f μ)
    (hf0 : 0 ≤ᵐ[μ] f) :
    (fun ω ↦ ((c₁ : ℝ) / (c₂ : ℝ)) * μ[f | m] ω) ≤ᵐ[μ] ν[f | m] := by
  rcases eq_or_ne μ 0 with rfl | hμ0
  · rw [Filter.EventuallyLE, ae_zero]
    exact Filter.eventually_bot
  have hc₁₂ : c₁ ≤ c₂ := by
    have hμ_pos : 0 < μ Set.univ := Measure.measure_univ_pos.mpr hμ0
    have hμ_lt : μ Set.univ < ∞ := measure_lt_top μ Set.univ
    have hle : (c₁ : ℝ≥0∞) * μ Set.univ ≤ (c₂ : ℝ≥0∞) * μ Set.univ := by
      calc (c₁ : ℝ≥0∞) * μ Set.univ = (c₁ • μ) Set.univ := by simp
        _ ≤ ν Set.univ := h₁ Set.univ
        _ ≤ (c₂ • μ) Set.univ := h₂ Set.univ
        _ = (c₂ : ℝ≥0∞) * μ Set.univ := by simp
    exact ENNReal.coe_le_coe.mp ((ENNReal.mul_le_mul_iff_left hμ_pos.ne' hμ_lt.ne).mp hle)
  have hc₂ : (0 : ℝ) < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hbayes := condExp_pos_smul_ae_eq_of_le_smul hm hc₁ h₁ h₂ hf
  have hdens := condExp_toReal_rnDeriv_ae_mem_Icc hm h₁ h₂
  have hwf_int : Integrable (fun y ↦ (ν.rnDeriv μ y).toReal * f y) μ :=
    integrable_toReal_rnDeriv_smul_of_le_smul h₂ hf
  have hmono : μ[fun y ↦ (c₁ : ℝ) * f y | m] ≤ᵐ[μ] μ[fun y ↦ (ν.rnDeriv μ y).toReal * f y | m] := by
    refine condExp_mono (hf.const_mul (c₁ : ℝ)) hwf_int ?_
    filter_upwards [Measure.toReal_rnDeriv_ae_mem_Icc h₁ h₂, hf0] with ω hω hfω
    exact mul_le_mul_of_nonneg_right hω.1 hfω
  have hsmul : μ[fun y ↦ (c₁ : ℝ) * f y | m] =ᵐ[μ] fun ω ↦ (c₁ : ℝ) * μ[f | m] ω :=
    condExp_smul (c₁ : ℝ) f m
  have hf_nn : 0 ≤ᵐ[μ] μ[f | m] := condExp_nonneg hf0
  filter_upwards [hbayes, hdens, hmono, hsmul, hf_nn] with ω hω_b hω_d hω_m hω_s hω_nn
  rw [hω_b, smul_eq_mul, inv_mul_eq_div]
  have hd_pos : 0 < μ[fun y ↦ (ν.rnDeriv μ y).toReal | m] ω := lt_of_lt_of_le hc₁ hω_d.1
  rw [le_div_iff₀ hd_pos]
  calc ((c₁ : ℝ) / (c₂ : ℝ)) * μ[f | m] ω * μ[fun y ↦ (ν.rnDeriv μ y).toReal | m] ω
      ≤ ((c₁ : ℝ) / (c₂ : ℝ)) * μ[f | m] ω * (c₂ : ℝ) := by
        gcongr
        · exact mul_nonneg (div_nonneg c₁.coe_nonneg c₂.coe_nonneg) hω_nn
        · exact hω_d.2
    _ = (c₁ : ℝ) * μ[f | m] ω := by
        field_simp [hc₂.ne']
    _ = μ[fun y ↦ (c₁ : ℝ) * f y | m] ω := hω_s.symm
    _ ≤ μ[fun y ↦ (ν.rnDeriv μ y).toReal * f y | m] ω := hω_m

/-- Under `c₁ • μ ≤ ν` (`0 < c₁`) and `ν ≤ c₂ • μ`, any `μ`-integrable `f : Ω → ℝ` with
`0 ≤ᵐ[μ] f` satisfies `ν[f | m] ≤ᵐ[μ] (c₂ / c₁) • μ[f | m]`. -/
theorem le_condExp_smul_ae_of_le_smul {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ ν : Measure Ω} (hm : m ≤ m₀) [IsFiniteMeasure μ] {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁)
    (h₁ : c₁ • μ ≤ ν) (h₂ : ν ≤ c₂ • μ) {f : Ω → ℝ} (hf : Integrable f μ)
    (hf0 : 0 ≤ᵐ[μ] f) :
    ν[f | m] ≤ᵐ[μ] fun ω ↦ ((c₂ : ℝ) / (c₁ : ℝ)) * μ[f | m] ω := by
  have hbayes := condExp_pos_smul_ae_eq_of_le_smul hm hc₁ h₁ h₂ hf
  have hdens := condExp_toReal_rnDeriv_ae_mem_Icc hm h₁ h₂
  have hwf_int : Integrable (fun y ↦ (ν.rnDeriv μ y).toReal * f y) μ :=
    integrable_toReal_rnDeriv_smul_of_le_smul h₂ hf
  have hmono : μ[fun y ↦ (ν.rnDeriv μ y).toReal * f y | m] ≤ᵐ[μ] μ[fun y ↦ (c₂ : ℝ) * f y | m] := by
    refine condExp_mono hwf_int (hf.const_mul (c₂ : ℝ)) ?_
    filter_upwards [Measure.toReal_rnDeriv_ae_mem_Icc h₁ h₂, hf0] with ω hω hfω
    exact mul_le_mul_of_nonneg_right hω.2 hfω
  have hsmul : μ[fun y ↦ (c₂ : ℝ) * f y | m] =ᵐ[μ] fun ω ↦ (c₂ : ℝ) * μ[f | m] ω :=
    condExp_smul (c₂ : ℝ) f m
  have hf_nn : 0 ≤ᵐ[μ] μ[f | m] := condExp_nonneg hf0
  filter_upwards [hbayes, hdens, hmono, hsmul, hf_nn] with ω hω_b hω_d hω_m hω_s hω_nn
  rw [hω_b, smul_eq_mul, inv_mul_eq_div]
  have hd_pos : 0 < μ[fun y ↦ (ν.rnDeriv μ y).toReal | m] ω := lt_of_lt_of_le hc₁ hω_d.1
  rw [div_le_iff₀ hd_pos]
  calc μ[fun y ↦ (ν.rnDeriv μ y).toReal * f y | m] ω
      ≤ μ[fun y ↦ (c₂ : ℝ) * f y | m] ω := hω_m
    _ = (c₂ : ℝ) * μ[f | m] ω := hω_s
    _ = ((c₂ : ℝ) / (c₁ : ℝ)) * μ[f | m] ω * (c₁ : ℝ) := by
        have hc₁r : (c₁ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc₁.ne'
        field_simp [hc₁r]
    _ ≤ ((c₂ : ℝ) / (c₁ : ℝ)) * μ[f | m] ω * μ[fun y ↦ (ν.rnDeriv μ y).toReal | m] ω := by
        gcongr
        · exact mul_nonneg (div_nonneg c₂.coe_nonneg c₁.coe_nonneg) hω_nn
        · exact hω_d.1

end MeasureTheory

end RadonNikodymAndBayes

section ConeAndConvexBridges

/-- In any real Banach space, if `f` is integrable and takes values almost everywhere in a closed
convex cone `C : ProperCone ℝ E`, then `μ[f | m] ω ∈ C` almost everywhere. -/
theorem ProperCone.condExp_mem {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure Ω}
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] (C : ProperCone ℝ E) {f : Ω → E}
    (hf_int : Integrable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ C) : ∀ᵐ ω ∂μ, μ[f | m] ω ∈ C :=
  C.convex.condExp_mem hm hf_int C.isClosed hf

/-- In a finite-dimensional real normed space `E`, if `f` is integrable and takes values almost
everywhere in a `PointedCone ℝ E` that is null-measurable for `μ.map f`, then `μ[f | m] ω ∈ C`
almost everywhere. -/
theorem PointedCone.condExp_mem_of_nullMeasurableSet {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} (hm : m ≤ m₀)
    [SigmaFinite (μ.trim hm)] (C : PointedCone ℝ E) {f : Ω → E} (hf_int : Integrable f μ)
    (hCm : NullMeasurableSet (C : Set E) (μ.map f)) (hf : ∀ᵐ ω ∂μ, f ω ∈ C) :
    ∀ᵐ ω ∂μ, μ[f | m] ω ∈ C :=
  C.convex.condExp_mem_of_nullMeasurableSet hm hf_int hCm hf

/-- In a finite-dimensional real normed space `E`, if `f` is integrable and takes values almost
everywhere in a measurable `PointedCone ℝ E`, then `μ[f | m] ω ∈ C` almost everywhere. -/
theorem PointedCone.condExp_mem_of_finiteDimensional {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} (hm : m ≤ m₀)
    [SigmaFinite (μ.trim hm)] (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E))
    {f : Ω → E} (hf_int : Integrable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ C) :
    ∀ᵐ ω ∂μ, μ[f | m] ω ∈ C :=
  C.convex.condExp_mem_of_finiteDimensional hm hCm hf_int hf

private lemma pointedCone_condExp_smul_mem_of_le_smul_aux {Ω E : Type*}
    {m m₀ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ ν : Measure Ω} (hm : m ≤ m₀) [IsFiniteMeasure μ] (C : PointedCone ℝ E)
    (hC_ce : ∀ {g : Ω → E}, Integrable g μ → (∀ᵐ ω ∂μ, g ω ∈ C) → ∀ᵐ ω ∂μ, μ[g | m] ω ∈ C)
    {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (h₁ : c₁ • μ ≤ ν) (h₂ : ν ≤ c₂ • μ) {f : Ω → E}
    (hf_int : Integrable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ C) :
    ∀ᵐ ω ∂μ,
      ν[f | m] ω ∈ C ∧
      ν[f | m] ω - ((c₁ : ℝ) / (c₂ : ℝ)) • μ[f | m] ω ∈ C ∧
      ((c₂ : ℝ) / (c₁ : ℝ)) • μ[f | m] ω - ν[f | m] ω ∈ C := by
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp only [Filter.Eventually, ae_zero, Filter.mem_bot]
  have hc₁₂ : c₁ ≤ c₂ := by
    have hμ_pos : 0 < μ Set.univ := Measure.measure_univ_pos.mpr hμ0
    have hμ_lt : μ Set.univ < ∞ := measure_lt_top μ Set.univ
    have hle : (c₁ : ℝ≥0∞) * μ Set.univ ≤ (c₂ : ℝ≥0∞) * μ Set.univ := by
      calc (c₁ : ℝ≥0∞) * μ Set.univ = (c₁ • μ) Set.univ := by simp
        _ ≤ ν Set.univ := h₁ Set.univ
        _ ≤ (c₂ • μ) Set.univ := h₂ Set.univ
        _ = (c₂ : ℝ≥0∞) * μ Set.univ := by simp
    exact ENNReal.coe_le_coe.mp ((ENNReal.mul_le_mul_iff_left hμ_pos.ne' hμ_lt.ne).mp hle)
  have hc₂ : (0 : ℝ) < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  let w : Ω → ℝ := fun ω ↦ (ν.rnDeriv μ ω).toReal
  have hw_bounds := Measure.toReal_rnDeriv_ae_mem_Icc h₁ h₂
  have hwf_int : Integrable (fun ω ↦ w ω • f ω) μ :=
    MeasureTheory.integrable_toReal_rnDeriv_smul_of_le_smul h₂ hf_int
  have hwf_mem : ∀ᵐ ω ∂μ, w ω • f ω ∈ C := by
    filter_upwards [hw_bounds, hf] with ω hω hfω
    exact C.smul_mem (le_trans c₁.coe_nonneg hω.1) hfω
  have hdiff1_int : Integrable (fun ω ↦ (w ω - (c₁ : ℝ)) • f ω) μ := by
    have heq : (fun ω ↦ (w ω - (c₁ : ℝ)) • f ω) = fun ω ↦ w ω • f ω - (c₁ : ℝ) • f ω := by
      ext ω; rw [sub_smul]
    rw [heq]
    exact hwf_int.sub (hf_int.smul (c₁ : ℝ))
  have hdiff2_int : Integrable (fun ω ↦ ((c₂ : ℝ) - w ω) • f ω) μ := by
    have heq : (fun ω ↦ ((c₂ : ℝ) - w ω) • f ω) = fun ω ↦ (c₂ : ℝ) • f ω - w ω • f ω := by
      ext ω; rw [sub_smul]
    rw [heq]
    exact (hf_int.smul (c₂ : ℝ)).sub hwf_int
  have hdiff1_mem : ∀ᵐ ω ∂μ, (w ω - (c₁ : ℝ)) • f ω ∈ C := by
    filter_upwards [hw_bounds, hf] with ω hω hfω
    exact C.smul_mem (sub_nonneg.mpr hω.1) hfω
  have hdiff2_mem : ∀ᵐ ω ∂μ, ((c₂ : ℝ) - w ω) • f ω ∈ C := by
    filter_upwards [hw_bounds, hf] with ω hω hfω
    exact C.smul_mem (sub_nonneg.mpr hω.2) hfω
  have hce_f := hC_ce hf_int hf
  have hce_wf := hC_ce hwf_int hwf_mem
  have hce_diff1 := hC_ce hdiff1_int hdiff1_mem
  have hce_diff2 := hC_ce hdiff2_int hdiff2_mem
  have hsub1 : μ[fun ω ↦ (w ω - (c₁ : ℝ)) • f ω | m] =ᵐ[μ]
      μ[fun ω ↦ w ω • f ω | m] - (c₁ : ℝ) • μ[f | m] := by
    have heq : (fun ω ↦ (w ω - (c₁ : ℝ)) • f ω) = fun ω ↦ w ω • f ω - (c₁ : ℝ) • f ω := by
      ext ω; rw [sub_smul]
    rw [heq]
    refine (condExp_sub hwf_int (hf_int.smul (c₁ : ℝ)) m).trans ?_
    exact EventuallyEq.rfl.sub (condExp_smul (c₁ : ℝ) f m)
  have hsub2 : μ[fun ω ↦ ((c₂ : ℝ) - w ω) • f ω | m] =ᵐ[μ]
      (c₂ : ℝ) • μ[f | m] - μ[fun ω ↦ w ω • f ω | m] := by
    have heq : (fun ω ↦ ((c₂ : ℝ) - w ω) • f ω) = fun ω ↦ (c₂ : ℝ) • f ω - w ω • f ω := by
      ext ω; rw [sub_smul]
    rw [heq]
    refine (condExp_sub (hf_int.smul (c₂ : ℝ)) hwf_int m).trans ?_
    exact (condExp_smul (c₂ : ℝ) f m).sub EventuallyEq.rfl
  have hbayes := condExp_pos_smul_ae_eq_of_le_smul hm hc₁ h₁ h₂ hf_int
  have hdens := condExp_toReal_rnDeriv_ae_mem_Icc hm h₁ h₂
  filter_upwards [hbayes, hdens, hce_f, hce_wf, hce_diff1, hce_diff2, hsub1, hsub2]
    with ω hω_b hω_d hω_f hω_wf hω_d1 hω_d2 hω_s1 hω_s2
  simp only [Pi.sub_apply, Pi.smul_apply] at hω_s1 hω_s2
  set d : ℝ := μ[w | m] ω
  have hd_pos : 0 < d := lt_of_lt_of_le hc₁ hω_d.1
  have hν_mem : ν[f | m] ω ∈ C := by
    rw [hω_b]
    exact C.smul_mem (inv_nonneg.mpr hd_pos.le) hω_wf
  have h1_mem : ν[f | m] ω - ((c₁ : ℝ) / (c₂ : ℝ)) • μ[f | m] ω ∈ C := by
    have hrem : d • ν[f | m] ω - (c₁ : ℝ) • μ[f | m] ω ∈ C := by
      have hdv : d • ν[f | m] ω = μ[fun ω ↦ w ω • f ω | m] ω := by
        rw [hω_b, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      rw [hdv, ← hω_s1]
      exact hω_d1
    have hrem_scaled : ν[f | m] ω - ((c₁ : ℝ) / d) • μ[f | m] ω ∈ C := by
      have hsc := C.smul_mem (inv_nonneg.mpr hd_pos.le) hrem
      rwa [smul_sub, smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul, smul_smul,
        inv_mul_eq_div] at hsc
    have hgap_nonneg : 0 ≤ (c₁ : ℝ) / d - (c₁ : ℝ) / (c₂ : ℝ) :=
      sub_nonneg.mpr (div_le_div_of_nonneg_left c₁.coe_nonneg hd_pos hω_d.2)
    have hgap_mem := C.smul_mem hgap_nonneg hω_f
    have hid : ν[f | m] ω - ((c₁ : ℝ) / (c₂ : ℝ)) • μ[f | m] ω =
        (ν[f | m] ω - ((c₁ : ℝ) / d) • μ[f | m] ω) +
        ((c₁ : ℝ) / d - (c₁ : ℝ) / (c₂ : ℝ)) • μ[f | m] ω := by
      rw [sub_smul, sub_add_sub_cancel]
    rw [hid]
    exact C.add_mem hrem_scaled hgap_mem
  have h2_mem : ((c₂ : ℝ) / (c₁ : ℝ)) • μ[f | m] ω - ν[f | m] ω ∈ C := by
    have hrem : (c₂ : ℝ) • μ[f | m] ω - d • ν[f | m] ω ∈ C := by
      have hdv : d • ν[f | m] ω = μ[fun ω ↦ w ω • f ω | m] ω := by
        rw [hω_b, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      rw [hdv, ← hω_s2]
      exact hω_d2
    have hrem_scaled : ((c₂ : ℝ) / d) • μ[f | m] ω - ν[f | m] ω ∈ C := by
      have hsc := C.smul_mem (inv_nonneg.mpr hd_pos.le) hrem
      rwa [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul,
        inv_mul_eq_div] at hsc
    have hgap_nonneg : 0 ≤ (c₂ : ℝ) / (c₁ : ℝ) - (c₂ : ℝ) / d :=
      sub_nonneg.mpr (div_le_div_of_nonneg_left c₂.coe_nonneg hc₁ hω_d.1)
    have hgap_mem := C.smul_mem hgap_nonneg hω_f
    have hid : ((c₂ : ℝ) / (c₁ : ℝ)) • μ[f | m] ω - ν[f | m] ω =
        (((c₂ : ℝ) / d) • μ[f | m] ω - ν[f | m] ω) +
        ((c₂ : ℝ) / (c₁ : ℝ) - (c₂ : ℝ) / d) • μ[f | m] ω := by
      rw [sub_smul]
      abel
    rw [hid]
    exact C.add_mem hrem_scaled hgap_mem
  exact ⟨hν_mem, h1_mem, h2_mem⟩

/-- **Bidirectional cone comparison for closed cones.** Under `c₁ • μ ≤ ν` (`0 < c₁`) and
`ν ≤ c₂ • μ` on a finite measure space `μ`, if `f` takes values almost everywhere in a closed
convex cone `C : ProperCone ℝ E`, then `ν[f | m]` satisfies `ν[f | m] ω ∈ C` as well as the
two-sided `C`-order inequalities
`((c₁ : ℝ) / c₂) • μ[f | m] ω ≤_C ν[f | m] ω ≤_C ((c₂ : ℝ) / c₁) • μ[f | m] ω`
`μ`-almost everywhere. -/
theorem ProperCone.condExp_smul_mem_of_le_smul {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ ν : Measure Ω}
    (hm : m ≤ m₀) [IsFiniteMeasure μ] (C : ProperCone ℝ E) {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁)
    (h₁ : c₁ • μ ≤ ν) (h₂ : ν ≤ c₂ • μ) {f : Ω → E} (hf_int : Integrable f μ)
    (hf : ∀ᵐ ω ∂μ, f ω ∈ C) :
    ∀ᵐ ω ∂μ,
      ν[f | m] ω ∈ C ∧
      ν[f | m] ω - ((c₁ : ℝ) / (c₂ : ℝ)) • μ[f | m] ω ∈ C ∧
      ((c₂ : ℝ) / (c₁ : ℝ)) • μ[f | m] ω - ν[f | m] ω ∈ C :=
  pointedCone_condExp_smul_mem_of_le_smul_aux hm (C : PointedCone ℝ E)
    (fun hg_int hg ↦ C.condExp_mem hm hg_int hg) hc₁ h₁ h₂ hf_int hf

/-- **Bidirectional cone comparison for finite-dimensional measurable cones.** Under
`c₁ • μ ≤ ν` (`0 < c₁`) and `ν ≤ c₂ • μ` on a finite measure space `μ`, if `f` takes values almost
everywhere in a measurable `PointedCone ℝ E`, then `ν[f | m]` lies in `C` and satisfies
`((c₁ : ℝ) / c₂) • μ[f | m] ω ≤_C ν[f | m] ω ≤_C ((c₂ : ℝ) / c₁) • μ[f | m] ω` `μ`-almost
everywhere. -/
theorem PointedCone.condExp_smul_mem_of_le_smul {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure Ω} (hm : m ≤ m₀)
    [IsFiniteMeasure μ] (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E))
    {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (h₁ : c₁ • μ ≤ ν) (h₂ : ν ≤ c₂ • μ) {f : Ω → E}
    (hf_int : Integrable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ C) :
    ∀ᵐ ω ∂μ,
      ν[f | m] ω ∈ C ∧
      ν[f | m] ω - ((c₁ : ℝ) / (c₂ : ℝ)) • μ[f | m] ω ∈ C ∧
      ((c₂ : ℝ) / (c₁ : ℝ)) • μ[f | m] ω - ν[f | m] ω ∈ C :=
  pointedCone_condExp_smul_mem_of_le_smul_aux hm C
    (fun hg_int hg ↦ C.condExp_mem_of_finiteDimensional hm hCm hg_int hg) hc₁ h₁ h₂ hf_int hf

/-- **Equivalent-measure convex conditional expectation bridge.** If `μ ≪ ν` and `ν ≪ μ` on
a finite-dimensional real normed space `E`, and `f` is `ν`-integrable with `f ω ∈ S` `μ`-a.e. for
a measurable convex set `S`, then `ν[f | m] ω ∈ S` `μ`-a.e. (and `ν`-a.e.). -/
theorem Convex.ae_condExp_mem_of_measure_equiv {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure Ω} (hm : m ≤ m₀)
    [SigmaFinite (ν.trim hm)] (hμν : μ ≪ ν) (hνμ : ν ≪ μ) {S : Set E} (hS : Convex ℝ S)
    (hSm : MeasurableSet S) {f : Ω → E} (hf_ν : Integrable f ν)
    (hf : ∀ᵐ ω ∂μ, f ω ∈ S) : ∀ᵐ ω ∂μ, ν[f | m] ω ∈ S :=
  hμν.ae_le (hS.condExp_mem_of_finiteDimensional hm hSm hf_ν (hνμ.ae_le hf))

/-- Under bounded-ratio equivalence `c₁ • μ ≤ ν` (`0 < c₁`) and `ν ≤ c₂ • μ`, if `f` is
`μ`-integrable and `f ω ∈ S` `μ`-a.e. for a measurable convex set `S`, then
`ν[f | m] ω ∈ S` `μ`-a.e. -/
theorem Convex.ae_condExp_mem_of_le_smul {Ω E : Type*} {m m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure Ω} (hm : m ≤ m₀)
    [IsFiniteMeasure μ] {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (h₁ : c₁ • μ ≤ ν) (h₂ : ν ≤ c₂ • μ)
    {S : Set E} (hS : Convex ℝ S) (hSm : MeasurableSet S) {f : Ω → E}
    (hf_int : Integrable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ S) : ∀ᵐ ω ∂μ, ν[f | m] ω ∈ S := by
  have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_of_le (c₂ • μ) h₂
  have hνμ : ν ≪ μ :=
    Measure.absolutelyContinuous_of_le_smul (c := (c₂ : ℝ≥0∞)) (by simpa using h₂)
  have hμν : μ ≪ ν := Measure.absolutelyContinuous_of_pos_smul_le hc₁ h₁
  have hf_ν : Integrable f ν :=
    (hf_int.smul_measure (ENNReal.coe_ne_top : (c₂ : ℝ≥0∞) ≠ ∞)).mono_measure h₂
  exact hS.ae_condExp_mem_of_measure_equiv hm hμν hνμ hSm hf_ν hf

/-- Real-valued bounded-ratio equivalence bridge without measurability assumptions on the convex
set `S : Set ℝ`. -/
theorem Convex.ae_condExp_mem_real_of_le_smul {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ ν : Measure Ω} (hm : m ≤ m₀) [IsFiniteMeasure μ] {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁)
    (h₁ : c₁ • μ ≤ ν) (h₂ : ν ≤ c₂ • μ) {S : Set ℝ} (hS : Convex ℝ S) {f : Ω → ℝ}
    (hf_int : Integrable f μ) (hf : ∀ᵐ ω ∂μ, f ω ∈ S) : ∀ᵐ ω ∂μ, ν[f | m] ω ∈ S :=
  hS.ae_condExp_mem_of_le_smul hm hc₁ h₁ h₂ hS.ordConnected.measurableSet hf_int hf

end ConeAndConvexBridges

section LpMeasOperators

namespace MeasureTheory

/-- Any constant `Lp` element belongs to `lpMeas` for every sub-`σ`-algebra `m`. -/
theorem mem_lpMeas_const {Ω E : Type*} (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} (c : E) :
    Lp.const p μ c ∈ lpMeas E ℝ m p μ := by
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  exact ⟨fun _ ↦ c, @stronglyMeasurable_const _ _ m _ _, Lp.coeFn_const p μ c⟩

/-- Constant function `c` packaged as an element of `lpMeas E ℝ m p μ`. -/
@[expose] def lpMeasConst {Ω E : Type*} (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} (c : E) : lpMeas E ℝ m p μ :=
  ⟨Lp.const p μ c, mem_lpMeas_const m μ c⟩

/-- Definitional characterization of `MeasureTheory.lpMeasConst`. -/
theorem lpMeasConst_def {Ω E : Type*} (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} (c : E) :
    lpMeasConst m μ c = (⟨Lp.const p μ c, mem_lpMeas_const m μ c⟩ : lpMeas E ℝ m p μ) :=
  rfl

/-- Coercion of `MeasureTheory.lpMeasConst` to `Lp E p μ` is `Lp.const p μ c`. -/
@[simp]
theorem coe_lpMeasConst {Ω E : Type*} (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} (c : E) :
    ((lpMeasConst m μ c : lpMeas E ℝ m p μ) : Lp E p μ) = Lp.const p μ c :=
  rfl

/-- Pointwise a.e. representation of `MeasureTheory.lpMeasConst`. -/
theorem lpMeasConst_ae_eq {Ω E : Type*} (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} (c : E) :
    ((lpMeasConst m μ c : lpMeas E ℝ m p μ) : Ω → E) =ᵐ[μ] Function.const Ω c :=
  Lp.coeFn_const p μ c

/-- Continuous linear inclusion `lpMeas E ℝ m₁ p μ →L[ℝ] lpMeas E ℝ m₂ p μ` induced by
`hm₁₂ : m₁ ≤ m₂`. -/
@[expose] def lpMeasIncl {Ω E : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hm₁₂ : m₁ ≤ m₂) :
    lpMeas E ℝ m₁ p μ →L[ℝ] lpMeas E ℝ m₂ p μ where
  toLinearMap :=
    { toFun X :=
        ⟨(X : Lp E p μ), mem_lpMeas_iff_aestronglyMeasurable.mpr
          ((mem_lpMeas_iff_aestronglyMeasurable.mp X.mem).mono hm₁₂)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  cont := continuous_induced_rng.mpr continuous_subtypeVal

/-- Definitional characterization of `MeasureTheory.lpMeasIncl`. -/
theorem lpMeasIncl_def {Ω E : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hm₁₂ : m₁ ≤ m₂)
    (X : lpMeas E ℝ m₁ p μ) :
    lpMeasIncl hm₁₂ X =
      ⟨(X : Lp E p μ), mem_lpMeas_iff_aestronglyMeasurable.mpr
        ((mem_lpMeas_iff_aestronglyMeasurable.mp X.mem).mono hm₁₂)⟩ :=
  rfl

/-- Coercion of `MeasureTheory.lpMeasIncl` to `Lp E p μ` is the identity on representatives. -/
@[simp]
theorem coe_lpMeasIncl {Ω E : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hm₁₂ : m₁ ≤ m₂)
    (X : lpMeas E ℝ m₁ p μ) :
    ((lpMeasIncl hm₁₂ X : lpMeas E ℝ m₂ p μ) : Lp E p μ) = (X : Lp E p μ) :=
  rfl

/-- The inclusion `MeasureTheory.lpMeasIncl` preserves norms. -/
@[simp]
theorem norm_lpMeasIncl {Ω E : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hm₁₂ : m₁ ≤ m₂)
    (X : lpMeas E ℝ m₁ p μ) :
    ‖lpMeasIncl hm₁₂ X‖ = ‖X‖ :=
  rfl

/-- The inclusion `MeasureTheory.lpMeasIncl` is an isometry. -/
theorem isometry_lpMeasIncl {Ω E : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hm₁₂ : m₁ ≤ m₂) :
    Isometry (lpMeasIncl (E := E) (p := p) (μ := μ) hm₁₂) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_lpMeasIncl hm₁₂)

/-- Reflexive inclusion `lpMeasIncl (le_refl m)` is the identity map. -/
@[simp]
theorem lpMeasIncl_self {Ω E : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : lpMeas E ℝ m p μ) :
    lpMeasIncl (le_refl m) X = X :=
  rfl

/-- Composition of filtration inclusions `lpMeasIncl` agrees with transitivity. -/
theorem lpMeasIncl_trans {Ω E : Type*} {m₁ m₂ m₃ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hm₁₂ : m₁ ≤ m₂)
    (hm₂₃ : m₂ ≤ m₃) (X : lpMeas E ℝ m₁ p μ) :
    lpMeasIncl hm₂₃ (lpMeasIncl hm₁₂ X) = lpMeasIncl (hm₁₂.trans hm₂₃) X :=
  rfl

private lemma measure_le_inv_smul_of_pos_smul_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P Q : Measure[m₀] Ω} {c₁ : ℝ≥0} (hc₁ : 0 < c₁) (h₁ : c₁ • P ≤ Q) :
    P ≤ (c₁⁻¹ : ℝ≥0∞) • Q := by
  intro s
  have hc₁_ne : (c₁ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc₁.ne'
  calc P s = ((c₁⁻¹ : ℝ≥0∞) * (c₁ : ℝ≥0∞)) * P s := by
        rw [ENNReal.inv_mul_cancel hc₁_ne ENNReal.coe_ne_top, one_mul]
    _ = (c₁⁻¹ : ℝ≥0∞) * (c₁ • P) s := by simp [mul_assoc]
    _ ≤ (c₁⁻¹ : ℝ≥0∞) * Q s := mul_le_mul_right (h₁ s) _
    _ = ((c₁⁻¹ : ℝ≥0∞) • Q) s := rfl

private lemma integrable_condExp_of_le_smul {Ω E : Type*} (m₀ : MeasurableSpace Ω)
    {m_amb : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P Q : Measure[m_amb] Ω} [IsFiniteMeasure P] {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁)
    (h₁ : c₁ • P ≤ Q) (h₂ : Q ≤ c₂ • P) (X : Lp E 1 P) :
    Integrable (Q[(X : Ω → E) | m₀]) P := by
  have hQ_fin : IsFiniteMeasure Q := isFiniteMeasure_of_le (c₂ • P) h₂
  have hc₁_inv : (c₁⁻¹ : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hc₁.ne')
  exact (integrable_condExp.smul_measure hc₁_inv).mono_measure
    (measure_le_inv_smul_of_pos_smul_le hc₁ h₁)

/-- Under bounded-ratio equivalence `c₁ • P ≤ Q` (`0 < c₁`) and `Q ≤ c₂ • P` on a finite
measure space `P`, the `Q`-conditional expectation given `m₀ ≤ m_amb` defines a continuous
linear operator `Lp E 1 P →L[ℝ] lpMeas E ℝ m₀ 1 P` with operator norm at most `c₂ / c₁`. -/
def condExpLpEquivCLM {Ω E : Type*} {m₀ m_amb : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P Q : Measure[m_amb] Ω}
    (hm₀ : m₀ ≤ m_amb) [IsFiniteMeasure P] {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (h₁ : c₁ • P ≤ Q)
    (h₂ : Q ≤ c₂ • P) : Lp E 1 P →L[ℝ] lpMeas E ℝ m₀ 1 P :=
  LinearMap.mkContinuous
    { toFun X :=
        ⟨(integrable_condExp_of_le_smul m₀ hc₁ h₁ h₂ X).toL1 (Q[(X : Ω → E) | m₀]),
          mem_lpMeas_iff_aestronglyMeasurable.mpr
            ⟨Q[(X : Ω → E) | m₀], stronglyMeasurable_condExp,
              (integrable_condExp_of_le_smul m₀ hc₁ h₁ h₂ X).coeFn_toL1⟩⟩
      map_add' X Y := by
        have hQ_fin : IsFiniteMeasure Q := isFiniteMeasure_of_le (c₂ • P) h₂
        have _ : SigmaFinite (Q.trim hm₀) := inferInstance
        have hQP : Q ≪ P :=
          Measure.absolutelyContinuous_of_le_smul (c := (c₂ : ℝ≥0∞)) (by simpa using h₂)
        have hPQ : P ≪ Q := Measure.absolutelyContinuous_of_pos_smul_le hc₁ h₁
        have hX_Q : Integrable (X : Ω → E) Q :=
          ((L1.integrable_coeFn X).smul_measure ENNReal.coe_ne_top).mono_measure h₂
        have hY_Q : Integrable (Y : Ω → E) Q :=
          ((L1.integrable_coeFn Y).smul_measure ENNReal.coe_ne_top).mono_measure h₂
        refine Subtype.ext (Lp.ext ?_)
        have hadd_Q : Q[(↑(X + Y) : Ω → E) | m₀] =ᵐ[Q]
            Q[(X : Ω → E) | m₀] + Q[(Y : Ω → E) | m₀] :=
          (condExp_congr_ae (hQP.ae_eq (Lp.coeFn_add X Y))).trans (condExp_add hX_Q hY_Q m₀)
        let lX := (integrable_condExp_of_le_smul m₀ hc₁ h₁ h₂ X).toL1 (Q[(X : Ω → E) | m₀])
        let lY := (integrable_condExp_of_le_smul m₀ hc₁ h₁ h₂ Y).toL1 (Q[(Y : Ω → E) | m₀])
        filter_upwards [(integrable_condExp_of_le_smul m₀ hc₁ h₁ h₂ (X + Y)).coeFn_toL1,
          Lp.coeFn_add lX lY,
          (integrable_condExp_of_le_smul m₀ hc₁ h₁ h₂ X).coeFn_toL1,
          (integrable_condExp_of_le_smul m₀ hc₁ h₁ h₂ Y).coeFn_toL1,
          hPQ.ae_eq hadd_Q] with ω h1 h2 h3 h4 h5
        simp only [Submodule.coe_add, Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5]
      map_smul' r X := by
        have hQ_fin : IsFiniteMeasure Q := isFiniteMeasure_of_le (c₂ • P) h₂
        have hQP : Q ≪ P :=
          Measure.absolutelyContinuous_of_le_smul (c := (c₂ : ℝ≥0∞)) (by simpa using h₂)
        have hPQ : P ≪ Q := Measure.absolutelyContinuous_of_pos_smul_le hc₁ h₁
        refine Subtype.ext (Lp.ext ?_)
        have hsmul_Q : Q[(↑(r • X) : Ω → E) | m₀] =ᵐ[Q] r • Q[(X : Ω → E) | m₀] :=
          (condExp_congr_ae (hQP.ae_eq (Lp.coeFn_smul r X))).trans (condExp_smul r (X : Ω → E) m₀)
        let lX := (integrable_condExp_of_le_smul m₀ hc₁ h₁ h₂ X).toL1 (Q[(X : Ω → E) | m₀])
        filter_upwards [(integrable_condExp_of_le_smul m₀ hc₁ h₁ h₂ (r • X)).coeFn_toL1,
          Lp.coeFn_smul r lX,
          (integrable_condExp_of_le_smul m₀ hc₁ h₁ h₂ X).coeFn_toL1,
          hPQ.ae_eq hsmul_Q] with ω h1 h2 h3 h4
        simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply] at h2 h4 ⊢
        rw [h1, h2, h3, h4] }
    ((c₂ : ℝ) / (c₁ : ℝ))
    fun X ↦ by
      have hP_le : P ≤ (c₁⁻¹ : ℝ≥0∞) • Q := measure_le_inv_smul_of_pos_smul_le hc₁ h₁
      have h_eLp : eLpNorm (Q[(X : Ω → E) | m₀]) 1 P ≤
          ((c₂ : ℝ≥0∞) / (c₁ : ℝ≥0∞)) * eLpNorm (X : Ω → E) 1 P := by
        calc eLpNorm (Q[(X : Ω → E) | m₀]) 1 P
            ≤ eLpNorm (Q[(X : Ω → E) | m₀]) 1 ((c₁⁻¹ : ℝ≥0∞) • Q) :=
              eLpNorm_mono_measure _ hP_le
          _ ≤ (c₁⁻¹ : ℝ≥0∞) ^ (1 / (1 : ℝ≥0∞)).toReal •
                eLpNorm (Q[(X : Ω → E) | m₀]) 1 Q := eLpNorm_smul_measure_le _ _ _ _
          _ = (c₁⁻¹ : ℝ≥0∞) * eLpNorm (Q[(X : Ω → E) | m₀]) 1 Q := by simp
          _ ≤ (c₁⁻¹ : ℝ≥0∞) * eLpNorm (X : Ω → E) 1 Q :=
              mul_le_mul_right (eLpNorm_condExp_le_eLpNorm (X : Ω → E) le_rfl) _
          _ ≤ (c₁⁻¹ : ℝ≥0∞) * eLpNorm (X : Ω → E) 1 ((c₂ : ℝ≥0∞) • P) :=
              mul_le_mul_right (eLpNorm_mono_measure _ h₂) _
          _ ≤ (c₁⁻¹ : ℝ≥0∞) * ((c₂ : ℝ≥0∞) ^ (1 / (1 : ℝ≥0∞)).toReal •
                eLpNorm (X : Ω → E) 1 P) :=
              mul_le_mul_right (eLpNorm_smul_measure_le _ _ _ _) _
          _ = (c₁⁻¹ : ℝ≥0∞) * ((c₂ : ℝ≥0∞) * eLpNorm (X : Ω → E) 1 P) := by simp
          _ = ((c₂ : ℝ≥0∞) / (c₁ : ℝ≥0∞)) * eLpNorm (X : Ω → E) 1 P := by
              rw [← mul_assoc, mul_comm (c₁⁻¹ : ℝ≥0∞) (c₂ : ℝ≥0∞), div_eq_mul_inv]
      have h_ne_top : ((c₂ : ℝ≥0∞) / (c₁ : ℝ≥0∞)) * eLpNorm (X : Ω → E) 1 P ≠ ⊤ :=
        ENNReal.mul_ne_top
          (ENNReal.div_ne_top ENNReal.coe_ne_top (ENNReal.coe_ne_zero.mpr hc₁.ne'))
          (Lp.eLpNorm_ne_top X)
      change ‖(integrable_condExp_of_le_smul m₀ hc₁ h₁ h₂ X).toL1 (Q[(X : Ω → E) | m₀])‖ ≤
        ((c₂ : ℝ) / (c₁ : ℝ)) * ‖X‖
      rw [Integrable.toL1, Lp.norm_toLp, Lp.norm_def]
      have htr := ENNReal.toReal_mono h_ne_top h_eLp
      rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.coe_toReal] at htr
      exact htr

/-- Almost-everywhere `P`-representation of `MeasureTheory.condExpLpEquivCLM` by `Q[X | m₀]`. -/
theorem condExpLpEquivCLM_ae_eq {Ω E : Type*} {m₀ m_amb : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P Q : Measure[m_amb] Ω}
    (hm₀ : m₀ ≤ m_amb) [IsFiniteMeasure P] {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (h₁ : c₁ • P ≤ Q)
    (h₂ : Q ≤ c₂ • P) (X : Lp E 1 P) :
    (((condExpLpEquivCLM hm₀ hc₁ h₁ h₂ X : lpMeas E ℝ m₀ 1 P) : Lp E 1 P) : Ω → E) =ᵐ[P]
      Q[(X : Ω → E) | m₀] :=
  (integrable_condExp_of_le_smul m₀ hc₁ h₁ h₂ X).coeFn_toL1

/-- Almost-everywhere `Q`-representation of `MeasureTheory.condExpLpEquivCLM` by `Q[X | m₀]`. -/
theorem condExpLpEquivCLM_ae_eq_right {Ω E : Type*} {m₀ m_amb : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P Q : Measure[m_amb] Ω}
    (hm₀ : m₀ ≤ m_amb) [IsFiniteMeasure P] {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (h₁ : c₁ • P ≤ Q)
    (h₂ : Q ≤ c₂ • P) (X : Lp E 1 P) :
    (((condExpLpEquivCLM hm₀ hc₁ h₁ h₂ X : lpMeas E ℝ m₀ 1 P) : Lp E 1 P) : Ω → E) =ᵐ[Q]
      Q[(X : Ω → E) | m₀] :=
  (Measure.absolutelyContinuous_of_le_smul (c := (c₂ : ℝ≥0∞)) (by simpa using h₂)).ae_eq
    (condExpLpEquivCLM_ae_eq hm₀ hc₁ h₁ h₂ X)

/-- Operator norm bound `‖condExpLpEquivCLM hm₀ hc₁ h₁ h₂‖ ≤ c₂ / c₁`. -/
theorem norm_condExpLpEquivCLM_le {Ω E : Type*} {m₀ m_amb : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P Q : Measure[m_amb] Ω}
    (hm₀ : m₀ ≤ m_amb) [IsFiniteMeasure P] {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (h₁ : c₁ • P ≤ Q)
    (h₂ : Q ≤ c₂ • P) :
    ‖condExpLpEquivCLM (E := E) hm₀ hc₁ h₁ h₂‖ ≤ (c₂ : ℝ) / (c₁ : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (div_nonneg c₂.coe_nonneg c₁.coe_nonneg) _

/-- Pointwise `L¹(P)` norm bound `‖condExpLpEquivCLM hm₀ hc₁ h₁ h₂ X‖ ≤ (c₂ / c₁) * ‖X‖`. -/
theorem norm_condExpLpEquivCLM_apply_le {Ω E : Type*} {m₀ m_amb : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P Q : Measure[m_amb] Ω}
    (hm₀ : m₀ ≤ m_amb) [IsFiniteMeasure P] {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (h₁ : c₁ • P ≤ Q)
    (h₂ : Q ≤ c₂ • P) (X : Lp E 1 P) :
    ‖condExpLpEquivCLM hm₀ hc₁ h₁ h₂ X‖ ≤ ((c₂ : ℝ) / (c₁ : ℝ)) * ‖X‖ :=
  (ContinuousLinearMap.le_opNorm _ X).trans
    (mul_le_mul_of_nonneg_right (norm_condExpLpEquivCLM_le hm₀ hc₁ h₁ h₂) (norm_nonneg X))

/-- Constant preservation for `MeasureTheory.condExpLpEquivCLM` as an `Lp` element. -/
theorem condExpLpEquivCLM_const {Ω E : Type*} {m₀ m_amb : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P Q : Measure[m_amb] Ω}
    (hm₀ : m₀ ≤ m_amb) [IsFiniteMeasure P] {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (h₁ : c₁ • P ≤ Q)
    (h₂ : Q ≤ c₂ • P) (c : E) :
    ((condExpLpEquivCLM hm₀ hc₁ h₁ h₂ (Lp.const 1 P c) : lpMeas E ℝ m₀ 1 P) : Lp E 1 P) =
      Lp.const 1 P c := by
  have hQ_fin : IsFiniteMeasure Q := isFiniteMeasure_of_le (c₂ • P) h₂
  have hQP : Q ≪ P :=
    Measure.absolutelyContinuous_of_le_smul (c := (c₂ : ℝ≥0∞)) (by simpa using h₂)
  have hPQ : P ≪ Q := Measure.absolutelyContinuous_of_pos_smul_le hc₁ h₁
  have h_ce_Q : Q[(Lp.const 1 P c : Ω → E) | m₀] =ᵐ[Q] Function.const Ω c :=
    (condExp_congr_ae (hQP.ae_eq (Lp.coeFn_const 1 P c))).trans
      (EventuallyEq.of_eq (condExp_const (μ := Q) hm₀ c))
  refine Lp.ext ?_
  filter_upwards [condExpLpEquivCLM_ae_eq hm₀ hc₁ h₁ h₂ (Lp.const 1 P c),
    hPQ.ae_eq h_ce_Q, Lp.coeFn_const 1 P c] with ω h1 h2 h3
  rw [h1, h2, h3]

/-- Constant preservation for `MeasureTheory.condExpLpEquivCLM` inside `lpMeas`. -/
@[simp]
theorem condExpLpEquivCLM_lpMeasConst {Ω E : Type*} {m₀ m_amb : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P Q : Measure[m_amb] Ω}
    (hm₀ : m₀ ≤ m_amb) [IsFiniteMeasure P] {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (h₁ : c₁ • P ≤ Q)
    (h₂ : Q ≤ c₂ • P) (c : E) :
    condExpLpEquivCLM hm₀ hc₁ h₁ h₂ (Lp.const 1 P c) = lpMeasConst m₀ P c :=
  Subtype.ext (condExpLpEquivCLM_const hm₀ hc₁ h₁ h₂ c)

/-- Tower property for `MeasureTheory.condExpLpEquivCLM` along `m₀ ≤ m₁ ≤ m_amb`. -/
theorem condExpLpEquivCLM_tower {Ω E : Type*} {m₀ m₁ m_amb : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P Q : Measure[m_amb] Ω}
    {hm₀ : m₀ ≤ m_amb} (hm₀₁ : m₀ ≤ m₁) (hm₁ : m₁ ≤ m_amb) [IsFiniteMeasure P]
    {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (h₁ : c₁ • P ≤ Q) (h₂ : Q ≤ c₂ • P) (X : Lp E 1 P) :
    condExpLpEquivCLM hm₀ hc₁ h₁ h₂
        ((condExpLpEquivCLM hm₁ hc₁ h₁ h₂ X : lpMeas E ℝ m₁ 1 P) : Lp E 1 P) =
      condExpLpEquivCLM (hm₀₁.trans hm₁) hc₁ h₁ h₂ X := by
  have hQ_fin : IsFiniteMeasure Q := isFiniteMeasure_of_le (c₂ • P) h₂
  have hPQ : P ≪ Q := Measure.absolutelyContinuous_of_pos_smul_le hc₁ h₁
  have h_ae1 := condExpLpEquivCLM_ae_eq_right hm₁ hc₁ h₁ h₂ X
  have h_tower : Q[(↑((condExpLpEquivCLM hm₁ hc₁ h₁ h₂ X : lpMeas E ℝ m₁ 1 P) :
      Lp E 1 P) : Ω → E) | m₀] =ᵐ[Q] Q[(X : Ω → E) | m₀] :=
    (condExp_congr_ae h_ae1).trans
      (condExp_condExp_of_le (μ := Q) (f := (X : Ω → E)) hm₀₁ hm₁)
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards
    [condExpLpEquivCLM_ae_eq hm₀ hc₁ h₁ h₂
      ((condExpLpEquivCLM hm₁ hc₁ h₁ h₂ X : lpMeas E ℝ m₁ 1 P) : Lp E 1 P),
    hPQ.ae_eq h_tower,
    condExpLpEquivCLM_ae_eq (hm₀₁.trans hm₁) hc₁ h₁ h₂ X] with ω h1 h2 h3
  rw [h1, h2, h3]

/-- Preservation of closed pointed cones (`ProperCone`) by `MeasureTheory.condExpLpEquivCLM`. -/
theorem condExpLpEquivCLM_mem_properCone {Ω E : Type*} {m₀ m_amb : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P Q : Measure[m_amb] Ω}
    (hm₀ : m₀ ≤ m_amb) [IsFiniteMeasure P] {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (h₁ : c₁ • P ≤ Q)
    (h₂ : Q ≤ c₂ • P) (C : ProperCone ℝ E) {X : Lp E 1 P}
    (hX : ∀ᵐ ω ∂P, (X : Ω → E) ω ∈ C) :
    ∀ᵐ ω ∂P, (((condExpLpEquivCLM hm₀ hc₁ h₁ h₂ X : lpMeas E ℝ m₀ 1 P) : Lp E 1 P) : Ω → E)
      ω ∈ C := by
  have hQ_fin : IsFiniteMeasure Q := isFiniteMeasure_of_le (c₂ • P) h₂
  have hQP : Q ≪ P :=
    Measure.absolutelyContinuous_of_le_smul (c := (c₂ : ℝ≥0∞)) (by simpa using h₂)
  have hPQ : P ≪ Q := Measure.absolutelyContinuous_of_pos_smul_le hc₁ h₁
  have hX_Q : Integrable (X : Ω → E) Q :=
    ((L1.integrable_coeFn X).smul_measure ENNReal.coe_ne_top).mono_measure h₂
  have hce_C : ∀ᵐ ω ∂Q, Q[(X : Ω → E) | m₀] ω ∈ C :=
    C.condExp_mem hm₀ hX_Q (hQP.ae_le hX)
  filter_upwards [condExpLpEquivCLM_ae_eq hm₀ hc₁ h₁ h₂ X, hPQ.ae_le hce_C] with ω h1 h2
  rwa [h1]

/-- Preservation of Borel-measurable pointed cones in finite-dimensional spaces by
`MeasureTheory.condExpLpEquivCLM`. -/
theorem condExpLpEquivCLM_mem_pointedCone {Ω E : Type*} {m₀ m_amb : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P Q : Measure[m_amb] Ω}
    (hm₀ : m₀ ≤ m_amb) [IsFiniteMeasure P] {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (h₁ : c₁ • P ≤ Q)
    (h₂ : Q ≤ c₂ • P) (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E)) {X : Lp E 1 P}
    (hX : ∀ᵐ ω ∂P, (X : Ω → E) ω ∈ C) :
    ∀ᵐ ω ∂P, (((condExpLpEquivCLM hm₀ hc₁ h₁ h₂ X : lpMeas E ℝ m₀ 1 P) : Lp E 1 P) : Ω → E)
      ω ∈ C := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hQ_fin : IsFiniteMeasure Q := isFiniteMeasure_of_le (c₂ • P) h₂
  have hQP : Q ≪ P :=
    Measure.absolutelyContinuous_of_le_smul (c := (c₂ : ℝ≥0∞)) (by simpa using h₂)
  have hPQ : P ≪ Q := Measure.absolutelyContinuous_of_pos_smul_le hc₁ h₁
  have hX_Q : Integrable (X : Ω → E) Q :=
    ((L1.integrable_coeFn X).smul_measure ENNReal.coe_ne_top).mono_measure h₂
  have hce_C : ∀ᵐ ω ∂Q, Q[(X : Ω → E) | m₀] ω ∈ C :=
    C.condExp_mem_of_finiteDimensional hm₀ hCm hX_Q (hQP.ae_le hX)
  filter_upwards [condExpLpEquivCLM_ae_eq hm₀ hc₁ h₁ h₂ X, hPQ.ae_le hce_C] with ω h1 h2
  rwa [h1]

end MeasureTheory

end LpMeasOperators
