module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ErgodicDisintegration
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.KatokCoverEntropy
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.MeanDimVariational
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.MisiurewiczFixedScale
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.RomagnoliCoverEntropy
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.RomagnoliNaturalExtension
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShapiraCoverEntropy
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShapiraTower
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.UltrametricGroup
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Hyperbolic Flow Basic Sets, Axiom A Flows, and Flow Variational Pressure

Smooth $C^r$ flows ($r \ge 1$) on smooth Riemannian manifolds, uniformly hyperbolic compact
invariant sets without equilibria, locally maximal and topologically transitive hyperbolic basic
sets, nonwandering sets and Smale Axiom A flows, measure-theoretic free energy and continuous-time
variational pressure, and identity-flow separation witnesses.

## Main declarations
- `Dynamics.kolmogorovSinaiEntropy_eq_zero_of_ae_eq_id`, `Dynamics.measureFreeEnergy`,
  `Dynamics.measureFreeEnergy_zero`, `Dynamics.measureFreeEnergy_const`,
  `Dynamics.measureFreeEnergy_add_coboundary`,
  `Dynamics.measureFreeEnergy_add_coboundary_of_bounded`,
  `Dynamics.measureFreeEnergy_eq_integral_of_ae_eq_id`.
- `Dynamics.flowInvariantProbMeasures`, `Dynamics.flowMeasureVarPressure`,
  `Dynamics.le_flowMeasureVarPressure_of_bddAbove`,
  `Dynamics.flowMeasureVarPressure_eq_of_unique_measure`,
  `Dynamics.flowMeasureVarPressure_id_singleton`.
- `Dynamics.IsCrFlow`, `Dynamics.riemannianNorm`, `Dynamics.riemannianNorm_nonneg`,
  `Dynamics.riemannianNorm_zero`, `Dynamics.riemannianNorm_sq`,
  `Dynamics.riemannianNorm_pos_of_ne_zero`, `Dynamics.riemannianNorm_smul`,
  `Dynamics.riemannianNorm_eq_zero_iff`.
- `Dynamics.IsUniformlyHyperbolicFlowSetWith`, `Dynamics.IsUniformlyHyperbolicFlowSet`,
  `Dynamics.IsLocallyMaximalFlowSet`, `Dynamics.IsTopologicallyTransitiveFlowOn`,
  `Dynamics.IsHyperbolicFlowBasicSet`,
  `Dynamics.IsHyperbolicFlowBasicSet.subset_flowNonwanderingSet`, `Dynamics.flowNonwanderingSet`,
  `Dynamics.flowPeriodicPts`, `Dynamics.isClosed_flowNonwanderingSet`,
  `Dynamics.flowPeriodicPts_subset_flowNonwanderingSet`, `Dynamics.SatisfiesFlowAxiomA`,
  `Dynamics.IsAxiomAFlowBasicSet`, `Dynamics.IsAxiomAFlowBasicSet.isHyperbolicFlowBasicSet`.
- `Dynamics.trivialIdFlow`, `Dynamics.isCrFlow_trivialIdFlow`,
  `Dynamics.not_isUniformlyHyperbolicFlowSet_trivialIdFlow`,
  `Dynamics.not_isHyperbolicFlowBasicSet_trivialIdFlow`,
  `Dynamics.not_isAxiomAFlowBasicSet_trivialIdFlow`,
  `Dynamics.not_isUniformlyHyperbolicFlowSetWith_trivialIdFlow`,
  `Dynamics.not_satisfiesFlowAxiomA_trivialIdFlow`,
  `Dynamics.not_isLocallyMaximalFlowSet_trivialIdFlow_real`,
  `Dynamics.not_isTopologicallyTransitiveFlowOn_trivialIdFlow_real`.
-/

@[expose] public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace Dynamics

/-! ### Free Energy and Flow Variational Pressure -/

section FreeEnergyAndPressure

private lemma iterate_ae_eq_id {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
    (hae : ∀ᵐ x ∂μ, f x = x) : ∀ k : ℕ, ∀ᵐ x ∂μ, f^[k] x = x
  | 0 => Eventually.of_forall fun _ ↦ rfl
  | k + 1 => (iterate_ae_eq_id hae k).and hae |>.mono fun _ ⟨hk, hx⟩ ↦ by
      rw [Function.iterate_succ_apply', hk, hx]

private lemma dynamicalRefinement_inter_fixSet {X : Type*} (P : Finpartition (Set.univ : Set X))
    (f : X → X) : ∀ n : ℕ, 1 ≤ n →
      ∀ B ∈ (P.dynamicalRefinement f n).parts,
        B ∩ {x : X | ∀ j < n, f^[j] x = x} = ∅ ∨
        ∃ A ∈ P.parts, B ∩ {x : X | ∀ j < n, f^[j] x = x} =
          A ∩ {x : X | ∀ j < n, f^[j] x = x} := by
  intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction m with
  | zero =>
    intro B hB; rw [Finpartition.dynamicalRefinement_one] at hB; exact Or.inr ⟨B, hB, rfl⟩
  | succ m ih =>
    intro C hC
    rw [Nat.succ_add, Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf,
      Finset.mem_erase, Set.bot_eq_empty, Finset.mem_image] at hC
    rcases hC with ⟨_, ⟨A₁, D⟩, hAD, rfl⟩
    rcases Finset.mem_product.mp hAD with ⟨hA₁, hD⟩
    obtain ⟨_, B, hB, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD
    have hfix_sub : ∀ x ∈ {x : X | ∀ j < m + 1 + 1, f^[j] x = x},
        f x = x ∧ x ∈ {x : X | ∀ j < m + 1, f^[j] x = x} := fun x hx ↦
      ⟨by simpa using hx 1 (by omega), fun j hj ↦ hx j (by omega)⟩
    rcases ih B hB with hBempty | ⟨A₂, hA₂, hBeq⟩
    · left; ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨_, hfx⟩ hx; obtain ⟨hfx_eq, hx_prev⟩ := hfix_sub x hx
      have hmem : x ∈ B ∩ {x : X | ∀ j < m + 1, f^[j] x = x} := ⟨hfx_eq ▸ hfx, hx_prev⟩
      rw [hBempty] at hmem; exact hmem
    · by_cases hAeq : A₁ = A₂
      · subst hAeq; right; refine ⟨A₁, hA₁, ?_⟩; ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage]
        refine ⟨fun ⟨⟨hxA, _⟩, hx⟩ ↦ ⟨hxA, hx⟩, fun ⟨hxA, hx⟩ ↦ ?_⟩
        obtain ⟨hfx_eq, hx_prev⟩ := hfix_sub x hx
        have hxB : x ∈ B ∩ {x : X | ∀ j < m + 1, f^[j] x = x} := hBeq ▸ ⟨hxA, hx_prev⟩
        exact ⟨⟨hxA, hfx_eq.symm ▸ hxB.1⟩, hx⟩
      · left; ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨hxA₁, hfx⟩ hx; obtain ⟨hfx_eq, hx_prev⟩ := hfix_sub x hx
        have hxA₂ : x ∈ A₂ ∩ {x : X | ∀ j < m + 1, f^[j] x = x} :=
          hBeq ▸ ⟨hfx_eq ▸ hfx, hx_prev⟩
        exact Set.disjoint_left.mp (P.disjoint hA₁ hA₂ hAeq) hxA₁ hxA₂.1

private lemma measureReal_inter_of_ae_mem {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : ∀ᵐ x ∂μ, x ∈ S) (A : Set X) : μ.real (A ∩ S) = μ.real A := by
  have hcompl : μ Sᶜ = 0 := ae_iff.mp hS
  have hle : μ A ≤ μ (A ∩ S) := calc
    μ A ≤ μ (A ∩ S ∪ Sᶜ) := measure_mono fun x hx ↦ by
      by_cases hxS : x ∈ S
      · exact Or.inl ⟨hx, hxS⟩
      · exact Or.inr hxS
    _ ≤ μ (A ∩ S) + μ Sᶜ := measure_union_le _ _
    _ = μ (A ∩ S) := by rw [hcompl, add_zero]
  rw [Measure.real, Measure.real, le_antisymm (measure_mono Set.inter_subset_left) hle]

private lemma partitionEntropy_dynamicalRefinement_of_ae_eq_id {X : Type*} [MeasurableSpace X]
    {f : X → X} {μ : Measure X} (hae : ∀ᵐ x ∂μ, f x = x)
    (P : Finpartition (Set.univ : Set X)) {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.partitionEntropy μ (P.dynamicalRefinement f n) =
      MeasureTheory.partitionEntropy μ P := by
  classical
  let S : Set X := {x : X | ∀ j < n, f^[j] x = x}
  have hS : ∀ᵐ x ∂μ, x ∈ S :=
    (eventually_all.mpr fun j : Fin n ↦ iterate_ae_eq_id hae j.val).mono fun _ hx j hj ↦
      hx ⟨j, hj⟩
  have hmeas_zero : ∀ E : Set X, E ∩ S = ∅ → Real.negMulLog (μ.real E) = 0 :=
    fun E hE ↦ by
      rw [← measureReal_inter_of_ae_mem hS E, hE, measureReal_empty, Real.negMulLog_zero]
  let Q := P.dynamicalRefinement f n
  have hQ_class := dynamicalRefinement_inter_fixSet P f n hn
  have hsupQ : (⋃ B ∈ Q.parts, B) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using Q.sup_parts
  have hex_of_A :
      ∀ A ∈ P.parts, (A ∩ S).Nonempty → ∃ B ∈ Q.parts, B ∩ S = A ∩ S := by
    rintro A hAP ⟨x, hxA, hxS⟩
    obtain ⟨B, hBQ, hxB⟩ := Set.mem_iUnion₂.mp (hsupQ.symm ▸ Set.mem_univ x)
    obtain ⟨A', hA'P, hEq⟩ :=
      (hQ_class B hBQ).resolve_left (Set.ne_empty_iff_nonempty.mpr ⟨x, hxB, hxS⟩)
    have hA'eq : A' = A := by
      by_contra hne
      exact Set.disjoint_left.mp (P.disjoint hA'P hAP hne)
        (hEq ▸ (⟨hxB, hxS⟩ : x ∈ B ∩ S) : x ∈ A' ∩ S).1 hxA
    exact ⟨B, hBQ, hA'eq ▸ hEq⟩
  rw [MeasureTheory.partitionEntropy_def, MeasureTheory.partitionEntropy_def,
    ← Finset.sum_filter_add_sum_filter_not Q.parts (fun B ↦ (B ∩ S).Nonempty),
    Finset.sum_eq_zero (s := Q.parts.filter fun B ↦ ¬(B ∩ S).Nonempty) fun B hB ↦
      hmeas_zero B (Set.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hB).2), add_zero,
    ← Finset.sum_filter_add_sum_filter_not P.parts (fun A ↦ (A ∩ S).Nonempty),
    Finset.sum_eq_zero (s := P.parts.filter fun A ↦ ¬(A ∩ S).Nonempty) fun A hA ↦
      hmeas_zero A (Set.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hA).2), add_zero]
  refine Finset.sum_nbij'
    (fun B ↦ if h : ∃ A ∈ P.parts, B ∩ S = A ∩ S then Classical.choose h else ∅)
    (fun A ↦ if h : ∃ B ∈ Q.parts, B ∩ S = A ∩ S then Classical.choose h else ∅)
    ?_ ?_ ?_ ?_ ?_
  · intro B hB; rcases Finset.mem_filter.mp hB with ⟨hBQ, hBne⟩
    have hex : ∃ A ∈ P.parts, B ∩ S = A ∩ S :=
      (hQ_class B hBQ).resolve_left (Set.ne_empty_iff_nonempty.mpr hBne)
    simp only [hex, ↓reduceDIte]
    rcases Classical.choose_spec hex with ⟨hAP, hEq⟩
    exact Finset.mem_filter.mpr ⟨hAP, hEq ▸ hBne⟩
  · intro A hA; rcases Finset.mem_filter.mp hA with ⟨hAP, hAne⟩
    have hex : ∃ B ∈ Q.parts, B ∩ S = A ∩ S := hex_of_A A hAP hAne
    simp only [hex, ↓reduceDIte]
    rcases Classical.choose_spec hex with ⟨hBQ, hEq⟩
    exact Finset.mem_filter.mpr ⟨hBQ, hEq.symm ▸ hAne⟩
  · intro B hB; rcases Finset.mem_filter.mp hB with ⟨hBQ, ⟨x, hxB, hxS⟩⟩
    have hex₁ : ∃ A ∈ P.parts, B ∩ S = A ∩ S :=
      (hQ_class B hBQ).resolve_left (Set.ne_empty_iff_nonempty.mpr ⟨x, hxB, hxS⟩)
    rw [dite_eq_left_of_eq_true (eq_true hex₁)]
    set A := Classical.choose hex₁; rcases Classical.choose_spec hex₁ with ⟨_, hEq₁⟩
    have hex₂ : ∃ B' ∈ Q.parts, B' ∩ S = A ∩ S := ⟨B, hBQ, hEq₁⟩
    rw [dite_eq_left_of_eq_true (eq_true hex₂)]
    set B' := Classical.choose hex₂; rcases Classical.choose_spec hex₂ with ⟨hB'Q, hEq₂⟩
    have hxB' : x ∈ B' :=
      ((hEq₂.trans hEq₁.symm) ▸ (⟨hxB, hxS⟩ : x ∈ B ∩ S) : x ∈ B' ∩ S).1
    by_contra hne; exact Set.disjoint_left.mp (Q.disjoint hB'Q hBQ hne) hxB' hxB
  · intro A hA; rcases Finset.mem_filter.mp hA with ⟨hAP, ⟨x, hxA, hxS⟩⟩
    have hex₁ : ∃ B' ∈ Q.parts, B' ∩ S = A ∩ S := hex_of_A A hAP ⟨x, hxA, hxS⟩
    rw [dite_eq_left_of_eq_true (eq_true hex₁)]
    set B' := Classical.choose hex₁; rcases Classical.choose_spec hex₁ with ⟨_, hEq₁⟩
    have hex₂ : ∃ A'' ∈ P.parts, B' ∩ S = A'' ∩ S := ⟨A, hAP, hEq₁⟩
    rw [dite_eq_left_of_eq_true (eq_true hex₂)]
    set A'' := Classical.choose hex₂; rcases Classical.choose_spec hex₂ with ⟨hA''P, hEq₂⟩
    have hxA'' : x ∈ A'' :=
      ((hEq₂.symm.trans hEq₁) ▸ (⟨hxA, hxS⟩ : x ∈ A ∩ S) : x ∈ A'' ∩ S).1
    by_contra hne; exact Set.disjoint_left.mp (P.disjoint hA''P hAP hne) hxA'' hxA
  · intro B hB; rcases Finset.mem_filter.mp hB with ⟨hBQ, hBne⟩
    have hex : ∃ A ∈ P.parts, B ∩ S = A ∩ S :=
      (hQ_class B hBQ).resolve_left (Set.ne_empty_iff_nonempty.mpr hBne)
    simp only [hex, ↓reduceDIte]
    set A := Classical.choose hex; rcases Classical.choose_spec hex with ⟨_, hEq⟩
    rw [← measureReal_inter_of_ae_mem hS B, hEq, measureReal_inter_of_ae_mem hS A]

/-- Any transformation `f : X → X` equal `μ`-almost everywhere to the identity on a probability
space has zero Kolmogorov–Sinai metric entropy. -/
theorem kolmogorovSinaiEntropy_eq_zero_of_ae_eq_id {X : Type*} [MeasurableSpace X]
    {f : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hae : ∀ᵐ x ∂μ, f x = x) :
    MeasureTheory.kolmogorovSinaiEntropy f μ = 0 := by
  have hdpe : ∀ P : Finpartition (Set.univ : Set X),
      MeasureTheory.dynamicalPartitionEntropy f μ P = 0 := fun P ↦ by
    refine le_antisymm ?_ (MeasureTheory.dynamicalPartitionEntropy_nonneg f P)
    have ht : Tendsto
        (fun n : ℕ ↦ MeasureTheory.partitionEntropy μ P / (n : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine ge_of_tendsto ht ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hbdd : BddBelow ((fun m : ℕ ↦
        MeasureTheory.partitionEntropy μ (P.dynamicalRefinement f m) / (m : ℝ)) '' Set.Ici 1) :=
      ⟨0, by rintro _ ⟨m, _, rfl⟩
             exact div_nonneg (MeasureTheory.partitionEntropy_nonneg _) (Nat.cast_nonneg m)⟩
    rw [MeasureTheory.dynamicalPartitionEntropy_def]
    exact (csInf_le hbdd ⟨n, Set.mem_Ici.mpr hn, rfl⟩).trans_eq
      (by dsimp only; rw [partitionEntropy_dynamicalRefinement_of_ae_eq_id hae P hn])
  simp [MeasureTheory.kolmogorovSinaiEntropy_def, hdpe]

/-- Measure-theoretic free energy `h_μ(f).toReal + ∫ ψ dμ` of a transformation `f` and
observable `ψ` with respect to a measure `μ`. -/
noncomputable def measureFreeEnergy {X : Type*} [MeasurableSpace X]
    (f : X → X) (ψ : X → ℝ) (μ : Measure X) : ℝ :=
  (MeasureTheory.kolmogorovSinaiEntropy f μ).toReal + ∫ x, ψ x ∂μ

lemma measureFreeEnergy_def {X : Type*} [MeasurableSpace X]
    (f : X → X) (ψ : X → ℝ) (μ : Measure X) :
    measureFreeEnergy f ψ μ =
      (MeasureTheory.kolmogorovSinaiEntropy f μ).toReal + ∫ x, ψ x ∂μ := rfl

/-- Free energy at the zero potential reduces to real Kolmogorov–Sinai metric entropy. -/
@[simp, grind =]
theorem measureFreeEnergy_zero {X : Type*} [MeasurableSpace X] (f : X → X) (μ : Measure X) :
    measureFreeEnergy f 0 μ = (MeasureTheory.kolmogorovSinaiEntropy f μ).toReal := by
  simp [measureFreeEnergy_def]

/-- Free energy of a constant potential `c` on a probability space equals `h_μ(f).toReal + c`. -/
theorem measureFreeEnergy_const {X : Type*} [MeasurableSpace X] (f : X → X) (c : ℝ)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    measureFreeEnergy f (fun _ ↦ c) μ =
      (MeasureTheory.kolmogorovSinaiEntropy f μ).toReal + c := by
  rw [measureFreeEnergy_def, integral_const, probReal_univ, one_smul]

/-- Adding an integrable coboundary `u ∘ f - u` preserves measure-theoretic free energy under a
measure-preserving map `f`. -/
theorem measureFreeEnergy_add_coboundary {X : Type*} [MeasurableSpace X]
    {f : X → X} {ψ u : X → ℝ} {μ : Measure X}
    (hf : MeasurePreserving f μ μ) (hψ : Integrable ψ μ) (hu : Integrable u μ) :
    measureFreeEnergy f (fun x ↦ ψ x + (u (f x) - u x)) μ = measureFreeEnergy f ψ μ := by
  have hu' : Integrable u (μ.map f) := by rwa [hf.map_eq]
  have huf : Integrable (fun x ↦ u (f x)) μ :=
    (integrable_map_measure hu'.aestronglyMeasurable hf.aemeasurable).mp hu'
  have hdiff : Integrable (fun x ↦ u (f x) - u x) μ := huf.sub hu
  have hint_eq : ∫ x, u (f x) ∂μ = ∫ x, u x ∂μ := by
    have h := integral_map hf.aemeasurable hu'.aestronglyMeasurable
    rw [hf.map_eq] at h; exact h.symm
  rw [measureFreeEnergy_def, measureFreeEnergy_def, integral_add hψ hdiff,
    integral_sub huf hu, hint_eq, sub_self, add_zero]

/-- Adding a bounded measurable coboundary `u ∘ f - u` preserves measure-theoretic free energy
under a measure-preserving map `f` on a finite measure space. -/
theorem measureFreeEnergy_add_coboundary_of_bounded {X : Type*} [MeasurableSpace X]
    {f : X → X} {ψ u : X → ℝ} {μ : Measure X} [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) (hψ : Integrable ψ μ) (hu : Measurable u)
    (hbdd : ∃ C : ℝ, ∀ x, |u x| ≤ C) :
    measureFreeEnergy f (fun x ↦ ψ x + (u (f x) - u x)) μ = measureFreeEnergy f ψ μ := by
  obtain ⟨C, hC⟩ := hbdd
  exact measureFreeEnergy_add_coboundary hf hψ
    (Integrable.of_bound hu.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x))

/-- When `f = id` `μ`-almost everywhere on a probability space, free energy reduces to the integral
of the potential. -/
theorem measureFreeEnergy_eq_integral_of_ae_eq_id {X : Type*} [MeasurableSpace X]
    {f : X → X} {ψ : X → ℝ} {μ : Measure X} [IsProbabilityMeasure μ]
    (hae : ∀ᵐ x ∂μ, f x = x) :
    measureFreeEnergy f ψ μ = ∫ x, ψ x ∂μ := by
  rw [measureFreeEnergy_def, kolmogorovSinaiEntropy_eq_zero_of_ae_eq_id hae, ENNReal.toReal_zero,
    zero_add]

/-- Flow-invariant probability measures supported on `Λ` for which `ϕ` is integrable. -/
def flowInvariantProbMeasures {M : Type*} [MeasurableSpace M]
    (g : ℝ → M → M) (Λ : Set M) (ϕ : M → ℝ) : Set (Measure M) :=
  {μ | IsProbabilityMeasure μ ∧ (∀ t : ℝ, MeasurePreserving (g t) μ μ) ∧
    μ Λᶜ = 0 ∧ Integrable ϕ μ}

lemma flowInvariantProbMeasures_def {M : Type*} [MeasurableSpace M]
    (g : ℝ → M → M) (Λ : Set M) (ϕ : M → ℝ) :
    flowInvariantProbMeasures g Λ ϕ =
      {μ | IsProbabilityMeasure μ ∧ (∀ t : ℝ, MeasurePreserving (g t) μ μ) ∧
        μ Λᶜ = 0 ∧ Integrable ϕ μ} := rfl

@[simp, grind =]
lemma mem_flowInvariantProbMeasures_iff {M : Type*} [MeasurableSpace M]
    {g : ℝ → M → M} {Λ : Set M} {ϕ : M → ℝ} {μ : Measure M} :
    μ ∈ flowInvariantProbMeasures g Λ ϕ ↔
      IsProbabilityMeasure μ ∧ (∀ t : ℝ, MeasurePreserving (g t) μ μ) ∧
        μ Λᶜ = 0 ∧ Integrable ϕ μ := Iff.rfl

/-- Measure-theoretic variational pressure of a continuous-time flow `g` on `Λ` for potential `ϕ`,
defined as the supremum of time-`1` free energies over `flowInvariantProbMeasures g Λ ϕ`. -/
noncomputable def flowMeasureVarPressure {M : Type*} [MeasurableSpace M]
    (g : ℝ → M → M) (Λ : Set M) (ϕ : M → ℝ) : ℝ :=
  sSup ((measureFreeEnergy (g 1) ϕ) '' flowInvariantProbMeasures g Λ ϕ)

lemma flowMeasureVarPressure_def {M : Type*} [MeasurableSpace M]
    (g : ℝ → M → M) (Λ : Set M) (ϕ : M → ℝ) :
    flowMeasureVarPressure g Λ ϕ =
      sSup ((measureFreeEnergy (g 1) ϕ) '' flowInvariantProbMeasures g Λ ϕ) := rfl

/-- When the free-energy image is bounded above, every admissible flow-invariant probability
measure has free energy bounded above by `flowMeasureVarPressure g Λ ϕ`. -/
theorem le_flowMeasureVarPressure_of_bddAbove {M : Type*} [MeasurableSpace M]
    {g : ℝ → M → M} {Λ : Set M} {ϕ : M → ℝ} {μ : Measure M}
    (hbdd : BddAbove ((measureFreeEnergy (g 1) ϕ) '' flowInvariantProbMeasures g Λ ϕ))
    (hμ : μ ∈ flowInvariantProbMeasures g Λ ϕ) :
    measureFreeEnergy (g 1) ϕ μ ≤ flowMeasureVarPressure g Λ ϕ :=
  le_csSup hbdd ⟨μ, hμ, rfl⟩

/-- If `μ₀` is the unique measure in `flowInvariantProbMeasures g Λ ϕ`, then
`flowMeasureVarPressure g Λ ϕ` equals `measureFreeEnergy (g 1) ϕ μ₀`. -/
theorem flowMeasureVarPressure_eq_of_unique_measure {M : Type*} [MeasurableSpace M]
    {g : ℝ → M → M} {Λ : Set M} {ϕ : M → ℝ} {μ₀ : Measure M}
    (hμ₀ : μ₀ ∈ flowInvariantProbMeasures g Λ ϕ)
    (huniq : ∀ μ ∈ flowInvariantProbMeasures g Λ ϕ, μ = μ₀) :
    flowMeasureVarPressure g Λ ϕ = measureFreeEnergy (g 1) ϕ μ₀ := by
  have himg : (measureFreeEnergy (g 1) ϕ) '' flowInvariantProbMeasures g Λ ϕ =
      {measureFreeEnergy (g 1) ϕ μ₀} := by
    ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨μ, hμ, hr⟩ ↦ by rw [← hr, huniq μ hμ],
      fun hr ↦ ⟨μ₀, hμ₀, hr.symm⟩⟩
  rw [flowMeasureVarPressure_def, himg, csSup_singleton]

/-- For the identity flow on a singleton `{x₀}`, the unique invariant probability measure is the
Dirac mass `Measure.dirac x₀`, and the variational pressure equals `ϕ x₀`. -/
theorem flowMeasureVarPressure_id_singleton {M : Type*} [MeasurableSpace M]
    [MeasurableSingletonClass M] (x₀ : M) (ϕ : M → ℝ) :
    flowMeasureVarPressure (fun _ x ↦ x) {x₀} ϕ = ϕ x₀ := by
  have hint : Integrable ϕ (Measure.dirac x₀) := integrable_dirac (by simp)
  have hmem : Measure.dirac x₀ ∈ flowInvariantProbMeasures (fun _ x ↦ x) {x₀} ϕ :=
    ⟨inferInstance, fun _ ↦ MeasurePreserving.id _, by simp, hint⟩
  have huniq :
      ∀ μ ∈ flowInvariantProbMeasures (fun _ x ↦ x) {x₀} ϕ, μ = Measure.dirac x₀ := by
    rintro μ ⟨hprob, _, hsupp, _⟩
    ext s hs
    by_cases hx : x₀ ∈ s
    · have hsub : sᶜ ⊆ {x₀}ᶜ := fun y hy hEq ↦ hy (by rwa [Set.mem_singleton_iff.mp hEq])
      have hsc : μ sᶜ = 0 := measure_mono_null hsub hsupp
      have h1 : μ s = 1 := by
        have hadd := measure_add_measure_compl (μ := μ) hs
        rw [hsc, add_zero, measure_univ] at hadd; exact hadd
      simp [h1, hx]
    · have hsub : s ⊆ {x₀}ᶜ := fun y hy hEq ↦ hx (by rwa [← Set.mem_singleton_iff.mp hEq])
      have hs0 : μ s = 0 := measure_mono_null hsub hsupp
      simp [hs0, hx]
  rw [flowMeasureVarPressure_eq_of_unique_measure hmem huniq,
    measureFreeEnergy_eq_integral_of_ae_eq_id (Eventually.of_forall fun _ ↦ rfl),
    integral_dirac ϕ x₀]

end FreeEnergyAndPressure

/-! ### Smooth $C^r$ Flows and Riemannian Norms -/

section SmoothFlowsAndRiemannianNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Predicate asserting that `φ : ℝ → (M ≃ₘ^r M)` is a jointly $C^r$ one-parameter flow
($r \ge 1$) generated by the continuous vector field `X`. -/
def IsCrFlow (r : ℕ∞ω) (φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M))
    (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) : Prop :=
  1 ≤ r ∧ (∀ x : M, φ 0 x = x) ∧
  (∀ s t : ℝ, ∀ x : M, φ (s + t) x = φ s (φ t x)) ∧
  ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) r (fun p : ℝ × M ↦ φ p.1 p.2) ∧
  Continuous (fun x : M ↦ TotalSpace.mk' E x (X x)) ∧
  ∀ x : M, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ ↦ φ t x) 0
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X x))

section IsCrFlowAPI
variable {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}

lemma isCrFlow_def :
    IsCrFlow r φ X = (1 ≤ r ∧ (∀ x : M, φ 0 x = x) ∧
      (∀ s t : ℝ, ∀ x : M, φ (s + t) x = φ s (φ t x)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) r
        (fun p : ℝ × M ↦ φ p.1 p.2) ∧
      Continuous (fun x : M ↦ TotalSpace.mk' E x (X x)) ∧
      ∀ x : M, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ ↦ φ t x) 0
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X x))) := rfl

@[simp, grind =] lemma isCrFlow_iff :
    IsCrFlow r φ X ↔ 1 ≤ r ∧ (∀ x : M, φ 0 x = x) ∧
      (∀ s t : ℝ, ∀ x : M, φ (s + t) x = φ s (φ t x)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) r
        (fun p : ℝ × M ↦ φ p.1 p.2) ∧
      Continuous (fun x : M ↦ TotalSpace.mk' E x (X x)) ∧
      ∀ x : M, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ ↦ φ t x) 0
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X x)) := Iff.rfl

/-- A $C^r$ flow has regularity $r \ge 1$. -/
theorem IsCrFlow.one_le (h : IsCrFlow r φ X) : 1 ≤ r := h.1

/-- Time-zero evaluation of a $C^r$ flow is the identity map. -/
theorem IsCrFlow.zero_apply (h : IsCrFlow r φ X) (x : M) : φ 0 x = x := h.2.1 x

/-- Time-additivity `φ (s + t) x = φ s (φ t x)` of a $C^r$ flow. -/
theorem IsCrFlow.add_apply (h : IsCrFlow r φ X) (s t : ℝ) (x : M) :
    φ (s + t) x = φ s (φ t x) := h.2.2.1 s t x

/-- Joint $C^r$ regularity of `(t, x) ↦ φ t x`. -/
theorem IsCrFlow.contMDiff (h : IsCrFlow r φ X) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) r (fun p : ℝ × M ↦ φ p.1 p.2) :=
  h.2.2.2.1

/-- Continuity of the generating tangent vector field section of a $C^r$ flow. -/
theorem IsCrFlow.continuous_vectorField (h : IsCrFlow r φ X) :
    Continuous (fun x : M ↦ TotalSpace.mk' E x (X x)) := h.2.2.2.2.1

/-- Infinitesimal generator identity $\frac{d}{dt}|_{t=0} \varphi^t(x) = X(x)$ for a $C^r$ flow. -/
theorem IsCrFlow.hasMFDerivAt_zero (h : IsCrFlow r φ X) (x : M) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ ↦ φ t x) 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X x)) := h.2.2.2.2.2 x

/-- For a $C^r$ flow `φ`, the inverse diffeomorphism `(φ t).symm` coincides with `φ (-t)`. -/
theorem IsCrFlow.symm_apply (h : IsCrFlow r φ X) (t : ℝ) (x : M) :
    (φ t).symm x = φ (-t) x := by
  have hcomp : φ t (φ (-t) x) = x := by rw [← h.add_apply, add_neg_cancel, h.zero_apply]
  exact ((congrArg (φ t).symm hcomp).symm.trans ((φ t).symm_apply_apply (φ (-t) x)))

end IsCrFlowAPI

/-- Riemannian norm `‖v‖_g = √(g_x(v, v))` of a tangent vector `v ∈ T_x M` induced by a
smooth Riemannian metric `g`. -/
noncomputable def riemannianNorm
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (x : M) (v : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  Real.sqrt (g.inner x v v)

section RiemannianNormAPI
variable
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))

lemma riemannianNorm_def (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    riemannianNorm g x v = Real.sqrt (g.inner x v v) := rfl

/-- The Riemannian norm of any tangent vector is nonnegative. -/
theorem riemannianNorm_nonneg (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    0 ≤ riemannianNorm g x v :=
  Real.sqrt_nonneg _

/-- The Riemannian norm of the zero tangent vector is zero. -/
@[simp, grind =] theorem riemannianNorm_zero (x : M) : riemannianNorm g x 0 = 0 := by
  simp [riemannianNorm_def]

/-- The squared Riemannian norm recovers the quadratic form `g.inner x v v`. -/
theorem riemannianNorm_sq (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    riemannianNorm g x v ^ 2 = g.inner x v v := by
  rw [riemannianNorm_def, Real.sq_sqrt]
  by_cases hv : v = 0
  · subst hv; simp
  · exact (g.pos x v hv).le

/-- Every nonzero tangent vector has strictly positive Riemannian norm. -/
theorem riemannianNorm_pos_of_ne_zero (x : M) {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ≠ 0) :
    0 < riemannianNorm g x v :=
  Real.sqrt_pos.mpr (g.pos x v hv)

/-- Positive homogeneity of the Riemannian norm: `‖c • v‖_g = |c| * ‖v‖_g`. -/
@[simp] theorem riemannianNorm_smul (x : M) (c : ℝ) (v : TangentSpace 𝓘(ℝ, E) x) :
    riemannianNorm g x (c • v) = |c| * riemannianNorm g x v := by
  rw [riemannianNorm_def, riemannianNorm_def]
  have hinner : g.inner x (c • v) (c • v) = c ^ 2 * g.inner x v v := by
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  rw [hinner, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- A tangent vector has zero Riemannian norm if and only if it is the zero vector. -/
@[simp, grind =] theorem riemannianNorm_eq_zero_iff (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    riemannianNorm g x v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun hv ↦ hv ▸ riemannianNorm_zero g x⟩
  by_contra hv; exact (riemannianNorm_pos_of_ne_zero g x hv).ne' h

end RiemannianNormAPI
end SmoothFlowsAndRiemannianNorm

/-! ### Uniformly Hyperbolic Flow Sets, Basic Sets, and Axiom A Flows -/

section FlowPeriodicPts

/-- Set of periodic points of a continuous-time flow `g` (admitting a strictly positive period). -/
def flowPeriodicPts {M : Type*} (g : ℝ → M → M) : Set M := {x | ∃ T > 0, g T x = x}

lemma flowPeriodicPts_def {M : Type*} (g : ℝ → M → M) :
    flowPeriodicPts g = {x | ∃ T > 0, g T x = x} := rfl

@[simp, grind =] lemma mem_flowPeriodicPts_iff {M : Type*} {g : ℝ → M → M} {x : M} :
    x ∈ flowPeriodicPts g ↔ ∃ T > 0, g T x = x := Iff.rfl

end FlowPeriodicPts

section TopologicalFlowSets
variable {M : Type*} [TopologicalSpace M]

/-- Local maximality (isolation) of a subset `Λ ⊆ M` under a continuous-time flow `g`: there is
an open neighborhood `U ⊇ Λ` whose maximal invariant subset inside `closure U` is `Λ`. -/
def IsLocallyMaximalFlowSet (g : ℝ → M → M) (Λ : Set M) : Prop :=
  ∃ U : Set M, IsOpen U ∧ Λ ⊆ U ∧ (⋂ t : ℝ, g t '' closure U) = Λ

lemma isLocallyMaximalFlowSet_def (g : ℝ → M → M) (Λ : Set M) :
    IsLocallyMaximalFlowSet g Λ =
      (∃ U : Set M, IsOpen U ∧ Λ ⊆ U ∧ (⋂ t : ℝ, g t '' closure U) = Λ) := rfl

@[simp, grind =] lemma isLocallyMaximalFlowSet_iff {g : ℝ → M → M} {Λ : Set M} :
    IsLocallyMaximalFlowSet g Λ ↔
      ∃ U : Set M, IsOpen U ∧ Λ ⊆ U ∧ (⋂ t : ℝ, g t '' closure U) = Λ := Iff.rfl

/-- Topological transitivity of a flow `g` restricted to `Λ ⊆ M`: `Λ` is nonempty and every pair
of open sets meeting `Λ` is connected by some time-`t` map `g t`. -/
def IsTopologicallyTransitiveFlowOn (g : ℝ → M → M) (Λ : Set M) : Prop :=
  Λ.Nonempty ∧ ∀ U V : Set M, IsOpen U → IsOpen V →
    (U ∩ Λ).Nonempty → (V ∩ Λ).Nonempty →
    ∃ t : ℝ, (g t '' (U ∩ Λ) ∩ (V ∩ Λ)).Nonempty

lemma isTopologicallyTransitiveFlowOn_def (g : ℝ → M → M) (Λ : Set M) :
    IsTopologicallyTransitiveFlowOn g Λ =
      (Λ.Nonempty ∧ ∀ U V : Set M, IsOpen U → IsOpen V →
        (U ∩ Λ).Nonempty → (V ∩ Λ).Nonempty →
        ∃ t : ℝ, (g t '' (U ∩ Λ) ∩ (V ∩ Λ)).Nonempty) := rfl

@[simp, grind =] lemma isTopologicallyTransitiveFlowOn_iff {g : ℝ → M → M} {Λ : Set M} :
    IsTopologicallyTransitiveFlowOn g Λ ↔
      Λ.Nonempty ∧ ∀ U V : Set M, IsOpen U → IsOpen V →
        (U ∩ Λ).Nonempty → (V ∩ Λ).Nonempty →
        ∃ t : ℝ, (g t '' (U ∩ Λ) ∩ (V ∩ Λ)).Nonempty := Iff.rfl

/-- Nonwandering set `Ω(g)` of a continuous-time flow `g : ℝ → M → M`. -/
def flowNonwanderingSet (g : ℝ → M → M) : Set M :=
  {x | ∀ U : Set M, IsOpen U → x ∈ U →
    ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ (g t '' U ∩ U).Nonempty}

lemma flowNonwanderingSet_def (g : ℝ → M → M) :
    flowNonwanderingSet g =
      {x | ∀ U : Set M, IsOpen U → x ∈ U →
        ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ (g t '' U ∩ U).Nonempty} := rfl

@[simp, grind =] lemma mem_flowNonwanderingSet_iff {g : ℝ → M → M} {x : M} :
    x ∈ flowNonwanderingSet g ↔
      ∀ U : Set M, IsOpen U → x ∈ U →
        ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ (g t '' U ∩ U).Nonempty := Iff.rfl

/-- The nonwandering set `flowNonwanderingSet g` is always closed. -/
theorem isClosed_flowNonwanderingSet (g : ℝ → M → M) : IsClosed (flowNonwanderingSet g) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [Set.mem_compl_iff, mem_flowNonwanderingSet_iff, not_forall, not_exists, not_and] at hx
  obtain ⟨U, hUo, hxU, T, hT⟩ := hx
  refine Filter.mem_of_superset (hUo.mem_nhds hxU) fun y hyU hy ↦ ?_
  obtain ⟨t, ht, hne⟩ := hy U hUo hyU T; exact hT t ht hne

/-- Every periodic point of an additive flow belongs to its nonwandering set. -/
theorem flowPeriodicPts_subset_flowNonwanderingSet {g : ℝ → M → M}
    (h0 : ∀ x, g 0 x = x) (hadd : ∀ s t x, g (s + t) x = g s (g t x)) :
    flowPeriodicPts g ⊆ flowNonwanderingSet g := by
  intro x ⟨T, hTpos, hTx⟩ U _ hxU T₀
  have hmul : ∀ n : ℕ, g ((n : ℝ) * T) x = x := fun n ↦ by
    induction n with
    | zero => simpa using h0 x
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hadd, hTx, ih]
  obtain ⟨n, hn⟩ := exists_nat_gt (T₀ / T)
  exact ⟨(n : ℝ) * T, ((div_lt_iff₀ hTpos).mp hn).le, x, ⟨x, hxU, hmul n⟩, hxU⟩

end TopologicalFlowSets

section HyperbolicBasicSetsAndAxiomA
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {r : ℕ∞ω}

/-- Explicit witnessing predicate that `Λ ⊆ M` is a uniformly hyperbolic compact nonempty
invariant set without equilibria for a $C^r$ flow `(φ, X)` with invariant splitting
`T_x M = Es x ⊕ Eu x ⊕ ℝ X(x)` and contraction constants `(C, lam)`. -/
def IsUniformlyHyperbolicFlowSetWith
    (φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M))
    (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (Λ : Set M)
    (Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)) (C lam : ℝ) : Prop :=
  IsCrFlow r φ X ∧ IsCompact Λ ∧ Λ.Nonempty ∧
  (∀ t : ℝ, (fun x ↦ φ t x) '' Λ = Λ) ∧ (∀ x ∈ Λ, X x ≠ 0) ∧
  1 ≤ C ∧ 0 < lam ∧
  (∀ x ∈ Λ, Es x ⊓ Eu x = ⊥) ∧
  (∀ x ∈ Λ, (Es x ⊔ Eu x) ⊓ Submodule.span ℝ {X x} = ⊥) ∧
  (∀ x ∈ Λ, Es x ⊔ Eu x ⊔ Submodule.span ℝ {X x} = ⊤) ∧
  (∀ t : ℝ, ∀ x ∈ Λ,
    Submodule.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x).toLinearMap (Es x) = Es (φ t x)) ∧
  (∀ t : ℝ, ∀ x ∈ Λ,
    Submodule.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x).toLinearMap (Eu x) = Eu (φ t x)) ∧
  (∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Es x,
    riemannianNorm g (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) ≤
      C * Real.exp (-lam * t) * riemannianNorm g x v) ∧
  (∀ x ∈ Λ, ∀ t : ℝ, t ≤ 0 → ∀ w ∈ Eu x,
    riemannianNorm g (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x w) ≤
      C * Real.exp (lam * t) * riemannianNorm g x w)

/-- Predicate stating that `Λ ⊆ M` is a uniformly hyperbolic compact nonempty invariant set
without equilibria for the $C^r$ flow `(φ, X)` on `(M, g)`. -/
def IsUniformlyHyperbolicFlowSet
    (φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M))
    (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (Λ : Set M) : Prop :=
  ∃ Es Eu C lam, IsUniformlyHyperbolicFlowSetWith φ X g Λ Es Eu C lam

/-- Intrinsic hyperbolic basic-set predicate for a $C^r$ flow `(φ, X)` on `(M, g)`: uniform
hyperbolicity without equilibria on `Λ`, local maximality, topological transitivity, and density
of periodic points inside `Λ`. -/
def IsHyperbolicFlowBasicSet
    (φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M))
    (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (Λ : Set M) : Prop :=
  IsUniformlyHyperbolicFlowSet φ X g Λ ∧
  IsLocallyMaximalFlowSet (fun t x ↦ φ t x) Λ ∧
  IsTopologicallyTransitiveFlowOn (fun t x ↦ φ t x) Λ ∧
  Λ ⊆ closure (flowPeriodicPts (fun t x ↦ φ t x) ∩ Λ)

/-- Smale's Axiom A condition for a $C^r$ flow `(φ, X)` on `(M, g)`: the nonwandering set is
uniformly hyperbolic without equilibria and periodic points are dense in the nonwandering set. -/
def SatisfiesFlowAxiomA
    (φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M))
    (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)) :
    Prop :=
  IsUniformlyHyperbolicFlowSet φ X g (flowNonwanderingSet (fun t x ↦ φ t x)) ∧
  flowNonwanderingSet (fun t x ↦ φ t x) ⊆ closure (flowPeriodicPts (fun t x ↦ φ t x))

/-- Predicate stating that `(φ, X)` is a $C^r$ Smale Axiom A flow on `(M, g)` and `Λ ⊆ M` is a
hyperbolic basic set of `φ`. -/
def IsAxiomAFlowBasicSet
    (φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M))
    (X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (Λ : Set M) : Prop :=
  SatisfiesFlowAxiomA φ X g ∧ IsHyperbolicFlowBasicSet φ X g Λ

section API
variable {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}

lemma isUniformlyHyperbolicFlowSetWith_def :
    IsUniformlyHyperbolicFlowSetWith φ X g Λ Es Eu C lam =
      (IsCrFlow r φ X ∧ IsCompact Λ ∧ Λ.Nonempty ∧
      (∀ t : ℝ, (fun x ↦ φ t x) '' Λ = Λ) ∧ (∀ x ∈ Λ, X x ≠ 0) ∧
      1 ≤ C ∧ 0 < lam ∧
      (∀ x ∈ Λ, Es x ⊓ Eu x = ⊥) ∧
      (∀ x ∈ Λ, (Es x ⊔ Eu x) ⊓ Submodule.span ℝ {X x} = ⊥) ∧
      (∀ x ∈ Λ, Es x ⊔ Eu x ⊔ Submodule.span ℝ {X x} = ⊤) ∧
      (∀ t : ℝ, ∀ x ∈ Λ,
        Submodule.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x).toLinearMap (Es x) =
          Es (φ t x)) ∧
      (∀ t : ℝ, ∀ x ∈ Λ,
        Submodule.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x).toLinearMap (Eu x) =
          Eu (φ t x)) ∧
      (∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Es x,
        riemannianNorm g (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) ≤
          C * Real.exp (-lam * t) * riemannianNorm g x v) ∧
      (∀ x ∈ Λ, ∀ t : ℝ, t ≤ 0 → ∀ w ∈ Eu x,
        riemannianNorm g (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x w) ≤
          C * Real.exp (lam * t) * riemannianNorm g x w)) := rfl

@[grind =] lemma isUniformlyHyperbolicFlowSetWith_iff :
    IsUniformlyHyperbolicFlowSetWith φ X g Λ Es Eu C lam ↔
      IsCrFlow r φ X ∧ IsCompact Λ ∧ Λ.Nonempty ∧
      (∀ t : ℝ, (fun x ↦ φ t x) '' Λ = Λ) ∧ (∀ x ∈ Λ, X x ≠ 0) ∧
      1 ≤ C ∧ 0 < lam ∧
      (∀ x ∈ Λ, Es x ⊓ Eu x = ⊥) ∧
      (∀ x ∈ Λ, (Es x ⊔ Eu x) ⊓ Submodule.span ℝ {X x} = ⊥) ∧
      (∀ x ∈ Λ, Es x ⊔ Eu x ⊔ Submodule.span ℝ {X x} = ⊤) ∧
      (∀ t : ℝ, ∀ x ∈ Λ,
        Submodule.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x).toLinearMap (Es x) =
          Es (φ t x)) ∧
      (∀ t : ℝ, ∀ x ∈ Λ,
        Submodule.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x).toLinearMap (Eu x) =
          Eu (φ t x)) ∧
      (∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Es x,
        riemannianNorm g (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x v) ≤
          C * Real.exp (-lam * t) * riemannianNorm g x v) ∧
      (∀ x ∈ Λ, ∀ t : ℝ, t ≤ 0 → ∀ w ∈ Eu x,
        riemannianNorm g (φ t x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ t) x w) ≤
          C * Real.exp (lam * t) * riemannianNorm g x w) := Iff.rfl

/-- Backward-time contraction along the unstable subbundle expressed for `t ≥ 0`. -/
theorem IsUniformlyHyperbolicFlowSetWith.norm_mfderiv_neg_le_of_mem_Eu
    (h : IsUniformlyHyperbolicFlowSetWith φ X g Λ Es Eu C lam)
    {x : M} (hx : x ∈ Λ) {t : ℝ} (ht : 0 ≤ t)
    {w : TangentSpace 𝓘(ℝ, E) x} (hw : w ∈ Eu x) :
    riemannianNorm g (φ (-t) x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (-t)) x w) ≤
      C * Real.exp (-lam * t) * riemannianNorm g x w := by
  have hneg := h.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx (-t) (neg_nonpos.mpr ht) w hw
  simpa [mul_neg, neg_mul] using hneg

lemma isUniformlyHyperbolicFlowSet_def :
    IsUniformlyHyperbolicFlowSet φ X g Λ =
      (∃ Es Eu C lam, IsUniformlyHyperbolicFlowSetWith φ X g Λ Es Eu C lam) := rfl

@[grind =] lemma isUniformlyHyperbolicFlowSet_iff :
    IsUniformlyHyperbolicFlowSet φ X g Λ ↔
      ∃ Es Eu C lam, IsUniformlyHyperbolicFlowSetWith φ X g Λ Es Eu C lam := Iff.rfl

lemma isHyperbolicFlowBasicSet_def :
    IsHyperbolicFlowBasicSet φ X g Λ =
      (IsUniformlyHyperbolicFlowSet φ X g Λ ∧
      IsLocallyMaximalFlowSet (fun t x ↦ φ t x) Λ ∧
      IsTopologicallyTransitiveFlowOn (fun t x ↦ φ t x) Λ ∧
      Λ ⊆ closure (flowPeriodicPts (fun t x ↦ φ t x) ∩ Λ)) := rfl

@[grind =] lemma isHyperbolicFlowBasicSet_iff :
    IsHyperbolicFlowBasicSet φ X g Λ ↔
      IsUniformlyHyperbolicFlowSet φ X g Λ ∧
      IsLocallyMaximalFlowSet (fun t x ↦ φ t x) Λ ∧
      IsTopologicallyTransitiveFlowOn (fun t x ↦ φ t x) Λ ∧
      Λ ⊆ closure (flowPeriodicPts (fun t x ↦ φ t x) ∩ Λ) := Iff.rfl

/-- Every hyperbolic flow basic set is contained in the nonwandering set of the flow. -/
theorem IsHyperbolicFlowBasicSet.subset_flowNonwanderingSet
    (h : IsHyperbolicFlowBasicSet φ X g Λ) :
    Λ ⊆ flowNonwanderingSet (fun t x ↦ φ t x) := by
  rcases h.1 with ⟨_, _, _, _, hcr, -⟩
  exact h.2.2.2.trans (closure_minimal
    (inter_subset_left.trans (flowPeriodicPts_subset_flowNonwanderingSet
      hcr.zero_apply hcr.add_apply))
    (isClosed_flowNonwanderingSet (fun t x ↦ φ t x)))

lemma satisfiesFlowAxiomA_def :
    SatisfiesFlowAxiomA φ X g =
      (IsUniformlyHyperbolicFlowSet φ X g (flowNonwanderingSet (fun t x ↦ φ t x)) ∧
      flowNonwanderingSet (fun t x ↦ φ t x) ⊆
        closure (flowPeriodicPts (fun t x ↦ φ t x))) := rfl

@[grind =] lemma satisfiesFlowAxiomA_iff :
    SatisfiesFlowAxiomA φ X g ↔
      IsUniformlyHyperbolicFlowSet φ X g (flowNonwanderingSet (fun t x ↦ φ t x)) ∧
      flowNonwanderingSet (fun t x ↦ φ t x) ⊆
        closure (flowPeriodicPts (fun t x ↦ φ t x)) := Iff.rfl

lemma isAxiomAFlowBasicSet_def :
    IsAxiomAFlowBasicSet φ X g Λ =
      (SatisfiesFlowAxiomA φ X g ∧ IsHyperbolicFlowBasicSet φ X g Λ) := rfl

@[grind =] lemma isAxiomAFlowBasicSet_iff :
    IsAxiomAFlowBasicSet φ X g Λ ↔
      SatisfiesFlowAxiomA φ X g ∧ IsHyperbolicFlowBasicSet φ X g Λ := Iff.rfl

/-- Every basic set of an Axiom A flow is an intrinsic hyperbolic flow basic set. -/
theorem IsAxiomAFlowBasicSet.isHyperbolicFlowBasicSet (h : IsAxiomAFlowBasicSet φ X g Λ) :
    IsHyperbolicFlowBasicSet φ X g Λ := h.2

end API
end HyperbolicBasicSetsAndAxiomA

/-! ### Identity Flow Witness and Separation Results -/

section TrivialIdFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Constant-identity $C^\infty$ flow `t ↦ Diffeomorph.refl` on a manifold `M`. -/
noncomputable def trivialIdFlow : ℝ → (M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :=
  fun _ ↦ Diffeomorph.refl 𝓘(ℝ, E) M ∞

lemma trivialIdFlow_def :
    (trivialIdFlow (E := E) (M := M)) = fun _ ↦ Diffeomorph.refl 𝓘(ℝ, E) M ∞ := rfl

@[simp, grind =] lemma trivialIdFlow_apply (t : ℝ) (x : M) : trivialIdFlow (E := E) t x = x := rfl

/-- The constant-identity flow is a $C^\infty$ flow generated by the zero vector field. -/
theorem isCrFlow_trivialIdFlow [IsManifold 𝓘(ℝ, E) ∞ M] :
    IsCrFlow ∞ (trivialIdFlow (E := E) (M := M)) (fun _ ↦ 0) := by
  refine ⟨WithTop.coe_le_coe.mpr le_top, fun _ ↦ rfl, fun _ _ _ ↦ rfl,
    contMDiff_snd, ?_, ?_⟩
  · exact (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E) : M → Type _)
      (IB := 𝓘(ℝ, E)) (n := 0)).continuous
  · intro x
    exact (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) x (0 : ℝ)).congr_mfderiv
      (ContinuousLinearMap.smulRight_zero (M₂ := E) (1 : ℝ →L[ℝ] ℝ)).symm

/-- The identity flow generated by the zero vector field has no uniformly hyperbolic flow set. -/
theorem not_isUniformlyHyperbolicFlowSet_trivialIdFlow [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (Λ : Set M) :
    ¬ IsUniformlyHyperbolicFlowSet (trivialIdFlow (E := E) (M := M)) (fun _ ↦ 0) g Λ := by
  rintro ⟨_, _, _, _, h⟩; obtain ⟨x, hx⟩ := h.2.2.1; exact h.2.2.2.2.1 x hx rfl

/-- The identity flow generated by the zero vector field has no hyperbolic flow basic set. -/
theorem not_isHyperbolicFlowBasicSet_trivialIdFlow [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (Λ : Set M) :
    ¬ IsHyperbolicFlowBasicSet (trivialIdFlow (E := E) (M := M)) (fun _ ↦ 0) g Λ :=
  fun h ↦ not_isUniformlyHyperbolicFlowSet_trivialIdFlow g Λ h.1

/-- The identity flow generated by the zero vector field has no Axiom A flow basic set. -/
theorem not_isAxiomAFlowBasicSet_trivialIdFlow [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (Λ : Set M) :
    ¬ IsAxiomAFlowBasicSet (trivialIdFlow (E := E) (M := M)) (fun _ ↦ 0) g Λ :=
  fun h ↦ not_isHyperbolicFlowBasicSet_trivialIdFlow g Λ h.2

/-- Negative witness for `Dynamics.IsUniformlyHyperbolicFlowSetWith`: `trivialIdFlow` admits no
uniformly hyperbolic splitting with any subbundles and constants `(C, lam)`. -/
theorem not_isUniformlyHyperbolicFlowSetWith_trivialIdFlow [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y))
    (Λ : Set M) (Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)) (C lam : ℝ) :
    ¬ IsUniformlyHyperbolicFlowSetWith
      (trivialIdFlow (E := E) (M := M)) (fun _ ↦ 0) g Λ Es Eu C lam :=
  fun h ↦ not_isUniformlyHyperbolicFlowSet_trivialIdFlow g Λ ⟨Es, Eu, C, lam, h⟩

/-- Negative witness for `Dynamics.SatisfiesFlowAxiomA`: `trivialIdFlow` never satisfies Axiom A on
any smooth manifold `M` (since its nonwandering set cannot carry a uniformly hyperbolic splitting
for the zero generator). -/
theorem not_satisfiesFlowAxiomA_trivialIdFlow [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)) :
    ¬ SatisfiesFlowAxiomA (trivialIdFlow (E := E) (M := M)) (fun _ ↦ 0) g :=
  fun h ↦ not_isUniformlyHyperbolicFlowSet_trivialIdFlow g _ h.1

/-- Negative witness for `Dynamics.IsLocallyMaximalFlowSet`: under `trivialIdFlow` on `ℝ`, the
singleton `{0}` is not locally maximal because any open neighborhood `U` of `0` remains invariant
inside `⋂ t, id '' closure U`. -/
theorem not_isLocallyMaximalFlowSet_trivialIdFlow_real :
    ¬ IsLocallyMaximalFlowSet
      (fun t (x : ℝ) ↦ trivialIdFlow (E := ℝ) (M := ℝ) t x) {(0 : ℝ)} := by
  rintro ⟨U, hUo, h0U, hcap⟩
  obtain ⟨r, hr0, hrU⟩ := Metric.isOpen_iff.mp hUo 0 (h0U rfl)
  have hmem : r / 2 ∈ ⋂ t : ℝ,
      (fun x ↦ trivialIdFlow (E := ℝ) (M := ℝ) t x) '' closure U := by
    rw [Set.mem_iInter]; intro t
    refine ⟨r / 2, subset_closure (hrU ?_), rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr0)]
    exact half_lt_self hr0
  rw [hcap, Set.mem_singleton_iff] at hmem
  exact (half_pos hr0).ne' hmem

/-- Negative witness for `Dynamics.IsTopologicallyTransitiveFlowOn`: under `trivialIdFlow` on `ℝ`,
the two-point set `{(0 : ℝ), 1}` is not topologically transitive. -/
theorem not_isTopologicallyTransitiveFlowOn_trivialIdFlow_real :
    ¬ IsTopologicallyTransitiveFlowOn
      (fun t (x : ℝ) ↦ trivialIdFlow (E := ℝ) (M := ℝ) t x) {(0 : ℝ), 1} := by
  rintro ⟨_, htrans⟩
  obtain ⟨t, x, ⟨y, ⟨hyU, hyΛ⟩, hxy⟩, hxV, _⟩ := htrans (Metric.ball 0 (1 / 4))
    (Metric.ball 1 (1 / 4)) Metric.isOpen_ball Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self (by norm_num), Or.inl rfl⟩
    ⟨1, Metric.mem_ball_self (by norm_num), Or.inr rfl⟩
  dsimp only at hxy
  rw [trivialIdFlow_apply] at hxy
  subst hxy
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hyU
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hxV
  linarith

end TrivialIdFlow
end Dynamics
