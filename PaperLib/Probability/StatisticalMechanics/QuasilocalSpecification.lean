module

public import PaperLib.Probability.StatisticalMechanics.DobrushinUniqueness
public import PaperLib.Probability.StatisticalMechanics.GibbsExistence
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Georgii Finite-Volume Specifications, Quasilocality, and Finite-Range Dobrushin Comparison

Georgii finite-volume specifications on subsets $S \subseteq \prod_{k \in I} \Xi_k$, tail and
cylinder $\sigma$-algebras on $S$, properness, consistency, quasilocality along cofinal
exhaustions, finite-volume DLR compatibility with conditional expectation and extremal conditional
bounds, and the infinite-volume finite-range Dobrushin Lyapunov comparison theorem.

## Main declarations (`ProbabilityTheory.*`)

- `cylinderEventsOn`, `cylinderEventsOn_def`, `cylinderEventsOn_le`, `cylinderEventsOn_mono`,
  `cylinderEventsOn_univ`, `cylinderEventsOn_eq_comap_restrict`,
  `isUniformlyLocal_of_cylinderEvents`, `bdd_of_measurable_cylinderEventsOn_of_finite`,
  `bdd_of_measurable_cylinderEventsOn_of_finite_set`: cylinder $\sigma$-algebras on $S$ and
  boundedness/locality of cylinder observables.
- `IsProperVolKernelOn`, `IsProperVolKernelOn.measure_inter_eq'`,
  `IsExteriorMeasurableVolKernelOn`, `IsExteriorMeasurableVolKernelOn.eq_of_eq_compl'`,
  `IsConsistentVolKernelOn`, `IsSpecificationOn`: properness, exterior measurability,
  consistency, and Markov specification axioms on $S$.
- `IsCofinalExhaustion`, `exists_isCofinalExhaustion`, `IsFiniteWindowQuasilocalVolKernelOn`,
  `IsQuasilocalVolKernelOn`,
  `isQuasilocalVolKernelOn_iff_isFiniteWindowQuasilocalVolKernelOn_of_cofinal`,
  `isQuasilocalVolKernelOn_iff_isFiniteWindowQuasilocalVolKernelOn`,
  `isQuasilocalVolKernelOn_iff_exists_finset_of_cofinal`,
  `isQuasilocalVolKernelOn_iff_exists_finset`, `isQuasilocalVolKernelOn_iff_tendsto_sSup`,
  `isFiniteWindowQuasilocalVolKernelOn_iff_tendsto_sSup_of_cofinal`,
  `isFiniteWindowQuasilocalVolKernelOn_iff_tendsto_sSup`: cofinal exhaustions and equivalent
  characterizations of finite-window and sequential quasilocality.
- `IsVolDLRCompatibleOn`, `IsVolDLRCompatibleOn.measureReal_inter_eq_setIntegral`,
  `IsVolDLRCompatibleOn.condExp_ae`, `IsVolDLRCompatibleOn.sInf_mul_le_measureReal_inter`,
  `IsVolDLRCompatibleOn.measureReal_inter_le_sSup_mul`,
  `IsVolDLRCompatibleOn.sInf_le_cond_le_sSup`, `IsQuasilocallyGibbsOn`: finite-volume DLR
  compatibility, conditional expectation identity, extremal bounds, and quasilocal Gibbs measures.
- `exists_nontrivial_quasilocal_specification_witness`,
  `exists_nontrivial_non_quasilocal_specification_witness`: separating witnesses on proper
  subspaces of `ℕ → Fin 3`.
- `abs_integral_sub_integral_le_of_eq_siteKernel_on_finset`,
  `abs_integral_sub_integral_le_of_eq_siteKernel_on_finset_of_cylinderEvents`: infinite-volume
  finite-range Dobrushin Lyapunov comparison estimate.

## References

* Florian Henning, Christof Külske, Niklas Schubert, *Gibbs Properties of the Bernoulli field on
  inhomogeneous trees under the removal of isolated sites*, arXiv:2304.03102 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology MeasureTheory

namespace ProbabilityTheory

/-! ### Cylinder $\sigma$-algebras on subsets and finite-spin boundedness -/

section CylinderEventsOn

variable {I : Type*} {Ξ : I → Type*} [∀ k, MeasurableSpace (Ξ k)]

/-- Cylinder $\sigma$-algebra on a subset $S \subseteq \prod_{k \in I} \Xi_k$ induced by the
subspace inclusion `Subtype.val : S → ∀ k, Ξ k`. -/
@[instance_reducible]
def cylinderEventsOn (S : Set (∀ k, Ξ k)) (Δ : Set I) : MeasurableSpace S :=
  MeasurableSpace.comap (Subtype.val : S → ∀ k, Ξ k) (cylinderEvents Δ)

/-- Definitional unfolding of `cylinderEventsOn`. -/
theorem cylinderEventsOn_def (S : Set (∀ k, Ξ k)) (Δ : Set I) :
    cylinderEventsOn S Δ =
      MeasurableSpace.comap (Subtype.val : S → ∀ k, Ξ k) (cylinderEvents Δ) := by
  rfl

/-- The cylinder $\sigma$-algebra on $S$ is a sub-$\sigma$-algebra of the subspace product
$\sigma$-algebra on $S$. -/
theorem cylinderEventsOn_le (S : Set (∀ k, Ξ k)) (Δ : Set I) :
    cylinderEventsOn S Δ ≤ (inferInstance : MeasurableSpace S) := by
  rw [cylinderEventsOn_def]
  exact MeasurableSpace.comap_mono cylinderEvents_le_pi

/-- Monotonicity of `cylinderEventsOn S Δ` in the coordinate set `Δ`. -/
@[gcongr]
theorem cylinderEventsOn_mono (S : Set (∀ k, Ξ k)) {Δ₁ Δ₂ : Set I} (h : Δ₁ ⊆ Δ₂) :
    cylinderEventsOn S Δ₁ ≤ cylinderEventsOn S Δ₂ := by
  rw [cylinderEventsOn_def, cylinderEventsOn_def]
  exact MeasurableSpace.comap_mono (cylinderEvents_mono h)

/-- Over `Set.univ`, `cylinderEventsOn S Set.univ` agrees with the ambient subspace product
$\sigma$-algebra on $S$. -/
@[simp]
theorem cylinderEventsOn_univ (S : Set (∀ k, Ξ k)) :
    cylinderEventsOn S Set.univ = (inferInstance : MeasurableSpace S) := by
  rw [cylinderEventsOn_def, cylinderEvents_univ]; rfl

/-- Pullback characterization of `cylinderEventsOn S Δ` via coordinate restriction to `Δ`. -/
theorem cylinderEventsOn_eq_comap_restrict (S : Set (∀ k, Ξ k)) (Δ : Set I) :
    cylinderEventsOn S Δ =
      MeasurableSpace.comap (fun (ω : S) (k : Δ) ↦ ω.val k.val) inferInstance := by
  rw [cylinderEventsOn_def, cylinderEvents_eq_comap_restrict, MeasurableSpace.comap_comp]; rfl

private lemma eq_of_measurable_comap_restrict {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {S : Set (∀ k, Ξ k)} {Δ : Set I} {f : S → α}
    (hf : Measurable[cylinderEventsOn S Δ] f) {ζ η : S} (heq : ∀ k ∈ Δ, ζ.val k = η.val k) :
    f ζ = f η := by
  have hf' : Measurable[MeasurableSpace.comap
      (fun (ω : S) (k : Δ) ↦ ω.val k.val) inferInstance] f :=
    cylinderEventsOn_eq_comap_restrict S Δ ▸ hf
  have hpre : MeasurableSet[MeasurableSpace.comap
      (fun (ω : S) (k : Δ) ↦ ω.val k.val) inferInstance] (f ⁻¹' {f ζ}) :=
    hf' (measurableSet_singleton (f ζ))
  obtain ⟨B, _, hB⟩ := MeasurableSpace.measurableSet_comap.mp hpre
  have hres : (fun k : Δ ↦ ζ.val k.val) = fun k : Δ ↦ η.val k.val :=
      funext fun k ↦ heq k.val k.property
  have hζ : ζ ∈ f ⁻¹' {f ζ} := Set.mem_singleton (f ζ)
  rw [← hB, Set.mem_preimage, hres] at hζ
  have hη : η ∈ f ⁻¹' {f ζ} := hB ▸ hζ
  exact (Set.mem_singleton_iff.mp hη).symm

/-- Every `cylinderEvents (Δ : Set I)`-measurable real function on the product space for a finite
set `Δ` is uniformly local. -/
theorem isUniformlyLocal_of_cylinderEvents {Δ : Finset I} {g : (∀ k, Ξ k) → ℝ}
    (hg : Measurable[cylinderEvents (Δ : Set I)] g) : IsUniformlyLocal g := by
  refine isUniformlyLocal_iff.mpr fun _ hε ↦ ⟨Δ, fun η ζ heq ↦ ?_⟩
  have hf : Measurable[cylinderEventsOn Set.univ (Δ : Set I)] (fun ω : Set.univ ↦ g ω.val) := by
    rw [cylinderEventsOn_def]
    exact hg.comp (measurable_iff_comap_le.mpr le_rfl)
  have hval := eq_of_measurable_comap_restrict hf (ζ := ⟨η, mem_univ η⟩) (η := ⟨ζ, mem_univ ζ⟩)
    fun k hk ↦ heq k (Finset.mem_coe.mp hk)
  change g η = g ζ at hval
  rw [hval, sub_self, abs_zero]
  exact hε.le

/-- On a product of finite spin spaces, every real observable measurable with respect to
`cylinderEventsOn S Δ` for a finite coordinate set `Δ : Finset I` is bounded. -/
theorem bdd_of_measurable_cylinderEventsOn_of_finite [∀ k, Finite (Ξ k)]
    (S : Set (∀ k, Ξ k)) (Δ : Finset I) {f : S → ℝ}
    (hf : Measurable[cylinderEventsOn S (Δ : Set I)] f) : ∃ M, ∀ ω, |f ω| ≤ M := by
  classical
  let φ : S → ∀ k : (Δ : Set I), Ξ k.val := fun ω k ↦ ω.val k.val
  let _ : Fintype (∀ k : (Δ : Set I), Ξ k.val) := Fintype.ofFinite _
  let val : (∀ k : (Δ : Set I), Ξ k.val) → ℝ := fun v ↦
    if h : ∃ ω : S, φ ω = v then |f h.choose| else 0
  refine ⟨∑ v : ∀ k : (Δ : Set I), Ξ k.val, val v, fun ω ↦ ?_⟩
  have hnonneg : ∀ v, 0 ≤ val v := fun v ↦ by dsimp [val]; split_ifs <;> simp [abs_nonneg]
  have hchoose : val (φ ω) = |f ω| := by
    dsimp [val]
    split_ifs with hex
    · rw [eq_of_measurable_comap_restrict hf fun k hk ↦ congrFun hex.choose_spec ⟨k, hk⟩]
    · exact absurd ⟨ω, rfl⟩ hex
  rw [← hchoose]
  exact Finset.single_le_sum (fun v _ ↦ hnonneg v) (Finset.mem_univ (φ ω))

/-- Set-indexed finite-support variant of `bdd_of_measurable_cylinderEventsOn_of_finite`. -/
theorem bdd_of_measurable_cylinderEventsOn_of_finite_set [∀ k, Finite (Ξ k)]
    (S : Set (∀ k, Ξ k)) {Δ : Set I} (hΔ : Δ.Finite) {f : S → ℝ}
    (hf : Measurable[cylinderEventsOn S Δ] f) : ∃ M, ∀ ω, |f ω| ≤ M := by
  have hcoe : (hΔ.toFinset : Set I) = Δ := hΔ.coe_toFinset
  rw [← hcoe] at hf
  exact bdd_of_measurable_cylinderEventsOn_of_finite S hΔ.toFinset hf

end CylinderEventsOn

/-! ### Properness, consistency, and Georgii specifications on a subset -/

section SpecificationsOn

variable {I : Type*} {Ξ : I → Type*} [∀ k, MeasurableSpace (Ξ k)]

/-- Properness of a finite-volume kernel family `γ : Finset I → Kernel S S`: for every finite
`Λ`, `γ Λ ω A = A.indicator 1 ω` on every event `A` measurable outside `Λ`. -/
def IsProperVolKernelOn (S : Set (∀ k, Ξ k)) (γ : Finset I → Kernel S S) : Prop :=
  ∀ (Λ : Finset I) (A : Set S),
    MeasurableSet[cylinderEventsOn S (Λ : Set I)ᶜ] A → ∀ ω : S, γ Λ ω A = A.indicator 1 ω

/-- Definitional unfolding of `IsProperVolKernelOn`. -/
theorem isProperVolKernelOn_def (S : Set (∀ k, Ξ k)) (γ : Finset I → Kernel S S) :
    IsProperVolKernelOn S γ =
      (∀ (Λ : Finset I) (A : Set S),
        MeasurableSet[cylinderEventsOn S (Λ : Set I)ᶜ] A →
          ∀ ω : S, γ Λ ω A = A.indicator 1 ω) := by
  rfl

/-- Characterization of `IsProperVolKernelOn`. -/
theorem isProperVolKernelOn_iff {S : Set (∀ k, Ξ k)} {γ : Finset I → Kernel S S} :
    IsProperVolKernelOn S γ ↔
      ∀ (Λ : Finset I) (A : Set S),
        MeasurableSet[cylinderEventsOn S (Λ : Set I)ᶜ] A →
          ∀ ω : S, γ Λ ω A = A.indicator 1 ω := by
  rfl

/-- A proper kernel pulls indicator events measurable outside `Λ` outside the measure:
`γ Λ ω (A ∩ B) = B.indicator (fun _ ↦ γ Λ ω A) ω`, without requiring `A` to be measurable. -/
theorem IsProperVolKernelOn.measure_inter_eq' {S : Set (∀ k, Ξ k)} {γ : Finset I → Kernel S S}
    (hprop : IsProperVolKernelOn S γ) {Λ : Finset I} {A B : Set S}
    (hB : MeasurableSet[cylinderEventsOn S (Λ : Set I)ᶜ] B) (ω : S) :
    γ Λ ω (A ∩ B) = B.indicator (fun _ ↦ γ Λ ω A) ω := by
  have hB_amb : MeasurableSet B := cylinderEventsOn_le S (Λ : Set I)ᶜ B hB
  by_cases hω : ω ∈ B
  · rw [Set.indicator_of_mem hω]
    have hsplit : γ Λ ω (A ∩ B) + γ Λ ω (A \ B) = γ Λ ω A := measure_inter_add_sdiff A hB_amb
    have hcompl : γ Λ ω Bᶜ = 0 := by
      rw [hprop Λ Bᶜ hB.compl ω, Set.indicator_of_notMem (by simp [hω])]
    have hsub : A \ B ⊆ Bᶜ := fun _ hx ↦ hx.2
    have hdiff : γ Λ ω (A \ B) = 0 :=
      le_antisymm ((measure_mono hsub).trans hcompl.le) bot_le
    rwa [hdiff, add_zero] at hsplit
  · rw [Set.indicator_of_notMem hω]
    have hB0 : γ Λ ω B = 0 := by rw [hprop Λ B hB ω, Set.indicator_of_notMem hω]
    exact le_antisymm ((measure_mono Set.inter_subset_right).trans hB0.le) bot_le

/-- A proper kernel pulls indicator events measurable outside `Λ` outside the measure:
`γ Λ ω (A ∩ B) = B.indicator (fun _ ↦ γ Λ ω A) ω`. -/
theorem IsProperVolKernelOn.measure_inter_eq {S : Set (∀ k, Ξ k)} {γ : Finset I → Kernel S S}
    (hprop : IsProperVolKernelOn S γ) {Λ : Finset I} {A B : Set S}
    (_hA : MeasurableSet A) (hB : MeasurableSet[cylinderEventsOn S (Λ : Set I)ᶜ] B) (ω : S) :
    γ Λ ω (A ∩ B) = B.indicator (fun _ ↦ γ Λ ω A) ω :=
  hprop.measure_inter_eq' hB ω

/-- Consistency of a finite-volume kernel family `γ : Finset I → Kernel S S`: for `Λ ⊆ Δ`,
composing `γ Δ` with `γ Λ` recovers `γ Δ`. -/
def IsConsistentVolKernelOn (S : Set (∀ k, Ξ k)) (γ : Finset I → Kernel S S) : Prop :=
  ∀ ⦃Λ Δ : Finset I⦄, Λ ⊆ Δ → ∀ (A : Set S), MeasurableSet A →
    ∀ ω : S, (∫⁻ η, γ Λ η A ∂(γ Δ ω)) = γ Δ ω A

/-- Definitional unfolding of `IsConsistentVolKernelOn`. -/
theorem isConsistentVolKernelOn_def (S : Set (∀ k, Ξ k)) (γ : Finset I → Kernel S S) :
    IsConsistentVolKernelOn S γ =
      (∀ ⦃Λ Δ : Finset I⦄, Λ ⊆ Δ → ∀ (A : Set S), MeasurableSet A →
        ∀ ω : S, (∫⁻ η, γ Λ η A ∂(γ Δ ω)) = γ Δ ω A) := by
  rfl

/-- Characterization of `IsConsistentVolKernelOn`. -/
theorem isConsistentVolKernelOn_iff {S : Set (∀ k, Ξ k)} {γ : Finset I → Kernel S S} :
    IsConsistentVolKernelOn S γ ↔
      ∀ ⦃Λ Δ : Finset I⦄, Λ ⊆ Δ → ∀ (A : Set S), MeasurableSet A →
        ∀ ω : S, (∫⁻ η, γ Λ η A ∂(γ Δ ω)) = γ Δ ω A := by
  rfl

/-- Exterior measurability of a finite-volume kernel family `γ : Finset I → Kernel S S`: for
every finite `Λ` and measurable event `A`, `ω ↦ γ Λ ω A` is measurable with respect to
`cylinderEventsOn S (Λ : Set I)ᶜ`. -/
def IsExteriorMeasurableVolKernelOn (S : Set (∀ k, Ξ k)) (γ : Finset I → Kernel S S) : Prop :=
  ∀ (Λ : Finset I) (A : Set S), MeasurableSet A →
    Measurable[cylinderEventsOn S (Λ : Set I)ᶜ] fun ω ↦ γ Λ ω A

/-- Definitional unfolding of `IsExteriorMeasurableVolKernelOn`. -/
theorem isExteriorMeasurableVolKernelOn_def (S : Set (∀ k, Ξ k))
    (γ : Finset I → Kernel S S) :
    IsExteriorMeasurableVolKernelOn S γ =
      (∀ (Λ : Finset I) (A : Set S), MeasurableSet A →
        Measurable[cylinderEventsOn S (Λ : Set I)ᶜ] fun ω ↦ γ Λ ω A) := by
  rfl

/-- Characterization of `IsExteriorMeasurableVolKernelOn`. -/
@[simp, grind =]
theorem isExteriorMeasurableVolKernelOn_iff {S : Set (∀ k, Ξ k)}
    {γ : Finset I → Kernel S S} :
    IsExteriorMeasurableVolKernelOn S γ ↔
      ∀ (Λ : Finset I) (A : Set S), MeasurableSet A →
        Measurable[cylinderEventsOn S (Λ : Set I)ᶜ] fun ω ↦ γ Λ ω A := by
  rfl

/-- An exterior-measurable family of Markov kernels depends only on coordinates outside `Λ`. -/
theorem IsExteriorMeasurableVolKernelOn.eq_of_eq_compl {S : Set (∀ k, Ξ k)}
    {γ : Finset I → Kernel S S} (hExt : IsExteriorMeasurableVolKernelOn S γ)
    {Λ : Finset I} [IsMarkovKernel (γ Λ)] {ζ η : S} (heq : ∀ k ∉ Λ, ζ.val k = η.val k) :
    γ Λ ζ = γ Λ η := by
  ext A hA
  have hmeas : Measurable[cylinderEventsOn S (Λ : Set I)ᶜ] fun ω ↦ (γ Λ ω).real A :=
    ENNReal.measurable_toReal.comp (hExt Λ A hA)
  have hreal : (γ Λ ζ).real A = (γ Λ η).real A :=
    eq_of_measurable_comap_restrict hmeas fun k hk ↦ heq k (by simpa using hk)
  simp only [measureReal_def] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-- A Georgii finite-volume specification on `S`: a family of exterior-measurable Markov kernels
that is proper and consistent. -/
def IsSpecificationOn (S : Set (∀ k, Ξ k)) (γ : Finset I → Kernel S S) : Prop :=
  (∀ Λ, IsMarkovKernel (γ Λ)) ∧ IsExteriorMeasurableVolKernelOn S γ ∧
    IsProperVolKernelOn S γ ∧ IsConsistentVolKernelOn S γ

/-- Definitional unfolding of `IsSpecificationOn`. -/
theorem isSpecificationOn_def (S : Set (∀ k, Ξ k)) (γ : Finset I → Kernel S S) :
    IsSpecificationOn S γ =
      ((∀ Λ, IsMarkovKernel (γ Λ)) ∧ IsExteriorMeasurableVolKernelOn S γ ∧
        IsProperVolKernelOn S γ ∧ IsConsistentVolKernelOn S γ) := by
  rfl

/-- Characterization of `IsSpecificationOn`. -/
@[simp, grind =]
theorem isSpecificationOn_iff {S : Set (∀ k, Ξ k)} {γ : Finset I → Kernel S S} :
    IsSpecificationOn S γ ↔
      (∀ Λ, IsMarkovKernel (γ Λ)) ∧ IsExteriorMeasurableVolKernelOn S γ ∧
        IsProperVolKernelOn S γ ∧ IsConsistentVolKernelOn S γ := by
  rfl

/-- Every specification kernel `γ Λ` is a Markov kernel. -/
theorem IsSpecificationOn.isMarkovKernel {S : Set (∀ k, Ξ k)} {γ : Finset I → Kernel S S}
    (hγ : IsSpecificationOn S γ) (Λ : Finset I) : IsMarkovKernel (γ Λ) := hγ.1 Λ

/-- Every specification on `S` is exterior-measurable. -/
theorem IsSpecificationOn.isExteriorMeasurable {S : Set (∀ k, Ξ k)}
    {γ : Finset I → Kernel S S} (hγ : IsSpecificationOn S γ) :
    IsExteriorMeasurableVolKernelOn S γ := hγ.2.1

/-- Every specification on `S` is proper. -/
theorem IsSpecificationOn.isProper {S : Set (∀ k, Ξ k)} {γ : Finset I → Kernel S S}
    (hγ : IsSpecificationOn S γ) : IsProperVolKernelOn S γ := hγ.2.2.1

/-- Every specification on `S` is consistent. -/
theorem IsSpecificationOn.isConsistent {S : Set (∀ k, Ξ k)} {γ : Finset I → Kernel S S}
    (hγ : IsSpecificationOn S γ) : IsConsistentVolKernelOn S γ := hγ.2.2.2

end SpecificationsOn

/-! ### Cofinal exhaustions and quasilocality -/

section QuasilocalityOn

/-- A monotone sequence `Λs : ℕ → Finset I` covering `I` is a cofinal exhaustion of `I`. -/
def IsCofinalExhaustion {I : Type*} (Λs : ℕ → Finset I) : Prop :=
  Monotone Λs ∧ ⋃ n, (Λs n : Set I) = Set.univ

/-- Definitional unfolding of `IsCofinalExhaustion`. -/
theorem isCofinalExhaustion_def {I : Type*} (Λs : ℕ → Finset I) :
    IsCofinalExhaustion Λs = (Monotone Λs ∧ ⋃ n, (Λs n : Set I) = Set.univ) := by
  rfl

/-- Characterization of `IsCofinalExhaustion`. -/
@[simp, grind =]
theorem isCofinalExhaustion_iff {I : Type*} {Λs : ℕ → Finset I} :
    IsCofinalExhaustion Λs ↔ Monotone Λs ∧ ⋃ n, (Λs n : Set I) = Set.univ := by
  rfl

/-- Monotonicity component of `IsCofinalExhaustion`. -/
theorem IsCofinalExhaustion.monotone {I : Type*} {Λs : ℕ → Finset I}
    (hΛs : IsCofinalExhaustion Λs) : Monotone Λs := hΛs.1

/-- Exhaustion component of `IsCofinalExhaustion`. -/
theorem IsCofinalExhaustion.iUnion_eq_univ {I : Type*} {Λs : ℕ → Finset I}
    (hΛs : IsCofinalExhaustion Λs) : ⋃ n, (Λs n : Set I) = Set.univ := hΛs.2

/-- Every site `k : I` eventually belongs to `Λs n` for a cofinal exhaustion `Λs`. -/
theorem IsCofinalExhaustion.exists_mem {I : Type*} {Λs : ℕ → Finset I}
    (hΛs : IsCofinalExhaustion Λs) (k : I) : ∃ n, k ∈ Λs n := by
  have hk : k ∈ ⋃ n, (Λs n : Set I) := hΛs.2 ▸ Set.mem_univ k
  simpa [Set.mem_iUnion, Finset.mem_coe] using hk

/-- Every finite set `W : Finset I` is eventually contained in `Λs n` for a cofinal exhaustion. -/
theorem IsCofinalExhaustion.exists_subset_finset {I : Type*} {Λs : ℕ → Finset I}
    (hΛs : IsCofinalExhaustion Λs) (W : Finset I) : ∃ N : ℕ, ∀ n ≥ N, W ⊆ Λs n := by
  induction W using Finset.cons_induction with
  | empty => exact ⟨0, fun _ _ ↦ Finset.empty_subset _⟩
  | cons a W ha ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    obtain ⟨N₂, hN₂⟩ := hΛs.exists_mem a
    exact ⟨max N₁ N₂, fun n hn ↦ Finset.cons_subset.mpr
      ⟨hΛs.1 (le_trans (le_max_right N₁ N₂) hn) hN₂, hN₁ n (le_trans (le_max_left N₁ N₂) hn)⟩⟩

/-- Every countable index type `I` admits a cofinal exhaustion `Λs : ℕ → Finset I`. -/
theorem exists_isCofinalExhaustion (I : Type*) [Countable I] :
    ∃ Λs : ℕ → Finset I, IsCofinalExhaustion Λs := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨fun _ ↦ ∅, fun _ _ _ ↦ Finset.Subset.refl _,
      Set.eq_univ_iff_forall.mpr fun k ↦ (IsEmpty.false k).elim⟩
  · obtain ⟨e, he⟩ := exists_surjective_nat I
    refine ⟨fun n ↦ (Finset.range (n + 1)).image e,
      fun m n hmn ↦ Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1)),
      Set.eq_univ_iff_forall.mpr fun k ↦ ?_⟩
    obtain ⟨n, rfl⟩ := he k
    exact Set.mem_iUnion.mpr ⟨n, Finset.mem_coe.mpr (Finset.mem_image_of_mem e
      (Finset.mem_range.mpr (Nat.lt_succ_self n)))⟩

variable {I : Type*} {Ξ : I → Type*} [∀ k, MeasurableSpace (Ξ k)]

/-- Quasilocality of a finite-volume kernel family `γ : Finset I → Kernel S S` on `S`: for
every bounded local observable `f`, the boundary dependence of `ζ ↦ ∫ ω, f ω ∂(γ Λ ζ)` outside
`Λs n` vanishes uniformly along any cofinal exhaustion `Λs`. -/
def IsQuasilocalVolKernelOn (S : Set (∀ k, Ξ k)) (γ : Finset I → Kernel S S) : Prop :=
  ∀ (Λ Δ : Finset I) (f : S → ℝ),
    Measurable[cylinderEventsOn S Δ] f → (∃ M, ∀ ω, |f ω| ≤ M) →
    ∀ (Λs : ℕ → Finset I), IsCofinalExhaustion Λs → ∀ ε > 0,
      ∃ N : ℕ, ∀ n ≥ N, ∀ ζ η : S, (∀ k ∈ Λs n, ζ.val k = η.val k) →
        |∫ ω, f ω ∂(γ Λ ζ) - ∫ ω, f ω ∂(γ Λ η)| ≤ ε

/-- Definitional unfolding of `IsQuasilocalVolKernelOn`. -/
theorem isQuasilocalVolKernelOn_def (S : Set (∀ k, Ξ k)) (γ : Finset I → Kernel S S) :
    IsQuasilocalVolKernelOn S γ =
      (∀ (Λ Δ : Finset I) (f : S → ℝ),
        Measurable[cylinderEventsOn S Δ] f → (∃ M, ∀ ω, |f ω| ≤ M) →
        ∀ (Λs : ℕ → Finset I), IsCofinalExhaustion Λs → ∀ ε > 0,
          ∃ N : ℕ, ∀ n ≥ N, ∀ ζ η : S, (∀ k ∈ Λs n, ζ.val k = η.val k) →
            |∫ ω, f ω ∂(γ Λ ζ) - ∫ ω, f ω ∂(γ Λ η)| ≤ ε) := by
  rfl

/-- Characterization of `IsQuasilocalVolKernelOn`. -/
@[simp, grind =]
theorem isQuasilocalVolKernelOn_iff {S : Set (∀ k, Ξ k)} {γ : Finset I → Kernel S S} :
    IsQuasilocalVolKernelOn S γ ↔
      ∀ (Λ Δ : Finset I) (f : S → ℝ),
        Measurable[cylinderEventsOn S Δ] f → (∃ M, ∀ ω, |f ω| ≤ M) →
        ∀ (Λs : ℕ → Finset I), IsCofinalExhaustion Λs → ∀ ε > 0,
          ∃ N : ℕ, ∀ n ≥ N, ∀ ζ η : S, (∀ k ∈ Λs n, ζ.val k = η.val k) →
            |∫ ω, f ω ∂(γ Λ ζ) - ∫ ω, f ω ∂(γ Λ η)| ≤ ε := by
  rfl

/-- Given a cofinal exhaustion of `I`, quasilocality on `S` is equivalent to the existence of
finite coordinate-agreement windows `W : Finset I` making boundary variations `≤ ε`. -/
theorem isQuasilocalVolKernelOn_iff_exists_finset_of_cofinal
    {S : Set (∀ k, Ξ k)} {γ : Finset I → Kernel S S}
    (hEx : ∃ Λs : ℕ → Finset I, IsCofinalExhaustion Λs) :
    IsQuasilocalVolKernelOn S γ ↔
      ∀ (Λ Δ : Finset I) (f : S → ℝ),
        Measurable[cylinderEventsOn S Δ] f → (∃ M, ∀ ω, |f ω| ≤ M) →
        ∀ ε > 0, ∃ W : Finset I, ∀ ζ η : S, (∀ k ∈ W, ζ.val k = η.val k) →
          |∫ ω, f ω ∂(γ Λ ζ) - ∫ ω, f ω ∂(γ Λ η)| ≤ ε := by
  refine ⟨fun hql Λ Δ f hf hM ε hε ↦ ?_, fun hfin Λ Δ f hf hM Λs hΛs ε hε ↦ ?_⟩
  · obtain ⟨Λs, hΛs⟩ := hEx
    obtain ⟨N, hN⟩ := isQuasilocalVolKernelOn_iff.mp hql Λ Δ f hf hM Λs hΛs ε hε
    exact ⟨Λs N, hN N le_rfl⟩
  · obtain ⟨W, hW⟩ := hfin Λ Δ f hf hM ε hε
    obtain ⟨N, hN⟩ := hΛs.exists_subset_finset W
    exact ⟨N, fun n hn ζ η heq ↦ hW ζ η fun k hk ↦ heq k (hN n hn hk)⟩

/-- On any countable index type `I`, quasilocality on `S` is equivalent to the finite-window
boundary-continuity condition. -/
theorem isQuasilocalVolKernelOn_iff_exists_finset [Countable I]
    {S : Set (∀ k, Ξ k)} {γ : Finset I → Kernel S S} :
    IsQuasilocalVolKernelOn S γ ↔
      ∀ (Λ Δ : Finset I) (f : S → ℝ),
        Measurable[cylinderEventsOn S Δ] f → (∃ M, ∀ ω, |f ω| ≤ M) →
        ∀ ε > 0, ∃ W : Finset I, ∀ ζ η : S, (∀ k ∈ W, ζ.val k = η.val k) →
          |∫ ω, f ω ∂(γ Λ ζ) - ∫ ω, f ω ∂(γ Λ η)| ≤ ε :=
  isQuasilocalVolKernelOn_iff_exists_finset_of_cofinal (exists_isCofinalExhaustion I)

/-- For Markov kernels `γ`, quasilocality on `S` is equivalent to convergence to `0` of the
supremum boundary oscillation along every cofinal exhaustion. -/
theorem isQuasilocalVolKernelOn_iff_tendsto_sSup
    {S : Set (∀ k, Ξ k)} {γ : Finset I → Kernel S S} [∀ Λ, IsMarkovKernel (γ Λ)] :
    IsQuasilocalVolKernelOn S γ ↔
      ∀ (Λ Δ : Finset I) (f : S → ℝ),
        Measurable[cylinderEventsOn S Δ] f → (∃ M, ∀ ω, |f ω| ≤ M) →
        ∀ (Λs : ℕ → Finset I), IsCofinalExhaustion Λs →
        Tendsto (fun n ↦ sSup {r : ℝ | ∃ ζ η : S, (∀ k ∈ Λs n, ζ.val k = η.val k) ∧
          r = |∫ ω, f ω ∂(γ Λ ζ) - ∫ ω, f ω ∂(γ Λ η)|}) atTop (𝓝 0) := by
  refine ⟨fun hql Λ Δ f hf hM Λs hΛs ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_,
    fun htend Λ Δ f hf ⟨M, hM⟩ Λs hΛs ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := isQuasilocalVolKernelOn_iff.mp hql Λ Δ f hf hM Λs hΛs (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    let E : Set ℝ := {r : ℝ | ∃ ζ η : S, (∀ k ∈ Λs n, ζ.val k = η.val k) ∧
      r = |∫ ω, f ω ∂(γ Λ ζ) - ∫ ω, f ω ∂(γ Λ η)|}
    have hnonneg : 0 ≤ sSup E := Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _
    have hle : sSup E ≤ ε / 2 :=
      Real.sSup_le (fun _ ⟨ζ, η, heq, hr⟩ ↦ hr ▸ hN n hn ζ η heq) (half_pos hε).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact hle.trans_lt (half_lt_self hε)
  · have hbound_int : ∀ ζ : S, |∫ ω, f ω ∂(γ Λ ζ)| ≤ M := fun ζ ↦ by
      have hb : ∀ᵐ ω ∂(γ Λ ζ), ‖f ω‖ ≤ M :=
        Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hM ω
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hb
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (htend Λ Δ f hf ⟨M, hM⟩ Λs hΛs) ε hε
    refine ⟨N, fun n hn ζ η heq ↦ ?_⟩
    let E : Set ℝ := {r : ℝ | ∃ ζ' η' : S, (∀ k ∈ Λs n, ζ'.val k = η'.val k) ∧
      r = |∫ ω, f ω ∂(γ Λ ζ') - ∫ ω, f ω ∂(γ Λ η')|}
    have hbdd : BddAbove E := ⟨M + M, by
      rintro _ ⟨ζ', η', _, rfl⟩
      exact (abs_sub _ _).trans (add_le_add (hbound_int ζ') (hbound_int η'))⟩
    have hnonneg : 0 ≤ sSup E := Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
    exact (le_csSup hbdd ⟨ζ, η, heq, rfl⟩).trans hdist.le

end QuasilocalityOn

/-! ### Finite-volume DLR compatibility, conditional expectation, and quasilocal Gibbs measures -/

section VolDLRCompatibleOn

variable {I : Type*} {Ξ : I → Type*} [∀ k, MeasurableSpace (Ξ k)]

/-- Finite-volume DLR compatibility of a measure `μ : Measure S` with a kernel family `γ` on
`S`: for every finite `Λ`, measurable `A`, and `cylinderEventsOn S (Λ : Set I)ᶜ`-measurable `B`,
`μ (A ∩ B) = ∫⁻ ω in B, γ Λ ω A ∂μ`. -/
def IsVolDLRCompatibleOn (S : Set (∀ k, Ξ k)) (γ : Finset I → Kernel S S)
    (μ : Measure S) : Prop :=
  ∀ (Λ : Finset I) (A B : Set S), MeasurableSet A →
    MeasurableSet[cylinderEventsOn S (Λ : Set I)ᶜ] B → μ (A ∩ B) = ∫⁻ ω in B, γ Λ ω A ∂μ

/-- Definitional unfolding of `IsVolDLRCompatibleOn`. -/
theorem isVolDLRCompatibleOn_def (S : Set (∀ k, Ξ k)) (γ : Finset I → Kernel S S)
    (μ : Measure S) :
    IsVolDLRCompatibleOn S γ μ =
      (∀ (Λ : Finset I) (A B : Set S), MeasurableSet A →
        MeasurableSet[cylinderEventsOn S (Λ : Set I)ᶜ] B →
          μ (A ∩ B) = ∫⁻ ω in B, γ Λ ω A ∂μ) := by
  rfl

/-- Characterization of `IsVolDLRCompatibleOn`. -/
@[simp, grind =]
theorem isVolDLRCompatibleOn_iff {S : Set (∀ k, Ξ k)} {γ : Finset I → Kernel S S}
    {μ : Measure S} :
    IsVolDLRCompatibleOn S γ μ ↔
      ∀ (Λ : Finset I) (A B : Set S), MeasurableSet A →
        MeasurableSet[cylinderEventsOn S (Λ : Set I)ᶜ] B →
          μ (A ∩ B) = ∫⁻ ω in B, γ Λ ω A ∂μ := by
  rfl

private lemma kernel_measureReal_le_one {S : Set (∀ k, Ξ k)} (γ : Finset I → Kernel S S)
    (Λ : Finset I) [IsMarkovKernel (γ Λ)] (A : Set S) (ω : S) : (γ Λ ω).real A ≤ 1 := by
  simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := γ Λ ω))

private lemma kernel_measureReal_integrable {S : Set (∀ k, Ξ k)} (γ : Finset I → Kernel S S)
    (Λ : Finset I) [IsMarkovKernel (γ Λ)] (μ : Measure S) [IsFiniteMeasure μ]
    {A : Set S} (hA : MeasurableSet A) :
    Integrable (fun ω : S ↦ (γ Λ ω).real A) μ :=
  Integrable.of_bound
    (ENNReal.measurable_toReal.comp (Kernel.measurable_coe (γ Λ) hA)).aestronglyMeasurable 1 <|
    Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact kernel_measureReal_le_one γ Λ A ω

/-- Real-valued set-integral formulation of `IsVolDLRCompatibleOn` for Markov kernels. -/
theorem IsVolDLRCompatibleOn.measureReal_inter_eq_setIntegral
    {S : Set (∀ k, Ξ k)} {γ : Finset I → Kernel S S} {μ : Measure S}
    {Λ : Finset I} [IsMarkovKernel (γ Λ)]
    (hcompat : IsVolDLRCompatibleOn S γ μ) {A B : Set S}
    (hA : MeasurableSet A) (hB : MeasurableSet[cylinderEventsOn S (Λ : Set I)ᶜ] B) :
    μ.real (A ∩ B) = ∫ ω in B, (γ Λ ω).real A ∂μ := by
  have htoReal : ∫ ω in B, (γ Λ ω).real A ∂μ = (∫⁻ ω in B, γ Λ ω A ∂μ).toReal := by
    simp_rw [measureReal_def]
    exact integral_toReal (Kernel.measurable_coe (γ Λ) hA).aemeasurable
      (Eventually.of_forall fun ω ↦ measure_lt_top (γ Λ ω) A)
  rw [htoReal, ← hcompat Λ A B hA hB, measureReal_def]

/-- Under `IsVolDLRCompatibleOn`, if `ω ↦ γ Λ ω A` is
`cylinderEventsOn S (Λ : Set I)ᶜ`-measurable, then `ω ↦ (γ Λ ω).real A` is a version of the
conditional expectation of `A.indicator 1` given `cylinderEventsOn S (Λ : Set I)ᶜ`. -/
theorem IsVolDLRCompatibleOn.condExp_ae
    {S : Set (∀ k, Ξ k)} {γ : Finset I → Kernel S S} {μ : Measure S}
    [IsFiniteMeasure μ] {Λ : Finset I} [IsMarkovKernel (γ Λ)]
    (hcompat : IsVolDLRCompatibleOn S γ μ) {A : Set S} (hA : MeasurableSet A)
    (hmeas : Measurable[cylinderEventsOn S (Λ : Set I)ᶜ] fun ω ↦ γ Λ ω A) :
    μ[A.indicator (1 : S → ℝ) | cylinderEventsOn S (Λ : Set I)ᶜ] =ᵐ[μ]
      fun ω ↦ (γ Λ ω).real A := by
  have hg_int := kernel_measureReal_integrable γ Λ μ hA
  have hg_sub : AEStronglyMeasurable[cylinderEventsOn S (Λ : Set I)ᶜ]
      (fun ω ↦ (γ Λ ω).real A) μ :=
    (ENNReal.measurable_toReal.comp hmeas).stronglyMeasurable.aestronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq (cylinderEventsOn_le S (Λ : Set I)ᶜ)
    ((integrable_const (1 : ℝ)).indicator hA) (fun _ _ _ ↦ hg_int.integrableOn)
    (fun B hB _ ↦ ?_) hg_sub).symm
  rw [← hcompat.measureReal_inter_eq_setIntegral hA hB, setIntegral_indicator hA,
    Set.inter_comm B A]
  simp only [setIntegral_const, smul_eq_mul, mul_one]

/-- Lower extremal bound `sInf ((fun ω ↦ (γ Λ ω).real A) '' B) * μ.real B ≤ μ.real (A ∩ B)` for
`cylinderEventsOn S (Λ : Set I)ᶜ`-measurable `B`. -/
theorem IsVolDLRCompatibleOn.sInf_mul_le_measureReal_inter
    {S : Set (∀ k, Ξ k)} {γ : Finset I → Kernel S S} {μ : Measure S}
    [IsFiniteMeasure μ] {Λ : Finset I} [IsMarkovKernel (γ Λ)]
    (hcompat : IsVolDLRCompatibleOn S γ μ) {A B : Set S}
    (hA : MeasurableSet A) (hB : MeasurableSet[cylinderEventsOn S (Λ : Set I)ᶜ] B) :
    sInf ((fun ω ↦ (γ Λ ω).real A) '' B) * μ.real B ≤ μ.real (A ∩ B) := by
  rcases B.eq_empty_or_nonempty with rfl | _
  · simp
  · have hbddB : BddBelow ((fun ω ↦ (γ Λ ω).real A) '' B) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact measureReal_nonneg⟩
    have hmono := setIntegral_mono_on (integrableOn_const (measure_ne_top μ B))
      (kernel_measureReal_integrable γ Λ μ hA).integrableOn
      (cylinderEventsOn_le S (Λ : Set I)ᶜ B hB) fun ω hω ↦ csInf_le hbddB ⟨ω, hω, rfl⟩
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono.trans_eq (hcompat.measureReal_inter_eq_setIntegral hA hB).symm

/-- Upper extremal bound `μ.real (A ∩ B) ≤ sSup ((fun ω ↦ (γ Λ ω).real A) '' B) * μ.real B` for
`cylinderEventsOn S (Λ : Set I)ᶜ`-measurable `B`. -/
theorem IsVolDLRCompatibleOn.measureReal_inter_le_sSup_mul
    {S : Set (∀ k, Ξ k)} {γ : Finset I → Kernel S S} {μ : Measure S}
    [IsFiniteMeasure μ] {Λ : Finset I} [IsMarkovKernel (γ Λ)]
    (hcompat : IsVolDLRCompatibleOn S γ μ) {A B : Set S}
    (hA : MeasurableSet A) (hB : MeasurableSet[cylinderEventsOn S (Λ : Set I)ᶜ] B) :
    μ.real (A ∩ B) ≤ sSup ((fun ω ↦ (γ Λ ω).real A) '' B) * μ.real B := by
  rcases B.eq_empty_or_nonempty with rfl | _
  · simp
  · have hbddA : BddAbove ((fun ω ↦ (γ Λ ω).real A) '' B) :=
      ⟨1, by rintro _ ⟨ω, _, rfl⟩; exact kernel_measureReal_le_one γ Λ A ω⟩
    have hmono := setIntegral_mono_on (kernel_measureReal_integrable γ Λ μ hA).integrableOn
      (integrableOn_const (measure_ne_top μ B))
      (cylinderEventsOn_le S (Λ : Set I)ᶜ B hB) fun ω hω ↦ le_csSup hbddA ⟨ω, hω, rfl⟩
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact (hcompat.measureReal_inter_eq_setIntegral hA hB).trans_le hmono

/-- Conditional probability bounds `sInf ≤ μ(A | B) ≤ sSup` for any positively measured event `B`
measurable outside `Λ`. -/
theorem IsVolDLRCompatibleOn.sInf_le_cond_le_sSup
    {S : Set (∀ k, Ξ k)} {γ : Finset I → Kernel S S} {μ : Measure S}
    [IsFiniteMeasure μ] {Λ : Finset I} [IsMarkovKernel (γ Λ)]
    (hcompat : IsVolDLRCompatibleOn S γ μ) {A B : Set S}
    (hA : MeasurableSet A) (hB : MeasurableSet[cylinderEventsOn S (Λ : Set I)ᶜ] B)
    (hB_pos : 0 < μ.real B) :
    sInf ((fun ω ↦ (γ Λ ω).real A) '' B) ≤ μ.real (A ∩ B) / μ.real B ∧
      μ.real (A ∩ B) / μ.real B ≤ sSup ((fun ω ↦ (γ Λ ω).real A) '' B) :=
  ⟨(le_div_iff₀ hB_pos).mpr (hcompat.sInf_mul_le_measureReal_inter hA hB),
   (div_le_iff₀ hB_pos).mpr (hcompat.measureReal_inter_le_sSup_mul hA hB)⟩

/-- A measure `μ : Measure S` is quasilocally Gibbs on `S` if it is finite-volume DLR compatible
with some quasilocal specification on `S`. -/
def IsQuasilocallyGibbsOn (S : Set (∀ k, Ξ k)) (μ : Measure S) : Prop :=
  ∃ γ : Finset I → Kernel S S,
    IsSpecificationOn S γ ∧ IsQuasilocalVolKernelOn S γ ∧ IsVolDLRCompatibleOn S γ μ

/-- Definitional unfolding of `IsQuasilocallyGibbsOn`. -/
theorem isQuasilocallyGibbsOn_def (S : Set (∀ k, Ξ k)) (μ : Measure S) :
    IsQuasilocallyGibbsOn S μ =
      (∃ γ : Finset I → Kernel S S,
        IsSpecificationOn S γ ∧ IsQuasilocalVolKernelOn S γ ∧ IsVolDLRCompatibleOn S γ μ) := by
  rfl

/-- Characterization of `IsQuasilocallyGibbsOn`. -/
@[simp, grind =]
theorem isQuasilocallyGibbsOn_iff {S : Set (∀ k, Ξ k)} {μ : Measure S} :
    IsQuasilocallyGibbsOn S μ ↔
      ∃ γ : Finset I → Kernel S S,
        IsSpecificationOn S γ ∧ IsQuasilocalVolKernelOn S γ ∧ IsVolDLRCompatibleOn S γ μ := by
  rfl

end VolDLRCompatibleOn

/-! ### Separating witnesses on proper subspaces of `ℕ → Fin 3` -/

section Witnesses

private def binaryFin3Set : Set (ℕ → Fin 3) :=
  Set.univ.pi fun _ ↦ ({0, 1} : Set (Fin 3))

private lemma measurableSet_binaryFin3Set : MeasurableSet binaryFin3Set :=
  MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete

private lemma nontrivial_binaryFin3Set : Nontrivial binaryFin3Set := by
  refine ⟨⟨⟨fun _ ↦ 0, fun _ _ ↦ by simp⟩, ⟨fun _ ↦ 1, fun _ _ ↦ by simp⟩, fun h ↦ ?_⟩⟩
  have h0 := congrFun (congrArg Subtype.val h) 0
  simp at h0

private lemma binaryFin3Set_ne_univ : binaryFin3Set ≠ Set.univ := fun h ↦ by
  have h2 := (h ▸ mem_univ (fun _ : ℕ ↦ (2 : Fin 3))) 0 (mem_univ 0)
  dsimp [binaryFin3Set] at h2; simp at h2

private lemma spliceConfig_mem_binaryFin3Set (Λ : Finset ℕ) {ξ' : ℕ → Fin 3}
    (hξ' : ξ' ∈ binaryFin3Set) (ω : binaryFin3Set) :
    spliceConfig Λ ξ' ω.val ∈ binaryFin3Set := fun k _ ↦ by
  by_cases hk : k ∈ Λ
  · rw [spliceConfig_of_mem hk]; exact hξ' k (mem_univ k)
  · rw [spliceConfig_of_notMem hk]; exact ω.property k (mem_univ k)

private lemma measurable_spliceConfig_binaryFin3Set (Λ : Finset ℕ) {ξ' : ℕ → Fin 3}
    (hξ' : ξ' ∈ binaryFin3Set) :
    Measurable fun ω : binaryFin3Set ↦
      (⟨spliceConfig Λ ξ' ω.val, spliceConfig_mem_binaryFin3Set Λ hξ' ω⟩ : binaryFin3Set) := by
  refine Measurable.subtype_mk (measurable_pi_iff.mpr fun k ↦ ?_)
  by_cases hk : k ∈ Λ
  · simp only [spliceConfig_of_mem hk]; exact measurable_const
  · simp only [spliceConfig_of_notMem hk]
    exact (measurable_pi_apply k).comp measurable_subtypeVal

private lemma measurable_compl_spliceConfig_binaryFin3Set (Λ : Finset ℕ) {ξ' : ℕ → Fin 3}
    (hξ' : ξ' ∈ binaryFin3Set) :
    @Measurable binaryFin3Set binaryFin3Set
      (cylinderEventsOn binaryFin3Set (Λ : Set ℕ)ᶜ) inferInstance
      (fun ω : binaryFin3Set ↦
        ⟨spliceConfig Λ ξ' ω.val, spliceConfig_mem_binaryFin3Set Λ hξ' ω⟩) := by
  have h : Measurable[cylinderEventsOn binaryFin3Set (Λ : Set ℕ)ᶜ]
      fun ω : binaryFin3Set ↦ spliceConfig Λ ξ' ω.val := by
    rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun k ↦ ?_
    rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
    by_cases hk : k ∈ Λ
    · simp only [Function.comp_def, spliceConfig_of_mem hk]; exact measurable_const
    · simp only [Function.comp_def, spliceConfig_of_notMem hk]
      rw [cylinderEventsOn_def]
      exact (measurable_cylinderEvent_apply (by simp [hk])).comp
        (measurable_iff_comap_le.mpr le_rfl)
  exact h.subtype_mk

private lemma spliceConfig_idem_subset {I : Type*} {Ξ : I → Type*} {Λ Δ : Finset I}
    (hΛΔ : Λ ⊆ Δ) (ξ' ξ : ∀ k, Ξ k) :
    spliceConfig Λ ξ' (spliceConfig Δ ξ' ξ) = spliceConfig Δ ξ' ξ := by
  ext k
  by_cases hkΛ : k ∈ Λ
  · rw [spliceConfig_of_mem hkΛ, spliceConfig_of_mem (hΛΔ hkΛ)]
  · rw [spliceConfig_of_notMem hkΛ]

private lemma mem_iff_of_cylinderEventsOn_compl {I : Type*} {Ξ : I → Type*}
    [∀ k, MeasurableSpace (Ξ k)] {S : Set (∀ k, Ξ k)} {Λ : Finset I} {A : Set S}
    (hA : MeasurableSet[cylinderEventsOn S (Λ : Set I)ᶜ] A) {ζ η : S}
    (heq : ∀ k ∉ Λ, ζ.val k = η.val k) : ζ ∈ A ↔ η ∈ A := by
  classical
  have hA' : Measurable[cylinderEventsOn S (Λ : Set I)ᶜ] (A.indicator fun _ ↦ (1 : ℝ)) :=
    measurable_const.indicator hA
  have hind := eq_of_measurable_comap_restrict hA' (ζ := ζ) (η := η) fun k hk ↦
    heq k (by simpa using hk)
  by_cases hζ : ζ ∈ A <;> by_cases hη : η ∈ A <;> simp [hζ, hη] at hind ⊢

/-- Positive witness: on the proper multi-element product subspace
`S = {ξ : ℕ → Fin 3 | ∀ k, ξ k ∈ {0, 1}}`, there exist a quasilocal Georgii specification `γ` and
a probability measure `μ` satisfying `IsQuasilocallyGibbsOn S μ`. -/
theorem exists_nontrivial_quasilocal_specification_witness :
    ∃ (S : Set (ℕ → Fin 3)) (γ : Finset ℕ → Kernel S S) (μ : Measure S),
      Nontrivial S ∧ S ≠ Set.univ ∧ MeasurableSet S ∧
        IsSpecificationOn S γ ∧ IsQuasilocalVolKernelOn S γ ∧
        IsProbabilityMeasure μ ∧ IsVolDLRCompatibleOn S γ μ ∧ IsQuasilocallyGibbsOn S μ := by
  classical
  let S := binaryFin3Set
  let ξ₀ : ℕ → Fin 3 := fun _ ↦ 0
  have hξ₀ : ξ₀ ∈ S := fun _ _ ↦ by simp [ξ₀]
  let ω₀ : S := ⟨ξ₀, hξ₀⟩
  let φ (Λ : Finset ℕ) (ω : S) : S :=
    ⟨spliceConfig Λ ξ₀ ω.val, spliceConfig_mem_binaryFin3Set Λ hξ₀ ω⟩
  let γ : Finset ℕ → Kernel S S := fun Λ ↦
    { toFun := fun ω ↦ Measure.dirac (φ Λ ω)
      measurable' := Measure.measurable_dirac.comp (measurable_spliceConfig_binaryFin3Set Λ hξ₀) }
  let μ : Measure S := Measure.dirac ω₀
  have hSpec : IsSpecificationOn S γ :=
    ⟨fun _ ↦ ⟨fun _ ↦ Measure.dirac.isProbabilityMeasure⟩,
     fun Λ A hA ↦ by
      have hφ_ext := measurable_compl_spliceConfig_binaryFin3Set Λ hξ₀
      change Measurable[cylinderEventsOn S (Λ : Set ℕ)ᶜ] fun ω ↦ Measure.dirac (φ Λ ω) A
      exact (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp hφ_ext),
     fun Λ A hA ω ↦ by
      have hA_amb := cylinderEventsOn_le S (Λ : Set ℕ)ᶜ A hA
      have hmem : φ Λ ω ∈ A ↔ ω ∈ A :=
        mem_iff_of_cylinderEventsOn_compl hA fun k hk ↦ by simp [φ, spliceConfig_of_notMem hk]
      simp [γ, Measure.dirac_apply' _ hA_amb, Set.indicator_apply, hmem],
     fun Λ Δ hΛΔ A hA ω ↦ by
      change ∫⁻ η, γ Λ η A ∂(Measure.dirac (φ Δ ω)) = Measure.dirac (φ Δ ω) A
      rw [lintegral_dirac' _ (Kernel.measurable_coe (γ Λ) hA)]
      have hφ : φ Λ (φ Δ ω) = φ Δ ω := Subtype.ext (spliceConfig_idem_subset hΛΔ ξ₀ ω.val)
      change Measure.dirac (φ Λ (φ Δ ω)) A = Measure.dirac (φ Δ ω) A; rw [hφ]⟩
  have hQL : IsQuasilocalVolKernelOn S γ := fun Λ Δ f hf _ Λs hΛs ε hε ↦ by
    obtain ⟨N, hN⟩ := hΛs.exists_subset_finset Δ
    refine ⟨N, fun n hn ζ η heq ↦ ?_⟩
    have hf_amb := (hf.mono (cylinderEventsOn_le S (Δ : Set ℕ)) le_rfl).stronglyMeasurable
    have hζ : ∫ ω, f ω ∂(γ Λ ζ) = f (φ Λ ζ) := integral_dirac' f (φ Λ ζ) hf_amb
    have hη : ∫ ω, f ω ∂(γ Λ η) = f (φ Λ η) := integral_dirac' f (φ Λ η) hf_amb
    have hfeq : f (φ Λ ζ) = f (φ Λ η) := eq_of_measurable_comap_restrict hf fun k hk ↦ by
      by_cases hkΛ : k ∈ Λ
      · simp [φ, spliceConfig_of_mem hkΛ]
      · simp only [φ, spliceConfig_of_notMem hkΛ]; exact heq k (hN n hn (Finset.mem_coe.mp hk))
    rw [hζ, hη, hfeq, sub_self, abs_zero]; exact hε.le
  have hDLR : IsVolDLRCompatibleOn S γ μ := fun Λ A B hA hB ↦ by
    have hB_amb := cylinderEventsOn_le S (Λ : Set ℕ)ᶜ B hB
    have hφ₀ : φ Λ ω₀ = ω₀ := Subtype.ext (spliceConfig_self Λ ξ₀)
    have hrhs : ∫⁻ ω in B, γ Λ ω A ∂μ =
        ∫⁻ ω, B.indicator (fun ω ↦ γ Λ ω A) ω ∂(Measure.dirac ω₀) := by
      rw [← lintegral_indicator hB_amb]
    rw [hrhs, lintegral_dirac' _ ((Kernel.measurable_coe (γ Λ) hA).indicator hB_amb)]
    simp only [μ, Measure.dirac_apply' _ (hA.inter hB_amb), γ, Kernel.coe_mk]
    by_cases hω₀A : ω₀ ∈ A <;> by_cases hω₀B : ω₀ ∈ B <;>
      simp [hω₀A, hω₀B, hφ₀, Measure.dirac_apply' _ hA]
  exact ⟨S, γ, μ, nontrivial_binaryFin3Set, binaryFin3Set_ne_univ, measurableSet_binaryFin3Set,
    hSpec, hQL, inferInstance, hDLR, ⟨γ, hSpec, hQL, hDLR⟩⟩

/-- Negative witness: on the proper multi-element product subspace
`S = {ξ : ℕ → Fin 3 | ∀ k, ξ k ∈ {0, 1}}`, there exists a valid Georgii specification `γ` (Markov,
proper, and consistent) that fails `IsQuasilocalVolKernelOn S γ`. -/
theorem exists_nontrivial_non_quasilocal_specification_witness :
    ∃ (S : Set (ℕ → Fin 3)) (γ : Finset ℕ → Kernel S S),
      Nontrivial S ∧ S ≠ Set.univ ∧ MeasurableSet S ∧
        IsSpecificationOn S γ ∧ ¬ IsQuasilocalVolKernelOn S γ := by
  classical
  let S := binaryFin3Set
  let ξ₀ : ℕ → Fin 3 := fun _ ↦ 0
  let ξ₁ : ℕ → Fin 3 := fun _ ↦ 1
  have hξ₀ : ξ₀ ∈ S := fun _ _ ↦ by simp [ξ₀]
  have hξ₁ : ξ₁ ∈ S := fun _ _ ↦ by simp [ξ₁]
  let E : Set S := {ω : S | ∃ N : ℕ, ∀ k ≥ N, ω.val k = 0}
  have hE_tail : ∀ Λ : Finset ℕ, MeasurableSet[cylinderEventsOn S (Λ : Set ℕ)ᶜ] E := fun Λ ↦ by
    let M : ℕ := Λ.sup id + 1
    let T : Set (ℕ → Fin 3) :=
      ⋃ N : {N : ℕ // M ≤ N}, ⋂ k : {k : ℕ // N.val ≤ k}, {ξ : ℕ → Fin 3 | ξ k.val = 0}
    have hT_cyl : MeasurableSet[cylinderEvents (Λ : Set ℕ)ᶜ] T :=
      MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun k ↦
        (measurable_cylinderEvent_apply fun hmem ↦ (Nat.lt_succ_self (Λ.sup id)).not_ge
          ((N.property.trans k.property).trans (Finset.le_sup (f :=
              id) hmem))) (MeasurableSet.singleton 0)
    have hE_eq : E = Subtype.val ⁻¹' T := by
      ext ω
      simp only [E, T, Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq,
        Subtype.exists, Subtype.forall]
      exact ⟨fun ⟨N, hN⟩ ↦ ⟨max N M, le_max_right N M, fun k hk ↦
        hN k ((le_max_left N M).trans hk)⟩, fun ⟨N, _, hN⟩ ↦ ⟨N, fun k hk ↦ hN k hk⟩⟩
    rw [cylinderEventsOn_def, hE_eq]; exact ⟨T, hT_cyl, rfl⟩
  have hE_amb : MeasurableSet E := cylinderEventsOn_le S (∅ : Finset ℕ)ᶜ E (hE_tail ∅)
  let φ (Λ : Finset ℕ) (ω : S) : S :=
    ⟨if ω ∈ E then spliceConfig Λ ξ₀ ω.val else spliceConfig Λ ξ₁ ω.val, by
      split_ifs
      · exact spliceConfig_mem_binaryFin3Set Λ hξ₀ ω
      · exact spliceConfig_mem_binaryFin3Set Λ hξ₁ ω⟩
  let γ : Finset ℕ → Kernel S S := fun Λ ↦
    { toFun := fun ω ↦ Measure.dirac (φ Λ ω)
      measurable' := Measure.measurable_dirac.comp (Measurable.subtype_mk
        (Measurable.ite hE_amb (measurable_spliceConfig_binaryFin3Set Λ hξ₀).subtypeVal
          (measurable_spliceConfig_binaryFin3Set Λ hξ₁).subtypeVal)) }
  have hSpec : IsSpecificationOn S γ :=
    ⟨fun _ ↦ ⟨fun _ ↦ Measure.dirac.isProbabilityMeasure⟩,
     fun Λ A hA ↦ by
      have hφ_ext : @Measurable S S (cylinderEventsOn S (Λ : Set ℕ)ᶜ) inferInstance (φ Λ) :=
        (Measurable.ite (hE_tail Λ)
          (measurable_compl_spliceConfig_binaryFin3Set Λ hξ₀).subtypeVal
          (measurable_compl_spliceConfig_binaryFin3Set Λ hξ₁).subtypeVal).subtype_mk
      change Measurable[cylinderEventsOn S (Λ : Set ℕ)ᶜ] fun ω ↦ Measure.dirac (φ Λ ω) A
      exact (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp hφ_ext),
     fun Λ A hA ω ↦ by
      have hA_amb := cylinderEventsOn_le S (Λ : Set ℕ)ᶜ A hA
      have hmem : φ Λ ω ∈ A ↔ ω ∈ A := mem_iff_of_cylinderEventsOn_compl hA fun k hk ↦ by
        dsimp [φ]; split_ifs <;> simp [spliceConfig_of_notMem hk]
      simp [γ, Measure.dirac_apply' _ hA_amb, Set.indicator_apply, hmem],
     fun Λ Δ hΛΔ A hA ω ↦ by
      change ∫⁻ η, γ Λ η A ∂(Measure.dirac (φ Δ ω)) = Measure.dirac (φ Δ ω) A
      rw [lintegral_dirac' _ (Kernel.measurable_coe (γ Λ) hA)]
      have hE_eq : φ Δ ω ∈ E ↔ ω ∈ E :=
        mem_iff_of_cylinderEventsOn_compl (hE_tail Δ) fun k hk ↦ by
          dsimp [φ]; split_ifs <;> simp [spliceConfig_of_notMem hk]
      have hφ : φ Λ (φ Δ ω) = φ Δ ω := by
        apply Subtype.ext
        have houter : ∀ x : S, (φ Λ x).val =
            if x ∈ E then spliceConfig Λ ξ₀ x.val else spliceConfig Λ ξ₁ x.val := fun _ ↦ rfl
        rw [houter]
        by_cases hωE : ω ∈ E
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hE_eq.mpr hωE) h]
          change spliceConfig Λ ξ₀ (if ω ∈ E then spliceConfig Δ ξ₀ ω.val else _) =
            if ω ∈ E then spliceConfig Δ ξ₀ ω.val else _
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hωE h]
          exact spliceConfig_idem_subset hΛΔ ξ₀ ω.val
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hE_eq.mp h) hωE]
          change spliceConfig Λ ξ₁ (if ω ∈ E then _ else spliceConfig Δ ξ₁ ω.val) =
            if ω ∈ E then _ else spliceConfig Δ ξ₁ ω.val
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hωE]
          exact spliceConfig_idem_subset hΛΔ ξ₁ ω.val
      change Measure.dirac (φ Λ (φ Δ ω)) A = Measure.dirac (φ Δ ω) A; rw [hφ]⟩
  have hNotQL : ¬ IsQuasilocalVolKernelOn S γ := fun hql ↦ by
    let f : S → ℝ := fun ω ↦ if ω.val 0 = 0 then 1 else 0
    have hf_cyl : Measurable[cylinderEventsOn S ({0} : Finset ℕ)] f :=
      (Measurable.of_discrete (f := fun x : Fin 3 ↦ if x = 0 then (1 : ℝ) else 0)).comp <| by
        rw [cylinderEventsOn_def]
        exact (measurable_cylinderEvent_apply (by simp)).comp (measurable_iff_comap_le.mpr le_rfl)
    have hf_amb :=
      (hf_cyl.mono (cylinderEventsOn_le S ({0} : Finset ℕ)) le_rfl).stronglyMeasurable
    let Λs : ℕ → Finset ℕ := Finset.range
    have hΛs : IsCofinalExhaustion Λs :=
      ⟨fun _ _ hmn ↦ Finset.range_mono hmn, Set.eq_univ_iff_forall.mpr fun k ↦
        Set.mem_iUnion.mpr
          ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_self k))⟩⟩
    obtain ⟨N, hN⟩ := hql {0} {0} f hf_cyl ⟨1, fun ω ↦ by dsimp [f]; split_ifs <;> norm_num⟩
      Λs hΛs (1 / 2) (by norm_num)
    let ζ : S := ⟨ξ₀, hξ₀⟩
    let η_seq : ℕ → Fin 3 := fun k ↦ if k < N then 0 else 1
    let η : S := ⟨η_seq, fun k _ ↦ by dsimp [η_seq]; split_ifs <;> simp⟩
    have hζE : ζ ∈ E := ⟨0, fun _ _ ↦ rfl⟩
    have hηE : η ∉ E := fun ⟨M, hM⟩ ↦ by
      have hval := hM (max M N) (le_max_left M N)
      have hge : ¬ max M N < N := not_lt.mpr (le_max_right M N)
      simp [η, η_seq, hge] at hval
    have hIζ : ∫ ω, f ω ∂(γ {0} ζ) = 1 := by
      simp only [γ, Kernel.coe_mk]
      rw [integral_dirac' f (φ {0} ζ) hf_amb]; simp [f, φ, hζE, ξ₀]
    have hIη : ∫ ω, f ω ∂(γ {0} η) = 0 := by
      simp only [γ, Kernel.coe_mk]
      rw [integral_dirac' f (φ {0} η) hf_amb]; simp [f, φ, hηE, ξ₁]
    have hbound := hN N le_rfl ζ η fun k hk ↦ by simp [ζ, η, ξ₀, η_seq, Finset.mem_range.mp hk]
    rw [hIζ, hIη] at hbound; norm_num at hbound
  exact ⟨S, γ, nontrivial_binaryFin3Set, binaryFin3Set_ne_univ, measurableSet_binaryFin3Set,
    hSpec, hNotQL⟩

end Witnesses

/-! ### Infinite-volume finite-range Dobrushin Lyapunov comparison theorem -/

section FiniteRangeDobrushinComparison

variable {I : Type*} {Ξ : I → Type*} [∀ k, MeasurableSpace (Ξ k)]

private lemma integrable_of_abs_le_const {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)

private lemma exists_center_abs_sub_le_half {α : Type*} {f : α → ℝ} {M B : ℝ}
    (hM : ∀ x, |f x| ≤ M) (hosc : ∀ x y, |f x - f y| ≤ B) :
    ∃ m : ℝ, ∀ x, |f x - m| ≤ B / 2 := by
  rcases isEmpty_or_nonempty α with hEmpty | hNe
  · exact ⟨0, fun x ↦ (IsEmpty.false x).elim⟩
  · have : Nonempty α := hNe
    have hbddA : BddAbove (Set.range f) :=
      ⟨M, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hM x)⟩
    have hbddB : BddBelow (Set.range f) :=
      ⟨-M, by rintro _ ⟨x, rfl⟩; exact neg_le.mp ((neg_le_abs _).trans (hM x))⟩
    have hdiff : sSup (Set.range f) - sInf (Set.range f) ≤ B := by
      rw [sub_le_iff_le_add]
      refine csSup_le (Set.range_nonempty f) fun _ ⟨x, hx⟩ ↦ ?_
      have hinf : f x - B ≤ sInf (Set.range f) :=
        le_csInf (Set.range_nonempty f) fun _ ⟨y, hy⟩ ↦ by
          rw [← hy]; linarith [(abs_sub_le_iff.mp (hosc x y)).1]
      rw [← hx]; linarith
    refine ⟨(sSup (Set.range f) + sInf (Set.range f)) / 2, fun x ↦ abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith [csInf_le hbddB ⟨x, rfl⟩, hdiff]
    · linarith [le_csSup hbddA ⟨x, rfl⟩, hdiff]

private lemma isUniformlyLocal_siteCondExp_of_site
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} (i : I) [IsMarkovKernel (π i)]
    (hql : ∀ ε > 0, ∃ U : Finset I, ∀ η ζ, (∀ k ∈ U, η k = ζ k) → probTvDist (π i η) (π i ζ) ≤ ε)
    {g : (∀ k, Ξ k) → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : ∀ ξ, |g ξ| ≤ M)
    (hg_loc : IsUniformlyLocal g) :
    IsUniformlyLocal (siteCondExp π i g) := by
  classical
  refine isUniformlyLocal_iff.mpr fun ε hε ↦ ?_
  let M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by positivity
  have hM' : ∀ ξ, |g ξ| ≤ M' := fun ξ ↦ (hM ξ).trans (by dsimp [M']; linarith [le_max_left M 0])
  obtain ⟨U₁, hU₁⟩ := isUniformlyLocal_iff.mp hg_loc (ε / 2) (half_pos hε)
  obtain ⟨U₂, hU₂⟩ := hql (ε / (4 * M')) (div_pos hε (by positivity))
  refine ⟨U₁ ∪ U₂, fun η ζ heq ↦ ?_⟩
  rw [siteCondExp_apply, siteCondExp_apply]
  let fη : Ξ i → ℝ := fun x ↦ g (updateCoord η i x)
  let fζ : Ξ i → ℝ := fun x ↦ g (updateCoord ζ i x)
  have hfη_meas : Measurable fη := hg_meas.comp (measurable_updateCoord_right η i)
  have hfζ_meas : Measurable fζ := hg_meas.comp (measurable_updateCoord_right ζ i)
  have hpart1 : |∫ x, fη x ∂(π i η) - ∫ x, fη x ∂(π i ζ)| ≤ ε / 2 := by
    have hb := abs_integral_sub_integral_le_two_mul_probTvDist (π i η) (π i ζ) hfη_meas hM'_pos.le
      (Eventually.of_forall fun _ ↦ hM' _) (Eventually.of_forall fun _ ↦ hM' _)
    have hmul : 2 * M' * (ε / (4 * M')) = ε / 2 := by field_simp [hM'_pos.ne']; ring
    exact hb.trans ((mul_le_mul_of_nonneg_left
      (hU₂ η ζ fun k hk ↦ heq k (Finset.mem_union_right U₁ hk)) (by positivity)).trans_eq hmul)
  have hpart2 : |∫ x, fη x ∂(π i ζ) - ∫ x, fζ x ∂(π i ζ)| ≤ ε / 2 := by
    rw [← integral_sub (integrable_of_abs_le_const (π i ζ) hfη_meas fun _ ↦ hM' _)
      (integrable_of_abs_le_const (π i ζ) hfζ_meas fun _ ↦ hM' _)]
    have hae : ∀ᵐ x ∂(π i ζ), ‖fη x - fζ x‖ ≤ ε / 2 := Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      refine hU₁ (updateCoord η i x) (updateCoord ζ i x) fun k hk ↦ ?_
      rcases eq_or_ne k i with rfl | hki
      · simp
      · rw [updateCoord_of_ne hki, updateCoord_of_ne hki, heq k (Finset.mem_union_left U₂ hk)]
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hae
  linarith [abs_sub_le (∫ x, fη x ∂(π i η)) (∫ x, fη x ∂(π i ζ)) (∫ x, fζ x ∂(π i ζ))]

private lemma abs_siteCondExp_sub_le_dobrushinOscStep_of_site
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} (i : I) [IsMarkovKernel (π i)]
    (hπi : ∀ η ζ : ∀ k, Ξ k, (∀ k, k ≠ i → η k = ζ k) → π i η = π i ζ)
    {g : (∀ k, Ξ k) → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : ∀ ξ, |g ξ| ≤ M)
    {b : I → ℝ} (hb : ∀ k η ζ, (∀ l, l ≠ k → η l = ζ l) → |g η - g ζ| ≤ b k)
    (j : I) {η ζ : ∀ k, Ξ k} (heq : ∀ k, k ≠ j → η k = ζ k) :
    |siteCondExp π i g η - siteCondExp π i g ζ| ≤ dobrushinOscStep π Set.univ i b j := by
  rcases eq_or_ne j i with rfl | hij
  · rw [dobrushinOscStep_same, siteCondExp_apply, siteCondExp_apply, hπi η ζ heq]
    have hfun : (fun x : Ξ j ↦ g (updateCoord η j x)) = fun x : Ξ j ↦ g (updateCoord ζ j x) :=
      funext fun x ↦ congrArg g <| funext fun k ↦ by
        rcases eq_or_ne k j with rfl | hkj
        · simp
        · rw [updateCoord_of_ne hkj, updateCoord_of_ne hkj, heq k hkj]
    rw [hfun, sub_self, abs_zero]
  · rw [dobrushinOscStep_of_ne π Set.univ hij, siteCondExp_apply, siteCondExp_apply]
    have hbi : 0 ≤ b i := by simpa using hb i η η fun _ _ ↦ rfl
    let fη : Ξ i → ℝ := fun x ↦ g (updateCoord η i x)
    let fζ : Ξ i → ℝ := fun x ↦ g (updateCoord ζ i x)
    have hfη_meas : Measurable fη := hg_meas.comp (measurable_updateCoord_right η i)
    have hfζ_meas : Measurable fζ := hg_meas.comp (measurable_updateCoord_right ζ i)
    obtain ⟨m, hm⟩ := exists_center_abs_sub_le_half (fun x ↦ hM (updateCoord η i x))
      fun x y ↦ hb i _ _ fun l hli ↦ by rw [updateCoord_of_ne hli, updateCoord_of_ne hli]
    have hpart1 : |∫ x, fη x ∂(π i η) - ∫ x, fη x ∂(π i ζ)| ≤
        b i * dobrushinEntryOn π Set.univ i j := by
      have hshift : ∫ x, fη x ∂(π i η) - ∫ x, fη x ∂(π i ζ) =
          ∫ x, (fη x - m) ∂(π i η) - ∫ x, (fη x - m) ∂(π i ζ) := by
        have hintη := integrable_of_abs_le_const (π i η) hfη_meas fun _ ↦ hM _
        have hintζ := integrable_of_abs_le_const (π i ζ) hfη_meas fun _ ↦ hM _
        rw [integral_sub hintη (integrable_const m), integral_sub hintζ (integrable_const m),
          integral_const, integral_const]
        simp
      rw [hshift]
      have htv := abs_integral_sub_integral_le_two_mul_probTvDist (π i η) (π i ζ)
        (hfη_meas.sub_const m) (div_nonneg hbi zero_le_two)
        (Eventually.of_forall hm) (Eventually.of_forall hm)
      rw [show 2 * (b i / 2) = b i by ring] at htv
      exact htv.trans (mul_le_mul_of_nonneg_left (probTvDist_le_dobrushinEntry π i j heq) hbi)
    have hpart2 : |∫ x, fη x ∂(π i ζ) - ∫ x, fζ x ∂(π i ζ)| ≤ b j := by
      rw [← integral_sub (integrable_of_abs_le_const _ hfη_meas fun _ ↦ hM _)
        (integrable_of_abs_le_const _ hfζ_meas fun _ ↦ hM _)]
      have hae : ∀ᵐ x ∂(π i ζ), ‖fη x - fζ x‖ ≤ b j := Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        refine hb j _ _ fun l hlj ↦ ?_
        rcases eq_or_ne l i with rfl | hli
        · simp
        · rw [updateCoord_of_ne hli, updateCoord_of_ne hli, heq l hlj]
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hae
    linarith [abs_sub_le (∫ x, fη x ∂(π i η)) (∫ x, fη x ∂(π i ζ)) (∫ x, fζ x ∂(π i ζ))]

private lemma dobrushinOscStep_lyapunov_le
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} {d : I → ℕ} {i : I} [IsMarkovKernel (π i)]
    (hπi : ∀ η ζ : ∀ k, Ξ k, (∀ k, k ≠ i → η k = ζ k) → π i η = π i ζ)
    {c : ℝ} (hc_lt : c < 1)
    (hSupp : ∃ S_i : Finset I,
      (∀ j ∉ S_i, dobrushinEntry π i j = 0) ∧
      (∀ j ∈ S_i, d j ≤ d i + 1) ∧
      ∑ j ∈ S_i, dobrushinEntry π i j ≤ c)
    {b : I → ℝ} (hb_nn : ∀ k, 0 ≤ b k) {F : Finset I} (hF : ∀ k ∉ F, b k = 0) :
    let c' := max c (1 / 2)
    let q := (1 + c') / (2 * c')
    ∃ F' : Finset I,
      (∀ k ∉ F', dobrushinOscStep π Set.univ i b k = 0) ∧
      ∑' k, dobrushinOscStep π Set.univ i b k * q ^ (d k) ≤
        ∑' k, b k * q ^ (d k) - ((1 - c') / 2) * (b i * q ^ (d i)) := by
  classical
  obtain ⟨S_i, hS_supp, hS_dist, hS_sum⟩ := hSupp
  let c' : ℝ := max c (1 / 2)
  let q : ℝ := (1 + c') / (2 * c')
  have hc'_pos : 0 < c' := by linarith [le_max_right c (1 / 2)]
  have hc'_lt : c' < 1 := max_lt hc_lt (by norm_num)
  have hq_gt_one : 1 < q := by rw [one_lt_div (by positivity)]; linarith
  have hq_pos : 0 < q := by linarith
  let b' := dobrushinOscStep π Set.univ i b
  have hb'_zero : ∀ k ∉ F ∪ S_i, b' k = 0 := fun k hk ↦ by
    rcases eq_or_ne k i with rfl | hki
    · exact dobrushinOscStep_same π Set.univ k b
    · have hkF : k ∉ F := fun h ↦ hk (Finset.mem_union_left S_i h)
      have hkS : k ∉ S_i := fun h ↦ hk (Finset.mem_union_right F h)
      rw [show b' k = dobrushinOscStep π Set.univ i b k from rfl,
        dobrushinOscStep_of_ne π Set.univ hki, hF k hkF, ← dobrushinEntry_def,
        hS_supp k hkS, mul_zero, add_zero]
  refine ⟨F ∪ S_i, hb'_zero, ?_⟩
  let G : Finset I := insert i (F ∪ S_i)
  have hiG : i ∈ G := Finset.mem_insert_self i _
  have hb'_tsum : ∑' k, b' k * q ^ (d k) = ∑ k ∈ G, b' k * q ^ (d k) := tsum_eq_sum fun k hk ↦ by
    rw [hb'_zero k fun h ↦ hk (Finset.mem_insert_of_mem h), zero_mul]
  have hb_tsum : ∑' k, b k * q ^ (d k) = ∑ k ∈ G, b k * q ^ (d k) := tsum_eq_sum fun k hk ↦ by
    rw [hF k fun h ↦ hk (Finset.mem_insert_of_mem (Finset.mem_union_left S_i h)), zero_mul]
  have hii : dobrushinEntry π i i = 0 := by
    rw [dobrushinEntry_def]
    exact le_antisymm (dobrushinEntryOn_le_of_forall le_rfl fun η _ ζ _ heq ↦ by
      rw [hπi η ζ heq, probTvDist_self]) (dobrushinEntryOn_nonneg π Set.univ i i)
  have hlhs_eq : (∑ k ∈ G, b' k * q ^ (d k)) + b i * q ^ (d i) =
      ∑ k ∈ G, (b' k * q ^ (d k) + if k = i then b i * q ^ (d i) else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [hiG]
  have hrhs_eq : (∑ k ∈ G, b k * q ^ (d k)) + b i * ∑ k ∈ G, dobrushinEntry π i k * q ^ (d k) =
      ∑ k ∈ G, (b k * q ^ (d k) + b i * (dobrushinEntry π i k * q ^ (d k))) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hsum_ident : (∑ k ∈ G, b' k * q ^ (d k)) + b i * q ^ (d i) =
      (∑ k ∈ G, b k * q ^ (d k)) + b i * ∑ k ∈ G, dobrushinEntry π i k * q ^ (d k) := by
    rw [hlhs_eq, hrhs_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases eq_or_ne k i with rfl | hki
    · simp [b', hii]
    · simp [b', dobrushinEntry_def, hki]; ring
  have hS_sumG : ∑ k ∈ G, dobrushinEntry π i k * q ^ (d k) =
      ∑ k ∈ S_i, dobrushinEntry π i k * q ^ (d k) := by
    rw [← Finset.sum_subset (Finset.Subset.trans Finset.subset_union_right
      (Finset.subset_insert _ _))]
    intro k _ hkS; rw [hS_supp k hkS, zero_mul]
  have hS_bound : ∑ k ∈ S_i, dobrushinEntry π i k * q ^ (d k) ≤ c' * (q * q ^ (d i)) := calc
    ∑ k ∈ S_i, dobrushinEntry π i k * q ^ (d k)
      ≤ ∑ k ∈ S_i, dobrushinEntry π i k * q ^ (d i + 1) := Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq_gt_one.le (hS_dist k hk))
          (dobrushinEntry_nonneg π i k)
    _ = (∑ k ∈ S_i, dobrushinEntry π i k) * q ^ (d i + 1) := (Finset.sum_mul _ _ _).symm
    _ ≤ c * (q * q ^ (d i)) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right hS_sum (by positivity)
    _ ≤ c' * (q * q ^ (d i)) := mul_le_mul_of_nonneg_right (le_max_left c (1 / 2)) (by positivity)
  have hcq : c' * q = (1 + c') / 2 := by dsimp [q]; field_simp [hc'_pos.ne']
  have hmul_le : b i * ∑ k ∈ G, dobrushinEntry π i k * q ^ (d k) ≤
      ((1 + c') / 2) * (b i * q ^ (d i)) := by
    rw [hS_sumG]
    have h1 := mul_le_mul_of_nonneg_left hS_bound (hb_nn i)
    rwa [show b i * (c' * (q * q ^ (d i))) = (c' * q) * (b i * q ^ (d i)) by ring, hcq] at h1
  rw [hb'_tsum, hb_tsum]; linarith

private lemma foldl_dobrushinOscStep_lyapunov_props
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} {d : I → ℕ} {W : Finset I}
    [∀ i, IsMarkovKernel (π i)]
    (hπ_bd : ∀ i ∈ W, ∀ η ζ : ∀ k, Ξ k, (∀ k, k ≠ i → η k = ζ k) → π i η = π i ζ)
    {c : ℝ} (hc_lt : c < 1)
    (hSupp : ∀ i ∈ W, ∃ S_i : Finset I,
      (∀ j ∉ S_i, dobrushinEntry π i j = 0) ∧
      (∀ j ∈ S_i, d j ≤ d i + 1) ∧
      ∑ j ∈ S_i, dobrushinEntry π i j ≤ c)
    {L : List I} (hL : L.Nodup) (hLW : ∀ i ∈ L, i ∈ W)
    {b : I → ℝ} (hb_nn : ∀ k, 0 ≤ b k) {F : Finset I} (hF : ∀ k ∉ F, b k = 0) :
    let c' := max c (1 / 2)
    let q := (1 + c') / (2 * c')
    let b' := L.foldl (fun u i ↦ dobrushinOscStep π Set.univ i u) b
    (∀ k, 0 ≤ b' k) ∧
      (∃ F' : Finset I, ∀ k ∉ F', b' k = 0) ∧
      ∑' k, b' k * q ^ (d k) ≤
        ∑' k, b k * q ^ (d k) - ((1 - c') / 2) * (L.map (fun i ↦ b i * q ^ (d i))).sum := by
  induction L generalizing b F with
  | nil => exact ⟨hb_nn, ⟨F, hF⟩, by simp⟩
  | cons i L ih =>
    obtain ⟨hiL, hL'⟩ := List.nodup_cons.mp hL
    have hiW : i ∈ W := hLW i (List.mem_cons_self ..)
    let c' : ℝ := max c (1 / 2)
    let q : ℝ := (1 + c') / (2 * c')
    have hc'_lt : c' < 1 := max_lt hc_lt (by norm_num)
    have hc'_pos : 0 < c' := by linarith [le_max_right c (1 / 2)]
    have hq_pos : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by linarith)
    let u := dobrushinOscStep π Set.univ i b
    have hu_nn : ∀ k, 0 ≤ u k := dobrushinOscStep_nonneg π Set.univ i hb_nn
    obtain ⟨F₁, hF₁, hstep⟩ :=
      dobrushinOscStep_lyapunov_le (hπ_bd i hiW) hc_lt (hSupp i hiW) hb_nn hF
    obtain ⟨hb'_nn, hF', htail⟩ :=
      ih hL' (fun j hj ↦ hLW j (List.mem_cons_of_mem i hj)) hu_nn hF₁
    have hmap_le : (L.map (fun j ↦ b j * q ^ (d j))).sum ≤
        (L.map (fun j ↦ u j * q ^ (d j))).sum := by
      refine List.sum_le_sum fun j hj ↦ ?_
      have hji : j ≠ i := fun h ↦ hiL (h ▸ hj)
      exact mul_le_mul_of_nonneg_right
        (le_dobrushinOscStep_of_ne π Set.univ hji (hb_nn i)) (pow_nonneg hq_pos.le _)
    have hdrop_le : ((1 - c') / 2) * (L.map (fun j ↦ b j * q ^ (d j))).sum ≤
        ((1 - c') / 2) * (L.map (fun j ↦ u j * q ^ (d j))).sum :=
      mul_le_mul_of_nonneg_left hmap_le (by linarith)
    refine ⟨hb'_nn, hF', ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]; linarith

private lemma foldl_siteCondExp_props_of_mem
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} {W : Finset I} [∀ i, IsMarkovKernel (π i)]
    (hπ_bd : ∀ i ∈ W, ∀ η ζ : ∀ k, Ξ k, (∀ k, k ≠ i → η k = ζ k) → π i η = π i ζ)
    (hπ_ql : ∀ i ∈ W, ∀ ε > 0, ∃ U : Finset I,
      ∀ η ζ, (∀ k ∈ U, η k = ζ k) → probTvDist (π i η) (π i ζ) ≤ ε)
    (L : List I) (hLW : ∀ i ∈ L, i ∈ W)
    {g : (∀ k, Ξ k) → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : ∀ ξ, |g ξ| ≤ M)
    (hg_loc : IsUniformlyLocal g) {b : I → ℝ}
    (hb : ∀ j η ζ, (∀ k, k ≠ j → η k = ζ k) → |g η - g ζ| ≤ b j) :
    Measurable (L.foldl (fun f i ↦ siteCondExp π i f) g) ∧
      (∀ ξ, |L.foldl (fun f i ↦ siteCondExp π i f) g ξ| ≤ M) ∧
      IsUniformlyLocal (L.foldl (fun f i ↦ siteCondExp π i f) g) ∧
      ∀ j η ζ, (∀ k, k ≠ j → η k = ζ k) →
        |L.foldl (fun f i ↦ siteCondExp π i f) g η -
          L.foldl (fun f i ↦ siteCondExp π i f) g ζ| ≤
          L.foldl (fun u i ↦ dobrushinOscStep π Set.univ i u) b j := by
  induction L generalizing g b with
  | nil => exact ⟨hg_meas, hM, hg_loc, hb⟩
  | cons i L ih =>
    have hiW : i ∈ W := hLW i (List.mem_cons_self ..)
    exact ih (fun j hj ↦ hLW j (List.mem_cons_of_mem i hj)) (measurable_siteCondExp π i hg_meas)
      (abs_siteCondExp_le π i hM)
      (isUniformlyLocal_siteCondExp_of_site i (hπ_ql i hiW) hg_meas hM hg_loc)
      fun j _ _ heq ↦ abs_siteCondExp_sub_le_dobrushinOscStep_of_site i (hπ_bd i hiW) hg_meas
        hM hb j heq

private lemma integral_foldl_siteCondExp_eq_of_mem
    {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)} {W : Finset I} [∀ i, IsMarkovKernel (π i)]
    {Q : Measure (∀ k, Ξ k)}
    (hQ : ∀ i ∈ W, ∀ (f : (∀ k, Ξ k) → ℝ), Measurable f → (∃ M, ∀ ξ, |f ξ| ≤ M) →
      ∫ ξ, f ξ ∂Q = ∫ ξ, siteCondExp π i f ξ ∂Q)
    (L : List I) (hLW : ∀ i ∈ L, i ∈ W)
    {g : (∀ k, Ξ k) → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : ∀ ξ, |g ξ| ≤ M) :
    ∫ ξ, L.foldl (fun f i ↦ siteCondExp π i f) g ξ ∂Q = ∫ ξ, g ξ ∂Q := by
  induction L generalizing g with
  | nil => rfl
  | cons i L ih =>
    have hiW : i ∈ W := hLW i (List.mem_cons_self ..)
    exact (ih (fun j hj ↦ hLW j (List.mem_cons_of_mem i hj)) (measurable_siteCondExp π i hg_meas)
      (abs_siteCondExp_le π i hM)).trans (hQ i hiW g hg_meas ⟨M, hM⟩).symm

/-- **Infinite-volume finite-range Dobrushin Lyapunov comparison theorem**: if two single-site
specifications `π₁, π₂` agree on a finite region `W` containing the `N`-ball `{j | d j ≤ N}` and
`π₁` satisfies boundary-only dependence, quasilocality, and a finite-range Dobrushin contraction
bound `≤ c < 1` along `d` on `W`, then any two probability measures `Q₁, Q₂` compatible with
`π₁, π₂` on `W` assign expectations to a bounded uniformly local observable `g` differing by at
most `4 * (∑ i ∈ K, b₀ i * q ^ (d i)) * (q⁻¹) ^ (N + 1)`, where `q = (1 + c') / (2 * c')` and
`c' = max c (1 / 2)`. -/
theorem abs_integral_sub_integral_le_of_eq_siteKernel_on_finset
    {d : I → ℕ} {W : Finset I} {N : ℕ} (hW : ∀ j, d j ≤ N → j ∈ W)
    {π₁ π₂ : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    [∀ i, IsMarkovKernel (π₁ i)]
    {c : ℝ} (_hc_nonneg : 0 ≤ c) (hc_lt : c < 1)
    (hπ₁_bd : ∀ i ∈ W, ∀ η ζ : ∀ k, Ξ k, (∀ k, k ≠ i → η k = ζ k) → π₁ i η = π₁ i ζ)
    (hπ₁_eq : ∀ i ∈ W, π₁ i = π₂ i)
    (hπ₁_ql : ∀ i ∈ W, ∀ ε > 0, ∃ U : Finset I,
      ∀ η ζ, (∀ k ∈ U, η k = ζ k) → probTvDist (π₁ i η) (π₁ i ζ) ≤ ε)
    (hSupp : ∀ i ∈ W, ∃ S_i : Finset I,
      (∀ j ∉ S_i, dobrushinEntry π₁ i j = 0) ∧
      (∀ j ∈ S_i, d j ≤ d i + 1) ∧
      ∑ j ∈ S_i, dobrushinEntry π₁ i j ≤ c)
    {Q₁ Q₂ : Measure (∀ k, Ξ k)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : ∀ i ∈ W, ∀ (f : (∀ k, Ξ k) → ℝ), Measurable f → (∃ M, ∀ ξ, |f ξ| ≤ M) →
      ∫ ξ, f ξ ∂Q₁ = ∫ ξ, siteCondExp π₁ i f ξ ∂Q₁)
    (hQ₂ : ∀ i ∈ W, ∀ (f : (∀ k, Ξ k) → ℝ), Measurable f → (∃ M, ∀ ξ, |f ξ| ≤ M) →
      ∫ ξ, f ξ ∂Q₂ = ∫ ξ, siteCondExp π₂ i f ξ ∂Q₂)
    {g : (∀ k, Ξ k) → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ M, ∀ ξ, |g ξ| ≤ M)
    (hg_loc : IsUniformlyLocal g)
    (K : Finset I) {b₀ : I → ℝ} (hb₀_nonneg : ∀ j, 0 ≤ b₀ j) (hb₀_supp : ∀ j ∉ K, b₀ j = 0)
    (hb₀ : ∀ j η ζ, (∀ k, k ≠ j → η k = ζ k) → |g η - g ζ| ≤ b₀ j) :
    let c' := max c (1 / 2)
    let q := (1 + c') / (2 * c')
    |∫ ξ, g ξ ∂Q₁ - ∫ ξ, g ξ ∂Q₂| ≤ 4 * (∑ i ∈ K, b₀ i * q ^ (d i)) * (q⁻¹) ^ (N + 1) := by
  classical
  dsimp only
  obtain ⟨M, hM⟩ := hg_bdd
  obtain ⟨η₀, _⟩ : (Set.univ : Set (∀ k, Ξ k)).Nonempty :=
    nonempty_of_measure_ne_zero (by simp : Q₁ Set.univ ≠ 0)
  let c' : ℝ := max c (1 / 2)
  let q : ℝ := (1 + c') / (2 * c')
  let α : ℝ := (1 - c') / 2
  have hc'_lt : c' < 1 := max_lt hc_lt (by norm_num)
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hc'_pos : 0 < c' := by linarith [le_max_right c (1 / 2)]
  have hq_gt_one : 1 < q := by
    dsimp [q]; rw [one_lt_div (by positivity)]; linarith [le_max_right c (1 / 2)]
  have hq_pos : 0 < q := by linarith
  let W_N : Finset I := W.filter (fun j ↦ d j ≤ N)
  let L : List I := W_N.toList
  have hL_nodup : L.Nodup := W_N.nodup_toList
  have hL_mem : ∀ i ∈ L, i ∈ W := fun i hi ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).1
  have hQ₂' : ∀ i ∈ W, ∀ (f : (∀ k, Ξ k) → ℝ), Measurable f → (∃ M, ∀ ξ, |f ξ| ≤ M) →
      ∫ ξ, f ξ ∂Q₂ = ∫ ξ, siteCondExp π₁ i f ξ ∂Q₂ := fun i hi f hf hMf ↦ by
    have heq : siteCondExp π₁ i f = siteCondExp π₂ i f :=
      funext fun ξ ↦ by rw [siteCondExp_apply, siteCondExp_apply, hπ₁_eq i hi]
    rw [heq]; exact hQ₂ i hi f hf hMf
  let T_f (f : (∀ k, Ξ k) → ℝ) : (∀ k, Ξ k) → ℝ := L.foldl (fun h i ↦ siteCondExp π₁ i h) f
  let T_b (b : I → ℝ) : I → ℝ := L.foldl (fun u i ↦ dobrushinOscStep π₁ Set.univ i u) b
  let gs : ℕ → (∀ k, Ξ k) → ℝ := fun m ↦ T_f^[m] g
  let bs : ℕ → I → ℝ := fun m ↦ T_b^[m] b₀
  let Φ : (I → ℝ) → ℝ := fun b ↦ ∑' j, b j * q ^ (d j)
  let Φin : (I → ℝ) → ℝ := fun b ↦ ∑ j ∈ W_N, b j * q ^ (d j)
  have hΦ₀ : Φ b₀ = ∑ i ∈ K, b₀ i * q ^ (d i) :=
    tsum_eq_sum fun j hj ↦ by rw [hb₀_supp j hj, zero_mul]
  have hΦ_nn : ∀ b : I → ℝ, (∀ j, 0 ≤ b j) → 0 ≤ Φ b := fun b hb_nn ↦
    tsum_nonneg fun j ↦ mul_nonneg (hb_nn j) (pow_nonneg hq_pos.le _)
  have hseq : ∀ m : ℕ,
      (∫ ξ, gs m ξ ∂Q₁ = ∫ ξ, g ξ ∂Q₁) ∧ (∫ ξ, gs m ξ ∂Q₂ = ∫ ξ, g ξ ∂Q₂) ∧
      Measurable (gs m) ∧ (∀ ξ, |gs m ξ| ≤ M) ∧ IsUniformlyLocal (gs m) ∧
      (∀ j η ζ, (∀ k, k ≠ j → η k = ζ k) → |gs m η - gs m ζ| ≤ bs m j) ∧
      (∀ j, 0 ≤ bs m j) ∧ (∃ F : Finset I, ∀ j ∉ F, bs m j = 0) := by
    intro m; induction m with
    | zero => exact ⟨rfl, rfl, hg_meas, hM, hg_loc, hb₀, hb₀_nonneg, ⟨K, hb₀_supp⟩⟩
    | succ m ih =>
      obtain ⟨hI₁, hI₂, hm, hMm, hlm, hoscm, hbm_nn, ⟨Fm, hFm⟩⟩ := ih
      simp only [gs, bs, Function.iterate_succ_apply']
      obtain ⟨hm', hMm', hlm', hoscm'⟩ :=
        foldl_siteCondExp_props_of_mem hπ₁_bd hπ₁_ql L hL_mem hm hMm hlm hoscm
      obtain ⟨hbm'_nn, hFm', _⟩ :=
        foldl_dobrushinOscStep_lyapunov_props hπ₁_bd hc_lt hSupp hL_nodup hL_mem hbm_nn hFm
      exact ⟨(integral_foldl_siteCondExp_eq_of_mem hQ₁ L hL_mem hm hMm).trans hI₁,
        (integral_foldl_siteCondExp_eq_of_mem hQ₂' L hL_mem hm hMm).trans hI₂,
        hm', hMm', hlm', hoscm', hbm'_nn, hFm'⟩
  have hlyap : ∀ m : ℕ, Φ (bs (m + 1)) ≤ Φ (bs m) - α * Φin (bs m) := fun m ↦ by
    obtain ⟨_, _, _, _, _, _, hbm_nn, ⟨Fm, hFm⟩⟩ := hseq m
    have hmap : (L.map fun i ↦ bs m i * q ^ (d i)).sum = Φin (bs m) := by simp [L, Φin]
    obtain ⟨_, _, h⟩ :=
      foldl_dobrushinOscStep_lyapunov_props hπ₁_bd hc_lt hSupp hL_nodup hL_mem hbm_nn hFm
    have hstep : Φ (T_b (bs m)) ≤ Φ (bs m) - α * Φin (bs m) := by
      dsimp only [T_b, Φ, α, c', q]
      rw [← hmap]
      exact h
    rw [show bs (m + 1) = T_b (bs m) from Function.iterate_succ_apply' T_b m b₀]
    exact hstep
  have hΦ_le : ∀ m : ℕ, Φ (bs m) ≤ Φ b₀ := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have hdrop : 0 ≤ α * Φin (bs m) := mul_nonneg hα_pos.le (Finset.sum_nonneg fun j _ ↦
        mul_nonneg ((hseq m).2.2.2.2.2.2.1 j) (pow_nonneg hq_pos.le _))
      linarith [hlyap m]
  have hbound_eps : ∀ K_num : ℕ, 0 < K_num →
      |∫ ξ, g ξ ∂Q₁ - ∫ ξ, g ξ ∂Q₂| ≤
        2 * (Φ b₀ / (α * (K_num : ℝ)) + Φ b₀ * (q⁻¹) ^ (N + 1)) := by
    intro K_num hK_pos
    have hm_ex : ∃ m : ℕ, m < K_num ∧ Φin (bs m) ≤ Φ b₀ / (α * (K_num : ℝ)) := by
      have hsum_drop : α * ∑ m ∈ Finset.range K_num, Φin (bs m) ≤ Φ b₀ := by
        have h1 := Finset.sum_le_sum (s := Finset.range K_num) fun m _ ↦ show α * Φin (bs m) ≤
          Φ (bs m) - Φ (bs (m + 1)) by linarith [hlyap m]
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun m ↦ Φ (bs m)) K_num] at h1
        have hnnK : 0 ≤ Φ (bs K_num) := hΦ_nn _ (hseq K_num).2.2.2.2.2.2.1
        change α * ∑ m ∈ Finset.range K_num, Φin (bs m) ≤ Φ b₀ - Φ (bs K_num) at h1
        linarith
      by_contra hcon; push Not at hcon
      have hs := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hK_pos⟩
        fun m hm ↦ hcon m (Finset.mem_range.mp hm)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      have hK_real_pos : (0 : ℝ) < K_num := Nat.cast_pos.mpr hK_pos
      have hmul := mul_lt_mul_of_pos_left hs hα_pos
      have hcancel : α * ((K_num : ℝ) * (Φ b₀ / (α * (K_num : ℝ)))) = Φ b₀ := by
        field_simp [hα_pos.ne', hK_real_pos.ne']
      rw [hcancel] at hmul; linarith
    obtain ⟨m, _, hm_in⟩ := hm_ex
    obtain ⟨hI₁, hI₂, hm_m, hm_M, hm_loc, hm_osc, hbm_nn, ⟨Fm, hFm⟩⟩ := hseq m
    let F_all : Finset I := Fm ∪ W_N
    have htsum_b : ∑' j, bs m j = ∑ j ∈ F_all, bs m j :=
      tsum_eq_sum fun j hj ↦ hFm j fun h ↦ hj (Finset.mem_union_left W_N h)
    have hsplit : ∑ j ∈ F_all, bs m j = (∑ j ∈ W_N, bs m j) + ∑ j ∈ F_all \ W_N, bs m j :=
      (Finset.sum_sdiff Finset.subset_union_right).symm.trans (add_comm _ _)
    have h_in_le : ∑ j ∈ W_N, bs m j ≤ Φin (bs m) := Finset.sum_le_sum fun j _ ↦ by
      simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hq_gt_one.le) (hbm_nn j)
    have h_out_le : ∑ j ∈ F_all \ W_N, bs m j ≤ Φ (bs m) * (q⁻¹) ^ (N + 1) := by
      have hterm : ∀ j ∈ F_all \ W_N, bs m j ≤ (bs m j * q ^ (d j)) * (q⁻¹) ^ (N + 1) :=
        fun j hj ↦ by
          have hjW : j ∉ W_N := (Finset.mem_sdiff.mp hj).2
          have hdj : N + 1 ≤ d j := by
            by_contra hlt; push Not at hlt
            have hle := Nat.lt_succ_iff.mp hlt
            exact hjW (Finset.mem_filter.mpr ⟨hW j hle, hle⟩)
          have hinv_le : (1 : ℝ) ≤ q ^ (d j) * (q⁻¹) ^ (N + 1) := by
            rw [inv_pow, le_mul_inv_iff₀ (pow_pos hq_pos _), one_mul]
            exact pow_le_pow_right₀ hq_gt_one.le hdj
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left hinv_le (hbm_nn j)
      have hb_q_summ : Summable fun j ↦ bs m j * q ^ (d j) :=
        summable_of_ne_finset_zero (s := Fm) fun j hj ↦ by rw [hFm j hj, zero_mul]
      exact ((Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm).trans
        (mul_le_mul_of_nonneg_right (hb_q_summ.sum_le_tsum (F_all \ W_N) fun j _ ↦
          mul_nonneg (hbm_nn j) (pow_nonneg hq_pos.le _)) (by positivity))
    have htsum_bound : ∑' j, bs m j ≤ Φ b₀ / (α * (K_num : ℝ)) + Φ b₀ * (q⁻¹) ^ (N + 1) := by
      have h1 : Φ (bs m) * (q⁻¹) ^ (N + 1) ≤ Φ b₀ * (q⁻¹) ^ (N + 1) :=
        mul_le_mul_of_nonneg_right (hΦ_le m) (by positivity)
      rw [htsum_b, hsplit]; linarith
    have hosc_global : ∀ ξ : ∀ k, Ξ k,
        |gs m ξ - gs m η₀| ≤ Φ b₀ / (α * (K_num : ℝ)) + Φ b₀ * (q⁻¹) ^ (N + 1) := fun ξ ↦
      (abs_sub_le_tsum_of_isUniformlyLocal hm_loc (summable_of_ne_finset_zero (s := Fm) hFm)
        hbm_nn hm_osc ξ η₀).trans htsum_bound
    have hQ_diff : ∀ (Q : Measure (∀ k, Ξ k)) [IsProbabilityMeasure Q],
        |∫ ξ, gs m ξ ∂Q - gs m η₀| ≤ Φ b₀ / (α * (K_num : ℝ)) + Φ b₀ * (q⁻¹) ^ (N + 1) :=
      fun Q _ ↦ by
        rw [show ∫ ξ, gs m ξ ∂Q - gs m η₀ = ∫ ξ, (gs m ξ - gs m η₀) ∂Q by
          rw [integral_sub (integrable_of_abs_le_const Q hm_m hm_M) (integrable_const (gs m η₀)),
            integral_const]; simp]
        have hae : ∀ᵐ ξ ∂Q, ‖gs m ξ - gs m η₀‖ ≤
            Φ b₀ / (α * (K_num : ℝ)) + Φ b₀ * (q⁻¹) ^ (N + 1) :=
          Eventually.of_forall fun ξ ↦ by rw [Real.norm_eq_abs]; exact hosc_global ξ
        simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hae
    rw [← hI₁, ← hI₂]
    have htri := abs_sub_le (∫ ξ, gs m ξ ∂Q₁) (gs m η₀) (∫ ξ, gs m ξ ∂Q₂)
    rw [abs_sub_comm (gs m η₀)] at htri
    linarith [hQ_diff Q₁, hQ_diff Q₂]
  have ht' : Tendsto (fun K_num : ℕ ↦ Φ b₀ / (α * (K_num : ℝ))) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).congr fun K_num ↦ by rw [div_div]
  have htend_tail : Tendsto (fun K_num : ℕ ↦
      2 * (Φ b₀ / (α * (K_num : ℝ)) + Φ b₀ * (q⁻¹) ^ (N + 1))) atTop
      (𝓝 (2 * (0 + Φ b₀ * (q⁻¹) ^ (N + 1)))) :=
    (ht'.add tendsto_const_nhds).const_mul 2
  have htwo : |∫ ξ, g ξ ∂Q₁ - ∫ ξ, g ξ ∂Q₂| ≤ 2 * Φ b₀ * (q⁻¹) ^ (N + 1) := by
    simpa [mul_assoc] using ge_of_tendsto htend_tail
      (eventually_atTop.mpr ⟨1, fun k hk ↦ hbound_eps k hk⟩)
  have hpow_nn : 0 ≤ Φ b₀ * (q⁻¹) ^ (N + 1) := mul_nonneg (hΦ_nn b₀ hb₀_nonneg) (by positivity)
  rw [← hΦ₀]; linarith

/-- Local-observable corollary of `abs_integral_sub_integral_le_of_eq_siteKernel_on_finset`,
discharging `IsUniformlyLocal g` automatically from `Measurable[cylinderEvents (K : Set I)] g`. -/
theorem abs_integral_sub_integral_le_of_eq_siteKernel_on_finset_of_cylinderEvents
    {d : I → ℕ} {W : Finset I} {N : ℕ} (hW : ∀ j, d j ≤ N → j ∈ W)
    {π₁ π₂ : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    [∀ i, IsMarkovKernel (π₁ i)]
    {c : ℝ} (hc_nonneg : 0 ≤ c) (hc_lt : c < 1)
    (hπ₁_bd : ∀ i ∈ W, ∀ η ζ : ∀ k, Ξ k, (∀ k, k ≠ i → η k = ζ k) → π₁ i η = π₁ i ζ)
    (hπ₁_eq : ∀ i ∈ W, π₁ i = π₂ i)
    (hπ₁_ql : ∀ i ∈ W, ∀ ε > 0, ∃ U : Finset I,
      ∀ η ζ, (∀ k ∈ U, η k = ζ k) → probTvDist (π₁ i η) (π₁ i ζ) ≤ ε)
    (hSupp : ∀ i ∈ W, ∃ S_i : Finset I,
      (∀ j ∉ S_i, dobrushinEntry π₁ i j = 0) ∧
      (∀ j ∈ S_i, d j ≤ d i + 1) ∧
      ∑ j ∈ S_i, dobrushinEntry π₁ i j ≤ c)
    {Q₁ Q₂ : Measure (∀ k, Ξ k)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : ∀ i ∈ W, ∀ (f : (∀ k, Ξ k) → ℝ), Measurable f → (∃ M, ∀ ξ, |f ξ| ≤ M) →
      ∫ ξ, f ξ ∂Q₁ = ∫ ξ, siteCondExp π₁ i f ξ ∂Q₁)
    (hQ₂ : ∀ i ∈ W, ∀ (f : (∀ k, Ξ k) → ℝ), Measurable f → (∃ M, ∀ ξ, |f ξ| ≤ M) →
      ∫ ξ, f ξ ∂Q₂ = ∫ ξ, siteCondExp π₂ i f ξ ∂Q₂)
    (K : Finset I) {g : (∀ k, Ξ k) → ℝ} (hg_cyl : Measurable[cylinderEvents (K : Set I)] g)
    (hg_bdd : ∃ M, ∀ ξ, |g ξ| ≤ M)
    {b₀ : I → ℝ} (hb₀_nonneg : ∀ j, 0 ≤ b₀ j) (hb₀_supp : ∀ j ∉ K, b₀ j = 0)
    (hb₀ : ∀ j η ζ, (∀ k, k ≠ j → η k = ζ k) → |g η - g ζ| ≤ b₀ j) :
    let c' := max c (1 / 2)
    let q := (1 + c') / (2 * c')
    |∫ ξ, g ξ ∂Q₁ - ∫ ξ, g ξ ∂Q₂| ≤ 4 * (∑ i ∈ K, b₀ i * q ^ (d i)) * (q⁻¹) ^ (N + 1) :=
  abs_integral_sub_integral_le_of_eq_siteKernel_on_finset hW hc_nonneg hc_lt hπ₁_bd hπ₁_eq
    hπ₁_ql hSupp hQ₁ hQ₂ (hg_cyl.mono cylinderEvents_le_pi le_rfl) hg_bdd
    (isUniformlyLocal_of_cylinderEvents hg_cyl) K hb₀_nonneg hb₀_supp hb₀

end FiniteRangeDobrushinComparison

end ProbabilityTheory
