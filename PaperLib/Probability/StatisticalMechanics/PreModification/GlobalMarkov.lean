module

public import PaperLib.Probability.StatisticalMechanics.PreModification.Markov
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Kernel.Condexp

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.ProductMeasure

/-!
# Föllmer Strong Uniqueness and Global Cylinder Markov Property

Conditional-expectation kernel cylinder agreement over countable index sets and standard Borel
single-spin spaces, Föllmer's strong-uniqueness implies global cylinder Markov theorem for
hypergraph-local Markov specifications, Dobrushin-matrix transfer to boundary-conditioned
specifications `boundarySpecKernel`, and specialization to `preModKernel` under
`preModDobrushinBound < 1`.

## Main declarations

* `ProbabilityTheory.ae_ae_eqOn_condExpKernel_cylinderEvents`: for `T : Set V`,
  `condExpKernel μ (cylinderEvents T) ω` concentrates on configurations agreeing with `ω` on `T`
  for `μ`-a.e. `ω`.
* `ProbabilityTheory.isBoundaryOnlyVolKernel_of_map_domRestrict_eq`,
  `ProbabilityTheory.ae_isVolDLRCompatible_boundarySpecKernel_condExpKernel_map`,
  `ProbabilityTheory.isCylinderGlobalMarkov_of_strong_uniqueness`: Föllmer's
  boundary-conditioning argument showing strong uniqueness of `boundarySpecKernel γ Δ ω` implies
  `IsCylinderGlobalMarkov`.
* `ProbabilityTheory.inducedSiteKernel_boundarySpecKernel_apply`,
  `ProbabilityTheory.dobrushinEntry_inducedSiteKernel_boundarySpecKernel_le`,
  `ProbabilityTheory.satisfiesDobrushin_inducedSiteKernel_boundarySpecKernel`,
  `ProbabilityTheory.isTVQuasilocal_inducedSiteKernel_boundarySpecKernel`,
  `ProbabilityTheory.eq_of_isVolDLRCompatible_boundarySpecKernel_of_satisfiesDobrushin`,
  `ProbabilityTheory.isCylinderGlobalMarkov_of_satisfiesDobrushin`: Dobrushin and TV-quasilocality
  transfer to boundary-conditioned specifications.
* `ProbabilityTheory.preModKernel_map_spliceConfig_eq`,
  `eq_of_isVolDLRCompatible_boundarySpecKernel_preModKernel_of_preModDobrushinBound` (in
  `ProbabilityTheory`), and
  `isCylinderGlobalMarkov_of_isVolDLRCompatible_preModKernel_of_preModDobrushinBound` (in
  `ProbabilityTheory`):
  pre-modification strong uniqueness and global Markov under `preModDobrushinBound < 1`.

## References

* Dorota Kepa-Maksymowicz, Yuri Kozitsky, *Uniqueness of Markov random fields with higher-order
  dependencies*, arXiv:2304.11369 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MeasureTheory Hypergraph

namespace ProbabilityTheory

/-! ### Section 1: Cylinder agreement of conditional expectation kernels -/

section CondExpKernelCylinder

private lemma cylinderEvents_natGenerating_ae_eq {V S : Type*} [Countable V]
    [MeasurableSpace S] [StandardBorelSpace S] {μ : Measure (V → S)} [IsProbabilityMeasure μ]
    (T : Set V) {k : V} (hk : k ∈ T) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᵐ σ ∂(condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) T) ω),
      σ k ∈ MeasurableSpace.natGeneratingSequence S n ↔
        ω k ∈ MeasurableSpace.natGeneratingSequence S n := by
  let B := MeasurableSpace.natGeneratingSequence S n
  let E : Set (V → S) := {σ : V → S | σ k ∈ B}
  have hm : cylinderEvents (X := fun _ : V ↦ S) T ≤ MeasurableSpace.pi := cylinderEvents_le_pi
  have hE_cyl : MeasurableSet[cylinderEvents (X := fun _ : V ↦ S) T] E :=
    measurable_cylinderEvent_apply hk (MeasurableSpace.measurableSet_natGeneratingSequence n)
  have hE_pi : MeasurableSet E := hm E hE_cyl
  have hcond_self : μ⟦E | cylinderEvents (X := fun _ : V ↦ S) T⟧ =ᵐ[μ]
      E.indicator (1 : (V → S) → ℝ) :=
    EventuallyEq.of_eq <| condExp_of_stronglyMeasurable hm
      ((measurable_const (a := (1 : ℝ))).indicator hE_cyl).stronglyMeasurable
      ((integrable_const (1 : ℝ)).indicator hE_pi)
  have hker := (condExpKernel_ae_eq_condExp hm hE_pi).trans hcond_self
  filter_upwards [hker] with ω hω
  by_cases hmem : ω ∈ E
  · rw [indicator_of_mem hmem, Pi.one_apply, measureReal_def, ENNReal.toReal_eq_one_iff] at hω
    have hzero : condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) T) ω Eᶜ = 0 :=
      (prob_compl_eq_zero_iff hE_pi).mpr hω
    have hae : ∀ᵐ σ ∂(condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) T) ω), σ ∈ E :=
      ae_iff.mpr hzero
    filter_upwards [hae] with σ hσ
    exact iff_of_true hσ hmem
  · rw [indicator_of_notMem hmem, measureReal_def, ENNReal.toReal_eq_zero_iff] at hω
    have hzero : condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) T) ω E = 0 :=
      hω.resolve_right (measure_ne_top _ _)
    have hae : ∀ᵐ σ ∂(condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) T) ω), σ ∉ E := by
      rw [ae_iff]; simpa [not_not] using hzero
    filter_upwards [hae] with σ hσ
    exact iff_of_false hσ hmem

/-- For a countable index set `V`, a standard Borel single-spin space `S`, and any `T : Set V`,
`condExpKernel μ (cylinderEvents T) ω` concentrates on configurations agreeing with `ω` on `T` for
`μ`-a.e. `ω`. -/
theorem ae_ae_eqOn_condExpKernel_cylinderEvents {V S : Type*} [Countable V]
    [MeasurableSpace S] [StandardBorelSpace S] {μ : Measure (V → S)} [IsProbabilityMeasure μ]
    (T : Set V) :
    ∀ᵐ ω ∂μ, ∀ᵐ σ ∂(condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) T) ω),
      ∀ k ∈ T, σ k = ω k := by
  have hk_ae : ∀ k : ↥T, ∀ᵐ ω ∂μ,
      ∀ᵐ σ ∂(condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) T) ω), σ k.val = ω k.val := by
    intro k
    have hn_ae : ∀ n : ℕ, ∀ᵐ ω ∂μ,
        ∀ᵐ σ ∂(condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) T) ω),
          σ k.val ∈ MeasurableSpace.natGeneratingSequence S n ↔
            ω k.val ∈ MeasurableSpace.natGeneratingSequence S n :=
      fun n ↦ cylinderEvents_natGenerating_ae_eq T k.property n
    filter_upwards [ae_all_iff.mpr hn_ae] with ω hω
    filter_upwards [ae_all_iff.mpr hω] with σ hσ
    have : MeasurableSpace.SeparatesPoints S := inferInstance
    have hgen := MeasurableSpace.generateFrom_natGeneratingSequence S
    refine @MeasurableSpace.separating_of_generateFrom S
      (range (MeasurableSpace.natGeneratingSequence S))
      (by rwa [hgen]) (σ k.val) (ω k.val) ?_
    rintro _ ⟨n, rfl⟩
    exact hσ n
  filter_upwards [ae_all_iff.mpr hk_ae] with ω hω
  filter_upwards [ae_all_iff.mpr hω] with σ hσ k hk
  exact hσ ⟨k, hk⟩

end CondExpKernelCylinder

/-! ### Section 2: Föllmer's strong-uniqueness implies global cylinder Markov -/

section FollmerGlobalMarkov

private lemma vertexBoundary_subset_union_of_subset {V : Type*} (H : Hypergraph V)
    {Λ Δ : Set V} (hΛΔ : Λ ⊆ Δ) :
    H.vertexBoundary Λ ⊆ Δ ∪ H.vertexBoundary Δ := by
  intro y hy
  rw [H.mem_vertexBoundary_iff] at hy
  rcases hy with ⟨_, x, hxΛ, e, he, hxe, hye⟩
  by_cases hyΔ : y ∈ Δ
  · exact Or.inl hyΔ
  · exact Or.inr (H.mem_vertexBoundary_iff.mpr ⟨hyΔ, x, hΛΔ hxΛ, e, he, hxe, hye⟩)

private lemma measurable_domRestrict {V S : Type*} [MeasurableSpace S] (Δ : Set V) :
    Measurable (Δ.domRestrict : (V → S) → (↥Δ → S)) :=
  measurable_pi_iff.mpr fun d ↦ measurable_pi_apply d.val

private lemma spliceConfig_domRestrict_eq {V S : Type*} (Δ : Set V) (Λ : Finset ↥Δ)
    (τ σ : V → S) :
    spliceConfig Λ (Δ.domRestrict τ) (Δ.domRestrict σ) =
      Δ.domRestrict (spliceConfig (Λ.map ⟨Subtype.val, Subtype.val_injective⟩) τ σ) := by
  ext d
  dsimp only [Set.domRestrict_apply]
  by_cases hd : d ∈ Λ
  · have hd' : d.val ∈ Λ.map ⟨Subtype.val, Subtype.val_injective⟩ :=
      Finset.mem_map.mpr ⟨d, hd, rfl⟩
    rw [spliceConfig_of_mem hd, spliceConfig_of_mem hd']
    rfl
  · have hd' : d.val ∉ Λ.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro hmem
      obtain ⟨d', hd', heq⟩ := Finset.mem_map.mp hmem
      exact hd ((Subtype.ext heq) ▸ hd')
    rw [spliceConfig_of_notMem hd, spliceConfig_of_notMem hd']
    rfl

/-- Any Markov kernel family whose `Λ`-marginals depend only on `H.vertexBoundary Λ` and which
is invariant under `spliceConfig Λ` is boundary-only (`IsBoundaryOnlyVolKernel`). -/
theorem isBoundaryOnlyVolKernel_of_map_domRestrict_eq {V S : Type*} [MeasurableSpace S]
    {H : Hypergraph V} {γ : Finset V → Kernel (V → S) (V → S)}
    (hγ_bdry : ∀ (Λ : Finset V) (η ζ : V → S),
      (∀ k ∈ H.vertexBoundary (Λ : Set V), η k = ζ k) →
        (γ Λ η).map (Λ : Set V).domRestrict = (γ Λ ζ).map (Λ : Set V).domRestrict)
    (hγ_splice : ∀ (Λ : Finset V) (η : V → S),
      (γ Λ η).map (fun σ ↦ spliceConfig Λ σ η) = γ Λ η) :
    IsBoundaryOnlyVolKernel γ := by
  rw [isBoundaryOnlyVolKernel_iff]
  intro Λ η ζ heq
  have hbdry : (γ Λ η).map (Λ : Set V).domRestrict = (γ Λ ζ).map (Λ : Set V).domRestrict :=
    hγ_bdry Λ η ζ fun k hk ↦ heq k (H.vertexBoundary_subset_compl _ hk)
  let Φη : (↥(Λ : Set V) → S) → (V → S) := fun ξ ↦ patchFinset Λ (fun k ↦ ξ ⟨k.val, k.property⟩) η
  let Φζ : (↥(Λ : Set V) → S) → (V → S) := fun ξ ↦ patchFinset Λ (fun k ↦ ξ ⟨k.val, k.property⟩) ζ
  have hΦeq : Φη = Φζ := funext fun ξ ↦ by
    ext k
    by_cases hk : k ∈ Λ
    · simp [Φη, Φζ, hk]
    · simp [Φη, Φζ, hk, heq k hk]
  have hΦη_m : Measurable Φη :=
    (measurable_patchFinset_left Λ η).comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k)
  have hcompη : (fun σ ↦ spliceConfig Λ σ η) = Φη ∘ (Λ : Set V).domRestrict :=
    funext fun σ ↦ by simp [Φη, patchFinset_eq_spliceConfig]
  have hcompζ : (fun σ ↦ spliceConfig Λ σ ζ) = Φζ ∘ (Λ : Set V).domRestrict :=
    funext fun σ ↦ by simp [Φζ, patchFinset_eq_spliceConfig]
  rw [← hγ_splice Λ η, ← hγ_splice Λ ζ, hcompη, hcompζ,
    ← Measure.map_map hΦη_m (measurable_domRestrict (Λ : Set V)), hbdry, ← hΦeq,
    Measure.map_map hΦη_m (measurable_domRestrict (Λ : Set V))]

private lemma boundarySpecKernel_map_domRestrict_eq_of_eqOn_vertexBoundary
    {V S : Type*} [MeasurableSpace S] {H : Hypergraph V}
    {γ : Finset V → Kernel (V → S) (V → S)}
    (hγ_bdry : ∀ (Λ : Finset V) (η ζ : V → S),
      (∀ k ∈ H.vertexBoundary (Λ : Set V), η k = ζ k) →
        (γ Λ η).map (Λ : Set V).domRestrict = (γ Λ ζ).map (Λ : Set V).domRestrict)
    (hγ_splice : ∀ (Λ : Finset V) (η : V → S),
      (γ Λ η).map (fun σ ↦ spliceConfig Λ σ η) = γ Λ η)
    {Δ : Set V} {ω σ : V → S} (heq : ∀ k ∈ H.vertexBoundary Δ, σ k = ω k)
    (Λ : Finset ↥Δ) :
    (γ (Λ.map ⟨Subtype.val, Subtype.val_injective⟩)
        (spliceSet Δ (Δ.domRestrict σ) ω)).map Δ.domRestrict =
      (γ (Λ.map ⟨Subtype.val, Subtype.val_injective⟩) σ).map Δ.domRestrict := by
  let Λ' : Finset V := Λ.map ⟨Subtype.val, Subtype.val_injective⟩
  let η : V → S := spliceSet Δ (Δ.domRestrict σ) ω
  have hΛ'Δ : (Λ' : Set V) ⊆ Δ := by
    intro v hv
    obtain ⟨d, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
    exact d.property
  have hbdry_eq : ∀ k ∈ H.vertexBoundary (Λ' : Set V), η k = σ k := by
    intro k hk
    rcases vertexBoundary_subset_union_of_subset H hΛ'Δ hk with hkΔ | hkB
    · simp [η, spliceSet_of_mem _ _ hkΔ]
    · by_cases hkΔ : k ∈ Δ
      · simp [η, spliceSet_of_mem _ _ hkΔ]
      · simp [η, spliceSet_of_notMem _ _ hkΔ, heq k hkB]
  have hmarg : (γ Λ' η).map (Λ' : Set V).domRestrict =
      (γ Λ' σ).map (Λ' : Set V).domRestrict := hγ_bdry Λ' η σ hbdry_eq
  let Ψ : (↥(Λ' : Set V) → S) → (↥Δ → S) := fun ξ d ↦
    @dite S (d.val ∈ Λ') (Classical.propDecidable _)
      (fun hd ↦ ξ ⟨d.val, Finset.mem_coe.mpr hd⟩) (fun _ ↦ σ d.val)
  have hΨ_m : Measurable Ψ := by
    rw [measurable_pi_iff]; intro d
    by_cases hd : d.val ∈ Λ'
    · simp_rw [Ψ, dite_eq_left hd]; exact measurable_pi_apply _
    · simp_rw [Ψ, dite_eq_right hd]; exact measurable_const
  have hcompη : Δ.domRestrict ∘ (fun τ ↦ spliceConfig Λ' τ η) =
      Ψ ∘ (Λ' : Set V).domRestrict := funext fun τ ↦ by
    ext d; dsimp only [Function.comp_apply, Set.domRestrict_apply, Ψ]
    by_cases hd : d.val ∈ Λ'
    · rw [dite_eq_left hd, spliceConfig_of_mem hd]
    · rw [dite_eq_right hd, spliceConfig_of_notMem hd]; simp [η]
  have hcompσ : Δ.domRestrict ∘ (fun τ ↦ spliceConfig Λ' τ σ) =
      Ψ ∘ (Λ' : Set V).domRestrict := funext fun τ ↦ by
    ext d; dsimp only [Function.comp_apply, Set.domRestrict_apply, Ψ]
    by_cases hd : d.val ∈ Λ'
    · rw [dite_eq_left hd, spliceConfig_of_mem hd]
    · rw [dite_eq_right hd, spliceConfig_of_notMem hd]
  calc (γ Λ' η).map Δ.domRestrict
      = ((γ Λ' η).map (fun τ ↦ spliceConfig Λ' τ η)).map Δ.domRestrict := by
          rw [hγ_splice Λ' η]
    _ = (γ Λ' η).map (Δ.domRestrict ∘ fun τ ↦ spliceConfig Λ' τ η) :=
          Measure.map_map (measurable_domRestrict Δ)
            ((measurable_uncurry_spliceConfig Λ').comp (measurable_id.prodMk measurable_const))
    _ = ((γ Λ' η).map (Λ' : Set V).domRestrict).map Ψ := by
          rw [hcompη, ← Measure.map_map hΨ_m (measurable_domRestrict (Λ' : Set V))]
    _ = ((γ Λ' σ).map (Λ' : Set V).domRestrict).map Ψ := by rw [hmarg]
    _ = (γ Λ' σ).map (Δ.domRestrict ∘ fun τ ↦ spliceConfig Λ' τ σ) := by
          rw [Measure.map_map hΨ_m (measurable_domRestrict (Λ' : Set V)), ← hcompσ]
    _ = ((γ Λ' σ).map (fun τ ↦ spliceConfig Λ' τ σ)).map Δ.domRestrict :=
          (Measure.map_map (measurable_domRestrict Δ)
            ((measurable_uncurry_spliceConfig Λ').comp
              (measurable_id.prodMk measurable_const))).symm
    _ = (γ Λ' σ).map Δ.domRestrict := by rw [hγ_splice Λ' σ]

private def natGenCyl {V S : Type*} [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    (Δ : Set V) (F : Finset (↥Δ × ℕ)) : Set (↥Δ → S) :=
  ⋂ p ∈ F, {σ : ↥Δ → S | σ p.1 ∈ MeasurableSpace.natGeneratingSequence S p.2}

private lemma isPiSystem_natGenCyl {V S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (Δ : Set V) :
    IsPiSystem (Set.range (natGenCyl (S := S) Δ)) := by
  classical
  rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩ _
  refine ⟨F₁ ∪ F₂, ?_⟩
  ext σ; simp [natGenCyl, or_imp, forall_and]

private lemma measurableSet_natGenCyl {V S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (Δ : Set V) (F : Finset (↥Δ × ℕ)) :
    MeasurableSet (natGenCyl (S := S) Δ F) :=
  MeasurableSet.biInter F.countable_toSet fun p _ ↦
    (measurable_pi_apply p.1) (MeasurableSpace.measurableSet_natGeneratingSequence p.2)

private lemma pi_eq_generateFrom_natGenCyl {V S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (Δ : Set V) :
    (MeasurableSpace.pi : MeasurableSpace (↥Δ → S)) =
      MeasurableSpace.generateFrom (Set.range (natGenCyl (S := S) Δ)) := by
  refine le_antisymm (iSup_le fun i ↦ ?_)
    (MeasurableSpace.generateFrom_le ?_)
  · have hgen := MeasurableSpace.generateFrom_natGeneratingSequence S
    conv_lhs => rw [← hgen, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨{(i, n)}, ?_⟩
    ext σ; simp [natGenCyl]
  · rintro _ ⟨F, rfl⟩
    exact measurableSet_natGenCyl Δ F

private noncomputable def spliceVolKernel {I : Type*} {Ξ : I → Type*}
    [∀ k, MeasurableSpace (Ξ k)] (γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k))
    (Γ : Finset I) [IsMarkovKernel (γ Γ)] : Kernel (∀ k, Ξ k) (∀ k, Ξ k) where
  toFun ξ := (γ Γ ξ).map (fun ξ' ↦ spliceConfig Γ ξ' ξ)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    have hpre : ∀ ξ, (γ Γ ξ).map (fun ξ' ↦ spliceConfig Γ ξ' ξ) A =
        γ Γ ξ (Prod.mk ξ ⁻¹' {p : (∀ k, Ξ k) × (∀ k, Ξ k) | spliceConfig Γ p.2 p.1 ∈ A}) :=
      fun ξ ↦ by
        have hm : Measurable (fun ξ' ↦ spliceConfig Γ ξ' ξ) :=
          (measurable_uncurry_spliceConfig Γ).comp (measurable_id.prodMk measurable_const)
        rw [Measure.map_apply hm hA]; rfl
    simp_rw [hpre]
    exact Kernel.measurable_kernel_prodMk_left
      (hA.preimage ((measurable_uncurry_spliceConfig Γ).comp measurable_swap))

private instance instIsMarkovKernelSpliceVolKernel {I : Type*} {Ξ : I → Type*}
    [∀ k, MeasurableSpace (Ξ k)] (γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k))
    (Γ : Finset I) [IsMarkovKernel (γ Γ)] : IsMarkovKernel (spliceVolKernel γ Γ) :=
  ⟨fun _ ↦ (Measure.isProbabilityMeasure_map_iff
    ((measurable_uncurry_spliceConfig Γ).comp
      (measurable_id.prodMk measurable_const)).aemeasurable).mpr inferInstance⟩

private lemma integral_bind_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] {K : Kernel α β} [IsSFiniteKernel K]
    {g : β → ℝ} (hg : Integrable g (K ∘ₘ μ)) :
    ∫ y, g y ∂(K ∘ₘ μ) = ∫ x, (∫ y, g y ∂(K x)) ∂μ := by
  have h1 : AEStronglyMeasurable g ((μ ⊗ₘ K).map Prod.snd) := by
    change AEStronglyMeasurable g (μ ⊗ₘ K).snd
    rw [Measure.snd_compProd]; exact hg.aestronglyMeasurable
  rw [← Measure.snd_compProd, Measure.snd,
    integral_map measurable_snd.aemeasurable h1,
    Measure.integral_compProd
      ((Measure.integrable_compProd_snd_iff hg.aestronglyMeasurable).mpr hg)]

private lemma isVolDLRCompatible_of_natGenCyl_eq {V S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] {Δ : Set V}
    {γ : Finset ↥Δ → Kernel (↥Δ → S) (↥Δ → S)} [∀ Λ, IsMarkovKernel (γ Λ)]
    {ν : Measure (↥Δ → S)} [IsProbabilityMeasure ν]
    (hrect : ∀ (Λ : Finset ↥Δ) (F : Finset (↥Δ × ℕ)),
      ν.real (natGenCyl (S := S) Δ F) =
        ∫ σΔ, (γ Λ σΔ).real {τΔ | spliceConfig Λ τΔ σΔ ∈ natGenCyl (S := S) Δ F} ∂ν) :
    IsVolDLRCompatible γ ν := by
  rw [isVolDLRCompatible_iff]
  intro Λ g hg ⟨M, hM⟩
  let K := spliceVolKernel γ Λ
  have hK_prob : IsProbabilityMeasure (K ∘ₘ ν) := inferInstance
  have hmeas_eq : ν = K ∘ₘ ν := by
    refine ext_of_generate_finite (Set.range (natGenCyl (S := S) Δ))
      (pi_eq_generateFrom_natGenCyl Δ) (isPiSystem_natGenCyl Δ) ?_
      (by simp only [measure_univ])
    rintro E ⟨F, rfl⟩
    have hE : MeasurableSet (natGenCyl (S := S) Δ F) := measurableSet_natGenCyl Δ F
    have h_ind_int : Integrable ((natGenCyl (S := S) Δ F).indicator (1 : (↥Δ → S) → ℝ))
        (K ∘ₘ ν) :=
      Integrable.of_bound (measurable_const.indicator hE).aestronglyMeasurable 1
        (Eventually.of_forall fun σ ↦ by
          by_cases hσ : σ ∈ natGenCyl (S := S) Δ F <;> simp [hσ])
    have hbind : (K ∘ₘ ν).real (natGenCyl (S := S) Δ F) =
        ∫ σΔ, (γ Λ σΔ).real {τΔ | spliceConfig Λ τΔ σΔ ∈ natGenCyl (S := S) Δ F} ∂ν := by
      rw [← integral_indicator_one hE, integral_bind_kernel h_ind_int]
      refine integral_congr_ae (Eventually.of_forall fun σΔ ↦ ?_)
      dsimp only
      rw [integral_indicator_one hE, measureReal_def, measureReal_def]
      dsimp only [K, spliceVolKernel]
      have hm : Measurable (fun τΔ ↦ spliceConfig Λ τΔ σΔ) :=
        (measurable_uncurry_spliceConfig Λ).comp (measurable_id.prodMk measurable_const)
      rw [Kernel.coe_mk, Measure.map_apply hm hE]
      rfl
    rw [← measureReal_eq_measureReal_iff, hrect Λ F, hbind]
  have hg_int : Integrable g (K ∘ₘ ν) :=
    Integrable.of_bound hg.aestronglyMeasurable M
      (Eventually.of_forall fun σ ↦ by simpa [Real.norm_eq_abs] using hM σ)
  calc ∫ σΔ, g σΔ ∂ν
      = ∫ σΔ, g σΔ ∂(K ∘ₘ ν) := by nth_rw 1 [hmeas_eq]
    _ = ∫ σΔ, (∫ τΔ, g τΔ ∂(K σΔ)) ∂ν := integral_bind_kernel hg_int
    _ = ∫ σΔ, (∫ τΔ, g (spliceConfig Λ τΔ σΔ) ∂(γ Λ σΔ)) ∂ν := by
          refine integral_congr_ae (Eventually.of_forall fun σΔ ↦ ?_)
          exact integral_map
            ((measurable_uncurry_spliceConfig Λ).comp
              (measurable_id.prodMk measurable_const)).aemeasurable hg.aestronglyMeasurable

/-- Föllmer's boundary-conditioning invariance step: for any vertex subset `T : Set V` satisfying
`H.vertexBoundary Δ ⊆ T ⊆ Δᶜ`, the restricted conditional expectation measure
`(condExpKernel μ (cylinderEvents T) ω).map Δ.domRestrict` is `IsVolDLRCompatible` with
`boundarySpecKernel γ Δ ω` for `μ`-a.e. `ω`. -/
theorem ae_isVolDLRCompatible_boundarySpecKernel_condExpKernel_map
    {V S : Type*} [Countable V] [MeasurableSpace S] [StandardBorelSpace S]
    {H : Hypergraph V} {γ : Finset V → Kernel (V → S) (V → S)}
    [∀ Λ, IsMarkovKernel (γ Λ)]
    (hγ_bdry : ∀ (Λ : Finset V) (η ζ : V → S),
      (∀ k ∈ H.vertexBoundary (Λ : Set V), η k = ζ k) →
        (γ Λ η).map (Λ : Set V).domRestrict = (γ Λ ζ).map (Λ : Set V).domRestrict)
    (hγ_splice : ∀ (Λ : Finset V) (η : V → S),
      (γ Λ η).map (fun σ ↦ spliceConfig Λ σ η) = γ Λ η)
    {μ : Measure (V → S)} [IsProbabilityMeasure μ] (hμ : IsVolDLRCompatible γ μ)
    (Δ T : Set V) (hT_bdry : H.vertexBoundary Δ ⊆ T) (hT_ext : T ⊆ Δᶜ) :
    ∀ᵐ ω ∂μ, IsVolDLRCompatible (boundarySpecKernel γ Δ ω)
      ((condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) T) ω).map Δ.domRestrict) := by
  have hm_pi : cylinderEvents (X := fun _ : V ↦ S) T ≤ MeasurableSpace.pi := cylinderEvents_le_pi
  have hm_ext : cylinderEvents (X := fun _ : V ↦ S) T ≤
      cylinderEvents (X := fun _ : V ↦ S) Δᶜ := cylinderEvents_mono hT_ext
  have hae_bdry : ∀ᵐ ω ∂μ,
      ∀ᵐ σ ∂(condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) T) ω),
        ∀ k ∈ H.vertexBoundary Δ, σ k = ω k := by
    filter_upwards [ae_ae_eqOn_condExpKernel_cylinderEvents (μ := μ) T] with ω hω
    filter_upwards [hω] with σ hσ k hk
    exact hσ k (hT_bdry hk)
  have h_fixed : ∀ (Λ : Finset ↥Δ) (F : Finset (↥Δ × ℕ)),
      ∀ᵐ ω ∂μ,
        ((condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) T) ω).map Δ.domRestrict).real
            (natGenCyl (S := S) Δ F) =
          ∫ σΔ, ((boundarySpecKernel γ Δ ω Λ σΔ).real
            {τΔ | spliceConfig Λ τΔ σΔ ∈ natGenCyl (S := S) Δ F})
            ∂((condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) T) ω).map Δ.domRestrict) := by
    intro Λ F
    let Λ' : Finset V := Λ.map ⟨Subtype.val, Subtype.val_injective⟩
    let E : Set (↥Δ → S) := natGenCyl (S := S) Δ F
    have hE_m : MeasurableSet E := measurableSet_natGenCyl Δ F
    let E' : Set (V → S) := Δ.domRestrict ⁻¹' E
    have hE'_m : MeasurableSet E' := hE_m.preimage (measurable_domRestrict Δ)
    let S_spl : Set ((V → S) × (V → S)) := {p | spliceConfig Λ' p.2 p.1 ∈ E'}
    have hS_spl_m : MeasurableSet S_spl :=
      hE'_m.preimage ((measurable_uncurry_spliceConfig Λ').comp measurable_swap)
    let hDLR : (V → S) → ℝ := fun σ ↦ (γ Λ' σ).real (Prod.mk σ ⁻¹' S_spl)
    have hhDLR_m : Measurable hDLR :=
      ENNReal.measurable_toReal.comp (Kernel.measurable_kernel_prodMk_left hS_spl_m)
    have hhDLR_bdd : ∀ σ, |hDLR σ| ≤ 1 := fun σ ↦ by
      dsimp only [hDLR]
      rw [abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq
        (by rw [measureReal_def, measure_univ, ENNReal.toReal_one])
    have hE'_ind_int : Integrable (E'.indicator (1 : (V → S) → ℝ)) μ :=
      Integrable.of_bound (measurable_const.indicator hE'_m).aestronglyMeasurable 1
        (Eventually.of_forall fun σ ↦ by by_cases hσ : σ ∈ E' <;> simp [hσ])
    have hhDLR_int : Integrable hDLR μ :=
      Integrable.of_bound hhDLR_m.aestronglyMeasurable 1 (Eventually.of_forall hhDLR_bdd)
    have h_ce_eq :
        μ[E'.indicator (1 : (V → S) → ℝ) | cylinderEvents (X := fun _ : V ↦ S) T] =ᵐ[μ]
          μ[hDLR | cylinderEvents (X := fun _ : V ↦ S) T] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hm_pi hhDLR_int
        (g := μ[E'.indicator (1 : (V → S) → ℝ) | cylinderEvents (X := fun _ : V ↦ S) T])
        (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun B hB _ ↦ ?_)
        stronglyMeasurable_condExp.aestronglyMeasurable
      rw [setIntegral_condExp hm_pi hE'_ind_int hB]
      have hB_ext : MeasurableSet[cylinderEvents (X := fun _ : V ↦ S) Δᶜ] B := hm_ext B hB
      have hB_pi : MeasurableSet B := hm_pi B hB
      let φ : (V → S) → ℝ := (B ∩ E').indicator 1
      have hφ_m : Measurable φ := measurable_const.indicator (hB_pi.inter hE'_m)
      have hdlr := (isVolDLRCompatible_iff.mp hμ) Λ' φ hφ_m
        ⟨1, fun σ ↦ by by_cases hσ : σ ∈ B ∩ E' <;> simp [φ, hσ]⟩
      have hlhs : ∫ σ, φ σ ∂μ = ∫ σ in B, E'.indicator (1 : (V → S) → ℝ) σ ∂μ := by
        rw [show φ = B.indicator (E'.indicator 1) from funext fun σ ↦ by
          by_cases h1 : σ ∈ B <;> by_cases h2 : σ ∈ E' <;> simp [φ, h1, h2],
          integral_indicator hB_pi]
      have hrhs : ∫ σ, (∫ τ, φ (spliceConfig Λ' τ σ) ∂(γ Λ' σ)) ∂μ = ∫ σ in B, hDLR σ ∂μ := by
        rw [← integral_indicator hB_pi]
        refine integral_congr_ae (Eventually.of_forall fun σ ↦ ?_)
        have hΛ'Δ : (Λ' : Set V) ⊆ Δ := fun v hv ↦ by
          obtain ⟨d, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv); exact d.property
        have hBeq : ∀ τ : V → S,
            B.indicator (1 : (V → S) → ℝ) (spliceConfig Λ' τ σ) = B.indicator 1 σ := fun τ ↦ by
          have hcm : MeasurableSet[MeasurableSpace.comap
              (fun (ξ : V → S) (k : ↥(Δᶜ)) ↦ ξ k.val) inferInstance] B :=
            cylinderEvents_eq_comap_restrict (Ξ := fun _ : V ↦ S) Δᶜ ▸ hB_ext
          obtain ⟨B₀, _, rfl⟩ := hcm
          have hr : (fun k : ↥(Δᶜ) ↦ spliceConfig Λ' τ σ k.val) = fun k : ↥(Δᶜ) ↦ σ k.val :=
            funext fun k ↦ spliceConfig_of_notMem (fun hk ↦ k.property (hΛ'Δ hk))
          exact indicator_const_eq_indicator_const (by simp [mem_preimage, hr])
        have hinner : (fun τ ↦ φ (spliceConfig Λ' τ σ)) =
            fun τ ↦ B.indicator (1 : (V → S) → ℝ) σ *
              E'.indicator 1 (spliceConfig Λ' τ σ) := funext fun τ ↦ by
          have hsp : φ (spliceConfig Λ' τ σ) =
              B.indicator (1 : (V → S) → ℝ) (spliceConfig Λ' τ σ) *
                E'.indicator 1 (spliceConfig Λ' τ σ) := by
            by_cases h1 : spliceConfig Λ' τ σ ∈ B <;> by_cases h2 : spliceConfig Λ' τ σ ∈ E' <;>
              simp [φ, h1, h2]
          rw [hsp, hBeq τ]
        dsimp only
        rw [hinner, integral_const_mul]
        have hpre : (fun τ ↦ E'.indicator (1 : (V → S) → ℝ) (spliceConfig Λ' τ σ)) =
            (Prod.mk σ ⁻¹' S_spl).indicator 1 := by
          ext τ
          by_cases hτ : spliceConfig Λ' τ σ ∈ E' <;> simp [S_spl, hτ]
        rw [hpre, integral_indicator_one (measurable_prodMk_left hS_spl_m)]
        by_cases hσB : σ ∈ B <;> simp [hDLR, hσB]
      linarith
    have hce_lhs := condExp_ae_eq_integral_condExpKernel hm_pi hE'_ind_int
    have hce_rhs := condExp_ae_eq_integral_condExpKernel hm_pi hhDLR_int
    filter_upwards [hae_bdry, hce_lhs, hce_rhs, h_ce_eq] with ω hω_bdry hω_l hω_r hω_eq
    have h_l_val :
        ((condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) T) ω).map Δ.domRestrict).real E =
          ∫ σ, E'.indicator (1 : (V → S) → ℝ) σ
            ∂(condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) T) ω) := by
      rw [integral_indicator_one hE'_m, measureReal_def, measureReal_def,
        Measure.map_apply (measurable_domRestrict Δ) hE_m]
    have h_r_val :
        ∫ σΔ, ((boundarySpecKernel γ Δ ω Λ σΔ).real
            {τΔ | spliceConfig Λ τΔ σΔ ∈ E})
            ∂((condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) T) ω).map Δ.domRestrict) =
          ∫ σ, hDLR σ ∂(condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) T) ω) := by
      have hm_bdry_fn : Measurable fun σΔ : ↥Δ → S ↦
          (boundarySpecKernel γ Δ ω Λ σΔ).real {τΔ | spliceConfig Λ τΔ σΔ ∈ E} := by
        have hS_Δ : MeasurableSet {p : (↥Δ → S) × (↥Δ → S) | spliceConfig Λ p.2 p.1 ∈ E} :=
          hE_m.preimage ((measurable_uncurry_spliceConfig Λ).comp measurable_swap)
        exact ENNReal.measurable_toReal.comp (Kernel.measurable_kernel_prodMk_left hS_Δ)
      rw [integral_map (measurable_domRestrict Δ).aemeasurable hm_bdry_fn.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hω_bdry] with σ hσ_bdry
      rw [boundarySpecKernel_apply,
        boundarySpecKernel_map_domRestrict_eq_of_eqOn_vertexBoundary hγ_bdry hγ_splice hσ_bdry Λ]
      dsimp only [hDLR]
      let S_loc : Set (↥Δ → S) := {τΔ | spliceConfig Λ τΔ (Δ.domRestrict σ) ∈ E}
      have hS_loc : MeasurableSet S_loc :=
        hE_m.preimage ((measurable_uncurry_spliceConfig Λ).comp
          (measurable_id.prodMk measurable_const))
      change ((Measure.map Δ.domRestrict ((γ Λ') σ)) S_loc).toReal = hDLR σ
      dsimp only [hDLR]
      rw [measureReal_def, Measure.map_apply (measurable_domRestrict Δ) hS_loc]
      congr 2; ext τ
      simp only [mem_preimage, S_loc, mem_ofPred_eq, spliceConfig_domRestrict_eq Δ Λ τ σ,
        S_spl, E', Λ']
    rw [h_l_val, h_r_val, ← hω_l, ← hω_r, hω_eq]
  have : Countable (Finset ↥Δ) := inferInstance
  have : Countable (Finset (↥Δ × ℕ)) := inferInstance
  filter_upwards [ae_all_iff.mpr fun Λ ↦ ae_all_iff.mpr (h_fixed Λ)] with ω hω
  have : IsProbabilityMeasure
      ((condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) T) ω).map Δ.domRestrict) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_domRestrict Δ).aemeasurable).mpr inferInstance
  exact isVolDLRCompatible_of_natGenCyl_eq hω

/-- **Föllmer's strong-uniqueness implies global Markov theorem**: for a countable site set `V`,
standard Borel single-spin space `S`, and hypergraph-local Markov specification `γ`, if every
boundary-conditioned specification `boundarySpecKernel γ Δ ω` admits at most one DLR-compatible
probability measure on `↥Δ → S`, then every `γ`-DLR-compatible probability measure `μ` satisfies
`IsCylinderGlobalMarkov H μ`. -/
theorem isCylinderGlobalMarkov_of_strong_uniqueness {V S : Type*} [Countable V]
    [MeasurableSpace S] [StandardBorelSpace S] {H : Hypergraph V}
    {γ : Finset V → Kernel (V → S) (V → S)} [∀ Λ, IsMarkovKernel (γ Λ)]
    (hγ_bdry : ∀ (Λ : Finset V) (η ζ : V → S),
      (∀ k ∈ H.vertexBoundary (Λ : Set V), η k = ζ k) →
        (γ Λ η).map (Λ : Set V).domRestrict = (γ Λ ζ).map (Λ : Set V).domRestrict)
    (hγ_splice : ∀ (Λ : Finset V) (η : V → S),
      (γ Λ η).map (fun σ ↦ spliceConfig Λ σ η) = γ Λ η)
    (huniq : ∀ (Δ : Set V) (ω : V → S) (ν₁ ν₂ : Measure (↥Δ → S)),
      IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
        IsVolDLRCompatible (boundarySpecKernel γ Δ ω) ν₁ →
        IsVolDLRCompatible (boundarySpecKernel γ Δ ω) ν₂ → ν₁ = ν₂)
    {μ : Measure (V → S)} [IsProbabilityMeasure μ] (hμ : IsVolDLRCompatible γ μ) :
    IsCylinderGlobalMarkov H μ := by
  intro Δ A hA
  have hm_ext_pi : cylinderEvents (X := fun _ : V ↦ S) Δᶜ ≤ MeasurableSpace.pi :=
    cylinderEvents_le_pi
  have hm_bdry_pi : cylinderEvents (X := fun _ : V ↦ S) (H.vertexBoundary Δ) ≤
      MeasurableSpace.pi := cylinderEvents_le_pi
  have hdlr_ext := ae_isVolDLRCompatible_boundarySpecKernel_condExpKernel_map
    hγ_bdry hγ_splice hμ Δ Δᶜ (H.vertexBoundary_subset_compl Δ) subset_rfl
  have hdlr_bdry := ae_isVolDLRCompatible_boundarySpecKernel_condExpKernel_map
    hγ_bdry hγ_splice hμ Δ (H.vertexBoundary Δ) subset_rfl (H.vertexBoundary_subset_compl Δ)
  have hA_comap : MeasurableSet[MeasurableSpace.comap
      (fun (ξ : V → S) (d : Δ) ↦ ξ d.val) inferInstance] A :=
    cylinderEvents_eq_comap_restrict (Ξ := fun _ : V ↦ S) Δ ▸ hA
  obtain ⟨B, hB_m, hAB⟩ := hA_comap
  have hA_eq : A = Δ.domRestrict ⁻¹' B := hAB.symm
  have hA_pi : MeasurableSet A := cylinderEvents_le_pi A hA
  have hf_int : Integrable (A.indicator (1 : (V → S) → ℝ)) μ :=
    Integrable.of_bound (measurable_const.indicator hA_pi).aestronglyMeasurable 1
      (Eventually.of_forall fun σ ↦ by by_cases hσ : σ ∈ A <;> simp [hσ])
  have hce_ext := condExp_ae_eq_integral_condExpKernel hm_ext_pi hf_int
  have hce_bdry := condExp_ae_eq_integral_condExpKernel hm_bdry_pi hf_int
  filter_upwards [hdlr_ext, hdlr_bdry, hce_ext, hce_bdry] with ω hω_ext hω_bdry hω_l hω_r
  have hprob_ext : IsProbabilityMeasure
      ((condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) Δᶜ) ω).map Δ.domRestrict) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_domRestrict Δ).aemeasurable).mpr inferInstance
  have hprob_bdry : IsProbabilityMeasure
      ((condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) (H.vertexBoundary Δ)) ω).map
        Δ.domRestrict) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_domRestrict Δ).aemeasurable).mpr inferInstance
  have hν_eq :
      (condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) Δᶜ) ω).map Δ.domRestrict =
        (condExpKernel μ (cylinderEvents (X := fun _ : V ↦ S) (H.vertexBoundary Δ)) ω).map
          Δ.domRestrict :=
    huniq Δ ω _ _ hprob_ext hprob_bdry hω_ext hω_bdry
  rw [hω_l, hω_r, integral_indicator_one hA_pi, integral_indicator_one hA_pi, hA_eq,
    measureReal_def, measureReal_def,
    ← Measure.map_apply (measurable_domRestrict Δ) hB_m,
    ← Measure.map_apply (measurable_domRestrict Δ) hB_m, hν_eq]

end FollmerGlobalMarkov

/-! ### Section 3: Boundary-conditioned Dobrushin and quasilocality transfer -/

section BoundarySpecDobrushin

/-- Single-site marginal identity for boundary-conditioned specifications:
`inducedSiteKernel (boundarySpecKernel γ Δ ω) x σΔ = inducedSiteKernel γ x.1 (spliceSet Δ σΔ ω)`. -/
theorem inducedSiteKernel_boundarySpecKernel_apply {V S : Type*} [MeasurableSpace S]
    (γ : Finset V → Kernel (V → S) (V → S)) (Δ : Set V) (ω : V → S) (x : ↥Δ)
    (σΔ : ↥Δ → S) :
    inducedSiteKernel (boundarySpecKernel γ Δ ω) x σΔ =
      inducedSiteKernel γ x.val (spliceSet Δ σΔ ω) := by
  rw [inducedSiteKernel_apply, inducedSiteKernel_apply, boundarySpecKernel_apply,
    Finset.map_singleton, Function.Embedding.coeFn_mk,
    Measure.map_map (measurable_pi_apply x) (measurable_domRestrict Δ)]
  rfl

/-- Dobrushin-entry dominance for boundary-conditioned specifications:
`C_{x, y}(inducedSiteKernel (boundarySpecKernel γ Δ ω)) ≤ C_{x.1, y.1}(inducedSiteKernel γ)`. -/
theorem dobrushinEntry_inducedSiteKernel_boundarySpecKernel_le {V S : Type*} [MeasurableSpace S]
    (γ : Finset V → Kernel (V → S) (V → S)) [∀ Λ, IsMarkovKernel (γ Λ)]
    (Δ : Set V) (ω : V → S) (x y : ↥Δ) :
    dobrushinEntry (inducedSiteKernel (boundarySpecKernel γ Δ ω)) x y ≤
      dobrushinEntry (inducedSiteKernel γ) x.val y.val := by
  refine dobrushinEntryOn_le_of_forall
    (dobrushinEntry_nonneg (inducedSiteKernel γ) x.val y.val) fun ηΔ _ ζΔ _ heq ↦ ?_
  rw [inducedSiteKernel_boundarySpecKernel_apply, inducedSiteKernel_boundarySpecKernel_apply]
  refine probTvDist_le_dobrushinEntry (inducedSiteKernel γ) x.val y.val fun k hk ↦ ?_
  by_cases hkΔ : k ∈ Δ
  · have hne : (⟨k, hkΔ⟩ : ↥Δ) ≠ y := fun h ↦ hk (congrArg Subtype.val h)
    rw [spliceSet_of_mem _ _ hkΔ, spliceSet_of_mem _ _ hkΔ, heq ⟨k, hkΔ⟩ hne]
  · rw [spliceSet_of_notMem _ _ hkΔ, spliceSet_of_notMem _ _ hkΔ]

/-- `SatisfiesDobrushin` transfers from `inducedSiteKernel γ` to
`inducedSiteKernel (boundarySpecKernel γ Δ ω)`. -/
theorem satisfiesDobrushin_inducedSiteKernel_boundarySpecKernel {V S : Type*} [MeasurableSpace S]
    {γ : Finset V → Kernel (V → S) (V → S)} [∀ Λ, IsMarkovKernel (γ Λ)]
    (hγ : SatisfiesDobrushin (inducedSiteKernel γ)) (Δ : Set V) (ω : V → S) :
    SatisfiesDobrushin (inducedSiteKernel (boundarySpecKernel γ Δ ω)) := by
  rw [satisfiesDobrushin_iff] at hγ ⊢
  rcases hγ with ⟨hsumm, c, hc1, hrow⟩
  have hle : ∀ x y : ↥Δ,
      dobrushinEntry (inducedSiteKernel (boundarySpecKernel γ Δ ω)) x y ≤
        dobrushinEntry (inducedSiteKernel γ) x.val y.val :=
    dobrushinEntry_inducedSiteKernel_boundarySpecKernel_le γ Δ ω
  have hsumm_sub : ∀ x : ↥Δ,
      Summable (fun y : ↥Δ ↦ dobrushinEntry (inducedSiteKernel γ) x.val y.val) := fun x ↦
    (hsumm x.val).comp_injective Subtype.val_injective
  refine ⟨fun x ↦ Summable.of_nonneg_of_le
    (fun y ↦ dobrushinEntry_nonneg _ x y) (hle x) (hsumm_sub x), c, hc1, fun x ↦ ?_⟩
  calc ∑' y : ↥Δ, dobrushinEntry (inducedSiteKernel (boundarySpecKernel γ Δ ω)) x y
      ≤ ∑' y : ↥Δ, dobrushinEntry (inducedSiteKernel γ) x.val y.val :=
          (Summable.of_nonneg_of_le (fun y ↦ dobrushinEntry_nonneg _ x y) (hle x)
            (hsumm_sub x)).tsum_le_tsum (hle x) (hsumm_sub x)
    _ ≤ ∑' v : V, dobrushinEntry (inducedSiteKernel γ) x.val v :=
          (hsumm_sub x).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
            (fun _ _ ↦ dobrushinEntry_nonneg (inducedSiteKernel γ) x.val _)
            (fun _ ↦ le_rfl) (hsumm x.val)
    _ ≤ c := hrow x.val

/-- `IsTVQuasilocal` transfers from `inducedSiteKernel γ` to
`inducedSiteKernel (boundarySpecKernel γ Δ ω)`. -/
theorem isTVQuasilocal_inducedSiteKernel_boundarySpecKernel {V S : Type*} [MeasurableSpace S]
    {γ : Finset V → Kernel (V → S) (V → S)}
    (hql : IsTVQuasilocal (inducedSiteKernel γ)) (Δ : Set V) (ω : V → S) :
    IsTVQuasilocal (inducedSiteKernel (boundarySpecKernel γ Δ ω)) := by
  classical
  rw [isTVQuasilocal_iff] at hql ⊢
  intro x ε hε
  obtain ⟨W, hW⟩ := hql x.val ε hε
  refine ⟨W.preimage Subtype.val Subtype.val_injective.injOn, fun ηΔ ζΔ heq ↦ ?_⟩
  rw [inducedSiteKernel_boundarySpecKernel_apply, inducedSiteKernel_boundarySpecKernel_apply]
  refine hW (spliceSet Δ ηΔ ω) (spliceSet Δ ζΔ ω) fun k hk ↦ ?_
  by_cases hkΔ : k ∈ Δ
  · rw [spliceSet_of_mem _ _ hkΔ, spliceSet_of_mem _ _ hkΔ]
    exact heq ⟨k, hkΔ⟩ (Finset.mem_preimage.mpr hk)
  · rw [spliceSet_of_notMem _ _ hkΔ, spliceSet_of_notMem _ _ hkΔ]

/-- Strong uniqueness for `boundarySpecKernel γ Δ ω`: if `γ` is boundary-only, TV-quasilocal, and
satisfies Dobrushin, then `boundarySpecKernel γ Δ ω` admits at most one DLR-compatible probability
measure on `↥Δ → S` for every `Δ : Set V` and `ω : V → S`. -/
theorem eq_of_isVolDLRCompatible_boundarySpecKernel_of_satisfiesDobrushin {V S : Type*}
    [MeasurableSpace S] {γ : Finset V → Kernel (V → S) (V → S)} [∀ Λ, IsMarkovKernel (γ Λ)]
    (hγ : IsBoundaryOnlyVolKernel γ) (hql : IsTVQuasilocal (inducedSiteKernel γ))
    (hdob : SatisfiesDobrushin (inducedSiteKernel γ)) (Δ : Set V) (ω : V → S)
    {ν₁ ν₂ : Measure (↥Δ → S)} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hν₁ : IsVolDLRCompatible (boundarySpecKernel γ Δ ω) ν₁)
    (hν₂ : IsVolDLRCompatible (boundarySpecKernel γ Δ ω) ν₂) :
    ν₁ = ν₂ :=
  eq_of_isVolDLRCompatible_of_satisfiesDobrushin
    (isBoundaryOnlyVolKernel_boundarySpecKernel hγ Δ ω)
    (isTVQuasilocal_inducedSiteKernel_boundarySpecKernel hql Δ ω)
    (satisfiesDobrushin_inducedSiteKernel_boundarySpecKernel hdob Δ ω) hν₁ hν₂

/-- Combined Dobrushin + Föllmer global Markov theorem for general hypergraph-local Markov
specifications `γ`. -/
theorem isCylinderGlobalMarkov_of_satisfiesDobrushin {V S : Type*} [Countable V]
    [MeasurableSpace S] [StandardBorelSpace S] {H : Hypergraph V}
    {γ : Finset V → Kernel (V → S) (V → S)} [∀ Λ, IsMarkovKernel (γ Λ)]
    (hγ_bdry : ∀ (Λ : Finset V) (η ζ : V → S),
      (∀ k ∈ H.vertexBoundary (Λ : Set V), η k = ζ k) →
        (γ Λ η).map (Λ : Set V).domRestrict = (γ Λ ζ).map (Λ : Set V).domRestrict)
    (hγ_splice : ∀ (Λ : Finset V) (η : V → S),
      (γ Λ η).map (fun σ ↦ spliceConfig Λ σ η) = γ Λ η)
    (hql : IsTVQuasilocal (inducedSiteKernel γ))
    (hdob : SatisfiesDobrushin (inducedSiteKernel γ))
    {μ : Measure (V → S)} [IsProbabilityMeasure μ] (hμ : IsVolDLRCompatible γ μ) :
    IsCylinderGlobalMarkov H μ :=
  isCylinderGlobalMarkov_of_strong_uniqueness hγ_bdry hγ_splice
    (fun Δ ω _ _ _ _ hν₁ hν₂ ↦
      eq_of_isVolDLRCompatible_boundarySpecKernel_of_satisfiesDobrushin
        (isBoundaryOnlyVolKernel_of_map_domRestrict_eq hγ_bdry hγ_splice) hql hdob Δ ω hν₁ hν₂)
    hμ

end BoundarySpecDobrushin

/-! ### Section 4: Pre-modification strong uniqueness and global Markov theorem -/

section PreModGlobalMarkov

/-- `preModKernel H hH h χ Λ η` is invariant under pushing forward by `spliceConfig Λ · η`. -/
theorem preModKernel_map_spliceConfig_eq {V S : Type*} [MeasurableSpace S]
    {H : Hypergraph V} (hH : H.IsLocallyFinite) {h : ↥E(H) → (V → S) → ℝ≥0}
    {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M) (χ : Measure S)
    [IsProbabilityMeasure χ] (Λ : Finset V) (η : V → S) :
    (preModKernel H hH h χ Λ η).map (fun σ ↦ spliceConfig Λ σ η) =
      preModKernel H hH h χ Λ η := by
  ext A hA
  have hm_sp : Measurable (fun σ : V → S ↦ spliceConfig Λ σ η) :=
    (measurable_uncurry_spliceConfig Λ).comp (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply hm_sp hA, ← lintegral_indicator_one (hA.preimage hm_sp),
    ← lintegral_indicator_one hA]
  have hind : ((fun σ : V → S ↦ spliceConfig Λ σ η) ⁻¹' A).indicator (1 : (V → S) → ℝ≥0∞) =
      fun σ ↦ A.indicator (1 : (V → S) → ℝ≥0∞) (spliceConfig Λ σ η) := by
    ext σ; by_cases hmem : spliceConfig Λ σ η ∈ A <;> simp [hmem]
  rw [hind, lintegral_spliceConfig_preModKernel hH hw χ Λ η (measurable_one.indicator hA)]

/-- **Strong uniqueness for pre-modification specifications**: under
`preModDobrushinBound H hH hfin m M x ≤ c < 1`, for every `Δ : Set V` and `ω : V → S`, the
boundary-conditioned specification `boundarySpecKernel (preModKernel H hH h χ) Δ ω` admits at
most one DLR-compatible probability measure on `↥Δ → S`. -/
theorem eq_of_isVolDLRCompatible_boundarySpecKernel_preModKernel_of_preModDobrushinBound
    {V S : Type*} [MeasurableSpace S] {H : Hypergraph V} (hH : H.IsLocallyFinite)
    (hfin : ∀ e ∈ E(H), e.Finite) {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0}
    (hw : IsPreModWeights H h m M) (χ : Measure S) [IsProbabilityMeasure χ]
    (hdob : ∃ c < 1, ∀ x : V, preModDobrushinBound H hH hfin m M x ≤ c)
    (Δ : Set V) (ω : V → S) {ν₁ ν₂ : Measure (↥Δ → S)}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hν₁ : IsVolDLRCompatible (boundarySpecKernel (preModKernel H hH h χ) Δ ω) ν₁)
    (hν₂ : IsVolDLRCompatible (boundarySpecKernel (preModKernel H hH h χ) Δ ω) ν₂) :
    ν₁ = ν₂ := by
  have : ∀ Λ, IsMarkovKernel (preModKernel H hH h χ Λ) :=
    fun Λ ↦ isMarkovKernel_preModKernel hH hw χ Λ
  exact eq_of_isVolDLRCompatible_boundarySpecKernel_of_satisfiesDobrushin
    (isBoundaryOnlyVolKernel_preModKernel H hH h χ)
    (isTVQuasilocal_inducedSiteKernel_preModKernel hH hfin hw χ)
    (satisfiesDobrushin_inducedSiteKernel_preModKernel hH hfin hw χ hdob)
    Δ ω hν₁ hν₂

/-- **Dobrushin uniqueness implies global cylinder Markov for pre-modifications**: over a
countable vertex set `V` and standard Borel single-spin space `S`, if `preModDobrushinBound ≤ c < 1`
uniformly, then every DLR-compatible probability measure `μ` for `preModKernel H hH h χ` satisfies
`IsCylinderGlobalMarkov H μ`. -/
theorem isCylinderGlobalMarkov_of_isVolDLRCompatible_preModKernel_of_preModDobrushinBound
    {V S : Type*} [Countable V] [MeasurableSpace S] [StandardBorelSpace S]
    {H : Hypergraph V} (hH : H.IsLocallyFinite) (hfin : ∀ e ∈ E(H), e.Finite)
    {h : ↥E(H) → (V → S) → ℝ≥0} {m M : ↥E(H) → ℝ≥0} (hw : IsPreModWeights H h m M)
    (χ : Measure S) [IsProbabilityMeasure χ]
    (hdob : ∃ c < 1, ∀ x : V, preModDobrushinBound H hH hfin m M x ≤ c)
    {μ : Measure (V → S)} [IsProbabilityMeasure μ]
    (hμ : IsVolDLRCompatible (preModKernel H hH h χ) μ) :
    IsCylinderGlobalMarkov H μ := by
  have : ∀ Λ, IsMarkovKernel (preModKernel H hH h χ Λ) :=
    fun Λ ↦ isMarkovKernel_preModKernel hH hw χ Λ
  exact isCylinderGlobalMarkov_of_satisfiesDobrushin
    (fun Λ _ _ heq ↦ preModKernel_map_domRestrict_eq_of_eqOn_vertexBoundary hH hw χ Λ heq)
    (fun Λ η ↦ preModKernel_map_spliceConfig_eq hH hw χ Λ η)
    (isTVQuasilocal_inducedSiteKernel_preModKernel hH hfin hw χ)
    (satisfiesDobrushin_inducedSiteKernel_preModKernel hH hfin hw χ hdob)
    hμ

end PreModGlobalMarkov

end ProbabilityTheory
