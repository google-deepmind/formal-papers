module

public import PaperLib.Analysis.BanachLocalTheory.RudinTriple

/-!
# Rudin Averaging, Accessibility, and Minimal Projections

This module develops Rudin's averaging method, accessible and strongly accessible subspaces, and
stability properties of accessibility on Rudin triples `((K, μ), (G, m))`:

1. **Rudin averaging and projection constants of accessible subspaces.** For any finite-dimensional
   `G`-invariant subspace `S ⊆ C(K, ℂ)` and any continuous linear operator `Q : C(K, ℂ) →L[ℂ] S`,
   the Haar-averaged operator
   `Q̃ f = ∫ g, compSmulSub g⁻¹ (Q (compSmul g f)) ∂m`
   is continuous `ℂ`-linear with `‖Q̃‖ ≤ ‖Q‖`, commutes with the `G`-action on `C(K, ℂ)`, and
   preserves the retraction property `∀ s : S, Q s.1 = s`. When `S` is accessible — meaning that
   `hR.orthoProjCLM S` is the unique `G`-equivariant continuous linear retraction `C(K, ℂ) →L[ℂ] S`
   — Rudin's averaging theorem identifies both the relative and absolute projection constants of `S`
   with `‖hR.orthoProjCLM S‖ = ∫ y, ‖hR.reproducingKernel S (x, y)‖ ∂μ` for every `x : K`.

2. **Strong accessibility implies accessibility.** A finite-dimensional `G`-invariant subspace
   `S ⊆ C(K, ℂ)` is strongly accessible at `x₀ : K` if every stabilizer-fixed function in `S` is a
   scalar multiple of `y ↦ k_S (x₀, y)`. Using the Bochner-integral reproducing representation and
   the Banach-valued Haar pushforward identity, every `G`-equivariant continuous linear operator
   `T : H →L[ℂ] S` from a finite-dimensional `G`-invariant subspace `H` into a strongly accessible
   subspace `S` is a scalar multiple of `hR.orthoProjCLM S`. Consequently, any `G`-equivariant
   retraction `H ⊔ S →L[ℂ] S` with `H ⊥ S` in `L²(μ)` equals `hR.orthoProjCLM S`, and density of
   finite-dimensional invariant subspaces (R3) implies that every strongly accessible subspace is
   accessible.

3. **Stability under finite orthogonal sums and conjugation.** Finite pairwise `L²(μ)`-orthogonal
   suprema `⨆ i ∈ s, S i`, `⨆ i, S i`, and `S₁ ⊔ S₂` of accessible subspaces remain accessible, with
   additive orthogonal projections and reproducing kernels. Likewise, the pointwise complex
   conjugate subspace `S.conjSubmodule = {f | star f ∈ S}` inherits finite-dimensionality,
   `G`-invariance, and accessibility, with conjugated reproducing kernel `star (k_S (x, y))`.

4. **Concrete witnesses on `Circle`.** On `IsRudinTriple.circle`, every character space
   `span ℂ {z ↦ z ^ n}` (`n : ℤ`) is strongly accessible (hence accessible) with reproducing kernel
   `star (x ^ n) * y ^ n`; in particular `span ℂ {z ↦ z}` has projection constant `1`, and the
   two-dimensional orthogonal sum `span ℂ {1} ⊔ span ℂ {z ↦ z}` is accessible with reproducing
   kernel `1 + star x * y`.

## Main declarations

- `ContinuousMap.continuous_compSmulCLM`, `ContinuousMap.continuous_compSmulCLM_left`,
  `ContinuousMap.star_compSmulCLM`: continuity and conjugation laws for `ContinuousMap.compSmulCLM`.
- `Submodule.IsSmulInvariant.compSmul_mem`, `Submodule.IsSmulInvariant.compSmulCLM`,
  `Submodule.IsSmulInvariant.sup`, `Submodule.IsSmulInvariant.biSup`,
  `Submodule.IsSmulInvariant.iSup`: restricted group action on invariant subspaces and supremum
  closure.
- `Submodule.conjSubmodule`, `Submodule.mem_conjSubmodule_iff`,
  `Submodule.conjSubmodule_conjSubmodule`, `Submodule.instFiniteDimensionalConjSubmodule`,
  `Submodule.IsSmulInvariant.conjSubmodule`: pointwise complex-conjugate subspaces of `C(K, ℂ)`.
- `IsRudinTriple.IsAccessible`, `IsRudinTriple.isAccessible_iff`,
  `IsRudinTriple.averageRetraction`, `IsRudinTriple.opNorm_averageRetraction_le`,
  `IsRudinTriple.averageRetraction_apply_mem`, `IsRudinTriple.averageRetraction_compSmul`:
  accessibility predicate and Rudin's Haar-averaging operator.
- `IsRudinTriple.relativeProjectionConstant_eq_of_isAccessible`,
  `IsRudinTriple.projectionConstant_eq_of_isAccessible`,
  `IsRudinTriple.projectionConstant_eq_integral_of_isAccessible`,
  `IsRudinTriple.projectionConstant_toReal_eq_opNorm_of_isAccessible`,
  `IsRudinTriple.projectionConstant_toReal_eq_integral_of_isAccessible`: exact projection constant
  formulas for accessible subspaces.
- `IsRudinTriple.IsStronglyAccessibleAt`, `IsRudinTriple.IsStronglyAccessible`,
  `IsRudinTriple.reproducingKernelSection_smul`,
  `IsRudinTriple.orthoProjCLM_eq_integral_reproducingKernelSection`,
  `IsRudinTriple.orthoProjCLM_eq_iff`,
  `IsRudinTriple.equivariant_eq_smul_orthoProj_of_isStronglyAccessible`,
  `IsRudinTriple.equivariant_proj_sup_eq_orthoProj`,
  `IsRudinTriple.IsStronglyAccessible.isAccessible`: strong accessibility, equivariant operator
  rigidity, and implication to accessibility.
- `IsRudinTriple.orthoProjCLM_biSup_orthogonal`,
  `IsRudinTriple.reproducingKernel_biSup_orthogonal`,
  `IsRudinTriple.isAccessible_biSup_orthogonal`,
  `IsRudinTriple.orthoProjCLM_iSup_orthogonal`,
  `IsRudinTriple.reproducingKernel_iSup_orthogonal`,
  `IsRudinTriple.isAccessible_iSup_orthogonal`,
  `IsRudinTriple.orthoProjCLM_sup_orthogonal`,
  `IsRudinTriple.reproducingKernel_sup_orthogonal`,
  `IsRudinTriple.isAccessible_sup_orthogonal`,
  `IsRudinTriple.projectionConstant_sup_orthogonal`,
  `IsRudinTriple.orthoProjCLM_conjSubmodule`,
  `IsRudinTriple.reproducingKernel_conjSubmodule`,
  `IsRudinTriple.isAccessible_conjSubmodule`: finite orthogonal sum and conjugation stability.
- `IsRudinTriple.circleChar`, `IsRudinTriple.circle_span_char_reproducingKernel`,
  `IsRudinTriple.circle_span_char_isStronglyAccessible`,
  `IsRudinTriple.circle_span_id_witness`,
  `IsRudinTriple.circle_span_one_sup_id_witness`: nontrivial circle accessibility witnesses.

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Ryll-Wojtaszczyk Formulas for bihomogeneous polynomials on the sphere*, arXiv:2411.12579
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Module Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Submodule

/-! ### Part 1: Action continuity, invariant restrictions, and conjugate subspaces -/

namespace ContinuousMap

section CompSmulContinuity

variable {𝕜 G K : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace K] [CompactSpace K]

/-- For fixed `f : C(K, 𝕜)`, the orbit map `g ↦ ContinuousMap.compSmulCLM g f` is continuous
`G → C(K, 𝕜)`. -/
theorem continuous_compSmulCLM_left [TopologicalSpace G] [SMul G K] [ContinuousSMul G K]
    (f : C(K, 𝕜)) : Continuous (fun g : G ↦ compSmulCLM g f) := by
  refine continuous_of_continuous_uncurry _ ?_
  have hfun : (Function.uncurry fun g : G ↦ fun x : K ↦ compSmulCLM g f x) =
      fun p : G × K ↦ f (p.1 • p.2) := by
    funext ⟨g, x⟩; exact compSmulCLM_apply g f x
  rw [hfun]
  exact f.continuous.comp continuous_smul

/-- On a compact space `K`, the action map `(g, f) ↦ ContinuousMap.compSmulCLM g f` is
jointly continuous `G × C(K, 𝕜) → C(K, 𝕜)`. -/
theorem continuous_compSmulCLM [TopologicalSpace G] [SMul G K] [ContinuousSMul G K] :
    Continuous (fun p : G × C(K, 𝕜) ↦ compSmulCLM p.1 p.2) := by
  refine continuous_of_continuous_uncurry _ ?_
  have hfun : (Function.uncurry fun p : G × C(K, 𝕜) ↦ fun x : K ↦ compSmulCLM p.1 p.2 x) =
      fun q : (G × C(K, 𝕜)) × K ↦ q.1.2 (q.1.1 • q.2) := by
    funext ⟨⟨g, f⟩, x⟩; exact compSmulCLM_apply g f x
  rw [hfun]
  exact continuous_eval.comp <|
    (continuous_snd.comp continuous_fst).prodMk <|
      continuous_smul.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)

/-- Pointwise conjugation commutes with precomposition `ContinuousMap.compSmulCLM`. -/
@[simp, grind =]
theorem star_compSmulCLM [Star 𝕜] [ContinuousStar 𝕜] [SMul G K] [ContinuousConstSMul G K]
    (g : G) (f : C(K, 𝕜)) :
    star (compSmulCLM g f) = compSmulCLM g (star f) := by
  ext x
  simp

end CompSmulContinuity

end ContinuousMap

namespace Submodule

section BiSupFinite

/-- A `Finset`-indexed supremum `⨆ i ∈ s, S i` of finite modules over a ring is finite. -/
scoped instance instFiniteBiSup {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (s : Finset ι) (S : ι → Submodule R V) [∀ i, Module.Finite R (S i)] :
    Module.Finite R ↥(⨆ i ∈ s, S i) := by
  rw [← Finset.sup_eq_iSup]
  infer_instance

end BiSupFinite

section SmulInvariantOps

variable {𝕜 G K : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace K] [CompactSpace K]

/-- Membership preservation under `ContinuousMap.compSmulCLM` for a `G`-invariant subspace. -/
theorem IsSmulInvariant.compSmul_mem [SMul G K] [ContinuousConstSMul G K]
    {S : Submodule 𝕜 C(K, 𝕜)} (hS : S.IsSmulInvariant G) (g : G) {f : C(K, 𝕜)} (hf : f ∈ S) :
    ContinuousMap.compSmulCLM g f ∈ S :=
  (Submodule.isSmulInvariant_iff S G).1 hS g f hf

/-- Restriction of `ContinuousMap.compSmulCLM g` to a `G`-invariant subspace `S ⊆ C(K, 𝕜)` as a
continuous `𝕜`-linear operator `S →L[𝕜] S`. -/
noncomputable def IsSmulInvariant.compSmulCLM [SMul G K] [ContinuousConstSMul G K]
    {S : Submodule 𝕜 C(K, 𝕜)} (hS : S.IsSmulInvariant G) (g : G) : S →L[𝕜] S :=
  ((ContinuousMap.compSmulCLM g).comp S.subtypeL).codRestrict S fun f ↦ hS.compSmul_mem g f.property

/-- Defining formula for `Submodule.IsSmulInvariant.compSmulCLM`. -/
theorem IsSmulInvariant.compSmulCLM_def [SMul G K] [ContinuousConstSMul G K]
    {S : Submodule 𝕜 C(K, 𝕜)} (hS : S.IsSmulInvariant G) (g : G) (f : S) :
    hS.compSmulCLM g f = ⟨ContinuousMap.compSmulCLM g f.val, hS.compSmul_mem g f.property⟩ := by
  rfl

@[simp, grind =]
theorem IsSmulInvariant.coe_compSmulCLM_apply [SMul G K] [ContinuousConstSMul G K]
    {S : Submodule 𝕜 C(K, 𝕜)} (hS : S.IsSmulInvariant G) (g : G) (f : S) :
    (hS.compSmulCLM g f).val = ContinuousMap.compSmulCLM g f.val := by
  rfl

@[simp, grind =]
theorem IsSmulInvariant.compSmulCLM_one [Monoid G] [MulAction G K] [ContinuousConstSMul G K]
    {S : Submodule 𝕜 C(K, 𝕜)} (hS : S.IsSmulInvariant G) (f : S) :
    hS.compSmulCLM 1 f = f :=
  Subtype.ext (ContinuousMap.compSmulCLM_one f.val)

@[simp, grind =]
theorem IsSmulInvariant.compSmulCLM_mul [Monoid G] [MulAction G K] [ContinuousConstSMul G K]
    {S : Submodule 𝕜 C(K, 𝕜)} (hS : S.IsSmulInvariant G) (g h : G) (f : S) :
    hS.compSmulCLM h (hS.compSmulCLM g f) = hS.compSmulCLM (g * h) f :=
  Subtype.ext (ContinuousMap.compSmulCLM_mul g h f.val)

@[grind =]
theorem IsSmulInvariant.norm_compSmulCLM_apply [Group G] [MulAction G K] [ContinuousConstSMul G K]
    {S : Submodule 𝕜 C(K, 𝕜)} (hS : S.IsSmulInvariant G) (g : G) (f : S) :
    ‖hS.compSmulCLM g f‖ = ‖f‖ :=
  ContinuousMap.norm_compSmulCLM_apply g f.val

/-- The supremum of two `G`-invariant subspaces of `C(K, 𝕜)` is `G`-invariant. -/
theorem IsSmulInvariant.sup [SMul G K] [ContinuousConstSMul G K]
    {S₁ S₂ : Submodule 𝕜 C(K, 𝕜)} (h₁ : S₁.IsSmulInvariant G) (h₂ : S₂.IsSmulInvariant G) :
    (S₁ ⊔ S₂).IsSmulInvariant G := by
  rw [Submodule.isSmulInvariant_iff]
  intro g f hf
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hf
  rw [map_add]
  exact Submodule.add_mem_sup (h₁.compSmul_mem g hu) (h₂.compSmul_mem g hv)

/-- An indexed supremum of `G`-invariant subspaces of `C(K, 𝕜)` is `G`-invariant. -/
theorem IsSmulInvariant.iSup [SMul G K] [ContinuousConstSMul G K]
    {ι : Sort*} {S : ι → Submodule 𝕜 C(K, 𝕜)} (h : ∀ i, (S i).IsSmulInvariant G) :
    (⨆ i, S i).IsSmulInvariant G := by
  rw [Submodule.isSmulInvariant_iff]
  intro g f hf
  have hle : (⨆ i, S i) ≤ (⨆ i, S i).comap (ContinuousMap.compSmulCLM g).toLinearMap :=
    iSup_le fun i u hu ↦ le_iSup S i ((h i).compSmul_mem g hu)
  exact hle hf

/-- A `Finset`-indexed supremum of `G`-invariant subspaces of `C(K, 𝕜)` is `G`-invariant. -/
theorem IsSmulInvariant.biSup [SMul G K] [ContinuousConstSMul G K]
    {ι : Type*} {s : Finset ι} {S : ι → Submodule 𝕜 C(K, 𝕜)}
    (h : ∀ i ∈ s, (S i).IsSmulInvariant G) :
    (⨆ i ∈ s, S i).IsSmulInvariant G := by
  rw [Submodule.isSmulInvariant_iff]
  intro g f hf
  have hle : (⨆ i ∈ s, S i) ≤ (⨆ i ∈ s, S i).comap (ContinuousMap.compSmulCLM g).toLinearMap :=
    iSup₂_le fun i hi u hu ↦ le_biSup S hi ((h i hi).compSmul_mem g hu)
  exact hle hf

end SmulInvariantOps

section ConjSubmodule

variable {K : Type*} [TopologicalSpace K]

/-- The **pointwise complex conjugate subspace** `S.conjSubmodule = {f : C(K, ℂ) | star f ∈ S}`
of a complex linear subspace `S ⊆ C(K, ℂ)`. -/
def conjSubmodule (S : Submodule ℂ C(K, ℂ)) : Submodule ℂ C(K, ℂ) where
  carrier := {f : C(K, ℂ) | star f ∈ S}
  add_mem' := fun {f g} hf hg ↦ by simpa [star_add] using S.add_mem hf hg
  zero_mem' := by simp
  smul_mem' := fun c f hf ↦ by simpa [star_smul] using S.smul_mem (star c) hf

/-- Defining membership characterization of `Submodule.conjSubmodule`. -/
@[simp, grind =]
theorem mem_conjSubmodule_iff (S : Submodule ℂ C(K, ℂ)) (f : C(K, ℂ)) :
    f ∈ S.conjSubmodule ↔ star f ∈ S :=
  Iff.rfl

/-- Conjugating a subspace of `C(K, ℂ)` twice recovers the original subspace. -/
@[simp, grind =]
theorem conjSubmodule_conjSubmodule (S : Submodule ℂ C(K, ℂ)) :
    S.conjSubmodule.conjSubmodule = S := by
  ext f
  simp

/-- The conjugate subspace of a finite-dimensional subspace `S ⊆ C(K, ℂ)` is finite-dimensional. -/
instance instFiniteDimensionalConjSubmodule (S : Submodule ℂ C(K, ℂ)) [FiniteDimensional ℂ S] :
    FiniteDimensional ℂ S.conjSubmodule := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.iff_fg (N := S)).1 inferInstance
  let t : Finset C(K, ℂ) := s.image star
  have hle : S.conjSubmodule ≤ Submodule.span ℂ (t : Set C(K, ℂ)) := by
    intro f hf
    have hsf : star f ∈ Submodule.span ℂ (s : Set C(K, ℂ)) := hs.symm ▸ hf
    have hmem : ∀ g ∈ Submodule.span ℂ (s : Set C(K, ℂ)),
        star g ∈ Submodule.span ℂ (t : Set C(K, ℂ)) := fun g hg ↦ by
      refine Submodule.span_induction (p := fun g _ ↦ star g ∈ Submodule.span ℂ (t : Set C(K, ℂ)))
        ?_ ?_ ?_ ?_ hg
      · intro x hx
        exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem star hx))
      · simp
      · intro x y _ _ hx hy; rw [star_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [star_smul]; exact Submodule.smul_mem _ (star c) hx
    simpa [star_star] using hmem (star f) hsf
  have _ : FiniteDimensional ℂ (Submodule.span ℂ (t : Set C(K, ℂ))) :=
    FiniteDimensional.span_of_finite ℂ t.finite_toSet
  exact Submodule.finiteDimensional_of_le hle

/-- Conjugation preserves `G`-invariance of subspaces of `C(K, ℂ)`. -/
theorem IsSmulInvariant.conjSubmodule [CompactSpace K] {G : Type*} [SMul G K]
    [ContinuousConstSMul G K] {S : Submodule ℂ C(K, ℂ)} (hS : S.IsSmulInvariant G) :
    S.conjSubmodule.IsSmulInvariant G := by
  rw [Submodule.isSmulInvariant_iff]
  intro g f hf
  rw [mem_conjSubmodule_iff, ContinuousMap.star_compSmulCLM]
  exact hS.compSmul_mem g hf

end ConjSubmodule

end Submodule

/-! ### Part 2: Accessible subspaces and Rudin's averaging theorem -/

namespace MeasureTheory.IsRudinTriple

section IntegrabilityHelpers

private theorem integrable_continuous_compact {X E : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] [NormedAddCommGroup E]
    {f : X → E} (hf : Continuous f) : Integrable f ν := by
  simpa only [integrableOn_univ] using
    hf.continuousOn.integrableOn_compact' (μ := ν) isCompact_univ MeasurableSet.univ

private theorem integral_star_mul_symm {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    {μ : Measure K} {u v : C(K, ℂ)} (h : ∫ x, star (u x) * v x ∂μ = 0) :
    ∫ x, star (v x) * u x ∂μ = 0 := by
  have hpt : (fun x : K ↦ star (v x) * u x) = fun x : K ↦ conj (star (u x) * v x) :=
    funext fun x ↦ by rw [map_mul, RCLike.star_def, starRingEnd_self_apply, mul_comm]
  rw [hpt, integral_conj, h, map_zero]

end IntegrabilityHelpers

section AccessibilityAndAveraging

variable {K G : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G K] [ContinuousSMul G K]
  {μ : Measure K} [IsProbabilityMeasure μ]
  {m : Measure G} [IsProbabilityMeasure m] [m.IsMulLeftInvariant]

/-- A finite-dimensional subspace `S ⊆ C(K, ℂ)` is **accessible** with respect to a Rudin triple
`hR` if it is `G`-invariant and `hR.orthoProjCLM S` is the unique `G`-equivariant continuous
`ℂ`-linear retraction `C(K, ℂ) →L[ℂ] S`. -/
def IsAccessible (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] : Prop :=
  S.IsSmulInvariant G ∧
    ∀ Q : C(K, ℂ) →L[ℂ] S,
      (∀ s : S, Q s.val = s) →
      (∀ (g : G) (f : C(K, ℂ)),
        (Q (ContinuousMap.compSmulCLM g f)).val = ContinuousMap.compSmulCLM g (Q f).val) →
      Q = hR.orthoProjCLM S

@[simp, grind =]
theorem isAccessible_iff (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] :
    hR.IsAccessible S ↔
      S.IsSmulInvariant G ∧
        ∀ Q : C(K, ℂ) →L[ℂ] S,
          (∀ s : S, Q s.val = s) →
          (∀ (g : G) (f : C(K, ℂ)),
            (Q (ContinuousMap.compSmulCLM g f)).val = ContinuousMap.compSmulCLM g (Q f).val) →
          Q = hR.orthoProjCLM S :=
  Iff.rfl

/-- Every accessible subspace is `G`-invariant. -/
theorem IsAccessible.isSmulInvariant {hR : IsRudinTriple μ m} {S : Submodule ℂ C(K, ℂ)}
    [FiniteDimensional ℂ S] (hAcc : hR.IsAccessible S) : S.IsSmulInvariant G :=
  hAcc.1

/-- Uniqueness of `G`-equivariant continuous linear retractions onto an accessible subspace. -/
theorem IsAccessible.eq_orthoProjCLM {hR : IsRudinTriple μ m} {S : Submodule ℂ C(K, ℂ)}
    [FiniteDimensional ℂ S] (hAcc : hR.IsAccessible S) {Q : C(K, ℂ) →L[ℂ] S}
    (hQ_ret : ∀ s : S, Q s.val = s)
    (hQ_eqv : ∀ (g : G) (f : C(K, ℂ)),
      (Q (ContinuousMap.compSmulCLM g f)).val = ContinuousMap.compSmulCLM g (Q f).val) :
    Q = hR.orthoProjCLM S :=
  hAcc.2 Q hQ_ret hQ_eqv

omit [T2Space K] [MeasurableSpace K] [BorelSpace K] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem continuous_averageIntegrand (S : Submodule ℂ C(K, ℂ))
    (hS : S.IsSmulInvariant G) (Q : C(K, ℂ) →L[ℂ] S) (f : C(K, ℂ)) :
    Continuous (fun g : G ↦ hS.compSmulCLM g⁻¹ (Q (ContinuousMap.compSmulCLM g f))) := by
  have hact : Continuous (fun p : G × S ↦ hS.compSmulCLM p.1 p.2) :=
    Continuous.subtype_mk
      (ContinuousMap.continuous_compSmulCLM.comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
      _
  exact hact.comp
    (continuous_inv.prodMk (Q.continuous.comp (ContinuousMap.continuous_compSmulCLM_left f)))

/-- **Rudin's Haar-averaging operator.** Given a `G`-invariant subspace `S ⊆ C(K, ℂ)` and a
continuous `ℂ`-linear operator `Q : C(K, ℂ) →L[ℂ] S`, averages the conjugates
`g ↦ hS.compSmulCLM g⁻¹ (Q (ContinuousMap.compSmulCLM g f))` over `G` against the normalized
left-invariant measure `m`. -/
noncomputable def averageRetraction (_hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    (hS : S.IsSmulInvariant G) (Q : C(K, ℂ) →L[ℂ] S) :
    C(K, ℂ) →L[ℂ] S :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ g, hS.compSmulCLM g⁻¹ (Q (ContinuousMap.compSmulCLM g f)) ∂m
      map_add' := fun f₁ f₂ ↦ by
        have hpt : (fun g : G ↦
            hS.compSmulCLM g⁻¹ (Q (ContinuousMap.compSmulCLM g (f₁ + f₂)))) =
            fun g : G ↦
              hS.compSmulCLM g⁻¹ (Q (ContinuousMap.compSmulCLM g f₁)) +
                hS.compSmulCLM g⁻¹ (Q (ContinuousMap.compSmulCLM g f₂)) := by
          funext g; simp only [map_add]
        rw [hpt]
        exact integral_add
          (integrable_continuous_compact (continuous_averageIntegrand S hS Q f₁))
          (integrable_continuous_compact (continuous_averageIntegrand S hS Q f₂))
      map_smul' := fun c f ↦ by
        have hpt : (fun g : G ↦
            hS.compSmulCLM g⁻¹ (Q (ContinuousMap.compSmulCLM g (c • f)))) =
            fun g : G ↦ c • hS.compSmulCLM g⁻¹ (Q (ContinuousMap.compSmulCLM g f)) := by
          funext g; simp only [map_smul]
        rw [hpt, RingHom.id_apply]
        exact MeasureTheory.integral_smul c _ }
    ‖Q‖ fun f ↦ by
      have hint_norm : Integrable
          (fun g : G ↦ ‖hS.compSmulCLM g⁻¹ (Q (ContinuousMap.compSmulCLM g f))‖) m :=
        integrable_continuous_compact (continuous_norm.comp (continuous_averageIntegrand S hS Q f))
      calc ‖∫ g, hS.compSmulCLM g⁻¹ (Q (ContinuousMap.compSmulCLM g f)) ∂m‖
          ≤ ∫ g, ‖hS.compSmulCLM g⁻¹ (Q (ContinuousMap.compSmulCLM g f))‖ ∂m :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : G, (‖Q‖ * ‖f‖) ∂m := integral_mono hint_norm (integrable_const _) fun g ↦ by
            rw [hS.norm_compSmulCLM_apply]
            calc ‖Q (ContinuousMap.compSmulCLM g f)‖
                ≤ ‖Q‖ * ‖ContinuousMap.compSmulCLM g f‖ := Q.le_opNorm _
              _ = ‖Q‖ * ‖f‖ := by rw [ContinuousMap.norm_compSmulCLM_apply]
        _ = ‖Q‖ * ‖f‖ := by rw [integral_const]; simp

/-- Defining formula for `IsRudinTriple.averageRetraction`. -/
theorem averageRetraction_def (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    (hS : S.IsSmulInvariant G) (Q : C(K, ℂ) →L[ℂ] S) :
    (hR.averageRetraction S hS Q : C(K, ℂ) → S) =
      fun f ↦ ∫ g, hS.compSmulCLM g⁻¹ (Q (ContinuousMap.compSmulCLM g f)) ∂m := by
  rfl

@[simp, grind =]
theorem averageRetraction_apply (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    (hS : S.IsSmulInvariant G) (Q : C(K, ℂ) →L[ℂ] S) (f : C(K, ℂ)) :
    hR.averageRetraction S hS Q f =
      ∫ g, hS.compSmulCLM g⁻¹ (Q (ContinuousMap.compSmulCLM g f)) ∂m := by
  rfl

/-- Rudin's Haar-averaging operator does not increase the operator norm: `‖Q̃‖ ≤ ‖Q‖`. -/
theorem opNorm_averageRetraction_le (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    (hS : S.IsSmulInvariant G) (Q : C(K, ℂ) →L[ℂ] S) :
    ‖hR.averageRetraction S hS Q‖ ≤ ‖Q‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg Q) _

/-- Averaging preserves the retraction property on `S`. -/
theorem averageRetraction_apply_mem (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (hS : S.IsSmulInvariant G) {Q : C(K, ℂ) →L[ℂ] S}
    (hQ : ∀ s : S, Q s.val = s) (s : S) :
    hR.averageRetraction S hS Q s.val = s := by
  rw [averageRetraction_apply]
  have hpt : (fun g : G ↦ hS.compSmulCLM g⁻¹ (Q (ContinuousMap.compSmulCLM g s.val))) =
      fun _ : G ↦ s := funext fun g ↦ by
    have hgs : ContinuousMap.compSmulCLM g s.val = (hS.compSmulCLM g s).val := rfl
    rw [hgs, hQ (hS.compSmulCLM g s), hS.compSmulCLM_mul, mul_inv_cancel, hS.compSmulCLM_one]
  rw [hpt, integral_const]
  simp

/-- Averaging produces a `G`-equivariant operator `C(K, ℂ) →L[ℂ] S`. -/
theorem averageRetraction_compSmul (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (hS : S.IsSmulInvariant G) (Q : C(K, ℂ) →L[ℂ] S)
    (h : G) (f : C(K, ℂ)) :
    (hR.averageRetraction S hS Q (ContinuousMap.compSmulCLM h f)).val =
      ContinuousMap.compSmulCLM h (hR.averageRetraction S hS Q f).val := by
  have _ : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  let F : G → S := fun u ↦ hS.compSmulCLM u⁻¹ (Q (ContinuousMap.compSmulCLM u f))
  have hF_int : Integrable (fun g : G ↦ F (h * g)) m :=
    integrable_continuous_compact
      ((continuous_averageIntegrand S hS Q f).comp (continuous_const_mul h))
  have hpt : (fun g : G ↦
      hS.compSmulCLM g⁻¹ (Q (ContinuousMap.compSmulCLM g (ContinuousMap.compSmulCLM h f)))) =
      fun g : G ↦ hS.compSmulCLM h (F (h * g)) := funext fun g ↦ by
    dsimp only [F]
    rw [ContinuousMap.compSmulCLM_mul, hS.compSmulCLM_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel, mul_one]
  have hval : hR.averageRetraction S hS Q (ContinuousMap.compSmulCLM h f) =
      hS.compSmulCLM h (hR.averageRetraction S hS Q f) := by
    rw [averageRetraction_apply, averageRetraction_apply, hpt,
      ContinuousLinearMap.integral_comp_comm (hS.compSmulCLM h) hF_int,
      integral_mul_left_eq_self F h]
  exact congrArg Subtype.val hval

/-- **Relative projection constant of an accessible subspace.** On a Rudin triple, the relative
projection constant in `C(K, ℂ)` of any accessible finite-dimensional subspace `S` equals the
extended operator norm `‖hR.orthoProjCLM S‖ₑ`. -/
theorem relativeProjectionConstant_eq_of_isAccessible (hR : IsRudinTriple μ m)
    {S : Submodule ℂ C(K, ℂ)} [FiniteDimensional ℂ S] (hAcc : hR.IsAccessible S) :
    S.relativeProjectionConstant = ‖hR.orthoProjCLM S‖ₑ := by
  refine le_antisymm
    (Submodule.relativeProjectionConstant_le_of_retraction (hR.orthoProjCLM S)
      (hR.orthoProjCLM_apply_mem S))
    ?_
  rw [Submodule.le_relativeProjectionConstant_iff]
  intro Q hQ
  have havg_eq : hR.averageRetraction S hAcc.isSmulInvariant Q = hR.orthoProjCLM S :=
    hAcc.eq_orthoProjCLM (hR.averageRetraction_apply_mem S hAcc.isSmulInvariant hQ)
      (hR.averageRetraction_compSmul S hAcc.isSmulInvariant Q)
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← havg_eq]
  exact hR.opNorm_averageRetraction_le S hAcc.isSmulInvariant Q

/-- **Rudin's minimal projection theorem (operator norm form).** For every accessible
finite-dimensional subspace `S ⊆ C(K, ℂ)` of a Rudin triple, the absolute projection constant of
`S` equals `‖hR.orthoProjCLM S‖ₑ`. -/
theorem projectionConstant_eq_of_isAccessible (hR : IsRudinTriple μ m)
    {S : Submodule ℂ C(K, ℂ)} [FiniteDimensional ℂ S] (hAcc : hR.IsAccessible S) :
    NormedSpace.projectionConstant ℂ S = ‖hR.orthoProjCLM S‖ₑ := by
  rw [Submodule.projectionConstant_eq_relativeProjectionConstant_continuousMap,
    hR.relativeProjectionConstant_eq_of_isAccessible hAcc]

/-- **Rudin's minimal projection theorem (extended integral form).** For every accessible
finite-dimensional subspace `S ⊆ C(K, ℂ)` and every basepoint `x : K`,
`NormedSpace.projectionConstant ℂ S = ENNReal.ofReal (∫ y, ‖hR.reproducingKernel S (x, y)‖ ∂μ)`. -/
theorem projectionConstant_eq_integral_of_isAccessible (hR : IsRudinTriple μ m)
    {S : Submodule ℂ C(K, ℂ)} [FiniteDimensional ℂ S] (hAcc : hR.IsAccessible S) (x : K) :
    NormedSpace.projectionConstant ℂ S =
      ENNReal.ofReal (∫ y, ‖hR.reproducingKernel S (x, y)‖ ∂μ) := by
  rw [hR.projectionConstant_eq_of_isAccessible hAcc, ← ofReal_norm,
    hR.opNorm_orthoProjCLM_eq_integral S hAcc.isSmulInvariant x]

/-- Real-valued operator-norm identity for the projection constant of an accessible subspace. -/
theorem projectionConstant_toReal_eq_opNorm_of_isAccessible (hR : IsRudinTriple μ m)
    {S : Submodule ℂ C(K, ℂ)} [FiniteDimensional ℂ S] (hAcc : hR.IsAccessible S) :
    (NormedSpace.projectionConstant ℂ S).toReal = ‖hR.orthoProjCLM S‖ := by
  rw [hR.projectionConstant_eq_of_isAccessible hAcc, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg _)]

/-- **Rudin's minimal projection theorem (real integral form).** For every accessible
finite-dimensional subspace `S ⊆ C(K, ℂ)` and every basepoint `x : K`,
`(NormedSpace.projectionConstant ℂ S).toReal = ∫ y, ‖hR.reproducingKernel S (x, y)‖ ∂μ`. -/
theorem projectionConstant_toReal_eq_integral_of_isAccessible (hR : IsRudinTriple μ m)
    {S : Submodule ℂ C(K, ℂ)} [FiniteDimensional ℂ S] (hAcc : hR.IsAccessible S) (x : K) :
    (NormedSpace.projectionConstant ℂ S).toReal =
      ∫ y, ‖hR.reproducingKernel S (x, y)‖ ∂μ := by
  rw [hR.projectionConstant_toReal_eq_opNorm_of_isAccessible hAcc,
    hR.opNorm_orthoProjCLM_eq_integral S hAcc.isSmulInvariant x]

end AccessibilityAndAveraging

/-! ### Part 3: Strong accessibility implies accessibility -/

section StrongAccessibility

variable {K G : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G K] [ContinuousSMul G K]
  {μ : Measure K} [IsProbabilityMeasure μ]
  {m : Measure G} [IsProbabilityMeasure m] [m.IsMulLeftInvariant]

/-- A finite-dimensional subspace `S ⊆ C(K, ℂ)` is **strongly accessible at `x₀ : K`** if it is
`G`-invariant and every `f ∈ S` fixed by the stabilizer `{g : G | g • x₀ = x₀}` is a scalar
multiple of the reproducing kernel section `y ↦ hR.reproducingKernel S (x₀, y)`. -/
def IsStronglyAccessibleAt (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (x₀ : K) : Prop :=
  S.IsSmulInvariant G ∧
    ∀ f ∈ S,
      (∀ g : G, g • x₀ = x₀ → ContinuousMap.compSmulCLM g f = f) →
      ∃ c : ℂ, f = c • hR.reproducingKernelSection S x₀

@[simp, grind =]
theorem isStronglyAccessibleAt_iff (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (x₀ : K) :
    hR.IsStronglyAccessibleAt S x₀ ↔
      S.IsSmulInvariant G ∧
        ∀ f ∈ S,
          (∀ g : G, g • x₀ = x₀ → ContinuousMap.compSmulCLM g f = f) →
          ∃ c : ℂ, f = c • hR.reproducingKernelSection S x₀ :=
  Iff.rfl

/-- A finite-dimensional subspace `S ⊆ C(K, ℂ)` is **strongly accessible** if it is strongly
accessible at some point `x₀ : K`. -/
def IsStronglyAccessible (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] : Prop :=
  ∃ x₀ : K, hR.IsStronglyAccessibleAt S x₀

@[simp, grind =]
theorem isStronglyAccessible_iff (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] :
    hR.IsStronglyAccessible S ↔ ∃ x₀ : K, hR.IsStronglyAccessibleAt S x₀ :=
  Iff.rfl

/-- Strong accessibility at `x₀` entails `G`-invariance. -/
theorem IsStronglyAccessibleAt.isSmulInvariant {hR : IsRudinTriple μ m}
    {S : Submodule ℂ C(K, ℂ)} [FiniteDimensional ℂ S] {x₀ : K}
    (hS : hR.IsStronglyAccessibleAt S x₀) : S.IsSmulInvariant G :=
  hS.1

/-- Strong accessibility entails `G`-invariance. -/
theorem IsStronglyAccessible.isSmulInvariant {hR : IsRudinTriple μ m}
    {S : Submodule ℂ C(K, ℂ)} [FiniteDimensional ℂ S] (hS : hR.IsStronglyAccessible S) :
    S.IsSmulInvariant G :=
  let ⟨_, hx₀⟩ := hS
  hx₀.1

/-- Continuity of the kernel-section map `x ↦ hR.reproducingKernelSection S x`. -/
private theorem continuous_reproducingKernelSection (hR : IsRudinTriple μ m)
    (S : Submodule ℂ C(K, ℂ)) [FiniteDimensional ℂ S] :
    Continuous (fun x : K ↦ hR.reproducingKernelSection S x) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hfun : (Function.uncurry fun x y : K ↦ hR.reproducingKernelSection S x y) =
      hR.reproducingKernel S := by
    funext ⟨x, y⟩; exact hR.reproducingKernelSection_apply S x y
  rw [hfun]
  exact (hR.reproducingKernel S).continuous

/-- Equivariance of reproducing kernel sections: shifting the basepoint `x` by `g` equals
precomposing the section by `g⁻¹`. -/
theorem reproducingKernelSection_smul (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (hS : S.IsSmulInvariant G) (g : G) (x : K) :
    hR.reproducingKernelSection S (g • x) =
      ContinuousMap.compSmulCLM g⁻¹ (hR.reproducingKernelSection S x) := by
  ext y
  rw [ContinuousMap.compSmulCLM_apply, hR.reproducingKernelSection_apply,
    hR.reproducingKernelSection_apply, ← hR.reproducingKernel_smul S hS g x (g⁻¹ • y),
    smul_inv_smul]

/-- **Bochner-integral reproducing formula.** For every finite-dimensional subspace `S ⊆ C(K, ℂ)`
and `f : C(K, ℂ)`, `hR.orthoProjCLM S f` equals the `S`-valued Bochner integral
`∫ x, f x • k_S(x, ·) ∂μ`. -/
theorem orthoProjCLM_eq_integral_reproducingKernelSection (hR : IsRudinTriple μ m)
    (S : Submodule ℂ C(K, ℂ)) [FiniteDimensional ℂ S] (f : C(K, ℂ)) :
    hR.orthoProjCLM S f =
      ∫ x, f x • (⟨hR.reproducingKernelSection S x, hR.reproducingKernel_mem S x⟩ : S) ∂μ := by
  have _ : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  let F : K → S :=
    fun x ↦ f x • ⟨hR.reproducingKernelSection S x, hR.reproducingKernel_mem S x⟩
  have hF_cont : Continuous F :=
    f.continuous.smul (Continuous.subtype_mk (hR.continuous_reproducingKernelSection S) _)
  have hF_int : Integrable F μ := integrable_continuous_compact hF_cont
  apply Subtype.ext
  ext ζ
  let ev : S →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun s ↦ s.val ζ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun s ↦ by rw [one_mul]; exact s.val.norm_coe_le_norm ζ
  have hev : (∫ x, F x ∂μ).val ζ = ∫ x, ev (F x) ∂μ :=
    (ContinuousLinearMap.integral_comp_comm ev hF_int).symm
  rw [hev, hR.orthoProjCLM_apply_eq_integral S f ζ]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hevF : ev (F x) = f x * hR.reproducingKernel S (x, ζ) := by
    change f x * hR.reproducingKernelSection S x ζ = _
    rw [hR.reproducingKernelSection_apply]
  rw [hevF, ← hR.reproducingKernel_conj_symm S x ζ]

/-- **Orthogonality characterization of `hR.orthoProjCLM S`.** An element `u : S` equals
`hR.orthoProjCLM S f` if and only if the residual `f - u` is `L²(μ)`-orthogonal to `S`. -/
theorem orthoProjCLM_eq_iff (hR : IsRudinTriple μ m) (S : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ S] (f : C(K, ℂ)) (u : S) :
    hR.orthoProjCLM S f = u ↔ ∀ s ∈ S, ∫ x, star (s x) * (f x - u.val x) ∂μ = 0 := by
  constructor
  · rintro rfl s hs
    exact hR.orthoProjCLM_orthogonal S f hs
  · intro hu
    let d : C(K, ℂ) := (hR.orthoProjCLM S f).val - u.val
    have hd_mem : d ∈ S := S.sub_mem (hR.orthoProjCLM S f).property u.property
    have h1 : ∫ x, star (d x) * (f x - u.val x) ∂μ = 0 := hu d hd_mem
    have h2 : ∫ x, star (d x) * (f x - (hR.orthoProjCLM S f).val x) ∂μ = 0 :=
      hR.orthoProjCLM_orthogonal S f hd_mem
    have hint1 : Integrable (fun x : K ↦ star (d x) * (f x - u.val x)) μ :=
      integrable_continuous_compact (by fun_prop)
    have hint2 : Integrable (fun x : K ↦ star (d x) * (f x - (hR.orthoProjCLM S f).val x)) μ :=
      integrable_continuous_compact (by fun_prop)
    have hzero : ∫ x, ((‖d x‖ ^ 2 : ℝ) : ℂ) ∂μ = 0 := by
      have hpt : (fun x : K ↦ ((‖d x‖ ^ 2 : ℝ) : ℂ)) =
          fun x : K ↦ star (d x) * (f x - u.val x) -
            star (d x) * (f x - (hR.orthoProjCLM S f).val x) := funext fun x ↦ by
        have hsq : ((‖d x‖ ^ 2 : ℝ) : ℂ) = star (d x) * d x := by
          rw [RCLike.star_def, mul_comm, RCLike.mul_conj]; norm_cast
        rw [hsq]
        simp only [d, sub_apply]
        ring
      rw [hpt, integral_sub hint1 hint2, h1, h2, sub_zero]
    rw [integral_complex_ofReal] at hzero
    have hd0 : d = 0 := hR.eq_zero_of_integral_norm_sq_eq_zero (Complex.ofReal_injective hzero)
    exact Subtype.ext (sub_eq_zero.1 hd0)

/-- **Equivariant operators into a strongly accessible subspace are scalar multiples of `π_S`.**
For finite-dimensional `G`-invariant subspaces `H, S ⊆ C(K, ℂ)` with `S` strongly accessible, every
`G`-equivariant continuous linear operator `T : H →L[ℂ] S` satisfies `T h = γ • hR.orthoProjCLM S h`
for a single scalar `γ : ℂ`. -/
theorem equivariant_eq_smul_orthoProj_of_isStronglyAccessible (hR : IsRudinTriple μ m)
    {H S : Submodule ℂ C(K, ℂ)} [FiniteDimensional ℂ H] [FiniteDimensional ℂ S]
    (hH : H.IsSmulInvariant G) (hS_acc : hR.IsStronglyAccessible S)
    (T : H →L[ℂ] S)
    (hT : ∀ (g : G) (h : H),
      (T ⟨ContinuousMap.compSmulCLM g h.val, hH.compSmul_mem g h.property⟩).val =
        ContinuousMap.compSmulCLM g (T h).val) :
    ∃ γ : ℂ, ∀ h : H, T h = γ • hR.orthoProjCLM S h.val := by
  have _ : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have _ : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  obtain ⟨x₀, hS_inv, hS_stab⟩ := hS_acc
  let kH0 : H := ⟨hR.reproducingKernelSection H x₀, hR.reproducingKernel_mem H x₀⟩
  let kS0 : S := ⟨hR.reproducingKernelSection S x₀, hR.reproducingKernel_mem S x₀⟩
  have hT_stab : ∀ g : G, g • x₀ = x₀ → ContinuousMap.compSmulCLM g (T kH0).val = (T kH0).val := by
    intro g hg
    have hg_inv : g⁻¹ • x₀ = x₀ := by rw [← hg, inv_smul_smul]; rw [hg]
    have hkH_fix : ContinuousMap.compSmulCLM g kH0.val = kH0.val := by
      have hshift := hR.reproducingKernelSection_smul H hH g⁻¹ x₀
      rw [inv_inv, hg_inv] at hshift
      exact hshift.symm
    rw [← hT g kH0]
    exact congrArg (fun u : H ↦ (T u).val) (Subtype.ext hkH_fix)
  obtain ⟨γ, hγ⟩ := hS_stab (T kH0).val (T kH0).property hT_stab
  have hTkH0 : T kH0 = γ • kS0 := Subtype.ext hγ
  have hT_sub : ∀ (g : G) (h : H), T (hH.compSmulCLM g h) = hS_inv.compSmulCLM g (T h) :=
    fun g h ↦ Subtype.ext (hT g h)
  refine ⟨γ, fun h ↦ ?_⟩
  have hFH_cont : Continuous (fun x : K ↦
      h.val x • (⟨hR.reproducingKernelSection H x, hR.reproducingKernel_mem H x⟩ : H)) :=
    h.val.continuous.smul (Continuous.subtype_mk (hR.continuous_reproducingKernelSection H) _)
  have hFS_cont : Continuous (fun x : K ↦
      h.val x • (⟨hR.reproducingKernelSection S x, hR.reproducingKernel_mem S x⟩ : S)) :=
    h.val.continuous.smul (Continuous.subtype_mk (hR.continuous_reproducingKernelSection S) _)
  let FH : C(K, H) := ⟨_, hFH_cont⟩
  let FS : C(K, S) := ⟨_, hFS_cont⟩
  have hFH_g : ∀ g : G, FH (g • x₀) = h.val (g • x₀) • hH.compSmulCLM g⁻¹ kH0 := fun g ↦ by
    apply Subtype.ext
    change h.val (g • x₀) • hR.reproducingKernelSection H (g • x₀) =
      h.val (g • x₀) • ContinuousMap.compSmulCLM g⁻¹ (hR.reproducingKernelSection H x₀)
    rw [hR.reproducingKernelSection_smul H hH g x₀]
  have hFS_g : ∀ g : G, FS (g • x₀) = h.val (g • x₀) • hS_inv.compSmulCLM g⁻¹ kS0 := fun g ↦ by
    apply Subtype.ext
    change h.val (g • x₀) • hR.reproducingKernelSection S (g • x₀) =
      h.val (g • x₀) • ContinuousMap.compSmulCLM g⁻¹ (hR.reproducingKernelSection S x₀)
    rw [hR.reproducingKernelSection_smul S hS_inv g x₀]
  have hFH_int : Integrable (fun g : G ↦ FH (g • x₀)) m :=
    integrable_continuous_compact
      (FH.continuous.comp (continuous_smul.comp (continuous_id.prodMk continuous_const)))
  calc T h
      = T (hR.orthoProjCLM H h.val) := by rw [hR.orthoProjCLM_apply_mem H h]
    _ = T (∫ x, FH x ∂μ) := by
        rw [hR.orthoProjCLM_eq_integral_reproducingKernelSection H h.val]; rfl
    _ = T (∫ g, FH (g • x₀) ∂m) := by rw [hR.integral_eq_integral_haar_banach FH x₀]
    _ = ∫ g, T (FH (g • x₀)) ∂m := (ContinuousLinearMap.integral_comp_comm T hFH_int).symm
    _ = ∫ g, γ • FS (g • x₀) ∂m := by
        refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
        dsimp only
        rw [hFH_g g, T.map_smul, hT_sub g⁻¹ kH0, hTkH0, (hS_inv.compSmulCLM g⁻¹).map_smul,
          hFS_g g, smul_comm]
    _ = γ • ∫ g, FS (g • x₀) ∂m := MeasureTheory.integral_smul γ _
    _ = γ • ∫ x, FS x ∂μ := by rw [← hR.integral_eq_integral_haar_banach FS x₀]
    _ = γ • hR.orthoProjCLM S h.val := by
        rw [hR.orthoProjCLM_eq_integral_reproducingKernelSection S h.val]; rfl

/-- **Equivariant retractions on an orthogonal direct sum with a strongly accessible target.**
If `H, S ⊆ C(K, ℂ)` are finite-dimensional `G`-invariant subspaces, `S` is strongly accessible, and
`H` is `L²(μ)`-orthogonal to `S`, then every `G`-equivariant continuous linear retraction
`Q : ↥(H ⊔ S) →L[ℂ] S` coincides with `hR.orthoProjCLM S` on `H ⊔ S`. -/
theorem equivariant_proj_sup_eq_orthoProj (hR : IsRudinTriple μ m)
    {H S : Submodule ℂ C(K, ℂ)} [FiniteDimensional ℂ H] [FiniteDimensional ℂ S]
    (hH : H.IsSmulInvariant G) (hS_acc : hR.IsStronglyAccessible S)
    (hHS_orth : ∀ h ∈ H, ∀ s ∈ S, ∫ x, star (s x) * h x ∂μ = 0)
    (Q : ↥(H ⊔ S) →L[ℂ] S)
    (hQ_ret : ∀ s : S, Q ⟨s.val, Submodule.mem_sup_right s.property⟩ = s)
    (hQ_eqv : ∀ (g : G) (u : ↥(H ⊔ S)),
      (Q ⟨ContinuousMap.compSmulCLM g u.val,
        (hH.sup hS_acc.isSmulInvariant).compSmul_mem g u.property⟩).val =
        ContinuousMap.compSmulCLM g (Q u).val) :
    ∀ u : ↥(H ⊔ S), Q u = hR.orthoProjCLM S u.val := by
  let ιH : H →L[ℂ] ↥(H ⊔ S) :=
    LinearMap.mkContinuous (Submodule.inclusion le_sup_left) 1 fun _ ↦ by
      rw [one_mul]; exact le_rfl
  let T : H →L[ℂ] S := Q.comp ιH
  have hT_eqv : ∀ (g : G) (h : H),
      (T ⟨ContinuousMap.compSmulCLM g h.val, hH.compSmul_mem g h.property⟩).val =
        ContinuousMap.compSmulCLM g (T h).val := fun g h ↦
    hQ_eqv g ⟨h.val, Submodule.mem_sup_left h.property⟩
  obtain ⟨γ, hγ⟩ :=
    hR.equivariant_eq_smul_orthoProj_of_isStronglyAccessible hH hS_acc T hT_eqv
  have hpiH_zero : ∀ h : H, hR.orthoProjCLM S h.val = 0 := fun h ↦ by
    rw [hR.orthoProjCLM_eq_iff]
    intro s hs
    have hpt : (fun x : K ↦ star (s x) * (h.val x - (0 : S).val x)) =
        fun x : K ↦ star (s x) * h.val x := funext fun x ↦ by simp
    rw [hpt]
    exact hHS_orth h.val h.property s hs
  intro u
  obtain ⟨h, hh, s, hs, hu⟩ := Submodule.mem_sup.1 u.property
  have hu_eq : u = ⟨h, Submodule.mem_sup_left hh⟩ + ⟨s, Submodule.mem_sup_right hs⟩ :=
    Subtype.ext hu.symm
  rw [hu_eq, map_add]
  have hQh : Q ⟨h, Submodule.mem_sup_left hh⟩ = 0 := by
    change T ⟨h, hh⟩ = 0
    rw [hγ ⟨h, hh⟩, hpiH_zero ⟨h, hh⟩, smul_zero]
  rw [hQh, hQ_ret ⟨s, hs⟩, zero_add]
  change (⟨s, hs⟩ : S) = hR.orthoProjCLM S (h + s)
  rw [map_add, hpiH_zero ⟨h, hh⟩, zero_add, hR.orthoProjCLM_apply_mem S ⟨s, hs⟩]

/-- **Strong accessibility implies accessibility.** Every strongly accessible finite-dimensional
subspace of `C(K, ℂ)` on a Rudin triple is accessible. -/
theorem IsStronglyAccessible.isAccessible {hR : IsRudinTriple μ m}
    {S : Submodule ℂ C(K, ℂ)} [FiniteDimensional ℂ S] (hS : hR.IsStronglyAccessible S) :
    hR.IsAccessible S := by
  refine ⟨hS.isSmulInvariant, fun Q hQ_ret hQ_eqv ↦ ?_⟩
  obtain ⟨ℱ, hℱ_mem, hℱ_dense⟩ := hR.exists_dense_invariant_span
  have h_on_F : ∀ M ∈ ℱ, ∀ f ∈ M, Q f = hR.orthoProjCLM S f := by
    intro M hM
    obtain ⟨hM_fd, hM_inv⟩ := hℱ_mem M hM
    let Φ : C(K, ℂ) →L[ℂ] C(K, ℂ) :=
      ContinuousLinearMap.id ℂ C(K, ℂ) - S.subtypeL.comp (hR.orthoProjCLM S)
    let H : Submodule ℂ C(K, ℂ) := M.map Φ.toLinearMap
    have _ : FiniteDimensional ℂ H := Module.Finite.map M Φ.toLinearMap
    have hH_inv : H.IsSmulInvariant G := by
      rw [Submodule.isSmulInvariant_iff]
      rintro g _ ⟨f, hf, rfl⟩
      refine ⟨ContinuousMap.compSmulCLM g f, hM_inv.compSmul_mem g hf, ?_⟩
      change ContinuousMap.compSmulCLM g f -
          (hR.orthoProjCLM S (ContinuousMap.compSmulCLM g f)).val =
        ContinuousMap.compSmulCLM g (f - (hR.orthoProjCLM S f).val)
      rw [map_sub, hR.orthoProjCLM_compSmul S hS.isSmulInvariant g f]
    have hHS_orth : ∀ h ∈ H, ∀ s ∈ S, ∫ x, star (s x) * h x ∂μ = 0 := by
      rintro _ ⟨f, _, rfl⟩ s hs
      exact hR.orthoProjCLM_orthogonal S f hs
    let Q_HS : ↥(H ⊔ S) →L[ℂ] S := Q.comp (H ⊔ S).subtypeL
    have hQ_HS := hR.equivariant_proj_sup_eq_orthoProj hH_inv hS hHS_orth Q_HS
      (fun s ↦ hQ_ret s) (fun g u ↦ hQ_eqv g u.val)
    intro f hf
    have hf_mem : f ∈ H ⊔ S :=
      Submodule.mem_sup.2 ⟨Φ f, ⟨f, hf, rfl⟩, (hR.orthoProjCLM S f).val,
        (hR.orthoProjCLM S f).property, sub_add_cancel f _⟩
    exact hQ_HS ⟨f, hf_mem⟩
  have hsub : ((sSup ℱ : Submodule ℂ C(K, ℂ)) : Set C(K, ℂ)) ⊆
      {f : C(K, ℂ) | Q f = hR.orthoProjCLM S f} := by
    have hle : (sSup ℱ : Submodule ℂ C(K, ℂ)) ≤
        LinearMap.eqLocus Q.toLinearMap (hR.orthoProjCLM S).toLinearMap :=
      sSup_le fun M hM f hf ↦ h_on_F M hM f hf
    intro f hf
    exact hle hf
  have hclosed : IsClosed {f : C(K, ℂ) | Q f = hR.orthoProjCLM S f} :=
    isClosed_eq Q.continuous (hR.orthoProjCLM S).continuous
  ext1 f
  exact hclosed.closure_subset (closure_mono hsub (hℱ_dense f))

end StrongAccessibility

/-! ### Part 4: Stability under finite orthogonal sums and conjugation -/

section Stability

variable {K G : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G K] [ContinuousSMul G K]
  {μ : Measure K} [IsProbabilityMeasure μ]
  {m : Measure G} [IsProbabilityMeasure m] [m.IsMulLeftInvariant]

private theorem orthoProjCLM_congr (hR : IsRudinTriple μ m) {S T : Submodule ℂ C(K, ℂ)}
    [FiniteDimensional ℂ S] [FiniteDimensional ℂ T] (hST : S = T) (f : C(K, ℂ)) :
    (hR.orthoProjCLM S f).val = (hR.orthoProjCLM T f).val := by
  subst hST; rfl

private theorem reproducingKernel_congr (hR : IsRudinTriple μ m) {S T : Submodule ℂ C(K, ℂ)}
    [FiniteDimensional ℂ S] [FiniteDimensional ℂ T] (hST : S = T) (p : K × K) :
    hR.reproducingKernel S p = hR.reproducingKernel T p := by
  subst hST; rfl

private theorem isAccessible_congr (hR : IsRudinTriple μ m) {S T : Submodule ℂ C(K, ℂ)}
    [FiniteDimensional ℂ S] [FiniteDimensional ℂ T] (hST : S = T) (h : hR.IsAccessible S) :
    hR.IsAccessible T := by
  subst hST; exact h

private theorem isStronglyAccessible_congr (hR : IsRudinTriple μ m) {S T : Submodule ℂ C(K, ℂ)}
    [FiniteDimensional ℂ S] [FiniteDimensional ℂ T] (hST : S = T)
    (h : hR.IsStronglyAccessible S) : hR.IsStronglyAccessible T := by
  subst hST; exact h

/-- **Additivity of `hR.orthoProjCLM` on finite orthogonal sums (`biSup` form).** For any finite
pairwise `L²(μ)`-orthogonal family `(S i)_{i ∈ s}` of finite-dimensional subspaces of `C(K, ℂ)`,
the orthogonal projection onto `⨆ i ∈ s, S i` is the sum of the orthogonal projections onto
`S i`. -/
theorem orthoProjCLM_biSup_orthogonal (hR : IsRudinTriple μ m) {ι : Type*} (s : Finset ι)
    (S : ι → Submodule ℂ C(K, ℂ)) [∀ i, FiniteDimensional ℂ (S i)]
    (h_orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j,
      ∫ x, star (u x) * v x ∂μ = 0)
    (f : C(K, ℂ)) :
    (hR.orthoProjCLM (⨆ i ∈ s, S i) f).val = ∑ i ∈ s, (hR.orthoProjCLM (S i) f).val := by
  classical
  let M : Submodule ℂ C(K, ℂ) := ⨆ i ∈ s, S i
  let u : C(K, ℂ) := ∑ i ∈ s, (hR.orthoProjCLM (S i) f).val
  have hu_mem : u ∈ M := M.sum_mem fun i hi ↦ le_biSup S hi (hR.orthoProjCLM (S i) f).property
  have heq : hR.orthoProjCLM M f = ⟨u, hu_mem⟩ := by
    rw [hR.orthoProjCLM_eq_iff]
    let orthSub : Submodule ℂ C(K, ℂ) :=
      { carrier := {w : C(K, ℂ) | ∫ x, star (w x) * (f x - u x) ∂μ = 0}
        add_mem' := fun {w₁ w₂} hw₁ hw₂ ↦ by
          change ∫ x, star (w₁ x + w₂ x) * (f x - u x) ∂μ = 0
          have hpt : (fun x : K ↦ star (w₁ x + w₂ x) * (f x - u x)) =
              fun x : K ↦ star (w₁ x) * (f x - u x) + star (w₂ x) * (f x - u x) :=
            funext fun x ↦ by rw [star_add, add_mul]
          rw [hpt, integral_add (integrable_continuous_compact (by fun_prop))
            (integrable_continuous_compact (by fun_prop)), hw₁, hw₂, add_zero]
        zero_mem' := by simp
        smul_mem' := fun c w hw ↦ by
          change ∫ x, star (c * w x) * (f x - u x) ∂μ = 0
          have hpt : (fun x : K ↦ star (c * w x) * (f x - u x)) =
              fun x : K ↦ star c * (star (w x) * (f x - u x)) :=
            funext fun x ↦ by rw [star_mul, mul_comm (star (w x)), mul_assoc]
          rw [hpt, integral_const_mul, hw, mul_zero] }
    have hle : M ≤ orthSub := iSup₂_le fun j hj w hw ↦ by
      change ∫ x, star (w x) * (f x - u x) ∂μ = 0
      have hsplit : ∀ x : K, star (w x) * (f x - u x) =
          star (w x) * (f x - (hR.orthoProjCLM (S j) f).val x) -
            ∑ i ∈ s.erase j, star (w x) * (hR.orthoProjCLM (S i) f).val x := fun x ↦ by
        have hux : u x = (hR.orthoProjCLM (S j) f).val x +
            ∑ i ∈ s.erase j, (hR.orthoProjCLM (S i) f).val x := by
          dsimp only [u]
          rw [FunLike.coe_sum, Finset.sum_apply, ← Finset.add_sum_erase _ _ hj]
        rw [hux, ← Finset.mul_sum]
        ring
      simp_rw [hsplit]
      have hint_j : Integrable
          (fun x : K ↦ star (w x) * (f x - (hR.orthoProjCLM (S j) f).val x)) μ :=
        integrable_continuous_compact (by fun_prop)
      have hint_i : ∀ i ∈ s.erase j,
          Integrable (fun x : K ↦ star (w x) * (hR.orthoProjCLM (S i) f).val x) μ :=
        fun i _ ↦ integrable_continuous_compact (by fun_prop)
      rw [integral_sub hint_j (integrable_finsetSum _ hint_i),
        hR.orthoProjCLM_orthogonal (S j) f hw, integral_finsetSum _ hint_i,
        Finset.sum_eq_zero fun i hi ↦
          h_orth j hj i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi).symm
            w hw _ (hR.orthoProjCLM (S i) f).property,
        sub_zero]
    intro w hw
    exact hle hw
  exact congrArg Subtype.val heq

/-- **Additivity of reproducing kernels on finite orthogonal sums (`biSup` form).** -/
theorem reproducingKernel_biSup_orthogonal (hR : IsRudinTriple μ m) {ι : Type*} (s : Finset ι)
    (S : ι → Submodule ℂ C(K, ℂ)) [∀ i, FiniteDimensional ℂ (S i)]
    (h_orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j,
      ∫ x, star (u x) * v x ∂μ = 0)
    (x y : K) :
    hR.reproducingKernel (⨆ i ∈ s, S i) (x, y) = ∑ i ∈ s, hR.reproducingKernel (S i) (x, y) := by
  let k : C(K × K, ℂ) := ∑ i ∈ s, hR.reproducingKernel (S i)
  have hk : k = hR.reproducingKernel (⨆ i ∈ s, S i) := by
    refine hR.reproducingKernel_unique (⨆ i ∈ s, S i) fun f z ↦ ?_
    rw [hR.orthoProjCLM_biSup_orthogonal s S h_orth f, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [hR.orthoProjCLM_apply_eq_integral]
    rw [← integral_finsetSum s fun i _ ↦ integrable_continuous_compact (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only [k]
    rw [FunLike.coe_sum, Finset.sum_apply, star_sum, Finset.mul_sum]
  simpa [k, FunLike.coe_sum] using congrArg (fun g : C(K × K, ℂ) ↦ g (x, y)) hk.symm

/-- **Stability of accessibility under finite orthogonal sums (`biSup` form).** Every finite
pairwise `L²(μ)`-orthogonal supremum `⨆ i ∈ s, S i` of accessible subspaces is accessible. -/
theorem isAccessible_biSup_orthogonal (hR : IsRudinTriple μ m) {ι : Type*} (s : Finset ι)
    (S : ι → Submodule ℂ C(K, ℂ)) [∀ i, FiniteDimensional ℂ (S i)]
    (h_acc : ∀ i ∈ s, hR.IsAccessible (S i))
    (h_orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j,
      ∫ x, star (u x) * v x ∂μ = 0) :
    hR.IsAccessible (⨆ i ∈ s, S i) := by
  let M : Submodule ℂ C(K, ℂ) := ⨆ i ∈ s, S i
  refine ⟨Submodule.IsSmulInvariant.biSup fun i hi ↦ (h_acc i hi).isSmulInvariant,
    fun Q hQ_ret hQ_eqv ↦ ?_⟩
  have hcomp : ∀ i ∈ s, (hR.orthoProjCLM (S i)).comp (M.subtypeL.comp Q) = hR.orthoProjCLM (S i) :=
    fun i hi ↦ (h_acc i hi).eq_orthoProjCLM
      (fun v ↦ by
        change hR.orthoProjCLM (S i) (Q v.val).val = v
        have hv : Q v.val = ⟨v.val, le_biSup S hi v.property⟩ :=
            hQ_ret ⟨v.val, le_biSup S hi v.property⟩
        rw [hv, hR.orthoProjCLM_apply_mem (S i) v])
      (fun g f ↦ by
        change (hR.orthoProjCLM (S i) (Q (ContinuousMap.compSmulCLM g f)).val).val =
          ContinuousMap.compSmulCLM g (hR.orthoProjCLM (S i) (Q f).val).val
        rw [hQ_eqv g f, hR.orthoProjCLM_compSmul (S i) (h_acc i hi).isSmulInvariant g (Q f).val])
  ext1 f
  apply Subtype.ext
  have hQ_eq : (Q f).val = (hR.orthoProjCLM M (Q f).val).val :=
    congrArg Subtype.val (hR.orthoProjCLM_apply_mem M (Q f)).symm
  rw [hQ_eq, hR.orthoProjCLM_biSup_orthogonal s S h_orth (Q f).val,
    hR.orthoProjCLM_biSup_orthogonal s S h_orth f]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact congrArg Subtype.val (DFunLike.congr_fun (hcomp i hi) f)

/-- **Additivity of `hR.orthoProjCLM` on `Fintype`-indexed orthogonal sums.** -/
theorem orthoProjCLM_iSup_orthogonal (hR : IsRudinTriple μ m) {ι : Type*} [Fintype ι]
    (S : ι → Submodule ℂ C(K, ℂ)) [∀ i, FiniteDimensional ℂ (S i)]
    (h_orth : ∀ i j : ι, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j, ∫ x, star (u x) * v x ∂μ = 0)
    (f : C(K, ℂ)) :
    (hR.orthoProjCLM (⨆ i, S i) f).val = ∑ i : ι, (hR.orthoProjCLM (S i) f).val := by
  have heq : (⨆ i ∈ (Finset.univ : Finset ι), S i) = ⨆ i, S i := by simp
  rw [← hR.orthoProjCLM_congr heq f]
  exact hR.orthoProjCLM_biSup_orthogonal Finset.univ S (fun i _ j _ hij ↦ h_orth i j hij) f

/-- **Additivity of reproducing kernels on `Fintype`-indexed orthogonal sums.** -/
theorem reproducingKernel_iSup_orthogonal (hR : IsRudinTriple μ m) {ι : Type*} [Fintype ι]
    (S : ι → Submodule ℂ C(K, ℂ)) [∀ i, FiniteDimensional ℂ (S i)]
    (h_orth : ∀ i j : ι, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j, ∫ x, star (u x) * v x ∂μ = 0)
    (x y : K) :
    hR.reproducingKernel (⨆ i, S i) (x, y) = ∑ i : ι, hR.reproducingKernel (S i) (x, y) := by
  have heq : (⨆ i ∈ (Finset.univ : Finset ι), S i) = ⨆ i, S i := by simp
  rw [← hR.reproducingKernel_congr heq (x, y)]
  exact hR.reproducingKernel_biSup_orthogonal Finset.univ S (fun i _ j _ hij ↦ h_orth i j hij) x y

/-- **Stability of accessibility under finite indexed orthogonal sums.** -/
theorem isAccessible_iSup_orthogonal (hR : IsRudinTriple μ m) {ι : Type*} [Finite ι]
    (S : ι → Submodule ℂ C(K, ℂ)) [∀ i, FiniteDimensional ℂ (S i)]
    (h_acc : ∀ i : ι, hR.IsAccessible (S i))
    (h_orth : ∀ i j : ι, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j, ∫ x, star (u x) * v x ∂μ = 0) :
    hR.IsAccessible (⨆ i, S i) := by
  have _ := Fintype.ofFinite ι
  have heq : (⨆ i ∈ (Finset.univ : Finset ι), S i) = ⨆ i, S i := by simp
  exact hR.isAccessible_congr heq <|
    hR.isAccessible_biSup_orthogonal Finset.univ S (fun i _ ↦ h_acc i)
      (fun i _ j _ hij ↦ h_orth i j hij)

/-- **Additivity of `hR.orthoProjCLM` on binary orthogonal sums.** -/
theorem orthoProjCLM_sup_orthogonal (hR : IsRudinTriple μ m)
    {S₁ S₂ : Submodule ℂ C(K, ℂ)} [FiniteDimensional ℂ S₁] [FiniteDimensional ℂ S₂]
    (h_orth : ∀ u ∈ S₁, ∀ v ∈ S₂, ∫ x, star (u x) * v x ∂μ = 0) (f : C(K, ℂ)) :
    (hR.orthoProjCLM (S₁ ⊔ S₂) f).val =
      (hR.orthoProjCLM S₁ f).val + (hR.orthoProjCLM S₂ f).val := by
  let S : Bool → Submodule ℂ C(K, ℂ) := fun b ↦ if b then S₁ else S₂
  have _ : ∀ b : Bool, FiniteDimensional ℂ (S b) := fun b ↦ by
    cases b <;> dsimp [S] <;> infer_instance
  have hsup : (⨆ b : Bool, S b) = S₁ ⊔ S₂ := iSup_bool_eq
  have horth' : ∀ a b : Bool, a ≠ b → ∀ u ∈ S a, ∀ v ∈ S b, ∫ x, star (u x) * v x ∂μ = 0 := by
    rintro ⟨⟩ ⟨⟩ hab u hu v hv
    · exact absurd rfl hab
    · exact integral_star_mul_symm (h_orth v hv u hu)
    · exact h_orth u hu v hv
    · exact absurd rfl hab
  rw [← hR.orthoProjCLM_congr hsup f, hR.orthoProjCLM_iSup_orthogonal S horth' f, Fintype.sum_bool]
  rfl

/-- **Additivity of reproducing kernels on binary orthogonal sums.** -/
theorem reproducingKernel_sup_orthogonal (hR : IsRudinTriple μ m)
    {S₁ S₂ : Submodule ℂ C(K, ℂ)} [FiniteDimensional ℂ S₁] [FiniteDimensional ℂ S₂]
    (h_orth : ∀ u ∈ S₁, ∀ v ∈ S₂, ∫ x, star (u x) * v x ∂μ = 0) (x y : K) :
    hR.reproducingKernel (S₁ ⊔ S₂) (x, y) =
      hR.reproducingKernel S₁ (x, y) + hR.reproducingKernel S₂ (x, y) := by
  let S : Bool → Submodule ℂ C(K, ℂ) := fun b ↦ if b then S₁ else S₂
  have _ : ∀ b : Bool, FiniteDimensional ℂ (S b) := fun b ↦ by
    cases b <;> dsimp [S] <;> infer_instance
  have hsup : (⨆ b : Bool, S b) = S₁ ⊔ S₂ := iSup_bool_eq
  have horth' : ∀ a b : Bool, a ≠ b → ∀ u ∈ S a, ∀ v ∈ S b, ∫ x, star (u x) * v x ∂μ = 0 := by
    rintro ⟨⟩ ⟨⟩ hab u hu v hv
    · exact absurd rfl hab
    · exact integral_star_mul_symm (h_orth v hv u hu)
    · exact h_orth u hu v hv
    · exact absurd rfl hab
  rw [← hR.reproducingKernel_congr hsup (x, y),
    hR.reproducingKernel_iSup_orthogonal S horth' x y, Fintype.sum_bool]
  rfl

/-- **Stability of accessibility under binary orthogonal sums.** -/
theorem isAccessible_sup_orthogonal (hR : IsRudinTriple μ m)
    {S₁ S₂ : Submodule ℂ C(K, ℂ)} [FiniteDimensional ℂ S₁] [FiniteDimensional ℂ S₂]
    (h₁ : hR.IsAccessible S₁) (h₂ : hR.IsAccessible S₂)
    (h_orth : ∀ u ∈ S₁, ∀ v ∈ S₂, ∫ x, star (u x) * v x ∂μ = 0) :
    hR.IsAccessible (S₁ ⊔ S₂) := by
  let S : Bool → Submodule ℂ C(K, ℂ) := fun b ↦ if b then S₁ else S₂
  have _ : ∀ b : Bool, FiniteDimensional ℂ (S b) := fun b ↦ by
    cases b <;> dsimp [S] <;> infer_instance
  have hsup : (⨆ b : Bool, S b) = S₁ ⊔ S₂ := iSup_bool_eq
  have hacc' : ∀ b : Bool, hR.IsAccessible (S b) := fun b ↦ by cases b <;> assumption
  have horth' : ∀ a b : Bool, a ≠ b → ∀ u ∈ S a, ∀ v ∈ S b, ∫ x, star (u x) * v x ∂μ = 0 := by
    rintro ⟨⟩ ⟨⟩ hab u hu v hv
    · exact absurd rfl hab
    · exact integral_star_mul_symm (h_orth v hv u hu)
    · exact h_orth u hu v hv
    · exact absurd rfl hab
  exact hR.isAccessible_congr hsup (hR.isAccessible_iSup_orthogonal S hacc' horth')

/-- **Projection constant of a binary orthogonal sum of accessible subspaces.** -/
theorem projectionConstant_sup_orthogonal (hR : IsRudinTriple μ m)
    {S₁ S₂ : Submodule ℂ C(K, ℂ)} [FiniteDimensional ℂ S₁] [FiniteDimensional ℂ S₂]
    (h₁ : hR.IsAccessible S₁) (h₂ : hR.IsAccessible S₂)
    (h_orth : ∀ u ∈ S₁, ∀ v ∈ S₂, ∫ x, star (u x) * v x ∂μ = 0) (x : K) :
    (NormedSpace.projectionConstant ℂ ↥(S₁ ⊔ S₂)).toReal =
      ∫ y, ‖hR.reproducingKernel S₁ (x, y) + hR.reproducingKernel S₂ (x, y)‖ ∂μ := by
  rw [hR.projectionConstant_toReal_eq_integral_of_isAccessible
    (hR.isAccessible_sup_orthogonal h₁ h₂ h_orth) x]
  simp_rw [hR.reproducingKernel_sup_orthogonal h_orth]

/-- **Orthogonal projection onto a conjugate subspace.** For every finite-dimensional subspace
`S ⊆ C(K, ℂ)` and `f : C(K, ℂ)`, `(π_{S̄} f) = star (π_S (star f))`. -/
theorem orthoProjCLM_conjSubmodule (hR : IsRudinTriple μ m)
    (S : Submodule ℂ C(K, ℂ)) [FiniteDimensional ℂ S] (f : C(K, ℂ)) :
    (hR.orthoProjCLM S.conjSubmodule f).val = star (hR.orthoProjCLM S (star f)).val := by
  let u : S.conjSubmodule := ⟨star (hR.orthoProjCLM S (star f)).val, by simp⟩
  have heq : hR.orthoProjCLM S.conjSubmodule f = u := by
    rw [hR.orthoProjCLM_eq_iff]
    intro s hs
    have h0 := hR.orthoProjCLM_orthogonal S (star f) hs
    have hpt : (fun x : K ↦ star (s x) * (f x - u.val x)) =
        fun x : K ↦ conj (star ((star s) x) * ((star f) x - (hR.orthoProjCLM S (star f)).val x)) :=
      funext fun x ↦ by
        change star (s x) * (f x - star ((hR.orthoProjCLM S (star f)).val x)) =
          conj (star (star (s x)) * (star (f x) - (hR.orthoProjCLM S (star f)).val x))
        rw [star_star, map_mul, map_sub, RCLike.star_def, starRingEnd_self_apply]
    rw [hpt, integral_conj, h0, map_zero]
  exact congrArg Subtype.val heq

/-- **Reproducing kernel of a conjugate subspace.** For every finite-dimensional subspace
`S ⊆ C(K, ℂ)` and all `x, y : K`,
`hR.reproducingKernel S.conjSubmodule (x, y) = star (hR.reproducingKernel S (x, y))`. -/
theorem reproducingKernel_conjSubmodule (hR : IsRudinTriple μ m)
    (S : Submodule ℂ C(K, ℂ)) [FiniteDimensional ℂ S] (x y : K) :
    hR.reproducingKernel S.conjSubmodule (x, y) = star (hR.reproducingKernel S (x, y)) := by
  have hk : star (hR.reproducingKernel S) = hR.reproducingKernel S.conjSubmodule := by
    refine hR.reproducingKernel_unique S.conjSubmodule fun f z ↦ ?_
    rw [hR.orthoProjCLM_conjSubmodule S f]
    change star ((hR.orthoProjCLM S (star f)).val z) = _
    rw [hR.orthoProjCLM_apply_eq_integral S (star f) z, RCLike.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    change conj (star (f w) * star (hR.reproducingKernel S (z, w))) =
      f w * star (star (hR.reproducingKernel S (z, w)))
    rw [map_mul, RCLike.star_def, starRingEnd_self_apply, starRingEnd_self_apply]
  exact congrArg (fun g : C(K × K, ℂ) ↦ g (x, y)) hk.symm

/-- **Stability of accessibility under conjugation.** If `S ⊆ C(K, ℂ)` is accessible, then its
pointwise complex conjugate subspace `S.conjSubmodule` is accessible. -/
theorem isAccessible_conjSubmodule (hR : IsRudinTriple μ m)
    {S : Submodule ℂ C(K, ℂ)} [FiniteDimensional ℂ S] (hAcc : hR.IsAccessible S) :
    hR.IsAccessible S.conjSubmodule := by
  refine ⟨hAcc.isSmulInvariant.conjSubmodule, fun Q hQ_ret hQ_eqv ↦ ?_⟩
  let Q' : C(K, ℂ) →L[ℂ] S :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨star (Q (star f)).val, (Q (star f)).property⟩
        map_add' := fun f₁ f₂ ↦ Subtype.ext (by simp [star_add])
        map_smul' := fun c f ↦ Subtype.ext (by simp [star_smul]) }
      ‖Q‖ fun f ↦ by
        change ‖star (Q (star f)).val‖ ≤ ‖Q‖ * ‖f‖
        have hnorm_star : ∀ g : C(K, ℂ), ‖star g‖ = ‖g‖ := fun g ↦ by
          refine le_antisymm ?_ ?_
          · rw [ContinuousMap.norm_le _ (norm_nonneg g)]
            intro x
            change ‖star (g x)‖ ≤ ‖g‖
            rw [norm_star]
            exact g.norm_coe_le_norm x
          · rw [ContinuousMap.norm_le _ (norm_nonneg (star g))]
            intro x
            rw [← norm_star]
            exact (star g).norm_coe_le_norm x
        rw [hnorm_star, ← hnorm_star f]
        exact Q.le_opNorm (star f)
  have hQ'_eq : Q' = hR.orthoProjCLM S := hAcc.eq_orthoProjCLM
    (fun s ↦ Subtype.ext <| by
      change star (Q (star s.val)).val = s.val
      have hs : Q (star s.val) = ⟨star s.val, by simp [s.property]⟩ :=
          hQ_ret ⟨star s.val, by simp [s.property]⟩
      rw [hs, star_star])
    (fun g f ↦ by
      change star (Q (star (ContinuousMap.compSmulCLM g f))).val =
        ContinuousMap.compSmulCLM g (star (Q (star f)).val)
      rw [ContinuousMap.star_compSmulCLM, hQ_eqv g (star f), ContinuousMap.star_compSmulCLM])
  ext1 f
  apply Subtype.ext
  rw [hR.orthoProjCLM_conjSubmodule S f]
  have hQf : (Q' (star f)).val = (hR.orthoProjCLM S (star f)).val :=
    congrArg Subtype.val (DFunLike.congr_fun hQ'_eq (star f))
  have hQ'f : (Q' (star f)).val = star (Q f).val := by
    change star (Q (star (star f))).val = star (Q f).val
    rw [star_star]
  rw [← hQf, hQ'f, star_star]

end Stability

/-! ### Part 5: Concrete nontrivial witnesses on `Circle` -/

section CircleWitnesses

/-- The `n`-th continuous character `z ↦ z ^ n` on the unit circle `Circle`. -/
noncomputable def circleChar (n : ℤ) : C(Circle, ℂ) :=
  ⟨fun z ↦ (z : ℂ) ^ n,
    (continuous_subtypeVal).zpow₀ n fun z ↦ Or.inl (Circle.coe_ne_zero z)⟩

/-- Defining formula for `IsRudinTriple.circleChar`. -/
theorem circleChar_def (n : ℤ) :
    (circleChar n : Circle → ℂ) = fun z : Circle ↦ (z : ℂ) ^ n := by
  rfl

@[simp, grind =]
theorem circleChar_apply (n : ℤ) (z : Circle) :
    circleChar n z = (z : ℂ) ^ n := by
  rfl

private theorem circleChar_smul (g : Circle) (n : ℤ) :
    ContinuousMap.compSmulCLM g (circleChar n) = ((g : ℂ) ^ n) • circleChar n := by
  ext z
  rw [ContinuousMap.compSmulCLM_apply]
  change ((g * z : Circle) : ℂ) ^ n = (g : ℂ) ^ n * (z : ℂ) ^ n
  rw [Circle.coe_mul, mul_zpow]

private theorem circle_span_char_isSmulInvariant (n : ℤ) :
    (Submodule.span ℂ ({circleChar n} : Set C(Circle, ℂ))).IsSmulInvariant Circle := by
  rw [Submodule.isSmulInvariant_iff]
  intro g f hf
  rw [Submodule.mem_span_singleton] at hf ⊢
  obtain ⟨c, rfl⟩ := hf
  refine ⟨c * (g : ℂ) ^ n, ?_⟩
  rw [map_smul, circleChar_smul, smul_smul]

private theorem circleChar_mul_star (n : ℤ) (z : Circle) :
    star (circleChar n z) * circleChar n z = 1 := by
  change star ((z : ℂ) ^ n) * (z : ℂ) ^ n = 1
  rw [RCLike.star_def, mul_comm, RCLike.mul_conj]
  have hn : ‖(z : ℂ) ^ n‖ = 1 := by rw [norm_zpow, Circle.norm_coe, one_zpow]
  rw [hn]
  norm_num

/-- **Reproducing kernel of every character space on `Circle`.** For every `n : ℤ`, the
one-dimensional character space `S_n = span ℂ {circleChar n}` on `IsRudinTriple.circle` has
reproducing kernel `k_{S_n}(x, y) = star (x ^ n) * y ^ n`. -/
theorem circle_span_char_reproducingKernel (n : ℤ)
    [FiniteDimensional ℂ (Submodule.span ℂ ({circleChar n} : Set C(Circle, ℂ)))] (x y : Circle) :
    IsRudinTriple.circle.reproducingKernel
      (Submodule.span ℂ ({circleChar n} : Set C(Circle, ℂ))) (x, y) =
      star ((x : ℂ) ^ n) * (y : ℂ) ^ n := by
  let S : Submodule ℂ C(Circle, ℂ) := Submodule.span ℂ ({circleChar n} : Set C(Circle, ℂ))
  let k : C(Circle × Circle, ℂ) :=
    ⟨fun p ↦ star ((p.1 : ℂ) ^ n) * (p.2 : ℂ) ^ n, by
      have hc : Continuous (fun z : Circle ↦ (z : ℂ) ^ n) := (circleChar n).continuous
      exact (continuous_star.comp (hc.comp continuous_fst)).mul (hc.comp continuous_snd)⟩
  have hk : k = IsRudinTriple.circle.reproducingKernel S := by
    refine IsRudinTriple.circle.reproducingKernel_unique S fun f z ↦ ?_
    let c : ℂ := ∫ w, f w * star (circleChar n w) ∂(TauCeti.haarProb Circle)
    let u : S := ⟨c • circleChar n, S.smul_mem c (Submodule.subset_span (Set.mem_singleton _))⟩
    have hproj : IsRudinTriple.circle.orthoProjCLM S f = u := by
      rw [IsRudinTriple.circle.orthoProjCLM_eq_iff]
      intro s hs
      rw [Submodule.mem_span_singleton] at hs
      obtain ⟨a, rfl⟩ := hs
      have hpt : (fun w : Circle ↦ star ((a • circleChar n) w) * (f w - u.val w)) =
          fun w : Circle ↦ star a * (f w * star (circleChar n w) - c) := funext fun w ↦ by
        change star (a * circleChar n w) * (f w - c * circleChar n w) =
          star a * (f w * star (circleChar n w) - c)
        rw [star_mul, mul_comm (star (circleChar n w)), mul_assoc, mul_sub]
        have h1 : star (circleChar n w) * (c * circleChar n w) = c := by
          rw [mul_left_comm, circleChar_mul_star n w, mul_one]
        rw [h1, mul_comm (star (circleChar n w)) (f w)]
      rw [hpt, integral_const_mul,
        integral_sub (integrable_continuous_compact (by fun_prop)) (integrable_const c),
        integral_const]
      simp [c]
    rw [hproj]
    change c * (z : ℂ) ^ n = ∫ w, f w * star (star ((z : ℂ) ^ n) * (w : ℂ) ^ n) ∂_
    have hpt : (fun w : Circle ↦ f w * star (star ((z : ℂ) ^ n) * (w : ℂ) ^ n)) =
        fun w : Circle ↦ (f w * star (circleChar n w)) * (z : ℂ) ^ n := funext fun w ↦ by
      rw [star_mul, star_star]
      change f w * (star ((w : ℂ) ^ n) * (z : ℂ) ^ n) = f w * star ((w : ℂ) ^ n) * (z : ℂ) ^ n
      ring
    rw [hpt, integral_mul_const]
  exact congrArg (fun g : C(Circle × Circle, ℂ) ↦ g (x, y)) hk.symm

/-- **Every character space on `Circle` is strongly accessible (hence accessible).** -/
theorem circle_span_char_isStronglyAccessible (n : ℤ)
    [FiniteDimensional ℂ (Submodule.span ℂ ({circleChar n} : Set C(Circle, ℂ)))] :
    IsRudinTriple.circle.IsStronglyAccessible
      (Submodule.span ℂ ({circleChar n} : Set C(Circle, ℂ))) := by
  let S : Submodule ℂ C(Circle, ℂ) := Submodule.span ℂ ({circleChar n} : Set C(Circle, ℂ))
  refine ⟨(1 : Circle), circle_span_char_isSmulInvariant n, fun f hf _ ↦ ?_⟩
  rw [Submodule.mem_span_singleton] at hf
  obtain ⟨c, rfl⟩ := hf
  refine ⟨c, ?_⟩
  ext y
  change c * circleChar n y = c * IsRudinTriple.circle.reproducingKernelSection S 1 y
  rw [IsRudinTriple.circle.reproducingKernelSection_apply S 1 y,
    circle_span_char_reproducingKernel n 1 y, circleChar_apply]
  simp

/-- **Concrete 1-dimensional witness on `Circle`.** The character space `S₁ = span ℂ {z ↦ z}` is
strongly accessible, accessible, and has exact absolute projection constant `1`. -/
theorem circle_span_id_witness :
    let e₁ : C(Circle, ℂ) := ⟨fun z ↦ (z : ℂ), continuous_subtypeVal⟩
    let S₁ : Submodule ℂ C(Circle, ℂ) := Submodule.span ℂ ({e₁} : Set C(Circle, ℂ))
    have _ : FiniteDimensional ℂ S₁ := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton e₁)
    IsRudinTriple.circle.IsStronglyAccessible S₁ ∧
      IsRudinTriple.circle.IsAccessible S₁ ∧
      NormedSpace.projectionConstant ℂ S₁ = 1 ∧
      (NormedSpace.projectionConstant ℂ S₁).toReal = 1 := by
  let e₁ : C(Circle, ℂ) := ⟨fun z ↦ (z : ℂ), continuous_subtypeVal⟩
  let S₁ : Submodule ℂ C(Circle, ℂ) := Submodule.span ℂ ({e₁} : Set C(Circle, ℂ))
  have _ : FiniteDimensional ℂ S₁ := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton e₁)
  have he₁ : circleChar 1 = e₁ := by
    ext z; change (z : ℂ) ^ (1 : ℤ) = (z : ℂ); simp
  have hS₁_eq : Submodule.span ℂ ({circleChar 1} : Set C(Circle, ℂ)) = S₁ := by rw [he₁]
  have _ : FiniteDimensional ℂ (Submodule.span ℂ ({circleChar 1} : Set C(Circle, ℂ))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  have hstrong : IsRudinTriple.circle.IsStronglyAccessible S₁ :=
    IsRudinTriple.circle.isStronglyAccessible_congr hS₁_eq
      (circle_span_char_isStronglyAccessible 1)
  have hacc : IsRudinTriple.circle.IsAccessible S₁ := hstrong.isAccessible
  have hk : ∀ x y : Circle, IsRudinTriple.circle.reproducingKernel S₁ (x, y) =
      star (x : ℂ) * (y : ℂ) := fun x y ↦ by
    rw [← IsRudinTriple.circle.reproducingKernel_congr hS₁_eq (x, y),
      circle_span_char_reproducingKernel 1 x y]
    simp
  have hpc : NormedSpace.projectionConstant ℂ S₁ = 1 := by
    rw [IsRudinTriple.circle.projectionConstant_eq_integral_of_isAccessible hacc (1 : Circle)]
    simp_rw [hk, Circle.coe_one, star_one, one_mul, Circle.norm_coe]
    rw [integral_const]
    simp
  refine ⟨hstrong, hacc, hpc, ?_⟩
  rw [hpc, ENNReal.toReal_one]

/-- **Concrete 2-dimensional orthogonal sum witness on `Circle`.** The orthogonal sum
`S₀ ⊔ S₁ = span ℂ {1} ⊔ span ℂ {z ↦ z}` is accessible with reproducing kernel `1 + star x * y`
and exact projection constant `(λ_ℂ(S₀ ⊔ S₁)).toReal = ∫ y, ‖1 + star x * y‖ ∂m`. -/
theorem circle_span_one_sup_id_witness :
    let e₀ : C(Circle, ℂ) := 1
    let e₁ : C(Circle, ℂ) := ⟨fun z ↦ (z : ℂ), continuous_subtypeVal⟩
    let S₀ : Submodule ℂ C(Circle, ℂ) := Submodule.span ℂ ({e₀} : Set C(Circle, ℂ))
    let S₁ : Submodule ℂ C(Circle, ℂ) := Submodule.span ℂ ({e₁} : Set C(Circle, ℂ))
    have _ : FiniteDimensional ℂ S₀ := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton e₀)
    have _ : FiniteDimensional ℂ S₁ := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton e₁)
    IsRudinTriple.circle.IsAccessible (S₀ ⊔ S₁) ∧
      (∀ x y : Circle,
        IsRudinTriple.circle.reproducingKernel (S₀ ⊔ S₁) (x, y) =
          1 + star (x : ℂ) * (y : ℂ)) ∧
      (∀ x : Circle,
        (NormedSpace.projectionConstant ℂ ↥(S₀ ⊔ S₁)).toReal =
          ∫ y : Circle, ‖(1 : ℂ) + star (x : ℂ) * (y : ℂ)‖ ∂(TauCeti.haarProb Circle)) := by
  let e₀ : C(Circle, ℂ) := 1
  let e₁ : C(Circle, ℂ) := ⟨fun z ↦ (z : ℂ), continuous_subtypeVal⟩
  let S₀ : Submodule ℂ C(Circle, ℂ) := Submodule.span ℂ ({e₀} : Set C(Circle, ℂ))
  let S₁ : Submodule ℂ C(Circle, ℂ) := Submodule.span ℂ ({e₁} : Set C(Circle, ℂ))
  have _ : FiniteDimensional ℂ S₀ := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton e₀)
  have _ : FiniteDimensional ℂ S₁ := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton e₁)
  have he₀ : circleChar 0 = e₀ := by
    ext z; change (z : ℂ) ^ (0 : ℤ) = (1 : ℂ); simp
  have he₁ : circleChar 1 = e₁ := by
    ext z; change (z : ℂ) ^ (1 : ℤ) = (z : ℂ); simp
  have hS₀_eq : Submodule.span ℂ ({circleChar 0} : Set C(Circle, ℂ)) = S₀ := by rw [he₀]
  have hS₁_eq : Submodule.span ℂ ({circleChar 1} : Set C(Circle, ℂ)) = S₁ := by rw [he₁]
  have _ : FiniteDimensional ℂ (Submodule.span ℂ ({circleChar 0} : Set C(Circle, ℂ))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  have _ : FiniteDimensional ℂ (Submodule.span ℂ ({circleChar 1} : Set C(Circle, ℂ))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  have hacc₀ : IsRudinTriple.circle.IsAccessible S₀ :=
    IsRudinTriple.circle.isAccessible_congr hS₀_eq
      (circle_span_char_isStronglyAccessible 0).isAccessible
  have hacc₁ : IsRudinTriple.circle.IsAccessible S₁ :=
    IsRudinTriple.circle.isAccessible_congr hS₁_eq
      (circle_span_char_isStronglyAccessible 1).isAccessible
  have hk₀ : ∀ x y : Circle, IsRudinTriple.circle.reproducingKernel S₀ (x, y) = 1 := fun x y ↦ by
    rw [← IsRudinTriple.circle.reproducingKernel_congr hS₀_eq (x, y),
      circle_span_char_reproducingKernel 0 x y]
    simp
  have hk₁ : ∀ x y : Circle, IsRudinTriple.circle.reproducingKernel S₁ (x, y) =
      star (x : ℂ) * (y : ℂ) := fun x y ↦ by
    rw [← IsRudinTriple.circle.reproducingKernel_congr hS₁_eq (x, y),
      circle_span_char_reproducingKernel 1 x y]
    simp
  have hint_z : ∫ z : Circle, (z : ℂ) ∂(TauCeti.haarProb Circle) = 0 := by
    have hshift := IsRudinTriple.circle.integral_smul (-1 : Circle) e₁
    have hlhs : (∫ z : Circle, e₁ ((-1 : Circle) • z) ∂(TauCeti.haarProb Circle)) =
        -(∫ z : Circle, (z : ℂ) ∂(TauCeti.haarProb Circle)) := by
      have hpt : (fun z : Circle ↦ e₁ ((-1 : Circle) • z)) = fun z : Circle ↦ -(z : ℂ) :=
        funext fun z ↦ by
          change (((-1 : Circle) * z : Circle) : ℂ) = -(z : ℂ)
          rw [Circle.coe_mul, Circle.coe_neg, Circle.coe_one, neg_one_mul]
      rw [hpt, integral_neg]
    have hrhs : ∫ z : Circle, e₁ z ∂(TauCeti.haarProb Circle) =
        ∫ z : Circle, (z : ℂ) ∂(TauCeti.haarProb Circle) := rfl
    rw [hlhs, hrhs] at hshift
    have h2 : (2 : ℂ) * (∫ z : Circle, (z : ℂ) ∂(TauCeti.haarProb Circle)) = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have horth : ∀ u ∈ S₀, ∀ v ∈ S₁,
      ∫ z : Circle, star (u z) * v z ∂(TauCeti.haarProb Circle) = 0 := by
    intro u hu v hv
    rw [Submodule.mem_span_singleton] at hu hv
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    have hpt : (fun z : Circle ↦ star ((a • e₀) z) * (b • e₁) z) =
        fun z : Circle ↦ (star a * b) * (z : ℂ) := funext fun z ↦ by
      change star (a * 1) * (b * (z : ℂ)) = (star a * b) * (z : ℂ)
      rw [mul_one, mul_assoc]
    rw [hpt, integral_const_mul, hint_z, mul_zero]
  have hacc : IsRudinTriple.circle.IsAccessible (S₀ ⊔ S₁) :=
    IsRudinTriple.circle.isAccessible_sup_orthogonal hacc₀ hacc₁ horth
  refine ⟨hacc, fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [IsRudinTriple.circle.reproducingKernel_sup_orthogonal horth x y, hk₀ x y, hk₁ x y]
  · rw [IsRudinTriple.circle.projectionConstant_sup_orthogonal hacc₀ hacc₁ horth x]
    simp_rw [hk₀, hk₁]

end CircleWitnesses

end MeasureTheory.IsRudinTriple
