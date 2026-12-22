module

public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
public import TauCeti.RingTheory.MatlisDuality.Artinian

import TauCeti.Algebra.Module.Injective.DivisionRing
import TauCeti.RingTheory.MatlisDuality.Semilocal

/-!
# Torsion Restriction Duals, Faithful Exactness Reflection, and Matlis Lattice Duality

For a commutative ring `R`, an `R`-module `M`, and an injective `R`-module `E`, this module builds
four pillars of Matlis duality on `TauCeti.Algebra.Module.Injective` and
`TauCeti.RingTheory.MatlisDuality`:

1. **Torsion restriction duals**: restriction `(M →ₗ[R] E) →ₗ[R] (M[I] →ₗ[R] E)` is surjective and,
   for finitely generated `I`, has kernel `I • ⊤`, inducing
   `((M →ₗ[R] E) ⧸ (I • ⊤)) ≃ₗ[R] (Submodule.torsionBySet R M I →ₗ[R] E)`.
2. **Semilocal cogenerator length duality and faithful exactness reflection**: when
   `R ⧸ Ring.jacobson R` is a semisimple `R`-module, an injective envelope `f : R ⧸ J(R) →ₗ[R] E`
   has `length_R(Hom_R(R ⧸ 𝔪, E)) = 1` for every maximal ideal `𝔪`, preserving length and
   biduality on finite-length modules; for injective cogenerators (and local rings with embedded
   residue field), `Hom_R(-, E)` reflects zero modules, exactness, injectivity, and surjectivity.
3. **Matlis orthogonal lattice duality**: `Submodule.matlisOrthogonal` and
   `Submodule.matlisPreorthogonal` form an antitone Galois connection, compute quotient/submodule
   duals, satisfy `^⊥(N^⊥) = N`, and under biduality define an order anti-isomorphism
   `Submodule R M ≃o (Submodule R (M →ₗ[R] E))ᵒᵈ` preserving `TauCeti.IsIndecomposableModule`.
4. **Infinite-dimensional and rational witnesses**: over any field `k`, `ℕ →₀ k` is neither finite
   nor Artinian and double-dual evaluation is injective but not surjective; concrete witnesses over
   `ℚ` and `ℚ × ℚ` demonstrate non-vacuity of `matlisOrthogonal` and `matlisPreorthogonal`.

## Main declarations
- `Submodule.surjective_lcomp_torsionBySet_subtype`,
  `Submodule.ker_lcomp_torsionBySet_subtype_of_fg`,
  `Submodule.quotientSmulTopEquivTorsionBySetDual`: torsion restriction surjectivity, kernel, and
  linear equivalence.
- `Ring.isSemisimpleModule_quotient_jacobson_iff`,
  `TauCeti.IsInjectiveEnvelope.length_quotient_maximal_eq_one`,
  `TauCeti.IsInjectiveEnvelope.length_linearMap_of_isSemisimpleModule_quotient_jacobson`,
  `TauCeti.IsInjectiveEnvelope.bijective_applyₗ_of_isSemisimpleModule_quotient_jacobson`:
  semilocal Jacobson-quotient cogenerator criterion and finite-length Matlis duality.
- `TauCeti.exact_lcomp_iff_of_forall_isMaximal`, `TauCeti.exact_lcomp_iff_of_injective`,
  `TauCeti.surjective_lcomp_iff_injective_of_injective`,
  `TauCeti.injective_lcomp_iff_surjective_of_injective`: faithful exactness reflection.
- `Submodule.matlisOrthogonal`, `Submodule.matlisPreorthogonal`,
  `Submodule.quotientDualEquivMatlisOrthogonal`, `Submodule.quotientMatlisOrthogonalEquivDual`:
  Matlis orthogonal calculus and quotient/submodule duals.
- `TauCeti.matlisSubmoduleOrderIsoOfBijective`, `TauCeti.matlisOrthogonal_inf_of_bijective_applyₗ`,
  `TauCeti.isIndecomposableModule_linearMap_iff_of_bijective_applyₗ`: bidual lattice
  anti-isomorphism, intersection dual, and indecomposability preservation.
- `Module.not_finite_finsupp_nat`, `Module.not_isArtinian_finsupp_nat`,
  `Module.injective_and_not_surjective_applyₗ_finsupp_nat`: infinite-dimensional vector space
  witnesses.
-/

@[expose] public section
noncomputable section

/-! ### 1. Torsion Restriction Surjectivity and Kernel -/

namespace Submodule
section TorsionRestriction

universe u v w
variable {R : Type u} [CommRing R] {M : Type w} [AddCommGroup M] [Module R M]
  {E : Type v} [AddCommGroup E] [Module R E] [Small.{v} R] [Module.Injective R E]

/-- Restricting `M →ₗ[R] E` into an injective `R`-module `E` along `M[I] ↪ M` is surjective. -/
theorem surjective_lcomp_torsionBySet_subtype (I : Ideal R) :
    Function.Surjective ((Submodule.torsionBySet R M I).subtype.lcomp R E) :=
  fun g ↦ Module.Injective.extension_property R E _ _
    (Submodule.torsionBySet R M I).subtype (Submodule.injective_subtype _) g

/-- For a finitely generated ideal `I` and injective `E`, restriction `(M →ₗ[R] E) →ₗ[R]
(M[I] →ₗ[R] E)` has kernel `I • ⊤`. -/
theorem ker_lcomp_torsionBySet_subtype_of_fg {I : Ideal R} (hI : I.FG) :
    LinearMap.ker ((Submodule.torsionBySet R M I).subtype.lcomp R E) =
      I • (⊤ : Submodule R (M →ₗ[R] E)) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := hI
    let μ : M →ₗ[R] (s → M) := LinearMap.pi fun g ↦ LinearMap.lsmul R M g.val
    have hker : LinearMap.ker μ = Submodule.torsionBySet R M I := by
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_torsionBySet_iff]
      refine ⟨fun hx ⟨a, ha⟩ ↦ ?_, fun hx ↦ funext fun g ↦
        hx ⟨g.val, hs ▸ Submodule.subset_span g.property⟩⟩
      suffices ∀ b ∈ Ideal.span (s : Set R), b • x = 0 from this a (hs.symm ▸ ha)
      intro b hb
      induction hb using Submodule.span_induction with
      | mem g hg => exact congrFun hx ⟨g, hg⟩
      | zero => exact zero_smul R x
      | add c d _ _ hc hd => rw [add_smul, hc, hd, add_zero]
      | smul r c _ hc => rw [smul_eq_mul, mul_smul, hc, smul_zero]
    intro φ hφ
    have hle : LinearMap.ker μ ≤ LinearMap.ker φ := by
      rw [hker]
      exact fun x hx ↦ LinearMap.congr_fun (LinearMap.mem_ker.mp hφ) ⟨x, hx⟩
    obtain ⟨ψ, hψ⟩ := (LinearMap.exists_comp_eq_iff_ker_le μ φ).mpr hle
    have hφ_eq : φ = ∑ g : s, g.val • (ψ.comp (LinearMap.single R (fun _ : s ↦ M) g)) := by
      ext x
      rw [← hψ, LinearMap.comp_apply, LinearMap.sum_apply]
      conv_lhs => rw [← Finset.univ_sum_single (μ x), map_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      change ψ (LinearMap.single R (fun _ : s ↦ M) g (g.val • x)) =
        g.val • ψ (LinearMap.single R (fun _ : s ↦ M) g x)
      rw [map_smul, map_smul]
    rw [hφ_eq]
    exact Submodule.sum_mem _ fun g _ ↦
      Submodule.smul_mem_smul (hs ▸ Submodule.subset_span g.property) Submodule.mem_top
  · rw [Submodule.smul_le]
    intro a ha ψ _
    rw [LinearMap.mem_ker]
    ext x
    simp only [LinearMap.lcomp_apply', LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.smul_apply, ← LinearMap.map_smul, LinearMap.zero_apply]
    have hx0 : (⟨a, ha⟩ : (I : Set R)) • (x : M) = 0 :=
      (Submodule.mem_torsionBySet_iff _ _).mp x.property ⟨a, ha⟩
    change ψ ((⟨a, ha⟩ : (I : Set R)) • (x : M)) = 0
    rw [hx0, map_zero]

/-- For a finitely generated ideal `I` and injective `E`, restriction to `M[I]` induces
`((M →ₗ[R] E) ⧸ (I • ⊤)) ≃ₗ[R] (Submodule.torsionBySet R M I →ₗ[R] E)`. -/
def quotientSmulTopEquivTorsionBySetDual {I : Ideal R} (hI : I.FG) :
    ((M →ₗ[R] E) ⧸ (I • (⊤ : Submodule R (M →ₗ[R] E)))) ≃ₗ[R]
      (Submodule.torsionBySet R M I →ₗ[R] E) :=
  (Submodule.quotEquivOfEq _ _ (ker_lcomp_torsionBySet_subtype_of_fg hI)).symm.trans
    (((Submodule.torsionBySet R M I).subtype.lcomp R E).quotKerEquivOfSurjective
      (surjective_lcomp_torsionBySet_subtype I))

/-- Explicit formula for `Submodule.quotientSmulTopEquivTorsionBySetDual`. -/
theorem quotientSmulTopEquivTorsionBySetDual_def {I : Ideal R} (hI : I.FG) :
    quotientSmulTopEquivTorsionBySetDual (M := M) (E := E) hI =
      (Submodule.quotEquivOfEq _ _ (ker_lcomp_torsionBySet_subtype_of_fg hI)).symm.trans
        (((Submodule.torsionBySet R M I).subtype.lcomp R E).quotKerEquivOfSurjective
          (surjective_lcomp_torsionBySet_subtype I)) := rfl

/-- Forward evaluation of `Submodule.quotientSmulTopEquivTorsionBySetDual` restricts `φ` to
`Submodule.torsionBySet R M I`. -/
@[simp, grind =]
theorem quotientSmulTopEquivTorsionBySetDual_mk_apply {I : Ideal R} (hI : I.FG)
    (φ : M →ₗ[R] E) (x : Submodule.torsionBySet R M I) :
    quotientSmulTopEquivTorsionBySetDual hI (Submodule.Quotient.mk φ) x = φ x.val := rfl

/-- Applying the inverse of `Submodule.quotientSmulTopEquivTorsionBySetDual` to the restriction
`φ.comp (Submodule.torsionBySet R M I).subtype` recovers `Submodule.Quotient.mk φ`. -/
@[simp]
theorem quotientSmulTopEquivTorsionBySetDual_symm_apply_apply_coe {I : Ideal R} (hI : I.FG)
    (φ : M →ₗ[R] E) :
    (quotientSmulTopEquivTorsionBySetDual hI).symm
        (φ.comp (Submodule.torsionBySet R M I).subtype) = Submodule.Quotient.mk φ :=
  (quotientSmulTopEquivTorsionBySetDual hI).symm_apply_eq.mpr rfl

end TorsionRestriction
end Submodule

/-! ### 2. Semilocal Cogenerator Duality and Faithful Exactness Reflection -/

namespace Ring

/-- The quotient `R ⧸ Ring.jacobson R` is a semisimple `R`-module if and only if it is a
semisimple ring, since its `R`-submodules and ideals coincide along `R ↠ R ⧸ Ring.jacobson R`. -/
theorem isSemisimpleModule_quotient_jacobson_iff {R : Type*} [CommRing R] :
    IsSemisimpleModule R (R ⧸ Ring.jacobson R) ↔ IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
  let e := Submodule.orderIsoOfAlgebraMapSurjective (S := R ⧸ Ring.jacobson R)
    (M := R ⧸ Ring.jacobson R) Ideal.Quotient.mk_surjective
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := (isSemisimpleModule_iff _ _).mp h
    exact (isSemisimpleModule_iff _ _).mpr e.symm.complementedLattice
  · have := (isSemisimpleModule_iff _ _).mp h
    exact (isSemisimpleModule_iff _ _).mpr e.complementedLattice

end Ring

namespace TauCeti
section SemilocalCogenerator

universe u v w
variable {R : Type u} [CommRing R] [IsSemisimpleModule R (R ⧸ Ring.jacobson R)]
  {E : Type v} [AddCommGroup E] [Module R E] {f : R ⧸ Ring.jacobson R →ₗ[R] E}

/-- When `R ⧸ Ring.jacobson R` is a semisimple `R`-module and `f : R ⧸ Ring.jacobson R →ₗ[R] E` is
an injective envelope over `R`, `Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1` for every maximal ideal
`𝔪` of `R`. -/
theorem IsInjectiveEnvelope.length_quotient_maximal_eq_one (hf : IsInjectiveEnvelope f)
    (𝔪 : Ideal R) [h𝔪 : 𝔪.IsMaximal] : Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1 := by
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    Ring.isSemisimpleModule_quotient_jacobson_iff.mp ‹_›
  rw [← 𝔪.length_linearMap_quotient_jacobson_eq_one]
  refine (LinearMap.length_eq_of_bijective (LinearMap.compRight R f)
    ⟨fun g g' h ↦ LinearMap.ext fun z ↦ hf.injective (LinearMap.congr_fun h z),
      fun φ ↦ ?_⟩).symm
  obtain rfl | hφ := eq_or_ne φ 0
  · exact ⟨0, by simp⟩
  have : IsSimpleModule R (R ⧸ 𝔪) := isSimpleModule_iff_quot_maximal.mpr ⟨𝔪, h𝔪, ⟨.refl _ _⟩⟩
  have hatom : IsAtom (LinearMap.range φ) := isSimpleModule_iff_isAtom.mp <|
    IsSimpleModule.congr (LinearEquiv.ofInjective φ (LinearMap.injective_of_ne_zero hφ)).symm
  refine ⟨(LinearEquiv.ofInjective f hf.injective).symm ∘ₗ
    φ.codRestrict _ fun z ↦ hf.isEssential_range.atom_le hatom (LinearMap.mem_range_self φ z),
    LinearMap.ext fun z ↦ ?_⟩
  simp [LinearEquiv.ofInjective_symm_apply]

variable [Small.{v} R]

/-- When `R ⧸ Ring.jacobson R` is a semisimple `R`-module and `f : R ⧸ Ring.jacobson R →ₗ[R] E` is
an injective envelope over `R`, `Module.length R (M →ₗ[R] E) = Module.length R M` for every
`R`-module `M`. -/
theorem IsInjectiveEnvelope.length_linearMap_of_isSemisimpleModule_quotient_jacobson
    (hf : IsInjectiveEnvelope f) (M : Type w) [AddCommGroup M] [Module R M] :
    Module.length R (M →ₗ[R] E) = Module.length R M :=
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    Ring.isSemisimpleModule_quotient_jacobson_iff.mp ‹_›
  hf.length_linearMap_quotient_jacobson M

/-- When `R ⧸ Ring.jacobson R` is a semisimple `R`-module and `f : R ⧸ Ring.jacobson R →ₗ[R] E` is
an injective envelope over `R`, double-dual evaluation `LinearMap.applyₗ` is bijective for every
`R`-module `M` of finite length. -/
theorem IsInjectiveEnvelope.bijective_applyₗ_of_isSemisimpleModule_quotient_jacobson
    (hf : IsInjectiveEnvelope f) {M : Type w} [AddCommGroup M] [Module R M]
    (hM : IsFiniteLength R M) :
    Function.Bijective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E) :=
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    Ring.isSemisimpleModule_quotient_jacobson_iff.mp ‹_›
  hf.bijective_applyₗ_quotient_jacobson hM

end SemilocalCogenerator

section CogeneratorExactness

universe u v w₁ w₂ w₃
variable {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]
  [Small.{v} R] [Module.Injective R E]

/-- For an injective cogenerator `E`, `M →ₗ[R] E` is subsingleton iff `M` is subsingleton. -/
theorem subsingleton_linearMap_iff_of_forall_isMaximal
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] E))
    {M : Type w₁} [AddCommGroup M] [Module R M] :
    Subsingleton (M →ₗ[R] E) ↔ Subsingleton M :=
  ⟨fun _ ↦ (injective_applyₗ_of_forall_isMaximal hE (M := M)).subsingleton, fun _ ↦ inferInstance⟩

/-- For an injective cogenerator `E`, `M →ₗ[R] E` is nontrivial iff `M` is nontrivial. -/
theorem nontrivial_linearMap_iff_of_forall_isMaximal
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] E))
    {M : Type w₁} [AddCommGroup M] [Module R M] :
    Nontrivial (M →ₗ[R] E) ↔ Nontrivial M := by
  rw [← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial,
    subsingleton_linearMap_iff_of_forall_isMaximal hE]

/-- Contravariant `Hom` into an injective `R`-module `E` carries exact pairs to exact pairs. -/
theorem exact_lcomp_of_exact
    {M₁ : Type w₁} [AddCommGroup M₁] [Module R M₁] {M₂ : Type w₂} [AddCommGroup M₂] [Module R M₂]
    {M₃ : Type w₃} [AddCommGroup M₃] [Module R M₃]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hfg : Function.Exact f g) :
    Function.Exact (g.lcomp R E) (f.lcomp R E) := by
  rw [LinearMap.exact_iff, LinearMap.range_lcomp_eq_ker_lcomp_ker_subtype, hfg.linearMap_ker_eq]
  ext φ
  simp only [LinearMap.mem_ker, LinearMap.lcomp_apply']
  exact ⟨fun h ↦ LinearMap.ext fun ⟨_, x, rfl⟩ ↦ LinearMap.congr_fun h x,
    fun h ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun h ⟨f x, LinearMap.mem_range_self f x⟩⟩

/-- **Faithful exactness reflection for injective cogenerators**: `M₁ →[f] M₂ →[g] M₃` is exact iff
`(M₃ →ₗ[R] E) →[g^*] (M₂ →ₗ[R] E) →[f^*] (M₁ →ₗ[R] E)` is exact. -/
theorem exact_lcomp_iff_of_forall_isMaximal
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] E))
    {M₁ : Type w₁} [AddCommGroup M₁] [Module R M₁] {M₂ : Type w₂} [AddCommGroup M₂] [Module R M₂]
    {M₃ : Type w₃} [AddCommGroup M₃] [Module R M₃] (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) :
    Function.Exact (g.lcomp R E) (f.lcomp R E) ↔ Function.Exact f g := by
  refine ⟨fun hex ↦ ?_, exact_lcomp_of_exact⟩
  have hle : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨x, rfl⟩
    refine LinearMap.mem_ker.mpr <| (injective_iff_map_eq_zero _).mp
      (injective_applyₗ_of_forall_isMaximal hE (M := M₃)) _ <|
      LinearMap.ext fun ψ ↦ LinearMap.congr_fun (hex.apply_apply_eq_zero ψ) x
  rw [LinearMap.exact_iff]
  refine le_antisymm ?_ hle
  intro y hy
  by_contra hyf
  let p := (LinearMap.range f).comap (LinearMap.ker g).subtype
  have hne : Submodule.Quotient.mk (p := p) ⟨y, hy⟩ ≠ 0 := fun h0 ↦
    hyf ((Submodule.Quotient.mk_eq_zero p).mp h0)
  have hinj := injective_applyₗ_of_forall_isMaximal hE (M := LinearMap.ker g ⧸ p)
  have hQ0 : LinearMap.applyₗ (R := R) (M := LinearMap.ker g ⧸ p) (M₂ := E)
      (Submodule.Quotient.mk ⟨y, hy⟩) ≠ 0 :=
    fun h ↦ hne ((injective_iff_map_eq_zero _).mp hinj _ h)
  obtain ⟨χbar, hχbar⟩ : ∃ χbar : (LinearMap.ker g ⧸ p) →ₗ[R] E,
      χbar (Submodule.Quotient.mk ⟨y, hy⟩) ≠ 0 := by
    by_contra! hall
    exact hQ0 (LinearMap.ext hall)
  obtain ⟨φ, hφ⟩ := Module.Injective.extension_property R E _ _
    (LinearMap.ker g).subtype (Submodule.injective_subtype _) (χbar.comp p.mkQ)
  have hfφ : f.lcomp R E φ = 0 := by
    ext x
    have hx := LinearMap.congr_fun hφ ⟨f x, hle (LinearMap.mem_range_self f x)⟩
    have hx0 : (χbar.comp p.mkQ) ⟨f x, hle (LinearMap.mem_range_self f x)⟩ = 0 := by
      change χbar (Submodule.Quotient.mk ⟨f x, hle (LinearMap.mem_range_self f x)⟩) = 0
      rw [(Submodule.Quotient.mk_eq_zero p).mpr (LinearMap.mem_range_self f x), map_zero]
    simpa [hx0] using hx
  obtain ⟨ψ, hψ⟩ := (hex φ).mp hfφ
  have hy0 : φ y = 0 := by
    rw [← hψ, LinearMap.lcomp_apply', LinearMap.comp_apply, LinearMap.mem_ker.mp hy, map_zero]
  have hχy := LinearMap.congr_fun hφ ⟨y, hy⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, hy0] at hχy
  exact hχbar hχy.symm

/-- For an injective cogenerator `E`, `f.lcomp R E` is surjective iff `f` is injective. -/
theorem surjective_lcomp_iff_injective_of_forall_isMaximal
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] E))
    {M₁ : Type w₁} [AddCommGroup M₁] [Module R M₁] {M₂ : Type w₂} [AddCommGroup M₂] [Module R M₂]
    (f : M₁ →ₗ[R] M₂) : Function.Surjective (f.lcomp R E) ↔ Function.Injective f := by
  have hex := exact_lcomp_iff_of_forall_isMaximal hE (0 : PUnit.{1} →ₗ[R] M₁) f
  rw [LinearMap.exact_iff, LinearMap.exact_iff] at hex
  have hker : LinearMap.ker ((0 : PUnit.{1} →ₗ[R] M₁).lcomp R E) = ⊤ :=
    eq_top_iff.mpr fun φ _ ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun _ ↦ map_zero φ
  rw [hker, LinearMap.range_zero, eq_comm (a := (⊤ : Submodule R (M₁ →ₗ[R] E))),
    LinearMap.range_eq_top, LinearMap.ker_eq_bot] at hex
  exact hex

/-- For an injective cogenerator `E`, `f.lcomp R E` is injective iff `f` is surjective. -/
theorem injective_lcomp_iff_surjective_of_forall_isMaximal
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] E))
    {M₁ : Type w₁} [AddCommGroup M₁] [Module R M₁] {M₂ : Type w₂} [AddCommGroup M₂] [Module R M₂]
    (f : M₁ →ₗ[R] M₂) : Function.Injective (f.lcomp R E) ↔ Function.Surjective f := by
  have hex := exact_lcomp_iff_of_forall_isMaximal hE f (0 : M₂ →ₗ[R] PUnit.{1})
  rw [LinearMap.exact_iff, LinearMap.exact_iff] at hex
  have hrange : LinearMap.range ((0 : M₂ →ₗ[R] PUnit.{1}).lcomp R E) = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨ψ, rfl⟩
    exact (Submodule.mem_bot R).mpr <| LinearMap.ext fun _ ↦ map_zero ψ
  rw [hrange, LinearMap.ker_zero, LinearMap.ker_eq_bot,
    eq_comm (a := (⊤ : Submodule R M₂)), LinearMap.range_eq_top] at hex
  exact hex

section LocalRing

variable [IsLocalRing R] {ι : IsLocalRing.ResidueField R →ₗ[R] E}

/-- Over a local ring with `κ ↪ E` injective, `M →ₗ[R] E` is subsingleton iff `M` is. -/
theorem subsingleton_linearMap_iff_of_injective (hι : Function.Injective ι)
    {M : Type w₁} [AddCommGroup M] [Module R M] : Subsingleton (M →ₗ[R] E) ↔ Subsingleton M :=
  subsingleton_linearMap_iff_of_forall_isMaximal (nontrivial_quotient_linearMap_of_injective hι)

/-- Over a local ring with `κ ↪ E` injective, `M →ₗ[R] E` is nontrivial iff `M` is. -/
theorem nontrivial_linearMap_iff_of_injective (hι : Function.Injective ι)
    {M : Type w₁} [AddCommGroup M] [Module R M] : Nontrivial (M →ₗ[R] E) ↔ Nontrivial M :=
  nontrivial_linearMap_iff_of_forall_isMaximal (nontrivial_quotient_linearMap_of_injective hι)

/-- Over a local ring with `κ ↪ E` injective, `M₁ →[f] M₂ →[g] M₃` is exact at `M₂` iff
`(M₃ →ₗ[R] E) →[g^*] (M₂ →ₗ[R] E) →[f^*] (M₁ →ₗ[R] E)` is exact. -/
theorem exact_lcomp_iff_of_injective (hι : Function.Injective ι)
    {M₁ : Type w₁} [AddCommGroup M₁] [Module R M₁] {M₂ : Type w₂} [AddCommGroup M₂] [Module R M₂]
    {M₃ : Type w₃} [AddCommGroup M₃] [Module R M₃] (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) :
    Function.Exact (g.lcomp R E) (f.lcomp R E) ↔ Function.Exact f g :=
  exact_lcomp_iff_of_forall_isMaximal (nontrivial_quotient_linearMap_of_injective hι) f g

/-- Over a local ring with `κ ↪ E` injective, `f.lcomp R E` is surjective iff `f` is injective. -/
theorem surjective_lcomp_iff_injective_of_injective (hι : Function.Injective ι)
    {M₁ : Type w₁} [AddCommGroup M₁] [Module R M₁] {M₂ : Type w₂} [AddCommGroup M₂] [Module R M₂]
    (f : M₁ →ₗ[R] M₂) : Function.Surjective (f.lcomp R E) ↔ Function.Injective f :=
  surjective_lcomp_iff_injective_of_forall_isMaximal
    (nontrivial_quotient_linearMap_of_injective hι) f

/-- Over a local ring with `κ ↪ E` injective, `f.lcomp R E` is injective iff `f` is surjective. -/
theorem injective_lcomp_iff_surjective_of_injective (hι : Function.Injective ι)
    {M₁ : Type w₁} [AddCommGroup M₁] [Module R M₁] {M₂ : Type w₂} [AddCommGroup M₂] [Module R M₂]
    (f : M₁ →ₗ[R] M₂) : Function.Injective (f.lcomp R E) ↔ Function.Surjective f :=
  injective_lcomp_iff_surjective_of_forall_isMaximal
    (nontrivial_quotient_linearMap_of_injective hι) f

end LocalRing
end CogeneratorExactness
end TauCeti

/-! ### 3. Matlis Orthogonal and Pre-Orthogonal Submodule Calculus -/

namespace Submodule
section MatlisOrthogonalSemiring

universe u v w
variable {R : Type u} [CommSemiring R] {M : Type w} [AddCommMonoid M] [Module R M]
  {E : Type v} [AddCommMonoid E] [Module R E]

variable (E) in
/-- The **Matlis orthogonal submodule** `N^⊥ ⊆ M →ₗ[R] E` of `N ≤ M`, defined as the kernel of
restriction `N.subtype.lcomp R E` (maps `φ : M →ₗ[R] E` vanishing on `N`). -/
def matlisOrthogonal (N : Submodule R M) : Submodule R (M →ₗ[R] E) :=
  LinearMap.ker (N.subtype.lcomp R E)

variable (E) in
/-- Explicit definition of `Submodule.matlisOrthogonal` as the kernel of `N.subtype.lcomp R E`. -/
theorem matlisOrthogonal_def (N : Submodule R M) :
    N.matlisOrthogonal E = LinearMap.ker (N.subtype.lcomp R E) := rfl

/-- A linear map `φ : M →ₗ[R] E` belongs to `N.matlisOrthogonal E` if and only if `φ x = 0` for
every `x ∈ N`. -/
@[grind =]
theorem mem_matlisOrthogonal_iff {N : Submodule R M} {φ : M →ₗ[R] E} :
    φ ∈ N.matlisOrthogonal E ↔ ∀ x ∈ N, φ x = 0 := by
  simp [matlisOrthogonal, LinearMap.ext_iff]

/-- The **Matlis pre-orthogonal submodule** `^⊥L ⊆ M` of `L ≤ (M →ₗ[R] E)`, consisting of `x ∈ M`
annihilated by every `φ ∈ L`. -/
def matlisPreorthogonal (L : Submodule R (M →ₗ[R] E)) : Submodule R M :=
  ⨅ φ ∈ L, LinearMap.ker φ

/-- Explicit definition of `Submodule.matlisPreorthogonal` as `⨅ φ ∈ L, LinearMap.ker φ`. -/
theorem matlisPreorthogonal_def (L : Submodule R (M →ₗ[R] E)) :
    L.matlisPreorthogonal = ⨅ φ ∈ L, LinearMap.ker φ := rfl

/-- An element `x : M` belongs to `L.matlisPreorthogonal` if and only if `φ x = 0` for every
`φ ∈ L`. -/
@[grind =]
theorem mem_matlisPreorthogonal_iff {L : Submodule R (M →ₗ[R] E)} {x : M} :
    x ∈ L.matlisPreorthogonal ↔ ∀ φ ∈ L, φ x = 0 := by
  simp [matlisPreorthogonal]

/-- Antitone Galois connection between `matlisOrthogonal` and `matlisPreorthogonal`. -/
theorem galoisConnection_matlisOrthogonal_matlisPreorthogonal :
    GaloisConnection
      (OrderDual.toDual ∘ (matlisOrthogonal (R := R) (M := M) E))
      (matlisPreorthogonal ∘ OrderDual.ofDual) := by
  intro N L
  induction L using OrderDual.rec
  simp only [Function.comp_apply, OrderDual.toDual_le_toDual, OrderDual.ofDual_toDual,
    le_iff_mem_imp_mem, mem_matlisOrthogonal_iff, mem_matlisPreorthogonal_iff]
  exact ⟨fun h x hx φ hφ ↦ h hφ x hx, fun h φ hφ x hx ↦ h hx φ hφ⟩

/-- Inclusion `L ≤ N.matlisOrthogonal E` holds if and only if `N ≤ L.matlisPreorthogonal`. -/
theorem le_matlisOrthogonal_iff_le_matlisPreorthogonal
    {N : Submodule R M} {L : Submodule R (M →ₗ[R] E)} :
    L ≤ N.matlisOrthogonal E ↔ N ≤ L.matlisPreorthogonal :=
  (galoisConnection_matlisOrthogonal_matlisPreorthogonal (R := R) (M := M) (E := E)).le_iff_le

/-- The Matlis orthogonal of the zero submodule `⊥` is `⊤`. -/
@[simp]
theorem matlisOrthogonal_bot : (⊥ : Submodule R M).matlisOrthogonal E = ⊤ :=
  (galoisConnection_matlisOrthogonal_matlisPreorthogonal (R := R) (M := M) (E := E)).l_bot

/-- The Matlis orthogonal of the full submodule `⊤` is `⊥`. -/
@[simp]
theorem matlisOrthogonal_top : (⊤ : Submodule R M).matlisOrthogonal E = ⊥ := by
  ext φ; simp [mem_matlisOrthogonal_iff, LinearMap.ext_iff]

/-- `Submodule.matlisOrthogonal` reverses submodule inclusions. -/
theorem matlisOrthogonal_antitone : Antitone (matlisOrthogonal (R := R) (M := M) E) :=
  (galoisConnection_matlisOrthogonal_matlisPreorthogonal (R := R) (M := M) (E := E)).monotone_l

/-- The Matlis orthogonal of a binary join `N₁ ⊔ N₂` is the meet of the orthogonals. -/
@[simp]
theorem matlisOrthogonal_sup (N₁ N₂ : Submodule R M) :
    (N₁ ⊔ N₂).matlisOrthogonal E = N₁.matlisOrthogonal E ⊓ N₂.matlisOrthogonal E :=
  (galoisConnection_matlisOrthogonal_matlisPreorthogonal (R := R) (M := M) (E := E)).l_sup

/-- `Submodule.matlisOrthogonal` carries indexed suprema of submodules to indexed infima. -/
theorem matlisOrthogonal_iSup {ι : Sort*} (N : ι → Submodule R M) :
    (⨆ i, N i).matlisOrthogonal E = ⨅ i, (N i).matlisOrthogonal E :=
  (galoisConnection_matlisOrthogonal_matlisPreorthogonal (R := R) (M := M) (E := E)).l_iSup

/-- The Matlis orthogonal of `Submodule.span R s` is the intersection of the evaluation kernels
`LinearMap.ker (LinearMap.applyₗ x)` over `x ∈ s`. -/
@[simp]
theorem matlisOrthogonal_span (s : Set M) :
    (Submodule.span R s).matlisOrthogonal E = ⨅ x ∈ s, LinearMap.ker (LinearMap.applyₗ x) := by
  ext φ
  simp only [mem_matlisOrthogonal_iff, mem_iInf, LinearMap.mem_ker, LinearMap.applyₗ_apply_apply]
  exact ⟨fun h x hx ↦ h x (Submodule.subset_span hx),
    fun h _ hx ↦ (Submodule.span_le (p := LinearMap.ker φ)).mpr h hx⟩

/-- The Matlis pre-orthogonal of the zero submodule `⊥` is `⊤`. -/
@[simp]
theorem matlisPreorthogonal_bot : (⊥ : Submodule R (M →ₗ[R] E)).matlisPreorthogonal = ⊤ :=
  (galoisConnection_matlisOrthogonal_matlisPreorthogonal (R := R) (M := M) (E := E)).u_top

/-- The Matlis pre-orthogonal of `⊤` is the kernel of double-dual evaluation `LinearMap.applyₗ`. -/
@[simp]
theorem matlisPreorthogonal_top :
    (⊤ : Submodule R (M →ₗ[R] E)).matlisPreorthogonal =
      LinearMap.ker (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E) := by
  ext x; simp [mem_matlisPreorthogonal_iff, LinearMap.ext_iff]

/-- `Submodule.matlisPreorthogonal` reverses submodule inclusions. -/
theorem matlisPreorthogonal_antitone : Antitone (matlisPreorthogonal (R := R) (M := M) (E := E)) :=
  fun _ _ h ↦
    (galoisConnection_matlisOrthogonal_matlisPreorthogonal (R := R) (M := M) (E := E)).monotone_u h

/-- The Matlis pre-orthogonal of a binary join `L₁ ⊔ L₂` is the meet of the pre-orthogonals. -/
@[simp]
theorem matlisPreorthogonal_sup (L₁ L₂ : Submodule R (M →ₗ[R] E)) :
    (L₁ ⊔ L₂).matlisPreorthogonal = L₁.matlisPreorthogonal ⊓ L₂.matlisPreorthogonal :=
  (galoisConnection_matlisOrthogonal_matlisPreorthogonal (R := R) (M := M) (E := E)).u_inf

/-- `Submodule.matlisPreorthogonal` carries indexed suprema of dual submodules to indexed infima. -/
theorem matlisPreorthogonal_iSup {ι : Sort*} (L : ι → Submodule R (M →ₗ[R] E)) :
    (⨆ i, L i).matlisPreorthogonal = ⨅ i, (L i).matlisPreorthogonal :=
  (galoisConnection_matlisOrthogonal_matlisPreorthogonal (R := R) (M := M) (E := E)).u_iInf

/-- The Matlis pre-orthogonal of `Submodule.span R s` is the intersection of the kernels
`LinearMap.ker φ` over `φ ∈ s`. -/
@[simp]
theorem matlisPreorthogonal_span (s : Set (M →ₗ[R] E)) :
    (Submodule.span R s).matlisPreorthogonal = ⨅ φ ∈ s, LinearMap.ker φ := by
  ext x
  simp only [mem_matlisPreorthogonal_iff, mem_iInf, LinearMap.mem_ker]
  exact ⟨fun h φ hφ ↦ h φ (Submodule.subset_span hφ),
    fun h _ hφ ↦ (Submodule.span_le (p := LinearMap.ker (LinearMap.applyₗ x))).mpr h hφ⟩

/-- Every submodule `N ≤ M` is contained in the pre-orthogonal of its Matlis orthogonal. -/
theorem le_matlisPreorthogonal_matlisOrthogonal (N : Submodule R M) :
    N ≤ (N.matlisOrthogonal E).matlisPreorthogonal :=
  (galoisConnection_matlisOrthogonal_matlisPreorthogonal (R := R) (M := M) (E := E)).le_u_l N

/-- Every submodule `L ≤ M →ₗ[R] E` is contained in the Matlis orthogonal of its pre-orthogonal. -/
theorem le_matlisOrthogonal_matlisPreorthogonal (L : Submodule R (M →ₗ[R] E)) :
    L ≤ L.matlisPreorthogonal.matlisOrthogonal E :=
  (galoisConnection_matlisOrthogonal_matlisPreorthogonal (R := R) (M := M) (E := E)).l_u_le L

/-- Triple Matlis orthogonal reduction: `((N^⊥)^⊥)^⊥ = N^⊥`. -/
@[simp]
theorem matlisOrthogonal_matlisPreorthogonal_matlisOrthogonal (N : Submodule R M) :
    (N.matlisOrthogonal E).matlisPreorthogonal.matlisOrthogonal E = N.matlisOrthogonal E :=
  (galoisConnection_matlisOrthogonal_matlisPreorthogonal (R := R) (M := M) (E := E)).l_u_l_eq_l N

/-- Triple Matlis pre-orthogonal reduction: `^⊥((^⊥L)^⊥) = ^⊥L`. -/
@[simp]
theorem matlisPreorthogonal_matlisOrthogonal_matlisPreorthogonal (L : Submodule R (M →ₗ[R] E)) :
    (L.matlisPreorthogonal.matlisOrthogonal E).matlisPreorthogonal = L.matlisPreorthogonal :=
  (galoisConnection_matlisOrthogonal_matlisPreorthogonal (R := R) (M := M) (E := E)).u_l_u_eq_u L

end MatlisOrthogonalSemiring

section QuotientDualEquiv

universe u v w
variable {R : Type u} [CommRing R] {M : Type w} [AddCommGroup M] [Module R M]
  {E : Type v} [AddCommGroup E] [Module R E]

/-- Precomposing with the quotient projection `N.mkQ : M →ₗ[R] M ⧸ N` identifies the `E`-dual of
`M ⧸ N` with `N.matlisOrthogonal E` (without needing injectivity of `E`). -/
def quotientDualEquivMatlisOrthogonal (N : Submodule R M) :
    ((M ⧸ N) →ₗ[R] E) ≃ₗ[R] N.matlisOrthogonal E where
  toFun φ := ⟨φ.comp N.mkQ, mem_matlisOrthogonal_iff.mpr fun x hx ↦ by
    rw [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero N).mpr hx, map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := N.liftQ ψ.val (fun x hx ↦ mem_matlisOrthogonal_iff.mp ψ.property x hx)
  left_inv φ := LinearMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
    rfl
  right_inv _ := Subtype.ext <| LinearMap.ext fun _ ↦ rfl

/-- Explicit formula for `Submodule.quotientDualEquivMatlisOrthogonal`. -/
theorem quotientDualEquivMatlisOrthogonal_def (N : Submodule R M) (φ : (M ⧸ N) →ₗ[R] E) :
    quotientDualEquivMatlisOrthogonal (E := E) N φ =
      ⟨φ.comp N.mkQ, mem_matlisOrthogonal_iff.mpr fun x hx ↦ by
        rw [LinearMap.comp_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero N).mpr hx, map_zero]⟩ := rfl

/-- Underlying linear map of `Submodule.quotientDualEquivMatlisOrthogonal N φ` is `φ.comp N.mkQ`. -/
@[simp, grind =]
theorem coe_quotientDualEquivMatlisOrthogonal_apply (N : Submodule R M) (φ : (M ⧸ N) →ₗ[R] E) :
    (quotientDualEquivMatlisOrthogonal (E := E) N φ : M →ₗ[R] E) = φ.comp N.mkQ := rfl

/-- Applying `(Submodule.quotientDualEquivMatlisOrthogonal N).symm ψ` to `Submodule.Quotient.mk x`
evaluates `ψ.1 x`. -/
@[simp, grind =]
theorem quotientDualEquivMatlisOrthogonal_symm_apply_mk (N : Submodule R M)
    (ψ : N.matlisOrthogonal E) (x : M) :
    (quotientDualEquivMatlisOrthogonal (E := E) N).symm ψ (Submodule.Quotient.mk x) = ψ.val x := rfl

variable [Small.{v} R] [Module.Injective R E]

/-- For injective `E`, restriction to `N` induces `((M →ₗ[R] E) ⧸ N.matlisOrthogonal E) ≃ₗ[R]
(N →ₗ[R] E)`. -/
def quotientMatlisOrthogonalEquivDual (N : Submodule R M) :
    ((M →ₗ[R] E) ⧸ N.matlisOrthogonal E) ≃ₗ[R] (N →ₗ[R] E) :=
  (N.subtype.lcomp R E).quotKerEquivOfSurjective fun g ↦
    Module.Injective.extension_property R E N M N.subtype N.injective_subtype g

/-- Explicit formula for `Submodule.quotientMatlisOrthogonalEquivDual`. -/
theorem quotientMatlisOrthogonalEquivDual_def (N : Submodule R M) :
    quotientMatlisOrthogonalEquivDual (E := E) N =
      (N.subtype.lcomp R E).quotKerEquivOfSurjective fun g ↦
        Module.Injective.extension_property R E N M N.subtype N.injective_subtype g := rfl

/-- Forward evaluation of `Submodule.quotientMatlisOrthogonalEquivDual N` restricts `φ` to `N`. -/
@[simp, grind =]
theorem quotientMatlisOrthogonalEquivDual_mk_apply (N : Submodule R M) (φ : M →ₗ[R] E) (x : N) :
    quotientMatlisOrthogonalEquivDual (E := E) N (Submodule.Quotient.mk φ) x = φ x.val := rfl

/-- Applying `(Submodule.quotientMatlisOrthogonalEquivDual N).symm` to `φ.comp N.subtype` recovers
`Submodule.Quotient.mk φ`. -/
@[simp]
theorem quotientMatlisOrthogonalEquivDual_symm_apply_comp_subtype (N : Submodule R M)
    (φ : M →ₗ[R] E) :
    (quotientMatlisOrthogonalEquivDual (E := E) N).symm (φ.comp N.subtype) =
      Submodule.Quotient.mk φ :=
  (quotientMatlisOrthogonalEquivDual (E := E) N).symm_apply_eq.mpr rfl

end QuotientDualEquiv
end Submodule

/-! ### 4. Bidual Lattice Anti-Isomorphism and Indecomposability Preservation -/

namespace TauCeti
section LatticeDuality

universe u v w

section Cogenerator

variable {R : Type u} [CommRing R] {M : Type w} [AddCommGroup M] [Module R M]
  {E : Type v} [AddCommGroup E] [Module R E] [Small.{v} R] [Module.Injective R E]

/-- For an injective cogenerator `E`, `(N.matlisOrthogonal E).matlisPreorthogonal = N`. -/
theorem matlisPreorthogonal_matlisOrthogonal_of_forall_isMaximal
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] E)) (N : Submodule R M) :
    (N.matlisOrthogonal E).matlisPreorthogonal = N := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.le_matlisPreorthogonal_matlisOrthogonal N)
  have hz : (LinearMap.applyₗ : (M ⧸ N) →ₗ[R] ((M ⧸ N) →ₗ[R] E) →ₗ[R] E) (N.mkQ x) = 0 := by
    ext f
    refine Submodule.mem_matlisPreorthogonal_iff.mp hx (f.comp N.mkQ)
      (Submodule.mem_matlisOrthogonal_iff.mpr fun y hy ↦ ?_)
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hy,
      map_zero]
  exact (Submodule.Quotient.mk_eq_zero N).mp
    ((injective_applyₗ_of_forall_isMaximal hE (M := M ⧸ N)) (hz.trans (map_zero _).symm))

/-- For an injective cogenerator `E` and bijective evaluation on `M`,
`L.matlisPreorthogonal.matlisOrthogonal E = L`. -/
theorem matlisOrthogonal_matlisPreorthogonal_of_forall_isMaximal_of_bijective_applyₗ
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] E))
    (hbij : Function.Bijective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E))
    (L : Submodule R (M →ₗ[R] E)) : L.matlisPreorthogonal.matlisOrthogonal E = L := by
  refine le_antisymm (fun ψ hψ ↦ ?_) (Submodule.le_matlisOrthogonal_matlisPreorthogonal L)
  have hz : (LinearMap.applyₗ : ((M →ₗ[R] E) ⧸ L) →ₗ[R] (((M →ₗ[R] E) ⧸ L) →ₗ[R] E) →ₗ[R] E)
      (L.mkQ ψ) = 0 := by
    ext Φbar
    obtain ⟨x, hx⟩ := hbij.2 (Φbar.comp L.mkQ)
    have hxL : x ∈ L.matlisPreorthogonal :=
      Submodule.mem_matlisPreorthogonal_iff.mpr fun φ hφ ↦ by
        simpa [(Submodule.Quotient.mk_eq_zero L).mpr hφ] using LinearMap.congr_fun hx φ
    have h2 := LinearMap.congr_fun hx ψ
    simp only [LinearMap.applyₗ_apply_apply, LinearMap.comp_apply, Submodule.mkQ_apply] at h2
    exact h2.symm.trans (Submodule.mem_matlisOrthogonal_iff.mp hψ x hxL)
  exact (Submodule.Quotient.mk_eq_zero L).mp
    ((injective_applyₗ_of_forall_isMaximal hE (M := (M →ₗ[R] E) ⧸ L)) (hz.trans (map_zero _).symm))

end Cogenerator

section LocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] {M : Type w} [AddCommGroup M] [Module R M]
  {E : Type v} [AddCommGroup E] [Module R E] [Small.{v} R] [Module.Injective R E]
  {ι : IsLocalRing.ResidueField R →ₗ[R] E}

/-- Over a local ring with `κ ↪ E` injective, `(N.matlisOrthogonal E).matlisPreorthogonal = N`. -/
theorem matlisPreorthogonal_matlisOrthogonal_of_injective (hι : Function.Injective ι)
    (N : Submodule R M) : (N.matlisOrthogonal E).matlisPreorthogonal = N :=
  matlisPreorthogonal_matlisOrthogonal_of_forall_isMaximal
    (nontrivial_quotient_linearMap_of_injective hι) N

/-- Over a local ring with `κ ↪ E` injective and bijective evaluation on `M`,
`L.matlisPreorthogonal.matlisOrthogonal E = L`. -/
theorem matlisOrthogonal_matlisPreorthogonal_of_bijective_applyₗ (hι : Function.Injective ι)
    (hbij : Function.Bijective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E))
    (L : Submodule R (M →ₗ[R] E)) : L.matlisPreorthogonal.matlisOrthogonal E = L :=
  matlisOrthogonal_matlisPreorthogonal_of_forall_isMaximal_of_bijective_applyₗ
    (nontrivial_quotient_linearMap_of_injective hι) hbij L

/-- **Matlis submodule-annihilator lattice anti-isomorphism**: over a local ring with `κ ↪ E`
injective and bijective evaluation on `M`, `Submodule.matlisOrthogonal` and
`Submodule.matlisPreorthogonal` form `Submodule R M ≃o (Submodule R (M →ₗ[R] E))ᵒᵈ`. -/
def matlisSubmoduleOrderIsoOfBijective (hι : Function.Injective ι)
    (hbij : Function.Bijective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E)) :
    Submodule R M ≃o (Submodule R (M →ₗ[R] E))ᵒᵈ where
  toFun N := OrderDual.toDual (N.matlisOrthogonal E)
  invFun L := (OrderDual.ofDual L).matlisPreorthogonal
  left_inv N := matlisPreorthogonal_matlisOrthogonal_of_injective hι N
  right_inv L := OrderDual.toDual_inj.mpr
    (matlisOrthogonal_matlisPreorthogonal_of_bijective_applyₗ hι hbij (OrderDual.ofDual L))
  map_rel_iff' {N₁ N₂} :=
    ker_lcomp_subtype_le_iff_ge_of_forall_isMaximal
      (nontrivial_quotient_linearMap_of_injective hι) R N₂ N₁

/-- Forward application of `TauCeti.matlisSubmoduleOrderIsoOfBijective` sends `N` to
`OrderDual.toDual (N.matlisOrthogonal E)`. -/
@[simp, grind =]
theorem matlisSubmoduleOrderIsoOfBijective_apply (hι : Function.Injective ι)
    (hbij : Function.Bijective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E))
    (N : Submodule R M) :
    matlisSubmoduleOrderIsoOfBijective hι hbij N = OrderDual.toDual (N.matlisOrthogonal E) := rfl

/-- Inverse application of `TauCeti.matlisSubmoduleOrderIsoOfBijective` sends `L` to
`(OrderDual.ofDual L).matlisPreorthogonal`. -/
@[simp, grind =]
theorem matlisSubmoduleOrderIsoOfBijective_symm_apply (hι : Function.Injective ι)
    (hbij : Function.Bijective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E))
    (L : (Submodule R (M →ₗ[R] E))ᵒᵈ) :
    (matlisSubmoduleOrderIsoOfBijective hι hbij).symm L =
      (OrderDual.ofDual L).matlisPreorthogonal := rfl

/-- `matlisSubmoduleOrderIsoOfBijective` extends `TauCeti.dualAnnihilatorOrderEmbedding`. -/
theorem matlisSubmoduleOrderIsoOfBijective_toOrderEmbedding (hι : Function.Injective ι)
    (hbij : Function.Bijective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E)) :
    (matlisSubmoduleOrderIsoOfBijective hι hbij).toOrderEmbedding =
      dualAnnihilatorOrderEmbedding (nontrivial_quotient_linearMap_of_injective hι) R := by
  ext N; simp [Submodule.matlisOrthogonal_def]

/-- Under Matlis biduality, `(N₁ ⊓ N₂).matlisOrthogonal E = N₁.matlisOrthogonal E ⊔
N₂.matlisOrthogonal E`. -/
theorem matlisOrthogonal_inf_of_bijective_applyₗ (hι : Function.Injective ι)
    (hbij : Function.Bijective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E))
    (N₁ N₂ : Submodule R M) :
    (N₁ ⊓ N₂).matlisOrthogonal E = N₁.matlisOrthogonal E ⊔ N₂.matlisOrthogonal E :=
  congrArg OrderDual.ofDual ((matlisSubmoduleOrderIsoOfBijective hι hbij).map_inf N₁ N₂)

/-- Under Matlis biduality, `(⨅ i, N i).matlisOrthogonal E = ⨆ i, (N i).matlisOrthogonal E`. -/
theorem matlisOrthogonal_iInf_of_bijective_applyₗ (hι : Function.Injective ι)
    (hbij : Function.Bijective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E))
    {α : Sort*} (N : α → Submodule R M) :
    (⨅ i, N i).matlisOrthogonal E = ⨆ i, (N i).matlisOrthogonal E :=
  congrArg OrderDual.ofDual ((matlisSubmoduleOrderIsoOfBijective hι hbij).map_iInf N)

/-- **Matlis duality preserves indecomposability**: over a local ring with `κ ↪ E` injective and
bijective evaluation on `M`, `M →ₗ[R] E` is indecomposable over `R` iff `M` is. -/
theorem isIndecomposableModule_linearMap_iff_of_bijective_applyₗ (hι : Function.Injective ι)
    (hbij : Function.Bijective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E)) :
    IsIndecomposableModule R (M →ₗ[R] E) ↔ IsIndecomposableModule R M := by
  let e := matlisSubmoduleOrderIsoOfBijective hι hbij
  rw [isIndecomposableModule_iff_nontrivial_and_forall_isCompl,
    isIndecomposableModule_iff_nontrivial_and_forall_isCompl]
  refine and_congr (nontrivial_linearMap_iff_of_injective hι)
    ⟨fun h N P hNP ↦ ?_, fun h L K hLK ↦ ?_⟩
  · have hcompl : IsCompl (OrderDual.ofDual (e N)) (OrderDual.ofDual (e P)) :=
      isCompl_ofDual_iff.mpr (e.isCompl hNP)
    rcases h _ _ hcompl with hN | hP
    · have htop : N = ⊤ := e.injective ((OrderDual.ofDual_inj.mp hN).trans e.map_top.symm)
      exact Or.inr (by simpa [htop] using hNP.disjoint)
    · have htop : P = ⊤ := e.injective ((OrderDual.ofDual_inj.mp hP).trans e.map_top.symm)
      exact Or.inl (by simpa [htop] using hNP.disjoint)
  · rcases h _ _ (e.symm.isCompl (isCompl_toDual_iff.mpr hLK)) with hL | hK
    · have htop : L = ⊤ := OrderDual.toDual_inj.mp <| by
        rw [← e.apply_symm_apply (OrderDual.toDual L), hL]; simp [e]
      exact Or.inr (by simpa [htop] using hLK.disjoint)
    · have htop : K = ⊤ := OrderDual.toDual_inj.mp <| by
        rw [← e.apply_symm_apply (OrderDual.toDual K), hK]; simp [e]
      exact Or.inl (by simpa [htop] using hLK.disjoint)

end LocalRing
end LatticeDuality
end TauCeti

/-! ### 5. Infinite-Dimensional Vector Space and Rational Witnesses -/

namespace Module
/-- Over any field `k`, the countable direct sum `ℕ →₀ k` is not finitely generated over `k`. -/
theorem not_finite_finsupp_nat (k : Type*) [Field k] : ¬ Module.Finite k (ℕ →₀ k) :=
  not_finite_of_infinite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ))

/-- Over any field `k`, the countable direct sum `ℕ →₀ k` is not Artinian over `k`. -/
theorem not_isArtinian_finsupp_nat (k : Type*) [Field k] : ¬ IsArtinian k (ℕ →₀ k) := by
  intro _
  let W : ℕ →o (Submodule k (ℕ →₀ k))ᵒᵈ :=
    { toFun := fun m ↦
        OrderDual.toDual (⨅ i < m, LinearMap.ker (FunLike.evalLinearMap k (ℕ →₀ k) i))
      monotone' := fun m n hmn ↦ OrderDual.toDual_le_toDual.mpr
        (biInf_mono fun i hi ↦ lt_of_lt_of_le hi hmn) }
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes W
  have heq : ⨅ i < N + 1, LinearMap.ker (FunLike.evalLinearMap k (ℕ →₀ k) i) =
      ⨅ i < N, LinearMap.ker (FunLike.evalLinearMap k (ℕ →₀ k) i) :=
    OrderDual.toDual_inj.mp (hN (N + 1) (Nat.le_succ N)).symm
  have hmemN : Finsupp.single N (1 : k) ∈
      ⨅ i < N, LinearMap.ker (FunLike.evalLinearMap k (ℕ →₀ k) i) := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, FunLike.evalLinearMap_apply]
    exact fun i hi ↦ Finsupp.single_eq_of_ne hi.ne
  have hmemN1 : Finsupp.single N (1 : k) ∈
      ⨅ i < N + 1, LinearMap.ker (FunLike.evalLinearMap k (ℕ →₀ k) i) := heq ▸ hmemN
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, FunLike.evalLinearMap_apply] at hmemN1
  have h10 : (1 : k) = 0 := by simpa using hmemN1 N (Nat.lt_succ_self N)
  exact one_ne_zero h10

/-- Over any field `k`, double-dual evaluation on `ℕ →₀ k` is injective and not surjective. -/
theorem injective_and_not_surjective_applyₗ_finsupp_nat (k : Type*) [Field k] :
    Function.Injective (LinearMap.applyₗ : (ℕ →₀ k) →ₗ[k] ((ℕ →₀ k) →ₗ[k] k) →ₗ[k] k) ∧
      ¬ Function.Surjective (LinearMap.applyₗ : (ℕ →₀ k) →ₗ[k] ((ℕ →₀ k) →ₗ[k] k) →ₗ[k] k) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_, fun hsurj ↦ ?_⟩
  · ext n
    simpa using LinearMap.congr_fun hv (FunLike.evalLinearMap k (ℕ →₀ k) n)
  · let δ : ℕ → ((ℕ →₀ k) →ₗ[k] k) := fun n ↦ FunLike.evalLinearMap k (ℕ →₀ k) n
    let U : Submodule k ((ℕ →₀ k) →ₗ[k] k) := Submodule.span k (Set.range δ)
    let χ : (ℕ →₀ k) →ₗ[k] k := Finsupp.lsum k fun _ ↦ LinearMap.id
    have hχU : χ ∉ U := by
      intro hmem
      have hex : ∀ φ ∈ U, ∃ M : ℕ, ∀ m ≥ M, φ (Finsupp.single m 1) = 0 := by
        intro φ hφ
        induction hφ using Submodule.span_induction with
        | mem g hg =>
          obtain ⟨n, rfl⟩ := hg
          exact ⟨n + 1, fun m hm ↦ by simp [δ, Finsupp.single_eq_of_ne (by omega : n ≠ m)]⟩
        | zero => exact ⟨0, fun _ _ ↦ rfl⟩
        | add f g _ _ hf hg =>
          obtain ⟨M₁, hM₁⟩ := hf
          obtain ⟨M₂, hM₂⟩ := hg
          exact ⟨max M₁ M₂, fun m hm ↦ by
            simp [hM₁ m (le_of_max_le_left hm), hM₂ m (le_of_max_le_right hm)]⟩
        | smul c f _ hf =>
          obtain ⟨M, hM⟩ := hf
          exact ⟨M, fun m hm ↦ by simp [hM m hm]⟩
      obtain ⟨M, hM⟩ := hex χ hmem
      have h1 : χ (Finsupp.single M 1) = 1 := by simp [χ]
      exact one_ne_zero (h1.symm.trans (hM M le_rfl))
    have hqne : U.mkQ χ ≠ 0 := by rwa [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]
    obtain ⟨Φbar, hΦbar⟩ := (TauCeti.exists_linearMap_apply_eq_iff_forall_smul_eq_zero
      (S := k) (M := ((ℕ →₀ k) →ₗ[k] k) ⧸ U) (Q := k) (a := U.mkQ χ) (x := (1 : k))).mpr
      fun s hs ↦ by
        rcases eq_or_ne s 0 with rfl | hs0
        · simp
        · exact (hqne ((smul_eq_zero.mp hs).resolve_left hs0)).elim
    let Φ : ((ℕ →₀ k) →ₗ[k] k) →ₗ[k] k := Φbar.comp U.mkQ
    obtain ⟨v, hv⟩ := hsurj Φ
    have hv0 : v = 0 := by
      ext n
      have hΦn : Φ (δ n) = 0 := by
        simp only [Φ, LinearMap.comp_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero U).mpr (Submodule.subset_span ⟨n, rfl⟩), map_zero]
      simpa [δ, hΦn] using LinearMap.congr_fun hv (δ n)
    have hvχ := LinearMap.congr_fun hv χ
    rw [hv0, map_zero, LinearMap.zero_apply] at hvχ
    exact zero_ne_one (hvχ.trans hΦbar)

/-- Concrete rational specialization: `ℕ →₀ ℚ` is not finitely generated over `ℚ`. -/
theorem not_finite_finsupp_nat_rat : ¬ Module.Finite ℚ (ℕ →₀ ℚ) := not_finite_finsupp_nat ℚ

/-- Concrete rational specialization: `ℕ →₀ ℚ` is not Artinian over `ℚ`. -/
theorem not_isArtinian_finsupp_nat_rat : ¬ IsArtinian ℚ (ℕ →₀ ℚ) := not_isArtinian_finsupp_nat ℚ

/-- Rational specialization: evaluation on `ℕ →₀ ℚ` is injective and not surjective. -/
theorem injective_and_not_surjective_applyₗ_finsupp_nat_rat :
    Function.Injective (LinearMap.applyₗ : (ℕ →₀ ℚ) →ₗ[ℚ] ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) →ₗ[ℚ] ℚ) ∧
      ¬ Function.Surjective (LinearMap.applyₗ : (ℕ →₀ ℚ) →ₗ[ℚ] ((ℕ →₀ ℚ) →ₗ[ℚ] ℚ) →ₗ[ℚ] ℚ) :=
  injective_and_not_surjective_applyₗ_finsupp_nat ℚ

end Module

namespace Submodule
/-- Concrete witness on `ℚ × ℚ`: `(range inl).matlisOrthogonal ℚ = span ℚ {snd}`. -/
theorem matlisOrthogonal_range_inl_rat :
    (LinearMap.range (LinearMap.inl ℚ ℚ ℚ)).matlisOrthogonal ℚ =
      Submodule.span ℚ ({LinearMap.snd ℚ ℚ ℚ} : Set ((ℚ × ℚ) →ₗ[ℚ] ℚ)) := by
  ext φ
  rw [mem_matlisOrthogonal_iff, Submodule.mem_span_singleton]
  refine ⟨fun h ↦ ⟨φ (0, 1), LinearMap.ext fun ⟨a, b⟩ ↦ ?_⟩, ?_⟩
  · have ha : φ (a, 0) = 0 := h (a, 0) ⟨a, rfl⟩
    have hb : (a, b) = (a, 0) + b • ((0, 1) : ℚ × ℚ) := by ext <;> simp
    calc
      (φ (0, 1) • LinearMap.snd ℚ ℚ ℚ) (a, b) = b * φ (0, 1) := by simp [mul_comm]
      _ = φ (a, 0) + b * φ (0, 1) := by rw [ha, zero_add]
      _ = φ ((a, 0) + b • (0, 1)) := by rw [map_add, map_smul, smul_eq_mul]
      _ = φ (a, b) := by rw [← hb]
  · rintro ⟨c, rfl⟩ _ ⟨a, rfl⟩
    simp

/-- Concrete witness on `ℚ × ℚ`: `(span ℚ {snd}).matlisPreorthogonal = range inl`. -/
theorem matlisPreorthogonal_span_snd_rat :
    (Submodule.span ℚ ({LinearMap.snd ℚ ℚ ℚ} : Set ((ℚ × ℚ) →ₗ[ℚ] ℚ))).matlisPreorthogonal =
      LinearMap.range (LinearMap.inl ℚ ℚ ℚ) := by
  ext ⟨a, b⟩
  simp only [matlisPreorthogonal_span, Set.mem_singleton_iff, iInf_iInf_eq_left,
    LinearMap.mem_ker, LinearMap.snd_apply, LinearMap.mem_range, LinearMap.inl_apply, Prod.mk.injEq]
  exact ⟨fun hb ↦ ⟨a, rfl, hb.symm⟩, fun ⟨_, _, hb⟩ ↦ hb.symm⟩

/-- Non-vacuity and non-tautology witness for `Submodule.matlisOrthogonal` on `(ℚ × ℚ) →ₗ[ℚ] ℚ`. -/
theorem exists_mem_and_notMem_matlisOrthogonal_rat :
    (∃ φ : (ℚ × ℚ) →ₗ[ℚ] ℚ, φ ∈ (LinearMap.range (LinearMap.inl ℚ ℚ ℚ)).matlisOrthogonal ℚ ∧
      φ ≠ 0) ∧
    (∃ ψ : (ℚ × ℚ) →ₗ[ℚ] ℚ, ψ ∉ (LinearMap.range (LinearMap.inl ℚ ℚ ℚ)).matlisOrthogonal ℚ) := by
  refine ⟨⟨LinearMap.snd ℚ ℚ ℚ, ?_, fun h ↦ one_ne_zero (LinearMap.congr_fun h (0, 1))⟩,
    ⟨LinearMap.fst ℚ ℚ ℚ, ?_⟩⟩
  · rw [mem_matlisOrthogonal_iff]
    rintro _ ⟨a, rfl⟩; rfl
  · rw [mem_matlisOrthogonal_iff]
    exact fun h ↦ one_ne_zero (h (1, 0) ⟨1, rfl⟩)

/-- Non-vacuity and non-tautology witness for `Submodule.matlisPreorthogonal` on `ℚ × ℚ`. -/
theorem exists_mem_and_notMem_matlisPreorthogonal_rat :
    (∃ x : ℚ × ℚ,
      x ∈ (Submodule.span ℚ ({LinearMap.snd ℚ ℚ ℚ} : Set ((ℚ × ℚ) →ₗ[ℚ] ℚ))).matlisPreorthogonal ∧
      x ≠ 0) ∧
    (∃ y : ℚ × ℚ, y ∉ (Submodule.span ℚ
      ({LinearMap.snd ℚ ℚ ℚ} : Set ((ℚ × ℚ) →ₗ[ℚ] ℚ))).matlisPreorthogonal) := by
  refine ⟨⟨(1, 0), ?_, fun h ↦ one_ne_zero (congrArg Prod.fst h)⟩, ⟨(0, 1), ?_⟩⟩
  · rw [matlisPreorthogonal_span_snd_rat]
    exact ⟨1, rfl⟩
  · rw [matlisPreorthogonal_span_snd_rat]
    rintro ⟨_, ha⟩
    exact zero_ne_one (congrArg Prod.snd ha)

end Submodule
