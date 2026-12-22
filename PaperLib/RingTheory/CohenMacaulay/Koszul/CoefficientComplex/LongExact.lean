module

public import PaperLib.RingTheory.CohenMacaulay.Koszul.CoefficientComplex.Basic

import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Degree-zero homology, coefficient long exact sequence, and witnesses

This file develops:
* the natural `R`-linear identifications `H₀(K(φ; N)) ≃ₗ[R] N ⧸ (LinearMap.range φ • ⊤)` and
  `H₀(K(x; N)) ≃ₗ[R] N ⧸ (Ideal.span (Set.range x) • ⊤)`, together with the equivalence
  `Subsingleton (H₀(K(φ; N))) ↔ LinearMap.range φ • ⊤ = ⊤`;
* exactness of `koszulModuleFunctor φ` on short exact sequences of coefficient modules when `M` is
  projective over `R`, the resulting connecting morphisms `δ` and long exact sequence on Koszul
  homology, and naturality of `δ`;
* the degree-one kernel identification `H₁(K(a; N)) ≃ₗ[R] ker (lsmul R N a)` for single-element
  functionals and explicit `[Nontrivial]` torsion and divisibility witnesses over `ℤ`, `ZMod 4`,
  and `ℚ ⧸ ℤ`.

## Main definitions

* `PaperLib.koszulModuleComplex.homologyZeroEquiv`: the canonical `R`-linear isomorphism
  `H₀(K(φ; N)) ≃ₗ[R] N ⧸ (LinearMap.range φ • ⊤)`.
* `PaperLib.koszulModuleComplex.homologyZeroEquivSpan`: the specialization
  `H₀(K(x; N)) ≃ₗ[R] N ⧸ (Ideal.span (Set.range x) • ⊤)` for a finite family `x : ι → R`.
* `PaperLib.koszulModuleComplex.δ`: the connecting homomorphism
  `H_{n+1}(K(φ; S.X₃)) ⟶ H_n(K(φ; S.X₁))` attached to a short exact sequence `S` when `M` is
  projective over `R`.
* `PaperLib.koszulModuleComplex.homologyOneToSpanSingletonEquiv`: the canonical `R`-linear
  isomorphism `H₁(K(a; N)) ≃ₗ[R] ker (lsmul R N a)` for a scalar `a : R`.

## Main results

* `PaperLib.koszulModuleComplex.homologyZeroEquiv_apply`,
  `PaperLib.koszulModuleComplex.homologyZeroEquiv_symm_mk`,
  `PaperLib.koszulModuleComplex.homologyZeroEquivSpan_apply`,
  `PaperLib.koszulModuleComplex.subsingleton_homology_zero_iff`,
  `PaperLib.koszulModuleComplex.homologyZeroEquiv_homologyMap_mapRight_apply`,
  `PaperLib.koszulModuleComplex.homologyZeroEquiv_comp_homologyMap_mapRight`, and
  `PaperLib.koszulModuleComplex.homologyMap_mapRight_zero_surjective`: evaluation formulas,
  vanishing equivalence, naturality in `N`, and surjectivity in degree zero.
* `PaperLib.shortExact_map_koszulModuleFunctor`,
  `PaperLib.koszulModuleComplex.δ_def`, `PaperLib.koszulModuleComplex.δ_comp`,
  `PaperLib.koszulModuleComplex.comp_δ`, `PaperLib.koszulModuleComplex.homology_exact₁`,
  `PaperLib.koszulModuleComplex.homology_exact₂`, `PaperLib.koszulModuleComplex.homology_exact₃`,
  `PaperLib.koszulModuleComplex.exact_δ_homologyMap`,
  `PaperLib.koszulModuleComplex.exact_homologyMap_homologyMap`,
  `PaperLib.koszulModuleComplex.exact_homologyMap_δ`, and
  `PaperLib.koszulModuleComplex.δ_naturality`: exactness of `koszulModuleFunctor φ` for
  projective `M`, categorical and elementwise exactness of the long exact homology sequence,
  and naturality of `δ`.
* `PaperLib.koszulModuleComplex.subsingleton_homology_one_int_two`,
  `PaperLib.koszulModuleComplex.nontrivial_homology_zero_int_two`,
  `PaperLib.koszulModuleComplex.nontrivial_homology_one_zmod_four_two`,
  `PaperLib.koszulModuleComplex.nontrivial_homology_zero_zmod_four_two`, and
  `PaperLib.koszulModuleComplex.exists_smul_top_eq_top_and_nontrivial_homology_one`: concrete
  torsion and divisibility witnesses over `ℤ`, `ZMod 4`, and `ℚ ⧸ ℤ`.

## References

* J.-L. Koszul, *Homologie et cohomologie des algèbres de Lie*,
  Bull. Soc. Math. France **78** (1950), 65–127. DOI: `10.24033/bsmf.1410`.
* W. Bruns and J. Herzog, *Cohen-Macaulay Rings*, Revised ed.,
  Cambridge Stud. Adv. Math. **39**, Cambridge Univ. Press, 1998. ISBN `0-521-56674-6`.
* H. Matsumura, *Commutative Ring Theory*,
  Cambridge Stud. Adv. Math. **8**, Cambridge Univ. Press, 1987. ISBN `978-0-521-36764-6`.
* C. A. Weibel, *An Introduction to Homological Algebra*,
  Cambridge Stud. Adv. Math. **38**, Cambridge Univ. Press, 1994. ISBN `978-0-521-43500-0`.
-/

public section

noncomputable section

universe u v w

namespace PaperLib

open CategoryTheory Limits TauCeti
open scoped TensorProduct

namespace koszulModuleComplex

section HomologyZero

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  (φ : Module.Dual R M) (N : Type w) [AddCommGroup N] [Module R N]

/-- `H₀(K(φ; N))` is the cokernel of `koszulModuleDifferential φ N 0`. -/
private def homologyZeroIso :
    (koszulModuleComplex φ N).homology 0 ≅
      ModuleCat.of R ((⋀[R]^0 M ⊗[R] N) ⧸ LinearMap.range (koszulModuleDifferential φ N 0)) :=
  (koszulModuleComplex φ N).isoHomologyι₀ ≪≫
    (koszulModuleComplex φ N).opcyclesIsoSc' 1 0 0 (by simp) (by simp) ≪≫
      ((koszulModuleComplex φ N).sc' 1 0 0).moduleCatOpcyclesIso

private theorem pOpcycles_comp_homologyZeroIso_hom :
    (koszulModuleComplex φ N).pOpcycles 0 ≫ (koszulModuleComplex φ N).isoHomologyι₀.inv ≫
        (homologyZeroIso φ N).hom =
      ModuleCat.ofHom (LinearMap.range (koszulModuleDifferential φ N 0)).mkQ := by
  have h := ((koszulModuleComplex φ N).pOpcycles_opcyclesIsoSc'_hom_assoc 1 0 0 (by simp)
    (by simp) ((koszulModuleComplex φ N).sc' 1 0 0).moduleCatOpcyclesIso.hom).trans
      ((koszulModuleComplex φ N).sc' 1 0 0).pOpcycles_comp_moduleCatOpcyclesIso_hom
  simp only [homologyZeroIso, Iso.trans_hom, Iso.inv_hom_id_assoc]
  exact h

/-- **Zeroth Koszul homology with module coefficients**:
`H₀(K(φ; N)) ≃ₗ[R] N ⧸ (LinearMap.range φ • ⊤)`. -/
def homologyZeroEquiv :
    (koszulModuleComplex φ N).homology 0 ≃ₗ[R]
      N ⧸ (LinearMap.range φ • (⊤ : Submodule R N)) :=
  (homologyZeroIso φ N).toLinearEquiv ≪≫ₗ
    Submodule.Quotient.equiv _ _
      ((exteriorPower.zeroEquiv R M).rTensor N ≪≫ₗ TensorProduct.lid R N)
      (map_range_koszulModuleDifferential_zero φ N)

/-- `homologyZeroEquiv` sends the homology class of `z ∈ ⋀[R]^0 M ⊗[R] N` to the quotient class of
its image in `N` under `⋀[R]^0 M ⊗[R] N ≃ₗ[R] R ⊗[R] N ≃ₗ[R] N`. -/
@[simp]
theorem homologyZeroEquiv_apply (z : ⋀[R]^0 M ⊗[R] N) :
    homologyZeroEquiv φ N
        ((koszulModuleComplex φ N).isoHomologyι₀.inv.hom
          (((koszulModuleComplex φ N).pOpcycles 0).hom z)) =
      Submodule.Quotient.mk (TensorProduct.lid R N
        (LinearMap.rTensor N (exteriorPower.zeroEquiv R M).toLinearMap z)) := by
  have hz : (homologyZeroIso φ N).hom.hom
      ((koszulModuleComplex φ N).isoHomologyι₀.inv.hom
        (((koszulModuleComplex φ N).pOpcycles 0).hom z)) =
      (LinearMap.range (koszulModuleDifferential φ N 0)).mkQ z :=
    congr(($(pOpcycles_comp_homologyZeroIso_hom φ N)).hom z)
  rw [homologyZeroEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, hz]
  rfl

/-- `(homologyZeroEquiv φ N).symm` sends the quotient class of `y ∈ N` to the homology class of
`(zeroEquiv R M).symm 1 ⊗ₜ[R] y`. -/
@[simp]
theorem homologyZeroEquiv_symm_mk (y : N) :
    (homologyZeroEquiv φ N).symm (Submodule.Quotient.mk y) =
      (koszulModuleComplex φ N).isoHomologyι₀.inv.hom
        (((koszulModuleComplex φ N).pOpcycles 0).hom
          ((exteriorPower.zeroEquiv R M).symm 1 ⊗ₜ[R] y)) := by
  apply (homologyZeroEquiv φ N).injective
  simp

/-- Degree-zero Koszul homology `H₀(K(φ; N))` vanishes if and only if
`LinearMap.range φ • (⊤ : Submodule R N) = ⊤` (without any finite-generation assumption on `N`). -/
theorem subsingleton_homology_zero_iff :
    Subsingleton ((koszulModuleComplex φ N).homology 0) ↔
      LinearMap.range φ • (⊤ : Submodule R N) = ⊤ :=
  (homologyZeroEquiv φ N).toEquiv.subsingleton_congr.trans Submodule.Quotient.subsingleton_iff

/-- **Zeroth Koszul homology of a finite sequence with module coefficients**: for `x : ι → R`,
`H₀(K(x; N)) ≃ₗ[R] N ⧸ (Ideal.span (Set.range x) • ⊤)`. -/
def homologyZeroEquivSpan {ι : Type v} [Fintype ι] (x : ι → R) :
    (koszulModuleComplex (Fintype.linearCombination R x) N).homology 0 ≃ₗ[R]
      N ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule R N)) :=
  homologyZeroEquiv _ N ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by rw [Fintype.range_linearCombination])

/-- Evaluation of `homologyZeroEquivSpan` on a degree-zero chain `z`. -/
@[simp]
theorem homologyZeroEquivSpan_apply {ι : Type v} [Fintype ι] (x : ι → R)
    (z : ⋀[R]^0 (ι → R) ⊗[R] N) :
    homologyZeroEquivSpan N x
        ((koszulModuleComplex (Fintype.linearCombination R x) N).isoHomologyι₀.inv.hom
          (((koszulModuleComplex (Fintype.linearCombination R x) N).pOpcycles 0).hom z)) =
      Submodule.Quotient.mk (TensorProduct.lid R N
        (LinearMap.rTensor N (exteriorPower.zeroEquiv R (ι → R)).toLinearMap z)) := by
  simp [homologyZeroEquivSpan]

variable {N}

/-- Naturality of `homologyZeroEquiv` in the coefficient module `N`, elementwise. -/
@[simp]
theorem homologyZeroEquiv_homologyMap_mapRight_apply {N' : Type w} [AddCommGroup N'] [Module R N']
    (f : N →ₗ[R] N') (c : (koszulModuleComplex φ N).homology 0) :
    homologyZeroEquiv φ N' ((HomologicalComplex.homologyMap (mapRight φ f) 0).hom c) =
      Submodule.mapQ (LinearMap.range φ • ⊤) (LinearMap.range φ • ⊤) f
        (Submodule.smul_top_le_comap_smul_top (LinearMap.range φ) f)
        (homologyZeroEquiv φ N c) := by
  obtain ⟨q, hq⟩ := (homologyZeroEquiv φ N).symm.surjective c
  subst hq
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearEquiv.apply_symm_apply, homologyZeroEquiv_symm_mk]
  have hnat := congr(($(ChainComplex.pOpcycles_comp_isoHomologyι₀_inv_comp_homologyMap
    (mapRight φ f))).hom ((exteriorPower.zeroEquiv R M).symm 1 ⊗ₜ[R] y))
  rw [mapRight_f] at hnat
  have hnat' :
      (HomologicalComplex.homologyMap (mapRight φ f) 0).hom
          ((koszulModuleComplex φ N).isoHomologyι₀.inv.hom
            (((koszulModuleComplex φ N).pOpcycles 0).hom
              ((exteriorPower.zeroEquiv R M).symm 1 ⊗ₜ[R] y))) =
        (koszulModuleComplex φ N').isoHomologyι₀.inv.hom
          (((koszulModuleComplex φ N').pOpcycles 0).hom
            (LinearMap.lTensor (⋀[R]^0 M) f
              ((exteriorPower.zeroEquiv R M).symm 1 ⊗ₜ[R] y))) := hnat
  rw [hnat']
  simp

/-- Naturality of `homologyZeroEquiv` in the coefficient module `N`, as an equality of `R`-linear
maps. -/
theorem homologyZeroEquiv_comp_homologyMap_mapRight {N' : Type w} [AddCommGroup N'] [Module R N']
    (f : N →ₗ[R] N') :
    (homologyZeroEquiv φ N').toLinearMap ∘ₗ
        (HomologicalComplex.homologyMap (mapRight φ f) 0).hom =
      Submodule.mapQ (LinearMap.range φ • ⊤) (LinearMap.range φ • ⊤) f
        (Submodule.smul_top_le_comap_smul_top (LinearMap.range φ) f) ∘ₗ
        (homologyZeroEquiv φ N).toLinearMap :=
  LinearMap.ext (homologyZeroEquiv_homologyMap_mapRight_apply φ f)

/-- A surjective coefficient homomorphism induces a surjection on degree-zero Koszul homology. -/
theorem homologyMap_mapRight_zero_surjective {N' : Type w} [AddCommGroup N'] [Module R N']
    {f : N →ₗ[R] N'} (hf : Function.Surjective f) :
    Function.Surjective (HomologicalComplex.homologyMap (mapRight φ f) 0).hom := by
  intro c'
  obtain ⟨q', hq'⟩ := (homologyZeroEquiv φ N').symm.surjective c'
  subst hq'
  obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ q'
  obtain ⟨y, rfl⟩ := hf y'
  refine ⟨(homologyZeroEquiv φ N).symm (Submodule.Quotient.mk y), ?_⟩
  apply (homologyZeroEquiv φ N').injective
  simp

end HomologyZero

end koszulModuleComplex

section LongExactSequence

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  (φ : Module.Dual R M) [Module.Projective R M]

/-- When `M` is projective over `R`, `koszulModuleFunctor φ` preserves short exact sequences of
coefficient modules. -/
theorem shortExact_map_koszulModuleFunctor {S : ShortComplex (ModuleCat.{max u v w} R)}
    (hS : S.ShortExact) :
    (S.map (koszulModuleFunctor.{u, v, w} φ)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have : Module.Flat R (⋀[R]^n M) := Module.Flat.of_projective
  have hex : Function.Exact
      ((S.map (koszulModuleFunctor.{u, v, w} φ)).map
        (HomologicalComplex.eval _ _ n)).f
      ((S.map (koszulModuleFunctor.{u, v, w} φ)).map
        (HomologicalComplex.eval _ _ n)).g := by
    rw [ShortComplex.map_f, ShortComplex.map_g, ShortComplex.map_f, ShortComplex.map_g,
      HomologicalComplex.eval_map, HomologicalComplex.eval_map,
      koszulModuleFunctor_map, koszulModuleFunctor_map,
      koszulModuleComplex.mapRight_f, koszulModuleComplex.mapRight_f]
    exact Module.Flat.lTensor_exact (⋀[R]^n M)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)
  have hinj : Function.Injective
      ((S.map (koszulModuleFunctor.{u, v, w} φ)).map
        (HomologicalComplex.eval _ _ n)).f := by
    rw [ShortComplex.map_f, ShortComplex.map_f, HomologicalComplex.eval_map,
      koszulModuleFunctor_map, koszulModuleComplex.mapRight_f]
    exact Module.Flat.lTensor_preserves_injective_linearMap S.f.hom hS.moduleCat_injective_f
  have hsurj : Function.Surjective
      ((S.map (koszulModuleFunctor.{u, v, w} φ)).map
        (HomologicalComplex.eval _ _ n)).g := by
    rw [ShortComplex.map_g, ShortComplex.map_g, HomologicalComplex.eval_map,
      koszulModuleFunctor_map, koszulModuleComplex.mapRight_f]
    exact LinearMap.lTensor_surjective (⋀[R]^n M) hS.moduleCat_surjective_g
  exact ModuleCat.shortComplex_shortExact _ hex hinj hsurj

namespace koszulModuleComplex

/-- The connecting morphism `H_{n+1}(K(φ; S.X₃)) ⟶ H_n(K(φ; S.X₁))` in Koszul homology attached
to a short exact sequence `S` of coefficient `R`-modules when `M` is projective over `R`. -/
def δ {S : ShortComplex (ModuleCat.{max u v w} R)} (hS : S.ShortExact) (n : ℕ) :
    (koszulModuleComplex φ S.X₃).homology (n + 1) ⟶
      (koszulModuleComplex φ S.X₁).homology n :=
  (shortExact_map_koszulModuleFunctor φ hS).δ (n + 1) n rfl

/-- Definitional unfolding of `koszulModuleComplex.δ`. -/
theorem δ_def {S : ShortComplex (ModuleCat.{max u v w} R)} (hS : S.ShortExact) (n : ℕ) :
    δ φ hS n = (shortExact_map_koszulModuleFunctor φ hS).δ (n + 1) n rfl :=
  (rfl)

/-- The connecting morphism `δ` followed by `H_n(φ; S.f)` is zero. -/
@[reassoc (attr := simp)]
theorem δ_comp {S : ShortComplex (ModuleCat.{max u v w} R)} (hS : S.ShortExact) (n : ℕ) :
    δ φ hS n ≫ HomologicalComplex.homologyMap (mapRight φ S.f.hom) n = 0 :=
  (shortExact_map_koszulModuleFunctor φ hS).δ_comp (n + 1) n rfl

/-- `H_{n+1}(φ; S.g)` followed by the connecting morphism `δ` is zero. -/
@[reassoc (attr := simp)]
theorem comp_δ {S : ShortComplex (ModuleCat.{max u v w} R)} (hS : S.ShortExact) (n : ℕ) :
    HomologicalComplex.homologyMap (mapRight φ S.g.hom) (n + 1) ≫ δ φ hS n = 0 :=
  (shortExact_map_koszulModuleFunctor φ hS).comp_δ (n + 1) n rfl

/-- Exactness of `H_{n+1}(K(φ; S.X₃)) ⟶ H_n(K(φ; S.X₁)) ⟶ H_n(K(φ; S.X₂))` at `H_n(K(φ; S.X₁))`. -/
theorem homology_exact₁ {S : ShortComplex (ModuleCat.{max u v w} R)} (hS : S.ShortExact)
    (n : ℕ) :
    (ShortComplex.mk (δ φ hS n) (HomologicalComplex.homologyMap (mapRight φ S.f.hom) n)
      (δ_comp φ hS n)).Exact :=
  (shortExact_map_koszulModuleFunctor φ hS).homology_exact₁ (n + 1) n rfl

/-- Exactness of `H_n(K(φ; S.X₁)) ⟶ H_n(K(φ; S.X₂)) ⟶ H_n(K(φ; S.X₃))` at `H_n(K(φ; S.X₂))` in
every degree `n : ℕ`. -/
theorem homology_exact₂ {S : ShortComplex (ModuleCat.{max u v w} R)} (hS : S.ShortExact)
    (n : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (mapRight φ S.f.hom) n)
      (HomologicalComplex.homologyMap (mapRight φ S.g.hom) n)
      (by
        rw [← HomologicalComplex.homologyMap_comp, ← mapRight_comp, ← ModuleCat.hom_comp,
          S.zero, ModuleCat.hom_zero, mapRight_zero,
          HomologicalComplex.homologyMap_zero])).Exact :=
  (shortExact_map_koszulModuleFunctor φ hS).homology_exact₂ n

/-- Exactness of `H_{n+1}(K(φ; S.X₂)) ⟶ H_{n+1}(K(φ; S.X₃)) ⟶ H_n(K(φ; S.X₁))` at
`H_{n+1}(K(φ; S.X₃))`. -/
theorem homology_exact₃ {S : ShortComplex (ModuleCat.{max u v w} R)} (hS : S.ShortExact)
    (n : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (mapRight φ S.g.hom) (n + 1)) (δ φ hS n)
      (comp_δ φ hS n)).Exact :=
  (shortExact_map_koszulModuleFunctor φ hS).homology_exact₃ (n + 1) n rfl

/-- Element-level exactness at `H_n(K(φ; S.X₁))` in the Koszul homology long exact sequence. -/
theorem exact_δ_homologyMap {S : ShortComplex (ModuleCat.{max u v w} R)} (hS : S.ShortExact)
    (n : ℕ) :
    Function.Exact (δ φ hS n).hom (HomologicalComplex.homologyMap (mapRight φ S.f.hom) n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (homology_exact₁ φ hS n)

/-- Element-level exactness at `H_n(K(φ; S.X₂))` in the Koszul homology long exact sequence. -/
theorem exact_homologyMap_homologyMap {S : ShortComplex (ModuleCat.{max u v w} R)}
    (hS : S.ShortExact) (n : ℕ) :
    Function.Exact (HomologicalComplex.homologyMap (mapRight φ S.f.hom) n).hom
      (HomologicalComplex.homologyMap (mapRight φ S.g.hom) n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (homology_exact₂ φ hS n)

/-- Element-level exactness at `H_{n+1}(K(φ; S.X₃))` in the Koszul homology long exact sequence. -/
theorem exact_homologyMap_δ {S : ShortComplex (ModuleCat.{max u v w} R)} (hS : S.ShortExact)
    (n : ℕ) :
    Function.Exact (HomologicalComplex.homologyMap (mapRight φ S.g.hom) (n + 1)).hom
      (δ φ hS n).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (homology_exact₃ φ hS n)

/-- Naturality of the connecting morphism `δ` with respect to morphisms `α : S₁ ⟶ S₂` of short
exact sequences of coefficient `R`-modules. -/
@[reassoc]
theorem δ_naturality {S₁ S₂ : ShortComplex (ModuleCat.{max u v w} R)}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (α : S₁ ⟶ S₂) (n : ℕ) :
    δ φ hS₁ n ≫ HomologicalComplex.homologyMap (mapRight φ α.τ₁.hom) n =
      HomologicalComplex.homologyMap (mapRight φ α.τ₃.hom) (n + 1) ≫ δ φ hS₂ n :=
  HomologicalComplex.HomologySequence.δ_naturality
    ((koszulModuleFunctor.{u, v, w} φ).mapShortComplex.map α)
    (shortExact_map_koszulModuleFunctor φ hS₁)
    (shortExact_map_koszulModuleFunctor φ hS₂) (n + 1) n rfl

end koszulModuleComplex

end LongExactSequence

namespace koszulModuleComplex

section SingleElementAndWitnesses

variable {R : Type u} [CommRing R]

private theorem exteriorPower_two_ring_eq_zero (x : ⋀[R]^2 R) : x = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact (Module.subsingleton R _).elim x 0
  · exact exteriorPower.eq_zero_of_finrank_lt 2 (by simp) x

private theorem koszulModuleDifferential_one_toSpanSingleton_eq_zero (a : R) (N : Type w)
    [AddCommGroup N] [Module R N] :
    koszulModuleDifferential (LinearMap.toSpanSingleton R R a) N 1 = 0 := by
  refine TensorProduct.ext' fun x y ↦ ?_
  rw [exteriorPower_two_ring_eq_zero x, TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply]

private def kerDifferentialZeroEquivKerLsmul (a : R) (N : Type w) [AddCommGroup N] [Module R N] :
    LinearMap.ker (koszulModuleDifferential (LinearMap.toSpanSingleton R R a) N 0) ≃ₗ[R]
      LinearMap.ker (LinearMap.lsmul R N a) := by
  let e₁ : (⋀[R]^1 R ⊗[R] N) ≃ₗ[R] N :=
    (exteriorPower.oneEquiv R R).rTensor N ≪≫ₗ TensorProduct.lid R N
  let e₀ : (⋀[R]^0 R ⊗[R] N) ≃ₗ[R] N :=
    (exteriorPower.zeroEquiv R R).rTensor N ≪≫ₗ TensorProduct.lid R N
  have hcomm : ∀ z : ⋀[R]^1 R ⊗[R] N,
      e₀ (koszulModuleDifferential (LinearMap.toSpanSingleton R R a) N 0 z) =
        LinearMap.lsmul R N a (e₁ z) := fun z ↦ by
    refine TensorProduct.inductionOn z (fun x y ↦ ?_) fun u v hu hv ↦ by
      rw [map_add, map_add, map_add, map_add, hu, hv]
    dsimp [e₀, e₁]
    rw [koszulModuleDifferential_tmul, LinearEquiv.rTensor_tmul,
      zeroEquiv_koszulDifferential_zero, TensorProduct.lid_tmul,
      LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm, mul_smul]
  have hmem : ∀ z : ⋀[R]^1 R ⊗[R] N,
      z ∈ LinearMap.ker (koszulModuleDifferential (LinearMap.toSpanSingleton R R a) N 0) ↔
        e₁ z ∈ LinearMap.ker (LinearMap.lsmul R N a) := fun z ↦ by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← hcomm z, map_eq_zero_iff e₀ e₀.injective]
  exact
    { toFun := fun z ↦ ⟨e₁ z.val, (hmem z.val).mp z.property⟩
      invFun := fun y ↦ ⟨e₁.symm y.val, (hmem (e₁.symm y.val)).mpr (by simp)⟩
      left_inv := fun z ↦ Subtype.ext (e₁.symm_apply_apply z.val)
      right_inv := fun y ↦ Subtype.ext (e₁.apply_symm_apply y.val)
      map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add e₁ z₁.val z₂.val)
      map_smul' := fun r z ↦ Subtype.ext (map_smul e₁ r z.val) }

/-- For a single scalar `a : R`, the first Koszul homology of `LinearMap.toSpanSingleton R R a`
with coefficients in `N` is canonically isomorphic to the `a`-torsion submodule
`LinearMap.ker (LinearMap.lsmul R N a)`. -/
def homologyOneToSpanSingletonEquiv (a : R) (N : Type w) [AddCommGroup N] [Module R N] :
    (koszulModuleComplex (LinearMap.toSpanSingleton R R a) N).homology 1 ≃ₗ[R]
      LinearMap.ker (LinearMap.lsmul R N a) := by
  let K := koszulModuleComplex (LinearMap.toSpanSingleton R R a) N
  let S := K.sc' 2 1 0
  have hf : S.f = 0 := by
    change K.d 2 1 = 0
    rw [koszulModuleComplex_d, koszulModuleDifferential_one_toSpanSingleton_eq_zero]
    exact ModuleCat.ofHom_zero
  have hrange : LinearMap.range S.moduleCatToCycles = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨w, rfl⟩
    rw [Submodule.mem_bot]
    apply Subtype.ext
    change S.f.hom w = 0
    rw [hf, ModuleCat.hom_zero, LinearMap.zero_apply]
  exact
    (K.homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫ S.moduleCatHomologyIso).toLinearEquiv ≪≫ₗ
      Submodule.quotEquivOfEqBot _ hrange ≪≫ₗ
      kerDifferentialZeroEquivKerLsmul a N

/-- Over `ℤ`, multiplication by `2 : ℤ` on `ℤ` has vanishing first Koszul homology `H₁(K(2; ℤ))`. -/
theorem subsingleton_homology_one_int_two :
    Subsingleton
      ((koszulModuleComplex (LinearMap.toSpanSingleton ℤ ℤ (2 : ℤ)) ℤ).homology 1) := by
  rw [(homologyOneToSpanSingletonEquiv (2 : ℤ) ℤ).toEquiv.subsingleton_congr]
  refine ⟨fun x y ↦ Subtype.ext ?_⟩
  have hx : (2 : ℤ) • x.val = 0 := LinearMap.mem_ker.mp x.property
  have hy : (2 : ℤ) • y.val = 0 := LinearMap.mem_ker.mp y.property
  rw [smul_eq_mul] at hx hy
  omega

/-- Over `ℤ`, multiplication by `2 : ℤ` on `ℤ` has nontrivial zeroth Koszul homology
`H₀(K(2; ℤ)) ≅ ℤ ⧸ 2ℤ`. -/
theorem nontrivial_homology_zero_int_two :
    Nontrivial
      ((koszulModuleComplex (LinearMap.toSpanSingleton ℤ ℤ (2 : ℤ)) ℤ).homology 0) := by
  rw [(homologyZeroEquiv (LinearMap.toSpanSingleton ℤ ℤ (2 : ℤ)) ℤ).toEquiv.nontrivial_congr]
  refine ⟨⟨Submodule.Quotient.mk (1 : ℤ), 0, fun h ↦ ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero] at h
  have heven : ∀ z ∈ LinearMap.range (LinearMap.toSpanSingleton ℤ ℤ (2 : ℤ)) •
      (⊤ : Submodule ℤ ℤ), (2 : ℤ) ∣ z := fun z hz ↦
    Submodule.smul_induction_on hz
      (fun r ⟨k, hk⟩ y _ ↦ ⟨k * y, by
        rw [← hk, LinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul]
        ring⟩)
      fun a b ha hb ↦ dvd_add ha hb
  obtain ⟨k, hk⟩ := heven 1 h
  omega

/-- Over `ℤ` with coefficients in `ZMod 4`, multiplication by `2 : ℤ` has nontrivial first Koszul
homology `H₁(K(2; ZMod 4)) ≅ 2ℤ ⧸ 4ℤ`. -/
theorem nontrivial_homology_one_zmod_four_two :
    Nontrivial
      ((koszulModuleComplex (LinearMap.toSpanSingleton ℤ ℤ (2 : ℤ)) (ZMod 4)).homology 1) := by
  rw [(homologyOneToSpanSingletonEquiv (2 : ℤ) (ZMod 4)).toEquiv.nontrivial_congr]
  refine ⟨⟨⟨(2 : ZMod 4), ?_⟩, 0, fun h ↦ ?_⟩⟩
  · rw [LinearMap.mem_ker, LinearMap.lsmul_apply]
    decide
  · have hval : (2 : ZMod 4) = 0 := congrArg Subtype.val h
    revert hval
    decide

/-- Over `ℤ` with coefficients in `ZMod 4`, multiplication by `2 : ℤ` has nontrivial zeroth Koszul
homology `H₀(K(2; ZMod 4)) ≅ ℤ ⧸ 2ℤ`. -/
theorem nontrivial_homology_zero_zmod_four_two :
    Nontrivial
      ((koszulModuleComplex (LinearMap.toSpanSingleton ℤ ℤ (2 : ℤ)) (ZMod 4)).homology 0) := by
  rw [(homologyZeroEquiv (LinearMap.toSpanSingleton ℤ ℤ (2 : ℤ)) (ZMod 4)).toEquiv.nontrivial_congr]
  refine ⟨⟨Submodule.Quotient.mk (1 : ZMod 4), 0, fun h1 ↦ ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero] at h1
  have hkill : ∀ w ∈ LinearMap.range (LinearMap.toSpanSingleton ℤ ℤ (2 : ℤ)) •
      (⊤ : Submodule ℤ (ZMod 4)), (2 : ℤ) • w = 0 := fun w hw ↦ by
    refine Submodule.smul_induction_on hw (fun r hr y _ ↦ ?_) (fun a b ha hb ↦ ?_)
    · obtain ⟨k, rfl⟩ := hr
      rw [LinearMap.toSpanSingleton_apply]
      have hk : (2 : ℤ) • ((k • (2 : ℤ)) • y) = k • ((4 : ℤ) • y) := by
        rw [smul_eq_mul, smul_smul, smul_smul]
        congr 1
        ring
      have h4 : (4 : ℤ) • y = 0 := by
        rw [zsmul_eq_mul]
        have hz4 : ((4 : ℤ) : ZMod 4) = 0 := by decide
        rw [hz4, zero_mul]
      rw [hk, h4, smul_zero]
    · rw [smul_add, ha, hb, add_zero]
  have hc : (2 : ℤ) • (1 : ZMod 4) = 0 := hkill 1 h1
  revert hc
  decide

/-- Without `[Module.Finite R N]`, the condition `LinearMap.range φ • (⊤ : Submodule R N) = ⊤`
does not force `H₁(K(φ; N))` to vanish: for `φ = (2 • ·) : ℤ →ₗ[ℤ] ℤ` and the divisible module
`N = ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ)`, one has `2 • N = ⊤` while `H₁(K(2; N))` is
nontrivial (witnessed by the class of `1 / 2 : ℚ`). -/
theorem exists_smul_top_eq_top_and_nontrivial_homology_one :
    let φ : Module.Dual ℤ ℤ := LinearMap.toSpanSingleton ℤ ℤ (2 : ℤ)
    let N := ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ)
    LinearMap.range φ • (⊤ : Submodule ℤ N) = ⊤ ∧
      Nontrivial ((koszulModuleComplex φ N).homology 1) := by
  intro φ N
  constructor
  · rw [eq_top_iff]
    intro q _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have h2 : (2 : ℤ) ∈ LinearMap.range φ :=
      ⟨1, by simp [φ, LinearMap.toSpanSingleton_apply]⟩
    have hmem : (2 : ℤ) • (Submodule.Quotient.mk (x / 2) : N) ∈
        LinearMap.range φ • (⊤ : Submodule ℤ N) :=
      Submodule.smul_mem_smul h2 Submodule.mem_top
    have hx : (2 : ℤ) • (Submodule.Quotient.mk (x / 2) : N) = Submodule.Quotient.mk x := by
      rw [← Submodule.Quotient.mk_smul, zsmul_eq_mul]
      congr 1
      push_cast
      ring
    rwa [hx] at hmem
  · rw [(homologyOneToSpanSingletonEquiv (2 : ℤ) N).toEquiv.nontrivial_congr]
    refine ⟨⟨⟨Submodule.Quotient.mk (1 / 2 : ℚ), ?_⟩, 0, fun h ↦ ?_⟩⟩
    · rw [LinearMap.mem_ker, LinearMap.lsmul_apply, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero]
      refine ⟨1, ?_⟩
      rw [Algebra.linearMap_apply, zsmul_eq_mul]
      norm_num
    · have hval : (Submodule.Quotient.mk (1 / 2 : ℚ) : N) = 0 := congrArg Subtype.val h
      rw [Submodule.Quotient.mk_eq_zero] at hval
      obtain ⟨k, hk⟩ := hval
      rw [Algebra.linearMap_apply, eq_intCast, eq_div_iff (by norm_num)] at hk
      norm_cast at hk
      omega

end SingleElementAndWitnesses

end koszulModuleComplex

end PaperLib
