module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.Algebra.Module.Torsion.QuotientLinearMap

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.Algebra.Module.Injective.Hom

/-!
# Schenzel–Simon Torsion-Dual Tensor Formula

This module establishes the Schenzel–Simon torsion-dual tensor formula over a commutative ring `R`,
identifying the quotient tensor product `(R ⧸ I) ⊗[R] (M →ₗ[R] E)` and the quotient dual
`(M →ₗ[R] E) ⧸ (I • ⊤)` with the `E`-dual of the `I`-torsion submodule
`Submodule.torsionBySet R M I →ₗ[R] E` and of the cyclic-quotient `Hom` module
`((R ⧸ I) →ₗ[R] M) →ₗ[R] E` whenever `I` is a finitely generated ideal and `E` is an injective
`R`-module. All results are proved under standard Lean axioms.

1. **Kernel of restriction to the `I`-torsion submodule**:
   - Unconditional inclusion `Ideal.smul_top_le_ker_lcomp_torsionBySet_subtype` showing that
     `I • (⊤ : Submodule R (M →ₗ[R] E))` vanishes upon restriction to
     `Submodule.torsionBySet R M I` for every ideal `I` and modules `M`, `E`.
   - Surjectivity `Ideal.surjective_lcomp_torsionBySet_subtype` and exact kernel identity
     `Ideal.ker_lcomp_torsionBySet_subtype_of_fg` when `I` is finitely generated (`hI : I.FG`) and
     `E` is injective (`[Module.Injective R E]`, with `M E : Type v` and no `Small` hypothesis).
2. **Canonical `R`-linear equivalences**:
   - `Ideal.quotSMulDualEquivTorsionBySetDual`:
     `((M →ₗ[R] E) ⧸ (I • ⊤)) ≃ₗ[R] (Submodule.torsionBySet R M I →ₗ[R] E)`
   - `Ideal.quotTensorDualEquivTorsionBySetDual`:
     `((R ⧸ I) ⊗[R] (M →ₗ[R] E)) ≃ₗ[R] (Submodule.torsionBySet R M I →ₗ[R] E)`
   - `Ideal.quotTensorDualEquivQuotientHomDual`:
     `((R ⧸ I) ⊗[R] (M →ₗ[R] E)) ≃ₗ[R] (((R ⧸ I) →ₗ[R] M) →ₗ[R] E)`
3. **Cross-universe specializations** (`M : Type v`, `E : Type w`, `[Small.{w} R]`):
   - `Ideal.surjective_lcomp_torsionBySet_subtype_univ`,
     `Ideal.ker_lcomp_torsionBySet_subtype_of_fg_univ`,
     `Ideal.quotSMulDualEquivTorsionBySetDualUniv`,
     `Ideal.quotTensorDualEquivTorsionBySetDualUniv`,
     `Ideal.quotTensorDualEquivQuotientHomDualUniv`.

## Main declarations

* `Ideal.smul_top_le_ker_lcomp_torsionBySet_subtype`
* `Ideal.surjective_lcomp_torsionBySet_subtype`
* `Ideal.ker_lcomp_torsionBySet_subtype_of_fg`
* `Ideal.quotSMulDualEquivTorsionBySetDual`
* `Ideal.quotTensorDualEquivTorsionBySetDual`
* `Ideal.quotTensorDualEquivQuotientHomDual`
* `Ideal.surjective_lcomp_torsionBySet_subtype_univ`
* `Ideal.ker_lcomp_torsionBySet_subtype_of_fg_univ`
* `Ideal.quotSMulDualEquivTorsionBySetDualUniv`
* `Ideal.quotTensorDualEquivTorsionBySetDualUniv`
* `Ideal.quotTensorDualEquivQuotientHomDualUniv`

## References

* Sholastica Luambano, David Ssevviiri, *Locally prime modules*, arXiv:2602.18804 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped TensorProduct

universe u v w

namespace Ideal

section SchenzelSimon

variable {R : Type u} [CommRing R]

/-- **Unconditional inclusion into the torsion-restriction kernel.** For any ideal `I` of a
commutative ring `R` and any `R`-modules `M` and `E`, the submodule `I • ⊤` of `M →ₗ[R] E` vanishes
upon restriction along `(Submodule.torsionBySet R M I).subtype`. -/
theorem smul_top_le_ker_lcomp_torsionBySet_subtype (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] (E : Type w) [AddCommGroup E] [Module R E] :
    I • (⊤ : Submodule R (M →ₗ[R] E)) ≤
      LinearMap.ker ((Submodule.torsionBySet R M I).subtype.lcomp R E) := by
  rw [Submodule.smul_le]
  intro a ha g _
  rw [LinearMap.mem_ker]
  ext x
  simp only [LinearMap.lcomp_apply', LinearMap.comp_apply, Submodule.subtype_apply,
    LinearMap.smul_apply, ← LinearMap.map_smul, LinearMap.zero_apply]
  have hx0 : (⟨a, ha⟩ : (I : Set R)) • (x : M) = 0 :=
    (Submodule.mem_torsionBySet_iff _ _).mp x.property ⟨a, ha⟩
  change g ((⟨a, ha⟩ : (I : Set R)) • (x : M)) = 0
  rw [hx0, map_zero]

private def torsionPi {M : Type v} [AddCommGroup M] [Module R M]
    (s : Finset R) (e : Fin s.card ≃ s) : M →ₗ[R] (Fin s.card → M) :=
  LinearMap.pi fun i ↦ LinearMap.lsmul R M (e i).val

private lemma ker_torsionPi {M : Type v} [AddCommGroup M] [Module R M] {I : Ideal R}
    {s : Finset R} (hs : Ideal.span (s : Set R) = I) (e : Fin s.card ≃ s) :
    LinearMap.ker (torsionPi s e : M →ₗ[R] (Fin s.card → M)) = Submodule.torsionBySet R M I := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_torsionBySet_iff]
  refine ⟨fun hx ⟨a, ha⟩ ↦ ?_, fun hx ↦ funext fun i ↦
    hx ⟨(e i).val, hs ▸ Submodule.subset_span (e i).property⟩⟩
  suffices ∀ b ∈ Ideal.span (s : Set R), b • x = 0 from this a (hs.symm ▸ ha)
  intro b hb
  induction hb using Submodule.span_induction with
  | mem g hg =>
    have := congrFun hx (e.symm ⟨g, hg⟩)
    simpa only [torsionPi, LinearMap.pi_apply, LinearMap.lsmul_apply, Equiv.apply_symm_apply,
      Pi.zero_apply] using this
  | zero => exact zero_smul R x
  | add c d _ _ hc hd => rw [add_smul, hc, hd, add_zero]
  | smul r c _ hc => rw [smul_eq_mul, mul_smul, hc, smul_zero]

private lemma mem_smul_top_of_comp_torsionPi {M : Type v} [AddCommGroup M] [Module R M]
    {E : Type w} [AddCommGroup E] [Module R E] {I : Ideal R} {s : Finset R}
    (hs : Ideal.span (s : Set R) = I) (e : Fin s.card ≃ s)
    {f : M →ₗ[R] E} (Φ : (Fin s.card → M) →ₗ[R] E)
    (hΦ : ∀ x : M, Φ (torsionPi s e x) = f x) :
    f ∈ I • (⊤ : Submodule R (M →ₗ[R] E)) := by
  have hf_eq : f = ∑ i : Fin s.card, (e i).val •
      (Φ.comp (LinearMap.single R (fun _ : Fin s.card ↦ M) i)) := by
    ext x
    rw [← hΦ x, LinearMap.sum_apply]
    conv_lhs => rw [← Finset.univ_sum_single (torsionPi s e x), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change Φ (LinearMap.single R (fun _ : Fin s.card ↦ M) i ((e i).val • x)) =
      (e i).val • Φ (LinearMap.single R (fun _ : Fin s.card ↦ M) i x)
    rw [map_smul, map_smul]
  rw [hf_eq]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem_smul (hs ▸ Submodule.subset_span (e i).property) Submodule.mem_top

section InjectiveTarget

variable (M E : Type v) [AddCommGroup M] [Module R M]
  [AddCommGroup E] [Module R E] [Module.Injective R E]

/-- Restricting `M →ₗ[R] E` into an injective `R`-module `E` along
`(Submodule.torsionBySet R M I).subtype` is surjective for every ideal `I`. -/
theorem surjective_lcomp_torsionBySet_subtype (I : Ideal R) :
    Function.Surjective ((Submodule.torsionBySet R M I).subtype.lcomp R E) := fun g ↦ by
  obtain ⟨h, hh⟩ := Module.Injective.out (Submodule.torsionBySet R M I).subtype
    (Submodule.injective_subtype _) g
  exact ⟨h, LinearMap.ext hh⟩

/-- **Exact kernel of restriction to the `I`-torsion submodule (Schenzel–Simon 2018).**
When `I` is a finitely generated ideal of `R` and `E : Type v` is an injective `R`-module, the
kernel of restriction `(M →ₗ[R] E) →ₗ[R] (Submodule.torsionBySet R M I →ₗ[R] E)` equals
`I • (⊤ : Submodule R (M →ₗ[R] E))`. -/
theorem ker_lcomp_torsionBySet_subtype_of_fg {I : Ideal R} (hI : I.FG) :
    LinearMap.ker ((Submodule.torsionBySet R M I).subtype.lcomp R E) =
      I • (⊤ : Submodule R (M →ₗ[R] E)) := by
  refine le_antisymm ?_ (smul_top_le_ker_lcomp_torsionBySet_subtype I M E)
  obtain ⟨s, hs⟩ := hI
  let e : Fin s.card ≃ s := s.equivFin.symm
  let δ : M →ₗ[R] (Fin s.card → M) := torsionPi s e
  intro f hf
  have hle : LinearMap.ker δ ≤ LinearMap.ker f := by
    rw [ker_torsionPi hs e]
    exact fun x hx ↦ LinearMap.congr_fun (LinearMap.mem_ker.mp hf) ⟨x, hx⟩
  let f₀ : LinearMap.range δ →ₗ[R] E :=
    ((LinearMap.ker δ).liftQ f hle).comp δ.quotKerEquivRange.symm.toLinearMap
  obtain ⟨Φ, hΦ⟩ := Module.Injective.out (LinearMap.range δ).subtype
    (LinearMap.range δ).injective_subtype f₀
  exact mem_smul_top_of_comp_torsionPi hs e Φ fun x ↦ by
    simpa [f₀, LinearMap.quotKerEquivRange_symm_apply_image] using
      hΦ ⟨δ x, LinearMap.mem_range_self δ x⟩

/-- **Schenzel–Simon quotient-dual isomorphism.** For a finitely generated ideal `I` of `R`, any
`R`-module `M : Type v`, and any injective `R`-module `E : Type v`, restriction along
`Submodule.torsionBySet R M I ↪ M` induces a canonical `R`-linear isomorphism
`((M →ₗ[R] E) ⧸ (I • ⊤)) ≃ₗ[R] (Submodule.torsionBySet R M I →ₗ[R] E)`. -/
def quotSMulDualEquivTorsionBySetDual {I : Ideal R} (hI : I.FG) :
    ((M →ₗ[R] E) ⧸ (I • (⊤ : Submodule R (M →ₗ[R] E)))) ≃ₗ[R]
      (Submodule.torsionBySet R M I →ₗ[R] E) :=
  (Submodule.quotEquivOfEq _ _ (ker_lcomp_torsionBySet_subtype_of_fg M E hI)).symm ≪≫ₗ
    ((Submodule.torsionBySet R M I).subtype.lcomp R E).quotKerEquivOfSurjective
      (surjective_lcomp_torsionBySet_subtype M E I)

/-- Explicit definition of `Ideal.quotSMulDualEquivTorsionBySetDual`. -/
theorem quotSMulDualEquivTorsionBySetDual_def {I : Ideal R} (hI : I.FG) :
    quotSMulDualEquivTorsionBySetDual M E hI =
      ((Submodule.quotEquivOfEq _ _ (ker_lcomp_torsionBySet_subtype_of_fg M E hI)).symm ≪≫ₗ
        ((Submodule.torsionBySet R M I).subtype.lcomp R E).quotKerEquivOfSurjective
          (surjective_lcomp_torsionBySet_subtype M E I)) := by
  rfl

/-- Evaluating `Ideal.quotSMulDualEquivTorsionBySetDual` on a quotient class restricts `f` to
`Submodule.torsionBySet R M I`. -/
@[simp, grind =]
theorem quotSMulDualEquivTorsionBySetDual_mk_apply {I : Ideal R} (hI : I.FG)
    (f : M →ₗ[R] E) (x : Submodule.torsionBySet R M I) :
    quotSMulDualEquivTorsionBySetDual M E hI (Submodule.Quotient.mk f) x = f x.val := by
  rfl

/-- Evaluating the inverse of `Ideal.quotSMulDualEquivTorsionBySetDual` on the restriction of `f`
recovers `Submodule.Quotient.mk f`. -/
@[simp]
theorem quotSMulDualEquivTorsionBySetDual_symm_comp_subtype {I : Ideal R} (hI : I.FG)
    (f : M →ₗ[R] E) :
    (quotSMulDualEquivTorsionBySetDual M E hI).symm
        (f.comp (Submodule.torsionBySet R M I).subtype) = Submodule.Quotient.mk f := by
  exact (quotSMulDualEquivTorsionBySetDual M E hI).symm_apply_eq.mpr rfl

/-- **Schenzel–Simon tensor-to-torsion-dual isomorphism (Schenzel–Simon 2018).** For a finitely
generated ideal `I` of `R`, any `R`-module `M : Type v`, and any injective `R`-module `E : Type v`,
there is a canonical `R`-linear isomorphism
`((R ⧸ I) ⊗[R] (M →ₗ[R] E)) ≃ₗ[R] (Submodule.torsionBySet R M I →ₗ[R] E)`. -/
def quotTensorDualEquivTorsionBySetDual {I : Ideal R} (hI : I.FG) :
    ((R ⧸ I) ⊗[R] (M →ₗ[R] E)) ≃ₗ[R] (Submodule.torsionBySet R M I →ₗ[R] E) :=
  TensorProduct.quotTensorEquivQuotSMul (M →ₗ[R] E) I ≪≫ₗ
    quotSMulDualEquivTorsionBySetDual M E hI

/-- Explicit definition of `Ideal.quotTensorDualEquivTorsionBySetDual`. -/
theorem quotTensorDualEquivTorsionBySetDual_def {I : Ideal R} (hI : I.FG) :
    quotTensorDualEquivTorsionBySetDual M E hI =
      (TensorProduct.quotTensorEquivQuotSMul (M →ₗ[R] E) I ≪≫ₗ
        quotSMulDualEquivTorsionBySetDual M E hI) := by
  rfl

/-- Action of `Ideal.quotTensorDualEquivTorsionBySetDual` on pure tensors. -/
@[simp, grind =]
theorem quotTensorDualEquivTorsionBySetDual_mk_tmul_apply {I : Ideal R} (hI : I.FG)
    (r : R) (f : M →ₗ[R] E) (x : Submodule.torsionBySet R M I) :
    quotTensorDualEquivTorsionBySetDual M E hI (Ideal.Quotient.mk I r ⊗ₜ[R] f) x =
      r • f x.val := by
  simp [quotTensorDualEquivTorsionBySetDual]

/-- Action of `(Ideal.quotTensorDualEquivTorsionBySetDual M E hI).symm` on restrictions. -/
@[simp]
theorem quotTensorDualEquivTorsionBySetDual_symm_comp_subtype {I : Ideal R} (hI : I.FG)
    (f : M →ₗ[R] E) :
    (quotTensorDualEquivTorsionBySetDual M E hI).symm
        (f.comp (Submodule.torsionBySet R M I).subtype) = 1 ⊗ₜ[R] f := by
  simp [quotTensorDualEquivTorsionBySetDual]

/-- **Schenzel–Simon tensor-to-cyclic-Hom-dual isomorphism (Schenzel–Simon 2018).** For a finitely
generated ideal `I` of `R`, any `R`-module `M : Type v`, and any injective `R`-module `E : Type v`,
there is a canonical `R`-linear isomorphism
`((R ⧸ I) ⊗[R] (M →ₗ[R] E)) ≃ₗ[R] (((R ⧸ I) →ₗ[R] M) →ₗ[R] E)`. -/
def quotTensorDualEquivQuotientHomDual {I : Ideal R} (hI : I.FG) :
    ((R ⧸ I) ⊗[R] (M →ₗ[R] E)) ≃ₗ[R] (((R ⧸ I) →ₗ[R] M) →ₗ[R] E) :=
  quotTensorDualEquivTorsionBySetDual M E hI ≪≫ₗ
    ((I.quotientLinearMapEquivTorsionBySet M).arrowCongr (LinearEquiv.refl R E)).symm

/-- Explicit definition of `Ideal.quotTensorDualEquivQuotientHomDual`. -/
theorem quotTensorDualEquivQuotientHomDual_def {I : Ideal R} (hI : I.FG) :
    quotTensorDualEquivQuotientHomDual M E hI =
      (quotTensorDualEquivTorsionBySetDual M E hI ≪≫ₗ
        ((I.quotientLinearMapEquivTorsionBySet M).arrowCongr (LinearEquiv.refl R E)).symm) := by
  rfl

/-- Action of `Ideal.quotTensorDualEquivQuotientHomDual` on pure tensors. -/
@[simp, grind =]
theorem quotTensorDualEquivQuotientHomDual_mk_tmul_apply {I : Ideal R} (hI : I.FG)
    (r : R) (f : M →ₗ[R] E) (φ : (R ⧸ I) →ₗ[R] M) :
    quotTensorDualEquivQuotientHomDual M E hI (Ideal.Quotient.mk I r ⊗ₜ[R] f) φ =
      r • f (φ 1) := by
  simp [quotTensorDualEquivQuotientHomDual]

end InjectiveTarget

section CrossUniverse

variable (M : Type v) [AddCommGroup M] [Module R M]
  (E : Type w) [AddCommGroup E] [Module R E] [Small.{w} R] [Module.Injective R E]

/-- Cross-universe version of `Ideal.surjective_lcomp_torsionBySet_subtype` for `M : Type v` and
`E : Type w` under `[Small.{w} R]`. -/
theorem surjective_lcomp_torsionBySet_subtype_univ (I : Ideal R) :
    Function.Surjective ((Submodule.torsionBySet R M I).subtype.lcomp R E) := by
  exact fun g ↦ Module.Injective.extension_property R E _ _
    (Submodule.torsionBySet R M I).subtype (Submodule.injective_subtype _) g

/-- Cross-universe version of `Ideal.ker_lcomp_torsionBySet_subtype_of_fg` for `M : Type v` and
`E : Type w` under `[Small.{w} R]`. -/
theorem ker_lcomp_torsionBySet_subtype_of_fg_univ {I : Ideal R} (hI : I.FG) :
    LinearMap.ker ((Submodule.torsionBySet R M I).subtype.lcomp R E) =
      I • (⊤ : Submodule R (M →ₗ[R] E)) := by
  refine le_antisymm ?_ (smul_top_le_ker_lcomp_torsionBySet_subtype I M E)
  obtain ⟨s, hs⟩ := hI
  let e : Fin s.card ≃ s := s.equivFin.symm
  let δ : M →ₗ[R] (Fin s.card → M) := torsionPi s e
  intro f hf
  have hle : LinearMap.ker δ ≤ LinearMap.ker f := by
    rw [ker_torsionPi hs e]
    exact fun x hx ↦ LinearMap.congr_fun (LinearMap.mem_ker.mp hf) ⟨x, hx⟩
  obtain ⟨Φ, hΦ⟩ := (LinearMap.exists_comp_eq_iff_ker_le δ f).mpr hle
  exact mem_smul_top_of_comp_torsionPi hs e Φ fun x ↦ LinearMap.congr_fun hΦ x

/-- Cross-universe version of `Ideal.quotTensorDualEquivTorsionBySetDual` for `M : Type v` and
`E : Type w` under `[Small.{w} R]`. -/
def quotTensorDualEquivTorsionBySetDualUniv {I : Ideal R} (hI : I.FG) :
    ((R ⧸ I) ⊗[R] (M →ₗ[R] E)) ≃ₗ[R] (Submodule.torsionBySet R M I →ₗ[R] E) :=
  TensorProduct.quotTensorEquivQuotSMul (M →ₗ[R] E) I ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ (ker_lcomp_torsionBySet_subtype_of_fg_univ M E hI)).symm ≪≫ₗ
    ((Submodule.torsionBySet R M I).subtype.lcomp R E).quotKerEquivOfSurjective
      (surjective_lcomp_torsionBySet_subtype_univ M E I)

/-- Explicit definition of `Ideal.quotTensorDualEquivTorsionBySetDualUniv`. -/
theorem quotTensorDualEquivTorsionBySetDualUniv_def {I : Ideal R} (hI : I.FG) :
    quotTensorDualEquivTorsionBySetDualUniv M E hI =
      (TensorProduct.quotTensorEquivQuotSMul (M →ₗ[R] E) I ≪≫ₗ
        (Submodule.quotEquivOfEq _ _ (ker_lcomp_torsionBySet_subtype_of_fg_univ M E hI)).symm ≪≫ₗ
        ((Submodule.torsionBySet R M I).subtype.lcomp R E).quotKerEquivOfSurjective
          (surjective_lcomp_torsionBySet_subtype_univ M E I)) := by
  rfl

/-- Action of `Ideal.quotTensorDualEquivTorsionBySetDualUniv` on pure tensors. -/
@[simp, grind =]
theorem quotTensorDualEquivTorsionBySetDualUniv_mk_tmul_apply {I : Ideal R} (hI : I.FG)
    (r : R) (f : M →ₗ[R] E) (x : Submodule.torsionBySet R M I) :
    quotTensorDualEquivTorsionBySetDualUniv M E hI (Ideal.Quotient.mk I r ⊗ₜ[R] f) x =
      r • f x.val := by
  rw [quotTensorDualEquivTorsionBySetDualUniv_def, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, TensorProduct.quotTensorEquivQuotSMul_mk_tmul]
  rfl

/-- Action of `(Ideal.quotTensorDualEquivTorsionBySetDualUniv M E hI).symm` on restrictions. -/
@[simp]
theorem quotTensorDualEquivTorsionBySetDualUniv_symm_comp_subtype {I : Ideal R} (hI : I.FG)
    (f : M →ₗ[R] E) :
    (quotTensorDualEquivTorsionBySetDualUniv M E hI).symm
        (f.comp (Submodule.torsionBySet R M I).subtype) = 1 ⊗ₜ[R] f := by
  rw [LinearEquiv.symm_apply_eq]
  ext x
  rw [quotTensorDualEquivTorsionBySetDualUniv_def, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  rfl

/-- Cross-universe version of `Ideal.quotTensorDualEquivQuotientHomDual` for `M : Type v` and
`E : Type w` under `[Small.{w} R]`. -/
def quotTensorDualEquivQuotientHomDualUniv {I : Ideal R} (hI : I.FG) :
    ((R ⧸ I) ⊗[R] (M →ₗ[R] E)) ≃ₗ[R] (((R ⧸ I) →ₗ[R] M) →ₗ[R] E) :=
  quotTensorDualEquivTorsionBySetDualUniv M E hI ≪≫ₗ
    ((I.quotientLinearMapEquivTorsionBySet M).arrowCongr (LinearEquiv.refl R E)).symm

/-- Explicit definition of `Ideal.quotTensorDualEquivQuotientHomDualUniv`. -/
theorem quotTensorDualEquivQuotientHomDualUniv_def {I : Ideal R} (hI : I.FG) :
    quotTensorDualEquivQuotientHomDualUniv M E hI =
      (quotTensorDualEquivTorsionBySetDualUniv M E hI ≪≫ₗ
        ((I.quotientLinearMapEquivTorsionBySet M).arrowCongr (LinearEquiv.refl R E)).symm) := by
  rfl

/-- Action of `Ideal.quotTensorDualEquivQuotientHomDualUniv` on pure tensors. -/
@[simp, grind =]
theorem quotTensorDualEquivQuotientHomDualUniv_mk_tmul_apply {I : Ideal R} (hI : I.FG)
    (r : R) (f : M →ₗ[R] E) (φ : (R ⧸ I) →ₗ[R] M) :
    quotTensorDualEquivQuotientHomDualUniv M E hI (Ideal.Quotient.mk I r ⊗ₜ[R] f) φ =
      r • f (φ 1) := by
  simp [quotTensorDualEquivQuotientHomDualUniv]

end CrossUniverse

end SchenzelSimon

end Ideal
