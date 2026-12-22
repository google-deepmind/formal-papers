/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.LineBundle.CubeIdentity
public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.VeryAmple

import PaperLib.AlgebraicGeometry.AbelianVariety.Torsion
import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.ComparableCover
import TauCeti.AlgebraicGeometry.AffineScheme.Factorial
import TauCeti.AlgebraicGeometry.AffineScheme.Factorization
import TauCeti.AlgebraicGeometry.AffineScheme.PrimesOver
import TauCeti.AlgebraicGeometry.AffineScheme.PullbackOpen
import TauCeti.AlgebraicGeometry.AffineScheme.RelativeHom
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Embedding
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.TwistingSheaf
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Affine
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.DominantPart
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ZeroLocus
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Existence of Very Ample Symmetric Line Bundles after Finite Base Change

Over an arbitrary field `K`, every abelian variety `A` satisfying the Theorem of the Cube over
field extensions admits a finite field extension `L / K` and a very ample, symmetric line-bundle
class `M ∈ Pic(A_L)` (`exists_finiteExtension_veryAmple_symmetric`).

## Proof outline

1. **Symmetric affine open and pure codimension-1 complement**: choose an affine open `U ∋ 0` in
   `A` and symmetrize it to `U₀ := U ⊓ [-1]_A ⁻¹ᵁ U`, which is affine since `A` is separated. Using
   regularity of `A` (smooth over `Spec K`) and Auslander–Buchsbaum UFD stalks, every point outside
   `U₀` specializes from a codimension-1 point outside `U₀` (Hartogs lemma).
2. **Symmetric effective Cartier divisor `D₁` with complement `U₀`**: take the finite product
   `I := ∏ η ∈ S₁, vanishingIdeal (closure {η})` over the finitely many codimension-1 points `η`
   outside `U₀`. Each factor is effective Cartier by factoriality of local rings; `I` is symmetric
   under `[-1]_A`, has support `A \ U₀`, and its divisor line bundle `𝒪_A(D₁) = I^∨` is symmetric
   with canonical global section `s₁` whose nonvanishing locus is `U₀`.
3. **Geometric translation cover and descent to a finite extension `L / K`**: over
   `Ω := AlgebraicClosure K`, the translates `(T_a⁻¹ U₀_Ω) ∩ (T_{-a}⁻¹ U₀_Ω)` for `a ∈ A(Ω)` cover
   every closed point of `A_Ω` (by irreducibility and Jacobson property), hence all of `A_Ω`; by
   quasi-compactness finitely many points `a₁, …, aᵣ ∈ A(Ω)` suffice. Adjoining the coordinates of
   `a₁, …, aᵣ` on affine charts of `A` produces a finite extension `L / K` inside `Ω` over which
   these points descend, and surjectivity of `A_Ω ⟶ A_L` transfers the open cover to `A_L`.
4. **Theorem of the Square, ampleness, and Serre–Grothendieck**: applying the cube hypothesis to
   `M₁_L := p_L^* [𝒪_A(D₁)]` yields `T_{aᵢ}^* M₁_L * T_{-aᵢ}^* M₁_L = M₁_L^2`, providing global
   sections of `M₁_L^2` whose affine nonvanishing loci cover `A_L`. Hence `M₁_L` is ample, and
   Serre–Grothendieck yields `N ≥ 1` with `M := M₁_L^N` both very ample over `L` and symmetric.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_finiteExtension_veryAmple_symmetric`
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open Opposite TopologicalSpace TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open PaperLib.AlgebraicGeometry.AbelianVariety

universe u

noncomputable section

/-! ### Section 1: Hartogs lemma and symmetric effective Cartier divisor -/

section SymmetricEffectiveDivisor

open Order

/-- **Hartogs lemma for UFD stalks on a locally Noetherian integral scheme.** If a rational
function `f ∈ K(X)` is regular at every codimension-one generization `η ⤳ y`, then `f` is regular
at `y`. -/
private lemma mem_range_stalk_of_forall_codimOne {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] {y : X} [UniqueFactorizationMonoid (X.presheaf.stalk y)]
    {f : X.functionField}
    (hf : ∀ η : X, coheight η = 1 → η ⤳ y →
      f ∈ Set.range (algebraMap (X.presheaf.stalk η) X.functionField)) :
    f ∈ Set.range (algebraMap (X.presheaf.stalk y) X.functionField) := by
  let A := X.presheaf.stalk y
  let _ : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  let _ : NormalizedGCDMonoid A := UniqueFactorizationMonoid.toNormalizedGCDMonoid A
  obtain ⟨⟨a₀, ⟨b₀, hb₀_mem⟩⟩, hf_eq⟩ := IsLocalization.surj (nonZeroDivisors A) f
  have hb₀_ne : b₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₀_mem
  let d := gcd a₀ b₀
  obtain ⟨a, ha_eq⟩ := gcd_dvd_left a₀ b₀
  obtain ⟨b, hb_eq⟩ := gcd_dvd_right a₀ b₀
  have ha_eq' : a₀ = d * a := ha_eq
  have hb_eq' : b₀ = d * b := hb_eq
  have hd_ne : d ≠ 0 := fun hd0 ↦ hb₀_ne (by rw [hb_eq', hd0, zero_mul])
  have hb_ne : b ≠ 0 := fun hb0 ↦ hb₀_ne (by rw [hb_eq', hb0, mul_zero])
  have hrel : IsRelPrime a b := by
    intro c hca hcb
    have hcd : d * c ∣ d := by
      have h1 : d * c ∣ a₀ := by rw [ha_eq']; exact mul_dvd_mul_left d hca
      have h2 : d * c ∣ b₀ := by rw [hb_eq']; exact mul_dvd_mul_left d hcb
      exact dvd_gcd h1 h2
    obtain ⟨k, hk⟩ := hcd
    have hck : c * k = 1 := mul_left_cancel₀ hd_ne (by rw [← mul_assoc, ← hk, mul_one])
    exact ⟨⟨c, k, hck, mul_comm c k ▸ hck⟩, rfl⟩
  have hfab : f * algebraMap A X.functionField b = algebraMap A X.functionField a := by
    have hd_map : algebraMap A X.functionField d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A X.functionField)).mpr hd_ne
    apply mul_left_cancel₀ hd_map
    calc algebraMap A X.functionField d * (f * algebraMap A X.functionField b)
        = f * algebraMap A X.functionField (d * b) := by rw [map_mul]; ring
      _ = f * algebraMap A X.functionField b₀ := by rw [← hb_eq']
      _ = algebraMap A X.functionField a₀ := hf_eq
      _ = algebraMap A X.functionField d * algebraMap A X.functionField a := by
          rw [ha_eq', map_mul]
  have hb_unit : IsUnit b := by
    by_contra hbu
    obtain ⟨p, hp_irr, hpb⟩ := WfDvdMonoid.exists_irreducible_factor hbu hb_ne
    have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
    obtain ⟨η, hη_coh, hηy, hη_ideal⟩ :=
      Scheme.exists_comap_stalkSpecializes_maximalIdeal_eq_span_singleton (y := y) hp
    obtain ⟨z, hz⟩ := hf η hη_coh hηy
    let _ := (X.presheaf.stalkSpecializes hηy).hom.toAlgebra
    set 𝔮 := (IsLocalRing.maximalIdeal (X.presheaf.stalk η)).comap
      (X.presheaf.stalkSpecializes hηy).hom
    have hloc : IsLocalization.AtPrime (X.presheaf.stalk η) 𝔮 :=
      Scheme.isLocalization_stalkSpecializes hηy
    obtain ⟨⟨u, ⟨v, hv⟩⟩, hzu⟩ := IsLocalization.surj 𝔮.primeCompl z
    have hv_not : ¬ (p ∣ v) := by
      intro hpv
      apply hv
      rw [hη_ideal, SetLike.mem_coe, Ideal.mem_span_singleton]
      exact hpv
    have hva : v * a = u * b := by
      apply IsFractionRing.injective A X.functionField
      have hspec (x : A) :
          algebraMap (X.presheaf.stalk η) X.functionField (algebraMap A (X.presheaf.stalk η) x) =
            algebraMap A X.functionField x :=
        Scheme.algebraMap_stalkSpecializes hηy x
      have hz_eq : f * algebraMap A X.functionField v = algebraMap A X.functionField u := by
        rw [← hz, ← hspec v, ← map_mul, hzu, hspec u]
      calc algebraMap A X.functionField (v * a)
          = algebraMap A X.functionField v * algebraMap A X.functionField a := map_mul _ _ _
        _ = algebraMap A X.functionField v * (f * algebraMap A X.functionField b) := by rw [hfab]
        _ = (f * algebraMap A X.functionField v) * algebraMap A X.functionField b := by ring
        _ = algebraMap A X.functionField u * algebraMap A X.functionField b := by rw [hz_eq]
        _ = algebraMap A X.functionField (u * b) := (map_mul _ _ _).symm
    have hpdvd : p ∣ v * a := by
      rw [hva]; exact dvd_mul_of_dvd_right hpb u
    rcases hp.dvd_or_dvd hpdvd with hpv | hpa
    · exact hv_not hpv
    · exact hp.not_isUnit (hrel hpa hpb)
  obtain ⟨bu, rfl⟩ := hb_unit
  refine ⟨a * (bu⁻¹ : Aˣ), ?_⟩
  have hbu_ne : algebraMap A X.functionField (bu : A) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A X.functionField)).mpr bu.ne_zero
  apply mul_right_cancel₀ hbu_ne
  rw [hfab, ← map_mul, mul_assoc, Units.inv_mul, mul_one]

/-- **Pure codimension-one complement of a nonempty affine open on a separated regular scheme
locally of finite type over a field.** Every point outside `U₀` specializes from a
codimension-one point outside `U₀`. -/
private lemma exists_codimOne_notMem_specializes_of_isAffineOpen {K : Type u} [Field K]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [IsSeparated (X ↘ Spec (.of K))]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    {U₀ : X.Opens} (hU₀ : IsAffineOpen U₀) [Nonempty U₀] {x : X} (hx : x ∉ U₀) :
    ∃ η : CodimensionOnePoint X, (η : X) ∉ U₀ ∧ (η : X) ⤳ x := by
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  have _ : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of K))
  by_contra hno
  push Not at hno
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have _ : Nonempty V := ⟨⟨x, hxV⟩⟩
  let W : X.Opens := U₀ ⊓ V
  have hW : IsAffineOpen W := hU₀.inf hV
  have _ : Nonempty W :=
    ⟨⟨genericPoint X, Scheme.genericPoint_mem U₀, Scheme.genericPoint_mem V⟩⟩
  let _ : Algebra K Γ(X, V) := ((Scheme.ΓSpecIso (.of K)).inv ≫
    (X ↘ Spec (.of K)).appLE ⊤ V le_top).hom.toAlgebra
  let _ : Algebra K Γ(X, W) := ((Scheme.ΓSpecIso (.of K)).inv ≫
    (X ↘ Spec (.of K)).appLE ⊤ W le_top).hom.toAlgebra
  let resVW : Γ(X, V) ⟶ Γ(X, W) := X.presheaf.map (homOfLE inf_le_right).op
  let _ : Algebra Γ(X, V) Γ(X, W) := resVW.hom.toAlgebra
  have _ : IsScalarTower K Γ(X, V) Γ(X, W) := IsScalarTower.of_algebraMap_eq' <| by
    change ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ W le_top).hom =
      (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ V le_top) ≫ resVW).hom
    congr 1
    rw [Category.assoc]
    congr 1
    exact ((X ↘ Spec (.of K)).appLE_map le_top (homOfLE inf_le_right).op).symm
  have _ : Algebra.FiniteType K Γ(X, W) :=
    (X ↘ Spec (.of K)).finiteType_ΓSpecIso_inv_comp_appLE hW
  have hft : Algebra.FiniteType Γ(X, V) Γ(X, W) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K Γ(X, V) Γ(X, W)
  obtain ⟨Sgen, hSgen⟩ := hft.out
  -- Every generator `g ∈ Sgen ⊆ Γ(X, W)` is regular at every codim-1 `η ⤳ x`, hence in `𝒪_{X,x}`.
  have hgen_stalk (g : Γ(X, W)) :
      X.germToFunctionField W g ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField) := by
    refine mem_range_stalk_of_forall_codimOne fun η hη_coh hηx ↦ ?_
    have hηU₀ : η ∈ U₀ := by
      by_contra hη_not
      exact hno ⟨η, hη_coh⟩ hη_not hηx
    have hηV : η ∈ V := hηx.mem_open V.isOpen hxV
    have hηW : η ∈ W := ⟨hηU₀, hηV⟩
    refine ⟨X.presheaf.germ W η hηW g, ?_⟩
    exact X.algebraMap_germ_eq_germToFunctionField (U := W) (x := η) hηW g
  -- Write each generator's germ in `𝒪_{X,x} = Γ(X, V)_{P_x}` as a fraction with denominator ∉ P_x.
  let _ := X.presheaf.algebra_section_stalk ⟨x, hxV⟩
  have hloc_x : IsLocalization.AtPrime (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hxV⟩
  have hgen_frac (g : Γ(X, W)) :
      ∃ (r : Γ(X, V)) (t : (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl),
        X.germToFunctionField W g * X.germToFunctionField V t.val = X.germToFunctionField V r := by
    obtain ⟨α, hα⟩ := hgen_stalk g
    obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.surj (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl α
    refine ⟨r, t, ?_⟩
    have hmap_V (u : Γ(X, V)) :
        algebraMap (X.presheaf.stalk x) X.functionField (algebraMap Γ(X, V) _ u) =
          X.germToFunctionField V u :=
      X.algebraMap_germ_eq_germToFunctionField (U := V) (x := x) hxV u
    rw [← hα, ← hmap_V t.val, ← map_mul, hrt, hmap_V r]
  choose r_fn t_fn hrt_fn using hgen_frac
  let s : Γ(X, V) := ∏ g ∈ Sgen, (t_fn g).val
  have hs_notMem : s ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by
    classical
    have hprod_not : ∀ T : Finset Γ(X, W),
        (∏ g ∈ T, (t_fn g).val) ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := fun T ↦ by
      induction T using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty]
        exact (hV.primeIdealOf ⟨x, hxV⟩).isPrime.one_notMem
      | insert a S ha ih =>
        rw [Finset.prod_insert ha]
        intro hmem
        rcases (hV.primeIdealOf ⟨x, hxV⟩).isPrime.mem_or_mem hmem with h1 | h2
        · exact (t_fn a).property h1
        · exact ih h2
    exact hprod_not Sgen
  have hxs : x ∈ X.basicOpen s := by
    rw [X.mem_basicOpen s x hxV]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x)
      (hV.primeIdealOf ⟨x, hxV⟩).asIdeal s).mpr hs_notMem
  have _ : Nonempty (X.basicOpen s) := ⟨⟨x, hxs⟩⟩
  have hBs_le : X.basicOpen s ≤ V := X.basicOpen_le s
  have hBs_aff : IsAffineOpen (X.basicOpen s) := hV.basicOpen s
  have hmap_Bs (u : Γ(X, V)) :
      X.germToFunctionField (X.basicOpen s) (X.presheaf.map (homOfLE hBs_le).op u) =
        X.germToFunctionField V u := by
    change (X.presheaf.map (homOfLE hBs_le).op ≫
      X.presheaf.germ (X.basicOpen s) (genericPoint X) _) u =
      X.presheaf.germ V (genericPoint X) _ u
    rw [X.presheaf.germ_res]
  have hmap_W (u : Γ(X, V)) :
      X.germToFunctionField W (resVW u) = X.germToFunctionField V u := by
    change (X.presheaf.map (homOfLE inf_le_right).op ≫
      X.presheaf.germ W (genericPoint X) _) u =
      X.presheaf.germ V (genericPoint X) _ u
    rw [X.presheaf.germ_res]
  -- Every element of `Γ(X, W)` lands in the image of `Γ(X, X.basicOpen s)` inside `K(X)`.
  let Rsub : Subalgebra Γ(X, V) X.functionField :=
    { (X.germToFunctionField (X.basicOpen s)).hom.range with
      algebraMap_mem' := fun a ↦ ⟨X.presheaf.map (homOfLE hBs_le).op a, hmap_Bs a⟩ }
  let φW : Γ(X, W) →ₐ[Γ(X, V)] X.functionField :=
    { toRingHom := (X.germToFunctionField W).hom
      commutes' := hmap_W }
  have hW_mem (g : Γ(X, W)) : X.germToFunctionField W g ∈
      Set.range (X.germToFunctionField (X.basicOpen s)) := by
    have hle : Subalgebra.map φW ⊤ ≤ Rsub := by
      rw [← hSgen, AlgHom.map_adjoin]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨g', hg', rfl⟩
      have htg_dvd : (t_fn g').val ∣ s := Finset.dvd_prod_of_mem (fun u ↦ (t_fn u).val) hg'
      obtain ⟨q, hq⟩ := htg_dvd
      let _ := (X.presheaf.map (homOfLE hBs_le).op).hom.toAlgebra
      have hloc_s : IsLocalization.Away s Γ(X, X.basicOpen s) := hV.isLocalization_basicOpen s
      have hs_unit : IsUnit (X.presheaf.map (homOfLE hBs_le).op s) :=
        IsLocalization.Away.algebraMap_isUnit s
      obtain ⟨su, hsu⟩ := hs_unit
      refine ⟨X.presheaf.map (homOfLE hBs_le).op (r_fn g' * q) * (su⁻¹ : Γ(X, X.basicOpen s)ˣ),
        ?_⟩
      have hs_ne : X.germToFunctionField V s ≠ 0 := by
        intro hs0
        have hs0' : s = 0 := X.germToFunctionField_injective V (hs0.trans (map_zero _).symm)
        exact hs_notMem (hs0' ▸ zero_mem _)
      apply mul_right_cancel₀ hs_ne
      calc X.germToFunctionField (X.basicOpen s)
              (X.presheaf.map (homOfLE hBs_le).op (r_fn g' * q) * (su⁻¹ : Γ(X, X.basicOpen s)ˣ)) *
            X.germToFunctionField V s
          = X.germToFunctionField (X.basicOpen s)
              (X.presheaf.map (homOfLE hBs_le).op (r_fn g' * q) * (su⁻¹ : Γ(X, X.basicOpen s)ˣ) *
                (su : Γ(X, X.basicOpen s))) := by
            rw [← hmap_Bs s, ← hsu, ← map_mul]
        _ = X.germToFunctionField V (r_fn g' * q) := by
            rw [mul_assoc, Units.inv_mul, mul_one, hmap_Bs]
        _ = X.germToFunctionField V (r_fn g') * X.germToFunctionField V q := map_mul _ _ _
        _ = (X.germToFunctionField W g' * X.germToFunctionField V (t_fn g').val) *
              X.germToFunctionField V q := by rw [hrt_fn g']
        _ = X.germToFunctionField W g' * X.germToFunctionField V s := by
            rw [mul_assoc, ← map_mul, ← hq]
    have hmem : φW g ∈ Rsub := hle (Subalgebra.mem_map.mpr ⟨g, Algebra.mem_top, rfl⟩)
    exact hmem
  -- Lift `X.germToFunctionField W` across the injective `X.germToFunctionField (X.basicOpen s)`.
  choose ψ_fun hψ_fun using hW_mem
  have hinj_Bs := X.germToFunctionField_injective (X.basicOpen s)
  let ψ : Γ(X, W) →+* Γ(X, X.basicOpen s) :=
    { toFun := ψ_fun
      map_one' := hinj_Bs (by rw [hψ_fun, map_one, map_one])
      map_mul' := fun a b ↦ hinj_Bs (by rw [hψ_fun, map_mul, map_mul, hψ_fun, hψ_fun])
      map_zero' := hinj_Bs (by rw [hψ_fun, map_zero, map_zero])
      map_add' := fun a b ↦ hinj_Bs (by rw [hψ_fun, map_add, map_add, hψ_fun, hψ_fun]) }
  have hψ_comp : resVW ≫ CommRingCat.ofHom ψ = X.presheaf.map (homOfLE hBs_le).op := by
    ext a
    apply hinj_Bs
    change X.germToFunctionField (X.basicOpen s) (ψ_fun (resVW a)) =
      X.germToFunctionField (X.basicOpen s) (X.presheaf.map (homOfLE hBs_le).op a)
    rw [hψ_fun, hmap_W, hmap_Bs]
  -- Dualize `ψ`: `Spec.map ψ ≫ hW.fromSpec = hBs_aff.fromSpec`, hence `x ∈ X.basicOpen s ⊆ W ⊆ U₀`.
  have hcomm : Spec.map (CommRingCat.ofHom ψ) ≫ hW.fromSpec = hBs_aff.fromSpec := by
    rw [← hV.map_fromSpec hW (homOfLE inf_le_right).op, ← Spec.map_comp_assoc, hψ_comp,
      hV.map_fromSpec hBs_aff (homOfLE hBs_le).op]
  obtain ⟨p, hp⟩ : x ∈ Set.range hBs_aff.fromSpec := hBs_aff.range_fromSpec.symm ▸ hxs
  have hxW : x ∈ (W : Set X) := by
    rw [← hW.range_fromSpec, ← hp, ← hcomm]
    exact ⟨Spec.map (CommRingCat.ofHom ψ) p, rfl⟩
  exact hx hxW.1

/-- Pulling back a vanishing ideal sheaf along an isomorphism of schemes yields the vanishing ideal
sheaf of the preimage closed subset. -/
private lemma vanishingIdeal_comap_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]
    (Z : Closeds Y) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap f =
      Scheme.IdealSheafData.vanishingIdeal
        ⟨f ⁻¹' (Z : Set Y), Z.isClosed.preimage f.continuous⟩ := by
  let Z' : Closeds X := ⟨f ⁻¹' (Z : Set Y), Z.isClosed.preimage f.continuous⟩
  apply le_antisymm
  · rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    intro x hx
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.support_comap, Closeds.coe_preimage]
    simpa [Scheme.IdealSheafData.coe_support_vanishingIdeal] using hx
  · have hback : (Scheme.IdealSheafData.vanishingIdeal Z').comap (inv f) ≤
        Scheme.IdealSheafData.vanishingIdeal Z := by
      rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
      intro y hy
      rw [← SetLike.mem_coe, Scheme.IdealSheafData.support_comap, Closeds.coe_preimage,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]
      change f ((inv f) y) ∈ (Z : Set Y)
      have hff : f ((inv f) y) = y := by
        rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
      rwa [hff]
    have hmono := Scheme.IdealSheafData.comap_mono f hback
    dsimp only at hmono
    rw [← Scheme.IdealSheafData.comap_comp, IsIso.hom_inv_id,
      Scheme.IdealSheafData.comap_id] at hmono
    exact hmono

/-- Every abelian variety `A` over a field `K` admits a symmetric affine open `U₀ ∋ 0` and a
symmetric invertible sheaf `L₁` with a global section `s₁` whose nonvanishing locus is `U₀`. -/
private lemma exists_symmetric_lineBundle_with_affine_nonvanishingLocus
    {K : Type u} [Field K] (A : AbelianVariety K) :
    ∃ (U₀ : A.toScheme.Opens) (_ : IsAffineOpen U₀) (_ : A.zeroPoint ∈ U₀)
      (_ : Hom.toSchemeHom (mulBy A (-1)) ⁻¹ᵁ U₀ = U₀)
      (L₁ : InvertibleSheaf A.toScheme) (s₁ : Γ(L₁.obj, ⊤)),
      L₁.obj.nonvanishingLocus s₁ = U₀ ∧ IsSymmetricLineBundle A (LineBundleClass.mk L₁) := by
  let negA : A.toScheme ⟶ A.toScheme := Hom.toSchemeHom (mulBy A (-1))
  have hneg_sq : negA ≫ negA = 𝟙 A.toScheme := by
    change Hom.toSchemeHom (mulBy A (-1)) ≫ Hom.toSchemeHom (mulBy A (-1)) = 𝟙 A.toScheme
    rw [← Hom.toSchemeHom_comp, ← mulBy_mul, show (-1 : ℤ) * (-1) = 1 by norm_num,
      mulBy_one, Hom.toSchemeHom_id]
  have _ : IsIso negA := ⟨⟨negA, hneg_sq, hneg_sq⟩⟩
  have hneg_zero : negA A.zeroPoint = A.zeroPoint := by
    have hsec : A.zeroSection ≫ negA = A.zeroSection := by
      have h1 : MonObj.one ≫ Hom.toOverHom (mulBy A (-1)) = MonObj.one :=
        IsMonHom.one_hom (Hom.toOverHom (mulBy A (-1)))
      exact congrArg Over.Hom.left h1
    rw [A.zeroPoint_def]
    let pK : Spec (.of K) := IsLocalRing.closedPoint K
    change negA (A.zeroSection pK) = A.zeroSection pK
    rw [← Scheme.Hom.comp_apply, hsec]
  -- Step 1: Build symmetric affine open `U₀ ∋ 0`.
  have _ : A.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated A.toOver.hom
  obtain ⟨U, hU, h0U, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top A.zeroPoint)
  let U₀ : A.toScheme.Opens := U ⊓ negA ⁻¹ᵁ U
  have hU₀_aff : IsAffineOpen U₀ := hU.inf (hU.preimage negA)
  have h0U₀ : A.zeroPoint ∈ U₀ := ⟨h0U, by change negA A.zeroPoint ∈ U; rwa [hneg_zero]⟩
  have _ : Nonempty U₀ := ⟨⟨A.zeroPoint, h0U₀⟩⟩
  have hU₀_sym : negA ⁻¹ᵁ U₀ = U₀ := by
    ext x
    change (negA x ∈ U ∧ negA (negA x) ∈ U) ↔ (x ∈ U ∧ negA x ∈ U)
    have hxx : negA (negA x) = x := by rw [← Scheme.Hom.comp_apply, hneg_sq]; rfl
    rw [hxx, and_comm]
  -- Step 2: Regularity and UFD stalks on `A`.
  have _ : IsNoetherian A.toScheme := isNoetherian_of_finiteType A.toOver.hom
  have _ : ∀ x : A.toScheme, IsRegularLocalRing (A.toScheme.presheaf.stalk x) := fun x ↦
    isRegularLocalRing_stalk_of_smooth A.toOver.hom x
  have _ : ∀ x : A.toScheme, UniqueFactorizationMonoid (A.toScheme.presheaf.stalk x) := fun _ ↦
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
  -- Step 3: Finite set of codimension-1 points outside `U₀` and product Cartier ideal `I`.
  have hS₁_fin : {η : CodimensionOnePoint A.toScheme | (η : A.toScheme) ∉ U₀}.Finite :=
    CodimensionOnePoint.finite_setOfPred_notMem U₀
  let S₁ : Finset (CodimensionOnePoint A.toScheme) := hS₁_fin.toFinset
  let primeIdeal (η : CodimensionOnePoint A.toScheme) : A.toScheme.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal ⟨closure {(η : A.toScheme)}, isClosed_closure⟩
  have hprime_ec (η : CodimensionOnePoint A.toScheme) : (primeIdeal η).IsEffectiveCartier :=
    Scheme.IdealSheafData.isEffectiveCartier_vanishingIdeal_closure_singleton η.property
  let I : A.toScheme.IdealSheafData := ∏ η ∈ S₁, primeIdeal η
  have hI : I.IsEffectiveCartier := TauCeti.isEffectiveCartier_prod fun η _ ↦ hprime_ec η
  -- Support of `I` is exactly `U₀ᶜ`.
  have hI_supp : I.support.compl = U₀ := by
    ext x
    change x ∉ I.support ↔ x ∈ U₀
    rw [Scheme.IdealSheafData.support_finset_prod]
    constructor
    · intro hxI
      by_contra hxU₀
      let _ : Scheme.Over A.toScheme (Spec (.of K)) := ⟨A.toOver.hom⟩
      have _ : LocallyOfFiniteType (A.toScheme ↘ Spec (.of K)) :=
        inferInstanceAs (LocallyOfFiniteType A.toOver.hom)
      have _ : IsSeparated (A.toScheme ↘ Spec (.of K)) :=
        inferInstanceAs (IsSeparated A.toOver.hom)
      obtain ⟨η, hηU₀, hηx⟩ :=
        exists_codimOne_notMem_specializes_of_isAffineOpen (K := K) hU₀_aff hxU₀
      have hηS₁ : η ∈ S₁ := hS₁_fin.mem_toFinset.mpr hηU₀
      have hxη : x ∈ (primeIdeal η).support := by
        rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk,
          ← specializes_iff_mem_closure]
        exact hηx
      exact hxI ((Finset.le_sup (f := fun η ↦ (primeIdeal η).support) hηS₁) hxη)
    · intro hxU₀ hxI
      have hxI' : x ∈ (⋃ η ∈ S₁, ((primeIdeal η).support : Set A.toScheme)) := by
        have hcoe : ((S₁.sup fun η ↦ (primeIdeal η).support : Closeds A.toScheme) :
            Set A.toScheme) = ⋃ η ∈ S₁, ((primeIdeal η).support : Set A.toScheme) := by
          classical
          induction S₁ using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sup_insert, ih]
        exact hcoe ▸ hxI
      rcases Set.mem_iUnion₂.mp hxI' with ⟨η, hηS₁, hxη⟩
      have hηU₀ : (η : A.toScheme) ∉ U₀ := hS₁_fin.mem_toFinset.mp hηS₁
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk,
        ← specializes_iff_mem_closure] at hxη
      exact hηU₀ (hxη.mem_open U₀.isOpen hxU₀)
  -- `I` is invariant under `negA`.
  have hneg_coh (η : CodimensionOnePoint A.toScheme) : coheight (negA η.val) = 1 := by
    rw [coheight_eq_of_isOpenImmersion negA, η.property]
  have hneg_invol (z : A.toScheme) : negA (negA z) = z := by
    rw [← Scheme.Hom.comp_apply, hneg_sq]; rfl
  have hI_sym : I.comap negA = I := by
    rw [Scheme.IdealSheafData.comap_prod]
    refine Finset.prod_bij (fun η _ ↦ ⟨negA η.val, hneg_coh η⟩) ?_ ?_ ?_ ?_
    · intro η hη
      rw [Set.Finite.mem_toFinset] at hη ⊢
      intro hmem
      have : (η : A.toScheme) ∈ negA ⁻¹ᵁ U₀ := hmem
      rw [hU₀_sym] at this
      exact hη this
    · intro η₁ _ η₂ _ heq
      apply Subtype.ext
      have h1 : negA η₁.val = negA η₂.val := congrArg Subtype.val heq
      have h2 := congrArg negA h1
      rwa [hneg_invol, hneg_invol] at h2
    · intro η hη
      refine ⟨⟨negA η.val, hneg_coh η⟩, ?_, Subtype.ext (hneg_invol η.val)⟩
      rw [Set.Finite.mem_toFinset] at hη ⊢
      intro hmem
      have : (η : A.toScheme) ∈ negA ⁻¹ᵁ U₀ := hmem
      rw [hU₀_sym] at this
      exact hη this
    · intro η _
      rw [vanishingIdeal_comap_of_isIso negA]
      congr 1
      ext y
      change negA y ∈ closure {(η : A.toScheme)} ↔ y ∈ closure {negA (η : A.toScheme)}
      rw [← specializes_iff_mem_closure, ← specializes_iff_mem_closure]
      constructor
      · intro h
        have h' := h.map negA.continuous
        rwa [hneg_invol] at h'
      · intro h
        have h' := h.map negA.continuous
        rwa [hneg_invol] at h'
  -- Step 4: Take `L₁ := hI.divisorLineBundle` and `s₁ := hI.canonicalSection`.
  refine ⟨U₀, hU₀_aff, h0U₀, hU₀_sym, hI.divisorLineBundle, hI.canonicalSection, ?_, ?_⟩
  · rw [hI.nonvanishingLocus_canonicalSection, hI_supp]
  · rw [isSymmetricLineBundle_iff, hI.mk_divisorLineBundle, LineBundleClass.pullback_inv]
    have hI' : (I.comap negA).IsEffectiveCartier := hI_sym.symm ▸ hI
    have hpull : LineBundleClass.pullback negA (LineBundleClass.mk hI.toInvertibleSheaf) =
        LineBundleClass.mk hI.toInvertibleSheaf := by
      rw [hI.pullback_mk_toInvertibleSheaf hI',
        LineBundleClass.mk_toInvertibleSheaf_congr hI' hI hI_sym]
    exact congrArg Inv.inv hpull

end SymmetricEffectiveDivisor

/-! ### Section 2: Translations, Theorem of the Square, and base-change towers -/

section TranslationsAndTowers

open scoped CategoryTheory.MonObj Hom

variable {K : Type u} [Field K]

/-- Canonical `Over` transport iso for `A.baseChange L`. -/
private def baseChangeOverIso (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    (A.baseChange L).toOver ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj A.toOver :=
  eqToIso (baseChange_toOver A L)

/-- Canonical first projection `(A.baseChange L).toScheme ⟶ A.toScheme`. -/
private def baseChangeProj (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    (A.baseChange L).toScheme ⟶ A.toScheme :=
  (baseChangeOverIso A L).hom.left ≫
    pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))

private lemma baseChangeProj_comp_toOver (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] :
    baseChangeProj A L ≫ A.toOver.hom =
      (A.baseChange L).toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  dsimp only [baseChangeProj]
  rw [Category.assoc, pullback.condition]
  have hw : (baseChangeOverIso A L).hom.left ≫
      pullback.snd A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      (A.baseChange L).toOver.hom := (baseChangeOverIso A L).hom.w
  rw [reassoc_of% hw]

private lemma isPullback_baseChangeProj (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] :
    IsPullback (baseChangeProj A L) (A.baseChange L).toOver.hom A.toOver.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  refine (IsPullback.of_hasPullback A.toOver.hom
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))).of_iso
    ((Over.forget _).mapIso (baseChangeOverIso A L).symm) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · dsimp only [baseChangeProj, Functor.mapIso_hom, Over.forget_map, Iso.symm_hom, Iso.refl_hom]
    have hinv : (baseChangeOverIso A L).inv.left ≫ (baseChangeOverIso A L).hom.left = 𝟙 _ :=
      congrArg Over.Hom.left (baseChangeOverIso A L).inv_hom_id
    rw [← Category.assoc, hinv]
    change pullback.fst _ _ ≫ 𝟙 _ = 𝟙 _ ≫ pullback.fst _ _
    rw [Category.comp_id, Category.id_comp]
  · dsimp only [Functor.mapIso_hom, Over.forget_map, Iso.symm_hom, Iso.refl_hom]
    rw [Category.comp_id]
    exact (baseChangeOverIso A L).inv.w.symm

private lemma baseChangeProj_isAffineHom (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] : IsAffineHom (baseChangeProj A L) :=
  MorphismProperty.of_isPullback (isPullback_baseChangeProj A L).flip inferInstance

private lemma baseChangeProj_zeroSection (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] :
    (A.baseChange L).zeroSection ≫ baseChangeProj A L =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ A.zeroSection := by
  let sL : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have h1 := congrArg (fun u ↦ u.left ≫ pullback.fst A.toOver.hom sL) (baseChange_one A L)
  simp only [Over.comp_left, Category.assoc] at h1
  have h2 : (A.baseChange L).zeroSection ≫ baseChangeProj A L =
      (Functor.LaxMonoidal.ε (Over.pullback sL)).left ≫
        ((Over.pullback sL).map η[A.toOver]).left ≫ pullback.fst A.toOver.hom sL := h1
  rw [h2, Over.ε_pullback_left]
  have hmap : ((Over.pullback sL).map η[A.toOver]).left ≫ pullback.fst A.toOver.hom sL =
      pullback.fst (𝟙 (Spec (.of K))) sL ≫ A.zeroSection := pullback.lift_fst _ _ _
  have hcond : pullback.fst (𝟙 (Spec (.of K))) sL = pullback.snd (𝟙 (Spec (.of K))) sL ≫ sL := by
    simpa only [Category.comp_id] using pullback.condition (f := 𝟙 (Spec (.of K))) (g := sL)
  rw [hmap, hcond, Category.assoc, IsIso.inv_hom_id_assoc]

private lemma mulBy_neg_one_comp_baseChangeProj (A : AbelianVariety K) (L : Type u)
    [Field L] [Algebra K L] :
    Hom.toSchemeHom (mulBy (A.baseChange L) (-1)) ≫ baseChangeProj A L =
      baseChangeProj A L ≫ Hom.toSchemeHom (mulBy A (-1)) := by
  rw [← baseChange_mulBy A L (-1), Hom.toSchemeHom_baseChange]
  dsimp only [baseChangeProj, baseChangeOverIso]
  simp only [Over.comp_left, Category.assoc, eqToIso.hom]
  have hcancel : (eqToHom (baseChange_toOver A L).symm).left ≫
      (eqToHom (baseChange_toOver A L)).left = 𝟙 _ := by
    rw [← Over.comp_left, eqToHom_trans, eqToHom_refl]; rfl
  rw [reassoc_of% hcancel]
  exact congrArg ((eqToHom (baseChange_toOver A L)).left ≫ ·) (pullback.lift_fst _ _ _)

private lemma isSymmetricLineBundle_pullback_baseChangeProj (A : AbelianVariety K) (L : Type u)
    [Field L] [Algebra K L] {M : LineBundleClass A.toScheme} (hM : IsSymmetricLineBundle A M) :
    IsSymmetricLineBundle (A.baseChange L) (LineBundleClass.pullback (baseChangeProj A L) M) := by
  rw [isSymmetricLineBundle_iff] at hM ⊢
  rw [LineBundleClass.pullback_comp, mulBy_neg_one_comp_baseChangeProj,
    ← LineBundleClass.pullback_comp, hM]

private abbrev RatPt (A : AbelianVariety K) : Type u :=
  PointGroup A (𝟙_ (Over (Spec (.of K))))

private def constOver {A : AbelianVariety K} (g : RatPt A) : A.toOver ⟶ A.toOver :=
  CartesianMonoidalCategory.toUnit A.toOver ≫ PointGroup.toPoint g

private def transOver {A : AbelianVariety K} (g : RatPt A) : A.toOver ⟶ A.toOver :=
  𝟙 A.toOver * constOver g

private def transHom {A : AbelianVariety K} (g : RatPt A) : A.toScheme ⟶ A.toScheme :=
  (transOver g).left

private lemma constOver_mul {A : AbelianVariety K} (g₁ g₂ : RatPt A) :
    constOver g₁ * constOver g₂ = constOver (g₁ + g₂) := by
  dsimp only [constOver]; rw [← MonObj.comp_mul, PointGroup.toPoint_add]

private lemma constOver_zero (A : AbelianVariety K) :
    constOver (0 : RatPt A) = 1 := by
  dsimp only [constOver]; rw [PointGroup.toPoint_zero]; rfl

private lemma transOver_comp {A : AbelianVariety K} (g₁ g₂ : RatPt A) :
    transOver g₁ ≫ transOver g₂ = transOver (g₁ + g₂) := by
  dsimp only [transOver]
  rw [MonObj.comp_mul, Category.comp_id]
  have hconst : (𝟙 A.toOver * constOver g₁) ≫ constOver g₂ = constOver g₂ := by
    change (𝟙 A.toOver * constOver g₁) ≫ (toUnit A.toOver ≫ PointGroup.toPoint g₂) = _
    rw [← Category.assoc,
      CartesianMonoidalCategory.toUnit_unique ((𝟙 A.toOver * constOver g₁) ≫ toUnit A.toOver)
        (toUnit A.toOver)]
    rfl
  rw [hconst, _root_.mul_assoc, constOver_mul]

private lemma transOver_zero (A : AbelianVariety K) :
    transOver (0 : RatPt A) = 𝟙 A.toOver := by
  dsimp only [transOver]
  rw [constOver_zero, _root_.mul_one]

private lemma isIso_transHom {A : AbelianVariety K} (g : RatPt A) : IsIso (transHom g) := by
  refine ⟨⟨transHom (-g), ?_, ?_⟩⟩
  · change (transOver g ≫ transOver (-g)).left = 𝟙 A.toScheme
    rw [transOver_comp, add_neg_cancel, transOver_zero]; rfl
  · change (transOver (-g) ≫ transOver g).left = 𝟙 A.toScheme
    rw [transOver_comp, neg_add_cancel, transOver_zero]; rfl

private lemma toPoint_left_comp_transHom {A : AbelianVariety K} (x g : RatPt A) :
    (PointGroup.toPoint x).left ≫ transHom g = (PointGroup.toPoint (x + g)).left := by
  have h : PointGroup.toPoint x ≫ transOver g = PointGroup.toPoint (x + g) := by
    dsimp only [transOver, constOver]
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc,
      CartesianMonoidalCategory.toUnit_unique (PointGroup.toPoint x ≫ toUnit A.toOver) (𝟙 _),
      Category.id_comp, PointGroup.toPoint_add]
  exact congrArg Over.Hom.left h

private lemma toPoint_left_comp_neg {A : AbelianVariety K} (x : RatPt A) :
    (PointGroup.toPoint x).left ≫ Hom.toSchemeHom (mulBy A (-1)) =
      (PointGroup.toPoint (-x)).left := by
  have h : PointGroup.toPoint x ≫ Hom.toOverHom (mulBy A (-1)) = PointGroup.toPoint (-x) := by
    rw [← PointGroup.toPoint_map, PointGroup.map_mulBy]
    simp
  exact congrArg Over.Hom.left h

private lemma pullback_constOver_left {A : AbelianVariety K} (g : RatPt A)
    (M : LineBundleClass A.toScheme) :
    LineBundleClass.pullback (constOver g).left M = 1 := by
  change LineBundleClass.pullback ((toUnit A.toOver).left ≫ (PointGroup.toPoint g).left) M = 1
  rw [← LineBundleClass.pullback_comp]
  have _ : Subsingleton (LineBundleClass (𝟙_ (Over (Spec (.of K)))).left) :=
    LineBundleClass.subsingleton_spec_of_isLocalRing K
  have hspec : LineBundleClass.pullback (PointGroup.toPoint g).left M = 1 := Subsingleton.elim _ _
  rw [hspec, LineBundleClass.pullback_one]

/-- **Theorem of the Square from `SatisfiesCubeIdentity`.** -/
private theorem pullback_transHom_mul_neg {A : AbelianVariety K}
    {M : LineBundleClass A.toScheme} (hcube : SatisfiesCubeIdentity A M) (g : RatPt A) :
    LineBundleClass.pullback (transHom g) M * LineBundleClass.pullback (transHom (-g)) M =
      M ^ 2 := by
  let p12 : A.toOver ⟶ (A.prod A).toOver :=
    CartesianMonoidalCategory.lift (𝟙 A.toOver) (constOver g) ≫ eqToHom (prod_toOver A A).symm
  let ψ : A.toOver ⟶ ((A.prod A).prod A).toOver :=
    CartesianMonoidalCategory.lift p12 (constOver (-g)) ≫
      eqToHom (prod_toOver (A.prod A) A).symm
  have hψ1 : ψ ≫ Hom.toOverHom (cubeProj₁ A) = 𝟙 A.toOver := by
    rw [cubeProj₁_def, Hom.toOverHom_comp, prod.toOverHom_fst, prod.toOverHom_fst]
    dsimp only [ψ, p12]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      lift_fst_assoc, lift_fst]
  have hψ2 : ψ ≫ Hom.toOverHom (cubeProj₂ A) = constOver g := by
    rw [cubeProj₂_def, Hom.toOverHom_comp, prod.toOverHom_fst, prod.toOverHom_snd]
    dsimp only [ψ, p12]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      lift_fst_assoc, lift_snd]
  have hψ3 : ψ ≫ Hom.toOverHom (cubeProj₃ A) = constOver (-g) := by
    rw [cubeProj₃_def, prod.toOverHom_snd]
    dsimp only [ψ]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, lift_snd]
  have h12 : ψ ≫ Hom.toOverHom (cubeProj₁ A * cubeProj₂ A) = transOver g := by
    rw [Hom.toOverHom_mul, MonObj.comp_mul, hψ1, hψ2]; rfl
  have h13 : ψ ≫ Hom.toOverHom (cubeProj₁ A * cubeProj₃ A) = transOver (-g) := by
    rw [Hom.toOverHom_mul, MonObj.comp_mul, hψ1, hψ3]; rfl
  have h23 : ψ ≫ Hom.toOverHom (cubeProj₂ A * cubeProj₃ A) = constOver (0 : RatPt A) := by
    rw [Hom.toOverHom_mul, MonObj.comp_mul, hψ2, hψ3, constOver_mul, add_neg_cancel]
  have h123 : ψ ≫ Hom.toOverHom (cubeProj₁ A * cubeProj₂ A * cubeProj₃ A) = 𝟙 A.toOver := by
    rw [Hom.toOverHom_mul, Hom.toOverHom_mul, MonObj.comp_mul, MonObj.comp_mul, hψ1, hψ2, hψ3,
      _root_.mul_assoc, constOver_mul, add_neg_cancel, constOver_zero, _root_.mul_one]
  have hdef : LineBundleClass.pullback ψ.left (cubeDefect A M) = 1 := by
    rw [satisfiesCubeIdentity_iff.mp hcube, LineBundleClass.pullback_one]
  rw [cubeDefect_def] at hdef
  simp only [LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
    LineBundleClass.pullback_comp] at hdef
  have hleft {f : (A.prod A).prod A ⟶ A} {k : A.toOver ⟶ A.toOver}
      (hk : ψ ≫ Hom.toOverHom f = k) :
      ψ.left ≫ Hom.toSchemeHom f = k.left := congrArg Over.Hom.left hk
  rw [hleft h123, hleft h12, hleft h13, hleft h23, hleft hψ1, hleft hψ2, hleft hψ3,
    Over.id_left, LineBundleClass.pullback_id, pullback_constOver_left, pullback_constOver_left,
    pullback_constOver_left, inv_one, _root_.mul_one, _root_.mul_one, _root_.mul_one] at hdef
  set X := LineBundleClass.pullback (transHom g) M
  set Y := LineBundleClass.pullback (transHom (-g)) M
  change M * X⁻¹ * Y⁻¹ * M = 1 at hdef
  calc X * Y = X * Y * 1 := (_root_.mul_one _).symm
    _ = X * Y * (M * X⁻¹ * Y⁻¹ * M) := by rw [hdef]
    _ = M * (X * X⁻¹) * (Y * Y⁻¹) * M := by ac_rfl
    _ = M ^ 2 := by rw [mul_inv_cancel, mul_inv_cancel, _root_.mul_one, _root_.mul_one, sq]

/-- Extensionality for morphisms into `(A.baseChange L).toScheme`. -/
private lemma baseChange_hom_ext {A : AbelianVariety K} {L : Type u} [Field L] [Algebra K L]
    {Y : Scheme.{u}} {f g : Y ⟶ (A.baseChange L).toScheme}
    (hfst : f ≫ baseChangeProj A L = g ≫ baseChangeProj A L)
    (hsnd : f ≫ (A.baseChange L).toOver.hom = g ≫ (A.baseChange L).toOver.hom) : f = g := by
  have _ : IsIso (baseChangeOverIso A L).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).mapIso (baseChangeOverIso A L)).hom)
  rw [← cancel_mono (baseChangeOverIso A L).hom.left]
  apply pullback.hom_ext
  · simpa only [baseChangeProj, Category.assoc] using hfst
  · have hw : (baseChangeOverIso A L).hom.left ≫
        pullback.snd A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
        (A.baseChange L).toOver.hom := (baseChangeOverIso A L).hom.w
    rw [Category.assoc, Category.assoc, hw, hsnd]

/-- Canonical tower projection `(A.baseChange Ω).toScheme ⟶ (A.baseChange L).toScheme` for a tower
of fields `K → L → Ω`. -/
private def baseChangeTowerProj (A : AbelianVariety K) (L Ω : Type u) [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] :
    (A.baseChange Ω).toScheme ⟶ (A.baseChange L).toScheme :=
  pullback.lift (baseChangeProj A Ω)
    ((A.baseChange Ω).toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L Ω)))
    (by
      rw [baseChangeProj_comp_toOver, Category.assoc, ← Spec.map_comp]
      congr 2
      ext x
      exact IsScalarTower.algebraMap_apply K L Ω x) ≫
    (baseChangeOverIso A L).inv.left

private lemma baseChangeTowerProj_comp_proj (A : AbelianVariety K) (L Ω : Type u)
    [Field L] [Field Ω] [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] :
    baseChangeTowerProj A L Ω ≫ baseChangeProj A L = baseChangeProj A Ω := by
  have hinv : (baseChangeOverIso A L).inv.left ≫ (baseChangeOverIso A L).hom.left = 𝟙 _ :=
    congrArg Over.Hom.left (baseChangeOverIso A L).inv_hom_id
  change (pullback.lift _ _ _ ≫ (baseChangeOverIso A L).inv.left) ≫
    ((baseChangeOverIso A L).hom.left ≫ pullback.fst _ _) = _
  rw [Category.assoc, reassoc_of% hinv, pullback.lift_fst]

private lemma baseChangeTowerProj_comp_toOver (A : AbelianVariety K) (L Ω : Type u)
    [Field L] [Field Ω] [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] :
    baseChangeTowerProj A L Ω ≫ (A.baseChange L).toOver.hom =
      (A.baseChange Ω).toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap L Ω)) := by
  dsimp only [baseChangeTowerProj]
  rw [Category.assoc, (baseChangeOverIso A L).inv.w]
  exact pullback.lift_snd _ _ _

private lemma surjective_baseChangeTowerProj (A : AbelianVariety K) (L Ω : Type u)
    [Field L] [Field Ω] [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] :
    Surjective (baseChangeTowerProj A L Ω) := by
  have hsq : IsPullback (baseChangeTowerProj A L Ω) (A.baseChange Ω).toOver.hom
      (A.baseChange L).toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap L Ω))) := by
    have hbig : IsPullback (baseChangeTowerProj A L Ω ≫ baseChangeProj A L)
        (A.baseChange Ω).toOver.hom A.toOver.hom
        (Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
      rw [baseChangeTowerProj_comp_proj, ← Spec.map_comp]
      have hmap : CommRingCat.ofHom (algebraMap K L) ≫ CommRingCat.ofHom (algebraMap L Ω) =
          CommRingCat.ofHom (algebraMap K Ω) := by
        ext x; exact (IsScalarTower.algebraMap_apply K L Ω x).symm
      rw [hmap]
      exact isPullback_baseChangeProj A Ω
    exact IsPullback.of_right hbig (baseChangeTowerProj_comp_toOver A L Ω)
      (isPullback_baseChangeProj A L)
  have hspec_surj : Surjective (Spec.map (CommRingCat.ofHom (algebraMap L Ω))) :=
    ⟨fun x ↦ ⟨IsLocalRing.closedPoint Ω, Subsingleton.elim _ _⟩⟩
  exact MorphismProperty.of_isPullback hsq.flip hspec_surj

private lemma transHom_comp_baseChangeProj (A : AbelianVariety K) (E : Type u)
    [Field E] [Algebra K E] (b : RatPt (A.baseChange E)) :
    transHom b ≫ baseChangeProj A E =
      pullback.lift (baseChangeProj A E)
        ((A.baseChange E).toOver.hom ≫ (PointGroup.toPoint b).left ≫ baseChangeProj A E)
        (by
          rw [baseChangeProj_comp_toOver, Category.assoc, Category.assoc,
            baseChangeProj_comp_toOver]
          have hbw : (PointGroup.toPoint b).left ≫ (A.baseChange E).toOver.hom =
              𝟙 (Spec (.of E)) := (PointGroup.toPoint b).w
          rw [reassoc_of% hbw]
          exact (congrArg ((A.baseChange E).toOver.hom ≫ ·) (Category.id_comp _)).symm) ≫
        μ[A.toOver].left := by
  let sE : Spec (.of E) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K E))
  have hmul := congrArg (fun u ↦ u.left ≫ pullback.fst A.toOver.hom sE) (baseChange_mul A E)
  simp only [Over.comp_left, Category.assoc] at hmul
  have hmap : ((Over.pullback sE).map μ[A.toOver]).left ≫ pullback.fst A.toOver.hom sE =
      pullback.fst (pullback.fst A.toOver.hom A.toOver.hom ≫ A.toOver.hom) sE ≫
        μ[A.toOver].left := pullback.lift_fst _ _ _
  have hmul' : μ[(A.baseChange E).toOver].left ≫ baseChangeProj A E =
      ((baseChangeOverIso A E).hom ⊗ₘ (baseChangeOverIso A E).hom).left ≫
        (Functor.LaxMonoidal.μ (Over.pullback sE) A.toOver A.toOver).left ≫
        pullback.fst (pullback.fst A.toOver.hom A.toOver.hom ≫ A.toOver.hom) sE ≫
        μ[A.toOver].left := by
    rw [← hmap]
    exact hmul
  change (lift (𝟙 (A.baseChange E).toOver) (constOver b)).left ≫
    μ[(A.baseChange E).toOver].left ≫ baseChangeProj A E = _
  rw [hmul', ← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ μ[A.toOver].left) ?_
  apply pullback.hom_ext
  · have hμ1 : (Functor.LaxMonoidal.μ (Over.pullback sE) A.toOver A.toOver).left ≫
        pullback.fst (pullback.fst A.toOver.hom A.toOver.hom ≫ A.toOver.hom) sE ≫
          pullback.fst A.toOver.hom A.toOver.hom =
        pullback.fst _ _ ≫ pullback.fst _ _ :=
      Over.μ_pullback_left_fst_fst A.toOver A.toOver
    have htf : ((baseChangeOverIso A E).hom ⊗ₘ (baseChangeOverIso A E).hom).left ≫
        pullback.fst ((Over.pullback sE).obj A.toOver).hom ((Over.pullback sE).obj A.toOver).hom =
        pullback.fst (A.baseChange E).toOver.hom (A.baseChange E).toOver.hom ≫
          (baseChangeOverIso A E).hom.left :=
      congrArg Over.Hom.left
        (CartesianMonoidalCategory.tensorHom_fst (baseChangeOverIso A E).hom
          (baseChangeOverIso A E).hom)
    rw [Category.assoc, Category.assoc, hμ1, Category.assoc, reassoc_of% htf, pullback.lift_fst]
    change (lift (𝟙 (A.baseChange E).toOver) (constOver b)).left ≫
      pullback.fst (A.baseChange E).toOver.hom (A.baseChange E).toOver.hom ≫ baseChangeProj A E =
      baseChangeProj A E
    have hlf : (lift (𝟙 (A.baseChange E).toOver) (constOver b)).left ≫
        pullback.fst (A.baseChange E).toOver.hom (A.baseChange E).toOver.hom = 𝟙 _ :=
      congrArg Over.Hom.left (lift_fst (𝟙 (A.baseChange E).toOver) (constOver b))
    rw [reassoc_of% hlf]
  · have hμ2 : (Functor.LaxMonoidal.μ (Over.pullback sE) A.toOver A.toOver).left ≫
        pullback.fst (pullback.fst A.toOver.hom A.toOver.hom ≫ A.toOver.hom) sE ≫
          pullback.snd A.toOver.hom A.toOver.hom =
        pullback.snd _ _ ≫ pullback.fst _ _ :=
      Over.μ_pullback_left_fst_snd A.toOver A.toOver
    have hts : ((baseChangeOverIso A E).hom ⊗ₘ (baseChangeOverIso A E).hom).left ≫
        pullback.snd ((Over.pullback sE).obj A.toOver).hom ((Over.pullback sE).obj A.toOver).hom =
        pullback.snd (A.baseChange E).toOver.hom (A.baseChange E).toOver.hom ≫
          (baseChangeOverIso A E).hom.left :=
      congrArg Over.Hom.left
        (CartesianMonoidalCategory.tensorHom_snd (baseChangeOverIso A E).hom
          (baseChangeOverIso A E).hom)
    rw [Category.assoc, Category.assoc, hμ2, Category.assoc, reassoc_of% hts, pullback.lift_snd]
    have hls : (lift (𝟙 (A.baseChange E).toOver) (constOver b)).left ≫
        pullback.snd (A.baseChange E).toOver.hom (A.baseChange E).toOver.hom = (constOver b).left :=
      congrArg Over.Hom.left (lift_snd (𝟙 (A.baseChange E).toOver) (constOver b))
    change (lift (𝟙 (A.baseChange E).toOver) (constOver b)).left ≫
      pullback.snd (A.baseChange E).toOver.hom (A.baseChange E).toOver.hom ≫ baseChangeProj A E = _
    rw [reassoc_of% hls]
    rfl

private lemma baseChangeTowerProj_comp_transHom (A : AbelianVariety K) (L Ω : Type u)
    [Field L] [Field Ω] [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    (a : RatPt (A.baseChange Ω)) (a' : RatPt (A.baseChange L))
    (hdesc : (PointGroup.toPoint a).left ≫ baseChangeTowerProj A L Ω =
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ (PointGroup.toPoint a').left) :
    baseChangeTowerProj A L Ω ≫ transHom a' = transHom a ≫ baseChangeTowerProj A L Ω := by
  let sLΩ : Spec (.of Ω) ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom (algebraMap L Ω))
  apply baseChange_hom_ext
  · rw [Category.assoc, transHom_comp_baseChangeProj A L a']
    rw [Category.assoc (transHom a), baseChangeTowerProj_comp_proj,
      transHom_comp_baseChangeProj A Ω a, ← Category.assoc]
    refine congrArg (· ≫ μ[A.toOver].left) ?_
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, baseChangeTowerProj_comp_proj]
    · simp only [Category.assoc, pullback.lift_snd,
        reassoc_of% (baseChangeTowerProj_comp_toOver A L Ω)]
      rw [← Category.assoc sLΩ, ← hdesc, Category.assoc, baseChangeTowerProj_comp_proj]
  · have hta' : transHom a' ≫ (A.baseChange L).toOver.hom = (A.baseChange L).toOver.hom :=
      (transOver a').w
    have hta : transHom a ≫ (A.baseChange Ω).toOver.hom = (A.baseChange Ω).toOver.hom :=
      (transOver a).w
    rw [Category.assoc, hta', baseChangeTowerProj_comp_toOver, Category.assoc,
      baseChangeTowerProj_comp_toOver, reassoc_of% hta]

private lemma baseChangeTowerProj_comp_transHom_neg (A : AbelianVariety K) (L Ω : Type u)
    [Field L] [Field Ω] [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    (a : RatPt (A.baseChange Ω)) (a' : RatPt (A.baseChange L))
    (hdesc : (PointGroup.toPoint a).left ≫ baseChangeTowerProj A L Ω =
      Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ (PointGroup.toPoint a').left) :
    baseChangeTowerProj A L Ω ≫ transHom (-a') = transHom (-a) ≫ baseChangeTowerProj A L Ω := by
  refine baseChangeTowerProj_comp_transHom A L Ω (-a) (-a') ?_
  have hneg_comm : Hom.toSchemeHom (mulBy (A.baseChange Ω) (-1)) ≫ baseChangeTowerProj A L Ω =
      baseChangeTowerProj A L Ω ≫ Hom.toSchemeHom (mulBy (A.baseChange L) (-1)) := by
    apply baseChange_hom_ext
    · rw [Category.assoc, baseChangeTowerProj_comp_proj, mulBy_neg_one_comp_baseChangeProj,
        Category.assoc, mulBy_neg_one_comp_baseChangeProj, ← Category.assoc,
        baseChangeTowerProj_comp_proj]
    · rw [Category.assoc, baseChangeTowerProj_comp_toOver,
        reassoc_of% (Hom.toOverHom (mulBy (A.baseChange Ω) (-1))).w, Category.assoc,
        (Hom.toOverHom (mulBy (A.baseChange L) (-1))).w, baseChangeTowerProj_comp_toOver]
  rw [← toPoint_left_comp_neg a, Category.assoc, hneg_comm, ← Category.assoc, hdesc,
    Category.assoc, toPoint_left_comp_neg a']

end TranslationsAndTowers

/-! ### Section 3: Geometric translation cover and descent to a finite extension -/

section GeometricTranslationCover

variable {K : Type u} [Field K]

/-- Over an algebraically closed field `Ω`, finitely many translates `T_a⁻¹ U₀ ∩ T_{-a}⁻¹ U₀`
of a nonempty symmetric open `U₀` cover an abelian variety `B`. -/
private lemma exists_finset_translation_cover_algClosed {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (B : AbelianVariety Ω) {U₀ : B.toScheme.Opens} (hU₀_ne : (U₀ : Set B.toScheme).Nonempty)
    (hU₀_sym : Hom.toSchemeHom (mulBy B (-1)) ⁻¹ᵁ U₀ = U₀) :
    ∃ F : Finset (RatPt B),
      (⨆ a ∈ F, (transHom a ⁻¹ᵁ U₀ ⊓ transHom (-a) ⁻¹ᵁ U₀)) = ⊤ := by
  have _ : JacobsonSpace B.toScheme := LocallyOfFiniteType.jacobsonSpace B.toOver.hom
  let V : RatPt B → B.toScheme.Opens := fun a ↦ transHom a ⁻¹ᵁ U₀ ⊓ transHom (-a) ⁻¹ᵁ U₀
  have hcover : (⨆ a : RatPt B, V a) = ⊤ := by
    let W := ⨆ a : RatPt B, V a
    by_contra hW
    have hne : (W : Set B.toScheme)ᶜ.Nonempty := by
      by_contra hn
      apply hW
      refine top_unique fun x _ ↦ Classical.byContradiction fun hx ↦ hn ⟨x, hx⟩
    obtain ⟨x, hxW, hx_closed⟩ :=
      nonempty_inter_closedPoints hne W.isOpen.isClosed_compl.isLocallyClosed
    have hx_cl : IsClosed ({x} : Set B.toScheme) := hx_closed
    let px : Spec (.of Ω) ⟶ B.toScheme := pointOfClosedPoint B.toOver.hom x hx_cl
    have hpx_w : px ≫ B.toOver.hom = 𝟙 (Spec (.of Ω)) :=
      pointOfClosedPoint_comp B.toOver.hom x hx_cl
    let xpt : RatPt B := PointGroup.ofPoint (Over.homMk px hpx_w)
    have hxpt_val : (PointGroup.toPoint xpt).left (IsLocalRing.closedPoint Ω) = x := by
      rw [PointGroup.toPoint_ofPoint]
      exact pointOfClosedPoint_apply B.toOver.hom x hx_cl _
    -- Both `transHom xpt ⁻¹ᵁ U₀` and `transHom (-xpt) ⁻¹ᵁ U₀` are nonempty opens in `B`.
    have h1_ne : ((transHom xpt ⁻¹ᵁ U₀ : B.toScheme.Opens) : Set B.toScheme).Nonempty := by
      obtain ⟨u, hu⟩ := hU₀_ne
      refine ⟨transHom (-xpt) u, ?_⟩
      change transHom xpt (transHom (-xpt) u) ∈ U₀
      have hcc : transHom (-xpt) ≫ transHom xpt = 𝟙 B.toScheme := by
        change (transOver (-xpt) ≫ transOver xpt).left = 𝟙 B.toScheme
        rw [transOver_comp, neg_add_cancel, transOver_zero]; rfl
      have hxu : transHom xpt (transHom (-xpt) u) = u := by
        rw [← Scheme.Hom.comp_apply, hcc]; rfl
      rwa [hxu]
    have h2_ne : ((transHom (-xpt) ⁻¹ᵁ U₀ : B.toScheme.Opens) : Set B.toScheme).Nonempty := by
      obtain ⟨u, hu⟩ := hU₀_ne
      refine ⟨transHom xpt u, ?_⟩
      change transHom (-xpt) (transHom xpt u) ∈ U₀
      have hcc : transHom xpt ≫ transHom (-xpt) = 𝟙 B.toScheme := by
        change (transOver xpt ≫ transOver (-xpt)).left = 𝟙 B.toScheme
        rw [transOver_comp, add_neg_cancel, transOver_zero]; rfl
      have hxu : transHom (-xpt) (transHom xpt u) = u := by
        rw [← Scheme.Hom.comp_apply, hcc]; rfl
      rwa [hxu]
    have hOx_ne : ((V xpt : B.toScheme.Opens) : Set B.toScheme).Nonempty := by
      obtain ⟨z, -, hz⟩ :=
        (IrreducibleSpace.isIrreducible_univ (X := B.toScheme)).isPreirreducible _ _
          (transHom xpt ⁻¹ᵁ U₀).isOpen (transHom (-xpt) ⁻¹ᵁ U₀).isOpen
          (by simpa using h1_ne) (by simpa using h2_ne)
      exact ⟨z, hz⟩
    obtain ⟨y, hyOx, hy_closed⟩ :=
      nonempty_inter_closedPoints hOx_ne (V xpt).isOpen.isLocallyClosed
    have hy_cl : IsClosed ({y} : Set B.toScheme) := hy_closed
    let py : Spec (.of Ω) ⟶ B.toScheme := pointOfClosedPoint B.toOver.hom y hy_cl
    have hpy_w : py ≫ B.toOver.hom = 𝟙 (Spec (.of Ω)) :=
      pointOfClosedPoint_comp B.toOver.hom y hy_cl
    let a : RatPt B := PointGroup.ofPoint (Over.homMk py hpy_w)
    let pΩ : (𝟙_ (Over (Spec (.of Ω)))).left := IsLocalRing.closedPoint Ω
    have hxpt_val' : (PointGroup.toPoint xpt).left pΩ = x := hxpt_val
    have ha_val' : (PointGroup.toPoint a).left pΩ = y := by
      rw [PointGroup.toPoint_ofPoint]
      exact pointOfClosedPoint_apply B.toOver.hom y hy_cl _
    have hxVa : x ∈ V a := by
      refine ⟨?_, ?_⟩
      · change transHom a x ∈ U₀
        have hstep : transHom a x = transHom xpt y := by
          rw [← hxpt_val', ← Scheme.Hom.comp_apply, toPoint_left_comp_transHom, add_comm,
            ← toPoint_left_comp_transHom, Scheme.Hom.comp_apply, ha_val']
        rw [hstep]
        exact hyOx.1
      · change transHom (-a) x ∈ U₀
        rw [← hU₀_sym]
        change Hom.toSchemeHom (mulBy B (-1)) (transHom (-a) x) ∈ U₀
        have hstep : Hom.toSchemeHom (mulBy B (-1)) (transHom (-a) x) = transHom (-xpt) y := by
          rw [← hxpt_val', ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Category.assoc,
            toPoint_left_comp_transHom, toPoint_left_comp_neg, neg_add, neg_neg, add_comm,
            ← toPoint_left_comp_transHom, Scheme.Hom.comp_apply, ha_val']
        rw [hstep]
        exact hyOx.2
    exact hxW (Opens.mem_iSup.mpr ⟨a, hxVa⟩)
  -- Quasi-compactness of `B` extracts a finite subcover.
  have _ : CompactSpace B.toScheme :=
    (quasiCompact_iff_compactSpace B.toOver.hom).mp inferInstance
  have htop_cov : (Set.univ : Set B.toScheme) ⊆ ⋃ a : RatPt B, (V a : Set B.toScheme) := by
    intro x _
    have hx : x ∈ ⨆ a : RatPt B, V a := hcover.symm ▸ Opens.mem_top x
    exact Set.mem_iUnion.mpr (Opens.mem_iSup.mp hx)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun a : RatPt B ↦ (V a : Set B.toScheme))
    (fun a ↦ (V a).isOpen) htop_cov
  refine ⟨F, top_unique fun x _ ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (hF (Set.mem_univ x)) with ⟨a, haF, hxa⟩
  exact Opens.mem_iSup.mpr ⟨a, Opens.mem_iSup.mpr ⟨haF, hxa⟩⟩

/-- Given finitely many `Ω`-rational points of `A.baseChange Ω` (where `Ω = AlgebraicClosure K`),
there exists a finite intermediate extension `L / K` inside `Ω` over which all of them descend to
`L`-rational points of `A.baseChange L`. -/
private lemma exists_finiteExtension_descend_points (A : AbelianVariety K)
    (F : Finset (RatPt (A.baseChange (AlgebraicClosure K)))) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)),
      Module.Finite K L ∧
      ∀ a ∈ F, ∃ a' : RatPt (A.baseChange L),
        (PointGroup.toPoint a).left ≫ baseChangeTowerProj A L (AlgebraicClosure K) =
          Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))) ≫
            (PointGroup.toPoint a').left := by
  classical
  let Ω := AlgebraicClosure K
  have hchart (a : RatPt (A.baseChange Ω)) :
      ∃ (U : A.toScheme.Opens) (hU : IsAffineOpen U),
        ((PointGroup.toPoint a).left ≫ baseChangeProj A Ω) (IsLocalRing.closedPoint Ω) ∈ U := by
    obtain ⟨U, hU, hmem, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top
      (((PointGroup.toPoint a).left ≫ baseChangeProj A Ω) (IsLocalRing.closedPoint Ω)))
    exact ⟨U, hU, hmem⟩
  choose U_fn hU_fn hmem_fn using hchart
  have hfin_gens (a : RatPt (A.baseChange Ω)) :
      ∃ (φ : Γ(A.toScheme, U_fn a) →+* Ω) (S : Finset Ω),
        (∀ c : K, φ (((Scheme.ΓSpecIso (.of K)).inv ≫
          A.toOver.hom.appLE ⊤ (U_fn a) le_top) c) = algebraMap K Ω c) ∧
        (∀ r : Γ(A.toScheme, U_fn a),
          φ r ∈ IntermediateField.adjoin K (S : Set Ω)) ∧
        (PointGroup.toPoint a).left ≫ baseChangeProj A Ω =
          Spec.map (CommRingCat.ofHom φ) ≫ (hU_fn a).fromSpec := by
    let fa : Spec (.of Ω) ⟶ A.toScheme := (PointGroup.toPoint a).left ≫ baseChangeProj A Ω
    have hfa_over : fa ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
      dsimp only [fa]
      rw [Category.assoc, baseChangeProj_comp_toOver, reassoc_of% (PointGroup.toPoint a).w,
        Over.tensorUnit_hom]
      exact Category.id_comp _
    have htop : ⊤ ≤ fa ⁻¹ᵁ U_fn a := by
      intro p _
      rw [Subsingleton.elim p (IsLocalRing.closedPoint Ω)]
      exact hmem_fn a
    let φCat : Γ(A.toScheme, U_fn a) ⟶ CommRingCat.of Ω :=
      (fa.appLE (U_fn a) ⊤ htop) ≫ (Scheme.ΓSpecIso (.of Ω)).hom
    let φ : Γ(A.toScheme, U_fn a) →+* Ω := φCat.hom
    let _ : Algebra K Γ(A.toScheme, U_fn a) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ A.toOver.hom.appLE ⊤ (U_fn a) le_top).hom.toAlgebra
    have hfa_fac : fa = Spec.map φCat ≫ (hU_fn a).fromSpec := by
      dsimp only [φCat]
      rw [Spec.map_comp, Category.assoc,
        IsAffineOpen.SpecMap_appLE_fromSpec fa (hU_fn a) (isAffineOpen_top _) htop,
        IsAffineOpen.fromSpec_top, ← Category.assoc]
      have hspec : Spec.map (Scheme.ΓSpecIso (.of Ω)).hom ≫ (Spec (.of Ω)).isoSpec.inv = 𝟙 _ := by
        rw [Scheme.isoSpec_Spec_inv, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
      rw [hspec, Category.id_comp]
    have hφ_K (c : K) : φ (((Scheme.ΓSpecIso (.of K)).inv ≫
        A.toOver.hom.appLE ⊤ (U_fn a) le_top) c) = algebraMap K Ω c := by
      have hspec_eq : Spec.map (((Scheme.ΓSpecIso (.of K)).inv ≫
          A.toOver.hom.appLE ⊤ (U_fn a) le_top) ≫ φCat) =
          Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
        rw [Spec.map_comp, ← (hU_fn a).fromSpec_comp_eq_SpecMap A.toOver.hom,
          ← Category.assoc, ← hfa_fac, hfa_over]
      have hcat_eq := Spec.map_injective hspec_eq
      exact ConcreteCategory.congr_hom hcat_eq c
    have hft : Algebra.FiniteType K Γ(A.toScheme, U_fn a) :=
      A.toOver.hom.finiteType_ΓSpecIso_inv_comp_appLE (hU_fn a)
    obtain ⟨G, hG⟩ := hft.out
    let φAlg : Γ(A.toScheme, U_fn a) →ₐ[K] Ω :=
      { toRingHom := φ
        commutes' := hφ_K }
    refine ⟨φ, G.image φ, hφ_K, fun r ↦ ?_, hfa_fac⟩
    have hle : Subalgebra.map φAlg ⊤ ≤
        (IntermediateField.adjoin K ((G.image φ : Finset Ω) : Set Ω)).toSubalgebra := by
      rw [← hG, AlgHom.map_adjoin]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨g, hg, rfl⟩
      exact IntermediateField.subset_adjoin K _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hg))
    exact hle (Subalgebra.mem_map.mpr ⟨r, Algebra.mem_top, rfl⟩)
  choose φ_fn S_fn hφ_K hφ_mem hφ_fac using hfin_gens
  let S_all : Finset Ω := F.biUnion S_fn
  let L : IntermediateField K Ω := IntermediateField.adjoin K (S_all : Set Ω)
  have hL_fin : Module.Finite K L :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
  refine ⟨L, hL_fin, fun a haF ↦ ?_⟩
  have hsub : IntermediateField.adjoin K (S_fn a : Set Ω) ≤ L :=
    IntermediateField.adjoin.mono K _ _
      (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem S_fn haF))
  let ψ : Γ(A.toScheme, U_fn a) →+* L :=
    { toFun := fun r ↦ ⟨φ_fn a r, hsub (hφ_mem a r)⟩
      map_one' := Subtype.ext (map_one (φ_fn a))
      map_mul' := fun x y ↦ Subtype.ext (map_mul (φ_fn a) x y)
      map_zero' := Subtype.ext (map_zero (φ_fn a))
      map_add' := fun x y ↦ Subtype.ext (map_add (φ_fn a) x y) }
  have hψ_comp : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom (algebraMap L Ω) =
      CommRingCat.ofHom (φ_fn a) := by
    ext r; rfl
  let fa' : Spec (.of L) ⟶ A.toScheme := Spec.map (CommRingCat.ofHom ψ) ≫ (hU_fn a).fromSpec
  have hfa'_comp : Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ fa' =
      (PointGroup.toPoint a).left ≫ baseChangeProj A Ω := by
    dsimp only [fa']
    rw [← Category.assoc, ← Spec.map_comp, hψ_comp, hφ_fac a]
  have hfa'_over : fa' ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    have hK_psi : CommRingCat.ofHom (algebraMap K L) =
        ((Scheme.ΓSpecIso (.of K)).inv ≫ A.toOver.hom.appLE ⊤ (U_fn a) le_top) ≫
          CommRingCat.ofHom ψ := by
      ext c
      exact (hφ_K a c).symm
    dsimp only [fa']
    rw [Category.assoc, (hU_fn a).fromSpec_comp_eq_SpecMap A.toOver.hom, ← Spec.map_comp, ← hK_psi]
  let pa' : Spec (.of L) ⟶ (A.baseChange L).toScheme :=
    pullback.lift fa' (𝟙 (Spec (.of L))) (by rw [hfa'_over, Category.id_comp]) ≫
      (baseChangeOverIso A L).inv.left
  have hpa'_w : pa' ≫ (A.baseChange L).toOver.hom = 𝟙 (Spec (.of L)) := by
    dsimp only [pa']
    rw [Category.assoc, (baseChangeOverIso A L).inv.w]
    exact pullback.lift_snd _ _ _
  let a' : RatPt (A.baseChange L) := PointGroup.ofPoint (Over.homMk pa' hpa'_w)
  refine ⟨a', ?_⟩
  rw [PointGroup.toPoint_ofPoint]
  change (PointGroup.toPoint a).left ≫ baseChangeTowerProj A L Ω =
    Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ pa'
  apply baseChange_hom_ext
  · have hinv : (baseChangeOverIso A L).inv.left ≫ (baseChangeOverIso A L).hom.left = 𝟙 _ :=
      congrArg Over.Hom.left (baseChangeOverIso A L).inv_hom_id
    rw [Category.assoc, baseChangeTowerProj_comp_proj, Category.assoc]
    dsimp only [pa', baseChangeProj]
    rw [Category.assoc, reassoc_of% hinv, pullback.lift_fst, hfa'_comp]
    rfl
  · rw [Category.assoc, baseChangeTowerProj_comp_toOver, reassoc_of% (PointGroup.toPoint a).w,
      Over.tensorUnit_hom, Category.assoc, hpa'_w, Category.comp_id]
    exact Category.id_comp _

end GeometricTranslationCover

/-! ### Section 4: Ampleness, projective embedding upgrade, and main theorem -/

section MainTheorem

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- On a proper `L`-scheme `X`, an ample line-bundle class `a` admits a positive power `a ^ N`
that is very ample over `L`. -/
private lemma exists_pow_isVeryAmpleOver_of_isAmple {L : Type u} [Field L] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    {a : LineBundleClass X} (ha : a.IsAmple) :
    ∃ (N : ℕ), 0 < N ∧ (a ^ N).IsVeryAmpleOver L := by
  classical
  obtain ⟨E, rfl⟩ := LineBundleClass.mk_surjective a
  obtain ⟨D, hD, ht⟩ := E.exists_common_power_nonvanishing_cover ha
  choose t hxt hta using ht
  have _ : CompactSpace X := ha.compactSpace
  obtain ⟨T, hcover⟩ := (E.objTensorPow D).obj.exists_finset_iSup_nonvanishingLocus_eq_top t hxt
  let s (x : T) : Γ((E.objTensorPow D).obj, ⊤) := t x
  let f : X ⟶ Spec (.of L) := X ↘ Spec (.of L)
  let c : L →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of L)).inv ≫ f.appTop).hom
  have hc : X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c) = f := by
    change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of L)).inv ≫ f.appTop) = f
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
      Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have _ : LocallyOfFiniteType (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c)) := hc ▸ inferInstance
  obtain ⟨N, hN, K, hK, ext, hu, _⟩ :=
    (E.objTensorPow D).exists_isImmersion_of_isAffineOpen s c (fun x ↦ hta x) hcover
  let M : InvertibleSheaf X := (E.objTensorPow D).objTensorPow N
  let J : Type u := T ⊕ Σ i : T, K i
  have _ : Finite J := inferInstance
  let u : J → Γ(M.obj, ⊤) := (E.objTensorPow D).augmentedTensorPowSections s N ext
  let p := M.projectiveMap u c hu
  let j := Proj.polynomialProjectiveEmbedding L J
  have _ : IsImmersion (p ≫ j) := inferInstance
  have hp : p ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule J L) = f :=
    M.projectiveMap_appTop_toSpecCoeff u hu f
  have _ : (p ≫ j).IsOver (Spec (.of L)) := ⟨by
    rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, Category.assoc,
      Proj.polynomialProjectiveEmbedding_projToSpec, hp]⟩
  have hiso : (Scheme.Modules.pullback (p ≫ j)).obj
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule L (J →₀ L)) 1) ≅ M.obj :=
    (Scheme.Modules.pullbackComp p j).symm.app _ ≪≫
      (Scheme.Modules.pullback p).mapIso (by
        dsimp only [j]
        rw [Proj.polynomialProjectiveEmbedding_def]
        exact asIso (Proj.pullbackTwistingSheafMap _ _ 1)) ≪≫
      M.projectiveMapPullbackTwistingSheafIso u c hu
  refine ⟨D * N, Nat.mul_pos hD hN, (LineBundleClass.isVeryAmpleOver_iff L).mpr
    ⟨J →₀ L, inferInstance, inferInstance, inferInstance,
      p ≫ j, inferInstance, inferInstance, ?_⟩⟩
  have hcls : LineBundleClass.mk M = LineBundleClass.mk E ^ (D * N) := by
    rw [LineBundleClass.mk_objTensorPow, LineBundleClass.mk_objTensorPow, ← pow_mul]
  rw [← hcls, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨hiso.symm⟩

/-- **Existence of a very ample, symmetric line-bundle class after a finite field extension.**
Over any field `K`, if an abelian variety `A` satisfies the Theorem of the Cube over all field
extensions `L / K`, then there exists a finite field extension `L / K` and a line-bundle class
`M ∈ Pic(A_L)` that is both very ample over `L` and symmetric. -/
theorem exists_finiteExtension_veryAmple_symmetric
    {K : Type u} [Field K] (A : AbelianVariety K)
    (hCube : ∀ (L : Type u) [Field L] [Algebra K L]
      (M : LineBundleClass (A.baseChange L).toScheme),
      SatisfiesCubeIdentity (A.baseChange L) M) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L)
      (M : LineBundleClass (A.baseChange L).toScheme),
      M.IsVeryAmpleOver L ∧ IsSymmetricLineBundle (A.baseChange L) M := by
  -- Step 1: Construct a symmetric affine open `U₀ ∋ 0` and symmetric `(L₁, s₁)` with `X_{s₁} = U₀`.
  obtain ⟨U₀, hU₀_aff, h0U₀, hU₀_sym, L₁, s₁, hs₁_loc, hL₁_sym⟩ :=
    exists_symmetric_lineBundle_with_affine_nonvanishingLocus A
  -- Step 2: Over `Ω := AlgebraicClosure K`, cover `A_Ω` by finitely many symmetric translates.
  let Ω := AlgebraicClosure K
  let AΩ := A.baseChange Ω
  let pΩ := baseChangeProj A Ω
  let U₀Ω : AΩ.toScheme.Opens := pΩ ⁻¹ᵁ U₀
  have hU₀Ω_ne : (U₀Ω : Set AΩ.toScheme).Nonempty := by
    refine ⟨AΩ.zeroPoint, ?_⟩
    change pΩ AΩ.zeroPoint ∈ U₀
    rw [AΩ.zeroPoint_def]
    let ptΩ : Spec (.of Ω) := IsLocalRing.closedPoint Ω
    change pΩ (AΩ.zeroSection ptΩ) ∈ U₀
    rw [← Scheme.Hom.comp_apply, baseChangeProj_zeroSection, Scheme.Hom.comp_apply]
    have hpt : (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ptΩ =
        (IsLocalRing.closedPoint K : Spec (.of K)) := Subsingleton.elim _ _
    rw [hpt, ← A.zeroPoint_def]
    exact h0U₀
  have hU₀Ω_sym : Hom.toSchemeHom (mulBy AΩ (-1)) ⁻¹ᵁ U₀Ω = U₀Ω := by
    dsimp only [U₀Ω]
    rw [← Scheme.Hom.comp_preimage, mulBy_neg_one_comp_baseChangeProj,
      Scheme.Hom.comp_preimage, hU₀_sym]
  obtain ⟨F, hF_cover⟩ := exists_finset_translation_cover_algClosed AΩ hU₀Ω_ne hU₀Ω_sym
  -- Step 3: Descend `F` to a finite intermediate field `L / K` inside `Ω`.
  obtain ⟨L_int, hL_fin, hF_desc⟩ := exists_finiteExtension_descend_points A F
  let L : Type u := L_int
  let AL := A.baseChange L
  let pL := baseChangeProj A L
  let q := baseChangeTowerProj A L Ω
  let U₀L : AL.toScheme.Opens := pL ⁻¹ᵁ U₀
  have _ : IsAffineHom pL := baseChangeProj_isAffineHom A L
  have hU₀L_aff : IsAffineOpen U₀L := hU₀_aff.preimage pL
  have _ : AL.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated AL.toOver.hom
  -- Step 4: Pull back `(L₁, s₁)` to `AL` and prove ampleness via Theorem of the Square.
  let L₁L : InvertibleSheaf AL.toScheme := (InvertibleSheaf.pullback pL).obj L₁
  let s₁L : Γ(L₁L.obj, ⊤) := pL.pullbackSectionsLE L₁.obj ⊤ ⊤ pL.preimage_top.ge s₁
  let M₁L : LineBundleClass AL.toScheme := LineBundleClass.mk L₁L
  have hM₁L_eq : M₁L = LineBundleClass.pullback pL (LineBundleClass.mk L₁) :=
    (LineBundleClass.pullback_mk pL L₁).symm
  have hM₁L_sym : IsSymmetricLineBundle AL M₁L := by
    rw [hM₁L_eq]
    exact isSymmetricLineBundle_pullback_baseChangeProj A L hL₁_sym
  have hs₁L_loc : L₁L.obj.nonvanishingLocus s₁L = U₀L := by
    change ((Scheme.Modules.pullback pL).obj L₁.obj).nonvanishingLocus
      (pL.pullbackSectionsLE L₁.obj ⊤ ⊤ pL.preimage_top.ge s₁) = U₀L
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq, hs₁_loc]
  have hM₁L_cube : SatisfiesCubeIdentity AL M₁L := hCube L M₁L
  have hM₁L_ample : M₁L.IsAmple := by
    have _ : CompactSpace AL.toScheme :=
      (quasiCompact_iff_compactSpace AL.toOver.hom).mp inferInstance
    refine ⟨inferInstance, fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := (surjective_baseChangeTowerProj A L Ω).surj x
    have hy_top : y ∈ ⨆ a ∈ F, (transHom a ⁻¹ᵁ U₀Ω ⊓ transHom (-a) ⁻¹ᵁ U₀Ω) :=
      hF_cover.symm ▸ Opens.mem_top y
    rcases Opens.mem_iSup.mp hy_top with ⟨a, hy_a⟩
    rcases Opens.mem_iSup.mp hy_a with ⟨haF, hy_pos, hy_neg⟩
    obtain ⟨a', ha'⟩ := hF_desc a haF
    have hq_pos := baseChangeTowerProj_comp_transHom A L Ω a a' ha'
    have hq_neg := baseChangeTowerProj_comp_transHom_neg A L Ω a a' ha'
    have hpre_pos : q ⁻¹ᵁ (transHom a' ⁻¹ᵁ U₀L) = transHom a ⁻¹ᵁ U₀Ω := by
      dsimp only [U₀L, U₀Ω, pL, pΩ, q]
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
        ← Scheme.Hom.comp_preimage, hq_pos, Category.assoc, baseChangeTowerProj_comp_proj]
    have hpre_neg : q ⁻¹ᵁ (transHom (-a') ⁻¹ᵁ U₀L) = transHom (-a) ⁻¹ᵁ U₀Ω := by
      dsimp only [U₀L, U₀Ω, pL, pΩ, q]
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
        ← Scheme.Hom.comp_preimage, hq_neg, Category.assoc, baseChangeTowerProj_comp_proj]
    have hx_pos : x ∈ transHom a' ⁻¹ᵁ U₀L := by
      rw [← hy]; exact (SetLike.ext_iff.mp hpre_pos y).mpr hy_pos
    have hx_neg : x ∈ transHom (-a') ⁻¹ᵁ U₀L := by
      rw [← hy]; exact (SetLike.ext_iff.mp hpre_neg y).mpr hy_neg
    -- Build the global section of `T_{a'}^* L₁L ⊗ T_{-a'}^* L₁L` (of class `M₁L ^ 2`).
    let s_pos : Γ(((InvertibleSheaf.pullback (transHom a')).obj L₁L).obj, ⊤) :=
      (transHom a').pullbackSectionsLE L₁L.obj ⊤ ⊤ (transHom a').preimage_top.ge s₁L
    let s_neg : Γ(((InvertibleSheaf.pullback (transHom (-a'))).obj L₁L).obj, ⊤) :=
      (transHom (-a')).pullbackSectionsLE L₁L.obj ⊤ ⊤ (transHom (-a')).preimage_top.ge s₁L
    let Ea : InvertibleSheaf AL.toScheme :=
      InvertibleSheaf.tensorProduct
        ((InvertibleSheaf.pullback (transHom a')).obj L₁L)
        ((InvertibleSheaf.pullback (transHom (-a'))).obj L₁L)
    let ua : Γ(Ea.obj, ⊤) := InvertibleSheaf.tmulSection _ _ ⊤ s_pos s_neg
    have hEa_cls : LineBundleClass.mk Ea = M₁L ^ 2 := by
      have h1 : LineBundleClass.mk ((InvertibleSheaf.pullback (transHom a')).obj L₁L) =
          LineBundleClass.pullback (transHom a') M₁L :=
        (LineBundleClass.pullback_mk (transHom a') L₁L).symm
      have h2 : LineBundleClass.mk ((InvertibleSheaf.pullback (transHom (-a'))).obj L₁L) =
          LineBundleClass.pullback (transHom (-a')) M₁L :=
        (LineBundleClass.pullback_mk (transHom (-a')) L₁L).symm
      rw [LineBundleClass.mk_tensorProduct, h1, h2]
      exact pullback_transHom_mul_neg hM₁L_cube a'
    have hua_loc : Ea.obj.nonvanishingLocus ua = transHom a' ⁻¹ᵁ U₀L ⊓ transHom (-a') ⁻¹ᵁ U₀L := by
      have h1 : ((InvertibleSheaf.pullback (transHom a')).obj L₁L).obj.nonvanishingLocus s_pos =
          transHom a' ⁻¹ᵁ U₀L := by
        change ((Scheme.Modules.pullback (transHom a')).obj L₁L.obj).nonvanishingLocus
          ((transHom a').pullbackSectionsLE L₁L.obj ⊤ ⊤ (transHom a').preimage_top.ge s₁L) = _
        rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq, hs₁L_loc]
      have h2 : ((InvertibleSheaf.pullback (transHom (-a'))).obj L₁L).obj.nonvanishingLocus s_neg =
          transHom (-a') ⁻¹ᵁ U₀L := by
        change ((Scheme.Modules.pullback (transHom (-a'))).obj L₁L.obj).nonvanishingLocus
          ((transHom (-a')).pullbackSectionsLE L₁L.obj ⊤ ⊤ (transHom (-a')).preimage_top.ge s₁L) = _
        rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq, hs₁L_loc]
      dsimp only [Ea, ua]
      rw [InvertibleSheaf.nonvanishingLocus_tmulSection, h1, h2]
    have _ : IsIso (transHom a') := isIso_transHom a'
    have _ : IsIso (transHom (-a')) := isIso_transHom (-a')
    have hua_aff : IsAffineOpen (Ea.obj.nonvanishingLocus ua) := by
      rw [hua_loc]
      exact (hU₀L_aff.preimage (transHom a')).inf (hU₀L_aff.preimage (transHom (-a')))
    exact ⟨2, by norm_num, Ea, hEa_cls, ua, hua_loc.symm ▸ ⟨hx_pos, hx_neg⟩, hua_aff⟩
  -- Step 5: Upgrade ampleness on proper `AL` to a very ample symmetric positive power `M₁L ^ N`.
  let _ : Scheme.Over AL.toScheme (Spec (.of L)) := ⟨AL.toOver.hom⟩
  have _ : IsProper (AL.toScheme ↘ Spec (.of L)) := AL.isProper
  obtain ⟨N, -, hN_va⟩ := exists_pow_isVeryAmpleOver_of_isAmple (L := L) hM₁L_ample
  exact ⟨L, inferInstance, inferInstance, hL_fin, M₁L ^ N, hN_va, hM₁L_sym.pow N⟩

end MainTheorem

end

end TauCeti.AlgebraicGeometry.AbelianVariety
