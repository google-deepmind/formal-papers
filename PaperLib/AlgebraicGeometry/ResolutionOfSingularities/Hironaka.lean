module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Boundary
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NodeResolution

import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
import PaperLib.Meta.Megatheorem
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Over
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.StalkDifferentials

/-!
# Hironaka's Resolution of Singularities and Embedded Log Principalization in Characteristic Zero

This module declares the unified characteristic-zero `megatheorem` pillar of Hironaka's resolution
theory—strong log resolution of singularities with simple normal crossings boundary on the regular
locus
  (`_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.hironaka_strongLogResolution`)—and
derives both classical formulations (`AlgebraicGeometry.hironaka_strongResolution` and
`AlgebraicGeometry.hironaka_embeddedLogPrincipalization`) together with their standard structural
`@[megatheorem_corollary]` consequences for proper, integral, and normal schemes, general log
resolutions on singular ambient schemes, nonzero ideal sheaves on integral schemes, vanishing ideal
sheaves of nowhere-dense closed subsets, and simultaneous log resolutions of two ideal sheaves.

The `megatheorem` pillar strictly requires `[Field k] [CharZero k]`.

## Main definitions

None (this module declares the unified characteristic-zero resolution pillar on `Scheme` and
derives classical formulations and structural corollaries).

## Main results

* `AlgebraicGeometry.dense_support_compl_of_ne_bot_of_isIntegral`,
  `AlgebraicGeometry.dense_support_compl_mul`, `AlgebraicGeometry.radical_radical`: density of the
  support complement of nonzero quasi-coherent ideal sheaves on integral schemes and ideal-sheaf
  radical helpers under standard Lean axioms.
* `_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.hironaka_strongLogResolution`:
  unified
  characteristic-zero `megatheorem` pillar combining Hironaka's Main Theorems I and II for strong
  log resolution of singularities with simple normal crossings boundary on the regular locus.
* `AlgebraicGeometry.hironaka_strongResolution`,
  `AlgebraicGeometry.hironaka_embeddedLogPrincipalization`: classical strong resolution of
  singularities and embedded log principalization with simple normal crossings boundary, derived as
  `@[megatheorem_corollary]` specializations of `hironaka_strongLogResolution`.
* `AlgebraicGeometry.admitsStrongResolution_of_charZero`,
  `AlgebraicGeometry.admitsDesingularization_of_charZero`,
  `AlgebraicGeometry.exists_smooth_isStrongResolution_of_charZero`,
  `AlgebraicGeometry.exists_proper_smooth_isStrongResolution_of_charZero`,
  `AlgebraicGeometry.exists_integral_smooth_isStrongResolution_of_charZero`,
  `AlgebraicGeometry.exists_isContraction_isStrongResolution_of_isNormalScheme_of_charZero`:
  existence of strong resolutions and desingularizations in characteristic zero, with properness,
  integrality and function-field isomorphism, and contraction permanence.
* `AlgebraicGeometry.hironaka_logResolution`,
  `AlgebraicGeometry.exists_isLogResolution_of_charZero`,
  `AlgebraicGeometry.exists_isPrincipalization_of_charZero`,
  `AlgebraicGeometry.exists_isLogResolution_of_ne_bot_of_isIntegral_of_charZero`,
  `AlgebraicGeometry.exists_isLogResolution_vanishingIdeal_of_charZero`,
  `AlgebraicGeometry.exists_simultaneous_logResolution_of_charZero`: general log resolution on
  singular ambient schemes, principalization, integral/closed-subset specializations, and
  simultaneous log resolution of two ideal sheaves.

## References

- H. Hironaka, *Resolution of singularities of an algebraic variety over a field of characteristic
  zero. I*, Ann. of Math. (2) **79** (1964), 109–203, DOI `10.2307/1970486`, Main Theorems I & II.
- H. Hironaka, *Resolution of singularities of an algebraic variety over a field of characteristic
  zero. II*, Ann. of Math. (2) **79** (1964), 205–326, DOI `10.2307/1970547`.
- E. Bierstone and P. D. Milman, *Canonical desingularization in characteristic zero by blowing up
  the maximum strata of a local invariant*, Invent. Math. **128** (1997), 207–302,
  DOI `10.1007/s002220050141`, Theorems 1.6 & 1.10.
- J. Włodarczyk, *Simple Hironaka resolution in characteristic zero*, J. Amer. Math. Soc. **18**
  (2005), no. 4, 779–822, DOI `10.1090/S0894-0347-05-00493-5`, Theorems 1.0.1 & 1.0.2.
- J. Kollár, *Lectures on Resolution of Singularities*, Annals of Mathematics Studies, vol. 166,
  Princeton Univ. Press, Princeton, NJ, 2007, ISBN `978-0-691-12923-5`, Theorems 3.26 & 3.36.
- S. D. Cutkosky, *Resolution of Singularities*, Grad. Stud. Math., vol. 63, Amer. Math. Soc.,
  Providence, RI, 2004, DOI `10.1090/gsm/063`.
- J. Kollár and S. Mori, *Birational Geometry of Algebraic Varieties*, Cambridge Tracts in Math.,
  vol. 134, Cambridge Univ. Press, Cambridge, 1998, DOI `10.1017/CBO9780511662560`.
-/

public section

universe u

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

namespace _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities

open _root_.AlgebraicGeometry

/-! ### 1. Unified Characteristic-Zero Hironaka Megatheorem -/

/-- **Hironaka's Strong Log Resolution with Simple Normal Crossings Boundary**
(H. Hironaka, *Resolution of singularities of an algebraic variety over a field of characteristic
zero. I, II*, Ann. of Math. (2) **79** (1964), 109–203 and 205–326, DOI `10.2307/1970486` /
`10.2307/1970547`, Main Theorems I & II; E. Bierstone and P. D. Milman, *Canonical
desingularization in characteristic zero by blowing up the maximum strata of a local invariant*,
Invent. Math. **128** (1997), 207–302, DOI `10.1007/s002220050141`, Theorems 1.6 & 1.10;
J. Włodarczyk, *Simple Hironaka resolution in characteristic zero*, J. Amer. Math. Soc. **18**
(2005), no. 4, 779–822, DOI `10.1090/S0894-0347-05-00493-5`, Theorems 1.0.1 & 1.0.2;
J. Kollár, *Lectures on Resolution of Singularities*, Ann. of Math. Stud., vol. 166, Princeton
Univ. Press, 2007, ISBN `978-0-691-12923-5`, Theorems 3.26 & 3.36): given a reduced, separated
scheme `X` of finite type over a field `k` of characteristic zero, a quasi-coherent ideal sheaf `D`
whose restriction to every open subscheme `U ⊆ X.regularLocus` is a simple (algebraic) normal
crossings divisor over `k`, and a quasi-coherent ideal sheaf `I` on `X` with nowhere-dense support,
there exists a finite modification blowup tower `f : Y ⟶ X` over `k` that is a log resolution of
`(X, I)` over `k` (restricting to an isomorphism over every open subscheme of
`X.regularLocus \ V(I)`) with simple normal crossings exceptional divisor `E` cutting out
`f.exceptionalLocus` and combined simple normal crossings boundary
`((I.comap f) * (D.comap f) * E).radical`. -/
megatheorem hironaka_strongLogResolution (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IsReduced X] [IsSeparated (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (D : X.IdealSheafData)
    (hD
      : ∀
      U :
      X.Opens,
      (U :
      Set
      X) ⊆ X.regularLocus →
        (_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings k (D.comap
          U.ι)))
    (I : X.IdealSheafData) (hI : Dense (I.support.compl : Set X)) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k)))
      (n : ℕ) (E : Y.IdealSheafData),
      IsLogResolution
        k I
        f ∧
        IsBlowupTower n f ∧
          (_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings k E) ∧
        (_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings k ((I.comap
          f)
          *
          (D.comap f) * E).radical) ∧
        (E.support : Set Y) = f.exceptionalLocus

/-- Unconditional base-case witness for `hironaka_strongLogResolution` on `Spec (.of ℚ)` with
`D = ⊤` and `I = ⊤`, realized by the `0`-step identity tower `𝟙 (Spec (.of ℚ))`. -/
private theorem hironaka_strongLogResolution_specRat_witness :
    let X : Scheme.{0} := Spec (.of ℚ)
    let _ : X.Over (Spec (.of ℚ)) := ⟨𝟙 X⟩
    let T : X.IdealSheafData := ⊤
    ∃ (Y : Scheme.{0}) (_ : Y.Over (Spec (.of ℚ))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of ℚ)))
      (n : ℕ) (E : Y.IdealSheafData),
      IsLogResolution
        ℚ T
        f ∧
        IsBlowupTower n f ∧
          (_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings ℚ E) ∧
        (_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings ℚ ((T.comap
          f)
          *
          (T.comap f) * E).radical) ∧
        (E.support : Set Y) = f.exceptionalLocus := by
  dsimp only
  let X : Scheme.{0} := Spec (.of ℚ)
  let _ : X.Over (Spec (.of ℚ)) := ⟨𝟙 X⟩
  have : Smooth (X ↘ Spec (.of ℚ)) := inferInstanceAs (Smooth (𝟙 X))
  have : IsRegular X := .of_smooth (X ↘ Spec (.of ℚ))
  have : IsStrongResolution (𝟙 X) := IsStrongResolution.of_isIso (𝟙 X)
  have htop_nc : (_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings ℚ
    (⊤ : X.IdealSheafData)) :=
    Scheme.IdealSheafData.isNormalCrossings_top_of_smooth ℚ
  have hlog : IsLogResolution ℚ (⊤ : X.IdealSheafData) (𝟙 X) :=
    (isLogResolution_top_iff ℚ (𝟙 X)).mpr inferInstance
  refine ⟨X, inferInstance, 𝟙 X, inferInstance, 0, ⊤, hlog, IsBlowupTower.id X, htop_nc, ?_, ?_⟩
  · rw [Scheme.IdealSheafData.comap_top, ← Scheme.IdealSheafData.one_eq_top, mul_one, mul_one,
      Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.radical_top]
    exact htop_nc
  · rw [Scheme.IdealSheafData.support_top, Closeds.coe_bot,
      Scheme.Hom.exceptionalLocus_eq_empty_of_isIso]

/-- Hypothesis-sharpness counterexample for `hironaka_strongLogResolution`: dropping the density
hypothesis `hI : Dense (I.support.compl : Set X)` fails already on `Spec (.of ℚ)` for `I = ⊥`,
since no morphism into a nonempty scheme can be a log resolution of `⊥`. -/
private theorem hironaka_strongLogResolution_bot_sharpness :
    let X : Scheme.{0} := Spec (.of ℚ)
    let _ : X.Over (Spec (.of ℚ)) := ⟨𝟙 X⟩
    ¬ ∃ (Y : Scheme.{0}) (_ : Y.Over (Spec (.of ℚ))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of ℚ))),
      IsLogResolution ℚ (⊥ : X.IdealSheafData) f := by
  dsimp only
  let X : Scheme.{0} := Spec (.of ℚ)
  let _ : X.Over (Spec (.of ℚ)) := ⟨𝟙 X⟩
  rintro ⟨Y, _, f, _, hf⟩
  exact not_isLogResolution_bot ℚ f hf

end _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities

namespace AlgebraicGeometry

/-! ### 2. Ideal-Sheaf Density Helpers (Standard Lean Axioms) -/

section Helpers

/-- On an integral scheme `X`, every nonzero quasi-coherent ideal sheaf `I ≠ ⊥` has dense open
support complement `I.support.compl` in `X`. -/
theorem dense_support_compl_of_ne_bot_of_isIntegral {X : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} (hI : I ≠ ⊥) : Dense (I.support.compl : Set X) := by
  have hgen : genericPoint X ∉ I.support := fun hmem ↦ hI <| by
    ext U : 2
    rw [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, eq_bot_iff]
    intro s hs
    refine Ideal.mem_bot.mpr (eq_zero_of_basicOpen_eq_bot s (eq_bot_iff.mpr fun x hx ↦ ?_))
    have hgen_s : genericPoint X ∈ X.basicOpen s :=
      ((genericPoint_spec X).specializes (Set.mem_univ x)).mem_open (X.basicOpen s).isOpen hx
    have hgen_U : genericPoint X ∈ U.val := X.basicOpen_le s hgen_s
    have hzero := (I.mem_support_iff_of_mem hgen_U).mp hmem
    rw [Scheme.mem_zeroLocus_iff] at hzero
    exact hzero s hs hgen_s
  exact I.support.compl.isOpen.dense ⟨genericPoint X, hgen⟩

/-- The product of two ideal sheaves with dense open support complements has dense open support
complement. -/
theorem dense_support_compl_mul {X : Scheme.{u}} {I J : X.IdealSheafData}
    (hI : Dense (I.support.compl : Set X)) (hJ : Dense (J.support.compl : Set X)) :
    Dense ((I * J).support.compl : Set X) := by
  have heq : ((I * J).support.compl : Set X) =
      (I.support.compl : Set X) ∩ (J.support.compl : Set X) := by
    ext x
    simp [Closeds.compl, Scheme.IdealSheafData.support_mul]
  exact heq ▸ Dense.inter_of_isOpen_left hI hJ I.support.compl.isOpen

/-- Taking the radical of an ideal sheaf is idempotent. -/
theorem radical_radical {X : Scheme.{u}} (I : X.IdealSheafData) :
    I.radical.radical = I.radical := by
  ext U : 2
  exact Ideal.radical_idem (I.ideal U)

/-- On any scheme `X` locally of finite type over a characteristic-zero field `k`, the unit ideal
sheaf `⊤` restricts to a simple normal crossings divisor on every open subscheme of
`X.regularLocus`. -/
private lemma top_isNormalCrossings_on_regularLocus (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (U : X.Opens) (hU : (U : Set X) ⊆ X.regularLocus) :
    (_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings k ((⊤ :
      X.IdealSheafData).comap U.ι)) := by
  have : LocallyOfFiniteType (U.toScheme ↘ Spec (.of k)) := by
    rw [← Scheme.Opens.ι_comp_over]
    infer_instance
  have : Smooth (U.toScheme ↘ Spec (.of k)) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Opens.coe_eq_univ,
      Scheme.Hom.smoothLocus_eq_regularLocus_of_perfectField]
    refine Set.eq_univ_iff_forall.mpr fun x ↦ Scheme.mem_regularLocus.mpr ?_
    exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion U.ι x).mp
      (Scheme.mem_regularLocus.mp (hU x.property))
  rw [Scheme.IdealSheafData.comap_top]
  exact Scheme.IdealSheafData.isNormalCrossings_top_of_smooth k

end Helpers

/-! ### 3. Classical Specializations of Hironaka's Strong Log Resolution -/

section Pillars

/-- **Hironaka's Strong Resolution of Singularities in Characteristic Zero**
(Hironaka 1964, *Ann. of Math.* (2) **79**, 109–203 and 205–326,
DOI `10.2307/1970486` / `10.2307/1970547`; Bierstone–Milman 1997, *Invent. Math.* **128**,
207–302, DOI `10.1007/s002220050141`; Włodarczyk 2005, *J. Amer. Math. Soc.* **18**, no. 4,
779–822, DOI `10.1090/S0894-0347-05-00493-5`): every reduced, separated scheme `X` of finite type
over a field `k` of characteristic zero admits a strong resolution of singularities `f : Y ⟶ X`
over `k`, realized as a finite modification blowup tower whose exceptional locus is cut out by a
simple (algebraic) normal crossings divisor `E` on `Y` over `k`. -/
@[megatheorem_corollary]
theorem hironaka_strongResolution (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IsReduced X] [IsSeparated (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k)))
      (n : ℕ) (E : Y.IdealSheafData),
      IsStrongResolution
        f ∧
        IsBlowupTower n f ∧
          (_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings k E) ∧
        (E.support : Set Y) = f.exceptionalLocus := by
  have hI : Dense (((⊤ : X.IdealSheafData).support.compl : Set X)) := by
    have heq : (((⊤ : X.IdealSheafData).support.compl : Set X)) = Set.univ := by
      ext x
      simp [Closeds.compl, Scheme.IdealSheafData.support_top]
    rw [heq]
    exact dense_univ
  obtain ⟨Y, _, f, _, n, E, hf_log, hf_tower, hE_nc, -, hE_supp⟩ :=
    _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.hironaka_strongLogResolution k X
      ⊤ (top_isNormalCrossings_on_regularLocus k X) ⊤ hI
  have : Smooth (Y ↘ Spec (.of k)) := hE_nc.smooth_over
  exact ⟨Y, inferInstance, f, inferInstance, n, E,
    (isLogResolution_top_iff k f).mp hf_log, hf_tower, hE_nc, hE_supp⟩

/-- **Hironaka's Embedded Log Principalization with Simple Normal Crossings Boundary**
(Hironaka 1964, *Ann. of Math.* (2) **79**, 109–203 and 205–326,
DOI `10.2307/1970486` / `10.2307/1970547`; Bierstone–Milman 1997, *Invent. Math.* **128**,
207–302, DOI `10.1007/s002220050141`; Włodarczyk 2005, *J. Amer. Math. Soc.* **18**, no. 4,
779–822, DOI `10.1090/S0894-0347-05-00493-5`): given a separated quasi-compact scheme `X` over a
field `k` of characteristic zero equipped with a simple (algebraic) normal crossings divisor `D`
over `k` (automatically making `X` smooth and of finite type over `k`) and a quasi-coherent ideal
sheaf `I` on `X` with nowhere-dense support, there exists a finite modification blowup tower
`f : Y ⟶ X` over `k` that is a log resolution of `(X, I)` over `k` (restricting to an isomorphism
over every open subscheme of `X \ V(I)`) with simple normal crossings exceptional divisor `E`
cutting out `f.exceptionalLocus` and combined simple normal crossings boundary
`((I.comap f) * (D.comap f) * E).radical`. -/
@[megatheorem_corollary]
theorem hironaka_embeddedLogPrincipalization (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] (D : X.IdealSheafData) (hD :
      (_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings k D))
    (I : X.IdealSheafData) (hI : Dense (I.support.compl : Set X)) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k)))
      (n : ℕ) (E : Y.IdealSheafData),
      IsLogResolution
        k I
        f ∧
        IsBlowupTower n f ∧
          (_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings k E) ∧
        (_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings k ((I.comap
          f)
          *
          (D.comap f) * E).radical) ∧
        (E.support : Set Y) = f.exceptionalLocus := by
  have : Smooth (X ↘ Spec (.of k)) := hD.smooth_over
  have : IsRegular X := hD.isRegular
  have : IsReduced X := Scheme.isReduced_of_regularLocus_eq_univ X.regularLocus_eq_univ
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstance
  exact _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.hironaka_strongLogResolution k X
    D (fun U _ ↦ Scheme.IdealSheafData.IsNormalCrossings.comap_of_isOpenImmersion hD U.ι) I hI

end Pillars

/-! ### 4. Structural Corollaries for Strong Resolutions -/

section StrongResolutionCorollaries

/-- Every reduced, separated scheme of finite type over a field `k` of characteristic zero admits a
strong resolution of singularities. -/
@[megatheorem_corollary]
theorem admitsStrongResolution_of_charZero (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IsReduced X] [IsSeparated (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    AdmitsStrongResolution X := by
  obtain ⟨Y, _, f, _, _, _, hf, -, -, -⟩ := hironaka_strongResolution k X
  exact ⟨Y, f, hf⟩

/-- Every reduced, separated scheme of finite type over a field `k` of characteristic zero admits a
desingularization. -/
@[megatheorem_corollary]
theorem admitsDesingularization_of_charZero (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IsReduced X] [IsSeparated (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    AdmitsDesingularization X :=
  (admitsStrongResolution_of_charZero k X).admitsDesingularization

/-- Every reduced, separated scheme `X` of finite type over a field `k` of characteristic zero
admits a strong resolution `f : Y ⟶ X` over `k` whose source `Y` is smooth over `Spec (.of k)`. -/
@[megatheorem_corollary]
theorem exists_smooth_isStrongResolution_of_charZero (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsReduced X] [IsSeparated (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k))),
      IsStrongResolution f ∧ Smooth (Y ↘ Spec (.of k)) := by
  obtain ⟨Y, _, f, _, _, E, hf, -, hE, -⟩ := hironaka_strongResolution k X
  exact ⟨Y, inferInstance, f, inferInstance, hf, hE.smooth_over⟩

/-- Every reduced scheme `X` proper over a field `k` of characteristic zero admits a strong
resolution `f : Y ⟶ X` over `k` whose source `Y` is proper and smooth over `Spec (.of k)`. -/
@[megatheorem_corollary]
theorem exists_proper_smooth_isStrongResolution_of_charZero (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsReduced X] [IsProper (X ↘ Spec (.of k))] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k))),
      IsStrongResolution f ∧ Smooth (Y ↘ Spec (.of k)) ∧ IsProper (Y ↘ Spec (.of k)) := by
  have : IsSeparated (X ↘ Spec (.of k)) := inferInstance
  have : QuasiCompact (X ↘ Spec (.of k)) := inferInstance
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstance
  obtain ⟨Y, _, f, _, hf, hsm⟩ := exists_smooth_isStrongResolution_of_charZero k X
  have : IsProper (Y ↘ Spec (.of k)) := by
    rw [← CategoryTheory.comp_over (f := f)]
    infer_instance
  exact ⟨Y, inferInstance, f, inferInstance, hf, hsm, inferInstance⟩

/-- Every integral, separated scheme `X` of finite type over a field `k` of characteristic zero
admits a strong resolution `f : Y ⟶ X` over `k` with `Y` integral and smooth over `Spec (.of k)`
and `X.functionField ≃+* Y.functionField`. -/
@[megatheorem_corollary]
theorem exists_integral_smooth_isStrongResolution_of_charZero (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X] [IsSeparated (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k)))
      (_ : IsIntegral Y),
      IsStrongResolution f ∧ Smooth (Y ↘ Spec (.of k)) ∧
        Nonempty (X.functionField ≃+* Y.functionField) := by
  obtain ⟨Y, _, f, _, hf, hsm⟩ := exists_smooth_isStrongResolution_of_charZero k X
  have : IsIntegral Y := IsDesingularization.isIntegral_source f
  exact ⟨Y, inferInstance, f, inferInstance, inferInstance, hf, hsm,
    ⟨IsBirational.functionFieldRingEquiv f⟩⟩

/-- Every normal integral, separated scheme `X` of finite type over a field `k` of characteristic
zero admits a strong resolution `f : Y ⟶ X` over `k` with `Y` smooth over `Spec (.of k)` that is
a contraction (`IsContraction f` and `IsIso f.c`). -/
@[megatheorem_corollary]
theorem exists_isContraction_isStrongResolution_of_isNormalScheme_of_charZero (k : Type u)
    [Field k] [CharZero k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
    [IsNormalScheme X] [IsSeparated (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k))),
      IsStrongResolution f ∧ Smooth (Y ↘ Spec (.of k)) ∧ IsContraction f ∧ IsIso f.c := by
  obtain ⟨Y, _, f, _, hf, hsm⟩ := exists_smooth_isStrongResolution_of_charZero k X
  exact ⟨Y, inferInstance, f, inferInstance, hf, hsm, IsDesingularization.toIsContraction f,
    IsDesingularization.isIso_c f⟩

end StrongResolutionCorollaries

/-! ### 5. General Log Resolutions and Simultaneous Principalization -/

section LogResolutionCorollaries

/-- **General Log Resolution on Singular Ambient Schemes in Characteristic Zero**: for any reduced,
separated scheme `X` of finite type over a field `k` of characteristic zero and any quasi-coherent
ideal sheaf `I` on `X` with nowhere-dense support, there exists a finite modification blowup tower
`f : Y ⟶ X` over `k` that is a log resolution of `(X, I)` over `k` with simple normal crossings
exceptional divisor `E` cutting out `f.exceptionalLocus` and combined simple normal crossings
boundary `((I.comap f) * E).radical`. -/
@[megatheorem_corollary]
theorem hironaka_logResolution (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IsReduced X] [IsSeparated (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (I : X.IdealSheafData) (hI : Dense (I.support.compl : Set X)) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k)))
      (n : ℕ) (E : Y.IdealSheafData),
      IsLogResolution
        k I
        f ∧
        IsBlowupTower n f ∧
          (_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings k E) ∧
        (_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings k ((I.comap
          f)
          * E).radical) ∧
        (E.support : Set Y) = f.exceptionalLocus := by
  obtain ⟨Y, _, f, _, n, E, hf_log, hf_tower, hE_nc, hcomb_nc, hE_supp⟩ :=
    _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.hironaka_strongLogResolution k X
      ⊤ (top_isNormalCrossings_on_regularLocus k X) I hI
  rw [Scheme.IdealSheafData.comap_top, ← Scheme.IdealSheafData.one_eq_top, mul_one] at hcomb_nc
  exact ⟨Y, inferInstance, f, inferInstance, n, E, hf_log, hf_tower, hE_nc, hcomb_nc, hE_supp⟩

/-- Every pair `(X, I)` consisting of a reduced, separated scheme `X` of finite type over a field
`k` of characteristic zero and a quasi-coherent ideal sheaf `I` with nowhere-dense support admits a
log resolution `f : Y ⟶ X` over `k` with `Y` smooth over `Spec (.of k)`. -/
@[megatheorem_corollary]
theorem exists_isLogResolution_of_charZero (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IsReduced X] [IsSeparated (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (I : X.IdealSheafData) (hI : Dense (I.support.compl : Set X)) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k))),
      IsLogResolution k I f ∧ Smooth (Y ↘ Spec (.of k)) := by
  obtain ⟨Y, _, f, _, _, E, hf_log, -, hE_nc, -, -⟩ := hironaka_logResolution k X I hI
  exact ⟨Y, inferInstance, f, inferInstance, hf_log, hE_nc.smooth_over⟩

/-- Every pair `(X, I)` consisting of a reduced, separated scheme `X` of finite type over a field
`k` of characteristic zero and a quasi-coherent ideal sheaf `I` with nowhere-dense support admits a
principalization `f : Y ⟶ X` over `k`. -/
@[megatheorem_corollary]
theorem exists_isPrincipalization_of_charZero (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IsReduced X] [IsSeparated (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (I : X.IdealSheafData) (hI : Dense (I.support.compl : Set X)) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k))),
      IsPrincipalization I f := by
  obtain ⟨Y, _, f, _, hf_log, -⟩ := exists_isLogResolution_of_charZero k X I hI
  exact ⟨Y, inferInstance, f, inferInstance, hf_log.toIsPrincipalization⟩

/-- On an integral, separated scheme `X` of finite type over a field `k` of characteristic zero,
every nonzero quasi-coherent ideal sheaf `I ≠ ⊥` admits a log resolution `f : Y ⟶ X` over `k` with
`Y` smooth over `Spec (.of k)`. -/
@[megatheorem_corollary]
theorem exists_isLogResolution_of_ne_bot_of_isIntegral_of_charZero (k : Type u) [Field k]
    [CharZero k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
    [IsSeparated (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (I : X.IdealSheafData) (hI : I ≠ ⊥) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k))),
      IsLogResolution k I f ∧ Smooth (Y ↘ Spec (.of k)) :=
  exists_isLogResolution_of_charZero k X I (dense_support_compl_of_ne_bot_of_isIntegral hI)

/-- On a reduced, separated scheme `X` of finite type over a field `k` of characteristic zero, the
vanishing ideal sheaf of any nowhere-dense closed subset `Z : Closeds X` admits a log resolution
`f : Y ⟶ X` over `k` with `Y` smooth over `Spec (.of k)`. -/
@[megatheorem_corollary]
theorem exists_isLogResolution_vanishingIdeal_of_charZero (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsReduced X] [IsSeparated (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (Z : Closeds X) (hZ : Dense (Z.compl : Set X)) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k))),
      IsLogResolution k (Scheme.IdealSheafData.vanishingIdeal Z) f ∧ Smooth (Y ↘ Spec (.of k)) :=
  exists_isLogResolution_of_charZero k X (Scheme.IdealSheafData.vanishingIdeal Z) <| by
    have heq : ((Scheme.IdealSheafData.vanishingIdeal Z).support.compl : Set X) =
        (Z.compl : Set X) := by
      ext x
      simp [Closeds.compl]
    rwa [heq]

/-- **Simultaneous Log Resolution of Two Ideal Sheaves in Characteristic Zero**: for any reduced,
separated scheme `X` of finite type over a field `k` of characteristic zero and any two
quasi-coherent ideal sheaves `I, J` on `X` with nowhere-dense supports, there exists a `k`-morphism
`f : Y ⟶ X` that is a log resolution of `(X, I * J)` over `k` such that `I.comap f` and `J.comap f`
are individually effective Cartier divisors and both `(I.comap f).radical` and `(J.comap f).radical`
are simple normal crossings divisors on `Y` over `k`. -/
@[megatheorem_corollary]
theorem exists_simultaneous_logResolution_of_charZero (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsReduced X] [IsSeparated (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (I J : X.IdealSheafData) (hI : Dense (I.support.compl : Set X))
    (hJ : Dense (J.support.compl : Set X)) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k))),
      IsLogResolution k (I * J) f ∧ (I.comap f).IsEffectiveCartier ∧
        (J.comap
          f).IsEffectiveCartier
          ∧ (_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings k
            (I.comap f).radical) ∧
        (_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings k (J.comap
          f).radical) := by
  obtain ⟨Y, _, f, _, hf_log, -⟩ :=
    exists_isLogResolution_of_charZero k X (I * J) (dense_support_compl_mul hI hJ)
  have : IsRegular Y := hf_log.isRegular_source
  have hIJ_cart : ((I.comap f) * (J.comap f)).IsEffectiveCartier := by
    rw [← Scheme.IdealSheafData.comap_mul]
    exact hf_log.isEffectiveCartier_comap
  have hI_cart : (I.comap f).IsEffectiveCartier :=
    Scheme.IdealSheafData.isEffectiveCartier_of_mul_left hIJ_cart
  have hJ_cart : (J.comap f).IsEffectiveCartier :=
    Scheme.IdealSheafData.isEffectiveCartier_of_mul_right hIJ_cart
  have hIJ_nc : (_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings k ((I
    * J).comap f).radical) :=
    hf_log.isNormalCrossings_radical_comap
  have hI_nc : (_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings k
    (I.comap f).radical) :=
    Scheme.IdealSheafData.IsNormalCrossings.radical_of_isEffectiveCartier_of_le_radical hIJ_nc
      hI_cart <| by
      rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.radical_mul]
      exact inf_le_left
  have hJ_nc : (_root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings k
    (J.comap f).radical) :=
    Scheme.IdealSheafData.IsNormalCrossings.radical_of_isEffectiveCartier_of_le_radical hIJ_nc
      hJ_cart <| by
      rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.radical_mul]
      exact inf_le_right
  exact ⟨Y, inferInstance, f, inferInstance, hf_log, hI_cart, hJ_cart, hI_nc, hJ_nc⟩

end LogResolutionCorollaries

end AlgebraicGeometry
