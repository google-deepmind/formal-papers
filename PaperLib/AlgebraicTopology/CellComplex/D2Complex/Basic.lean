module

public import PaperLib.AlgebraicTopology.SemilocallySimplyConnected.CellAttachment
public import PaperLib.AlgebraicTopology.UniversalCover.Functoriality
public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.Algebra.Homology.LinearYoneda
public import TauCeti.AlgebraicTopology.Cellular.Resolution

import TauCeti.AlgebraicTopology.Cellular.Incidence
import TauCeti.AlgebraicTopology.Cellular.Naturality
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.Homotopy.CellAttachment
import TauCeti.AlgebraicTopology.NotSimplyConnected
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.CWComplex.Abstract.Trans
import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

/-!
# Equivariant Cellular Chains, Cochains, and Wall's D2 Complexes

This module develops the equivariant cellular chain and cochain complexes of the universal cover
of a path-connected finite-dimensional Hausdorff CW complex and formalizes Wall's D2 complex
condition together with its split-injectivity characterization and concrete $3$-dimensional
separating witnesses.

## Main declarations

* `TauCeti.universalCoverCellularChainComplexRep`,
  `TauCeti.universalCoverCellularChainComplexRep_def`,
  `TauCeti.universalCoverCellularChainComplexRep_X`,
  `TauCeti.universalCoverCellularChainComplexRep_d`,
  `TauCeti.isZero_universalCoverCellularChainComplexRep_X_of_isEmpty`,
  `TauCeti.universalCoverCellularSingularHomologyIso`,
  `TauCeti.universalCoverCellularChainComplexRepBasepointIso`: equivariant cellular chains of the
  universal cover in `Rep R (FundamentalGroup X x₀)`, cellular–singular comparison, and
  basepoint-change isomorphism along a path.
* `TauCeti.equivariantCellularCochainComplex`, `TauCeti.equivariantCellularCochainComplex_def`,
  `TauCeti.equivariantCellularCohomology`, `TauCeti.equivariantCellularCohomology_def`:
  equivariant cellular cochains $\mathrm{Hom}_{R[\pi_1(X, x_0)]}(C_*(\widetilde X), M)$ and
  equivariant cellular cohomology $H^n(X; M)$.
* `TauCeti.IsD2Complex`, `TauCeti.isD2Complex_iff`,
  `TauCeti.universalCover_d_three_two_isSplitMono_iff`, `TauCeti.d2_vanishing_of_basepoint`,
  `TauCeti.isD2Complex_iff_isSplitMono`, `TauCeti.isD2Complex_of_isEmpty_cell_three`: Wall's D2
  complex condition, basepoint independence, equivalence with split injectivity of
  $\partial_3 : C_3(\widetilde X; \mathbb{Z}) \to C_2(\widetilde X; \mathbb{Z})$ over
  $\mathbb{Z}[\pi_1(X)]$, and the fact that every finite path-connected $2$-complex is a D2
  complex.
* `TauCeti.exists_nontrivial_threeDimensional_d2Complex`,
  `TauCeti.exists_nontrivial_threeComplex_not_isD2Complex`: concrete `[Nontrivial]` $3$-dimensional
  positive and negative witnesses for `TauCeti.IsD2Complex` via the cell attachments
  $S^2 \cup_{\mathrm{id}} D^3$ and $S^2 \cup_{\mathrm{const}} D^3$.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Metric Module Set Topology Topology.RelCWComplex
open scoped ContinuousMap Topology.Homotopy

universe u

namespace TauCeti

/-! ### Equivariant Cellular Chains and Cochains on the Universal Cover -/

section EquivariantCellular

variable (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (@univ X)]
  [RelCWComplex.FiniteDimensional (@univ X)] [PathConnectedSpace X]

/-- The equivariant cellular chain complex $C_*(\widetilde X; R)$ of the universal cover of a
path-connected finite-dimensional Hausdorff CW complex $X$ at basepoint $x_0$, as a chain complex
in `Rep R (FundamentalGroup X x₀)`. -/
def universalCoverCellularChainComplexRep (x₀ : X) (R : Type u) [CommRing R] :
    ChainComplex (Rep.{u} R (FundamentalGroup X x₀)) ℕ :=
  cellularChainComplexRep (univ : Set X)
    (isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional x₀) R

/-- Defining equation of `TauCeti.universalCoverCellularChainComplexRep`. -/
theorem universalCoverCellularChainComplexRep_def (x₀ : X) (R : Type u) [CommRing R] :
    universalCoverCellularChainComplexRep X x₀ R =
      cellularChainComplexRep (univ : Set X)
        (isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional x₀) R := by
  unfold universalCoverCellularChainComplexRep
  rfl

/-- Degree-$n$ object of `TauCeti.universalCoverCellularChainComplexRep`. -/
@[simp]
theorem universalCoverCellularChainComplexRep_X (x₀ : X) (R : Type u) [CommRing R] (n : ℕ) :
    (universalCoverCellularChainComplexRep X x₀ R).X n =
      Rep.of (cellularChainRepresentation (univ : Set X)
        (isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional x₀) R n) := by
  rw [universalCoverCellularChainComplexRep_def]
  exact cellularChainComplexRep_X _ _ R n

/-- Differential of `TauCeti.universalCoverCellularChainComplexRep`. -/
@[simp]
theorem universalCoverCellularChainComplexRep_d (x₀ : X) (R : Type u) [CommRing R] (n : ℕ) :
    (universalCoverCellularChainComplexRep X x₀ R).d (n + 1) n =
      eqToHom (universalCoverCellularChainComplexRep_X X x₀ R (n + 1)) ≫
        cellularDifferentialRep (univ : Set X)
          (isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional x₀) R n ≫
        eqToHom (universalCoverCellularChainComplexRep_X X x₀ R n).symm := by
  unfold universalCoverCellularChainComplexRep
  exact cellularChainComplexRep_d _ _ R n

/-- If $X$ has no $n$-cells, then degree $n$ of `universalCoverCellularChainComplexRep X x₀ R` is
a zero object. -/
theorem isZero_universalCoverCellularChainComplexRep_X_of_isEmpty (x₀ : X) (R : Type u)
    [CommRing R] {n : ℕ} [IsEmpty (cell (univ : Set X) n)] :
    IsZero ((universalCoverCellularChainComplexRep X x₀ R).X n) := by
  let hG := isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional x₀
  let _ : CWComplex ((UniversalCover.proj : UniversalCover x₀ → X) ⁻¹' univ) :=
    cwComplexPreimage (univ : Set X) hG.isCoveringMap
  have _ : T2Space (UniversalCover x₀) := hG.isCoveringMap.t2Space
  have _ : IsEmpty (cell ((UniversalCover.proj : UniversalCover x₀ → X) ⁻¹' univ) n) :=
    (cellPreimageEquiv (univ : Set X) hG.isCoveringMap n).isEmpty_congr.mpr inferInstance
  have hmod : IsZero (cellularChainGroup ((UniversalCover.proj : UniversalCover x₀ → X) ⁻¹' univ)
      (ModuleCat.of R R) n) :=
    isZero_cellularChainGroup _ n (ModuleCat.of R R)
  rw [universalCoverCellularChainComplexRep_X, Rep.isZero_iff]
  exact ModuleCat.isZero_iff_subsingleton.mp hmod

/-- The equivariant cellular cochain complex
$\mathrm{Hom}_{R[\pi_1(X, x_0)]}(C_*(\widetilde X), M)$ with coefficients in a left
$R[\pi_1(X, x_0)]$-module $M$. -/
def equivariantCellularCochainComplex {x₀ : X} (R : Type u) [CommRing R]
    (M : Rep.{u} R (FundamentalGroup X x₀)) : CochainComplex (ModuleCat.{u} R) ℕ :=
  (universalCoverCellularChainComplexRep X x₀ R).linearYonedaObj R M

/-- Defining equation of `TauCeti.equivariantCellularCochainComplex`. -/
theorem equivariantCellularCochainComplex_def {x₀ : X} (R : Type u) [CommRing R]
    (M : Rep.{u} R (FundamentalGroup X x₀)) :
    equivariantCellularCochainComplex X R M =
      (universalCoverCellularChainComplexRep X x₀ R).linearYonedaObj R M := by
  unfold equivariantCellularCochainComplex
  rfl

/-- Equivariant cellular cohomology $H^n(X; M)$ of $X$ with local coefficients in a left
$R[\pi_1(X, x_0)]$-module $M$, computed from
$\mathrm{Hom}_{R[\pi_1(X, x_0)]}(C_*(\widetilde X), M)$. -/
def equivariantCellularCohomology {x₀ : X} (R : Type u) [CommRing R]
    (M : Rep.{u} R (FundamentalGroup X x₀)) (n : ℕ) : ModuleCat.{u} R :=
  (equivariantCellularCochainComplex X R M).homology n

/-- Defining equation of `TauCeti.equivariantCellularCohomology`. -/
theorem equivariantCellularCohomology_def {x₀ : X} (R : Type u) [CommRing R]
    (M : Rep.{u} R (FundamentalGroup X x₀)) (n : ℕ) :
    equivariantCellularCohomology X R M n =
      (equivariantCellularCochainComplex X R M).homology n := by
  unfold equivariantCellularCohomology
  rfl

/-- Forgetting the $\pi_1(X, x_0)$-action identifies the homology of
`universalCoverCellularChainComplexRep X x₀ R` with the singular homology of `UniversalCover x₀`. -/
def universalCoverCellularSingularHomologyIso (x₀ : X) (R : Type u) [CommRing R] (n : ℕ) :
    (((forget₂ (Rep.{u} R (FundamentalGroup X x₀)) (ModuleCat.{u} R)).mapHomologicalComplex _).obj
      (universalCoverCellularChainComplexRep X x₀ R)).homology n ≅
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of (UniversalCover x₀)) :=
  let hG := isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional x₀
  let C' : Set (UniversalCover x₀) := (UniversalCover.proj : UniversalCover x₀ → X) ⁻¹' univ
  let _ : CWComplex C' := cwComplexPreimage (univ : Set X) hG.isCoveringMap
  have _ : T2Space (UniversalCover x₀) := hG.isCoveringMap.t2Space
  let eHomeo : C' ≃ₜ UniversalCover x₀ :=
    (Homeomorph.setCongr preimage_univ).trans (Homeomorph.Set.univ (UniversalCover x₀))
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (eqToIso (congrArg
        (((forget₂ (Rep.{u} R (FundamentalGroup X x₀))
          (ModuleCat.{u} R)).mapHomologicalComplex _).obj)
        (universalCoverCellularChainComplexRep_def X x₀ R)) ≪≫
        cellularChainComplexRepForget₂Iso (univ : Set X) hG R) ≪≫
    cellularSingularHomologyIsoOfCWComplex C' (ModuleCat.of R R) n ≪≫
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).mapIso
      (TopCat.isoOfHomeo eHomeo)

/-- Defining equation for the forward morphism of `universalCoverCellularSingularHomologyIso`. -/
theorem universalCoverCellularSingularHomologyIso_hom (x₀ : X) (R : Type u) [CommRing R] (n : ℕ) :
    let hG := isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional x₀
    let C' : Set (UniversalCover x₀) := (UniversalCover.proj : UniversalCover x₀ → X) ⁻¹' univ
    let _ : CWComplex C' := cwComplexPreimage (univ : Set X) hG.isCoveringMap
    have _ : T2Space (UniversalCover x₀) := hG.isCoveringMap.t2Space
    let eHomeo : C' ≃ₜ UniversalCover x₀ :=
      (Homeomorph.setCongr preimage_univ).trans (Homeomorph.Set.univ (UniversalCover x₀))
    (universalCoverCellularSingularHomologyIso X x₀ R n).hom =
      (HomologicalComplex.homologyFunctor _ _ n).map
          (eqToHom (congrArg
            (((forget₂ (Rep.{u} R (FundamentalGroup X x₀))
              (ModuleCat.{u} R)).mapHomologicalComplex _).obj)
            (universalCoverCellularChainComplexRep_def X x₀ R)) ≫
            (cellularChainComplexRepForget₂Iso (univ : Set X) hG R).hom) ≫
        (cellularSingularHomologyIsoOfCWComplex C' (ModuleCat.of R R) n).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.isoOfHomeo eHomeo).hom := by
  rfl

end EquivariantCellular

/-! ### Wall's D2 Complex Condition and Split-Injectivity Characterization -/

section WallD2Complex

/-- **Wall's D2 complex condition** (`IsD2Complex X`): a Hausdorff CW complex $X$ on `Set.univ` is
a *D2 complex* if it is finite (`RelCWComplex.Finite (univ : Set X)`), path-connected
(`PathConnectedSpace X`), of dimension at most $3$ (`∀ n ≥ 4, IsEmpty (cell (univ : Set X) n)`),
and for every basepoint $x_0 : X$, the integral singular homology $H_3(\widetilde X; \mathbb{Z})$
of the universal cover vanishes and the equivariant cellular cohomology $H^3(X; M)$ vanishes for
every left $\mathbb{Z}[\pi_1(X, x_0)]$-module $M$. -/
class IsD2Complex (X : Type) [TopologicalSpace X] [T2Space X]
    [CWComplex (@univ X)] : Prop where
  /-- A D2 complex has finitely many cells in total. -/
  finite : RelCWComplex.Finite (univ : Set X)
  /-- A D2 complex is path-connected. -/
  pathConnected : PathConnectedSpace X
  /-- A D2 complex has dimension at most $3$ (no cells in dimensions $n \ge 4$). -/
  isEmpty_cell_of_four_le : ∀ ⦃n : ℕ⦄, 4 ≤ n → IsEmpty (cell (univ : Set X) n)
  /-- $H_3(\widetilde X; \mathbb{Z}) = 0$ for the universal cover at any basepoint. -/
  isZero_universalCover_homology_three :
    ∀ x₀ : X, IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (UniversalCover x₀)))
  /-- $H^3(X; M) = 0$ for every left $\mathbb{Z}[\pi_1(X, x_0)]$-module $M$. -/
  isZero_equivariantCellularCohomology_three :
    ∀ (x₀ : X) (M : Rep.{0} ℤ (FundamentalGroup X x₀)),
      have _ := finite.toFiniteDimensional
      have _ := pathConnected
      IsZero (equivariantCellularCohomology X ℤ M 3)

/-- Unfolding characterization of `TauCeti.IsD2Complex`. -/
theorem isD2Complex_iff (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (@univ X)] :
    IsD2Complex X ↔
      ∃ (hfin : RelCWComplex.Finite (univ : Set X)) (hpc : PathConnectedSpace X),
        (∀ ⦃n : ℕ⦄, 4 ≤ n → IsEmpty (cell (univ : Set X) n)) ∧
        (∀ x₀ : X, IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of (UniversalCover x₀)))) ∧
        (∀ (x₀ : X) (M : Rep.{0} ℤ (FundamentalGroup X x₀)),
          have _ := hfin.toFiniteDimensional
          have _ := hpc
          IsZero (equivariantCellularCohomology X ℤ M 3)) :=
  ⟨fun h ↦ ⟨h.finite, h.pathConnected, h.isEmpty_cell_of_four_le,
    h.isZero_universalCover_homology_three, h.isZero_equivariantCellularCohomology_three⟩,
   fun ⟨hfin, hpc, hdim, hh3, hcoh3⟩ ↦ ⟨hfin, hpc, hdim, hh3, hcoh3⟩⟩

section SplitMonoCharacterization

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (@univ X)]
  [RelCWComplex.Finite (@univ X)] [PathConnectedSpace X]

/-- For a finite path-connected CW complex $X$ of dimension at most $3$ at a fixed basepoint
$x_0 : X$, the vanishing conditions $H_3(\widetilde X; \mathbb{Z}) = 0$ and
$\forall M,\ H^3(X; M) = 0$ hold if and only if the equivariant cellular boundary
$\partial_3 : C_3(\widetilde X; \mathbb{Z}) \to C_2(\widetilde X; \mathbb{Z})$ is split injective
in `Rep ℤ (FundamentalGroup X x₀)`. -/
theorem universalCover_d_three_two_isSplitMono_iff (x₀ : X)
    (hdim : ∀ ⦃n : ℕ⦄, 4 ≤ n → IsEmpty (cell (univ : Set X) n)) :
    (IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (UniversalCover x₀))) ∧
      ∀ M : Rep.{0} ℤ (FundamentalGroup X x₀), IsZero (equivariantCellularCohomology X ℤ M 3)) ↔
    IsSplitMono ((universalCoverCellularChainComplexRep X x₀ ℤ).d 3 2) := by
  let K := universalCoverCellularChainComplexRep X x₀ ℤ
  have _ : IsEmpty (cell (univ : Set X) 4) := hdim le_rfl
  have hK4 : IsZero (K.X 4) := isZero_universalCoverCellularChainComplexRep_X_of_isEmpty X x₀ ℤ
  have hd43 : K.d 4 3 = 0 := hK4.eq_of_src _ _
  constructor
  · rintro ⟨-, hcoh⟩
    have hexact : (equivariantCellularCochainComplex X ℤ (K.X 3)).ExactAt 3 :=
      (HomologicalComplex.exactAt_iff_isZero_homology _ 3).mpr (hcoh (K.X 3))
    rw [equivariantCellularCochainComplex_def] at hexact
    have hexact' := (@ChainComplex.exactAt_linearYonedaObj_succ_iff
      (Rep.{0} ℤ (FundamentalGroup X x₀)) _ ℤ Int.instCommRing.toRing _ Rep.instLinear
      K (K.X 3) 2).mp hexact
    obtain ⟨r, hr⟩ := hexact' (𝟙 (K.X 3)) (by rw [hd43, zero_comp])
    exact ⟨⟨⟨r, hr⟩⟩⟩
  · intro hsplit
    refine ⟨?_, fun M ↦ ?_⟩
    · let F := (forget₂ (Rep.{0} ℤ (FundamentalGroup X x₀)) (ModuleCat.{0} ℤ)).mapHomologicalComplex
        (ComplexShape.down ℕ)
      have _ : IsSplitMono ((F.obj K).d 3 2) := by
        rw [Functor.mapHomologicalComplex_obj_d]
        infer_instance
      have hexF : (F.obj K).ExactAt 3 := by
        rw [HomologicalComplex.exactAt_iff' _ 4 3 2 (by simp) (by simp),
          ShortComplex.moduleCat_exact_iff]
        intro a ha
        have hinj : Function.Injective ((F.obj K).d 3 2).hom :=
          (ModuleCat.mono_iff_injective _).mp inferInstance
        have ha0 : a = 0 := hinj (ha.trans (map_zero _).symm)
        exact ⟨0, by simp [ha0]⟩
      exact hexF.isZero_homology.of_iso (universalCoverCellularSingularHomologyIso X x₀ ℤ 3).symm
    · rw [equivariantCellularCohomology_def, equivariantCellularCochainComplex_def,
        ← HomologicalComplex.exactAt_iff_isZero_homology]
      refine (@ChainComplex.exactAt_linearYonedaObj_succ_iff
        (Rep.{0} ℤ (FundamentalGroup X x₀)) _ ℤ Int.instCommRing.toRing _ Rep.instLinear
        K M 2).mpr fun f _ ↦ ?_
      exact ⟨retraction (K.d 3 2) ≫ f, by rw [← Category.assoc, IsSplitMono.id, Category.id_comp]⟩

end SplitMonoCharacterization

section BasepointChange

private lemma basepointChangeHomeomorph_symm_smul {X : Type u} [TopologicalSpace X]
    {x₀ x₁ : X} (γ : Path x₀ x₁)
    (g : FundamentalGroup X x₀) (e : UniversalCover x₀) :
    UniversalCover.basepointChangeHomeomorph γ.symm (g • e) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ g •
        UniversalCover.basepointChangeHomeomorph γ.symm e := by
  rcases e with ⟨z, q⟩
  rw [UniversalCover.smul_mk, UniversalCover.basepointChangeHomeomorph_apply_mk,
    UniversalCover.basepointChangeHomeomorph_apply_mk, UniversalCover.smul_mk,
    ← map_inv, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply,
    Path.Homotopic.Quotient.mk_symm]
  congr 1
  let γq := Path.Homotopic.Quotient.mk γ
  change γq.symm.trans (g⁻¹.toPath.trans q) =
    (γq.symm.trans (g⁻¹.toPath.trans γq)).trans (γq.symm.trans q)
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc γq, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (@univ X)]
  [RelCWComplex.FiniteDimensional (@univ X)] [PathConnectedSpace X]

private lemma isCellular_basepointChangePreimage {x₀ x₁ : X} (γ : Path x₁ x₀) :
    let hG₀ := isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional x₀
    let hG₁ := isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional x₁
    let _ : CWComplex ((UniversalCover.proj : UniversalCover x₀ → X) ⁻¹' univ) :=
      cwComplexPreimage (univ : Set X) hG₀.isCoveringMap
    let _ : CWComplex ((UniversalCover.proj : UniversalCover x₁ → X) ⁻¹' univ) :=
      cwComplexPreimage (univ : Set X) hG₁.isCoveringMap
    have _ : T2Space (UniversalCover x₀) := hG₀.isCoveringMap.t2Space
    have _ : T2Space (UniversalCover x₁) := hG₁.isCoveringMap.t2Space
    IsCellular ((UniversalCover.proj : UniversalCover x₀ → X) ⁻¹' univ)
      ((UniversalCover.proj : UniversalCover x₁ → X) ⁻¹' univ)
      (TopCat.ofHom ⟨fun e ↦ ⟨UniversalCover.basepointChangeHomeomorph γ e.val, mem_univ _⟩,
        ((UniversalCover.basepointChangeHomeomorph γ).continuous.comp
          continuous_subtypeVal).subtype_mk _⟩) := by
  let hG₀ := isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional x₀
  let hG₁ := isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional x₁
  let C₀ : Set (UniversalCover x₀) := (UniversalCover.proj : UniversalCover x₀ → X) ⁻¹' univ
  let C₁ : Set (UniversalCover x₁) := (UniversalCover.proj : UniversalCover x₁ → X) ⁻¹' univ
  let _ : CWComplex C₀ := cwComplexPreimage (univ : Set X) hG₀.isCoveringMap
  let _ : CWComplex C₁ := cwComplexPreimage (univ : Set X) hG₁.isCoveringMap
  have _ : T2Space (UniversalCover x₀) := hG₀.isCoveringMap.t2Space
  have _ : T2Space (UniversalCover x₁) := hG₁.isCoveringMap.t2Space
  let eHomeo := UniversalCover.basepointChangeHomeomorph γ
  refine isCellular_of_map_eq C₀ C₁ (fun _ h ↦ h.elim) fun n c ↦ ?_
  let p₀ := cellPreimageEquiv (univ : Set X) hG₀.isCoveringMap n c
  have hc_eq : (cellPreimageEquiv (univ : Set X) hG₀.isCoveringMap n).symm p₀ = c :=
    Equiv.symm_apply_apply _ c
  let p₁ : Σ i : cell (univ : Set X) n, UniversalCover.proj ⁻¹' {map n i 0} :=
    ⟨p₀.1, ⟨eHomeo p₀.2.val,
        (UniversalCover.proj_basepointChangeHomeomorph γ p₀.2.val).trans p₀.2.property⟩⟩
  let c' : cell C₁ n := (cellPreimageEquiv (univ : Set X) hG₁.isCoveringMap n).symm p₁
  refine ⟨c', fun x hx _ ↦ ?_⟩
  change eHomeo (map n c x) = map n c' x
  have : PreconnectedSpace (closedBall (0 : Fin n → ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
  let L₁ : closedBall (0 : Fin n → ℝ) 1 → UniversalCover x₁ := fun z ↦ eHomeo (map n c z.val)
  let L₂ : closedBall (0 : Fin n → ℝ) 1 → UniversalCover x₁ := fun z ↦ map n c' z.val
  have hL₁ : Continuous L₁ := eHomeo.continuous.comp (continuous_map_closedBall c)
  have hL₂ : Continuous L₂ := continuous_map_closedBall c'
  have hcomp : UniversalCover.proj ∘ L₁ = UniversalCover.proj ∘ L₂ := by
    ext z
    change (eHomeo (map n c z.val)).proj = (map n c' z.val).proj
    rw [UniversalCover.proj_basepointChangeHomeomorph, ← hc_eq,
      apply_map_cellPreimageEquiv_symm (univ : Set X) hG₀.isCoveringMap p₀ z.property,
      apply_map_cellPreimageEquiv_symm (univ : Set X) hG₁.isCoveringMap p₁ z.property]
  have h0 : L₁ ⟨0, mem_closedBall_self zero_le_one⟩ =
      L₂ ⟨0, mem_closedBall_self zero_le_one⟩ := by
    change eHomeo (map n c 0) = map n c' 0
    rw [← hc_eq, map_cellPreimageEquiv_symm_zero, map_cellPreimageEquiv_symm_zero]
  exact congr_fun (hG₁.isCoveringMap.eq_of_comp_eq hL₁ hL₂ hcomp
    ⟨0, mem_closedBall_self zero_le_one⟩ h0) ⟨x, hx⟩

private lemma cellularChainGroupMap_eq_of_eq {E₀ E₁ : Type u} [TopologicalSpace E₀]
    [TopologicalSpace E₁] [T2Space E₀] [T2Space E₁] (C₀ : Set E₀) (C₁ : Set E₁)
    [CWComplex C₀] [CWComplex C₁] {f g : TopCat.of C₀ ⟶ TopCat.of C₁}
    (hf : IsCellular C₀ C₁ f) (hg : IsCellular C₀ C₁ g) (h : f = g) (R : Type u) [CommRing R]
    (n : ℕ) :
    cellularChainGroupMap C₀ C₁ hf (ModuleCat.of R R) n =
      cellularChainGroupMap C₀ C₁ hg (ModuleCat.of R R) n := by
  subst h
  rfl

/-- Basepoint-change isomorphism for `universalCoverCellularChainComplexRep` along a path
$\gamma : x_0 \leadsto x_1$. -/
def universalCoverCellularChainComplexRepBasepointIso {x₀ x₁ : X} (γ : Path x₀ x₁)
    (R : Type u) [CommRing R] :
    universalCoverCellularChainComplexRep X x₀ R ≅
      ((Rep.resFunctor (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom
        ).mapHomologicalComplex _).obj (universalCoverCellularChainComplexRep X x₁ R) := by
  let hG₀ := isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional x₀
  let hG₁ := isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional x₁
  let C₀ : Set (UniversalCover x₀) := (UniversalCover.proj : UniversalCover x₀ → X) ⁻¹' univ
  let C₁ : Set (UniversalCover x₁) := (UniversalCover.proj : UniversalCover x₁ → X) ⁻¹' univ
  let _ : CWComplex C₀ := cwComplexPreimage (univ : Set X) hG₀.isCoveringMap
  let _ : CWComplex C₁ := cwComplexPreimage (univ : Set X) hG₁.isCoveringMap
  have _ : T2Space (UniversalCover x₀) := hG₀.isCoveringMap.t2Space
  have _ : T2Space (UniversalCover x₁) := hG₁.isCoveringMap.t2Space
  let φ := FundamentalGroup.fundamentalGroupMulEquivOfPath γ
  have hf_cell := isCellular_basepointChangePreimage γ.symm
  have hg_cell := isCellular_basepointChangePreimage γ
  let fTop : TopCat.of C₀ ⟶ TopCat.of C₁ :=
    TopCat.ofHom ⟨fun e ↦ ⟨UniversalCover.basepointChangeHomeomorph γ.symm e.val, mem_univ _⟩,
      ((UniversalCover.basepointChangeHomeomorph γ.symm).continuous.comp
        continuous_subtypeVal).subtype_mk _⟩
  let gTop : TopCat.of C₁ ⟶ TopCat.of C₀ :=
    TopCat.ofHom ⟨fun e ↦ ⟨UniversalCover.basepointChangeHomeomorph γ e.val, mem_univ _⟩,
      ((UniversalCover.basepointChangeHomeomorph γ).continuous.comp
        continuous_subtypeVal).subtype_mk _⟩
  have hfg_top : fTop ≫ gTop = 𝟙 _ := by
    refine TopCat.ext fun e ↦ Subtype.ext ?_
    change UniversalCover.basepointChangeHomeomorph γ
      (UniversalCover.basepointChangeHomeomorph γ.symm e.val) = e.val
    rw [← UniversalCover.basepointChangeHomeomorph_symm γ, Homeomorph.apply_symm_apply]
  have hgf_top : gTop ≫ fTop = 𝟙 _ := by
    refine TopCat.ext fun e ↦ Subtype.ext ?_
    change UniversalCover.basepointChangeHomeomorph γ.symm
      (UniversalCover.basepointChangeHomeomorph γ e.val) = e.val
    rw [← UniversalCover.basepointChangeHomeomorph_symm γ, Homeomorph.symm_apply_apply]
  have hfg_grp (n : ℕ) :
      cellularChainGroupMap C₀ C₁ hf_cell (ModuleCat.of R R) n ≫
        cellularChainGroupMap C₁ C₀ hg_cell (ModuleCat.of R R) n = 𝟙 _ := by
    rw [← cellularChainGroupMap_comp]
    exact (cellularChainGroupMap_eq_of_eq C₀ C₀ _ (isCellular_id C₀) hfg_top R n).trans
      (cellularChainGroupMap_id C₀ (ModuleCat.of R R) n)
  have hgf_grp (n : ℕ) :
      cellularChainGroupMap C₁ C₀ hg_cell (ModuleCat.of R R) n ≫
        cellularChainGroupMap C₀ C₁ hf_cell (ModuleCat.of R R) n = 𝟙 _ := by
    rw [← cellularChainGroupMap_comp]
    exact (cellularChainGroupMap_eq_of_eq C₁ C₁ _ (isCellular_id C₁) hgf_top R n).trans
      (cellularChainGroupMap_id C₁ (ModuleCat.of R R) n)
  have hequiv (n : ℕ) (g : FundamentalGroup X x₀) :
      cellularChainGroupMap C₀ C₁ hf_cell (ModuleCat.of R R) n ≫
        cellularChainGroupMap C₁ C₁ (isCellular_preimageSMul _ hG₁ (φ g)) (ModuleCat.of R R) n =
      cellularChainGroupMap C₀ C₀ (isCellular_preimageSMul _ hG₀ g) (ModuleCat.of R R) n ≫
        cellularChainGroupMap C₀ C₁ hf_cell (ModuleCat.of R R) n := by
    rw [← cellularChainGroupMap_comp, ← cellularChainGroupMap_comp]
    have htop : fTop ≫ preimageSMul (univ : Set X) hG₁ (φ g) =
        preimageSMul (univ : Set X) hG₀ g ≫ fTop := by
      refine TopCat.ext fun e ↦ Subtype.ext ?_
      change ((preimageSMul (univ : Set X) hG₁ (φ g)) (fTop e) : UniversalCover x₁) =
        UniversalCover.basepointChangeHomeomorph γ.symm
          ((preimageSMul (univ : Set X) hG₀ g) e : UniversalCover x₀)
      rw [coe_preimageSMul_apply, coe_preimageSMul_apply]
      exact (basepointChangeHomeomorph_symm_smul γ g e.val).symm
    exact cellularChainGroupMap_eq_of_eq C₀ C₁ _ _ htop R n
  let toResRep (n : ℕ) :
      Rep.of (cellularChainRepresentation (univ : Set X) hG₀ R n) ≅
        (Rep.resFunctor φ.toMonoidHom).obj
          (Rep.of (cellularChainRepresentation (univ : Set X) hG₁ R n)) := by
    refine Rep.mkIso (Representation.Equiv.mk
      (LinearEquiv.ofLinearMap ((cellularChainGroupMap C₀ C₁ hf_cell (ModuleCat.of R R) n).hom)
        ((cellularChainGroupMap C₁ C₀ hg_cell (ModuleCat.of R R) n).hom)
        (congrArg ModuleCat.Hom.hom (hgf_grp n))
        (congrArg ModuleCat.Hom.hom (hfg_grp n))) ?_)
    intro g
    refine LinearMap.ext fun v ↦ ?_
    have h := congrArg (fun m ↦ m.hom v) (hequiv n g)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    change (cellularChainGroupMap C₀ C₁ hf_cell (ModuleCat.of R R) n).hom
        ((cellularChainRepresentation (univ : Set X) hG₀ R n g) v) =
      (cellularChainRepresentation (univ : Set X) hG₁ R n (φ g))
        ((cellularChainGroupMap C₀ C₁ hf_cell (ModuleCat.of R R) n).hom v)
    rw [cellularChainRepresentation_apply, cellularChainRepresentation_apply]
    exact h.symm
  let toResObj (n : ℕ) :
      (universalCoverCellularChainComplexRep X x₀ R).X n ≅
        (Rep.resFunctor φ.toMonoidHom).obj ((universalCoverCellularChainComplexRep X x₁ R).X n) :=
    eqToIso (universalCoverCellularChainComplexRep_X X x₀ R n) ≪≫
      toResRep n ≪≫
      (Rep.resFunctor φ.toMonoidHom).mapIso
        (eqToIso (universalCoverCellularChainComplexRep_X X x₁ R n).symm)
  refine HomologicalComplex.Hom.isoOfComponents toResObj fun i j hij ↦ ?_
  have hij' : j + 1 = i := by simpa using hij
  subst hij'
  have hcomm_rep : (toResRep (j + 1)).hom ≫
      (Rep.resFunctor φ.toMonoidHom).map (cellularDifferentialRep (univ : Set X) hG₁ R j) =
    cellularDifferentialRep (univ : Set X) hG₀ R j ≫ (toResRep j).hom := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_))
    have hcomm :=
      cellularChainGroupMap_comp_cellularDifferential C₀ C₁ hf_cell (ModuleCat.of R R) j
    have hv := congrArg (fun m ↦ m.hom v) hcomm
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hv
    change (cellularDifferentialRep (univ : Set X) hG₁ R j).hom.toLinearMap
        ((cellularChainGroupMap C₀ C₁ hf_cell (ModuleCat.of R R) (j + 1)).hom v) =
      (cellularChainGroupMap C₀ C₁ hf_cell (ModuleCat.of R R) j).hom
        ((cellularDifferentialRep (univ : Set X) hG₀ R j).hom.toLinearMap v)
    rw [cellularDifferentialRep_hom_toLinearMap, cellularDifferentialRep_hom_toLinearMap]
    exact hv
  let resF := Rep.resFunctor (k := R) φ.toMonoidHom
  change (eqToHom (universalCoverCellularChainComplexRep_X X x₀ R (j + 1)) ≫
      (toResRep (j + 1)).hom ≫
      resF.map (eqToHom (universalCoverCellularChainComplexRep_X X x₁ R (j + 1)).symm)) ≫
      resF.map ((universalCoverCellularChainComplexRep X x₁ R).d (j + 1) j) =
    (universalCoverCellularChainComplexRep X x₀ R).d (j + 1) j ≫
      (eqToHom (universalCoverCellularChainComplexRep_X X x₀ R j) ≫
      (toResRep j).hom ≫
      resF.map (eqToHom (universalCoverCellularChainComplexRep_X X x₁ R j).symm))
  rw [universalCoverCellularChainComplexRep_d X x₀ R j,
    universalCoverCellularChainComplexRep_d X x₁ R j,
    resF.map_comp, resF.map_comp]
  simp only [eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← reassoc_of% hcomm_rep]

end BasepointChange

section WallD2Main

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (@univ X)]
  [RelCWComplex.Finite (@univ X)] [PathConnectedSpace X]

/-- Basepoint independence of the D2 vanishing conditions on a CW complex of dimension at most $3$:
if $H_3(\widetilde X; \mathbb{Z}) = 0$ and $H^3(X; M) = 0$ hold at one basepoint $x_0 : X$, they
hold at every basepoint $x_1 : X$. -/
theorem d2_vanishing_of_basepoint (x₀ x₁ : X)
    (hdim : ∀ ⦃n : ℕ⦄, 4 ≤ n → IsEmpty (cell (univ : Set X) n))
    (hh3 : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (UniversalCover x₀))))
    (hcoh : ∀ M : Rep.{0} ℤ (FundamentalGroup X x₀),
      IsZero (equivariantCellularCohomology X ℤ M 3)) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (UniversalCover x₁))) ∧
    ∀ M : Rep.{0} ℤ (FundamentalGroup X x₁), IsZero (equivariantCellularCohomology X ℤ M 3) := by
  have hsplit₀ : IsSplitMono ((universalCoverCellularChainComplexRep X x₀ ℤ).d 3 2) :=
    (universalCover_d_three_two_isSplitMono_iff x₀ hdim).mp ⟨hh3, hcoh⟩
  rw [universalCover_d_three_two_isSplitMono_iff x₁ hdim]
  let γ : Path x₀ x₁ := PathConnectedSpace.somePath x₀ x₁
  let φ := FundamentalGroup.fundamentalGroupMulEquivOfPath γ
  let chainIso := universalCoverCellularChainComplexRepBasepointIso (X := X) γ ℤ
  let r₀ := retraction ((universalCoverCellularChainComplexRep X x₀ ℤ).d 3 2)
  let r_res : (Rep.resFunctor φ.toMonoidHom).obj
        ((universalCoverCellularChainComplexRep X x₁ ℤ).X 2) ⟶
      (Rep.resFunctor φ.toMonoidHom).obj
        ((universalCoverCellularChainComplexRep X x₁ ℤ).X 3) :=
    chainIso.inv.f 2 ≫ r₀ ≫ chainIso.hom.f 3
  let r₁ : (universalCoverCellularChainComplexRep X x₁ ℤ).X 2 ⟶
      (universalCoverCellularChainComplexRep X x₁ ℤ).X 3 :=
    Rep.ofHom
      { toLinearMap := r_res.hom.toLinearMap
        isIntertwining' h := by
          obtain ⟨g, rfl⟩ := φ.surjective h
          exact r_res.hom.isIntertwining' g }
  refine ⟨⟨⟨r₁, ?_⟩⟩⟩
  have hd : (Rep.resFunctor φ.toMonoidHom).map
        ((universalCoverCellularChainComplexRep X x₁ ℤ).d 3 2) ≫ chainIso.inv.f 2 =
      chainIso.inv.f 3 ≫ (universalCoverCellularChainComplexRep X x₀ ℤ).d 3 2 := by
    have h := chainIso.inv.comm 3 2
    rw [Functor.mapHomologicalComplex_obj_d] at h
    exact h.symm
  have hid₃ : chainIso.inv.f 3 ≫ chainIso.hom.f 3 = 𝟙 _ := by
    simpa using HomologicalComplex.congr_hom chainIso.inv_hom_id 3
  have hres_id : (Rep.resFunctor φ.toMonoidHom).map
      ((universalCoverCellularChainComplexRep X x₁ ℤ).d 3 2) ≫ r_res = 𝟙 _ := by
    dsimp only [r_res]
    rw [← Category.assoc, hd, Category.assoc, IsSplitMono.id_assoc, hid₃]
    rfl
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_))
  exact congrArg (fun m ↦ m.hom v) hres_id

/-- **Wall's split-injectivity characterization of D2 complexes**: for a finite path-connected
Hausdorff CW complex $X$ of dimension at most $3$ and any basepoint $x_0 : X$, $X$ is a D2 complex
if and only if the equivariant cellular boundary
$\partial_3 : C_3(\widetilde X; \mathbb{Z}) \to C_2(\widetilde X; \mathbb{Z})$ is split injective
in `Rep ℤ (FundamentalGroup X x₀)`. -/
theorem isD2Complex_iff_isSplitMono (x₀ : X)
    (hdim : ∀ ⦃n : ℕ⦄, 4 ≤ n → IsEmpty (cell (univ : Set X) n)) :
    IsD2Complex X ↔ IsSplitMono ((universalCoverCellularChainComplexRep X x₀ ℤ).d 3 2) := by
  rw [← universalCover_d_three_two_isSplitMono_iff x₀ hdim]
  refine ⟨fun h ↦ ⟨h.isZero_universalCover_homology_three x₀,
    h.isZero_equivariantCellularCohomology_three x₀⟩, fun ⟨hh3, hcoh⟩ ↦ ?_⟩
  refine ⟨inferInstance, inferInstance, hdim,
    fun x₁ ↦ (d2_vanishing_of_basepoint x₀ x₁ hdim hh3 hcoh).1,
    fun x₁ M ↦ (d2_vanishing_of_basepoint x₀ x₁ hdim hh3 hcoh).2 M⟩

/-- **Every finite path-connected $2$-dimensional CW complex is a D2 complex**, since
$C_3(\widetilde X; \mathbb{Z}) = 0$. -/
theorem isD2Complex_of_isEmpty_cell_three
    (hdim : ∀ ⦃n : ℕ⦄, 3 ≤ n → IsEmpty (cell (univ : Set X) n)) : IsD2Complex X := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  rw [isD2Complex_iff_isSplitMono x₀ (fun n hn ↦ hdim (by omega))]
  have _ : IsEmpty (cell (univ : Set X) 3) := hdim le_rfl
  have hK3 : IsZero ((universalCoverCellularChainComplexRep X x₀ ℤ).X 3) :=
    isZero_universalCoverCellularChainComplexRep_X_of_isEmpty X x₀ ℤ
  exact ⟨⟨⟨0, hK3.eq_of_src _ _⟩⟩⟩

end WallD2Main

end WallD2Complex

/-! ### Concrete `[Nontrivial]` $3$-Dimensional Separating Witnesses for `IsD2Complex` -/

section Witnesses

/-- Pullback of a classical CW complex structure on a set `C : Set E` to `Set.univ : Set C`. -/
@[instance_reducible]
private def cwComplexSubtype {E : Type u} [TopologicalSpace E] [T2Space E]
    (C : Set E) [CWComplex C] : CWComplex (univ : Set C) := by
  classical
  have hne (n : ℕ) (i : cell C n) : C.Nonempty :=
    ⟨map n i 0, closedCell_subset_complex n i ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩
  let toSub (n : ℕ) (i : cell C n) : PartialEquiv (Fin n → ℝ) C :=
    { toFun x :=
        if hx : map n i x ∈ C then ⟨map n i x, hx⟩ else ⟨(hne n i).some, (hne n i).some_mem⟩
      invFun y := (map n i).symm y.val
      source := ball 0 1
      target := Subtype.val ⁻¹' (openCell n i)
      map_source' x hx := by
        have hmem : map n i x ∈ openCell n i := ⟨x, hx, rfl⟩
        have hC : map n i x ∈ C := openCell_subset_complex n i hmem
        simpa [hC] using hmem
      map_target' y hy := by
        rw [← source_eq (C := C) n i]
        exact (map n i).map_target (by simpa [openCell, ← source_eq (C := C) n i] using hy)
      left_inv' x hx := by
        have hC : map n i x ∈ C := openCell_subset_complex n i ⟨x, hx, rfl⟩
        simp only [hC, ↓reduceDIte]
        exact (map n i).left_inv (by rwa [source_eq])
      right_inv' y hy := by
        have hmem : y.val ∈ (map n i).target := by
          simpa [openCell, ← source_eq (C := C) n i] using hy
        have hright : map n i ((map n i).symm y.val) = y.val := (map n i).right_inv hmem
        apply Subtype.ext
        simp [hright, y.property] }
  have hval (n : ℕ) (i : cell C n) (x : Fin n → ℝ) (hx : x ∈ closedBall 0 1) :
      (toSub n i x : E) = map n i x := by
    have hC : map n i x ∈ C := closedCell_subset_complex n i ⟨x, hx, rfl⟩
    simp [toSub, hC]
  have himg (n : ℕ) (i : cell C n) (s : Set (Fin n → ℝ)) (hs : s ⊆ closedBall 0 1) :
      Subtype.val '' (toSub n i '' s) = map n i '' s := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (hval n i x (hs hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨toSub n i x, ⟨x, hx, rfl⟩, hval n i x (hs hx)⟩
  refine
    { cell := cell C
      map := toSub
      source_eq := fun _ _ ↦ rfl
      continuousOn := fun n i ↦ by
        refine continuousOn_iff_continuous_domRestrict.2 ?_
        refine Continuous.subtype_mk ?_ _
        refine (continuousOn_iff_continuous_domRestrict.1
          (RelCWComplex.continuousOn (C := C) n i)).congr fun x ↦ (hval n i x.val x.property).symm
      continuousOn_symm := fun n i ↦ by
        refine (RelCWComplex.continuousOn_symm (C := C) n i).comp
          continuous_subtypeVal.continuousOn fun y hy ↦ ?_
        simpa [toSub, openCell, ← source_eq (C := C) n i] using hy
      pairwiseDisjoint' := by
        rintro ⟨n, i⟩ - ⟨m, j⟩ - hne'
        simp only [Function.onFun]
        refine (disjoint_image_iff Subtype.val_injective).1 ?_
        rw [himg n i (ball 0 1) ball_subset_closedBall,
          himg m j (ball 0 1) ball_subset_closedBall]
        exact pairwiseDisjoint (C := C) (mem_univ _) (mem_univ _) hne'
      mapsTo' := fun n i ↦ by
        obtain ⟨I, hI⟩ := RelCWComplex.mapsTo (C := C) n i
        refine ⟨I, fun x hx ↦ ?_⟩
        have hmem : map n i x ∈ ⋃ (m : ℕ) (_ : m < n) (j ∈ I m), map m j '' closedBall 0 1 := by
          simpa only [empty_union] using hI hx
        simp only [mem_iUnion, exists_prop] at hmem ⊢
        obtain ⟨m, hmn, j, hj, y, hy, hyx⟩ := hmem
        refine ⟨m, hmn, j, hj, y, hy, Subtype.ext ?_⟩
        rw [hval m j y hy, hval n i x (sphere_subset_closedBall hx), hyx]
      closed' := fun A _ hA ↦ by
        have hclosedE : IsClosed (Subtype.val '' A) := by
          refine (CWComplex.closed C (Subtype.val '' A)
            (by rintro _ ⟨y, -, rfl⟩; exact y.property)).2 fun n j ↦ ?_
          have heq : Subtype.val '' A ∩ closedCell n j =
              Subtype.val '' (A ∩ toSub n j '' closedBall 0 1) := by
            rw [image_inter Subtype.val_injective, himg n j (closedBall 0 1) Subset.rfl, closedCell]
          rw [heq]
          exact (RelCWComplex.isClosed (C := C)).isClosedEmbedding_subtypeVal.isClosedMap _ (hA n j)
        rw [← preimage_image_eq A Subtype.val_injective]
        exact hclosedE.preimage continuous_subtypeVal
      union' := by
        refine subset_antisymm (subset_univ _) fun y _ ↦ ?_
        have hy : y.val ∈ ⋃ n, ⋃ j : cell C n, closedCell n j := by
          rw [CWComplex.union (C := C)]
          exact y.property
        simp only [mem_iUnion] at hy ⊢
        obtain ⟨n, j, x, hx, hxy⟩ := hy
        exact ⟨n, j, x, hx, Subtype.ext ((hval n j x hx).trans hxy)⟩ }

private def cwComplexSubtypeCellEquiv {E : Type u} [TopologicalSpace E] [T2Space E]
    (C : Set E) [CWComplex C] (n : ℕ) :
    @cell C _ (univ : Set C) ∅ (cwComplexSubtype C).instRelCWComplex n ≃ cell C n :=
  Equiv.refl _

private abbrev SphereTwo : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private instance instCWComplexSphereTwo : CWComplex (univ : Set SphereTwo) :=
  let _ := sphereCWComplex (Fintype.card_fin 3)
  cwComplexSubtype (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

private instance instFiniteSphereTwo : RelCWComplex.Finite (univ : Set SphereTwo) := by
  let _ := sphereCWComplex (Fintype.card_fin 3)
  have _ := finite_sphereCWComplex (Fintype.card_fin 3)
  have hfin : _root_.Finite (Σ n, cell (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) n) :=
    RelCWComplex.finite_cells_of_finite (C := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  exact RelCWComplex.finite_of_finite_cells hfin

private lemma isEmpty_cell_sphereTwo {m : ℕ} (hm : 3 ≤ m) :
    IsEmpty (cell (univ : Set SphereTwo) m) :=
  let _ := sphereCWComplex (Fintype.card_fin 3)
  (cwComplexSubtypeCellEquiv (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) m).isEmpty_congr.mpr
    (isEmpty_cell_sphereCWComplex (Fintype.card_fin 3) hm)

private lemma isEmpty_cell_sphereTwo_one : IsEmpty (cell (univ : Set SphereTwo) 1) := by
  let _ := sphereCWComplex (Fintype.card_fin 3)
  have _ := finite_sphereCWComplex (Fintype.card_fin 3)
  have _ := RelCWComplex.FiniteType.finite_cell
    (C := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (D := ∅) 1
  have hcard : Nat.card (cell (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 1) = 0 := by
    simpa using nat_card_cell_sphereCWComplex (Fintype.card_fin 3) 1
  have hempty : IsEmpty (cell (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 1) :=
    Nat.card_eq_zero.mp hcard |>.resolve_right (not_infinite_iff_finite.mpr inferInstance)
  exact (cwComplexSubtypeCellEquiv (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 1).isEmpty_congr.mpr
    hempty

private lemma nat_card_cell_sphereTwo_zero : Nat.card (cell (univ : Set SphereTwo) 0) = 1 := by
  let _ := sphereCWComplex (Fintype.card_fin 3)
  rw [Nat.card_congr (cwComplexSubtypeCellEquiv (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 0)]
  simpa using nat_card_cell_sphereCWComplex (Fintype.card_fin 3) 0

private lemma nontrivial_sphereTwo : Nontrivial SphereTwo := by
  let p : SphereTwo := ⟨EuclideanSpace.single 0 1, by simp⟩
  let q : SphereTwo := ⟨-EuclideanSpace.single 0 1, by simp⟩
  refine ⟨p, q, fun h ↦ ?_⟩
  have h0 := congrArg (fun z : SphereTwo ↦ (z.val : EuclideanSpace ℝ (Fin 3)) 0) h
  simp [p, q] at h0
  linarith

private abbrev SphereTwoAttach (φ : TopCat.diskBoundary.{0} 3 ⟶ TopCat.of SphereTwo) : Type :=
  cellAttachment (fun _ : PUnit.{1} ↦ φ)

@[instance_reducible]
private def cwComplexSphereTwoAttach (φ : TopCat.diskBoundary.{0} 3 ⟶ TopCat.of SphereTwo) :
    CWComplex (univ : Set (SphereTwoAttach φ)) :=
  (cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)).toRelativeCWComplex.cwComplexTrans (N := 3)
    (fun _ hm ↦ isEmpty_cell_sphereTwo hm)
    (fun _ hm ↦ (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι
      (by omega) _)

private def sphereTwoAttachCellEquiv (φ : TopCat.diskBoundary.{0} 3 ⟶ TopCat.of SphereTwo)
    (m : ℕ) :
    @cell _ _ (univ : Set (SphereTwoAttach φ)) ∅ (cwComplexSphereTwoAttach φ).instRelCWComplex m ≃
      cell (univ : Set SphereTwo) m ⊕
        ((cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)).toRelativeCWComplex.attachCells m
          (not_isMax m)).ι :=
  (cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)).toRelativeCWComplex.cwComplexTransCellEquiv
    (N := 3) (fun _ hm ↦ isEmpty_cell_sphereTwo hm)
    (fun _ hm ↦ (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι
      (by omega) _) m

private lemma finite_sphereTwoAttach (φ : TopCat.diskBoundary.{0} 3 ⟶ TopCat.of SphereTwo) :
    let _ := cwComplexSphereTwoAttach φ
    RelCWComplex.Finite (univ : Set (SphereTwoAttach φ)) := by
  let _ := cwComplexSphereTwoAttach φ
  have hcell (m : ℕ) : _root_.Finite (cell (univ : Set (SphereTwoAttach φ)) m) := by
    have _ : _root_.Finite (cell (univ : Set SphereTwo) m) := RelCWComplex.FiniteType.finite_cell m
    by_cases hm : m = 3
    · subst hm
      have _ : _root_.Finite (((cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)
          ).toRelativeCWComplex.attachCells 3 (not_isMax 3)).ι) :=
        Finite.of_equiv PUnit
          ((cellAttachmentAttachCells
            (fun _ : PUnit.{1} ↦ φ)).toRelativeCWComplexAttachCellsEquiv).symm
      exact Finite.of_equiv _ (sphereTwoAttachCellEquiv φ 3).symm
    · have _ : IsEmpty (((cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)
          ).toRelativeCWComplex.attachCells m (not_isMax m)).ι) :=
        (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι hm _
      exact Finite.of_equiv _ (sphereTwoAttachCellEquiv φ m).symm
  have hdim (m : ℕ) (hm : 4 ≤ m) : IsEmpty (cell (univ : Set (SphereTwoAttach φ)) m) := by
    have _ : IsEmpty (cell (univ : Set SphereTwo) m) := isEmpty_cell_sphereTwo (by omega)
    have _ : IsEmpty (((cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)
        ).toRelativeCWComplex.attachCells m (not_isMax m)).ι) :=
      (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι (by omega) _
    exact (sphereTwoAttachCellEquiv φ m).isEmpty_congr.mpr inferInstance
  have _ : RelCWComplex.FiniteDimensional (univ : Set (SphereTwoAttach φ)) :=
    ⟨Filter.eventually_atTop.2 ⟨4, hdim⟩⟩
  have _ : RelCWComplex.FiniteType (univ : Set (SphereTwoAttach φ)) := ⟨hcell⟩
  exact RelCWComplex.finite_of_finiteDimensional_finiteType (univ : Set (SphereTwoAttach φ))

private lemma isEmpty_cell_sphereTwoAttach_of_four_le
    (φ : TopCat.diskBoundary.{0} 3 ⟶ TopCat.of SphereTwo) :
    let _ := cwComplexSphereTwoAttach φ
    ∀ ⦃n : ℕ⦄, 4 ≤ n → IsEmpty (cell (univ : Set (SphereTwoAttach φ)) n) := by
  intro _ m hm
  have _ : IsEmpty (cell (univ : Set SphereTwo) m) := isEmpty_cell_sphereTwo (by omega)
  have _ : IsEmpty (((cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)
      ).toRelativeCWComplex.attachCells m (not_isMax m)).ι) :=
    (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι (by omega) _
  exact (sphereTwoAttachCellEquiv φ m).isEmpty_congr.mpr inferInstance

private def sphereTwoAttachTopCell (φ : TopCat.diskBoundary.{0} 3 ⟶ TopCat.of SphereTwo) :
    let _ := cwComplexSphereTwoAttach φ
    cell (univ : Set (SphereTwoAttach φ)) 3 :=
  let _ := cwComplexSphereTwoAttach φ
  (sphereTwoAttachCellEquiv φ 3).symm (.inr
    ((cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)).toRelativeCWComplexAttachCellsEquiv.symm
      PUnit.unit))

private lemma unique_cell_sphereTwoAttach_three
    (φ : TopCat.diskBoundary.{0} 3 ⟶ TopCat.of SphereTwo) :
    let _ := cwComplexSphereTwoAttach φ
    ∀ j : cell (univ : Set (SphereTwoAttach φ)) 3, j = sphereTwoAttachTopCell φ := by
  intro _ j
  have hsub : Subsingleton (cell (univ : Set (SphereTwoAttach φ)) 3) := by
    have _ : IsEmpty (cell (univ : Set SphereTwo) 3) := isEmpty_cell_sphereTwo le_rfl
    have _ : _root_.Finite (((cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)
        ).toRelativeCWComplex.attachCells 3 (not_isMax 3)).ι) :=
      Finite.of_equiv PUnit
        ((cellAttachmentAttachCells
          (fun _ : PUnit.{1} ↦ φ)).toRelativeCWComplexAttachCellsEquiv).symm
    have hcard : Nat.card (cell (univ : Set (SphereTwoAttach φ)) 3) = 1 := by
      rw [Nat.card_congr (sphereTwoAttachCellEquiv φ 3), Nat.card_sum,
        Nat.card_of_isEmpty (α := cell (univ : Set SphereTwo) 3), zero_add,
        Nat.card_congr
          ((cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)).toRelativeCWComplexAttachCellsEquiv)]
      exact Nat.card_unique (α := PUnit.{1})
    exact (Nat.card_eq_one_iff_unique.mp hcard).1
  exact hsub.elim j _

private lemma simplyConnectedSpace_sphereTwoAttach
    (φ : TopCat.diskBoundary.{0} 3 ⟶ TopCat.of SphereTwo) :
    SimplyConnectedSpace (SphereTwoAttach φ) := by
  have _ : SimplyConnectedSpace SphereTwo := simplyConnectedSpace_sphere_euclideanSpace le_rfl
  let p₀ : SphereTwo := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hpi0 := (bijective_homotopyGroupMap_cellAttachmentIncl (fun _ : PUnit.{1} ↦ φ)
    (N := Fin 0) (by simp) p₀).2
  have _ : Subsingleton (π_ 0 SphereTwo p₀) := HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
  have _ : Subsingleton (π_ 0 (SphereTwoAttach φ) (cellAttachmentIncl _ p₀)) := hpi0.subsingleton
  have _ : PathConnectedSpace (SphereTwoAttach φ) :=
    pathConnectedSpace_iff_zerothHomotopy.2
      ⟨⟨⟦cellAttachmentIncl _ p₀⟧⟩,
        (HomotopyGroup.pi0EquivZerothHomotopy (x := cellAttachmentIncl _ p₀)).symm.subsingleton⟩
  have hbij := (HomotopyGroup.bijective_map_iff_bijective_mapOfEq
    (cellAttachmentIncl (fun _ : PUnit.{1} ↦ φ)).hom rfl).1
    (bijective_homotopyGroupMap_cellAttachmentIncl (fun _ : PUnit.{1} ↦ φ)
      (N := Fin 1) (by simp) p₀)
  have _ : Subsingleton (FundamentalGroup SphereTwo p₀) := inferInstance
  have hsub : Subsingleton (FundamentalGroup (SphereTwoAttach φ) (cellAttachmentIncl _ p₀)) :=
    hbij.2.subsingleton
  refine simplyConnectedSpace_iff_forall_subsingleton_fundamentalGroup.2 ⟨inferInstance, fun y ↦ ?_⟩
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
    (cellAttachmentIncl (fun _ : PUnit.{1} ↦ φ) p₀) y).symm.injective.subsingleton

private lemma isSplitMono_universalCover_d_three_two_of_simplyConnected
    {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (@univ X)]
    [RelCWComplex.Finite (@univ X)] [SimplyConnectedSpace X] (x₀ : X)
    (hiso : IsIso (cellularDifferential (univ : Set X) (ModuleCat.of ℤ ℤ) 2)) :
    IsSplitMono ((universalCoverCellularChainComplexRep X x₀ ℤ).d 3 2) := by
  let hG := isQuotientCoveringMap_universalCover_of_cwComplex_finiteDimensional x₀
  let C' : Set (UniversalCover x₀) := (UniversalCover.proj : UniversalCover x₀ → X) ⁻¹' univ
  let _ : CWComplex C' := cwComplexPreimage (univ : Set X) hG.isCoveringMap
  have _ : T2Space (UniversalCover x₀) := hG.isCoveringMap.t2Space
  let eProj : UniversalCover x₀ ≃ₜ X := UniversalCover.projHomeomorph x₀
  let fTop : TopCat.of C' ⟶ TopCat.of (univ : Set X) :=
    TopCat.ofHom ⟨fun e ↦ ⟨eProj e.val, mem_univ _⟩,
      (eProj.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  let gTop : TopCat.of (univ : Set X) ⟶ TopCat.of C' :=
    TopCat.ofHom ⟨fun x ↦ ⟨eProj.symm x.val, mem_univ _⟩,
      (eProj.symm.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have hf_cell : IsCellular C' (univ : Set X) fTop := by
    refine isCellular_of_map_eq C' (univ : Set X) (fun _ h ↦ h.elim) fun n c ↦ ?_
    let p := cellPreimageEquiv (univ : Set X) hG.isCoveringMap n c
    refine ⟨p.1, fun x hx _ ↦ ?_⟩
    have hc : (cellPreimageEquiv (univ : Set X) hG.isCoveringMap n).symm p = c :=
      Equiv.symm_apply_apply _ c
    change eProj (map n c x) = map n p.1 x
    rw [UniversalCover.projHomeomorph_apply, ← hc,
      apply_map_cellPreimageEquiv_symm (univ : Set X) hG.isCoveringMap p hx]
  have hg_cell : IsCellular (univ : Set X) C' gTop := by
    refine isCellular_of_map_eq (univ : Set X) C' (fun _ h ↦ h.elim) fun n i ↦ ?_
    let p : Σ j : cell (univ : Set X) n, UniversalCover.proj ⁻¹' {map n j 0} :=
      ⟨i, ⟨eProj.symm (map n i 0), by
        change (eProj.symm (map n i 0)).proj = map n i 0
        rw [← UniversalCover.projHomeomorph_apply, eProj.apply_symm_apply]⟩⟩
    let c : cell C' n := (cellPreimageEquiv (univ : Set X) hG.isCoveringMap n).symm p
    refine ⟨c, fun x hx _ ↦ ?_⟩
    change eProj.symm (map n i x) = map n c x
    apply eProj.injective
    rw [eProj.apply_symm_apply, UniversalCover.projHomeomorph_apply]
    exact (apply_map_cellPreimageEquiv_symm (univ : Set X) hG.isCoveringMap p hx).symm
  have hfg : fTop ≫ gTop = 𝟙 _ := TopCat.ext fun e ↦ Subtype.ext (eProj.symm_apply_apply e.val)
  have hgf : gTop ≫ fTop = 𝟙 _ := TopCat.ext fun x ↦ Subtype.ext (eProj.apply_symm_apply x.val)
  have hfg_grp (n : ℕ) :
      cellularChainGroupMap C' (univ : Set X) hf_cell (ModuleCat.of ℤ ℤ) n ≫
        cellularChainGroupMap (univ : Set X) C' hg_cell (ModuleCat.of ℤ ℤ) n = 𝟙 _ := by
    rw [← cellularChainGroupMap_comp]
    exact (cellularChainGroupMap_eq_of_eq C' C' _ (isCellular_id C') hfg ℤ n).trans
      (cellularChainGroupMap_id C' (ModuleCat.of ℤ ℤ) n)
  have hgf_grp (n : ℕ) :
      cellularChainGroupMap (univ : Set X) C' hg_cell (ModuleCat.of ℤ ℤ) n ≫
        cellularChainGroupMap C' (univ : Set X) hf_cell (ModuleCat.of ℤ ℤ) n = 𝟙 _ := by
    rw [← cellularChainGroupMap_comp]
    exact (cellularChainGroupMap_eq_of_eq (univ : Set X) (univ : Set X) _
      (isCellular_id (univ : Set X)) hgf ℤ n).trans
      (cellularChainGroupMap_id (univ : Set X) (ModuleCat.of ℤ ℤ) n)
  have hcomm := cellularChainGroupMap_comp_cellularDifferential C' (univ : Set X) hf_cell
    (ModuleCat.of ℤ ℤ) 2
  have _ : IsIso (cellularChainGroupMap C' (univ : Set X) hf_cell (ModuleCat.of ℤ ℤ) 3) :=
    ⟨⟨cellularChainGroupMap (univ : Set X) C' hg_cell (ModuleCat.of ℤ ℤ) 3, hfg_grp 3, hgf_grp 3⟩⟩
  have _ : IsIso (cellularChainGroupMap (univ : Set X) C' hg_cell (ModuleCat.of ℤ ℤ) 2) :=
    ⟨⟨cellularChainGroupMap C' (univ : Set X) hf_cell (ModuleCat.of ℤ ℤ) 2, hgf_grp 2, hfg_grp 2⟩⟩
  have hd_eq : cellularDifferential C' (ModuleCat.of ℤ ℤ) 2 =
      cellularChainGroupMap C' (univ : Set X) hf_cell (ModuleCat.of ℤ ℤ) 3 ≫
        cellularDifferential (univ : Set X) (ModuleCat.of ℤ ℤ) 2 ≫
        cellularChainGroupMap (univ : Set X) C' hg_cell (ModuleCat.of ℤ ℤ) 2 := by
    rw [← Category.assoc, hcomm, Category.assoc, hfg_grp 2, Category.comp_id]
  have hd_iso : IsIso (cellularDifferential C' (ModuleCat.of ℤ ℤ) 2) := by
    rw [hd_eq]; infer_instance
  let invLin : (cellularChainGroup C' (ModuleCat.of ℤ ℤ) 2 : ModuleCat ℤ) →ₗ[ℤ]
      (cellularChainGroup C' (ModuleCat.of ℤ ℤ) 3 : ModuleCat ℤ) :=
    (inv (cellularDifferential C' (ModuleCat.of ℤ ℤ) 2)).hom
  let rRep : Rep.of (cellularChainRepresentation (univ : Set X) hG ℤ 2) ⟶
      Rep.of (cellularChainRepresentation (univ : Set X) hG ℤ 3) :=
    Rep.ofHom
      { toLinearMap := invLin
        isIntertwining' g := by
          have hg1 : g = 1 := Subsingleton.elim g 1
          subst hg1
          ext v
          change invLin (cellularChainRepresentation (univ : Set X) hG ℤ 2 1 v) =
            cellularChainRepresentation (univ : Set X) hG ℤ 3 1 (invLin v)
          rw [map_one, map_one]
          rfl }
  let r : (universalCoverCellularChainComplexRep X x₀ ℤ).X 2 ⟶
      (universalCoverCellularChainComplexRep X x₀ ℤ).X 3 :=
    eqToHom (universalCoverCellularChainComplexRep_X X x₀ ℤ 2) ≫ rRep ≫
      eqToHom (universalCoverCellularChainComplexRep_X X x₀ ℤ 3).symm
  refine ⟨⟨⟨r, ?_⟩⟩⟩
  rw [universalCoverCellularChainComplexRep_d]
  simp only [r, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hcomp : cellularDifferentialRep (univ : Set X) hG ℤ 2 ≫ rRep = 𝟙 _ := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_))
    change invLin ((cellularDifferentialRep (univ : Set X) hG ℤ 2).hom.toLinearMap v) = v
    rw [cellularDifferentialRep_hom_toLinearMap]
    exact congrArg (fun m ↦ m.hom v)
      (IsIso.hom_inv_id (cellularDifferential C' (ModuleCat.of ℤ ℤ) 2))
  rw [reassoc_of% hcomp, eqToHom_trans, eqToHom_refl]

private lemma sphereTwoAttach_skeletonLT_two_contractible
    (φ : TopCat.diskBoundary.{0} 3 ⟶ TopCat.of SphereTwo) :
    let _ := cwComplexSphereTwoAttach φ
    ContractibleSpace (skeletonPair (univ : Set (SphereTwoAttach φ)) 2).snd := by
  let _ := cwComplexSphereTwoAttach φ
  have h1 : IsEmpty (cell (univ : Set (SphereTwoAttach φ)) 1) := by
    have _ : IsEmpty (cell (univ : Set SphereTwo) 1) := isEmpty_cell_sphereTwo_one
    have _ : IsEmpty (((cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)
        ).toRelativeCWComplex.attachCells 1 (not_isMax 1)).ι) :=
      (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι (by omega) _
    exact (sphereTwoAttachCellEquiv φ 1).isEmpty_congr.mpr inferInstance
  have h0card : Nat.card (cell (univ : Set (SphereTwoAttach φ)) 0) = 1 := by
    have _ : _root_.Finite (cell (univ : Set SphereTwo) 0) := RelCWComplex.FiniteType.finite_cell 0
    have _ : IsEmpty (((cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)
        ).toRelativeCWComplex.attachCells 0 (not_isMax 0)).ι) :=
      (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι (by omega) _
    rw [Nat.card_congr (sphereTwoAttachCellEquiv φ 0), Nat.card_sum,
      Nat.card_of_isEmpty (α := ((cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)
        ).toRelativeCWComplex.attachCells 0 (not_isMax 0)).ι),
      add_zero, nat_card_cell_sphereTwo_zero]
  obtain ⟨hsub0, ⟨c0⟩⟩ := Nat.card_eq_one_iff_unique.mp h0card
  have hsk : (skeletonLT (univ : Set (SphereTwoAttach φ)) ((2 : ℕ) : ℕ∞) :
      Set (SphereTwoAttach φ)) = {map 0 c0 0} := by
    rw [coe_skeletonLT, empty_union]
    ext x
    simp only [mem_iUnion, mem_singleton_iff]
    constructor
    · rintro ⟨m, hm, j, y, hy, rfl⟩
      have hm2 : m < 2 := by exact_mod_cast hm
      interval_cases m
      · rw [hsub0.elim j c0, Subsingleton.elim y 0]
      · exact h1.elim j
    · rintro rfl
      exact ⟨0, by norm_num, c0, 0, mem_closedBall_self zero_le_one, rfl⟩
  exact (Homeomorph.setCongr hsk).contractibleSpace

private lemma sphereTwoAttach_skeletonLT_three_eq_range
    (φ : TopCat.diskBoundary.{0} 3 ⟶ TopCat.of SphereTwo) :
    let _ := cwComplexSphereTwoAttach φ
    (skeletonLT (univ : Set (SphereTwoAttach φ)) ((3 : ℕ) : ℕ∞) : Set (SphereTwoAttach φ)) =
      range (cellAttachmentIncl (fun _ : PUnit.{1} ↦ φ)) := by
  let _ := cwComplexSphereTwoAttach φ
  ext x
  rw [coe_skeletonLT, empty_union]
  constructor
  · intro hx
    simp only [mem_iUnion] at hx
    obtain ⟨m, hm, j, y, hy, rfl⟩ := hx
    have hm3 : m < 3 := by exact_mod_cast hm
    rcases hj : sphereTwoAttachCellEquiv φ m j with i | k
    · have hj' : j = (sphereTwoAttachCellEquiv φ m).symm (.inl i) :=
        (Equiv.eq_symm_apply _).mpr hj
      rw [hj']
      have hmap : ⇑(map m ((sphereTwoAttachCellEquiv φ m).symm (.inl i))) =
          cellAttachmentIncl (fun _ : PUnit.{1} ↦ φ) ∘ map m i :=
        TopCat.RelativeCWComplex.coe_map_cwComplexTransCellEquiv_symm_inl
          (X := TopCat.of SphereTwo) _ _ _ m i
      rw [congr_fun hmap y]
      exact mem_range_self _
    · exact ((cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)
        ).isEmpty_toRelativeCWComplex_attachCells_ι (by omega) _).elim k
  · rintro ⟨s, rfl⟩
    have hs : s ∈ (univ : Set SphereTwo) := mem_univ s
    rw [← CWComplex.union (C := (univ : Set SphereTwo))] at hs
    simp only [mem_iUnion] at hs ⊢
    obtain ⟨m, i, y, hy, hys⟩ := hs
    have hm3 : m < 3 := by
      by_contra h
      exact (isEmpty_cell_sphereTwo (not_lt.mp h)).elim i
    refine ⟨m, by exact_mod_cast hm3, (sphereTwoAttachCellEquiv φ m).symm (.inl i), y, hy, ?_⟩
    have hmap : ⇑(map m ((sphereTwoAttachCellEquiv φ m).symm (.inl i))) =
        cellAttachmentIncl (fun _ : PUnit.{1} ↦ φ) ∘ map m i :=
      TopCat.RelativeCWComplex.coe_map_cwComplexTransCellEquiv_symm_inl
        (X := TopCat.of SphereTwo) _ _ _ m i
    exact (congr_fun hmap y).trans (congrArg (cellAttachmentIncl (fun _ : PUnit.{1} ↦ φ)) hys)

private lemma coe_cellAttachingMap_sphereTwoAttachTopCell
    (φ : TopCat.diskBoundary.{0} 3 ⟶ TopCat.of SphereTwo) (z : TopCat.diskBoundary.{0} 3) :
    let _ := cwComplexSphereTwoAttach φ
    ((cellAttachingMap (sphereTwoAttachTopCell φ) z :
      skeletonLT (univ : Set (SphereTwoAttach φ)) ((3 : ℕ) : ℕ∞)) : SphereTwoAttach φ) =
      cellAttachmentIncl (fun _ : PUnit.{1} ↦ φ) (φ z) := by
  let _ := cwComplexSphereTwoAttach φ
  rw [coe_cellAttachingMap_apply]
  let c := (cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)).toRelativeCWComplex
  let k := (cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)
    ).toRelativeCWComplexAttachCellsEquiv.symm PUnit.unit
  have hmap := TopCat.RelativeCWComplex.map_cwComplexTransCellEquiv_symm_inr
    (X := TopCat.of SphereTwo) c
    (N := 3) (fun _ hm' ↦ isEmpty_cell_sphereTwo hm')
    (fun _ hm' ↦ (cellAttachmentAttachCells _).isEmpty_toRelativeCWComplex_attachCells_ι
      (by omega) _) 3 k (diskHomeomorphClosedBall 3 (TopCat.diskBoundaryInclusion 3 z))
  refine hmap.trans ?_
  rw [Homeomorph.symm_apply_apply]
  have hι : (⟨3, not_isMax 3, k⟩ : c.Cells).ι =
      cellAttachmentCell (fun _ : PUnit.{1} ↦ φ) PUnit.unit := by
    have h := (cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)).toRelativeCWComplex_cells_ι k
    have hk : (cellAttachmentAttachCells (fun _ : PUnit.{1} ↦ φ)
        ).toRelativeCWComplexAttachCellsEquiv k = PUnit.unit :=
      Equiv.apply_symm_apply _ PUnit.unit
    rw [hk, cellAttachmentAttachCells_cell] at h
    exact h
  rw [hι]
  exact (ConcreteCategory.congr_hom
    (cellAttachment_boundary (fun _ : PUnit.{1} ↦ φ) PUnit.unit) z).symm

/-- Concrete `[Nontrivial]` $3$-dimensional positive witness for `TauCeti.IsD2Complex`, constructed
as $S^2 \cup_{\mathrm{id}} D^3$. -/
theorem exists_nontrivial_threeDimensional_d2Complex :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      Nontrivial X ∧ Nonempty (cell (univ : Set X) 3) ∧ IsD2Complex X := by
  let φ : TopCat.diskBoundary.{0} 3 ⟶ TopCat.of SphereTwo :=
    (TopCat.isoOfHomeo Homeomorph.ulift).hom
  let X := SphereTwoAttach φ
  let _ : CWComplex (univ : Set X) := cwComplexSphereTwoAttach φ
  have _ : RelCWComplex.Finite (univ : Set X) := finite_sphereTwoAttach φ
  have _ : SimplyConnectedSpace X := simplyConnectedSpace_sphereTwoAttach φ
  have hnt : Nontrivial X := by
    have _ : Nontrivial SphereTwo := nontrivial_sphereTwo
    exact Function.Injective.nontrivial
      (isClosedEmbedding_cellAttachmentIncl (fun _ : PUnit.{1} ↦ φ)).injective
  have hdim4 : ∀ ⦃n : ℕ⦄, 4 ≤ n → IsEmpty (cell (univ : Set X) n) :=
    isEmpty_cell_sphereTwoAttach_of_four_le φ
  let c₃ : cell (univ : Set X) 3 := sphereTwoAttachTopCell φ
  let x₀ : X := cellAttachmentIncl (fun _ : PUnit.{1} ↦ φ) ⟨EuclideanSpace.single 0 1, by simp⟩
  let eSk : SphereTwo ≃ₜ skeletonLT (univ : Set X) ((3 : ℕ) : ℕ∞) :=
    (isClosedEmbedding_cellAttachmentIncl (fun _ : PUnit.{1} ↦ φ)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (sphereTwoAttach_skeletonLT_three_eq_range φ).symm)
  let isoSk : TopCat.of SphereTwo ≅ skeletonObj (univ : Set X) 3 := TopCat.isoOfHomeo eSk
  have hatt : cellAttachingMap c₃ = φ ≫ isoSk.hom := by
    ext z
    exact coe_cellAttachingMap_sphereTwoAttachTopCell φ z
  have hpi_iso : IsIso (skeletonPairπ (univ : Set X) (ModuleCat.of ℤ ℤ) 2) := by
    have _ : ContractibleSpace (skeletonPair (univ : Set X) 2).snd :=
      sphereTwoAttach_skeletonLT_two_contractible φ
    exact TopPair.isIso_singularHomologyπ_of_contractibleSpace (skeletonPair (univ : Set X) 2)
      (ModuleCat.of ℤ ℤ) 1
  have hiso_d : IsIso (cellularDifferential (univ : Set X) (ModuleCat.of ℤ ℤ) 2) := by
    let R := ModuleCat.of ℤ ℤ
    have hι_iso : IsIso (Sigma.ι (fun _ : cell (univ : Set X) 3 ↦ R) c₃) := by
      refine ⟨⟨Sigma.desc (fun _ ↦ 𝟙 R), by simp, ?_⟩⟩
      refine Sigma.hom_ext _ _ fun j ↦ ?_
      rw [unique_cell_sphereTwoAttach_three φ j]
      simp [c₃]
    have hred_iso : IsIso ((reducedSingularHomologyι R 2).app (TopCat.diskBoundary.{0} 3)) := by
      rw [reducedSingularHomologyι_succ_app]
      infer_instance
    have hmap_iso : IsIso (SSet.homologyMap (TopCat.toSSet.map (cellAttachingMap c₃)) R 2) := by
      rw [hatt, ← singularHomologyFunctor_obj_map]
      have _ : IsIso (φ ≫ isoSk.hom) := by
        dsimp only [φ, isoSk]
        infer_instance
      exact Functor.map_isIso _ _
    have _ : IsIso (Sigma.ι (fun _ : cell (univ : Set X) 3 ↦ R) c₃ ≫
        (cellularChainGroupIso (univ : Set X) R 3).inv ≫
        cellularDifferential (univ : Set X) R 2) := by
      rw [ι_cellularChainGroupIso_inv_comp_cellularDifferential (univ : Set X) R 2 c₃]
      exact IsIso.comp_isIso' inferInstance
        (IsIso.comp_isIso' hred_iso (IsIso.comp_isIso' hmap_iso hpi_iso))
    have _ : IsIso ((cellularChainGroupIso (univ : Set X) R 3).inv ≫
        cellularDifferential (univ : Set X) R 2) :=
      IsIso.of_isIso_comp_left (Sigma.ι (fun _ : cell (univ : Set X) 3 ↦ R) c₃) _
    exact IsIso.of_isIso_comp_left (cellularChainGroupIso (univ : Set X) R 3).inv _
  have hd2 : IsD2Complex X :=
    (isD2Complex_iff_isSplitMono x₀ hdim4).mpr
      (isSplitMono_universalCover_d_three_two_of_simplyConnected x₀ hiso_d)
  exact ⟨X, inferInstance, inferInstance, inferInstance, hnt, ⟨c₃⟩, hd2⟩

/-- Concrete `[Nontrivial]` $3$-dimensional negative witness for `TauCeti.IsD2Complex`, constructed
as $S^2 \cup_{\mathrm{const}} D^3 \simeq S^2 \vee S^3$ (which is finite, path-connected,
$3$-dimensional, and has $H_3(\widetilde X; \mathbb{Z}) \cong \mathbb{Z} \ne 0$). -/
theorem exists_nontrivial_threeComplex_not_isD2Complex :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      Nontrivial X ∧ RelCWComplex.Finite (univ : Set X) ∧ PathConnectedSpace X ∧
      (∀ ⦃n : ℕ⦄, 4 ≤ n → IsEmpty (cell (univ : Set X) n)) ∧
      Nonempty (cell (univ : Set X) 3) ∧ ¬ IsD2Complex X := by
  let p₀ : SphereTwo := ⟨EuclideanSpace.single 0 1, by simp⟩
  let φ : TopCat.diskBoundary.{0} 3 ⟶ TopCat.of SphereTwo :=
    TopCat.ofHom (ContinuousMap.const _ p₀)
  let X := SphereTwoAttach φ
  let _ : CWComplex (univ : Set X) := cwComplexSphereTwoAttach φ
  have _ : RelCWComplex.Finite (univ : Set X) := finite_sphereTwoAttach φ
  have _ : SimplyConnectedSpace X := simplyConnectedSpace_sphereTwoAttach φ
  have hnt : Nontrivial X := by
    have _ : Nontrivial SphereTwo := nontrivial_sphereTwo
    exact Function.Injective.nontrivial
      (isClosedEmbedding_cellAttachmentIncl (fun _ : PUnit.{1} ↦ φ)).injective
  have hdim4 : ∀ ⦃n : ℕ⦄, 4 ≤ n → IsEmpty (cell (univ : Set X) n) :=
    isEmpty_cell_sphereTwoAttach_of_four_le φ
  let c₃ : cell (univ : Set X) 3 := sphereTwoAttachTopCell φ
  let x₀ : X := cellAttachmentIncl (fun _ : PUnit.{1} ↦ φ) p₀
  have hzero_d : cellularDifferential (univ : Set X) (ModuleCat.of ℤ ℤ) 2 = 0 := by
    let R := ModuleCat.of ℤ ℤ
    rw [← cancel_epi (cellularChainGroupIso (univ : Set X) R 3).inv, comp_zero]
    refine Sigma.hom_ext _ _ fun j ↦ ?_
    rw [ι_cellularChainGroupIso_inv_comp_cellularDifferential (univ : Set X) R 2 j, comp_zero]
    let q : TopCat.diskBoundary.{0} 3 ⟶ TopCat.of PUnit.{1} :=
      TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
    let pt : TopCat.of PUnit.{1} ⟶ skeletonObj (univ : Set X) 3 :=
      TopCat.ofHom (ContinuousMap.const _ ⟨x₀, by
        rw [sphereTwoAttach_skeletonLT_three_eq_range φ]
        exact mem_range_self p₀⟩)
    have hatt_const : cellAttachingMap j = q ≫ pt := by
      ext z
      rw [unique_cell_sphereTwoAttach_three φ j]
      exact coe_cellAttachingMap_sphereTwoAttachTopCell φ z
    have hpt_zero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).obj
        (TopCat.of PUnit.{1})) :=
      isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.of PUnit.{1}) (by decide)
    have hmap_zero : SSet.homologyMap (TopCat.toSSet.map (cellAttachingMap j)) R 2 = 0 := by
      rw [hatt_const, ← singularHomologyFunctor_obj_map, Functor.map_comp,
        hpt_zero.eq_of_src (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map pt) 0,
        comp_zero]
      rfl
    rw [hmap_zero]
    exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (zero_comp))).trans
      ((congrArg (_ ≫ ·) comp_zero).trans comp_zero)
  have hnot_d2 : ¬ IsD2Complex X := by
    intro hd2
    have hH3_zero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :=
      (hd2.isZero_universalCover_homology_three x₀).of_iso
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (ModuleCat.of ℤ ℤ)).mapIso
          (TopCat.isoOfHomeo (UniversalCover.projHomeomorph x₀).symm))
    have hcell3_zero :
        IsZero ((cellularChainComplex (univ : Set X) (ModuleCat.of ℤ ℤ)).homology 3) :=
      hH3_zero.of_iso (cellularSingularHomologyIsoUniv (ModuleCat.of ℤ ℤ) 3)
    have hex : (cellularChainComplex (univ : Set X) (ModuleCat.of ℤ ℤ)).ExactAt 3 :=
      (HomologicalComplex.exactAt_iff_isZero_homology _ 3).mpr hcell3_zero
    rw [HomologicalComplex.exactAt_iff' _ 4 3 2 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at hex
    have _ : IsEmpty (cell (univ : Set X) 4) := hdim4 le_rfl
    have hX4 : IsZero ((cellularChainComplex (univ : Set X) (ModuleCat.of ℤ ℤ)).X 4) := by
      rw [cellularChainComplex_X]
      exact isZero_cellularChainGroup _ 4 _
    have hd32 : (cellularChainComplex (univ : Set X) (ModuleCat.of ℤ ℤ)).d 3 2 = 0 := by
      rw [cellularChainComplex_d, hzero_d, zero_comp, comp_zero]
    let v : (cellularChainComplex (univ : Set X) (ModuleCat.of ℤ ℤ)).X 3 :=
      (eqToHom (cellularChainComplex_X (univ : Set X) (ModuleCat.of ℤ ℤ) 3).symm).hom
        (cellularChainBasis (univ : Set X) ℤ 3 c₃)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hv1 : cellularChainBasis (univ : Set X) ℤ 3 c₃ = 0 := by
        have h := congrArg
          (eqToHom (cellularChainComplex_X (univ : Set X) (ModuleCat.of ℤ ℤ) 3)).hom hv0
        have h1 : (eqToHom (cellularChainComplex_X (univ : Set X) (ModuleCat.of ℤ ℤ) 3).symm ≫
            eqToHom (cellularChainComplex_X (univ : Set X) (ModuleCat.of ℤ ℤ) 3)).hom
              (cellularChainBasis (univ : Set X) ℤ 3 c₃) = 0 := by
          rw [ModuleCat.hom_comp, LinearMap.comp_apply]
          exact h.trans (map_zero _)
        rwa [eqToHom_trans, eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply] at h1
      exact (cellularChainBasis (univ : Set X) ℤ 3).ne_zero c₃ hv1
    have hdv : ((cellularChainComplex (univ : Set X) (ModuleCat.of ℤ ℤ)).sc' 4 3 2).g v = 0 := by
      change (cellularChainComplex (univ : Set X) (ModuleCat.of ℤ ℤ)).d 3 2 v = 0
      rw [hd32]
      simp
    obtain ⟨w, hw⟩ := hex v hdv
    have hw0 : w = 0 := (ModuleCat.isZero_iff_subsingleton.mp hX4).elim w 0
    rw [hw0, map_zero] at hw
    exact hv_ne hw.symm
  exact ⟨X, inferInstance, inferInstance, inferInstance, hnt, inferInstance, inferInstance,
    hdim4, ⟨c₃⟩, hnot_d2⟩

end Witnesses

end TauCeti
