module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic

import PaperLib.AlgebraicTopology.Cohomology.Reduced
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood

/-!
# Cohomological Dimension Gluing and Spherical Neighborhood Witnesses

Defines integral singular cohomological dimension bounds `TopCat.HasCohomDimLE` on `TopCat.{u}`,
proves homotopy-equivalence and homeomorphism invariance, establishes Mayer–Vietoris open-cover
and simplicial cohomological dimension gluing (including `n = 1`), and provides positive and
sharpness witnesses for combinatorial spheres, combinatorial balls, and cohomological dimension.

## Main declarations

- `TopCat.HasCohomDimLE`, `TopCat.hasCohomDimLE_def`, `TopCat.hasCohomDimLE_iff`,
  `TopCat.hasCohomDimLE_iff_isZero`:
  integral singular cohomological dimension at most `n`.
- `TopCat.HasCohomDimLE.mono`, `TopCat.HasCohomDimLE.of_homotopyEquiv`,
  `TopCat.HasCohomDimLE.homotopyEquiv_iff`, `TopCat.HasCohomDimLE.of_homeomorph`,
  `TopCat.HasCohomDimLE.homeomorph_iff`, `TopCat.hasCohomDimLE_of_contractibleSpace`,
  `TopCat.hasCohomDimLE_of_isEmpty`:
  monotonicity, homotopy and homeomorphism invariance, and base bounds for contractible and empty
  spaces.
- `TopCat.HasCohomDimLE.of_openCover_gluing`:
  open-cover Mayer–Vietoris cohomological dimension gluing (for all `n ≥ 1`).
- `AbstractSimplicialComplex.hasCohomDimLE_gluing_of_contractible`:
  simplicial cohomological dimension gluing via open simplicial neighborhoods.
- `AbstractSimplicialComplex.witness_top_fin_three_combBall`,
  `AbstractSimplicialComplex.witness_cycleGraph_four_not_describe_combSphere`,
  `AbstractSimplicialComplex.witness_hasCohomDimLE_punit_and_sphere_one`:
  positive and sharpness witnesses.

## References

* Jean-Francois Lafont, Barry Minemyer, Gangotryi Sorcar, Matthew Stover, Joseph Wells, *High
  dimensional hyperbolic Coxeter groups that virtually fiber*, arXiv:2502.12906 (2025) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open CategoryTheory Limits Set Topology TauCeti TauCeti.SetLike

universe u

/-! ### 1. Cohomological dimension and Mayer–Vietoris open-cover gluing -/

section CohomDimGluing

/-- Integral singular cohomological dimension of `X : TopCat.{u}` is at most `n` when `Hᵏ(X; ℤ)`
is a subsingleton for every `k > n`. -/
@[expose] def TopCat.HasCohomDimLE (X : TopCat.{u}) (n : ℕ) : Prop :=
  ∀ k : ℕ, n < k → Subsingleton (X.singularCohomology
    (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{u} ℤ)) k)

/-- Definitional equation for `TopCat.HasCohomDimLE`. -/
lemma TopCat.hasCohomDimLE_def (X : TopCat.{u}) (n : ℕ) : X.HasCohomDimLE n =
    (∀ k : ℕ, n < k → Subsingleton (X.singularCohomology
      (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{u} ℤ)) k)) := rfl

/-- Unfolding equivalence for `TopCat.HasCohomDimLE`. -/
lemma TopCat.hasCohomDimLE_iff {X : TopCat.{u}} {n : ℕ} : X.HasCohomDimLE n ↔
    ∀ k : ℕ, n < k → Subsingleton (X.singularCohomology
      (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{u} ℤ)) k) := Iff.rfl

/-- Characterization of `TopCat.HasCohomDimLE` via `IsZero`. -/
lemma TopCat.hasCohomDimLE_iff_isZero {X : TopCat.{u}} {n : ℕ} : X.HasCohomDimLE n ↔
    ∀ k : ℕ, n < k → IsZero (X.singularCohomology
      (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{u} ℤ)) k) :=
  forall₂_congr fun _ _ ↦ ⟨fun _ ↦ (IsZero.iff_id_eq_zero _).2
    (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)),
    ModuleCat.subsingleton_of_isZero⟩

/-- Monotonicity of `TopCat.HasCohomDimLE` in `n`. -/
theorem TopCat.HasCohomDimLE.mono {X : TopCat.{u}} {n m : ℕ} (hnm : n ≤ m)
    (hX : X.HasCohomDimLE n) : X.HasCohomDimLE m := fun k hk ↦ hX k (lt_of_le_of_lt hnm hk)

private abbrev ZModU : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)

private abbrev cohObj (X : TopCat.{u}) (k : ℕ) := X.singularCohomology ZModU.{u} ℤ ZModU.{u} k

private abbrev cohMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (k : ℕ) :=
  TopCat.singularCohomologyMap (R := ZModU.{u}) (k := ℤ) (M := ZModU.{u}) (TopCat.ofHom f) k

private abbrev mvFrom {Z : TopCat.{u}} (U V : Set Z) (k : ℕ) :=
  TopCat.singularCohomologyMayerVietorisFromBiprod ZModU.{u} ℤ ZModU.{u} U V k

private abbrev mvTo {Z : TopCat.{u}} (U V : Set Z) (k : ℕ) :=
  TopCat.singularCohomologyMayerVietorisToBiprod ZModU.{u} ℤ ZModU.{u} U V k

/-- Homotopy equivalence invariance of `TopCat.HasCohomDimLE`. -/
theorem TopCat.HasCohomDimLE.of_homotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) {n : ℕ}
    (hY : (TopCat.of Y).HasCohomDimLE n) : (TopCat.of X).HasCohomDimLE n := by
  rw [TopCat.hasCohomDimLE_iff_isZero] at hY ⊢; intro k hk
  have : IsIso (cohMap e.toFun k) := e.isIso_singularCohomologyMap _ _ _ k
  exact (hY k hk).of_iso (asIso (cohMap e.toFun k)).symm

/-- Equivalence of `TopCat.HasCohomDimLE` across a homotopy equivalence. -/
theorem TopCat.HasCohomDimLE.homotopyEquiv_iff {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) {n : ℕ} :
    (TopCat.of X).HasCohomDimLE n ↔ (TopCat.of Y).HasCohomDimLE n :=
  ⟨fun hX ↦ hX.of_homotopyEquiv e.symm, fun hY ↦ hY.of_homotopyEquiv e⟩

/-- Homeomorphism invariance of `TopCat.HasCohomDimLE`. -/
theorem TopCat.HasCohomDimLE.of_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {n : ℕ} (hY : (TopCat.of Y).HasCohomDimLE n) :
    (TopCat.of X).HasCohomDimLE n := hY.of_homotopyEquiv e.toHomotopyEquiv

/-- Equivalence of `TopCat.HasCohomDimLE` across a homeomorphism. -/
theorem TopCat.HasCohomDimLE.homeomorph_iff {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {n : ℕ} :
    (TopCat.of X).HasCohomDimLE n ↔ (TopCat.of Y).HasCohomDimLE n :=
  TopCat.HasCohomDimLE.homotopyEquiv_iff e.toHomotopyEquiv

/-- Every contractible space has cohomological dimension `≤ 0`. -/
theorem TopCat.hasCohomDimLE_of_contractibleSpace (X : TopCat.{u}) [ContractibleSpace X] :
    X.HasCohomDimLE 0 := TopCat.hasCohomDimLE_iff_isZero.2 fun _ hk ↦
  TauCeti.isZero_singularCohomology_of_contractibleSpace ZModU.{u} ℤ ZModU.{u} X hk.ne'

/-- Every empty space has cohomological dimension `≤ 0`. -/
theorem TopCat.hasCohomDimLE_of_isEmpty (X : TopCat.{u}) [IsEmpty X] : X.HasCohomDimLE 0 :=
  TopCat.hasCohomDimLE_iff_isZero.2 fun k _ ↦
    TauCeti.isZero_singularCohomology_of_isEmpty ZModU.{u} ℤ ZModU.{u} X k

private lemma epi_inter_left_of_contractible_openCover {Z : TopCat.{u}} {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) [ContractibleSpace V]
    {n : ℕ} (hn : 1 ≤ n) (hZ : Z.HasCohomDimLE (n - 1)) :
    Epi (cohMap (ContinuousMap.inclusion (Set.inter_subset_left : U ∩ V ⊆ U)) (n - 1)) := by
  have hZn : IsZero (cohObj Z n) := TopCat.hasCohomDimLE_iff_isZero.mp hZ n (by omega)
  have : Epi (mvFrom U V (n - 1)) :=
    (TopCat.singularCohomologyMayerVietoris_exact₃ ZModU.{u} ℤ ZModU.{u} hU hV hUV (n - 1) n
      (by omega)).epi_f (hZn.eq_of_tgt _ _)
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have : IsIso ((TopCat.of V).singularCohomology₀η ZModU.{u} ℤ ZModU.{u}) := inferInstance
    let ψ := inv ((TopCat.of V).singularCohomology₀η ZModU.{u} ℤ ZModU.{u}) ≫
      (TopCat.of U).singularCohomology₀η ZModU.{u} ℤ ZModU.{u}
    have hfac : biprod.desc (𝟙 (cohObj (TopCat.of U) 0)) (-ψ) ≫
        cohMap (ContinuousMap.inclusion (Set.inter_subset_left : U ∩ V ⊆ U)) 0 =
        mvFrom U V 0 := by
      apply biprod.hom_ext'
      · simp only [biprod.inl_desc_assoc, Category.id_comp, cohMap, mvFrom,
          TopCat.inl_singularCohomologyMayerVietorisFromBiprod]
      · simp only [biprod.inr_desc_assoc, Preadditive.neg_comp, cohMap, mvFrom,
          TopCat.inr_singularCohomologyMayerVietorisFromBiprod]
        congr 1; simp only [ψ, Category.assoc]
        rw [TopCat.singularCohomology₀η_naturality, ← TopCat.singularCohomology₀η_naturality
          (R := ZModU.{u}) (k := ℤ) (M := ZModU.{u})
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right : U ∩ V ⊆ V))),
          IsIso.inv_hom_id_assoc]
    exact epi_of_epi_fac hfac
  · have hV0 : IsZero (cohObj (TopCat.of V) (n - 1)) :=
      TauCeti.isZero_singularCohomology_of_contractibleSpace ZModU.{u} ℤ ZModU.{u} _ (by omega)
    have hinl : IsIso (biprod.inl : cohObj (TopCat.of U) (n - 1) ⟶
        cohObj (TopCat.of U) (n - 1) ⊞ cohObj (TopCat.of V) (n - 1)) :=
      ⟨biprod.fst, biprod.inl_fst, by apply biprod.hom_ext <;> [simp; exact hV0.eq_of_tgt _ _]⟩
    have : Epi (biprod.inl : cohObj (TopCat.of U) (n - 1) ⟶
        cohObj (TopCat.of U) (n - 1) ⊞ cohObj (TopCat.of V) (n - 1)) := hinl.epi_of_iso
    dsimp only [cohMap]
    rw [← TopCat.inl_singularCohomologyMayerVietorisFromBiprod
      ZModU.{u} ℤ ZModU.{u} U V (n - 1)]
    exact epi_comp _ _

private lemma isIso_inter_left_of_contractible_openCover {Z : TopCat.{u}} {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) [ContractibleSpace V]
    {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hZ : Z.HasCohomDimLE (n - 1)) :
    IsIso (cohMap (ContinuousMap.inclusion (Set.inter_subset_left : U ∩ V ⊆ U)) m) := by
  have hVm : IsZero (cohObj (TopCat.of V) m) :=
    TauCeti.isZero_singularCohomology_of_contractibleSpace ZModU.{u} ℤ ZModU.{u} _ (by omega)
  have hZm : IsZero (cohObj Z m) := TopCat.hasCohomDimLE_iff_isZero.mp hZ m (by omega)
  have hZm1 : IsZero (cohObj Z (m + 1)) := TopCat.hasCohomDimLE_iff_isZero.mp hZ (m + 1) (by omega)
  have : Mono (mvFrom U V m) := (TopCat.singularCohomologyMayerVietoris_exact₂
    ZModU.{u} ℤ ZModU.{u} hU hV hUV m).mono_g (hZm.eq_of_src _ _)
  have : Epi (mvFrom U V m) := (TopCat.singularCohomologyMayerVietoris_exact₃
    ZModU.{u} ℤ ZModU.{u} hU hV hUV m (m + 1) rfl).epi_f (hZm1.eq_of_tgt _ _)
  have : IsIso (biprod.inl : cohObj (TopCat.of U) m ⟶
      cohObj (TopCat.of U) m ⊞ cohObj (TopCat.of V) m) :=
    ⟨biprod.fst, biprod.inl_fst, by apply biprod.hom_ext <;> [simp; exact hVm.eq_of_tgt _ _]⟩
  have : IsIso (mvFrom U V m) := isIso_of_mono_of_epi _
  dsimp only [cohMap]
  rw [← TopCat.inl_singularCohomologyMayerVietorisFromBiprod ZModU.{u} ℤ ZModU.{u} U V m]
  infer_instance

/-- **Open-cover cohomological dimension gluing**: if `Z = U ∪ V` and `Z' = U' ∪ V'` are covered
by open sets with a homotopy-commuting equivalence `(U, U ∩ V) ≃ (U', U' ∩ V')`, `V` is
contractible, `HasCohomDimLE Z (n - 1)`, and `HasCohomDimLE V' (n - 1)` (`n ≥ 1`), then
`HasCohomDimLE Z' (n - 1)`. -/
theorem TopCat.HasCohomDimLE.of_openCover_gluing {Z Z' : TopCat.{u}}
    {U V : Set Z} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {U' V' : Set Z'} (hU' : IsOpen U') (hV' : IsOpen V') (hUV' : U' ∪ V' = Set.univ)
    (eU : ContinuousMap.HomotopyEquiv U U')
    (eUV : ContinuousMap.HomotopyEquiv (↥(U ∩ V)) (↥(U' ∩ V')))
    (hcomm : ContinuousMap.Homotopic
      ((ContinuousMap.inclusion (Set.inter_subset_left : U' ∩ V' ⊆ U')).comp eUV.toFun)
      (eU.toFun.comp (ContinuousMap.inclusion (Set.inter_subset_left : U ∩ V ⊆ U))))
    {n : ℕ} (hn : 1 ≤ n) [ContractibleSpace V]
    (hZ : Z.HasCohomDimLE (n - 1)) (hV'dim : (TopCat.of V').HasCohomDimLE (n - 1)) :
    Z'.HasCohomDimLE (n - 1) := by
  let incL := ContinuousMap.inclusion (Set.inter_subset_left : U ∩ V ⊆ U)
  let incL' := ContinuousMap.inclusion (Set.inter_subset_left : U' ∩ V' ⊆ U')
  have hsq : ∀ m, cohMap eU.toFun m ≫ cohMap incL m = cohMap incL' m ≫ cohMap eUV.toFun m :=
    fun m ↦ by
      simp only [cohMap]
      rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp]
      exact TopCat.Homotopy.congr_singularCohomologyMap (hcomm.some.symm : TopCat.Homotopy
        (TopCat.ofHom incL ≫ TopCat.ofHom eU.toFun)
        (TopCat.ofHom eUV.toFun ≫ TopCat.ofHom incL')) ZModU.{u} ℤ ZModU.{u} m
  have hepiU' : Epi (cohMap incL' (n - 1)) := by
    have : Epi (cohMap incL (n - 1)) := epi_inter_left_of_contractible_openCover hU hV hUV hn hZ
    have heU : IsIso (cohMap eU.toFun (n - 1)) :=
      eU.isIso_singularCohomologyMap ZModU.{u} ℤ ZModU.{u} (n - 1)
    have : IsIso (cohMap eUV.toFun (n - 1)) :=
      eUV.isIso_singularCohomologyMap ZModU.{u} ℤ ZModU.{u} (n - 1)
    have : Epi (cohMap eU.toFun (n - 1)) := heU.epi_of_iso
    have : Epi (cohMap incL' (n - 1) ≫ cohMap eUV.toFun (n - 1)) := by
      rw [← hsq (n - 1)]; exact epi_comp _ _
    rw [← show (cohMap incL' (n - 1) ≫ cohMap eUV.toFun (n - 1)) ≫
      inv (cohMap eUV.toFun (n - 1)) = cohMap incL' (n - 1) by simp]
    exact epi_comp _ _
  have hisoU' : ∀ m, n ≤ m → IsIso (cohMap incL' m) := fun m hm ↦ by
    have := isIso_inter_left_of_contractible_openCover hU hV hUV hn hm hZ
    have := eU.isIso_singularCohomologyMap ZModU.{u} ℤ ZModU.{u} m
    have := eUV.isIso_singularCohomologyMap ZModU.{u} ℤ ZModU.{u} m
    have : IsIso (cohMap incL' m ≫ cohMap eUV.toFun m) := by rw [← hsq m]; infer_instance
    exact IsIso.of_isIso_comp_right _ (cohMap eUV.toFun m)
  rw [TopCat.hasCohomDimLE_iff_isZero]; intro k hk
  have : Epi (cohMap incL' (k - 1)) := (eq_or_lt_of_le (show n ≤ k by omega)).elim
    (fun h ↦ h ▸ hepiU') fun h ↦ (hisoU' (k - 1) (by omega)).epi_of_iso
  have : Epi (mvFrom U' V' (k - 1)) := epi_of_epi_fac
    (TopCat.inl_singularCohomologyMayerVietorisFromBiprod ZModU.{u} ℤ ZModU.{u} U' V' (k - 1))
  have hδ0 : TopCat.singularCohomologyMayerVietorisδ ZModU.{u} ℤ ZModU.{u} hU' hV' hUV'
      (k - 1) k (by omega) = 0 := by
    rw [← cancel_epi (mvFrom U' V' (k - 1)), TopCat.singularCohomologyMayerVietorisFromBiprod_δ
      (R := ZModU.{u}) (k := ℤ) (M := ZModU.{u}) hU' hV' hUV' (k - 1) k (by omega), comp_zero]
  have : Mono (mvTo U' V' k) := (TopCat.singularCohomologyMayerVietoris_exact₁
    ZModU.{u} ℤ ZModU.{u} hU' hV' hUV' (k - 1) k (by omega)).mono_g hδ0
  have hV'k : IsZero (cohObj (TopCat.of V') k) := TopCat.hasCohomDimLE_iff_isZero.mp hV'dim k hk
  have hid_bp : (biprod.fst : cohObj (TopCat.of U') k ⊞ cohObj (TopCat.of V') k ⟶ _) ≫
      biprod.inl = 𝟙 _ := by apply biprod.hom_ext <;> [simp; exact hV'k.eq_of_tgt _ _]
  have hto0 : mvTo U' V' k = 0 := by
    have := hisoU' k (by omega)
    have hfst0 : mvTo U' V' k ≫ biprod.fst = 0 := by
      rw [← cancel_mono (cohMap incL' k), zero_comp]; dsimp only [cohMap, mvTo]
      rw [← TopCat.inl_singularCohomologyMayerVietorisFromBiprod ZModU.{u} ℤ ZModU.{u} U' V' k,
        ← Category.assoc, Category.assoc _ biprod.fst biprod.inl, hid_bp, Category.comp_id,
        TopCat.singularCohomologyMayerVietorisToBiprod_fromBiprod]
    calc mvTo U' V' k = mvTo U' V' k ≫ (biprod.fst ≫ biprod.inl) := by
          rw [hid_bp, Category.comp_id]
      _ = 0 := by rw [← Category.assoc, hfst0, zero_comp]
  exact (IsZero.iff_id_eq_zero _).2 ((cancel_mono (mvTo U' V' k)).1 (by simp [hto0]))

end CohomDimGluing

/-! ### 2. Simplicial cohomological dimension gluing -/

namespace AbstractSimplicialComplex
section SimplicialGluing

private lemma openSimplicialNeighborhood_union_eq_univ {ι : Type*}
    (Z : AbstractSimplicialComplex ι) {A B : PreAbstractSimplicialComplex ι}
    (hAB : A ⊔ B = Z.toPreAbstractSimplicialComplex) :
    Z.openSimplicialNeighborhood A ∪ Z.openSimplicialNeighborhood B = Set.univ := by
  rw [Set.eq_univ_iff_forall]; intro y
  let x := Z.barycentricSubdivisionRealizationHomeomorph.symm y
  have hy : barycentricSubdivisionRealizationMap Z x = y := by
    rw [← Z.barycentricSubdivisionRealizationHomeomorph_apply]
    exact Z.barycentricSubdivisionRealizationHomeomorph.apply_symm_apply y
  obtain ⟨τ, hτ⟩ := (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
    (support_mem _ x)).1
  have hpos : 0 < x.val τ := Realization.pos_of_mem_support _ x hτ
  rcases (show τ.val ∈ A ⊔ B from hAB.symm ▸ τ.property) with hA | hB
  · exact Or.inl (hy ▸ (Z.barycentricSubdivisionRealizationMap_mem_openSimplicialNeighborhood_iff
      A x).mpr ((mem_openStarRealizationSet _ _).mpr ⟨τ, hA, hpos⟩))
  · exact Or.inr (hy ▸ (Z.barycentricSubdivisionRealizationMap_mem_openSimplicialNeighborhood_iff
      B x).mpr ((mem_openStarRealizationSet _ _).mpr ⟨τ, hB, hpos⟩))

private lemma openSimplicialNeighborhood_inter {ι : Type*}
    (Z : AbstractSimplicialComplex ι) (A B : PreAbstractSimplicialComplex ι) :
    Z.openSimplicialNeighborhood A ∩ Z.openSimplicialNeighborhood B =
      Z.openSimplicialNeighborhood (A ⊓ B) := by
  ext y; simp only [Set.mem_inter_iff, mem_openSimplicialNeighborhood_iff,
    PreAbstractSimplicialComplex.mem_inf]
  exact ⟨fun ⟨⟨σ₁, hσ₁, h1⟩, ⟨σ₂, hσ₂, h2⟩⟩ ↦
    ⟨σ₁, ⟨hσ₁, (Finset.ext fun v ↦ (h1 v).trans (h2 v).symm) ▸ hσ₂⟩, h1⟩,
    fun ⟨σ, ⟨hA, hB⟩, h⟩ ↦ ⟨⟨σ, hA, h⟩, ⟨σ, hB, h⟩⟩⟩

private def openSimplicialNeighborhoodHomotopyEquiv {ι : Type*} [DecidableEq ι]
    (Z : AbstractSimplicialComplex ι) {P : PreAbstractSimplicialComplex ι}
    (hPZ : P ≤ Z.toPreAbstractSimplicialComplex) :
    ContinuousMap.HomotopyEquiv P.Realization (Z.openSimplicialNeighborhood P) :=
  (P.ambientHomeomorph P.le_top hPZ).toHomotopyEquiv.trans {
    toFun := ContinuousMap.inclusion (Z.setOf_support_mem_subset_openSimplicialNeighborhood P)
    invFun := Z.openSimplicialNeighborhoodRetraction P
    left_inv := ⟨(ContinuousMap.Homotopy.refl _).cast rfl (ContinuousMap.ext fun y ↦
      Z.openSimplicialNeighborhoodRetraction_inclusion P y)⟩
    right_inv := ⟨(Z.openSimplicialNeighborhoodDeformation P).toHomotopy.symm⟩ }

private lemma inclusion_homotopic_openSimplicialNeighborhood {ι : Type u} [DecidableEq ι]
    (Z : AbstractSimplicialComplex ι) {A B : PreAbstractSimplicialComplex ι}
    (hAZ : A ≤ Z.toPreAbstractSimplicialComplex)
    (hCZ : A ⊓ B ≤ Z.toPreAbstractSimplicialComplex) :
    let eUA := openSimplicialNeighborhoodHomotopyEquiv Z hAZ
    let eUC := openSimplicialNeighborhoodHomotopyEquiv Z hCZ
    let eInter := (Homeomorph.setCongr (openSimplicialNeighborhood_inter Z A B)).toHomotopyEquiv
    ContinuousMap.Homotopic ((ContinuousMap.inclusion (Set.inter_subset_left :
        Z.openSimplicialNeighborhood A ∩ Z.openSimplicialNeighborhood B ⊆
          Z.openSimplicialNeighborhood A)).comp (eUC.trans eInter.symm).toFun)
      (eUA.toFun.comp (PreAbstractSimplicialComplex.inclusion (inf_le_left : A ⊓ B ≤ A))) := by
  refine ⟨(ContinuousMap.Homotopy.refl _).cast rfl (ContinuousMap.ext fun x ↦ ?_)⟩
  apply Subtype.ext; apply Subtype.ext
  dsimp only [openSimplicialNeighborhoodHomotopyEquiv, ContinuousMap.HomotopyEquiv.trans,
    Homeomorph.toHomotopyEquiv, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    Homeomorph.setCongr_symm_apply]
  exact ((A ⊓ B).ambientHomeomorph_val (A ⊓ B).le_top hCZ x).trans
    (A.ambientHomeomorph_val A.le_top hAZ
      (PreAbstractSimplicialComplex.inclusion inf_le_left x)).symm

private lemma homotopic_conj_symm {X₁ X₂ Y₁ Y₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {f : C(X₁, X₂)} {g : C(Y₁, Y₂)} (e₁ : ContinuousMap.HomotopyEquiv X₁ Y₁)
    (e₂ : ContinuousMap.HomotopyEquiv X₂ Y₂)
    (h : ContinuousMap.Homotopic (g.comp e₁.toFun) (e₂.toFun.comp f)) :
    ContinuousMap.Homotopic (f.comp e₁.symm.toFun) (e₂.symm.toFun.comp g) := by
  change ContinuousMap.Homotopic (f.comp e₁.invFun) (e₂.invFun.comp g)
  have hL : ContinuousMap.Homotopic (f.comp e₁.invFun)
      (e₂.invFun.comp ((e₂.toFun.comp f).comp e₁.invFun)) := by
    simpa [ContinuousMap.id_comp, ContinuousMap.comp_assoc] using
      e₂.left_inv.symm.comp (ContinuousMap.Homotopic.refl (f.comp e₁.invFun))
  have hM : ContinuousMap.Homotopic (e₂.invFun.comp ((e₂.toFun.comp f).comp e₁.invFun))
      (e₂.invFun.comp ((g.comp e₁.toFun).comp e₁.invFun)) := (ContinuousMap.Homotopic.refl
        e₂.invFun).comp (h.symm.comp (ContinuousMap.Homotopic.refl e₁.invFun))
  have hR : ContinuousMap.Homotopic (e₂.invFun.comp ((g.comp e₁.toFun).comp e₁.invFun))
      (e₂.invFun.comp g) := by
    simpa [ContinuousMap.comp_id, ContinuousMap.comp_assoc] using
      (ContinuousMap.Homotopic.refl e₂.invFun).comp
        ((ContinuousMap.Homotopic.refl g).comp e₁.right_inv)
  exact (hL.trans hM).trans hR

/-- **Mayer–Vietoris cohomological dimension gluing for simplicial complexes**: given simplicial
decompositions `Z = A ∪ B` and `Z' = A' ∪ B'` with a homotopy-commuting equivalence
`(A, A ∩ B) ≃ (A', A' ∩ B')`, if `|B|` is contractible, `HasCohomDimLE |Z| (n - 1)`, and
`HasCohomDimLE |B'| (n - 1)` (`n ≥ 1`), then `HasCohomDimLE |Z'| (n - 1)`. -/
theorem hasCohomDimLE_gluing_of_contractible {ι ι' : Type u}
    {Z : AbstractSimplicialComplex ι} {Z' : AbstractSimplicialComplex ι'}
    {A B : PreAbstractSimplicialComplex ι} (hAB : A ⊔ B = Z.toPreAbstractSimplicialComplex)
    {A' B' : PreAbstractSimplicialComplex ι'}
    (hAB' : A' ⊔ B' = Z'.toPreAbstractSimplicialComplex)
    (eA : ContinuousMap.HomotopyEquiv A.Realization A'.Realization)
    (eC : ContinuousMap.HomotopyEquiv (A ⊓ B).Realization (A' ⊓ B').Realization)
    (hcomm : ContinuousMap.Homotopic
      ((PreAbstractSimplicialComplex.inclusion (inf_le_left : A' ⊓ B' ≤ A')).comp eC.toFun)
      (eA.toFun.comp (PreAbstractSimplicialComplex.inclusion (inf_le_left : A ⊓ B ≤ A))))
    {n : ℕ} (hn : 1 ≤ n) [ContractibleSpace B.Realization]
    (hZ : (TopCat.of (Realization Z)).HasCohomDimLE (n - 1))
    (hB' : (TopCat.of B'.Realization).HasCohomDimLE (n - 1)) :
    (TopCat.of (Realization Z')).HasCohomDimLE (n - 1) := by
  classical
  have hAZ : A ≤ Z.toPreAbstractSimplicialComplex := hAB ▸ le_sup_left
  have hBZ : B ≤ Z.toPreAbstractSimplicialComplex := hAB ▸ le_sup_right
  have hAZ' : A' ≤ Z'.toPreAbstractSimplicialComplex := hAB' ▸ le_sup_left
  have hBZ' : B' ≤ Z'.toPreAbstractSimplicialComplex := hAB' ▸ le_sup_right
  let eUA := openSimplicialNeighborhoodHomotopyEquiv Z hAZ
  let eUB := openSimplicialNeighborhoodHomotopyEquiv Z hBZ
  let eUC := openSimplicialNeighborhoodHomotopyEquiv Z ((inf_le_left (a := A) (b := B)).trans hAZ)
  let eUA' := openSimplicialNeighborhoodHomotopyEquiv Z' hAZ'
  let eUB' := openSimplicialNeighborhoodHomotopyEquiv Z' hBZ'
  let eUC' := openSimplicialNeighborhoodHomotopyEquiv Z'
    ((inf_le_left (a := A') (b := B')).trans hAZ')
  let eInter := (Homeomorph.setCongr (openSimplicialNeighborhood_inter Z A B)).toHomotopyEquiv
  let eInter' := (Homeomorph.setCongr (openSimplicialNeighborhood_inter Z' A' B')).toHomotopyEquiv
  let eU := eUA.symm.trans (eA.trans eUA')
  let eC_open := eInter.trans (eUC.symm.trans (eC.trans (eUC'.trans eInter'.symm)))
  have hsq1 := homotopic_conj_symm (eUC.trans eInter.symm) eUA
    (inclusion_homotopic_openSimplicialNeighborhood Z hAZ
      ((inf_le_left (a := A) (b := B)).trans hAZ))
  have hcomm_open : ContinuousMap.Homotopic
      ((ContinuousMap.inclusion (Set.inter_subset_left :
        Z'.openSimplicialNeighborhood A' ∩ Z'.openSimplicialNeighborhood B' ⊆
          Z'.openSimplicialNeighborhood A')).comp eC_open.toFun)
      (eU.toFun.comp (ContinuousMap.inclusion (Set.inter_subset_left :
        Z.openSimplicialNeighborhood A ∩ Z.openSimplicialNeighborhood B ⊆
          Z.openSimplicialNeighborhood A))) :=
    (((inclusion_homotopic_openSimplicialNeighborhood Z' hAZ'
        ((inf_le_left (a := A') (b := B')).trans hAZ')).comp
        (ContinuousMap.Homotopic.refl (eC.toFun.comp (eInter.trans eUC.symm).toFun))).trans
      ((ContinuousMap.Homotopic.refl eUA'.toFun).comp
        (hcomm.comp (ContinuousMap.Homotopic.refl (eInter.trans eUC.symm).toFun)))).trans
      ((ContinuousMap.Homotopic.refl (eUA'.toFun.comp eA.toFun)).comp hsq1)
  have : ContractibleSpace (Z.openSimplicialNeighborhood B) := eUB.symm.contractibleSpace
  exact TopCat.HasCohomDimLE.of_openCover_gluing
    (Z.isOpen_openSimplicialNeighborhood A) (Z.isOpen_openSimplicialNeighborhood B)
    (Z.openSimplicialNeighborhood_union_eq_univ hAB)
    (Z'.isOpen_openSimplicialNeighborhood A') (Z'.isOpen_openSimplicialNeighborhood B')
    (Z'.openSimplicialNeighborhood_union_eq_univ hAB')
    eU eC_open hcomm_open hn hZ (hB'.of_homotopyEquiv eUB'.symm)

end SimplicialGluing

/-! ### 3. Positive and sharpness witnesses -/

section Witnesses

/-- Positive witness: on `(⊤ : AbstractSimplicialComplex (Fin 3))`, `{1, 2} ∈ combSphere {0}`,
joins with `0 ∈ {0}`, and `combBall {0}` is contractible. -/
theorem witness_top_fin_three_combBall :
    ({1, 2} : Finset (Fin 3)) ∈ (⊤ : AbstractSimplicialComplex (Fin 3)).combSphere {0} ∧
      (∃ w ∈ ({0} : Finset (Fin 3)),
        insert w {1, 2} ∈ (⊤ : AbstractSimplicialComplex (Fin 3))) ∧
      ContractibleSpace ((⊤ : AbstractSimplicialComplex (Fin 3)).combBall {0}).Realization := by
  have hsph : ({1, 2} : Finset (Fin 3)) ∈
      (⊤ : AbstractSimplicialComplex (Fin 3)).combSphere {0} := by
    refine mem_combSphere_iff.mpr
      ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp), fun v hv ↦ ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact ⟨by decide, 0, Finset.mem_singleton_self 0, by simp⟩
    · rw [Finset.mem_singleton.mp hv']
      exact ⟨by decide, 0, Finset.mem_singleton_self 0, by simp⟩
  have h0 : ({0} : Finset (Fin 3)) ∈ (⊤ : AbstractSimplicialComplex (Fin 3)) :=
    TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.singleton_nonempty 0)
  exact ⟨hsph, describe_combSphere isFlagNoSquare_top h0 hsph,
    contractibleSpace_combBall_realization_of_finite isFlagNoSquare_top h0⟩

/-- Sharpness witness: in `(SimpleGraph.cycleGraph 4).cliqueComplex` (failing `IsFlagNoSquare`),
`{2, 3} ∈ combSphere {0, 1}`, yet joins with no vertex of `{0, 1}` and is not in `combBall`. -/
theorem witness_cycleGraph_four_not_describe_combSphere :
    let K := (SimpleGraph.cycleGraph 4).cliqueComplex
    ({0, 1} : Finset (Fin 4)) ∈ K ∧ ({2, 3} : Finset (Fin 4)) ∈ K.combSphere {0, 1} ∧
      (¬ ∃ w ∈ ({0, 1} : Finset (Fin 4)), insert w {2, 3} ∈ K) ∧
      ({2, 3} : Finset (Fin 4)) ∉ K.combBall {0, 1} := by
  intro K
  have h01 : ({0, 1} : Finset (Fin 4)) ∈ K := by rw [SimpleGraph.mem_cliqueComplex_iff]; decide
  have h23 : ({2, 3} : Finset (Fin 4)) ∈ K.combSphere {0, 1} := by
    refine mem_combSphere_iff.mpr
      ⟨by rw [SimpleGraph.mem_cliqueComplex_iff]; decide, fun v hv ↦ ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact ⟨by decide, 1, by decide, oneSkeleton_adj.mpr ⟨by decide, by
        rw [SimpleGraph.mem_cliqueComplex_iff]; decide⟩⟩
    · rw [Finset.mem_singleton.mp hv']
      exact ⟨by decide, 0, by decide, oneSkeleton_adj.mpr ⟨by decide, by
        rw [SimpleGraph.mem_cliqueComplex_iff]; decide⟩⟩
  have hno : ¬ ∃ w ∈ ({0, 1} : Finset (Fin 4)), insert w {2, 3} ∈ K := by
    rintro ⟨w, hw, hw23⟩
    have hc := SimpleGraph.card_le_two_of_mem_cliqueComplex_cycleGraph_four hw23
    have hwn : w ∉ ({2, 3} : Finset (Fin 4)) := by
      rcases Finset.mem_insert.mp hw with rfl | hw' <;>
        [decide; (rw [Finset.mem_singleton.mp hw']; decide)]
    rw [Finset.card_insert_of_notMem hwn] at hc; norm_num at hc
  have hball : ({2, 3} : Finset (Fin 4)) ∉ K.combBall {0, 1} := by
    intro h
    obtain ⟨_, ρ, hρK, h23ρ, w, hwρ, hw01⟩ := mem_combBall_iff.mp h
    have hc := SimpleGraph.card_le_two_of_mem_cliqueComplex_cycleGraph_four hρK
    have hwn : w ∉ ({2, 3} : Finset (Fin 4)) := by
      rcases Finset.mem_insert.mp hw01 with rfl | hw' <;>
        [decide; (rw [Finset.mem_singleton.mp hw']; decide)]
    have hc' := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hwρ, h23ρ⟩)
    rw [Finset.card_insert_of_notMem hwn, show ({2, 3} : Finset (Fin 4)).card = 2 by decide] at hc'
    omega
  exact ⟨h01, h23, hno, hball⟩

/-- Positive and negative cohomological dimension witnesses: `PUnit` has `HasCohomDimLE 0`, while
`S¹` does not have `HasCohomDimLE 0`. -/
theorem witness_hasCohomDimLE_punit_and_sphere_one :
    (TopCat.of PUnit.{1}).HasCohomDimLE 0 ∧ ¬ (TopCat.sphere.{0} 1).HasCohomDimLE 0 := by
  refine ⟨TopCat.hasCohomDimLE_of_contractibleSpace (TopCat.of PUnit.{1}), fun h ↦ ?_⟩
  have hsub := h 1 (by omega)
  let eL : ULift.{0} ℤ ≃ₗ[ℤ] ℤ :=
    { toFun := ULift.down, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := ULift.up, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let iso1 := (TopCat.sphere.{0} 1).singularCohomologyChainCoefficientIso ℤ
    (ModuleCat.of ℤ (ULift.{0} ℤ)) eL.toModuleIso 1
  let eqv := TauCeti.singularCohomologyTopCatSphereEquiv ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 0
  have h1 : iso1.toLinearEquiv (eqv.symm (ULift.up 1)) ≠
      iso1.toLinearEquiv (eqv.symm (ULift.up 0)) := fun heq ↦ by
    have := eqv.symm.injective (iso1.toLinearEquiv.injective heq); simp at this
  exact h1 (Subsingleton.elim _ _)

end Witnesses
end AbstractSimplicialComplex
