module

public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisQuotientComplex
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisVcd.CellularCohomology
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisVcd.ComplementCohomDim
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisVcd.DimensionShift
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisVcd.LowerBound

/-!
# Exact Virtual Cohomological Dimension of Right-Angled Coxeter Groups

Umbrella and exact-vcd theorem module for Davis's formula (`vcd_ℤ(W(Γ)) = n + 1` and
`cd_ℤ(Λ) = n + 1`), uniting:

- `DavisVcd.TripleCohomology`, `DavisVcd.CellularCohomology`, `DavisVcd.CoveringCofinite`,
  `DavisVcd.CoveringCompactSupport`, `DavisVcd.DavisCompactSupport`, and
  `DavisVcd.DimensionShift` (upper bound `cd_ℤ(Λ) ≤ n + 1` and `vcd_ℤ(W(Γ)) ≤ n + 1`),
- `DavisVcd.ComplementCohomDim` (Mayer–Vietoris complement bound from `metricSphere`),
- `DavisVcd.LowerBound` (integral lower bounds on `|D_Γ / Λ|`, parity subgroup
  construction, and `cycleCubeComplex` cohomological dimension helpers).

## Main declarations

- `SimpleGraph.cohomologicalDimension_davisQuotient_eq`: if `|Γ.cliqueComplex|` and all
  nonempty simplex complements have integral cohomological dimension `≤ n` (`n ≥ 1`) and
  `Hⁿ(|Γ.cliqueComplex|; ℤ) ≠ 0`, then any torsion-free parity-preserving finite-index normal
  subgroup `Λ ≤ W(Γ)` avoiding short elements has `Rep.cohomologicalDimension ℤ Λ = n + 1`.
- `SimpleGraph.virtualCohomologicalDimension_racg_eq`: under the same hypotheses,
  `TauCeti.TateCohomology.virtualCohomologicalDimension ℤ Γ.RightAngledCoxeterGroup = n + 1`.
- `SimpleGraph.exists_quotient_cohomologicalDimension_eq_and_not_isZero_int`: combined existence of
  such a finite-index subgroup `Λ` together with the exact cohomological dimension `cd_ℤ(Λ) = n + 1`
  and nonvanishing top integral cohomology `Hⁿ⁺¹(|D_Γ / Λ|; ℤ) ≠ 0`.
- `SimpleGraph.witness_virtualCohomologicalDimension_cycleGraph_five`: concrete `[Nontrivial]`
  positive witness `vcd_ℤ(W(C₅)) = 2`, together with negative witness
  `vcd_ℤ(W(⊥_{Fin 2})) ≠ 2`.

## References

* Jean-Francois Lafont, Barry Minemyer, Gangotryi Sorcar, Matthew Stover, Joseph Wells, *High
  dimensional hyperbolic Coxeter groups that virtually fiber*, arXiv:2502.12906 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti

namespace SimpleGraph

section DavisVcdExact

private lemma hasCohomologicalDimensionLE_of_le {G : Type} [Group G]
    {A B : Subgroup G} (hAB : A ≤ B) {n : ℕ} (hB : Rep.HasCohomologicalDimensionLE ℤ B n) :
    Rep.HasCohomologicalDimensionLE ℤ A n := by
  let S : Subgroup B := A.subgroupOf B
  have e : A ≃* S :=
    { toFun := fun x ↦ ⟨⟨x.val, hAB x.property⟩, x.property⟩
      invFun := fun y ↦ ⟨y.val.val, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact (Rep.HasCohomologicalDimensionLE.subgroup S hB).of_mulEquiv e.symm

/-- **Exact cohomological dimension of Davis quotient groups**:
if `Γ : SimpleGraph V` is finite, `n ≥ 1`, `|Γ.cliqueComplex|` and all nonempty simplex
complements have integral cohomological dimension `≤ n`, `Hⁿ(|Γ.cliqueComplex|; ℤ) ≠ 0`, and
`Λ ≤ W(Γ)` is a normal, torsion-free, finite-index subgroup inside `Γ.racgParityHom.ker` avoiding
nontrivial elements of length `≤ 2 * Nat.card V`, then `Rep.cohomologicalDimension ℤ Λ = n + 1`. -/
theorem cohomologicalDimension_davisQuotient_eq
    {V : Type} [Finite V] (Γ : SimpleGraph V) {n : ℕ} (hn : 1 ≤ n)
    (hSig : (TopCat.of Γ.cliqueComplex.Realization).HasCohomDimLE n)
    (hcompl : ∀ σ ∈ Γ.cliqueComplex, σ.Nonempty →
      (TopCat.of { y : Γ.cliqueComplex.Realization |
        ¬ ((y.val.support : Set V) ⊆ σ) }).HasCohomDimLE n)
    (hCl : ¬ Limits.IsZero ((TopCat.of Γ.cliqueComplex.Realization).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n))
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} [Λ.FiniteIndex] (hnorm : Λ.Normal)
    (htf : IsMulTorsionFree Λ) (hker : Λ ≤ Γ.racgParityHom.ker)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g) :
    Rep.cohomologicalDimension ℤ Λ = ((n + 1 : ℕ) : ℕ∞) := by
  refine le_antisymm (Γ.cohomologicalDimension_davisQuotient_le hSig hcompl hnorm htf hr) ?_
  by_contra hlt
  have hle : Rep.cohomologicalDimension ℤ Λ ≤ (n : ℕ∞) := by
    have h1 : Rep.cohomologicalDimension ℤ Λ < ((n + 1 : ℕ) : ℕ∞) := lt_of_not_ge hlt
    cases hcd : Rep.cohomologicalDimension ℤ Λ with
    | top => rw [hcd] at h1; exact (not_top_lt h1).elim
    | coe m =>
      rw [hcd] at h1
      have hm : m < n + 1 := Nat.cast_lt.mp h1
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ hm)
  have hle_cd : Rep.HasCohomologicalDimensionLE ℤ Λ n :=
    (Rep.cohomologicalDimension_le_nat_iff n).mp hle
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hK_nz := Γ.not_isZero_singularCohomology_davisQuotient_int hnorm htf hker hr hn hCl
  have hgrp_nz : ¬ Limits.IsZero (groupCohomology (Rep.trivial ℤ Λ ℤ) (m + 2)) :=
    (Γ.singularCohomology_quotient_ne_zero hnorm htf hr ℤ (m + 2)).mp hK_nz
  exact hgrp_nz (Rep.hasCohomologicalDimensionLE_iff.mp hle_cd (Rep.trivial ℤ Λ ℤ) (m + 2)
    (Nat.lt_succ_self (m + 1)))

/-- **Davis's exact virtual cohomological dimension formula**:
if `Γ : SimpleGraph V` is finite, `n ≥ 1`, `|Γ.cliqueComplex|` and all nonempty simplex
complements have integral cohomological dimension `≤ n`, and `Hⁿ(|Γ.cliqueComplex|; ℤ) ≠ 0`,
then `TauCeti.TateCohomology.virtualCohomologicalDimension ℤ Γ.RightAngledCoxeterGroup = n + 1`.
-/
theorem virtualCohomologicalDimension_racg_eq
    {V : Type} [Finite V] (Γ : SimpleGraph V) {n : ℕ} (hn : 1 ≤ n)
    (hSig : (TopCat.of Γ.cliqueComplex.Realization).HasCohomDimLE n)
    (hcompl : ∀ σ ∈ Γ.cliqueComplex, σ.Nonempty →
      (TopCat.of { y : Γ.cliqueComplex.Realization |
        ¬ ((y.val.support : Set V) ⊆ σ) }).HasCohomDimLE n)
    (hCl : ¬ Limits.IsZero ((TopCat.of Γ.cliqueComplex.Realization).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n)) :
    TauCeti.TateCohomology.virtualCohomologicalDimension ℤ Γ.RightAngledCoxeterGroup =
      ((n + 1 : ℕ) : ℕ∞) := by
  refine le_antisymm (Γ.virtualCohomologicalDimension_racg_le hSig hcompl) ?_
  by_contra hlt
  have hle : TauCeti.TateCohomology.virtualCohomologicalDimension ℤ
      Γ.RightAngledCoxeterGroup ≤ (n : ℕ∞) := by
    have h1 : TauCeti.TateCohomology.virtualCohomologicalDimension ℤ
        Γ.RightAngledCoxeterGroup < ((n + 1 : ℕ) : ℕ∞) := lt_of_not_ge hlt
    cases hvcd : TauCeti.TateCohomology.virtualCohomologicalDimension ℤ
        Γ.RightAngledCoxeterGroup with
    | top => rw [hvcd] at h1; exact (not_top_lt h1).elim
    | coe m =>
      rw [hvcd] at h1
      have hm : m < n + 1 := Nat.cast_lt.mp h1
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ hm)
  obtain ⟨H, hHfin, hHcd⟩ :=
    (TauCeti.TateCohomology.virtualCohomologicalDimension_le_nat_iff ℤ
      Γ.RightAngledCoxeterGroup n).mp hle
  obtain ⟨Λ₀, hnorm₀, hfin₀, htf₀, hker₀, hr₀⟩ :=
    Γ.exists_torsionFree_quotient_subgroup_parity_length_gt (2 * Nat.card V)
  let Λ : Subgroup Γ.RightAngledCoxeterGroup := Λ₀ ⊓ H.normalCore
  have hΛ_norm : Λ.Normal := Subgroup.normal_inf_normal Λ₀ H.normalCore
  have hΛ_fin : Λ.FiniteIndex := inferInstance
  have hΛ_tf : IsMulTorsionFree Λ := by
    rw [isMulTorsionFree_iff_not_isOfFinOrder] at htf₀ ⊢
    intro x hx_ne hx
    have hx' : (⟨x.val, (inf_le_left : Λ ≤ Λ₀) x.property⟩ : Λ₀) ≠ 1 := fun h1 ↦
      hx_ne (Subtype.ext (congrArg Subtype.val h1 : x.val = 1))
    apply htf₀ hx'
    rw [isOfFinOrder_iff_pow_eq_one] at hx ⊢
    obtain ⟨k, hk, hxk⟩ := hx
    exact ⟨k, hk, Subtype.ext (congrArg Subtype.val hxk : x.val ^ k = 1)⟩
  have hΛ_ker : Λ ≤ Γ.racgParityHom.ker := le_trans inf_le_left hker₀
  have hΛ_r : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g :=
    fun g hg hg1 ↦ hr₀ g ((inf_le_left : Λ ≤ Λ₀) hg) hg1
  have hΛ_cd_H : Rep.HasCohomologicalDimensionLE ℤ H n :=
    Rep.hasCohomologicalDimensionLE_iff.mpr hHcd
  have hΛ_cd : Rep.HasCohomologicalDimensionLE ℤ Λ n :=
    hasCohomologicalDimensionLE_of_le (le_trans inf_le_right H.normalCore_le) hΛ_cd_H
  have hcd_eq : Rep.cohomologicalDimension ℤ Λ = ((n + 1 : ℕ) : ℕ∞) :=
    Γ.cohomologicalDimension_davisQuotient_eq hn hSig hcompl hCl
      hΛ_norm hΛ_tf hΛ_ker hΛ_r
  have hcd_le : Rep.cohomologicalDimension ℤ Λ ≤ (n : ℕ∞) :=
    (Rep.cohomologicalDimension_le_nat_iff n).mpr hΛ_cd
  rw [hcd_eq] at hcd_le
  have hnat : n + 1 ≤ n := Nat.cast_le.mp hcd_le
  omega

/-- **Combined quotient existence and exact dimension theorem**:
for any finite graph `Γ : SimpleGraph V` satisfying the Davis VCD hypotheses at degree `n ≥ 1`
and any radius bound `r ≥ 2 * Nat.card V`, there exists a torsion-free finite-index normal
subgroup `Λ ≤ W(Γ)` inside `Γ.racgParityHom.ker` avoiding nontrivial elements of length `≤ r`
such that `cd_ℤ(Λ) = n + 1`, `HasCohomDimLE |(D_Γ / Λ)| (n + 1)`, and
`Hⁿ⁺¹(|D_Γ / Λ|; ℤ) ≠ 0`. -/
theorem exists_quotient_cohomologicalDimension_eq_and_not_isZero_int
    {V : Type} [Finite V] (Γ : SimpleGraph V) {n : ℕ} (hn : 1 ≤ n)
    (hSig : (TopCat.of Γ.cliqueComplex.Realization).HasCohomDimLE n)
    (hcompl : ∀ σ ∈ Γ.cliqueComplex, σ.Nonempty →
      (TopCat.of { y : Γ.cliqueComplex.Realization |
        ¬ ((y.val.support : Set V) ⊆ σ) }).HasCohomDimLE n)
    (hCl : ¬ Limits.IsZero ((TopCat.of Γ.cliqueComplex.Realization).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n))
    (r : ℕ) (hr_ge : 2 * Nat.card V ≤ r) :
    ∃ (Λ : Subgroup Γ.RightAngledCoxeterGroup)
      (hnorm : Λ.Normal) (_ : Λ.FiniteIndex) (htf : IsMulTorsionFree Λ)
      (hr : ∀ g ∈ Λ, g ≠ 1 → r < Γ.rightAngledCoxeterSystem.length g),
      Rep.cohomologicalDimension ℤ Λ = ((n + 1 : ℕ) : ℕ∞) ∧
      (TopCat.of (Γ.davisQuotientCubeComplex hnorm htf (fun g hg hg1 ↦
        lt_of_le_of_lt hr_ge (hr g hg hg1))).barycentricSubdivision.Realization).HasCohomDimLE
          (n + 1) ∧
      ¬ Limits.IsZero ((TopCat.of (Γ.davisQuotientCubeComplex hnorm htf (fun g hg hg1 ↦
        lt_of_le_of_lt hr_ge (hr g hg hg1))).barycentricSubdivision.Realization
          ).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (n + 1)) := by
  obtain ⟨Λ, hnorm, hfin, htf, hker, hr⟩ :=
    Γ.exists_torsionFree_quotient_subgroup_parity_length_gt r
  have hr2 : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g :=
    fun g hg hg1 ↦ lt_of_le_of_lt hr_ge (hr g hg hg1)
  have hcd_eq : Rep.cohomologicalDimension ℤ Λ = ((n + 1 : ℕ) : ℕ∞) :=
    Γ.cohomologicalDimension_davisQuotient_eq hn hSig hcompl hCl hnorm htf hker hr2
  have hcd_le : Rep.HasCohomologicalDimensionLE ℤ Λ (n + 1) :=
    Γ.hasCohomologicalDimensionLE_davisQuotient hSig hcompl hnorm htf hr2
  have hdim := Γ.hasCohomDimLE_davisQuotientCubeComplex_of_hasCohomologicalDimensionLE
    hnorm htf hr2 hcd_le
  have hq_nz : ¬ Limits.IsZero ((TopCat.of (Γ.DavisQuotientSpace Λ)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (n + 1)) :=
    Γ.not_isZero_singularCohomology_davisQuotient_int hnorm htf hker hr2 hn hCl
  let e : (Γ.davisQuotientCubeComplex hnorm htf hr2).barycentricSubdivision.Realization ≃ₜ
      Γ.DavisQuotientSpace Λ :=
    Γ.davisQuotientCubeComplexBarycentricSubdivisionHomeo hnorm htf hr2
  let iso := (TauCeti.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ ℤ) (n + 1)).mapIso (TopCat.isoOfHomeo (X := TopCat.of _)
      (Y := TopCat.of (Γ.DavisQuotientSpace Λ)) e).op
  exact ⟨Λ, hnorm, hfin, htf, hr, hcd_eq, hdim, fun hz ↦ hq_nz (hz.of_iso iso)⟩

private lemma hasCohomDimLE_zero_of_finite_discrete {S : Type} [Finite S]
    [TopologicalSpace S] [DiscreteTopology S] :
    (TopCat.of S).HasCohomDimLE 0 := by
  let : LinearOrder S := IsWellOrder.linearOrder WellOrderingRel
  let K : _root_.AbstractSimplicialComplex S := ⊥
  let : Topology.CWComplex (Set.univ : Set K.Realization) :=
    AbstractSimplicialComplex.realizationCWComplex K
  have : Finite (SetLike.Face K) := Subtype.finite
  let : Topology.RelCWComplex.Finite (Set.univ : Set K.Realization) :=
    AbstractSimplicialComplex.finite_realizationCWComplex K
  let eHomeo : K.Realization ≃ₜ S := _root_.AbstractSimplicialComplex.realizationBotHomeomorph
  refine (TopCat.HasCohomDimLE.homeomorph_iff eHomeo).mp ?_
  rw [TopCat.hasCohomDimLE_iff_isZero]
  intro k hk
  have : IsEmpty (Topology.RelCWComplex.cell (Set.univ : Set K.Realization) k) := by
    refine ⟨fun c ↦ ?_⟩
    let c' : _root_.AbstractSimplicialComplex.RealizationCell K k :=
      (_root_.AbstractSimplicialComplex.realizationCellEquiv K k) c
    have hc_mem : c'.val.val ∈ K := c'.val.property
    rw [TauCeti.AbstractSimplicialComplex.mem_bot] at hc_mem
    obtain ⟨v, hv⟩ := hc_mem
    have hcard := congrArg Finset.card hv
    rw [Finset.card_singleton, c'.property] at hcard
    omega
  let CC := TauCeti.cellularChainComplex (Set.univ : Set K.Realization) (ModuleCat.of ℤ ℤ)
  let YC := CC.linearYonedaObj ℤ (ModuleCat.of ℤ (ULift.{0} ℤ))
  have hZeroX : Limits.IsZero (CC.X k) := by
    rw [TauCeti.cellularChainComplex_X]
    exact TauCeti.isZero_cellularChainGroup (Set.univ : Set K.Realization) k (ModuleCat.of ℤ ℤ)
  have hZeroYC : Limits.IsZero (YC.X k) := by
    refine (Limits.IsZero.iff_id_eq_zero _).2 ?_
    ext f
    exact hZeroX.eq_of_src _ _
  have : Subsingleton (YC.X k) := ModuleCat.subsingleton_of_isZero hZeroYC
  have : Subsingleton (YC.cycles k) := (YC.moduleCat_iCycles_injective k).subsingleton
  have : Subsingleton (YC.homology k) :=
    (YC.moduleCat_homologyπ_surjective k).subsingleton
  have hZeroH : Limits.IsZero (YC.homology k) :=
    ModuleCat.isZero_of_subsingleton _
  let isoCell := TauCeti.cellularSingularCohomologyIso (Set.univ : Set K.Realization) ℤ
    (ModuleCat.of ℤ (ULift.{0} ℤ)) k
  have hZeroPair : Limits.IsZero
      ((TauCeti.complexBasePair (Set.univ : Set K.Realization)).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) k) :=
    hZeroH.of_iso isoCell.symm
  have hbase : (Topology.RelCWComplex.skeletonLT (Set.univ : Set K.Realization) (D := ∅)
      (0 : ℕ∞) : Set K.Realization) = (∅ : Set K.Realization) :=
    Topology.CWComplex.skeletonLT_zero_eq_empty (C := (Set.univ : Set K.Realization))
  let fPair : TauCeti.complexBasePair (Set.univ : Set K.Realization) ⟶
      TopPair.ofSubset (X := TopCat.of K.Realization) (∅ : Set K.Realization) :=
    TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ x.val, continuous_subtypeVal⟩)
      (TopCat.ofHom ⟨fun x ↦ ⟨x.val, hbase.subset x.property⟩, continuous_subtypeVal.subtype_mk _⟩)
      (by ext; rfl)
  let gPair : TopPair.ofSubset (X := TopCat.of K.Realization) (∅ : Set K.Realization) ⟶
      TauCeti.complexBasePair (Set.univ : Set K.Realization) :=
    TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ ⟨x, Set.mem_univ _⟩, continuous_id.subtype_mk _⟩)
      (TopCat.ofHom ⟨fun x ↦ ⟨x.val, hbase.symm.subset x.property⟩,
          continuous_subtypeVal.subtype_mk _⟩)
      (by ext; rfl)
  let ePair : TauCeti.complexBasePair (Set.univ : Set K.Realization) ≅
      TopPair.ofSubset (X := TopCat.of K.Realization) (∅ : Set K.Realization) :=
    ⟨fPair, gPair, by ext : 1 <;> ext <;> rfl, by ext : 1 <;> ext <;> rfl⟩
  let isoPair := (TopPair.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ (ULift.{0} ℤ)) k).mapIso ePair.op
  have : IsEmpty (TopPair.ofSubset (X := TopCat.of K.Realization) (∅ : Set K.Realization)).snd :=
    Subtype.isEmpty_false
  let isoEmpty := asIso (TopPair.singularCohomologyπ (TopPair.ofSubset
    (X := TopCat.of K.Realization) (∅ : Set K.Realization)) (ModuleCat.of ℤ ℤ) ℤ
    (ModuleCat.of ℤ (ULift.{0} ℤ)) k)
  let eL : ULift.{0} ℤ ≃ₗ[ℤ] ℤ :=
    { toFun := ULift.down, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := ULift.up, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let isoCoeff := (TopCat.of K.Realization).singularCohomologyChainCoefficientIso ℤ
    (ModuleCat.of ℤ (ULift.{0} ℤ)) eL.toModuleIso k
  exact ((hZeroPair.of_iso isoPair).of_iso isoEmpty.symm).of_iso isoCoeff.symm

private lemma hasCohomDimLE_metricSphere_cycleGraph_five
    (σ : Finset (Fin 5)) :
    (TopCat.of ((cycleGraph 5).cliqueComplex.metricSphere σ)).HasCohomDimLE 0 := by
  let K := (cycleGraph 5).cliqueComplex
  have hle2 : ∀ τ ∈ K, τ.card ≤ 2 := fun τ hτ ↦ by
    have hτ' : τ ∈ (cycleGraph 5).cliqueComplex := hτ
    rw [SimpleGraph.mem_cliqueComplex_iff] at hτ'
    by_contra hlt
    have h3 : 3 ≤ τ.card := Nat.lt_of_not_ge hlt
    obtain ⟨s, hs, hs3⟩ := Finset.exists_subset_card_eq h3
    have hpair : (s : Set (Fin 5)).Pairwise (cycleGraph 5).Adj :=
      hτ'.2.subset (by exact_mod_cast hs)
    have : ∀ s : Finset (Fin 5), s.card = 3 →
        ¬ (s : Set (Fin 5)).Pairwise (cycleGraph 5).Adj := by decide
    exact this s hs3 hpair
  have hfin : Finite (K.metricSphere σ) := by
    let f : K.metricSphere σ → { s : Finset (Fin 5) // s.card = 2 } := fun y ↦ by
      have hsum : ∑ v ∈ σ, y.val.val.val v = (1 / 2 : ℝ) := y.property
      have hmem : y.val.val.val.support ∈ K := (K.combBall_le σ) y.val.property
      have hcard_le : y.val.val.val.support.card ≤ 2 := hle2 _ hmem
      have hcard_ge : 2 ≤ y.val.val.val.support.card := by
        by_contra hlt
        have htot : ∑ v ∈ y.val.val.val.support, y.val.val.val v = 1 :=
          _root_.AbstractSimplicialComplex.Realization.sum_eq_one ⊤ y.val.val
        have h1 : y.val.val.val.support.card = 1 := by
          have : 0 < y.val.val.val.support.card := by
            by_contra h0
            rw [Nat.not_lt, Nat.le_zero, Finset.card_eq_zero] at h0
            simp [h0] at htot
          omega
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        have hyu : y.val.val.val u = 1 := by
          rw [← Finset.sum_singleton (f := fun v ↦ y.val.val.val v) u, ← hu]; exact htot
        have hsum_u : ∑ v ∈ σ, y.val.val.val v = if u ∈ σ then 1 else 0 := by
          rw [← Finset.sum_inter_add_sum_sdiff σ y.val.val.val.support]
          have hd : ∑ v ∈ σ \ y.val.val.val.support, y.val.val.val v = 0 :=
            Finset.sum_eq_zero fun v hv ↦
              Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hv).2
          rw [hd, add_zero, hu]
          by_cases huσ : u ∈ σ <;> simp [huσ, hyu]
        rw [hsum_u] at hsum
        split_ifs at hsum <;> norm_num at hsum
      exact ⟨y.val.val.val.support, le_antisymm hcard_le hcard_ge⟩
    refine Finite.of_injective f fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ hfeq ↦ by
      apply _root_.AbstractSimplicialComplex.metricSphere_ext
      have hsup : y₁.val.val.support = y₂.val.val.support := congrArg Subtype.val hfeq
      have hcard2 : y₂.val.val.support.card = 2 := (f ⟨y₂, hy₂⟩).property
      obtain ⟨u, v, huv, hsup1⟩ := Finset.card_eq_two.mp (hsup ▸ hcard2)
      have hsum_eq : ∀ y : (K.combBall σ).Realization, ∑ w ∈ σ, y.val.val w =
          ∑ w ∈ y.val.val.support, (if w ∈ σ then y.val.val w else 0) := fun y ↦ by
        rw [← Finset.sum_inter_add_sum_sdiff σ y.val.val.support]
        have hd : ∑ w ∈ σ \ y.val.val.support, y.val.val w = 0 :=
          Finset.sum_eq_zero fun w hw ↦
            Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hw).2
        rw [hd, add_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
      have hs1 : ∑ w ∈ y₁.val.val.support, (if w ∈ σ then y₁.val.val w else 0) = 1 / 2 :=
        (hsum_eq y₁).symm.trans hy₁
      have hs2 : ∑ w ∈ y₂.val.val.support, (if w ∈ σ then y₂.val.val w else 0) = 1 / 2 :=
        (hsum_eq y₂).symm.trans hy₂
      rw [hsup1, Finset.sum_pair huv] at hs1
      rw [← hsup, hsup1, Finset.sum_pair huv] at hs2
      have htot1 : y₁.val.val u + y₁.val.val v = 1 := by
        have hsum1 : ∑ w ∈ y₁.val.val.support, y₁.val.val w = 1 :=
          _root_.AbstractSimplicialComplex.Realization.sum_eq_one ⊤ y₁.val
        rwa [hsup1, Finset.sum_pair huv] at hsum1
      have htot2 : y₂.val.val u + y₂.val.val v = 1 := by
        have hsum2 : ∑ w ∈ y₂.val.val.support, y₂.val.val w = 1 :=
          _root_.AbstractSimplicialComplex.Realization.sum_eq_one ⊤ y₂.val
        rwa [← hsup, hsup1, Finset.sum_pair huv] at hsum2
      intro x
      by_cases hx_sup : x ∈ y₂.val.val.support
      · rw [← hsup, hsup1] at hx_sup
        rcases Finset.mem_insert.mp hx_sup with rfl | hx_v
        · by_cases huσ : x ∈ σ <;> by_cases hvσ : v ∈ σ
          · simp [huσ, hvσ] at hs1; linarith
          · simp [huσ, hvσ] at hs1 hs2; linarith
          · simp [huσ, hvσ] at hs1 hs2; linarith
          · simp [huσ, hvσ] at hs1
        · rw [Finset.mem_singleton.mp hx_v]
          by_cases huσ : u ∈ σ <;> by_cases hvσ : v ∈ σ
          · simp [huσ, hvσ] at hs1; linarith
          · simp [huσ, hvσ] at hs1 hs2; linarith
          · simp [huσ, hvσ] at hs1 hs2; linarith
          · simp [huσ, hvσ] at hs1
      · have hx1 : x ∉ y₁.val.val.support := hsup ▸ hx_sup
        rw [Finsupp.notMem_support_iff.mp hx1, Finsupp.notMem_support_iff.mp hx_sup]
  have : DiscreteTopology (K.metricSphere σ) := inferInstance
  exact hasCohomDimLE_zero_of_finite_discrete

/-- Positive witness: `W(C₅)` has virtual integral cohomological dimension `2` (`n + 1` with
`n = 1`), and negative sharpness witness: `W(⊥_{Fin 2}) ≅ C₂ * C₂` (virtually `ℤ`) does not have
virtual cohomological dimension `2`. -/
theorem witness_virtualCohomologicalDimension_cycleGraph_five :
    TauCeti.TateCohomology.virtualCohomologicalDimension ℤ
        (cycleGraph 5).RightAngledCoxeterGroup = (2 : ℕ∞) ∧
      TauCeti.TateCohomology.virtualCohomologicalDimension ℤ
        (⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup ≠ (2 : ℕ∞) := by
  let e5 : Fin 5 ≃ ZMod 5 :=
    { toFun := fun i ↦ (i.val : ZMod 5), invFun := fun i ↦ ⟨i.val, ZMod.val_lt i⟩,
      left_inv := fun i ↦ Fin.ext (by simp [ZMod.val_natCast_of_lt i.isLt]),
      right_inv := fun i ↦ by simp }
  have hc5_iff : ∀ S : Finset (Fin 5), S ∈ (cycleGraph 5).cliqueComplex ↔
      (∃ i : ZMod 5, S = {⟨i.val, ZMod.val_lt i⟩}) ∨
        (∃ i : ZMod 5, S = {⟨i.val, ZMod.val_lt i⟩, ⟨(i + 1).val, ZMod.val_lt (i + 1)⟩}) := by
    intro S
    rw [SimpleGraph.mem_cliqueComplex_iff]
    change (S.Nonempty ∧ ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a ≠ b → (cycleGraph 5).Adj a b) ↔ _
    revert S
    decide
  let eqvOrder : { S : Finset (Fin 5) // S ∈ (cycleGraph 5).cliqueComplex } ≃o
      { σ : Finset (ZMod 5) // σ ∈ AbstractCubeComplex.cycleCubeComplex 5 } :=
    { toFun := fun S ↦ ⟨S.val.image e5, by
        rw [AbstractCubeComplex.mem_cycleCubeComplex_iff]
        rcases (hc5_iff S.val).mp S.property with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact .inl ⟨i, by rw [hi, Finset.image_singleton]; simp [e5]⟩
        · exact .inr ⟨i, by rw [hi]; simp [e5]⟩⟩
      invFun := fun σ ↦ ⟨σ.val.image e5.symm, by
        rw [hc5_iff]
        rcases (AbstractCubeComplex.mem_cycleCubeComplex_iff.mp σ.property) with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact .inl ⟨i, by rw [hi, Finset.image_singleton]; rfl⟩
        · exact .inr ⟨i, by rw [hi]; simp [e5]⟩⟩
      left_inv := fun S ↦ Subtype.ext (by simp [Finset.image_image])
      right_inv := fun σ ↦ Subtype.ext (by simp [Finset.image_image])
      map_rel_iff' := fun {S₁ S₂} ↦ by
        change S₁.val.image e5 ⊆ S₂.val.image e5 ↔ S₁.val ⊆ S₂.val
        exact ⟨fun h x hx ↦ by
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hx))
          exact (e5.injective hyx) ▸ hy, Finset.image_subset_image⟩ }
  let e_sd : ((cycleGraph 5).cliqueComplex).Realization ≃ₜ
      (AbstractCubeComplex.cycleCubeComplex 5).barycentricSubdivision.Realization :=
    (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph
      (cycleGraph 5).cliqueComplex).symm.trans
      (realizationHomeomorphOfSimplicialEquiv (orderComplexSimplicialEquiv eqvOrder))
  have hSig : (TopCat.of (cycleGraph 5).cliqueComplex.Realization).HasCohomDimLE 1 :=
    (TopCat.HasCohomDimLE.homeomorph_iff e_sd).mpr
      (AbstractCubeComplex.cycleCubeComplex.barycentricSubdivision_hasCohomDimLE_one
        (k := 5) (by decide))
  have hcompl : ∀ σ ∈ (cycleGraph 5).cliqueComplex, σ.Nonempty →
      (TopCat.of { y : (cycleGraph 5).cliqueComplex.Realization |
        ¬ ((y.val.support : Set (Fin 5)) ⊆ σ) }).HasCohomDimLE 1 := fun σ hσ hne ↦
    AbstractSimplicialComplex.hasCohomDimLE_compl_simplex_of_hasCohomDimLE_metricSphere
      (cycleGraph 5).cliqueComplex hσ hne hSig
      (hasCohomDimLE_metricSphere_cycleGraph_five σ)
  have hCl : ¬ Limits.IsZero
      ((TopCat.of (cycleGraph 5).cliqueComplex.Realization).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1) := by
    let iso := (TauCeti.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ℤ) 1).mapIso (TopCat.isoOfHomeo (X := TopCat.of _)
        (Y := TopCat.of
          (AbstractCubeComplex.cycleCubeComplex 5).barycentricSubdivision.Realization)
        e_sd).op
    exact fun h0 ↦ (AbstractCubeComplex.cycleCubeComplex.not_isZero_singularCohomology_one_int
      (k := 5) (by decide)) (h0.of_iso iso)
  refine ⟨(cycleGraph 5).virtualCohomologicalDimension_racg_eq le_rfl hSig hcompl hCl, ?_⟩
  intro hvcd2
  have hle : TauCeti.TateCohomology.virtualCohomologicalDimension ℤ
      (⊥ : SimpleGraph (Fin 2)).RightAngledCoxeterGroup ≤ (1 : ℕ∞) := by
    refine (TauCeti.TateCohomology.virtualCohomologicalDimension_le_nat_iff ℤ _ 1).mpr ?_
    obtain ⟨Λ, hnorm, hfin, htf, hr⟩ :=
      (⊥ : SimpleGraph (Fin 2)).exists_torsionFree_quotient_subgroup_length_gt 10
    have hr2 : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card (Fin 2) <
        (⊥ : SimpleGraph (Fin 2)).rightAngledCoxeterSystem.length g :=
      fun g hg hg1 ↦ lt_of_le_of_lt (by simp) (hr g hg hg1)
    have hbot : (⊥ : SimpleGraph (Fin 2)).cliqueComplex = ⊥ := by
      rw [_root_.AbstractSimplicialComplex.eq_bot_iff_surjective_singleton]
      rintro ⟨S, hS⟩
      obtain ⟨hSne, hScl⟩ := SimpleGraph.mem_cliqueComplex_iff.mp hS
      have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        by_contra hne; exact absurd (hScl ha hb hne) (by simp)
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hSne))
      exact ⟨v, Subtype.ext hv.symm⟩
    have hSig0 :
        (TopCat.of (⊥ : SimpleGraph (Fin 2)).cliqueComplex.Realization).HasCohomDimLE 0 := by
      rw [hbot]
      have eBot : (_root_.AbstractSimplicialComplex.Realization
          (⊥ : _root_.AbstractSimplicialComplex (Fin 2))) ≃ₜ Fin 2 :=
        _root_.AbstractSimplicialComplex.realizationBotHomeomorph
      exact (TopCat.HasCohomDimLE.homeomorph_iff eBot).mpr
        (hasCohomDimLE_zero_of_finite_discrete (S := Fin 2))
    have hcompl0 : ∀ σ ∈ (⊥ : SimpleGraph (Fin 2)).cliqueComplex, σ.Nonempty →
        (TopCat.of { y : (⊥ : SimpleGraph (Fin 2)).cliqueComplex.Realization |
          ¬ ((y.val.support : Set (Fin 2)) ⊆ σ) }).HasCohomDimLE 0 := by
      intro σ hσ hne
      refine AbstractSimplicialComplex.hasCohomDimLE_compl_simplex_of_hasCohomDimLE_metricSphere
        _ hσ hne hSig0 ?_
      have : IsEmpty ((⊥ : SimpleGraph (Fin 2)).cliqueComplex.metricSphere σ) := by
        refine ⟨fun ⟨y, hy⟩ ↦ ?_⟩
        have hmem : y.val.val.support ∈ (⊥ : _root_.AbstractSimplicialComplex (Fin 2)) :=
          hbot ▸ ((⊥ : SimpleGraph (Fin 2)).cliqueComplex.combBall_le σ) y.property
        rw [TauCeti.AbstractSimplicialComplex.mem_bot] at hmem
        obtain ⟨u, hu⟩ := hmem
        have hyu : y.val.val u = 1 := by
          rw [← Finset.sum_singleton (f := fun v ↦ y.val.val v) u, ← hu]
          exact _root_.AbstractSimplicialComplex.Realization.sum_eq_one ⊤ y.val
        have hsum_u : ∑ v ∈ σ, y.val.val v = if u ∈ σ then 1 else 0 := by
          rw [← Finset.sum_inter_add_sum_sdiff σ y.val.val.support]
          have hd : ∑ v ∈ σ \ y.val.val.support, y.val.val v = 0 :=
            Finset.sum_eq_zero fun v hv ↦
              Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hv).2
          rw [hd, add_zero, hu]
          by_cases huσ : u ∈ σ <;> simp [huσ, hyu]
        have heq := hy
        change ∑ v ∈ σ, y.val.val v = 1 / 2 at heq
        rw [hsum_u] at heq
        split_ifs at heq <;> norm_num at heq
      exact TopCat.hasCohomDimLE_of_isEmpty _
    have hcd1 := (⊥ : SimpleGraph (Fin 2)).hasCohomologicalDimensionLE_davisQuotient
      hSig0 hcompl0 hnorm htf hr2
    exact ⟨Λ, hfin, Rep.hasCohomologicalDimensionLE_iff.mp hcd1⟩
  rw [hvcd2] at hle
  exact absurd (Nat.cast_le.mp hle) (by decide)

end DavisVcdExact

end SimpleGraph

end
