module

public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisVcd.CoveringCompactSupport
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisVcd.DavisCompactSupport
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisQuotientCovering
public import PaperLib.GroupTheory.FarrellCohomology.FarrellTate
public import
  PaperLib.RepresentationTheory.Homological.RelativeProjectivity.CohomologicalDimension

import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicTopology.Cellular.Resolution
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic

/-!
# Dimension Shifting and Virtual Cohomological Dimension Upper Bound

For a finite CW complex `B` with a contractible regular `G`-covering `p : E → B`, this module
transfers vanishing of `H^i_c(E; R) ≅ H^i(G; R[G])` first to arbitrary free representations
`R[G]^{(α)}` (`isZero_groupCohomology_free_of_unit`), and then by downward dimension shifting from
the CW cell-dimension bound to arbitrary representations `A : Rep R G`
(`hasCohomologicalDimensionLE_of_compactSupport_vanishing`).

Specializing to the Davis complex covering `|D_Γ| ⟶ |D_Γ / Λ|` yields the upper bound
`cd_ℤ(Λ) ≤ n + 1` and `vcd_ℤ(W(Γ)) ≤ n + 1` whenever `|Σ|` and all nonempty simplex
complements `|Σ| \ |σ|` have integral cohomological dimension `≤ n`.

## Main results

- `IsQuotientCoveringMap.isZero_groupCohomology_free_of_unit`: vanishing of `H^i(G; R[G])`
  implies vanishing of `H^i(G; R[G]^{(α)})` for every index type `α`.
- `IsQuotientCoveringMap.hasCohomologicalDimensionLE_of_compactSupport_vanishing`: vanishing of
  `H^i_c(E; R)` for `i > d` implies `Rep.HasCohomologicalDimensionLE R G d`.
- `SimpleGraph.hasCohomologicalDimensionLE_davisQuotient` and
  `SimpleGraph.virtualCohomologicalDimension_racg_le`: upper bounds `cd_ℤ(Λ) ≤ n + 1` and
  `vcd_ℤ(W(Γ)) ≤ n + 1`.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex TauCeti

universe w

namespace IsQuotientCoveringMap

section FreeTransfer

variable {R G : Type w} [CommRing R] [Group G]

private def freeCoordProj {α : Type w} [DecidableEq α] (a : α) :
    Rep.free R G α ⟶ Rep.free R G Unit :=
  Rep.freeLift R G (Rep.free R G Unit) fun x ↦
    if x = a then Finsupp.single () (1 : MonoidAlgebra R G) else 0

private def freeCoordIncl {α : Type w} (a : α) :
    Rep.free R G Unit ⟶ Rep.free R G α :=
  Rep.freeLift R G (Rep.free R G α) fun _ ↦ Finsupp.single a (1 : MonoidAlgebra R G)

private lemma freeCoordProj_single_single {α : Type w} [DecidableEq α] (a x : α) (g : G) :
    (freeCoordProj (R := R) (G := G) a).hom (Finsupp.single x (MonoidAlgebra.single g (1 : R))) =
      if x = a then Finsupp.single () (MonoidAlgebra.single g (1 : R)) else 0 := by
  rw [freeCoordProj, Rep.hom_ofHom, Representation.freeLift_single_single, one_smul]
  split_ifs with h
  · rw [Rep.of_ρ, MonoidAlgebra.one_def, Representation.free_single_single, mul_one]
  · simp only [map_zero]

private lemma freeCoordIncl_single_single {α : Type w} (a : α) (g : G) :
    (freeCoordIncl (R := R) (G := G) a).hom (Finsupp.single () (MonoidAlgebra.single g (1 : R))) =
      Finsupp.single a (MonoidAlgebra.single g (1 : R)) := by
  rw [freeCoordIncl, Rep.hom_ofHom, Representation.freeLift_single_single, one_smul,
    Rep.of_ρ, MonoidAlgebra.one_def, Representation.free_single_single, mul_one]

private lemma sum_freeCoordIncl_proj_single {α : Type w} [DecidableEq α] (S : Finset α)
    {y : Rep.free R G α} (hy : y.support ⊆ S) :
    (∑ a ∈ S, (freeCoordIncl (R := R) (G := G) a).hom
      ((freeCoordProj (R := R) (G := G) a).hom y)) = y := by
  induction y using Finsupp.induction with
  | zero => simp
  | single_add x m f hx hm ih =>
    have hx_mem : x ∈ S := by
      apply hy
      rw [Finsupp.support_single_add hx hm]
      simp
    have hf_sub : f.support ⊆ S := by
      intro z hz
      apply hy
      rw [Finsupp.support_single_add hx hm]
      exact Finset.mem_cons_of_mem hz
    have hsum_single :
        (∑ a ∈ S, (freeCoordIncl (R := R) (G := G) a).hom
          ((freeCoordProj (R := R) (G := G) a).hom (Finsupp.single x m))) =
          Finsupp.single x m := by
      clear hx hm ih hy hf_sub f
      induction m using MonoidAlgebra.induction_on with
      | of g =>
        change (∑ a ∈ S, (freeCoordIncl (R := R) (G := G) a).hom
            ((freeCoordProj (R := R) (G := G) a).hom
              (Finsupp.single x (MonoidAlgebra.single g (1 : R))))) =
            Finsupp.single x (MonoidAlgebra.single g (1 : R))
        have hstep : ∀ a ∈ S,
            (freeCoordIncl (R := R) (G := G) a).hom
              ((freeCoordProj (R := R) (G := G) a).hom
                (Finsupp.single x (MonoidAlgebra.single g (1 : R)))) =
              if x = a then Finsupp.single a (MonoidAlgebra.single g (1 : R)) else 0 := by
          intro a _
          rw [freeCoordProj_single_single]
          split_ifs
          · exact freeCoordIncl_single_single a g
          · simp
        rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq S x]
        simp [hx_mem]
      | add m₁ m₂ ih₁ ih₂ =>
        simp only [Finsupp.single_add, map_add, Finset.sum_add_distrib, ih₁, ih₂]
      | smul r m₁ ih_m =>
        simp only [← Finsupp.smul_single, map_smul, ← Finset.smul_sum, ih_m]
    simp only [map_add, Finset.sum_add_distrib]
    rw [hsum_single, ih hf_sub]

end FreeTransfer

section CWQuotientDimension

variable {E B : Type w} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
  {G : Type w} [Group G] [MulAction G E] (hG : IsQuotientCoveringMap p G)
  [T2Space B] [CWComplex (@Set.univ B)] [RelCWComplex.Finite (@Set.univ B)]
  (R : Type w) [CommRing R] [ContractibleSpace E]

include hG

/-- **Vanishing transfers from `R[G]` to arbitrary free modules `R[G]^{(α)}`**:
for a finite T2 CW complex `B` with a contractible regular `G`-covering `p : E → B`, if
`H^i(G; R[G]) = 0`, then `H^i(G; R[G]^{(α)}) = 0` for every index type `α`. -/
theorem isZero_groupCohomology_free_of_unit (i : ℕ)
    (hunit : IsZero (groupCohomology (Rep.free R G Unit) i)) (α : Type w) :
    IsZero (groupCohomology (Rep.free R G α) i) := by
  classical
  have : T2Space E := hG.isCoveringMap.t2Space
  have : ContractibleSpace (p ⁻¹' (univ : Set B)) :=
    ((Homeomorph.setCongr (Set.preimage_univ (f := p))).trans
      (Homeomorph.Set.univ E)).contractibleSpace
  let P := TauCeti.cellularResolution (univ : Set B) hG R
  let C := cellularChainComplexRep (univ : Set B) hG R
  have hP : P.complex = C := TauCeti.cellularResolution_complex (univ : Set B) hG R
  let e1 : (P.complex.linearYonedaObj R (Rep.free R G Unit)).homology i ≅
      ((C.linearYonedaObj R (Rep.free R G Unit)).homology i) :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℕ) i).mapIso
      (eqToIso (congrArg (fun X ↦ X.linearYonedaObj R (Rep.free R G Unit)) hP))
  have hK1 : IsZero ((C.linearYonedaObj R (Rep.free R G Unit)).homology i) :=
    hunit.of_iso ((groupCohomologyIso (Rep.free R G Unit) i P) ≪≫ e1).symm
  let eA : groupCohomology (Rep.free R G α) i ≅
      (C.linearYonedaObj R (Rep.free R G α)).homology i :=
    (groupCohomologyIso (Rep.free R G α) i P) ≪≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{w} R) (ComplexShape.up ℕ) i).mapIso
        (eqToIso (congrArg (fun X ↦ X.linearYonedaObj R (Rep.free R G α)) hP))
  refine IsZero.of_iso ?_ eA
  let K := C.linearYonedaObj R (Rep.free R G α)
  let K1 := C.linearYonedaObj R (Rep.free R G Unit)
  have hzero : ∀ z : K.homology i, z = 0 := by
    intro z
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance z
    let Φ : C.X i ⟶ Rep.free R G α := K.iCycles i c
    let : CWComplex (p ⁻¹' (univ : Set B)) := cwComplexPreimage (univ : Set B) hG.isCoveringMap
    choose s hs using fun b : cell (@Set.univ B) i ↦
      exists_cellPreimageEquiv_fst_eq (univ : Set B) hG.isCoveringMap hG.surjective (n := i) b
    let e := cellularChainRepIsoFree (univ : Set B) hG R s hs
    let Φ0 : Rep.of (cellularChainRepresentation (univ : Set B) hG R i) ⟶ Rep.free R G α :=
      eqToHom (cellularChainComplexRep_X (univ : Set B) hG R i).symm ≫ Φ
    have : _root_.Finite (cell (@Set.univ B) i) := RelCWComplex.FiniteType.finite_cell i
    let : Fintype (cell (@Set.univ B) i) := Fintype.ofFinite _
    let S : Finset α :=
      Finset.univ.biUnion fun b ↦ (Φ0.hom (cellularChainBasis (p ⁻¹' univ) R i (s b))).support
    have hΦ0_eq : Φ0 = ∑ a ∈ S, Φ0 ≫ freeCoordProj a ≫ freeCoordIncl a := by
      rw [← cancel_epi e.inv]
      refine Rep.free_ext R G (Rep.free R G α) _ _ fun b ↦ ?_
      have hb_inv : e.inv.hom (Finsupp.single b (MonoidAlgebra.single 1 1)) =
          cellularChainBasis (p ⁻¹' univ) R i (s b) := by
        simpa [one_smul] using cellularChainRepIsoFree_inv_hom_single (univ : Set B) hG R s hs b 1
      have hsupp : (Φ0.hom (cellularChainBasis (p ⁻¹' univ) R i (s b))).support ⊆ S :=
        fun _ ha ↦ Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, ha⟩
      have hsum := sum_freeCoordIncl_proj_single S hsupp
      let evalB : (Rep.of (cellularChainRepresentation (univ : Set B) hG R i) ⟶
          Rep.free R G α) →+ (Rep.free R G α) :=
        { toFun := fun f ↦ f.hom (cellularChainBasis (p ⁻¹' univ) R i (s b))
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      conv_lhs => rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, hb_inv]
      conv_rhs => rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, hb_inv]
      change Φ0.hom (cellularChainBasis (p ⁻¹' univ) R i (s b)) =
        evalB (∑ a ∈ S, Φ0 ≫ freeCoordProj a ≫ freeCoordIncl a)
      rw [map_sum]
      exact hsum.symm
    have hΦ_eq : Φ = ∑ a ∈ S, Φ ≫ freeCoordProj a ≫ freeCoordIncl a := by
      have hcomp := congrArg (eqToHom (cellularChainComplexRep_X (univ : Set B) hG R i) ≫ ·)
        hΦ0_eq
      rw [Preadditive.comp_sum] at hcomp
      simpa only [Φ0, ← Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp] using hcomp
    cases i with
    | zero =>
      have hΦ_zero : Φ = 0 := by
        rw [hΦ_eq]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        let c_a : K1.cycles 0 := HomologicalComplex.cyclesMap
          (C.linearYonedaObjMap R (freeCoordProj a)) 0 c
        have hπ_zero : K1.homologyπ 0 c_a = 0 :=
          (ModuleCat.isZero_iff_subsingleton.1 hK1).elim _ _
        have hrel : ¬ (ComplexShape.up ℕ).Rel ((ComplexShape.up ℕ).prev 0) 0 := by
          simp
        have hc_zero := K1.moduleCat_eq_zero_of_homologyπ_eq_zero hrel c_a hπ_zero
        have hi_zero : Φ ≫ freeCoordProj a = 0 := by
          have := congrArg (K1.iCycles 0) hc_zero
          rw [map_zero] at this
          have hci := ChainComplex.iCycles_cyclesMap_linearYonedaObjMap_apply
            R C (freeCoordProj a) 0 c
          exact hci.symm.trans this
        rw [← Category.assoc, hi_zero, zero_comp]
      have hc_zero : c = 0 := by
        apply K.moduleCat_iCycles_injective 0
        rw [map_zero]
        exact hΦ_zero
      rw [hc_zero, map_zero]
    | succ j =>
      have hprev : (ComplexShape.up ℕ).prev (j + 1) = j := by simp
      have hex_a : ∀ a : α, ∃ ψa : C.X j ⟶ Rep.free R G Unit,
          C.d (j + 1) j ≫ ψa = Φ ≫ freeCoordProj a := by
        intro a
        let c_a : K1.cycles (j + 1) := HomologicalComplex.cyclesMap
          (C.linearYonedaObjMap R (freeCoordProj a)) (j + 1) c
        have hπ_zero : K1.homologyπ (j + 1) c_a = 0 :=
          (ModuleCat.isZero_iff_subsingleton.1 hK1).elim _ _
        obtain ⟨ψa, hψa⟩ := (K1.moduleCat_homologyπ_eq_zero_iff hprev c_a).1 hπ_zero
        refine ⟨ψa, ?_⟩
        have hi := congrArg (K1.iCycles (j + 1)) hψa
        rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply] at hi
        have hci := ChainComplex.iCycles_cyclesMap_linearYonedaObjMap_apply
          R C (freeCoordProj a) (j + 1) c
        exact hi.trans hci
      choose ψ hψ using hex_a
      let Ψ : K.X j := ∑ a ∈ S, ψ a ≫ freeCoordIncl a
      have hΨ : K.toCycles j (j + 1) Ψ = c := by
        apply K.moduleCat_iCycles_injective (j + 1)
        rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply]
        change K.d j (j + 1) Ψ = Φ
        have hd_sum : K.d j (j + 1) Ψ = ∑ a ∈ S, K.d j (j + 1) (ψ a ≫ freeCoordIncl a) :=
          map_sum (K.d j (j + 1)).hom _ S
        rw [hd_sum, hΦ_eq]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        change C.d (j + 1) j ≫ ψ a ≫ freeCoordIncl a =
          (Φ ≫ freeCoordProj a) ≫ freeCoordIncl a
        rw [← Category.assoc, hψ a]
      rw [← hΨ, ← ModuleCat.comp_apply, K.toCycles_comp_homologyπ]
      rfl
  exact ModuleCat.isZero_iff_subsingleton.2 ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩

/-- **Vanishing transfers from `H^i_c(E; R)` to arbitrary free modules `R[G]^{(α)}`**. -/
theorem isZero_groupCohomology_free_of_compactSupport (i : ℕ)
    (hcs : IsZero ((TopCat.of E).compactSupportCohomology (ModuleCat.of R R) R
      (ModuleCat.of R R) i))
    (α : Type w) :
    IsZero (groupCohomology (Rep.free R G α) i) :=
  isZero_groupCohomology_free_of_unit hG R i
    (hcs.of_iso (hG.compactSupportCohomologyIsoGroupCohomologyFree R i).symm) α

/-- **Cohomological dimension bound from compactly supported cohomology vanishing**:
if `H^i_c(E; R) = 0` for all `i > d` on a contractible regular `G`-cover `p : E → B` of a finite
T2 CW complex `B`, then `G` has `R`-cohomological dimension at most `d`. -/
theorem hasCohomologicalDimensionLE_of_compactSupport_vanishing {d : ℕ}
    (hcs : ∀ i : ℕ, d < i →
      IsZero ((TopCat.of E).compactSupportCohomology (ModuleCat.of R R) R (ModuleCat.of R R) i)) :
    Rep.HasCohomologicalDimensionLE R G d := by
  have : T2Space E := hG.isCoveringMap.t2Space
  have : ContractibleSpace (p ⁻¹' (univ : Set B)) :=
    ((Homeomorph.setCongr (Set.preimage_univ (f := p))).trans
      (Homeomorph.Set.univ E)).contractibleSpace
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := (@Set.univ B)) (D := ∅))
  have hAbove : ∀ (A : Rep.{w} R G) (m : ℕ), N ≤ m → IsZero (groupCohomology A m) := by
    intro A m hm
    let P := TauCeti.cellularResolution (univ : Set B) hG R
    have hP : P.complex = cellularChainComplexRep (univ : Set B) hG R :=
      TauCeti.cellularResolution_complex (univ : Set B) hG R
    have : IsEmpty (cell (@Set.univ B) m) := hN m hm
    let : CWComplex (p ⁻¹' (univ : Set B)) := cwComplexPreimage (univ : Set B) hG.isCoveringMap
    choose s hs using fun b : cell (@Set.univ B) m ↦
      exists_cellPreimageEquiv_fst_eq (univ : Set B) hG.isCoveringMap hG.surjective (n := m) b
    have hiso : P.complex.X m ≅ Rep.free R G (cell (@Set.univ B) m) :=
      eqToIso (by rw [hP, cellularChainComplexRep_X]) ≪≫
        cellularChainRepIsoFree (univ : Set B) hG R s hs
    have hzeroX : IsZero (P.complex.X m) := by
      refine IsZero.of_iso ?_ hiso
      refine (IsZero.iff_id_eq_zero _).2 ?_
      refine Rep.free_ext R G (Rep.free R G (cell (@Set.univ B) m)) _ _
        fun b ↦ False.elim (IsEmpty.false b)
    have hzeroHom : IsZero ((P.complex.linearYonedaObj R A).X m) := by
      refine (IsZero.iff_id_eq_zero _).2 ?_
      ext f
      exact hzeroX.eq_of_src _ _
    have hzeroH : IsZero ((P.complex.linearYonedaObj R A).homology m) := by
      refine ModuleCat.isZero_iff_subsingleton.2 ⟨fun x y ↦ ?_⟩
      obtain ⟨cx, rfl⟩ := (ModuleCat.epi_iff_surjective
        ((P.complex.linearYonedaObj R A).homologyπ m)).1 inferInstance x
      obtain ⟨cy, rfl⟩ := (ModuleCat.epi_iff_surjective
        ((P.complex.linearYonedaObj R A).homologyπ m)).1 inferInstance y
      have hsub : Subsingleton ((P.complex.linearYonedaObj R A).X m) :=
        ModuleCat.isZero_iff_subsingleton.1 hzeroHom
      have hceq : cx = cy := (P.complex.linearYonedaObj R A).moduleCat_iCycles_injective m
        (hsub.elim _ _)
      rw [hceq]
    exact hzeroH.of_iso (groupCohomologyIso A m P)
  have hShift : ∀ (t : ℕ) (A : Rep.{w} R G) (m : ℕ),
      d < m → N ≤ m + t → IsZero (groupCohomology A m) := by
    intro t
    induction t with
    | zero =>
      intro A m _ hNm
      exact hAbove A m (by simpa using hNm)
    | succ t ih =>
      intro A m hdm hNmt
      let ε : Rep.free R G A.V ⟶ A := Rep.freeLift R G A id
      have hsurj : Function.Surjective ((forget₂ (Rep.{w} R G) (ModuleCat.{w} R)).map ε).hom :=
        fun a ↦ ⟨Finsupp.single a 1, by
          change (Representation.freeLift A.ρ id) (Finsupp.single a 1) = a
          rw [MonoidAlgebra.one_def, Representation.freeLift_single_single]
          simp⟩
      have hepi_mod : Epi ((forget₂ (Rep.{w} R G) (ModuleCat.{w} R)).map ε) :=
        (ModuleCat.epi_iff_surjective _).2 hsurj
      have : Epi ε := Functor.epi_of_epi_map (forget₂ (Rep.{w} R G) (ModuleCat.{w} R)) hepi_mod
      have hS := TauCeti.kernelSequence_shortExact ε
      have hEx := groupCohomology.mapShortComplex₃_exact hS (i := m) (j := m + 1) rfl
      have hleft : IsZero (groupCohomology (Rep.free R G A.V) m) :=
        isZero_groupCohomology_free_of_compactSupport hG R m (hcs m hdm) A.V
      have hright : IsZero (groupCohomology (kernel ε) (m + 1)) :=
        ih (kernel ε) (m + 1) (Nat.lt_succ_of_lt hdm) (by omega)
      exact hEx.isZero_of_both_isZero hleft hright
  rw [Rep.hasCohomologicalDimensionLE_iff]
  intro A m hm
  exact hShift N A m hm (Nat.le_add_left N m)

/-- **ENat cohomological dimension bound from compactly supported cohomology vanishing**. -/
theorem cohomologicalDimension_le_of_compactSupport_vanishing {d : ℕ}
    (hcs : ∀ i : ℕ, d < i →
      IsZero ((TopCat.of E).compactSupportCohomology (ModuleCat.of R R) R (ModuleCat.of R R) i)) :
    Rep.cohomologicalDimension R G ≤ (d : ℕ∞) :=
  (Rep.cohomologicalDimension_le_nat_iff d).2
    (hasCohomologicalDimensionLE_of_compactSupport_vanishing hG R hcs)

end CWQuotientDimension

end IsQuotientCoveringMap

namespace SimpleGraph

section RacgUpperBound

/-- **Cohomological dimension upper bound for Davis quotient groups**:
if `|Γ.cliqueComplex|` and all nonempty simplex complements `|Σ| \ |σ|` have integral
cohomological dimension `≤ n`, then every torsion-free finite-index normal subgroup `Λ ≤ W(Γ)`
avoiding nontrivial elements of length `≤ 2 * Nat.card V` satisfies
`HasCohomologicalDimensionLE ℤ Λ (n + 1)`. -/
theorem hasCohomologicalDimensionLE_davisQuotient {V : Type} [Finite V] (Γ : SimpleGraph V)
    {n : ℕ} (hSig : (TopCat.of Γ.cliqueComplex.Realization).HasCohomDimLE n)
    (hcompl : ∀ σ ∈ Γ.cliqueComplex, σ.Nonempty →
      (TopCat.of { y : Γ.cliqueComplex.Realization |
        ¬ ((y.val.support : Set V) ⊆ σ) }).HasCohomDimLE n)
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} [Λ.FiniteIndex] (hnorm : Λ.Normal)
    (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g) :
    Rep.HasCohomologicalDimensionLE ℤ Λ (n + 1) := by
  let Q := AbstractSimplicialComplex.orderComplex
    { τ : Finset (Γ.DavisQuotientVertex Λ) // τ ∈ Γ.davisQuotientCubes Λ }
  let : LinearOrder
      { τ : Finset (Γ.DavisQuotientVertex Λ) // τ ∈ Γ.davisQuotientCubes Λ } :=
    IsWellOrder.linearOrder WellOrderingRel
  let : CWComplex (Set.univ : Set (Γ.DavisQuotientSpace Λ)) :=
    AbstractSimplicialComplex.realizationCWComplex Q
  have hfin_vert := (Γ.finite_davisQuotientCubes Λ).to_subtype
  have : Finite (SetLike.Face Q) := Subtype.finite
  have : RelCWComplex.Finite (Set.univ : Set (Γ.DavisQuotientSpace Λ)) :=
    AbstractSimplicialComplex.finite_realizationCWComplex Q
  have : ContractibleSpace Γ.DavisComplexSpace := Γ.contractibleSpace_realization_davisCubes
  have hcov : IsQuotientCoveringMap (Γ.davisQuotientRealizationMap Λ) Λ :=
    Γ.isQuotientCoveringMap_davisQuotient hnorm htf hr
  have hlin : (ModuleCat.instLinear : Linear ℤ (ModuleCat.{0} ℤ)) =
      Linear.preadditiveIntLinear := by
    cases (ModuleCat.instLinear : Linear ℤ (ModuleCat.{0} ℤ)) with | mk hm1 _ _ =>
    cases (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) with | mk hm2 _ _ =>
    congr 1
    funext X Y
    exact Subsingleton.elim _ _
  refine hcov.hasCohomologicalDimensionLE_of_compactSupport_vanishing ℤ fun i hi ↦ ?_
  convert Γ.isZero_compactSupportCohomology_davisComplex hSig hcompl hi

/-- **ENat cohomological dimension upper bound for Davis quotient groups**:
`Rep.cohomologicalDimension ℤ Λ ≤ n + 1` under the hypotheses of
`hasCohomologicalDimensionLE_davisQuotient`. -/
theorem cohomologicalDimension_davisQuotient_le {V : Type} [Finite V] (Γ : SimpleGraph V)
    {n : ℕ} (hSig : (TopCat.of Γ.cliqueComplex.Realization).HasCohomDimLE n)
    (hcompl : ∀ σ ∈ Γ.cliqueComplex, σ.Nonempty →
      (TopCat.of { y : Γ.cliqueComplex.Realization |
        ¬ ((y.val.support : Set V) ⊆ σ) }).HasCohomDimLE n)
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} [Λ.FiniteIndex] (hnorm : Λ.Normal)
    (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g) :
    Rep.cohomologicalDimension ℤ Λ ≤ ((n + 1 : ℕ) : ℕ∞) :=
  (Rep.cohomologicalDimension_le_nat_iff (n + 1)).2
    (Γ.hasCohomologicalDimensionLE_davisQuotient hSig hcompl hnorm htf hr)

/-- **Virtual cohomological dimension upper bound for Right-Angled Coxeter Groups**:
if `|Γ.cliqueComplex|` and all nonempty simplex complements `|Σ| \ |σ|` have integral
cohomological dimension `≤ n`, then
`HasVirtualCohomologicalDimensionLE ℤ Γ.RightAngledCoxeterGroup (n + 1)`. -/
theorem hasVirtualCohomologicalDimensionLE_racg {V : Type} [Finite V] (Γ : SimpleGraph V)
    {n : ℕ} (hSig : (TopCat.of Γ.cliqueComplex.Realization).HasCohomDimLE n)
    (hcompl : ∀ σ ∈ Γ.cliqueComplex, σ.Nonempty →
      (TopCat.of { y : Γ.cliqueComplex.Realization |
        ¬ ((y.val.support : Set V) ⊆ σ) }).HasCohomDimLE n) :
    TauCeti.TateCohomology.HasVirtualCohomologicalDimensionLE ℤ
      Γ.RightAngledCoxeterGroup (n + 1) := by
  obtain ⟨Λ, hnorm, hfin, htf, hr⟩ :=
    Γ.exists_torsionFree_quotient_subgroup_length_gt (2 * Nat.card V)
  have hcd := Γ.hasCohomologicalDimensionLE_davisQuotient hSig hcompl hnorm htf hr
  exact ⟨Λ, hfin, fun A m hm ↦ Rep.hasCohomologicalDimensionLE_iff.mp hcd A m hm⟩

/-- **ENat virtual cohomological dimension upper bound for Right-Angled Coxeter Groups**:
`TauCeti.TateCohomology.virtualCohomologicalDimension ℤ Γ.RightAngledCoxeterGroup ≤ n + 1`. -/
theorem virtualCohomologicalDimension_racg_le {V : Type} [Finite V] (Γ : SimpleGraph V)
    {n : ℕ} (hSig : (TopCat.of Γ.cliqueComplex.Realization).HasCohomDimLE n)
    (hcompl : ∀ σ ∈ Γ.cliqueComplex, σ.Nonempty →
      (TopCat.of { y : Γ.cliqueComplex.Realization |
        ¬ ((y.val.support : Set V) ⊆ σ) }).HasCohomDimLE n) :
    TauCeti.TateCohomology.virtualCohomologicalDimension ℤ
      Γ.RightAngledCoxeterGroup ≤ ((n + 1 : ℕ) : ℕ∞) :=
  (TauCeti.TateCohomology.virtualCohomologicalDimension_le_nat_iff ℤ
    Γ.RightAngledCoxeterGroup (n + 1)).2
    (Γ.hasVirtualCohomologicalDimensionLE_racg hSig hcompl)

end RacgUpperBound

end SimpleGraph
