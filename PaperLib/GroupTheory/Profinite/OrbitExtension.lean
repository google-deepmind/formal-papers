/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.List.TFAE
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import PaperLib.GroupTheory.Geometric.SubgroupSeparability
public import TauCeti.Topology.Algebra.Group.Generation.Basic
public import TauCeti.Topology.Algebra.Group.Generation.ModKer
public import TauCeti.Topology.Algebra.Group.Generation.PadicCharacter

import Mathlib.Algebra.Group.TransferInstance
import Mathlib.GroupTheory.Schreier
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.GroupTheory.Finiteness
import TauCeti.GroupTheory.QuotientGroup.Map
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.OpenSubgroup.TopologicallyFinitelyGenerated
import TauCeti.Topology.Algebra.Group.Profinite.Basic
import TauCeti.Topology.Algebra.Group.Profinite.Completion
import TauCeti.Topology.Algebra.Group.Profinite.Limit
import TauCeti.Topology.Compactness.InverseSystem

/-!
# Profinite Orbit Extension and Finite-Group Evaluation Statistics

This module develops finite-group homomorphism and epimorphism evaluation statistics,
`K`-characteristic quotients, the Garrido--Jaikin-Zapirain profinite orbit-extension theorem,
the LERF bridge between discrete and profinite measure equivalences, and the five-way profinite
tuple orbit characterization.

## Main Definitions

* `Group.homEvalCount` and `Group.epiEvalCount`: cardinalities of homomorphism and epimorphism
  fibers prescribing the image of a tuple.
* `Group.KCharacteristicSubgroup` and `Group.cofinalQuotient`: the intersection `K_Γ(G)` of
  kernels of all epimorphisms `Γ ↠ G` and the associated finite characteristic quotient
  `Γ ⧸ K_Γ(G)`.
* `Subgroup.completionContinuousMulEquivTopologicalClosure`: canonical topological isomorphism
  between the profinite completion of a finitely generated subgroup of a LERF group and its
  closure in the profinite completion of the ambient group.

## Main Results

* `Group.homEvalCount_eq_sum_epiEvalCount` and `Group.homEvalCount_eq_iff_epiEvalCount_eq`:
  inclusion-exclusion decomposing homomorphism fibers into epimorphism fibers over subgroups.
* `ProfiniteGrp.exists_continuousMulEquiv_extends_of_measureEq` and
  `ProfiniteGrp.continuousMulEquiv_extends_iff_measureEq`: a continuous isomorphism between closed
  subgroups of a topologically finitely generated profinite group extends to a continuous
  automorphism of the ambient group if and only if it preserves finite-quotient fiber counts.
* `Subgroup.isSeparable_iff_comap_topologicalClosure_eq`: separability of a subgroup equals
  exactness of its closure in the profinite completion.
* `Group.measureEq_iff_exists_continuousMulEquiv_completion`: for finitely generated subgroups of
  a finitely generated LERF group, discrete measure equivalence is equivalent to extension to a
  continuous automorphism of the profinite completion.
* `Group.tfae_tuple_measureEq`: five-way equivalence characterizing when two tuples in a finitely
  generated group lie in the same orbit of the continuous automorphism group of its profinite
  completion.

All proofs use only standard Lean axioms.

## References

* Shrinit Singh, *Subgroup measures and profinite rigidity in free groups*, arXiv:2602.12815
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology Pointwise
open CategoryTheory

universe u v w

/-! ### Auxiliary universe transfer for finite groups -/

private inductive FiniteCarrier (n : ℕ) : Type v
  | mk (i : Fin n)

private lemma exists_finite_group_mulEquiv_in_universe {G : Type u} [Group G] [Finite G] :
    ∃ (K : Type v) (_ : Group K) (_ : Finite K), Nonempty (G ≃* K) := by
  let eFin : FiniteCarrier.{v} (Nat.card G) ≃ Fin (Nat.card G) :=
    { toFun := fun ⟨i⟩ ↦ i
      invFun := FiniteCarrier.mk
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have : Finite (FiniteCarrier.{v} (Nat.card G)) := Finite.of_equiv _ eFin.symm
  let e : FiniteCarrier.{v} (Nat.card G) ≃ G := eFin.trans (Finite.equivFin G).symm
  let instG : Group (FiniteCarrier.{v} (Nat.card G)) := e.group
  exact ⟨FiniteCarrier.{v} (Nat.card G), instG, inferInstance, ⟨e.mulEquiv.symm⟩⟩

private lemma natCard_subgroup_lt_of_ne_top {G : Type u} [Group G] [Finite G]
    {L : Subgroup G} (hL : L ≠ ⊤) : Nat.card L < Nat.card G := by
  have hssub : (L : Set G) ⊂ Set.univ :=
    Set.ssubset_univ_iff.mpr fun htopL ↦ hL (SetLike.ext' htopL)
  have hnc := Set.ncard_lt_ncard hssub (Set.toFinite _)
  rwa [← Nat.card_coe_set_eq (L : Set G), Set.ncard_univ] at hnc

/-! ### Section 1: Evaluation counts, inclusion-exclusion, and `K`-characteristic quotients -/

namespace Group

/-- The number of group homomorphisms `φ : Γ →* G` sending a tuple `T : ι → Γ` to `g : ι → G`. -/
noncomputable def homEvalCount {Γ : Type u} [Group Γ] {ι : Type v} {G : Type w} [Group G]
    (T : ι → Γ) (g : ι → G) : ℕ :=
  Nat.card {φ : Γ →* G // φ ∘ T = g}

/-- Unfolding lemma for `Group.homEvalCount`. -/
theorem homEvalCount_def {Γ : Type u} [Group Γ] {ι : Type v} {G : Type w} [Group G]
    (T : ι → Γ) (g : ι → G) :
    homEvalCount T g = Nat.card {φ : Γ →* G // φ ∘ T = g} := by rfl

/-- The number of surjective group homomorphisms `φ : Γ →* G` sending a tuple `T : ι → Γ` to
`g : ι → G`. -/
noncomputable def epiEvalCount {Γ : Type u} [Group Γ] {ι : Type v} {G : Type w} [Group G]
    (T : ι → Γ) (g : ι → G) : ℕ :=
  Nat.card {φ : Γ →* G // Function.Surjective φ ∧ φ ∘ T = g}

/-- Unfolding lemma for `Group.epiEvalCount`. -/
theorem epiEvalCount_def {Γ : Type u} [Group Γ] {ι : Type v} {G : Type w} [Group G]
    (T : ι → Γ) (g : ι → G) :
    epiEvalCount T g = Nat.card {φ : Γ →* G // Function.Surjective φ ∧ φ ∘ T = g} := by rfl

/-- Partitioning homomorphisms by their image decomposes `homEvalCount` as the sum of
`epiEvalCount` over all subgroups of the finite target group `G` containing the image of `g`. -/
theorem homEvalCount_eq_sum_epiEvalCount {Γ : Type u} [Group Γ] [Group.FG Γ]
    {ι : Type v} {G : Type w} [Group G] [Finite G] (T : ι → Γ) (g : ι → G) :
    homEvalCount T g =
      ∑ᶠ L : {L : Subgroup G // ∀ i, g i ∈ L},
        epiEvalCount T (fun i ↦ (⟨g i, L.property i⟩ : L.val)) := by
  classical
  have : Fintype {L : Subgroup G // ∀ i, g i ∈ L} := Fintype.ofFinite _
  rw [homEvalCount_def, finsum_eq_sum_of_fintype]
  let equivSigma :
      {φ : Γ →* G // φ ∘ T = g} ≃
        Σ L : {L : Subgroup G // ∀ i, g i ∈ L}, {φ : Γ →* G // φ.range = L.val ∧ φ ∘ T = g} :=
    { toFun := fun φ ↦ ⟨⟨φ.val.range, fun i ↦ ⟨T i, congrFun φ.property i⟩⟩, ⟨φ.val, rfl,
        φ.property⟩⟩
      invFun := fun p ↦ ⟨p.2.val, p.2.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨⟨L, hL⟩, ⟨φ, hrange, hφ⟩⟩; dsimp only at hrange ⊢; subst hrange; rfl }
  have : ∀ L : {L : Subgroup G // ∀ i, g i ∈ L},
      Finite {φ : Γ →* G // φ.range = L.val ∧ φ ∘ T = g} := fun _ ↦ Subtype.finite
  rw [Nat.card_congr equivSigma, Nat.card_sigma]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  rw [epiEvalCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨φ, hrange, heval⟩ ↦
        ⟨φ.codRestrict L.val (fun x ↦ hrange ▸ ⟨x, rfl⟩),
          ⟨fun ⟨y, hy⟩ ↦ by rw [← hrange] at hy; rcases hy with ⟨x, rfl⟩; exact ⟨x,
            Subtype.ext rfl⟩,
           funext fun i ↦ Subtype.ext (congrFun heval i)⟩⟩
      invFun := fun ⟨ψ, hsurj, heval⟩ ↦
        ⟨L.val.subtype.comp ψ,
          ⟨by
            ext y
            simp only [MonoidHom.mem_range, MonoidHom.coe_comp, Function.comp_apply,
              Subgroup.coe_subtype]
            exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (ψ x).property, fun hy ↦ by
              obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩; exact ⟨x, congrArg Subtype.val hx⟩⟩,
           funext fun i ↦ congrArg Subtype.val (congrFun heval i)⟩⟩
      left_inv := fun _ ↦ Subtype.ext (MonoidHom.ext fun _ ↦ rfl)
      right_inv := fun _ ↦ Subtype.ext (MonoidHom.ext fun _ ↦ Subtype.ext rfl) }

/-- Two tuples in a finitely generated group have equal homomorphism evaluation counts into all
finite groups (in any fixed universe) if and only if they have equal epimorphism evaluation
counts into all finite groups. -/
theorem homEvalCount_eq_iff_epiEvalCount_eq {Γ : Type u} [Group Γ] [Group.FG Γ]
    {ι : Type v} (T T' : ι → Γ) :
    (∀ (G : Type w) [Group G] [Finite G] (g : ι → G),
      homEvalCount T g = homEvalCount T' g) ↔
    (∀ (G : Type w) [Group G] [Finite G] (g : ι → G),
      epiEvalCount T g = epiEvalCount T' g) := by
  classical
  constructor
  · intro hhom
    suffices h : ∀ (n : ℕ) (G : Type w) [Group G] [Finite G], Nat.card G = n →
        ∀ (g : ι → G), epiEvalCount T g = epiEvalCount T' g from
      fun G _ _ g ↦ h (Nat.card G) G rfl g
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro G _ _ hcard g
      have heq := hhom G g
      rw [homEvalCount_eq_sum_epiEvalCount T g, homEvalCount_eq_sum_epiEvalCount T' g] at heq
      have : Fintype {L : Subgroup G // ∀ i, g i ∈ L} := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at heq
      let topL : {L : Subgroup G // ∀ i, g i ∈ L} := ⟨⊤, fun _ ↦ trivial⟩
      have htop : topL ∈ (Finset.univ : Finset {L : Subgroup G // ∀ i, g i ∈ L}) :=
        Finset.mem_univ topL
      rw [← Finset.add_sum_erase _ _ htop, ← Finset.add_sum_erase _ _ htop] at heq
      have hsum_eq :
          ∑ L ∈ Finset.univ.erase topL, epiEvalCount T (fun i ↦ (⟨g i, L.property i⟩ : L.val)) =
          ∑ L ∈ Finset.univ.erase topL, epiEvalCount T' (fun i ↦
              (⟨g i, L.property i⟩ : L.val)) := by
        refine Finset.sum_congr rfl fun L hL ↦ ?_
        have hlt : Nat.card L.val < n :=
          hcard ▸ natCard_subgroup_lt_of_ne_top fun h ↦ (Finset.mem_erase.mp hL).1 (Subtype.ext h)
        exact ih (Nat.card L.val) hlt L.val rfl (fun i ↦ ⟨g i, L.property i⟩)
      rw [hsum_eq] at heq
      have htop_eq := Nat.add_right_cancel heq
      have htop_equiv : ∀ (U : ι → Γ),
          epiEvalCount U (fun i ↦ (⟨g i, topL.property i⟩ : topL.val)) = epiEvalCount U g := by
        intro U
        rw [epiEvalCount_def, epiEvalCount_def]
        let e : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
        refine Nat.card_congr
          { toFun := fun φ ↦
              ⟨e.toMonoidHom.comp φ.val,
                ⟨e.surjective.comp φ.property.1, funext fun i ↦ congrArg Subtype.val
                    (congrFun φ.property.2 i)⟩⟩
            invFun := fun ψ ↦
              ⟨e.symm.toMonoidHom.comp ψ.val,
                ⟨e.symm.surjective.comp ψ.property.1, funext fun i ↦ Subtype.ext
                    (congrFun ψ.property.2 i)⟩⟩
            left_inv := fun _ ↦ Subtype.ext (MonoidHom.ext fun _ ↦ Subtype.ext rfl)
            right_inv := fun _ ↦ Subtype.ext (MonoidHom.ext fun _ ↦ rfl) }
      rwa [htop_equiv T, htop_equiv T'] at htop_eq
  · intro hepi G _ _ g
    rw [homEvalCount_eq_sum_epiEvalCount T g, homEvalCount_eq_sum_epiEvalCount T' g]
    exact finsum_congr fun L ↦ hepi L.val (fun i ↦ ⟨g i, L.property i⟩)

/-- The intersection `K_Γ(G)` of the kernels of all surjective group homomorphisms from `Γ` onto
`G`. -/
def KCharacteristicSubgroup (Γ : Type u) [Group Γ] (G : Type v) [Group G] : Subgroup Γ :=
  ⨅ φ : {f : Γ →* G // Function.Surjective f}, φ.val.ker

/-- Unfolding lemma for `Group.KCharacteristicSubgroup`. -/
theorem KCharacteristicSubgroup_def (Γ : Type u) [Group Γ] (G : Type v) [Group G] :
    KCharacteristicSubgroup Γ G = ⨅ φ : {f : Γ →* G // Function.Surjective f}, φ.val.ker := by rfl

/-- Membership characterization of `Group.KCharacteristicSubgroup`. -/
@[simp]
theorem mem_KCharacteristicSubgroup {Γ : Type u} [Group Γ] {G : Type v} [Group G] {x : Γ} :
    x ∈ KCharacteristicSubgroup Γ G ↔ ∀ φ : Γ →* G, Function.Surjective φ → φ x = 1 := by
  simp [KCharacteristicSubgroup, Subgroup.mem_iInf, MonoidHom.mem_ker]

/-- `K_Γ(G)` is a normal subgroup of `Γ`. -/
instance KCharacteristicSubgroup_normal (Γ : Type u) [Group Γ] (G : Type v) [Group G] :
    (KCharacteristicSubgroup Γ G).Normal := by
  rw [KCharacteristicSubgroup_def]
  exact Subgroup.normal_iInf_normal fun φ ↦ φ.val.normal_ker

/-- For finitely generated `Γ` and finite `G`, the characteristic subgroup `K_Γ(G)` has finite
index in `Γ`. -/
theorem KCharacteristicSubgroup_finiteIndex (Γ : Type u) [Group Γ] [Group.FG Γ]
    (G : Type v) [Group G] [Finite G] : (KCharacteristicSubgroup Γ G).FiniteIndex := by
  have : Finite {f : Γ →* G // Function.Surjective f} := Subtype.finite
  have hker_fi : ∀ φ : {f : Γ →* G // Function.Surjective f}, φ.val.ker.FiniteIndex := fun φ ↦ by
    have : Finite (Γ ⧸ φ.val.ker) :=
      Finite.of_equiv G (QuotientGroup.quotientKerEquivOfSurjective φ.val φ.property).symm.toEquiv
    exact Subgroup.finiteIndex_of_finite_quotient
  rw [KCharacteristicSubgroup_def]
  exact Subgroup.finiteIndex_iInf hker_fi

/-- The characteristic quotient `Γ ⧸ K_Γ(G)` attached to a target group `G`. -/
abbrev cofinalQuotient (Γ : Type u) [Group Γ] (G : Type v) [Group G] : Type u :=
  Γ ⧸ KCharacteristicSubgroup Γ G

/-- For finitely generated `Γ` and finite `G`, the quotient `Γ ⧸ K_Γ(G)` is finite. -/
theorem cofinalQuotient_finite (Γ : Type u) [Group Γ] [Group.FG Γ]
    (G : Type v) [Group G] [Finite G] : Finite (cofinalQuotient Γ G) := by
  have : (KCharacteristicSubgroup Γ G).FiniteIndex := KCharacteristicSubgroup_finiteIndex Γ G
  exact Subgroup.finite_quotient_of_finiteIndex

/-- Every surjective homomorphism from a finitely generated group `Γ` onto `Γ ⧸ K_Γ(G)` (for
finite `G`) has kernel equal to `K_Γ(G)`. -/
theorem ker_eq_KCharacteristicSubgroup_of_surjective {Γ : Type u} [Group Γ] [Group.FG Γ]
    {G : Type v} [Group G] [Finite G]
    {φ : Γ →* cofinalQuotient Γ G} (hφ : Function.Surjective φ) :
    φ.ker = KCharacteristicSubgroup Γ G := by
  have hle : KCharacteristicSubgroup Γ G ≤ φ.ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (φ x)
    rw [← hy, QuotientGroup.eq_one_iff, mem_KCharacteristicSubgroup]
    intro ψ hψ
    have hKψ : KCharacteristicSubgroup Γ G ≤ ψ.ker := fun z hz ↦
      (mem_KCharacteristicSubgroup.mp hz) ψ hψ
    let ψbar : cofinalQuotient Γ G →* G := QuotientGroup.lift (KCharacteristicSubgroup Γ G) ψ hKψ
    have hψbar_surj : Function.Surjective ψbar := fun g ↦ by
      obtain ⟨z, rfl⟩ := hψ g
      exact ⟨QuotientGroup.mk z, rfl⟩
    have h1 : (ψbar.comp φ) x = 1 :=
      (mem_KCharacteristicSubgroup.mp hx) (ψbar.comp φ) (hψbar_surj.comp hφ)
    simpa [ψbar, ← hy] using h1
  have : Finite (cofinalQuotient Γ G) := cofinalQuotient_finite Γ G
  let liftφ : cofinalQuotient Γ G →* cofinalQuotient Γ G :=
    QuotientGroup.lift (KCharacteristicSubgroup Γ G) φ hle
  have hlift_surj : Function.Surjective liftφ := fun q ↦ by
    obtain ⟨x, rfl⟩ := hφ q
    exact ⟨QuotientGroup.mk x, rfl⟩
  have hlift_inj : Function.Injective liftφ := Finite.injective_iff_surjective.mpr hlift_surj
  apply le_antisymm _ hle
  intro x hx
  have hmk : liftφ (QuotientGroup.mk x) = liftφ 1 := by
    rw [map_one]
    exact hx
  exact (QuotientGroup.eq_one_iff x).mp (hlift_inj hmk)

end Group

/-! ### Section 2: Profinite orbit extension (Garrido--Jaikin-Zapirain) -/

namespace ProfiniteGrp

section IndexThreshold

variable {𝒢 : Type u} [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢]

private lemma finite_continuousMonoidHom_of_isTopologicallyFinitelyGenerated
    (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢)
    (K : Type w) [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K] :
    Finite (𝒢 →ₜ* K) := by
  have : Finite {f : 𝒢 →* K // IsOpen (f.ker : Set 𝒢)} := hfg.finite_monoidHom_isOpen_ker K
  refine Finite.of_injective
    (fun f : 𝒢 →ₜ* K ↦ (⟨f.toMonoidHom,
      f.continuous.isOpen_preimage {1} (isOpen_discrete _)⟩ :
        {f : 𝒢 →* K // IsOpen (f.ker : Set 𝒢)}))
    fun f₁ f₂ h ↦ ContinuousMonoidHom.ext fun x ↦
      congrArg (fun p : {f : 𝒢 →* K // _} ↦ p.val x) h

/-- Continuous `K`-characteristic subgroup `K_𝒢(G)` for a topological group `𝒢` and finite
discrete target `G`. -/
private noncomputable def profiniteKChar (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢)
    (G : Type w) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] :
    OpenNormalSubgroup 𝒢 := by
  have : Finite (𝒢 →ₜ* G) := finite_continuousMonoidHom_of_isTopologicallyFinitelyGenerated hfg G
  let : Fintype {f : 𝒢 →ₜ* G // Function.Surjective f} := Fintype.ofFinite _
  let S : Subgroup 𝒢 := ⨅ φ : {f : 𝒢 →ₜ* G // Function.Surjective f}, φ.val.toMonoidHom.ker
  have hopen : IsOpen (S : Set 𝒢) := by
    have hset : (S : Set 𝒢) =
        ⋂ φ ∈ (Finset.univ : Finset {f : 𝒢 →ₜ* G // Function.Surjective f}),
          (φ.val.toMonoidHom.ker : Set 𝒢) := by
      ext x; simp [S]
    rw [hset]
    exact (Finset.finite_toSet _).isOpen_biInter fun φ _ ↦
      φ.val.continuous.isOpen_preimage {1} (isOpen_discrete _)
  exact ⟨⟨S, hopen⟩, Subgroup.normal_iInf_normal fun φ ↦ φ.val.toMonoidHom.normal_ker⟩

private lemma mem_profiniteKChar_iff (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢)
    (G : Type w) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] {x : 𝒢} :
    x ∈ (profiniteKChar hfg G).toSubgroup ↔ ∀ φ : 𝒢 →ₜ* G, Function.Surjective φ → φ x = 1 := by
  change x ∈ (⨅ φ : {f : 𝒢 →ₜ* G // Function.Surjective f}, φ.val.toMonoidHom.ker) ↔ _
  simp only [Subgroup.mem_iInf, Subtype.forall, MonoidHom.mem_ker]
  rfl

variable [CompactSpace 𝒢]

private lemma finite_openNormalSubgroup_index_le
    (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢) (n : ℕ) :
    Finite {W : OpenNormalSubgroup 𝒢 // W.toSubgroup.index ≤ n} := by
  have : ∀ k : Fin (n + 1), Finite {U : OpenSubgroup 𝒢 // (U : Subgroup 𝒢).index = k.val} :=
    fun k ↦ hfg.finite_openSubgroup_index_eq k.val
  refine Finite.of_injective
    (fun W : {W : OpenNormalSubgroup 𝒢 // W.toSubgroup.index ≤ n} ↦
      (⟨⟨W.val.toSubgroup.index, Nat.lt_succ_of_le W.property⟩, ⟨W.val.toOpenSubgroup, rfl⟩⟩ :
        Σ k : Fin (n + 1), {U : OpenSubgroup 𝒢 // (U : Subgroup 𝒢).index = k.val})) ?_
  rintro ⟨U₁, hU₁⟩ ⟨U₂, hU₂⟩ h
  simp only [Sigma.mk.inj_iff] at h
  rcases h with ⟨hk, hU⟩
  have hidx : U₁.toSubgroup.index = U₂.toSubgroup.index := congrArg Fin.val hk
  have hsub : U₁.toOpenSubgroup = U₂.toOpenSubgroup := by
    have : ∀ (a b : ℕ) (ha : U₁.toSubgroup.index = a) (hb : U₂.toSubgroup.index = b),
        a = b →
        HEq (⟨U₁.toOpenSubgroup, ha⟩ : {U : OpenSubgroup 𝒢 // (U : Subgroup 𝒢).index = a})
          (⟨U₂.toOpenSubgroup, hb⟩ : {U : OpenSubgroup 𝒢 // (U : Subgroup 𝒢).index = b}) →
        U₁.toOpenSubgroup = U₂.toOpenSubgroup := by
      rintro a _ ha hb rfl heq
      exact congrArg Subtype.val (eq_of_heq heq)
    exact this _ _ rfl rfl hidx hU
  exact Subtype.ext (OpenNormalSubgroup.ext (congrArg (fun U : OpenSubgroup 𝒢 ↦ (U : Set 𝒢)) hsub))

/-- The intersection of all open normal subgroups of `𝒢` of index at most `n`. -/
private noncomputable def indexThreshold (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢)
    (n : ℕ) : OpenNormalSubgroup 𝒢 := by
  have : Finite {W : OpenNormalSubgroup 𝒢 // W.toSubgroup.index ≤ n} :=
    finite_openNormalSubgroup_index_le hfg n
  let : Fintype {W : OpenNormalSubgroup 𝒢 // W.toSubgroup.index ≤ n} := Fintype.ofFinite _
  let S : Subgroup 𝒢 := ⨅ W : {W : OpenNormalSubgroup 𝒢 // W.toSubgroup.index ≤ n}, W.val.toSubgroup
  have hopen : IsOpen (S : Set 𝒢) := by
    have hset : (S : Set 𝒢) =
        ⋂ W ∈ (Finset.univ : Finset {W : OpenNormalSubgroup 𝒢 // W.toSubgroup.index ≤ n}),
          (W.val.toSubgroup : Set 𝒢) := by
      ext x; simp [S]
    rw [hset]
    exact (Finset.finite_toSet _).isOpen_biInter fun W _ ↦ W.val.isOpen'
  exact ⟨⟨S, hopen⟩, Subgroup.normal_iInf_normal fun W ↦ W.val.isNormal'⟩

private lemma mem_indexThreshold_iff (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢)
    (n : ℕ) {x : 𝒢} :
    x ∈ (indexThreshold hfg n).toSubgroup ↔
      ∀ W : OpenNormalSubgroup 𝒢, W.toSubgroup.index ≤ n → x ∈ W := by
  change x ∈ (⨅ W : {W : OpenNormalSubgroup 𝒢 // W.toSubgroup.index ≤ n}, W.val.toSubgroup) ↔ _
  simp only [Subgroup.mem_iInf, Subtype.forall]
  rfl

private lemma indexThreshold_le_of_index_le (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢)
    {n : ℕ} (W : OpenNormalSubgroup 𝒢) (hW : W.toSubgroup.index ≤ n) :
    (indexThreshold hfg n).toSubgroup ≤ W.toSubgroup := fun _ hx ↦
  (mem_indexThreshold_iff hfg n).mp hx W hW

private lemma indexThreshold_antitone (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢) :
    Antitone (fun n ↦ (indexThreshold hfg n).toSubgroup) := fun _ _ hmn _ hx ↦
  (mem_indexThreshold_iff hfg _).mpr fun W hW ↦
    (mem_indexThreshold_iff hfg _).mp hx W (hW.trans hmn)

private lemma map_indexThreshold_le_of_mulEquiv
    (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢)
    {U : OpenNormalSubgroup 𝒢} {m : ℕ} (hU : U.toSubgroup ≤ (indexThreshold hfg m).toSubgroup)
    (f : (𝒢 ⧸ U.toSubgroup) ≃* (𝒢 ⧸ U.toSubgroup)) {x : 𝒢}
    (hx : x ∈ (indexThreshold hfg m).toSubgroup) :
    TauCeti.QuotientGroup.mapOfLE hU (f (QuotientGroup.mk x)) = 1 := by
  obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective (f (QuotientGroup.mk x))
  rw [← hz, TauCeti.QuotientGroup.mapOfLE_mk, QuotientGroup.eq_one_iff, mem_indexThreshold_iff]
  intro W hW
  have hUW : U.toSubgroup ≤ W.toSubgroup := hU.trans (indexThreshold_le_of_index_le hfg W hW)
  let π : 𝒢 →* 𝒢 ⧸ U.toSubgroup := QuotientGroup.mk' U.toSubgroup
  let Wbar : Subgroup (𝒢 ⧸ U.toSubgroup) := W.toSubgroup.map π
  have hWbar_norm : Wbar.Normal :=
    Subgroup.Normal.map W.isNormal' π QuotientGroup.mk_surjective
  let ψ : 𝒢 →* 𝒢 ⧸ U.toSubgroup := f.toMonoidHom.comp π
  have hψ_surj : Function.Surjective ψ := f.surjective.comp QuotientGroup.mk_surjective
  let W' : Subgroup 𝒢 := Wbar.comap ψ
  have hUW' : U.toSubgroup ≤ W' := fun u hu ↦ by
    change f (QuotientGroup.mk u) ∈ Wbar
    rw [(QuotientGroup.eq_one_iff u).mpr hu, map_one]
    exact Wbar.one_mem
  have hW'_idx : W'.index = W.toSubgroup.index := by
    have hcomap : Wbar.comap π = W.toSubgroup := by
      ext g
      simp only [Subgroup.mem_comap, Wbar, Subgroup.mem_map, π, QuotientGroup.mk'_apply]
      refine ⟨fun ⟨w, hw, hwg⟩ ↦ ?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
      have hdiff : w⁻¹ * g ∈ U.toSubgroup := (QuotientGroup.eq).mp hwg
      have : g = w * (w⁻¹ * g) := by group
      rw [this]
      exact W.toSubgroup.mul_mem hw (hUW hdiff)
    rw [Subgroup.index_comap_of_surjective Wbar hψ_surj, ← hcomap,
      Subgroup.index_comap_of_surjective Wbar QuotientGroup.mk_surjective]
  let W'open : OpenNormalSubgroup 𝒢 :=
    ⟨⟨W', Subgroup.isOpen_mono hUW' U.isOpen'⟩, Subgroup.Normal.comap hWbar_norm ψ⟩
  have hxW' : x ∈ W' := indexThreshold_le_of_index_le hfg W'open (hW'_idx.le.trans hW) hx
  have hzWbar : (QuotientGroup.mk z : 𝒢 ⧸ U.toSubgroup) ∈ Wbar := hz ▸ hxW'
  rcases hzWbar with ⟨w, hw, hwz⟩
  have hdiff : w⁻¹ * z ∈ U.toSubgroup := (QuotientGroup.eq).mp hwz
  have : z = w * (w⁻¹ * z) := by group
  rw [this]
  exact W.toSubgroup.mul_mem hw (hUW hdiff)

/-- Descend an automorphism of `𝒢 ⧸ U` (`U ≤ indexThreshold hfg m`) to an automorphism of
`𝒢 ⧸ indexThreshold hfg m`. -/
private noncomputable def descendMulEquivIndexThreshold
    (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢)
    {U : OpenNormalSubgroup 𝒢} {m : ℕ} (hU : U.toSubgroup ≤ (indexThreshold hfg m).toSubgroup)
    (f : (𝒢 ⧸ U.toSubgroup) ≃* (𝒢 ⧸ U.toSubgroup)) :
    (𝒢 ⧸ (indexThreshold hfg m).toSubgroup) ≃* (𝒢 ⧸ (indexThreshold hfg m).toSubgroup) := by
  let toHom : (𝒢 ⧸ (indexThreshold hfg m).toSubgroup) →*
      (𝒢 ⧸ (indexThreshold hfg m).toSubgroup) :=
    QuotientGroup.lift (indexThreshold hfg m).toSubgroup
      ((TauCeti.QuotientGroup.mapOfLE hU).comp
        (f.toMonoidHom.comp (QuotientGroup.mk' U.toSubgroup)))
      (fun x hx ↦ map_indexThreshold_le_of_mulEquiv hfg hU f hx)
  let invHom : (𝒢 ⧸ (indexThreshold hfg m).toSubgroup) →*
      (𝒢 ⧸ (indexThreshold hfg m).toSubgroup) :=
    QuotientGroup.lift (indexThreshold hfg m).toSubgroup
      ((TauCeti.QuotientGroup.mapOfLE hU).comp
        (f.symm.toMonoidHom.comp (QuotientGroup.mk' U.toSubgroup)))
      (fun x hx ↦ map_indexThreshold_le_of_mulEquiv hfg hU f.symm hx)
  refine { toHom with invFun := invHom, left_inv := ?_, right_inv := ?_ }
  · intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (f (QuotientGroup.mk x))
    have h1 : toHom (QuotientGroup.mk x) = QuotientGroup.mk y := by
      change TauCeti.QuotientGroup.mapOfLE hU (f (QuotientGroup.mk x)) = _
      rw [← hy, TauCeti.QuotientGroup.mapOfLE_mk]
    change invHom (toHom (QuotientGroup.mk x)) = _
    rw [h1]; change TauCeti.QuotientGroup.mapOfLE hU (f.symm (QuotientGroup.mk y)) = _
    rw [hy, f.symm_apply_apply, TauCeti.QuotientGroup.mapOfLE_mk]
  · intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (f.symm (QuotientGroup.mk x))
    have h1 : invHom (QuotientGroup.mk x) = QuotientGroup.mk y := by
      change TauCeti.QuotientGroup.mapOfLE hU (f.symm (QuotientGroup.mk x)) = _
      rw [← hy, TauCeti.QuotientGroup.mapOfLE_mk]
    change toHom (invHom (QuotientGroup.mk x)) = _
    rw [h1]; change TauCeti.QuotientGroup.mapOfLE hU (f (QuotientGroup.mk y)) = _
    rw [hy, f.apply_symm_apply, TauCeti.QuotientGroup.mapOfLE_mk]

private lemma descendMulEquivIndexThreshold_mk
    (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢)
    {U : OpenNormalSubgroup 𝒢} {m : ℕ} (hU : U.toSubgroup ≤ (indexThreshold hfg m).toSubgroup)
    (f : (𝒢 ⧸ U.toSubgroup) ≃* (𝒢 ⧸ U.toSubgroup)) (x : 𝒢) :
    descendMulEquivIndexThreshold hfg hU f (QuotientGroup.mk x) =
      TauCeti.QuotientGroup.mapOfLE hU (f (QuotientGroup.mk x)) := rfl

private lemma descendMulEquivIndexThreshold_symm_mk
    (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢)
    {U : OpenNormalSubgroup 𝒢} {m : ℕ} (hU : U.toSubgroup ≤ (indexThreshold hfg m).toSubgroup)
    (f : (𝒢 ⧸ U.toSubgroup) ≃* (𝒢 ⧸ U.toSubgroup)) (x : 𝒢) :
    (descendMulEquivIndexThreshold hfg hU f).symm (QuotientGroup.mk x) =
      TauCeti.QuotientGroup.mapOfLE hU (f.symm (QuotientGroup.mk x)) := rfl

variable [TotallyDisconnectedSpace 𝒢]

private lemma iInf_indexThreshold_eq_bot (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢) :
    ⨅ n, (indexThreshold hfg n).toSubgroup = ⊥ := by
  rw [eq_bot_iff, ← Subgroup.iInf_openNormalSubgroup_eq_bot (G := 𝒢)]
  exact le_iInf fun U ↦
    iInf_le_of_le U.toSubgroup.index (indexThreshold_le_of_index_le hfg U le_rfl)

/-- Inverse-limit gluing lemma: if for every `n : ℕ` there exists an automorphism of
`𝒢 ⧸ indexThreshold hfg n` carrying `u a` to `v a` modulo `indexThreshold hfg n` for all `a`,
then there exists a continuous automorphism `Θ : 𝒢 ≃ₜ* 𝒢` with `Θ (u a) = v a` for all `a`. -/
private lemma exists_continuousMulEquiv_of_forall_indexThreshold
    (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢) {α : Type*} (u v : α → 𝒢)
    (hlevel : ∀ n : ℕ, ∃ f :
        (𝒢 ⧸ (indexThreshold hfg n).toSubgroup) ≃* (𝒢 ⧸ (indexThreshold hfg n).toSubgroup),
      ∀ a, f (QuotientGroup.mk (u a)) = QuotientGroup.mk (v a)) :
    ∃ Θ : 𝒢 ≃ₜ* 𝒢, ∀ a, Θ (u a) = v a := by
  let S : ℕ → Type u := fun n ↦
    {f : (𝒢 ⧸ (indexThreshold hfg n).toSubgroup) ≃* (𝒢 ⧸ (indexThreshold hfg n).toSubgroup) //
      ∀ a, f (QuotientGroup.mk (u a)) = QuotientGroup.mk (v a)}
  have hSfin : ∀ n, Finite (S n) := fun n ↦ by
    have : Finite (𝒢 ⧸ (indexThreshold hfg n).toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
    exact Subtype.finite
  have hSne : ∀ n, Nonempty (S n) := fun n ↦ let ⟨f, hf⟩ := hlevel n; ⟨⟨f, hf⟩⟩
  let β : ∀ n, S (n + 1) → S n := fun n f ↦
    ⟨descendMulEquivIndexThreshold hfg (indexThreshold_antitone hfg (Nat.le_succ n)) f.val,
      fun a ↦ by rw [descendMulEquivIndexThreshold_mk, f.property a,
          TauCeti.QuotientGroup.mapOfLE_mk]⟩
  obtain ⟨s, hs⟩ := TauCeti.exists_forall_map_succ_eq_of_finite (β := β)
  let N : ℕ → Subgroup 𝒢 := fun n ↦ (indexThreshold hfg n).toSubgroup
  have hle : ∀ n, N (n + 1) ≤ N n := fun n ↦ indexThreshold_antitone hfg (Nat.le_succ n)
  have hclosed : ∀ n, IsClosed (N n : Set 𝒢) := fun n ↦ (indexThreshold hfg n).isClosed
  have hbot : ⨅ n, N n = ⊥ := iInf_indexThreshold_eq_bot hfg
  let xFwd : ∀ n, 𝒢 →* 𝒢 ⧸ N n := fun n ↦ (s n).val.toMonoidHom.comp (QuotientGroup.mk' (N n))
  let xBwd : ∀ n, 𝒢 →* 𝒢 ⧸ N n := fun n ↦ (s n).val.symm.toMonoidHom.comp (QuotientGroup.mk' (N n))
  have hxFwd : ∀ n, (TauCeti.QuotientGroup.mapOfLE (hle n)).comp (xFwd (n + 1)) = xFwd n :=
    fun n ↦ MonoidHom.ext fun g ↦ by
      simpa [xFwd, β, descendMulEquivIndexThreshold_mk] using
        congrArg (fun f : S n ↦ f.val (QuotientGroup.mk g)) (hs n)
  have hxBwd : ∀ n, (TauCeti.QuotientGroup.mapOfLE (hle n)).comp (xBwd (n + 1)) = xBwd n :=
    fun n ↦ MonoidHom.ext fun g ↦ by
      simpa [xBwd, β, descendMulEquivIndexThreshold_symm_mk] using
        congrArg (fun f : S n ↦ f.val.symm (QuotientGroup.mk g)) (hs n)
  obtain ⟨Φ, hΦ, _⟩ :=
    TauCeti.existsUnique_monoidHom_mk'_comp_eq_of_iInf_eq_bot hle hclosed hbot xFwd hxFwd
  obtain ⟨Ψ, hΨ, _⟩ :=
    TauCeti.existsUnique_monoidHom_mk'_comp_eq_of_iInf_eq_bot hle hclosed hbot xBwd hxBwd
  have hΦ_mk : ∀ n g, (Φ g : 𝒢 ⧸ N n) = (s n).val (QuotientGroup.mk g) := fun n g ↦
    congrArg (fun f : 𝒢 →* 𝒢 ⧸ N n ↦ f g) (hΦ n)
  have hΨ_mk : ∀ n g, (Ψ g : 𝒢 ⧸ N n) = (s n).val.symm (QuotientGroup.mk g) := fun n g ↦
    congrArg (fun f : 𝒢 →* 𝒢 ⧸ N n ↦ f g) (hΨ n)
  have hΦ_cont : Continuous Φ :=
    (TauCeti.continuous_iff_forall_continuous_mk_of_iInf_eq_bot hclosed hbot).mpr fun n ↦ by
      have : DiscreteTopology (𝒢 ⧸ (indexThreshold hfg n).toSubgroup) :=
        QuotientGroup.discreteTopology (indexThreshold hfg n).isOpen'
      rw [show (fun g : 𝒢 ↦ (Φ g : 𝒢 ⧸ N n)) = fun g ↦ (s n).val (QuotientGroup.mk g) from
        funext (hΦ_mk n)]
      exact (continuous_of_discreteTopology (f := (s n).val)).comp continuous_quot_mk
  have hΨ_cont : Continuous Ψ :=
    (TauCeti.continuous_iff_forall_continuous_mk_of_iInf_eq_bot hclosed hbot).mpr fun n ↦ by
      have : DiscreteTopology (𝒢 ⧸ (indexThreshold hfg n).toSubgroup) :=
        QuotientGroup.discreteTopology (indexThreshold hfg n).isOpen'
      rw [show (fun g : 𝒢 ↦ (Ψ g : 𝒢 ⧸ N n)) = fun g ↦ (s n).val.symm (QuotientGroup.mk g) from
        funext (hΨ_mk n)]
      exact (continuous_of_discreteTopology (f := (s n).val.symm)).comp continuous_quot_mk
  let eqv : 𝒢 ≃* 𝒢 :=
    { Φ with
      invFun := Ψ
      left_inv := fun g ↦ TauCeti.eq_of_forall_mk_eq_of_iInf_eq_bot hbot fun n ↦ by
        change (Ψ (Φ g) : 𝒢 ⧸ N n) = QuotientGroup.mk g
        rw [hΨ_mk, hΦ_mk, (s n).val.symm_apply_apply]
      right_inv := fun g ↦ TauCeti.eq_of_forall_mk_eq_of_iInf_eq_bot hbot fun n ↦ by
        change (Φ (Ψ g) : 𝒢 ⧸ N n) = QuotientGroup.mk g
        rw [hΦ_mk, hΨ_mk, (s n).val.apply_symm_apply] }
  refine ⟨ContinuousMulEquiv.mk eqv hΦ_cont hΨ_cont,
    fun a ↦ TauCeti.eq_of_forall_mk_eq_of_iInf_eq_bot hbot fun n ↦ ?_⟩
  change (Φ (u a) : 𝒢 ⧸ N n) = QuotientGroup.mk (v a)
  rw [hΦ_mk, (s n).property a]

/-- Every continuous surjection `φ : 𝒢 →ₜ* (𝒢 ⧸ profiniteKChar hfg G)` descends to an
automorphism of `𝒢 ⧸ profiniteKChar hfg G`. -/
private noncomputable def mulEquivOfSurjectiveProfiniteKChar
    (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢)
    (G : Type w) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (φ : 𝒢 →ₜ* (𝒢 ⧸ (profiniteKChar hfg G).toSubgroup)) (hφ : Function.Surjective φ) :
    (𝒢 ⧸ (profiniteKChar hfg G).toSubgroup) ≃* (𝒢 ⧸ (profiniteKChar hfg G).toSubgroup) := by
  let K := profiniteKChar hfg G
  have hle : K.toSubgroup ≤ φ.toMonoidHom.ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (φ x)
    change φ x = 1
    rw [← hy, QuotientGroup.eq_one_iff, mem_profiniteKChar_iff]
    intro ψ hψ
    have hKψ : K.toSubgroup ≤ ψ.toMonoidHom.ker := fun z hz ↦
      (mem_profiniteKChar_iff hfg G).mp hz ψ hψ
    let ψbar : (𝒢 ⧸ K.toSubgroup) →* G := QuotientGroup.lift K.toSubgroup ψ.toMonoidHom hKψ
    have : DiscreteTopology (𝒢 ⧸ K.toSubgroup) := QuotientGroup.discreteTopology K.isOpen'
    let ψcomp : 𝒢 →ₜ* G :=
      ⟨ψbar.comp φ.toMonoidHom, (continuous_of_discreteTopology (f := ψbar)).comp φ.continuous⟩
    have hcomp_surj : Function.Surjective ψcomp := fun g ↦ by
      obtain ⟨z, rfl⟩ := hψ g
      obtain ⟨w, hw⟩ := hφ (QuotientGroup.mk z)
      exact ⟨w, by change ψbar (φ w) = ψ z; rw [hw]; rfl⟩
    have h1 : ψcomp x = 1 := (mem_profiniteKChar_iff hfg G).mp hx ψcomp hcomp_surj
    simpa [ψcomp, ψbar, ← hy] using h1
  let liftφ : (𝒢 ⧸ K.toSubgroup) →* (𝒢 ⧸ K.toSubgroup) :=
    QuotientGroup.lift K.toSubgroup φ.toMonoidHom hle
  have : Finite (𝒢 ⧸ K.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  have hsurj : Function.Surjective liftφ := fun q ↦ by
    obtain ⟨x, rfl⟩ := hφ q
    exact ⟨QuotientGroup.mk x, rfl⟩
  exact MulEquiv.ofBijective liftφ ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

omit [CompactSpace 𝒢] [TotallyDisconnectedSpace 𝒢] in
private lemma natCard_continuousHom_eq_sum_epi
    (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢)
    (ℋ : ClosedSubgroup 𝒢) (K : Type w) [Group K] [Finite K]
    [TopologicalSpace K] [DiscreteTopology K]
    (γ : ↥ℋ →ₜ* K) [Fintype {L : Subgroup K // ∀ h : ℋ, γ h ∈ L}] :
    Nat.card {φ : 𝒢 →ₜ* K // ∀ h : ℋ, φ h = γ h} =
      ∑ L : {L : Subgroup K // ∀ h : ℋ, γ h ∈ L},
        Nat.card {φ : 𝒢 →ₜ* L.val // Function.Surjective φ ∧
            ∀ h : ℋ, φ h = ⟨γ h, L.property h⟩} := by
  have : Finite (𝒢 →ₜ* K) := finite_continuousMonoidHom_of_isTopologicallyFinitelyGenerated hfg K
  let equivSigma :
      {φ : 𝒢 →ₜ* K // ∀ h : ℋ, φ h = γ h} ≃
        Σ L : {L : Subgroup K // ∀ h : ℋ, γ h ∈ L},
          {φ : 𝒢 →ₜ* K // φ.toMonoidHom.range = L.val ∧ ∀ h : ℋ, φ h = γ h} :=
    { toFun := fun φ ↦ ⟨⟨φ.val.toMonoidHom.range, fun h ↦ ⟨h.val, φ.property h⟩⟩, ⟨φ.val, rfl,
        φ.property⟩⟩
      invFun := fun p ↦ ⟨p.2.val, p.2.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨⟨L, hL⟩, ⟨φ, hrange, hφ⟩⟩; dsimp only at hrange ⊢; subst hrange; rfl }
  have : ∀ L : {L : Subgroup K // ∀ h : ℋ, γ h ∈ L},
      Finite {φ : 𝒢 →ₜ* K // φ.toMonoidHom.range = L.val ∧ ∀ h : ℋ, φ h = γ h} :=
    fun _ ↦ Subtype.finite
  rw [Nat.card_congr equivSigma, Nat.card_sigma]
  refine Finset.sum_congr rfl fun L _ ↦ Nat.card_congr
    { toFun := fun ⟨φ, hrange, heval⟩ ↦
        ⟨⟨φ.toMonoidHom.codRestrict L.val (fun x ↦ hrange ▸ ⟨x, rfl⟩), φ.continuous.subtype_mk _⟩,
          ⟨fun ⟨y, hy⟩ ↦ by rw [← hrange] at hy; rcases hy with ⟨x, rfl⟩; exact ⟨x,
            Subtype.ext rfl⟩,
           fun h ↦ Subtype.ext (heval h)⟩⟩
      invFun := fun ⟨ψ, hsurj, heval⟩ ↦
        ⟨⟨L.val.subtype.comp ψ.toMonoidHom, continuous_subtypeVal.comp ψ.continuous⟩,
          ⟨by
            ext y
            simp only [MonoidHom.mem_range, MonoidHom.coe_comp, Function.comp_apply,
              Subgroup.coe_subtype]
            exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (ψ x).property, fun hy ↦ by
              obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩; exact ⟨x, congrArg Subtype.val hx⟩⟩,
           fun h ↦ congrArg Subtype.val (heval h)⟩⟩
      left_inv := fun _ ↦ Subtype.ext (ContinuousMonoidHom.ext fun _ ↦ rfl)
      right_inv := fun _ ↦ Subtype.ext (ContinuousMonoidHom.ext fun _ ↦ Subtype.ext rfl) }

omit [CompactSpace 𝒢] [TotallyDisconnectedSpace 𝒢] in
/-- Profinite inclusion-exclusion: equal continuous homomorphism fiber counts into all finite
discrete groups imply equal continuous epimorphism fiber counts into all finite discrete groups. -/
private lemma continuous_epi_count_eq_of_measureEq
    (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢)
    {ℋ₁ ℋ₂ : ClosedSubgroup 𝒢} (α : ↥ℋ₁ ≃ₜ* ↥ℋ₂)
    (hmeas : ∀ (K : Type v) [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
      (β : ↥ℋ₂ →ₜ* K),
      Nat.card {φ : 𝒢 →ₜ* K // ∀ h : ℋ₁, φ h = β (α h)} =
        Nat.card {φ : 𝒢 →ₜ* K // ∀ h : ℋ₂, φ h = β h}) :
    ∀ (K : Type w) [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
      (β : ↥ℋ₂ →ₜ* K),
      Nat.card {φ : 𝒢 →ₜ* K // Function.Surjective φ ∧ ∀ h : ℋ₁, φ h = β (α h)} =
        Nat.card {φ : 𝒢 →ₜ* K // Function.Surjective φ ∧ ∀ h : ℋ₂, φ h = β h} := by
  classical
  have hmeas_any : ∀ (K : Type w) [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
      (β : ↥ℋ₂ →ₜ* K),
      Nat.card {φ : 𝒢 →ₜ* K // ∀ h : ℋ₁, φ h = β (α h)} =
        Nat.card {φ : 𝒢 →ₜ* K // ∀ h : ℋ₂, φ h = β h} := by
    intro K _ _ _ _ β
    obtain ⟨K', _, _, ⟨e⟩⟩ := exists_finite_group_mulEquiv_in_universe.{w, v} (G := K)
    let : TopologicalSpace K' := ⊥
    have : DiscreteTopology K' := ⟨rfl⟩
    let ec : K ≃ₜ* K' :=
      ContinuousMulEquiv.mk e continuous_of_discreteTopology continuous_of_discreteTopology
    let β' : ↥ℋ₂ →ₜ* K' := ec.toContinuousMonoidHom.comp β
    have htr : ∀ (ℋ : ClosedSubgroup 𝒢) (γ : ↥ℋ →ₜ* K),
        Nat.card {φ : 𝒢 →ₜ* K // ∀ h : ℋ, φ h = γ h} =
          Nat.card {φ : 𝒢 →ₜ* K' // ∀ h : ℋ, φ h = ec (γ h)} := fun ℋ γ ↦
      Nat.card_congr
        { toFun := fun φ ↦ ⟨ec.toContinuousMonoidHom.comp φ.val, fun h ↦ by simp [φ.property h]⟩
          invFun := fun ψ ↦ ⟨ec.symm.toContinuousMonoidHom.comp ψ.val, fun h ↦ by
            simpa using congrArg ec.symm (ψ.property h)⟩
          left_inv := fun _ ↦ Subtype.ext (ContinuousMonoidHom.ext fun _ ↦ ec.symm_apply_apply _)
          right_inv := fun _ ↦ Subtype.ext (ContinuousMonoidHom.ext fun _ ↦ ec.apply_symm_apply _) }
    change Nat.card {φ : 𝒢 →ₜ* K // ∀ h : ℋ₁, φ h = (β.comp α.toContinuousMonoidHom) h} = _
    rw [htr ℋ₁ (β.comp α.toContinuousMonoidHom), htr ℋ₂ β]
    exact hmeas K' β'
  suffices h : ∀ (n : ℕ) (K : Type w) [Group K] [Finite K]
      [TopologicalSpace K] [DiscreteTopology K], Nat.card K = n →
      ∀ (β : ↥ℋ₂ →ₜ* K),
        Nat.card {φ : 𝒢 →ₜ* K // Function.Surjective φ ∧ ∀ h : ℋ₁, φ h = β (α h)} =
          Nat.card {φ : 𝒢 →ₜ* K // Function.Surjective φ ∧ ∀ h : ℋ₂, φ h = β h} from
    fun K _ _ _ _ β ↦ h (Nat.card K) K rfl β
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K _ _ _ _ hcard β
    let γ₁ : ↥ℋ₁ →ₜ* K := β.comp α.toContinuousMonoidHom
    have : Fintype {L : Subgroup K // ∀ h : ℋ₁, γ₁ h ∈ L} := Fintype.ofFinite _
    have : Fintype {L : Subgroup K // ∀ h : ℋ₂, β h ∈ L} := Fintype.ofFinite _
    have heq : Nat.card {φ : 𝒢 →ₜ* K // ∀ h : ℋ₁, φ h = γ₁ h} =
        Nat.card {φ : 𝒢 →ₜ* K // ∀ h : ℋ₂, φ h = β h} := hmeas_any K β
    rw [natCard_continuousHom_eq_sum_epi hfg ℋ₁ K γ₁,
      natCard_continuousHom_eq_sum_epi hfg ℋ₂ K β] at heq
    let eSub : {L : Subgroup K // ∀ h : ℋ₁, γ₁ h ∈ L} ≃ {L : Subgroup K // ∀ h : ℋ₂, β h ∈ L} :=
      { toFun := fun L ↦ ⟨L.val, fun h₂ ↦ by simpa [γ₁] using L.property (α.symm h₂)⟩
        invFun := fun L ↦ ⟨L.val, fun h₁ ↦ L.property (α h₁)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hreidx :
        ∑ L : {L : Subgroup K // ∀ h : ℋ₁, γ₁ h ∈ L},
          Nat.card {φ : 𝒢 →ₜ* L.val // Function.Surjective φ ∧
              ∀ h : ℋ₁, φ h = ⟨γ₁ h, L.property h⟩} =
        ∑ L : {L : Subgroup K // ∀ h : ℋ₂, β h ∈ L},
          Nat.card {φ : 𝒢 →ₜ* L.val // Function.Surjective φ ∧
            ∀ h : ℋ₁, φ h = ⟨β (α h), L.property (α h)⟩} := Fintype.sum_equiv eSub _ _ fun _ ↦ rfl
    rw [hreidx] at heq
    let topL : {L : Subgroup K // ∀ h : ℋ₂, β h ∈ L} := ⟨⊤, fun _ ↦ trivial⟩
    have htop : topL ∈ (Finset.univ : Finset {L : Subgroup K // ∀ h : ℋ₂, β h ∈ L}) :=
      Finset.mem_univ topL
    rw [← Finset.add_sum_erase _ _ htop, ← Finset.add_sum_erase _ _ htop] at heq
    have hsum_eq :
        ∑ L ∈ Finset.univ.erase topL,
          Nat.card {φ : 𝒢 →ₜ* L.val // Function.Surjective φ ∧
            ∀ h : ℋ₁, φ h = ⟨β (α h), L.property (α h)⟩} =
        ∑ L ∈ Finset.univ.erase topL,
          Nat.card {φ : 𝒢 →ₜ* L.val // Function.Surjective φ ∧
            ∀ h : ℋ₂, φ h = ⟨β h, L.property h⟩} := by
      refine Finset.sum_congr rfl fun L hL ↦ ?_
      have hlt : Nat.card L.val < n :=
        hcard ▸ natCard_subgroup_lt_of_ne_top fun h ↦ (Finset.mem_erase.mp hL).1 (Subtype.ext h)
      exact ih (Nat.card L.val) hlt L.val rfl ⟨β.toMonoidHom.codRestrict L.val L.property,
        β.continuous.subtype_mk _⟩
    rw [hsum_eq] at heq
    have htop_eq := Nat.add_right_cancel heq
    have htop_equiv : ∀ (ℋ : ClosedSubgroup 𝒢) (γ : ↥ℋ →ₜ* K),
        Nat.card {φ : 𝒢 →ₜ* (⊤ : Subgroup K) // Function.Surjective φ ∧
          ∀ h : ℋ, φ h = ⟨γ h, trivial⟩} =
        Nat.card {φ : 𝒢 →ₜ* K // Function.Surjective φ ∧ ∀ h : ℋ, φ h = γ h} := by
      intro ℋ γ
      let e : (⊤ : Subgroup K) ≃ₜ* K :=
        ContinuousMulEquiv.mk Subgroup.topEquiv continuous_subtypeVal (continuous_id.subtype_mk _)
      refine Nat.card_congr
        { toFun := fun φ ↦ ⟨e.toContinuousMonoidHom.comp φ.val,
            ⟨e.surjective.comp φ.property.1, fun h ↦ congrArg Subtype.val (φ.property.2 h)⟩⟩
          invFun := fun ψ ↦ ⟨e.symm.toContinuousMonoidHom.comp ψ.val,
            ⟨e.symm.surjective.comp ψ.property.1, fun h ↦ Subtype.ext (ψ.property.2 h)⟩⟩
          left_inv := fun _ ↦ Subtype.ext (ContinuousMonoidHom.ext fun _ ↦ Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext (ContinuousMonoidHom.ext fun _ ↦ rfl) }
    change Nat.card {φ : 𝒢 →ₜ* (⊤ : Subgroup K) // Function.Surjective φ ∧
        ∀ h : ℋ₁, φ h = ⟨γ₁ h, trivial⟩} =
      Nat.card {φ : 𝒢 →ₜ* (⊤ : Subgroup K) // Function.Surjective φ ∧
        ∀ h : ℋ₂, φ h = ⟨β h, trivial⟩} at htop_eq
    rwa [htop_equiv ℋ₁ γ₁, htop_equiv ℋ₂ β] at htop_eq

end IndexThreshold

/-- **Forward direction of the profinite orbit-extension theorem.** If a continuous isomorphism
`α : ℋ₁ ≃ₜ* ℋ₂` between closed subgroups of a topological group `𝒢` extends to a continuous
automorphism of `𝒢`, then it preserves continuous homomorphism fiber counts into every
topological group `K`. -/
theorem measureEq_of_continuousMulEquiv_extends
    {𝒢 : Type u} [Group 𝒢] [TopologicalSpace 𝒢]
    {ℋ₁ ℋ₂ : ClosedSubgroup 𝒢} (α : ↥ℋ₁ ≃ₜ* ↥ℋ₂)
    (hΘ : ∃ Θ : 𝒢 ≃ₜ* 𝒢, ∀ h : ℋ₁, Θ h = α h)
    (K : Type v) [Group K] [TopologicalSpace K] (β : ↥ℋ₂ →ₜ* K) :
    Nat.card {φ : 𝒢 →ₜ* K // ∀ h : ℋ₁, φ h = β (α h)} =
      Nat.card {φ : 𝒢 →ₜ* K // ∀ h : ℋ₂, φ h = β h} := by
  rcases hΘ with ⟨Θ, hΘ⟩
  refine Nat.card_congr
    { toFun := fun φ ↦ ⟨φ.val.comp Θ.symm.toContinuousMonoidHom, fun h₂ ↦ by
        have h1 : Θ.symm (h₂ : 𝒢) = (α.symm h₂ : 𝒢) := Θ.injective (by
          rw [Θ.apply_symm_apply, hΘ (α.symm h₂), α.apply_symm_apply])
        change φ.val (Θ.symm h₂) = β h₂
        rw [h1, φ.property (α.symm h₂), α.apply_symm_apply]⟩
      invFun := fun ψ ↦ ⟨ψ.val.comp Θ.toContinuousMonoidHom, fun h₁ ↦ by
        change ψ.val (Θ h₁) = β (α h₁)
        rw [hΘ h₁, ψ.property (α h₁)]⟩
      left_inv := fun φ ↦ Subtype.ext (ContinuousMonoidHom.ext fun x ↦ by
        change φ.val (Θ.symm (Θ x)) = φ.val x; rw [Θ.symm_apply_apply])
      right_inv := fun ψ ↦ Subtype.ext (ContinuousMonoidHom.ext fun x ↦ by
        change ψ.val (Θ (Θ.symm x)) = ψ.val x; rw [Θ.apply_symm_apply]) }

/-- **Garrido--Jaikin-Zapirain profinite orbit-extension theorem.** Let `𝒢` be a topologically
finitely generated profinite group and `α : ℋ₁ ≃ₜ* ℋ₂` a continuous isomorphism between closed
subgroups of `𝒢`. If for every finite discrete group `K` and every continuous homomorphism
`β : ℋ₂ →ₜ* K`, the homomorphism fibers `{φ : 𝒢 →ₜ* K | φ|_{ℋ₁} = β ∘ α}` and
`{φ : 𝒢 →ₜ* K | φ|_{ℋ₂} = β}` have the same cardinality, then `α` extends to a continuous
automorphism of `𝒢`. -/
theorem exists_continuousMulEquiv_extends_of_measureEq
    {𝒢 : Type u} [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢]
    [CompactSpace 𝒢] [TotallyDisconnectedSpace 𝒢]
    (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢)
    {ℋ₁ ℋ₂ : ClosedSubgroup 𝒢} (α : ↥ℋ₁ ≃ₜ* ↥ℋ₂)
    (hmeas : ∀ (K : Type v) [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
      (β : ↥ℋ₂ →ₜ* K),
      Nat.card {φ : 𝒢 →ₜ* K // ∀ h : ℋ₁, φ h = β (α h)} =
        Nat.card {φ : 𝒢 →ₜ* K // ∀ h : ℋ₂, φ h = β h}) :
    ∃ Θ : 𝒢 ≃ₜ* 𝒢, ∀ h : ℋ₁, Θ h = α h := by
  have hepi := continuous_epi_count_eq_of_measureEq.{u, v, u} hfg α hmeas
  refine exists_continuousMulEquiv_of_forall_indexThreshold hfg
    (fun h : ℋ₁ ↦ (h : 𝒢)) (fun h : ℋ₁ ↦ (α h : 𝒢)) fun n ↦ ?_
  let In := indexThreshold hfg n
  have : Finite (𝒢 ⧸ In.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  have : DiscreteTopology (𝒢 ⧸ In.toSubgroup) := QuotientGroup.discreteTopology In.isOpen'
  let K := profiniteKChar hfg (𝒢 ⧸ In.toSubgroup)
  have hKIn : K.toSubgroup ≤ In.toSubgroup := fun x hx ↦ by
    let πIn : 𝒢 →ₜ* (𝒢 ⧸ In.toSubgroup) := ⟨QuotientGroup.mk' In.toSubgroup, continuous_quot_mk⟩
    have h1 : πIn x = 1 :=
      (mem_profiniteKChar_iff hfg (𝒢 ⧸ In.toSubgroup)).mp hx πIn QuotientGroup.mk_surjective
    exact (QuotientGroup.eq_one_iff x).mp h1
  let Q := 𝒢 ⧸ K.toSubgroup
  have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  have : DiscreteTopology Q := QuotientGroup.discreteTopology K.isOpen'
  let πK : 𝒢 →ₜ* Q := ⟨QuotientGroup.mk' K.toSubgroup, continuous_quot_mk⟩
  let β : ↥ℋ₂ →ₜ* Q :=
    ⟨(QuotientGroup.mk' K.toSubgroup).comp ℋ₂.toSubgroup.subtype,
      continuous_quot_mk.comp continuous_subtypeVal⟩
  have : Finite (𝒢 →ₜ* Q) := finite_continuousMonoidHom_of_isTopologicallyFinitelyGenerated hfg Q
  have hpos : 0 < Nat.card {φ : 𝒢 →ₜ* Q // Function.Surjective φ ∧ ∀ h : ℋ₂, φ h = β h} :=
    Nat.card_pos_iff.mpr ⟨⟨πK, QuotientGroup.mk_surjective, fun _ ↦ rfl⟩, Subtype.finite⟩
  rw [← hepi Q β] at hpos
  obtain ⟨⟨φ, hφ_surj, hφ_eq⟩, _⟩ := Nat.card_pos_iff.mp hpos
  let fK : Q ≃* Q := mulEquivOfSurjectiveProfiniteKChar hfg (𝒢 ⧸ In.toSubgroup) φ hφ_surj
  refine ⟨descendMulEquivIndexThreshold hfg hKIn fK, fun h ↦ ?_⟩
  rw [descendMulEquivIndexThreshold_mk]
  have hfK : fK (QuotientGroup.mk h.val) = φ h.val := rfl
  rw [hfK, hφ_eq h]
  exact TauCeti.QuotientGroup.mapOfLE_mk hKIn (α h).val

/-- Characterization of when a continuous isomorphism between closed subgroups of a topologically
finitely generated profinite group extends to a continuous automorphism of the ambient group. -/
theorem continuousMulEquiv_extends_iff_measureEq
    {𝒢 : Type u} [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢]
    [CompactSpace 𝒢] [TotallyDisconnectedSpace 𝒢]
    (hfg : TauCeti.IsTopologicallyFinitelyGenerated 𝒢)
    {ℋ₁ ℋ₂ : ClosedSubgroup 𝒢} (α : ↥ℋ₁ ≃ₜ* ↥ℋ₂) :
    (∃ Θ : 𝒢 ≃ₜ* 𝒢, ∀ h : ℋ₁, Θ h = α h) ↔
    (∀ (K : Type v) [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
      (β : ↥ℋ₂ →ₜ* K),
      Nat.card {φ : 𝒢 →ₜ* K // ∀ h : ℋ₁, φ h = β (α h)} =
        Nat.card {φ : 𝒢 →ₜ* K // ∀ h : ℋ₂, φ h = β h}) :=
  ⟨fun hΘ K _ _ _ _ β ↦ measureEq_of_continuousMulEquiv_extends α hΘ K β,
    exists_continuousMulEquiv_extends_of_measureEq hfg α⟩

end ProfiniteGrp

/-! ### Section 3: Subgroup separability, LERF, and profinite completion closure -/

namespace Subgroup

/-- A subgroup `H` of `G` is separable (closed in the profinite topology) if and only if the
preimage of its closure in the profinite completion of `G` equals `H`. -/
theorem isSeparable_iff_comap_topologicalClosure_eq {G : Type u} [Group G] (H : Subgroup G) :
    H.IsSeparable ↔
      (H.map (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom).topologicalClosure.comap
        (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom = H := by
  let ηHom : G →* ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) :=
    (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom
  let η := ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G)
  constructor
  · intro hsep
    apply le_antisymm
    · intro g hg
      by_contra hgH
      obtain ⟨N, hN⟩ := (Subgroup.isSeparable_iff_exists_finiteIndexNormalSubgroup H).mp hsep g hgH
      let coord := TauCeti.ProfiniteCompletion.coordinateHom G N
      let S : Set (G ⧸ N.toSubgroup) := (H.map (QuotientGroup.mk' N.toSubgroup) : Set _)
      have hSclosed : IsClosed (coord ⁻¹' S) := by
        let : TopologicalSpace (G ⧸ N.toSubgroup) := ⊥
        have : DiscreteTopology (G ⧸ N.toSubgroup) := ⟨rfl⟩
        exact (isClosed_discrete S).preimage
          (TauCeti.ProfiniteCompletion.continuous_coordinateHom G N)
      have hsub : (H.map ηHom : Set _) ⊆ coord ⁻¹' S := by
        rintro _ ⟨h, hhH, rfl⟩
        change coord (η h) ∈ S
        rw [TauCeti.ProfiniteCompletion.coordinateHom_etaFn]
        exact ⟨h, hhH, rfl⟩
      have hgS : coord (η g) ∈ S := (closure_minimal hsub hSclosed) hg
      rw [TauCeti.ProfiniteCompletion.coordinateHom_etaFn] at hgS
      rcases hgS with ⟨h, hhH, hhg⟩
      have hdiff : h⁻¹ * g ∈ N.toSubgroup := (QuotientGroup.eq).mp hhg
      exact hN (Set.mem_mul.mpr ⟨h, hhH, h⁻¹ * g, hdiff, by group⟩)
    · intro h hhH
      exact Subgroup.le_topologicalClosure (H.map ηHom) ⟨h, hhH, rfl⟩
  · intro heq
    rw [Subgroup.isSeparable_iff_exists_finiteIndexNormalSubgroup]
    intro g hgH
    have hgnot : η g ∉ (H.map ηHom).topologicalClosure := fun hmem ↦ hgH (heq ▸ hmem)
    have hcl := (H.map ηHom).isClosed_topologicalClosure
    rw [Subgroup.eq_iInf_sup_openNormalSubgroup _ hcl, Subgroup.mem_iInf] at hgnot
    push Not at hgnot
    obtain ⟨U, hU⟩ := hgnot
    refine ⟨U.toFiniteIndexNormalSubgroup.comap ηHom, fun hmem ↦ hU ?_⟩
    rcases Set.mem_mul.mp hmem with ⟨h, hhH, n, hnN, rfl⟩
    have hηh : η h ∈ (H.map ηHom).topologicalClosure :=
      Subgroup.le_topologicalClosure (H.map ηHom) ⟨h, hhH, rfl⟩
    have hmul : η (h * n) = η h * η n := map_mul ηHom h n
    rw [hmul]
    exact Subgroup.mul_mem _
      ((le_sup_left : (H.map ηHom).topologicalClosure ≤ _) hηh)
      ((le_sup_right : U.toSubgroup ≤ _) hnN)

private noncomputable def completionClosureLift {G : Type u} [Group G] (H : Subgroup G) :
    ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H) →ₜ*
      ↥(H.map (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom).topologicalClosure := by
  let ηHom : G →* ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) :=
    (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom
  let Hbar : Subgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :=
    (H.map ηHom).topologicalClosure
  have : IsClosed (Hbar : Set (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G))) :=
    (H.map ηHom).isClosed_topologicalClosure
  let φ₀ : H →* ↥Hbar :=
    { toFun := fun h ↦ ⟨ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) h.val,
        Subgroup.le_topologicalClosure (H.map ηHom) ⟨h.val, h.property, rfl⟩⟩
      map_one' := Subtype.ext (map_one ηHom)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul ηHom _ _) }
  exact (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv H ↥Hbar).symm φ₀

private lemma coe_completionClosureLift_etaFn {G : Type u} [Group G] (H : Subgroup G) (h : H) :
    (completionClosureLift H (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) h) :
        ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) h.val := by
  unfold completionClosureLift
  exact congrArg Subtype.val
    (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn H _ _ h)

/-- **Profinite completion of a finitely generated subgroup in a LERF group.** If `G` is LERF and
`H ≤ G` is finitely generated, then the profinite completion of `H` is canonically topologically
isomorphic to the closure of `H` in the profinite completion of `G`. -/
noncomputable def completionContinuousMulEquivTopologicalClosure
    {G : Type u} [Group G] [Group.IsLERF G] (H : Subgroup G) (hH : H.FG) :
    ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H) ≃ₜ*
      ↥(H.map (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom).topologicalClosure := by
  let ηHom : G →* ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) :=
    (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom
  let η := ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G)
  let Hbar : Subgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :=
    (H.map ηHom).topologicalClosure
  have : IsClosed (Hbar : Set (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G))) :=
    (H.map ηHom).isClosed_topologicalClosure
  let Φ := completionClosureLift H
  have hΦ_eta : ∀ h : H, (Φ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) h)).val =
      η h.val :=
    coe_completionClosureLift_etaFn H
  have hsurj : Function.Surjective Φ := by
    refine TauCeti.ProfiniteCompletion.surjective_continuousMonoidHom_of_denseRange H Φ ?_
    rw [denseRange_iff_closure_range]
    ext u
    simp only [Set.mem_univ, iff_true, mem_closure_iff]
    intro W hW huW
    obtain ⟨V, hVopen, rfl⟩ := isOpen_induced_iff.mp hW
    obtain ⟨y, hyV, ⟨g, hgH, rfl⟩⟩ := mem_closure_iff.mp u.property V hVopen huW
    exact ⟨⟨η g, Subgroup.le_topologicalClosure (H.map ηHom) ⟨g, hgH, rfl⟩⟩, hyV, ⟨g, hgH⟩,
      Subtype.ext (hΦ_eta ⟨g, hgH⟩)⟩
  have hinj : Function.Injective Φ := by
    refine
      TauCeti.ProfiniteCompletion.injective_continuousMonoidHom_of_forall_exists_nhds_one_comap_le
        H Φ fun M ↦ ?_
    have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
    have : Group.FG M.toSubgroup := Subgroup.fg_of_index_ne_zero M.toSubgroup
    let K : Subgroup G := M.toSubgroup.map H.subtype
    have hKfg : K.FG := by
      refine (Group.fg_iff_subgroup_fg K).mp (Group.fg_of_surjective (f :=
        (H.subtype.comp M.toSubgroup.subtype).codRestrict K fun m ↦ ⟨m.val, m.property, rfl⟩) ?_)
      rintro ⟨_, ⟨m, hmM, rfl⟩⟩
      exact ⟨⟨m, hmM⟩, rfl⟩
    have hKsep : K.IsSeparable := hKfg.isSeparable
    have : Finite (H ⧸ M.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
    let C := {c : H ⧸ M.toSubgroup // c ≠ 1}
    have : Finite C := Subtype.finite
    have hsep_coset : ∀ c : C, ∃ N : FiniteIndexNormalSubgroup G,
        ∃ h : H, QuotientGroup.mk h = c.val ∧ h.val ∉ (K : Set G) * (N : Set G) := by
      intro c
      obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective c.val
      have hhM : h ∉ M.toSubgroup := fun hmem ↦
        c.property (hh ▸ (QuotientGroup.eq_one_iff h).mpr hmem)
      have hhK : h.val ∉ K := by
        rintro ⟨h', hh'M, hh'eq⟩; exact hhM (Subtype.ext hh'eq ▸ hh'M)
      obtain ⟨N, hN⟩ :=
        (Subgroup.isSeparable_iff_exists_finiteIndexNormalSubgroup K).mp hKsep h.val hhK
      exact ⟨N, h, hh, hN⟩
    choose N_fam hrep hrep_mk hrep_sep using hsep_coset
    let Nsub : Subgroup G := ⨅ c : C, (N_fam c).toSubgroup
    have : Nsub.Normal := Subgroup.normal_iInf_normal fun c ↦ (N_fam c).isNormal'
    have : Nsub.FiniteIndex := Subgroup.finiteIndex_iInf fun c ↦ inferInstance
    let N : FiniteIndexNormalSubgroup G := FiniteIndexNormalSubgroup.ofSubgroup Nsub
    let V : Set ↥Hbar := {u | TauCeti.ProfiniteCompletion.coordinateHom G N u.val = 1}
    have hc : @Continuous ↥Hbar (G ⧸ N.toSubgroup) inferInstance ⊥
        (fun u : ↥Hbar ↦ TauCeti.ProfiniteCompletion.coordinateHom G N u.val) :=
      @Continuous.comp _ _ _ inferInstance inferInstance ⊥ _ _
        (TauCeti.ProfiniteCompletion.continuous_coordinateHom G N) continuous_subtypeVal
    have hVnhds : V ∈ nhds (1 : ↥Hbar) :=
      (@Continuous.isOpen_preimage _ _ _ ⊥ _ hc {1} trivial).mem_nhds
        (map_one (TauCeti.ProfiniteCompletion.coordinateHom G N))
    refine ⟨V, hVnhds, fun h hhV ↦ ?_⟩
    have hcoord : TauCeti.ProfiniteCompletion.coordinateHom G N (η h.val) = 1 := by
      rw [← hΦ_eta h]; exact hhV
    rw [TauCeti.ProfiniteCompletion.coordinateHom_etaFn, QuotientGroup.eq_one_iff] at hcoord
    by_contra hhM
    let c : C := ⟨QuotientGroup.mk h, fun h1 ↦ hhM ((QuotientGroup.eq_one_iff h).mp h1)⟩
    have hdiff : hrep c * h⁻¹ ∈ M.toSubgroup := by
      have h1 : (hrep c)⁻¹ * h ∈ M.toSubgroup := (QuotientGroup.eq).mp (hrep_mk c)
      have h2 : h⁻¹ * hrep c ∈ M.toSubgroup := by
        simpa [mul_inv_rev] using M.toSubgroup.inv_mem h1
      simpa [mul_assoc] using M.isNormal'.conj_mem (h⁻¹ * hrep c) h2 h
    have hhN : h.val ∈ (N_fam c).toSubgroup := (Subgroup.mem_iInf.mp hcoord) c
    exact hrep_sep c (Set.mem_mul.mpr ⟨(hrep c * h⁻¹).val, ⟨hrep c * h⁻¹, hdiff, rfl⟩, h.val, hhN,
        by
      change (hrep c).val * h.val⁻¹ * h.val = (hrep c).val; group⟩)
  let eqv := MulEquiv.ofBijective Φ.toMonoidHom ⟨hinj, hsurj⟩
  exact ContinuousMulEquiv.mk eqv Φ.continuous
    (Φ.continuous.continuous_symm_of_equiv_compact_to_t2 (f := eqv.toEquiv))

/-- The canonical isomorphism `completion H ≃ₜ* H̄` is compatible with the completion maps `η_H`
and `η_G`. -/
@[simp, grind =]
theorem coe_completionContinuousMulEquivTopologicalClosure_etaFn
    {G : Type u} [Group G] [Group.IsLERF G] (H : Subgroup G) (hH : H.FG) (h : H) :
    (H.completionContinuousMulEquivTopologicalClosure hH
      (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) h) :
        ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) h.val := by
  unfold completionContinuousMulEquivTopologicalClosure
  exact coe_completionClosureLift_etaFn H h

end Subgroup

/-! ### Section 4: LERF measure-equivalence bridge and tuple profinite characterization -/

namespace Group

private noncomputable def profiniteCompletionMulEquiv {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    (α : H₁ ≃* H₂) :
    ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H₁) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H₂) := by
  let f := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv H₁
    (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H₂))).symm
    ((ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of H₂)).hom.comp α.toMonoidHom)
  let g := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv H₂
    (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H₁))).symm
    ((ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of H₁)).hom.comp α.symm.toMonoidHom)
  have hfg : g.comp f = ContinuousMonoidHom.id _ :=
    TauCeti.ProfiniteCompletion.continuousMonoidHom_ext H₁ fun h ↦ by
      change g (f (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H₁) h)) = _
      rw [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn]
      change g (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H₂) (α h)) = _
      rw [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn]
      simp; rfl
  have hgf : f.comp g = ContinuousMonoidHom.id _ :=
    TauCeti.ProfiniteCompletion.continuousMonoidHom_ext H₂ fun h ↦ by
      change f (g (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H₂) h)) = _
      rw [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn]
      change f (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H₁) (α.symm h)) = _
      rw [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn]
      simp; rfl
  let eqv : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H₁) ≃*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H₂) :=
    { f.toMonoidHom with
      invFun := g
      left_inv := fun x ↦ DFunLike.congr_fun hfg x
      right_inv := fun x ↦ DFunLike.congr_fun hgf x }
  exact ContinuousMulEquiv.mk eqv f.continuous g.continuous

private lemma profiniteCompletionMulEquiv_etaFn {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    (α : H₁ ≃* H₂) (h : H₁) :
    profiniteCompletionMulEquiv α (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H₁) h) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H₂) (α h) :=
  TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn H₁ _
    ((ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of H₂)).hom.comp α.toMonoidHom) h

private abbrev completionClosure {G : Type u} [Group G] (H : Subgroup G) :
    ClosedSubgroup (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :=
  let ηHom : G →* ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) :=
    (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom
  ⟨(H.map ηHom).topologicalClosure, (H.map ηHom).isClosed_topologicalClosure⟩

private lemma natCard_completion_restrict_eq {G : Type u} [Group G] [Group.IsLERF G]
    {H : Subgroup G} (hH : H.FG)
    {K : Type v} [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
    (γ : ↥(completionClosure H) →ₜ* K) :
    Nat.card {φ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) →ₜ* K //
      ∀ h : completionClosure H, φ h = γ h} =
    Nat.card {φ : G →* K // φ.comp H.subtype =
      TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv H K
        (γ.comp
          (H.completionContinuousMulEquivTopologicalClosure hH).toContinuousMonoidHom)} := by
  let ηHom : G →* ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) :=
    (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom
  let η := ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G)
  let eH : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H) ≃ₜ* ↥(completionClosure H) :=
    H.completionContinuousMulEquivTopologicalClosure hH
  let eqG := TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G K
  have heH : ∀ h : H, eH (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) h) =
      ⟨η h.val, Subgroup.le_topologicalClosure (H.map ηHom) ⟨h.val, h.property, rfl⟩⟩ := fun h ↦
    Subtype.ext (H.coe_completionContinuousMulEquivTopologicalClosure_etaFn hH h)
  refine Nat.card_congr
    { toFun := fun φ ↦ ⟨eqG φ.val, MonoidHom.ext fun h ↦ by
        simp only [eqG, MonoidHom.comp_apply, Subgroup.coe_subtype,
          TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply, ContinuousMonoidHom.coe_comp,
          Function.comp_apply]
        change φ.val (η h.val) = γ (eH (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) h))
        rw [heH h]
        exact φ.property ⟨η h.val, Subgroup.le_topologicalClosure (H.map ηHom)
          ⟨h.val, h.property, rfl⟩⟩⟩
      invFun := fun ψ ↦ ⟨eqG.symm ψ.val, fun h ↦ by
        let f₁ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H) →ₜ* K :=
          (eqG.symm ψ.val).comp
            ⟨(completionClosure H).toSubgroup.subtype.comp eH.toMulEquiv.toMonoidHom,
              continuous_subtypeVal.comp eH.continuous⟩
        let f₂ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H) →ₜ* K :=
          γ.comp eH.toContinuousMonoidHom
        have hfeq : f₁ = f₂ := TauCeti.ProfiniteCompletion.continuousMonoidHom_ext H fun x ↦ by
          have hψx := DFunLike.congr_fun ψ.property x
          simp only [MonoidHom.comp_apply, Subgroup.coe_subtype,
            TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply] at hψx
          have h1 : f₁ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) x) = ψ.val x.val := by
            change eqG.symm ψ.val (eH (ProfiniteGrp.ProfiniteCompletion.etaFn
                (GrpCat.of H) x)).val = _
            rw [H.coe_completionContinuousMulEquivTopologicalClosure_etaFn hH x]
            exact TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn G K ψ.val
                x.val
          exact h1.trans hψx
        simpa [f₁, f₂] using DFunLike.congr_fun hfeq (eH.symm h)⟩
      left_inv := fun φ ↦ Subtype.ext (eqG.symm_apply_apply φ.val)
      right_inv := fun ψ ↦ Subtype.ext (eqG.apply_symm_apply ψ.val) }

/-- **Discrete-to-profinite LERF bridge.** Let `G` be a finitely generated LERF group, `H₁, H₂ ≤ G`
finitely generated subgroups, and `α : H₁ ≃* H₂` an isomorphism. Then `α` preserves finite-group
homomorphism extension counts in `G` if and only if `α` extends to a continuous automorphism of
the profinite completion of `G`. -/
theorem measureEq_iff_exists_continuousMulEquiv_completion
    {G : Type u} [Group G] [Group.FG G] [Group.IsLERF G]
    {H₁ H₂ : Subgroup G} (hH₁ : H₁.FG) (hH₂ : H₂.FG) (α : H₁ ≃* H₂) :
    (∀ (K : Type v) [Group K] [Finite K] (β : H₂ →* K),
      Nat.card {φ : G →* K // φ.comp H₁.subtype = β.comp α.toMonoidHom} =
        Nat.card {φ : G →* K // φ.comp H₂.subtype = β}) ↔
    ∃ Θ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
        ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G),
      ∀ h : H₁,
        Θ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) h.val) =
          ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) (α h).val := by
  let 𝒢 := ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)
  let ηHom : G →* 𝒢 := (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom
  let η := ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G)
  let ℋ₁ := completionClosure H₁
  let ℋ₂ := completionClosure H₂
  let e₁ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H₁) ≃ₜ* ↥ℋ₁ :=
    H₁.completionContinuousMulEquivTopologicalClosure hH₁
  let e₂ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H₂) ≃ₜ* ↥ℋ₂ :=
    H₂.completionContinuousMulEquivTopologicalClosure hH₂
  let αhat : ↥ℋ₁ ≃ₜ* ↥ℋ₂ := (e₁.symm.trans (profiniteCompletionMulEquiv α)).trans e₂
  have hmem₁ : ∀ h : H₁, η h.val ∈ ℋ₁ := fun h ↦
    Subgroup.le_topologicalClosure (H₁.map ηHom) ⟨h.val, h.property, rfl⟩
  have hmem₂ : ∀ h : H₂, η h.val ∈ ℋ₂ := fun h ↦
    Subgroup.le_topologicalClosure (H₂.map ηHom) ⟨h.val, h.property, rfl⟩
  have he₁ : ∀ h : H₁,
      e₁ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H₁) h) = ⟨η h.val, hmem₁ h⟩ := fun h ↦
    Subtype.ext (H₁.coe_completionContinuousMulEquivTopologicalClosure_etaFn hH₁ h)
  have he₂ : ∀ h : H₂,
      e₂ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H₂) h) = ⟨η h.val, hmem₂ h⟩ := fun h ↦
    Subtype.ext (H₂.coe_completionContinuousMulEquivTopologicalClosure_etaFn hH₂ h)
  have hαhat : ∀ h : H₁, αhat ⟨η h.val, hmem₁ h⟩ = ⟨η (α h).val, hmem₂ (α h)⟩ := fun h ↦ by
    have h2 : e₁.symm ⟨η h.val, hmem₁ h⟩ =
        ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H₁) h :=
      e₁.symm_apply_eq.mpr (he₁ h).symm
    change e₂ (profiniteCompletionMulEquiv α (e₁.symm ⟨η h.val, hmem₁ h⟩)) = _
    rw [h2, profiniteCompletionMulEquiv_etaFn, he₂ (α h)]
  have hΘ_iff : (∃ Θ : 𝒢 ≃ₜ* 𝒢, ∀ h : ℋ₁, Θ h = αhat h) ↔
      ∃ Θ : 𝒢 ≃ₜ* 𝒢, ∀ h : H₁, Θ (η h.val) = η (α h).val := by
    refine ⟨fun ⟨Θ, hΘ⟩ ↦ ⟨Θ, fun h ↦ by
      simpa [hαhat h] using hΘ ⟨η h.val, hmem₁ h⟩⟩, fun ⟨Θ, hΘ⟩ ↦ ⟨Θ, fun h ↦ ?_⟩⟩
    let f₁ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H₁) →ₜ* 𝒢 :=
      Θ.toContinuousMonoidHom.comp
        ⟨ℋ₁.toSubgroup.subtype.comp e₁.toMulEquiv.toMonoidHom,
          continuous_subtypeVal.comp e₁.continuous⟩
    let f₂ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H₁) →ₜ* 𝒢 :=
      ⟨ℋ₂.toSubgroup.subtype.comp (αhat.toMulEquiv.toMonoidHom.comp e₁.toMulEquiv.toMonoidHom),
        continuous_subtypeVal.comp (αhat.continuous.comp e₁.continuous)⟩
    have hfeq : f₁ = f₂ := TauCeti.ProfiniteCompletion.continuousMonoidHom_ext H₁ fun x ↦ by
      change Θ (e₁ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H₁) x)).val =
        (αhat (e₁ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H₁) x))).val
      rw [he₁ x, hαhat x, hΘ x]
    simpa [f₁, f₂] using DFunLike.congr_fun hfeq (e₁.symm h)
  have hfg𝒢 : TauCeti.IsTopologicallyFinitelyGenerated 𝒢 :=
    TauCeti.ProfiniteCompletion.isTopologicallyFinitelyGenerated
  rw [← hΘ_iff, ProfiniteGrp.continuousMulEquiv_extends_iff_measureEq.{u, v} hfg𝒢 αhat]
  have hcomp_eq : ∀ (K : Type v) [Group K] [Finite K] [TopologicalSpace K] [DiscreteTopology K]
      (βhat : ↥ℋ₂ →ₜ* K),
      TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv H₁ K
        ((βhat.comp αhat.toContinuousMonoidHom).comp e₁.toContinuousMonoidHom) =
      (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv H₂ K
        (βhat.comp e₂.toContinuousMonoidHom)).comp α.toMonoidHom := by
    intro K _ _ _ _ βhat
    ext h
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply, ContinuousMonoidHom.coe_comp,
      Function.comp_apply]
    change βhat (αhat (e₁ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H₁) h))) =
      βhat (e₂ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H₂) (α h)))
    rw [he₁ h, he₂ (α h), hαhat h]
  constructor
  · intro hdisc K _ _ _ _ βhat
    have h1 := natCard_completion_restrict_eq hH₁ (βhat.comp αhat.toContinuousMonoidHom)
    have h2 := natCard_completion_restrict_eq hH₂ βhat
    rw [hcomp_eq K βhat] at h1
    change Nat.card {φ : 𝒢 →ₜ* K // ∀ h : ℋ₁, φ h = (βhat.comp αhat.toContinuousMonoidHom) h} = _
    rw [h1, h2]
    exact hdisc K _
  · intro hprof K _ _ β
    let : TopologicalSpace K := ⊥
    have : DiscreteTopology K := ⟨rfl⟩
    let βhat : ↥ℋ₂ →ₜ* K :=
      ((TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv H₂ K).symm β).comp
        e₂.symm.toContinuousMonoidHom
    have hβhat : TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv H₂ K
        (βhat.comp e₂.toContinuousMonoidHom) = β := by
      have hc : βhat.comp e₂.toContinuousMonoidHom =
          (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv H₂ K).symm β :=
        ContinuousMonoidHom.ext fun x ↦ by
          change ((TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv H₂ K).symm β)
            (e₂.symm (e₂ x)) = _
          rw [e₂.symm_apply_apply]
      rw [hc, Equiv.apply_symm_apply]
    have h1 := natCard_completion_restrict_eq hH₁ (βhat.comp αhat.toContinuousMonoidHom)
    have h2 := natCard_completion_restrict_eq hH₂ βhat
    rw [hcomp_eq K βhat, hβhat] at h1
    rw [hβhat] at h2
    rw [← h1, ← h2]
    exact hprof K βhat

/-- **Profinite tuple orbit characterization.** For a finitely generated group `Γ` and two tuples
`T, T' : ι → Γ`, the following five conditions are equivalent (for any fixed universe `v` of
finite test groups):

1. There exists a continuous automorphism of the profinite completion `Γ̂` carrying `η(T i)` to
   `η(T' i)` for all `i`.
2. For every finite group `G` and every `g : ι → G`, `homEvalCount T g = homEvalCount T' g`.
3. For every finite group `G` and every `g : ι → G`, `epiEvalCount T g = epiEvalCount T' g`.
4. For every finite group `G`, the images of `T` and `T'` under epimorphisms `Γ ↠ G` coincide.
5. For every finite group `G`, there is an automorphism of `Γ ⧸ K_Γ(G)` carrying `T i mod K_Γ(G)`
   to `T' i mod K_Γ(G)` for all `i`. -/
theorem tfae_tuple_measureEq {Γ : Type u} [Group Γ] [Group.FG Γ] {ι : Type w}
    (T T' : ι → Γ) :
    List.TFAE [
      ∃ Θ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ) ≃ₜ*
          ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ),
        ∀ i, Θ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Γ) (T i)) =
          ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Γ) (T' i),
      ∀ (G : Type v) [Group G] [Finite G] (g : ι → G),
        homEvalCount T g = homEvalCount T' g,
      ∀ (G : Type v) [Group G] [Finite G] (g : ι → G),
        epiEvalCount T g = epiEvalCount T' g,
      ∀ (G : Type v) [Group G] [Finite G],
        {g : ι → G | ∃ φ : Γ →* G, Function.Surjective φ ∧ φ ∘ T = g} =
        {g : ι → G | ∃ φ : Γ →* G, Function.Surjective φ ∧ φ ∘ T' = g},
      ∀ (G : Type v) [Group G] [Finite G],
        ∃ f : cofinalQuotient Γ G ≃* cofinalQuotient Γ G,
          ∀ i, f (QuotientGroup.mk (T i)) = QuotientGroup.mk (T' i)
    ] := by
  let 𝒢 := ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ)
  let ηHom : Γ →* 𝒢 := (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of Γ)).hom
  let η := ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Γ)
  tfae_have 1 → 2 := by
    rintro ⟨Θ, hΘ⟩ G _ _ g
    let : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    let eqG := TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv Γ G
    rw [homEvalCount_def, homEvalCount_def]
    refine Nat.card_congr
      { toFun := fun φ ↦ ⟨eqG ((eqG.symm φ.val).comp Θ.symm.toContinuousMonoidHom),
          funext fun i ↦ by
          have h1 : Θ.symm (η (T' i)) = η (T i) := Θ.symm_apply_eq.mpr (hΘ i).symm
          simp only [Function.comp_apply, eqG,
            TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply,
              ContinuousMonoidHom.coe_comp]
          change (eqG.symm φ.val) (Θ.symm (η (T' i))) = g i
          rw [h1, TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn]
          exact congrFun φ.property i⟩
        invFun := fun ψ ↦ ⟨eqG ((eqG.symm ψ.val).comp Θ.toContinuousMonoidHom),
          funext fun i ↦ by
          simp only [Function.comp_apply, eqG,
            TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply,
              ContinuousMonoidHom.coe_comp]
          change (eqG.symm ψ.val) (Θ (η (T i))) = g i
          rw [hΘ i, TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn]
          exact congrFun ψ.property i⟩
        left_inv := fun φ ↦ Subtype.ext (MonoidHom.ext fun x ↦ by
          simp only [eqG, Equiv.symm_apply_apply,
            TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply,
              ContinuousMonoidHom.coe_comp,
            Function.comp_apply]
          change (eqG.symm φ.val) (Θ.symm (Θ (η x))) = φ.val x
          rw [Θ.symm_apply_apply,
            TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn])
        right_inv := fun ψ ↦ Subtype.ext (MonoidHom.ext fun x ↦ by
          simp only [eqG, Equiv.symm_apply_apply,
            TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply,
              ContinuousMonoidHom.coe_comp,
            Function.comp_apply]
          change (eqG.symm ψ.val) (Θ (Θ.symm (η x))) = ψ.val x
          rw [Θ.apply_symm_apply,
            TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn]) }
  tfae_have 2 → 3 := (homEvalCount_eq_iff_epiEvalCount_eq T T').mp
  tfae_have 3 → 4 := by
    intro hepi G _ _
    ext g; simp only [Set.mem_ofPred_eq]
    have hpos : ∀ U : ι → Γ,
        (∃ φ : Γ →* G, Function.Surjective φ ∧ φ ∘ U = g) ↔ 0 < epiEvalCount U g := fun U ↦ by
      rw [epiEvalCount_def, Nat.card_pos_iff]
      exact ⟨fun ⟨φ, h1, h2⟩ ↦ ⟨⟨φ, h1, h2⟩, Subtype.finite⟩, fun ⟨⟨φ, h1, h2⟩, _⟩ ↦ ⟨φ, h1, h2⟩⟩
    rw [hpos T, hpos T', hepi G g]
  tfae_have 4 → 5 := by
    intro him G _ _
    have : Finite (cofinalQuotient Γ G) := cofinalQuotient_finite Γ G
    obtain ⟨Q', _, _, ⟨e⟩⟩ :=
      exists_finite_group_mulEquiv_in_universe.{u, v} (G := cofinalQuotient Γ G)
    have hmem : (fun i ↦ e (QuotientGroup.mk (T i))) ∈
        {g : ι → Q' | ∃ φ : Γ →* Q', Function.Surjective φ ∧ φ ∘ T = g} :=
      ⟨e.toMonoidHom.comp (QuotientGroup.mk' (KCharacteristicSubgroup Γ G)),
        e.surjective.comp QuotientGroup.mk_surjective, rfl⟩
    rw [him Q'] at hmem
    rcases hmem with ⟨φ', hφ'_surj, hφ'_eval⟩
    let φ : Γ →* cofinalQuotient Γ G := e.symm.toMonoidHom.comp φ'
    have hφ_surj : Function.Surjective φ := e.symm.surjective.comp hφ'_surj
    let finv : cofinalQuotient Γ G ≃* cofinalQuotient Γ G :=
      (QuotientGroup.quotientMulEquivOfEq
        (ker_eq_KCharacteristicSubgroup_of_surjective hφ_surj).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
    refine ⟨finv.symm, fun i ↦ ?_⟩
    rw [MulEquiv.symm_apply_eq]; symm
    have hi : φ' (T' i) = e (QuotientGroup.mk (T i)) := congrFun hφ'_eval i
    change e.symm (φ' (T' i)) = QuotientGroup.mk (T i)
    rw [hi, e.symm_apply_apply]
  tfae_have 5 → 1 := by
    intro haut
    have hfg𝒢 : TauCeti.IsTopologicallyFinitelyGenerated 𝒢 :=
      TauCeti.ProfiniteCompletion.isTopologicallyFinitelyGenerated
    refine ProfiniteGrp.exists_continuousMulEquiv_of_forall_indexThreshold hfg𝒢
      (fun i ↦ η (T i)) (fun i ↦ η (T' i)) fun n ↦ ?_
    let In := ProfiniteGrp.indexThreshold hfg𝒢 n
    have : Finite (𝒢 ⧸ In.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
    have : DiscreteTopology (𝒢 ⧸ In.toSubgroup) := QuotientGroup.discreteTopology In.isOpen'
    obtain ⟨G', _, _, ⟨eG⟩⟩ :=
      exists_finite_group_mulEquiv_in_universe.{u, v} (G := 𝒢 ⧸ In.toSubgroup)
    let : TopologicalSpace G' := ⊥
    have : DiscreteTopology G' := ⟨rfl⟩
    obtain ⟨f, hf⟩ := haut G'
    let K𝒢 := ProfiniteGrp.profiniteKChar hfg𝒢 G'
    have hK𝒢_le : K𝒢.toSubgroup ≤ In.toSubgroup := fun x hx ↦ by
      let πG' : 𝒢 →ₜ* G' := ⟨eG.toMonoidHom.comp (QuotientGroup.mk' In.toSubgroup),
        (continuous_of_discreteTopology (f := eG)).comp continuous_quot_mk⟩
      have h1 : πG' x = 1 := (ProfiniteGrp.mem_profiniteKChar_iff hfg𝒢 G').mp hx πG'
        (eG.surjective.comp QuotientGroup.mk_surjective)
      exact (QuotientGroup.eq_one_iff x).mp (eG.injective (by simpa [πG'] using h1))
    let q : Γ →* 𝒢 ⧸ K𝒢.toSubgroup := (QuotientGroup.mk' K𝒢.toSubgroup).comp ηHom
    have hq_surj : Function.Surjective q := fun y ↦ by
      have hdiscK : DiscreteTopology (𝒢 ⧸ K𝒢.toSubgroup) :=
        QuotientGroup.discreteTopology K𝒢.isOpen'
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      have hopen : IsOpen ((QuotientGroup.mk' K𝒢.toSubgroup) ⁻¹' {QuotientGroup.mk x}) :=
        continuous_quot_mk.isOpen_preimage _ (@isOpen_discrete _ _ hdiscK _)
      obtain ⟨_, hmem, g, rfl⟩ :=
        (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of Γ)).inter_open_nonempty
          _ hopen ⟨x, rfl⟩
      exact ⟨g, hmem⟩
    have hq_ker : q.ker = KCharacteristicSubgroup Γ G' := by
      ext g
      rw [MonoidHom.mem_ker, mem_KCharacteristicSubgroup]
      change (QuotientGroup.mk (η g) : 𝒢 ⧸ K𝒢.toSubgroup) = 1 ↔ _
      rw [QuotientGroup.eq_one_iff, ProfiniteGrp.mem_profiniteKChar_iff]
      let eqG' := TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv Γ G'
      refine ⟨fun h φ hφ ↦ ?_, fun h φhat hφhat ↦ ?_⟩
      · have hsurj : Function.Surjective (eqG'.symm φ) := fun y ↦ by
          obtain ⟨z, rfl⟩ := hφ y
          exact ⟨η z, TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn _ _ _ z⟩
        have h1 := h (eqG'.symm φ) hsurj
        rwa [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn] at h1
      · have hsurj : Function.Surjective (eqG' φhat) := fun y ↦ by
          obtain ⟨x, hx⟩ := hφhat y
          obtain ⟨_, hmem, z, rfl⟩ :=
            (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of Γ)).inter_open_nonempty
              _ (φhat.continuous.isOpen_preimage {y} (isOpen_discrete _)) ⟨x, hx⟩
          exact ⟨z, by rw [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply]; exact hmem⟩
        have h1 := h (eqG' φhat) hsurj
        rwa [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply] at h1
    let eQ : cofinalQuotient Γ G' ≃* (𝒢 ⧸ K𝒢.toSubgroup) :=
      (QuotientGroup.quotientMulEquivOfEq hq_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective q hq_surj)
    let f𝒢 : (𝒢 ⧸ K𝒢.toSubgroup) ≃* (𝒢 ⧸ K𝒢.toSubgroup) := (eQ.symm.trans f).trans eQ
    have hf𝒢 : ∀ g : Γ, f𝒢 (QuotientGroup.mk (η g)) = eQ (f (QuotientGroup.mk g)) := fun g ↦ by
      have heQ : eQ (QuotientGroup.mk g) = QuotientGroup.mk (η g) := rfl
      change eQ (f (eQ.symm (QuotientGroup.mk (η g)))) = _; rw [← heQ, eQ.symm_apply_apply]
    refine ⟨ProfiniteGrp.descendMulEquivIndexThreshold hfg𝒢 hK𝒢_le f𝒢, fun i ↦ ?_⟩
    rw [ProfiniteGrp.descendMulEquivIndexThreshold_mk, hf𝒢 (T i), hf i]
    exact TauCeti.QuotientGroup.mapOfLE_mk hK𝒢_le (η (T' i))
  tfae_finish

end Group
