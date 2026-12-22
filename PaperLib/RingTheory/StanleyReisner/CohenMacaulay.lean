module

public import PaperLib.RingTheory.CohenMacaulay.Unmixed.Defs
public import PaperLib.RingTheory.StanleyReisner.ShellableCM

import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.Basic
import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.KrullDimension
import PaperLib.RingTheory.CohenMacaulay.Equidimensional
import PaperLib.RingTheory.CohenMacaulay.Unmixed.Macaulay
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.RingTheory.CohenMacaulay.Basic
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.CohenMacaulay.Localization
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Module

/-!
# Heights, Unmixedness, Purity, and One-Dimensional Edge Rings in Stanley–Reisner Theory

This module develops the bridge between simplicial combinatorics (heights of edge ideals,
unmixedness and purity of Cohen–Macaulay face rings, and shellability/connectivity of
`1`-dimensional complexes) and the Cohen–Macaulay property (`TauCeti.Ring.IsCohenMacaulay`),
building on `PaperLib.RingTheory.StanleyReisner.ShellableCM`:

1. **Heights of graph edge ideals**:
   `SimpleGraph.height_edgeIdeal` (`(G.edgeIdeal k).height = G.vertexCoverNum`, using
   `MvPolynomial.height_coordVarIdeal` from `PaperLib.RingTheory.StanleyReisner.ShellableCM`),
   and the dimension–height identities `SimpleGraph.height_edgeIdeal_add_ringKrullDim_edgeRing` and
   `SimpleGraph.height_edgeIdeal_add_indepNum`.
2. **Unmixedness and purity of Cohen–Macaulay Stanley–Reisner and edge rings**:
   Every graph edge ideal `G.edgeIdeal k` over a field is radical and hence unmixed
   (`SimpleGraph.isUnmixed_edgeIdeal`), and if all maximal independent sets of `G` have equal
   cardinality `α`, then `G.edgeIdeal k` is height-unmixed of height `Nat.card V - α`
   (`SimpleGraph.isHeightUnmixed_edgeIdeal_of_forall_maximal_isIndepSet`). Conversely, if
   `K.StanleyReisnerRing k` (or `G.EdgeRing k`) is Cohen–Macaulay, then all maximal faces of `K`
   (respectively maximal independent sets of `G`) have equal cardinality, and any nonvoid `K` is
   pure (`PreAbstractSimplicialComplex.exists_isPure_of_isCohenMacaulay_stanleyReisnerRing`,
   `SimpleGraph.card_eq_of_isCohenMacaulay_edgeRing`).
3. **One-dimensional complexes and graph edge rings**:
   For `1`-dimensional abstract simplicial complexes on finite vertex sets, shellability is
   characterized by purity and preconnectedness of the `1`-skeleton
   (`AbstractSimplicialComplex.isShellable_one_iff_preconnected`,
   `AbstractSimplicialComplex.isShellable_one_iff_connected`), yielding
   `SimpleGraph.isCohenMacaulay_edgeRing_of_indepComplex` via `ShellableCM`.
4. **Domain-authentic witnesses over `ℚ`**:
   Positive and negative Cohen–Macaulayness witnesses on `Fin 3` and `Fin 4` over `ℚ`.

## Main declarations

* `SimpleGraph.height_edgeIdeal`, `SimpleGraph.height_edgeIdeal_add_ringKrullDim_edgeRing`,
  `SimpleGraph.height_edgeIdeal_add_indepNum`
* `PreAbstractSimplicialComplex.card_eq_of_isCohenMacaulay_stanleyReisnerRing`,
  `PreAbstractSimplicialComplex.exists_isPure_of_isCohenMacaulay_stanleyReisnerRing`,
  `AbstractSimplicialComplex.card_eq_of_isCohenMacaulay_stanleyReisnerRing`,
  `AbstractSimplicialComplex.exists_isPure_of_isCohenMacaulay_stanleyReisnerRing`,
  `SimpleGraph.card_eq_of_isCohenMacaulay_edgeRing`, `SimpleGraph.isUnmixed_edgeIdeal`,
  `SimpleGraph.isHeightUnmixed_edgeIdeal_of_forall_maximal_isIndepSet`
* `AbstractSimplicialComplex.isShellable_one_iff_preconnected`,
  `AbstractSimplicialComplex.isShellable_one_iff_connected`,
  `SimpleGraph.isCohenMacaulay_edgeRing_of_indepComplex`
* `AbstractSimplicialComplex.isCohenMacaulay_stanleyReisnerRing_simplexBoundary_fin_three`,
  `SimpleGraph.twoDisjointEdgesCompl`, `SimpleGraph.twoDisjointEdgesCompl_def`,
  `SimpleGraph.not_isCohenMacaulay_edgeRing_twoDisjointEdgesCompl`,
  `PreAbstractSimplicialComplex.edgePlusVertexFinThree`,
  `PreAbstractSimplicialComplex.edgePlusVertexFinThree_def`,
  `PreAbstractSimplicialComplex.not_isCohenMacaulay_stanleyReisnerRing_edgePlusVertexFinThree`

## References

* Imran Anwar, Mughees Ghayas, Azhar Javed, *Cohen--Macaulayness of
  $\mathrm{Inc}(\mathbb{N})$-Invariant Chains of Edge Ideals*, arXiv:2609.03566 (2026) (source
  licensed under CC0 1.0).
-/

public section

open scoped BigOperators

namespace SimpleGraph

section HeightAndUnmixed

variable (k : Type*) [Field k] {V : Type*} [Finite V]

/-- Over a field `k` and finite vertex type `V`, the height of `G.edgeIdeal k` equals the vertex
cover number `G.vertexCoverNum`. -/
theorem height_edgeIdeal (G : SimpleGraph V) : (G.edgeIdeal k).height = G.vertexCoverNum := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hCcard, hCvc⟩ := G.vertexCoverNum_exists
    have hle : G.edgeIdeal k ≤ MvPolynomial.coordVarIdeal k C := by
      rw [edgeIdeal_def, Ideal.span_le]
      rintro _ ⟨u, v, hadj, rfl⟩
      rcases hCvc hadj with hu | hv
      · have huX : MvPolynomial.X u ∈ MvPolynomial.coordVarIdeal k C := by
          rw [MvPolynomial.coordVarIdeal_def]
          exact Ideal.subset_span ⟨u, hu, rfl⟩
        exact Ideal.mul_mem_right _ _ huX
      · have hvX : MvPolynomial.X v ∈ MvPolynomial.coordVarIdeal k C := by
          rw [MvPolynomial.coordVarIdeal_def]
          exact Ideal.subset_span ⟨v, hv, rfl⟩
        exact Ideal.mul_mem_left _ _ hvX
    calc (G.edgeIdeal k).height
        ≤ (MvPolynomial.coordVarIdeal k C).height := Ideal.height_mono hle
      _ = C.ncard := MvPolynomial.height_coordVarIdeal k C
      _ = C.encard := (Set.toFinite C).cast_ncard_eq
      _ = G.vertexCoverNum := hCcard
  · rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun p hp ↦ ?_
    have : p.IsPrime := hp.isPrime
    let C : Set V := {v : V | MvPolynomial.X v ∈ p}
    have hCvc : G.IsVertexCover C :=
      (G.edgeIdeal_le_iff_isVertexCover_of_isPrime (R := k) inferInstance).mp hp.le
    have hCp : MvPolynomial.coordVarIdeal k C ≤ p := by
      rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨v, hv, rfl⟩
      exact hv
    calc G.vertexCoverNum
        ≤ C.encard := hCvc.vertexCoverNum_le
      _ = C.ncard := (Set.toFinite C).cast_ncard_eq.symm
      _ = (MvPolynomial.coordVarIdeal k C).height := (MvPolynomial.height_coordVarIdeal k C).symm
      _ ≤ p.height := Ideal.height_mono hCp

/-- Over a field `k` and finite vertex type `V`,
`(G.edgeIdeal k).height + ringKrullDim (G.EdgeRing k) = Nat.card V`. -/
theorem height_edgeIdeal_add_ringKrullDim_edgeRing (G : SimpleGraph V) :
    ((G.edgeIdeal k).height : WithBot ℕ∞) + ringKrullDim (G.EdgeRing k) = Nat.card V := by
  rw [height_edgeIdeal, add_comm, G.ringKrullDim_edgeRing_add_vertexCoverNum k]

/-- Over a field `k` and finite vertex type `V`,
`(G.edgeIdeal k).height + G.indepNum = Nat.card V`. -/
theorem height_edgeIdeal_add_indepNum (G : SimpleGraph V) :
    (G.edgeIdeal k).height + G.indepNum = Nat.card V := by
  rw [height_edgeIdeal, G.vertexCoverNum_add_indepNum_eq_natCard]

/-- Over a field `k` and finite vertex type `V`, every graph edge ideal `G.edgeIdeal k` is
unmixed (`Ideal.IsUnmixed`), as it is radical. -/
theorem isUnmixed_edgeIdeal (G : SimpleGraph V) : (G.edgeIdeal k).IsUnmixed := by
  have : IsNoetherianRing (MvPolynomial V k) := MvPolynomial.isNoetherianRing
  rw [Ideal.isUnmixed_iff_subset]
  intro p hp
  obtain ⟨_, x, rfl⟩ := AssociatedPrimes.mem_iff.mp hp
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  set I := G.edgeIdeal k
  set q₀ : Ideal (MvPolynomial V k) :=
    ((⊥ : Submodule _ (MvPolynomial V k ⧸ I)).colon {Ideal.Quotient.mk I a}).radical
  have hq₀Prime : q₀.IsPrime := hp.isPrime
  have hrad : I.radical = I := G.radical_edgeIdeal k
  have ha : a ∉ I := fun ha ↦ hq₀Prime.ne_top ((Ideal.eq_top_iff_one q₀).mpr
    (Ideal.le_radical (by
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
      change Ideal.Quotient.mk I (1 * a) = 0
      rw [one_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact ha)))
  have hIq₀ : I ≤ q₀ := fun r hr ↦ Ideal.le_radical (by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    change Ideal.Quotient.mk I (r * a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right a I hr)
  have hsub : (q₀ : Set (MvPolynomial V k)) ⊆ ⋃ q ∈ I.minimalPrimes, (q : Set _) := by
    intro z hz
    obtain ⟨n, hn⟩ := hz
    have hzn : z ^ n ∈ (⊥ : Submodule _ (MvPolynomial V k ⧸ I)).colon {Ideal.Quotient.mk I a} := hn
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hzn
    change Ideal.Quotient.mk I (z ^ n * a) = 0 at hzn
    rw [Ideal.Quotient.eq_zero_iff_mem] at hzn
    have hmul : (z * a) ^ n ∈ I := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp only [pow_zero, one_mul] at hzn
        exact absurd hzn ha
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
        rw [mul_pow, show z ^ (m + 1) * a ^ (m + 1) = (z ^ (m + 1) * a) * a ^ m by ring]
        exact Ideal.mul_mem_right (a ^ m) I hzn
    have hza : z * a ∈ I := (G.isRadical_edgeIdeal k) ⟨n, hmul⟩
    have hnot_all : ¬ ∀ q ∈ I.minimalPrimes, a ∈ q := fun hall ↦ ha (by
      rw [← hrad, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
      exact hall)
    push Not at hnot_all
    obtain ⟨q, hq, haq⟩ := hnot_all
    exact Set.mem_biUnion hq ((hq.isPrime.mem_or_mem (hq.le hza)).resolve_right haq)
  obtain ⟨q, hq, hq₀q⟩ := (Ideal.subset_union_prime_finite
    I.finite_minimalPrimes_of_isNoetherianRing 0 0 (fun _ hq _ _ ↦ hq.isPrime)).mp hsub
  exact (le_antisymm (hq.2 ⟨hq₀Prime, hIq₀⟩ hq₀q) hq₀q) ▸ hq

end HeightAndUnmixed

end SimpleGraph

namespace PreAbstractSimplicialComplex

section PurityOfCM

variable {k : Type*} [Field k] {V : Type*} [Finite V]

private lemma maximal_face_isFacet {K : PreAbstractSimplicialComplex V} {F : Finset V}
    (hF : Maximal (· ∈ K) F) : K.faceIdeal.IsFacet (F : Set V) := by
  rw [LowerSet.isFacet_iff]
  refine ⟨coe_mem_faceIdeal_iff.mpr (Or.inr hF.prop), fun T hT hFT ↦ ?_⟩
  have hTfin := Set.toFinite T
  have hTne : hTfin.toFinset.Nonempty := by
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hF.prop).1
    exact ⟨v, hTfin.mem_toFinset.mpr (hFT (Finset.mem_coe.mpr hv))⟩
  have hTK : hTfin.toFinset ∈ K := by
    rw [← hTfin.coe_toFinset] at hT
    exact (coe_mem_faceIdeal_iff.mp hT).resolve_left hTne.ne_empty
  have hsub : F ⊆ hTfin.toFinset := fun v hv ↦ hTfin.mem_toFinset.mpr (hFT (Finset.mem_coe.mpr hv))
  have hle : hTfin.toFinset ≤ F := hF.2 hTK hsub
  exact fun v hv ↦ Finset.mem_coe.mpr (hle (hTfin.mem_toFinset.mpr hv))

private lemma ringKrullDim_quotient_minimalPrime_face {K : PreAbstractSimplicialComplex V}
    {F : Finset V} (hF : Maximal (· ∈ K) F) :
    let A := K.StanleyReisnerRing k
    (F.card : WithBot ℕ∞) =
      ringKrullDim (A ⧸ (MvPolynomial.coordVarIdeal k (F : Set V)ᶜ).map
        (MvPolynomial.stanleyReisnerMk k K.faceIdeal).toRingHom) := by
  have hFfac : K.faceIdeal.IsFacet (F : Set V) := maximal_face_isFacet hF
  have hleI : MvPolynomial.stanleyReisnerIdeal k K.faceIdeal ≤
      MvPolynomial.coordVarIdeal k (F : Set V)ᶜ :=
    PaperLib.MvPolynomial.stanleyReisnerIdeal_le_coordVarIdeal_compl k
      (LowerSet.isFacet_iff.mp hFfac).1
  have hcoe : (⇑(MvPolynomial.stanleyReisnerMk k K.faceIdeal).toRingHom :
      MvPolynomial V k → K.StanleyReisnerRing k) =
      Ideal.Quotient.mk (MvPolynomial.stanleyReisnerIdeal k K.faceIdeal) :=
    funext fun x ↦ by
      rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.stanleyReisnerMk_def]; rfl
  have hmap : (MvPolynomial.coordVarIdeal k (F : Set V)ᶜ).map
      (MvPolynomial.stanleyReisnerMk k K.faceIdeal).toRingHom =
      (MvPolynomial.coordVarIdeal k (F : Set V)ᶜ).map
        (Ideal.Quotient.mk (MvPolynomial.stanleyReisnerIdeal k K.faceIdeal)) := by
    simp only [Ideal.map, hcoe]
  change (F.card : WithBot ℕ∞) =
    ringKrullDim ((MvPolynomial V k ⧸ MvPolynomial.stanleyReisnerIdeal k K.faceIdeal) ⧸
      (MvPolynomial.coordVarIdeal k (F : Set V)ᶜ).map
        (MvPolynomial.stanleyReisnerMk k K.faceIdeal).toRingHom)
  rw [hmap, ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hleI),
    PaperLib.MvPolynomial.ringKrullDim_quotient_coordVarIdeal_compl,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_coe_set_eq, Set.ncard_coe_finset]

omit [Finite V] in
private lemma isMaximal_homogMaximalIdeal {K : PreAbstractSimplicialComplex V} :
    ((MvPolynomial.coordVarIdeal k Set.univ).map
      (MvPolynomial.stanleyReisnerMk k K.faceIdeal).toRingHom).IsMaximal := by
  have hle : MvPolynomial.stanleyReisnerIdeal k K.faceIdeal ≤
      MvPolynomial.coordVarIdeal k (∅ : Set V)ᶜ :=
    PaperLib.MvPolynomial.stanleyReisnerIdeal_le_coordVarIdeal_compl k
      (LowerSet.empty_mem_iff_ne_bot.mpr K.faceIdeal_ne_bot)
  have hcoe : (⇑(MvPolynomial.stanleyReisnerMk k K.faceIdeal).toRingHom :
      MvPolynomial V k → K.StanleyReisnerRing k) =
      Ideal.Quotient.mk (MvPolynomial.stanleyReisnerIdeal k K.faceIdeal) :=
    funext fun x ↦ by
      rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.stanleyReisnerMk_def]; rfl
  have hmap : (MvPolynomial.coordVarIdeal k (∅ : Set V)ᶜ).map
      (MvPolynomial.stanleyReisnerMk k K.faceIdeal).toRingHom =
      (MvPolynomial.coordVarIdeal k (∅ : Set V)ᶜ).map
        (Ideal.Quotient.mk (MvPolynomial.stanleyReisnerIdeal k K.faceIdeal)) := by
    simp only [Ideal.map, hcoe]
  rw [← Set.compl_empty, hmap]
  have heq2 : (MvPolynomial V k ⧸ MvPolynomial.coordVarIdeal k (∅ : Set V)ᶜ) ≃+* k :=
    (PaperLib.MvPolynomial.quotientCoordVarIdealComplAlgEquiv k (∅ : Set V)).toRingEquiv.trans
      (MvPolynomial.isEmptyRingEquiv k ↥(∅ : Set V))
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  change IsField ((MvPolynomial V k ⧸ MvPolynomial.stanleyReisnerIdeal k K.faceIdeal) ⧸
    (MvPolynomial.coordVarIdeal k (∅ : Set V)ᶜ).map
      (Ideal.Quotient.mk (MvPolynomial.stanleyReisnerIdeal k K.faceIdeal)))
  exact ((DoubleQuot.quotQuotEquivQuotOfLE hle).trans heq2).toMulEquiv.isField
    (Field.toIsField k)

private lemma ringKrullDim_quotient_eq_height_homog {K : PreAbstractSimplicialComplex V}
    (hCM : TauCeti.Ring.IsCohenMacaulay (K.StanleyReisnerRing k))
    (P : Ideal (K.StanleyReisnerRing k)) (hP : P ∈ minimalPrimes (K.StanleyReisnerRing k))
    (m : Ideal (K.StanleyReisnerRing k)) [m.IsMaximal] (hPm : P ≤ m) :
    ringKrullDim (K.StanleyReisnerRing k ⧸ P) = (m.height : WithBot ℕ∞) := by
  let A := K.StanleyReisnerRing k
  have : IsNoetherianRing A := Ideal.Quotient.isNoetherianRing _
  have : P.IsPrime := hP.1.1
  let Am := Localization.AtPrime m
  have : IsNoetherianRing Am := IsLocalization.isNoetherianRing m.primeCompl Am inferInstance
  let Q : Ideal Am := P.map (algebraMap A Am)
  have hdisj : Disjoint (m.primeCompl : Set A) P :=
    Set.disjoint_left.mpr fun _ hx hxp ↦ hx (hPm hxp)
  have hQprime : Q.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl Am P inferInstance hdisj
  have hQmin : Q ∈ minimalPrimes Am := by
    refine ⟨⟨hQprime, bot_le⟩, fun R ⟨hR, _⟩ hRQ ↦ ?_⟩
    let R₀ : Ideal A := R.comap (algebraMap A Am)
    have hR₀ : R₀.IsPrime := hR.comap (algebraMap A Am)
    have hR₀P : R₀ ≤ P := by
      calc R₀ ≤ Q.comap (algebraMap A Am) := Ideal.comap_mono hRQ
        _ = P := by
          rw [← Ideal.under_def]
          exact IsLocalization.under_map_of_isPrime_disjoint m.primeCompl Am inferInstance hdisj
    have hPR₀ : P ≤ R₀ := hP.2 ⟨hR₀, bot_le⟩ hR₀P
    calc Q = P.map (algebraMap A Am) := rfl
      _ ≤ R₀.map (algebraMap A Am) := Ideal.map_mono hPR₀
      _ = R := IsLocalization.map_under m.primeCompl Am R
  have hcmₘ : Module.IsCohenMacaulay Am Am :=
    TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization m
  have hdim_cm : ringKrullDim (Am ⧸ Q) = (m.height : WithBot ℕ∞) := by
    have h := Module.IsCohenMacaulay.height_add_ringKrullDim_quotient hcmₘ Q
    rw [Ideal.height_eq_zero_iff.2 hQmin, WithBot.coe_zero, zero_add,
      IsLocalization.AtPrime.ringKrullDim_eq_height m Am] at h
    exact h
  let M : Ideal (A ⧸ P) := m.map (Ideal.Quotient.mk P)
  have hMmax : M.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have e := DoubleQuot.quotQuotEquivQuotOfLE hPm
    let _ : Field (A ⧸ m) := Ideal.Quotient.field m
    exact e.toMulEquiv.isField (Field.toIsField (A ⧸ m))
  have hcomapM : M.comap (Ideal.Quotient.mk P) = m := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hPm]
  let f : A ⧸ P →+* Am ⧸ Q := Ideal.quotientMap Q (algebraMap A Am) Ideal.le_comap_map
  let _ : Algebra (A ⧸ P) (Am ⧸ Q) := f.toAlgebra
  have hloc : IsLocalization.AtPrime (Am ⧸ Q) M := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u, hu⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
      have ha : a ∈ m.primeCompl := fun ham ↦ hu (Ideal.mem_map_of_mem _ ham)
      exact (IsLocalization.map_units Am ⟨a, ha⟩).map (Ideal.Quotient.mk Q)
    · intro z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨⟨a, ⟨s, hs⟩⟩, hy⟩ := IsLocalization.surj m.primeCompl y
      have hsM : Ideal.Quotient.mk P s ∈ M.primeCompl := fun hsm ↦ hs (hcomapM ▸ hsm)
      refine ⟨⟨Ideal.Quotient.mk P a, ⟨Ideal.Quotient.mk P s, hsM⟩⟩, ?_⟩
      change Ideal.Quotient.mk Q y * Ideal.Quotient.mk Q (algebraMap A Am s) =
        Ideal.Quotient.mk Q (algebraMap A Am a)
      rw [← map_mul, hy]
    · intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk Q (algebraMap A Am a) =
        Ideal.Quotient.mk Q (algebraMap A Am b) at hxy
      rw [Ideal.Quotient.eq, ← map_sub,
        IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl Am] at hxy
      obtain ⟨s, hs, hsa⟩ := hxy
      have hsM : Ideal.Quotient.mk P s ∈ M.primeCompl := fun hsm ↦ hs (hcomapM ▸ hsm)
      refine ⟨⟨Ideal.Quotient.mk P s, hsM⟩, ?_⟩
      change Ideal.Quotient.mk P s * Ideal.Quotient.mk P a =
        Ideal.Quotient.mk P s * Ideal.Quotient.mk P b
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub]
      exact hsa
  have hdim_loc : ringKrullDim (Am ⧸ Q) = (M.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height M (Am ⧸ Q)
  have : IsDomain (A ⧸ P) := (Ideal.Quotient.isDomain_iff_prime P).mpr inferInstance
  have : IrreducibleSpace (PrimeSpectrum (A ⧸ P)) :=
    PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr
      (by rw [nilradical_eq_zero]; exact Ideal.isPrime_bot)
  have hdim_ft : (M.height : WithBot ℕ∞) = ringKrullDim (A ⧸ P) :=
    TauCeti.height_eq_ringKrullDim_of_isMaximal k M
  rw [← hdim_ft, ← hdim_loc, hdim_cm]

/-- Over a field `k` and finite vertex type `V`, if `K.StanleyReisnerRing k` is Cohen–Macaulay,
then any two maximal faces of `K` have the same cardinality. -/
theorem card_eq_of_isCohenMacaulay_stanleyReisnerRing {K : PreAbstractSimplicialComplex V}
    (hCM : TauCeti.Ring.IsCohenMacaulay (K.StanleyReisnerRing k))
    {F₁ F₂ : Finset V} (hF₁ : Maximal (· ∈ K) F₁) (hF₂ : Maximal (· ∈ K) F₂) :
    F₁.card = F₂.card := by
  let A := K.StanleyReisnerRing k
  let m : Ideal A := (MvPolynomial.coordVarIdeal k Set.univ).map
    (MvPolynomial.stanleyReisnerMk k K.faceIdeal).toRingHom
  have hm_max : m.IsMaximal := isMaximal_homogMaximalIdeal (k := k)
  have hmin1 : (MvPolynomial.coordVarIdeal k (F₁ : Set V)ᶜ).map
      (MvPolynomial.stanleyReisnerMk k K.faceIdeal).toRingHom ∈ minimalPrimes A := by
    rw [PaperLib.MvPolynomial.minimalPrimes_stanleyReisnerRing]
    exact ⟨(F₁ : Set V), LowerSet.mem_facets_iff.mpr (maximal_face_isFacet hF₁), rfl⟩
  have hmin2 : (MvPolynomial.coordVarIdeal k (F₂ : Set V)ᶜ).map
      (MvPolynomial.stanleyReisnerMk k K.faceIdeal).toRingHom ∈ minimalPrimes A := by
    rw [PaperLib.MvPolynomial.minimalPrimes_stanleyReisnerRing]
    exact ⟨(F₂ : Set V), LowerSet.mem_facets_iff.mpr (maximal_face_isFacet hF₂), rfl⟩
  have hle1 : (MvPolynomial.coordVarIdeal k (F₁ : Set V)ᶜ).map
      (MvPolynomial.stanleyReisnerMk k K.faceIdeal).toRingHom ≤ m :=
    Ideal.map_mono (MvPolynomial.coordVarIdeal_mono k (Set.subset_univ _))
  have hle2 : (MvPolynomial.coordVarIdeal k (F₂ : Set V)ᶜ).map
      (MvPolynomial.stanleyReisnerMk k K.faceIdeal).toRingHom ≤ m :=
    Ideal.map_mono (MvPolynomial.coordVarIdeal_mono k (Set.subset_univ _))
  have hd1 := ringKrullDim_quotient_eq_height_homog hCM _ hmin1 m hle1
  have hd2 := ringKrullDim_quotient_eq_height_homog hCM _ hmin2 m hle2
  rw [← ringKrullDim_quotient_minimalPrime_face hF₁] at hd1
  rw [← ringKrullDim_quotient_minimalPrime_face hF₂] at hd2
  exact_mod_cast (hd1.trans hd2.symm)

/-- Over a field `k` and finite vertex type `V`, if `K` is nonvoid and `K.StanleyReisnerRing k`
is Cohen–Macaulay, then `K` is pure of some dimension `d : ℕ`. -/
theorem exists_isPure_of_isCohenMacaulay_stanleyReisnerRing
    {K : PreAbstractSimplicialComplex V} (hK : K ≠ ⊥)
    (hCM : TauCeti.Ring.IsCohenMacaulay (K.StanleyReisnerRing k)) :
    ∃ d : ℕ, K.IsPure d := by
  classical
  have hfin : K.faces.Finite := Set.Finite.subset (Set.toFinite _) (Set.subset_univ _)
  obtain ⟨F₀, hF₀mem, hF₀max⟩ := hfin.exists_maximalFor id K.faces (by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hK (SetLike.ext fun σ ↦ by
      change σ ∈ K.faces ↔ False
      rw [hemp]; rfl))
  have hF₀ : Maximal (· ∈ K) F₀ := ⟨hF₀mem, fun τ hτ hle ↦ hF₀max hτ hle⟩
  refine ⟨F₀.card - 1, isPure_iff.mpr fun σ hσ ↦ ?_⟩
  have hfin_above : {τ ∈ K.faces | σ ⊆ τ}.Finite :=
    hfin.subset (Set.sep_subset _ _)
  obtain ⟨F, ⟨hFK, hσF⟩, hFmax⟩ := hfin_above.exists_maximalFor id _ ⟨σ, hσ, Finset.Subset.rfl⟩
  have hF : Maximal (· ∈ K) F := ⟨hFK, fun τ hτ hle ↦ hFmax ⟨hτ, hσF.trans hle⟩ hle⟩
  have hcard : F.card = F₀.card :=
    card_eq_of_isCohenMacaulay_stanleyReisnerRing hCM hF hF₀
  have hpos : 0 < F₀.card := Finset.card_pos.mpr (K.isRelLowerSet_faces hF₀mem).1
  exact ⟨F, hFK, hσF, by omega⟩

end PurityOfCM

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

section PurityOfCM

variable {k : Type*} [Field k] {V : Type*} [Finite V]

/-- Over a field `k` and finite vertex type `V`, if `K.StanleyReisnerRing k` is Cohen–Macaulay,
then any two maximal faces of `K` have the same cardinality. -/
theorem card_eq_of_isCohenMacaulay_stanleyReisnerRing {K : AbstractSimplicialComplex V}
    (hCM : TauCeti.Ring.IsCohenMacaulay (K.StanleyReisnerRing k))
    {F₁ F₂ : Finset V} (hF₁ : Maximal (· ∈ K) F₁) (hF₂ : Maximal (· ∈ K) F₂) :
    F₁.card = F₂.card :=
  PreAbstractSimplicialComplex.card_eq_of_isCohenMacaulay_stanleyReisnerRing hCM hF₁ hF₂

/-- Over a field `k` and finite vertex type `V`, if `K.StanleyReisnerRing k` is Cohen–Macaulay,
then `K` is pure of some dimension `d : ℕ`. -/
theorem exists_isPure_of_isCohenMacaulay_stanleyReisnerRing
    {K : AbstractSimplicialComplex V}
    (hCM : TauCeti.Ring.IsCohenMacaulay (K.StanleyReisnerRing k)) :
    ∃ d : ℕ, K.IsPure d := by
  by_cases hV : IsEmpty V
  · refine ⟨0, PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_⟩
    obtain ⟨v, _⟩ := (K.isRelLowerSet_faces hσ).1
    exact (IsEmpty.false v).elim
  · obtain ⟨v⟩ := not_isEmpty_iff.mp hV
    have hne : K.toPreAbstractSimplicialComplex ≠ ⊥ := fun hbot ↦ by
      have hmem : ({v} : Finset V) ∈ K.toPreAbstractSimplicialComplex := K.singleton_mem v
      rw [hbot] at hmem
      exact hmem.elim
    exact PreAbstractSimplicialComplex.exists_isPure_of_isCohenMacaulay_stanleyReisnerRing hne hCM

end PurityOfCM

end AbstractSimplicialComplex

namespace SimpleGraph

section PurityAndUnmixed

variable {k : Type*} [Field k] {V : Type*} [Finite V]

/-- Over a field `k` and finite vertex type `V`, if `G.EdgeRing k` is Cohen–Macaulay, then any two
maximal independent sets of `G` have the same cardinality. -/
theorem card_eq_of_isCohenMacaulay_edgeRing {G : SimpleGraph V}
    (hCM : TauCeti.Ring.IsCohenMacaulay (G.EdgeRing k))
    {I₁ I₂ : Finset V}
    (hI₁ : Maximal (fun S : Finset V ↦ G.IsIndepSet (S : Set V)) I₁)
    (hI₂ : Maximal (fun S : Finset V ↦ G.IsIndepSet (S : Set V)) I₂) :
    I₁.card = I₂.card := by
  by_cases hV : IsEmpty V
  · have h1 : I₁ = ∅ := Finset.eq_empty_of_isEmpty I₁
    have h2 : I₂ = ∅ := Finset.eq_empty_of_isEmpty I₂
    subst h1
    subst h2
    rfl
  · obtain ⟨v⟩ := not_isEmpty_iff.mp hV
    have hCM_SR : TauCeti.Ring.IsCohenMacaulay (G.indepComplex.StanleyReisnerRing k) :=
      (G.edgeRingAlgEquivStanleyReisnerRing k).toRingEquiv.isCohenMacaulay
    have hne_of_max : ∀ I : Finset V,
        Maximal (fun S : Finset V ↦ G.IsIndepSet (S : Set V)) I → I.Nonempty := fun I hI ↦ by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      have hsub := hI.2 (by simp : G.IsIndepSet (({v} : Finset V) : Set V))
        (Finset.empty_subset _)
      exact Finset.notMem_empty v (hsub (Finset.mem_singleton_self v))
    have hF₁ : Maximal (· ∈ G.indepComplex) I₁ :=
      ⟨mem_indepComplex_iff.mpr ⟨hne_of_max I₁ hI₁, hI₁.prop⟩,
        fun _ hτ hle ↦ hI₁.2 (mem_indepComplex_iff.mp hτ).2 hle⟩
    have hF₂ : Maximal (· ∈ G.indepComplex) I₂ :=
      ⟨mem_indepComplex_iff.mpr ⟨hne_of_max I₂ hI₂, hI₂.prop⟩,
        fun _ hτ hle ↦ hI₂.2 (mem_indepComplex_iff.mp hτ).2 hle⟩
    exact AbstractSimplicialComplex.card_eq_of_isCohenMacaulay_stanleyReisnerRing hCM_SR hF₁ hF₂

/-- Over a field `k` and finite vertex type `V`, if every maximal independent set of `G` has
cardinality `α`, then `G.edgeIdeal k` is height-unmixed of height `Nat.card V - α`. -/
theorem isHeightUnmixed_edgeIdeal_of_forall_maximal_isIndepSet (G : SimpleGraph V) (α : ℕ)
    (hα : ∀ S : Finset V, Maximal (fun T : Finset V ↦ G.IsIndepSet (T : Set V)) S → S.card = α) :
    (G.edgeIdeal k).IsHeightUnmixed (Nat.card V - α) := by
  classical
  rw [Ideal.isHeightUnmixed_iff_minimalPrimes]
  refine ⟨G.isUnmixed_edgeIdeal k, fun p hp ↦ ?_⟩
  rw [G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet k,
    PaperLib.MvPolynomial.minimalPrimes_stanleyReisnerIdeal] at hp
  obtain ⟨S, hSfac, rfl⟩ := hp
  have hSfin := Set.toFinite S
  have hSmax : Maximal (fun T : Finset V ↦ G.IsIndepSet (T : Set V)) hSfin.toFinset := by
    refine ⟨?_, fun T hT hle ↦ ?_⟩
    · simpa [hSfin.coe_toFinset] using
        (LowerSet.isFacet_iff.mp (LowerSet.mem_facets_iff.mp hSfac)).1
    · have hTF : (T : Set V) ∈ G.indepLowerSet := mem_indepLowerSet_iff.mpr hT
      have hST : S ⊆ (T : Set V) := by
        simpa [hSfin.coe_toFinset] using Finset.coe_subset.mpr hle
      have hTS : (T : Set V) ⊆ S :=
        (LowerSet.isFacet_iff.mp (LowerSet.mem_facets_iff.mp hSfac)).2 hTF hST
      exact fun v hv ↦ hSfin.mem_toFinset.mpr (hTS (Finset.mem_coe.mpr hv))
  have hScard : S.ncard = α := by
    rw [← hSfin.coe_toFinset, Set.ncard_coe_finset]
    exact hα hSfin.toFinset hSmax
  rw [MvPolynomial.height_coordVarIdeal, Set.ncard_compl, hScard]

end PurityAndUnmixed

end SimpleGraph

namespace AbstractSimplicialComplex

section OneDimShellable

private lemma exists_edge_crossing_of_walk {V : Type*} {G : SimpleGraph V}
    {S : Finset V} {u v : V} (hu : u ∈ S) (hv : v ∉ S) (w : G.Walk u v) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  classical
  induction w with
  | nil => exact absurd hu hv
  | @cons a b c hab wbc ih =>
    by_cases hb : b ∈ S
    · exact ih hb hv
    · exact ⟨a, hu, b, hb, hab⟩

/-- A `1`-dimensional abstract simplicial complex `K` on a finite vertex set `V` is shellable of
dimension `1` if and only if `K` is pure of dimension `1` and its `1`-skeleton `K.oneSkeleton` is
preconnected. -/
theorem isShellable_one_iff_preconnected {V : Type*} [Finite V]
    (K : AbstractSimplicialComplex V) :
    K.IsShellable 1 ↔ K.IsPure 1 ∧ K.oneSkeleton.Preconnected := by
  classical
  constructor
  · intro hK
    have hpure : K.IsPure 1 := (isShellable_def K 1).mp hK |>.isPure
    refine ⟨hpure, fun u v ↦ ?_⟩
    obtain ⟨m, F, hF, hKeq⟩ := isShellable_iff.mp hK
    have hreach : ∀ k : ℕ, ∀ (hk : k < m), ∀ w ∈ F ⟨k, hk⟩,
        ∀ z₀ ∈ F ⟨0, Nat.zero_lt_of_lt hk⟩, K.oneSkeleton.Reachable z₀ w := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk w hw z₀ hz₀
        by_cases hk0 : k = 0
        · subst hk0
          by_cases heq : z₀ = w
          · exact heq ▸ SimpleGraph.Reachable.refl z₀
          · have hmem : ({z₀, w} : Finset V) ∈ K := by
              rw [← K.mem_toPreAbstractSimplicialComplex, hKeq,
                PreAbstractSimplicialComplex.mem_ofFacets_iff]
              exact ⟨Finset.insert_nonempty z₀ {w}, ⟨0, hk⟩,
                Finset.insert_subset_iff.mpr ⟨hz₀, Finset.singleton_subset_iff.mpr hw⟩⟩
            exact (oneSkeleton_adj.mpr ⟨heq, hmem⟩).reachable
        · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
          obtain ⟨y, hyR⟩ := hF.restrictionSet_nonempty (j := ⟨k, hk⟩) hk_pos
          obtain ⟨hyFj, i, hik, hier⟩ :=
            PreAbstractSimplicialComplex.mem_restrictionSet_iff_erase_subset.mp hyR
          obtain ⟨z, hzFj, hzFi⟩ : ∃ z, z ∈ F ⟨k, hk⟩ ∧ z ∈ F i := by
            have hcard : (F ⟨k, hk⟩).card = 2 :=
              (PreAbstractSimplicialComplex.isShellingOrder_iff.mp hF).1 ⟨k, hk⟩
            have hne : ((F ⟨k, hk⟩).erase y).Nonempty := Finset.card_pos.mp (by
              rw [Finset.card_erase_of_mem hyFj, hcard]; decide)
            obtain ⟨z, hz⟩ := hne
            exact ⟨z, Finset.mem_of_mem_erase hz, hier hz⟩
          have hz₀z : K.oneSkeleton.Reachable z₀ z :=
            ih i.val hik (Nat.lt_trans hik hk) z hzFi z₀ hz₀
          have hzw : K.oneSkeleton.Reachable z w := by
            by_cases heq : z = w
            · exact heq ▸ SimpleGraph.Reachable.refl z
            · have hmem : ({z, w} : Finset V) ∈ K := by
                rw [← K.mem_toPreAbstractSimplicialComplex, hKeq,
                  PreAbstractSimplicialComplex.mem_ofFacets_iff]
                exact ⟨Finset.insert_nonempty z {w}, ⟨k, hk⟩,
                  Finset.insert_subset_iff.mpr ⟨hzFj, Finset.singleton_subset_iff.mpr hw⟩⟩
              exact (oneSkeleton_adj.mpr ⟨heq, hmem⟩).reachable
          exact hz₀z.trans hzw
    obtain ⟨eu, huK, hu_sub, _⟩ := PreAbstractSimplicialComplex.isPure_iff.mp hpure {u}
      (K.singleton_mem u)
    obtain ⟨ev, hvK, hv_sub, _⟩ := PreAbstractSimplicialComplex.isPure_iff.mp hpure {v}
      (K.singleton_mem v)
    rw [hKeq, PreAbstractSimplicialComplex.mem_ofFacets_iff] at huK hvK
    obtain ⟨_, ju, hju⟩ := huK
    obtain ⟨_, jv, hjv⟩ := hvK
    have hm_pos : 0 < m := Nat.zero_lt_of_lt ju.isLt
    have hcard0 : 0 < (F ⟨0, hm_pos⟩).card := by
      rw [(PreAbstractSimplicialComplex.isShellingOrder_iff.mp hF).1 ⟨0, hm_pos⟩]
      decide
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hcard0
    have hzu := hreach ju.val ju.isLt u (hju (hu_sub (Finset.mem_singleton_self u))) z₀ hz₀
    have hzv := hreach jv.val jv.isLt v (hjv (hv_sub (Finset.mem_singleton_self v))) z₀ hz₀
    exact hzu.symm.trans hzv
  · rintro ⟨hpure, hconn⟩
    rw [isShellable_iff]
    by_cases hV : IsEmpty V
    · refine ⟨0, Fin.elim0,
        PreAbstractSimplicialComplex.isShellingOrder_iff_finset.mpr
          ⟨fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i⟩,
        SetLike.ext fun σ ↦ ?_⟩
      rw [PreAbstractSimplicialComplex.ofFacets_zero]
      refine ⟨fun hσ ↦ ?_, False.elim⟩
      obtain ⟨v, _⟩ := (K.isRelLowerSet_faces hσ).1
      exact (IsEmpty.false v).elim
    · obtain ⟨v₀⟩ := not_isEmpty_iff.mp hV
      let E : Finset (Finset V) := (Set.toFinite {e : Finset V | e ∈ K ∧ e.card = 2}).toFinset
      have hmemE : ∀ e : Finset V, e ∈ E ↔ e ∈ K ∧ e.card = 2 := fun e ↦
        (Set.toFinite {e : Finset V | e ∈ K ∧ e.card = 2}).mem_toFinset
      obtain ⟨e₀, he₀K, _, he₀card⟩ := PreAbstractSimplicialComplex.isPure_iff.mp hpure {v₀}
        (K.singleton_mem v₀)
      have he₀E : e₀ ∈ E := (hmemE e₀).mpr ⟨he₀K, he₀card⟩
      have hex_list : ∀ n : ℕ, ∀ L : List (Finset V),
          L.Nodup → L ≠ [] → (∀ e ∈ L, e ∈ E) →
          (∀ k : Fin L.length, 0 < k.val → ∃ i : Fin L.length, i < k ∧
            (L[i] ∩ L[k]).Nonempty) →
          E.card - L.length = n →
          ∃ L' : List (Finset V), L'.Nodup ∧ (∀ e : Finset V, e ∈ E ↔ e ∈ L') ∧
            (∀ k : Fin L'.length, 0 < k.val → ∃ i : Fin L'.length, i < k ∧
              (L'[i] ∩ L'[k]).Nonempty) := by
        intro n
        induction n with
        | zero =>
          intro L hnodup _ hsub hchain hdiff
          have hle_len : L.length ≤ E.card := by
            rw [← List.toFinset_card_of_nodup hnodup]
            exact Finset.card_le_card fun e he ↦ hsub e (List.mem_toFinset.mp he)
          have hcard_eq : L.toFinset.card = E.card := by
            rw [List.toFinset_card_of_nodup hnodup]
            omega
          have hfin_eq : L.toFinset = E :=
            Finset.eq_of_subset_of_card_le (fun e he ↦ hsub e (List.mem_toFinset.mp he))
              hcard_eq.ge
          refine ⟨L, hnodup, fun e ↦ ?_, hchain⟩
          rw [← List.mem_toFinset, hfin_eq]
        | succ n ih =>
          intro L hnodup hne hsub hchain hdiff
          have hle_len : L.length ≤ E.card := by
            rw [← List.toFinset_card_of_nodup hnodup]
            exact Finset.card_le_card fun e he ↦ hsub e (List.mem_toFinset.mp he)
          have hlt_len : L.length < E.card := by omega
          have hssub : L.toFinset ⊂ E := Finset.ssubset_iff_subset_ne.mpr
            ⟨fun e he ↦ hsub e (List.mem_toFinset.mp he), fun heq ↦ by
              have := congrArg Finset.card heq
              rw [List.toFinset_card_of_nodup hnodup] at this
              omega⟩
          obtain ⟨e₁, he₁E, he₁L⟩ := Finset.exists_of_ssubset hssub
          rw [List.mem_toFinset] at he₁L
          let S : Finset V := L.toFinset.biUnion id
          obtain ⟨eh, et, rfl⟩ := List.exists_cons_of_ne_nil hne
          have hadd_card : (eh :: et).length + (n + 1) = E.card := by omega
          have hehE : eh ∈ E := hsub eh (by simp)
          have heh_pos : 0 < eh.card := by rw [(hmemE eh).mp hehE |>.2]; decide
          obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp heh_pos
          have hu₀S : u₀ ∈ S := Finset.mem_biUnion.mpr ⟨eh, List.mem_toFinset.mpr (by simp), hu₀⟩
          have he₁_pos : 0 < e₁.card := by rw [(hmemE e₁).mp he₁E |>.2]; decide
          obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp he₁_pos
          have hex_next : ∃ e_next ∈ E, e_next ∉ eh :: et ∧ ∃ e_prev ∈ eh :: et,
              (e_prev ∩ e_next).Nonempty := by
            by_cases hv₁S : v₁ ∈ S
            · obtain ⟨ep, hepL, hv₁ep⟩ := Finset.mem_biUnion.mp hv₁S
              exact ⟨e₁, he₁E, he₁L, ep, List.mem_toFinset.mp hepL,
                ⟨v₁, Finset.mem_inter.mpr ⟨hv₁ep, hv₁⟩⟩⟩
            · obtain ⟨w⟩ := hconn u₀ v₁
              obtain ⟨x, hxS, y, hyS, hadj⟩ := exists_edge_crossing_of_walk hu₀S hv₁S w
              obtain ⟨ep, hepL, hxep⟩ := Finset.mem_biUnion.mp hxS
              have hexyE : ({x, y} : Finset V) ∈ E := by
                rw [hmemE]
                obtain ⟨hxy_ne, hxyK⟩ := oneSkeleton_adj.mp hadj
                exact ⟨hxyK, Finset.card_pair hxy_ne⟩
              have hexy_notL : ({x, y} : Finset V) ∉ eh :: et := fun hmem ↦
                hyS (Finset.mem_biUnion.mpr ⟨{x, y}, List.mem_toFinset.mpr hmem, by simp⟩)
              exact ⟨{x, y}, hexyE, hexy_notL, ep, List.mem_toFinset.mp hepL,
                ⟨x, Finset.mem_inter.mpr ⟨hxep, by simp⟩⟩⟩
          obtain ⟨enext, henextE, henextL, eprev, heprevL, hinter⟩ := hex_next
          let L1 := (eh :: et) ++ [enext]
          have hnodup1 : L1.Nodup := List.nodup_append.mpr
            ⟨hnodup, List.nodup_singleton _, fun _ ha b hb hab ↦ henextL (by
              rw [List.mem_singleton] at hb
              subst hb
              subst hab
              exact ha)⟩
          have hne1 : L1 ≠ [] := by simp [L1]
          have hsub1 : ∀ e ∈ L1, e ∈ E := fun e he ↦ by
            rcases List.mem_append.mp he with he | he
            · exact hsub e he
            · rw [List.mem_singleton] at he
              exact he ▸ henextE
          have hchain1 : ∀ k : Fin L1.length, 0 < k.val → ∃ i : Fin L1.length, i < k ∧
              (L1[i] ∩ L1[k]).Nonempty := by
            intro k hk
            by_cases hk_old : k.val < (eh :: et).length
            · obtain ⟨i, hik, hi⟩ := hchain ⟨k.val, hk_old⟩ hk
              refine ⟨⟨i.val, i.isLt.trans (by simp [L1])⟩, hik, ?_⟩
              have h1 : L1[i.val]'(i.isLt.trans (by simp [L1])) = (eh :: et)[i.val] :=
                List.getElem_append_left i.isLt
              have h2 : L1[k.val]'k.isLt = (eh :: et)[k.val]'hk_old :=
                List.getElem_append_left hk_old
              simpa [h1, h2] using hi
            · have hk_lt : k.val < (eh :: et).length + 1 := by simpa [L1] using k.isLt
              have hk_eq : k.val = (eh :: et).length := by omega
              obtain ⟨i₀, hi₀, heprev_eq⟩ := List.getElem_of_mem heprevL
              refine ⟨⟨i₀, hi₀.trans (by simp [L1])⟩,
                Fin.mk_lt_mk.mpr (by rw [hk_eq]; exact hi₀), ?_⟩
              have h1 : L1[i₀]'(hi₀.trans (by simp [L1])) = eprev := by
                rw [List.getElem_append_left hi₀, heprev_eq]
              have h2 : L1[k.val]'k.isLt = enext := by
                simp only [L1, hk_eq, List.getElem_append_right le_rfl, Nat.sub_self,
                  List.getElem_cons_zero]
              simpa [h1, h2] using hinter
          have hdiff1 : E.card - L1.length = n := by
            simp only [L1, List.length_append, List.length_singleton]
            omega
          exact ih L1 hnodup1 hne1 hsub1 hchain1 hdiff1
      obtain ⟨L', hnodup, hmemL', hchain⟩ := hex_list (E.card - 1) [e₀]
        (List.nodup_singleton _) (by simp) (fun e he ↦ (List.mem_singleton.mp he) ▸ he₀E)
        (fun k hk ↦ by
          obtain ⟨k, hklt⟩ := k
          change k < 1 at hklt
          change 0 < k at hk
          omega)
        (by simp)
      let F : Fin L'.length → Finset V := fun j ↦ L'[j.val]
      have hinter_erase : ∀ ⦃i j : Fin L'.length⦄, i < j → ∀ z ∈ F i ∩ F j,
          ∃ x ∈ F j, F i ∩ F j = (F j).erase x := by
        intro i j hij z hz
        have hFi_card : (F i).card = 2 :=
          ((hmemE (F i)).mp ((hmemL' (F i)).mpr (List.getElem_mem i.isLt))).2
        have hFj_card : (F j).card = 2 :=
          ((hmemE (F j)).mp ((hmemL' (F j)).mpr (List.getElem_mem j.isLt))).2
        obtain ⟨hzFi, hzFj⟩ := Finset.mem_inter.mp hz
        have hFj_gt1 : 1 < (F j).card := by rw [hFj_card]; decide
        obtain ⟨x, hxFj, hxz⟩ := Finset.exists_mem_ne hFj_gt1 z
        have hFj_pair : F j = {z, x} := by
          refine (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hzFj, Finset.singleton_subset_iff.mpr hxFj⟩)
            ?_).symm
          rw [Finset.card_pair hxz.symm]
          exact hFj_card.le
        have hFi_ne : F i ≠ F j := fun h ↦ hij.ne (Fin.ext (hnodup.getElem_inj_iff.mp h))
        have hxFi : x ∉ F i := fun hx ↦ hFi_ne (Finset.eq_of_subset_of_card_le
          (hFj_pair ▸ Finset.insert_subset_iff.mpr ⟨hzFi, Finset.singleton_subset_iff.mpr hx⟩)
          (by rw [hFj_card, hFi_card])).symm
        refine ⟨x, hxFj, ?_⟩
        ext w
        rw [Finset.mem_inter, Finset.mem_erase, hFj_pair]
        refine ⟨fun ⟨hw1, hw2⟩ ↦ ⟨fun h ↦ hxFi (h ▸ hw1), hw2⟩, fun ⟨hwne, hw2⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp hw2 with hwz | hwx
        · exact ⟨hwz ▸ hzFi, hwz ▸ Finset.mem_insert_self z {x}⟩
        · exact absurd (Finset.mem_singleton.mp hwx) hwne
      have hFshell : PreAbstractSimplicialComplex.IsShellingOrder 1 F := by
        refine PreAbstractSimplicialComplex.isShellingOrder_iff_finset.mpr
          ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
        · exact ((hmemE (F j)).mp ((hmemL' (F j)).mpr (List.getElem_mem j.isLt))).2
        · by_cases hij_ne : (F i ∩ F j).Nonempty
          · obtain ⟨z, hz⟩ := hij_ne
            obtain ⟨x, hxFj, hinter_eq⟩ := hinter_erase hij z hz
            exact ⟨i, x, hij, hxFj, Finset.Subset.rfl, hinter_eq⟩
          · obtain ⟨k₀, hk₀j, z, hz⟩ := hchain j (Nat.zero_lt_of_lt hij)
            obtain ⟨x, hxFj, hinter_eq⟩ := hinter_erase hk₀j z hz
            rw [Finset.not_nonempty_iff_eq_empty] at hij_ne
            exact ⟨k₀, x, hk₀j, hxFj, hij_ne ▸ Finset.empty_subset _, hinter_eq⟩
      refine ⟨L'.length, F, hFshell, SetLike.ext fun σ ↦ ?_⟩
      rw [PreAbstractSimplicialComplex.mem_ofFacets_iff]
      constructor
      · intro hσ
        obtain ⟨τ, hτK, hστ, hτcard⟩ := PreAbstractSimplicialComplex.isPure_iff.mp hpure σ hσ
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmemL' τ).mp ((hmemE τ).mpr ⟨hτK, hτcard⟩))
        exact ⟨(K.isRelLowerSet_faces hσ).1, ⟨j, hj⟩, hστ⟩
      · rintro ⟨_, j, hσj⟩
        have hjK := ((hmemE (F j)).mp ((hmemL' (F j)).mpr (List.getElem_mem j.isLt))).1
        exact K.isRelLowerSet_faces hjK |>.2 hσj (by assumption)

/-- On a nonempty finite vertex set `V`, a `1`-dimensional abstract simplicial complex `K` is
shellable of dimension `1` iff `K` is pure of dimension `1` and `K.oneSkeleton` is connected. -/
theorem isShellable_one_iff_connected {V : Type*} [Finite V] [Nonempty V]
    (K : AbstractSimplicialComplex V) :
    K.IsShellable 1 ↔ K.IsPure 1 ∧ K.oneSkeleton.Connected := by
  rw [isShellable_one_iff_preconnected, SimpleGraph.connected_iff_exists_forall_reachable]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨Classical.arbitrary V, fun v ↦ h _ v⟩,
    fun ⟨r, hr⟩ u v ↦ (hr u).symm.trans (hr v)⟩

end OneDimShellable

end AbstractSimplicialComplex

namespace SimpleGraph

section ShellableEdgeRing

/-- Over a field `k` and finite vertex type `V`, if the independence complex `G.indepComplex` is
pure of dimension `1` and its `1`-skeleton (`Gᶜ`) is preconnected, then `G.EdgeRing k` is a
Cohen–Macaulay ring. -/
theorem isCohenMacaulay_edgeRing_of_indepComplex (k : Type*) [Field k] {V : Type*} [Finite V]
    {G : SimpleGraph V} (hpure : G.indepComplex.IsPure 1)
    (hconn : G.indepComplex.oneSkeleton.Preconnected) :
    TauCeti.Ring.IsCohenMacaulay (G.EdgeRing k) := by
  have hshell : G.indepComplex.IsShellable 1 :=
    (G.indepComplex.isShellable_one_iff_preconnected).mpr ⟨hpure, hconn⟩
  have hCM : TauCeti.Ring.IsCohenMacaulay (G.indepComplex.StanleyReisnerRing k) :=
    hshell.isCohenMacaulay_stanleyReisnerRing k
  exact (G.edgeRingAlgEquivStanleyReisnerRing k).symm.toRingEquiv.isCohenMacaulay

end ShellableEdgeRing

end SimpleGraph

namespace AbstractSimplicialComplex

section Witnesses

/-- Domain-authentic positive witness over `ℚ`: the boundary of the standard `2`-simplex on
`Fin 3` has a Cohen–Macaulay Stanley–Reisner ring. -/
theorem isCohenMacaulay_stanleyReisnerRing_simplexBoundary_fin_three :
    TauCeti.Ring.IsCohenMacaulay
      ((standardSuccSimplexBoundary 1 : AbstractSimplicialComplex (Fin 3)).StanleyReisnerRing ℚ) :=
  (isShellable_standardSuccSimplexBoundary 1).isCohenMacaulay_stanleyReisnerRing ℚ

end Witnesses

end AbstractSimplicialComplex

namespace SimpleGraph

section Witnesses

/-- Complete bipartite graph $K_{2,2}$ on `Fin 4` with parts `{0, 1}` and `{2, 3}`, whose
independence complex consists of the two disjoint edges `{0, 1}` and `{2, 3}`. -/
def twoDisjointEdgesCompl : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(0, 2), s(0, 3), s(1, 2), s(1, 3)}

/-- Definitional formula for `SimpleGraph.twoDisjointEdgesCompl`. -/
lemma twoDisjointEdgesCompl_def :
    twoDisjointEdgesCompl = SimpleGraph.fromEdgeSet {s(0, 2), s(0, 3), s(1, 2), s(1, 3)} := (rfl)

private lemma twoDisjointEdgesCompl_isIndepSet_iff (S : Finset (Fin 4)) :
    twoDisjointEdgesCompl.IsIndepSet (S : Set (Fin 4)) ↔
      ∀ u ∈ S, ∀ v ∈ S,
        s(u, v) ∉ ({s(0, 2), s(0, 3), s(1, 2), s(1, 3)} : Finset (Sym2 (Fin 4))) := by
  simp only [SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe, twoDisjointEdgesCompl_def,
    fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
    Finset.mem_singleton, not_and]
  refine forall₄_congr fun u _ v _ ↦ ⟨fun h hmem ↦ ?_, fun h _ hmem ↦ (h hmem).elim⟩
  have hne : u ≠ v := by
    rintro rfl
    fin_cases u <;> simp at hmem
  exact h hne hmem hne

private lemma twoDisjointEdgesCompl_adj_of_mem {u v : Fin 4}
    (hmem : s(u, v) ∈ ({s(0, 2), s(0, 3), s(1, 2), s(1, 3)} : Finset (Sym2 (Fin 4)))) :
    twoDisjointEdgesCompl.Adj u v := by
  rw [twoDisjointEdgesCompl_def, fromEdgeSet_adj]
  refine ⟨by simpa using hmem, fun h ↦ ?_⟩
  subst h
  revert u hmem
  decide

/-- Domain-authentic negative witness over `ℚ`: `twoDisjointEdgesCompl` on `Fin 4` has edge ideal
of height `2` that is height-unmixed of height `2`, yet its edge ring over `ℚ` is not
Cohen–Macaulay (because its independence complex is disconnected). -/
theorem not_isCohenMacaulay_edgeRing_twoDisjointEdgesCompl :
    (twoDisjointEdgesCompl.edgeIdeal ℚ).height = 2 ∧
      (twoDisjointEdgesCompl.edgeIdeal ℚ).IsHeightUnmixed 2 ∧
      ¬ TauCeti.Ring.IsCohenMacaulay (twoDisjointEdgesCompl.EdgeRing ℚ) := by
  have h01_ind : twoDisjointEdgesCompl.IsIndepSet (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [twoDisjointEdgesCompl_isIndepSet_iff]
    decide
  have h23_ind : twoDisjointEdgesCompl.IsIndepSet (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    rw [twoDisjointEdgesCompl_isIndepSet_iff]
    decide
  have hsub_cases : ∀ S : Finset (Fin 4),
      twoDisjointEdgesCompl.IsIndepSet (S : Set (Fin 4)) → S ⊆ {0, 1} ∨ S ⊆ {2, 3} := by
    intro S hS
    rw [twoDisjointEdgesCompl_isIndepSet_iff] at hS
    revert S hS
    decide
  have hmax01 :
      Maximal (fun T : Finset (Fin 4) ↦ twoDisjointEdgesCompl.IsIndepSet (T : Set (Fin 4)))
        {0, 1} := by
    refine ⟨h01_ind, fun τ hτ hle ↦ ?_⟩
    rcases hsub_cases τ hτ with h1 | h2
    · exact h1
    · exact absurd (h2 (hle (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)))))
        (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)))
  have hmax : ∀ S : Finset (Fin 4),
      Maximal (fun T : Finset (Fin 4) ↦ twoDisjointEdgesCompl.IsIndepSet (T : Set (Fin 4))) S →
      S.card = 2 := by
    intro S hS
    rcases hsub_cases S hS.prop with h1 | h2
    · obtain rfl : S = {0, 1} := Finset.Subset.antisymm h1 (hS.2 h01_ind h1)
      decide
    · obtain rfl : S = {2, 3} := Finset.Subset.antisymm h2 (hS.2 h23_ind h2)
      decide
  have hunm : (twoDisjointEdgesCompl.edgeIdeal ℚ).IsHeightUnmixed (Nat.card (Fin 4) - 2) :=
    isHeightUnmixed_edgeIdeal_of_forall_maximal_isIndepSet twoDisjointEdgesCompl 2 hmax
  have hunm2 : (twoDisjointEdgesCompl.edgeIdeal ℚ).IsHeightUnmixed 2 := by
    simpa using hunm
  have hht : (twoDisjointEdgesCompl.edgeIdeal ℚ).height = 2 :=
    hunm2.height_eq (twoDisjointEdgesCompl.edgeIdeal_ne_top ℚ)
  refine ⟨hht, hunm2, fun hCM ↦ ?_⟩
  have hSR :
      TauCeti.Ring.IsCohenMacaulay (twoDisjointEdgesCompl.indepComplex.StanleyReisnerRing ℚ) :=
    (twoDisjointEdgesCompl.edgeRingAlgEquivStanleyReisnerRing ℚ).toRingEquiv.isCohenMacaulay
  let A := twoDisjointEdgesCompl.indepComplex.StanleyReisnerRing ℚ
  let m : Ideal A := (MvPolynomial.coordVarIdeal ℚ Set.univ).map
    (MvPolynomial.stanleyReisnerMk ℚ twoDisjointEdgesCompl.indepComplex.faceIdeal).toRingHom
  have hm_max : m.IsMaximal := PreAbstractSimplicialComplex.isMaximal_homogMaximalIdeal (k := ℚ)
  have : m.IsMaximal := hm_max
  let Am := Localization.AtPrime m
  have hCM_loc : Module.IsCohenMacaulay Am Am := hSR.isCohenMacaulay_localization m
  have hdim : ringKrullDim Am = 2 := by
    have hmin : (MvPolynomial.coordVarIdeal ℚ (({0, 1} : Finset (Fin 4)) : Set (Fin 4))ᶜ).map
        (MvPolynomial.stanleyReisnerMk ℚ twoDisjointEdgesCompl.indepComplex.faceIdeal).toRingHom ∈
        minimalPrimes A := by
      rw [PaperLib.MvPolynomial.minimalPrimes_stanleyReisnerRing]
      refine ⟨(({0, 1} : Finset (Fin 4)) : Set (Fin 4)), ?_, rfl⟩
      exact LowerSet.mem_facets_iff.mpr
        (PreAbstractSimplicialComplex.maximal_face_isFacet
          ⟨mem_indepComplex_iff.mpr ⟨by simp, h01_ind⟩,
            fun τ hτ hle ↦ hmax01.2 (mem_indepComplex_iff.mp hτ).2 hle⟩)
    have hle : (MvPolynomial.coordVarIdeal ℚ (({0, 1} : Finset (Fin 4)) : Set (Fin 4))ᶜ).map
        (MvPolynomial.stanleyReisnerMk ℚ twoDisjointEdgesCompl.indepComplex.faceIdeal).toRingHom ≤
        m :=
      Ideal.map_mono (MvPolynomial.coordVarIdeal_mono ℚ (Set.subset_univ _))
    have hd := @PreAbstractSimplicialComplex.ringKrullDim_quotient_eq_height_homog
      ℚ _ (Fin 4) _ twoDisjointEdgesCompl.indepComplex.toPreAbstractSimplicialComplex
      hSR _ hmin m hm_max hle
    have hc := PreAbstractSimplicialComplex.ringKrullDim_quotient_minimalPrime_face (k := ℚ)
      (K := twoDisjointEdgesCompl.indepComplex.toPreAbstractSimplicialComplex)
      ⟨mem_indepComplex_iff.mpr ⟨by simp, h01_ind⟩,
        fun τ hτ hle ↦ hmax01.2 (mem_indepComplex_iff.mp hτ).2 hle⟩
    dsimp only at hc
    have hd' : ((({0, 1} : Finset (Fin 4)).card : ℕ) : WithBot ℕ∞) = (m.height : WithBot ℕ∞) :=
      hc.trans hd
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m Am, ← hd']
    decide
  let f : A := MvPolynomial.stanleyReisnerMk ℚ twoDisjointEdgesCompl.indepComplex.faceIdeal
    (MvPolynomial.X 0 + MvPolynomial.X 2)
  have hf_reg : IsSMulRegular A f := by
    classical
    intro a b hab
    rw [← sub_eq_zero] at hab ⊢
    rw [← smul_sub] at hab
    obtain ⟨p, hp⟩ := MvPolynomial.stanleyReisnerMk_surjective ℚ
      twoDisjointEdgesCompl.indepComplex.faceIdeal (a - b)
    rw [← hp] at hab ⊢
    let F := twoDisjointEdgesCompl.indepComplex.faceIdeal
    let q := MvPolynomial.faceTruncate ℚ F p
    have hpq : p - q ∈ MvPolynomial.stanleyReisnerIdeal ℚ F := by
      rw [← Submodule.restrictScalars_mem ℚ, ← MvPolynomial.ker_faceTruncate ℚ F,
        LinearMap.mem_ker, map_sub, MvPolynomial.faceTruncate_faceTruncate, sub_self]
    have hfq_mem : (MvPolynomial.X 0 + MvPolynomial.X 2) * q ∈
        twoDisjointEdgesCompl.edgeIdeal ℚ := by
      have hFeq : F = twoDisjointEdgesCompl.indepLowerSet :=
        twoDisjointEdgesCompl.faceIdeal_indepComplex
      rw [smul_eq_mul, ← map_mul,
        MvPolynomial.stanleyReisnerMk_eq_zero_iff (F := F) ℚ] at hab
      rw [twoDisjointEdgesCompl.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet ℚ, ← hFeq]
      have hmul_mem : (MvPolynomial.X 0 + MvPolynomial.X 2) * (p - q) ∈
          MvPolynomial.stanleyReisnerIdeal ℚ F := Ideal.mul_mem_left _ _ hpq
      simpa [mul_sub] using Ideal.sub_mem _ hab hmul_mem
    have hq_zero : q = 0 := by
      by_contra hq_ne
      obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.mpr hq_ne
      have hμF : (μ.support : Set (Fin 4)) ∈ F := by
        have hsupp : q ∈ MvPolynomial.faceSupportedSubmodule ℚ F :=
          MvPolynomial.faceTruncate_mem_faceSupportedSubmodule ℚ F p
        exact (MvPolynomial.mem_faceSupportedSubmodule_iff ℚ).mp hsupp μ hμ
      have hμ_ind : twoDisjointEdgesCompl.IsIndepSet (μ.support : Set (Fin 4)) := by
        simpa [F, faceIdeal_indepComplex] using hμF
      have hnot_mem := mem_edgeIdeal_iff.mp hfq_mem
      by_cases h23 : (2 : Fin 4) ∉ μ.support ∧ (3 : Fin 4) ∉ μ.support
      · let ν : Fin 4 →₀ ℕ := μ + Finsupp.single 0 1
        have hν_ind : twoDisjointEdgesCompl.IsIndepSet (ν.support : Set (Fin 4)) := by
          have hsub : (ν.support : Set (Fin 4)) ⊆ ({0, 1} : Set (Fin 4)) := by
            intro x hx
            have hx1 : x ∈ μ.support ∪ {0} :=
              Finset.coe_subset.mp (Finsupp.support_add.trans
                (Finset.union_subset_union_right (Finsupp.support_single_subset))) hx
            rcases Finset.mem_union.mp hx1 with hxμ | hx0
            · fin_cases x <;> simp_all
            · rw [Finset.mem_singleton.mp hx0]; simp
          exact h01_ind.mono (by simpa using hsub)
        have hν_coeff : ((MvPolynomial.X 0 + MvPolynomial.X 2) * q).coeff ν = q.coeff μ := by
          simp only [add_mul, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply,
            MvPolynomial.coeff_X_mul']
          have h0mem : (0 : Fin 4) ∈ ν.support := by
            rw [Finsupp.mem_support_iff]
            change μ 0 + (Finsupp.single (0 : Fin 4) 1) 0 ≠ 0
            simp
          have h2mem : (2 : Fin 4) ∉ ν.support := by
            rw [Finsupp.mem_support_iff, not_not]
            change μ 2 + (Finsupp.single (0 : Fin 4) 1) 2 = 0
            have h2μ : μ 2 = 0 := Finsupp.notMem_support_iff.mp h23.1
            simp [h2μ]
          rw [ite_eq_left h0mem, add_tsub_cancel_right, ite_eq_right h2mem, add_zero]
        have hν_supp : ν ∈ ((MvPolynomial.X 0 + MvPolynomial.X 2) * q).support :=
          MvPolynomial.mem_support_iff.mpr (hν_coeff ▸ MvPolynomial.mem_support_iff.mp hμ)
        exact hnot_mem ν hν_supp hν_ind
      · have h01 : (0 : Fin 4) ∉ μ.support ∧ (1 : Fin 4) ∉ μ.support := by
          rw [not_and_or, not_not, not_not] at h23
          rcases h23 with h2 | h3
          · refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
            · exact hμ_ind h0 h2 (by decide) (twoDisjointEdgesCompl_adj_of_mem (by decide))
            · exact hμ_ind h1 h2 (by decide) (twoDisjointEdgesCompl_adj_of_mem (by decide))
          · refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
            · exact hμ_ind h0 h3 (by decide) (twoDisjointEdgesCompl_adj_of_mem (by decide))
            · exact hμ_ind h1 h3 (by decide) (twoDisjointEdgesCompl_adj_of_mem (by decide))
        let ν : Fin 4 →₀ ℕ := μ + Finsupp.single 2 1
        have hν_ind : twoDisjointEdgesCompl.IsIndepSet (ν.support : Set (Fin 4)) := by
          have hsub : (ν.support : Set (Fin 4)) ⊆ ({2, 3} : Set (Fin 4)) := by
            intro x hx
            have hx1 : x ∈ μ.support ∪ {2} :=
              Finset.coe_subset.mp (Finsupp.support_add.trans
                (Finset.union_subset_union_right (Finsupp.support_single_subset))) hx
            rcases Finset.mem_union.mp hx1 with hxμ | hx2
            · fin_cases x <;> simp_all
            · rw [Finset.mem_singleton.mp hx2]; simp
          exact h23_ind.mono (by simpa using hsub)
        have hν_coeff : ((MvPolynomial.X 0 + MvPolynomial.X 2) * q).coeff ν = q.coeff μ := by
          simp only [add_mul, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply,
            MvPolynomial.coeff_X_mul']
          have h2mem : (2 : Fin 4) ∈ ν.support := by
            rw [Finsupp.mem_support_iff]
            change μ 2 + (Finsupp.single (2 : Fin 4) 1) 2 ≠ 0
            simp
          have h0mem : (0 : Fin 4) ∉ ν.support := by
            rw [Finsupp.mem_support_iff, not_not]
            change μ 0 + (Finsupp.single (2 : Fin 4) 1) 0 = 0
            have h0μ : μ 0 = 0 := Finsupp.notMem_support_iff.mp h01.1
            simp [h0μ]
          rw [ite_eq_right h0mem, ite_eq_left h2mem, add_tsub_cancel_right, zero_add]
        have hν_supp : ν ∈ ((MvPolynomial.X 0 + MvPolynomial.X 2) * q).support :=
          MvPolynomial.mem_support_iff.mpr (hν_coeff ▸ MvPolynomial.mem_support_iff.mp hμ)
        exact hnot_mem ν hν_supp hν_ind
    have hp_mem : p ∈ MvPolynomial.stanleyReisnerIdeal ℚ F := by
      simpa [hq_zero] using hpq
    exact (MvPolynomial.stanleyReisnerMk_eq_zero_iff (F := F) ℚ).mpr hp_mem
  let f_loc : Am := algebraMap A Am f
  have hf_loc_mem : f_loc ∈ IsLocalRing.maximalIdeal Am := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m Am]
    refine Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.add_mem _ ?_ ?_))
    · refine (MvPolynomial.mem_coordVarIdeal_iff ℚ).mpr fun ν hν ↦ ⟨0, Set.mem_univ 0, ?_⟩
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hν
      split_ifs at hν with h
      · subst h
        simp
      · exact absurd rfl hν
    · refine (MvPolynomial.mem_coordVarIdeal_iff ℚ).mpr fun ν hν ↦ ⟨2, Set.mem_univ 2, ?_⟩
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hν
      split_ifs at hν with h
      · subst h
        simp
      · exact absurd rfl hν
  have hf_loc_reg : IsSMulRegular Am f_loc := by
    intro a b hab
    induction a using Localization.induction_on with | H x =>
    induction b using Localization.induction_on with | H y =>
    rcases x with ⟨a₁, s₁⟩
    rcases y with ⟨a₂, s₂⟩
    change Localization.mk f 1 * Localization.mk a₁ s₁ =
      Localization.mk f 1 * Localization.mk a₂ s₂ at hab
    change Localization.mk a₁ s₁ = Localization.mk a₂ s₂
    rw [Localization.mk_mul, Localization.mk_mul, one_mul, one_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hab
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    obtain ⟨c, hc⟩ := hab
    refine ⟨c, ?_⟩
    have hmul : f * (c.val * (s₂.val * a₁)) = f * (c.val * (s₁.val * a₂)) := by
      linear_combination hc
    exact hf_reg hmul
  have hmem_iff : ∀ y : Am,
      (Submodule.Quotient.mk y : QuotSMulTop f_loc Am) = 0 ↔ y ∈ Ideal.span {f_loc} := by
    intro y
    rw [Submodule.Quotient.mk_eq_zero, ← Submodule.ideal_span_singleton_smul, smul_eq_mul,
      Ideal.mul_top]
  let x₀ : QuotSMulTop f_loc Am :=
    Submodule.Quotient.mk (algebraMap A Am (MvPolynomial.stanleyReisnerVar ℚ
      twoDisjointEdgesCompl.indepComplex.faceIdeal 0))
  have hx₀_ne : x₀ ≠ 0 := by
    classical
    intro hx0
    rw [hmem_iff] at hx0
    obtain ⟨g_loc, hg⟩ := Ideal.mem_span_singleton'.mp hx0
    induction g_loc using Localization.induction_on with | H y =>
    rcases y with ⟨gA, sA⟩
    have hmk : Localization.mk (gA * f) sA =
        Localization.mk (MvPolynomial.stanleyReisnerVar ℚ
          twoDisjointEdgesCompl.indepComplex.faceIdeal 0) 1 := by
      calc Localization.mk (gA * f) sA
          = Localization.mk gA sA * Localization.mk f 1 := by
              rw [Localization.mk_mul, mul_one]
        _ = Localization.mk (MvPolynomial.stanleyReisnerVar ℚ
              twoDisjointEdgesCompl.indepComplex.faceIdeal 0) 1 := hg
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hmk
    obtain ⟨cA, hcA⟩ := hmk
    obtain ⟨gP, hgP⟩ := MvPolynomial.stanleyReisnerMk_surjective ℚ
      twoDisjointEdgesCompl.indepComplex.faceIdeal gA
    obtain ⟨sP, hsP⟩ := MvPolynomial.stanleyReisnerMk_surjective ℚ
      twoDisjointEdgesCompl.indepComplex.faceIdeal sA.val
    obtain ⟨cP, hcP⟩ := MvPolynomial.stanleyReisnerMk_surjective ℚ
      twoDisjointEdgesCompl.indepComplex.faceIdeal cA.val
    have hdiff : cP * (sP * MvPolynomial.X 0) - cP * (gP * (MvPolynomial.X 0 + MvPolynomial.X 2)) ∈
        twoDisjointEdgesCompl.edgeIdeal ℚ := by
      rw [twoDisjointEdgesCompl.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet ℚ,
        ← twoDisjointEdgesCompl.faceIdeal_indepComplex,
        ← MvPolynomial.stanleyReisnerMk_eq_zero_iff
          (F := twoDisjointEdgesCompl.indepComplex.faceIdeal) ℚ]
      simp only [map_sub, map_mul, map_add, hgP, hsP, hcP, ← MvPolynomial.stanleyReisnerVar_def]
      dsimp only [f] at hcA
      rw [map_add] at hcA
      simp only [Submonoid.coe_one, one_mul, ← MvPolynomial.stanleyReisnerVar_def] at hcA
      linear_combination -hcA
    have hcoeff_zero : ∀ μ : Fin 4 →₀ ℕ,
        (∀ i : Fin 4, μ i ≤ 1) → (∑ i : Fin 4, μ i = 1) →
        ∀ p ∈ twoDisjointEdgesCompl.edgeIdeal ℚ, p.coeff μ = 0 := by
      intro μ hle1 hsum1 p hp
      have hnot := mem_edgeIdeal_iff.mp hp
      by_contra hne
      have hind := hnot μ (MvPolynomial.mem_support_iff.mpr hne)
      apply hind
      intro a ha b hb hab _
      have ha1 : μ a = 1 := by
        have := hle1 a
        have := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)
        omega
      have hb1 : μ b = 1 := by
        have := hle1 b
        have := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hb)
        omega
      have hge2 : 2 ≤ ∑ i : Fin 4, μ i := by
        calc 2 = μ a + μ b := by omega
          _ ≤ ∑ i : Fin 4, μ i := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
              omega
      omega
    have hc0 : cP.coeff 0 ≠ 0 := by
      intro hc0
      have hcP_m : cA.val ∈ m := by
        have hsub : cP - MvPolynomial.C (cP.coeff 0) ∈
            MvPolynomial.coordVarIdeal ℚ Set.univ := by
          rw [MvPolynomial.mem_coordVarIdeal_iff]
          intro ν hν
          have hν0 : ν ≠ 0 := by
            rintro rfl
            simp at hν
          obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hν0
          exact ⟨i, Set.mem_univ i, hi⟩
        rw [hc0, map_zero, sub_zero] at hsub
        exact hcP ▸ Ideal.mem_map_of_mem _ hsub
      exact cA.property hcP_m
    have hs0 : sP.coeff 0 ≠ 0 := by
      intro hs0
      have hsP_m : sA.val ∈ m := by
        have hsub : sP - MvPolynomial.C (sP.coeff 0) ∈
            MvPolynomial.coordVarIdeal ℚ Set.univ := by
          rw [MvPolynomial.mem_coordVarIdeal_iff]
          intro ν hν
          have hν0 : ν ≠ 0 := by
            rintro rfl
            simp at hν
          obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hν0
          exact ⟨i, Set.mem_univ i, hi⟩
        rw [hs0, map_zero, sub_zero] at hsub
        exact hsP ▸ Ideal.mem_map_of_mem _ hsub
      exact sA.property hsP_m
    have h0_le : ∀ i : Fin 4, Finsupp.single (0 : Fin 4) 1 i ≤ 1 := fun i ↦ by
      fin_cases i <;> simp
    have h0_sum : (∑ i : Fin 4, Finsupp.single (0 : Fin 4) 1 i) = 1 := by simp
    have h2_le : ∀ i : Fin 4, Finsupp.single (2 : Fin 4) 1 i ≤ 1 := fun i ↦ by
      fin_cases i <;> simp
    have h2_sum : (∑ i : Fin 4, Finsupp.single (2 : Fin 4) 1 i) = 1 := by simp
    have hcoeff0 := hcoeff_zero (Finsupp.single 0 1) h0_le h0_sum _ hdiff
    have hcoeff2 := hcoeff_zero (Finsupp.single 2 1) h2_le h2_sum _ hdiff
    have hcoeff_X_mul : ∀ (i j : Fin 4) (q : MvPolynomial (Fin 4) ℚ),
        (MvPolynomial.X i * q).coeff (Finsupp.single j 1) =
          if i = j then q.coeff 0 else 0 := by
      intro i j q
      rw [MvPolynomial.coeff_X_mul']
      by_cases hij : i = j
      · subst hij
        have himem : i ∈ (Finsupp.single i 1).support := by simp
        rw [tsub_self, ite_eq_left himem, ite_eq_left rfl]
      · have hinot : i ∉ (Finsupp.single j 1).support := by simp [hij]
        rw [ite_eq_right hinot, ite_eq_right hij]
    have hcoeff_mul0 : ∀ p₁ p₂ : MvPolynomial (Fin 4) ℚ,
        (p₁ * p₂).coeff 0 = p₁.coeff 0 * p₂.coeff 0 := by
      intro p₁ p₂
      rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, 0)]
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.mem_antidiagonal, add_eq_zero] at hab
        exact absurd (Prod.ext hab.1 hab.2) hne
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (add_zero 0)) hnot
    have hexpr : cP * (sP * MvPolynomial.X 0) - cP * (gP * (MvPolynomial.X 0 + MvPolynomial.X 2)) =
        MvPolynomial.X 0 * (cP * sP - cP * gP) - MvPolynomial.X 2 * (cP * gP) := by
      ring
    rw [hexpr, AddMonoidAlgebra.coeff_sub, FunLike.coe_sub, Pi.sub_apply, hcoeff_X_mul 0 0,
      hcoeff_X_mul 2 0, ite_eq_left rfl, ite_eq_right (by decide : (2 : Fin 4) ≠ 0), sub_zero,
      AddMonoidAlgebra.coeff_sub, FunLike.coe_sub, Pi.sub_apply, hcoeff_mul0,
      hcoeff_mul0] at hcoeff0
    rw [hexpr, AddMonoidAlgebra.coeff_sub, FunLike.coe_sub, Pi.sub_apply, hcoeff_X_mul 0 2,
      hcoeff_X_mul 2 2, ite_eq_right (by decide : (0 : Fin 4) ≠ 2), ite_eq_left rfl, zero_sub,
      hcoeff_mul0] at hcoeff2
    have hcs : cP.coeff 0 * sP.coeff 0 = 0 := by
      linear_combination hcoeff0 - hcoeff2
    exact mul_ne_zero hc0 hs0 hcs
  have hm_colon : IsLocalRing.maximalIdeal Am =
      (⊥ : Submodule Am (QuotSMulTop f_loc Am)).colon {x₀} := by
    refine le_antisymm ?_ (IsLocalRing.le_maximalIdeal fun htop ↦ ?_)
    · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m Am, Ideal.map_le_iff_le_comap]
      change m ≤ Ideal.comap (algebraMap A Am)
        ((⊥ : Submodule Am (QuotSMulTop f_loc Am)).colon {x₀})
      rw [Ideal.map_le_iff_le_comap, MvPolynomial.coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨i, -, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_comap, Submodule.mem_colon_singleton,
        Submodule.mem_bot, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        ← MvPolynomial.stanleyReisnerVar_def]
      dsimp only [x₀]
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, ← map_mul, hmem_iff]
      have hadj_zero : ∀ u v : Fin 4, twoDisjointEdgesCompl.Adj u v →
          MvPolynomial.stanleyReisnerVar ℚ twoDisjointEdgesCompl.indepComplex.faceIdeal u *
            MvPolynomial.stanleyReisnerVar ℚ twoDisjointEdgesCompl.indepComplex.faceIdeal v =
            0 := by
        intro u v huv
        rw [MvPolynomial.stanleyReisnerVar_def, MvPolynomial.stanleyReisnerVar_def, ← map_mul,
          MvPolynomial.stanleyReisnerMk_eq_zero_iff, twoDisjointEdgesCompl.faceIdeal_indepComplex,
          ← twoDisjointEdgesCompl.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet ℚ]
        exact twoDisjointEdgesCompl.mul_X_mem_edgeIdeal_of_adj ℚ huv
      fin_cases i
      · have h02 := hadj_zero 0 2 (twoDisjointEdgesCompl_adj_of_mem (by decide))
        have hprod : MvPolynomial.stanleyReisnerVar ℚ
            twoDisjointEdgesCompl.indepComplex.faceIdeal 0 *
            MvPolynomial.stanleyReisnerVar ℚ
            twoDisjointEdgesCompl.indepComplex.faceIdeal 0 =
            MvPolynomial.stanleyReisnerVar ℚ
            twoDisjointEdgesCompl.indepComplex.faceIdeal 0 * f := by
          simp only [f, map_add, ← MvPolynomial.stanleyReisnerVar_def, mul_add, h02, add_zero]
        change (algebraMap A Am) (MvPolynomial.stanleyReisnerVar ℚ
          twoDisjointEdgesCompl.indepComplex.faceIdeal 0 *
          MvPolynomial.stanleyReisnerVar ℚ
          twoDisjointEdgesCompl.indepComplex.faceIdeal 0) ∈ Ideal.span {f_loc}
        rw [hprod, map_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · have h12 := hadj_zero 1 2 (twoDisjointEdgesCompl_adj_of_mem (by decide))
        have hprod : MvPolynomial.stanleyReisnerVar ℚ
            twoDisjointEdgesCompl.indepComplex.faceIdeal 1 *
            MvPolynomial.stanleyReisnerVar ℚ
            twoDisjointEdgesCompl.indepComplex.faceIdeal 0 =
            MvPolynomial.stanleyReisnerVar ℚ
            twoDisjointEdgesCompl.indepComplex.faceIdeal 1 * f := by
          simp only [f, map_add, ← MvPolynomial.stanleyReisnerVar_def, mul_add, h12, add_zero]
        change (algebraMap A Am) (MvPolynomial.stanleyReisnerVar ℚ
          twoDisjointEdgesCompl.indepComplex.faceIdeal 1 *
          MvPolynomial.stanleyReisnerVar ℚ
          twoDisjointEdgesCompl.indepComplex.faceIdeal 0) ∈ Ideal.span {f_loc}
        rw [hprod, map_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · have h20 := hadj_zero 2 0 (twoDisjointEdgesCompl_adj_of_mem (by decide))
        change (algebraMap A Am) (MvPolynomial.stanleyReisnerVar ℚ
          twoDisjointEdgesCompl.indepComplex.faceIdeal 2 *
          MvPolynomial.stanleyReisnerVar ℚ
          twoDisjointEdgesCompl.indepComplex.faceIdeal 0) ∈ Ideal.span {f_loc}
        rw [h20, map_zero]
        exact Submodule.zero_mem _
      · have h30 := hadj_zero 3 0 (twoDisjointEdgesCompl_adj_of_mem (by decide))
        change (algebraMap A Am) (MvPolynomial.stanleyReisnerVar ℚ
          twoDisjointEdgesCompl.indepComplex.faceIdeal 3 *
          MvPolynomial.stanleyReisnerVar ℚ
          twoDisjointEdgesCompl.indepComplex.faceIdeal 0) ∈ Ideal.span {f_loc}
        rw [h30, map_zero]
        exact Submodule.zero_mem _
    · have h1 : (1 : Am) ∈ (⊥ : Submodule Am (QuotSMulTop f_loc Am)).colon {x₀} :=
        htop.symm ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, one_smul, Submodule.mem_bot] at h1
      exact hx₀_ne h1
  have hmem_assoc : IsLocalRing.maximalIdeal Am ∈ associatedPrimes Am (QuotSMulTop f_loc Am) :=
    AssociatedPrimes.mem_iff.mpr
      ⟨inferInstance, x₀, by rw [← hm_colon, Ideal.IsPrime.radical inferInstance]⟩
  have hdepth_quot : IsLocalRing.depth (ModuleCat.of Am (QuotSMulTop f_loc Am)) = 0 :=
    (Ideal.FG.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes
      (IsNoetherian.noetherian (IsLocalRing.maximalIdeal Am))).2 hmem_assoc
  have hsucc := IsLocalRing.depth_quotSMulTop_succ_eq_depth hf_loc_reg hf_loc_mem
  rw [hdepth_quot, zero_add] at hsucc
  have hdepth_Am : (IsLocalRing.depth (ModuleCat.of Am Am) : WithBot ℕ∞) = 2 := by
    rw [hCM_loc.depth_eq, Module.supportDim_self_eq_ringKrullDim, hdim]
  rw [← hsucc] at hdepth_Am
  exact absurd hdepth_Am (by decide)

end Witnesses

end SimpleGraph

namespace PreAbstractSimplicialComplex

section Witnesses

/-- Non-pure simplicial precomplex on `Fin 3` generated by the edge `{0, 1}` and isolated
vertex `{2}`. -/
def edgePlusVertexFinThree : PreAbstractSimplicialComplex (Fin 3) :=
  ofFacets ![({0, 1} : Finset (Fin 3)), {2}]

/-- Definitional formula for `PreAbstractSimplicialComplex.edgePlusVertexFinThree`. -/
lemma edgePlusVertexFinThree_def :
    edgePlusVertexFinThree = ofFacets ![({0, 1} : Finset (Fin 3)), {2}] := (rfl)

/-- Domain-authentic negative witness over `ℚ`: `edgePlusVertexFinThree` has maximal faces `{0, 1}`
and `{2}` of cardinalities `2` and `1`, so its Stanley–Reisner ring over `ℚ` is not
Cohen–Macaulay. -/
theorem not_isCohenMacaulay_stanleyReisnerRing_edgePlusVertexFinThree :
    ¬ TauCeti.Ring.IsCohenMacaulay (edgePlusVertexFinThree.StanleyReisnerRing ℚ) := by
  intro hCM
  have h01 : Maximal (· ∈ edgePlusVertexFinThree) ({0, 1} : Finset (Fin 3)) := by
    refine ⟨mem_ofFacets_iff.mpr ⟨by simp, 0, Finset.Subset.rfl⟩, fun τ hτ hle ↦ ?_⟩
    obtain ⟨_, j, hj⟩ := mem_ofFacets_iff.mp hτ
    fin_cases j
    · exact hj
    · exact absurd (hj (hle (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))))
        (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)))
  have h2 : Maximal (· ∈ edgePlusVertexFinThree) ({2} : Finset (Fin 3)) := by
    refine ⟨mem_ofFacets_iff.mpr ⟨by simp, 1, Finset.Subset.rfl⟩, fun τ hτ hle ↦ ?_⟩
    obtain ⟨_, j, hj⟩ := mem_ofFacets_iff.mp hτ
    fin_cases j
    · exact absurd (hj (hle (by decide : (2 : Fin 3) ∈ ({2} : Finset (Fin 3)))))
        (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))
    · exact hj
  have hcard := card_eq_of_isCohenMacaulay_stanleyReisnerRing (k := ℚ) hCM h01 h2
  simp at hcard

end Witnesses

end PreAbstractSimplicialComplex
