module

public import Mathlib.GroupTheory.Commensurable

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find

/-!
# Bergman–Lenstra and Schlichting's Theorem for Uniformly Commensurable Families

Given a nonempty family `ℱ` of subgroups of a commutative group `G` that is closed under
automorphisms `MulAut G` (or `AddAut G`) and uniformly pairwise commensurable—meaning there exists
`k > 0` such that `[L₁ : L₁ ⊓ L₂]` is finite and bounded by `k` for all `L₁, L₂ ∈ ℱ`—the theorem of
Bergman–Lenstra and Schlichting proves that `G` admits a characteristic subgroup `K` commensurable
with every member of `ℱ`.

We give an elementary constructive lattice-theoretic proof under standard Lean axioms via the
minimal uniform defect `dMin = min_{U ~ L₀} max_{L ∈ ℱ} [U : U ⊓ L]` and the supremum
`K = sSup ℳ` of all subgroups `V ~ L₀` achieving defect at most `dMin`.

## Main declarations

- `Subgroup.exists_characteristic_commensurable_of_autInvariant_uniform`,
  `AddSubgroup.exists_characteristic_commensurable_of_autInvariant_uniform`: Bergman–Lenstra /
  Schlichting's theorem producing a characteristic subgroup commensurable with every member of an
  automorphism-invariant uniformly commensurable nonempty family in a commutative group.

## References

* Andrey R. Chekhlov, Peter V. Danchev, *Solution to the Uniformly Fully Inert Subgroups Problem
  for Abelian Groups*, arXiv:2307.15932 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Subgroup

section Helpers

variable {G : Type*} [Group G]

@[to_additive]
private lemma commensurable_inf_left {H K L : Subgroup G}
    (hHL : H.Commensurable L) (hKL : K.Commensurable L) :
    (H ⊓ K).Commensurable L :=
  ⟨hHL.1.inf hKL.1, by have hHL2 := hHL.2; exact isFiniteRelIndex_of_le_right L inf_le_left⟩

@[to_additive]
private lemma commensurable_map {G' : Type*} [Group G'] {H K : Subgroup G}
    (f : G →* G') (h : H.Commensurable K) :
    (H.map f).Commensurable (K.map f) :=
  ⟨h.1.map f, h.2.map f⟩

@[to_additive]
private lemma isFiniteRelIndex_and_le_mul_of_commensurable {U L₀ L : Subgroup G}
    (hUL₀ : U.Commensurable L₀) (hLL₀ : L.IsFiniteRelIndex L₀) :
    L.IsFiniteRelIndex U ∧ L.relIndex U ≤ L.relIndex L₀ * L₀.relIndex U := by
  have hL₀U : L₀.IsFiniteRelIndex U := hUL₀.2
  have hInfFin : L.IsFiniteRelIndex (L₀ ⊓ U) := by
    have hLL₀' := hLL₀
    exact isFiniteRelIndex_of_le_right L inf_le_left
  have hInfLe : L.relIndex (L₀ ⊓ U) ≤ L.relIndex L₀ :=
    relIndex_le_of_le_right inf_le_left hLL₀.relIndex_ne_zero
  have hProdNe : (L ⊓ L₀).relIndex U ≠ 0 := by
    rw [← relIndex_inf_mul_relIndex L L₀ U]
    exact mul_ne_zero hInfFin.relIndex_ne_zero hL₀U.relIndex_ne_zero
  have hProdFin : (L ⊓ L₀).IsFiniteRelIndex U :=
    isFiniteRelIndex_iff_relIndex_ne_zero.mpr hProdNe
  have hLU : L.IsFiniteRelIndex U :=
    isFiniteRelIndex_of_le_left U (inf_le_left : L ⊓ L₀ ≤ L)
  refine ⟨hLU, ?_⟩
  calc
    L.relIndex U ≤ (L ⊓ L₀).relIndex U :=
      relIndex_le_of_le_left (inf_le_left : L ⊓ L₀ ≤ L) hProdNe
    _ = L.relIndex (L₀ ⊓ U) * L₀.relIndex U := (relIndex_inf_mul_relIndex L L₀ U).symm
    _ ≤ L.relIndex L₀ * L₀.relIndex U := Nat.mul_le_mul_right _ hInfLe

@[to_additive]
private lemma le_sup_of_relIndex_eq {W V L U₀ : Subgroup G} (hWV : W ≤ V) (hWU₀ : W ≤ U₀)
    [hFinV : L.IsFiniteRelIndex V] (heq : L.relIndex W = L.relIndex V) :
    V ≤ U₀ ⊔ L := by
  have hFinW : L.IsFiniteRelIndex W := isFiniteRelIndex_of_le_right L hWV
  let emb := quotientSubgroupOfEmbeddingOfLE L hWV
  let fW : Fintype (W ⧸ L.subgroupOf W) := Fintype.ofFinite _
  let fV : Fintype (V ⧸ L.subgroupOf V) := Fintype.ofFinite _
  have hcard : @Fintype.card _ fW = @Fintype.card _ fV := by
    have hcW : @Fintype.card _ fW = L.relIndex W := by
      rw [← @Nat.card_eq_fintype_card _ fW]; rfl
    have hcV : @Fintype.card _ fV = L.relIndex V := by
      rw [← @Nat.card_eq_fintype_card _ fV]; rfl
    rw [hcW, hcV, heq]
  have hbij : Function.Bijective emb :=
    (@Fintype.bijective_iff_injective_and_card _ _ fW fV emb).mpr ⟨emb.injective, hcard⟩
  intro v hv
  obtain ⟨q, hq⟩ := hbij.2 (QuotientGroup.mk ⟨v, hv⟩)
  induction q using QuotientGroup.induction_on with
  | H w =>
    rw [quotientSubgroupOfEmbeddingOfLE_apply_mk] at hq
    have hmemV : (inclusion hWV w)⁻¹ * ⟨v, hv⟩ ∈ L.subgroupOf V := QuotientGroup.eq.mp hq
    have hmemL : (w : G)⁻¹ * v ∈ L := hmemV
    have hv_eq : v = (w : G) * ((w : G)⁻¹ * v) := (mul_inv_cancel_left (w : G) v).symm
    rw [hv_eq]
    exact mul_mem_sup (hWU₀ w.property) hmemL

@[to_additive]
private lemma commensurable_finset_inf {L₀ U₀ : Subgroup G} (hU₀ : U₀.Commensurable L₀)
    {ι : Type*} (t : Finset ι) (f : ι → Subgroup G)
    (ht : ∀ i ∈ t, (f i).Commensurable L₀) :
    (U₀ ⊓ t.inf f).Commensurable L₀ := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hU₀
  | @insert a s ha ih =>
    rw [Finset.inf_insert, inf_left_comm]
    exact commensurable_inf_left (ht a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))

@[to_additive]
private def finJoin (U₀ : Subgroup G) {S : Set (Subgroup G)} (t : Finset S) : Subgroup G :=
  U₀ ⊔ t.sup Subtype.val

@[to_additive]
private lemma finJoin_mono {U₀ : Subgroup G} {S : Set (Subgroup G)} {t₁ t₂ : Finset S}
    (h : t₁ ⊆ t₂) : finJoin U₀ t₁ ≤ finJoin U₀ t₂ :=
  sup_le_sup_left (Finset.sup_mono h) U₀

@[to_additive]
private def directedJoin (U₀ : Subgroup G) (S : Set (Subgroup G)) : Subgroup G where
  carrier := {x : G | ∃ t : Finset S, x ∈ finJoin U₀ t}
  one_mem' := ⟨∅, one_mem _⟩
  mul_mem' {x y} hx hy := by
    classical
    rcases hx with ⟨t₁, hx₁⟩
    rcases hy with ⟨t₂, hy₂⟩
    exact ⟨t₁ ∪ t₂, mul_mem (finJoin_mono Finset.subset_union_left hx₁)
      (finJoin_mono Finset.subset_union_right hy₂)⟩
  inv_mem' {x} hx := by
    rcases hx with ⟨t, hxt⟩
    exact ⟨t, inv_mem hxt⟩

@[to_additive]
private lemma directedJoin_le {U₀ K : Subgroup G} {S : Set (Subgroup G)}
    (hU₀ : U₀ ≤ K) (hS : ∀ V ∈ S, V ≤ K) :
    directedJoin U₀ S ≤ K := by
  have hfin : ∀ t : Finset S, finJoin U₀ t ≤ K := fun t ↦
    sup_le hU₀ (Finset.sup_le fun v _ ↦ hS v.val v.property)
  rw [le_iff_mem_imp_mem]
  rintro x ⟨t, hx⟩
  exact hfin t hx

@[to_additive]
private lemma le_directedJoin {U₀ V : Subgroup G} {S : Set (Subgroup G)} (hV : V ∈ S) :
    V ≤ directedJoin U₀ S := by
  let v0 : S := ⟨V, hV⟩
  let s0 : Finset S := {v0}
  have hVle : V ≤ finJoin U₀ s0 :=
    le_sup_of_le_right (Finset.le_sup (f := Subtype.val) (Finset.mem_singleton_self v0))
  rw [le_iff_mem_imp_mem]
  exact fun x hx ↦ ⟨s0, hVle hx⟩

@[to_additive]
private lemma sSup_eq_directedJoin {U₀ : Subgroup G} {S : Set (Subgroup G)} (hU₀ : U₀ ∈ S) :
    sSup S = directedJoin U₀ S :=
  le_antisymm
    (sSup_le fun _ hV ↦ le_directedJoin hV)
    (directedJoin_le (le_sSup hU₀) fun _ hV ↦ le_sSup hV)

@[to_additive]
private lemma isFiniteRelIndex_sSup_of_finJoin_le {U₀ : Subgroup G} {S : Set (Subgroup G)}
    (hU₀ : U₀ ∈ S) {N : ℕ}
    (hBound : ∀ t : Finset S, U₀.IsFiniteRelIndex (finJoin U₀ t) ∧
      U₀.relIndex (finJoin U₀ t) ≤ N) :
    U₀.IsFiniteRelIndex (sSup S) := by
  classical
  let K : Subgroup G := sSup S
  change U₀.IsFiniteRelIndex K
  rw [isFiniteRelIndex_iff_finiteIndex, finiteIndex_iff_finite_quotient]
  by_contra hNotFin
  have hInf : Infinite (K ⧸ U₀.subgroupOf K) := not_finite_iff_infinite.mp hNotFin
  let embNat : ℕ ↪ (K ⧸ U₀.subgroupOf K) := @Infinite.natEmbedding _ hInf
  let rep : Fin (N + 1) → K := fun i ↦ Quotient.out (embNat i.val)
  have hmemDir : ∀ i : Fin (N + 1), ∃ t : Finset S, (rep i : G) ∈ finJoin U₀ t := by
    intro i
    have hmemK : (rep i : G) ∈ sSup S := (rep i).property
    rwa [sSup_eq_directedJoin hU₀] at hmemK
  choose t ht using hmemDir
  let T : Finset S := Finset.univ.biUnion t
  have htT : ∀ i : Fin (N + 1), (rep i : G) ∈ finJoin U₀ T := fun i ↦
    finJoin_mono (Finset.subset_biUnion_of_mem t (Finset.mem_univ i)) (ht i)
  let proj : Fin (N + 1) → finJoin U₀ T ⧸ U₀.subgroupOf (finJoin U₀ T) :=
    fun i ↦ QuotientGroup.mk ⟨(rep i : G), htT i⟩
  have hinj : Function.Injective proj := by
    intro i j hij
    have hrelT : (⟨(rep i : G), htT i⟩ : finJoin U₀ T)⁻¹ * ⟨(rep j : G), htT j⟩ ∈
        U₀.subgroupOf (finJoin U₀ T) := QuotientGroup.eq.mp hij
    have hrelK : (rep i)⁻¹ * (rep j) ∈ U₀.subgroupOf K := hrelT
    have hmk : (QuotientGroup.mk (rep i) : K ⧸ U₀.subgroupOf K) = QuotientGroup.mk (rep j) :=
      QuotientGroup.eq.mpr hrelK
    have hout : embNat i.val = embNat j.val := by
      simpa only [rep, QuotientGroup.mk, Quotient.out_eq] using hmk
    exact Fin.ext (embNat.injective hout)
  obtain ⟨hFinT, hLeT⟩ := hBound T
  have hFinQuot : Finite (finJoin U₀ T ⧸ U₀.subgroupOf (finJoin U₀ T)) := by
    have hFinT' := hFinT
    infer_instance
  have hcardLe : Nat.card (Fin (N + 1)) ≤
      Nat.card (finJoin U₀ T ⧸ U₀.subgroupOf (finJoin U₀ T)) :=
    @Nat.card_le_card_of_injective _ _ hFinQuot proj hinj
  have hcardEq : Nat.card (finJoin U₀ T ⧸ U₀.subgroupOf (finJoin U₀ T)) =
      U₀.relIndex (finJoin U₀ T) := rfl
  rw [Nat.card_fin, hcardEq] at hcardLe
  omega

end Helpers

/-! ### Bergman–Lenstra / Schlichting theorem on commutative groups -/

section CommGroup

variable {G : Type*} [CommGroup G]

/-- **Bergman–Lenstra and Schlichting's theorem (commutative groups)**: if `ℱ` is a nonempty
automorphism-invariant family of subgroups of a commutative group `G` that is uniformly pairwise
commensurable (`∃ k > 0, ∀ L₁ ∈ ℱ, ∀ L₂ ∈ ℱ, L₂.IsFiniteRelIndex L₁ ∧ L₂.relIndex L₁ ≤ k`), then
there exists a characteristic subgroup `K` of `G` commensurable with every subgroup in `ℱ`. -/
@[to_additive /-- **Bergman–Lenstra and Schlichting's theorem (additive commutative groups)**: if
`ℱ` is a nonempty automorphism-invariant family of subgroups of an additive abelian group `G` that
is uniformly pairwise commensurable
(`∃ k > 0, ∀ L₁ ∈ ℱ, ∀ L₂ ∈ ℱ, L₂.IsFiniteRelIndex L₁ ∧ L₂.relIndex L₁ ≤ k`), then there exists a
characteristic subgroup `K` of `G` commensurable with every subgroup in `ℱ`. -/]
theorem exists_characteristic_commensurable_of_autInvariant_uniform
    {ℱ : Set (Subgroup G)} (hℱ : ℱ.Nonempty)
    (hAut : ∀ φ : G ≃* G, ∀ L ∈ ℱ, L.map φ.toMonoidHom ∈ ℱ)
    (hUnif : ∃ k : ℕ, 0 < k ∧
      ∀ L₁ ∈ ℱ, ∀ L₂ ∈ ℱ, L₂.IsFiniteRelIndex L₁ ∧ L₂.relIndex L₁ ≤ k) :
    ∃ K : Subgroup G, K.Characteristic ∧ ∀ L ∈ ℱ, L.Commensurable K := by
  classical
  rcases hℱ with ⟨L₀, hL₀⟩
  rcases hUnif with ⟨k, _, hBoundℱ⟩
  have hCommL₀ : ∀ L ∈ ℱ, L.Commensurable L₀ := fun L hL ↦
    ⟨(hBoundℱ L₀ hL₀ L hL).1, (hBoundℱ L hL L₀ hL₀).1⟩
  let P : ℕ → Prop := fun d ↦
    ∃ U : Subgroup G, U.Commensurable L₀ ∧ ∀ L ∈ ℱ, L.relIndex U ≤ d
  have hP_ex : ∃ d : ℕ, P d :=
    ⟨k, L₀, Commensurable.refl L₀, fun L hL ↦ (hBoundℱ L₀ hL₀ L hL).2⟩
  let dMin : ℕ := Nat.find hP_ex
  have hdMin_spec : P dMin := Nat.find_spec hP_ex
  rcases hdMin_spec with ⟨U₀, hU₀_comm, hU₀_le⟩
  have hdMin_pos : 0 < dMin := by
    have hpos : 0 < L₀.relIndex U₀ := @relIndex_pos _ _ L₀ U₀ hU₀_comm.2
    exact lt_of_lt_of_le hpos (hU₀_le L₀ hL₀)
  let ℳ : Set (Subgroup G) :=
    {U : Subgroup G | U.Commensurable L₀ ∧ ∀ L ∈ ℱ, L.relIndex U ≤ dMin}
  have hU₀_mem : U₀ ∈ ℳ := ⟨hU₀_comm, hU₀_le⟩
  have hℳ_aut : ∀ φ : G ≃* G, ∀ V ∈ ℳ, V.map φ.toMonoidHom ∈ ℳ := by
    intro φ V ⟨hV_comm, hV_le⟩
    refine ⟨(commensurable_map φ.toMonoidHom hV_comm).trans
      (hCommL₀ _ (hAut φ L₀ hL₀)), fun L hL ↦ ?_⟩
    have hInvMem : L.map φ.symm.toMonoidHom ∈ ℱ := hAut φ.symm L hL
    have heq : L.relIndex (V.map φ.toMonoidHom) =
        (L.map φ.symm.toMonoidHom).relIndex V := by
      have hmap : L = (L.map φ.symm.toMonoidHom).map φ.toMonoidHom := by
        ext x; simp
      conv_lhs => rw [hmap]
      exact relIndex_map_map_of_injective _ _ φ.injective
    rw [heq]
    exact hV_le _ hInvMem
  let K : Subgroup G := sSup ℳ
  have hK_char : K.Characteristic :=
    characteristic_iff_map_le.mpr fun φ ↦
      map_le_iff_le_comap.mpr
        (sSup_le fun V hV ↦ map_le_iff_le_comap.mp (le_sSup (hℳ_aut φ V hV)))
  have hFinBound : ∀ t : Finset ℳ,
      U₀.IsFiniteRelIndex (finJoin U₀ t) ∧
        U₀.relIndex (finJoin U₀ t) ≤ U₀.relIndex L₀ * k := by
    intro t
    let W : Subgroup G := U₀ ⊓ t.inf Subtype.val
    have hW_comm : W.Commensurable L₀ :=
      commensurable_finset_inf hU₀_comm t Subtype.val fun v _ ↦ v.property.1
    have hWU₀ : W ≤ U₀ := inf_le_left
    have hW_le : ∀ L ∈ ℱ, L.relIndex W ≤ dMin := fun L hL ↦ by
      have hFinLU₀ : L.IsFiniteRelIndex U₀ :=
        (isFiniteRelIndex_and_le_mul_of_commensurable hU₀_comm (hBoundℱ L₀ hL₀ L hL).1).1
      exact (relIndex_le_of_le_right hWU₀ hFinLU₀.relIndex_ne_zero).trans (hU₀_le L hL)
    have hAttain : ∃ L ∈ ℱ, L.relIndex W = dMin := by
      by_contra hNo
      push Not at hNo
      have hLt : ∀ L ∈ ℱ, L.relIndex W ≤ dMin - 1 := fun L hL ↦ by
        have h1 := hW_le L hL
        have h2 := hNo L hL
        omega
      have hMin := Nat.find_min hP_ex (m := dMin - 1) (by omega)
      exact hMin ⟨W, hW_comm, hLt⟩
    rcases hAttain with ⟨Lstar, hLstar, hLstar_eq⟩
    have hJoinLe : finJoin U₀ t ≤ U₀ ⊔ Lstar := by
      refine sup_le le_sup_left (Finset.sup_le fun v hv ↦ ?_)
      have hWv : W ≤ v.val := inf_le_right.trans (Finset.inf_le hv)
      have hFinLv : Lstar.IsFiniteRelIndex v.val :=
        (isFiniteRelIndex_and_le_mul_of_commensurable v.property.1
          (hBoundℱ L₀ hL₀ Lstar hLstar).1).1
      have hv_eq : Lstar.relIndex W = Lstar.relIndex v.val := by
        have hge : Lstar.relIndex W ≤ Lstar.relIndex v.val :=
          relIndex_le_of_le_right hWv hFinLv.relIndex_ne_zero
        have hle : Lstar.relIndex v.val ≤ dMin := v.property.2 Lstar hLstar
        omega
      exact @le_sup_of_relIndex_eq _ _ W v.val Lstar U₀ hWv hWU₀ hFinLv hv_eq
    obtain ⟨hU₀LstarFin, hU₀LstarLe⟩ :=
      isFiniteRelIndex_and_le_mul_of_commensurable (hCommL₀ Lstar hLstar) hU₀_comm.1
    have hSupFin : U₀.IsFiniteRelIndex (Lstar ⊔ U₀) := by
      rw [isFiniteRelIndex_iff_relIndex_ne_zero, relIndex_sup_right]
      exact hU₀LstarFin.relIndex_ne_zero
    have hSupFin' : U₀.IsFiniteRelIndex (U₀ ⊔ Lstar) := by
      simpa only [sup_comm] using hSupFin
    have hJoinFin : U₀.IsFiniteRelIndex (finJoin U₀ t) :=
      isFiniteRelIndex_of_le_right U₀ hJoinLe
    refine ⟨hJoinFin, ?_⟩
    calc
      U₀.relIndex (finJoin U₀ t) ≤ U₀.relIndex (U₀ ⊔ Lstar) :=
        relIndex_le_of_le_right hJoinLe hSupFin'.relIndex_ne_zero
      _ = U₀.relIndex (Lstar ⊔ U₀) := by rw [sup_comm]
      _ = U₀.relIndex Lstar := relIndex_sup_right Lstar U₀
      _ ≤ U₀.relIndex L₀ * L₀.relIndex Lstar := hU₀LstarLe
      _ ≤ U₀.relIndex L₀ * k :=
        Nat.mul_le_mul_left _ (hBoundℱ Lstar hLstar L₀ hL₀).2
  have hU₀K_fin : U₀.IsFiniteRelIndex K :=
    isFiniteRelIndex_sSup_of_finJoin_le hU₀_mem hFinBound
  have hU₀_le_K : U₀ ≤ K := le_sSup hU₀_mem
  have hKU₀_fin : K.IsFiniteRelIndex U₀ := by
    rw [isFiniteRelIndex_iff_relIndex_ne_zero, relIndex_eq_one.mpr hU₀_le_K]
    exact one_ne_zero
  have hU₀_comm_K : U₀.Commensurable K := ⟨hU₀K_fin, hKU₀_fin⟩
  have hL₀_comm_K : L₀.Commensurable K := hU₀_comm.symm.trans hU₀_comm_K
  exact ⟨K, hK_char, fun L hL ↦ (hCommL₀ L hL).trans hL₀_comm_K⟩

end CommGroup

end Subgroup
