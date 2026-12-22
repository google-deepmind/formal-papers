module

public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import TauCeti.LinearAlgebra.RootSystem.RootLength
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SimplyLaced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Root-Coroot Pairing Multiplicities Across Irreducible Dynkin Types

For a valid irreducible crystallographic Dynkin type `t`, a root index `α : Fin t.numRoots`, and an
integer `m : ℤ`, the **pairing multiplicity** `t.pairingMult ht α m` counts the roots `β` of
`t.rationalRootSystem ht` whose Cartan integer `⟨β, α^∨⟩` equals `m`. In the adjoint representation
of a split simple Lie algebra of type `t`, these multiplicities govern the eigenspace dimensions of
each root coroot `h_α` on the root spaces and hence determine the multivariable characteristic
polynomial restricted to embedded `𝔰𝔩₂`-triples.

## Main declarations

* `TauCeti.DynkinType.pairingMult`, `TauCeti.DynkinType.pairingMult_def`:
  number of roots `β` satisfying `(t.rationalRootSystem ht).pairingIn ℤ β α = m`.
* `TauCeti.DynkinType.sum_pairingMult_eq_numRoots`, `TauCeti.DynkinType.pairingMult_neg_eq`,
  `TauCeti.DynkinType.pairingMult_weylGroup_smul`,
  `TauCeti.DynkinType.exists_simpleIndex_pairingMult_eq`:
  support in `{-3, -2, -1, 0, 1, 2, 3}`, reflection symmetry `m ↦ -m`, Weyl-group invariance, and
  reduction of arbitrary roots to Bourbaki simple roots.
* `TauCeti.DynkinType.pairingMult_A`, `TauCeti.DynkinType.pairingMult_B_long`,
  `TauCeti.DynkinType.pairingMult_B_short`, `TauCeti.DynkinType.pairingMult_C_long`,
  `TauCeti.DynkinType.pairingMult_C_short`, `TauCeti.DynkinType.pairingMult_D`,
  `TauCeti.DynkinType.pairingMult_G2_long`, `TauCeti.DynkinType.pairingMult_G2_short`,
  `TauCeti.DynkinType.pairingMult_F4_long`, `TauCeti.DynkinType.pairingMult_F4_short`,
  `TauCeti.DynkinType.pairingMult_E6`, `TauCeti.DynkinType.pairingMult_E7`,
  `TauCeti.DynkinType.pairingMult_E8`:
  exact closed-form pairing multiplicities at `m ∈ {0, 1, 2, 3}` for every Bourbaki simple root of
  each of the nine irreducible Dynkin families.

## References

* Amin Geng, Shoumin Liu, Xumin Wang, *Characteristic polynomials and finitely dimensional
  representations of simple Lie Algebras*, arXiv:2211.00979 (2022) (source licensed under CC0
  1.0).
-/

public section

namespace TauCeti.DynkinType

open scoped BigOperators
open _root_.Matrix

/-! ### 1. Pairing multiplicities, crystallographic support, and Weyl invariance -/

/-- For a valid Dynkin type `t`, root index `α : Fin t.numRoots`, and integer `m : ℤ`,
`t.pairingMult ht α m` counts the roots `β` of `t.rationalRootSystem ht` whose Cartan integer
`⟨β, α^∨⟩` equals `m`. -/
noncomputable def pairingMult (t : DynkinType) (ht : t.Valid)
    (α : Fin t.numRoots) (m : ℤ) : ℕ :=
  (Finset.univ.filter fun β : Fin t.numRoots ↦
    (t.rationalRootSystem ht).pairingIn ℤ β α = m).card

theorem pairingMult_def (t : DynkinType) (ht : t.Valid)
    (α : Fin t.numRoots) (m : ℤ) :
    t.pairingMult ht α m =
      (Finset.univ.filter fun β : Fin t.numRoots ↦
        (t.rationalRootSystem ht).pairingIn ℤ β α = m).card := by
  unfold pairingMult
  rfl

private lemma pairingIn_rationalRootSystem_mem (t : DynkinType) (ht : t.Valid)
    (β α : Fin t.numRoots) :
    (t.rationalRootSystem ht).pairingIn ℤ β α ∈ ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ) := by
  have h := (t.rationalRootSystem ht).pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed β α
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ |
      ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;>
    simp [h1]

/-- Every Cartan integer in a reduced crystallographic root system lies in
`{-3, -2, -1, 0, 1, 2, 3}`, so `t.pairingMult ht α m` vanishes outside this set. -/
theorem pairingMult_eq_zero_of_notMem (t : DynkinType) (ht : t.Valid)
    (α : Fin t.numRoots) {m : ℤ} (hm : m ∉ ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ)) :
    t.pairingMult ht α m = 0 := by
  rw [pairingMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro β _ hβ
  exact hm (hβ ▸ pairingIn_rationalRootSystem_mem t ht β α)

/-- Summing `t.pairingMult ht α m` over `m ∈ {-3, -2, -1, 0, 1, 2, 3}` recovers `t.numRoots`. -/
theorem sum_pairingMult_eq_numRoots (t : DynkinType) (ht : t.Valid) (α : Fin t.numRoots) :
    ∑ m ∈ ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ), t.pairingMult ht α m = t.numRoots := by
  simp only [pairingMult_def]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun β : Fin t.numRoots ↦ (t.rationalRootSystem ht).pairingIn ℤ β α)
    (s := Finset.univ) (t := ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ))
    (fun β _ ↦ pairingIn_rationalRootSystem_mem t ht β α)
  simpa using hsum.symm

/-- Automorphisms of the rational root system preserve all pairing multiplicities. -/
@[simp]
theorem pairingMult_aut_smul (t : DynkinType) (ht : t.Valid)
    (g : (t.rationalRootSystem ht).Aut) (α : Fin t.numRoots) (m : ℤ) :
    t.pairingMult ht (g • α) m = t.pairingMult ht α m := by
  rw [pairingMult_def, pairingMult_def]
  have hsmul : g • α = g.indexEquiv α := rfl
  refine Finset.card_bij (fun β _ ↦ g.indexEquiv.symm β) ?_ ?_ ?_
  · intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
    have h := g.toHom.pairingIn_indexEquiv ℤ (g.indexEquiv.symm β) α
    rw [Equiv.apply_symm_apply] at h
    rw [hsmul] at hβ
    exact h.symm.trans hβ
  · intro β₁ _ β₂ _ h
    exact g.indexEquiv.symm.injective h
  · intro β hβ
    refine ⟨g.indexEquiv β, ?_, g.indexEquiv.symm_apply_apply β⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
    rw [hsmul]
    exact (g.toHom.pairingIn_indexEquiv ℤ β α).trans hβ

/-- Pairing multiplicities are invariant under the Weyl group action on the root index `α`. -/
@[simp]
theorem pairingMult_weylGroup_smul (t : DynkinType) (ht : t.Valid)
    (w : (t.rationalRootSystem ht).weylGroup) (α : Fin t.numRoots) (m : ℤ) :
    t.pairingMult ht (w • α) m = t.pairingMult ht α m :=
  pairingMult_aut_smul t ht (w : (t.rationalRootSystem ht).Aut) α m

private lemma pairingMult_reflectionPerm (t : DynkinType) (ht : t.Valid)
    (γ α : Fin t.numRoots) (m : ℤ) :
    t.pairingMult ht ((t.rationalRootSystem ht).reflectionPerm γ α) m =
      t.pairingMult ht α m :=
  pairingMult_aut_smul t ht (RootPairing.Equiv.reflection (t.rationalRootSystem ht) γ) α m

/-- Reflection `reflectionPerm α α` negates `α^∨` and preserves the root system, so pairing
multiplicities are symmetric under `m ↦ -m`. -/
theorem pairingMult_neg_eq (t : DynkinType) (ht : t.Valid) (α : Fin t.numRoots) (m : ℤ) :
    t.pairingMult ht α (-m) = t.pairingMult ht α m := by
  let P := t.rationalRootSystem ht
  rw [← pairingMult_reflectionPerm t ht α α (-m), pairingMult_def, pairingMult_def]
  congr 1
  ext β
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hneg : P.pairingIn ℤ β (P.reflectionPerm α α) = -P.pairingIn ℤ β α := by
    apply FaithfulSMul.algebraMap_injective ℤ ℚ
    rw [map_neg, P.algebraMap_pairingIn, P.algebraMap_pairingIn,
      ← P.root_coroot_eq_pairing, ← P.root_coroot_eq_pairing]
    change P.coroot' (P.reflectionPerm α α) (P.root β) = -(P.coroot' α (P.root β))
    rw [P.coroot'_reflectionPerm_self, LinearMap.neg_apply]
  rw [hneg, neg_inj]

/-- Every root `α` lies in the Weyl orbit of a Bourbaki simple root, hence has the same pairing
multiplicities as some simple root `t.simpleIndex ht i`. -/
theorem exists_simpleIndex_pairingMult_eq (t : DynkinType) (ht : t.Valid) (α : Fin t.numRoots) :
    ∃ i : Fin t.rank, ∀ m : ℤ,
      t.pairingMult ht α m = t.pairingMult ht (t.simpleIndex ht i) m := by
  obtain ⟨β, hβ, w, rfl⟩ :=
    TauCeti.exists_mem_support_weylGroupToPerm_eq (t.rationalBase ht) α
  obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hβ
  refine ⟨i, fun m ↦ ?_⟩
  exact pairingMult_weylGroup_smul t ht w (t.simpleIndex ht i) m

private lemma pairingMult_zero_add_two_mul (t : DynkinType) (ht : t.Valid) (α : Fin t.numRoots) :
    t.pairingMult ht α 0 +
      2 * (t.pairingMult ht α 1 + t.pairingMult ht α 2 + t.pairingMult ht α 3) =
      t.numRoots := by
  have hsum := sum_pairingMult_eq_numRoots t ht α
  have h1 : t.pairingMult ht α (-1) = t.pairingMult ht α 1 := pairingMult_neg_eq t ht α 1
  have h2 : t.pairingMult ht α (-2) = t.pairingMult ht α 2 := pairingMult_neg_eq t ht α 2
  have h3 : t.pairingMult ht α (-3) = t.pairingMult ht α 3 := pairingMult_neg_eq t ht α 3
  simp only [Finset.sum_insert (by decide : (-3 : ℤ) ∉ ({-2, -1, 0, 1, 2, 3} : Finset ℤ)),
    Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2, 3} : Finset ℤ)),
    Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2, 3} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ)),
    Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3} : Finset ℤ)),
    Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3} : Finset ℤ)),
    Finset.sum_singleton] at hsum
  omega

private lemma pairingIn_simplyConnectedRootDatum_eq (t : DynkinType) (ht : t.Valid)
    (β α : Fin t.numRoots) :
    (t.simplyConnectedRootDatum ht).pairingIn ℤ β α =
      (t.simplyConnectedRootDatum ht).pairing β α := by
  have h := (t.simplyConnectedRootDatum ht).algebraMap_pairingIn ℤ β α
  rwa [Algebra.algebraMap_self, RingHom.id_apply] at h

private lemma pairingIn_rationalRootSystem_simpleIndex (t : DynkinType) (ht : t.Valid)
    (β : Fin t.numRoots) (i : Fin t.rank) :
    (t.rationalRootSystem ht).pairingIn ℤ β (t.simpleIndex ht i) =
      (t.simplyConnectedRootDatum ht).root β i := by
  rw [pairingIn_rationalRootSystem, pairingIn_simplyConnectedRootDatum_eq,
    ← RootPairing.root_coroot_eq_pairing, toLinearMap_simplyConnectedRootDatum_apply_apply,
    coroot_simpleIndex, dotProduct_single, mul_one]

private lemma pairingMult_simpleIndex_eq_card_root (t : DynkinType) (ht : t.Valid)
    (i : Fin t.rank) (m : ℤ) :
    t.pairingMult ht (t.simpleIndex ht i) m =
      (Finset.univ.filter fun β : Fin t.numRoots ↦
        (t.simplyConnectedRootDatum ht).root β i = m).card := by
  simp only [pairingMult_def, pairingIn_rationalRootSystem_simpleIndex]

private lemma pairingMult_simpleIndex_eq_of_singleBond (t : DynkinType) (ht : t.Valid)
    {i j : Fin t.rank} (hij : t.cartanMatrix i j = -1) (hji : t.cartanMatrix j i = -1)
    (m : ℤ) :
    t.pairingMult ht (t.simpleIndex ht i) m = t.pairingMult ht (t.simpleIndex ht j) m := by
  let P := t.rationalRootSystem ht
  set αi := t.simpleIndex ht i
  set αj := t.simpleIndex ht j
  have hrefl : P.reflectionPerm αj (P.reflectionPerm αi αj) = αi := by
    apply P.root.injective
    have hpij : P.pairing αi αj = -1 := by
      rw [pairing_rationalRootSystem, pairing_simpleIndex, hij, Int.cast_neg, Int.cast_one]
    have hpji : P.pairing αj αi = -1 := by
      rw [pairing_rationalRootSystem, pairing_simpleIndex, hji, Int.cast_neg, Int.cast_one]
    rw [P.root_reflectionPerm, P.root_reflectionPerm, P.reflection_apply_root,
      map_sub, map_smul, P.reflection_apply_self, P.reflection_apply_root, hpji, hpij]
    module
  rw [← hrefl, pairingMult_reflectionPerm, pairingMult_reflectionPerm]

/-! ### 2. Uniform simply-laced theory and types `Aₙ`, `Dₙ`, `E₆`, `E₇`, `E₈` -/

section SimplyLaced

private lemma pairingMult_simpleIndex_eq_of_isSimplyLaced {t : DynkinType}
    (ht : t.Valid) (hs : t.IsSimplyLaced) (i j : Fin t.rank) (m : ℤ) :
    t.pairingMult ht (t.simpleIndex ht i) m = t.pairingMult ht (t.simpleIndex ht j) m := by
  obtain ⟨p⟩ := (connected_diagramGraph_cartanMatrix ht).preconnected i j
  induction p with
  | nil => rfl
  | @cons u v w huv _ ih =>
    refine (pairingMult_simpleIndex_eq_of_singleBond t ht ?_ ?_ m).trans ih
    · rw [diagramGraph_adj] at huv
      have hsl := (isSimplyLaced_cartanMatrix_iff_of_valid ht).mpr hs huv.1
      exact hsl.resolve_left huv.2.1
    · have hsymm := huv.symm
      rw [diagramGraph_adj] at hsymm
      have hsl := (isSimplyLaced_cartanMatrix_iff_of_valid ht).mpr hs hsymm.1
      exact hsl.resolve_left hsymm.2.1

private lemma pairingMult_three_of_isSimplyLaced {t : DynkinType}
    (ht : t.Valid) (hs : t.IsSimplyLaced) (α : Fin t.numRoots) :
    t.pairingMult ht α 3 = 0 := by
  rw [pairingMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro β _ hβ
  have hsymm : (t.rationalRootSystem ht).pairingIn ℤ β α =
      (t.rationalRootSystem ht).pairingIn ℤ α β := by
    rw [pairingIn_rationalRootSystem, pairingIn_rationalRootSystem,
      pairingIn_simplyConnectedRootDatum_eq, pairingIn_simplyConnectedRootDatum_eq,
      pairing_simplyConnectedRootDatum_comm t ht hs]
  have hmem := (t.rationalRootSystem ht).pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed β α
  rw [← hsymm, hβ] at hmem
  simp at hmem

private lemma pairingMult_two_of_isSimplyLaced {t : DynkinType}
    (ht : t.Valid) (hs : t.IsSimplyLaced) (α : Fin t.numRoots) :
    t.pairingMult ht α 2 = 1 := by
  let P := t.rationalRootSystem ht
  rw [pairingMult_def]
  have hset : (Finset.univ.filter fun β : Fin t.numRoots ↦ P.pairingIn ℤ β α = 2) = {α} := by
    ext β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hβ ↦ ?_, fun h ↦ by rw [h]; exact P.pairingIn_same ℤ α⟩
    by_contra hne
    by_cases hneg : P.root β = -P.root α
    · have hp : P.pairing β α = -2 := by
        rw [← P.root_coroot_eq_pairing, hneg, map_neg, LinearMap.neg_apply,
          P.root_coroot_eq_pairing, P.pairing_same]
      have hp' : P.pairing β α = 2 := by
        simpa [hβ] using (P.algebraMap_pairingIn ℤ β α).symm
      linarith
    · have hne_root : P.root β ≠ P.root α := fun hr ↦ hne (P.root.injective hr)
      have hmem := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' β α hne_root hneg
      have hsymm : P.pairingIn ℤ β α = P.pairingIn ℤ α β := by
        rw [pairingIn_rationalRootSystem, pairingIn_rationalRootSystem,
          pairingIn_simplyConnectedRootDatum_eq, pairingIn_simplyConnectedRootDatum_eq,
          pairing_simplyConnectedRootDatum_comm t ht hs]
      rw [← hsymm, hβ] at hmem
      simp at hmem
  rw [hset, Finset.card_singleton]

private lemma sum_sq_root_simpleIndex_of_isSimplyLaced {t : DynkinType}
    (ht : t.Valid) (hs : t.IsSimplyLaced) (k : Fin t.rank) :
    (∑ β : Fin t.numRoots, ((t.simplyConnectedRootDatum ht).root β k) ^ 2) =
      2 * ∑ β : Fin t.numRoots,
        (t.simplyConnectedRootDatum ht).coroot β k *
          (t.simplyConnectedRootDatum ht).root β k := by
  let D := t.simplyConnectedRootDatum ht
  let sk : Equiv.Perm (Fin t.numRoots) := D.reflectionPerm (t.simpleIndex ht k)
  have hcoroot (β : Fin t.numRoots) : D.coroot (sk β) k = D.coroot β k - D.root β k := by
    have hc := congrFun (coroot_reflectionPerm_simpleIndex t ht hs k β) k
    rw [← root_eq_coroot_vecMul_cartanMatrix t ht hs β] at hc
    simpa [sk] using hc
  have hroot (β : Fin t.numRoots) : D.root (sk β) k = -D.root β k := by
    have hr := congrFun (D.root_reflectionPerm (t.simpleIndex ht k) β) k
    rw [RootPairing.reflection_apply_root, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      root_simpleIndex] at hr
    dsimp only at hr
    rw [t.cartanMatrix_apply_same k, ← RootPairing.root_coroot_eq_pairing,
      toLinearMap_simplyConnectedRootDatum_apply_apply, coroot_simpleIndex,
      dotProduct_single, mul_one] at hr
    dsimp [sk]
    linarith
  have hsum : (∑ β : Fin t.numRoots, D.coroot β k * D.root β k) =
      ∑ β : Fin t.numRoots, (-(D.coroot β k * D.root β k) + (D.root β k) ^ 2) := by
    calc
      ∑ β : Fin t.numRoots, D.coroot β k * D.root β k
        = ∑ β : Fin t.numRoots, D.coroot (sk β) k * D.root (sk β) k :=
            (Equiv.sum_comp sk (fun β ↦ D.coroot β k * D.root β k)).symm
      _ = ∑ β : Fin t.numRoots, (-(D.coroot β k * D.root β k) + (D.root β k) ^ 2) := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [hcoroot β, hroot β]
            ring
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
  linarith

private lemma rank_mul_two_mul_pairingMult_one_add_eight_of_isSimplyLaced {t : DynkinType}
    (ht : t.Valid) (hs : t.IsSimplyLaced) (i : Fin t.rank) :
    t.rank * (2 * t.pairingMult ht (t.simpleIndex ht i) 1 + 8) = 4 * t.numRoots := by
  let D := t.simplyConnectedRootDatum ht
  let P := t.rationalRootSystem ht
  have hsq_single (k : Fin t.rank) :
      (∑ β : Fin t.numRoots, (D.root β k) ^ 2) =
        ((2 * t.pairingMult ht (t.simpleIndex ht k) 1 + 8 : ℕ) : ℤ) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (g := fun β : Fin t.numRoots ↦ P.pairingIn ℤ β (t.simpleIndex ht k))
      (f := fun β : Fin t.numRoots ↦ (P.pairingIn ℤ β (t.simpleIndex ht k)) ^ 2)
      (s := Finset.univ) (t := ({-3, -2, -1, 0, 1, 2, 3} : Finset ℤ))
      (fun β _ ↦ pairingIn_rationalRootSystem_mem t ht β (t.simpleIndex ht k))
    have hterm (m : ℤ) :
        (∑ β ∈ Finset.univ.filter (fun β : Fin t.numRoots ↦
            P.pairingIn ℤ β (t.simpleIndex ht k) = m),
          (P.pairingIn ℤ β (t.simpleIndex ht k)) ^ 2) =
          (t.pairingMult ht (t.simpleIndex ht k) m : ℤ) * m ^ 2 := by
      have hcon : (∑ β ∈ Finset.univ.filter (fun β : Fin t.numRoots ↦
            P.pairingIn ℤ β (t.simpleIndex ht k) = m),
          (P.pairingIn ℤ β (t.simpleIndex ht k)) ^ 2) =
          ∑ _β ∈ Finset.univ.filter (fun β : Fin t.numRoots ↦
            P.pairingIn ℤ β (t.simpleIndex ht k) = m), m ^ 2 :=
        Finset.sum_congr rfl fun β hβ ↦ by rw [(Finset.mem_filter.mp hβ).2]
      rw [hcon, Finset.sum_const, nsmul_eq_mul, pairingMult_def]
    dsimp only [P] at hterm hfib
    simp only [hterm] at hfib
    simp only [pairingIn_rationalRootSystem_simpleIndex] at hfib
    have h1 : t.pairingMult ht (t.simpleIndex ht k) (-1) =
        t.pairingMult ht (t.simpleIndex ht k) 1 :=
      pairingMult_neg_eq t ht _ 1
    have h2 : t.pairingMult ht (t.simpleIndex ht k) 2 = 1 :=
      pairingMult_two_of_isSimplyLaced ht hs _
    have hm2 : t.pairingMult ht (t.simpleIndex ht k) (-2) = 1 := by
      rw [pairingMult_neg_eq, h2]
    have h3 : t.pairingMult ht (t.simpleIndex ht k) 3 = 0 :=
      pairingMult_three_of_isSimplyLaced ht hs _
    have hm3 : t.pairingMult ht (t.simpleIndex ht k) (-3) = 0 := by
      rw [pairingMult_neg_eq, h3]
    simp only [Finset.sum_insert (by decide : (-3 : ℤ) ∉ ({-2, -1, 0, 1, 2, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3} : Finset ℤ)),
      Finset.sum_singleton, hm3, hm2, h1, h2, h3] at hfib
    push_cast
    dsimp only [D]
    norm_num at hfib
    linarith
  have htotal : (∑ k : Fin t.rank, ∑ β : Fin t.numRoots, (D.root β k) ^ 2) =
      4 * (t.numRoots : ℤ) := by
    dsimp only [D]
    simp only [sum_sq_root_simpleIndex_of_isSimplyLaced ht hs, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hdot (β : Fin t.numRoots) :
        (∑ k : Fin t.rank,
          (t.simplyConnectedRootDatum ht).coroot β k *
            (t.simplyConnectedRootDatum ht).root β k) = 2 := by
      have hp : (t.simplyConnectedRootDatum ht).root β ⬝ᵥ
          (t.simplyConnectedRootDatum ht).coroot β = 2 := by
        rw [← toLinearMap_simplyConnectedRootDatum_apply_apply t ht,
          RootPairing.root_coroot_eq_pairing, (t.simplyConnectedRootDatum ht).pairing_same]
      simpa [dotProduct, mul_comm] using hp
    simp [hdot]
    ring
  have hconst : (∑ k : Fin t.rank, ∑ β : Fin t.numRoots, (D.root β k) ^ 2) =
      (t.rank : ℤ) * ((2 * t.pairingMult ht (t.simpleIndex ht i) 1 + 8 : ℕ) : ℤ) := by
    have hk (k : Fin t.rank) : (∑ β : Fin t.numRoots, (D.root β k) ^ 2) =
        ((2 * t.pairingMult ht (t.simpleIndex ht i) 1 + 8 : ℕ) : ℤ) := by
      rw [hsq_single k, pairingMult_simpleIndex_eq_of_isSimplyLaced ht hs k i 1]
    simp [hk]
  exact_mod_cast hconst.symm.trans htotal

@[simp]
theorem pairingMult_A_one {n : ℕ} (ht : (A n).Valid) (i : Fin n) :
    (A n).pairingMult ht ((A n).simpleIndex ht i) 1 = 2 * n - 2 := by
  have hn : 1 ≤ n := valid_A.mp ht
  have hrel := rank_mul_two_mul_pairingMult_one_add_eight_of_isSimplyLaced ht (isSimplyLaced_A n) i
  simp only [rank_A, numRoots_A] at hrel
  have hrel' :
      n * (2 * (A n).pairingMult ht ((A n).simpleIndex ht i) 1 + 8) = n * (4 * (n + 1)) := by
    rw [hrel]; ring
  have hcancel := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) hrel'
  omega

@[simp]
theorem pairingMult_A_zero {n : ℕ} (ht : (A n).Valid) (i : Fin n) :
    (A n).pairingMult ht ((A n).simpleIndex ht i) 0 = n ^ 2 + 2 - 3 * n := by
  have hn : 1 ≤ n := valid_A.mp ht
  have hsum := pairingMult_zero_add_two_mul (A n) ht ((A n).simpleIndex ht i)
  have h1 := pairingMult_A_one ht i
  have h2 := pairingMult_two_of_isSimplyLaced ht (isSimplyLaced_A n) ((A n).simpleIndex ht i)
  have h3 := pairingMult_three_of_isSimplyLaced ht (isSimplyLaced_A n) ((A n).simpleIndex ht i)
  simp only [numRoots_A, h1, h2, h3] at hsum
  have hsub1 : 2 ≤ 2 * n := by omega
  have hsub2 : 3 * n ≤ n ^ 2 + 2 := by
    rcases lt_or_ge n 3 with hlt | hge
    · interval_cases n <;> norm_num
    · nlinarith
  zify [hsub1, hsub2] at hsum ⊢
  linarith

@[simp]
theorem pairingMult_A_two {n : ℕ} (ht : (A n).Valid) (i : Fin n) :
    (A n).pairingMult ht ((A n).simpleIndex ht i) 2 = 1 :=
  pairingMult_two_of_isSimplyLaced ht (isSimplyLaced_A n) ((A n).simpleIndex ht i)

@[simp]
theorem pairingMult_A_three {n : ℕ} (ht : (A n).Valid) (i : Fin n) :
    (A n).pairingMult ht ((A n).simpleIndex ht i) 3 = 0 :=
  pairingMult_three_of_isSimplyLaced ht (isSimplyLaced_A n) ((A n).simpleIndex ht i)

/-- Closed-form pairing multiplicities for any simple root of type `Aₙ` (`1 ≤ n`). -/
theorem pairingMult_A {n : ℕ} (ht : (A n).Valid) (i : Fin n) :
    (A n).pairingMult ht ((A n).simpleIndex ht i) 0 = n ^ 2 + 2 - 3 * n ∧
    (A n).pairingMult ht ((A n).simpleIndex ht i) 1 = 2 * n - 2 ∧
    (A n).pairingMult ht ((A n).simpleIndex ht i) 2 = 1 ∧
    (A n).pairingMult ht ((A n).simpleIndex ht i) 3 = 0 :=
  ⟨pairingMult_A_zero ht i, pairingMult_A_one ht i,
    pairingMult_A_two ht i, pairingMult_A_three ht i⟩

@[simp]
theorem pairingMult_D_one {n : ℕ} (ht : (D n).Valid) (i : Fin n) :
    (D n).pairingMult ht ((D n).simpleIndex ht i) 1 = 4 * n - 8 := by
  have hn : 4 ≤ n := valid_D.mp ht
  have hrel := rank_mul_two_mul_pairingMult_one_add_eight_of_isSimplyLaced ht (isSimplyLaced_D n) i
  simp only [rank_D, numRoots_D] at hrel
  have hrel' : n * (2 * (D n).pairingMult ht ((D n).simpleIndex ht i) 1 + 8) =
      n * (8 * (n - 1)) := by
    rw [hrel]; ring
  have hcancel := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) hrel'
  omega

@[simp]
theorem pairingMult_D_zero {n : ℕ} (ht : (D n).Valid) (i : Fin n) :
    (D n).pairingMult ht ((D n).simpleIndex ht i) 0 = 2 * n ^ 2 + 14 - 10 * n := by
  have hn : 4 ≤ n := valid_D.mp ht
  have hsum := pairingMult_zero_add_two_mul (D n) ht ((D n).simpleIndex ht i)
  have h1 := pairingMult_D_one ht i
  have h2 := pairingMult_two_of_isSimplyLaced ht (isSimplyLaced_D n) ((D n).simpleIndex ht i)
  have h3 := pairingMult_three_of_isSimplyLaced ht (isSimplyLaced_D n) ((D n).simpleIndex ht i)
  simp only [numRoots_D, h1, h2, h3] at hsum
  have hsub0 : 1 ≤ n := by omega
  have hsub1 : 8 ≤ 4 * n := by omega
  have hsub2 : 10 * n ≤ 2 * n ^ 2 + 14 := by nlinarith
  zify [hsub0, hsub1, hsub2] at hsum ⊢
  linarith

@[simp]
theorem pairingMult_D_two {n : ℕ} (ht : (D n).Valid) (i : Fin n) :
    (D n).pairingMult ht ((D n).simpleIndex ht i) 2 = 1 :=
  pairingMult_two_of_isSimplyLaced ht (isSimplyLaced_D n) ((D n).simpleIndex ht i)

@[simp]
theorem pairingMult_D_three {n : ℕ} (ht : (D n).Valid) (i : Fin n) :
    (D n).pairingMult ht ((D n).simpleIndex ht i) 3 = 0 :=
  pairingMult_three_of_isSimplyLaced ht (isSimplyLaced_D n) ((D n).simpleIndex ht i)

/-- Closed-form pairing multiplicities for any simple root of type `Dₙ` (`4 ≤ n`). -/
theorem pairingMult_D {n : ℕ} (ht : (D n).Valid) (i : Fin n) :
    (D n).pairingMult ht ((D n).simpleIndex ht i) 0 = 2 * n ^ 2 + 14 - 10 * n ∧
    (D n).pairingMult ht ((D n).simpleIndex ht i) 1 = 4 * n - 8 ∧
    (D n).pairingMult ht ((D n).simpleIndex ht i) 2 = 1 ∧
    (D n).pairingMult ht ((D n).simpleIndex ht i) 3 = 0 :=
  ⟨pairingMult_D_zero ht i, pairingMult_D_one ht i,
    pairingMult_D_two ht i, pairingMult_D_three ht i⟩

@[simp]
theorem pairingMult_E6_zero (ht : E6.Valid) (i : Fin 6) :
    E6.pairingMult ht (E6.simpleIndex ht i) 0 = 30 := by
  have hrel := rank_mul_two_mul_pairingMult_one_add_eight_of_isSimplyLaced ht isSimplyLaced_E6 i
  have hsum := pairingMult_zero_add_two_mul E6 ht (E6.simpleIndex ht i)
  have h2 := pairingMult_two_of_isSimplyLaced ht isSimplyLaced_E6 (E6.simpleIndex ht i)
  have h3 := pairingMult_three_of_isSimplyLaced ht isSimplyLaced_E6 (E6.simpleIndex ht i)
  simp only [rank_E6, numRoots_E6] at hrel hsum
  omega

@[simp]
theorem pairingMult_E6_one (ht : E6.Valid) (i : Fin 6) :
    E6.pairingMult ht (E6.simpleIndex ht i) 1 = 20 := by
  have hrel := rank_mul_two_mul_pairingMult_one_add_eight_of_isSimplyLaced ht isSimplyLaced_E6 i
  simp only [rank_E6, numRoots_E6] at hrel
  omega

@[simp]
theorem pairingMult_E6_two (ht : E6.Valid) (i : Fin 6) :
    E6.pairingMult ht (E6.simpleIndex ht i) 2 = 1 :=
  pairingMult_two_of_isSimplyLaced ht isSimplyLaced_E6 (E6.simpleIndex ht i)

@[simp]
theorem pairingMult_E6_three (ht : E6.Valid) (i : Fin 6) :
    E6.pairingMult ht (E6.simpleIndex ht i) 3 = 0 :=
  pairingMult_three_of_isSimplyLaced ht isSimplyLaced_E6 (E6.simpleIndex ht i)

/-- Closed-form pairing multiplicities for any simple root of type `E₆`. -/
theorem pairingMult_E6 (ht : E6.Valid) (i : Fin 6) :
    E6.pairingMult ht (E6.simpleIndex ht i) 0 = 30 ∧
    E6.pairingMult ht (E6.simpleIndex ht i) 1 = 20 ∧
    E6.pairingMult ht (E6.simpleIndex ht i) 2 = 1 ∧
    E6.pairingMult ht (E6.simpleIndex ht i) 3 = 0 :=
  ⟨pairingMult_E6_zero ht i, pairingMult_E6_one ht i,
    pairingMult_E6_two ht i, pairingMult_E6_three ht i⟩

@[simp]
theorem pairingMult_E7_zero (ht : E7.Valid) (i : Fin 7) :
    E7.pairingMult ht (E7.simpleIndex ht i) 0 = 60 := by
  have hrel := rank_mul_two_mul_pairingMult_one_add_eight_of_isSimplyLaced ht isSimplyLaced_E7 i
  have hsum := pairingMult_zero_add_two_mul E7 ht (E7.simpleIndex ht i)
  have h2 := pairingMult_two_of_isSimplyLaced ht isSimplyLaced_E7 (E7.simpleIndex ht i)
  have h3 := pairingMult_three_of_isSimplyLaced ht isSimplyLaced_E7 (E7.simpleIndex ht i)
  simp only [rank_E7, numRoots_E7] at hrel hsum
  omega

@[simp]
theorem pairingMult_E7_one (ht : E7.Valid) (i : Fin 7) :
    E7.pairingMult ht (E7.simpleIndex ht i) 1 = 32 := by
  have hrel := rank_mul_two_mul_pairingMult_one_add_eight_of_isSimplyLaced ht isSimplyLaced_E7 i
  simp only [rank_E7, numRoots_E7] at hrel
  omega

@[simp]
theorem pairingMult_E7_two (ht : E7.Valid) (i : Fin 7) :
    E7.pairingMult ht (E7.simpleIndex ht i) 2 = 1 :=
  pairingMult_two_of_isSimplyLaced ht isSimplyLaced_E7 (E7.simpleIndex ht i)

@[simp]
theorem pairingMult_E7_three (ht : E7.Valid) (i : Fin 7) :
    E7.pairingMult ht (E7.simpleIndex ht i) 3 = 0 :=
  pairingMult_three_of_isSimplyLaced ht isSimplyLaced_E7 (E7.simpleIndex ht i)

/-- Closed-form pairing multiplicities for any simple root of type `E₇`. -/
theorem pairingMult_E7 (ht : E7.Valid) (i : Fin 7) :
    E7.pairingMult ht (E7.simpleIndex ht i) 0 = 60 ∧
    E7.pairingMult ht (E7.simpleIndex ht i) 1 = 32 ∧
    E7.pairingMult ht (E7.simpleIndex ht i) 2 = 1 ∧
    E7.pairingMult ht (E7.simpleIndex ht i) 3 = 0 :=
  ⟨pairingMult_E7_zero ht i, pairingMult_E7_one ht i,
    pairingMult_E7_two ht i, pairingMult_E7_three ht i⟩

@[simp]
theorem pairingMult_E8_zero (ht : E8.Valid) (i : Fin 8) :
    E8.pairingMult ht (E8.simpleIndex ht i) 0 = 126 := by
  have hrel := rank_mul_two_mul_pairingMult_one_add_eight_of_isSimplyLaced ht isSimplyLaced_E8 i
  have hsum := pairingMult_zero_add_two_mul E8 ht (E8.simpleIndex ht i)
  have h2 := pairingMult_two_of_isSimplyLaced ht isSimplyLaced_E8 (E8.simpleIndex ht i)
  have h3 := pairingMult_three_of_isSimplyLaced ht isSimplyLaced_E8 (E8.simpleIndex ht i)
  simp only [rank_E8, numRoots_E8] at hrel hsum
  omega

@[simp]
theorem pairingMult_E8_one (ht : E8.Valid) (i : Fin 8) :
    E8.pairingMult ht (E8.simpleIndex ht i) 1 = 56 := by
  have hrel := rank_mul_two_mul_pairingMult_one_add_eight_of_isSimplyLaced ht isSimplyLaced_E8 i
  simp only [rank_E8, numRoots_E8] at hrel
  omega

@[simp]
theorem pairingMult_E8_two (ht : E8.Valid) (i : Fin 8) :
    E8.pairingMult ht (E8.simpleIndex ht i) 2 = 1 :=
  pairingMult_two_of_isSimplyLaced ht isSimplyLaced_E8 (E8.simpleIndex ht i)

@[simp]
theorem pairingMult_E8_three (ht : E8.Valid) (i : Fin 8) :
    E8.pairingMult ht (E8.simpleIndex ht i) 3 = 0 :=
  pairingMult_three_of_isSimplyLaced ht isSimplyLaced_E8 (E8.simpleIndex ht i)

/-- Closed-form pairing multiplicities for any simple root of type `E₈`. -/
theorem pairingMult_E8 (ht : E8.Valid) (i : Fin 8) :
    E8.pairingMult ht (E8.simpleIndex ht i) 0 = 126 ∧
    E8.pairingMult ht (E8.simpleIndex ht i) 1 = 56 ∧
    E8.pairingMult ht (E8.simpleIndex ht i) 2 = 1 ∧
    E8.pairingMult ht (E8.simpleIndex ht i) 3 = 0 :=
  ⟨pairingMult_E8_zero ht i, pairingMult_E8_one ht i,
    pairingMult_E8_two ht i, pairingMult_E8_three ht i⟩

end SimplyLaced

/-! ### 3. Multiply-laced exceptional types `G₂` and `F₄` -/

section ExceptionalMultiplyLaced

private lemma pairingMult_G2_eq_card (ht : G2.Valid) (i : Fin 2) (m : ℤ) :
    G2.pairingMult ht (G2.simpleIndex ht i) m =
      (Finset.univ.filter fun β : Fin 12 ↦ g2Root β i = m).card := by
  refine (pairingMult_simpleIndex_eq_card_root G2 ht i m).trans ?_
  simp only [simplyConnectedRootDatum_G2, g2SimplyConnectedRootDatum_root]
  rfl

/-- Closed-form pairing multiplicities for the long simple root of type `G₂`. -/
theorem pairingMult_G2_long (ht : G2.Valid) {i : Fin 2} (hi : G2.IsLongSimpleRoot i) :
    G2.pairingMult ht (G2.simpleIndex ht i) 0 = 2 ∧
    G2.pairingMult ht (G2.simpleIndex ht i) 1 = 4 ∧
    G2.pairingMult ht (G2.simpleIndex ht i) 2 = 1 ∧
    G2.pairingMult ht (G2.simpleIndex ht i) 3 = 0 := by
  simp only [isLongSimpleRoot_G2] at hi
  have hi1 : i = 1 := Fin.ext hi
  subst hi1
  simp only [pairingMult_G2_eq_card, g2Root_apply]
  decide

/-- Closed-form pairing multiplicities for the short simple root of type `G₂`. -/
theorem pairingMult_G2_short (ht : G2.Valid) {i : Fin 2} (hi : ¬ G2.IsLongSimpleRoot i) :
    G2.pairingMult ht (G2.simpleIndex ht i) 0 = 2 ∧
    G2.pairingMult ht (G2.simpleIndex ht i) 1 = 2 ∧
    G2.pairingMult ht (G2.simpleIndex ht i) 2 = 1 ∧
    G2.pairingMult ht (G2.simpleIndex ht i) 3 = 2 := by
  simp only [isLongSimpleRoot_G2] at hi
  have hi0 : i = 0 := by fin_cases i <;> simp_all
  subst hi0
  simp only [pairingMult_G2_eq_card, g2Root_apply]
  decide

private lemma pairingMult_F4_eq_card (ht : F4.Valid) (i : Fin 4) (m : ℤ) :
    F4.pairingMult ht (F4.simpleIndex ht i) m =
      (Finset.univ.filter fun β : Fin 48 ↦ f4Root β i = m).card := by
  refine (pairingMult_simpleIndex_eq_card_root F4 ht i m).trans ?_
  simp only [simplyConnectedRootDatum_F4, f4SimplyConnectedRootDatum_root]
  rfl

/-- Closed-form pairing multiplicities for any long simple root of type `F₄`. -/
theorem pairingMult_F4_long (ht : F4.Valid) {i : Fin 4} (hi : F4.IsLongSimpleRoot i) :
    F4.pairingMult ht (F4.simpleIndex ht i) 0 = 18 ∧
    F4.pairingMult ht (F4.simpleIndex ht i) 1 = 14 ∧
    F4.pairingMult ht (F4.simpleIndex ht i) 2 = 1 ∧
    F4.pairingMult ht (F4.simpleIndex ht i) 3 = 0 := by
  simp only [isLongSimpleRoot_F4] at hi
  change (i : ℕ) < 2 at hi
  simp only [pairingMult_F4_eq_card]
  fin_cases i <;> first | decide | exact absurd hi (by decide)

/-- Closed-form pairing multiplicities for any short simple root of type `F₄`. -/
theorem pairingMult_F4_short (ht : F4.Valid) {i : Fin 4} (hi : ¬ F4.IsLongSimpleRoot i) :
    F4.pairingMult ht (F4.simpleIndex ht i) 0 = 18 ∧
    F4.pairingMult ht (F4.simpleIndex ht i) 1 = 8 ∧
    F4.pairingMult ht (F4.simpleIndex ht i) 2 = 7 ∧
    F4.pairingMult ht (F4.simpleIndex ht i) 3 = 0 := by
  simp only [isLongSimpleRoot_F4] at hi
  change ¬ (i : ℕ) < 2 at hi
  simp only [pairingMult_F4_eq_card]
  fin_cases i <;> first | decide | exact absurd (by decide) hi

end ExceptionalMultiplyLaced

/-! ### 4. Multiply-laced classical types `Bₙ` and `Cₙ` -/

section ClassicalMultiplyLaced

private def bcCoord {n : ℕ} (c : ℤ) (g : Fin n → ℤ) (p : Fin n × Fin n × Bool) : ℤ :=
  (if p.2.2 then -1 else 1) *
    if p.1 < p.2.1 then g p.1 - g p.2.1
    else if p.2.1 < p.1 then g p.1 + g p.2.1
    else c * g p.1

private lemma card_filter_bcCoord_last {n : ℕ} (hn : 2 ≤ n) :
    let g : Fin n → ℤ := fun a ↦ if (a : ℕ) = n - 1 then 1 else 0
    (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦ bcCoord 2 g p = 1).card = 2 * n - 2 ∧
    (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦ bcCoord 2 g p = 2).card = 1 ∧
    (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦ bcCoord 1 (2 • g) p = 1).card = 0 ∧
    (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦ bcCoord 1 (2 • g) p = 2).card =
      2 * n - 1 := by
  intro g
  let last : Fin n := ⟨n - 1, by omega⟩
  let f1 : Fin (n - 1) → Fin n × Fin n × Bool := fun x ↦ (⟨x, by omega⟩, last, true)
  let f2 : Fin (n - 1) → Fin n × Fin n × Bool := fun x ↦ (last, ⟨x, by omega⟩, false)
  have hf1_inj : Function.Injective f1 := fun x y h ↦ by
    simpa [f1, Fin.ext_iff] using congrArg Prod.fst h
  have hf2_inj : Function.Injective f2 := fun x y h ↦ by
    simpa [f2, Fin.ext_iff] using congrArg (fun q ↦ q.2.1) h
  have hdisj12 : Disjoint (Finset.univ.image f1) (Finset.univ.image f2) := by
    rw [Finset.disjoint_left]
    rintro p hp1 hp2
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hp2
    have hval : (x : ℕ) = n - 1 := congrArg (fun q ↦ (q.1 : ℕ)) hy.symm
    omega
  have hset_c1 : (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦ bcCoord 2 g p = 1) =
      Finset.univ.image f1 ∪ Finset.univ.image f2 := by
    ext ⟨a, b, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hp
      dsimp only [bcCoord, g] at hp
      rcases lt_trichotomy a b with hab | rfl | hba
      · rw [ite_eq_left hab] at hp
        have ha : (a : ℕ) ≠ n - 1 := by have := b.isLt; have : (a : ℕ) < (b : ℕ) := hab; omega
        rw [ite_eq_right ha] at hp
        by_cases hb : (b : ℕ) = n - 1
        · rw [ite_eq_left hb] at hp
          cases s
          · norm_num at hp
          · left
            refine ⟨⟨a, by omega⟩, ?_⟩
            ext <;> simp [f1, last, hb]
        · rw [ite_eq_right hb] at hp
          cases s <;> norm_num at hp
      · rw [ite_eq_right (lt_irrefl a), ite_eq_right (lt_irrefl a)] at hp
        by_cases ha : (a : ℕ) = n - 1
        · rw [ite_eq_left ha] at hp; cases s <;> norm_num at hp
        · rw [ite_eq_right ha] at hp; cases s <;> norm_num at hp
      · rw [ite_eq_right (asymm hba), ite_eq_left hba] at hp
        have hb : (b : ℕ) ≠ n - 1 := by have := a.isLt; have : (b : ℕ) < (a : ℕ) := hba; omega
        rw [ite_eq_right hb] at hp
        by_cases ha : (a : ℕ) = n - 1
        · rw [ite_eq_left ha] at hp
          cases s
          · right
            refine ⟨⟨b, by omega⟩, ?_⟩
            ext <;> simp [f2, last, ha]
          · norm_num at hp
        · rw [ite_eq_right ha] at hp
          cases s <;> norm_num at hp
    · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
      · have hxlt : (⟨x, by omega⟩ : Fin n) < last := Fin.mk_lt_of_lt_val x.isLt
        rw [← hx]
        dsimp only [f1, bcCoord, g, last]
        rw [ite_eq_left hxlt, ite_eq_right (Nat.ne_of_lt x.isLt), ite_eq_left rfl]
        norm_num
      · have hxlt : (⟨x, by omega⟩ : Fin n) < last := Fin.mk_lt_of_lt_val x.isLt
        rw [← hx]
        dsimp only [f2, bcCoord, g, last]
        rw [ite_eq_right (asymm hxlt), ite_eq_left hxlt, ite_eq_left rfl,
          ite_eq_right (Nat.ne_of_lt x.isLt)]
        norm_num
  have hset_c2 : (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦ bcCoord 2 g p = 2) =
      {(last, last, false)} := by
    ext ⟨a, b, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hp
      dsimp only [bcCoord, g] at hp
      rcases lt_trichotomy a b with hab | rfl | hba
      · rw [ite_eq_left hab] at hp
        split_ifs at hp <;> cases s <;> omega
      · rw [ite_eq_right (lt_irrefl a), ite_eq_right (lt_irrefl a)] at hp
        by_cases ha : (a : ℕ) = n - 1
        · rw [ite_eq_left ha] at hp
          cases s
          · ext <;> simp [last, ha]
          · norm_num at hp
        · rw [ite_eq_right ha] at hp
          cases s <;> norm_num at hp
      · rw [ite_eq_right (asymm hba), ite_eq_left hba] at hp
        split_ifs at hp <;> cases s <;> omega
    · intro h
      rw [h]
      dsimp only [bcCoord, g, last]
      rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), ite_eq_left rfl]
      norm_num
  have hg2 : (2 • g) = fun a : Fin n ↦ if (a : ℕ) = n - 1 then (2 : ℤ) else 0 := by
    ext a; dsimp [g]; split_ifs <;> norm_num
  have hset_b1 : (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦
      bcCoord 1 (2 • g) p = 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨a, b, s⟩ _
    rw [hg2]
    dsimp only [bcCoord]
    split_ifs <;> cases s <;> omega
  have hset_b2 : (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦ bcCoord 1 (2 • g) p = 2) =
      (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦ bcCoord 2 g p = 1) ∪
        {(last, last, false)} := by
    ext ⟨a, b, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [hg2]
      dsimp only [bcCoord, g]
      rw [ite_eq_left hab, ite_eq_left hab]
      have hne : ((a, b, s) : Fin n × Fin n × Bool) ≠ (last, last, false) := fun h ↦ by
        have h1 := congrArg Prod.fst h
        have h2 := congrArg (fun q ↦ q.2.1) h
        dsimp only at h1 h2
        rw [h1, h2] at hab
        exact lt_irrefl _ hab
      rw [or_iff_left hne]
      split_ifs <;> cases s <;> omega
    · have hnot1 : bcCoord 2 g (a, a, s) ≠ 1 := by
        dsimp only [bcCoord, g]
        rw [ite_eq_right (lt_irrefl a), ite_eq_right (lt_irrefl a)]
        split_ifs <;> cases s <;> omega
      rw [or_iff_right hnot1]
      constructor
      · intro hp
        rw [hg2] at hp
        dsimp only [bcCoord] at hp
        rw [ite_eq_right (lt_irrefl a), ite_eq_right (lt_irrefl a)] at hp
        by_cases ha : (a : ℕ) = n - 1
        · rw [ite_eq_left ha] at hp
          cases s
          · ext <;> simp [last, ha]
          · norm_num at hp
        · rw [ite_eq_right ha] at hp
          cases s <;> norm_num at hp
      · intro h
        rw [h, hg2]
        dsimp only [bcCoord, last]
        rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), ite_eq_left rfl]
        norm_num
    · rw [hg2]
      dsimp only [bcCoord, g]
      rw [ite_eq_right (asymm hba), ite_eq_left hba,
        ite_eq_right (asymm hba), ite_eq_left hba]
      have hne : ((a, b, s) : Fin n × Fin n × Bool) ≠ (last, last, false) := fun h ↦ by
        have h1 := congrArg Prod.fst h
        have h2 := congrArg (fun q ↦ q.2.1) h
        dsimp only at h1 h2
        rw [h1, h2] at hba
        exact lt_irrefl _ hba
      rw [or_iff_left hne]
      split_ifs <;> cases s <;> omega
  have hcard_c1 : (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦
      bcCoord 2 g p = 1).card = 2 * n - 2 := by
    rw [hset_c1, Finset.card_union_of_disjoint hdisj12,
      Finset.card_image_of_injective _ hf1_inj, Finset.card_image_of_injective _ hf2_inj,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hdisj_b2 : Disjoint
      (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦ bcCoord 2 g p = 1)
      {(last, last, false)} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_filter]
    rintro ⟨-, hc⟩
    dsimp only [bcCoord, g, last] at hc
    rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), ite_eq_left rfl] at hc
    norm_num at hc
  refine ⟨hcard_c1, ?_, ?_, ?_⟩
  · rw [hset_c2, Finset.card_singleton]
  · rw [hset_b1, Finset.card_empty]
  · rw [hset_b2, Finset.card_union_of_disjoint hdisj_b2, hcard_c1, Finset.card_singleton]
    omega

private lemma card_filter_bcCoord_zero {n : ℕ} (hn : 2 ≤ n) :
    let g : Fin n → ℤ := fun a ↦ (if (a : ℕ) = 0 then 1 else 0) - (if (a : ℕ) = 1 then 1 else 0)
    (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦ bcCoord 2 g p = 1).card = 4 * n - 8 ∧
    (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦ bcCoord 2 g p = 2).card = 3 ∧
    (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦ bcCoord 1 g p = 1).card = 4 * n - 6 ∧
    (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦ bcCoord 1 g p = 2).card = 1 := by
  intro g
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let u1 : Fin (n - 2) → Fin n × Fin n × Bool := fun x ↦ (i0, ⟨(x : ℕ) + 2, by omega⟩, false)
  let u2 : Fin (n - 2) → Fin n × Fin n × Bool := fun x ↦ (i1, ⟨(x : ℕ) + 2, by omega⟩, true)
  let u3 : Fin (n - 2) → Fin n × Fin n × Bool := fun x ↦ (⟨(x : ℕ) + 2, by omega⟩, i0, false)
  let u4 : Fin (n - 2) → Fin n × Fin n × Bool := fun x ↦ (⟨(x : ℕ) + 2, by omega⟩, i1, true)
  have hu1 : Function.Injective u1 := fun x y h ↦ by
    have := congrArg (fun q ↦ (q.2.1 : ℕ)) h; dsimp [u1] at this; exact Fin.ext (by omega)
  have hu2 : Function.Injective u2 := fun x y h ↦ by
    have := congrArg (fun q ↦ (q.2.1 : ℕ)) h; dsimp [u2] at this; exact Fin.ext (by omega)
  have hu3 : Function.Injective u3 := fun x y h ↦ by
    have := congrArg (fun q ↦ (q.1 : ℕ)) h; dsimp [u3] at this; exact Fin.ext (by omega)
  have hu4 : Function.Injective u4 := fun x y h ↦ by
    have := congrArg (fun q ↦ (q.1 : ℕ)) h; dsimp [u4] at this; exact Fin.ext (by omega)
  let S_off : Finset (Fin n × Fin n × Bool) :=
    (Finset.univ.image u1 ∪ Finset.univ.image u2) ∪
      (Finset.univ.image u3 ∪ Finset.univ.image u4)
  have hcard_S_off : S_off.card = 4 * n - 8 := by
    have hd12 : Disjoint (Finset.univ.image u1) (Finset.univ.image u2) := by
      rw [Finset.disjoint_left]
      rintro _ hp1 hp2
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hp2
      simp [u1, u2] at hy
    have hd34 : Disjoint (Finset.univ.image u3) (Finset.univ.image u4) := by
      rw [Finset.disjoint_left]
      rintro _ hp1 hp2
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hp2
      simp [u3, u4] at hy
    have hd_all : Disjoint (Finset.univ.image u1 ∪ Finset.univ.image u2)
        (Finset.univ.image u3 ∪ Finset.univ.image u4) := by
      rw [Finset.disjoint_left]
      rintro p hpL hpR
      have hL : (p.1 : ℕ) < 2 := by
        rcases Finset.mem_union.mp hpL with hp | hp <;>
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp <;> simp [u1, u2, i0, i1]
      have hR : 2 ≤ (p.1 : ℕ) := by
        rcases Finset.mem_union.mp hpR with hp | hp <;>
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp <;> simp [u3, u4]
      omega
    dsimp only [S_off]
    rw [Finset.card_union_of_disjoint hd_all, Finset.card_union_of_disjoint hd12,
      Finset.card_union_of_disjoint hd34, Finset.card_image_of_injective _ hu1,
      Finset.card_image_of_injective _ hu2, Finset.card_image_of_injective _ hu3,
      Finset.card_image_of_injective _ hu4, Finset.card_univ, Fintype.card_fin]
    omega
  have hg0 : g i0 = 1 := by dsimp [g, i0]
  have hg1 : g i1 = -1 := by dsimp [g, i1]
  have hge2 {a : Fin n} (ha : 2 ≤ (a : ℕ)) : g a = 0 := by
    dsimp [g]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
  have hset_c1 : (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦ bcCoord 2 g p = 1) =
      S_off := by
    ext ⟨a, b, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_off, Finset.mem_union,
      Finset.mem_image]
    constructor
    · intro hp
      dsimp only [bcCoord] at hp
      rcases lt_trichotomy a b with hab | rfl | hba
      · rw [ite_eq_left hab] at hp
        have hab' : (a : ℕ) < (b : ℕ) := hab
        rcases (show (a : ℕ) = 0 ∨ (a : ℕ) = 1 ∨ 2 ≤ (a : ℕ) by omega) with ha | ha | ha
        · have ha' : a = i0 := Fin.ext ha; subst ha'; rw [hg0] at hp
          rcases (show (b : ℕ) = 1 ∨ 2 ≤ (b : ℕ) by omega) with hb | hb
          · have hb' : b = i1 := Fin.ext hb; subst hb'; rw [hg1] at hp
            cases s <;> norm_num at hp
          · rw [hge2 hb] at hp
            cases s
            · left; left; refine ⟨⟨(b : ℕ) - 2, by omega⟩, ?_⟩
              ext <;> simp [u1]; omega
            · norm_num at hp
        · have ha' : a = i1 := Fin.ext ha; subst ha'; rw [hg1, hge2 (by omega)] at hp
          cases s
          · norm_num at hp
          · left; right; refine ⟨⟨(b : ℕ) - 2, by omega⟩, ?_⟩
            ext <;> simp [u2]; omega
        · rw [hge2 ha, hge2 (by omega)] at hp; cases s <;> norm_num at hp
      · rw [ite_eq_right (lt_irrefl a), ite_eq_right (lt_irrefl a)] at hp
        dsimp [g] at hp; split_ifs at hp <;> cases s <;> omega
      · rw [ite_eq_right (asymm hba), ite_eq_left hba] at hp
        have hba' : (b : ℕ) < (a : ℕ) := hba
        rcases (show (b : ℕ) = 0 ∨ (b : ℕ) = 1 ∨ 2 ≤ (b : ℕ) by omega) with hb | hb | hb
        · have hb' : b = i0 := Fin.ext hb; subst hb'; rw [hg0] at hp
          rcases (show (a : ℕ) = 1 ∨ 2 ≤ (a : ℕ) by omega) with ha | ha
          · have ha' : a = i1 := Fin.ext ha; subst ha'; rw [hg1] at hp
            cases s <;> norm_num at hp
          · rw [hge2 ha] at hp
            cases s
            · right; left; refine ⟨⟨(a : ℕ) - 2, by omega⟩, ?_⟩
              ext <;> simp [u3]; omega
            · norm_num at hp
        · have hb' : b = i1 := Fin.ext hb; subst hb'; rw [hg1, hge2 (by omega)] at hp
          cases s
          · norm_num at hp
          · right; right; refine ⟨⟨(a : ℕ) - 2, by omega⟩, ?_⟩
            ext <;> simp [u4]; omega
        · rw [hge2 hb, hge2 (by omega)] at hp; cases s <;> norm_num at hp
    · rintro ((⟨x, hx⟩ | ⟨x, hx⟩) | (⟨x, hx⟩ | ⟨x, hx⟩)) <;> rw [← hx]
      · have hxlt : i0 < (⟨(x : ℕ) + 2, by omega⟩ : Fin n) :=
          Fin.lt_def.mpr (by dsimp [i0]; omega)
        have hgx : g ⟨(x : ℕ) + 2, by omega⟩ = 0 := hge2 (by dsimp; omega)
        dsimp only [u1, bcCoord]; rw [ite_eq_left hxlt, hg0, hgx]; norm_num
      · have hxlt : i1 < (⟨(x : ℕ) + 2, by omega⟩ : Fin n) :=
          Fin.lt_def.mpr (by dsimp [i1]; omega)
        have hgx : g ⟨(x : ℕ) + 2, by omega⟩ = 0 := hge2 (by dsimp; omega)
        dsimp only [u2, bcCoord]; rw [ite_eq_left hxlt, hg1, hgx]; norm_num
      · have hxlt : i0 < (⟨(x : ℕ) + 2, by omega⟩ : Fin n) :=
          Fin.lt_def.mpr (by dsimp [i0]; omega)
        have hgx : g ⟨(x : ℕ) + 2, by omega⟩ = 0 := hge2 (by dsimp; omega)
        dsimp only [u3, bcCoord]
        rw [ite_eq_right (asymm hxlt), ite_eq_left hxlt, hgx, hg0]; norm_num
      · have hxlt : i1 < (⟨(x : ℕ) + 2, by omega⟩ : Fin n) :=
          Fin.lt_def.mpr (by dsimp [i1]; omega)
        have hgx : g ⟨(x : ℕ) + 2, by omega⟩ = 0 := hge2 (by dsimp; omega)
        dsimp only [u4, bcCoord]
        rw [ite_eq_right (asymm hxlt), ite_eq_left hxlt, hgx, hg1]; norm_num
  have hset_b2 : (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦ bcCoord 1 g p = 2) =
      {(i0, i1, false)} := by
    ext ⟨a, b, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hp
      dsimp only [bcCoord] at hp
      rcases lt_trichotomy a b with hab | rfl | hba
      · rw [ite_eq_left hab] at hp
        have hab' : (a : ℕ) < (b : ℕ) := hab
        dsimp only [g] at hp
        by_cases ha0 : (a : ℕ) = 0 <;> by_cases hb1 : (b : ℕ) = 1
        · have ha1 : (a : ℕ) ≠ 1 := by omega
          have hb0 : (b : ℕ) ≠ 0 := by omega
          rw [ite_eq_left ha0, ite_eq_right ha1, ite_eq_right hb0, ite_eq_left hb1] at hp
          cases s
          · ext <;> simp [i0, i1, ha0, hb1]
          · norm_num at hp
        all_goals split_ifs at hp <;> cases s <;> omega
      · rw [ite_eq_right (lt_irrefl a), ite_eq_right (lt_irrefl a)] at hp
        dsimp only [g] at hp; split_ifs at hp <;> cases s <;> omega
      · rw [ite_eq_right (asymm hba), ite_eq_left hba] at hp
        have hba' : (b : ℕ) < (a : ℕ) := hba
        dsimp only [g] at hp; split_ifs at hp <;> cases s <;> omega
    · intro h
      rw [h]
      have h01 : i0 < i1 := Fin.mk_lt_of_lt_val (by simp [i1])
      dsimp only [bcCoord]; rw [ite_eq_left h01, hg0, hg1]; norm_num
  have hset_c2 : (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦ bcCoord 2 g p = 2) =
      {(i0, i1, false), (i0, i0, false), (i1, i1, true)} := by
    ext ⟨a, b, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hp
      dsimp only [bcCoord] at hp
      rcases lt_trichotomy a b with hab | rfl | hba
      · left
        have hp' : bcCoord 1 g (a, b, s) = 2 := by
          dsimp only [bcCoord] at hp ⊢
          rw [ite_eq_left hab] at hp ⊢
          exact hp
        have hmem : (a, b, s) ∈ Finset.univ.filter (fun p : Fin n × Fin n × Bool ↦
            bcCoord 1 g p = 2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'⟩
        simpa [hset_b2] using hmem
      · right
        rw [ite_eq_right (lt_irrefl a), ite_eq_right (lt_irrefl a)] at hp
        rcases (show (a : ℕ) = 0 ∨ (a : ℕ) = 1 ∨ 2 ≤ (a : ℕ) by omega) with ha | ha | ha
        · have ha' : a = i0 := Fin.ext ha; subst ha'; rw [hg0] at hp
          cases s
          · exact Or.inl rfl
          · norm_num at hp
        · have ha' : a = i1 := Fin.ext ha; subst ha'; rw [hg1] at hp
          cases s
          · norm_num at hp
          · exact Or.inr rfl
        · rw [hge2 ha] at hp; cases s <;> norm_num at hp
      · rw [ite_eq_right (asymm hba), ite_eq_left hba] at hp
        have hba' : (b : ℕ) < (a : ℕ) := hba
        dsimp only [g] at hp; split_ifs at hp <;> cases s <;> omega
    · rintro (h | h | h) <;> rw [h]
      · have h01 : i0 < i1 := Fin.mk_lt_of_lt_val (by simp [i1])
        dsimp only [bcCoord]; rw [ite_eq_left h01, hg0, hg1]; norm_num
      · dsimp only [bcCoord]
        rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), hg0]; norm_num
      · dsimp only [bcCoord]
        rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), hg1]; norm_num
  have hset_b1 : (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦ bcCoord 1 g p = 1) =
      S_off ∪ {(i0, i0, false), (i1, i1, true)} := by
    ext ⟨a, b, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hneq : bcCoord 1 g (a, b, s) = bcCoord 2 g (a, b, s) := by
        dsimp only [bcCoord]; rw [ite_eq_left hab, ite_eq_left hab]
      have hnd1 : ((a, b, s) : Fin n × Fin n × Bool) ≠ (i0, i0, false) := fun h ↦ by
        have h1 := congrArg Prod.fst h; have h2 := congrArg (fun q ↦ q.2.1) h
        dsimp only at h1 h2; rw [h1, h2] at hab
        exact lt_irrefl _ hab
      have hnd2 : ((a, b, s) : Fin n × Fin n × Bool) ≠ (i1, i1, true) := fun h ↦ by
        have h1 := congrArg Prod.fst h; have h2 := congrArg (fun q ↦ q.2.1) h
        dsimp only at h1 h2; rw [h1, h2] at hab
        exact lt_irrefl _ hab
      rw [hneq, ← hset_c1, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
        or_iff_left (not_or.mpr ⟨hnd1, hnd2⟩)]
    · have hnotS : ((a, a, s) : Fin n × Fin n × Bool) ∉ S_off := by
        rw [← hset_c1, Finset.mem_filter]
        rintro ⟨-, hc⟩
        dsimp only [bcCoord, g] at hc
        rw [ite_eq_right (lt_irrefl a), ite_eq_right (lt_irrefl a)] at hc
        split_ifs at hc <;> cases s <;> omega
      rw [or_iff_right hnotS]
      constructor
      · intro hp
        dsimp only [bcCoord] at hp
        rw [ite_eq_right (lt_irrefl a), ite_eq_right (lt_irrefl a)] at hp
        rcases (show (a : ℕ) = 0 ∨ (a : ℕ) = 1 ∨ 2 ≤ (a : ℕ) by omega) with ha | ha | ha
        · have ha' : a = i0 := Fin.ext ha; subst ha'; rw [hg0] at hp
          cases s
          · exact Or.inl rfl
          · norm_num at hp
        · have ha' : a = i1 := Fin.ext ha; subst ha'; rw [hg1] at hp
          cases s
          · norm_num at hp
          · exact Or.inr rfl
        · rw [hge2 ha] at hp; cases s <;> norm_num at hp
      · rintro (h | h) <;> rw [h]
        · dsimp only [bcCoord]
          rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), hg0]; norm_num
        · dsimp only [bcCoord]
          rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), hg1]; norm_num
    · have hneq : bcCoord 1 g (a, b, s) = bcCoord 2 g (a, b, s) := by
        dsimp only [bcCoord]
        rw [ite_eq_right (asymm hba), ite_eq_left hba, ite_eq_right (asymm hba), ite_eq_left hba]
      have hnd1 : ((a, b, s) : Fin n × Fin n × Bool) ≠ (i0, i0, false) := fun h ↦ by
        have h1 := congrArg Prod.fst h; have h2 := congrArg (fun q ↦ q.2.1) h
        dsimp only at h1 h2; rw [h1, h2] at hba
        exact lt_irrefl _ hba
      have hnd2 : ((a, b, s) : Fin n × Fin n × Bool) ≠ (i1, i1, true) := fun h ↦ by
        have h1 := congrArg Prod.fst h; have h2 := congrArg (fun q ↦ q.2.1) h
        dsimp only at h1 h2; rw [h1, h2] at hba
        exact lt_irrefl _ hba
      rw [hneq, ← hset_c1, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
        or_iff_left (not_or.mpr ⟨hnd1, hnd2⟩)]
  have hne01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hdisj_b1 : Disjoint S_off {(i0, i0, false), (i1, i1, true)} := by
    rw [Finset.disjoint_right]
    intro p hp hs
    rw [← hset_c1, Finset.mem_filter] at hs
    rcases Finset.mem_insert.mp hp with rfl | hp
    · have hc := hs.2; dsimp only [bcCoord] at hc
      rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), hg0] at hc; norm_num at hc
    · rw [Finset.mem_singleton] at hp; subst hp
      have hc := hs.2; dsimp only [bcCoord] at hc
      rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), hg1] at hc; norm_num at hc
  refine ⟨by rw [hset_c1, hcard_S_off], ?_, ?_, by rw [hset_b2, Finset.card_singleton]⟩
  · rw [hset_c2, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp
    · simp [hne01.symm]
  · rw [hset_b1, Finset.card_union_of_disjoint hdisj_b1, hcard_S_off,
      Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    omega

private lemma pairingMult_C_eq_card_bcCoord {n : ℕ} (ht : (C n).Valid) (i : Fin n) (m : ℤ) :
    (C n).pairingMult ht ((C n).simpleIndex ht i) m =
      (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦
        bcCoord 2 (fun a ↦ TypeC.weight n (a : ℕ) i) p = m).card := by
  refine (pairingMult_simpleIndex_eq_card_root (C n) ht i m).trans ?_
  simp only [simplyConnectedRootDatum_C]
  change (Finset.univ.filter fun β : Fin (2 * n ^ 2) ↦
    (typeCSimplyConnectedRootDatum n).root β i = m).card = _
  refine Finset.card_bij (fun β _ ↦ (typeCIndexEquiv n).symm β) ?_
    (fun _ _ _ _ h ↦ (typeCIndexEquiv n).symm.injective h)
    (fun p hp ↦ ⟨typeCIndexEquiv n p, ?_, (typeCIndexEquiv n).symm_apply_apply p⟩)
  · intro β hβ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
    rcases hpair : (typeCIndexEquiv n).symm β with ⟨a, b, s⟩
    have hβ' : β = typeCIndexEquiv n (a, b, s) := by
      rw [← hpair, Equiv.apply_symm_apply]
    rw [hβ'] at hβ
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [root_typeCIndexEquiv_of_lt hab] at hβ
      cases s <;>
        simp [TypeC.signedWeight_false, TypeC.signedWeight_true, bcCoord, hab] at hβ ⊢ <;>
        linarith
    · rw [root_typeCIndexEquiv_of_not_lt (lt_irrefl a)] at hβ
      cases s <;>
        simp [TypeC.signedWeight_false, TypeC.signedWeight_true, bcCoord] at hβ ⊢ <;>
        linarith
    · rw [root_typeCIndexEquiv_of_not_lt (asymm hba)] at hβ
      cases s <;>
        simp [TypeC.signedWeight_false, TypeC.signedWeight_true, bcCoord, asymm hba, hba]
          at hβ ⊢ <;>
        linarith
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨a, b, s⟩ := p
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [root_typeCIndexEquiv_of_lt hab]
      cases s <;>
        simp [TypeC.signedWeight_false, TypeC.signedWeight_true, bcCoord, hab] at hp ⊢ <;>
        linarith
    · rw [root_typeCIndexEquiv_of_not_lt (lt_irrefl a)]
      cases s <;>
        simp [TypeC.signedWeight_false, TypeC.signedWeight_true, bcCoord] at hp ⊢ <;>
        linarith
    · rw [root_typeCIndexEquiv_of_not_lt (asymm hba)]
      cases s <;>
        simp [TypeC.signedWeight_false, TypeC.signedWeight_true, bcCoord, asymm hba, hba]
          at hp ⊢ <;>
        linarith

private def typeBCoordVec {n : ℕ} (p : Fin n × Fin n × Bool) : Fin n → ℤ :=
  fun i ↦ bcCoord 1 (fun a ↦ TypeB.weight n (a : ℕ) i) p

private lemma pairingMult_B_eq_card_bcCoord {n : ℕ} (ht : (B n).Valid) (i : Fin n) (m : ℤ) :
    (B n).pairingMult ht ((B n).simpleIndex ht i) m =
      (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦
        bcCoord 1 (fun a ↦ TypeB.weight n (a : ℕ) i) p = m).card := by
  classical
  have hn : 2 ≤ n := valid_B.mp ht
  refine (pairingMult_simpleIndex_eq_card_root (B n) ht i m).trans ?_
  simp only [simplyConnectedRootDatum_B]
  let D := typeBSimplyConnectedRootDatum n
  change (Finset.univ.filter fun β : Fin (2 * n ^ 2) ↦ D.root β i = m).card = _
  let mkSigned : Fin n → Bool → Fin (2 * n) := fun a s ↦
    if s then ⟨(a : ℕ) + n, by omega⟩ else ⟨a, by omega⟩
  have haxis (a : Fin n) (s : Bool) : TypeB.axis (mkSigned a s) = (a : ℕ) := by
    cases s <;> simp [mkSigned, TypeB.axis_def]
  have hsgn (a : Fin n) (s : Bool) : TypeB.sgn (mkSigned a s) = if s then -1 else 1 := by
    cases s <;> simp [mkSigned, TypeB.sgn_def]
  have hsw (a : Fin n) (s : Bool) :
      TypeB.signedWeight (mkSigned a s) =
        (if s then (-1 : ℤ) else 1) • TypeB.weight n (a : ℕ) := by
    rw [TypeB.signedWeight_def, hsgn, haxis]
  have himg_sub : Finset.univ.image (typeBCoordVec (n := n)) ⊆ Finset.univ.image D.root := by
    intro x hx
    obtain ⟨⟨a, b, s⟩, -, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [← Set.mem_range, mem_range_root_typeBSimplyConnectedRootDatum_iff]
    rcases lt_trichotomy a b with hab | rfl | hba
    · refine ⟨mkSigned a s, mkSigned b (!s), ?_, ?_⟩
      · rw [TypeB.isPair_iff]; right; rw [haxis, haxis]
        exact Nat.ne_of_lt hab
      · have hne : mkSigned a s ≠ mkSigned b (!s) := fun h ↦ by
          have := congrArg TypeB.axis h; rw [haxis, haxis] at this
          exact Nat.ne_of_lt hab this
        rw [TypeB.rootOfPair_of_ne hne, hsw, hsw]
        ext k; cases s <;> simp [typeBCoordVec, bcCoord, hab] <;> ring
    · refine ⟨mkSigned a s, mkSigned a s, (TypeB.isPair_iff _ _).mpr (Or.inl rfl), ?_⟩
      rw [TypeB.rootOfPair_self, hsw]
      ext k; cases s <;> simp [typeBCoordVec, bcCoord]
    · refine ⟨mkSigned a s, mkSigned b s, ?_, ?_⟩
      · rw [TypeB.isPair_iff]; right; rw [haxis, haxis]
        exact (Nat.ne_of_lt hba).symm
      · have hne : mkSigned a s ≠ mkSigned b s := fun h ↦ by
          have := congrArg TypeB.axis h; rw [haxis, haxis] at this
          exact (Nat.ne_of_lt hba).symm this
        rw [TypeB.rootOfPair_of_ne hne, hsw, hsw]
        ext k; cases s <;> simp [typeBCoordVec, bcCoord, asymm hba, hba]; ring
  have hroot_sub : Finset.univ.image D.root ⊆ Finset.univ.image (typeBCoordVec (n := n)) := by
    intro x hx
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp hx
    have hmem : D.root β ∈ Set.range D.root := Set.mem_range_self β
    rw [mem_range_root_typeBSimplyConnectedRootDatum_iff] at hmem
    obtain ⟨u, v, huv, hxeq⟩ := hmem
    rw [Finset.mem_image]
    have husw (w : Fin (2 * n)) :
        TypeB.signedWeight w =
          (if decide (n ≤ (w : ℕ)) then (-1 : ℤ) else 1) • TypeB.weight n (TypeB.axis w) := by
      rw [TypeB.signedWeight_def, TypeB.sgn_def]
      by_cases hw : (w : ℕ) < n
      · rw [ite_eq_left hw, decide_eq_false (by omega)]; rfl
      · rw [ite_eq_right hw, decide_eq_true (by omega)]; rfl
    rcases eq_or_ne u v with rfl | hne
    · refine ⟨(⟨TypeB.axis u, TypeB.axis_lt u⟩, ⟨TypeB.axis u, TypeB.axis_lt u⟩,
        decide (n ≤ (u : ℕ))), Finset.mem_univ _, ?_⟩
      rw [hxeq, TypeB.rootOfPair_self, husw u]
      ext k; simp [typeBCoordVec, bcCoord]
    · have hax : TypeB.axis u ≠ TypeB.axis v := (TypeB.isPair_iff u v).mp huv |>.resolve_left hne
      let au : Fin n := ⟨TypeB.axis u, TypeB.axis_lt u⟩
      let av : Fin n := ⟨TypeB.axis v, TypeB.axis_lt v⟩
      rcases lt_or_gt_of_ne hax with hlt | hgt
      · have hlt' : au < av := Fin.mk_lt_of_lt_val hlt
        by_cases hu : n ≤ (u : ℕ) <;> by_cases hv : n ≤ (v : ℕ)
        · refine ⟨(av, au, true), Finset.mem_univ _, ?_⟩
          rw [hxeq, TypeB.rootOfPair_of_ne hne, husw u, husw v]
          ext k; simp [typeBCoordVec, bcCoord, au, av, asymm hlt', hlt', hu, hv]
        · refine ⟨(au, av, true), Finset.mem_univ _, ?_⟩
          rw [hxeq, TypeB.rootOfPair_of_ne hne, husw u, husw v]
          ext k; simp [typeBCoordVec, bcCoord, au, av, hlt', hu, hv]; ring
        · refine ⟨(au, av, false), Finset.mem_univ _, ?_⟩
          rw [hxeq, TypeB.rootOfPair_of_ne hne, husw u, husw v]
          ext k; simp [typeBCoordVec, bcCoord, au, av, hlt', hu, hv]; ring
        · refine ⟨(av, au, false), Finset.mem_univ _, ?_⟩
          rw [hxeq, TypeB.rootOfPair_of_ne hne, husw u, husw v]
          ext k; simp [typeBCoordVec, bcCoord, au, av, asymm hlt', hlt', hu, hv]; ring
      · have hgt' : av < au := Fin.mk_lt_of_lt_val hgt
        by_cases hu : n ≤ (u : ℕ) <;> by_cases hv : n ≤ (v : ℕ)
        · refine ⟨(au, av, true), Finset.mem_univ _, ?_⟩
          rw [hxeq, TypeB.rootOfPair_of_ne hne, husw u, husw v]
          ext k; simp [typeBCoordVec, bcCoord, au, av, asymm hgt', hgt', hu, hv]; ring
        · refine ⟨(av, au, false), Finset.mem_univ _, ?_⟩
          rw [hxeq, TypeB.rootOfPair_of_ne hne, husw u, husw v]
          ext k; simp [typeBCoordVec, bcCoord, au, av, hgt', hu, hv]; ring
        · refine ⟨(av, au, true), Finset.mem_univ _, ?_⟩
          rw [hxeq, TypeB.rootOfPair_of_ne hne, husw u, husw v]
          ext k; simp [typeBCoordVec, bcCoord, au, av, hgt', hu, hv]; ring
        · refine ⟨(au, av, false), Finset.mem_univ _, ?_⟩
          rw [hxeq, TypeB.rootOfPair_of_ne hne, husw u, husw v]
          ext k; simp [typeBCoordVec, bcCoord, au, av, asymm hgt', hgt', hu, hv]
  have himg_eq : Finset.univ.image D.root = Finset.univ.image (typeBCoordVec (n := n)) :=
    Finset.Subset.antisymm hroot_sub himg_sub
  have hcard_dom : (Finset.univ.image (typeBCoordVec (n := n))).card =
      (Finset.univ : Finset (Fin n × Fin n × Bool)).card := by
    rw [← himg_eq, Finset.card_image_of_injective _ D.root.injective]
    simp [Fintype.card_prod, Fintype.card_fin]
    ring
  have hinj_vec : Function.Injective (typeBCoordVec (n := n)) := fun p₁ p₂ h ↦
    (Finset.card_image_iff.mp hcard_dom) (Finset.mem_univ p₁) (Finset.mem_univ p₂) h
  have hfilter_D : (Finset.univ.filter fun β : Fin (2 * n ^ 2) ↦ D.root β i = m).card =
      ((Finset.univ.image D.root).filter fun v : Fin n → ℤ ↦ v i = m).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ D.root.injective]
  have hfilter_V : (Finset.univ.filter fun p : Fin n × Fin n × Bool ↦
        bcCoord 1 (fun a ↦ TypeB.weight n (a : ℕ) i) p = m).card =
      ((Finset.univ.image (typeBCoordVec (n := n))).filter fun v : Fin n → ℤ ↦ v i = m).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hinj_vec]
    rfl
  rw [hfilter_D, hfilter_V, himg_eq]

private lemma pairingMult_B_three {n : ℕ} (ht : (B n).Valid) (i : Fin n) :
    (B n).pairingMult ht ((B n).simpleIndex ht i) 3 = 0 := by
  rw [pairingMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro β _ hβ
  rw [pairingIn_rationalRootSystem, pairingIn_simplyConnectedRootDatum_eq,
    simplyConnectedRootDatum_B] at hβ
  have habs := abs_pairing_typeBSimplyConnectedRootDatum_le_two β ((B n).simpleIndex ht i)
  have hβ' : (typeBSimplyConnectedRootDatum n).pairing β ((B n).simpleIndex ht i) = 3 := hβ
  rw [hβ'] at habs
  norm_num at habs

private lemma pairingMult_C_three {n : ℕ} (ht : (C n).Valid) (i : Fin n) :
    (C n).pairingMult ht ((C n).simpleIndex ht i) 3 = 0 := by
  rw [pairingMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro β _ hβ
  rw [pairingIn_rationalRootSystem, pairingIn_simplyConnectedRootDatum_eq,
    simplyConnectedRootDatum_C] at hβ
  have habs := abs_pairing_typeCSimplyConnectedRootDatum_le_two β ((C n).simpleIndex ht i)
  have hβ' : (typeCSimplyConnectedRootDatum n).pairing β ((C n).simpleIndex ht i) = 3 := hβ
  rw [hβ'] at habs
  norm_num at habs

private lemma pairingMult_B_eq_zero_node {n : ℕ} (ht : (B n).Valid) {i : Fin n}
    (hi : (i : ℕ) + 1 < n) (m : ℤ) :
    (B n).pairingMult ht ((B n).simpleIndex ht i) m =
      (B n).pairingMult ht
        ((B n).simpleIndex ht (⟨0, by have := valid_B.mp ht; omega⟩ : Fin n)) m := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k + 1 < n := by omega
    have hstep := pairingMult_simpleIndex_eq_of_singleBond (B n) ht
      (i := (⟨k + 1, by omega⟩ : Fin n)) (j := (⟨k, by omega⟩ : Fin n)) ?_ ?_ m
    · exact hstep.trans (ih (by omega) hk_lt)
    · rw [cartanMatrix_B]; simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
      dsimp only at hi ⊢; split_ifs <;> omega
    · rw [cartanMatrix_B]; simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
      dsimp only at hi ⊢; split_ifs <;> omega

private lemma pairingMult_C_eq_zero_node {n : ℕ} (ht : (C n).Valid) {i : Fin n}
    (hi : (i : ℕ) + 1 < n) (m : ℤ) :
    (C n).pairingMult ht ((C n).simpleIndex ht i) m =
      (C n).pairingMult ht
        ((C n).simpleIndex ht (⟨0, by have := valid_C.mp ht; omega⟩ : Fin n)) m := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k + 1 < n := by omega
    have hstep := pairingMult_simpleIndex_eq_of_singleBond (C n) ht
      (i := (⟨k + 1, by omega⟩ : Fin n)) (j := (⟨k, by omega⟩ : Fin n)) ?_ ?_ m
    · exact hstep.trans (ih (by omega) hk_lt)
    · rw [cartanMatrix_C]; simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]
      dsimp only at hi ⊢; split_ifs <;> omega
    · rw [cartanMatrix_C]; simp only [CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]
      dsimp only at hi ⊢; split_ifs <;> omega

/-- Closed-form pairing multiplicities for any long simple root of type `Bₙ` (`2 ≤ n`). -/
theorem pairingMult_B_long {n : ℕ} (ht : (B n).Valid) {i : Fin n}
    (hi : (B n).IsLongSimpleRoot i) :
    (B n).pairingMult ht ((B n).simpleIndex ht i) 0 = 2 * n ^ 2 + 10 - 8 * n ∧
    (B n).pairingMult ht ((B n).simpleIndex ht i) 1 = 4 * n - 6 ∧
    (B n).pairingMult ht ((B n).simpleIndex ht i) 2 = 1 ∧
    (B n).pairingMult ht ((B n).simpleIndex ht i) 3 = 0 := by
  have hn : 2 ≤ n := valid_B.mp ht
  simp only [isLongSimpleRoot_B] at hi
  change (i : ℕ) + 1 < n at hi
  let i0 : Fin n := ⟨0, by omega⟩
  have hg : (fun a : Fin n ↦ TypeB.weight n (a : ℕ) i0) =
      fun a : Fin n ↦ (if (a : ℕ) = 0 then 1 else 0) - (if (a : ℕ) = 1 then 1 else 0) := by
    ext a
    have h1n : (1 : ℕ) ≠ n := by omega
    have h1lt : 1 < n := by omega
    simp only [TypeB.weight_apply, i0, zero_add, h1n, ite_false, h1lt, and_true]
  obtain ⟨-, -, hb1, hb2⟩ := card_filter_bcCoord_zero hn
  have h1 : (B n).pairingMult ht ((B n).simpleIndex ht i) 1 = 4 * n - 6 := by
    rw [pairingMult_B_eq_zero_node ht hi, pairingMult_B_eq_card_bcCoord ht i0, hg]; exact hb1
  have h2 : (B n).pairingMult ht ((B n).simpleIndex ht i) 2 = 1 := by
    rw [pairingMult_B_eq_zero_node ht hi, pairingMult_B_eq_card_bcCoord ht i0, hg]; exact hb2
  have h3 : (B n).pairingMult ht ((B n).simpleIndex ht i) 3 = 0 := pairingMult_B_three ht i
  have hsum := pairingMult_zero_add_two_mul (B n) ht ((B n).simpleIndex ht i)
  simp only [numRoots_B, h1, h2, h3] at hsum
  refine ⟨?_, h1, h2, h3⟩
  have hsub1 : 6 ≤ 4 * n := by omega
  have hsub2 : 8 * n ≤ 2 * n ^ 2 + 10 := by nlinarith
  zify [hsub1, hsub2] at hsum ⊢; linarith

/-- Closed-form pairing multiplicities for the short simple root of type `Bₙ` (`2 ≤ n`). -/
theorem pairingMult_B_short {n : ℕ} (ht : (B n).Valid) {i : Fin n}
    (hi : ¬ (B n).IsLongSimpleRoot i) :
    (B n).pairingMult ht ((B n).simpleIndex ht i) 0 = 2 * n ^ 2 + 2 - 4 * n ∧
    (B n).pairingMult ht ((B n).simpleIndex ht i) 1 = 0 ∧
    (B n).pairingMult ht ((B n).simpleIndex ht i) 2 = 2 * n - 1 ∧
    (B n).pairingMult ht ((B n).simpleIndex ht i) 3 = 0 := by
  have hn : 2 ≤ n := valid_B.mp ht
  simp only [isLongSimpleRoot_B] at hi
  change ¬ (i : ℕ) + 1 < n at hi
  have hilast : (i : ℕ) + 1 = n := by have := i.isLt; omega
  have hg : (fun a : Fin n ↦ TypeB.weight n (a : ℕ) i) =
      (2 : ℤ) • fun a : Fin n ↦ if (a : ℕ) = n - 1 then (1 : ℤ) else 0 := by
    ext a
    have ha := a.isLt
    have hnot : ¬ ((a : ℕ) = n ∧ n < n) := by omega
    have hiff : ((a : ℕ) = (i : ℕ)) ↔ ((a : ℕ) = n - 1) := by omega
    simp only [TypeB.weight_apply, Pi.smul_apply, smul_eq_mul, hilast, ite_true, hnot, ite_false,
      sub_zero, hiff]
    split_ifs <;> ring
  obtain ⟨-, -, hb1, hb2⟩ := card_filter_bcCoord_last hn
  have h1 : (B n).pairingMult ht ((B n).simpleIndex ht i) 1 = 0 := by
    rw [pairingMult_B_eq_card_bcCoord ht i, hg]; exact hb1
  have h2 : (B n).pairingMult ht ((B n).simpleIndex ht i) 2 = 2 * n - 1 := by
    rw [pairingMult_B_eq_card_bcCoord ht i, hg]; exact hb2
  have h3 : (B n).pairingMult ht ((B n).simpleIndex ht i) 3 = 0 := pairingMult_B_three ht i
  have hsum := pairingMult_zero_add_two_mul (B n) ht ((B n).simpleIndex ht i)
  simp only [numRoots_B, h1, h2, h3] at hsum
  refine ⟨?_, h1, h2, h3⟩
  have hsub1 : 1 ≤ 2 * n := by omega
  have hsub2 : 4 * n ≤ 2 * n ^ 2 + 2 := by nlinarith
  zify [hsub1, hsub2] at hsum ⊢; linarith

/-- Closed-form pairing multiplicities for the long simple root of type `Cₙ` (`3 ≤ n`). -/
theorem pairingMult_C_long {n : ℕ} (ht : (C n).Valid) {i : Fin n}
    (hi : (C n).IsLongSimpleRoot i) :
    (C n).pairingMult ht ((C n).simpleIndex ht i) 0 = 2 * n ^ 2 + 2 - 4 * n ∧
    (C n).pairingMult ht ((C n).simpleIndex ht i) 1 = 2 * n - 2 ∧
    (C n).pairingMult ht ((C n).simpleIndex ht i) 2 = 1 ∧
    (C n).pairingMult ht ((C n).simpleIndex ht i) 3 = 0 := by
  have hn : 2 ≤ n := by have := valid_C.mp ht; omega
  simp only [isLongSimpleRoot_C] at hi
  change (i : ℕ) + 1 = n at hi
  have hg : (fun a : Fin n ↦ TypeC.weight n (a : ℕ) i) =
      fun a : Fin n ↦ if (a : ℕ) = n - 1 then (1 : ℤ) else 0 := by
    ext a
    have ha := a.isLt
    have hne : (a : ℕ) ≠ n := Nat.ne_of_lt ha
    have hiff : ((a : ℕ) = (i : ℕ)) ↔ ((a : ℕ) = n - 1) := by omega
    simp only [TypeC.weight_apply, hi, hne, ite_false, sub_zero, hiff]
  obtain ⟨hc1, hc2, -, -⟩ := card_filter_bcCoord_last hn
  have h1 : (C n).pairingMult ht ((C n).simpleIndex ht i) 1 = 2 * n - 2 := by
    rw [pairingMult_C_eq_card_bcCoord ht i, hg]; exact hc1
  have h2 : (C n).pairingMult ht ((C n).simpleIndex ht i) 2 = 1 := by
    rw [pairingMult_C_eq_card_bcCoord ht i, hg]; exact hc2
  have h3 : (C n).pairingMult ht ((C n).simpleIndex ht i) 3 = 0 := pairingMult_C_three ht i
  have hsum := pairingMult_zero_add_two_mul (C n) ht ((C n).simpleIndex ht i)
  simp only [numRoots_C, h1, h2, h3] at hsum
  refine ⟨?_, h1, h2, h3⟩
  have hsub1 : 2 ≤ 2 * n := by omega
  have hsub2 : 4 * n ≤ 2 * n ^ 2 + 2 := by nlinarith
  zify [hsub1, hsub2] at hsum ⊢; linarith

/-- Closed-form pairing multiplicities for any short simple root of type `Cₙ` (`3 ≤ n`). -/
theorem pairingMult_C_short {n : ℕ} (ht : (C n).Valid) {i : Fin n}
    (hi : ¬ (C n).IsLongSimpleRoot i) :
    (C n).pairingMult ht ((C n).simpleIndex ht i) 0 = 2 * n ^ 2 + 10 - 8 * n ∧
    (C n).pairingMult ht ((C n).simpleIndex ht i) 1 = 4 * n - 8 ∧
    (C n).pairingMult ht ((C n).simpleIndex ht i) 2 = 3 ∧
    (C n).pairingMult ht ((C n).simpleIndex ht i) 3 = 0 := by
  have hn : 2 ≤ n := by have := valid_C.mp ht; omega
  simp only [isLongSimpleRoot_C] at hi
  change ¬ (i : ℕ) + 1 = n at hi
  have hilt : (i : ℕ) + 1 < n := by have := i.isLt; omega
  let i0 : Fin n := ⟨0, by omega⟩
  have hg : (fun a : Fin n ↦ TypeC.weight n (a : ℕ) i0) =
      fun a : Fin n ↦ (if (a : ℕ) = 0 then 1 else 0) - (if (a : ℕ) = 1 then 1 else 0) := by
    ext a
    simp [TypeC.weight_apply, i0]
  obtain ⟨hc1, hc2, -, -⟩ := card_filter_bcCoord_zero hn
  have h1 : (C n).pairingMult ht ((C n).simpleIndex ht i) 1 = 4 * n - 8 := by
    rw [pairingMult_C_eq_zero_node ht hilt, pairingMult_C_eq_card_bcCoord ht i0, hg]; exact hc1
  have h2 : (C n).pairingMult ht ((C n).simpleIndex ht i) 2 = 3 := by
    rw [pairingMult_C_eq_zero_node ht hilt, pairingMult_C_eq_card_bcCoord ht i0, hg]; exact hc2
  have h3 : (C n).pairingMult ht ((C n).simpleIndex ht i) 3 = 0 := pairingMult_C_three ht i
  have hsum := pairingMult_zero_add_two_mul (C n) ht ((C n).simpleIndex ht i)
  simp only [numRoots_C, h1, h2, h3] at hsum
  refine ⟨?_, h1, h2, h3⟩
  have hsub1 : 8 ≤ 4 * n := by omega
  have hsub2 : 8 * n ≤ 2 * n ^ 2 + 10 := by nlinarith
  zify [hsub1, hsub2] at hsum ⊢; linarith

end ClassicalMultiplyLaced

end TauCeti.DynkinType
