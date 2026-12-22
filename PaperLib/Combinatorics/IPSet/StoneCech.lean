module

public import PaperLib.Combinatorics.CentralSet.StoneCech
public import PaperLib.Combinatorics.IPSet.Multiplicative

import Mathlib.Topology.Algebra.Semigroup

/-!
# Stone--Čech Idempotent Characterizations, Combined Configurations, and Shift Non-Invariance

This module develops the ultrafilter algebra behind additive, multiplicative, and
injective-sequence multiplicative `IP` and `IP*` families, Bergelson--Hindman's combined
sum-and-product theorem for `IP*`-sets in `ℕ+`, the multiplicative left-ideal structure of
`closure {p : Ultrafilter ℕ+ | p + p = p}`, and Hindman--Strauss's Theorem 16.32 on additive shift
non-invariance of `IP*`-sets:

1. **Idempotent ultrafilter characterizations (`Hindman`, `Set`, `Ultrafilter`)**:
   - Tail-drop idempotent ultrafilter lemmas `Hindman.exists_idempotent_ultrafilter_forall_drop_fp`
     and `Hindman.exists_idempotent_ultrafilter_forall_drop_fs`.
   - Exact Stone--Čech characterizations `Set.isMulIPSet_iff_exists_idempotent_ultrafilter`,
     `Set.isIPSet_iff_exists_idempotent_ultrafilter`,
     `Set.isMulIPStar_iff_forall_idempotent_ultrafilter`, and
     `Set.isIPStar_iff_forall_idempotent_ultrafilter`.
   - Nonprincipality of additive idempotents on `ℕ+` (`Ultrafilter.mem_remainderSet_of_add_self`),
     nonprincipal multiplicative idempotent characterizations of `Set.IsInjMulIPSet` and
     `Set.IsInjMulIPStar`, and the `pure (1 : ℕ+)` distinction between `Set.IsMulIPStar` and
     `Set.IsInjMulIPStar`.
2. **Sum subsystems and Bergelson--Hindman's combined theorem (`Hindman`, `Set`)**:
   - `Hindman.IsSumSubsystem`, finite-sums containment `Hindman.IsSumSubsystem.fs_subset`,
     multiplicative preimage invariance `Set.IsIPStar.leftPreimageSet_mul_pnat`, and
     `Set.IsIPStar.exists_isSumSubsystem_fs_union_fp_subset`.
3. **Closure of additive idempotents in `(βℕ+, ·)` (`Ultrafilter`)**:
   - `Ultrafilter.addIdempotentSet`, inclusion of its closure in `Ultrafilter.remainderSet ℕ+`,
     multiplicative left-ideal property `Ultrafilter.isLeftIdeal_closure_addIdempotentSet_pnat`,
     and `Ultrafilter.exists_mem_closure_addIdempotentSet_and_mul_self_pnat`.
4. **Additive shift non-invariance of `IP*`-sets (`Set`)**:
   - Hindman--Strauss Theorem 16.32 (`Set.exists_isIPStar_forall_not_isIPStar_leftAddPreimageSet`),
     proved via explicit dyadic exponent coding.

## Main declarations

- `Hindman.exists_idempotent_ultrafilter_forall_drop_fp`,
  `Hindman.exists_idempotent_ultrafilter_forall_drop_fs`.
- `Set.isMulIPSet_iff_exists_idempotent_ultrafilter`,
  `Set.isIPSet_iff_exists_idempotent_ultrafilter`,
  `Set.isMulIPStar_iff_forall_idempotent_ultrafilter`,
  `Set.isIPStar_iff_forall_idempotent_ultrafilter`.
- `Ultrafilter.mem_remainderSet_of_add_self_pnat`, `Ultrafilter.pure_one_mul_self_pnat`,
  `Set.isInjMulIPSet_iff_exists_remainder_idempotent`,
  `Set.isInjMulIPStar_iff_forall_remainder_idempotent`, `Set.isMulIPStar_pnat_iff_isInjMulIPStar`,
  `Set.not_isInjMulIPSet_singleton_one`, `Set.isInjMulIPStar_compl_singleton_one`.
- `Hindman.IsSumSubsystem`, `Hindman.IsSumSubsystem.fs_subset`,
  `Set.IsIPStar.leftPreimageSet_mul_pnat`,
  `Set.IsIPStar.exists_isSumSubsystem_fs_union_fp_subset`.
- `Ultrafilter.addIdempotentSet`, `Ultrafilter.closure_addIdempotentSet_subset_remainderSet_pnat`,
  `Ultrafilter.isLeftIdeal_closure_addIdempotentSet_pnat`,
  `Ultrafilter.exists_mem_closure_addIdempotentSet_and_mul_self_pnat`.
- `Set.exists_isIPStar_forall_not_isIPStar_leftAddPreimageSet`.

## References

* Pintu Debnath, Sayan Goswami, *Combined exponential patterns in multiplicative $IP^{\star}$
  sets*, arXiv:2310.18873 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped Finset PaperLib.UltrafilterSemigroup

/-! ### 1. Tail-drop idempotent ultrafilters and Stone--Čech characterizations -/

namespace Hindman

/-- For any sequence `a : Stream' S` in a semigroup `S`, there exists an idempotent ultrafilter
`p : Ultrafilter S` containing `{m | FP (a.drop n) m}` for every `n : ℕ`. -/
@[to_additive exists_idempotent_ultrafilter_forall_drop_fs
  /-- For any sequence `a : Stream' S` in an additive semigroup `S`, there exists an additive
  idempotent ultrafilter `p : Ultrafilter S` containing `{m | FS (a.drop n) m}` for every
  `n : ℕ`. -/]
theorem exists_idempotent_ultrafilter_forall_drop_fp {S : Type*} [Semigroup S] (a : Stream' S) :
    ∃ p : Ultrafilter S, p * p = p ∧ ∀ n : ℕ, {m : S | FP (a.drop n) m} ∈ p := by
  let K : Set (Ultrafilter S) := ⋂ n : ℕ, {p : Ultrafilter S | {m : S | FP (a.drop n) m} ∈ p}
  have hne : K.Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n : ℕ ↦ {p : Ultrafilter S | {m : S | FP (a.drop n) m} ∈ p}) ?_ ?_ ?_ ?_
    · intro n p hp
      refine Filter.mem_of_superset hp fun m hm ↦ ?_
      rw [Set.mem_ofPred_eq] at hm ⊢
      rw [← Stream'.drop_drop, ← Stream'.tail_eq_drop] at hm
      exact FP.of_tail _ _ hm
    · intro n
      exact ⟨pure (a.drop n).head, Ultrafilter.mem_pure.mpr (FP.head _)⟩
    · exact (ultrafilter_isClosed_basic _).isCompact
    · intro n
      exact ultrafilter_isClosed_basic _
  have hcomp : IsCompact K :=
    (isClosed_iInter fun _ ↦ ultrafilter_isClosed_basic _).isCompact
  have hsub : ∀ p ∈ K, ∀ q ∈ K, p * q ∈ K := by
    intro p hp q hq
    rw [Set.mem_iInter] at hp hq ⊢
    intro n
    change ∀ᶠ m in ↑(p * q), FP (a.drop n) m
    rw [Ultrafilter.eventually_mul]
    filter_upwards [hp n] with m hm
    obtain ⟨k, hk⟩ := FP.mul hm
    filter_upwards [hq (k + n)] with m' hm'
    apply hk
    simpa only [Stream'.drop_drop, add_comm] using hm'
  obtain ⟨p, hpK, hp_idem⟩ :=
    exists_idempotent_in_compact_subsemigroup Ultrafilter.continuous_mul_left K hne hcomp hsub
  exact ⟨p, hp_idem, Set.mem_iInter.mp hpK⟩

end Hindman

namespace Set

section GeneralSemigroup

variable {S : Type*} [Semigroup S]

/-- Stone--Čech idempotent characterization of multiplicative `IP`-sets in any semigroup `S`. -/
@[to_additive isIPSet_iff_exists_idempotent_ultrafilter
  /-- Stone--Čech idempotent characterization of additive `IP`-sets in any additive semigroup
  `S`. -/]
theorem isMulIPSet_iff_exists_idempotent_ultrafilter {A : Set S} :
    A.IsMulIPSet ↔ ∃ p : Ultrafilter S, p * p = p ∧ A ∈ p := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨p, hp_idem, hp_drop⟩ := Hindman.exists_idempotent_ultrafilter_forall_drop_fp x
    exact ⟨p, hp_idem, Filter.mem_of_superset (hp_drop 0) fun m hm ↦ hx m hm⟩
  · rintro ⟨p, hp_idem, hAp⟩
    exact Hindman.exists_FP_of_large p hp_idem A hAp

/-- Stone--Čech idempotent characterization of multiplicative `IP*`-sets in any semigroup `S`. -/
@[to_additive isIPStar_iff_forall_idempotent_ultrafilter
  /-- Stone--Čech idempotent characterization of additive `IP*`-sets in any additive semigroup
  `S`. -/]
theorem isMulIPStar_iff_forall_idempotent_ultrafilter {A : Set S} :
    A.IsMulIPStar ↔ ∀ p : Ultrafilter S, p * p = p → A ∈ p := by
  constructor
  · intro hA p hp
    rcases Ultrafilter.mem_or_compl_mem p A with hAp | hAc
    · exact hAp
    · have hAc_ip : Aᶜ.IsMulIPSet :=
        isMulIPSet_iff_exists_idempotent_ultrafilter.mpr ⟨p, hp, hAc⟩
      obtain ⟨x, hxA, hxAc⟩ := hA hAc_ip
      exact False.elim (hxAc hxA)
  · intro h B hB
    obtain ⟨p, hp, hBp⟩ := isMulIPSet_iff_exists_idempotent_ultrafilter.mp hB
    exact Ultrafilter.nonempty_of_mem (Filter.inter_mem (h p hp) hBp)

end GeneralSemigroup

end Set

namespace Ultrafilter

/-- Every additive idempotent ultrafilter on `ℕ+` is nonprincipal (`p ∈ remainderSet ℕ+`). -/
theorem mem_remainderSet_of_add_self_pnat {p : Ultrafilter ℕ+} (hp : p + p = p) :
    p ∈ remainderSet ℕ+ := by
  rw [mem_remainderSet_iff]
  rintro n rfl
  rw [pure_add_pure] at hp
  have heq : n + n = n := Ultrafilter.pure_injective hp
  exact ne_of_gt (PNat.lt_add_right n n) heq

/-- The principal ultrafilter `pure (1 : ℕ+)` is a multiplicative idempotent in
`(Ultrafilter ℕ+, *)`. -/
theorem pure_one_mul_self_pnat : (pure (1 : ℕ+) : Ultrafilter ℕ+) * pure 1 = pure 1 := by
  rw [pure_mul_pure, mul_one]

/-- A principal ultrafilter `pure n` on `ℕ+` is a multiplicative idempotent if and only if
`n = 1`. -/
theorem pure_mul_self_eq_pure_pnat_iff {n : ℕ+} :
    (pure n : Ultrafilter ℕ+) * pure n = pure n ↔ n = 1 := by
  rw [pure_mul_pure, Ultrafilter.pure_injective.eq_iff]
  constructor
  · intro h
    apply PNat.coe_inj.mp
    have hnat : (n : ℕ) * (n : ℕ) = (n : ℕ) * 1 := by
      have hc := congrArg PNat.val h
      rw [PNat.mul_coe] at hc
      simpa only [mul_one] using hc
    exact Nat.eq_of_mul_eq_mul_left n.pos hnat
  · rintro rfl
    exact mul_one 1

end Ultrafilter

namespace Set

section InjMulStoneCech

/-- Injective-sequence multiplicative `IP`-sets in `ℕ+` correspond exactly to members of
nonprincipal multiplicative idempotent ultrafilters (`p ∈ remainderSet ℕ+` and `p * p = p`). -/
theorem isInjMulIPSet_iff_exists_remainder_idempotent {A : Set ℕ+} :
    A.IsInjMulIPSet ↔
      ∃ p : Ultrafilter ℕ+, p ∈ Ultrafilter.remainderSet ℕ+ ∧ p * p = p ∧ A ∈ p := by
  constructor
  · intro hA
    obtain ⟨x, hstrict, _, hx⟩ := isInjMulIPSet_iff_exists_strictMono.mp hA
    obtain ⟨p, hp_idem, hp_drop⟩ := Hindman.exists_idempotent_ultrafilter_forall_drop_fp x
    refine ⟨p, ?_, hp_idem, Filter.mem_of_superset (hp_drop 0) fun m hm ↦ hx m hm⟩
    rw [Ultrafilter.mem_remainderSet_iff]
    rintro b rfl
    have hmem : b ∈ {m : ℕ+ | Hindman.FP (x.drop ((b : ℕ) + 1)) m} :=
      Ultrafilter.mem_pure.mp (hp_drop ((b : ℕ) + 1))
    obtain ⟨H, hH_ne, hprod⟩ := Hindman.fp_pnat_iff_exists_finsetProd.mp hmem
    obtain ⟨i₀, hi₀⟩ := hH_ne
    have hterm_gt : (b : ℕ) < ((x.drop ((b : ℕ) + 1)).get i₀ : ℕ) := by
      rw [Stream'.get_drop]
      have hge_idx : (b : ℕ) + 1 + i₀ ≤ (x.get ((b : ℕ) + 1 + i₀) : ℕ) := by
        have h0_le : 1 ≤ (x.get 0 : ℕ) := (x.get 0).pos
        induction ((b : ℕ) + 1 + i₀) with
        | zero => omega
        | succ m ihm =>
          have hlt : (x.get m : ℕ) < (x.get (m + 1) : ℕ) := hstrict (Nat.lt_succ_self m)
          omega
      omega
    have hprod_ge :
        ((x.drop ((b : ℕ) + 1)).get i₀ : ℕ) ≤
          ∏ t ∈ H, ((x.drop ((b : ℕ) + 1)).get t : ℕ) := by
      have hdvd : ((x.drop ((b : ℕ) + 1)).get i₀ : ℕ) ∣
          ∏ t ∈ H, ((x.drop ((b : ℕ) + 1)).get t : ℕ) := Finset.dvd_prod_of_mem _ hi₀
      have hprod_pos : 0 < ∏ t ∈ H, ((x.drop ((b : ℕ) + 1)).get t : ℕ) :=
        Nat.pos_of_ne_zero
          (Finset.prod_ne_zero_iff.mpr fun t _ ↦ ((x.drop ((b : ℕ) + 1)).get t).ne_zero)
      exact Nat.le_of_dvd hprod_pos hdvd
    omega
  · rintro ⟨p, hp_rem, hp_idem, hAp⟩
    let Astar : Set ℕ+ := Ultrafilter.betaStar p A
    have hAstar_p : Astar ∈ p := Ultrafilter.betaStar_mem_of_isIdempotentElem hp_idem hAp
    have hAstar_sub : Astar ⊆ A := Ultrafilter.betaStar_subset p A
    have hshift_p : ∀ y ∈ Astar, Set.leftPreimageSet y Astar ∈ p :=
      fun y hy ↦ Ultrafilter.leftPreimageSet_betaStar_mem hp_idem hy
    have hIoi_mem : ∀ M : ℕ+, Set.Ioi M ∈ p := by
      intro M
      have hcompl_fin : ((Set.Ioi M)ᶜ : Set ℕ+).Finite := by
        have hsub : ((Set.Ioi M)ᶜ : Set ℕ+) ⊆ (PNat.val ⁻¹' {k : ℕ | k ≤ (M : ℕ)}) := by
          intro y hy
          simp only [Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hy
          exact hy
        exact ((Set.finite_le_nat (M : ℕ)).preimage PNat.coe_injective.injOn).subset hsub
      rcases Ultrafilter.mem_or_compl_mem p (Set.Ioi M) with hmem | hcmem
      · exact hmem
      · exact False.elim
          (Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp hp_rem _ hcompl_fin hcmem)
    have hex0 : (Astar ∩ Set.Ioi (1 : ℕ+)).Nonempty :=
      Ultrafilter.nonempty_of_mem (Filter.inter_mem hAstar_p (hIoi_mem 1))
    let x0 : ℕ+ := Classical.choose hex0
    have hx0_spec : x0 ∈ Astar ∧ (1 : ℕ+) < x0 := Classical.choose_spec hex0
    let Pack : ℕ → Type := fun r ↦
      { tuple : Fin (r + 1) → ℕ+ //
        StrictMono tuple ∧ (∀ i, (2 : ℕ+) ≤ tuple i) ∧
          ∀ s, Hindman.FPFin tuple s → s ∈ Astar }
    have pack0 : Pack 0 := ⟨fun _ ↦ x0, fun i j hij ↦ absurd hij (by omega),
      fun _ ↦ hx0_spec.2, fun s hs ↦ by
        cases hs with
        | head _ => exact hx0_spec.1
        | of_tail _ h' => exact False.elim (Hindman.not_fpFin_zero _ _ h')
        | cons _ h' => exact False.elim (Hindman.not_fpFin_zero _ _ h')⟩
    let packStep : ∀ r : ℕ, Pack r → Pack (r + 1) := fun r ⟨tuple, hmono, hge2, hfp⟩ ↦ by
      let Pset : Set ℕ+ := {y : ℕ+ | Hindman.FPFin tuple y}
      have hPfin : Pset.Finite := Hindman.finite_setOf_fpFin tuple
      have hinter_p : (⋂ y ∈ Pset, Set.leftPreimageSet y Astar) ∈ p :=
        (Filter.biInter_mem hPfin).mpr fun y hy ↦ hshift_p y (hfp y hy)
      have hcand_p :
          (Astar ∩ Set.Ioi (tuple (Fin.last r)) ∩
            ⋂ y ∈ Pset, Set.leftPreimageSet y Astar) ∈ p :=
        Filter.inter_mem (Filter.inter_mem hAstar_p (hIoi_mem (tuple (Fin.last r)))) hinter_p
      have hcand_ne := Ultrafilter.nonempty_of_mem hcand_p
      let a : ℕ+ := Classical.choose hcand_ne
      have ha_mem := Classical.choose_spec hcand_ne
      have ha_star : a ∈ Astar := ha_mem.1.1
      have ha_gt : tuple (Fin.last r) < a := ha_mem.1.2
      have ha_pre : ∀ y ∈ Pset, y * a ∈ Astar := fun y hy ↦ Set.mem_iInter₂.mp ha_mem.2 y hy
      refine ⟨Fin.snoc (α := fun _ ↦ ℕ+) tuple a, ?_, ?_, ?_⟩
      · intro i j
        refine i.lastCases ?_ (fun i' ↦ ?_)
        · intro hij
          exact absurd hij (not_lt_of_ge (Fin.le_last j))
        · refine j.lastCases ?_ (fun j' ↦ ?_)
          · intro _
            rw [Fin.snoc_castSucc, Fin.snoc_last]
            exact (hmono.monotone (Fin.le_last i')).trans_lt ha_gt
          · intro hij
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hmono (Fin.castSucc_lt_castSucc_iff.mp hij)
      · intro i
        refine i.lastCases ?_ (fun i' ↦ ?_)
        · rw [Fin.snoc_last]
          exact (hge2 (Fin.last r)).trans ha_gt.le
        · rw [Fin.snoc_castSucc]
          exact hge2 i'
      · intro m hm
        rw [Hindman.fpFin_snoc_iff] at hm
        rcases hm with rfl | hm_old | ⟨s, hs, rfl⟩
        · exact ha_star
        · exact hfp m hm_old
        · exact ha_pre s hs
    let seqPack : (r : ℕ) → Pack r := Nat.rec pack0 packStep
    have hcompat : ∀ r : ℕ, ∀ i : Fin (r + 1),
        (seqPack (r + 1)).val i.castSucc = (seqPack r).val i := by
      intro r i
      change (packStep r (seqPack r)).val i.castSucc = (seqPack r).val i
      rcases seqPack r with ⟨tuple, h1, h2, h3⟩
      dsimp only [packStep]
      exact Fin.snoc_castSucc (α := fun _ ↦ ℕ+) _ tuple i
    have hcompat_le : ∀ {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (i : Fin (r₁ + 1)),
        (seqPack r₂).val (Fin.castLE (Nat.add_le_add_right hle 1) i) = (seqPack r₁).val i := by
      intro r₁ r₂ hle
      induction hle with
      | refl => intro i; rfl
      | @step m hle ih =>
        intro i
        have hcast :
            Fin.castLE (Nat.add_le_add_right (Nat.le_succ_of_le hle) 1) i =
              (Fin.castLE (Nat.add_le_add_right hle 1) i).castSucc := rfl
        rw [hcast, hcompat m, ih i]
    let x : Stream' ℕ+ := fun n ↦ (seqPack n).val (Fin.last n)
    have hx_prefix : ∀ (r : ℕ) (i : Fin (r + 1)), x.get i.val = (seqPack r).val i := by
      intro r i
      have hle : i.val ≤ r := Nat.lt_succ_iff.mp i.isLt
      have heq := hcompat_le hle (Fin.last i.val)
      have hfin : Fin.castLE (Nat.add_le_add_right hle 1) (Fin.last i.val) = i := Fin.ext rfl
      rw [hfin] at heq
      exact heq.symm
    have hx_strict : StrictMono x := by
      refine strictMono_nat_of_lt_succ fun n ↦ ?_
      have h0 : x.get n = (seqPack (n + 1)).val (Fin.castSucc (Fin.last n)) :=
        hx_prefix (n + 1) (Fin.castSucc (Fin.last n))
      have h1 : x.get (n + 1) = (seqPack (n + 1)).val (Fin.last (n + 1)) :=
        hx_prefix (n + 1) (Fin.last (n + 1))
      change x.get n < x.get (n + 1)
      rw [h0, h1]
      exact (seqPack (n + 1)).property.1 (Fin.castSucc_lt_last (Fin.last n))
    refine ⟨x, hx_strict.injective, fun m hm ↦ hAstar_sub ?_⟩
    obtain ⟨r, hr⟩ := Hindman.fp_iff_exists_fpFin.mp hm
    rcases r with _ | r
    · exact False.elim (Hindman.not_fpFin_zero _ _ hr)
    · have hfun : (fun i : Fin (r + 1) ↦ x.get i.val) = (seqPack r).val := by
        funext i
        exact hx_prefix r i
      rw [hfun] at hr
      exact (seqPack r).property.2.2 m hr

/-- Injective-sequence multiplicative `IP*`-sets in `ℕ+` are characterized by membership in every
nonprincipal multiplicative idempotent ultrafilter (`p ∈ remainderSet ℕ+` with `p * p = p`). -/
theorem isInjMulIPStar_iff_forall_remainder_idempotent {A : Set ℕ+} :
    A.IsInjMulIPStar ↔
      ∀ p : Ultrafilter ℕ+, p ∈ Ultrafilter.remainderSet ℕ+ → p * p = p → A ∈ p := by
  constructor
  · intro hA p hp_rem hp_idem
    rcases Ultrafilter.mem_or_compl_mem p A with hAp | hAc
    · exact hAp
    · have hAc_ip : Aᶜ.IsInjMulIPSet :=
        isInjMulIPSet_iff_exists_remainder_idempotent.mpr ⟨p, hp_rem, hp_idem, hAc⟩
      obtain ⟨x, hxA, hxAc⟩ := hA hAc_ip
      exact False.elim (hxAc hxA)
  · intro h B hB
    obtain ⟨p, hp_rem, hp_idem, hBp⟩ := isInjMulIPSet_iff_exists_remainder_idempotent.mp hB
    exact Ultrafilter.nonempty_of_mem (Filter.inter_mem (h p hp_rem hp_idem) hBp)

/-- Relationship between unrestricted `IsMulIPStar` and injective-sequence `IsInjMulIPStar` on
`ℕ+`: `A.IsMulIPStar ↔ A.IsInjMulIPStar ∧ 1 ∈ A`. -/
theorem isMulIPStar_pnat_iff_isInjMulIPStar {A : Set ℕ+} :
    A.IsMulIPStar ↔ A.IsInjMulIPStar ∧ (1 : ℕ+) ∈ A := by
  rw [isMulIPStar_iff_forall_idempotent_ultrafilter,
    isInjMulIPStar_iff_forall_remainder_idempotent]
  constructor
  · intro h
    refine ⟨fun p _ hp ↦ h p hp, ?_⟩
    exact Ultrafilter.mem_pure.mp (h (pure 1) Ultrafilter.pure_one_mul_self_pnat)
  · rintro ⟨hrem, h1⟩ p hp
    by_cases hp_rem : p ∈ Ultrafilter.remainderSet ℕ+
    · exact hrem p hp_rem hp
    · rw [Ultrafilter.mem_remainderSet_iff] at hp_rem
      push Not at hp_rem
      obtain ⟨n, rfl⟩ := hp_rem
      have hn1 : n = 1 := Ultrafilter.pure_mul_self_eq_pure_pnat_iff.mp hp
      subst hn1
      exact Ultrafilter.mem_pure.mpr h1

/-- Binary intersection closure of injective-sequence multiplicative `IP*`-sets on `ℕ+`. -/
theorem IsInjMulIPStar.inter {A B : Set ℕ+} (hA : A.IsInjMulIPStar) (hB : B.IsInjMulIPStar) :
    (A ∩ B).IsInjMulIPStar := by
  rw [isInjMulIPStar_iff_forall_remainder_idempotent] at hA hB ⊢
  exact fun p hp_rem hp_idem ↦ Filter.inter_mem (hA p hp_rem hp_idem) (hB p hp_rem hp_idem)

/-- The singleton `{(1 : ℕ+)}` belongs to `pure 1 ∈ E(βℕ+, ·)` yet is not an injective-sequence
multiplicative `IP`-set. -/
theorem not_isInjMulIPSet_singleton_one : ¬ ({(1 : ℕ+)} : Set ℕ+).IsInjMulIPSet := by
  intro h
  obtain ⟨x, _, hge2, hx⟩ := isInjMulIPSet_iff_exists_strictMono.mp h
  have h1 : x.get 0 = 1 := Set.mem_singleton_iff.mp (hx (x.get 0) (Hindman.FP.head x))
  have h2 : (2 : ℕ+) ≤ x.get 0 := hge2 0
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- The punctured set `({(1 : ℕ+)})ᶜ = ℕ+ \ {1}` is an injective-sequence multiplicative `IP*`-set
in `ℕ+` even though `({(1 : ℕ+)})ᶜ ∉ pure 1`. -/
theorem isInjMulIPStar_compl_singleton_one : (({(1 : ℕ+)})ᶜ : Set ℕ+).IsInjMulIPStar := by
  rw [isInjMulIPStar_iff]
  intro B hB
  obtain ⟨x, _, hge2, hx⟩ := isInjMulIPSet_iff_exists_strictMono.mp hB
  refine ⟨x.get 0, ?_, hx (x.get 0) (Hindman.FP.head x)⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff]
  have h2 := hge2 0
  intro heq
  rw [heq] at h2
  exact absurd h2 (by decide)

end InjMulStoneCech

end Set

/-! ### 2. Sum subsystems and Bergelson--Hindman's combined sums-and-products theorem -/

namespace Hindman

/-- `IsSumSubsystem x y` means that `y : Stream' ℕ+` arises from `x : Stream' ℕ+` via pairwise
disjoint nonempty finite index blocks `H : ℕ → Finset ℕ` with `y_n = ∑_{t ∈ H n} x_t`. -/
def IsSumSubsystem (x y : Stream' ℕ+) : Prop :=
  ∃ H : ℕ → Finset ℕ,
    (∀ n : ℕ, (H n).Nonempty) ∧
    Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧
    ∀ n : ℕ, ∑ t ∈ H n, (x.get t : ℕ) = (y.get n : ℕ)

/-- Definitional equality for `Hindman.IsSumSubsystem`. -/
theorem isSumSubsystem_def (x y : Stream' ℕ+) :
    IsSumSubsystem x y =
      (∃ H : ℕ → Finset ℕ,
        (∀ n : ℕ, (H n).Nonempty) ∧
        Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧
        ∀ n : ℕ, ∑ t ∈ H n, (x.get t : ℕ) = (y.get n : ℕ)) := rfl

/-- Unfolding equivalence for `Hindman.IsSumSubsystem`. -/
@[simp, grind =] theorem isSumSubsystem_iff {x y : Stream' ℕ+} :
    IsSumSubsystem x y ↔
      ∃ H : ℕ → Finset ℕ,
        (∀ n : ℕ, (H n).Nonempty) ∧
        Pairwise (fun i j ↦ Disjoint (H i) (H j)) ∧
        ∀ n : ℕ, ∑ t ∈ H n, (x.get t : ℕ) = (y.get n : ℕ) := Iff.rfl

/-- Every finite sum of a sum subsystem `y` of `x` is a finite sum of `x`. -/
theorem IsSumSubsystem.fs_subset {x y : Stream' ℕ+} (hsub : IsSumSubsystem x y)
    {s : ℕ+} (hs : Hindman.FS y s) : Hindman.FS x s := by
  obtain ⟨H, hne, hdisj, hsum⟩ := hsub
  obtain ⟨K, hKne, hKsum⟩ := fs_pnat_iff_exists_finsetSum.mp hs
  have hpdisj : (K : Set ℕ).PairwiseDisjoint H := fun i _ j _ hij ↦ hdisj hij
  obtain ⟨k₀, hk₀⟩ := hKne
  obtain ⟨t₀, ht₀⟩ := hne k₀
  refine fs_pnat_iff_exists_finsetSum.mpr
    ⟨K.biUnion H, ⟨t₀, Finset.mem_biUnion.mpr ⟨k₀, hk₀, ht₀⟩⟩, ?_⟩
  rw [Finset.sum_biUnion hpdisj]
  have hcongr : ∀ k ∈ K, ∑ t ∈ H k, (x.get t : ℕ) = (y.get k : ℕ) := fun k _ ↦ hsum k
  rw [Finset.sum_congr rfl hcongr, hKsum]

end Hindman

namespace Set

section BergelsonHindman

/-- If `A : Set ℕ+` is an additive `IP*`-set and `m : ℕ+`, then the multiplicative left-translation
preimage `Set.leftPreimageSet m A = {z : ℕ+ | m * z ∈ A}` is an additive `IP*`-set. -/
theorem IsIPStar.leftPreimageSet_mul_pnat {A : Set ℕ+} (hA : A.IsIPStar) (m : ℕ+) :
    (Set.leftPreimageSet m A).IsIPStar := by
  rintro B ⟨w, hw⟩
  let mulHom : ℕ+ →ₙ+ ℕ+ := ⟨fun z ↦ m * z, fun a b ↦ mul_add m a b⟩
  obtain ⟨s, hsA, hsFS⟩ :=
    hA (B := {u : ℕ+ | Hindman.FS (w.map mulHom) u}) ⟨w.map mulHom, fun _ hu ↦ hu⟩
  rw [Set.mem_ofPred_eq, Hindman.fs_pnat_iff_exists_finsetSum] at hsFS
  obtain ⟨K, hKne, hKsum⟩ := hsFS
  have hdiv : ∑ t ∈ K, (m : ℕ) * (w.get t : ℕ) = (m : ℕ) * ∑ t ∈ K, (w.get t : ℕ) :=
    (Finset.mul_sum K (fun t ↦ (w.get t : ℕ)) (m : ℕ)).symm
  have hKpos : 0 < ∑ t ∈ K, (w.get t : ℕ) := by
    obtain ⟨t₀, ht₀⟩ := hKne
    exact lt_of_lt_of_le (w.get t₀).pos
      (Finset.single_le_sum (f := fun t ↦ (w.get t : ℕ)) (fun _ _ ↦ Nat.zero_le _) ht₀)
  let z : ℕ+ := ⟨∑ t ∈ K, (w.get t : ℕ), hKpos⟩
  have hmz : m * z = s := by
    apply PNat.coe_inj.mp
    change (m : ℕ) * ∑ t ∈ K, (w.get t : ℕ) = (s : ℕ)
    rw [← hdiv]
    exact hKsum
  have hzFS : Hindman.FS w z := Hindman.fs_pnat_iff_exists_finsetSum.mpr ⟨K, hKne, rfl⟩
  exact ⟨z, by rw [Set.mem_leftPreimageSet_iff, hmz]; exact hsA, hw z hzFS⟩

/-- **Bergelson--Hindman combined finite sums and products theorem** (Bergelson--Hindman 1994): for
every additive `IP*`-set `A : Set ℕ+` and every sequence `x : Stream' ℕ+`, there exists a sum
subsystem `y` of `x` such that `{s | Hindman.FS y s} ∪ {s | Hindman.FP y s} ⊆ A`. -/
theorem IsIPStar.exists_isSumSubsystem_fs_union_fp_subset {A : Set ℕ+} (hA : A.IsIPStar)
    (x : Stream' ℕ+) :
    ∃ y : Stream' ℕ+, Hindman.IsSumSubsystem x y ∧
      ({s : ℕ+ | Hindman.FS y s} ∪ {s : ℕ+ | Hindman.FP y s}) ⊆ A := by
  obtain ⟨p, hp_idem, hp_drop⟩ := Hindman.exists_idempotent_ultrafilter_forall_drop_fs x
  have hAp : A ∈ p := isIPStar_iff_forall_idempotent_ultrafilter.mp hA p hp_idem
  let Astar : Set ℕ+ := Ultrafilter.betaAddStar p A
  have hAstar_p : Astar ∈ p := Ultrafilter.betaAddStar_mem_of_add_self hp_idem hAp
  have hAstar_sub : Astar ⊆ A := Ultrafilter.betaAddStar_subset p A
  have hadd_p : ∀ s ∈ Astar, Set.leftAddPreimageSet s Astar ∈ p :=
    fun s hs ↦ Ultrafilter.leftAddPreimageSet_betaAddStar_mem hp_idem hs
  have hmul_p : ∀ q : ℕ+, Set.leftPreimageSet q A ∈ p := fun q ↦
    isIPStar_iff_forall_idempotent_ultrafilter.mp (hA.leftPreimageSet_mul_pnat q) p hp_idem
  let State : ℕ → Type := fun r ↦
    { data : (Fin (r + 1) → ℕ+) × (Fin (r + 1) → Finset ℕ) × ℕ //
      (∀ i, (data.2.1 i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (data.2.1 i) (data.2.1 j)) ∧
      (∀ i, ∀ t ∈ data.2.1 i, t < data.2.2) ∧
      (∀ i, ∑ t ∈ data.2.1 i, (x.get t : ℕ) = (data.1 i : ℕ)) ∧
      (∀ s, Hindman.FSFin data.1 s → s ∈ Astar) ∧
      (∀ q, Hindman.FPFin data.1 q → q ∈ A) }
  have hex0 : (Astar ∩ {m : ℕ+ | Hindman.FS (x.drop 0) m}).Nonempty :=
    Ultrafilter.nonempty_of_mem (Filter.inter_mem hAstar_p (hp_drop 0))
  let y0 : ℕ+ := Classical.choose hex0
  have hy0 := Classical.choose_spec hex0
  have hexH0 : ∃ H0 : Finset ℕ, H0.Nonempty ∧ ∑ t ∈ H0, (x.get t : ℕ) = (y0 : ℕ) :=
    Hindman.fs_pnat_iff_exists_finsetSum.mp hy0.2
  let H0 : Finset ℕ := Classical.choose hexH0
  have hH0 := Classical.choose_spec hexH0
  let M0 : ℕ := H0.max' hH0.1 + 1
  let state0 : State 0 := by
    refine ⟨((fun _ ↦ y0), (fun _ ↦ H0), M0), fun _ ↦ hH0.1,
      fun i j hij ↦ absurd (Fin.ext (by omega)) hij,
      fun _ t ht ↦ Nat.lt_succ_of_le (Finset.le_max' H0 t ht),
      fun _ ↦ hH0.2, ?_, ?_⟩
    · intro s hs
      cases hs with
      | head _ => exact hy0.1
      | of_tail _ h' => exact False.elim (Hindman.not_fsFin_zero _ _ h')
      | cons _ h' => exact False.elim (Hindman.not_fsFin_zero _ _ h')
    · intro q hq
      cases hq with
      | head _ => exact hAstar_sub hy0.1
      | of_tail _ h' => exact False.elim (Hindman.not_fpFin_zero _ _ h')
      | cons _ h' => exact False.elim (Hindman.not_fpFin_zero _ _ h')
  let stateStep : ∀ r : ℕ, State r → State (r + 1) :=
    fun r ⟨⟨ytup, Htup, M⟩, hHne, hHdisj, hHlt, hHsum, hFS, hFP⟩ ↦ by
    let Sset : Set ℕ+ := {s : ℕ+ | Hindman.FSFin ytup s}
    let Pset : Set ℕ+ := {q : ℕ+ | Hindman.FPFin ytup q}
    have hSfin : Sset.Finite := Hindman.finite_setOf_fsFin ytup
    have hPfin : Pset.Finite := Hindman.finite_setOf_fpFin ytup
    have hS_mem : (⋂ s ∈ Sset, Set.leftAddPreimageSet s Astar) ∈ p :=
      (Filter.biInter_mem hSfin).mpr fun s hs ↦ hadd_p s (hFS s hs)
    have hP_mem : (⋂ q ∈ Pset, Set.leftPreimageSet q A) ∈ p :=
      (Filter.biInter_mem hPfin).mpr fun q _ ↦ hmul_p q
    have hcand_p :
        (Astar ∩ {m : ℕ+ | Hindman.FS (x.drop M) m} ∩
          (⋂ s ∈ Sset, Set.leftAddPreimageSet s Astar) ∩
          (⋂ q ∈ Pset, Set.leftPreimageSet q A)) ∈ p :=
      Filter.inter_mem
        (Filter.inter_mem (Filter.inter_mem hAstar_p (hp_drop M)) hS_mem) hP_mem
    have hcand_ne := Ultrafilter.nonempty_of_mem hcand_p
    let yr : ℕ+ := Classical.choose hcand_ne
    have hyr := Classical.choose_spec hcand_ne
    have hyr_star : yr ∈ Astar := hyr.1.1.1
    have hyr_drop : Hindman.FS (x.drop M) yr := hyr.1.1.2
    have hyr_add : ∀ s ∈ Sset, s + yr ∈ Astar :=
      fun s hs ↦ Set.mem_iInter₂.mp hyr.1.2 s hs
    have hyr_mul : ∀ q ∈ Pset, q * yr ∈ A :=
      fun q hq ↦ Set.mem_iInter₂.mp hyr.2 q hq
    have hexK :
        ∃ K : Finset ℕ, K.Nonempty ∧ ∑ u ∈ K, ((x.drop M).get u : ℕ) = (yr : ℕ) :=
      Hindman.fs_pnat_iff_exists_finsetSum.mp hyr_drop
    let K : Finset ℕ := Classical.choose hexK
    have hK := Classical.choose_spec hexK
    let shiftEmb : ℕ ↪ ℕ := ⟨fun u ↦ M + u, fun u₁ u₂ h ↦ by dsimp at h; omega⟩
    let Hr : Finset ℕ := K.map shiftEmb
    have hHr_ne : Hr.Nonempty := hK.1.map
    have hHr_ge : ∀ t ∈ Hr, M ≤ t := by
      intro t ht
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ht
      exact Nat.le_add_right M u
    have hHr_sum : ∑ t ∈ Hr, (x.get t : ℕ) = (yr : ℕ) := by
      rw [Finset.sum_map]
      have hcongr : ∀ u ∈ K, (x.get (shiftEmb u) : ℕ) = ((x.drop M).get u : ℕ) := by
        intro u _
        change (x.get (M + u) : ℕ) = ((x.drop M).get u : ℕ)
        rw [Stream'.get_drop, add_comm]
      rw [Finset.sum_congr rfl hcongr, hK.2]
    let M' : ℕ := Hr.max' hHr_ne + 1
    refine ⟨(Fin.snoc (α := fun _ ↦ ℕ+) ytup yr,
        Fin.snoc (α := fun _ ↦ Finset ℕ) Htup Hr, M'), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      refine i.lastCases ?_ fun i' ↦ ?_
      · rw [Fin.snoc_last]; exact hHr_ne
      · rw [Fin.snoc_castSucc]; exact hHne i'
    · intro i j
      dsimp only
      refine i.lastCases ?_ fun i' ↦ ?_
      · refine j.lastCases ?_ fun j' ↦ ?_
        · intro hij; exact absurd rfl hij
        · intro _
          rw [Fin.snoc_last, Fin.snoc_castSucc, Finset.disjoint_left]
          intro t htHr htOld
          exact not_lt_of_ge (hHr_ge t htHr) (hHlt j' t htOld)
      · refine j.lastCases ?_ fun j' ↦ ?_
        · intro _
          rw [Fin.snoc_castSucc, Fin.snoc_last, Finset.disjoint_left]
          intro t htOld htHr
          exact not_lt_of_ge (hHr_ge t htHr) (hHlt i' t htOld)
        · intro hij
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hHdisj i' j' fun heq ↦ hij (congrArg Fin.castSucc heq)
    · intro i
      dsimp only
      refine i.lastCases ?_ fun i' ↦ ?_
      · intro t ht
        rw [Fin.snoc_last] at ht
        exact Nat.lt_succ_of_le (Finset.le_max' Hr t ht)
      · intro t ht
        rw [Fin.snoc_castSucc] at ht
        obtain ⟨t₀, ht₀⟩ := hHr_ne
        exact (hHlt i' t ht).trans
          (lt_of_le_of_lt (hHr_ge t₀ ht₀) (Nat.lt_succ_of_le (Finset.le_max' Hr t₀ ht₀)))
    · intro i
      dsimp only
      refine i.lastCases ?_ fun i' ↦ ?_
      · rw [Fin.snoc_last, Fin.snoc_last]; exact hHr_sum
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hHsum i'
    · intro s hs
      dsimp only at hs
      rw [Hindman.fsFin_snoc_iff] at hs
      rcases hs with rfl | hs_old | ⟨u, hu, rfl⟩
      · exact hyr_star
      · exact hFS s hs_old
      · exact hyr_add u hu
    · intro q hq
      dsimp only at hq
      rw [Hindman.fpFin_snoc_iff] at hq
      rcases hq with rfl | hq_old | ⟨u, hu, rfl⟩
      · exact hAstar_sub hyr_star
      · exact hFP q hq_old
      · exact hyr_mul u hu
  let seqState : (r : ℕ) → State r := Nat.rec state0 stateStep
  have hy_compat : ∀ (r : ℕ) (i : Fin (r + 1)),
      (seqState (r + 1)).val.1 i.castSucc = (seqState r).val.1 i := by
    intro r i
    change (stateStep r (seqState r)).val.1 i.castSucc = (seqState r).val.1 i
    rcases seqState r with ⟨⟨ytup, Htup, M⟩, h1, h2, h3, h4, h5, h6⟩
    dsimp only [stateStep]
    exact Fin.snoc_castSucc (α := fun _ ↦ ℕ+) _ ytup i
  have hH_compat : ∀ (r : ℕ) (i : Fin (r + 1)),
      (seqState (r + 1)).val.2.1 i.castSucc = (seqState r).val.2.1 i := by
    intro r i
    change (stateStep r (seqState r)).val.2.1 i.castSucc = (seqState r).val.2.1 i
    rcases seqState r with ⟨⟨ytup, Htup, M⟩, h1, h2, h3, h4, h5, h6⟩
    dsimp only [stateStep]
    exact Fin.snoc_castSucc (α := fun _ ↦ Finset ℕ) _ Htup i
  have hy_compat_le : ∀ {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (i : Fin (r₁ + 1)),
      (seqState r₂).val.1 (Fin.castLE (Nat.add_le_add_right hle 1) i) = (seqState r₁).val.1 i := by
    intro r₁ r₂ hle
    induction hle with
    | refl => intro _; rfl
    | @step m hle ih =>
      intro i
      have hcast :
          Fin.castLE (Nat.add_le_add_right (Nat.le_succ_of_le hle) 1) i =
            (Fin.castLE (Nat.add_le_add_right hle 1) i).castSucc := rfl
      rw [hcast, hy_compat m, ih i]
  have hH_compat_le : ∀ {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (i : Fin (r₁ + 1)),
      (seqState r₂).val.2.1 (Fin.castLE (Nat.add_le_add_right hle 1) i) =
        (seqState r₁).val.2.1 i := by
    intro r₁ r₂ hle
    induction hle with
    | refl => intro _; rfl
    | @step m hle ih =>
      intro i
      have hcast :
          Fin.castLE (Nat.add_le_add_right (Nat.le_succ_of_le hle) 1) i =
            (Fin.castLE (Nat.add_le_add_right hle 1) i).castSucc := rfl
      rw [hcast, hH_compat m, ih i]
  let y : Stream' ℕ+ := fun n ↦ (seqState n).val.1 (Fin.last n)
  let H : ℕ → Finset ℕ := fun n ↦ (seqState n).val.2.1 (Fin.last n)
  have hy_prefix : ∀ (r : ℕ) (i : Fin (r + 1)), y.get i.val = (seqState r).val.1 i := by
    intro r i
    have hle : i.val ≤ r := Nat.lt_succ_iff.mp i.isLt
    have heq := hy_compat_le hle (Fin.last i.val)
    have hfin : Fin.castLE (Nat.add_le_add_right hle 1) (Fin.last i.val) = i := Fin.ext rfl
    rw [hfin] at heq
    exact heq.symm
  have hH_prefix : ∀ (r : ℕ) (i : Fin (r + 1)), H i.val = (seqState r).val.2.1 i := by
    intro r i
    have hle : i.val ≤ r := Nat.lt_succ_iff.mp i.isLt
    have heq := hH_compat_le hle (Fin.last i.val)
    have hfin : Fin.castLE (Nat.add_le_add_right hle 1) (Fin.last i.val) = i := Fin.ext rfl
    rw [hfin] at heq
    exact heq.symm
  refine ⟨y, ⟨H, fun n ↦ (seqState n).property.1 (Fin.last n), ?_,
    fun n ↦ (seqState n).property.2.2.2.1 (Fin.last n)⟩, ?_⟩
  · intro i j hij
    let R := max i j
    let fi : Fin (R + 1) := ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
    let fj : Fin (R + 1) := ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩
    have hfi : H i = (seqState R).val.2.1 fi := hH_prefix R fi
    have hfj : H j = (seqState R).val.2.1 fj := hH_prefix R fj
    rw [hfi, hfj]
    exact (seqState R).property.2.1 fi fj fun h ↦ hij (congrArg Fin.val h)
  · rintro s (hsFS | hsFP)
    · obtain ⟨r, hr⟩ := Hindman.fs_iff_exists_fsFin.mp hsFS
      rcases r with _ | r
      · exact False.elim (Hindman.not_fsFin_zero _ _ hr)
      · have hfun : (fun i : Fin (r + 1) ↦ y.get i.val) = (seqState r).val.1 := by
          funext i; exact hy_prefix r i
        rw [hfun] at hr
        exact hAstar_sub ((seqState r).property.2.2.2.2.1 s hr)
    · obtain ⟨r, hr⟩ := Hindman.fp_iff_exists_fpFin.mp hsFP
      rcases r with _ | r
      · exact False.elim (Hindman.not_fpFin_zero _ _ hr)
      · have hfun : (fun i : Fin (r + 1) ↦ y.get i.val) = (seqState r).val.1 := by
          funext i; exact hy_prefix r i
        rw [hfun] at hr
        exact (seqState r).property.2.2.2.2.2 s hr

end BergelsonHindman

end Set

/-! ### 3. Closure of additive idempotents as a multiplicative left ideal in `βℕ+` -/

namespace Ultrafilter

/-- The set `E(βS, +) = {p : Ultrafilter S | p + p = p}` of additive idempotent ultrafilters on an
additive semigroup `S`. -/
def addIdempotentSet (S : Type*) [AddSemigroup S] : Set (Ultrafilter S) :=
  {p : Ultrafilter S | p + p = p}

/-- Definitional equality for `Ultrafilter.addIdempotentSet`. -/
theorem addIdempotentSet_def (S : Type*) [AddSemigroup S] :
    addIdempotentSet S = {p : Ultrafilter S | p + p = p} := rfl

/-- Membership characterization for `Ultrafilter.addIdempotentSet`. -/
@[simp, grind =] theorem mem_addIdempotentSet_iff {S : Type*} [AddSemigroup S]
    {p : Ultrafilter S} :
    p ∈ addIdempotentSet S ↔ p + p = p := Iff.rfl

/-- On any nonempty additive semigroup `S`, `Ultrafilter.addIdempotentSet S` is nonempty. -/
theorem nonempty_addIdempotentSet (S : Type*) [AddSemigroup S] [Nonempty S] :
    (addIdempotentSet S).Nonempty := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨p, hp, -⟩ := Hindman.exists_idempotent_ultrafilter_forall_drop_fs (Stream'.const s₀)
  exact ⟨p, hp⟩

/-- On `ℕ+`, `closure (addIdempotentSet ℕ+)` is contained in `Ultrafilter.remainderSet ℕ+`. -/
theorem closure_addIdempotentSet_subset_remainderSet_pnat :
    closure (addIdempotentSet ℕ+) ⊆ remainderSet ℕ+ :=
  closure_minimal (fun _ hp ↦ mem_remainderSet_of_add_self_pnat hp) (isClosed_remainderSet ℕ+)

private lemma pure_mul_add_pnat (m : ℕ+) (p q : Ultrafilter ℕ+) :
    (pure m : Ultrafilter ℕ+) * (p + q) =
      (pure m : Ultrafilter ℕ+) * p + (pure m : Ultrafilter ℕ+) * q := by
  refine Ultrafilter.ext fun A ↦ ?_
  change (∀ᶠ x in ↑(p + q), m * x ∈ A) ↔
    (∀ᶠ u in ↑((p.map (m * ·)) + (q.map (m * ·))), u ∈ A)
  simp only [Ultrafilter.eventually_add, Ultrafilter.coe_map, Filter.eventually_map, mul_add]

/-- The closure `closure (addIdempotentSet ℕ+)` is a multiplicative left ideal of
`(Ultrafilter ℕ+, *)`. -/
theorem isLeftIdeal_closure_addIdempotentSet_pnat :
    Semigroup.IsLeftIdeal (Ultrafilter ℕ+) (closure (addIdempotentSet ℕ+)) := by
  rw [Semigroup.isLeftIdeal_iff]
  refine ⟨(nonempty_addIdempotentSet ℕ+).mono subset_closure, fun q p hp ↦ ?_⟩
  have hpure_step : ∀ m : ℕ+, (pure m : Ultrafilter ℕ+) * p ∈ closure (addIdempotentSet ℕ+) := by
    intro m
    have hmaps : Set.MapsTo (fun r : Ultrafilter ℕ+ ↦ (pure m : Ultrafilter ℕ+) * r)
        (addIdempotentSet ℕ+) (addIdempotentSet ℕ+) := by
      intro r hr
      rw [mem_addIdempotentSet_iff] at hr ⊢
      rw [← pure_mul_add_pnat, hr]
    exact hmaps.closure (continuous_pure_mul m) hp
  have hclosed_pre : IsClosed
      ((fun u : Ultrafilter ℕ+ ↦ u * p) ⁻¹' closure (addIdempotentSet ℕ+)) :=
    isClosed_closure.preimage (Ultrafilter.continuous_mul_left p)
  have hsub_range :
      Set.range (pure : ℕ+ → Ultrafilter ℕ+) ⊆
        (fun u : Ultrafilter ℕ+ ↦ u * p) ⁻¹' closure (addIdempotentSet ℕ+) := by
    rintro _ ⟨m, rfl⟩
    exact hpure_step m
  have huniv := closure_minimal hsub_range hclosed_pre
  rw [denseRange_pure.closure_eq] at huniv
  exact huniv (Set.mem_univ q)

/-- There exists a nonprincipal ultrafilter `p : Ultrafilter ℕ+` belonging simultaneously to
`closure (addIdempotentSet ℕ+)` and to `{p | p * p = p}`. -/
theorem exists_mem_closure_addIdempotentSet_and_mul_self_pnat :
    ∃ p : Ultrafilter ℕ+,
      p ∈ closure (addIdempotentSet ℕ+) ∧ p * p = p ∧ p ∈ remainderSet ℕ+ := by
  have hleft := isLeftIdeal_closure_addIdempotentSet_pnat
  obtain ⟨p, hp_cl, hp_idem⟩ := exists_idempotent_in_compact_subsemigroup
    Ultrafilter.continuous_mul_left (closure (addIdempotentSet ℕ+))
    hleft.nonempty isClosed_closure.isCompact
    (fun u _ v hv ↦ hleft.mul_mem u hv)
  exact ⟨p, hp_cl, hp_idem, closure_addIdempotentSet_subset_remainderSet_pnat hp_cl⟩

end Ultrafilter

/-! ### 4. Hindman--Strauss Theorem 16.32: additive shift non-invariance of `IP*`-sets -/

namespace Set

section ShiftNonInvariance

open scoped Pointwise

private def dyadicCode (n : ℕ+) (k : ℕ) : ℕ :=
  2 ^ (n : ℕ) * (2 * k + 1)

private lemma dyadicCode_zero (n : ℕ+) : dyadicCode n 0 = 2 ^ (n : ℕ) := by
  simp [dyadicCode]

private lemma dyadicCode_strictMono (n : ℕ+) : StrictMono (dyadicCode n) := by
  intro k₁ k₂ hk
  dsimp only [dyadicCode]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pos_of_ne_zero (by positivity))

private lemma dyadicCode_injective :
    Function.Injective (fun p : ℕ+ × ℕ ↦ dyadicCode p.1 p.2) := by
  rintro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ h
  dsimp only [dyadicCode] at h
  have hv : ∀ (n : ℕ+) (k : ℕ), (2 ^ (n : ℕ) * (2 * k + 1)).factorization 2 = (n : ℕ) := by
    intro n k
    rw [Nat.factorization_mul (by positivity) (by omega), add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have hodd : ¬ 2 ∣ (2 * k + 1) := by omega
    rw [Nat.factorization_eq_zero_of_not_dvd hodd, add_zero]
  have hn_nat : (n₁ : ℕ) = (n₂ : ℕ) := by rw [← hv n₁ k₁, h, hv n₂ k₂]
  have hn : n₁ = n₂ := PNat.coe_inj.mp hn_nat
  subst hn
  have hk_mul := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (n₁ : ℕ)) h
  have hk : k₁ = k₂ := by omega
  subst hk
  rfl

private def dyadicStream (n : ℕ+) : Stream' ℕ+ :=
  fun k ↦ ⟨2 ^ dyadicCode n k, by positivity⟩

private def shiftBadSet : Set ℕ+ :=
  {z : ℕ+ | ∃ (n m : ℕ+), Hindman.FS (dyadicStream n) m ∧ z = n + m}

private lemma sum_two_pow_Ico (a d : ℕ) :
    (∑ i ∈ Finset.range d, 2 ^ (a + i)) + 2 ^ a = 2 ^ (a + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih]
    ring

private lemma shiftBadSet_decomp {u : ℕ+} (hu : u ∈ shiftBadSet) :
    ∃ (n : ℕ+) (k : ℕ) (m : ℕ),
      (u : ℕ) = (n : ℕ) + m ∧
      2 ^ dyadicCode n 0 ∣ m ∧
      2 ^ dyadicCode n k ≤ m ∧
      m + 2 ^ dyadicCode n 0 ≤ 2 ^ (dyadicCode n k + 1) := by
  obtain ⟨n, mp, hmp, rfl⟩ := hu
  obtain ⟨H, hHne, hsum⟩ := Hindman.fs_pnat_iff_exists_finsetSum.mp hmp
  let kstar : ℕ := H.max' hHne
  have hkstar_mem : kstar ∈ H := Finset.max'_mem H hHne
  refine ⟨n, kstar, (mp : ℕ), rfl, ?_, ?_, ?_⟩
  · rw [← hsum]
    refine Finset.dvd_sum fun t ht ↦ ?_
    change 2 ^ dyadicCode n 0 ∣ 2 ^ dyadicCode n t
    exact Nat.pow_dvd_pow 2 ((dyadicCode_strictMono n).monotone (Nat.zero_le t))
  · rw [← hsum]
    exact Finset.single_le_sum (f := fun t ↦ (2 ^ dyadicCode n t : ℕ))
      (fun _ _ ↦ Nat.zero_le _) hkstar_mem
  · have hsum' : ∑ t ∈ H, 2 ^ dyadicCode n t = (mp : ℕ) := hsum
    rw [← hsum']
    have hsplit :
        ∑ t ∈ H, 2 ^ dyadicCode n t =
          2 ^ dyadicCode n kstar + ∑ t ∈ H.erase kstar, 2 ^ dyadicCode n t :=
      (Finset.add_sum_erase H (fun t ↦ 2 ^ dyadicCode n t) hkstar_mem).symm
    let a0 : ℕ := dyadicCode n 0
    let d : ℕ := dyadicCode n kstar - a0
    have ha0_le : a0 ≤ dyadicCode n kstar := (dyadicCode_strictMono n).monotone (Nat.zero_le kstar)
    have ha0_add : a0 + d = dyadicCode n kstar := Nat.add_sub_of_le ha0_le
    let emb : ℕ ↪ ℕ := ⟨fun t ↦ dyadicCode n t - a0, fun t₁ t₂ heq ↦ by
      dsimp at heq
      have h1 : a0 ≤ dyadicCode n t₁ := (dyadicCode_strictMono n).monotone (Nat.zero_le t₁)
      have h2 : a0 ≤ dyadicCode n t₂ := (dyadicCode_strictMono n).monotone (Nat.zero_le t₂)
      exact (dyadicCode_strictMono n).injective (by omega)⟩
    have hmap_sub : (H.erase kstar).map emb ⊆ Finset.range d := by
      intro i hi
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hi
      rw [Finset.mem_range]
      have ht_ne : t ≠ kstar := (Finset.mem_erase.mp ht).1
      have ht_le : t ≤ kstar := Finset.le_max' H t (Finset.mem_erase.mp ht).2
      have hlt : dyadicCode n t < dyadicCode n kstar :=
        dyadicCode_strictMono n (lt_of_le_of_ne ht_le ht_ne)
      have hge : a0 ≤ dyadicCode n t := (dyadicCode_strictMono n).monotone (Nat.zero_le t)
      change dyadicCode n t - a0 < dyadicCode n kstar - a0
      omega
    have herase_le :
        ∑ t ∈ H.erase kstar, 2 ^ dyadicCode n t ≤ ∑ i ∈ Finset.range d, 2 ^ (a0 + i) := by
      have hmap_eq :
          ∑ i ∈ (H.erase kstar).map emb, 2 ^ (a0 + i) =
            ∑ t ∈ H.erase kstar, 2 ^ dyadicCode n t := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hge : a0 ≤ dyadicCode n t := (dyadicCode_strictMono n).monotone (Nat.zero_le t)
        change 2 ^ (a0 + (dyadicCode n t - a0)) = 2 ^ dyadicCode n t
        rw [Nat.add_sub_of_le hge]
      rw [← hmap_eq]
      exact Finset.sum_le_sum_of_subset hmap_sub
    have hrange := sum_two_pow_Ico a0 d
    rw [ha0_add] at hrange
    have hpow_succ : 2 ^ (dyadicCode n kstar + 1) = 2 * 2 ^ dyadicCode n kstar := by ring
    change (∑ t ∈ H, 2 ^ dyadicCode n t) + 2 ^ a0 ≤ 2 ^ (dyadicCode n kstar + 1)
    omega

private lemma pnat_lt_two_pow_sub_one {n : ℕ+} (hn : 2 ≤ (n : ℕ)) :
    (n : ℕ) < 2 ^ (n : ℕ) - 1 := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (n : ℕ) = d + 2 := ⟨(n : ℕ) - 2, by omega⟩
  rw [hd]
  clear hn hd n
  induction d with
  | zero => decide
  | succ d ih =>
    have hpow : 2 ^ (d + 1 + 2) = 2 * 2 ^ (d + 2) := by ring
    have hge : 4 ≤ 2 ^ (d + 2) := by
      have : 2 ^ 2 ≤ 2 ^ (d + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    omega

private lemma pnat_lt_two_pow_dyadicCode_zero (n : ℕ+) :
    (n : ℕ) < 2 ^ dyadicCode n 0 := by
  rw [dyadicCode_zero]
  have h1 : (n : ℕ) < 2 ^ (n : ℕ) := Nat.lt_two_pow_self
  have h2 : 2 ^ (n : ℕ) < 2 ^ (2 ^ (n : ℕ)) := Nat.lt_two_pow_self
  exact h1.trans h2

private lemma exists_tail_fs_dvd_pnat (M : ℕ+) (y : Stream' ℕ+) :
    ∃ w : ℕ+, Hindman.FS y w ∧ (M : ℕ) ∣ (w : ℕ) := by
  have hstar : (M • (Set.univ : Set ℕ+)).IsIPStar := (isIPrStar_pnat_smul_univ M).isIPStar
  rw [isIPStar_iff] at hstar
  obtain ⟨w, ⟨q, -, rfl⟩, hwFS⟩ := hstar (B := {s : ℕ+ | Hindman.FS y s}) ⟨y, fun _ hs ↦ hs⟩
  exact ⟨M • q, hwFS, ⟨(q : ℕ), rfl⟩⟩

/-- **Hindman--Strauss Theorem 16.32**: there exists an additive `IP*`-set `F : Set ℕ+` such that
for every `n : ℕ+`, the left-shifted set `Set.leftAddPreimageSet n F = {m : ℕ+ | n + m ∈ F}` is
not an additive `IP*`-set. -/
theorem exists_isIPStar_forall_not_isIPStar_leftAddPreimageSet :
    ∃ F : Set ℕ+, F.IsIPStar ∧ ∀ n : ℕ+, ¬ (Set.leftAddPreimageSet n F).IsIPStar := by
  refine ⟨shiftBadSetᶜ, ?_, ?_⟩
  · by_contra hnot
    have hbad_ip : shiftBadSet.IsIPSet := by
      rw [isIPStar_iff_forall_idempotent_ultrafilter] at hnot
      push Not at hnot
      obtain ⟨p, hp_idem, hp_not⟩ := hnot
      rcases Ultrafilter.mem_or_compl_mem p shiftBadSetᶜ with hp_mem | hp_compl
      · exact False.elim (hp_not hp_mem)
      · rw [compl_compl] at hp_compl
        exact isIPSet_iff_exists_idempotent_ultrafilter.mpr ⟨p, hp_idem, hp_compl⟩
    obtain ⟨x, hx⟩ := hbad_ip
    let w₀ : ℕ+ := x.head
    let L₀ : ℕ := (w₀ : ℕ)
    let modPow : ℕ+ := ⟨2 ^ (L₀ + 1), by positivity⟩
    obtain ⟨w₁, hw₁_tail, hmod_dvd⟩ := exists_tail_fs_dvd_pnat modPow x.tail
    have hw₁_U : w₁ ∈ shiftBadSet := hx w₁ (Hindman.FS.of_tail x w₁ hw₁_tail)
    have hw₀₁_U : w₀ + w₁ ∈ shiftBadSet := hx (w₀ + w₁) (Hindman.FS.cons x w₁ hw₁_tail)
    obtain ⟨n₁, k₁, m₁, hw₁_eq, hdvd₁, hlo₁, hhi₁⟩ := shiftBadSet_decomp hw₁_U
    obtain ⟨n₂, k₂, m₂, hw₀₁_eq, hdvd₂, hlo₂, hhi₂⟩ := shiftBadSet_decomp hw₀₁_U
    have hc₁_gt : L₀ + 1 < dyadicCode n₁ 0 := by
      by_contra hle
      push Not at hle
      have hdvd_pow : 2 ^ dyadicCode n₁ 0 ∣ 2 ^ (L₀ + 1) := Nat.pow_dvd_pow 2 hle
      have hdvd_w₁ : 2 ^ dyadicCode n₁ 0 ∣ (w₁ : ℕ) := dvd_trans hdvd_pow hmod_dvd
      rw [hw₁_eq] at hdvd_w₁
      have hdvd_n₁ : 2 ^ dyadicCode n₁ 0 ∣ (n₁ : ℕ) := (Nat.dvd_add_left hdvd₁).mp hdvd_w₁
      have hn₁_lt := pnat_lt_two_pow_dyadicCode_zero n₁
      have hn₁_ge := Nat.le_of_dvd n₁.pos hdvd_n₁
      omega
    have hn₁_ge2 : 2 ≤ (n₁ : ℕ) := by
      by_contra hlt2
      have hn1 : (n₁ : ℕ) = 1 := by have := n₁.pos; omega
      rw [dyadicCode_zero, hn1] at hc₁_gt
      have hpos : 1 ≤ L₀ := w₀.pos
      omega
    have hn₁_w₀_lt : (n₁ : ℕ) + (w₀ : ℕ) < 2 ^ dyadicCode n₁ 0 := by
      have hc0_ge3 : 3 ≤ dyadicCode n₁ 0 := by have := w₀.pos; omega
      have hn₁_lt_c0 : (n₁ : ℕ) < dyadicCode n₁ 0 - 1 := by
        rw [dyadicCode_zero]
        exact pnat_lt_two_pow_sub_one hn₁_ge2
      have hw₀_lt_c0 : (w₀ : ℕ) < dyadicCode n₁ 0 - 1 := by
        change L₀ < dyadicCode n₁ 0 - 1
        omega
      have hc0_lt_pow : dyadicCode n₁ 0 - 1 < 2 ^ (dyadicCode n₁ 0 - 1) := Nat.lt_two_pow_self
      have hpow2 : 2 * 2 ^ (dyadicCode n₁ 0 - 1) = 2 ^ dyadicCode n₁ 0 := by
        have h1 : dyadicCode n₁ 0 = (dyadicCode n₁ 0 - 1) + 1 := by omega
        nth_rw 2 [h1]
        ring
      omega
    have hw₀₁_lo : 2 ^ dyadicCode n₁ k₁ < ((w₀ + w₁ : ℕ+) : ℕ) := by
      rw [PNat.add_coe, hw₁_eq]
      have := w₀.pos
      omega
    have hw₀₁_hi : ((w₀ + w₁ : ℕ+) : ℕ) < 2 ^ (dyadicCode n₁ k₁ + 1) := by
      rw [PNat.add_coe, hw₁_eq]
      omega
    have hw₀₁_lo₂ : 2 ^ dyadicCode n₂ k₂ < ((w₀ + w₁ : ℕ+) : ℕ) := by
      rw [hw₀₁_eq]
      have := n₂.pos
      omega
    have hw₀₁_hi₂ : ((w₀ + w₁ : ℕ+) : ℕ) < 2 ^ (dyadicCode n₂ k₂ + 1) := by
      rw [hw₀₁_eq]
      have hn₂_lt := pnat_lt_two_pow_dyadicCode_zero n₂
      omega
    have hcode_eq : dyadicCode n₁ k₁ = dyadicCode n₂ k₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 2 ^ (dyadicCode n₁ k₁ + 1) ≤ 2 ^ dyadicCode n₂ k₂ :=
          Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hlt)
        omega
      · have hle : 2 ^ (dyadicCode n₂ k₂ + 1) ≤ 2 ^ dyadicCode n₁ k₁ :=
          Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hgt)
        omega
    have hpair_eq : (n₁, k₁) = (n₂, k₂) :=
      dyadicCode_injective (a₁ := (n₁, k₁)) (a₂ := (n₂, k₂)) hcode_eq
    have hn_eq : n₁ = n₂ := congrArg Prod.fst hpair_eq
    subst hn_eq
    have hmod_lhs : (((w₀ + w₁ : ℕ+) : ℕ) % 2 ^ dyadicCode n₁ 0) = (n₁ : ℕ) + (w₀ : ℕ) := by
      rw [PNat.add_coe, hw₁_eq]
      obtain ⟨q₁, hq₁⟩ := hdvd₁
      have hrew : (w₀ : ℕ) + ((n₁ : ℕ) + m₁) = ((n₁ : ℕ) + (w₀ : ℕ)) + 2 ^ dyadicCode n₁ 0 * q₁ :=
        by omega
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn₁_w₀_lt]
    have hmod_rhs : (((w₀ + w₁ : ℕ+) : ℕ) % 2 ^ dyadicCode n₁ 0) = (n₁ : ℕ) := by
      rw [hw₀₁_eq]
      obtain ⟨q₂, hq₂⟩ := hdvd₂
      rw [hq₂, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (pnat_lt_two_pow_dyadicCode_zero n₁)]
    have hw₀_pos := w₀.pos
    omega
  · intro n hshift
    obtain ⟨m, hm_shift, hm_fs⟩ :=
      hshift (B := {s : ℕ+ | Hindman.FS (dyadicStream n) s}) ⟨dyadicStream n, fun _ hs ↦ hs⟩
    rw [Set.mem_leftAddPreimageSet_iff] at hm_shift
    exact hm_shift ⟨n, m, hm_fs, rfl⟩

end ShiftNonInvariance

end Set
