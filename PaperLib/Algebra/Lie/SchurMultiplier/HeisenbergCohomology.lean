module

public import PaperLib.Algebra.Lie.CentralExtension.Extension
public import PaperLib.Algebra.Lie.SchurMultiplier.HeisenbergCochain
public import PaperLib.LinearAlgebra.Alternating.Basis
public import TauCeti.Algebra.Lie.Cohomology.LowDegree

import PaperLib.LinearAlgebra.ExteriorAlgebra.SymplecticLefschetz
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
import TauCeti.LinearAlgebra.Alternating.Curry

/-!
# Chevalley–Eilenberg Cohomology of Symplectic Heisenberg Lie Algebras

This module establishes the trivial-coefficient Chevalley–Eilenberg cohomology of the
`(2m + 1)`-dimensional symplectic Heisenberg Lie algebra `LieAlgebra.SymplecticHeisenbergLie K m`
in characteristic `0` (Santharoubane 1983), in prime characteristic `p` (Cairns–Jambor 2008), and
in low degrees `q = 1, 2` over arbitrary commutative rings and fields.

## Main declarations

* `LieAlgebra.SymplecticHeisenbergLie.ker_wedgeSymp_zero_eq_bot`,
  `LieAlgebra.SymplecticHeisenbergLie.ker_wedgeSymp_one_eq_bot`,
  `LieAlgebra.SymplecticHeisenbergLie.ceCohomologyOneEquivAltForm`,
  `LieAlgebra.SymplecticHeisenbergLie.ceCohomologyTwoEquivQuot`,
  `LieAlgebra.SymplecticHeisenbergLie.finrank_ceCohomology_one`,
  `LieAlgebra.SymplecticHeisenbergLie.finrank_ceCohomology_two`: characteristic-free low-degree
  injectivity of the symplectic Lefschetz operator and resulting `H¹`, `H²` descriptions.
* `LieAlgebra.SymplecticHeisenbergLie.ker_wedgeSymp_eq_bot_of_charZero`,
  `LieAlgebra.SymplecticHeisenbergLie.ceCohomologyEquivQuotOfCharZero`,
  `LieAlgebra.SymplecticHeisenbergLie.finrank_ceCohomology_of_charZero`: Hard Lefschetz and
  Santharoubane's theorem in characteristic `0` (`dim H^q(H_m, F) = C(2m, q) - C(2m, q - 2)` for
  `2 ≤ q ≤ m`).
* `LieAlgebra.SymplecticHeisenbergLie.wedgeSympPow_prime_eq_zero`,
  `LieAlgebra.SymplecticHeisenbergLie.ker_wedgeSymp_eq_bot_of_charP_of_lt`,
  `LieAlgebra.SymplecticHeisenbergLie.ker_wedgeSymp_eq_range_wedgeSympPow_of_charP`,
  `LieAlgebra.SymplecticHeisenbergLie.ceCohomologyEquivQuotOfCharPOfLt`,
  `LieAlgebra.SymplecticHeisenbergLie.finrank_ceCohomology_of_charP_of_lt`,
  `LieAlgebra.SymplecticHeisenbergLie.ceCohomologyEquivOfCharPOfGe`: modular Hard Lefschetz
  and Cairns–Jambor's cohomology decomposition in prime characteristic `p`.
* `LieAlgebra.SymplecticHeisenbergLie.twoCocycle_apply_centralGen_eq_zero`,
  `LieAlgebra.SymplecticHeisenbergLie.lieTwoCocycle_apply_centralGen_eq_zero`,
  `LieAlgebra.SymplecticHeisenbergLie.firstCohomologyBasis`,
  `LieAlgebra.SymplecticHeisenbergLie.finrank_firstCohomology`,
  `LieAlgebra.SymplecticHeisenbergLie.lastSympPair`,
  `LieAlgebra.SymplecticHeisenbergLie.secondCohomologyBasis`,
  `LieAlgebra.SymplecticHeisenbergLie.finrank_secondCohomology`,
  `LieAlgebra.SymplecticHeisenbergLie.finrank_secondCohomology_one`: central vanishing of
  `2`-cocycles for `m ≥ 2`, explicit bases, and dimensions of `firstCohomology` and
  `secondCohomology` in all characteristics (including `dim H²(H₁, F) = 2`).

## References

* Tyler J. Evans, Alice Fialowski, Yong Yang, *On the cohomology of restricted Heisenberg Lie
  algebras*, arXiv:2402.14249 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u

open LieAlgebra.TrivialCohomology

namespace LieAlgebra.SymplecticHeisenbergLie

/-! ### Part 1: Symplectic Lefschetz Decomposition, Santharoubane, and Cairns–Jambor -/

section LefschetzDecomposition

variable (K : Type u) [CommRing K] (m : ℕ)

private def pairEquiv : Fin m × Bool ≃ Fin (2 * m) where
  toFun p := ⟨2 * p.1.val + if p.2 then 1 else 0, by cases p.2 <;> simp; omega⟩
  invFun x := (⟨x.val / 2, by omega⟩, x.val % 2 = 1)
  left_inv p := by rcases p with ⟨i, b⟩; cases b <;> ext <;> simp; omega
  right_inv x := by ext; by_cases h : x.val % 2 = 1 <;> simp [h] <;> omega

private def pairSet (i : Fin m) : Finset (Fin (2 * m)) :=
  {pairEquiv m (i, false), pairEquiv m (i, true)}

private lemma card_pairSet (i : Fin m) : (pairSet m i).card = 2 :=
  Finset.card_pair (by intro h; have := (pairEquiv m).injective h; simp at this)

private lemma sympForm_basisFun_of_lt {a c : Fin (2 * m)} (hac : a < c) :
    sympForm (Pi.basisFun K (Fin (2 * m)) a) (Pi.basisFun K (Fin (2 * m)) c) =
      if a.val % 2 = 0 ∧ c.val = a.val + 1 then 1 else 0 := by
  rw [sympForm_def]
  have hlt : a.val < c.val := hac
  have ha := a.isLt; have hc := c.isLt
  have hterm : ∀ i : Fin m,
      Pi.basisFun K (Fin (2 * m)) a ⟨2 * i.val, by omega⟩ *
          Pi.basisFun K (Fin (2 * m)) c ⟨2 * i.val + 1, by omega⟩ -
        Pi.basisFun K (Fin (2 * m)) a ⟨2 * i.val + 1, by omega⟩ *
          Pi.basisFun K (Fin (2 * m)) c ⟨2 * i.val, by omega⟩ =
      if a.val = 2 * i.val ∧ c.val = 2 * i.val + 1 then 1 else 0 := by
    intro i; have := i.isLt
    simp only [Pi.basisFun_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | ring
  simp_rw [hterm]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨a.val / 2, by omega⟩ : Fin m)]
    · exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨by dsimp only; omega, by dsimp only; omega⟩ hn
    · intro i _ hne
      refine ite_eq_right_iff.mpr fun hi ↦ absurd ?_ hne
      ext; change i.val = a.val / 2; omega
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun i _ ↦
      ite_eq_right_iff.mpr fun hi ↦ absurd ⟨by omega, by omega⟩ h

private noncomputable def evalSubset {k : ℕ} (β : AltForm K (2 * m) k)
    (S : Finset (Fin (2 * m))) : K :=
  if h : S.card = k then
    β (fun j ↦ Pi.basisFun K (Fin (2 * m)) (S.orderEmbOfFin h j))
  else 0

private lemma evalSubset_of_card_ne {k : ℕ} (β : AltForm K (2 * m) k)
    {S : Finset (Fin (2 * m))} (h : S.card ≠ k) :
    evalSubset K m β S = 0 := by simp [evalSubset, h]

private lemma evalSubset_eq_of_card {k : ℕ} (β : AltForm K (2 * m) k)
    {S : Finset (Fin (2 * m))} (h : S.card = k) :
    evalSubset K m β S = β (fun j ↦ Pi.basisFun K (Fin (2 * m)) (S.orderEmbOfFin h j)) := by
  simp [evalSubset, h]

private lemma evalSubset_ext {k : ℕ} {β₁ β₂ : AltForm K (2 * m) k}
    (h : ∀ S : Finset (Fin (2 * m)), evalSubset K m β₁ S = evalSubset K m β₂ S) :
    β₁ = β₂ := by
  let b := Pi.basisFun K (Fin (2 * m))
  apply b.ext_alternatingTuple_of_eq
  intro s
  let f : Fin k ↪o Fin (2 * m) := Set.powersetCard.ofFinEmbEquiv.symm s
  let S : Finset (Fin (2 * m)) := Finset.univ.image f
  have hS : S.card = k := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  have hf : (f : Fin k → Fin (2 * m)) = ⇑(S.orderEmbOfFin hS) :=
    Finset.orderEmbOfFin_unique hS (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
      f.strictMono
  have heq := h S
  rw [evalSubset_eq_of_card K m β₁ hS, evalSubset_eq_of_card K m β₂ hS] at heq
  simpa [b, Module.Basis.alternatingTuple_def, Function.comp_def, f, hf] using heq

private lemma exists_evalSubset_eq {k : ℕ} (c : Finset (Fin (2 * m)) → K)
    (hc : ∀ S : Finset (Fin (2 * m)), S.card ≠ k → c S = 0) :
    ∃ β : AltForm K (2 * m) k, ∀ S, evalSubset K m β S = c S := by
  let b := Pi.basisFun K (Fin (2 * m))
  let g : Set.powersetCard (Fin (2 * m)) k → K :=
    fun s ↦ c (Finset.univ.image (Set.powersetCard.ofFinEmbEquiv.symm s))
  refine ⟨(b.alternatingMapCoordEquiv K K k).symm g, fun S ↦ ?_⟩
  by_cases hS : S.card = k
  · rw [evalSubset_eq_of_card K m _ hS]
    let s := Set.powersetCard.ofFinEmbEquiv (S.orderEmbOfFin hS)
    have hval := congrFun ((b.alternatingMapCoordEquiv K K k).apply_symm_apply g) s
    rw [Module.Basis.alternatingMapCoordEquiv_apply, Module.Basis.alternatingTuple_def] at hval
    have himg : Finset.univ.image (S.orderEmbOfFin hS) = S := by
      ext x
      simp
    simpa [b, g, s, Function.comp_def, himg] using hval
  · rw [evalSubset_of_card_ne K m _ hS, hc S hS]

private lemma pairedWedge_one_eq_zero_of_forall_zero {n : ℕ} :
    ∀ {k : ℕ} (α : AltForm K n 1) (γ : AltForm K n k) (v : Fin (1 + k) → (Fin n → K)),
      (∀ j, α ![v j] = 0) →
      AlternatingMap.pairedWedge (LinearMap.mul K K) α γ v = 0
  | 0, α, γ, v, hv => by
    rw [AlternatingMap.pairedWedge_zero_deg_right_apply]
    have h1 : α v = α ![v 0] := congrArg α (funext fun i ↦ by fin_cases i; rfl)
    rw [h1, hv 0, LinearMap.mul_apply', zero_mul]
  | k + 1, α, γ, v, hv => by
    let e : Fin (1 + (k + 1)) ≃ Fin (k + 1 + 1) := finCongr (Nat.add_comm 1 (k + 1))
    let w : Fin (k + 1) → (Fin n → K) := fun j ↦ v (e.symm (Fin.succ j))
    have hdom : ((AlternatingMap.pairedWedge (LinearMap.mul K K) α γ).domDomCongr e).curryLeft
        (v 0) w = AlternatingMap.pairedWedge (LinearMap.mul K K) α γ v := by
      simp only [AlternatingMap.curryLeft_apply_apply, AlternatingMap.domDomCongr_apply]
      congr 1; funext i
      rcases Fin.eq_zero_or_eq_succ (e i) with h0 | ⟨j, hj⟩
      · have hi : i = 0 := by
          have := congrArg e.symm h0; simpa [e] using this
        subst hi; simp [e]
      · dsimp only [Function.comp_apply]; rw [hj, Matrix.cons_val_succ]; simp [w, ← hj]
    rw [← hdom, AlternatingMap.curryLeft_domDomCongr_finCongr, AlternatingMap.domDomCongr_apply,
      AlternatingMap.curryLeft_pairedWedge]
    simp only [add_apply, AlternatingMap.domDomCongr_apply, smul_apply]
    have h1 : AlternatingMap.pairedWedge (LinearMap.mul K K) (α.curryLeft (v 0)) γ
        ((w ∘ finCongr (Nat.add_comm 1 k)) ∘ finCongr (show 0 + (k + 1) = 1 + k by omega)) = 0 := by
      rw [AlternatingMap.pairedWedge_zero_deg_left_apply, LinearMap.mul_apply']
      have h0 : α.curryLeft (v 0) 0 = α ![v 0] :=
        congrArg α (funext fun i ↦ by fin_cases i; rfl)
      rw [h0, hv 0, zero_mul]
    have h2 : AlternatingMap.pairedWedge (LinearMap.mul K K) α (γ.curryLeft (v 0))
        (w ∘ finCongr (Nat.add_comm 1 k)) = 0 :=
      pairedWedge_one_eq_zero_of_forall_zero α (γ.curryLeft (v 0)) _ (fun j ↦ hv _)
    rw [h1, h2, smul_zero, add_zero]

private lemma pairedWedge_one_vecCons_of_tail_zero {n k : ℕ}
    (α : AltForm K n 1) (γ : AltForm K n k) (x : Fin n → K) (w : Fin k → (Fin n → K))
    (hw : ∀ j, α ![w j] = 0) :
    ((AlternatingMap.pairedWedge (LinearMap.mul K K) α γ).domDomCongr
      (finCongr (Nat.add_comm 1 k))) (Matrix.vecCons x w) = α ![x] * γ w := by
  cases k with
  | zero =>
    simp only [AlternatingMap.domDomCongr_apply, AlternatingMap.pairedWedge_zero_deg_right_apply,
      LinearMap.mul_apply']
    congr 1
    · congr 1; funext i; fin_cases i; rfl
    · congr 1; exact Subsingleton.elim _ _
  | succ k =>
    change ((AlternatingMap.pairedWedge (LinearMap.mul K K) α γ).domDomCongr
      (finCongr (Nat.add_comm 1 (k + 1)))).curryLeft x w = _
    rw [AlternatingMap.curryLeft_domDomCongr_finCongr, AlternatingMap.curryLeft_pairedWedge,
      AlternatingMap.domDomCongr_add, AlternatingMap.domDomCongr_finCongr_trans]
    simp only [add_apply, AlternatingMap.domDomCongr_apply, smul_apply]
    have h1 : AlternatingMap.pairedWedge (LinearMap.mul K K) (α.curryLeft x) γ
        (w ∘ finCongr (Nat.zero_add (k + 1))) = α ![x] * γ w := by
      rw [AlternatingMap.pairedWedge_zero_deg_left_apply, LinearMap.mul_apply']
      congr 1
      · exact congrArg α (funext fun i ↦ by fin_cases i; rfl)
      · congr 1; funext i; exact congrArg w (Fin.ext (by simp))
    have h2 : AlternatingMap.pairedWedge (LinearMap.mul K K) α (γ.curryLeft x)
        (w ∘ finCongr (Nat.add_comm 1 k)) = 0 :=
      pairedWedge_one_eq_zero_of_forall_zero K α (γ.curryLeft x) _ (fun j ↦ hw _)
    rw [h1, h2, smul_zero, add_zero]

private lemma orderEmbOfFin_eq_vecCons {α : Type*} [LinearOrder α] {k : ℕ}
    {S T : Finset α} {a : α} (hins : insert a T = S) (ha : ∀ x ∈ T, a < x)
    (hT : T.card = k) (hS : S.card = k + 1) :
    ⇑(S.orderEmbOfFin hS) = Matrix.vecCons a ⇑(T.orderEmbOfFin hT) := by
  symm
  refine Finset.orderEmbOfFin_unique hS (fun j ↦ ?_) (fun i j hij ↦ ?_)
  · cases j using Fin.cases with
    | zero => rw [← hins]; exact Finset.mem_insert_self a T
    | succ j => rw [← hins]; exact Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem T hT j)
  · cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j => exact ha _ (Finset.orderEmbOfFin_mem T hT j)
    | succ i => cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j => exact (T.orderEmbOfFin hT).strictMono (Fin.succ_lt_succ_iff.mp hij)

private lemma curryLeft_wedgeSymp {k : ℕ} (β : AltForm K (2 * m) (k + 1))
    (x : Fin (2 * m) → K) :
    (wedgeSymp K m (k + 1) β).curryLeft x =
      (AlternatingMap.pairedWedge (LinearMap.mul K K)
        ((sympAlt K m).curryLeft x) β).domDomCongr (finCongr (Nat.add_comm 1 (k + 1))) +
        wedgeSymp K m k (β.curryLeft x) := by
  rw [wedgeSymp_def, AlternatingMap.curryLeft_domDomCongr_finCongr,
    AlternatingMap.curryLeft_pairedWedge, AlternatingMap.domDomCongr_add,
    AlternatingMap.domDomCongr_finCongr_trans]
  simp [wedgeSymp_def]

private lemma evalSubset_wedgeSymp_sum_zero {k : ℕ} (β : AltForm K (2 * m) k)
    {S : Finset (Fin (2 * m))} (hS : S.card ≠ k + 2) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ pairSet m i ⊆ S),
        evalSubset K m β (S \ pairSet m i) = 0 := by
  refine Finset.sum_eq_zero fun i hi ↦ evalSubset_of_card_ne K m β ?_
  have hsub := (Finset.mem_filter.mp hi).2
  have hle : 2 ≤ S.card := by simpa [card_pairSet] using Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hsub, card_pairSet]; omega

private lemma evalSubset_wedgeSymp :
    ∀ (k : ℕ) (β : AltForm K (2 * m) k) (S : Finset (Fin (2 * m))),
      evalSubset K m (wedgeSymp K m k β) S =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ pairSet m i ⊆ S),
          evalSubset K m β (S \ pairSet m i) := by
  intro k
  induction k with
  | zero =>
    intro β S
    by_cases hS : S.card = 2
    · rw [evalSubset_eq_of_card K m _ hS]
      let f := S.orderEmbOfFin hS
      have h01 : f 0 < f 1 := f.strictMono (by decide : (0 : Fin 2) < 1)
      have h01' : (f 0).val < (f 1).val := h01
      have hS_eq : S = {f 0, f 1} := (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.orderEmbOfFin_mem S hS 0
        · exact Finset.mem_singleton.mp hx ▸ Finset.orderEmbOfFin_mem S hS 1)
        (by rw [Finset.card_pair h01.ne, hS])).symm
      have hval : wedgeSymp K m 0 β (fun j ↦ Pi.basisFun K (Fin (2 * m)) (f j)) =
          sympForm (Pi.basisFun K (Fin (2 * m)) (f 0)) (Pi.basisFun K (Fin (2 * m)) (f 1)) *
            β ![] := by
        rw [wedgeSymp_def, AlternatingMap.domDomCongr_apply,
          AlternatingMap.pairedWedge_zero_deg_right_apply, LinearMap.mul_apply', sympAlt_apply]
        congr 1; congr 1; exact Subsingleton.elim _ _
      rw [hval, sympForm_basisFun_of_lt K m h01]
      split_ifs with hp
      · let i₀ : Fin m := ⟨(f 0).val / 2, by omega⟩
        have hpair : pairSet m i₀ = S := by
          rw [hS_eq]; ext x
          simp only [pairSet, pairEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
            add_zero, i₀, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [Finset.sum_eq_single i₀]
        · rw [← hpair, Finset.sdiff_self, evalSubset_eq_of_card K m β Finset.card_empty, one_mul]
          congr 1; exact Subsingleton.elim _ _
        · intro i hi hne
          have heq : pairSet m i = pairSet m i₀ :=
            (Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hi).2
              (by rw [card_pairSet, hS])).trans hpair.symm
          have hm : pairEquiv m (i, false) ∈ pairSet m i₀ :=
            heq ▸ Finset.mem_insert_self _ _
          simp only [pairSet, pairEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
            add_zero, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm
          exfalso; apply hne; ext; omega
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hpair.le⟩) hnot
      · rw [zero_mul]; symm
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have heq := Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hi).2
          (by rw [card_pairSet, hS])
        have hm0 : f 0 ∈ pairSet m i := heq ▸ Finset.orderEmbOfFin_mem S hS 0
        have hm1 : f 1 ∈ pairSet m i := heq ▸ Finset.orderEmbOfFin_mem S hS 1
        simp only [pairSet, pairEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
          add_zero, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm0 hm1
        exfalso; exact hp ⟨by omega, by omega⟩
    · rw [evalSubset_of_card_ne K m _ hS, evalSubset_wedgeSymp_sum_zero K m β hS]
  | succ k ih =>
    intro β S
    by_cases hS : S.card = k + 3
    · rw [evalSubset_eq_of_card K m _ hS]
      let f := S.orderEmbOfFin hS
      let a : Fin (2 * m) := f 0
      have haS : a ∈ S := Finset.orderEmbOfFin_mem S hS 0
      let S' := S.erase a
      have hS' : S'.card = k + 2 := by rw [Finset.card_erase_of_mem haS, hS]; rfl
      have ha_lt : ∀ x ∈ S', a < x := fun x hx ↦ by
        obtain ⟨j, rfl⟩ : x ∈ Set.range f := by
          rw [Finset.range_orderEmbOfFin S hS]; exact Finset.mem_of_mem_erase hx
        exact f.strictMono (Fin.pos_of_ne_zero fun h ↦ (Finset.mem_erase.mp hx).1 (congrArg f h))
      have hfv := orderEmbOfFin_eq_vecCons (Finset.insert_erase haS) ha_lt hS' hS
      have hvec : (fun j ↦ Pi.basisFun K (Fin (2 * m)) (f j)) =
          Matrix.vecCons (Pi.basisFun K (Fin (2 * m)) a)
            (fun j ↦ Pi.basisFun K (Fin (2 * m)) (S'.orderEmbOfFin hS' j)) := by
        funext j; rw [hfv]; cases j using Fin.cases <;> rfl
      rw [hvec]
      change (wedgeSymp K m (k + 1) β).curryLeft (Pi.basisFun K (Fin (2 * m)) a)
        (fun j ↦ Pi.basisFun K (Fin (2 * m)) (S'.orderEmbOfFin hS' j)) = _
      rw [curryLeft_wedgeSymp, add_apply]
      have hterm2 :
          wedgeSymp K m k (β.curryLeft (Pi.basisFun K (Fin (2 * m)) a))
            (fun j ↦ Pi.basisFun K (Fin (2 * m)) (S'.orderEmbOfFin hS' j)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ pairSet m i ⊆ S'),
            evalSubset K m β (S \ pairSet m i) := by
        rw [← evalSubset_eq_of_card K m _ hS', ih]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hsub' := (Finset.mem_filter.mp hi).2
        have ha_not : a ∉ pairSet m i := fun hm ↦ (Finset.mem_erase.mp (hsub' hm)).1 rfl
        have hT : (S' \ pairSet m i).card = k := by
          rw [Finset.card_sdiff_of_subset hsub', hS', card_pairSet]; omega
        have hU_eq : insert a (S' \ pairSet m i) = S \ pairSet m i := by
          ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, S', Finset.mem_erase]
          by_cases hxa : x = a <;> simp [hxa, haS, ha_not]
        have hU : (S \ pairSet m i).card = k + 1 := by
          rw [Finset.card_sdiff_of_subset (hsub'.trans (Finset.erase_subset a S)), hS,
            card_pairSet]; omega
        rw [evalSubset_eq_of_card K m _ hT, evalSubset_eq_of_card K m _ hU]
        have hord := orderEmbOfFin_eq_vecCons hU_eq
          (fun x hx ↦ ha_lt x (Finset.mem_sdiff.mp hx).1) hT hU
        change β (Matrix.vecCons (Pi.basisFun K (Fin (2 * m)) a) _) = _
        congr 1; funext j; rw [hord]; cases j using Fin.cases <;> rfl
      rw [hterm2]
      by_cases hpair : ∃ h : a.val + 1 < 2 * m, a.val % 2 = 0 ∧ (⟨a.val + 1, h⟩ : Fin (2 * m)) ∈ S'
      · obtain ⟨ha1, hmod, ha'S'⟩ := hpair
        let a' : Fin (2 * m) := ⟨a.val + 1, ha1⟩
        let i₀ : Fin m := ⟨a.val / 2, by omega⟩
        have ha'_lt : ∀ x ∈ S'.erase a', a' < x := fun x hx ↦ by
          have h1 : a.val < x.val := ha_lt x (Finset.mem_of_mem_erase hx)
          have h2 : x.val ≠ a.val + 1 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
          change a.val + 1 < x.val; omega
        have hS'' : (S'.erase a').card = k + 1 := by rw [Finset.card_erase_of_mem ha'S', hS']; rfl
        have hvec' : (fun j ↦ Pi.basisFun K (Fin (2 * m)) (S'.orderEmbOfFin hS' j)) =
            Matrix.vecCons (Pi.basisFun K (Fin (2 * m)) a')
              (fun j ↦ Pi.basisFun K (Fin (2 * m)) ((S'.erase a').orderEmbOfFin hS'' j)) := by
          have hord := orderEmbOfFin_eq_vecCons (Finset.insert_erase ha'S') ha'_lt hS'' hS'
          funext j; rw [hord]; cases j using Fin.cases <;> rfl
        have hterm1 :
            ((AlternatingMap.pairedWedge (LinearMap.mul K K)
              ((sympAlt K m).curryLeft (Pi.basisFun K (Fin (2 * m)) a)) β).domDomCongr
                (finCongr (Nat.add_comm 1 (k + 1))))
              (fun j ↦ Pi.basisFun K (Fin (2 * m)) (S'.orderEmbOfFin hS' j)) =
            evalSubset K m β (S \ pairSet m i₀) := by
          rw [hvec', pairedWedge_one_vecCons_of_tail_zero]
          · have hcur_a' : ((sympAlt K m).curryLeft (Pi.basisFun K (Fin (2 * m)) a))
                ![Pi.basisFun K (Fin (2 * m)) a'] = 1 := by
              rw [AlternatingMap.curryLeft_apply_apply, sympAlt_apply]
              have hv : Matrix.vecCons (Pi.basisFun K (Fin (2 * m)) a)
                  ![Pi.basisFun K (Fin (2 * m)) a'] =
                  ![Pi.basisFun K (Fin (2 * m)) a, Pi.basisFun K (Fin (2 * m)) a'] := by
                funext i; fin_cases i <;> rfl
              rw [hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
                sympForm_basisFun_of_lt K m (by change a.val < a.val + 1; omega)]
              exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hmod, rfl⟩ hn
            have hsdiff : S'.erase a' = S \ pairSet m i₀ := by
              ext x
              simp only [S', pairSet, pairEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
                add_zero, i₀, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert,
                Finset.mem_singleton, ne_eq, Fin.ext_iff, a']
              by_cases hxS : x ∈ S <;> simp [hxS]
              have := a.isLt; have := x.isLt; omega
            rw [hcur_a', one_mul, ← evalSubset_eq_of_card K m β hS'', hsdiff]
          · intro j
            have hx_gt : a' < (S'.erase a').orderEmbOfFin hS'' j :=
              ha'_lt _ (Finset.orderEmbOfFin_mem _ hS'' j)
            rw [AlternatingMap.curryLeft_apply_apply, sympAlt_apply]
            have hv : Matrix.vecCons (Pi.basisFun K (Fin (2 * m)) a)
                ![Pi.basisFun K (Fin (2 * m)) ((S'.erase a').orderEmbOfFin hS'' j)] =
                ![Pi.basisFun K (Fin (2 * m)) a,
                  Pi.basisFun K (Fin (2 * m)) ((S'.erase a').orderEmbOfFin hS'' j)] := by
              funext i; fin_cases i <;> rfl
            rw [hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
              sympForm_basisFun_of_lt K m (lt_trans (by change a.val < a.val + 1; omega) hx_gt)]
            refine ite_eq_right_iff.mpr fun hcond ↦ ?_
            have : a.val + 1 < ((S'.erase a').orderEmbOfFin hS'' j).val := hx_gt
            omega
        have hfilt : Finset.univ.filter (fun i : Fin m ↦ pairSet m i ⊆ S) =
            insert i₀ (Finset.univ.filter (fun i : Fin m ↦ pairSet m i ⊆ S')) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hsub
            by_cases hi : i = i₀
            · exact Or.inl hi
            · refine Or.inr fun x hx ↦ Finset.mem_erase.mpr ⟨?_, hsub hx⟩
              rintro rfl
              simp only [pairSet, pairEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
                add_zero, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx
              apply hi; ext; change i.val = a.val / 2; omega
          · rintro (rfl | hsub')
            · intro x hx
              simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hx
              have hp0 : pairEquiv m (i₀, false) = a :=
                Fin.ext (by simp [pairEquiv, i₀]; omega)
              have hp1 : pairEquiv m (i₀, true) = a' :=
                Fin.ext (by simp [pairEquiv, i₀, a']; omega)
              rcases hx with rfl | rfl
              · rw [hp0]; exact haS
              · rw [hp1]; exact Finset.mem_of_mem_erase ha'S'
            · exact hsub'.trans (Finset.erase_subset a S)
        have hi₀_not : i₀ ∉ Finset.univ.filter (fun i : Fin m ↦ pairSet m i ⊆ S') := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro hsub
          have ha_mem : a ∈ pairSet m i₀ := by
            simp only [pairSet, pairEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
              add_zero, i₀, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            left; omega
          exact (Finset.mem_erase.mp (hsub ha_mem)).1 rfl
        rw [hterm1, hfilt, Finset.sum_insert hi₀_not]
      · have hterm1 :
            ((AlternatingMap.pairedWedge (LinearMap.mul K K)
              ((sympAlt K m).curryLeft (Pi.basisFun K (Fin (2 * m)) a)) β).domDomCongr
                (finCongr (Nat.add_comm 1 (k + 1))))
              (fun j ↦ Pi.basisFun K (Fin (2 * m)) (S'.orderEmbOfFin hS' j)) = 0 := by
          rw [AlternatingMap.domDomCongr_apply]
          refine pairedWedge_one_eq_zero_of_forall_zero K _ β _ fun j ↦ ?_
          have hxS' := Finset.orderEmbOfFin_mem S' hS' (finCongr (Nat.add_comm 1 (k + 1)) j)
          rw [AlternatingMap.curryLeft_apply_apply, sympAlt_apply]
          have hv : Matrix.vecCons (Pi.basisFun K (Fin (2 * m)) a)
              ![((fun j ↦ Pi.basisFun K (Fin (2 * m)) (S'.orderEmbOfFin hS' j)) ∘
                finCongr (Nat.add_comm 1 (k + 1))) j] =
              ![Pi.basisFun K (Fin (2 * m)) a,
                Pi.basisFun K (Fin (2 * m))
                  (S'.orderEmbOfFin hS' (finCongr (Nat.add_comm 1 (k + 1)) j))] := by
            funext i; fin_cases i <;> rfl
          rw [hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
            sympForm_basisFun_of_lt K m (ha_lt _ hxS')]
          refine ite_eq_right_iff.mpr fun ⟨heven, hnext⟩ ↦ ?_
          have ha1 : a.val + 1 < 2 * m := by
            have := (S'.orderEmbOfFin hS' (finCongr (Nat.add_comm 1 (k + 1)) j)).isLt; omega
          exfalso
          apply hpair ⟨ha1, heven, ?_⟩
          convert hxS' using 1
          exact Fin.ext hnext.symm
        have hfilt : Finset.univ.filter (fun i : Fin m ↦ pairSet m i ⊆ S) =
            Finset.univ.filter (fun i : Fin m ↦ pairSet m i ⊆ S') := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun hsub x hx ↦ Finset.mem_erase.mpr ⟨?_, hsub hx⟩,
            fun hsub ↦ hsub.trans (Finset.erase_subset a S)⟩
          rintro rfl
          simp only [pairSet, pairEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
            add_zero, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx
          have := i.isLt
          rcases hx with hev | hodd
          · have ha1 : a.val + 1 < 2 * m := by omega
            have hm : (⟨a.val + 1, ha1⟩ : Fin (2 * m)) ∈ pairSet m i := by
              simp only [pairSet, pairEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
                add_zero, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; right; omega
            exact hpair ⟨ha1, by omega, Finset.mem_erase.mpr
              ⟨by intro h; have := congrArg Fin.val h; dsimp only at this; omega, hsub hm⟩⟩
          · have hm : pairEquiv m (i, false) ∈ S := hsub (Finset.mem_insert_self _ _)
            have hne : pairEquiv m (i, false) ≠ a := by
              intro h; have := congrArg Fin.val h; simp only [pairEquiv, Equiv.coe_fn_mk,
                Bool.false_eq_true, ↓reduceIte, add_zero] at this; omega
            have hlt : a.val < (pairEquiv m (i, false)).val :=
                ha_lt _ (Finset.mem_erase.mpr ⟨hne, hm⟩)
            simp only [pairEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, add_zero] at hlt
            omega
        rw [hterm1, zero_add, hfilt]
    · rw [evalSubset_of_card_ne K m _ hS, evalSubset_wedgeSymp_sum_zero K m β hS]

/-! #### Singleton-pattern slicing into graded Boolean algebras -/

private def patternOf (S : Finset (Fin (2 * m))) : Fin m → Option Bool := fun i ↦
  if pairEquiv m (i, false) ∈ S ∧ pairEquiv m (i, true) ∉ S then some false
  else if pairEquiv m (i, false) ∉ S ∧ pairEquiv m (i, true) ∈ S then some true
  else none

private def freeIdx (π : Fin m → Option Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ π i = none)

private def buildPred (π : Fin m → Option Bool) (J : Finset (Fin (freeIdx m π).card))
    (p : Fin m × Bool) : Prop :=
  match π p.1 with
  | some b => p.2 = b
  | none => ∃ j ∈ J, (freeIdx m π).orderEmbOfFin rfl j = p.1

private instance instDecidableBuildPred (π : Fin m → Option Bool)
    (J : Finset (Fin (freeIdx m π).card)) :
    DecidablePred (buildPred m π J) := by
  intro p; unfold buildPred; cases π p.1 <;> infer_instance

private def buildSet (π : Fin m → Option Bool) (J : Finset (Fin (freeIdx m π).card)) :
    Finset (Fin (2 * m)) :=
  (Finset.univ.filter (buildPred m π J)).map (pairEquiv m).toEmbedding

private lemma mem_buildSet_iff (π : Fin m → Option Bool)
    (J : Finset (Fin (freeIdx m π).card)) (p : Fin m × Bool) :
    pairEquiv m p ∈ buildSet m π J ↔ buildPred m π J p := by
  simp [buildSet]

private lemma pairSet_subset_buildSet_iff (π : Fin m → Option Bool)
    (J : Finset (Fin (freeIdx m π).card)) (i : Fin m) :
    pairSet m i ⊆ buildSet m π J ↔ ∃ j ∈ J, (freeIdx m π).orderEmbOfFin rfl j = i := by
  simp only [pairSet, Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_buildSet_iff,
    buildPred]
  cases hπ : π i with
  | none => simp
  | some b =>
    cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, and_false, false_and,
      false_iff, not_exists, not_and] <;>
    · intro j _ hj
      have := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (freeIdx m π) rfl j)).2
      rw [hj, hπ] at this; cases this

private lemma buildSet_sdiff_pairSet (π : Fin m → Option Bool)
    (J : Finset (Fin (freeIdx m π).card)) {j : Fin (freeIdx m π).card} :
    buildSet m π J \ pairSet m ((freeIdx m π).orderEmbOfFin rfl j) =
      buildSet m π (J.erase j) := by
  ext x
  obtain ⟨p, rfl⟩ := (pairEquiv m).surjective x
  simp only [Finset.mem_sdiff, mem_buildSet_iff, pairSet, Finset.mem_insert, Finset.mem_singleton,
    (pairEquiv m).injective.eq_iff, buildPred]
  have hnot : ¬(p = ((freeIdx m π).orderEmbOfFin rfl j, false) ∨
      p = ((freeIdx m π).orderEmbOfFin rfl j, true)) ↔
      p.1 ≠ (freeIdx m π).orderEmbOfFin rfl j := by
    rcases p with ⟨i, b⟩; cases b <;> simp
  rw [hnot]
  cases hπ : π p.1 with
  | none =>
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨⟨j', hj', heq⟩, hne⟩; exact ⟨j', ⟨fun h ↦ hne (heq ▸ congrArg _ h), hj'⟩, heq⟩
    · rintro ⟨j', ⟨hne, hj'⟩, heq⟩
      exact ⟨⟨j', hj', heq⟩,
        fun h ↦ hne (((freeIdx m π).orderEmbOfFin rfl).injective (heq.trans h))⟩
  | some b =>
    have hne : p.1 ≠ (freeIdx m π).orderEmbOfFin rfl j := fun h ↦ by
      have := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (freeIdx m π) rfl j)).2
      rw [← h, hπ] at this; cases this
    simp [hne]

private lemma card_buildSet (π : Fin m → Option Bool) (J : Finset (Fin (freeIdx m π).card)) :
    (buildSet m π J).card = (m - (freeIdx m π).card) + 2 * J.card := by
  rw [buildSet, Finset.card_map,
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ i : Fin m,
      ((Finset.univ.filter (buildPred m π J)).filter fun p ↦ p.1 = i).card =
        if π i = none then (if ∃ j ∈ J, (freeIdx m π).orderEmbOfFin rfl j = i then 2 else 0)
        else 1 := by
    intro i
    have heq : ((Finset.univ.filter (buildPred m π J)).filter fun p ↦ p.1 = i) =
        (Finset.univ.filter fun b : Bool ↦ buildPred m π J (i, b)).map
          ⟨fun b ↦ (i, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨i', b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun ⟨h, rfl⟩ ↦ ⟨b, h, rfl⟩,
        fun ⟨_, h, ha⟩ ↦ by rcases Prod.mk.inj ha with ⟨rfl, rfl⟩; exact ⟨h, rfl⟩⟩
    rw [heq, Finset.card_map]
    cases hπ : π i with
    | none =>
      simp only [↓reduceIte, buildPred, hπ]
      split_ifs with hJ <;> simp [hJ]
    | some b =>
      simp only [reduceCtorEq, ↓reduceIte, buildPred, hπ]
      cases b <;> decide
  simp_rw [hfib]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ π i = none)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ π i = none),
      (if π i = none then (if ∃ j ∈ J, (freeIdx m π).orderEmbOfFin rfl j = i then 2 else 0)
        else 1) = 2 * J.card := by
    rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun hn ↦
        absurd (Finset.mem_filter.mp hi).2 hn,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have himg : (freeIdx m π).filter (fun i ↦ ∃ j ∈ J, (freeIdx m π).orderEmbOfFin rfl j = i) =
        J.image ((freeIdx m π).orderEmbOfFin rfl) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨_, h⟩ ↦ h,
        fun ⟨j, hj, hji⟩ ↦ ⟨hji ▸ Finset.orderEmbOfFin_mem _ rfl j, j, hj, hji⟩⟩
    change ((freeIdx m π).filter _).card * 2 = _
    rw [himg, Finset.card_image_of_injective _ ((freeIdx m π).orderEmbOfFin rfl).injective,
      mul_comm]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬π i = none),
      (if π i = none then (if ∃ j ∈ J, (freeIdx m π).orderEmbOfFin rfl j = i then 2 else 0)
        else 1) = m - (freeIdx m π).card := by
    rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun hp ↦
        absurd hp (Finset.mem_filter.mp hi).2,
      Finset.sum_const, smul_eq_mul, mul_one]
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i ↦ π i = none)
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    change _ = m - (Finset.univ.filter fun i : Fin m ↦ π i = none).card; omega
  rw [h1, h2, add_comm]

private lemma exists_buildSet_eq (S : Finset (Fin (2 * m))) :
    ∃ J : Finset (Fin (freeIdx m (patternOf m S)).card),
      buildSet m (patternOf m S) J = S := by
  let π := patternOf m S
  refine ⟨Finset.univ.filter fun j ↦ pairSet m ((freeIdx m π).orderEmbOfFin rfl j) ⊆ S, ?_⟩
  ext x
  obtain ⟨⟨i, b⟩, rfl⟩ := (pairEquiv m).surjective x
  rw [mem_buildSet_iff, buildPred]
  dsimp only [π, patternOf]
  split_ifs with h1 h2
  · cases b <;> simp [h1.1, h1.2]
  · cases b <;> simp [h2.1, h2.2]
  · have hboth : pairEquiv m (i, false) ∈ S ↔ pairEquiv m (i, true) ∈ S := by tauto
    have hi : i ∈ freeIdx m π :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [π, patternOf, h1, h2]⟩
    constructor
    · rintro ⟨j, hj, heq⟩
      have hsub : pairSet m i ⊆ S := heq ▸ (Finset.mem_filter.mp hj).2
      cases b
      · exact hsub (Finset.mem_insert_self _ _)
      · exact hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · intro hxS
      obtain ⟨j, hj⟩ : i ∈ Set.range ((freeIdx m π).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hi
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj⟩
      rw [hj, pairSet, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      cases b <;> [exact ⟨hxS, hboth.mp hxS⟩; exact ⟨hboth.mpr hxS, hxS⟩]

private lemma patternOf_buildSet (π : Fin m → Option Bool)
    (J : Finset (Fin (freeIdx m π).card)) :
    patternOf m (buildSet m π J) = π := by
  funext i
  dsimp only [patternOf]
  have hf : pairEquiv m (i, false) ∈ buildSet m π J ↔ buildPred m π J (i, false) :=
    mem_buildSet_iff m π J (i, false)
  have ht : pairEquiv m (i, true) ∈ buildSet m π J ↔ buildPred m π J (i, true) :=
    mem_buildSet_iff m π J (i, true)
  cases hπ : π i with
  | none =>
    simp only [buildPred, hπ] at hf ht
    split_ifs with h1 h2
    · exact absurd (hf.mp h1.1) fun h ↦ h1.2 (ht.mpr h)
    · exact absurd (ht.mp h2.2) fun h ↦ h2.1 (hf.mpr h)
    · rfl
  | some b =>
    simp only [buildPred, hπ] at hf ht
    cases b <;> split_ifs <;> simp_all

private lemma buildSet_injective (π : Fin m → Option Bool) :
    Function.Injective (buildSet m π) := by
  intro J₁ J₂ h
  ext j
  have hi : pairSet m ((freeIdx m π).orderEmbOfFin rfl j) ⊆ buildSet m π J₁ ↔
      pairSet m ((freeIdx m π).orderEmbOfFin rfl j) ⊆ buildSet m π J₂ := by rw [h]
  rw [pairSet_subset_buildSet_iff, pairSet_subset_buildSet_iff] at hi
  simpa [((freeIdx m π).orderEmbOfFin rfl).injective.eq_iff] using hi

private noncomputable def slice (π : Fin m → Option Bool) {k : ℕ}
    (β : AltForm K (2 * m) k) : LinearAlgebra.SymplecticLefschetz.BooleanAlg K (freeIdx m π).card :=
  fun J ↦ evalSubset K m β (buildSet m π J)

private lemma slice_wedgeSymp (π : Fin m → Option Bool) {k : ℕ} (β : AltForm K (2 * m) k) :
    slice K m π (wedgeSymp K m k β) =
      LinearAlgebra.SymplecticLefschetz.lefschetzOp K (freeIdx m π).card (slice K m π β) := by
  funext J
  simp only [slice, LinearAlgebra.SymplecticLefschetz.lefschetzOp_apply, evalSubset_wedgeSymp]
  refine (Finset.sum_nbij ((freeIdx m π).orderEmbOfFin rfl)
    (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (pairSet_subset_buildSet_iff m π J _).mpr ⟨j, hj, rfl⟩⟩)
    (fun _ _ _ _ h ↦ ((freeIdx m π).orderEmbOfFin rfl).injective h)
    (fun i hi ↦ (pairSet_subset_buildSet_iff m π J i).mp (Finset.mem_filter.mp hi).2)
    (fun j _ ↦ by rw [buildSet_sdiff_pairSet])).symm

private lemma slice_wedgeSympPow (π : Fin m → Option Bool) (t k : ℕ) (β : AltForm K (2 * m) k) :
    slice K m π (wedgeSympPow K m t k β) =
      (LinearAlgebra.SymplecticLefschetz.lefschetzOp K (freeIdx m π).card ^ t)
        (slice K m π β) := by
  induction t with
  | zero => rw [wedgeSympPow_zero, pow_zero]; rfl
  | succ t ih =>
    rw [wedgeSympPow_succ, slice_wedgeSymp, ih, pow_succ', mul_apply_eq_comp]

private lemma slice_mem_degSubmodule (π : Fin m → Option Bool) {k d : ℕ}
    (hk : (m - (freeIdx m π).card) + 2 * d = k) (β : AltForm K (2 * m) k) :
    slice K m π β ∈ LinearAlgebra.SymplecticLefschetz.degSubmodule K (freeIdx m π).card d :=
  LinearAlgebra.SymplecticLefschetz.mem_degSubmodule.mpr fun J hJ ↦
    evalSubset_of_card_ne K m β (by rw [card_buildSet]; omega)

private lemma slice_eq_zero_of_parity (π : Fin m → Option Bool) {k : ℕ}
    (hno : ∀ d : ℕ, (m - (freeIdx m π).card) + 2 * d ≠ k) (β : AltForm K (2 * m) k) :
    slice K m π β = 0 :=
  funext fun J ↦ evalSubset_of_card_ne K m β (by rw [card_buildSet]; exact hno J.card)

private lemma eq_zero_of_slice_eq_zero {k : ℕ} {β : AltForm K (2 * m) k}
    (h : ∀ π : Fin m → Option Bool, slice K m π β = 0) :
    β = 0 := by
  apply evalSubset_ext K m
  intro S
  obtain ⟨J, hJ⟩ := exists_buildSet_eq m S
  rw [← hJ]
  simpa [slice, evalSubset] using congrFun (h (patternOf m S)) J

private lemma exists_of_slices {k : ℕ}
    (g : ∀ π : Fin m → Option Bool,
      LinearAlgebra.SymplecticLefschetz.BooleanAlg K (freeIdx m π).card)
    (hdeg : ∀ π J, (m - (freeIdx m π).card) + 2 * J.card ≠ k → g π J = 0) :
    ∃ β : AltForm K (2 * m) k, ∀ π, slice K m π β = g π := by
  classical
  obtain ⟨β, hβ⟩ := exists_evalSubset_eq K m
    (fun S ↦ g (patternOf m S) (exists_buildSet_eq m S).choose)
    (fun S hS ↦ hdeg _ _ (by rw [← card_buildSet, (exists_buildSet_eq m S).choose_spec]; exact hS))
  have haux : ∀ (π' π : Fin m → Option Bool) (J' : Finset (Fin (freeIdx m π').card))
      (J : Finset (Fin (freeIdx m π).card)),
      π' = π → buildSet m π' J' = buildSet m π J → g π' J' = g π J := by
    rintro π _ J' J rfl hJ'
    rw [buildSet_injective m π hJ']
  refine ⟨β, fun π ↦ funext fun J ↦ ?_⟩
  simp only [slice, hβ]
  exact haux _ π _ J (patternOf_buildSet m π J) (exists_buildSet_eq m (buildSet m π J)).choose_spec

private def prodBotEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] {S : Submodule K M₂} (hS : S = ⊥) :
    (M₁ × S) ≃ₗ[K] M₁ where
  toFun p := p.1
  invFun x := (x, 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by
    rcases p with ⟨x, ⟨y, hy⟩⟩
    rw [hS] at hy
    have hy0 : y = 0 := (Submodule.mem_bot K).mp hy
    subst hy0; rfl
  right_inv _ := rfl

private lemma finrank_quot_range_wedgeSymp {F : Type u} [Field F] {k : ℕ}
    (hker : LinearMap.ker (wedgeSymp F m k) = ⊥) :
    Module.finrank F (AltForm F (2 * m) (k + 2) ⧸ LinearMap.range (wedgeSymp F m k)) =
      (2 * m).choose (k + 2) - (2 * m).choose k := by
  have hfin := Submodule.finrank_quotient_add_finrank (LinearMap.range (wedgeSymp F m k))
  have hrk : Module.finrank F (LinearMap.range (wedgeSymp F m k)) =
      Module.finrank F (AltForm F (2 * m) k) :=
    (LinearEquiv.ofInjective (wedgeSymp F m k) (LinearMap.ker_eq_bot.mp hker)).finrank_eq.symm
  have hdim1 : Module.finrank F (AltForm F (2 * m) (k + 2)) = (2 * m).choose (k + 2) := by
    rw [AlternatingMap.finrank_eq_choose (R := F) (M := Fin (2 * m) → F), Module.finrank_pi,
      Fintype.card_fin]
  have hdim2 : Module.finrank F (AltForm F (2 * m) k) = (2 * m).choose k := by
    rw [AlternatingMap.finrank_eq_choose (R := F) (M := Fin (2 * m) → F), Module.finrank_pi,
      Fintype.card_fin]
  omega

/-! #### Characteristic-free low-degree kernels (`k = 0, 1`) -/

/-- Over any commutative ring `K` and `1 ≤ m`, wedging degree-`0` forms with `sympAlt K m` is
injective. -/
theorem ker_wedgeSymp_zero_eq_bot (hm : 1 ≤ m) :
    LinearMap.ker (wedgeSymp K m 0) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro β hβ
  have hval := congrArg (fun f ↦ evalSubset K m f (pairSet m ⟨0, hm⟩)) hβ
  rw [evalSubset_wedgeSymp] at hval
  have hfilt : Finset.univ.filter (fun i : Fin m ↦ pairSet m i ⊆ pairSet m ⟨0, hm⟩) =
      {⟨0, hm⟩} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hsub ↦ ?_, fun h ↦ h ▸ Finset.Subset.refl _⟩
    have hm0 := hsub (Finset.mem_insert_self _ _)
    simp only [pairSet, pairEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, add_zero,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm0
    ext; change i.val = 0; omega
  rw [hfilt, Finset.sum_singleton, Finset.sdiff_self,
    evalSubset_eq_of_card K m β Finset.card_empty] at hval
  have h0 : evalSubset K m (0 : AltForm K (2 * m) 2) (pairSet m ⟨0, hm⟩) = 0 := by
    simp [evalSubset]
  rw [h0] at hval
  ext v
  have hv : v = (fun j ↦ Pi.basisFun K (Fin (2 * m))
      ((∅ : Finset (Fin (2 * m))).orderEmbOfFin Finset.card_empty j)) := Subsingleton.elim _ _
  rw [hv, hval]; rfl

/-- Over any commutative ring `K` and `2 ≤ m`, wedging `1`-forms with `sympAlt K m` is injective. -/
theorem ker_wedgeSymp_one_eq_bot (hm : 2 ≤ m) :
    LinearMap.ker (wedgeSymp K m 1) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro β hβ
  apply evalSubset_ext K m
  intro S
  by_cases hS : S.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
    let i : Fin m := if a.val / 2 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hi_ne : a.val / 2 ≠ i.val := by dsimp [i]; split_ifs <;> simp <;> omega
    have ha_not : a ∉ pairSet m i := by
      simp only [pairSet, pairEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, add_zero,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    let T : Finset (Fin (2 * m)) := insert a (pairSet m i)
    have hval := congrArg (fun f ↦ evalSubset K m f T) hβ
    rw [evalSubset_wedgeSymp] at hval
    have hfilt : Finset.univ.filter (fun j : Fin m ↦ pairSet m j ⊆ T) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hsub ↦ ?_, fun h ↦ h ▸ Finset.subset_insert _ _⟩
      have h0 := hsub (Finset.mem_insert_self _ _)
      have h1 := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [T, pairSet, pairEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, add_zero,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h0 h1
      ext; omega
    have hsdiff : T \ pairSet m i = {a} := by
      ext x; simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hxn⟩ ↦ hx.resolve_right hxn, fun hx ↦ ⟨Or.inl hx, hx ▸ ha_not⟩⟩
    rw [hfilt, Finset.sum_singleton, hsdiff] at hval
    simpa [evalSubset] using hval
  · rw [evalSubset_of_card_ne K m β hS, evalSubset_of_card_ne K m 0 hS]

/-- For `1 ≤ m` over any commutative ring `K`, `ceCohomology K m 1 ≃ₗ[K] AltForm K (2 * m) 1`. -/
noncomputable def ceCohomologyOneEquivAltForm (hm : 1 ≤ m) :
    ceCohomology K m 1 ≃ₗ[K] AltForm K (2 * m) 1 :=
  (ceCohomologyOneEquiv K m).trans (prodBotEquiv K (ker_wedgeSymp_zero_eq_bot K m hm))

/-- `ceCohomologyOneEquivAltForm` restricts a `1`-cocycle to `Fin (2 * m) → K`. -/
@[simp]
theorem ceCohomologyOneEquivAltForm_mk (hm : 1 ≤ m)
    (φ : LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) 1)) :
    ceCohomologyOneEquivAltForm K m hm (ceCohomologyMk K m 1 φ) =
      φ.val.compLinearMap (vecIncl K m) := by
  rw [ceCohomologyOneEquivAltForm, LinearEquiv.trans_apply]
  exact ceCohomologyOneEquiv_mk_fst K m φ

/-- For `2 ≤ m` over any commutative ring `K`,
`ceCohomology K m 2 ≃ₗ[K] AltForm K (2 * m) 2 ⧸ LinearMap.range (wedgeSymp K m 0)`. -/
noncomputable def ceCohomologyTwoEquivQuot (hm : 2 ≤ m) :
    ceCohomology K m 2 ≃ₗ[K]
      AltForm K (2 * m) 2 ⧸ LinearMap.range (wedgeSymp K m 0) :=
  (ceCohomologySuccSuccEquiv K m 0).trans (prodBotEquiv K (ker_wedgeSymp_one_eq_bot K m hm))

/-- `ceCohomologyTwoEquivQuot` sends a `2`-cocycle to its restriction modulo `sympAlt K m`. -/
@[simp]
theorem ceCohomologyTwoEquivQuot_mk (hm : 2 ≤ m)
    (φ : LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) 2)) :
    ceCohomologyTwoEquivQuot K m hm (ceCohomologyMk K m 2 φ) =
      Submodule.Quotient.mk (φ.val.compLinearMap (vecIncl K m)) := by
  rw [ceCohomologyTwoEquivQuot, LinearEquiv.trans_apply]
  exact ceCohomologySuccSuccEquiv_mk_fst K m 0 φ

/-- Over any field `F` and `1 ≤ m`, `dim H¹(H_m, F) = 2m`. -/
theorem finrank_ceCohomology_one {F : Type u} [Field F] (hm : 1 ≤ m) :
    Module.finrank F (ceCohomology F m 1) = 2 * m := by
  rw [(ceCohomologyOneEquivAltForm F m hm).finrank_eq,
    AlternatingMap.finrank_eq_choose (R := F) (M := Fin (2 * m) → F) 1,
    Module.finrank_pi, Fintype.card_fin, Nat.choose_one_right]

/-- Over any field `F` and `2 ≤ m`, `dim H²(H_m, F) = 2m² - m - 1`. -/
theorem finrank_ceCohomology_two {F : Type u} [Field F] (hm : 2 ≤ m) :
    Module.finrank F (ceCohomology F m 2) = 2 * m ^ 2 - m - 1 := by
  rw [(ceCohomologyTwoEquivQuot F m hm).finrank_eq,
    finrank_quot_range_wedgeSymp m (ker_wedgeSymp_zero_eq_bot F m (by omega)),
    Nat.choose_two_right, Nat.choose_zero_right]
  rw [Nat.mul_assoc 2, Nat.mul_div_cancel_left _ (by decide)]
  have h1 : 1 ≤ 2 * m := by omega
  have hle : m ≤ 2 * m ^ 2 := by nlinarith
  have h2 : m * (2 * m - 1) = 2 * m ^ 2 - m := by zify [h1, hle]; ring
  rw [h2]

/-! #### Characteristic-0 Hard Lefschetz and Santharoubane's Theorem (1983) -/

section CharZero

variable {F : Type u} [Field F] [CharZero F]

/-- In characteristic `0`, wedging with the symplectic `2`-form is injective in every degree
`k < m`. -/
theorem ker_wedgeSymp_eq_bot_of_charZero {k : ℕ} (hk : k < m) :
    LinearMap.ker (wedgeSymp F m k) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro β hβ
  apply eq_zero_of_slice_eq_zero F m
  intro π
  by_cases hdeg : ∃ d : ℕ, (m - (freeIdx m π).card) + 2 * d = k
  · obtain ⟨d, hd⟩ := hdeg
    have hcard : (freeIdx m π).card ≤ m := by simpa using Finset.card_le_univ (freeIdx m π)
    have hker : LinearAlgebra.SymplecticLefschetz.lefschetzOp F (freeIdx m π).card
        (slice F m π β) = 0 := by
      rw [← slice_wedgeSymp, hβ]; funext J; simp [slice, evalSubset]
    exact LinearAlgebra.SymplecticLefschetz.lefschetzOp_injective_of_charZero (by omega)
      (slice_mem_degSubmodule F m π hd β) (Submodule.zero_mem _) (by rw [hker, map_zero])
  · push Not at hdeg
    exact slice_eq_zero_of_parity F m π hdeg β

/-- Santharoubane's cohomology isomorphism in characteristic `0`: for `k + 2 ≤ m`,
`ceCohomology F m (k + 2) ≃ₗ[F] AltForm F (2 * m) (k + 2) ⧸ LinearMap.range (wedgeSymp F m k)`. -/
noncomputable def ceCohomologyEquivQuotOfCharZero {k : ℕ} (hk : k + 2 ≤ m) :
    ceCohomology F m (k + 2) ≃ₗ[F]
      AltForm F (2 * m) (k + 2) ⧸ LinearMap.range (wedgeSymp F m k) :=
  (ceCohomologySuccSuccEquiv F m k).trans
    (prodBotEquiv F (ker_wedgeSymp_eq_bot_of_charZero (F := F) m (k := k + 1) (by omega)))

/-- Santharoubane's Betti-number formula in characteristic `0`: for `2 ≤ q ≤ m`,
`dim H^q(H_m, F) = C(2m, q) - C(2m, q - 2)`. -/
theorem finrank_ceCohomology_of_charZero {q : ℕ} (hq2 : 2 ≤ q) (hqm : q ≤ m) :
    Module.finrank F (ceCohomology F m q) = (2 * m).choose q - (2 * m).choose (q - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq2
  rw [(ceCohomologyEquivQuotOfCharZero (F := F) m hqm).finrank_eq,
    finrank_quot_range_wedgeSymp m (ker_wedgeSymp_eq_bot_of_charZero (F := F) m (by omega)),
    Nat.add_sub_cancel]

end CharZero

/-! #### Prime Characteristic `p` and Cairns–Jambor's Theorem (2008) -/

section CharP

/-- In prime characteristic `p`, the `p`-th iterate `wedgeSympPow K m p k` vanishes identically. -/
theorem wedgeSympPow_prime_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) :
    wedgeSympPow K m p k = 0 := by
  ext β v
  have hβ : wedgeSympPow K m p k β = 0 := eq_zero_of_slice_eq_zero K m fun π ↦ by
    rw [slice_wedgeSympPow,
      LinearAlgebra.SymplecticLefschetz.lefschetzOp_pow_prime_eq_zero (K := K) p,
      LinearMap.zero_apply]
  rw [hβ]; rfl

variable {F : Type u} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]

/-- Below the modular threshold (`k < m` and `k < 2 * (p - 1)`), wedging with the symplectic
`2`-form is injective in prime characteristic `p`. -/
theorem ker_wedgeSymp_eq_bot_of_charP_of_lt {k : ℕ} (hkm : k < m) (hkp : k < 2 * (p - 1)) :
    LinearMap.ker (wedgeSymp F m k) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro β hβ
  apply eq_zero_of_slice_eq_zero F m
  intro π
  by_cases hdeg : ∃ d : ℕ, (m - (freeIdx m π).card) + 2 * d = k
  · obtain ⟨d, hd⟩ := hdeg
    have hcard : (freeIdx m π).card ≤ m := by simpa using Finset.card_le_univ (freeIdx m π)
    have hker : LinearAlgebra.SymplecticLefschetz.lefschetzOp F (freeIdx m π).card
        (slice F m π β) = 0 := by
      rw [← slice_wedgeSymp, hβ]; funext J; simp [slice, evalSubset]
    exact LinearAlgebra.SymplecticLefschetz.lefschetzOp_eq_zero_of_charP_of_lt p (by omega)
      (by have := hp.out.two_le; omega) (slice_mem_degSubmodule F m π hd β) hker
  · push Not at hdeg
    exact slice_eq_zero_of_parity F m π hdeg β

/-- Modular Hard Lefschetz kernel characterization (Cairns–Jambor 2008): in prime characteristic
`p`, for `l + 2 * (p - 1) < m`,
`ker (wedgeSymp F m (l + 2 * (p - 1))) = range (wedgeSympPow F m (p - 1) l)`. -/
theorem ker_wedgeSymp_eq_range_wedgeSympPow_of_charP {l : ℕ} (hlm : l + 2 * (p - 1) < m) :
    LinearMap.ker (wedgeSymp F m (l + 2 * (p - 1))) =
      LinearMap.range (wedgeSympPow F m (p - 1) l) := by
  ext β
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hβ
    have hslice : ∀ π : Fin m → Option Bool,
        ∃ gπ : LinearAlgebra.SymplecticLefschetz.BooleanAlg F (freeIdx m π).card,
          (∀ J, (m - (freeIdx m π).card) + 2 * J.card ≠ l → gπ J = 0) ∧
          (LinearAlgebra.SymplecticLefschetz.lefschetzOp F (freeIdx m π).card ^ (p - 1)) gπ =
            slice F m π β := by
      intro π
      by_cases hdeg : ∃ d : ℕ, (m - (freeIdx m π).card) + 2 * d = l + 2 * (p - 1)
      · obtain ⟨d, hd⟩ := hdeg
        have hcard : (freeIdx m π).card ≤ m := by simpa using Finset.card_le_univ (freeIdx m π)
        have h2d : 2 * d < (freeIdx m π).card := by omega
        have hker : LinearAlgebra.SymplecticLefschetz.lefschetzOp F (freeIdx m π).card
            (slice F m π β) = 0 := by
          rw [← slice_wedgeSymp, hβ]; funext J; simp [slice, evalSubset]
        by_cases hdp : d < p - 1
        · refine ⟨0, fun _ _ ↦ rfl, ?_⟩
          rw [map_zero]; symm
          exact LinearAlgebra.SymplecticLefschetz.lefschetzOp_eq_zero_of_charP_of_lt p h2d
            (by have := hp.out.two_le; omega) (slice_mem_degSubmodule F m π hd β) hker
        · obtain ⟨gπ, hgmem, hgeq⟩ :=
            LinearAlgebra.SymplecticLefschetz.mem_range_lefschetzOp_pow_of_charP p h2d
              (slice_mem_degSubmodule F m π hd β) hker
          exact ⟨gπ, fun J hJ ↦
            LinearAlgebra.SymplecticLefschetz.mem_degSubmodule.mp hgmem J (by omega), hgeq⟩
      · push Not at hdeg
        exact ⟨0, fun _ _ ↦ rfl, by rw [map_zero, slice_eq_zero_of_parity F m π hdeg β]⟩
    choose g hgdeg hgeq using hslice
    obtain ⟨γ, hγ⟩ := exists_of_slices F m g hgdeg
    refine ⟨γ, sub_eq_zero.mp (eq_zero_of_slice_eq_zero F m fun π ↦ ?_)⟩
    have hsub : slice F m π (wedgeSympPow F m (p - 1) l γ - β) =
        slice F m π (wedgeSympPow F m (p - 1) l γ) - slice F m π β := by
      funext J; simp [slice, evalSubset]; split_ifs <;> simp
    rw [hsub, slice_wedgeSympPow, hγ, hgeq, sub_self]
  · rintro ⟨γ, rfl⟩
    apply eq_zero_of_slice_eq_zero F m
    intro π
    rw [slice_wedgeSymp, slice_wedgeSympPow, ← mul_apply_eq_comp, ← pow_succ',
      Nat.sub_add_cancel hp.out.pos,
      LinearAlgebra.SymplecticLefschetz.lefschetzOp_pow_prime_eq_zero (K := F) p,
      LinearMap.zero_apply]

/-- Cairns–Jambor cohomology isomorphism below the modular threshold (`2 ≤ k + 2 ≤ m` and
`k + 2 < 2 * p - 1`): the cohomology matches the characteristic-`0` quotient. -/
noncomputable def ceCohomologyEquivQuotOfCharPOfLt {k : ℕ}
    (hkm : k + 2 ≤ m) (hkp : k + 2 < 2 * p - 1) :
    ceCohomology F m (k + 2) ≃ₗ[F]
      AltForm F (2 * m) (k + 2) ⧸ LinearMap.range (wedgeSymp F m k) :=
  (ceCohomologySuccSuccEquiv F m k).trans
    (prodBotEquiv F (ker_wedgeSymp_eq_bot_of_charP_of_lt (F := F) m p (k := k + 1) (by omega)
      (by have := hp.out.two_le; omega)))

/-- Cairns–Jambor Betti-number formula below the modular threshold: in prime characteristic `p`,
for `2 ≤ q ≤ m` and `q < 2 * p - 1`, `dim H^q(H_m, F) = C(2m, q) - C(2m, q - 2)`. -/
theorem finrank_ceCohomology_of_charP_of_lt {q : ℕ}
    (hq2 : 2 ≤ q) (hqm : q ≤ m) (hqp : q < 2 * p - 1) :
    Module.finrank F (ceCohomology F m q) = (2 * m).choose q - (2 * m).choose (q - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq2
  rw [(ceCohomologyEquivQuotOfCharPOfLt (F := F) m p hqm hqp).finrank_eq,
    finrank_quot_range_wedgeSymp m (ker_wedgeSymp_eq_bot_of_charP_of_lt (F := F) m p (by omega)
      (by have := hp.out.two_le; omega)),
    Nat.add_sub_cancel]

private noncomputable def kerWedgeSympCongr {a b : ℕ} (hab : a = b) :
    LinearMap.ker (wedgeSymp F m a) ≃ₗ[F] LinearMap.ker (wedgeSymp F m b) := by
  subst hab; exact LinearEquiv.refl F _

/-- Cairns–Jambor cohomology decomposition at and above the modular threshold (`2 * p - 1 ≤ q ≤ m`,
written as `q = k + 2` with `k + 1 = l + 2 * (p - 1)`):
`ceCohomology F m (k + 2)` splits as `(AltForm F (2 * m) (k + 2) ⧸ range (wedgeSymp F m k)) ×
range (wedgeSympPow F m (p - 1) l)`. -/
noncomputable def ceCohomologyEquivOfCharPOfGe {k l : ℕ}
    (hkl : k + 1 = l + 2 * (p - 1)) (hkm : k + 2 ≤ m) :
    ceCohomology F m (k + 2) ≃ₗ[F]
      (AltForm F (2 * m) (k + 2) ⧸ LinearMap.range (wedgeSymp F m k)) ×
        LinearMap.range (wedgeSympPow F m (p - 1) l) :=
  (ceCohomologySuccSuccEquiv F m k).trans <|
    LinearEquiv.prodCongr (LinearEquiv.refl F _) <|
      (kerWedgeSympCongr m hkl).trans <|
        LinearEquiv.ofEq _ _
          (ker_wedgeSymp_eq_range_wedgeSympPow_of_charP (F := F) m p (l := l) (by omega))

end CharP

end LefschetzDecomposition

/-! ### Part 2: Low-Degree Central Vanishing, Bases, and Dimensions (`q = 1, 2`) -/

section LowDegree

variable (K : Type u) [CommRing K] (m : ℕ)

/-! #### Central vanishing of `2`-cocycles for `m ≥ 2` -/

/-- For `2 ≤ m` over any commutative ring `K`, every scalar Chevalley–Eilenberg `2`-cocycle on
`SymplecticHeisenbergLie K m` vanishes whenever one argument is the central generator `⟨0, 1⟩`. -/
theorem twoCocycle_apply_centralGen_eq_zero (hm : 2 ≤ m)
    {ω : Cochain K (SymplecticHeisenbergLie K m) 2}
    (hω : ceDiff K (SymplecticHeisenbergLie K m) 2 ω = 0)
    (x : SymplecticHeisenbergLie K m) :
    ω ![x, centralGen K m] = 0 := by
  have hker : wedgeSymp K m 1 (cochainSplitEquiv K m 1 ω).2 = 0 := by
    have hdiff := cochainSplitEquiv_ceDiff K m 1 ω
    rw [hω, map_zero] at hdiff
    simpa using (congrArg Prod.fst hdiff).symm
  have hsnd : (cochainSplitEquiv K m 1 ω).2 = 0 := by
    have hmem : (cochainSplitEquiv K m 1 ω).2 ∈ LinearMap.ker (wedgeSymp K m 1) := hker
    rw [ker_wedgeSymp_one_eq_bot K m hm, Submodule.mem_bot] at hmem
    exact hmem
  have hx : x = vecIncl K m x.vec + x.centerCoord • centralGen K m := by ext <;> simp
  rw [hx, cochain_two_add_left, cochain_two_smul_left, cochain_two_diag, mul_zero, add_zero,
    cochain_two_skew]
  have hval := DFunLike.congr_fun hsnd ![x.vec]
  rw [cochainSplitEquiv_snd] at hval
  simp only [AlternatingMap.compLinearMap_apply, AlternatingMap.curryLeft_apply_apply,
    zero_apply] at hval
  have hv : Matrix.vecCons (centralGen K m) (fun i ↦ vecIncl K m (![x.vec] i)) =
      ![centralGen K m, vecIncl K m x.vec] := by funext i; fin_cases i <;> rfl
  rw [hv] at hval
  rw [hval, neg_zero]

/-- For `2 ≤ m` over any commutative ring `K`, every `LieModule.Cohomology.twoCocycle` on
`SymplecticHeisenbergLie K m` with trivial coefficients vanishes on the central generator
`⟨0, 1⟩`. -/
theorem lieTwoCocycle_apply_centralGen_eq_zero (hm : 2 ≤ m)
    (c : LieModule.Cohomology.twoCocycle K (SymplecticHeisenbergLie K m)
      (TrivialLieModule K (SymplecticHeisenbergLie K m) K))
    (x : SymplecticHeisenbergLie K m) :
    c.val x (centralGen K m) = 0 := by
  let ω := (ceTwoCocycleEquiv K m).symm c
  have h0 := twoCocycle_apply_centralGen_eq_zero K m hm (LinearMap.mem_ker.mp ω.property) x
  apply (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K).injective
  rw [map_zero, ← ceTwoCocycleEquiv_symm_apply K m c x (centralGen K m)]
  exact h0

/-! #### Explicit basis and dimension of `H¹` (`m ≥ 1`) -/

private noncomputable def altFormOneEquivCoord :
    AltForm K (2 * m) 1 ≃ₗ[K] (Fin (2 * m) → K) :=
  ((Pi.basisFun K (Fin (2 * m))).alternatingMapCoordEquiv K K 1).trans
    (LinearEquiv.funCongrLeft K K Set.powersetCard.ofSingleton)

private lemma altFormOneEquivCoord_apply (α : AltForm K (2 * m) 1) (i : Fin (2 * m)) :
    altFormOneEquivCoord K m α i = α ![Pi.basisFun K (Fin (2 * m)) i] := by
  change α ((Pi.basisFun K (Fin (2 * m))).alternatingTuple
    (Set.powersetCard.ofSingleton i)) = _
  congr 1; funext j; fin_cases j
  rw [Module.Basis.alternatingTuple_apply]
  have h0 : Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofSingleton i) 0 = i := by
    change ({i} : Finset (Fin (2 * m))).orderEmbOfFin (Finset.card_singleton i) 0 = i
    exact Finset.orderEmbOfFin_singleton i 0
  change Pi.basisFun K (Fin (2 * m))
      (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofSingleton i) 0) =
    Pi.basisFun K (Fin (2 * m)) i
  rw [h0]

/-- Explicit `K`-basis of `TauCeti.LieModule.Cohomology.firstCohomology` for
`SymplecticHeisenbergLie K m` (`1 ≤ m`) indexed by `Fin (2 * m)`, corresponding to the dual
basis of the symplectic quotient `V = Fin (2 * m) → K`. -/
noncomputable def firstCohomologyBasis (hm : 1 ≤ m) :
    Module.Basis (Fin (2 * m)) K
      (TauCeti.LieModule.Cohomology.firstCohomology K (SymplecticHeisenbergLie K m)
        (TrivialLieModule K (SymplecticHeisenbergLie K m) K)) :=
  Module.Basis.ofEquivFun <|
    (ceCohomologyOneEquivFirstCohomology K m).symm.trans <|
      (ceCohomologyOneEquivAltForm K m hm).trans (altFormOneEquivCoord K m)

/-- The `i`-th coordinate of a `1`-cocycle class in `firstCohomologyBasis` is its evaluation on
the `i`-th symplectic basis vector `vecIncl K m (Pi.basisFun K (Fin (2 * m)) i)`. -/
@[simp]
theorem firstCohomologyBasis_repr_mk (hm : 1 ≤ m)
    (f : TauCeti.LieModule.Cohomology.oneCocycle K (SymplecticHeisenbergLie K m)
      (TrivialLieModule K (SymplecticHeisenbergLie K m) K))
    (i : Fin (2 * m)) :
    (firstCohomologyBasis K m hm).repr
        (TauCeti.LieModule.Cohomology.firstCohomologyMk K (SymplecticHeisenbergLie K m)
          (TrivialLieModule K (SymplecticHeisenbergLie K m) K) f) i =
      TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K
        (f.val (vecIncl K m (Pi.basisFun K (Fin (2 * m)) i))) := by
  let φ : LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) 1) :=
    (ceOneCocycleEquiv K m).symm f
  have hmk : TauCeti.LieModule.Cohomology.firstCohomologyMk K (SymplecticHeisenbergLie K m)
      (TrivialLieModule K (SymplecticHeisenbergLie K m) K) f =
      ceCohomologyOneEquivFirstCohomology K m (ceCohomologyMk K m 1 φ) := by
    rw [ceCohomologyOneEquivFirstCohomology_mk]
    congr 1; exact ((ceOneCocycleEquiv K m).apply_symm_apply f).symm
  rw [hmk, firstCohomologyBasis, Module.Basis.ofEquivFun_repr_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, ceCohomologyOneEquivAltForm_mk,
    altFormOneEquivCoord_apply, AlternatingMap.compLinearMap_apply]
  have hv : (fun j ↦ vecIncl K m (![Pi.basisFun K (Fin (2 * m)) i] j)) =
      ![vecIncl K m (Pi.basisFun K (Fin (2 * m)) i)] := by funext j; fin_cases j; rfl
  rw [hv]
  exact ceOneCocycleEquiv_symm_apply K m f (vecIncl K m (Pi.basisFun K (Fin (2 * m)) i))

/-- Over any field `F` and `1 ≤ m`,
`dim H¹(SymplecticHeisenbergLie F m, F) = 2m`. -/
theorem finrank_firstCohomology {F : Type u} [Field F] (hm : 1 ≤ m) :
    Module.finrank F
      (TauCeti.LieModule.Cohomology.firstCohomology F (SymplecticHeisenbergLie F m)
        (TrivialLieModule F (SymplecticHeisenbergLie F m) F)) = 2 * m := by
  rw [(ceCohomologyOneEquivFirstCohomology F m).symm.finrank_eq,
    finrank_ceCohomology_one m hm]

/-! #### Explicit basis and dimensions of `H²` (`m ≥ 2` and `m = 1`) -/

/-- The last symplectic coordinate pair `{2m - 2, 2m - 1}` in `Set.powersetCard (Fin (2 * m)) 2`,
omitted from the standard basis of `H²(H_m, K)` for `m ≥ 2`. -/
def lastSympPair (hm : 1 ≤ m) : Set.powersetCard (Fin (2 * m)) 2 :=
  ⟨{⟨2 * m - 2, by omega⟩, ⟨2 * m - 1, by omega⟩},
    Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)⟩

@[simp] theorem lastSympPair_val (hm : 1 ≤ m) :
    (lastSympPair m hm).val = {⟨2 * m - 2, by omega⟩, ⟨2 * m - 1, by omega⟩} := (rfl)

private lemma sympAlt_alternatingTuple_lastSympPair (hm : 1 ≤ m) :
    sympAlt K m ((Pi.basisFun K (Fin (2 * m))).alternatingTuple (lastSympPair m hm)) = 1 := by
  let a : Fin (2 * m) := ⟨2 * m - 2, by omega⟩
  let c : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  have ha : a.val = 2 * m - 2 := rfl
  have hc : c.val = 2 * m - 1 := rfl
  have hac : a < c := by change 2 * m - 2 < 2 * m - 1; omega
  have hemb : ⇑(Set.powersetCard.ofFinEmbEquiv.symm (lastSympPair m hm)) = ![a, c] := by
    have hS : (lastSympPair m hm).val.card = 2 := (lastSympPair m hm).property
    have h1 := Finset.orderEmbOfFin_unique hS
      (f := Set.powersetCard.ofFinEmbEquiv.symm (lastSympPair m hm))
      (fun j ↦ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
        (lastSympPair m hm) _).mp ⟨j, rfl⟩)
      (Set.powersetCard.ofFinEmbEquiv.symm (lastSympPair m hm)).strictMono
    have h2 : ⇑((lastSympPair m hm).val.orderEmbOfFin hS) = ![a, c] := by
      symm
      refine Finset.orderEmbOfFin_unique hS (fun j ↦ ?_) (fun i j hij ↦ ?_)
      · fin_cases j <;> simp [lastSympPair, a, c]
      · fin_cases i <;> fin_cases j
        · exact absurd hij (lt_irrefl _)
        · exact hac
        · exact absurd hij (by decide)
        · exact absurd hij (lt_irrefl _)
    rw [h1, h2]
  rw [Module.Basis.alternatingTuple_def, hemb]
  have hcomp : Pi.basisFun K (Fin (2 * m)) ∘ ![a, c] =
      ![Pi.basisFun K (Fin (2 * m)) a, Pi.basisFun K (Fin (2 * m)) c] := by
    funext j; fin_cases j <;> rfl
  rw [hcomp, sympAlt_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    sympForm_basisFun_of_lt K m hac]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨by omega, by omega⟩ hn

private lemma wedgeSymp_zero_apply (γ : AltForm K (2 * m) 0) (v : Fin 2 → (Fin (2 * m) → K)) :
    wedgeSymp K m 0 γ v = sympAlt K m v * γ ![] := by
  rw [wedgeSymp_def, AlternatingMap.domDomCongr_apply,
    AlternatingMap.pairedWedge_zero_deg_right_apply, LinearMap.mul_apply']
  congr 1; congr 1; exact Subsingleton.elim _ _

private noncomputable def quotWedgeSympZeroMap (hm : 1 ≤ m) :
    AltForm K (2 * m) 2 →ₗ[K]
      ({ s : Set.powersetCard (Fin (2 * m)) 2 // s ≠ lastSympPair m hm } → K) where
  toFun α s :=
    α ((Pi.basisFun K (Fin (2 * m))).alternatingTuple s.val) -
      sympAlt K m ((Pi.basisFun K (Fin (2 * m))).alternatingTuple s.val) *
        α ((Pi.basisFun K (Fin (2 * m))).alternatingTuple (lastSympPair m hm))
  map_add' _ _ := funext fun _ ↦ by simp [mul_add]; ring
  map_smul' _ _ := funext fun _ ↦ by simp [smul_eq_mul]; ring

private noncomputable def quotWedgeSympZeroEquiv (hm : 1 ≤ m) :
    (AltForm K (2 * m) 2 ⧸ LinearMap.range (wedgeSymp K m 0)) ≃ₗ[K]
      ({ s : Set.powersetCard (Fin (2 * m)) 2 // s ≠ lastSympPair m hm } → K) := by
  let b := Pi.basisFun K (Fin (2 * m))
  let s₀ := lastSympPair m hm
  let Φ := quotWedgeSympZeroMap K m hm
  let extZero : ({ s : Set.powersetCard (Fin (2 * m)) 2 // s ≠ s₀ } → K) →ₗ[K]
      (Set.powersetCard (Fin (2 * m)) 2 → K) :=
    { toFun := fun f s ↦ if h : s = s₀ then 0 else f ⟨s, h⟩
      map_add' := fun f₁ f₂ ↦ funext fun s ↦ by by_cases h : s = s₀ <;> simp [h]
      map_smul' := fun r f ↦ funext fun s ↦ by by_cases h : s = s₀ <;> simp [h] }
  let Ψ : ({ s : Set.powersetCard (Fin (2 * m)) 2 // s ≠ s₀ } → K) →ₗ[K]
      AltForm K (2 * m) 2 :=
    (b.alternatingMapCoordEquiv K K 2).symm.toLinearMap.comp extZero
  have hΦ_ker : LinearMap.range (wedgeSymp K m 0) ≤ LinearMap.ker Φ := by
    rintro _ ⟨γ, rfl⟩
    rw [LinearMap.mem_ker]
    funext s
    simp only [Φ, quotWedgeSympZeroMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      wedgeSymp_zero_apply, sympAlt_alternatingTuple_lastSympPair K m hm, one_mul, sub_self]
  have hΨ_eval : ∀ (f : { s : Set.powersetCard (Fin (2 * m)) 2 // s ≠ s₀ } → K)
      (s : Set.powersetCard (Fin (2 * m)) 2),
      Ψ f (b.alternatingTuple s) = if h : s = s₀ then 0 else f ⟨s, h⟩ := fun f s ↦ by
    have hval := congrFun ((b.alternatingMapCoordEquiv K K 2).apply_symm_apply
      (fun t ↦ if h : t = s₀ then 0 else f ⟨t, h⟩)) s
    simpa [Ψ, extZero, Module.Basis.alternatingMapCoordEquiv_apply] using hval
  refine LinearEquiv.ofLinearMap
    ((LinearMap.range (wedgeSymp K m 0)).liftQ Φ hΦ_ker)
    ((LinearMap.range (wedgeSymp K m 0)).mkQ.comp Ψ)
    (by
      refine LinearMap.ext fun f ↦ funext fun s ↦ ?_
      change Ψ f (b.alternatingTuple s.val) -
        sympAlt K m (b.alternatingTuple s.val) * Ψ f (b.alternatingTuple s₀) = f s
      rw [hΨ_eval, hΨ_eval]
      simp [s₀, s.property])
    (by
      refine LinearMap.ext fun q ↦ ?_
      obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ q
      change Submodule.Quotient.mk (Ψ (Φ α)) = Submodule.Quotient.mk α
      rw [Submodule.Quotient.eq]
      let γ : AltForm K (2 * m) 0 :=
        AlternatingMap.constOfIsEmpty K (Fin (2 * m) → K) (Fin 0) (-α (b.alternatingTuple s₀))
      refine ⟨γ, ?_⟩
      apply b.ext_alternatingTuple_of_eq
      intro s
      rw [wedgeSymp_zero_apply]
      change sympAlt K m (b.alternatingTuple s) * (-α (b.alternatingTuple s₀)) =
        Ψ (Φ α) (b.alternatingTuple s) - α (b.alternatingTuple s)
      rw [hΨ_eval]
      by_cases hs : s = s₀
      · subst hs
        simp only [↓reduceDIte, b, s₀, sympAlt_alternatingTuple_lastSympPair K m hm]
        ring
      · simp only [hs, ↓reduceDIte, Φ, quotWedgeSympZeroMap, LinearMap.coe_mk, AddHom.coe_mk]
        ring)

private lemma quotWedgeSympZeroEquiv_mk (hm : 1 ≤ m) (α : AltForm K (2 * m) 2)
    (s : { s : Set.powersetCard (Fin (2 * m)) 2 // s ≠ lastSympPair m hm }) :
    quotWedgeSympZeroEquiv K m hm (Submodule.Quotient.mk α) s =
      α ((Pi.basisFun K (Fin (2 * m))).alternatingTuple s.val) -
        sympAlt K m ((Pi.basisFun K (Fin (2 * m))).alternatingTuple s.val) *
          α ((Pi.basisFun K (Fin (2 * m))).alternatingTuple (lastSympPair m hm)) := by rfl

/-- Explicit `K`-basis of `LieModule.Cohomology.secondCohomology` for
`SymplecticHeisenbergLie K m` (`2 ≤ m`) indexed by `2`-element subsets of `Fin (2 * m)` other than
`lastSympPair m` (`{2m - 2, 2m - 1}`). -/
noncomputable def secondCohomologyBasis (hm : 2 ≤ m) :
    Module.Basis { s : Set.powersetCard (Fin (2 * m)) 2 // s ≠ lastSympPair m (by omega) } K
      (LieModule.Cohomology.secondCohomology K (SymplecticHeisenbergLie K m)
        (TrivialLieModule K (SymplecticHeisenbergLie K m) K)) :=
  Module.Basis.ofEquivFun <|
    (ceCohomologyTwoEquivSecondCohomology K m).symm.trans <|
      (ceCohomologyTwoEquivQuot K m hm).trans (quotWedgeSympZeroEquiv K m (by omega))

/-- Coordinate formula for a `2`-cocycle class in `secondCohomologyBasis`: on a `2`-subset
`s ≠ {2m - 2, 2m - 1}`, it evaluates `c` on the corresponding basis pair minus
`ω(s)` times its value on `{2m - 2, 2m - 1}`. -/
@[simp]
theorem secondCohomologyBasis_repr_mk (hm : 2 ≤ m)
    (c : LieModule.Cohomology.twoCocycle K (SymplecticHeisenbergLie K m)
      (TrivialLieModule K (SymplecticHeisenbergLie K m) K))
    (s : { s : Set.powersetCard (Fin (2 * m)) 2 // s ≠ lastSympPair m (by omega) }) :
    (secondCohomologyBasis K m hm).repr
        (LieModule.Cohomology.secondCohomologyMk K (SymplecticHeisenbergLie K m)
          (TrivialLieModule K (SymplecticHeisenbergLie K m) K) c) s =
      TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K
        (c.val (vecIncl K m ((Pi.basisFun K (Fin (2 * m))).alternatingTuple s.val 0))
          (vecIncl K m ((Pi.basisFun K (Fin (2 * m))).alternatingTuple s.val 1))) -
      sympAlt K m ((Pi.basisFun K (Fin (2 * m))).alternatingTuple s.val) *
        TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K
          (c.val (vecIncl K m
              ((Pi.basisFun K (Fin (2 * m))).alternatingTuple (lastSympPair m (by omega)) 0))
            (vecIncl K m
              ((Pi.basisFun K (Fin (2 * m))).alternatingTuple (lastSympPair m (by omega)) 1))) := by
  let ω : LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) 2) :=
    (ceTwoCocycleEquiv K m).symm c
  have hmk : LieModule.Cohomology.secondCohomologyMk K (SymplecticHeisenbergLie K m)
      (TrivialLieModule K (SymplecticHeisenbergLie K m) K) c =
      ceCohomologyTwoEquivSecondCohomology K m (ceCohomologyMk K m 2 ω) := by
    rw [ceCohomologyTwoEquivSecondCohomology_mk]
    congr 1; exact ((ceTwoCocycleEquiv K m).apply_symm_apply c).symm
  rw [hmk, secondCohomologyBasis, Module.Basis.ofEquivFun_repr_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, ceCohomologyTwoEquivQuot_mk,
    quotWedgeSympZeroEquiv_mk]
  have heval : ∀ t : Set.powersetCard (Fin (2 * m)) 2,
      (ω.val.compLinearMap (vecIncl K m)) ((Pi.basisFun K (Fin (2 * m))).alternatingTuple t) =
        TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K
          (c.val (vecIncl K m ((Pi.basisFun K (Fin (2 * m))).alternatingTuple t 0))
            (vecIncl K m ((Pi.basisFun K (Fin (2 * m))).alternatingTuple t 1))) := fun t ↦ by
    rw [AlternatingMap.compLinearMap_apply]
    have hv : (fun i ↦ vecIncl K m ((Pi.basisFun K (Fin (2 * m))).alternatingTuple t i)) =
        ![vecIncl K m ((Pi.basisFun K (Fin (2 * m))).alternatingTuple t 0),
          vecIncl K m ((Pi.basisFun K (Fin (2 * m))).alternatingTuple t 1)] := by
      funext j; fin_cases j <;> rfl
    rw [hv]
    exact ceTwoCocycleEquiv_symm_apply K m c _ _
  rw [heval s.val, heval (lastSympPair m (by omega))]

/-- Over any field `F` and `2 ≤ m`,
`dim H²(SymplecticHeisenbergLie F m, F) = 2m² - m - 1`. -/
theorem finrank_secondCohomology {F : Type u} [Field F] (hm : 2 ≤ m) :
    Module.finrank F
      (LieModule.Cohomology.secondCohomology F (SymplecticHeisenbergLie F m)
        (TrivialLieModule F (SymplecticHeisenbergLie F m) F)) = 2 * m ^ 2 - m - 1 := by
  rw [(ceCohomologyTwoEquivSecondCohomology F m).symm.finrank_eq,
    finrank_ceCohomology_two m hm]

/-- Over any field `F`, the `3`-dimensional Heisenberg Lie algebra `SymplecticHeisenbergLie F 1`
has `dim H²(H₁, F) = 2`. -/
theorem finrank_secondCohomology_one {F : Type u} [Field F] :
    Module.finrank F
      (LieModule.Cohomology.secondCohomology F (SymplecticHeisenbergLie F 1)
        (TrivialLieModule F (SymplecticHeisenbergLie F 1) F)) = 2 := by
  rw [(ceCohomologyTwoEquivSecondCohomology F 1).symm.finrank_eq,
    (ceCohomologySuccSuccEquiv F 1 0).finrank_eq, Module.finrank_prod]
  have h1 : Module.finrank F
      (AltForm F (2 * 1) 2 ⧸ LinearMap.range (wedgeSymp F 1 0)) = 0 := by
    rw [finrank_quot_range_wedgeSymp 1 (ker_wedgeSymp_zero_eq_bot F 1 le_rfl)]
    decide
  have hker : LinearMap.ker (wedgeSymp F 1 1) = ⊤ := by
    rw [LinearMap.ker_eq_top]
    ext β v
    exact DFunLike.congr_fun
      (AlternatingMap.eq_zero_of_card_basis_lt (Pi.basisFun F (Fin 2)) (by decide) _) v
  have h2 : Module.finrank F (LinearMap.ker (wedgeSymp F 1 1)) = 2 := by
    rw [hker, finrank_top,
      AlternatingMap.finrank_eq_choose (R := F) (M := Fin 2 → F) 1,
      Module.finrank_pi, Fintype.card_fin]
    decide
  rw [h1, h2, zero_add]

end LowDegree

end LieAlgebra.SymplecticHeisenbergLie
