module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquareSat

/-!
# Stage Surjections, Ordinal Hull Generation, and Parameter Packing

This module proves three auxiliary finitary theorems on top of `JensenSquareSat`:

1. `ZFSet.exists_surj_jensen_sStage_add_nat`: for every `0 < δ` and `m : ℕ`, there is a
   single-valued surjection `f ∈ jensen (δ + 1)` from `jensen δ` onto `sStage (ω * δ + m)`.
2. `ZFSet.jensen_eq_strictHullA_ords`: every element of `jensen ρ` (`0 < ρ`) belongs to
   `StrictHullA ρ A {ξ.toZFSet | ξ < ω * ρ}`.
3. `ZFSet.exists_delta0A_pack_vec` and `ZFSet.exists_delta0A_pack_two_vecs`: fixed-arity
   `Delta0A (k + 1)` and `Delta0A (k + 2)` unpacking of right-nested tuple parameters `vecToTuple`.
-/

@[expose] public section

universe u

open scoped Cardinal FirstOrder Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

/-! ### 1. Stage Surjections `jensen δ ↠ sStage (ω * δ + m)` in `jensen (δ + 1)` -/

/-- For every `0 < δ` and `m : ℕ`, there is a single-valued surjection `f ∈ jensen (δ + 1)`
from `jensen δ` onto `sStage (ω * δ + m)`. -/
theorem exists_surj_jensen_sStage_add_nat {δ : Ordinal.{u}} (hδ : 0 < δ) :
    ∀ m : ℕ, ∃ f ∈ jensen (δ + 1),
      f ⊆ (jensen δ).prod (sStage (Ordinal.omega0 * δ + m)) ∧
      (∀ x y₁ y₂ : ZFSet.{u}, pair x y₁ ∈ f → pair x y₂ ∈ f → y₁ = y₂) ∧
      ∀ y ∈ sStage (Ordinal.omega0 * δ + m), ∃ x ∈ jensen δ, pair x y ∈ f := by
  have hδ1 : (0 : Ordinal.{u}) < δ + 1 := lt_trans hδ (Order.lt_succ δ)
  have hrc1 := isRudClosedSet_jensen_of_pos hδ1
  have hrcδ := isRudClosedSet_jensen_of_pos hδ
  have hJδ : jensen δ ∈ jensen (δ + 1) := jensen_mem_of_lt (Order.lt_succ δ)
  intro m
  induction m with
  | zero =>
    have hEqS : sStage (Ordinal.omega0 * δ + (0 : ℕ)) = jensen δ := by
      simp [sStage_omega0_mul]
    rw [hEqS]
    let f : ZFSet.{u} := ⋃ x : jensen δ, ({pair x.val x.val} : ZFSet.{u})
    have hfR : IsRudimentary (fun xs : Fin 1 → ZFSet.{u} ↦
        ⋃ x : xs 0, ({pair x.val x.val} : ZFSet.{u})) :=
      (((IsRudimentary.proj (n := 1) 0).pair (IsRudimentary.proj 0)).singleton).biUnion.congr
        fun _ ↦ rfl
    have hfJ : f ∈ jensen (δ + 1) :=
      hrc1 hfR ![jensen δ] (fun i ↦ by match i with | 0 => exact hJδ)
    refine ⟨f, hfJ, ?_, ?_, ?_⟩
    · intro p hp
      simp only [f, mem_iUnion, mem_singleton] at hp
      obtain ⟨⟨x, hx⟩, rfl⟩ := hp
      exact mem_prod.mpr ⟨x, hx, x, hx, rfl⟩
    · intro x y₁ y₂ h1 h2
      simp only [f, mem_iUnion, mem_singleton, pair_inj] at h1 h2
      obtain ⟨⟨a, _⟩, rfl, rfl⟩ := h1
      obtain ⟨⟨b, _⟩, hba, rfl⟩ := h2
      exact hba
    · intro y hy
      exact ⟨y, hy, mem_iUnion.mpr ⟨⟨y, hy⟩, mem_singleton.mpr rfl⟩⟩
  | succ m ih =>
    obtain ⟨f, hfJ, hfSub, hfSv, hfSurj⟩ := ih
    let u := sStage (Ordinal.omega0 * δ + m)
    have hmLt : Ordinal.omega0 * δ + m < Ordinal.omega0 * (δ + 1) := by
      rw [mul_add, mul_one]
      exact add_lt_add_right (Ordinal.natCast_lt_omega0 m) _
    have huJ : u ∈ jensen (δ + 1) := (sStage_sOrder_mem_jensen hmLt).1
    let u' := insert u u
    have hu'J : u' ∈ jensen (δ + 1) := hrc1.insert_mem huJ huJ
    -- Step 1: surjection `g0 : jensen δ ↠ u'` in `jensen (δ + 1)`
    let g0 : ZFSet.{u} :=
      ((jensen δ).prod u').sep (fun p ↦
        (∃ a y, p = pair (pair (natZF.{u} 0) a) y ∧ pair a y ∈ f) ∨
        p = pair (pair (natZF.{u} 1) ∅) u)
    have hg0J : g0 ∈ jensen (δ + 1) := by
      have hD0 : IsD0 5 (fun zs : Fin 5 → ZFSet.{u} ↦
          (∃ x y, zs 0 = pair x y ∧ ∃ t a, x = pair t a ∧ t = zs 1 ∧ pair a y ∈ zs 3) ∨
          (∃ x y, zs 0 = pair x y ∧ y = zs 4 ∧ ∃ t e, x = pair t e ∧ t = zs 2 ∧ e = ∅)) :=
        (IsD0.bdEx_eq_pair 0 <| IsD0.bdEx_eq_pair 0 <|
          (IsD0.of_eq 0 5).and (isD0_pair_mem.relabel ![1, 3, 7])).or
        (IsD0.bdEx_eq_pair 0 <| (IsD0.of_eq 1 6).and <| IsD0.bdEx_eq_pair 0 <|
          (IsD0.of_eq 0 6).and (isD0_eq_empty.relabel ![1]))
      have hSepR := hD0.isRudimentary_sep
      have hEq : g0 = ((jensen δ).prod u').sep
          (fun p ↦ (∃ x y, p = pair x y ∧ ∃ t a, x = pair t a ∧ t = natZF.{u} 0 ∧ pair a y ∈ f) ∨
            (∃ x y, p = pair x y ∧ y = u ∧ ∃ t e, x = pair t e ∧ t = natZF.{u} 1 ∧ e = ∅)) := by
        ext p; simp only [g0, mem_sep]
        refine and_congr_right fun _ ↦ ?_
        constructor
        · rintro (⟨a, y, rfl, h⟩ | rfl)
          · exact Or.inl ⟨pair (natZF 0) a, y, rfl, natZF 0, a, rfl, rfl, h⟩
          · exact Or.inr ⟨pair (natZF 1) ∅, u, rfl, rfl, natZF 1, ∅, rfl, rfl, rfl⟩
        · rintro (⟨_, y, rfl, _, a, rfl, rfl, h⟩ | ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl⟩)
          · exact Or.inl ⟨a, y, rfl, h⟩
          · exact Or.inr rfl
      rw [hEq]
      exact hrc1 hSepR ![(jensen δ).prod u', natZF.{u} 0, natZF.{u} 1, f, u]
        (fun i ↦ by match i with
          | 0 => exact hrc1.prod_mem hJδ hu'J
          | 1 => exact natZF_mem_jensen hδ1 0
          | 2 => exact natZF_mem_jensen hδ1 1
          | 3 => exact hfJ
          | 4 => exact huJ)
    have hg0Sv : ∀ x y₁ y₂ : ZFSet.{u}, pair x y₁ ∈ g0 → pair x y₂ ∈ g0 → y₁ = y₂ := by
      intro x y₁ y₂ h1 h2
      rcases (mem_sep.mp h1).2 with ⟨a₁, _, heq1, hf1⟩ | heq1 <;>
      rcases (mem_sep.mp h2).2 with ⟨a₂, _, heq2, hf2⟩ | heq2
      · rw [pair_inj] at heq1 heq2
        have hpa : a₁ = a₂ := (pair_inj.mp (heq1.1.symm.trans heq2.1)).2
        subst hpa
        exact hfSv a₁ y₁ y₂ (heq1.2 ▸ hf1) (heq2.2 ▸ hf2)
      · rw [pair_inj] at heq1 heq2
        have h01 := (pair_inj.mp (heq1.1.symm.trans heq2.1)).1
        rw [natZF_inj] at h01; omega
      · rw [pair_inj] at heq1 heq2
        have h10 := (pair_inj.mp (heq1.1.symm.trans heq2.1)).1
        rw [natZF_inj] at h10; omega
      · rw [pair_inj] at heq1 heq2
        exact heq1.2.trans heq2.2.symm
    have hg0Surj : ∀ y ∈ u', ∃ x ∈ jensen δ, pair x y ∈ g0 := by
      intro y hy
      rcases mem_insert_iff.mp hy with rfl | hyu
      · refine ⟨pair (natZF 1) ∅, hrcδ.pair_mem (natZF_mem_jensen hδ 1) hrcδ.empty_mem,
          mem_sep.mpr ⟨mem_prod.mpr ⟨_, hrcδ.pair_mem (natZF_mem_jensen hδ 1) hrcδ.empty_mem,
            u, mem_insert_iff.mpr (Or.inl rfl), rfl⟩, Or.inr rfl⟩⟩
      · obtain ⟨a, haδ, haf⟩ := hfSurj y hyu
        refine ⟨pair (natZF 0) a, hrcδ.pair_mem (natZF_mem_jensen hδ 0) haδ,
          mem_sep.mpr ⟨mem_prod.mpr ⟨_, hrcδ.pair_mem (natZF_mem_jensen hδ 0) haδ,
            y, mem_insert_of_mem u hyu, rfl⟩, Or.inl ⟨a, y, rfl, haf⟩⟩⟩
    -- Step 2: surjection `f' : jensen δ ↠ basisStep u'` in `jensen (δ + 1)`
    have hStepEq : sStage (Ordinal.omega0 * δ + (m + 1 : ℕ)) = basisStep u' := by
      have : Ordinal.omega0 * δ + ((m + 1 : ℕ) : Ordinal.{u}) =
          (Ordinal.omega0 * δ + (m : Ordinal.{u})) + 1 := by
        rw [Nat.cast_add, Nat.cast_one, add_assoc]
      rw [this, sStage_add_one]
    rw [hStepEq]
    have hBsJ : basisStep u' ∈ jensen (δ + 1) := by
      have hm1Lt : Ordinal.omega0 * δ + ((m + 1 : ℕ) : Ordinal.{u}) <
          Ordinal.omega0 * (δ + 1) := by
        rw [mul_add, mul_one]
        exact add_lt_add_right (Ordinal.natCast_lt_omega0 (m + 1)) _
      rw [← hStepEq]
      exact (sStage_sOrder_mem_jensen hm1Lt).1
    let fBase : ZFSet.{u} :=
      ((jensen δ).prod (basisStep u')).sep (fun p ↦
        ∃ a y, p = pair (pair (natZF.{u} 0) a) y ∧ pair a y ∈ g0)
    have hfBaseJ : fBase ∈ jensen (δ + 1) := by
      have hD0 : IsD0 3 (fun zs : Fin 3 → ZFSet.{u} ↦
          ∃ x y, zs 0 = pair x y ∧ ∃ t a, x = pair t a ∧ t = zs 1 ∧ pair a y ∈ zs 2) :=
        IsD0.bdEx_eq_pair 0 <| IsD0.bdEx_eq_pair 0 <|
          (IsD0.of_eq 0 5).and (isD0_pair_mem.relabel ![1, 3, 6])
      have hEq : fBase = ((jensen δ).prod (basisStep u')).sep (fun p ↦
          ∃ x y, p = pair x y ∧ ∃ t a, x = pair t a ∧ t = natZF.{u} 0 ∧ pair a y ∈ g0) := by
        ext p; simp only [fBase, mem_sep]
        refine and_congr_right fun _ ↦ ?_
        constructor
        · rintro ⟨a, y, rfl, h⟩
          exact ⟨pair (natZF 0) a, y, rfl, natZF 0, a, rfl, rfl, h⟩
        · rintro ⟨_, y, rfl, _, a, rfl, rfl, h⟩
          exact ⟨a, y, rfl, h⟩
      rw [hEq]
      exact hrc1 hD0.isRudimentary_sep
        ![(jensen δ).prod (basisStep u'), natZF.{u} 0, g0]
        (fun i ↦ by match i with
          | 0 => exact hrc1.prod_mem hJδ hBsJ
          | 1 => exact natZF_mem_jensen hδ1 0
          | 2 => exact hg0J)
    let fOpCell (i : Fin 17) (a y b z g : ZFSet.{u}) : ZFSet.{u} :=
      ZFSet.sep (fun _ ↦ pair a y ∈ g ∧ pair b z ∈ g)
        (singleton (pair (pair (natZF.{u} (i.val + 1)) (pair a b)) (basisOp i y z)))
    let fOp (i : Fin 17) : ZFSet.{u} :=
      ⋃ a : jensen δ, ⋃ y : u', ⋃ b : jensen δ, ⋃ z : u', fOpCell i a.val y.val b.val z.val g0
    have hfOpJ : ∀ i : Fin 17, fOp i ∈ jensen (δ + 1) := by
      intro i
      have hD0 : IsD0 6 (fun ws : Fin 6 → ZFSet.{u} ↦
          pair (ws 1) (ws 2) ∈ ws 5 ∧ pair (ws 3) (ws 4) ∈ ws 5) :=
        (isD0_pair_mem.relabel ![1, 2, 5]).and (isD0_pair_mem.relabel ![3, 4, 5])
      have hSepSingle : IsRudimentary (fun vs : Fin 5 → ZFSet.{u} ↦
          fOpCell i (vs 0) (vs 1) (vs 2) (vs 3) (vs 4)) := by
        have hS : IsRudimentary (fun vs : Fin 5 → ZFSet.{u} ↦
            singleton (pair (pair (natZF.{u} (i.val + 1)) (pair (vs 0) (vs 2)))
              (basisOp i (vs 1) (vs 3)))) :=
          (((isRudimentary_constNatOrdinal 5 (i.val + 1)).pair
            ((IsRudimentary.proj 0).pair (IsRudimentary.proj 2))).pair
            ((isRudimentary_basisOp.{u} i).comp (Hs := ![fun vs ↦ vs 1, fun vs ↦ vs 3])
              (fun k ↦ by match k with
                | 0 => exact IsRudimentary.proj 1
                | 1 => exact IsRudimentary.proj 3))).singleton
        exact (hD0.isRudimentary_sep.comp
          (Hs := ![fun vs ↦ singleton (pair (pair (natZF.{u} (i.val + 1)) (pair (vs 0) (vs 2)))
              (basisOp i (vs 1) (vs 3))),
            fun vs ↦ vs 0, fun vs ↦ vs 1, fun vs ↦ vs 2, fun vs ↦ vs 3, fun vs ↦ vs 4])
          (fun k ↦ by match k with
            | 0 => exact hS
            | 1 => exact IsRudimentary.proj 0
            | 2 => exact IsRudimentary.proj 1
            | 3 => exact IsRudimentary.proj 2
            | 4 => exact IsRudimentary.proj 3
            | 5 => exact IsRudimentary.proj 4)).congr fun _ ↦ rfl
      have hZ : IsRudimentary (fun vs : Fin 5 → ZFSet.{u} ↦
          ⋃ z : vs 0, fOpCell i (vs 1) (vs 2) (vs 3) z.val (vs 4)) :=
        (hSepSingle.reindex ![1, 2, 3, 0, 4]).biUnion.congr fun _ ↦ rfl
      have hB : IsRudimentary (fun vs : Fin 5 → ZFSet.{u} ↦
          ⋃ b : vs 0, ⋃ z : vs 1, fOpCell i (vs 2) (vs 3) b.val z.val (vs 4)) :=
        (hZ.reindex ![1, 2, 3, 0, 4]).biUnion.congr fun _ ↦ rfl
      have hY : IsRudimentary (fun vs : Fin 5 → ZFSet.{u} ↦
          ⋃ y : vs 0, ⋃ b : vs 1, ⋃ z : vs 2, fOpCell i (vs 3) y.val b.val z.val (vs 4)) :=
        (hB.reindex ![1, 2, 3, 0, 4]).biUnion.congr fun _ ↦ rfl
      have hA : IsRudimentary (fun vs : Fin 4 → ZFSet.{u} ↦
          ⋃ a : vs 0, ⋃ y : vs 2, ⋃ b : vs 1, ⋃ z : vs 2, fOpCell i a.val y.val b.val z.val
              (vs 3)) :=
        (hY.reindex (n := 4) ![2, 1, 2, 0, 3]).biUnion.congr fun _ ↦ rfl
      exact hrc1 hA ![jensen δ, jensen δ, u', g0]
        (fun k ↦ by match k with
          | 0 => exact hJδ | 1 => exact hJδ | 2 => exact hu'J | 3 => exact hg0J)
    let fOps : ZFSet.{u} := ⋃ i : Fin 17, fOp i
    have hfOpsJ : fOps ∈ jensen (δ + 1) := by
      have hFin : ∀ (k : ℕ) (S : Fin k → ZFSet.{u}), (∀ j, S j ∈ jensen (δ + 1)) →
          (⋃ j : Fin k, S j) ∈ jensen (δ + 1) := by
        intro k
        induction k with
        | zero =>
          intro S _
          have hE : (⋃ j : Fin 0, S j) = ∅ := by ext x; simp
          rw [hE]; exact hrc1.empty_mem
        | succ k ihk =>
          intro S hS
          have hEq : (⋃ j : Fin (k + 1), S j) = S 0 ∪ ⋃ j : Fin k, S j.succ := by
            ext x; simp only [mem_iUnion, mem_union]
            exact ⟨fun ⟨j, hj⟩ ↦ Fin.cases (motive := fun j ↦ x ∈ S j → _)
                (fun h0 ↦ Or.inl h0) (fun r hr ↦ Or.inr ⟨r, hr⟩) j hj,
              fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun ⟨r, hr⟩ ↦ ⟨r.succ, hr⟩)⟩
          rw [hEq]
          exact hrc1.union_mem (hS 0) (ihk _ fun j ↦ hS j.succ)
      exact hFin 17 fOp hfOpJ
    let f' : ZFSet.{u} := fBase ∪ fOps
    refine ⟨f', hrc1.union_mem hfBaseJ hfOpsJ, ?_, ?_, ?_⟩
    · intro p hp
      rcases mem_union.mp hp with hpB | hpO
      · exact sep_subset hpB
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hpO
        simp only [fOp, fOpCell, mem_iUnion, mem_sep, mem_singleton] at hi
        obtain ⟨⟨a, ha⟩, ⟨y, hy⟩, ⟨b, hb⟩, ⟨z, hz⟩, rfl, _, _⟩ := hi
        exact mem_prod.mpr ⟨_, hrcδ.pair_mem (natZF_mem_jensen hδ (i.val + 1))
          (hrcδ.pair_mem ha hb), _, basisOp_mem_basisStep i hy hz, rfl⟩
    · intro x y₁ y₂ h1 h2
      have hMem : ∀ {w : ZFSet.{u}}, pair x w ∈ f' →
          (∃ a, x = pair (natZF.{u} 0) a ∧ pair a w ∈ g0) ∨
          (∃ (i : Fin 17) (a y b z : ZFSet.{u}), x = pair (natZF.{u} (i.val + 1)) (pair a b) ∧
            w = basisOp i y z ∧ pair a y ∈ g0 ∧ pair b z ∈ g0) := by
        intro w hw
        rcases mem_union.mp hw with hwB | hwO
        · obtain ⟨a, y, heq, hg⟩ := (mem_sep.mp hwB).2
          rw [pair_inj] at heq
          exact Or.inl ⟨a, heq.1, heq.2 ▸ hg⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.mp hwO
          simp only [fOp, fOpCell, mem_iUnion, mem_sep, mem_singleton] at hi
          obtain ⟨⟨a, _⟩, ⟨y, _⟩, ⟨b, _⟩, ⟨z, _⟩, heq, hga, hgb⟩ := hi
          rw [pair_inj] at heq
          exact Or.inr ⟨i, a, y, b, z, heq.1, heq.2, hga, hgb⟩
      rcases hMem h1 with ⟨a₁, hx1, hg1⟩ | ⟨i₁, a₁, v₁, b₁, w₁, hx1, rfl, ha1, hb1⟩ <;>
      rcases hMem h2 with ⟨a₂, hx2, hg2⟩ | ⟨i₂, a₂, v₂, b₂, w₂, hx2, rfl, ha2, hb2⟩
      · have hpa := (pair_inj.mp (hx1.symm.trans hx2)).2
        subst hpa; exact hg0Sv a₁ y₁ y₂ hg1 hg2
      · have h0 := (pair_inj.mp (hx1.symm.trans hx2)).1
        rw [natZF_inj] at h0; omega
      · have h0 := (pair_inj.mp (hx1.symm.trans hx2)).1
        rw [natZF_inj] at h0; omega
      · have hEq := pair_inj.mp (hx1.symm.trans hx2)
        have hi : i₁ = i₂ := Fin.ext (by have := natZF_inj.mp hEq.1; omega)
        subst hi
        obtain ⟨rfl, rfl⟩ := pair_inj.mp hEq.2
        rw [hg0Sv a₁ v₁ v₂ ha1 ha2, hg0Sv b₁ w₁ w₂ hb1 hb2]
    · intro y hy
      rcases mem_basisStep_iff.mp hy with hyu' | ⟨i, v, hv, w, hw, rfl⟩
      · obtain ⟨a, haδ, hga⟩ := hg0Surj y hyu'
        refine ⟨pair (natZF 0) a, hrcδ.pair_mem (natZF_mem_jensen hδ 0) haδ,
          mem_union.mpr (Or.inl (mem_sep.mpr ⟨mem_prod.mpr
            ⟨_, hrcδ.pair_mem (natZF_mem_jensen hδ 0) haδ, y, subset_basisStep u' hyu', rfl⟩,
            a, y, rfl, hga⟩))⟩
      · obtain ⟨a, haδ, hga⟩ := hg0Surj v hv
        obtain ⟨b, hbδ, hgb⟩ := hg0Surj w hw
        refine ⟨pair (natZF (i.val + 1)) (pair a b),
          hrcδ.pair_mem (natZF_mem_jensen hδ (i.val + 1)) (hrcδ.pair_mem haδ hbδ),
          mem_union.mpr (Or.inr (mem_iUnion.mpr ⟨i, ?_⟩))⟩
        simp only [fOp, fOpCell, mem_iUnion, mem_sep, mem_singleton]
        exact ⟨⟨a, haδ⟩, ⟨v, hv⟩, ⟨b, hbδ⟩, ⟨w, hw⟩, rfl, hga, hgb⟩

/-! ### 2. `jensen ρ = StrictHullA ρ A Ords` and Fixed-Arity Packing -/

/-- Every element of `jensen ρ` (`0 < ρ`) belongs to `StrictHullA ρ A {ξ.toZFSet | ξ < ω * ρ}`. -/
theorem jensen_eq_strictHullA_ords {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} (hρ : 0 < ρ) :
    ∀ y ∈ jensen ρ,
      y ∈ StrictHullA ρ A {z : ZFSet.{u} | ∃ ξ < Ordinal.omega0 * ρ, z = ξ.toZFSet} := by
  let Ords : Set ZFSet.{u} := {z : ZFSet.{u} | ∃ ξ < Ordinal.omega0 * ρ, z = ξ.toZFSet}
  have hStage : ∀ μ < Ordinal.omega0 * ρ, sStage μ ∈ StrictHullA ρ A Ords := by
    intro μ hμ
    have hSJ : sStage μ ∈ jensen ρ := (sStage_sOrder_mem_jensen hμ).1
    have hFJ : sOrdSeq μ ∈ jensen ρ := sOrdSeq_mem_jensen hμ
    have hRJ : sOrder μ ∈ jensen ρ := (sStage_sOrder_mem_jensen hμ).2
    have hμJ : μ.toZFSet ∈ jensen ρ := toZFSet_mem_jensen_iff.mpr hμ
    let φ : Delta0A 3 :=
      Delta0A.bdEx (2 : Fin 3)
        (Delta0A.bdEx (Fin.last 3)
          (Delta0A.bdEx (2 : Fin 3).castSucc.castSucc
            (Delta0A.bdEx (Fin.last 5)
              ((d0AEqPair.mapVars ![(2 : Fin 7), 4, 6]).and
                (d0AIsStagePair.mapVars ![0, 4, 1, 6])))))
    have hφ : ∀ (y z : ZFSet.{u}), φ.Eval A (Fin.snoc (Fin.snoc ![μ.toZFSet] y) z) ↔
        ∃ F R, z = pair F R ∧ ∃ o : Ordinal.{u},
          μ.toZFSet = o.toZFSet ∧ F = sOrdSeq o ∧ y = sStage o ∧ R = sOrder o := by
      intro y z
      simp only [φ, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval,
        Fin.snoc_castSucc, Fin.snoc_last]
      constructor
      · rintro ⟨w₁, _, F, _, w₂, _, R, _, hP, hS⟩
        have h1 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc (Fin.snoc ![μ.toZFSet] y) z) w₁) F) w₂) R ∘ ![(2 : Fin 7), 4, 6] =
            ![z, F, R] := funext fun r ↦ by match r with | 0 => rfl | 1 => rfl | 2 => rfl
        have h2 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
            (Fin.snoc (Fin.snoc ![μ.toZFSet] y) z) w₁) F) w₂) R ∘ ![0, 4, 1, 6] =
            ![μ.toZFSet, F, y, R] := funext fun r ↦ by
          match r with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
        rw [h1, eval_d0A_eq_pair] at hP
        rw [h2, eval_d0A_isStagePair] at hS
        exact ⟨F, R, hP, hS⟩
      · rintro ⟨F, R, rfl, hS⟩
        refine ⟨{F}, mem_insert_iff.mpr (Or.inl rfl), F, mem_singleton.mpr rfl,
          {F, R}, mem_insert_of_mem _ (mem_singleton.mpr rfl),
          R, mem_insert_of_mem _ (mem_singleton.mpr rfl), ?_, ?_⟩
        · have h1 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
              (Fin.snoc (Fin.snoc ![μ.toZFSet] y) (pair F R)) {F}) F) {F, R}) R ∘
              ![(2 : Fin 7), 4, 6] = ![pair F R, F, R] := funext fun r ↦ by
            match r with | 0 => rfl | 1 => rfl | 2 => rfl
          rw [h1, eval_d0A_eq_pair]
        · have h2 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
              (Fin.snoc (Fin.snoc ![μ.toZFSet] y) (pair F R)) {F}) F) {F, R}) R ∘
              ![0, 4, 1, 6] = ![μ.toZFSet, F, y, R] := funext fun r ↦ by
            match r with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
          rw [h2, eval_d0A_isStagePair]
          exact hS
    have hex : ∃ y ∈ jensen ρ, ∃ z ∈ jensen ρ,
        φ.Eval A (Fin.snoc (Fin.snoc ![μ.toZFSet] y) z) :=
      ⟨sStage μ, hSJ, pair (sOrdSeq μ) (sOrder μ),
        (isRudClosedSet_jensen_of_pos hρ).pair_mem hFJ hRJ,
        (hφ _ _).mpr ⟨sOrdSeq μ, sOrder μ, rfl, μ, rfl, rfl, rfl, rfl⟩⟩
    obtain ⟨y, ⟨hyJ, u, huJ, hev⟩, _⟩ := unifDelta0A_exists_unique hρ φ hex
    obtain ⟨z, _, hφz⟩ := unifDelta0A_sound φ huJ hev
    obtain ⟨F, R, _, o, ho, _, hSy, _⟩ := (hφ y z).mp hφz
    have hμo : μ = o := Ordinal.toZFSet_injective ho
    subst hμo
    have hyEq : y = sStage μ := hSy
    rw [hyEq] at hyJ hev
    exact ⟨hyJ, 1, φ, ![μ.toZFSet], fun i ↦ by match i with | 0 => exact ⟨⟨μ, hμ, rfl⟩, hμJ⟩,
      u, huJ, hev⟩
  have hOp : ∀ (i : Fin 17) {a b : ZFSet.{u}},
      a ∈ StrictHullA ρ A Ords → b ∈ StrictHullA ρ A Ords →
      basisOp i a b ∈ jensen ρ → basisOp i a b ∈ StrictHullA ρ A Ords := by
    intro i a b ha hb habJ
    obtain ⟨φ, hφ⟩ := Delta0A.exists_delta0A_of_isD0 (isD0_eq_basisOp.{u} i)
    let ψ : Delta0A 4 := φ.mapVars ![2, 0, 1]
    have hψ : ∀ y z : ZFSet.{u},
        ψ.Eval A (Fin.snoc (Fin.snoc ![a, b] y) z) ↔ y = basisOp i a b := by
      intro y z
      simp only [ψ, Delta0A.mapVars_eval, hφ]
      rfl
    have hex : ∃ y ∈ jensen ρ, ∃ z ∈ jensen ρ, ψ.Eval A (Fin.snoc (Fin.snoc ![a, b] y) z) :=
      ⟨basisOp i a b, habJ, basisOp i a b, habJ, (hψ _ _).mpr rfl⟩
    obtain ⟨y, ⟨hyJ, u, huJ, hev⟩, _⟩ := unifDelta0A_exists_unique hρ ψ hex
    obtain ⟨z, _, hψz⟩ := unifDelta0A_sound ψ huJ hev
    have hyEq : y = basisOp i a b := (hψ y z).mp hψz
    rw [hyEq] at hyJ hev
    have hIn : basisOp i a b ∈ StrictHullA ρ A (StrictHullA ρ A Ords) :=
      ⟨hyJ, 2, ψ, ![a, b],
        fun k ↦ by match k with | 0 => exact ⟨ha, ha.1⟩ | 1 => exact ⟨hb, hb.1⟩, u, huJ, hev⟩
    rwa [strictHullA_idem hρ] at hIn
  have hMain : ∀ ν < Ordinal.omega0 * ρ, ∀ y ∈ sStage ν, y ∈ StrictHullA ρ A Ords := by
    intro ν
    induction ν using Ordinal.limitRecOn with
    | zero => intro _ y hy; rw [sStage_zero] at hy; exact (notMem_empty y hy).elim
    | add_one μ ih =>
      intro hμ1 y hy
      have hμlt : μ < Ordinal.omega0 * ρ := lt_trans (Order.lt_succ μ) hμ1
      have hIns : ∀ x ∈ insert (sStage μ) (sStage μ), x ∈ StrictHullA ρ A Ords := by
        intro x hx
        rcases mem_insert_iff.mp hx with rfl | hxS
        · exact hStage μ hμlt
        · exact ih hμlt x hxS
      rw [sStage_add_one, mem_basisStep_iff] at hy
      rcases hy with hyIns | ⟨i, a, ha, b, hb, rfl⟩
      · exact hIns y hyIns
      · have habJ : basisOp i a b ∈ jensen ρ :=
          sStage_omega0_mul ρ ▸ sStage_subset_of_le hμ1.le
            (sStage_add_one μ ▸ basisOp_mem_basisStep i ha hb)
        exact hOp i (hIns a ha) (hIns b hb) habJ
    | limit o ho ih =>
      intro holt y hy
      rw [sStage_of_isSuccLimit ho, mem_iUnion] at hy
      obtain ⟨⟨ξ, hξo⟩, hyξ⟩ := hy
      exact ih ξ hξo (lt_trans hξo holt) y hyξ
  intro y hy
  obtain ⟨ν, hν, hyν⟩ := exists_sStage_of_mem_jensen hρ hy
  exact hMain ν hν y hyν

/-- Unpacking a fixed-length right-nested tuple `vecToTuple xs` inside `Delta0A`:
given `φ : Delta0A (n + k)`, returns `ψ : Delta0A (k + 1)` such that
`ψ.Eval A (Fin.cons (vecToTuple xs) ys) ↔ φ.Eval A (Fin.append xs ys)`. -/
theorem exists_delta0A_pack_vec : ∀ {n k : ℕ} (φ : Delta0A (n + k)),
    ∃ ψ : Delta0A (k + 1), ∀ (A : Set ZFSet.{u}) (xs : Fin n → ZFSet.{u}) (ys : Fin k → ZFSet.{u}),
      ψ.Eval A (Fin.cons (vecToTuple xs) ys) ↔ φ.Eval A (Fin.append xs ys) := by
  intro n
  induction n with
  | zero =>
    intro k φ
    let f : Fin (0 + k) → Fin (k + 1) := fun i ↦ (Fin.cast (Nat.zero_add k) i).succ
    refine ⟨φ.mapVars f, fun A xs ys ↦ ?_⟩
    rw [Delta0A.mapVars_eval]
    refine iff_of_eq (congrArg (φ.Eval A) (funext fun i ↦ ?_))
    simp only [Function.comp_apply, f, Fin.cons_succ]
    have hEq : i = Fin.natAdd 0 (Fin.cast (Nat.zero_add k) i) := Fin.ext (by simp)
    conv_rhs => rw [hEq]
    rw [Fin.append_right]
  | succ n ih =>
    intro k φ
    let φ' : Delta0A (n + (k + 1)) := φ.mapVars (fun i ↦
      Fin.addCases (m := n + 1) (n := k)
        (fun a ↦ Fin.cases (Fin.natAdd n (0 : Fin (k + 1)))
          (fun b : Fin n ↦ Fin.castAdd (k + 1) b) a)
        (fun c : Fin k ↦ Fin.natAdd n c.succ) i)
    obtain ⟨ψ', hψ'⟩ := ih φ'
    let idxT : Fin (k + 1 + 4) := (0 : Fin (k + 1)).castSucc.castSucc.castSucc.castSucc
    let idxA : Fin (k + 1 + 4) := (Fin.last (k + 1 + 1)).castSucc.castSucc
    let idxB : Fin (k + 1 + 4) := Fin.last (k + 1 + 3)
    let fPair : Fin 3 → Fin (k + 1 + 4) := ![idxT, idxA, idxB]
    let fPsi : Fin (k + 1 + 1) → Fin (k + 1 + 4) :=
      Fin.cases idxB (Fin.cases idxA (fun j : Fin k ↦ j.succ.castSucc.castSucc.castSucc.castSucc))
    let body : Delta0A (k + 1 + 4) := (d0AEqPair.mapVars fPair).and (ψ'.mapVars fPsi)
    let ψ : Delta0A (k + 1) :=
      Delta0A.bdEx (0 : Fin (k + 1))
        (Delta0A.bdEx (Fin.last (k + 1))
          (Delta0A.bdEx (0 : Fin (k + 1)).castSucc.castSucc
            (Delta0A.bdEx (Fin.last (k + 1 + 2)) body)))
    refine ⟨ψ, fun A xs ys ↦ ?_⟩
    simp only [ψ, Delta0A.eval_bdEx, body, Delta0A.eval_and, Delta0A.mapVars_eval,
      Fin.snoc_castSucc, Fin.snoc_last]
    have hComp : ∀ w₁ a w₂ b : ZFSet.{u},
        let env := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.cons (vecToTuple xs) ys) w₁) a) w₂) b
        (env ∘ fPair = ![vecToTuple xs, a, b]) ∧
        (env ∘ fPsi = Fin.cons b (Fin.cons a ys)) := by
      intro w₁ a w₂ b
      refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_⟩
      · match r with
        | 0 => simp [fPair, idxT]
        | 1 => simp [fPair, idxA]
        | 2 => simp [fPair, idxB]
      · cases r using Fin.cases with
        | zero => simp only [Function.comp_apply, fPsi, idxB, Fin.cases_zero, Fin.snoc_last,
            Fin.cons_zero]
        | succ r1 =>
          cases r1 using Fin.cases with
          | zero => simp only [Function.comp_apply, fPsi, idxA, Fin.cases_succ, Fin.cases_zero,
              Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_succ, Fin.cons_zero]
          | succ j => simp only [Function.comp_apply, fPsi, Fin.cases_succ,
              Fin.snoc_castSucc, Fin.cons_succ]
    have hPhi' : ∀ (a : ZFSet.{u}) (xs' : Fin n → ZFSet.{u}),
        φ'.Eval A (Fin.append xs' (Fin.cons a ys)) ↔
          φ.Eval A (Fin.append (Fin.cons a xs') ys) := by
      intro a xs'
      simp only [φ', Delta0A.mapVars_eval]
      refine iff_of_eq (congrArg (φ.Eval A) (funext fun i ↦ ?_))
      cases i using Fin.addCases with
      | left r =>
        cases r using Fin.cases with
        | zero => simp
        | succ b => simp
      | right c => simp
    have hXsEq : Fin.cons (xs 0) (fun i : Fin n ↦ xs i.succ) = xs := by
      funext i; cases i using Fin.cases <;> rfl
    constructor
    · rintro ⟨w₁, _, a, _, w₂, _, b, _, hPair, hΨ⟩
      obtain ⟨h1, h2⟩ := hComp w₁ a w₂ b
      rw [h1, eval_d0A_eq_pair] at hPair
      rw [h2] at hΨ
      simp only [vecToTuple_succ, pair_inj] at hPair
      obtain ⟨rfl, rfl⟩ := hPair
      have := (hψ' A (fun i ↦ xs i.succ) (Fin.cons (xs 0) ys)).mp hΨ
      rwa [hPhi', hXsEq] at this
    · intro hφ
      have hφ' : φ'.Eval A (Fin.append (fun i ↦ xs i.succ) (Fin.cons (xs 0) ys)) := by
        rwa [hPhi', hXsEq]
      have hΨ := (hψ' A (fun i ↦ xs i.succ) (Fin.cons (xs 0) ys)).mpr hφ'
      let tail := vecToTuple (fun i : Fin n ↦ xs i.succ)
      refine ⟨{xs 0}, mem_insert_iff.mpr (Or.inl rfl), xs 0, mem_singleton.mpr rfl,
        {xs 0, tail}, mem_insert_of_mem _ (mem_singleton.mpr rfl),
        tail, mem_insert_of_mem _ (mem_singleton.mpr rfl), ?_, ?_⟩
      · rw [(hComp _ _ _ _).1, eval_d0A_eq_pair]; rfl
      · rw [(hComp _ _ _ _).2]; exact hΨ

/-- Packing `n` parameters + `m` parameters + `k` variables into `Delta0A (k + 2)`
evaluated at `Fin.cons (vecToTuple ps) (Fin.cons (vecToTuple xs) ys)`. -/
theorem exists_delta0A_pack_two_vecs {n m k : ℕ} (φ : Delta0A (n + m + k)) :
    ∃ ψ : Delta0A (k + 2),
      ∀ (A : Set ZFSet.{u}) (ps : Fin n → ZFSet.{u}) (xs : Fin m → ZFSet.{u})
        (ys : Fin k → ZFSet.{u}),
        ψ.Eval A (Fin.cons (vecToTuple ps) (Fin.cons (vecToTuple xs) ys)) ↔
          φ.Eval A (Fin.append (Fin.append ps xs) ys) := by
  have hAssoc : n + m + k = n + (m + k) := Nat.add_assoc n m k
  let φ₁ : Delta0A (n + (m + k)) := φ.mapVars (Fin.cast hAssoc)
  obtain ⟨ψ₁, hψ₁⟩ := exists_delta0A_pack_vec φ₁
  let fRot : Fin ((m + k) + 1) → Fin (m + (k + 1)) :=
    Fin.cases (Fin.natAdd m (0 : Fin (k + 1)))
      (Fin.addCases (m := m) (n := k) (fun j ↦ Fin.castAdd (k + 1) j)
        (fun r ↦ Fin.natAdd m r.succ))
  obtain ⟨ψ₂, hψ₂⟩ := exists_delta0A_pack_vec (ψ₁.mapVars fRot)
  let fSwap : Fin ((k + 1) + 1) → Fin (k + 2) :=
    Fin.cases (0 : Fin (k + 1)).succ
      (Fin.cases (0 : Fin (k + 2)) (fun r : Fin k ↦ r.succ.succ))
  refine ⟨ψ₂.mapVars fSwap, fun A ps xs ys ↦ ?_⟩
  rw [Delta0A.mapVars_eval]
  have hSw : Fin.cons (vecToTuple ps) (Fin.cons (vecToTuple xs) ys) ∘ fSwap =
      Fin.cons (vecToTuple xs) (Fin.cons (vecToTuple ps) ys) := by
    funext i
    cases i using Fin.cases with
    | zero => simp only [Function.comp_apply, fSwap, Fin.cases_zero, Fin.cons_zero, Fin.cons_succ]
    | succ i1 =>
      cases i1 using Fin.cases with
      | zero => simp only [Function.comp_apply, fSwap, Fin.cases_succ, Fin.cases_zero,
          Fin.cons_zero, Fin.cons_succ]
      | succ r => simp only [Function.comp_apply, fSwap, Fin.cases_succ, Fin.cons_succ]
  rw [hSw, hψ₂, Delta0A.mapVars_eval]
  have hR : Fin.append xs (Fin.cons (vecToTuple ps) ys) ∘ fRot =
      Fin.cons (vecToTuple ps) (Fin.append xs ys) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [fRot]
    | succ i1 =>
      cases i1 using Fin.addCases with
      | left j => simp [fRot]
      | right r => simp [fRot]
  rw [hR, hψ₁]
  simp only [φ₁, Delta0A.mapVars_eval]
  refine iff_of_eq (congrArg (φ.Eval A) (funext fun i ↦ ?_))
  cases i using Fin.addCases with
  | left a =>
    cases a using Fin.addCases with
    | left p =>
      have h1 : Fin.cast hAssoc (Fin.castAdd k (Fin.castAdd m p)) = Fin.castAdd (m + k) p :=
        Fin.ext rfl
      simp only [Function.comp_apply, h1, Fin.append_left]
    | right j =>
      have h1 : Fin.cast hAssoc (Fin.castAdd k (Fin.natAdd n j)) =
          Fin.natAdd n (Fin.castAdd k j) := Fin.ext (by simp)
      simp only [Function.comp_apply, h1, Fin.append_right, Fin.append_left]
  | right r =>
    have h1 : Fin.cast hAssoc (Fin.natAdd (n + m) r) = Fin.natAdd n (Fin.natAdd m r) :=
      Fin.ext (by simp [Nat.add_assoc])
    simp only [Function.comp_apply, h1, Fin.append_right]

end ZFSet
