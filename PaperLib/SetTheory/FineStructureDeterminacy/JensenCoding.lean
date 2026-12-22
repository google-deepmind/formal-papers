module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenDeltaZero

/-!
# Inner-Model Absoluteness of $J_\alpha$ and Gödel Coding of $\mathcal{L}_\in$

Establishes inner-model closure for Jensen's $S$-hierarchy and builds a $\Delta_0$-definable
Gödel coding of `FirstOrder.Language.set` formulas, finite variable assignments, and Tarski
satisfaction over any set `u : ZFSet.{u}`.

## Main declarations
* `ZFSet.sOrdSeq_mem_of_isInnerModel`, `ZFSet.jensen_mem_of_isInnerModel`,
  `ZFSet.jensenClass_subset_of_isInnerModel`: every inner model contains `jensenClass`.
* `ZFSet.natZF`, `ZFSet.codeBot`, `ZFSet.codeEq`, `ZFSet.codeMem`, `ZFSet.codeImp`,
  `ZFSet.codeAll`, `ZFSet.formStage`, `ZFSet.formSeq`, `ZFSet.formAll`.
* `ZFSet.IsFinSeq`, `ZFSet.encodeTuple`, `ZFSet.finSeqs`, `ZFSet.IsExt`, `ZFSet.IsFinSeqs`.
* `ZFSet.satStage`, `ZFSet.satTable`, `ZFSet.satAll`, `ZFSet.codeBF`, `ZFSet.decodeBF`,
  `ZFSet.mem_definablePowerset_iff_satTable`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

/-! ### 1. Inner-Model Absoluteness of `sOrdSeq` and `jensenClass` -/

private lemma pair_mem_of_isTransitiveClass {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {a b : ZFSet.{u}} (h : pair a b ∈ M) : a ∈ M ∧ b ∈ M := by
  have h1 : ({a} : ZFSet.{u}) ∈ M := hM.mem_of_mem h (by simp [pair])
  have h2 : ({a, b} : ZFSet.{u}) ∈ M := hM.mem_of_mem h (by simp [pair])
  exact ⟨hM.mem_of_mem h1 (mem_singleton.mpr rfl), hM.mem_of_mem h2 (by simp)⟩

private lemma mem_sUnion_sUnion_of_pair_mem {a x y : ZFSet.{u}} (h : pair x y ∈ a) :
    x ∈ ⋃₀ (⋃₀ a) ∧ y ∈ ⋃₀ (⋃₀ a) :=
  ⟨mem_sUnion.mpr
      ⟨{x}, mem_sUnion.mpr ⟨pair x y, h, by simp [pair]⟩, mem_singleton.mpr rfl⟩,
    mem_sUnion.mpr ⟨{x, y}, mem_sUnion.mpr ⟨pair x y, h, by simp [pair]⟩, by simp⟩⟩

theorem zfDom_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {a : ZFSet.{u}} (ha : a ∈ M) : zfDom a ∈ M := by
  have hP : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ ∃ u v, pair u v ∈ xs 1 ∧ u = xs 0) :=
    IsD0.bdEx_pair_mem 1 (IsD0.of_eq 0 2)
  have hEq : zfDom a = (⋃₀ (⋃₀ a)).sep (fun x ↦ ∃ u v, pair u v ∈ a ∧ u = x) := by
    ext x; simp only [mem_zfDom_iff, mem_sep]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨(mem_sUnion_sUnion_of_pair_mem hy).1, x, y, hy, rfl⟩,
      fun ⟨_, _, y, hy, hx⟩ ↦ ⟨y, hx ▸ hy⟩⟩
  rw [hEq]
  exact hP.sep_mem_of_comprehension hM.isTransitiveClass hM.satisfiesComprehension
    (hM.isRudimentaryClosed.sUnion_mem (hM.isRudimentaryClosed.sUnion_mem ha)) ![⟨a, ha⟩]

theorem zfRan_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {a : ZFSet.{u}} (ha : a ∈ M) : zfRan a ∈ M := by
  have hP : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ ∃ u v, pair u v ∈ xs 1 ∧ v = xs 0) :=
    IsD0.bdEx_pair_mem 1 (IsD0.of_eq 1 2)
  have hEq : zfRan a = (⋃₀ (⋃₀ a)).sep (fun y ↦ ∃ u v, pair u v ∈ a ∧ v = y) := by
    ext y; simp only [mem_zfRan_iff, mem_sep]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨(mem_sUnion_sUnion_of_pair_mem hx).2, x, y, hx, rfl⟩,
      fun ⟨_, x, _, hx, hy⟩ ↦ ⟨x, hy ▸ hx⟩⟩
  rw [hEq]
  exact hP.sep_mem_of_comprehension hM.isTransitiveClass hM.satisfiesComprehension
    (hM.isRudimentaryClosed.sUnion_mem (hM.isRudimentaryClosed.sUnion_mem ha)) ![⟨a, ha⟩]

private lemma zfImg_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {a b : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M) : zfImg a b ∈ M := by
  have hP : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ pair (xs 2) (xs 0) ∈ xs 1) :=
    isD0_pair_mem.relabel ![2, 0, 1]
  have hEq : zfImg a b = (⋃₀ (⋃₀ a)).sep (fun y ↦ pair b y ∈ a) := by
    ext y; simp only [mem_zfImg_iff, mem_sep]
    exact ⟨fun h ↦ ⟨(mem_sUnion_sUnion_of_pair_mem h).2, h⟩, fun h ↦ h.2⟩
  rw [hEq]
  exact hP.sep_mem_of_comprehension hM.isTransitiveClass hM.satisfiesComprehension
    (hM.isRudimentaryClosed.sUnion_mem (hM.isRudimentaryClosed.sUnion_mem ha))
    ![⟨a, ha⟩, ⟨b, hb⟩]

private lemma basisOp_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    (i : Fin 17) {a b : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M) : basisOp i a b ∈ M := by
  have htr := hM.isTransitiveClass
  have hrc := hM.isRudimentaryClosed
  have hcomp := hM.satisfiesComprehension
  have hua : ⋃₀ (⋃₀ a) ∈ M := hrc.sUnion_mem (hrc.sUnion_mem ha)
  have hub : ⋃₀ (⋃₀ b) ∈ M := hrc.sUnion_mem (hrc.sUnion_mem hb)
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => simpa [basisOp_def] using hrc.upair_mem ha hb
  | 1 => simpa [basisOp_def] using hrc.pair_mem ha hb
  | 2 => simpa [basisOp_def] using hrc.sdiff_mem ha hb
  | 3 => simpa [basisOp_def] using hrc.union_mem ha hb
  | 4 => simpa [basisOp_def] using hrc.sUnion_mem ha
  | 5 => simpa [basisOp_def] using hrc.prod_mem ha hb
  | 6 => simpa [basisOp_def] using zfDom_mem_of_isInnerModel hM ha
  | 7 => simpa [basisOp_def] using zfRan_mem_of_isInnerModel hM ha
  | 8 =>
    have hP : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦
        ∃ x y, xs 0 = pair x y ∧ pair y x ∈ xs 1) :=
      IsD0.bdEx_eq_pair 0 (isD0_pair_mem.relabel ![1, 0, 3])
    have hEq : zfSwap a = (prod (⋃₀ (⋃₀ a)) (⋃₀ (⋃₀ a))).sep
        (fun z ↦ ∃ x y, z = pair x y ∧ pair y x ∈ a) := by
      ext z; simp only [mem_zfSwap_iff, mem_sep]
      constructor
      · rintro ⟨x, y, hxy, rfl⟩
        exact ⟨pair_mem_prod.mpr ⟨(mem_sUnion_sUnion_of_pair_mem hxy).2,
          (mem_sUnion_sUnion_of_pair_mem hxy).1⟩, y, x, rfl, hxy⟩
      · rintro ⟨_, x, y, rfl, hyx⟩; exact ⟨y, x, hyx, rfl⟩
    rw [basisOp_def]; dsimp only; rw [hEq]
    exact hP.sep_mem_of_comprehension htr hcomp (hrc.prod_mem hua hua) ![⟨a, ha⟩]
  | 9 =>
    have hP : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦
        ∃ p x, xs 0 = pair p x ∧ p ∈ xs 1 ∧ ∃ u v, p = pair u v ∧ u = x) :=
      IsD0.bdEx_eq_pair 0 ((IsD0.of_mem 0 3).and (IsD0.bdEx_eq_pair 0 (IsD0.of_eq 0 3)))
    have hEq : zfFstRel a = (prod a (⋃₀ (⋃₀ a))).sep
        (fun z ↦ ∃ p x, z = pair p x ∧ p ∈ a ∧ ∃ u v, p = pair u v ∧ u = x) := by
      ext z; simp only [mem_zfFstRel_iff, mem_sep]
      constructor
      · rintro ⟨x, y, hxy, rfl⟩
        exact ⟨pair_mem_prod.mpr ⟨hxy, (mem_sUnion_sUnion_of_pair_mem hxy).1⟩,
          pair x y, x, rfl, hxy, x, y, rfl, rfl⟩
      · rintro ⟨_, _, x, rfl, hp, u, v, rfl, rfl⟩; exact ⟨u, v, hp, rfl⟩
    rw [basisOp_def]; dsimp only; rw [hEq]
    exact hP.sep_mem_of_comprehension htr hcomp (hrc.prod_mem ha hua) ![⟨a, ha⟩]
  | 10 =>
    have hP : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦
        ∃ p y, xs 0 = pair p y ∧ p ∈ xs 1 ∧ ∃ u v, p = pair u v ∧ v = y) :=
      IsD0.bdEx_eq_pair 0 ((IsD0.of_mem 0 3).and (IsD0.bdEx_eq_pair 0 (IsD0.of_eq 1 3)))
    have hEq : zfSndRel a = (prod a (⋃₀ (⋃₀ a))).sep
        (fun z ↦ ∃ p y, z = pair p y ∧ p ∈ a ∧ ∃ u v, p = pair u v ∧ v = y) := by
      ext z; simp only [mem_zfSndRel_iff, mem_sep]
      constructor
      · rintro ⟨x, y, hxy, rfl⟩
        exact ⟨pair_mem_prod.mpr ⟨hxy, (mem_sUnion_sUnion_of_pair_mem hxy).2⟩,
          pair x y, y, rfl, hxy, x, y, rfl, rfl⟩
      · rintro ⟨_, _, y, rfl, hp, u, v, rfl, rfl⟩; exact ⟨u, v, hp, rfl⟩
    rw [basisOp_def]; dsimp only; rw [hEq]
    exact hP.sep_mem_of_comprehension htr hcomp (hrc.prod_mem ha hua) ![⟨a, ha⟩]
  | 11 =>
    have hP : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦
        ∃ x z, xs 0 = pair x z ∧ ∃ u v, pair u v ∈ xs 1 ∧ u = x ∧ pair v z ∈ xs 2) :=
      IsD0.bdEx_eq_pair 0 <| IsD0.bdEx_pair_mem 3 <|
        (IsD0.of_eq 0 2).and (isD0_pair_mem.relabel ![1, 3, 6])
    have hEq : zfRelComp a b = (prod (⋃₀ (⋃₀ a)) (⋃₀ (⋃₀ b))).sep
        (fun w ↦ ∃ x z, w = pair x z ∧
          ∃ u v, pair u v ∈ a ∧ u = x ∧ pair v z ∈ b) := by
      ext w; simp only [mem_zfRelComp_iff, mem_sep]
      constructor
      · rintro ⟨x, y, z, hxy, hyz, rfl⟩
        exact ⟨pair_mem_prod.mpr ⟨(mem_sUnion_sUnion_of_pair_mem hxy).1,
          (mem_sUnion_sUnion_of_pair_mem hyz).2⟩, x, z, rfl, x, y, hxy, rfl, hyz⟩
      · rintro ⟨_, x, z, rfl, u, y, hxy, rfl, hyz⟩; exact ⟨u, y, z, hxy, hyz, rfl⟩
    rw [basisOp_def]; dsimp only; rw [hEq]
    exact hP.sep_mem_of_comprehension htr hcomp (hrc.prod_mem hua hub) ![⟨a, ha⟩, ⟨b, hb⟩]
  | 12 =>
    have hP : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦
        ∃ x w, xs 0 = pair x w ∧ ∃ u v, pair u v ∈ xs 1 ∧ u = x ∧ w ∈ v) :=
      IsD0.bdEx_eq_pair 0 <| IsD0.bdEx_pair_mem 3 <| (IsD0.of_eq 0 2).and (IsD0.of_mem 3 1)
    have hEq : zfFlat a = (prod (⋃₀ (⋃₀ a)) (⋃₀ (⋃₀ (⋃₀ a)))).sep
        (fun z ↦ ∃ x w, z = pair x w ∧ ∃ u v, pair u v ∈ a ∧ u = x ∧ w ∈ v) := by
      ext z; simp only [mem_zfFlat_iff, mem_sep]
      constructor
      · rintro ⟨x, y, w, hxy, hwy, rfl⟩
        exact ⟨pair_mem_prod.mpr ⟨(mem_sUnion_sUnion_of_pair_mem hxy).1,
          mem_sUnion.mpr ⟨y, (mem_sUnion_sUnion_of_pair_mem hxy).2, hwy⟩⟩,
          x, w, rfl, x, y, hxy, rfl, hwy⟩
      · rintro ⟨_, x, w, rfl, u, y, hxy, rfl, hwy⟩; exact ⟨u, y, w, hxy, hwy, rfl⟩
    rw [basisOp_def]; dsimp only; rw [hEq]
    exact hP.sep_mem_of_comprehension htr hcomp
      (hrc.prod_mem hua (hrc.sUnion_mem hua)) ![⟨a, ha⟩]
  | 13 => simpa [basisOp_def] using zfImg_mem_of_isInnerModel hM ha hb
  | 14 => simpa [basisOp_def] using hrc.upair_mem hb (zfImg_mem_of_isInnerModel hM ha hb)
  | 15 => simpa [basisOp_def] using hrc.pair_mem hb (zfImg_mem_of_isInnerModel hM ha hb)
  | 16 =>
    have hP : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ xs 1 = basisOp 15 (xs 2) (xs 0)) :=
      (isD0_eq_basisOp 15).relabel ![1, 2, 0]
    obtain ⟨S, hSM, hS⟩ := hP.replacement_mem hM ha ![⟨b, hb⟩] fun x hx ↦ by
      have hxM := htr.mem_of_mem ha hx
      have h15 : basisOp 15 b x ∈ M := by
        simpa [basisOp_def] using hrc.pair_mem hxM (zfImg_mem_of_isInnerModel hM hb hxM)
      exact ⟨basisOp 15 b x, ⟨h15, rfl⟩, fun y hy ↦ hy.2⟩
    have hEq : zfFiberGraph a b = S := by
      ext z; rw [mem_zfFiberGraph_iff, hS]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hxM := htr.mem_of_mem ha hx
        exact ⟨hrc.pair_mem hxM (zfImg_mem_of_isInnerModel hM hb hxM), x, hx, rfl⟩
      · rintro ⟨_, x, hx, hz⟩; exact ⟨x, hx, hz⟩
    rw [basisOp_def]; dsimp only; rwa [hEq]
  | _ + 17 => omega

private lemma basisStep_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {u : ZFSet.{u}} (hu : u ∈ M) : basisStep u ∈ M := by
  have htr := hM.isTransitiveClass
  have hrc := hM.isRudimentaryClosed
  have him : ∀ i : Fin 17, ∃ S ∈ M,
      ∀ z, z ∈ S ↔ ∃ a ∈ u, ∃ b ∈ u, z = basisOp i a b := fun i ↦ by
    have hP : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦
        ∃ a b, xs 0 = pair a b ∧ xs 1 = basisOp i a b) :=
      IsD0.bdEx_eq_pair 0 ((isD0_eq_basisOp i).relabel ![3, 0, 1])
    obtain ⟨S, hSM, hS⟩ := hP.replacement_mem hM (hrc.prod_mem hu hu) Fin.elim0 fun p hp ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hp
      refine ⟨basisOp i a b, ⟨basisOp_mem_of_isInnerModel hM i (htr.mem_of_mem hu ha)
        (htr.mem_of_mem hu hb), a, b, rfl, rfl⟩, ?_⟩
      rintro y ⟨_, a', b', hp', rfl⟩
      obtain ⟨rfl, rfl⟩ := pair_injective hp'; rfl
    refine ⟨S, hSM, fun z ↦ (hS z).trans ?_⟩
    constructor
    · rintro ⟨_, p, hp, a, b, rfl, rfl⟩
      obtain ⟨ha, hb⟩ := pair_mem_prod.mp hp
      exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨basisOp_mem_of_isInnerModel hM i (htr.mem_of_mem hu ha) (htr.mem_of_mem hu hb),
        pair a b, pair_mem_prod.mpr ⟨ha, hb⟩, a, b, rfl, rfl⟩
  have hall : ∀ k : ℕ, k ≤ 17 → ∃ T ∈ M,
      ∀ z, z ∈ T ↔ ∃ (i : Fin 17), i.val < k ∧
        ∃ a ∈ u, ∃ b ∈ u, z = basisOp i a b := by
    intro k
    induction k with
    | zero => intro _; exact ⟨∅, hrc.empty_mem, fun z ↦ by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨T, hTM, hT⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨S, hSM, hS⟩ := him ⟨k, hk⟩
      refine ⟨T ∪ S, hrc.union_mem hTM hSM, fun z ↦ ?_⟩
      rw [mem_union, hT, hS]
      constructor
      · rintro (⟨i, hi, h⟩ | ⟨a, ha, b, hb, h⟩)
        · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
        · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, a, ha, b, hb, h⟩
      · rintro ⟨i, hi, a, ha, b, hb, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact Or.inl ⟨i, hlt, a, ha, b, hb, h⟩
        · refine Or.inr ⟨a, ha, b, hb, ?_⟩
          rwa [show (⟨k, hk⟩ : Fin 17) = i from Fin.ext heq.symm]
  obtain ⟨T, hTM, hT⟩ := hall 17 le_rfl
  have hEq : basisStep u = u ∪ T := by
    ext z; rw [mem_basisStep_iff, mem_union, hT]
    exact or_congr_right ⟨fun ⟨i, h⟩ ↦ ⟨i, i.isLt, h⟩, fun ⟨i, _, h⟩ ↦ ⟨i, h⟩⟩
  exact hEq ▸ hrc.union_mem hu hTM

/-- Every inner model `M` contains `sOrdSeq ν` for every ordinal `ν`. -/
theorem sOrdSeq_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel) (ν : Ordinal.{u}) :
    sOrdSeq ν ∈ M := by
  have htr := hM.isTransitiveClass
  have hrc := hM.isRudimentaryClosed
  induction ν using Ordinal.limitRecOn with
  | zero =>
    rw [sOrdSeq_zero]
    exact hrc.singleton_mem (hrc.pair_mem hrc.empty_mem (hrc.pair_mem hrc.empty_mem hrc.empty_mem))
  | add_one ν ih =>
    rw [sOrdSeq_add_one]
    have hpm : pair ν.toZFSet (pair (sStage ν) (sOrder ν)) ∈ M :=
      htr.mem_of_mem ih (pair_mem_sOrdSeq_iff.mpr ⟨le_rfl, rfl⟩)
    obtain ⟨hs, hr⟩ :=
      pair_mem_of_isTransitiveClass htr (pair_mem_of_isTransitiveClass htr hpm).2
    have hu : insert (sStage ν) (sStage ν) ∈ M := hrc.insert_mem hs hs
    have hs' : sStage (ν + 1) ∈ M := by
      rw [sStage_add_one]; exact basisStep_mem_of_isInnerModel hM hu
    have hr' : sOrder (ν + 1) ∈ M := by
      have hP : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦
          ∃ x y, xs 0 = pair x y ∧
            pair x y ∈ sNextOrder (insert (xs 1) (xs 1)) (xs 2 ∪ prod (xs 1) {xs 1})) :=
        IsD0.bdEx_eq_pair 0 (isD0_pair_mem_sNextOrder_succ.relabel ![0, 1, 3, 4])
      have hEq : sOrder (ν + 1) = (prod (sStage (ν + 1)) (sStage (ν + 1))).sep
          (fun p ↦ ∃ x y, p = pair x y ∧
            pair x y ∈ sNextOrder (insert (sStage ν) (sStage ν))
              (sOrder ν ∪ prod (sStage ν) {sStage ν})) := by
        rw [sOrder_add_one, sStage_add_one]; ext p; simp only [mem_sep]
        constructor
        · intro hp
          obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp (sep_subset (sNextOrder_def _ _ ▸ hp))
          exact ⟨pair_mem_prod.mpr ⟨hx, hy⟩, x, y, rfl, hp⟩
        · rintro ⟨_, x, y, rfl, hp⟩; exact hp
      rw [hEq]
      exact hP.sep_mem_of_comprehension htr hM.satisfiesComprehension
        (hrc.prod_mem hs' hs') ![⟨sStage ν, hs⟩, ⟨sOrder ν, hr⟩]
    exact hrc.insert_mem (hrc.pair_mem (hM.toZFSet_mem (ν + 1)) (hrc.pair_mem hs' hr')) ih
  | limit o ho ih =>
    obtain ⟨S, hSM, hS⟩ := isD0_isSOrdSeq.replacement_mem hM (hM.toZFSet_mem o) Fin.elim0
      fun a ha ↦ by
        obtain ⟨ξ, hξ, haEq⟩ := Ordinal.mem_toZFSet_iff.mp ha
        refine ⟨sOrdSeq ξ, ⟨ih ξ hξ, isSOrdSeq_iff.mpr ⟨ξ, haEq.symm, rfl⟩⟩, ?_⟩
        rintro b ⟨_, hb⟩
        obtain ⟨η, hη, rfl⟩ := isSOrdSeq_iff.mp hb
        rw [Ordinal.toZFSet_injective (hη.symm.trans haEq.symm)]
    have hU_eq : ⋃₀ S = ⋃ ξ : Set.Iio o, sOrdSeq ξ.val := by
      ext p; simp only [mem_sUnion, mem_iUnion]
      constructor
      · rintro ⟨F, hFS, hpF⟩
        obtain ⟨_, a, ha, hseq⟩ := (hS F).mp hFS
        obtain ⟨ξ, hξ, haEq⟩ := Ordinal.mem_toZFSet_iff.mp ha
        obtain ⟨η, hη, rfl⟩ := isSOrdSeq_iff.mp hseq
        exact ⟨⟨ξ, hξ⟩, Ordinal.toZFSet_injective (hη.symm.trans haEq.symm) ▸ hpF⟩
      · rintro ⟨⟨ξ, hξ⟩, hp⟩
        exact ⟨sOrdSeq ξ, (hS _).mpr ⟨ih ξ hξ, ξ.toZFSet,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ, isSOrdSeq_iff.mpr ⟨ξ, rfl, rfl⟩⟩, hp⟩
    have hUM : ⋃ ξ : Set.Iio o, sOrdSeq ξ.val ∈ M := hU_eq ▸ hrc.sUnion_mem hSM
    set U := ⋃ ξ : Set.Iio o, sOrdSeq ξ.val
    have hsEq : sStage o = ⋃₀ (zfDom (zfRan U)) := by
      rw [sStage_of_isSuccLimit ho]; ext x
      simp only [mem_iUnion, mem_sUnion, mem_zfDom_iff, mem_zfRan_iff, U, mem_sOrdSeq_iff]
      constructor
      · rintro ⟨⟨ξ, hξ⟩, hx⟩
        exact ⟨sStage ξ, ⟨sOrder ξ, ξ.toZFSet, ⟨⟨ξ, hξ⟩, ξ, le_rfl, rfl⟩⟩, hx⟩
      · rintro ⟨s, ⟨r, ξz, ⟨⟨ζ, hζ⟩, η, hηζ, hp⟩⟩, hxs⟩
        obtain ⟨_, hp2⟩ := pair_injective hp
        obtain ⟨rfl, _⟩ := pair_injective hp2
        exact ⟨⟨η, hηζ.trans_lt hζ⟩, hxs⟩
    have hrEq : sOrder o = ⋃₀ (zfRan (zfRan U)) := by
      rw [sOrder_of_isSuccLimit ho]; ext x
      simp only [mem_iUnion, mem_sUnion, mem_zfRan_iff, U, mem_sOrdSeq_iff]
      constructor
      · rintro ⟨⟨ξ, hξ⟩, hx⟩
        exact ⟨sOrder ξ, ⟨sStage ξ, ξ.toZFSet, ⟨⟨ξ, hξ⟩, ξ, le_rfl, rfl⟩⟩, hx⟩
      · rintro ⟨r, ⟨s, ξz, ⟨⟨ζ, hζ⟩, η, hηζ, hp⟩⟩, hxr⟩
        obtain ⟨_, hp2⟩ := pair_injective hp
        obtain ⟨_, rfl⟩ := pair_injective hp2
        exact ⟨⟨η, hηζ.trans_lt hζ⟩, hxr⟩
    have hRanU : zfRan U ∈ M := zfRan_mem_of_isInnerModel hM hUM
    have hsM : sStage o ∈ M := hsEq ▸ hrc.sUnion_mem (zfDom_mem_of_isInnerModel hM hRanU)
    have hrM : sOrder o ∈ M := hrEq ▸ hrc.sUnion_mem (zfRan_mem_of_isInnerModel hM hRanU)
    rw [sOrdSeq_of_isSuccLimit ho]
    exact hrc.insert_mem (hrc.pair_mem (hM.toZFSet_mem o) (hrc.pair_mem hsM hrM)) hUM

/-- Every inner model `M` contains every Jensen level `jensen α`. -/
theorem jensen_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel) (α : Ordinal.{u}) :
    jensen α ∈ M := by
  have h1 := sOrdSeq_mem_of_isInnerModel hM (Ordinal.omega0 * α)
  have h2 : pair (Ordinal.omega0 * α).toZFSet
      (pair (sStage (Ordinal.omega0 * α)) (sOrder (Ordinal.omega0 * α))) ∈ M :=
    hM.isTransitiveClass.mem_of_mem h1 (pair_mem_sOrdSeq_iff.mpr ⟨le_rfl, rfl⟩)
  have h4 : sStage (Ordinal.omega0 * α) ∈ M :=
    (pair_mem_of_isTransitiveClass hM.isTransitiveClass
      (pair_mem_of_isTransitiveClass hM.isTransitiveClass h2).2).1
  rwa [sStage_omega0_mul] at h4

/-- Every inner model `M` contains Jensen's constructible universe `jensenClass`. -/
theorem jensenClass_subset_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel) :
    jensenClass.{u} ⊆ M := fun _ hx ↦ by
  obtain ⟨α, hα⟩ := mem_jensenClass_iff.mp hx
  exact hM.isTransitiveClass.mem_of_mem (jensen_mem_of_isInnerModel hM α) hα

/-! ### 2. Gödel Coding of $\mathcal{L}_\in$ Formulas and Finite Assignments -/

/-- Canonical embedding of `ℕ` as finite von Neumann ordinals in `ZFSet.{u}`. -/
noncomputable def natZF (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

theorem natZF_def (n : ℕ) : natZF.{u} n = (n : Ordinal.{u}).toZFSet := rfl

@[simp] theorem natZF_zero : natZF.{u} 0 = ∅ := by simp [natZF_def]

theorem natZF_succ (n : ℕ) : natZF.{u} (n + 1) = insert (natZF n) (natZF n) := by
  rw [natZF_def, Nat.cast_add, Nat.cast_one, toZFSet_add_one_eq_insert, natZF_def]

theorem natZF_injective : Function.Injective natZF.{u} := fun _ _ h ↦
  Nat.cast_injective (Ordinal.toZFSet_injective h)

@[simp] theorem natZF_inj {m n : ℕ} : natZF.{u} m = natZF.{u} n ↔ m = n :=
  natZF_injective.eq_iff

theorem natZF_mem_omega (n : ℕ) : natZF.{u} n ∈ ZFSet.omega := by
  rw [natZF_def, omega_eq_toZFSet_omega0, Ordinal.toZFSet_mem_toZFSet_iff]
  exact Ordinal.natCast_lt_omega0 n

theorem mem_omega_iff_natZF {x : ZFSet.{u}} : x ∈ ZFSet.omega ↔ ∃ n : ℕ, x = natZF n := by
  rw [omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hξ
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩; exact ⟨n, Ordinal.natCast_lt_omega0 n, rfl⟩

theorem mem_natZF_iff {n : ℕ} {x : ZFSet.{u}} :
    x ∈ natZF n ↔ ∃ k < n, x = natZF k := by
  rw [natZF_def, Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (hξ.trans (Ordinal.natCast_lt_omega0 n))
    exact ⟨k, Nat.cast_lt.mp hξ, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, Nat.cast_lt.mpr hk, rfl⟩

@[simp] theorem natZF_mem_natZF_iff {k n : ℕ} : natZF.{u} k ∈ natZF.{u} n ↔ k < n := by
  rw [mem_natZF_iff]
  exact ⟨fun ⟨j, hj, h⟩ ↦ natZF_injective h ▸ hj, fun h ↦ ⟨k, h, rfl⟩⟩

/-- For each concrete `n : ℕ`, `xs 0 = natZF n` is $\Delta_0$-definable. -/
theorem isD0_eq_natZF (n : ℕ) : IsD0 1 (fun xs : Fin 1 → ZFSet.{u} ↦ xs 0 = natZF n) := by
  induction n with
  | zero => exact isD0_eq_empty.congr fun xs ↦ by simp
  | succ n ih =>
    have h1 := IsD0.bdEx (n := 1) 0 ((ih.relabel ![0]).and (isD0_eq_insert.relabel ![1, 0, 0]))
    refine h1.congr fun xs ↦ ?_
    constructor
    · intro h
      refine ⟨natZF n, h ▸ (natZF_succ n ▸ mem_insert _ _), rfl, h.trans (natZF_succ n)⟩
    · rintro ⟨y, _, rfl, heq⟩; exact heq.trans (natZF_succ n).symm

/-- Gödel code of `⊥`. -/
noncomputable def codeBot : ZFSet.{u} := pair (natZF 0) ∅

/-- Gödel code of `v_i = v_j`. -/
noncomputable def codeEq (i j : ℕ) : ZFSet.{u} := pair (natZF 1) (pair (natZF i) (natZF j))

/-- Gödel code of `v_i ∈ v_j`. -/
noncomputable def codeMem (i j : ℕ) : ZFSet.{u} := pair (natZF 2) (pair (natZF i) (natZF j))

/-- Gödel code of `c₁ → c₂`. -/
noncomputable def codeImp (c₁ c₂ : ZFSet.{u}) : ZFSet.{u} := pair (natZF 3) (pair c₁ c₂)

/-- Gödel code of `∀ v_n, c`. -/
noncomputable def codeAll (c : ZFSet.{u}) : ZFSet.{u} := pair (natZF 4) c

/-- Height-bounded set `formStage h` of coded $\mathcal{L}_\in$ formulas of quantifier/implication
height `≤ h`. -/
noncomputable def formStage : ℕ → ZFSet.{u}
  | 0 =>
      ({codeBot} : ZFSet.{u}) ∪
        prod {natZF 1} (prod ZFSet.omega ZFSet.omega) ∪
        prod {natZF 2} (prod ZFSet.omega ZFSet.omega)
  | h + 1 =>
      formStage h ∪
        prod {natZF 3} (prod (formStage h) (formStage h)) ∪
        prod {natZF 4} (formStage h)

/-- Definitional unfolding of `ZFSet.formStage`. -/
theorem formStage_zero :
    formStage.{u} 0 =
      ({codeBot} : ZFSet.{u}) ∪
        prod {natZF 1} (prod ZFSet.omega ZFSet.omega) ∪
        prod {natZF 2} (prod ZFSet.omega ZFSet.omega) := rfl

theorem formStage_succ (h : ℕ) :
    formStage.{u} (h + 1) =
      formStage h ∪
        prod {natZF 3} (prod (formStage h) (formStage h)) ∪
        prod {natZF 4} (formStage h) := rfl

theorem formStage_subset_succ (h : ℕ) : formStage.{u} h ⊆ formStage.{u} (h + 1) :=
  fun _ hx ↦ by rw [formStage_succ]; exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hx)))

theorem formStage_mono {h₁ h₂ : ℕ} (h : h₁ ≤ h₂) :
    formStage.{u} h₁ ⊆ formStage.{u} h₂ := by
  induction h with
  | refl => exact fun _ hx ↦ hx
  | step _ ih => exact ih.trans (formStage_subset_succ _)

/-- Sequence `{pair (natZF h) (formStage h) | h < ω}` of formula stages. -/
noncomputable def formSeq : ZFSet.{u} :=
  ⋃ h : ℕ, ({pair (natZF h) (formStage h)} : ZFSet.{u})

/-- Set `formAll` of all Gödel codes of $\mathcal{L}_\in$ formulas. -/
noncomputable def formAll : ZFSet.{u} := ⋃ h : ℕ, formStage h

@[simp] theorem mem_formSeq_iff {p : ZFSet.{u}} :
    p ∈ formSeq.{u} ↔ ∃ h : ℕ, p = pair (natZF h) (formStage h) := by
  simp [formSeq, mem_iUnion, mem_singleton]

@[simp] theorem mem_formAll_iff {c : ZFSet.{u}} :
    c ∈ formAll.{u} ↔ ∃ h : ℕ, c ∈ formStage h := by
  simp [formAll, mem_iUnion]

theorem codeBot_mem_formStage_zero : codeBot.{u} ∈ formStage.{u} 0 := by
  rw [formStage_zero]; simp

theorem codeEq_mem_formStage_zero (i j : ℕ) : codeEq.{u} i j ∈ formStage.{u} 0 := by
  rw [formStage_zero, codeEq]
  exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
    (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,
      pair_mem_prod.mpr ⟨natZF_mem_omega i, natZF_mem_omega j⟩⟩))))

theorem codeMem_mem_formStage_zero (i j : ℕ) : codeMem.{u} i j ∈ formStage.{u} 0 := by
  rw [formStage_zero, codeMem]
  exact mem_union.mpr (Or.inr
    (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,
      pair_mem_prod.mpr ⟨natZF_mem_omega i, natZF_mem_omega j⟩⟩))

theorem codeImp_mem_formStage_succ {h : ℕ} {c₁ c₂ : ZFSet.{u}}
    (h₁ : c₁ ∈ formStage h) (h₂ : c₂ ∈ formStage h) :
    codeImp c₁ c₂ ∈ formStage (h + 1) := by
  rw [formStage_succ, codeImp]
  exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
    (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl, pair_mem_prod.mpr ⟨h₁, h₂⟩⟩))))

theorem codeAll_mem_formStage_succ {h : ℕ} {c : ZFSet.{u}} (hc : c ∈ formStage h) :
    codeAll c ∈ formStage (h + 1) := by
  rw [formStage_succ, codeAll]
  exact mem_union.mpr (Or.inr (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl, hc⟩))

theorem mem_formStage_of_codeImp {h : ℕ} {c₁ c₂ : ZFSet.{u}}
    (hc : codeImp c₁ c₂ ∈ formStage (h + 1)) :
    c₁ ∈ formStage h ∧ c₂ ∈ formStage h := by
  induction h with
  | zero =>
    rw [formStage_succ, mem_union, mem_union] at hc
    rcases hc with ((h0 | h3) | h4)
    · rw [formStage_zero, codeImp, mem_union, mem_union] at h0
      rcases h0 with ((hb | h1) | h2)
      · exact absurd (natZF_injective (pair_injective (mem_singleton.mp hb)).1) (by decide)
      · have := (pair_mem_prod.mp h1).1; simp at this
      · have := (pair_mem_prod.mp h2).1; simp at this
    · exact pair_mem_prod.mp (pair_mem_prod.mp h3).2
    · have := (pair_mem_prod.mp h4).1; simp at this
  | succ h ih =>
    rw [formStage_succ, mem_union, mem_union] at hc
    rcases hc with ((hp | h3) | h4)
    · obtain ⟨h1, h2⟩ := ih hp
      exact ⟨formStage_subset_succ h h1, formStage_subset_succ h h2⟩
    · exact pair_mem_prod.mp (pair_mem_prod.mp h3).2
    · have := (pair_mem_prod.mp h4).1; simp at this

theorem mem_formStage_of_codeAll {h : ℕ} {c : ZFSet.{u}}
    (hc : codeAll c ∈ formStage (h + 1)) : c ∈ formStage h := by
  induction h with
  | zero =>
    rw [formStage_succ, mem_union, mem_union] at hc
    rcases hc with ((h0 | h3) | h4)
    · rw [formStage_zero, codeAll, mem_union, mem_union] at h0
      rcases h0 with ((hb | h1) | h2)
      · exact absurd (natZF_injective (pair_injective (mem_singleton.mp hb)).1) (by decide)
      · have := (pair_mem_prod.mp h1).1; simp at this
      · have := (pair_mem_prod.mp h2).1; simp at this
    · have := (pair_mem_prod.mp h3).1; simp at this
    · exact (pair_mem_prod.mp h4).2
  | succ h ih =>
    rw [formStage_succ, mem_union, mem_union] at hc
    rcases hc with ((hp | h3) | h4)
    · exact formStage_subset_succ h (ih hp)
    · have := (pair_mem_prod.mp h3).1; simp at this
    · exact (pair_mem_prod.mp h4).2

theorem codeImp_notMem_formStage_zero (c₁ c₂ : ZFSet.{u}) :
    codeImp c₁ c₂ ∉ formStage.{u} 0 := by
  rw [formStage_zero, codeImp, mem_union, mem_union]
  rintro ((hb | h1) | h2)
  · exact absurd (natZF_injective (pair_injective (mem_singleton.mp hb)).1) (by decide)
  · have := (pair_mem_prod.mp h1).1; simp at this
  · have := (pair_mem_prod.mp h2).1; simp at this

theorem codeAll_notMem_formStage_zero (c : ZFSet.{u}) : codeAll c ∉ formStage.{u} 0 := by
  rw [formStage_zero, codeAll, mem_union, mem_union]
  rintro ((hb | h1) | h2)
  · exact absurd (natZF_injective (pair_injective (mem_singleton.mp hb)).1) (by decide)
  · have := (pair_mem_prod.mp h1).1; simp at this
  · have := (pair_mem_prod.mp h2).1; simp at this

/-- Predicate `IsFinSeq n u s`: `s` is a finite assignment function from `n ∈ ω` into `u`. -/
def IsFinSeq (n u s : ZFSet.{u}) : Prop :=
  n ∈ ZFSet.omega ∧
  (∀ p ∈ s, ∃ k ∈ n, ∃ a ∈ u, p = pair k a) ∧
  (∀ k ∈ n, ∃ a ∈ u, pair k a ∈ s) ∧
  (∀ k a₁, pair k a₁ ∈ s → ∀ k' a₂, pair k' a₂ ∈ s → k = k' → a₁ = a₂)

theorem isFinSeq_def (n u s : ZFSet.{u}) :
    IsFinSeq n u s =
      (n ∈ ZFSet.omega ∧
      (∀ p ∈ s, ∃ k ∈ n, ∃ a ∈ u, p = pair k a) ∧
      (∀ k ∈ n, ∃ a ∈ u, pair k a ∈ s) ∧
      (∀ k a₁, pair k a₁ ∈ s →
        ∀ k' a₂, pair k' a₂ ∈ s → k = k' → a₁ = a₂)) := rfl

/-- `IsFinSeq` is $\Delta_0$-definable with `ZFSet.omega` passed as a parameter `xs 0`. -/
theorem isD0_isFinSeq :
    IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦
      xs 1 ∈ xs 0 ∧
      (∀ p ∈ xs 3, ∃ k ∈ xs 1, ∃ a ∈ xs 2, p = pair k a) ∧
      (∀ k ∈ xs 1, ∃ a ∈ xs 2, pair k a ∈ xs 3) ∧
      (∀ k a₁, pair k a₁ ∈ xs 3 →
        ∀ k' a₂, pair k' a₂ ∈ xs 3 → k = k' → a₁ = a₂)) :=
  (IsD0.of_mem 1 0).and <|
  (IsD0.bdAll 3 <| IsD0.bdEx 2 <| IsD0.bdEx 4 <| isD0_eq_pair.relabel ![2, 1, 0]).and <|
  (IsD0.bdAll 1 <| IsD0.bdEx 3 <| isD0_pair_mem.relabel ![1, 0, 5]).and <|
  (IsD0.bdAll_pair_mem 3 <| IsD0.bdAll_pair_mem 5 <| (IsD0.of_eq 2 0).imp (IsD0.of_eq 3 1))

/-- Set-theoretic encoding of a tuple `xs : Fin m → u` as `{pair (natZF i) (xs i) | i < m}`. -/
noncomputable def encodeTuple {m : ℕ} {u : ZFSet.{u}} (xs : Fin m → u) : ZFSet.{u} :=
  ⋃ i : Fin m, ({pair (natZF i.val) (xs i).val} : ZFSet.{u})

@[simp] theorem mem_encodeTuple_iff {m : ℕ} {u : ZFSet.{u}} (xs : Fin m → u) {p : ZFSet.{u}} :
    p ∈ encodeTuple xs ↔ ∃ i : Fin m, p = pair (natZF i.val) (xs i).val := by
  simp [encodeTuple, mem_iUnion, mem_singleton]

@[simp] theorem encodeTuple_zero {u : ZFSet.{u}} (xs : Fin 0 → u) : encodeTuple xs = ∅ := by
  ext p; simp

theorem encodeTuple_snoc {m : ℕ} {u : ZFSet.{u}} (xs : Fin m → u) (a : u) :
    encodeTuple (Fin.snoc xs a) = insert (pair (natZF m) a.val) (encodeTuple xs) := by
  ext p; simp only [mem_encodeTuple_iff, mem_insert_iff]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.lastCases with
    | last => exact Or.inl (by simp)
    | cast j => exact Or.inr ⟨j, by simp⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last m, by simp⟩
    · exact ⟨j.castSucc, by simp⟩

theorem pair_mem_encodeTuple_iff {m : ℕ} {u : ZFSet.{u}} (xs : Fin m → u) {i : ℕ}
    {x : ZFSet.{u}} :
    pair (natZF i) x ∈ encodeTuple xs ↔ ∃ hi : i < m, x = (xs ⟨i, hi⟩).val := by
  rw [mem_encodeTuple_iff]
  constructor
  · rintro ⟨j, hp⟩
    obtain ⟨hj, hx⟩ := pair_injective hp
    have hij : i = j.val := natZF_injective hj
    subst hij; exact ⟨j.isLt, hx⟩
  · rintro ⟨hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩

theorem isFinSeq_encodeTuple {m : ℕ} {u : ZFSet.{u}} (xs : Fin m → u) :
    IsFinSeq (natZF m) u (encodeTuple xs) := by
  refine ⟨natZF_mem_omega m, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := (mem_encodeTuple_iff xs).mp hp
    exact ⟨natZF i.val, natZF_mem_natZF_iff.mpr i.isLt, (xs i).val, (xs i).property, rfl⟩
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_natZF_iff.mp hk
    exact ⟨(xs ⟨i, hi⟩).val, (xs ⟨i, hi⟩).property,
      (mem_encodeTuple_iff xs).mpr ⟨⟨i, hi⟩, rfl⟩⟩
  · intro k a₁ h₁ k' a₂ h₂ hk; subst hk
    obtain ⟨i₁, hp₁⟩ := (mem_encodeTuple_iff xs).mp h₁
    obtain ⟨i₂, hp₂⟩ := (mem_encodeTuple_iff xs).mp h₂
    obtain ⟨e1, ha1⟩ := pair_injective hp₁
    obtain ⟨e2, ha2⟩ := pair_injective hp₂
    have hi : i₁ = i₂ := Fin.ext (natZF_injective (e1.symm.trans e2))
    rw [ha1, ha2, hi]

theorem isFinSeq_iff {n u s : ZFSet.{u}} :
    IsFinSeq n u s ↔ ∃ m : ℕ, n = natZF m ∧ ∃ xs : Fin m → u, s = encodeTuple xs := by
  constructor
  · rintro ⟨hnω, hsub, htot, hfun⟩
    obtain ⟨m, rfl⟩ := mem_omega_iff_natZF.mp hnω
    have hex : ∀ i : Fin m, ∃ a : u, pair (natZF i.val) a.val ∈ s := fun i ↦ by
      obtain ⟨a, ha, hpa⟩ := htot (natZF i.val) (natZF_mem_natZF_iff.mpr i.isLt)
      exact ⟨⟨a, ha⟩, hpa⟩
    choose xs hxs using hex
    refine ⟨m, rfl, xs, ?_⟩
    ext p; rw [mem_encodeTuple_iff]
    constructor
    · intro hp
      obtain ⟨k, hk, a, ha, rfl⟩ := hsub p hp
      obtain ⟨i, hi, rfl⟩ := mem_natZF_iff.mp hk
      exact ⟨⟨i, hi⟩, by rw [hfun _ _ hp _ _ (hxs ⟨i, hi⟩) rfl]⟩
    · rintro ⟨i, rfl⟩; exact hxs i
  · rintro ⟨m, rfl, xs, rfl⟩; exact isFinSeq_encodeTuple xs

theorem isFinSeq_length_unique {n₁ n₂ u s : ZFSet.{u}}
    (h₁ : IsFinSeq n₁ u s) (h₂ : IsFinSeq n₂ u s) : n₁ = n₂ := by
  ext k
  constructor
  · intro hk
    obtain ⟨a, _, hpa⟩ := h₁.2.2.1 k hk
    obtain ⟨k', hk', _, _, hp⟩ := h₂.2.1 _ hpa
    exact (pair_injective hp).1 ▸ hk'
  · intro hk
    obtain ⟨a, _, hpa⟩ := h₂.2.2.1 k hk
    obtain ⟨k', hk', _, _, hp⟩ := h₁.2.1 _ hpa
    exact (pair_injective hp).1 ▸ hk'

/-- Set of all finite assignment sequences `Fin m → u` encoded as sets of pairs. -/
noncomputable def finSeqs (u : ZFSet.{u}) : ZFSet.{u} :=
  (prod ZFSet.omega u).powerset.sep (fun s ↦ ∃ n ∈ ZFSet.omega, IsFinSeq n u s)

theorem mem_finSeqs_iff {u s : ZFSet.{u}} :
    s ∈ finSeqs u ↔ ∃ m : ℕ, ∃ xs : Fin m → u, s = encodeTuple xs := by
  simp only [finSeqs, mem_sep, mem_powerset]
  constructor
  · rintro ⟨_, n, _, hfin⟩
    obtain ⟨m, rfl, xs, rfl⟩ := isFinSeq_iff.mp hfin
    exact ⟨m, xs, rfl⟩
  · rintro ⟨m, xs, rfl⟩
    refine ⟨fun p hp ↦ ?_, natZF m, natZF_mem_omega m, isFinSeq_encodeTuple xs⟩
    obtain ⟨i, rfl⟩ := (mem_encodeTuple_iff xs).mp hp
    exact pair_mem_prod.mpr ⟨natZF_mem_omega i.val, (xs i).property⟩

theorem encodeTuple_mem_finSeqs {m : ℕ} {u : ZFSet.{u}} (xs : Fin m → u) :
    encodeTuple xs ∈ finSeqs u :=
  mem_finSeqs_iff.mpr ⟨m, xs, rfl⟩

/-- `IsExt s n a s'` characterizes `s' = insert (pair n a) s`. -/
def IsExt (s n a s' : ZFSet.{u}) : Prop :=
  (∀ p ∈ s', p ∈ s ∨ p = pair n a) ∧ (∀ p ∈ s, p ∈ s') ∧ pair n a ∈ s'

theorem isExt_iff {s n a s' : ZFSet.{u}} :
    IsExt s n a s' ↔ s' = insert (pair n a) s := by
  rw [IsExt, ZFSet.ext_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩ p
    rw [mem_insert_iff]
    exact ⟨fun hp ↦ (h1 p hp).symm, fun hp ↦ hp.elim (fun e ↦ e ▸ h3) (h2 p)⟩
  · intro h
    refine ⟨fun p hp ↦ (mem_insert_iff.mp ((h p).mp hp)).symm,
      fun p hp ↦ (h p).mpr (mem_insert_of_mem _ hp), (h _).mpr (mem_insert _ _)⟩

theorem isD0_isExt :
    IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦ IsExt (xs 0) (xs 1) (xs 2) (xs 3)) :=
  (IsD0.bdAll 3 ((IsD0.of_mem 0 1).or (isD0_eq_pair.relabel ![0, 2, 3]))).and <|
  (IsD0.bdAll 0 (IsD0.of_mem 0 4)).and <|
  isD0_pair_mem.relabel ![1, 2, 3]

/-- $\Delta_0$ characterization `IsFinSeqs u w Q` of `Q = finSeqs u` (when `w = ZFSet.omega`). -/
def IsFinSeqs (u w Q : ZFSet.{u}) : Prop :=
  (∀ s ∈ Q, ∃ n ∈ w,
    n ∈ w ∧ (∀ p ∈ s, ∃ k ∈ n, ∃ a ∈ u, p = pair k a) ∧
    (∀ k ∈ n, ∃ a ∈ u, pair k a ∈ s) ∧
    (∀ k a₁, pair k a₁ ∈ s →
      ∀ k' a₂, pair k' a₂ ∈ s → k = k' → a₁ = a₂)) ∧
  (∅ : ZFSet.{u}) ∈ Q ∧
  (∀ s ∈ Q, ∀ n ∈ w,
    (n ∈ w ∧ (∀ p ∈ s, ∃ k ∈ n, ∃ a ∈ u, p = pair k a) ∧
      (∀ k ∈ n, ∃ a ∈ u, pair k a ∈ s) ∧
      (∀ k a₁, pair k a₁ ∈ s →
        ∀ k' a₂, pair k' a₂ ∈ s → k = k' → a₁ = a₂)) →
    ∀ a ∈ u, ∃ s' ∈ Q, IsExt s n a s')

theorem isD0_isFinSeqs :
    IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ IsFinSeqs (xs 0) (xs 1) (xs 2)) := by
  have h1 := IsD0.bdAll (n := 3) 2 (IsD0.bdEx 2 (isD0_isFinSeq.relabel ![3, 0, 2, 1]))
  have h2 := (IsD0.bdEx (n := 3) 2 (isD0_eq_empty.relabel ![0])).congr fun xs ↦
    ⟨fun h ↦ ⟨∅, h, rfl⟩, fun ⟨_, h, e⟩ ↦ e ▸ h⟩
  have h3 := IsD0.bdAll (n := 3) 2 <| IsD0.bdAll 2 <|
    (isD0_isFinSeq.relabel ![3, 0, 2, 1]).imp <|
    IsD0.bdAll 2 <| IsD0.bdEx 5 <| isD0_isExt.relabel ![3, 2, 1, 0]
  exact h1.and (h2.and h3)

theorem isFinSeqs_iff {u Q : ZFSet.{u}} :
    IsFinSeqs u ZFSet.omega Q ↔ Q = finSeqs u := by
  constructor
  · rintro ⟨hsub, h0, hstep⟩
    ext s
    constructor
    · intro hs
      obtain ⟨n, hn, hfin⟩ := hsub s hs
      exact mem_sep.mpr ⟨mem_powerset.mpr fun p hp ↦ by
        obtain ⟨k, hk, a, ha, rfl⟩ := hfin.2.1 p hp
        exact pair_mem_prod.mpr ⟨(isTransitive_omega).mem_trans hk hn, ha⟩, n, hn, hfin⟩
    · intro hs
      obtain ⟨m, xs, rfl⟩ := mem_finSeqs_iff.mp hs
      clear hs
      induction m with
      | zero => simpa using h0
      | succ m ih =>
        have hprev : encodeTuple (Fin.init xs) ∈ Q := ih (Fin.init xs)
        obtain ⟨s', hs'Q, hext⟩ := hstep _ hprev (natZF m) (natZF_mem_omega m)
          (isFinSeq_encodeTuple (Fin.init xs)) (xs (Fin.last m)).val (xs (Fin.last m)).property
        have hEq : encodeTuple xs = s' := by
          rw [isExt_iff.mp hext, ← encodeTuple_snoc, Fin.snoc_init_self]
        rwa [hEq]
  · rintro rfl
    refine ⟨fun s hs ↦ ?_, mem_finSeqs_iff.mpr ⟨0, Fin.elim0, by simp⟩,
      fun s hs n hn hfin a ha ↦ ?_⟩
    · obtain ⟨m, xs, rfl⟩ := mem_finSeqs_iff.mp hs
      exact ⟨natZF m, natZF_mem_omega m, isFinSeq_encodeTuple xs⟩
    · obtain ⟨m, rfl, xs, rfl⟩ := isFinSeq_iff.mp hfin
      exact ⟨encodeTuple (Fin.snoc xs ⟨a, ha⟩), encodeTuple_mem_finSeqs _,
        isExt_iff.mpr (encodeTuple_snoc xs ⟨a, ha⟩)⟩

/-! ### 3. Tarski Satisfaction `satStage`, `satTable`, `satAll` and Coding Equivalence -/

/-- One-step Tarski clause `SatClause u w Q Sh c s`. -/
def SatClause (u w Q Sh c s : ZFSet.{u}) : Prop :=
  (∃ t pl, c = pair t pl ∧ t = natZF 1 ∧
    ∃ i j, pl = pair i j ∧ ∃ a ∈ u, pair i a ∈ s ∧ pair j a ∈ s) ∨
  (∃ t pl, c = pair t pl ∧ t = natZF 2 ∧
    ∃ i j, pl = pair i j ∧
      ∃ a ∈ u, ∃ b ∈ u, pair i a ∈ s ∧ pair j b ∈ s ∧ a ∈ b) ∨
  (∃ t pl, c = pair t pl ∧ t = natZF 3 ∧
    ∃ c₁ c₂, pl = pair c₁ c₂ ∧ (pair c₁ s ∈ Sh → pair c₂ s ∈ Sh)) ∨
  (∃ t c₁, c = pair t c₁ ∧ t = natZF 4 ∧
    ∀ n ∈ w,
      (n ∈ w ∧ (∀ p ∈ s, ∃ k ∈ n, ∃ a ∈ u, p = pair k a) ∧
        (∀ k ∈ n, ∃ a ∈ u, pair k a ∈ s) ∧
        (∀ k a₁, pair k a₁ ∈ s →
          ∀ k' a₂, pair k' a₂ ∈ s → k = k' → a₁ = a₂)) →
      ∀ a ∈ u, ∃ s' ∈ Q, IsExt s n a s' ∧ pair c₁ s' ∈ Sh)

theorem isD0_satClause :
    IsD0 6 (fun xs : Fin 6 → ZFSet.{u} ↦
      SatClause (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5)) := by
  have h1 := IsD0.bdEx_eq_pair (n := 6) 4 <|
    ((isD0_eq_natZF 1).relabel ![0]).and <|
    IsD0.bdEx_eq_pair 1 <| IsD0.bdEx 4 <|
      (isD0_pair_mem.relabel ![1, 0, 10]).and (isD0_pair_mem.relabel ![2, 0, 10])
  have h2 := IsD0.bdEx_eq_pair (n := 6) 4 <|
    ((isD0_eq_natZF 2).relabel ![0]).and <|
    IsD0.bdEx_eq_pair 1 <| IsD0.bdEx 4 <| IsD0.bdEx 5 <|
      (isD0_pair_mem.relabel ![2, 1, 11]).and <|
      (isD0_pair_mem.relabel ![3, 0, 11]).and (IsD0.of_mem 1 0)
  have h3 := IsD0.bdEx_eq_pair (n := 6) 4 <|
    ((isD0_eq_natZF 3).relabel ![0]).and <|
    IsD0.bdEx_eq_pair 1 <|
      (isD0_pair_mem.relabel ![0, 9, 7]).imp (isD0_pair_mem.relabel ![1, 9, 7])
  have h4 := IsD0.bdEx_eq_pair (n := 6) 4 <|
    ((isD0_eq_natZF 4).relabel ![0]).and <|
    IsD0.bdAll 3 <| (isD0_isFinSeq.relabel ![4, 0, 3, 8]).imp <|
    IsD0.bdAll 3 <| IsD0.bdEx 6 <|
      (isD0_isExt.relabel ![10, 2, 1, 0]).and (isD0_pair_mem.relabel ![4, 0, 8])
  exact h1.or (h2.or (h3.or h4))

/-- Height-`h` Tarski satisfaction relation `satStage u h ⊆ prod (formStage h) (finSeqs u)`. -/
noncomputable def satStage (u : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => (prod (formStage 0) (finSeqs u)).sep
      (fun p ↦ ∃ c s, p = pair c s ∧ SatClause u ZFSet.omega (finSeqs u) ∅ c s)
  | h + 1 => (prod (formStage (h + 1)) (finSeqs u)).sep
      (fun p ↦ ∃ c s, p = pair c s ∧ SatClause u ZFSet.omega (finSeqs u) (satStage u h) c s)

theorem pair_mem_satStage_zero {u c s : ZFSet.{u}} :
    pair c s ∈ satStage u 0 ↔
      c ∈ formStage 0 ∧ s ∈ finSeqs u ∧ SatClause u ZFSet.omega (finSeqs u) ∅ c s := by
  simp only [satStage, mem_sep, pair_mem_prod]
  constructor
  · rintro ⟨⟨hc, hs⟩, c', s', hp, hcl⟩
    obtain ⟨rfl, rfl⟩ := pair_injective hp; exact ⟨hc, hs, hcl⟩
  · rintro ⟨hc, hs, hcl⟩; exact ⟨⟨hc, hs⟩, c, s, rfl, hcl⟩

theorem pair_mem_satStage_succ {u c s : ZFSet.{u}} {h : ℕ} :
    pair c s ∈ satStage u (h + 1) ↔
      c ∈ formStage (h + 1) ∧ s ∈ finSeqs u ∧
        SatClause u ZFSet.omega (finSeqs u) (satStage u h) c s := by
  simp only [satStage, mem_sep, pair_mem_prod]
  constructor
  · rintro ⟨⟨hc, hs⟩, c', s', hp, hcl⟩
    obtain ⟨rfl, rfl⟩ := pair_injective hp; exact ⟨hc, hs, hcl⟩
  · rintro ⟨hc, hs, hcl⟩; exact ⟨⟨hc, hs⟩, c, s, rfl, hcl⟩

theorem satStage_agree {u : ZFSet.{u}} :
    ∀ {h : ℕ} {c s : ZFSet.{u}}, c ∈ formStage h → s ∈ finSeqs u →
      (pair c s ∈ satStage u h ↔ pair c s ∈ satStage u (h + 1)) := by
  intro h
  induction h with
  | zero =>
    intro c s hc hs
    rw [pair_mem_satStage_zero, pair_mem_satStage_succ]
    refine ⟨fun ⟨_, _, hcl⟩ ↦ ⟨formStage_subset_succ 0 hc, hs, ?_⟩,
      fun ⟨_, _, hcl⟩ ↦ ⟨hc, hs, ?_⟩⟩
    · rcases hcl with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · rcases h3 with ⟨t, pl, rfl, rfl, c₁, c₂, rfl, _⟩
        exact (codeImp_notMem_formStage_zero c₁ c₂ hc).elim
      · rcases h4 with ⟨t, c₁, rfl, rfl, _⟩
        exact (codeAll_notMem_formStage_zero c₁ hc).elim
    · rcases hcl with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · rcases h3 with ⟨t, pl, rfl, rfl, c₁, c₂, rfl, _⟩
        exact (codeImp_notMem_formStage_zero c₁ c₂ hc).elim
      · rcases h4 with ⟨t, c₁, rfl, rfl, _⟩
        exact (codeAll_notMem_formStage_zero c₁ hc).elim
  | succ h ih =>
    intro c s hc hs
    rw [pair_mem_satStage_succ, pair_mem_satStage_succ]
    refine ⟨fun ⟨_, _, hcl⟩ ↦ ⟨formStage_subset_succ _ hc, hs, ?_⟩,
      fun ⟨_, _, hcl⟩ ↦ ⟨hc, hs, ?_⟩⟩
    · rcases hcl with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · rcases h3 with ⟨t, pl, rfl, rfl, c₁, c₂, rfl, himp⟩
        obtain ⟨hc1, hc2⟩ := mem_formStage_of_codeImp hc
        refine Or.inr (Or.inr (Or.inl
          ⟨natZF 3, pair c₁ c₂, rfl, rfl, c₁, c₂, rfl, fun h1 ↦ ?_⟩))
        exact (ih hc2 hs).mp (himp ((ih hc1 hs).mpr h1))
      · rcases h4 with ⟨t, c₁, rfl, rfl, hall⟩
        have hc1 := mem_formStage_of_codeAll hc
        refine Or.inr (Or.inr (Or.inr ⟨natZF 4, c₁, rfl, rfl, fun n hn hfin a ha ↦ ?_⟩))
        obtain ⟨s', hs'Q, hext, hmem⟩ := hall n hn hfin a ha
        exact ⟨s', hs'Q, hext, (ih hc1 hs'Q).mp hmem⟩
    · rcases hcl with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · rcases h3 with ⟨t, pl, rfl, rfl, c₁, c₂, rfl, himp⟩
        obtain ⟨hc1, hc2⟩ := mem_formStage_of_codeImp hc
        refine Or.inr (Or.inr (Or.inl
          ⟨natZF 3, pair c₁ c₂, rfl, rfl, c₁, c₂, rfl, fun h1 ↦ ?_⟩))
        exact (ih hc2 hs).mpr (himp ((ih hc1 hs).mp h1))
      · rcases h4 with ⟨t, c₁, rfl, rfl, hall⟩
        have hc1 := mem_formStage_of_codeAll hc
        refine Or.inr (Or.inr (Or.inr ⟨natZF 4, c₁, rfl, rfl, fun n hn hfin a ha ↦ ?_⟩))
        obtain ⟨s', hs'Q, hext, hmem⟩ := hall n hn hfin a ha
        exact ⟨s', hs'Q, hext, (ih hc1 hs'Q).mpr hmem⟩

theorem satStage_agree_le {u : ZFSet.{u}} {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) {c s : ZFSet.{u}}
    (hc : c ∈ formStage h₁) (hs : s ∈ finSeqs u) :
    pair c s ∈ satStage u h₁ ↔ pair c s ∈ satStage u h₂ := by
  induction hle with
  | refl => exact Iff.rfl
  | @step k hk ih => exact ih.trans (satStage_agree (formStage_mono hk hc) hs)

/-- Sequence `{pair (natZF h) (satStage u h) | h < ω}` of Tarski truth stages. -/
noncomputable def satTable (u : ZFSet.{u}) : ZFSet.{u} :=
  ⋃ h : ℕ, ({pair (natZF h) (satStage u h)} : ZFSet.{u})

/-- Full Tarski satisfaction relation `satAll u = ⋃_{h < ω} satStage u h`. -/
noncomputable def satAll (u : ZFSet.{u}) : ZFSet.{u} := ⋃ h : ℕ, satStage u h

@[simp] theorem mem_satTable_iff {u p : ZFSet.{u}} :
    p ∈ satTable u ↔ ∃ h : ℕ, p = pair (natZF h) (satStage u h) := by
  simp [satTable, mem_iUnion, mem_singleton]

@[simp] theorem mem_satAll_iff {u p : ZFSet.{u}} :
    p ∈ satAll u ↔ ∃ h : ℕ, p ∈ satStage u h := by
  simp [satAll, mem_iUnion]

theorem pair_mem_satAll_iff_satStage {u c s : ZFSet.{u}} {h : ℕ}
    (hc : c ∈ formStage h) (hs : s ∈ finSeqs u) :
    pair c s ∈ satAll u ↔ pair c s ∈ satStage u h := by
  rw [mem_satAll_iff]
  constructor
  · rintro ⟨k, hk⟩
    rcases le_total h k with hle | hle
    · exact (satStage_agree_le hle hc hs).mpr hk
    · have hk' : pair c s ∈ satStage u k := hk
      have hck : c ∈ formStage k := by
        cases k with
        | zero => exact (pair_mem_satStage_zero.mp hk').1
        | succ k => exact (pair_mem_satStage_succ.mp hk').1
      exact (satStage_agree_le hle hck hs).mp hk'
  · intro hh; exact ⟨h, hh⟩

theorem pair_mem_satAll_codeBot {u s : ZFSet.{u}} :
    pair codeBot s ∉ satAll u := by
  intro h
  obtain ⟨k, hk⟩ := mem_satAll_iff.mp h
  have hcl : SatClause u ZFSet.omega (finSeqs u)
      (match k with | 0 => ∅ | k + 1 => satStage u k) codeBot s := by
    cases k with
    | zero => exact (pair_mem_satStage_zero.mp hk).2.2
    | succ k => exact (pair_mem_satStage_succ.mp hk).2.2
  rcases hcl with ⟨t, pl, hp, ht, _⟩ | ⟨t, pl, hp, ht, _⟩ |
    ⟨t, pl, hp, ht, _⟩ | ⟨t, c₁, hp, ht, _⟩
  · exact absurd (natZF_injective ((pair_injective hp).1.trans ht)) (by decide)
  · exact absurd (natZF_injective ((pair_injective hp).1.trans ht)) (by decide)
  · exact absurd (natZF_injective ((pair_injective hp).1.trans ht)) (by decide)
  · exact absurd (natZF_injective ((pair_injective hp).1.trans ht)) (by decide)

theorem pair_mem_satAll_codeEq {u : ZFSet.{u}} {m i j : ℕ} (xs : Fin m → u) :
    pair (codeEq i j) (encodeTuple xs) ∈ satAll u ↔
      ∃ hi : i < m, ∃ hj : j < m, xs ⟨i, hi⟩ = xs ⟨j, hj⟩ := by
  rw [pair_mem_satAll_iff_satStage (codeEq_mem_formStage_zero i j) (encodeTuple_mem_finSeqs xs),
    pair_mem_satStage_zero]
  refine ⟨fun ⟨_, _, hcl⟩ ↦ ?_, fun ⟨hi, hj, heq⟩ ↦ ?_⟩
  · rcases hcl with ⟨t, pl, hp, _, i', j', hpl, a, ha, hi', hj'⟩ |
      ⟨t, pl, hp, ht, _⟩ | ⟨t, pl, hp, ht, _⟩ | ⟨t, c₁, hp, ht, _⟩
    · obtain ⟨_, rfl⟩ := pair_injective hp
      obtain ⟨rfl, rfl⟩ := pair_injective hpl
      obtain ⟨hi, ha1⟩ := (pair_mem_encodeTuple_iff xs).mp hi'
      obtain ⟨hj, ha2⟩ := (pair_mem_encodeTuple_iff xs).mp hj'
      exact ⟨hi, hj, Subtype.ext (ha1.symm.trans ha2)⟩
    · exact absurd (natZF_injective ((pair_injective hp).1.trans ht)) (by decide)
    · exact absurd (natZF_injective ((pair_injective hp).1.trans ht)) (by decide)
    · exact absurd (natZF_injective ((pair_injective hp).1.trans ht)) (by decide)
  · refine ⟨codeEq_mem_formStage_zero i j, encodeTuple_mem_finSeqs xs,
      Or.inl ⟨natZF 1, pair (natZF i) (natZF j), rfl, rfl, natZF i, natZF j, rfl,
        (xs ⟨i, hi⟩).val, (xs ⟨i, hi⟩).property, (pair_mem_encodeTuple_iff xs).mpr ⟨hi, rfl⟩,
        (pair_mem_encodeTuple_iff xs).mpr ⟨hj, congrArg Subtype.val heq⟩⟩⟩

theorem pair_mem_satAll_codeMem {u : ZFSet.{u}} {m i j : ℕ} (xs : Fin m → u) :
    pair (codeMem i j) (encodeTuple xs) ∈ satAll u ↔
      ∃ hi : i < m, ∃ hj : j < m, (xs ⟨i, hi⟩).val ∈ (xs ⟨j, hj⟩).val := by
  rw [pair_mem_satAll_iff_satStage (codeMem_mem_formStage_zero i j) (encodeTuple_mem_finSeqs xs),
    pair_mem_satStage_zero]
  refine ⟨fun ⟨_, _, hcl⟩ ↦ ?_, fun ⟨hi, hj, hmem⟩ ↦ ?_⟩
  · rcases hcl with ⟨t, pl, hp, ht, _⟩ |
      ⟨t, pl, hp, _, i', j', hpl, a, _, b, _, hi', hj', hab⟩ |
      ⟨t, pl, hp, ht, _⟩ | ⟨t, c₁, hp, ht, _⟩
    · exact absurd (natZF_injective ((pair_injective hp).1.trans ht)) (by decide)
    · obtain ⟨_, rfl⟩ := pair_injective hp
      obtain ⟨rfl, rfl⟩ := pair_injective hpl
      obtain ⟨hi, ha1⟩ := (pair_mem_encodeTuple_iff xs).mp hi'
      obtain ⟨hj, hb2⟩ := (pair_mem_encodeTuple_iff xs).mp hj'
      exact ⟨hi, hj, ha1 ▸ hb2 ▸ hab⟩
    · exact absurd (natZF_injective ((pair_injective hp).1.trans ht)) (by decide)
    · exact absurd (natZF_injective ((pair_injective hp).1.trans ht)) (by decide)
  · refine ⟨codeMem_mem_formStage_zero i j, encodeTuple_mem_finSeqs xs,
      Or.inr (Or.inl ⟨natZF 2, pair (natZF i) (natZF j), rfl, rfl, natZF i, natZF j, rfl,
        (xs ⟨i, hi⟩).val, (xs ⟨i, hi⟩).property, (xs ⟨j, hj⟩).val, (xs ⟨j, hj⟩).property,
        (pair_mem_encodeTuple_iff xs).mpr ⟨hi, rfl⟩,
        (pair_mem_encodeTuple_iff xs).mpr ⟨hj, rfl⟩, hmem⟩)⟩

theorem pair_mem_satAll_codeImp {u c₁ c₂ s : ZFSet.{u}}
    (h₁ : c₁ ∈ formAll) (h₂ : c₂ ∈ formAll) (hs : s ∈ finSeqs u) :
    pair (codeImp c₁ c₂) s ∈ satAll u ↔
      (pair c₁ s ∈ satAll u → pair c₂ s ∈ satAll u) := by
  obtain ⟨k₁, hk₁⟩ := mem_formAll_iff.mp h₁
  obtain ⟨k₂, hk₂⟩ := mem_formAll_iff.mp h₂
  set h := max k₁ k₂
  have hc₁ : c₁ ∈ formStage h := formStage_mono (le_max_left _ _) hk₁
  have hc₂ : c₂ ∈ formStage h := formStage_mono (le_max_right _ _) hk₂
  rw [pair_mem_satAll_iff_satStage (codeImp_mem_formStage_succ hc₁ hc₂) hs,
    pair_mem_satStage_succ,
    pair_mem_satAll_iff_satStage hc₁ hs, pair_mem_satAll_iff_satStage hc₂ hs]
  refine ⟨fun ⟨_, _, hcl⟩ ↦ ?_, fun himp ↦
    ⟨codeImp_mem_formStage_succ hc₁ hc₂, hs,
      Or.inr (Or.inr (Or.inl ⟨natZF 3, pair c₁ c₂, rfl, rfl, c₁, c₂, rfl, himp⟩))⟩⟩
  rcases hcl with ⟨t, pl, hp, ht, _⟩ | ⟨t, pl, hp, ht, _⟩ |
    ⟨t, pl, hp, _, c₁', c₂', hpl, himp⟩ | ⟨t, c', hp, ht, _⟩
  · exact absurd (natZF_injective ((pair_injective hp).1.trans ht)) (by decide)
  · exact absurd (natZF_injective ((pair_injective hp).1.trans ht)) (by decide)
  · obtain ⟨_, rfl⟩ := pair_injective hp
    obtain ⟨rfl, rfl⟩ := pair_injective hpl; exact himp
  · exact absurd (natZF_injective ((pair_injective hp).1.trans ht)) (by decide)

theorem pair_mem_satAll_codeAll {u c : ZFSet.{u}} {m : ℕ} (xs : Fin m → u)
    (hc : c ∈ formAll) :
    pair (codeAll c) (encodeTuple xs) ∈ satAll u ↔
      ∀ a : u, pair c (encodeTuple (Fin.snoc xs a)) ∈ satAll u := by
  obtain ⟨h, hh⟩ := mem_formAll_iff.mp hc
  have hs := encodeTuple_mem_finSeqs xs
  rw [pair_mem_satAll_iff_satStage (codeAll_mem_formStage_succ hh) hs, pair_mem_satStage_succ]
  refine ⟨fun ⟨_, _, hcl⟩ a ↦ ?_, fun hall ↦ ?_⟩
  · rcases hcl with ⟨t, pl, hp, ht, _⟩ | ⟨t, pl, hp, ht, _⟩ |
      ⟨t, pl, hp, ht, _⟩ | ⟨t, c', hp, _, hall⟩
    · exact absurd (natZF_injective ((pair_injective hp).1.trans ht)) (by decide)
    · exact absurd (natZF_injective ((pair_injective hp).1.trans ht)) (by decide)
    · exact absurd (natZF_injective ((pair_injective hp).1.trans ht)) (by decide)
    · obtain ⟨_, rfl⟩ := pair_injective hp
      obtain ⟨s', hs'Q, hext, hmem⟩ := hall (natZF m) (natZF_mem_omega m)
        (isFinSeq_encodeTuple xs) a.val a.property
      have hEq : s' = encodeTuple (Fin.snoc xs a) :=
        (isExt_iff.mp hext).trans (encodeTuple_snoc xs a).symm
      rw [pair_mem_satAll_iff_satStage hh (encodeTuple_mem_finSeqs _)]
      exact hEq ▸ hmem
  · refine ⟨codeAll_mem_formStage_succ hh, hs,
      Or.inr (Or.inr (Or.inr ⟨natZF 4, c, rfl, rfl, fun n hn hfin a ha ↦ ?_⟩))⟩
    have hnEq : n = natZF m := isFinSeq_length_unique hfin (isFinSeq_encodeTuple xs)
    refine ⟨encodeTuple (Fin.snoc xs ⟨a, ha⟩), encodeTuple_mem_finSeqs _,
      isExt_iff.mpr (hnEq ▸ encodeTuple_snoc xs ⟨a, ha⟩), ?_⟩
    exact (pair_mem_satAll_iff_satStage hh (encodeTuple_mem_finSeqs _)).mp (hall ⟨a, ha⟩)

/-- Extract the bound variable index of a term in `Language.set.Term (Empty ⊕ Fin m)`. -/
def setTermIdx {m : ℕ} : Language.set.Term (Empty ⊕ Fin m) → Fin m
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i) => i
  | .func f _ => f.elim

theorem realize_setTermIdx {m : ℕ} {α : Type*} [Language.set.Structure α]
    (xs : Fin m → α) (t : Language.set.Term (Empty ⊕ Fin m)) :
    t.realize (Sum.elim Empty.elim xs) = xs (setTermIdx t) := by
  cases t with
  | var v => cases v with | inl e => exact e.elim | inr i => rfl
  | func f _ => exact f.elim

/-- Gödel coding of any `Language.set.BoundedFormula Empty m` into `formAll`. -/
noncomputable def codeBF : {m : ℕ} → Language.set.BoundedFormula Empty m → ZFSet.{u}
  | _, .falsum => codeBot
  | _, .equal t₁ t₂ => codeEq (setTermIdx t₁).val (setTermIdx t₂).val
  | _, .rel r ts =>
      match r with
      | .mem => codeMem (setTermIdx (ts 0)).val (setTermIdx (ts 1)).val
  | _, .imp φ ψ => codeImp (codeBF φ) (codeBF ψ)
  | _, .all φ => codeAll (codeBF φ)

theorem codeBF_mem_formAll {m : ℕ} (φ : Language.set.BoundedFormula Empty m) :
    codeBF.{u} φ ∈ formAll.{u} := by
  induction φ with
  | falsum => exact mem_formAll_iff.mpr ⟨0, codeBot_mem_formStage_zero⟩
  | equal t₁ t₂ => exact mem_formAll_iff.mpr ⟨0, codeEq_mem_formStage_zero _ _⟩
  | rel r ts =>
    cases r with
    | mem => exact mem_formAll_iff.mpr ⟨0, codeMem_mem_formStage_zero _ _⟩
  | imp φ ψ ih₁ ih₂ =>
    obtain ⟨h₁, hh₁⟩ := mem_formAll_iff.mp ih₁
    obtain ⟨h₂, hh₂⟩ := mem_formAll_iff.mp ih₂
    exact mem_formAll_iff.mpr ⟨max h₁ h₂ + 1,
      codeImp_mem_formStage_succ (formStage_mono (le_max_left _ _) hh₁)
        (formStage_mono (le_max_right _ _) hh₂)⟩
  | all φ ih =>
    obtain ⟨h, hh⟩ := mem_formAll_iff.mp ih
    exact mem_formAll_iff.mpr ⟨h + 1, codeAll_mem_formStage_succ hh⟩

theorem realize_iff_codeBF_mem_satAll {u : ZFSet.{u}} {m : ℕ}
    (φ : Language.set.BoundedFormula Empty m) (xs : Fin m → u) :
    φ.Realize Empty.elim xs ↔ pair (codeBF φ) (encodeTuple xs) ∈ satAll u := by
  induction φ with
  | falsum =>
    exact iff_of_false BoundedFormula.realize_bot.mp pair_mem_satAll_codeBot
  | equal t₁ t₂ =>
    rw [codeBF, pair_mem_satAll_codeEq]
    change t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs) ↔ _
    rw [realize_setTermIdx, realize_setTermIdx]
    exact ⟨fun h ↦ ⟨(setTermIdx t₁).isLt, (setTermIdx t₂).isLt, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  | rel r ts =>
    cases r with
    | mem =>
      rw [codeBF, pair_mem_satAll_codeMem]
      change ((ts 0).realize (Sum.elim Empty.elim xs)).val ∈
        ((ts 1).realize (Sum.elim Empty.elim xs)).val ↔ _
      rw [realize_setTermIdx, realize_setTermIdx]
      exact ⟨fun h ↦ ⟨(setTermIdx (ts 0)).isLt, (setTermIdx (ts 1)).isLt, h⟩,
        fun ⟨_, _, h⟩ ↦ h⟩
  | imp φ ψ ih₁ ih₂ =>
    rw [codeBF, BoundedFormula.realize_imp,
      pair_mem_satAll_codeImp (codeBF_mem_formAll φ) (codeBF_mem_formAll ψ)
        (encodeTuple_mem_finSeqs xs), ih₁ xs, ih₂ xs]
  | all φ ih =>
    rw [codeBF, BoundedFormula.realize_all,
      pair_mem_satAll_codeAll xs (codeBF_mem_formAll φ)]
    exact forall_congr' fun a ↦ ih (Fin.snoc xs a)

/-- Decoding any Gödel code `c ∈ formStage h` at arity `m` into a genuine
`Language.set.BoundedFormula Empty m` whose semantics matches `satAll u`. -/
theorem exists_boundedFormula_of_mem_formStage :
    ∀ (h : ℕ) {c : ZFSet.{u}}, c ∈ formStage h →
      ∀ (m : ℕ), ∃ φ : Language.set.BoundedFormula Empty m,
        ∀ (u : ZFSet.{u}) (xs : Fin m → u),
          φ.Realize Empty.elim xs ↔ pair c (encodeTuple xs) ∈ satAll u := by
  intro h
  induction h with
  | zero =>
    intro c hc m
    rw [formStage_zero, mem_union, mem_union] at hc
    rcases hc with ((hb | h1) | h2)
    · rw [mem_singleton.mp hb]
      exact ⟨⊥, fun u xs ↦ iff_of_false BoundedFormula.realize_bot.mp pair_mem_satAll_codeBot⟩
    · obtain ⟨t, ht, pl, hpl, rfl⟩ := mem_prod.mp h1
      rw [mem_singleton.mp ht]
      obtain ⟨iz, hiz, jz, hjz, rfl⟩ := mem_prod.mp hpl
      obtain ⟨i, rfl⟩ := mem_omega_iff_natZF.mp hiz
      obtain ⟨j, rfl⟩ := mem_omega_iff_natZF.mp hjz
      by_cases hij : i < m ∧ j < m
      · refine ⟨(Term.var (Sum.inr ⟨i, hij.1⟩)).bdEqual (Term.var (Sum.inr ⟨j, hij.2⟩)),
          fun u xs ↦ ?_⟩
        rw [show pair (natZF 1) (pair (natZF i) (natZF j)) = codeEq i j from rfl,
          pair_mem_satAll_codeEq]
        simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
        exact ⟨fun h ↦ ⟨hij.1, hij.2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
      · refine ⟨⊥, fun u xs ↦ ?_⟩
        rw [show pair (natZF 1) (pair (natZF i) (natZF j)) = codeEq i j from rfl,
          pair_mem_satAll_codeEq]
        simp only [BoundedFormula.realize_bot, false_iff, not_exists]
        exact fun hi hj _ ↦ hij ⟨hi, hj⟩
    · obtain ⟨t, ht, pl, hpl, rfl⟩ := mem_prod.mp h2
      rw [mem_singleton.mp ht]
      obtain ⟨iz, hiz, jz, hjz, rfl⟩ := mem_prod.mp hpl
      obtain ⟨i, rfl⟩ := mem_omega_iff_natZF.mp hiz
      obtain ⟨j, rfl⟩ := mem_omega_iff_natZF.mp hjz
      by_cases hij : i < m ∧ j < m
      · refine ⟨(Term.var (Sum.inr ⟨i, hij.1⟩)).bdMem (Term.var (Sum.inr ⟨j, hij.2⟩)),
          fun u xs ↦ ?_⟩
        rw [show pair (natZF 2) (pair (natZF i) (natZF j)) = codeMem i j from rfl,
          pair_mem_satAll_codeMem]
        simp only [Term.realize_bdMem, Term.realize_var, Sum.elim_inr]
        exact ⟨fun h ↦ ⟨hij.1, hij.2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
      · refine ⟨⊥, fun u xs ↦ ?_⟩
        rw [show pair (natZF 2) (pair (natZF i) (natZF j)) = codeMem i j from rfl,
          pair_mem_satAll_codeMem]
        simp only [BoundedFormula.realize_bot, false_iff, not_exists]
        exact fun hi hj _ ↦ hij ⟨hi, hj⟩
  | succ h ih =>
    intro c hc m
    rw [formStage_succ, mem_union, mem_union] at hc
    rcases hc with ((hp | h3) | h4)
    · exact ih hp m
    · obtain ⟨t, ht, pl, hpl, rfl⟩ := mem_prod.mp h3
      rw [mem_singleton.mp ht]
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_prod.mp hpl
      obtain ⟨φ₁, hφ₁⟩ := ih hc₁ m
      obtain ⟨φ₂, hφ₂⟩ := ih hc₂ m
      refine ⟨φ₁.imp φ₂, fun u xs ↦ ?_⟩
      rw [show pair (natZF 3) (pair c₁ c₂) = codeImp c₁ c₂ from rfl,
        BoundedFormula.realize_imp,
        pair_mem_satAll_codeImp (mem_formAll_iff.mpr ⟨h, hc₁⟩)
          (mem_formAll_iff.mpr ⟨h, hc₂⟩) (encodeTuple_mem_finSeqs xs),
        hφ₁ u xs, hφ₂ u xs]
    · obtain ⟨t, ht, c₁, hc₁, rfl⟩ := mem_prod.mp h4
      rw [mem_singleton.mp ht]
      obtain ⟨φ₁, hφ₁⟩ := ih hc₁ (m + 1)
      refine ⟨φ₁.all, fun u xs ↦ ?_⟩
      rw [show pair (natZF 4) c₁ = codeAll c₁ from rfl,
        BoundedFormula.realize_all,
        pair_mem_satAll_codeAll xs (mem_formAll_iff.mpr ⟨h, hc₁⟩)]
      exact forall_congr' fun a ↦ hφ₁ u (Fin.snoc xs a)

/-- Parameter compression: any `BoundedFormula α l` in `Language.set` factors through finitely
many parameters `ps : Fin k → α` and a parameter-free `BoundedFormula Empty (k + l)`. -/
private theorem boundedFormula_compress_params {α : Type (u + 1)} :
    ∀ {l : ℕ} (φ : Language.set.BoundedFormula α l),
      ∃ (k : ℕ) (ps : Fin k → α) (ψ : Language.set.BoundedFormula Empty (k + l)),
        ∀ {M : Type (u + 1)} [Language.set.Structure M] (v : α → M) (xs : Fin l → M),
          φ.Realize v xs ↔ ψ.Realize Empty.elim (Fin.append (v ∘ ps) xs) := by
  have hterm : ∀ {l : ℕ} (t : Language.set.Term (α ⊕ Fin l)),
      ∃ (k : ℕ) (ps : Fin k → α) (t' : Language.set.Term (Empty ⊕ Fin (k + l))),
        ∀ {M : Type (u + 1)} [Language.set.Structure M] (v : α → M) (xs : Fin l → M),
          t.realize (Sum.elim v xs) =
            t'.realize (Sum.elim Empty.elim (Fin.append (v ∘ ps) xs)) := by
    intro l t
    cases t with
    | var x =>
      cases x with
      | inl a =>
        refine ⟨1, ![a], Term.var (Sum.inr (Fin.castAdd l 0)), fun v xs ↦ ?_⟩
        simp [Fin.append_left]
      | inr i =>
        refine ⟨0, Fin.elim0, Term.var (Sum.inr (Fin.natAdd 0 i)), fun v xs ↦ ?_⟩
        simp only [Term.realize_var, Sum.elim_inr]
        exact (Fin.append_right (v ∘ Fin.elim0) xs i).symm
    | func f _ => exact f.elim
  intro l φ
  induction φ with
  | falsum => exact ⟨0, Fin.elim0, ⊥, fun _ _ ↦ Iff.rfl⟩
  | @equal l t₁ t₂ =>
    obtain ⟨k₁, p₁, t₁', ht₁⟩ := hterm t₁
    obtain ⟨k₂, p₂, t₂', ht₂⟩ := hterm t₂
    let f₁ : Fin (k₁ + l) → Fin ((k₁ + k₂) + l) := fun j ↦
      Fin.addCases (fun a ↦ Fin.castAdd l (Fin.castAdd k₂ a))
        (fun b ↦ Fin.natAdd (k₁ + k₂) b) j
    let f₂ : Fin (k₂ + l) → Fin ((k₁ + k₂) + l) := fun j ↦
      Fin.addCases (fun a ↦ Fin.castAdd l (Fin.natAdd k₁ a))
        (fun b ↦ Fin.natAdd (k₁ + k₂) b) j
    let ps : Fin (k₁ + k₂) → α := Fin.append p₁ p₂
    refine ⟨k₁ + k₂, ps,
      (t₁'.relabel (Sum.map id f₁)).bdEqual (t₂'.relabel (Sum.map id f₂)),
      fun v xs ↦ ?_⟩
    change t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) ↔ _
    rw [ht₁ v xs, ht₂ v xs, BoundedFormula.realize_bdEqual,
      Term.realize_relabel, Term.realize_relabel]
    have h1 : Sum.elim Empty.elim (Fin.append (v ∘ ps) xs) ∘ Sum.map id f₁ =
        Sum.elim Empty.elim (Fin.append (v ∘ p₁) xs) := by
      ext (e | j)
      · exact e.elim
      · cases j using Fin.addCases with
        | left a => simp [f₁, ps, Fin.append_left]
        | right b => simp [f₁, Fin.append_right]
    have h2 : Sum.elim Empty.elim (Fin.append (v ∘ ps) xs) ∘ Sum.map id f₂ =
        Sum.elim Empty.elim (Fin.append (v ∘ p₂) xs) := by
      ext (e | j)
      · exact e.elim
      · cases j using Fin.addCases with
        | left a => simp [f₂, ps, Fin.append_left, Fin.append_right]
        | right b => simp [f₂, Fin.append_right]
    rw [h1, h2]
  | @rel l _ r ts =>
    cases r with
    | mem =>
      obtain ⟨k₁, p₁, t₁', ht₁⟩ := hterm (ts 0)
      obtain ⟨k₂, p₂, t₂', ht₂⟩ := hterm (ts 1)
      let f₁ : Fin (k₁ + l) → Fin ((k₁ + k₂) + l) := fun j ↦
        Fin.addCases (fun a ↦ Fin.castAdd l (Fin.castAdd k₂ a))
          (fun b ↦ Fin.natAdd (k₁ + k₂) b) j
      let f₂ : Fin (k₂ + l) → Fin ((k₁ + k₂) + l) := fun j ↦
        Fin.addCases (fun a ↦ Fin.castAdd l (Fin.natAdd k₁ a))
          (fun b ↦ Fin.natAdd (k₁ + k₂) b) j
      let ps : Fin (k₁ + k₂) → α := Fin.append p₁ p₂
      refine ⟨k₁ + k₂, ps,
        (t₁'.relabel (Sum.map id f₁)).bdMem (t₂'.relabel (Sum.map id f₂)),
        fun v xs ↦ ?_⟩
      change Structure.RelMap memSymb (fun i : Fin 2 ↦ (ts i).realize (Sum.elim v xs)) ↔ _
      rw [Term.realize_bdMem, Term.realize_relabel, Term.realize_relabel]
      have hts : (fun i : Fin 2 ↦ (ts i).realize (Sum.elim v xs)) =
          ![(ts 0).realize (Sum.elim v xs), (ts 1).realize (Sum.elim v xs)] :=
        funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
      rw [hts, ht₁ v xs, ht₂ v xs]
      have h1 : Sum.elim Empty.elim (Fin.append (v ∘ ps) xs) ∘ Sum.map id f₁ =
          Sum.elim Empty.elim (Fin.append (v ∘ p₁) xs) := by
        ext (e | j)
        · exact e.elim
        · cases j using Fin.addCases with
          | left a => simp [f₁, ps, Fin.append_left]
          | right b => simp [f₁, Fin.append_right]
      have h2 : Sum.elim Empty.elim (Fin.append (v ∘ ps) xs) ∘ Sum.map id f₂ =
          Sum.elim Empty.elim (Fin.append (v ∘ p₂) xs) := by
        ext (e | j)
        · exact e.elim
        · cases j using Fin.addCases with
          | left a => simp [f₂, ps, Fin.append_left, Fin.append_right]
          | right b => simp [f₂, Fin.append_right]
      rw [h1, h2]
  | @imp l φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨k₁, p₁, ψ₁, h₁⟩ := ih₁
    obtain ⟨k₂, p₂, ψ₂, h₂⟩ := ih₂
    let f₁ : Fin (k₁ + l) → Fin ((k₁ + k₂) + l) := fun j ↦
      Fin.addCases (fun a ↦ Fin.castAdd l (Fin.castAdd k₂ a))
        (fun b ↦ Fin.natAdd (k₁ + k₂) b) j
    let f₂ : Fin (k₂ + l) → Fin ((k₁ + k₂) + l) := fun j ↦
      Fin.addCases (fun a ↦ Fin.castAdd l (Fin.natAdd k₁ a))
        (fun b ↦ Fin.natAdd (k₁ + k₂) b) j
    let ps : Fin (k₁ + k₂) → α := Fin.append p₁ p₂
    let g₁ : Empty ⊕ Fin (k₁ + l) → Empty ⊕ Fin ((k₁ + k₂) + l) := Sum.map id f₁
    let g₂ : Empty ⊕ Fin (k₂ + l) → Empty ⊕ Fin ((k₁ + k₂) + l) := Sum.map id f₂
    refine ⟨k₁ + k₂, ps,
      (BoundedFormula.relabel g₁ ψ₁.toFormula).imp
        (BoundedFormula.relabel g₂ ψ₂.toFormula), fun v xs ↦ ?_⟩
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, h₁ v xs, h₂ v xs,
      BoundedFormula.realize_relabel, BoundedFormula.realize_relabel]
    have heq₁ : Sum.elim Empty.elim (Fin.append (v ∘ ps) xs ∘ Fin.castAdd 0) ∘ g₁ =
        Sum.elim Empty.elim (Fin.append (v ∘ p₁) xs) := by
      ext (e | j)
      · exact e.elim
      · cases j using Fin.addCases with
        | left a => simp [g₁, f₁, ps, Fin.append_left]
        | right b => simp [g₁, f₁, Fin.append_right]
    have heq₂ : Sum.elim Empty.elim (Fin.append (v ∘ ps) xs ∘ Fin.castAdd 0) ∘ g₂ =
        Sum.elim Empty.elim (Fin.append (v ∘ p₂) xs) := by
      ext (e | j)
      · exact e.elim
      · cases j using Fin.addCases with
        | left a => simp [g₂, f₂, ps, Fin.append_left, Fin.append_right]
        | right b => simp [g₂, f₂, Fin.append_right]
    have hr₁ : ψ₁.Realize Empty.elim (Fin.append (v ∘ p₁) xs) ↔
        BoundedFormula.Realize ψ₁.toFormula
          (Sum.elim Empty.elim (Fin.append (v ∘ ps) xs ∘ Fin.castAdd 0) ∘ g₁)
          (Fin.append (v ∘ ps) xs ∘ Fin.natAdd (k₁ + k₂ + l)) :=
      (BoundedFormula.realize_toFormula (φ := ψ₁)
        (v := Sum.elim Empty.elim (Fin.append (v ∘ p₁) xs))).symm.trans
        (iff_of_eq (congrArg₂ (BoundedFormula.Realize ψ₁.toFormula) heq₁.symm
          (Subsingleton.elim _ _)))
    have hr₂ : ψ₂.Realize Empty.elim (Fin.append (v ∘ p₂) xs) ↔
        BoundedFormula.Realize ψ₂.toFormula
          (Sum.elim Empty.elim (Fin.append (v ∘ ps) xs ∘ Fin.castAdd 0) ∘ g₂)
          (Fin.append (v ∘ ps) xs ∘ Fin.natAdd (k₁ + k₂ + l)) :=
      (BoundedFormula.realize_toFormula (φ := ψ₂)
        (v := Sum.elim Empty.elim (Fin.append (v ∘ p₂) xs))).symm.trans
        (iff_of_eq (congrArg₂ (BoundedFormula.Realize ψ₂.toFormula) heq₂.symm
          (Subsingleton.elim _ _)))
    exact imp_congr hr₁ hr₂
  | @all l φ ih =>
    obtain ⟨k, ps, ψ, hψ⟩ := ih
    refine ⟨k, ps, ψ.all, fun v xs ↦ ?_⟩
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    refine forall_congr' fun a ↦ (hψ v (Fin.snoc xs a)).trans ?_
    have hsnoc : Fin.append (v ∘ ps) (Fin.snoc xs a) = Fin.snoc (Fin.append (v ∘ ps) xs) a := by
      ext i
      cases i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        change Fin.append (v ∘ ps) (Fin.snoc xs a) (Fin.last (k + l)) = a
        rw [show Fin.last (k + l) = Fin.natAdd k (Fin.last l) from Fin.ext (by simp),
          Fin.append_right, Fin.snoc_last]
      | cast j =>
        rw [Fin.snoc_castSucc]
        cases j using Fin.addCases with
        | left b =>
          rw [show (Fin.castAdd l b).castSucc = Fin.castAdd (l + 1) b from Fin.ext (by simp),
            Fin.append_left, Fin.append_left]
        | right c =>
          rw [show (Fin.natAdd k c).castSucc = Fin.natAdd k c.castSucc from Fin.ext (by simp),
            Fin.append_right, Fin.append_right, Fin.snoc_castSucc]
    rw [hsnoc]

/-- Characterization of `definablePowerset u` in terms of `formAll`, `finSeqs u`, and `satAll u`. -/
theorem mem_definablePowerset_iff_satAll {u y : ZFSet.{u}} :
    y ∈ definablePowerset u ↔
      y ⊆ u ∧ ∃ c ∈ formAll, ∃ s ∈ finSeqs u,
        ∀ n ∈ ZFSet.omega, IsFinSeq n u s →
          ∀ z ∈ u, z ∈ y ↔
            ∃ s' ∈ finSeqs u, IsExt s n z s' ∧ pair c s' ∈ satAll u := by
  rw [mem_definablePowerset_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨φ, hφ⟩
    let φ' : Language.set.BoundedFormula (u : ZFClass.{u}) 1 :=
      BoundedFormula.relabel (Sum.map id id) φ
    obtain ⟨k, ps, ψ, hψ⟩ := boundedFormula_compress_params φ'
    refine ⟨codeBF ψ, codeBF_mem_formAll ψ, encodeTuple ps, encodeTuple_mem_finSeqs ps,
      fun n _ hfin z hz ↦ ?_⟩
    have hn : n = natZF k := isFinSeq_length_unique hfin (isFinSeq_encodeTuple ps)
    subst hn
    let z' : (u : ZFClass.{u}) := ⟨z, hz⟩
    let zs : Fin 1 → (u : ZFClass.{u}) := ![z']
    have hφz : z ∈ y ↔ ψ.Realize Empty.elim (Fin.snoc ps z') := by
      change z'.val ∈ y ↔ _
      rw [hφ z']
      have hre : φ'.Realize id zs ↔ φ.Realize (Sum.elim id zs) := by
        simp only [φ', BoundedFormula.realize_relabel, Formula.Realize]
        have hcomp : Sum.elim id (zs ∘ Fin.castAdd 0) ∘ Sum.map id id = Sum.elim id zs := by
          ext (a | i)
          · rfl
          · have hi : i = 0 := Subsingleton.elim i 0
            subst hi; rfl
        exact iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) hcomp (Subsingleton.elim _ _))
      rw [← hre, hψ id zs]
      have happ : Fin.append (id ∘ ps) zs = Fin.snoc ps z' := by
        ext i
        cases i using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last,
            show Fin.last k = Fin.natAdd k (0 : Fin 1) from Fin.ext (by simp),
            Fin.append_right]
          rfl
        | cast j =>
          rw [Fin.snoc_castSucc,
            show j.castSucc = Fin.castAdd 1 j from Fin.ext (by simp),
            Fin.append_left]
          rfl
      rw [happ]
    rw [hφz, realize_iff_codeBF_mem_satAll ψ (Fin.snoc ps z')]
    constructor
    · intro hsat
      exact ⟨encodeTuple (Fin.snoc ps z'), encodeTuple_mem_finSeqs _,
        isExt_iff.mpr (encodeTuple_snoc ps z'), hsat⟩
    · rintro ⟨s', _, hext, hsat⟩
      have hEq : s' = encodeTuple (Fin.snoc ps z') :=
        (isExt_iff.mp hext).trans (encodeTuple_snoc ps z').symm
      exact hEq ▸ hsat
  · rintro ⟨c, hc, s, hs, hdef⟩
    obtain ⟨h, hh⟩ := mem_formAll_iff.mp hc
    obtain ⟨m, xs, rfl⟩ := mem_finSeqs_iff.mp hs
    obtain ⟨ψ, hψ⟩ := exists_boundedFormula_of_mem_formStage h hh (m + 1)
    let g : Empty ⊕ Fin (m + 1) → (u : ZFClass.{u}) ⊕ Fin 1 :=
      Sum.elim Empty.elim (Fin.lastCases (Sum.inr 0) (fun i ↦ Sum.inl (xs i)))
    refine ⟨Formula.relabel g ψ.toFormula, fun z ↦ ?_⟩
    have h1 := hdef (natZF m) (natZF_mem_omega m) (isFinSeq_encodeTuple xs) z.val z.property
    rw [h1, Formula.realize_relabel, BoundedFormula.realize_toFormula]
    have hreal : ψ.Realize Empty.elim (Fin.snoc xs z) ↔
        ψ.Realize ((Sum.elim id ![z] ∘ g) ∘ Sum.inl) ((Sum.elim id ![z] ∘ g) ∘ Sum.inr) := by
      refine iff_of_eq (congrArg₂ (BoundedFormula.Realize ψ) (funext fun e ↦ e.elim) ?_)
      ext j
      cases j using Fin.lastCases with
      | last => simp [g]
      | cast i => simp [g]
    rw [← hreal, hψ u (Fin.snoc xs z)]
    constructor
    · rintro ⟨s', _, hext, hsat⟩
      have hEq : s' = encodeTuple (Fin.snoc xs z) :=
        (isExt_iff.mp hext).trans (encodeTuple_snoc xs z).symm
      exact hEq ▸ hsat
    · intro hsat
      exact ⟨encodeTuple (Fin.snoc xs z), encodeTuple_mem_finSeqs _,
        isExt_iff.mpr (encodeTuple_snoc xs z), hsat⟩

end ZFSet
