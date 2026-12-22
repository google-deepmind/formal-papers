module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquarePack

/-!
# $\Sigma_1$-Projectum, Master Codes, and Amenability of Fine-Structural Reducts

This module builds the one-step fine-structural reduct of any amenable $J$-structure
`⟨jensen ρ, A⟩` (`0 < ρ`):

1. `ZFSet.IsGoodCodeSet`: $\Delta_0$-definable well-formedness predicate for `Delta0A` code tables
   `F`, ensuring soundness (`pair c (natZF n) ∈ F → ∃ φ : Delta0A n, c = φ.toZFCode`) and
   completeness (`IsGoodCodeSet φ.subformSet`).
2. `ZFSet.IsSigma1SetA`, `ZFSet.HasNewSigma1SubsetA`, and the $\Sigma_1(A)$-projectum
   `ZFSet.reductOrd ρ A` (`0 < reductOrd ρ A ≤ ρ`).
3. `ZFSet.sep_sigma1A_mem_jensen_of_mem_reductOrd` (Half 1): every $\Sigma_1(A)$-definable
   relation intersected with any `u ∈ jensen (reductOrd ρ A)` belongs to `jensen ρ`.
4. `ZFSet.subset_jensen_reductOrd_of_mem` (Half 2): `jensen ρ` adds no new bounded subsets of
   elements of `jensen (reductOrd ρ A)`.
5. `ZFSet.IsReductParam`, `ZFSet.reductParam`, `ZFSet.reductPred`, and `ZFSet.isAmenable_reduct`:
   the lexicographically least standard parameter, $\Sigma_1(A)$ master code predicate, and
   amenability of `⟨jensen (reductOrd ρ A), reductPred ρ A⟩`.
-/

@[expose] public section

universe u

open scoped Cardinal FirstOrder Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

/-! ### 1. Well-Formed Formula Code Tables and $\Delta_0$ Helpers -/

/-- Well-formedness of a formula-arity table `F` for `Delta0A` codes. -/
def IsGoodCodeSet (F : ZFSet.{u}) : Prop :=
  ∀ ck ∈ F, ∀ c k, ck = pair c k →
    (∃ pl, c = pair (natZF.{u} 0) pl ∧ pl = ∅) ∨
    (∃ pl, c = pair (natZF.{u} 1) pl ∧ ∃ i j, pl = pair i j ∧ i ∈ k ∧ j ∈ k) ∨
    (∃ pl, c = pair (natZF.{u} 2) pl ∧ ∃ i j, pl = pair i j ∧ i ∈ k ∧ j ∈ k) ∨
    (∃ i, c = pair (natZF.{u} 3) i ∧ i ∈ k) ∨
    (∃ pl, c = pair (natZF.{u} 4) pl ∧
      ∃ c₁ c₂, pl = pair c₁ c₂ ∧ pair c₁ k ∈ F ∧ pair c₂ k ∈ F) ∨
    (∃ pl, c = pair (natZF.{u} 5) pl ∧
      ∃ b c₁, pl = pair b c₁ ∧ b ∈ k ∧ pair c₁ (insert k k) ∈ F)

@[simp] theorem isGoodCodeSet_empty : IsGoodCodeSet (∅ : ZFSet.{u}) :=
  fun _ h ↦ (notMem_empty _ h).elim

theorem isD0_isTransitive :
    IsD0 1 (fun xs : Fin 1 → ZFSet.{u} ↦ (xs 0).IsTransitive) :=
  IsD0.bdAll 0 (IsD0.bdAll 0 (IsD0.of_mem 0 2))

private theorem isD0_eq_pair_insert_self :
    IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ pair (xs 0) (insert (xs 1) (xs 1)) ∈ xs 2) := by
  have h1 : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦
      ∃ p ∈ xs 2, ∃ c k1, p = pair c k1 ∧ c = xs 0 ∧
        (∀ w ∈ k1, w = xs 1 ∨ w ∈ xs 1) ∧ xs 1 ∈ k1 ∧ ∀ w ∈ xs 1, w ∈ k1) :=
    IsD0.bdEx 2 <| IsD0.bdEx_eq_pair 0 <| (IsD0.of_eq 0 3).and <|
      (IsD0.bdAll 1 ((IsD0.of_eq 0 5).or (IsD0.of_mem 0 5))).and <|
        (IsD0.of_mem 4 1).and (IsD0.bdAll 4 (IsD0.of_mem 0 2))
  exact IsD0.congr (fun xs ↦ by
    constructor
    · intro h
      refine ⟨pair (xs 0) (insert (xs 1) (xs 1)), h, xs 0, insert (xs 1) (xs 1), rfl, rfl,
        fun w hw ↦ mem_insert_iff.mp hw, mem_insert_iff.mpr (Or.inl rfl),
        fun w hw ↦ mem_insert_of_mem _ hw⟩
    · rintro ⟨p, hp, c, k1, hpq, hc, hk1, hmem, hsub⟩
      change p = pair c k1 at hpq
      change c = xs 0 at hc
      have hkEq : k1 = insert (xs 1) (xs 1) := by
        ext w; simp only [mem_insert_iff]
        exact ⟨fun hw ↦ hk1 w hw, fun h ↦ h.elim (fun hw ↦ hw ▸ hmem) (hsub w)⟩
      rw [hpq, hc, hkEq] at hp
      exact hp) h1

theorem isD0_isGoodCodeSet :
    IsD0 7 (fun xs : Fin 7 → ZFSet.{u} ↦
      ∀ ck ∈ xs 0, ∀ c k, ck = pair c k →
        (∃ pl, c = pair (xs 1) pl ∧ pl = ∅) ∨
        (∃ pl, c = pair (xs 2) pl ∧ ∃ i j, pl = pair i j ∧ i ∈ k ∧ j ∈ k) ∨
        (∃ pl, c = pair (xs 3) pl ∧ ∃ i j, pl = pair i j ∧ i ∈ k ∧ j ∈ k) ∨
        (∃ i, c = pair (xs 4) i ∧ i ∈ k) ∨
        (∃ pl, c = pair (xs 5) pl ∧
          ∃ c₁ c₂, pl = pair c₁ c₂ ∧ pair c₁ k ∈ xs 0 ∧ pair c₂ k ∈ xs 0) ∨
        (∃ pl, c = pair (xs 6) pl ∧
          ∃ b c₁, pl = pair b c₁ ∧ b ∈ k ∧ pair c₁ (insert k k) ∈ xs 0)) := by
  have hc0 : IsD0 10 (fun ys : Fin 10 → ZFSet.{u} ↦
      ∃ tag pl, ys 0 = pair tag pl ∧ tag = ys 4 ∧ pl = ∅) :=
    IsD0.bdEx_eq_pair 0 <| (IsD0.of_eq 0 6).and (isD0_eq_empty.relabel ![1])
  have hc1 : IsD0 10 (fun ys : Fin 10 → ZFSet.{u} ↦
      ∃ tag pl, ys 0 = pair tag pl ∧ tag = ys 5 ∧
        ∃ i j, pl = pair i j ∧ i ∈ ys 1 ∧ j ∈ ys 1) :=
    IsD0.bdEx_eq_pair 0 <| (IsD0.of_eq 0 7).and <| IsD0.bdEx_eq_pair 1 <|
      (IsD0.of_mem 0 5).and (IsD0.of_mem 1 5)
  have hc2 : IsD0 10 (fun ys : Fin 10 → ZFSet.{u} ↦
      ∃ tag pl, ys 0 = pair tag pl ∧ tag = ys 6 ∧
        ∃ i j, pl = pair i j ∧ i ∈ ys 1 ∧ j ∈ ys 1) :=
    IsD0.bdEx_eq_pair 0 <| (IsD0.of_eq 0 8).and <| IsD0.bdEx_eq_pair 1 <|
      (IsD0.of_mem 0 5).and (IsD0.of_mem 1 5)
  have hc3 : IsD0 10 (fun ys : Fin 10 → ZFSet.{u} ↦
      ∃ tag i, ys 0 = pair tag i ∧ tag = ys 7 ∧ i ∈ ys 1) :=
    IsD0.bdEx_eq_pair 0 <| (IsD0.of_eq 0 9).and (IsD0.of_mem 1 3)
  have hc4 : IsD0 10 (fun ys : Fin 10 → ZFSet.{u} ↦
      ∃ tag pl, ys 0 = pair tag pl ∧ tag = ys 8 ∧
        ∃ c₁ c₂, pl = pair c₁ c₂ ∧ pair c₁ (ys 1) ∈ ys 3 ∧ pair c₂ (ys 1) ∈ ys 3) :=
    IsD0.bdEx_eq_pair 0 <| (IsD0.of_eq 0 10).and <| IsD0.bdEx_eq_pair 1 <|
      (isD0_pair_mem.relabel ![0, 5, 7]).and (isD0_pair_mem.relabel ![1, 5, 7])
  have hc5 : IsD0 10 (fun ys : Fin 10 → ZFSet.{u} ↦
      ∃ tag pl, ys 0 = pair tag pl ∧ tag = ys 9 ∧
        ∃ b c₁, pl = pair b c₁ ∧ b ∈ ys 1 ∧ pair c₁ (insert (ys 1) (ys 1)) ∈ ys 3) :=
    IsD0.bdEx_eq_pair 0 <| (IsD0.of_eq 0 11).and <| IsD0.bdEx_eq_pair 1 <|
      (IsD0.of_mem 0 5).and (isD0_eq_pair_insert_self.relabel ![1, 5, 7])
  have hBody := IsD0.bdAll (n := 7) 0 <| IsD0.bdAll_eq_pair 0 <|
    hc0.or (hc1.or (hc2.or (hc3.or (hc4.or hc5))))
  refine IsD0.congr (fun xs ↦ ?_) hBody
  refine forall_congr' fun ck ↦ imp_congr_right fun _ ↦
    forall_congr' fun c ↦ forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro (⟨pl, h1, h2⟩ | ⟨pl, h1, h2⟩ | ⟨pl, h1, h2⟩ | ⟨i, h1, h2⟩ | ⟨pl, h1, h2⟩ | ⟨pl, h1, h2⟩)
    · exact Or.inl ⟨xs 1, pl, h1, rfl, h2⟩
    · exact Or.inr (Or.inl ⟨xs 2, pl, h1, rfl, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨xs 3, pl, h1, rfl, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨xs 4, i, h1, rfl, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨xs 5, pl, h1, rfl, h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨xs 6, pl, h1, rfl, h2⟩))))
  · rintro (⟨_, pl, h1, rfl, h2⟩ | ⟨_, pl, h1, rfl, h2⟩ | ⟨_, pl, h1, rfl, h2⟩ |
      ⟨_, i, h1, rfl, h2⟩ | ⟨_, pl, h1, rfl, h2⟩ | ⟨_, pl, h1, rfl, h2⟩)
    · exact Or.inl ⟨pl, h1, h2⟩
    · exact Or.inr (Or.inl ⟨pl, h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨pl, h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, h1, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pl, h1, h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pl, h1, h2⟩))))

theorem isGoodCodeSet_subformSet :
    ∀ {n : ℕ} (φ : Delta0A n), IsGoodCodeSet φ.subformSet.{u} := by
  intro n φ
  induction φ with
  | @falsum n =>
    intro ck hck c k heq
    rw [Delta0A.subformSet_falsum, mem_singleton] at hck
    obtain ⟨rfl, rfl⟩ := pair_inj.mp (heq.symm.trans hck)
    exact Or.inl ⟨∅, rfl, rfl⟩
  | @eq n i j =>
    intro ck hck c k heq
    rw [Delta0A.subformSet_eq, mem_singleton] at hck
    obtain ⟨rfl, rfl⟩ := pair_inj.mp (heq.symm.trans hck)
    exact Or.inr (Or.inl ⟨pair (natZF i.val) (natZF j.val), rfl, natZF i.val, natZF j.val, rfl,
      natZF_mem_natZF_iff.mpr i.isLt, natZF_mem_natZF_iff.mpr j.isLt⟩)
  | @mem n i j =>
    intro ck hck c k heq
    rw [Delta0A.subformSet_mem, mem_singleton] at hck
    obtain ⟨rfl, rfl⟩ := pair_inj.mp (heq.symm.trans hck)
    exact Or.inr (Or.inr (Or.inl ⟨pair (natZF i.val)
        (natZF j.val), rfl, natZF i.val, natZF j.val, rfl,
      natZF_mem_natZF_iff.mpr i.isLt, natZF_mem_natZF_iff.mpr j.isLt⟩))
  | @pred n i =>
    intro ck hck c k heq
    rw [Delta0A.subformSet_pred, mem_singleton] at hck
    obtain ⟨rfl, rfl⟩ := pair_inj.mp (heq.symm.trans hck)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨natZF i.val, rfl, natZF_mem_natZF_iff.mpr i.isLt⟩)))
  | @imp n φ₁ φ₂ ih₁ ih₂ =>
    intro ck hck c k heq
    rw [Delta0A.subformSet_imp, mem_insert_iff, mem_union] at hck
    rcases hck with hself | h1 | h2
    · obtain ⟨rfl, rfl⟩ := pair_inj.mp (heq.symm.trans hself)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pair φ₁.toZFCode φ₂.toZFCode, rfl,
        φ₁.toZFCode, φ₂.toZFCode, rfl, ?_, ?_⟩))))
      · exact mem_insert_of_mem _ (mem_union.mpr (Or.inl φ₁.self_mem_subformSet))
      · exact mem_insert_of_mem _ (mem_union.mpr (Or.inr φ₂.self_mem_subformSet))
    · rcases ih₁ ck h1 c k heq with h | h | h | h | ⟨pl, hc, c₁, c₂, hpl, hm1, hm2⟩ |
        ⟨pl, hc, b, c₁, hpl, hb, hm1⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pl, hc, c₁, c₂, hpl,
          mem_insert_of_mem _ (mem_union.mpr (Or.inl hm1)),
          mem_insert_of_mem _ (mem_union.mpr (Or.inl hm2))⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pl, hc, b, c₁, hpl, hb,
          mem_insert_of_mem _ (mem_union.mpr (Or.inl hm1))⟩))))
    · rcases ih₂ ck h2 c k heq with h | h | h | h | ⟨pl, hc, c₁, c₂, hpl, hm1, hm2⟩ |
        ⟨pl, hc, b, c₁, hpl, hb, hm1⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pl, hc, c₁, c₂, hpl,
          mem_insert_of_mem _ (mem_union.mpr (Or.inr hm1)),
          mem_insert_of_mem _ (mem_union.mpr (Or.inr hm2))⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pl, hc, b, c₁, hpl, hb,
          mem_insert_of_mem _ (mem_union.mpr (Or.inr hm1))⟩))))
  | @bdAll n b ψ ih =>
    intro ck hck c k heq
    rw [Delta0A.subformSet_bdAll, mem_insert_iff] at hck
    rcases hck with hself | h1
    · obtain ⟨rfl, rfl⟩ := pair_inj.mp (heq.symm.trans hself)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pair (natZF b.val) ψ.toZFCode, rfl,
        natZF b.val, ψ.toZFCode, rfl, natZF_mem_natZF_iff.mpr b.isLt, ?_⟩))))
      rw [← natZF_succ]
      exact mem_insert_of_mem _ ψ.self_mem_subformSet
    · rcases ih ck h1 c k heq with h | h | h | h | ⟨pl, hc, c₁, c₂, hpl, hm1, hm2⟩ |
        ⟨pl, hc, b', c₁, hpl, hb, hm1⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pl, hc, c₁, c₂, hpl,
          mem_insert_of_mem _ hm1, mem_insert_of_mem _ hm2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pl, hc, b', c₁, hpl, hb,
          mem_insert_of_mem _ hm1⟩))))

private theorem rank_lt_pair_left (a b : ZFSet.{u}) : a.rank < (pair a b).rank :=
  (rank_lt_of_mem (mem_singleton.mpr rfl)).trans
    (rank_lt_of_mem (mem_insert_iff.mpr (Or.inl rfl)))

private theorem rank_lt_pair_right (a b : ZFSet.{u}) : b.rank < (pair a b).rank :=
  (rank_lt_of_mem (mem_insert_of_mem _ (mem_singleton.mpr rfl))).trans
    (rank_lt_of_mem (mem_insert_of_mem _ (mem_singleton.mpr rfl)))

/-- Soundness of `IsGoodCodeSet`: every `pair c (natZF n) ∈ F` decodes to a genuine
`φ : Delta0A n` with `c = φ.toZFCode`. -/
theorem exists_delta0A_of_isGoodCodeSet {F : ZFSet.{u}} (hF : IsGoodCodeSet F) :
    ∀ (c : ZFSet.{u}) (n : ℕ), pair c (natZF.{u} n) ∈ F →
      ∃ φ : Delta0A n, c = φ.toZFCode.{u} := by
  intro c
  refine WellFoundedLT.induction (motive := fun r ↦ ∀ c : ZFSet.{u}, c.rank = r →
    ∀ n : ℕ, pair c (natZF.{u} n) ∈ F → ∃ φ : Delta0A n, c = φ.toZFCode.{u}) c.rank ?_ c rfl
  intro r ih c hr n hmem
  rcases hF _ hmem c (natZF n) rfl with
    ⟨pl, hc, rfl⟩ | ⟨pl, hc, i, j, rfl, hi, hj⟩ | ⟨pl, hc, i, j, rfl, hi, hj⟩ |
    ⟨i, hc, hi⟩ | ⟨pl, hc, c₁, c₂, rfl, hm1, hm2⟩ | ⟨pl, hc, b, c₁, rfl, hb, hm1⟩
  · exact ⟨.falsum, hc⟩
  · obtain ⟨a, ha, rfl⟩ := mem_natZF_iff.mp hi
    obtain ⟨b, hb, rfl⟩ := mem_natZF_iff.mp hj
    exact ⟨.eq ⟨a, ha⟩ ⟨b, hb⟩, hc⟩
  · obtain ⟨a, ha, rfl⟩ := mem_natZF_iff.mp hi
    obtain ⟨b, hb, rfl⟩ := mem_natZF_iff.mp hj
    exact ⟨.mem ⟨a, ha⟩ ⟨b, hb⟩, hc⟩
  · obtain ⟨a, ha, rfl⟩ := mem_natZF_iff.mp hi
    exact ⟨.pred ⟨a, ha⟩, hc⟩
  · have h1 : c₁.rank < r := hr ▸ hc ▸
      (rank_lt_pair_left c₁ c₂).trans (rank_lt_pair_right _ _)
    have h2 : c₂.rank < r := hr ▸ hc ▸
      (rank_lt_pair_right c₁ c₂).trans (rank_lt_pair_right _ _)
    obtain ⟨φ₁, rfl⟩ := ih c₁.rank h1 c₁ rfl n hm1
    obtain ⟨φ₂, rfl⟩ := ih c₂.rank h2 c₂ rfl n hm2
    exact ⟨φ₁.imp φ₂, hc⟩
  · obtain ⟨a, ha, rfl⟩ := mem_natZF_iff.mp hb
    have h1 : c₁.rank < r := hr ▸ hc ▸
      (rank_lt_pair_right _ c₁).trans (rank_lt_pair_right _ _)
    rw [← natZF_succ] at hm1
    obtain ⟨ψ, rfl⟩ := ih c₁.rank h1 c₁ rfl (n + 1) hm1
    exact ⟨.bdAll ⟨a, ha⟩ ψ, hc⟩

/-- `t = encodeVec ![a, b, c]` is $\Delta_0$ in `(t, a, b, c, natZF 0, natZF 1, natZF 2)`. -/
theorem isD0_eq_encodeVec3_rel :
    IsD0 7 (fun xs : Fin 7 → ZFSet.{u} ↦
      (∀ q ∈ xs 0, q = pair (xs 4) (xs 1) ∨ q = pair (xs 5) (xs 2) ∨ q = pair (xs 6) (xs 3)) ∧
      pair (xs 4) (xs 1) ∈ xs 0 ∧ pair (xs 5) (xs 2) ∈ xs 0 ∧ pair (xs 6) (xs 3) ∈ xs 0) :=
  (IsD0.bdAll 0 <| (isD0_eq_pair.relabel ![0, 5, 2]).or <|
    (isD0_eq_pair.relabel ![0, 6, 3]).or (isD0_eq_pair.relabel ![0, 7, 4])).and <|
    (isD0_pair_mem.relabel ![4, 1, 0]).and <|
      (isD0_pair_mem.relabel ![5, 2, 0]).and (isD0_pair_mem.relabel ![6, 3, 0])

theorem eq_encodeVec3_iff (t a b c : ZFSet.{u}) :
    t = encodeVec ![a, b, c] ↔
      (∀ q ∈ t, q = pair (natZF.{u} 0) a ∨ q = pair (natZF.{u} 1) b ∨ q = pair (natZF.{u} 2) c) ∧
      pair (natZF.{u} 0) a ∈ t ∧ pair (natZF.{u} 1) b ∈ t ∧ pair (natZF.{u} 2) c ∈ t := by
  constructor
  · rintro rfl
    refine ⟨fun q hq ↦ ?_,
      (pair_natZF_mem_encodeVec ![a, b, c] 0 a).mpr rfl,
      (pair_natZF_mem_encodeVec ![a, b, c] 1 b).mpr rfl,
      (pair_natZF_mem_encodeVec ![a, b, c] 2 c).mpr rfl⟩
    obtain ⟨i, rfl⟩ := (mem_encodeVec_iff ![a, b, c] q).mp hq
    match i with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr rfl)
  · rintro ⟨hall, h0, h1, h2⟩
    ext q
    rw [mem_encodeVec_iff]
    constructor
    · intro hq
      rcases hall q hq with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2

/-- `t = encodeVec ![a, b, c, d]` is $\Delta_0$ in
`(t, a, b, c, d, natZF 0, natZF 1, natZF 2, natZF 3)`. -/
theorem isD0_eq_encodeVec4_rel :
    IsD0 9 (fun xs : Fin 9 → ZFSet.{u} ↦
      (∀ q ∈ xs 0, q = pair (xs 5) (xs 1) ∨ q = pair (xs 6) (xs 2) ∨
        q = pair (xs 7) (xs 3) ∨ q = pair (xs 8) (xs 4)) ∧
      pair (xs 5) (xs 1) ∈ xs 0 ∧ pair (xs 6) (xs 2) ∈ xs 0 ∧
      pair (xs 7) (xs 3) ∈ xs 0 ∧ pair (xs 8) (xs 4) ∈ xs 0) :=
  (IsD0.bdAll 0 <| (isD0_eq_pair.relabel ![0, 6, 2]).or <|
    (isD0_eq_pair.relabel ![0, 7, 3]).or <|
    (isD0_eq_pair.relabel ![0, 8, 4]).or (isD0_eq_pair.relabel ![0, 9, 5])).and <|
    (isD0_pair_mem.relabel ![5, 1, 0]).and <|
      (isD0_pair_mem.relabel ![6, 2, 0]).and <|
        (isD0_pair_mem.relabel ![7, 3, 0]).and (isD0_pair_mem.relabel ![8, 4, 0])

theorem eq_encodeVec4_iff (t a b c d : ZFSet.{u}) :
    t = encodeVec ![a, b, c, d] ↔
      (∀ q ∈ t, q = pair (natZF.{u} 0) a ∨ q = pair (natZF.{u} 1) b ∨
        q = pair (natZF.{u} 2) c ∨ q = pair (natZF.{u} 3) d) ∧
      pair (natZF.{u} 0) a ∈ t ∧ pair (natZF.{u} 1) b ∈ t ∧
      pair (natZF.{u} 2) c ∈ t ∧ pair (natZF.{u} 3) d ∈ t := by
  constructor
  · rintro rfl
    refine ⟨fun q hq ↦ ?_,
      (pair_natZF_mem_encodeVec ![a, b, c, d] 0 a).mpr rfl,
      (pair_natZF_mem_encodeVec ![a, b, c, d] 1 b).mpr rfl,
      (pair_natZF_mem_encodeVec ![a, b, c, d] 2 c).mpr rfl,
      (pair_natZF_mem_encodeVec ![a, b, c, d] 3 d).mpr rfl⟩
    obtain ⟨i, rfl⟩ := (mem_encodeVec_iff ![a, b, c, d] q).mp hq
    match i with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr (Or.inl rfl))
    | 3 => exact Or.inr (Or.inr (Or.inr rfl))
  · rintro ⟨hall, h0, h1, h2, h3⟩
    ext q
    rw [mem_encodeVec_iff]
    constructor
    · intro hq
      rcases hall q hq with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨i, rfl⟩
      match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3

/-! ### 2. $\Sigma_1(A)$ Subsets, the Projectum `reductOrd`, and Half 1 -/

/-- `IsSigma1SetA ρ A B`: `B ⊆ jensen ρ` is $\Sigma_1(A)$-definable over `⟨jensen ρ, A⟩` with
finitely many parameters in `jensen ρ`. -/
def IsSigma1SetA (ρ : Ordinal.{u}) (A B : Set ZFSet.{u}) : Prop :=
  (∀ x ∈ B, x ∈ jensen ρ) ∧
  ∃ (n : ℕ) (φ : Delta0A (n + 2)) (ps : Fin n → ZFSet.{u}),
    (∀ i, ps i ∈ jensen ρ) ∧
    ∀ x ∈ jensen ρ, x ∈ B ↔ ∃ z ∈ jensen ρ, φ.Eval A (Fin.snoc (Fin.snoc ps x) z)

@[simp] theorem isSigma1SetA_empty (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) :
    IsSigma1SetA ρ A ∅ :=
  ⟨fun _ h ↦ h.elim, 0, Delta0A.falsum, Fin.elim0, fun i ↦ Fin.elim0 i,
    fun _ _ ↦ ⟨False.elim, fun ⟨_, _, h⟩ ↦ h⟩⟩

/-- `HasNewSigma1SubsetA ρ A δ`: `0 < δ ≤ ρ` and there is a $\Sigma_1(A)$-definable subset of
`jensen δ` not represented by any element of `jensen ρ`. -/
def HasNewSigma1SubsetA (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) (δ : Ordinal.{u}) : Prop :=
  0 < δ ∧ δ ≤ ρ ∧
  ∃ B : Set ZFSet.{u}, IsSigma1SetA ρ A B ∧ (∀ x ∈ B, x ∈ jensen δ) ∧
    ¬ ∃ s ∈ jensen ρ, ∀ x ∈ jensen δ, x ∈ B ↔ x ∈ s

theorem hasNewSigma1SubsetA_self {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} (hρ : 0 < ρ) :
    HasNewSigma1SubsetA ρ A ρ := by
  refine ⟨hρ, le_rfl, {x | x ∈ jensen ρ},
    ⟨fun _ hx ↦ hx, 0, Delta0A.top, Fin.elim0, fun i ↦ Fin.elim0 i, fun x hx ↦ ?_⟩,
    fun _ hx ↦ hx, ?_⟩
  · exact ⟨fun _ ↦ ⟨∅, (isRudClosedSet_jensen_of_pos hρ).empty_mem, by simp⟩, fun _ ↦ hx⟩
  · rintro ⟨s, hsJ, hs⟩
    exact mem_irrefl s ((hs s hsJ).mp hsJ)

/-- The $\Sigma_1(A)$-projectum `reductOrd ρ A` of `⟨jensen ρ, A⟩` (measured in $J$-indices). -/
noncomputable def reductOrd (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) : Ordinal.{u} :=
  sInf {δ : Ordinal.{u} | HasNewSigma1SubsetA ρ A δ}

theorem reductOrd_spec {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} (hρ : 0 < ρ) :
    HasNewSigma1SubsetA ρ A (reductOrd ρ A) :=
  csInf_mem (s := {δ : Ordinal.{u} | HasNewSigma1SubsetA ρ A δ}) ⟨ρ, hasNewSigma1SubsetA_self hρ⟩

theorem reductOrd_pos {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} (hρ : 0 < ρ) :
    0 < reductOrd ρ A :=
  (reductOrd_spec hρ).1

theorem reductOrd_le {ρ : Ordinal.{u}} {A : Set ZFSet.{u}} (hρ : 0 < ρ) :
    reductOrd ρ A ≤ ρ :=
  (reductOrd_spec hρ).2.1

theorem reductOrd_le_of_hasNew {ρ δ : Ordinal.{u}} {A : Set ZFSet.{u}}
    (h : HasNewSigma1SubsetA ρ A δ) : reductOrd ρ A ≤ δ :=
  csInf_le (OrderBot.bddBelow _) h

theorem exists_rep_of_lt_reductOrd {ρ δ : Ordinal.{u}} {A B : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδlt : δ < reductOrd ρ A) (hB : IsSigma1SetA ρ A B) :
    ∃ s ∈ jensen ρ, ∀ x ∈ jensen δ, x ∈ B ↔ x ∈ s := by
  have hδρ : δ < ρ := lt_of_lt_of_le hδlt (reductOrd_le hρ)
  have hJδJ : jensen δ ∈ jensen ρ := jensen_mem_of_lt hδρ
  obtain ⟨hBsub, n, φ, ps, hpsJ, hBdef⟩ := hB
  let B' : Set ZFSet.{u} := {x | x ∈ B ∧ x ∈ jensen δ}
  have hB' : IsSigma1SetA ρ A B' := by
    refine ⟨fun x hx ↦ hBsub x hx.1, n + 1,
      (Delta0A.mem (Fin.last (n + 1)).castSucc (Fin.last n).castSucc.castSucc).and
        (φ.mapVars (Fin.snoc (Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc.castSucc)
          (Fin.last (n + 1)).castSucc) (Fin.last (n + 2)))),
      Fin.snoc ps (jensen δ), fun i ↦ by
        cases i using Fin.lastCases with
        | last => simpa using hJδJ
        | cast j => simpa using hpsJ j,
      fun x hx ↦ ?_⟩
    have hcomp : ∀ z : ZFSet.{u},
        Fin.snoc (Fin.snoc (Fin.snoc ps (jensen δ)) x) z ∘
          Fin.snoc (Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc.castSucc)
            (Fin.last (n + 1)).castSucc) (Fin.last (n + 2)) =
        Fin.snoc (Fin.snoc ps x) z := fun z ↦ funext fun idx ↦ by
      cases idx using Fin.lastCases with
      | last => simp
      | cast idx1 => cases idx1 using Fin.lastCases <;> simp
    simp only [B', Set.mem_ofPred_eq, Delta0A.eval_and, Delta0A.eval_mem, Delta0A.mapVars_eval,
      Fin.snoc_castSucc, Fin.snoc_last, hcomp, hBdef x hx]
    exact ⟨fun ⟨⟨z, hz, hφz⟩, hxδ⟩ ↦ ⟨z, hz, hxδ, hφz⟩,
      fun ⟨z, hz, hxδ, hφz⟩ ↦ ⟨⟨z, hz, hφz⟩, hxδ⟩⟩
  by_contra hno
  have hNew : HasNewSigma1SubsetA ρ A δ :=
    ⟨hδ0, hδρ.le, B', hB', fun _ hx ↦ hx.2, fun ⟨s, hsJ, hs⟩ ↦
      hno ⟨s, hsJ, fun x hxδ ↦ by simpa [B', hxδ] using hs x hxδ⟩⟩
  exact not_lt_of_ge (reductOrd_le_of_hasNew hNew) hδlt

/-- Every finite stage `sStage m` (`m : ℕ`) has finitely many elements. -/
theorem finite_mem_sStage_nat :
    ∀ m : ℕ, Set.Finite {y : ZFSet.{u} | y ∈ sStage (m : Ordinal.{u})} := by
  intro m
  induction m with
  | zero =>
    have hE : {y : ZFSet.{u} | y ∈ sStage ((0 : ℕ) : Ordinal.{u})} = ∅ := by
      ext y; simp [sStage_zero]
    rw [hE]; exact Set.finite_empty
  | succ m ih =>
    have hEq : sStage ((m + 1 : ℕ) : Ordinal.{u}) =
        basisStep (insert (sStage (m : Ordinal.{u})) (sStage (m : Ordinal.{u}))) := by
      rw [Nat.cast_add, Nat.cast_one, sStage_add_one]
    let S : Set ZFSet.{u} := {y | y ∈ insert (sStage (m : Ordinal.{u})) (sStage (m : Ordinal.{u}))}
    have hSfin : S.Finite := by
      have hSeq : S = insert (sStage (m : Ordinal.{u})) {y | y ∈ sStage (m : Ordinal.{u})} := by
        ext y; simp [S]
      rw [hSeq]; exact ih.insert _
    have hSub : {y : ZFSet.{u} | y ∈ sStage ((m + 1 : ℕ) : Ordinal.{u})} ⊆
        S ∪ ⋃ i : Fin 17, (fun p : ZFSet.{u} × ZFSet.{u} ↦ basisOp i p.1 p.2) '' (S ×ˢ S) := by
      intro y hy
      change y ∈ sStage ((m + 1 : ℕ) : Ordinal.{u}) at hy
      rw [hEq, mem_basisStep_iff] at hy
      rcases hy with hyS | ⟨i, a, ha, b, hb, rfl⟩
      · exact Or.inl hyS
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨a, b⟩, ⟨ha, hb⟩, rfl⟩)
    refine Set.Finite.subset ?_ hSub
    exact hSfin.union (Set.finite_iUnion fun i ↦ (hSfin.prod hSfin).image _)

/-- Any set `w` with finitely many elements all belonging to `jensen ρ` (`0 < ρ`) belongs to
`jensen ρ`. -/
theorem mem_jensen_of_finite_subset {ρ : Ordinal.{u}} (hρ : 0 < ρ) {w : ZFSet.{u}}
    (hfin : Set.Finite {y : ZFSet.{u} | y ∈ w}) (hsub : ∀ y ∈ w, y ∈ jensen ρ) :
    w ∈ jensen ρ := by
  classical
  have hrc := isRudClosedSet_jensen_of_pos hρ
  have hGen : ∀ (F : Finset ZFSet.{u}), (∀ y ∈ F, y ∈ jensen ρ) →
      ∀ w : ZFSet.{u}, (∀ y, y ∈ w ↔ y ∈ F) → w ∈ jensen ρ := by
    intro F
    refine Finset.induction_on F ?_ ?_
    · intro _ w hw
      have hwE : w = ∅ := by ext y; simp [hw y]
      rw [hwE]; exact hrc.empty_mem
    · intro a F' haF' ih hSubF w hw
      let w' : ZFSet.{u} := w.sep (· ≠ a)
      have hw' : ∀ y, y ∈ w' ↔ y ∈ F' := fun y ↦ by
        simp only [w', mem_sep, hw y, Finset.mem_insert]
        exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun hy ↦ ⟨Or.inr hy, fun h ↦ haF' (h ▸ hy)⟩⟩
      have hw'J : w' ∈ jensen ρ :=
        ih (fun y hy ↦ hSubF y (Finset.mem_insert_of_mem hy)) w' hw'
      have hwEq : w = insert a w' := by
        ext y; rw [mem_insert_iff, hw y, hw' y, Finset.mem_insert]
      rw [hwEq]; exact hrc.insert_mem (hSubF a (Finset.mem_insert_self a F')) hw'J
  exact hGen hfin.toFinset (fun y hy ↦ hsub y (hfin.mem_toFinset.mp hy)) w
    fun y ↦ hfin.mem_toFinset.symm

/-- Every element of `jensen 1` is finite. -/
theorem finite_of_mem_jensen_one {u : ZFSet.{u}} (hu : u ∈ jensen (1 : Ordinal.{u})) :
    Set.Finite {y : ZFSet.{u} | y ∈ u} := by
  obtain ⟨ν, hν, huν⟩ := exists_sStage_of_mem_jensen one_pos hu
  rw [mul_one] at hν
  obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hν
  exact (finite_mem_sStage_nat m).subset fun y hy ↦ (isTransitive_sStage _).mem_trans hy huν

private theorem ordinal_pos_cases {o : Ordinal.{u}} (ho : 0 < o) :
    o = 1 ∨ (∃ δ : Ordinal.{u}, 0 < δ ∧ o = δ + 1) ∨ IsSuccLimit o := by
  induction o using Ordinal.limitRecOn with
  | zero => exact (lt_irrefl 0 ho).elim
  | add_one δ _ =>
    rcases eq_or_ne δ 0 with rfl | hne
    · exact Or.inl (zero_add 1)
    · exact Or.inr (Or.inl ⟨δ, pos_iff_ne_zero.mpr hne, rfl⟩)
  | limit o hlim _ => exact Or.inr (Or.inr hlim)

/-- Helper: every `u ∈ jensen (δ + 1)` belongs to `sStage (ω * δ + m)` for some `m : ℕ`. -/
private theorem exists_nat_sStage_of_mem_jensen_succ {δ : Ordinal.{u}} {u : ZFSet.{u}}
    (hu : u ∈ jensen (δ + 1)) : ∃ m : ℕ, u ∈ sStage (Ordinal.omega0 * δ + m) := by
  have hδ1pos : (0 : Ordinal.{u}) < δ + 1 := lt_of_le_of_lt zero_le (lt_add_one δ)
  obtain ⟨ν, hν, huν⟩ := exists_sStage_of_mem_jensen hδ1pos hu
  have hνlt : ν < Ordinal.omega0 * δ + Ordinal.omega0 := by rwa [mul_add, mul_one] at hν
  rcases le_or_gt ν (Ordinal.omega0 * δ) with hle | hgt
  · exact ⟨0, sStage_subset_of_le (by simpa using hle) huν⟩
  · have hsub : ν - Ordinal.omega0 * δ < Ordinal.omega0 := by
      by_contra hge
      have h1 := add_le_add_right (not_lt.mp hge) (Ordinal.omega0 * δ)
      rw [Ordinal.add_sub_cancel_of_le hgt.le] at h1
      exact not_lt_of_ge h1 hνlt
    obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hsub
    refine ⟨m, sStage_subset_of_le ?_ huν⟩
    rw [← hm, Ordinal.add_sub_cancel_of_le hgt.le]

/-- **Pulling back a $\Sigma_1(A)$ predicate along a set relation `f ∈ jensen ρ`**. -/
private theorem isSigma1SetA_pullback {ρ : Ordinal.{u}} {A B : Set ZFSet.{u}}
    (hB : IsSigma1SetA ρ A B) {dom cod f : ZFSet.{u}}
    (hdom : dom ∈ jensen ρ) (hcod : cod ∈ jensen ρ) (hf : f ∈ jensen ρ) :
    IsSigma1SetA ρ A {a | a ∈ dom ∧ ∃ y ∈ cod, pair a y ∈ f ∧ y ∈ B} := by
  have htr := isTransitive_jensen ρ
  obtain ⟨_, n, φ, ps, hpsJ, hBdef⟩ := hB
  let ps' : Fin (n + 3) → ZFSet.{u} := Fin.snoc (Fin.snoc (Fin.snoc ps dom) cod) f
  have hps'J : ∀ i, ps' i ∈ jensen ρ := fun i ↦ by
    cases i using Fin.lastCases with
    | last => simpa [ps'] using hf
    | cast i1 =>
      cases i1 using Fin.lastCases with
      | last => simpa [ps'] using hcod
      | cast i2 =>
        cases i2 using Fin.lastCases with
        | last => simpa [ps'] using hdom
        | cast j => simpa [ps'] using hpsJ j
  let idxDom : Fin (n + 5) := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let idxCod : Fin (n + 5) := (Fin.last (n + 1)).castSucc.castSucc.castSucc
  let idxF : Fin (n + 5) := (Fin.last (n + 2)).castSucc.castSucc
  let idxA : Fin (n + 5) := (Fin.last (n + 3)).castSucc
  let idxZ : Fin (n + 5) := Fin.last (n + 4)
  let idxY : Fin (n + 6) := Fin.last (n + 5)
  let body : Delta0A (n + 6) :=
    (d0APairMem.mapVars ![idxA.castSucc, idxY, idxF.castSucc]).and
      (φ.mapVars (Fin.snoc (Fin.snoc
        (fun j : Fin n ↦ j.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
        idxY) idxZ.castSucc))
  let ψ : Delta0A (n + 5) := (Delta0A.mem idxA idxDom).and (Delta0A.bdEx idxCod body)
  refine ⟨fun a ha ↦ htr.mem_trans ha.1 hdom, n + 3, ψ, ps', hps'J, fun a _ ↦ ?_⟩
  have hEval : ∀ z : ZFSet.{u},
      ψ.Eval A (Fin.snoc (Fin.snoc ps' a) z) ↔
        a ∈ dom ∧ ∃ y ∈ cod, pair a y ∈ f ∧ φ.Eval A (Fin.snoc (Fin.snoc ps y) z) := by
    intro z
    simp only [ψ, body, Delta0A.eval_and, Delta0A.eval_mem, Delta0A.eval_bdEx,
      Delta0A.mapVars_eval, idxDom, idxCod, idxF, idxA, idxZ, idxY, ps',
      Fin.snoc_castSucc, Fin.snoc_last]
    refine and_congr Iff.rfl (exists_congr fun y ↦ and_congr Iff.rfl ?_)
    have h1 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc ps dom) cod) f) a) z) y ∘
        ![(Fin.last (n + 3)).castSucc.castSucc, Fin.last (n + 5),
          (Fin.last (n + 2)).castSucc.castSucc.castSucc] = ![a, y, f] :=
      funext fun r ↦ by match r with | 0 => simp | 1 => simp | 2 => simp
    have h2 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc ps dom) cod) f) a) z) y ∘
        Fin.snoc (Fin.snoc
          (fun j : Fin n ↦ j.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (n + 5))) (Fin.last (n + 4)).castSucc =
        Fin.snoc (Fin.snoc ps y) z := funext fun r ↦ by
      cases r using Fin.lastCases with
      | last => simp
      | cast r1 => cases r1 using Fin.lastCases <;> simp
    rw [h1, eval_d0A_pair_mem, h2]
  constructor
  · rintro ⟨haDom, y, hyCod, haf, hyB⟩
    obtain ⟨z, hzJ, hφz⟩ := (hBdef y (htr.mem_trans hyCod hcod)).mp hyB
    exact ⟨z, hzJ, (hEval z).mpr ⟨haDom, y, hyCod, haf, hφz⟩⟩
  · rintro ⟨z, hzJ, hψz⟩
    obtain ⟨haDom, y, hyCod, haf, hφz⟩ := (hEval z).mp hψz
    exact ⟨haDom, y, hyCod, haf, (hBdef y (htr.mem_trans hyCod hcod)).mpr ⟨z, hzJ, hφz⟩⟩

/-- **Half 1 (Bounded $\Sigma_1(A)$ Separation Below the Projectum)**:
For every `B` that is $\Sigma_1(A)$-definable over `⟨jensen ρ, A⟩` and every
`u ∈ jensen (reductOrd ρ A)`, we have `u.sep (· ∈ B) ∈ jensen ρ`. -/
theorem sep_sigma1A_mem_jensen_of_mem_reductOrd {ρ : Ordinal.{u}} {A B : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hB : IsSigma1SetA ρ A B) {u : ZFSet.{u}} (hu : u ∈ jensen (reductOrd ρ A)) :
    u.sep (· ∈ B) ∈ jensen ρ := by
  have hrc := isRudClosedSet_jensen_of_pos hρ
  set ρ₁ := reductOrd ρ A with hρ₁_def
  have hρ₁_pos : 0 < ρ₁ := reductOrd_pos hρ
  have hρ₁_le : ρ₁ ≤ ρ := reductOrd_le hρ
  have huJ : u ∈ jensen ρ := jensen_subset_of_le hρ₁_le hu
  rcases ordinal_pos_cases hρ₁_pos with h1 | ⟨δ, hδpos, hδEq⟩ | hlim
  · rw [h1] at hu
    exact mem_jensen_of_finite_subset hρ
      ((finite_of_mem_jensen_one hu).subset fun _ hy ↦ (mem_sep.mp hy).1)
      fun y hy ↦ (isTransitive_jensen ρ).mem_trans (mem_sep.mp hy).1 huJ
  · have hδlt : δ < ρ₁ := hδEq ▸ Order.lt_succ δ
    have hδρ : δ < ρ := lt_of_lt_of_le hδlt hρ₁_le
    have hJδJ : jensen δ ∈ jensen ρ := jensen_mem_of_lt hδρ
    rw [hδEq] at hu
    obtain ⟨m, hum⟩ := exists_nat_sStage_of_mem_jensen_succ hu
    obtain ⟨f, hfJ1, _, hfSv, hfSurj⟩ := exists_surj_jensen_sStage_add_nat hδpos m
    have hfJ : f ∈ jensen ρ := jensen_subset_of_le (hδEq ▸ hρ₁_le) hfJ1
    have hB' := isSigma1SetA_pullback hB hJδJ huJ hfJ
    obtain ⟨s, hsJ, hsRep⟩ := exists_rep_of_lt_reductOrd hρ hδpos (hρ₁_def ▸ hδlt) hB'
    let s' : ZFSet.{u} := s ∩ jensen δ
    have hs'J : s' ∈ jensen ρ := hrc.inter_mem hsJ hJδJ
    have hEqSep : u.sep (· ∈ B) = u.sep (fun y ↦ ∃ a ∈ s', pair a y ∈ f) := by
      ext y; simp only [mem_sep]
      refine and_congr_right fun hyu ↦ ?_
      constructor
      · intro hyB
        have hym : y ∈ sStage (Ordinal.omega0 * δ + m) :=
          (isTransitive_sStage _).mem_trans hyu hum
        obtain ⟨a, haδ, haf⟩ := hfSurj y hym
        have haS : a ∈ s := (hsRep a haδ).mp ⟨haδ, y, hyu, haf, hyB⟩
        exact ⟨a, mem_inter.mpr ⟨haS, haδ⟩, haf⟩
      · rintro ⟨a, haS', haf⟩
        obtain ⟨haS, haδ⟩ := mem_inter.mp haS'
        obtain ⟨_, y', _, haf', hy'B⟩ := (hsRep a haδ).mpr haS
        rwa [hfSv a y y' haf haf']
    rw [hEqSep]
    have hD0 : IsD0 3 (fun ws : Fin 3 → ZFSet.{u} ↦ ∃ a ∈ ws 1, pair a (ws 0) ∈ ws 2) :=
      IsD0.bdEx 1 (isD0_pair_mem.relabel ![0, 1, 3])
    exact hrc hD0.isRudimentary_sep ![u, s', f] (fun i ↦ by
      match i with | 0 => exact huJ | 1 => exact hs'J | 2 => exact hfJ)
  · rw [jensen_of_isSuccLimit hlim, mem_iUnion] at hu
    obtain ⟨⟨δ, hδlt⟩, huδ⟩ := hu
    have hδ1pos : (0 : Ordinal.{u}) < δ + 1 := lt_of_le_of_lt zero_le (lt_add_one δ)
    have hδ1lt : δ + 1 < ρ₁ := hlim.succ_lt hδlt
    have huδ1 : u ∈ jensen (δ + 1) := jensen_subset_of_le (Order.le_succ δ) huδ
    obtain ⟨s, hsJ, hsRep⟩ := exists_rep_of_lt_reductOrd hρ hδ1pos (hρ₁_def ▸ hδ1lt) hB
    have hEq : u.sep (· ∈ B) = u ∩ s := by
      ext x; simp only [mem_sep, mem_inter]
      refine and_congr_right fun hxu ↦ ?_
      exact hsRep x ((isTransitive_jensen (δ + 1)).mem_trans hxu huδ1)
    rw [hEq]
    exact hrc.inter_mem huJ hsJ

/-! ### 3. Half 2: No New Bounded Subsets Below `reductOrd` -/

/-- Packing an arbitrary `StrictHullA τ A (jensen δ ∪ Set.range ps0)` element into a single
4-ary `Delta0A 4` formula with unique `y` and single parameter `x ∈ jensen δ`. -/
theorem exists_delta0A4_of_mem_strictHullA {τ δ : Ordinal.{u}} {A : Set ZFSet.{u}}
    (hδ : 0 < δ) {k : ℕ} (ps0 : Fin k → ZFSet.{u}) {y : ZFSet.{u}}
    (hy : y ∈ StrictHullA τ A ({z | z ∈ jensen δ} ∪ Set.range ps0)) :
    ∃ (θ : Delta0A 4) (x : ZFSet.{u}), x ∈ jensen δ ∧
      (∃ u ∈ jensen τ, θ.Eval A ![vecToTuple ps0, x, y, u]) ∧
      ∀ y' ∈ jensen τ, (∃ u' ∈ jensen τ, θ.Eval A ![vecToTuple ps0, x, y', u']) → y' = y := by
  classical
  obtain ⟨hyJ, m, φ, xs, hxs, u, huJ, hev⟩ := hy
  let as : Fin m → ZFSet.{u} := fun i ↦ if (xs i) ∈ jensen δ then xs i else ∅
  have hasδ : ∀ i, as i ∈ jensen δ := fun i ↦ by
    by_cases h : xs i ∈ jensen δ
    · simp [as, h]
    · simp [as, h, (isRudClosedSet_jensen_of_pos hδ).empty_mem]
  have hChoice : ∀ i : Fin m, ∃ idx : Fin (k + m),
      Fin.append ps0 as idx = xs i := fun i ↦ by
    by_cases h : xs i ∈ jensen δ
    · refine ⟨Fin.natAdd k i, ?_⟩
      simp [Fin.append_right, as, h]
    · rcases (hxs i).1 with h1 | ⟨j, hj⟩
      · exact (h h1).elim
      · exact ⟨Fin.castAdd m j, by simp [Fin.append_left, hj]⟩
  choose fIdx hfIdx using hChoice
  let fMap : Fin (m + 2) → Fin (k + m + 2) :=
    Fin.snoc (Fin.snoc (fun i : Fin m ↦ (fIdx i).castSucc.castSucc)
      (Fin.last (k + m)).castSucc) (Fin.last (k + m + 1))
  let φ1 : Delta0A (k + m + 2) := (unifDelta0A.{u} φ).mapVars fMap
  obtain ⟨θ, hθ⟩ := exists_delta0A_pack_two_vecs φ1
  have hEq : ∀ y' u' : ZFSet.{u},
      θ.Eval A ![vecToTuple ps0, vecToTuple as, y', u'] ↔
        (unifDelta0A.{u} φ).Eval A (Fin.snoc (Fin.snoc xs y') u') := by
    intro y' u'
    have hVec : ![vecToTuple ps0, vecToTuple as, y', u'] =
        Fin.cons (vecToTuple ps0) (Fin.cons (vecToTuple as) ![y', u']) := by
      funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
    rw [hVec, hθ]
    simp only [φ1, Delta0A.mapVars_eval]
    refine iff_of_eq (congrArg ((unifDelta0A.{u} φ).Eval A) (funext fun r ↦ ?_))
    cases r using Fin.lastCases with
    | last =>
      have h1 : fMap (Fin.last (m + 1)) = Fin.natAdd (k + m) (1 : Fin 2) :=
        Fin.ext (by simp [fMap])
      simp only [Function.comp_apply, h1, Fin.append_right, Fin.snoc_last]
      rfl
    | cast r1 =>
      cases r1 using Fin.lastCases with
      | last =>
        have h1 : fMap (Fin.last m).castSucc = Fin.natAdd (k + m) (0 : Fin 2) :=
          Fin.ext (by simp [fMap])
        simp only [Function.comp_apply, h1, Fin.append_right, Fin.snoc_castSucc, Fin.snoc_last]
        rfl
      | cast i =>
        have h1 : fMap i.castSucc.castSucc = Fin.castAdd 2 (fIdx i) :=
          Fin.ext (by simp [fMap])
        simp only [Function.comp_apply, h1, Fin.append_left, Fin.snoc_castSucc, hfIdx i]
  refine ⟨θ, vecToTuple as, vecToTuple_mem_jensen hδ as hasδ,
    ⟨u, huJ, (hEq y u).mpr hev⟩, fun y' _ ⟨u', hu'J, hθ'⟩ ↦ ?_⟩
  exact unifDelta0A_unique φ hu'J huJ ((hEq y' u').mp hθ') hev

/-- Auxiliary $\Delta_0$ witness predicate for 4-ary `Delta0A` satisfaction over `A = ∅`,
packed inside a single witness set `z`. -/
private def Sat4Witness (p0 n0 n1 n2 n3 n4 n5 emp c x y z : ZFSet.{u}) : Prop :=
  ∃ w ∈ z, ∃ D ∈ z, ∃ F ∈ z, ∃ T ∈ z, ∃ D4 ∈ z, ∃ t ∈ z, ∃ ck ∈ z, ∃ u ∈ z,
    w.IsTransitive ∧ p0 ∈ w ∧ x ∈ w ∧ y ∈ w ∧ u ∈ w ∧
    IsLocalSat w emp D F T ∧
    (∀ q ∈ F, ∀ c' k', q = pair c' k' →
      (∃ pl, c' = pair n0 pl ∧ pl = ∅) ∨
      (∃ pl, c' = pair n1 pl ∧ ∃ i j, pl = pair i j ∧ i ∈ k' ∧ j ∈ k') ∨
      (∃ pl, c' = pair n2 pl ∧ ∃ i j, pl = pair i j ∧ i ∈ k' ∧ j ∈ k') ∨
      (∃ i, c' = pair n3 i ∧ i ∈ k') ∨
      (∃ pl, c' = pair n4 pl ∧ ∃ c₁ c₂, pl = pair c₁ c₂ ∧ pair c₁ k' ∈ F ∧ pair c₂ k' ∈ F) ∨
      (∃ pl, c' = pair n5 pl ∧ ∃ b c₁, pl = pair b c₁ ∧ b ∈ k' ∧ pair c₁ (insert k' k') ∈ F)) ∧
    ck = pair c n4 ∧ ck ∈ F ∧ pair n4 D4 ∈ D ∧ t ∈ D4 ∧
    ((∀ q ∈ t, q = pair n0 p0 ∨ q = pair n1 x ∨ q = pair n2 y ∨ q = pair n3 u) ∧
      pair n0 p0 ∈ t ∧ pair n1 x ∈ t ∧ pair n2 y ∈ t ∧ pair n3 u ∈ t) ∧
    pair ck t ∈ T

private theorem isD0_sat4Witness :
    IsD0 12 (fun xs : Fin 12 → ZFSet.{u} ↦
      Sat4Witness (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7)
        (xs 8) (xs 9) (xs 10) (xs 11)) := by
  have hInner : IsD0 20 (fun ys : Fin 20 → ZFSet.{u} ↦
      (ys 7).IsTransitive ∧ ys 8 ∈ ys 7 ∧ ys 17 ∈ ys 7 ∧ ys 18 ∈ ys 7 ∧ ys 0 ∈ ys 7 ∧
      IsLocalSat (ys 7) (ys 15) (ys 6) (ys 5) (ys 4) ∧
      (∀ q ∈ ys 5, ∀ c' k', q = pair c' k' →
        (∃ pl, c' = pair (ys 9) pl ∧ pl = ∅) ∨
        (∃ pl, c' = pair (ys 10) pl ∧ ∃ i j, pl = pair i j ∧ i ∈ k' ∧ j ∈ k') ∨
        (∃ pl, c' = pair (ys 11) pl ∧ ∃ i j, pl = pair i j ∧ i ∈ k' ∧ j ∈ k') ∨
        (∃ i, c' = pair (ys 12) i ∧ i ∈ k') ∨
        (∃ pl, c' = pair (ys 13) pl ∧
          ∃ c₁ c₂, pl = pair c₁ c₂ ∧ pair c₁ k' ∈ ys 5 ∧ pair c₂ k' ∈ ys 5) ∨
        (∃ pl, c' = pair (ys 14) pl ∧
          ∃ b c₁, pl = pair b c₁ ∧ b ∈ k' ∧ pair c₁ (insert k' k') ∈ ys 5)) ∧
      ys 1 = pair (ys 16) (ys 13) ∧ ys 1 ∈ ys 5 ∧ pair (ys 13) (ys 3) ∈ ys 6 ∧ ys 2 ∈ ys 3 ∧
      ((∀ q ∈ ys 2, q = pair (ys 9) (ys 8) ∨ q = pair (ys 10) (ys 17) ∨
        q = pair (ys 11) (ys 18) ∨ q = pair (ys 12) (ys 0)) ∧
        pair (ys 9) (ys 8) ∈ ys 2 ∧ pair (ys 10) (ys 17) ∈ ys 2 ∧
        pair (ys 11) (ys 18) ∈ ys 2 ∧ pair (ys 12) (ys 0) ∈ ys 2) ∧
      pair (ys 1) (ys 2) ∈ ys 4) :=
    (isD0_isTransitive.relabel ![7]).and <|
      (IsD0.of_mem 8 7).and <| (IsD0.of_mem 17 7).and <| (IsD0.of_mem 18 7).and <|
      (IsD0.of_mem 0 7).and <|
      (isD0_isLocalSat.relabel ![7, 15, 6, 5, 4]).and <|
      (isD0_isGoodCodeSet.relabel ![5, 9, 10, 11, 12, 13, 14]).and <|
      (isD0_eq_pair.relabel ![1, 16, 13]).and <| (IsD0.of_mem 1 5).and <|
      (isD0_pair_mem.relabel ![13, 3, 6]).and <| (IsD0.of_mem 2 3).and <|
      (isD0_eq_encodeVec4_rel.relabel ![2, 8, 17, 18, 0, 9, 10, 11, 12]).and
        (isD0_pair_mem.relabel ![1, 2, 4])
  exact IsD0.bdEx 11 <| IsD0.bdEx 12 <| IsD0.bdEx 13 <| IsD0.bdEx 14 <|
    IsD0.bdEx 15 <| IsD0.bdEx 16 <| IsD0.bdEx 17 <| IsD0.bdEx 18 hInner

private theorem exists_sat4Witness_iff {τ : Ordinal.{u}} (hτ : 0 < τ)
    {p0 c x y : ZFSet.{u}} (hp0 : p0 ∈ jensen τ) (hx : x ∈ jensen τ) (hy : y ∈ jensen τ) :
    (∃ z ∈ jensen τ, Sat4Witness p0 (natZF.{u} 0) (natZF.{u} 1) (natZF.{u} 2) (natZF.{u} 3)
        (natZF.{u} 4) (natZF.{u} 5) ∅ c x y z) ↔
      ∃ θ : Delta0A 4, c = θ.toZFCode.{u} ∧ ∃ u ∈ jensen τ, θ.Eval ∅ ![p0, x, y, u] := by
  have htr := isTransitive_jensen τ
  have hrc := isRudClosedSet_jensen_of_pos hτ
  constructor
  · rintro ⟨z, hzJ, w, _, D, _, F, _, T, _, D4, _, t, _, ck, _, u, huz,
      hwTr, hp0w, hxw, hyw, huw, hSat, hGood, rfl, hckF, hD4D, htD4, htEq, hT⟩
    obtain ⟨θ, rfl⟩ := exists_delta0A_of_isGoodCodeSet hGood c 4 hckF
    have htEnc : t = encodeVec ![p0, x, y, u] := (eq_encodeVec4_iff t p0 x y u).mpr htEq
    have hEmpSep : (∅ : ZFSet.{u}) = w.sep (· ∈ (∅ : Set ZFSet.{u})) := by ext q; simp
    have hEv := (isLocalSat_sound hwTr hEmpSep hSat θ hckF hD4D ![p0, x, y, u]
      (fun i ↦ by match i with | 0 => exact hp0w | 1 => exact hxw | 2 => exact hyw | 3 => exact huw)
      (htEnc ▸ htD4)).mp (htEnc ▸ hT)
    exact ⟨θ, rfl, u, htr.mem_trans huz hzJ, hEv⟩
  · rintro ⟨θ, rfl, u, huJ, hEv⟩
    obtain ⟨ν₁, hν₁, hp0ν⟩ := exists_sStage_of_mem_jensen hτ hp0
    obtain ⟨ν₂, hν₂, hxν⟩ := exists_sStage_of_mem_jensen hτ hx
    obtain ⟨ν₃, hν₃, hyν⟩ := exists_sStage_of_mem_jensen hτ hy
    obtain ⟨ν₄, hν₄, huν⟩ := exists_sStage_of_mem_jensen hτ huJ
    let ν := max (max ν₁ ν₂) (max ν₃ ν₄)
    have hν : ν < Ordinal.omega0 * τ := max_lt (max_lt hν₁ hν₂) (max_lt hν₃ hν₄)
    let w := sStage ν
    have hwJ : w ∈ jensen τ := (sStage_sOrder_mem_jensen hν).1
    have hp0w : p0 ∈ w := sStage_subset_of_le (le_trans (le_max_left _ _) (le_max_left _ _)) hp0ν
    have hxw : x ∈ w := sStage_subset_of_le (le_trans (le_max_right _ _) (le_max_left _ _)) hxν
    have hyw : y ∈ w := sStage_subset_of_le (le_trans (le_max_left _ _) (le_max_right _ _)) hyν
    have huw : u ∈ w := sStage_subset_of_le (le_trans (le_max_right _ _) (le_max_right _ _)) huν
    obtain ⟨D, hDJ, F, hFJ, T, hTJ, hFeq, hSat, hckF, hD4D, hTiff⟩ :=
      exists_isLocalSat hτ (isAmenable_empty τ) hwJ (isTransitive_sStage ν) θ
    have hEmpSep : w.sep (· ∈ (∅ : Set ZFSet.{u})) = ∅ := by ext q; simp
    rw [hEmpSep] at hSat
    let D4 := finSeqsOfLen 4 w
    let t := encodeVec ![p0, x, y, u]
    let ck := pair θ.toZFCode.{u} (natZF.{u} 4)
    have hD4J : D4 ∈ jensen τ := finSeqsOfLen_mem_jensen hτ hwJ 4
    have htJ : t ∈ jensen τ := encodeVec_mem_jensen hτ ![p0, x, y, u] (fun i ↦ by
      match i with | 0 => exact hp0 | 1 => exact hx | 2 => exact hy | 3 => exact huJ)
    have hckJ : ck ∈ jensen τ := hrc.pair_mem (θ.toZFCode_mem_jensen hτ) (natZF_mem_jensen hτ 4)
    let z : ZFSet.{u} := insert w (insert D (insert F (insert T
      (insert D4 (insert t (insert ck {u}))))))
    have hzJ : z ∈ jensen τ :=
      hrc.insert_mem hwJ (hrc.insert_mem hDJ (hrc.insert_mem hFJ (hrc.insert_mem hTJ
        (hrc.insert_mem hD4J (hrc.insert_mem htJ (hrc.insert_mem hckJ (hrc.singleton_mem huJ)))))))
    have hGood : IsGoodCodeSet F := hFeq ▸ isGoodCodeSet_subformSet θ
    have htD4 : t ∈ D4 := (mem_finSeqsOfLen_iff 4 t).mpr ⟨![p0, x, y, u],
      fun i ↦ by match i with | 0 => exact hp0w | 1 => exact hxw | 2 => exact hyw | 3 => exact huw,
      rfl⟩
    have hTmem : pair ck t ∈ T := (hTiff ![p0, x, y, u] (fun i ↦ by
      match i with | 0 => exact hp0w | 1 => exact hxw | 2 => exact hyw | 3 => exact huw)).mpr hEv
    refine ⟨z, hzJ, w, by simp [z], D, by simp [z], F, by simp [z], T, by simp [z],
      D4, by simp [z], t, by simp [z], ck, by simp [z], u, by simp [z],
      isTransitive_sStage ν, hp0w, hxw, hyw, huw, hSat, hGood, rfl, hckF, hD4D, htD4,
      (eq_encodeVec4_iff t p0 x y u).mp rfl, hTmem⟩

/-- Subcase `τ < ρ` helper: if `0 < δ < τ` and every element of `jensen τ` lies in
`StrictHullA τ ∅ (jensen δ ∪ Set.range ps0)`, then there exists a single-valued surjection
`h ∈ jensen (τ + 1)` from `jensen δ` onto `jensen τ`. -/
private theorem exists_surj_jensen_add_one_of_strictHullA {τ δ : Ordinal.{u}}
    (hδ : 0 < δ) (hδτ : δ < τ) {k : ℕ} (ps0 : Fin k → ZFSet.{u})
    (hps0 : ∀ i, ps0 i ∈ jensen τ)
    (hHull : ∀ y ∈ jensen τ, y ∈ StrictHullA τ ∅ ({z | z ∈ jensen δ} ∪ Set.range ps0)) :
    ∃ h ∈ jensen (τ + 1),
      (∀ e y₁ y₂ : ZFSet.{u}, pair e y₁ ∈ h → pair e y₂ ∈ h → y₁ = y₂) ∧
      ∀ y ∈ jensen τ, ∃ e ∈ jensen δ, pair e y ∈ h := by
  have hτ : 0 < τ := lt_trans hδ hδτ
  have htr := isTransitive_jensen τ
  have htrC : ZFClass.IsTransitiveClass (jensen τ : ZFClass.{u}) :=
    ZFClass.isTransitiveClass_coe_iff.mpr htr
  have hrc := isRudClosedSet_jensen_of_pos hτ
  let p0 : ZFSet.{u} := vecToTuple ps0
  have hp0 : p0 ∈ jensen τ := vecToTuple_mem_jensen hτ ps0 hps0
  have hJδ : jensen δ ∈ jensen τ := jensen_mem_of_lt hδτ
  obtain ⟨ψSat4, hψSat4_d0, hψSat4_real⟩ := isD0_sat4Witness.{u}.toBoundedFormula
  obtain ⟨ψPair, hψPair_d0, hψPair_real⟩ := isD0_eq_pair.{u}.toBoundedFormula
  let φSat4 : Language.set.BoundedFormula Empty 11 := ψSat4.ex
  let M := (jensen τ : ZFClass.{u})
  have hSat4_real : ∀ (c x y : M),
      φSat4.Realize Empty.elim ![⟨p0, hp0⟩, ⟨natZF 0, natZF_mem_jensen hτ 0⟩,
        ⟨natZF 1, natZF_mem_jensen hτ 1⟩, ⟨natZF 2, natZF_mem_jensen hτ 2⟩,
        ⟨natZF 3, natZF_mem_jensen hτ 3⟩, ⟨natZF 4, natZF_mem_jensen hτ 4⟩,
        ⟨natZF 5, natZF_mem_jensen hτ 5⟩, ⟨∅, hrc.empty_mem⟩, c, x, y] ↔
      ∃ θ : Delta0A 4, c.val = θ.toZFCode.{u} ∧
          ∃ u ∈ jensen τ, θ.Eval ∅ ![p0, x.val, y.val, u] := by
    intro c x y
    rw [← exists_sat4Witness_iff hτ hp0 x.property y.property]
    simp only [φSat4, BoundedFormula.realize_ex]
    constructor
    · rintro ⟨z, hz⟩
      have habs := (hψSat4_d0.realize_subtype_iff htrC Empty.elim _).mpr hz
      have hEmp : Subtype.val ∘ (Empty.elim : Empty → M) = Empty.elim := funext fun e ↦ e.elim
      rw [hEmp, ← hψSat4_real] at habs
      exact ⟨z.val, z.property, habs⟩
    · rintro ⟨z, hzJ, hz⟩
      refine ⟨⟨z, hzJ⟩, (hψSat4_d0.realize_subtype_iff htrC Empty.elim _).mp ?_⟩
      have hEmp : Subtype.val ∘ (Empty.elim : Empty → M) = Empty.elim := funext fun e ↦ e.elim
      rw [hEmp, ← hψSat4_real]
      exact hz
  have hPair_real : ∀ (a b c : M),
      ψPair.Realize Empty.elim ![a, b, c] ↔ a.val = pair b.val c.val := by
    intro a b c
    rw [← hψPair_d0.realize_subtype_iff htrC Empty.elim (![a, b, c])]
    have hEmp : Subtype.val ∘ (Empty.elim : Empty → M) = Empty.elim := funext fun e ↦ e.elim
    have hVec : Subtype.val ∘ ![a, b, c] = ![a.val, b.val, c.val] := funext fun i ↦ by
      match i with | 0 => rfl | 1 => rfl | 2 => rfl
    rw [hEmp, hVec, ← hψPair_real]; rfl
  -- Define `φH : BoundedFormula Empty 10` over `M` with params `ps` (1..9) and `q` (0).
  -- Free slots under 4 `.ex` (`e=10, y=11, c=12, x=13`):
  let fSat14 : Fin 11 → Fin 14 := ![2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 11]
  let fSat15 : Fin 11 → Fin 15 := ![2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14]
  let cUniq : Language.set.BoundedFormula Empty 14 :=
    ((mapVars fSat15 φSat4).imp
      ((Term.var (Sum.inr (14 : Fin 15))).bdEqual (Term.var (Sum.inr (11 : Fin 15))))).all
  let body14 : Language.set.BoundedFormula Empty 14 :=
    (mapVars ![0, 10, 11] ψPair) ⊓
    ((Term.var (Sum.inr (10 : Fin 14))).bdMem (Term.var (Sum.inr (1 : Fin 14)))) ⊓
    (mapVars ![10, 12, 13] ψPair) ⊓
    (mapVars fSat14 φSat4) ⊓ cUniq
  let φH : Language.set.BoundedFormula Empty 10 := body14.ex.ex.ex.ex
  let ps : Fin 9 → M := ![⟨jensen δ, hJδ⟩, ⟨p0, hp0⟩,
    ⟨natZF 0, natZF_mem_jensen hτ 0⟩, ⟨natZF 1, natZF_mem_jensen hτ 1⟩,
    ⟨natZF 2, natZF_mem_jensen hτ 2⟩, ⟨natZF 3, natZF_mem_jensen hτ 3⟩,
    ⟨natZF 4, natZF_mem_jensen hτ 4⟩, ⟨natZF 5, natZF_mem_jensen hτ 5⟩,
    ⟨∅, hrc.empty_mem⟩]
  let Sat (c x y : ZFSet.{u}) : Prop :=
    ∃ θ : Delta0A 4, c = θ.toZFCode.{u} ∧ ∃ u ∈ jensen τ, θ.Eval ∅ ![p0, x, y, u]
  let h : ZFSet.{u} := (jensen τ).sep (fun q ↦
    ∃ e ∈ jensen δ, ∃ y ∈ jensen τ, q = pair e y ∧
      ∃ c ∈ jensen τ, ∃ x ∈ jensen τ, e = pair c x ∧
        Sat c x y ∧ ∀ y' ∈ jensen τ, Sat c x y' → y' = y)
  have hhMem : h ∈ jensen (τ + 1) := by
    refine mem_jensen_add_one_of_realize sep_subset ps φH fun q ↦ ?_
    have hqJ : q.val ∈ jensen τ := q.property
    simp only [h, mem_sep, hqJ, true_and, φH, body14, cUniq, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_bdEqual, Term.realize_bdMem, Term.realize_var, Sum.elim_inr,
      mapVars_realize]
    have hV1 : ∀ (e y c x : M),
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.cons q ps) e) y) c) x ∘ ![0, 10, 11] =
        ![q, e, y] := fun e y c x ↦ funext fun i ↦ by
      match i with | 0 => rfl | 1 => rfl | 2 => rfl
    have hV2 : ∀ (e y c x : M),
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.cons q ps) e) y) c) x ∘ ![10, 12, 13] =
        ![e, c, x] := fun e y c x ↦ funext fun i ↦ by
      match i with | 0 => rfl | 1 => rfl | 2 => rfl
    have hV3 : ∀ (e y c x : M),
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.cons q ps) e) y) c) x ∘ fSat14 =
        ![⟨p0, hp0⟩, ⟨natZF 0, natZF_mem_jensen hτ 0⟩,
          ⟨natZF 1, natZF_mem_jensen hτ 1⟩, ⟨natZF 2, natZF_mem_jensen hτ 2⟩,
          ⟨natZF 3, natZF_mem_jensen hτ 3⟩, ⟨natZF 4, natZF_mem_jensen hτ 4⟩,
          ⟨natZF 5, natZF_mem_jensen hτ 5⟩, ⟨∅, hrc.empty_mem⟩, c, x, y] := fun e y c x ↦
      funext fun i ↦ by
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
    have hV4 : ∀ (e y c x y' : M),
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.cons q ps) e) y) c) x) y' ∘ fSat15 =
        ![⟨p0, hp0⟩, ⟨natZF 0, natZF_mem_jensen hτ 0⟩,
          ⟨natZF 1, natZF_mem_jensen hτ 1⟩, ⟨natZF 2, natZF_mem_jensen hτ 2⟩,
          ⟨natZF 3, natZF_mem_jensen hτ 3⟩, ⟨natZF 4, natZF_mem_jensen hτ 4⟩,
          ⟨natZF 5, natZF_mem_jensen hτ 5⟩, ⟨∅, hrc.empty_mem⟩, c, x, y'] := fun e y c x y' ↦
      funext fun i ↦ by
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
    constructor
    · rintro ⟨e, heδ, y, hyτ, hq, c, hcτ, x, hxτ, he, hsat, huniq⟩
      have heτ : e ∈ jensen τ := htr.mem_trans heδ hJδ
      refine ⟨⟨e, heτ⟩, ⟨y, hyτ⟩, ⟨c, hcτ⟩, ⟨x, hxτ⟩, ?_⟩
      rw [hV1, hV2, hV3, hPair_real, hPair_real, hSat4_real]
      refine ⟨⟨⟨⟨hq, heδ⟩, he⟩, hsat⟩, fun y' hy' ↦ ?_⟩
      rw [hV4, hSat4_real] at hy'
      exact Subtype.ext (huniq y'.val y'.property hy')
    · rintro ⟨e, y, c, x, ⟨⟨⟨⟨hq, heδ⟩, he⟩, hsat⟩, huniq⟩⟩
      rw [hV1, hPair_real] at hq
      rw [hV2, hPair_real] at he
      rw [hV3, hSat4_real] at hsat
      refine ⟨e.val, heδ, y.val, y.property, hq, c.val, c.property, x.val, x.property, he, hsat,
          fun y' hy'τ hy'sat ↦ ?_⟩
      have hEqSub := huniq ⟨y', hy'τ⟩ (by rw [hV4, hSat4_real]; exact hy'sat)
      exact congrArg Subtype.val hEqSub
  refine ⟨h, hhMem, ?_, ?_⟩
  · intro e y₁ y₂ h1 h2
    obtain ⟨_, e₁, _, y₁', _, hEq1, c₁, _, x₁, _, he₁, _, huniq₁⟩ := mem_sep.mp h1
    obtain ⟨_, e₂, _, y₂', hy₂'τ, hEq2, c₂, _, x₂, _, he₂, hsat₂, _⟩ := mem_sep.mp h2
    obtain ⟨rfl, rfl⟩ := pair_inj.mp hEq1
    obtain ⟨heEq, rfl⟩ := pair_inj.mp hEq2
    subst heEq
    obtain ⟨rfl, rfl⟩ := pair_inj.mp (he₁.symm.trans he₂)
    exact (huniq₁ y₂ hy₂'τ hsat₂).symm
  · intro y hyτ
    obtain ⟨θ, x, hxδ, ⟨u, huτ, hθ⟩, huniq⟩ :=
      exists_delta0A4_of_mem_strictHullA hδ ps0 (hHull y hyτ)
    have hrcδ := isRudClosedSet_jensen_of_pos hδ
    have hcδ : θ.toZFCode.{u} ∈ jensen δ := θ.toZFCode_mem_jensen hδ
    let e : ZFSet.{u} := pair θ.toZFCode.{u} x
    have heδ : e ∈ jensen δ := hrcδ.pair_mem hcδ hxδ
    have heτ : e ∈ jensen τ := htr.mem_trans heδ hJδ
    have hcτ : θ.toZFCode.{u} ∈ jensen τ := htr.mem_trans hcδ hJδ
    have hxτ : x ∈ jensen τ := htr.mem_trans hxδ hJδ
    refine ⟨e, heδ, mem_sep.mpr ⟨hrc.pair_mem heτ hyτ, e, heδ, y, hyτ, rfl,
      θ.toZFCode.{u}, hcτ, x, hxτ, rfl, ⟨θ, rfl, u, huτ, hθ⟩,
      fun y' hy'τ ⟨θ', hcode, u', hu'τ, hθ'⟩ ↦ ?_⟩⟩
    have hθEq : θ' = θ := Delta0A.toZFCode_injective hcode.symm
    subst hθEq
    exact huniq y' hy'τ ⟨u', hu'τ, hθ'⟩

/-- Subcase `τ = ρ` Cantor diagonalization: no `0 < δ < reductOrd ρ A` can satisfy
`jensen ρ = StrictHullA ρ ∅ (jensen δ ∪ Set.range ps)`. -/
private theorem not_strictHullA_empty_of_lt_reductOrd {ρ δ : Ordinal.{u}} {A : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hδlt : δ < reductOrd ρ A)
    {k : ℕ} (ps : Fin k → ZFSet.{u}) (hps : ∀ i, ps i ∈ jensen ρ)
    (hHull : ∀ y ∈ jensen ρ, y ∈ StrictHullA ρ ∅ ({z | z ∈ jensen δ} ∪ Set.range ps)) :
    False := by
  have htr := isTransitive_jensen ρ
  have hrc := isRudClosedSet_jensen_of_pos hρ
  have hrcδ := isRudClosedSet_jensen_of_pos hδ
  have hδρ : δ < ρ := lt_of_lt_of_le hδlt (reductOrd_le hρ)
  have hJδ : jensen δ ∈ jensen ρ := jensen_mem_of_lt hδρ
  let p0 : ZFSet.{u} := vecToTuple ps
  have hp0 : p0 ∈ jensen ρ := vecToTuple_mem_jensen hρ ps hps
  let D : Set ZFSet.{u} := {e | e ∈ jensen δ ∧
    ∃ c x y : ZFSet.{u}, c ∈ jensen ρ ∧ x ∈ jensen ρ ∧ y ∈ jensen ρ ∧ e = pair c x ∧
      (∃ z ∈ jensen ρ, Sat4Witness p0 (natZF.{u} 0) (natZF.{u} 1) (natZF.{u} 2) (natZF.{u} 3)
        (natZF.{u} 4) (natZF.{u} 5) ∅ c x y z) ∧ e ∉ y}
  have hDS1 : IsSigma1SetA ρ A D := by
    have hD0 : IsD0 11 (fun xs : Fin 11 → ZFSet.{u} ↦
        xs 9 ∈ xs 0 ∧
        ∃ c ∈ xs 10, ∃ x ∈ xs 10, ∃ y ∈ xs 10, ∃ z ∈ xs 10,
          xs 9 = pair c x ∧
          Sat4Witness (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7) (xs 8) c x y z ∧
          xs 9 ∉ y) :=
      (IsD0.of_mem 9 0).and <|
        IsD0.bdEx 10 <| IsD0.bdEx 11 <| IsD0.bdEx 12 <| IsD0.bdEx 13 <|
          (isD0_eq_pair.relabel ![13, 3, 2]).and <|
            (isD0_sat4Witness.relabel ![5, 6, 7, 8, 9, 10, 11, 12, 3, 2, 1, 0]).and
              (IsD0.of_mem 13 1).not
    obtain ⟨φ, hφ⟩ := Delta0A.exists_delta0A_of_isD0 hD0
    let qs : Fin 9 → ZFSet.{u} := ![jensen δ, p0, natZF 0, natZF 1, natZF 2, natZF 3,
      natZF 4, natZF 5, ∅]
    have hqsJ : ∀ i, qs i ∈ jensen ρ := fun i ↦ by
      match i with
      | 0 => exact hJδ
      | 1 => exact hp0
      | 2 => exact natZF_mem_jensen hρ 0
      | 3 => exact natZF_mem_jensen hρ 1
      | 4 => exact natZF_mem_jensen hρ 2
      | 5 => exact natZF_mem_jensen hρ 3
      | 6 => exact natZF_mem_jensen hρ 4
      | 7 => exact natZF_mem_jensen hρ 5
      | 8 => exact hrc.empty_mem
    refine ⟨fun e he ↦ htr.mem_trans he.1 hJδ, 9, φ, qs, hqsJ, fun e _ ↦ ?_⟩
    have hSnoc : ∀ Z : ZFSet.{u},
        Fin.snoc (Fin.snoc qs e) Z =
          ![jensen δ, p0, natZF 0, natZF 1, natZF 2, natZF 3, natZF 4, natZF 5, ∅, e, Z] :=
      fun Z ↦ funext fun i ↦ by
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
    constructor
    · rintro ⟨heδ, c, x, y, hcJ, hxJ, hyJ, he, ⟨z, hzJ, hsat⟩, hnotmem⟩
      let Z : ZFSet.{u} := insert c (insert x (insert y {z}))
      have hZJ : Z ∈ jensen ρ :=
        hrc.insert_mem hcJ (hrc.insert_mem hxJ (hrc.insert_mem hyJ (hrc.singleton_mem hzJ)))
      refine ⟨Z, hZJ, ?_⟩
      rw [hSnoc, hφ]
      exact ⟨heδ, c, by simp [Z], x, by simp [Z], y, by simp [Z], z, by simp [Z], he, hsat, hnotmem⟩
    · rintro ⟨Z, hZJ, hEv⟩
      rw [hSnoc, hφ] at hEv
      obtain ⟨heδ, c, hcZ, x, hxZ, y, hyZ, z, hzZ, he, hsat, hnotmem⟩ := hEv
      exact ⟨heδ, c, x, y, htr.mem_trans hcZ hZJ, htr.mem_trans hxZ hZJ, htr.mem_trans hyZ hZJ,
        he, ⟨z, htr.mem_trans hzZ hZJ, hsat⟩, hnotmem⟩
  obtain ⟨s, hsJ, hsRep⟩ := exists_rep_of_lt_reductOrd hρ hδ hδlt hDS1
  obtain ⟨θ, x₀, hx₀δ, ⟨u₀, hu₀J, hθ₀⟩, huniq⟩ :=
    exists_delta0A4_of_mem_strictHullA hδ ps (hHull s hsJ)
  let e₀ : ZFSet.{u} := pair θ.toZFCode.{u} x₀
  have he₀δ : e₀ ∈ jensen δ := hrcδ.pair_mem (θ.toZFCode_mem_jensen hδ) hx₀δ
  have hc₀J : θ.toZFCode.{u} ∈ jensen ρ := θ.toZFCode_mem_jensen hρ
  have hx₀J : x₀ ∈ jensen ρ := htr.mem_trans hx₀δ hJδ
  have hDiag : e₀ ∈ D ↔ e₀ ∉ s := by
    constructor
    · rintro ⟨_, c, x, y, _, hxJ, hyJ, heq, hsat, hnotmem⟩
      obtain ⟨rfl, rfl⟩ := pair_inj.mp heq
      obtain ⟨θ', hcode, u, huJ, hθ'⟩ := (exists_sat4Witness_iff hρ hp0 hxJ hyJ).mp hsat
      have hθEq : θ' = θ := Delta0A.toZFCode_injective hcode.symm
      subst hθEq
      have hys : y = s := huniq y hyJ ⟨u, huJ, hθ'⟩
      exact hys ▸ hnotmem
    · intro hnotmem
      exact ⟨he₀δ, θ.toZFCode.{u}, x₀, s, hc₀J, hx₀J, hsJ, rfl,
        (exists_sat4Witness_iff hρ hp0 hx₀J hsJ).mpr ⟨θ, rfl, u₀, hu₀J, hθ₀⟩, hnotmem⟩
  have hIff : e₀ ∈ s ↔ e₀ ∉ s := (hsRep e₀ he₀δ).symm.trans hDiag
  exact iff_not_self hIff

/-- **Half 2 (No New Bounded Subsets Below `reductOrd`)**:
For every `u ∈ jensen (reductOrd ρ A)` and every `v ⊆ u` with `v ∈ jensen ρ`,
we have `v ∈ jensen (reductOrd ρ A)`. -/
theorem subset_jensen_reductOrd_of_mem {ρ : Ordinal.{u}} {A : Set ZFSet.{u}}
    (hρ : 0 < ρ) {u v : ZFSet.{u}}
    (hu : u ∈ jensen (reductOrd ρ A)) (hvu : v ⊆ u) (hv : v ∈ jensen ρ) :
    v ∈ jensen (reductOrd ρ A) := by
  set ρ₁ := reductOrd ρ A with hρ₁_def
  have hρ₁_pos : 0 < ρ₁ := reductOrd_pos hρ
  have hρ₁_le : ρ₁ ≤ ρ := reductOrd_le hρ
  by_contra hvNot
  rcases eq_or_lt_of_le hρ₁_le with hEq | hρ₁_lt
  · exact hvNot (hEq ▸ hv)
  -- Find `0 < δ < ρ₁`, transitive `W ⊆ StrictHullA ρ ∅ (jensen δ ∪ Set.range ps)` with `u ⊆ W`
  -- and `v ∈ Set.range ps`.
  have hSetup : ∃ (δ : Ordinal.{u}) (W : ZFSet.{u}) (k : ℕ) (ps : Fin k → ZFSet.{u}),
      0 < δ ∧ δ < ρ₁ ∧ W.IsTransitive ∧ u ⊆ W ∧
      (∀ i, ps i ∈ jensen ρ) ∧ v ∈ Set.range ps ∧
      ∀ w ∈ W, w ∈ StrictHullA ρ ∅ ({z | z ∈ jensen δ} ∪ Set.range ps) := by
    rcases ordinal_pos_cases hρ₁_pos with h1 | ⟨δ, hδpos, hδEq⟩ | hlim
    · rw [h1] at hu hvNot
      have hv1 : v ∈ jensen (1 : Ordinal.{u}) := mem_jensen_of_finite_subset one_pos
        ((finite_of_mem_jensen_one hu).subset fun _ hy ↦ hvu hy)
        fun y hy ↦ (isTransitive_jensen 1).mem_trans (hvu hy) hu
      exact (hvNot hv1).elim
    · have hδlt : δ < ρ₁ := hδEq ▸ Order.lt_succ δ
      rw [hδEq] at hu
      obtain ⟨m, hum⟩ := exists_nat_sStage_of_mem_jensen_succ hu
      obtain ⟨f, hfJ1, _, hfSv, hfSurj⟩ := exists_surj_jensen_sStage_add_nat hδpos m
      have hfJ : f ∈ jensen ρ := jensen_subset_of_le (hδEq ▸ hρ₁_le) hfJ1
      refine ⟨δ, sStage (Ordinal.omega0 * δ + m), 2, ![v, f], hδpos, hδlt,
        isTransitive_sStage _, fun y hy ↦ (isTransitive_sStage _).mem_trans hy hum,
        fun i ↦ by match i with | 0 => exact hv | 1 => exact hfJ,
        ⟨0, rfl⟩, fun y hyW ↦ ?_⟩
      obtain ⟨a, haδ, haf⟩ := hfSurj y hyW
      have hyJ : y ∈ jensen ρ := jensen_subset_of_le (hδEq ▸ hρ₁_le)
        (sStage_omega0_mul (δ + 1) ▸ sStage_subset_of_le
          (by rw [mul_add, mul_one]; exact (add_lt_add_right (Ordinal.natCast_lt_omega0 m) _).le)
          hyW)
      let φ : Delta0A 4 := d0APairMem.mapVars ![0, 2, 1]
      have hφ : ∀ y' z' : ZFSet.{u},
          φ.Eval ∅ (Fin.snoc (Fin.snoc ![a, f] y') z') ↔ pair a y' ∈ f := fun y' z' ↦ by
        simp only [φ, Delta0A.mapVars_eval]
        have hc : Fin.snoc (Fin.snoc ![a, f] y') z' ∘ ![(0 : Fin 4), 2, 1] = ![a, y', f] :=
          funext fun r ↦ by match r with | 0 => rfl | 1 => rfl | 2 => rfl
        rw [hc, eval_d0A_pair_mem]
      have hex : ∃ y' ∈ jensen ρ, ∃ z' ∈ jensen ρ,
          φ.Eval ∅ (Fin.snoc (Fin.snoc ![a, f] y') z') :=
        ⟨y, hyJ, y, hyJ, (hφ y y).mpr haf⟩
      obtain ⟨y', ⟨hy'J, w, hwJ, hev⟩, _⟩ := unifDelta0A_exists_unique hρ φ hex
      obtain ⟨z', _, hφz'⟩ := unifDelta0A_sound φ hwJ hev
      have hyEq : y' = y := hfSv a y' y ((hφ y' z').mp hφz') haf
      rw [hyEq] at hy'J hev
      exact ⟨hy'J, 2, φ, ![a, f], fun i ↦ by
        match i with
        | 0 => exact ⟨Or.inl haδ, jensen_subset_of_le (lt_trans hδlt hρ₁_lt).le haδ⟩
        | 1 => exact ⟨Or.inr ⟨1, rfl⟩, hfJ⟩, w, hwJ, hev⟩
    · rw [jensen_of_isSuccLimit hlim, mem_iUnion] at hu
      obtain ⟨⟨δ, hδlt⟩, huδ⟩ := hu
      have hδ1pos : (0 : Ordinal.{u}) < δ + 1 := lt_of_le_of_lt zero_le (lt_add_one δ)
      have hδ1lt : δ + 1 < ρ₁ := hlim.succ_lt hδlt
      have huδ1 : u ∈ jensen (δ + 1) := jensen_subset_of_le (Order.le_succ δ) huδ
      refine ⟨δ + 1, jensen (δ + 1), 1, ![v], hδ1pos, hδ1lt, isTransitive_jensen (δ + 1),
        fun y hy ↦ (isTransitive_jensen (δ + 1)).mem_trans hy huδ1,
        fun i ↦ by match i with | 0 => exact hv, ⟨0, rfl⟩, fun w hw ↦
          subset_strictHullA hρ (Or.inl hw)
            (jensen_subset_of_le (lt_trans hδ1lt hρ₁_lt).le hw)⟩
  obtain ⟨δ, W, k, ps, hδpos, hδlt, hWtr, huW, hpsJ, ⟨iv, hiv⟩, hWsub⟩ := hSetup
  let X : Set ZFSet.{u} := StrictHullA ρ ∅ ({z | z ∈ jensen δ} ∪ Set.range ps)
  obtain ⟨τ, A0, π, hτpos, hτle, hA0sub, hπ, hRan, hFix, _⟩ :=
    exists_jensen_collapse_of_isSigma1SubA hρ (strictHullA_tarskiVaught hρ)
  have hA0eq : A0 = ∅ := by
    ext x; simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    exact Set.notMem_empty (π x) ((hπ.pred_iff hτpos (hA0sub x hx)).mp hx)
  rw [hA0eq] at hπ
  have hJδsubX : ∀ t ∈ jensen δ, t ∈ X := fun t ht ↦
    subset_strictHullA hρ (Or.inl ht) (jensen_subset_of_le (lt_trans hδlt hρ₁_lt).le ht)
  have hFixJδ := hFix (jensen δ) (isTransitive_jensen δ) hJδsubX
  have hFixW := hFix W hWtr hWsub
  -- Show `v ∈ jensen τ`.
  have hvX : v ∈ X := subset_strictHullA hρ (Or.inr ⟨iv, hiv⟩) hv
  obtain ⟨v0, hv0τ, hπv0⟩ := (hRan v).mpr hvX
  have hv0Eq : v0 = v := by
    ext y
    constructor
    · intro hyv0
      have hyτ : y ∈ jensen τ := (isTransitive_jensen τ).mem_trans hyv0 hv0τ
      have hπyv : π y ∈ v := hπv0 ▸ (hπ.mem_iff hτpos hyτ hv0τ).mp hyv0
      have hπyFix := hFixW (π y) (huW (hvu hπyv))
      have hyEq : π y = y := hπ.inj hτpos hπyFix.1 hyτ hπyFix.2
      exact hyEq ▸ hπyv
    · intro hyv
      have hyFix := hFixW y (huW (hvu hyv))
      exact (hπ.mem_iff hτpos hyFix.1 hv0τ).mpr (by rw [hyFix.2, hπv0]; exact hyv)
  have hvτ : v ∈ jensen τ := hv0Eq ▸ hv0τ
  have hρ₁_lt_τ : ρ₁ < τ := by
    by_contra hle
    exact hvNot (jensen_subset_of_le (not_lt.mp hle) hvτ)
  have hδltτ : δ < τ := lt_trans hδlt hρ₁_lt_τ
  -- Pull back parameters `ps` to `ps0` in `jensen τ`.
  have hPre : ∀ i : Fin k, ∃ a ∈ jensen τ, π a = ps i := fun i ↦
    (hRan (ps i)).mpr (subset_strictHullA hρ (Or.inr ⟨i, rfl⟩) (hpsJ i))
  choose ps0 hps0τ hπps0 using hPre
  have hHullτ : ∀ y ∈ jensen τ, y ∈ StrictHullA τ ∅ ({z | z ∈ jensen δ} ∪ Set.range ps0) := by
    intro y hyτ
    have hπyX : π y ∈ X := (hRan (π y)).mp ⟨y, hyτ, rfl⟩
    have hImgEq : π '' ({z | z ∈ jensen δ} ∪ Set.range ps0) =
        {z | z ∈ jensen δ} ∪ Set.range ps := by
      ext z; constructor
      · rintro ⟨w, hw | ⟨i, rfl⟩, rfl⟩
        · exact Or.inl (by rw [(hFixJδ w hw).2]; exact hw)
        · exact Or.inr ⟨i, (hπps0 i).symm⟩
      · rintro (hzδ | ⟨i, rfl⟩)
        · exact ⟨z, Or.inl hzδ, (hFixJδ z hzδ).2⟩
        · exact ⟨ps0 i, Or.inr ⟨i, rfl⟩, hπps0 i⟩
    refine strictHullA_reflect hπ ?_ hyτ (hImgEq.symm ▸ hπyX)
    rintro z (hzδ | ⟨i, rfl⟩)
    · exact (hFixJδ z hzδ).1
    · exact hps0τ i
  -- Split into `τ < ρ` vs `τ = ρ`.
  rcases lt_or_eq_of_le hτle with hτlt | rfl
  · obtain ⟨h, hhτ1, hhSv, hhSurj⟩ :=
      exists_surj_jensen_add_one_of_strictHullA hδpos hδltτ ps0 hps0τ hHullτ
    have hhJ : h ∈ jensen ρ := jensen_subset_of_le (Order.succ_le_of_lt hτlt) hhτ1
    have hJδJ : jensen δ ∈ jensen ρ := jensen_mem_of_lt (lt_trans hδlt hρ₁_lt)
    have hJρ₁J : jensen ρ₁ ∈ jensen ρ := jensen_mem_of_lt hρ₁_lt
    obtain ⟨_, _, B, hBS1, hBsub, hBnoRep⟩ := reductOrd_spec (ρ := ρ) (A := A) hρ
    have hB' := isSigma1SetA_pullback hBS1 hJδJ hJρ₁J hhJ
    obtain ⟨s, hsJ, hsRep⟩ := exists_rep_of_lt_reductOrd hρ hδpos (hρ₁_def ▸ hδlt) hB'
    have hrc := isRudClosedSet_jensen_of_pos hρ
    let s' : ZFSet.{u} := s ∩ jensen δ
    have hs'J : s' ∈ jensen ρ := hrc.inter_mem hsJ hJδJ
    let sB : ZFSet.{u} := (jensen ρ₁).sep (fun y ↦ ∃ e ∈ s', pair e y ∈ h)
    have hsBJ : sB ∈ jensen ρ := by
      have hD0 : IsD0 3 (fun ws : Fin 3 → ZFSet.{u} ↦ ∃ e ∈ ws 1, pair e (ws 0) ∈ ws 2) :=
        IsD0.bdEx 1 (isD0_pair_mem.relabel ![0, 1, 3])
      exact hrc hD0.isRudimentary_sep ![jensen ρ₁, s', h] (fun i ↦ by
        match i with | 0 => exact hJρ₁J | 1 => exact hs'J | 2 => exact hhJ)
    refine hBnoRep ⟨sB, hsBJ, fun y hyρ₁ ↦ ?_⟩
    rw [← hρ₁_def] at hyρ₁
    simp only [sB, mem_sep, hyρ₁, true_and]
    constructor
    · intro hyB
      obtain ⟨e, heδ, heh⟩ := hhSurj y (jensen_subset_of_le hρ₁_lt_τ.le hyρ₁)
      have heS : e ∈ s := (hsRep e heδ).mp ⟨heδ, y, hyρ₁, heh, hyB⟩
      exact ⟨e, mem_inter.mpr ⟨heS, heδ⟩, heh⟩
    · rintro ⟨e, heS', heh⟩
      obtain ⟨heS, heδ⟩ := mem_inter.mp heS'
      obtain ⟨_, y', _, heh', hy'B⟩ := (hsRep e heδ).mpr heS
      rwa [hhSv e y y' heh heh']
  · exact not_strictHullA_empty_of_lt_reductOrd hρ hδpos (hρ₁_def ▸ hδlt) ps0 hps0τ hHullτ

/-! ### 4. Standard Parameter `reductParam`, Master Code `reductPred`, and Amenability -/

/-- `IsReductParam ρ A p`: `p` is a strictly decreasing list of ordinals `< ω * ρ` generating
all of `jensen ρ` over `jensen (reductOrd ρ A)` via `StrictHullA ρ A`. -/
def IsReductParam (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) (p : List Ordinal.{u}) : Prop :=
  p.Pairwise (· > ·) ∧ (∀ o ∈ p, o < Ordinal.omega0 * ρ) ∧
    ∀ y ∈ jensen ρ,
      y ∈ StrictHullA ρ A ({z | z ∈ jensen (reductOrd ρ A)} ∪ {z | ∃ o ∈ p, z = o.toZFSet})

/-- The lexicographically least strictly decreasing parameter list generating `jensen ρ` over
`jensen (reductOrd ρ A)` (defaulting to `[]` if none exists). -/
noncomputable def reductParam (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) : List Ordinal.{u} := by
  classical
  exact if h : ∃ p, IsReductParam ρ A p then
    (WellFounded.min wf_lex_pairwise_gt {q | IsReductParam ρ A q.val}
      (let ⟨p, hp⟩ := h; ⟨⟨p, hp.1⟩, hp⟩)).val
  else []

theorem reductParam_spec {ρ : Ordinal.{u}} {A : Set ZFSet.{u}}
    (h : ∃ p, IsReductParam ρ A p) : IsReductParam ρ A (reductParam ρ A) := by
  classical
  simp only [reductParam, h, ↓reduceDIte]
  exact WellFounded.min_mem wf_lex_pairwise_gt {q | IsReductParam ρ A q.val}
    (let ⟨p, hp⟩ := h; ⟨⟨p, hp.1⟩, hp⟩)

theorem reductParam_min {ρ : Ordinal.{u}} {A : Set ZFSet.{u}}
    (h : ∃ p, IsReductParam ρ A p) {q : List Ordinal.{u}} (hq : IsReductParam ρ A q) :
    ¬ List.Lex (· < ·) q (reductParam ρ A) := by
  classical
  simp only [reductParam, h, ↓reduceDIte]
  exact fun hlex ↦ WellFounded.not_lt_min wf_lex_pairwise_gt {r | IsReductParam ρ A r.val}
    (x := ⟨q, hq.1⟩) hq hlex

theorem reductParam_pairwise (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) :
    (reductParam ρ A).Pairwise (· > ·) := by
  classical
  by_cases h : ∃ p, IsReductParam ρ A p
  · exact (reductParam_spec h).1
  · simp [reductParam, h]

theorem reductParam_lt (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) :
    ∀ o ∈ reductParam ρ A, o < Ordinal.omega0 * ρ := by
  classical
  by_cases h : ∃ p, IsReductParam ρ A p
  · exact (reductParam_spec h).2.1
  · simp [reductParam, h]

/-- Parameterized $\Sigma_1(A)$ master code at level `τ` and tuple `pTup`:
all pairs `pair φ.toZFCode x ∈ jensen τ` (`φ : Delta0A 3`, `x ∈ jensen τ`) such that
`∃ z ∈ jensen ρ, φ.Eval A ![pTup, x, z]`. -/
def masterCodeA (ρ τ : Ordinal.{u}) (A : Set ZFSet.{u}) (pTup : ZFSet.{u}) : Set ZFSet.{u} :=
  {w : ZFSet.{u} | w ∈ jensen τ ∧
    ∃ (φ : Delta0A 3) (x : ZFSet.{u}), x ∈ jensen τ ∧ w = pair φ.toZFCode.{u} x ∧
      ∃ z ∈ jensen ρ, φ.Eval A ![pTup, x, z]}

/-- The canonical one-step reduct master code predicate `reductPred ρ A`. -/
noncomputable def reductPred (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) : Set ZFSet.{u} :=
  masterCodeA ρ (reductOrd ρ A) A (ordListToTuple (reductParam ρ A))

theorem reductPred_def (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) :
    reductPred ρ A = masterCodeA ρ (reductOrd ρ A) A (ordListToTuple (reductParam ρ A)) := rfl

/-- Every parameterized master code `masterCodeA ρ τ A pTup` (`0 < τ ≤ ρ`, `pTup ∈ jensen ρ`)
is $\Sigma_1(A)$-definable over any amenable `⟨jensen ρ, A⟩`. -/
theorem isSigma1SetA_masterCodeA {ρ τ : Ordinal.{u}} {A : Set ZFSet.{u}} {pTup : ZFSet.{u}}
    (hρ : 0 < ρ) (hA : IsAmenable ρ A) (hτle : τ ≤ ρ) (hpTup : pTup ∈ jensen ρ) :
    IsSigma1SetA ρ A (masterCodeA ρ τ A pTup) := by
  have htr := isTransitive_jensen ρ
  have hrc := isRudClosedSet_jensen_of_pos hρ
  -- Build a `Delta0A 10` formula `ψCore` on
  -- `(pTup, n0, n1, n2, n3, n4, n5, w, z)` (9 slots) checking the `IsLocalSat` + `d0AEqSepA`
  -- witness inside `z` for `w = pair c x ∧ ∃ v, φ(pTup, x, v)`.
  have hD0Part : IsD0 19 (fun ys : Fin 19 → ZFSet.{u} ↦
      (ys 9).IsTransitive ∧ ys 10 ∈ ys 9 ∧ ys 2 ∈ ys 9 ∧ ys 0 ∈ ys 9 ∧
      IsLocalSat (ys 9) (ys 8) (ys 7) (ys 6) (ys 5) ∧
      (∀ q ∈ ys 6, ∀ c' k', q = pair c' k' →
        (∃ pl, c' = pair (ys 11) pl ∧ pl = ∅) ∨
        (∃ pl, c' = pair (ys 12) pl ∧ ∃ i j, pl = pair i j ∧ i ∈ k' ∧ j ∈ k') ∨
        (∃ pl, c' = pair (ys 13) pl ∧ ∃ i j, pl = pair i j ∧ i ∈ k' ∧ j ∈ k') ∨
        (∃ i, c' = pair (ys 14) i ∧ i ∈ k') ∨
        (∃ pl, c' = pair (ys 15) pl ∧
          ∃ c₁ c₂, pl = pair c₁ c₂ ∧ pair c₁ k' ∈ ys 6 ∧ pair c₂ k' ∈ ys 6) ∨
        (∃ pl, c' = pair (ys 16) pl ∧
          ∃ b c₁, pl = pair b c₁ ∧ b ∈ k' ∧ pair c₁ (insert k' k') ∈ ys 6)) ∧
      ys 17 = pair (ys 1) (ys 2) ∧ ys 3 = pair (ys 1) (ys 14) ∧
      ys 3 ∈ ys 6 ∧ pair (ys 14) (ys 4) ∈ ys 7 ∧ ys 18 ∈ ys 4 ∧
      ((∀ q ∈ ys 18, q = pair (ys 11) (ys 10) ∨ q = pair (ys 12) (ys 2) ∨
        q = pair (ys 13) (ys 0)) ∧
        pair (ys 11) (ys 10) ∈ ys 18 ∧ pair (ys 12) (ys 2) ∈ ys 18 ∧
        pair (ys 13) (ys 0) ∈ ys 18) ∧
      pair (ys 3) (ys 18) ∈ ys 5) :=
    (isD0_isTransitive.relabel ![9]).and <|
      (IsD0.of_mem 10 9).and <| (IsD0.of_mem 2 9).and <| (IsD0.of_mem 0 9).and <|
      (isD0_isLocalSat.relabel ![9, 8, 7, 6, 5]).and <|
      (isD0_isGoodCodeSet.relabel ![6, 11, 12, 13, 14, 15, 16]).and <|
      (isD0_eq_pair.relabel ![17, 1, 2]).and <|
      (isD0_eq_pair.relabel ![3, 1, 14]).and <|
      (IsD0.of_mem 3 6).and <| (isD0_pair_mem.relabel ![14, 4, 7]).and <|
      (IsD0.of_mem 18 4).and <|
      (isD0_eq_encodeVec3_rel.relabel ![18, 10, 2, 0, 11, 12, 13]).and
        (isD0_pair_mem.relabel ![3, 18, 5])
  obtain ⟨φD0, hφD0⟩ := Delta0A.exists_delta0A_of_isD0 hD0Part
  -- Now construct `ψWit : Delta0A 9` (vars: `0..6 = pTup, n0..n5`, `7 = w`, `8 = z`)
  -- bind 11 vars in `z`: `u=9, a=10, D=11, F=12, T=13, D3=14, ck=15, x=16, c=17, v=18, t=19`
  let f20to19 : Fin 19 → Fin 20 :=
    ![18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 0, 1, 2, 3, 4, 5, 6, 7, 19]
  let inner20 : Delta0A 20 :=
    (d0AEqSepA.mapVars ![9, 10]).and (φD0.mapVars f20to19)
  let bZ (k : ℕ) : Fin (k + 9) := ⟨8, by omega⟩
  let ψWit : Delta0A 9 :=
    Delta0A.bdEx (bZ 0) <| Delta0A.bdEx (bZ 1) <| Delta0A.bdEx (bZ 2) <|
    Delta0A.bdEx (bZ 3) <| Delta0A.bdEx (bZ 4) <| Delta0A.bdEx (bZ 5) <|
    Delta0A.bdEx (bZ 6) <| Delta0A.bdEx (bZ 7) <| Delta0A.bdEx (bZ 8) <|
    Delta0A.bdEx (bZ 9) <| Delta0A.bdEx (bZ 10) inner20
  let qs7 : Fin 7 → ZFSet.{u} := ![pTup, natZF 0, natZF 1, natZF 2, natZF 3, natZF 4, natZF 5]
  have hqs7J : ∀ i, qs7 i ∈ jensen ρ := fun i ↦ by
    match i with
    | 0 => exact hpTup
    | 1 => exact natZF_mem_jensen hρ 0
    | 2 => exact natZF_mem_jensen hρ 1
    | 3 => exact natZF_mem_jensen hρ 2
    | 4 => exact natZF_mem_jensen hρ 3
    | 5 => exact natZF_mem_jensen hρ 4
    | 6 => exact natZF_mem_jensen hρ 5
  have hWitIff : ∀ w ∈ jensen ρ,
      (∃ z ∈ jensen ρ, ψWit.Eval A (Fin.snoc (Fin.snoc qs7 w) z)) ↔
        ∃ (φ : Delta0A 3) (x : ZFSet.{u}), x ∈ jensen ρ ∧ w = pair φ.toZFCode.{u} x ∧
          ∃ v ∈ jensen ρ, φ.Eval A ![pTup, x, v] := by
    intro w hwJ
    have hEval : ∀ z : ZFSet.{u}, ψWit.Eval A (Fin.snoc (Fin.snoc qs7 w) z) ↔
        ∃ u ∈ z, ∃ a ∈ z, ∃ D ∈ z, ∃ F ∈ z, ∃ T ∈ z, ∃ D3 ∈ z, ∃ ck ∈ z,
        ∃ x ∈ z, ∃ c ∈ z, ∃ v ∈ z, ∃ t ∈ z,
          a = u.sep (· ∈ A) ∧ u.IsTransitive ∧ pTup ∈ u ∧ x ∈ u ∧ v ∈ u ∧
          IsLocalSat u a D F T ∧ IsGoodCodeSet F ∧
          w = pair c x ∧ ck = pair c (natZF.{u} 3) ∧ ck ∈ F ∧ pair (natZF.{u} 3) D3 ∈ D ∧
          t ∈ D3 ∧ t = encodeVec ![pTup, x, v] ∧ pair ck t ∈ T := by
      intro z
      simp only [ψWit, inner20, bZ, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval]
      refine exists_congr fun u ↦ and_congr (by rfl) (exists_congr fun a ↦ and_congr (by rfl)
        (exists_congr fun D ↦ and_congr (by rfl) (exists_congr fun F ↦ and_congr (by rfl)
        (exists_congr fun T ↦ and_congr (by rfl) (exists_congr fun D3 ↦ and_congr (by rfl)
        (exists_congr fun ck ↦ and_congr (by rfl) (exists_congr fun x ↦ and_congr (by rfl)
        (exists_congr fun c ↦ and_congr (by rfl) (exists_congr fun v ↦ and_congr (by rfl)
        (exists_congr fun t ↦ and_congr (by rfl) ?_))))))))))
      let env : Fin 20 → ZFSet.{u} :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc qs7 w) z) u) a)
            D) F) T) D3) ck) x) c) v) t
      have hSepV : env ∘ ![(9 : Fin 20), 10] = ![u, a] := funext fun r ↦ by
        match r with | 0 => rfl | 1 => rfl
      have hD0V : env ∘ f20to19 = ![v, c, x, ck, D3, T, F, D, a, u, pTup,
          natZF 0, natZF 1, natZF 2, natZF 3, natZF 4, natZF 5, w, t] := funext fun r ↦ by
        rcases r with ⟨r, hr⟩
        match r with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
        | n + 19 => omega
      change d0AEqSepA.Eval A (env ∘ ![9, 10]) ∧ φD0.Eval A (env ∘ f20to19) ↔ _
      rw [hSepV, eval_d0A_eq_sepA, hD0V, hφD0]
      simp only [IsGoodCodeSet, eq_encodeVec3_iff, and_assoc]
      rfl
    constructor
    · rintro ⟨z, hzJ, hEv⟩
      obtain ⟨u, _, a, _, D, _, F, _, T, _, D3, _, ck, _, x, hxz, c, _, v, hvz, t, _,
        ha, huTr, hp0u, hxu, hvu, hSat, hGood, hw, rfl, hckF, hD3D, htD3, rfl, hT⟩ :=
        (hEval z).mp hEv
      obtain ⟨φ, rfl⟩ := exists_delta0A_of_isGoodCodeSet hGood c 3 hckF
      have hEvφ := (isLocalSat_sound huTr ha hSat φ hckF hD3D ![pTup, x, v]
        (fun i ↦ by match i with | 0 => exact hp0u | 1 => exact hxu | 2 => exact hvu) htD3).mp hT
      exact ⟨φ, x, htr.mem_trans hxz hzJ, hw, v, htr.mem_trans hvz hzJ, hEvφ⟩
    · rintro ⟨φ, x, hxJ, rfl, v, hvJ, hEvφ⟩
      obtain ⟨ν₁, hν₁, hp0ν⟩ := exists_sStage_of_mem_jensen hρ hpTup
      obtain ⟨ν₂, hν₂, hxν⟩ := exists_sStage_of_mem_jensen hρ hxJ
      obtain ⟨ν₃, hν₃, hvν⟩ := exists_sStage_of_mem_jensen hρ hvJ
      let ν := max (max ν₁ ν₂) ν₃
      have hν : ν < Ordinal.omega0 * ρ := max_lt (max_lt hν₁ hν₂) hν₃
      let u := sStage ν
      have huJ : u ∈ jensen ρ := (sStage_sOrder_mem_jensen hν).1
      have hp0u : pTup ∈ u :=
        sStage_subset_of_le (le_trans (le_max_left _ _) (le_max_left _ _)) hp0ν
      have hxu : x ∈ u := sStage_subset_of_le (le_trans (le_max_right _ _) (le_max_left _ _)) hxν
      have hvu : v ∈ u := sStage_subset_of_le (le_max_right _ _) hvν
      obtain ⟨D, hDJ, F, hFJ, T, hTJ, hFeq, hSat, hckF, hD3D, hTiff⟩ :=
        exists_isLocalSat hρ hA huJ (isTransitive_sStage ν) φ
      let a := u.sep (· ∈ A)
      let D3 := finSeqsOfLen 3 u
      let ck := pair φ.toZFCode.{u} (natZF.{u} 3)
      let t := encodeVec ![pTup, x, v]
      have haJ : a ∈ jensen ρ := hA.2 u huJ
      have hD3J : D3 ∈ jensen ρ := finSeqsOfLen_mem_jensen hρ huJ 3
      have hckJ : ck ∈ jensen ρ := hrc.pair_mem (φ.toZFCode_mem_jensen hρ) (natZF_mem_jensen hρ 3)
      have hcJ : φ.toZFCode.{u} ∈ jensen ρ := φ.toZFCode_mem_jensen hρ
      have htJ : t ∈ jensen ρ := encodeVec_mem_jensen hρ ![pTup, x, v] (fun i ↦ by
        match i with | 0 => exact hpTup | 1 => exact hxJ | 2 => exact hvJ)
      let z : ZFSet.{u} := insert u (insert a (insert D (insert F (insert T (insert D3
        (insert ck (insert x (insert φ.toZFCode.{u} (insert v {t})))))))))
      have hzJ : z ∈ jensen ρ :=
        hrc.insert_mem huJ (hrc.insert_mem haJ (hrc.insert_mem hDJ (hrc.insert_mem hFJ
          (hrc.insert_mem hTJ (hrc.insert_mem hD3J (hrc.insert_mem hckJ (hrc.insert_mem hxJ
            (hrc.insert_mem hcJ (hrc.insert_mem hvJ (hrc.singleton_mem htJ))))))))))
      have htD3 : t ∈ D3 := (mem_finSeqsOfLen_iff 3 t).mpr ⟨![pTup, x, v],
        fun i ↦ by match i with | 0 => exact hp0u | 1 => exact hxu | 2 => exact hvu, rfl⟩
      have hTmem : pair ck t ∈ T := (hTiff ![pTup, x, v] (fun i ↦ by
        match i with | 0 => exact hp0u | 1 => exact hxu | 2 => exact hvu)).mpr hEvφ
      refine ⟨z, hzJ, (hEval z).mpr ⟨u, by simp [z], a, by simp [z], D, by simp [z],
        F, by simp [z], T, by simp [z], D3, by simp [z], ck, by simp [z], x, by simp [z],
        φ.toZFCode.{u}, by simp [z], v, by simp [z], t, by simp [z], rfl, isTransitive_sStage ν,
        hp0u, hxu, hvu, hSat, hFeq ▸ isGoodCodeSet_subformSet φ, rfl, rfl, hckF, hD3D, htD3,
        rfl, hTmem⟩⟩
  -- Split on `τ = ρ` vs `τ < ρ` so `w ∈ jensen τ` needs no extra parameter when `τ = ρ`.
  rcases eq_or_lt_of_le hτle with rfl | hτlt
  · refine ⟨fun w hw ↦ hw.1, 7, ψWit, qs7, hqs7J, fun w hwJ ↦ ?_⟩
    rw [hWitIff w hwJ]
    simp only [masterCodeA, Set.mem_ofPred_eq, hwJ, true_and]
  · have hJτJ : jensen τ ∈ jensen ρ := jensen_mem_of_lt hτlt
    let qs8 : Fin 8 → ZFSet.{u} := Fin.snoc qs7 (jensen τ)
    have hqs8J : ∀ i, qs8 i ∈ jensen ρ := fun i ↦ by
      match i with
      | 0 => exact hqs7J 0 | 1 => exact hqs7J 1 | 2 => exact hqs7J 2 | 3 => exact hqs7J 3
      | 4 => exact hqs7J 4 | 5 => exact hqs7J 5 | 6 => exact hqs7J 6 | 7 => exact hJτJ
    let ψWit' : Delta0A 10 :=
      (Delta0A.mem (8 : Fin 10) (7 : Fin 10)).and
        (ψWit.mapVars ![0, 1, 2, 3, 4, 5, 6, 8, 9])
    refine ⟨fun w hw ↦ jensen_subset_of_le hτle hw.1, 8, ψWit', qs8, hqs8J, fun w hwJ ↦ ?_⟩
    have hComp : ∀ z : ZFSet.{u},
        Fin.snoc (Fin.snoc qs8 w) z ∘ ![(0 : Fin 10), 1, 2, 3, 4, 5, 6, 8, 9] =
          Fin.snoc (Fin.snoc qs7 w) z := fun z ↦ funext fun i ↦ by
      match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
    have h8 : ∀ z : ZFSet.{u},
        Fin.snoc (α := fun _ ↦ ZFSet.{u}) (Fin.snoc (α := fun _ ↦ ZFSet.{u}) qs8 w) z
          (8 : Fin 10) = w := fun _ ↦ rfl
    have h7 : ∀ z : ZFSet.{u},
        Fin.snoc (α := fun _ ↦ ZFSet.{u}) (Fin.snoc (α := fun _ ↦ ZFSet.{u}) qs8 w) z
          (7 : Fin 10) = jensen τ := fun _ ↦ rfl
    have hStep : (∃ z ∈ jensen ρ, ψWit'.Eval A (Fin.snoc (Fin.snoc qs8 w) z)) ↔
        w ∈ jensen τ ∧ ∃ z ∈ jensen ρ, ψWit.Eval A (Fin.snoc (Fin.snoc qs7 w) z) := by
      simp only [ψWit', Delta0A.eval_and, Delta0A.eval_mem, Delta0A.mapVars_eval, hComp, h8, h7]
      constructor
      · rintro ⟨z, hzJ, hwτ, hEv⟩
        exact ⟨hwτ, z, hzJ, hEv⟩
      · rintro ⟨hwτ, z, hzJ, hEv⟩
        exact ⟨z, hzJ, hwτ, hEv⟩
    rw [hStep, hWitIff w hwJ]
    simp only [masterCodeA, Set.mem_ofPred_eq]
    refine and_congr_right fun hwτ ↦ ?_
    constructor
    · rintro ⟨φ, x, hxτ, rfl, v, hvJ, hEv⟩
      exact ⟨φ, x, jensen_subset_of_le hτle hxτ, rfl, v, hvJ, hEv⟩
    · rintro ⟨φ, x, _, rfl, v, hvJ, hEv⟩
      have hxτ : x ∈ jensen τ := (isTransitive_jensen τ).mem_trans
        (mem_insert_of_mem _ (mem_singleton.mpr rfl))
        ((isTransitive_jensen τ).mem_trans (mem_insert_of_mem _ (mem_singleton.mpr rfl)) hwτ)
      exact ⟨φ, x, hxτ, rfl, v, hvJ, hEv⟩

theorem isSigma1SetA_reductPred {ρ : Ordinal.{u}} {A : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hA : IsAmenable ρ A) :
    IsSigma1SetA ρ A (reductPred ρ A) :=
  isSigma1SetA_masterCodeA hρ hA (reductOrd_le hρ)
    (ordListToTuple_mem_jensen hρ (reductParam_lt ρ A))

/-- **Amenability of the One-Step Reduct**:
For every amenable `⟨jensen ρ, A⟩` (`0 < ρ`), its fine-structural reduct
`⟨jensen (reductOrd ρ A), reductPred ρ A⟩` is again amenable. -/
theorem isAmenable_reduct {ρ : Ordinal.{u}} {A : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hA : IsAmenable ρ A) :
    IsAmenable (reductOrd ρ A) (reductPred ρ A) := by
  refine ⟨fun w hw ↦ hw.1, fun u hu ↦ ?_⟩
  have hInρ : u.sep (· ∈ reductPred ρ A) ∈ jensen ρ :=
    sep_sigma1A_mem_jensen_of_mem_reductOrd hρ (isSigma1SetA_reductPred hρ hA) hu
  exact subset_jensen_reductOrd_of_mem hρ hu sep_subset hInρ

end ZFSet
