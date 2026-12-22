module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenCoding

/-!
# Inner-Model Closure of $\mathrm{Def}(u)$ and $L_\alpha$, and Equality $L = J$

Establishes inner-model closure for the Gödel-coded syntax and Tarski satisfaction hierarchy from
`JensenCoding`, proves that every inner model contains `definablePowerset u` (for `u ∈ M`) and
every constructible stage `constructible α`, and deduces **Pillar C1**:
`ZFSet.constructibleClass_eq_jensenClass_aux` ($L = J$).

## Main declarations
* `ZFSet.formSeq_mem_of_isInnerModel`, `ZFSet.formAll_mem_of_isInnerModel`,
  `ZFSet.finSeqs_mem_of_isInnerModel`, `ZFSet.satTable_mem_of_isInnerModel`,
  `ZFSet.satAll_mem_of_isInnerModel`.
* `ZFSet.definablePowerset_mem_of_isInnerModel`, `ZFSet.constructible_mem_of_isInnerModel`,
  `ZFSet.constructibleClass_subset_of_isInnerModel`.
* `ZFSet.constructibleClass_eq_jensenClass_aux`: equality of Gödel's and Jensen's constructible
  universes.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

/-! ### 1. Inner-Model Closure of `formSeq`, `formAll`, and `finSeqs` -/

private lemma omega_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel) :
    (ZFSet.omega : ZFSet.{u}) ∈ M :=
  omega_eq_toZFSet_omega0.symm ▸ hM.toZFSet_mem Ordinal.omega0

private lemma natZF_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel) (n : ℕ) :
    natZF.{u} n ∈ M :=
  hM.toZFSet_mem (n : Ordinal.{u})

private def IsFinSeqW (w n u s : ZFSet.{u}) : Prop :=
  n ∈ w ∧
  (∀ p ∈ s, ∃ k ∈ n, ∃ a ∈ u, p = pair k a) ∧
  (∀ k ∈ n, ∃ a ∈ u, pair k a ∈ s) ∧
  (∀ k a₁, pair k a₁ ∈ s → ∀ k' a₂, pair k' a₂ ∈ s → k = k' → a₁ = a₂)

private lemma isD0_isFinSeqW :
    IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦ IsFinSeqW (xs 0) (xs 1) (xs 2) (xs 3)) :=
  isD0_isFinSeq

private lemma isFinSeqW_omega_iff {n u s : ZFSet.{u}} :
    IsFinSeqW ZFSet.omega n u s ↔ IsFinSeq n u s := by
  rw [isFinSeq_def]; rfl

private lemma isOrdinal_exists_toZFSet {x : ZFSet.{u}} (hx : x.IsOrdinal) :
    ∃ α : Ordinal.{u}, x = α.toZFSet :=
  ⟨x.rank, hx.toZFSet_rank_eq.symm⟩

private def IsFormZero (w A : ZFSet.{u}) : Prop :=
  (∀ c ∈ A, (∃ t pl, c = pair t pl ∧ t = natZF 0 ∧ pl = ∅) ∨
    (∃ t pl, c = pair t pl ∧ (t = natZF 1 ∨ t = natZF 2) ∧
      ∃ i j, pl = pair i j ∧ i ∈ w ∧ j ∈ w)) ∧
  (∃ c ∈ A, ∃ t pl, c = pair t pl ∧ t = natZF 0 ∧ pl = ∅) ∧
  (∀ i ∈ w, ∀ j ∈ w,
    (∃ c ∈ A, ∃ t pl, c = pair t pl ∧ t = natZF 1 ∧ pl = pair i j) ∧
    (∃ c ∈ A, ∃ t pl, c = pair t pl ∧ t = natZF 2 ∧ pl = pair i j))

private lemma isD0_isFormZero :
    IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ IsFormZero (xs 0) (xs 1)) := by
  have h1 := IsD0.bdAll (n := 2) 1 <|
    (IsD0.bdEx_eq_pair 0 (((isD0_eq_natZF 0).relabel ![0]).and
      (isD0_eq_empty.relabel ![1]))).or <|
    IsD0.bdEx_eq_pair 0 <|
      (((isD0_eq_natZF 1).relabel ![0]).or ((isD0_eq_natZF 2).relabel ![0])).and <|
      IsD0.bdEx_eq_pair 1 ((IsD0.of_mem 0 5).and (IsD0.of_mem 1 5))
  have h2 := IsD0.bdEx (n := 2) 1 <|
    IsD0.bdEx_eq_pair 0 (((isD0_eq_natZF 0).relabel ![0]).and (isD0_eq_empty.relabel ![1]))
  have h3 := IsD0.bdAll (n := 2) 0 <| IsD0.bdAll (n := 3) 1 <|
    (IsD0.bdEx (n := 4) 3 <| IsD0.bdEx_eq_pair 0 <|
      ((isD0_eq_natZF 1).relabel ![0]).and (isD0_eq_pair.relabel ![1, 4, 3])).and <|
    (IsD0.bdEx (n := 4) 3 <| IsD0.bdEx_eq_pair 0 <|
      ((isD0_eq_natZF 2).relabel ![0]).and (isD0_eq_pair.relabel ![1, 4, 3]))
  exact h1.and (h2.and h3)

private lemma isFormZero_iff {A : ZFSet.{u}} :
    IsFormZero ZFSet.omega A ↔ A = formStage 0 := by
  have hbot : codeBot.{u} = pair (natZF 0) ∅ := rfl
  constructor
  · rintro ⟨hsub, ⟨c0, hc0, t0, pl0, rfl, rfl, rfl⟩, hat⟩
    ext c; rw [formStage_zero, mem_union, mem_union, mem_singleton, hbot]
    constructor
    · intro hc
      rcases hsub c hc with ⟨t, pl, rfl, rfl, rfl⟩ | ⟨t, pl, rfl, ht, i, j, rfl, hi, hj⟩
      · exact Or.inl (Or.inl rfl)
      · rcases ht with rfl | rfl
        · exact Or.inl (Or.inr (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,
            pair_mem_prod.mpr ⟨hi, hj⟩⟩))
        · exact Or.inr (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl, pair_mem_prod.mpr ⟨hi, hj⟩⟩)
    · rintro ((rfl | h1) | h2)
      · exact hc0
      · obtain ⟨t, ht, pl, hpl, rfl⟩ := mem_prod.mp h1
        rw [mem_singleton.mp ht]
        obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod.mp hpl
        obtain ⟨c', hc', t', pl', rfl, rfl, rfl⟩ := (hat i hi j hj).1
        exact hc'
      · obtain ⟨t, ht, pl, hpl, rfl⟩ := mem_prod.mp h2
        rw [mem_singleton.mp ht]
        obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod.mp hpl
        obtain ⟨c', hc', t', pl', rfl, rfl, rfl⟩ := (hat i hi j hj).2
        exact hc'
  · rintro rfl
    refine ⟨fun c hc ↦ ?_, ⟨codeBot, codeBot_mem_formStage_zero, natZF 0, ∅, hbot, rfl, rfl⟩,
      fun i hi j hj ↦ ?_⟩
    · rw [formStage_zero, mem_union, mem_union, mem_singleton, hbot] at hc
      rcases hc with ((rfl | h1) | h2)
      · exact Or.inl ⟨natZF 0, ∅, rfl, rfl, rfl⟩
      · obtain ⟨t, ht, pl, hpl, rfl⟩ := mem_prod.mp h1
        obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod.mp hpl
        exact Or.inr ⟨t, pair i j, rfl, Or.inl (mem_singleton.mp ht), i, j, rfl, hi, hj⟩
      · obtain ⟨t, ht, pl, hpl, rfl⟩ := mem_prod.mp h2
        obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod.mp hpl
        exact Or.inr ⟨t, pair i j, rfl, Or.inr (mem_singleton.mp ht), i, j, rfl, hi, hj⟩
    · obtain ⟨ii, rfl⟩ := mem_omega_iff_natZF.mp hi
      obtain ⟨jj, rfl⟩ := mem_omega_iff_natZF.mp hj
      exact ⟨⟨codeEq ii jj, codeEq_mem_formStage_zero ii jj,
          natZF 1, pair (natZF ii) (natZF jj), rfl, rfl, rfl⟩,
        ⟨codeMem ii jj, codeMem_mem_formStage_zero ii jj,
          natZF 2, pair (natZF ii) (natZF jj), rfl, rfl, rfl⟩⟩

private def IsFormStep (A B : ZFSet.{u}) : Prop :=
  (∀ c ∈ B, c ∈ A ∨
    (∃ t pl, c = pair t pl ∧ t = natZF 3 ∧ ∃ c₁ c₂, pl = pair c₁ c₂ ∧ c₁ ∈ A ∧ c₂ ∈ A) ∨
    (∃ t c₁, c = pair t c₁ ∧ t = natZF 4 ∧ c₁ ∈ A)) ∧
  (∀ c ∈ A, c ∈ B) ∧
  (∀ c₁ ∈ A, ∀ c₂ ∈ A,
    ∃ c ∈ B, ∃ t pl, c = pair t pl ∧ t = natZF 3 ∧ pl = pair c₁ c₂) ∧
  (∀ c₁ ∈ A, ∃ c ∈ B, ∃ t d, c = pair t d ∧ t = natZF 4 ∧ d = c₁)

private lemma isD0_isFormStep :
    IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦ IsFormStep (xs 0) (xs 1)) := by
  have h1 := IsD0.bdAll (n := 2) 1 <|
    (IsD0.of_mem 0 1).or <|
    (IsD0.bdEx_eq_pair 0 <| ((isD0_eq_natZF 3).relabel ![0]).and <|
      IsD0.bdEx_eq_pair 1 ((IsD0.of_mem 0 5).and (IsD0.of_mem 1 5))).or <|
    (IsD0.bdEx_eq_pair 0 (((isD0_eq_natZF 4).relabel ![0]).and (IsD0.of_mem 1 3)))
  have h2 := IsD0.bdAll (n := 2) 0 (IsD0.of_mem 0 2)
  have h3 := IsD0.bdAll (n := 2) 0 <| IsD0.bdAll (n := 3) 1 <|
    IsD0.bdEx (n := 4) 3 <| IsD0.bdEx_eq_pair 0 <|
      ((isD0_eq_natZF 3).relabel ![0]).and (isD0_eq_pair.relabel ![1, 4, 3])
  have h4 := IsD0.bdAll (n := 2) 0 <| IsD0.bdEx (n := 3) 2 <|
    IsD0.bdEx_eq_pair 0 (((isD0_eq_natZF 4).relabel ![0]).and (IsD0.of_eq 1 3))
  exact h1.and (h2.and (h3.and h4))

private lemma isFormStep_iff {h : ℕ} {B : ZFSet.{u}} :
    IsFormStep (formStage h) B ↔ B = formStage (h + 1) := by
  constructor
  · rintro ⟨hsub, hinc, himp, hall⟩
    ext c; rw [formStage_succ, mem_union, mem_union]
    constructor
    · intro hc
      rcases hsub c hc with hA | ⟨t, pl, rfl, rfl, c₁, c₂, rfl, h1, h2⟩ | ⟨t, c₁, rfl, rfl, h1⟩
      · exact Or.inl (Or.inl hA)
      · exact Or.inl (Or.inr (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,
          pair_mem_prod.mpr ⟨h1, h2⟩⟩))
      · exact Or.inr (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl, h1⟩)
    · rintro ((hA | h3) | h4)
      · exact hinc c hA
      · obtain ⟨t, ht, pl, hpl, rfl⟩ := mem_prod.mp h3
        rw [mem_singleton.mp ht]
        obtain ⟨c₁, h1, c₂, h2, rfl⟩ := mem_prod.mp hpl
        obtain ⟨c', hc', t', pl', rfl, rfl, rfl⟩ := himp c₁ h1 c₂ h2
        exact hc'
      · obtain ⟨t, ht, c₁, h1, rfl⟩ := mem_prod.mp h4
        rw [mem_singleton.mp ht]
        obtain ⟨c', hc', t', d', rfl, rfl, rfl⟩ := hall c₁ h1
        exact hc'
  · rintro rfl
    refine ⟨fun c hc ↦ ?_, formStage_subset_succ h,
      fun c₁ h1 c₂ h2 ↦ ⟨codeImp c₁ c₂, codeImp_mem_formStage_succ h1 h2,
        natZF 3, pair c₁ c₂, rfl, rfl, rfl⟩,
      fun c₁ h1 ↦ ⟨codeAll c₁, codeAll_mem_formStage_succ h1, natZF 4, c₁, rfl, rfl, rfl⟩⟩
    rw [formStage_succ, mem_union, mem_union] at hc
    rcases hc with ((hA | h3) | h4)
    · exact Or.inl hA
    · obtain ⟨t, ht, pl, hpl, rfl⟩ := mem_prod.mp h3
      obtain ⟨c₁, h1, c₂, h2, rfl⟩ := mem_prod.mp hpl
      exact Or.inr (Or.inl ⟨t, pair c₁ c₂, rfl, mem_singleton.mp ht, c₁, c₂, rfl, h1, h2⟩)
    · obtain ⟨t, ht, c₁, h1, rfl⟩ := mem_prod.mp h4
      exact Or.inr (Or.inr ⟨t, c₁, rfl, mem_singleton.mp ht, h1⟩)

private noncomputable def formPrefix (k : ℕ) : ZFSet.{u} :=
  ⋃ h : Fin (k + 1), ({pair (natZF h.val) (formStage h.val)} : ZFSet.{u})

private lemma mem_formPrefix_iff {k : ℕ} {p : ZFSet.{u}} :
    p ∈ formPrefix.{u} k ↔ ∃ h : ℕ, h ≤ k ∧ p = pair (natZF h) (formStage h) := by
  simp only [formPrefix, mem_iUnion, mem_singleton]
  exact ⟨fun ⟨h, heq⟩ ↦ ⟨h.val, Nat.le_of_lt_succ h.isLt, heq⟩,
    fun ⟨h, hk, heq⟩ ↦ ⟨⟨h, Nat.lt_succ_of_le hk⟩, heq⟩⟩

private def IsFormPrefix (w n F : ZFSet.{u}) : Prop :=
  n ∈ w ∧
  (∀ p ∈ F, ∃ k A, p = pair k A ∧ (k ∈ n ∨ k = n)) ∧
  (∀ k ∈ insert n n, ∃ u v, pair u v ∈ F ∧ u = k) ∧
  (∀ k A₁, pair k A₁ ∈ F → ∀ k' A₂, pair k' A₂ ∈ F → k = k' → A₁ = A₂) ∧
  (∀ k A, pair k A ∈ F → k = ∅ → IsFormZero w A) ∧
  (∀ k A, pair k A ∈ F → k ∈ n →
    ∀ k' B, pair k' B ∈ F → k' = insert k k → IsFormStep A B)

private lemma isD0_isFormPrefix :
    IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ IsFormPrefix (xs 0) (xs 1) (xs 2)) := by
  have h1 : IsD0 3 (fun xs ↦ xs 1 ∈ xs 0) := IsD0.of_mem 1 0
  have h2 := IsD0.bdAll (n := 3) 2 <| IsD0.bdEx_eq_pair 0 <|
    (IsD0.of_mem 0 4).or (IsD0.of_eq 0 4)
  have h3 := IsD0.bdAll_insert_self (n := 3) 1 <|
    IsD0.bdEx_pair_mem 3 (IsD0.of_eq 0 2)
  have h4 := IsD0.bdAll_pair_mem (n := 3) 2 <| IsD0.bdAll_pair_mem 4 <|
    (IsD0.of_eq 2 0).imp (IsD0.of_eq 3 1)
  have h5 := IsD0.bdAll_pair_mem (n := 3) 2 <|
    (isD0_eq_empty.relabel ![0]).imp (isD0_isFormZero.relabel ![2, 1])
  have h6 := IsD0.bdAll_pair_mem (n := 3) 2 <|
    (IsD0.of_mem 0 3).imp <| IsD0.bdAll_pair_mem 4 <|
      (isD0_eq_insert.relabel ![0, 2, 2]).imp (isD0_isFormStep.relabel ![3, 1])
  exact h1.and (h2.and (h3.and (h4.and (h5.and h6))))

private lemma isFormPrefix_iff {n F : ZFSet.{u}} :
    IsFormPrefix ZFSet.omega n F ↔ ∃ k : ℕ, n = natZF k ∧ F = formPrefix k := by
  constructor
  · rintro ⟨hnw, hdom, htot, hfun, hzero, hsucc⟩
    obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp hnw
    refine ⟨k, rfl, ?_⟩
    have hval : ∀ h : ℕ, h ≤ k → pair (natZF h) (formStage h) ∈ F := by
      intro h
      induction h with
      | zero =>
        intro _
        have h0in : natZF 0 ∈ insert (natZF k) (natZF k) := by
          rw [← natZF_succ k, mem_natZF_iff]; exact ⟨0, Nat.zero_lt_succ k, rfl⟩
        obtain ⟨u, A, hp, rfl⟩ := htot (natZF 0) h0in
        have h0eq : natZF.{u} 0 = ∅ := by rw [natZF_def, Nat.cast_zero, Ordinal.toZFSet_zero]
        have hA : A = formStage 0 := isFormZero_iff.mp (hzero _ A hp h0eq)
        exact hA ▸ hp
      | succ h ih =>
        intro hk
        have hhp := ih (Nat.le_of_succ_le hk)
        have hhin : natZF h ∈ natZF k := mem_natZF_iff.mpr ⟨h, hk, rfl⟩
        have hs_in : natZF (h + 1) ∈ insert (natZF k) (natZF k) := by
          rw [← natZF_succ k, mem_natZF_iff]
          exact ⟨h + 1, Nat.lt_succ_of_le hk, rfl⟩
        obtain ⟨u, B, hpB, rfl⟩ := htot (natZF (h + 1)) hs_in
        have hB : B = formStage (h + 1) :=
          isFormStep_iff.mp (hsucc _ _ hhp hhin _ _ hpB (natZF_succ h))
        exact hB ▸ hpB
    ext p; rw [mem_formPrefix_iff]
    constructor
    · intro hp
      obtain ⟨j, A, rfl, hj⟩ := hdom p hp
      have hj' : j ∈ insert (natZF k) (natZF k) := mem_insert_iff.mpr hj.symm
      rw [← natZF_succ k, mem_natZF_iff] at hj'
      obtain ⟨h, hh, rfl⟩ := hj'
      have hle : h ≤ k := Nat.le_of_lt_succ hh
      exact ⟨h, hle, congrArg (pair (natZF h)) (hfun _ A hp _ _ (hval h hle) rfl)⟩
    · rintro ⟨h, hk, rfl⟩; exact hval h hk
  · rintro ⟨k, rfl, rfl⟩
    refine ⟨natZF_mem_omega k, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨h, hk, rfl⟩ := mem_formPrefix_iff.mp hp
      refine ⟨natZF h, formStage h, rfl, ?_⟩
      have hmem : natZF h ∈ insert (natZF k) (natZF k) := by
        rw [← natZF_succ k, mem_natZF_iff]; exact ⟨h, Nat.lt_succ_of_le hk, rfl⟩
      exact (mem_insert_iff.mp hmem).symm
    · intro j hj
      rw [← natZF_succ k, mem_natZF_iff] at hj
      obtain ⟨h, hh, rfl⟩ := hj
      exact ⟨natZF h, formStage h,
        mem_formPrefix_iff.mpr ⟨h, Nat.le_of_lt_succ hh, rfl⟩, rfl⟩
    · intro j₁ A₁ hp₁ j₂ A₂ hp₂ heq
      obtain ⟨h₁, _, h1⟩ := mem_formPrefix_iff.mp hp₁
      obtain ⟨h₂, _, h2⟩ := mem_formPrefix_iff.mp hp₂
      obtain ⟨rfl, rfl⟩ := pair_injective h1
      obtain ⟨rfl, rfl⟩ := pair_injective h2
      rw [natZF_injective heq]
    · intro j A hp hj
      obtain ⟨h, _, h1⟩ := mem_formPrefix_iff.mp hp
      obtain ⟨rfl, rfl⟩ := pair_injective h1
      have h0eq : natZF.{u} 0 = ∅ := by rw [natZF_def, Nat.cast_zero, Ordinal.toZFSet_zero]
      have hh : h = 0 := natZF_injective (hj.trans h0eq.symm)
      subst hh; exact isFormZero_iff.mpr rfl
    · intro j A hp _ j' B hp' hjj'
      obtain ⟨h, _, h1⟩ := mem_formPrefix_iff.mp hp
      obtain ⟨rfl, rfl⟩ := pair_injective h1
      obtain ⟨h', _, h2⟩ := mem_formPrefix_iff.mp hp'
      obtain ⟨rfl, rfl⟩ := pair_injective h2
      have hh' : h' = h + 1 := natZF_injective (hjj'.trans (natZF_succ h).symm)
      subst hh'; exact isFormStep_iff.mpr rfl

private lemma formStage_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel) (h : ℕ) :
    formStage.{u} h ∈ M := by
  have hrc := hM.isRudimentaryClosed
  have hw := omega_mem_of_isInnerModel hM
  induction h with
  | zero =>
    rw [formStage_zero]
    have hbot : codeBot.{u} ∈ M := hrc.pair_mem (natZF_mem_of_isInnerModel hM 0) hrc.empty_mem
    exact hrc.union_mem (hrc.union_mem (hrc.singleton_mem hbot)
      (hrc.prod_mem (hrc.singleton_mem (natZF_mem_of_isInnerModel hM 1)) (hrc.prod_mem hw hw)))
      (hrc.prod_mem (hrc.singleton_mem (natZF_mem_of_isInnerModel hM 2)) (hrc.prod_mem hw hw))
  | succ h ih =>
    rw [formStage_succ]
    exact hrc.union_mem (hrc.union_mem ih
      (hrc.prod_mem (hrc.singleton_mem (natZF_mem_of_isInnerModel hM 3)) (hrc.prod_mem ih ih)))
      (hrc.prod_mem (hrc.singleton_mem (natZF_mem_of_isInnerModel hM 4)) ih)

private lemma formPrefix_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel) (k : ℕ) :
    formPrefix.{u} k ∈ M := by
  have hrc := hM.isRudimentaryClosed
  induction k with
  | zero =>
    have hEq : formPrefix.{u} 0 = {pair (natZF 0) (formStage 0)} := by
      ext p; simp [mem_formPrefix_iff]
    rw [hEq]
    exact hrc.singleton_mem (hrc.pair_mem (natZF_mem_of_isInnerModel hM 0)
      (formStage_mem_of_isInnerModel hM 0))
  | succ k ih =>
    have hEq : formPrefix.{u} (k + 1) =
        formPrefix k ∪ {pair (natZF (k + 1)) (formStage (k + 1))} := by
      ext p; simp only [mem_formPrefix_iff, mem_union, mem_singleton]
      constructor
      · rintro ⟨h, hh, rfl⟩
        rcases Nat.le_succ_iff.mp hh with hle | rfl
        · exact Or.inl ⟨h, hle, rfl⟩
        · exact Or.inr rfl
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, Nat.le_succ_of_le hj, rfl⟩
        · exact ⟨k + 1, le_rfl, rfl⟩
    rw [hEq]
    exact hrc.union_mem ih (hrc.singleton_mem (hrc.pair_mem
      (natZF_mem_of_isInnerModel hM (k + 1)) (formStage_mem_of_isInnerModel hM (k + 1))))

theorem formSeq_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel) :
    formSeq.{u} ∈ M := by
  have hw := omega_mem_of_isInnerModel hM
  have hP : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ IsFormPrefix (xs 2) (xs 0) (xs 1)) :=
    isD0_isFormPrefix.relabel ![2, 0, 1]
  obtain ⟨S, hSM, hS⟩ := hP.replacement_mem hM hw ![⟨ZFSet.omega, hw⟩] fun n hn ↦ by
    obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp hn
    refine ⟨formPrefix k, ⟨formPrefix_mem_of_isInnerModel hM k,
      isFormPrefix_iff.mpr ⟨k, rfl, rfl⟩⟩, ?_⟩
    rintro F ⟨_, hF⟩
    change IsFormPrefix ZFSet.omega (natZF k) F at hF
    obtain ⟨k', hk', hFeq⟩ := isFormPrefix_iff.mp hF
    rw [hFeq, natZF_injective hk']
  have hEq : formSeq.{u} = ⋃₀ S := by
    ext p; rw [mem_formSeq_iff, mem_sUnion]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨formPrefix h, (hS _).mpr ⟨formPrefix_mem_of_isInnerModel hM h,
        natZF h, natZF_mem_omega h, isFormPrefix_iff.mpr ⟨h, rfl, rfl⟩⟩,
        mem_formPrefix_iff.mpr ⟨h, le_rfl, rfl⟩⟩
    · rintro ⟨F, hFS, hpF⟩
      obtain ⟨_, n, _, hF⟩ := (hS F).mp hFS
      change IsFormPrefix ZFSet.omega n F at hF
      obtain ⟨k, _, hFeq⟩ := isFormPrefix_iff.mp hF
      rw [hFeq] at hpF
      obtain ⟨h, _, rfl⟩ := mem_formPrefix_iff.mp hpF
      exact ⟨h, rfl⟩
  exact hEq ▸ hM.isRudimentaryClosed.sUnion_mem hSM

theorem formAll_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel) :
    formAll.{u} ∈ M := by
  have hEq : formAll.{u} = ⋃₀ (zfRan formSeq.{u}) := by
    ext c; simp only [mem_formAll_iff, mem_sUnion, mem_zfRan_iff, mem_formSeq_iff]
    constructor
    · rintro ⟨h, hc⟩; exact ⟨formStage h, ⟨natZF h, h, rfl⟩, hc⟩
    · rintro ⟨A, ⟨_, h, hp⟩, hc⟩
      obtain ⟨_, rfl⟩ := pair_injective hp; exact ⟨h, hc⟩
  exact hEq ▸ hM.isRudimentaryClosed.sUnion_mem
    (zfRan_mem_of_isInnerModel hM (formSeq_mem_of_isInnerModel hM))

private lemma encodeTuple_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {u : ZFSet.{u}} (hu : u ∈ M) :
    ∀ {m : ℕ} (xs : Fin m → u), encodeTuple xs ∈ M := by
  intro m
  induction m with
  | zero =>
    intro xs
    have hEq : encodeTuple xs = ∅ := by
      ext p; simp only [notMem_empty, iff_false]
      intro hp
      have hfin := isFinSeq_encodeTuple xs
      rw [isFinSeq_def] at hfin
      obtain ⟨k, hk, _, _, _⟩ := hfin.2.1 p hp
      rw [natZF_def, Nat.cast_zero, Ordinal.toZFSet_zero] at hk
      exact notMem_empty k hk
    exact hEq ▸ hM.isRudimentaryClosed.empty_mem
  | succ m ih =>
    intro xs
    have hsnoc : Fin.snoc (Fin.init xs) (xs (Fin.last m)) = xs := Fin.snoc_init_self xs
    rw [← hsnoc, encodeTuple_snoc]
    have hpair : pair (natZF m) (xs (Fin.last m)).val ∈ M :=
      hM.isRudimentaryClosed.pair_mem (natZF_mem_of_isInnerModel hM m)
        (hM.isTransitiveClass.mem_of_mem hu (xs (Fin.last m)).property)
    have hins : insert (pair (natZF m) (xs (Fin.last m)).val) (encodeTuple (Fin.init xs)) =
        {pair (natZF m) (xs (Fin.last m)).val} ∪ encodeTuple (Fin.init xs) := by
      ext z; simp [mem_insert_iff, mem_union, mem_singleton]
    rw [hins]
    exact hM.isRudimentaryClosed.union_mem (hM.isRudimentaryClosed.singleton_mem hpair)
      (ih (Fin.init xs))

theorem finSeqs_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {u : ZFSet.{u}} (hu : u ∈ M) : finSeqs u ∈ M := by
  have hw := omega_mem_of_isInnerModel hM
  have hP : IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦
      ∃ n ∈ xs 2, IsFinSeqW (xs 2) n (xs 1) (xs 0)) :=
    IsD0.bdEx (n := 3) 2 (isD0_isFinSeqW.relabel ![3, 0, 2, 1])
  have hpow : (prod ZFSet.omega u).powerset.sep (· ∈ M) ∈ M :=
    hM.satisfiesPowerset _ (hM.isRudimentaryClosed.prod_mem hw hu)
  have hEq : finSeqs u = ((prod ZFSet.omega u).powerset.sep (· ∈ M)).sep
      (fun s ↦ ∃ n ∈ ZFSet.omega, IsFinSeqW ZFSet.omega n u s) := by
    ext s; rw [mem_finSeqs_iff, mem_sep, mem_sep, mem_powerset]
    constructor
    · rintro ⟨m, xs, rfl⟩
      refine ⟨⟨fun p hp ↦ ?_, encodeTuple_mem_of_isInnerModel hM hu xs⟩,
        natZF m, natZF_mem_omega m, isFinSeqW_omega_iff.mpr (isFinSeq_encodeTuple xs)⟩
      have hfin := isFinSeq_encodeTuple xs
      rw [isFinSeq_def] at hfin
      obtain ⟨k, hk, a, ha, rfl⟩ := hfin.2.1 p hp
      obtain ⟨i, _, rfl⟩ := mem_natZF_iff.mp hk
      exact pair_mem_prod.mpr ⟨natZF_mem_omega i, ha⟩
    · rintro ⟨_, n, _, hfin⟩
      obtain ⟨m, _, xs, rfl⟩ := isFinSeq_iff.mp (isFinSeqW_omega_iff.mp hfin)
      exact ⟨m, xs, rfl⟩
  rw [hEq]
  exact hP.sep_mem_of_comprehension hM.isTransitiveClass hM.satisfiesComprehension
    hpow ![⟨u, hu⟩, ⟨ZFSet.omega, hw⟩]

/-! ### 2. Inner-Model Closure of `satTable`, `satAll`, and `definablePowerset` -/

private lemma satStage_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {u : ZFSet.{u}} (hu : u ∈ M) (h : ℕ) : satStage u h ∈ M := by
  have htr := hM.isTransitiveClass
  have hrc := hM.isRudimentaryClosed
  have hw := omega_mem_of_isInnerModel hM
  have hQ := finSeqs_mem_of_isInnerModel hM hu
  have hP : IsD0 5 (fun xs : Fin 5 → ZFSet.{u} ↦
      ∃ c s, xs 0 = pair c s ∧ SatClause (xs 1) (xs 2) (xs 3) (xs 4) c s) :=
    IsD0.bdEx_eq_pair 0 (isD0_satClause.relabel ![3, 4, 5, 6, 0, 1])
  induction h with
  | zero =>
    have hEq : satStage u 0 = (prod (formStage 0) (finSeqs u)).sep
        (fun p ↦ ∃ c s, p = pair c s ∧ SatClause u ZFSet.omega (finSeqs u) ∅ c s) := by
      ext p; simp only [mem_sep]
      constructor
      · intro hp
        have hdom : p ∈ prod (formStage 0) (finSeqs u) := (mem_sep.mp hp).1
        obtain ⟨c, hc, s, hs, rfl⟩ := mem_prod.mp hdom
        exact ⟨hdom, c, s, rfl, (pair_mem_satStage_zero.mp hp).2.2⟩
      · rintro ⟨hdom, c, s, rfl, hcl⟩
        obtain ⟨hc, hs⟩ := pair_mem_prod.mp hdom
        exact pair_mem_satStage_zero.mpr ⟨hc, hs, hcl⟩
    rw [hEq]
    exact hP.sep_mem_of_comprehension htr hM.satisfiesComprehension
      (hrc.prod_mem (formStage_mem_of_isInnerModel hM 0) hQ)
      ![⟨u, hu⟩, ⟨ZFSet.omega, hw⟩, ⟨finSeqs u, hQ⟩, ⟨∅, hrc.empty_mem⟩]
  | succ h ih =>
    have hEq : satStage u (h + 1) = (prod (formStage (h + 1)) (finSeqs u)).sep
        (fun p ↦ ∃ c s, p = pair c s ∧
          SatClause u ZFSet.omega (finSeqs u) (satStage u h) c s) := by
      ext p; simp only [mem_sep]
      constructor
      · intro hp
        have hdom : p ∈ prod (formStage (h + 1)) (finSeqs u) := (mem_sep.mp hp).1
        obtain ⟨c, hc, s, hs, rfl⟩ := mem_prod.mp hdom
        exact ⟨hdom, c, s, rfl, (pair_mem_satStage_succ.mp hp).2.2⟩
      · rintro ⟨hdom, c, s, rfl, hcl⟩
        obtain ⟨hc, hs⟩ := pair_mem_prod.mp hdom
        exact pair_mem_satStage_succ.mpr ⟨hc, hs, hcl⟩
    rw [hEq]
    exact hP.sep_mem_of_comprehension htr hM.satisfiesComprehension
      (hrc.prod_mem (formStage_mem_of_isInnerModel hM (h + 1)) hQ)
      ![⟨u, hu⟩, ⟨ZFSet.omega, hw⟩, ⟨finSeqs u, hQ⟩, ⟨satStage u h, ih⟩]

private def IsSatStep (u w Q A Sh S' : ZFSet.{u}) : Prop :=
  (∀ p ∈ S', ∃ c s, p = pair c s ∧ c ∈ A ∧ s ∈ Q ∧ SatClause u w Q Sh c s) ∧
  (∀ c ∈ A, ∀ s ∈ Q, SatClause u w Q Sh c s → pair c s ∈ S')

private lemma isD0_isSatStep :
    IsD0 6 (fun xs : Fin 6 → ZFSet.{u} ↦
      IsSatStep (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5)) := by
  have h1 := IsD0.bdAll (n := 6) 5 <| IsD0.bdEx_eq_pair 0 <|
    (IsD0.of_mem 0 6).and <| (IsD0.of_mem 1 5).and (isD0_satClause.relabel ![3, 4, 5, 7, 0, 1])
  have h2 := IsD0.bdAll (n := 6) 3 <| IsD0.bdAll (n := 7) 3 <|
    (isD0_satClause.relabel ![2, 3, 4, 6, 1, 0]).imp (isD0_pair_mem.relabel ![1, 0, 7])
  exact h1.and h2

private lemma isSatStep_zero_iff {u S : ZFSet.{u}} :
    IsSatStep u ZFSet.omega (finSeqs u) (formStage 0) ∅ S ↔ S = satStage u 0 := by
  constructor
  · rintro ⟨hsub, hinc⟩
    ext p
    constructor
    · intro hp
      obtain ⟨c, s, rfl, hc, hs, hcl⟩ := hsub p hp
      exact pair_mem_satStage_zero.mpr ⟨hc, hs, hcl⟩
    · intro hp
      have hdom : p ∈ prod (formStage 0) (finSeqs u) := (mem_sep.mp hp).1
      obtain ⟨c, hc, s, hs, rfl⟩ := mem_prod.mp hdom
      exact hinc c hc s hs (pair_mem_satStage_zero.mp hp).2.2
  · rintro rfl
    refine ⟨fun p hp ↦ ?_, fun c hc s hs hcl ↦ pair_mem_satStage_zero.mpr ⟨hc, hs, hcl⟩⟩
    have hdom : p ∈ prod (formStage 0) (finSeqs u) := (mem_sep.mp hp).1
    obtain ⟨c, hc, s, hs, rfl⟩ := mem_prod.mp hdom
    exact ⟨c, s, rfl, hc, hs, (pair_mem_satStage_zero.mp hp).2.2⟩

private lemma isSatStep_succ_iff {u S : ZFSet.{u}} {h : ℕ} :
    IsSatStep u ZFSet.omega (finSeqs u) (formStage (h + 1)) (satStage u h) S ↔
      S = satStage u (h + 1) := by
  constructor
  · rintro ⟨hsub, hinc⟩
    ext p
    constructor
    · intro hp
      obtain ⟨c, s, rfl, hc, hs, hcl⟩ := hsub p hp
      exact pair_mem_satStage_succ.mpr ⟨hc, hs, hcl⟩
    · intro hp
      have hdom : p ∈ prod (formStage (h + 1)) (finSeqs u) := (mem_sep.mp hp).1
      obtain ⟨c, hc, s, hs, rfl⟩ := mem_prod.mp hdom
      exact hinc c hc s hs (pair_mem_satStage_succ.mp hp).2.2
  · rintro rfl
    refine ⟨fun p hp ↦ ?_, fun c hc s hs hcl ↦ pair_mem_satStage_succ.mpr ⟨hc, hs, hcl⟩⟩
    have hdom : p ∈ prod (formStage (h + 1)) (finSeqs u) := (mem_sep.mp hp).1
    obtain ⟨c, hc, s, hs, rfl⟩ := mem_prod.mp hdom
    exact ⟨c, s, rfl, hc, hs, (pair_mem_satStage_succ.mp hp).2.2⟩

private noncomputable def satPrefix (u : ZFSet.{u}) (k : ℕ) : ZFSet.{u} :=
  ⋃ h : Fin (k + 1), ({pair (natZF h.val) (satStage u h.val)} : ZFSet.{u})

private lemma mem_satPrefix_iff {u : ZFSet.{u}} {k : ℕ} {p : ZFSet.{u}} :
    p ∈ satPrefix u k ↔ ∃ h : ℕ, h ≤ k ∧ p = pair (natZF h) (satStage u h) := by
  simp only [satPrefix, mem_iUnion, mem_singleton]
  exact ⟨fun ⟨h, heq⟩ ↦ ⟨h.val, Nat.le_of_lt_succ h.isLt, heq⟩,
    fun ⟨h, hk, heq⟩ ↦ ⟨⟨h, Nat.lt_succ_of_le hk⟩, heq⟩⟩

private def IsSatPrefix (u w Q FS e n T : ZFSet.{u}) : Prop :=
  e = ∅ ∧ n ∈ w ∧
  (∀ p ∈ T, ∃ k S, p = pair k S ∧ (k ∈ n ∨ k = n)) ∧
  (∀ k ∈ insert n n, ∃ j S, pair j S ∈ T ∧ j = k) ∧
  (∀ k S₁, pair k S₁ ∈ T → ∀ k' S₂, pair k' S₂ ∈ T → k = k' → S₁ = S₂) ∧
  (∀ k S, pair k S ∈ T → k = e → ∀ k0 A, pair k0 A ∈ FS → k0 = e → IsSatStep u w Q A e S) ∧
  (∀ k S, pair k S ∈ T → k ∈ n →
    ∀ k' S', pair k' S' ∈ T → k' = insert k k →
      ∀ kA A', pair kA A' ∈ FS → kA = k' → IsSatStep u w Q A' S S')

private lemma isD0_isSatPrefix :
    IsD0 7 (fun xs : Fin 7 → ZFSet.{u} ↦
      IsSatPrefix (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6)) := by
  have h0 := isD0_eq_empty.relabel (n := 7) ![4]
  have h1 : IsD0 7 (fun xs ↦ xs 5 ∈ xs 1) := IsD0.of_mem 5 1
  have h2 := IsD0.bdAll (n := 7) 6 <| IsD0.bdEx_eq_pair 0 <|
    (IsD0.of_mem 0 8).or (IsD0.of_eq 0 8)
  have h3 := IsD0.bdAll_insert_self (n := 7) 5 <| IsD0.bdEx_pair_mem 7 (IsD0.of_eq 0 2)
  have h4 := IsD0.bdAll_pair_mem (n := 7) 6 <| IsD0.bdAll_pair_mem 8 <|
    (IsD0.of_eq 2 0).imp (IsD0.of_eq 3 1)
  have h5 := IsD0.bdAll_pair_mem (n := 7) 6 <|
    (IsD0.of_eq 0 6).imp <| IsD0.bdAll_pair_mem 5 <|
      (IsD0.of_eq 0 8).imp (isD0_isSatStep.relabel ![4, 5, 6, 1, 8, 3])
  have h6 := IsD0.bdAll_pair_mem (n := 7) 6 <|
    (IsD0.of_mem 0 7).imp <| IsD0.bdAll_pair_mem 8 <|
      (isD0_eq_insert.relabel ![0, 2, 2]).imp <| IsD0.bdAll_pair_mem 7 <|
        (IsD0.of_eq 0 2).imp (isD0_isSatStep.relabel ![6, 7, 8, 1, 5, 3])
  exact h0.and (h1.and (h2.and (h3.and (h4.and (h5.and h6)))))

private lemma isSatPrefix_iff {u n T : ZFSet.{u}} :
    IsSatPrefix u ZFSet.omega (finSeqs u) formSeq ∅ n T ↔
      ∃ k : ℕ, n = natZF k ∧ T = satPrefix u k := by
  have h0eq : natZF.{u} 0 = ∅ := by rw [natZF_def, Nat.cast_zero, Ordinal.toZFSet_zero]
  constructor
  · rintro ⟨_, hnw, hdom, htot, hfun, hzero, hsucc⟩
    obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp hnw
    refine ⟨k, rfl, ?_⟩
    have hval : ∀ h : ℕ, h ≤ k → pair (natZF h) (satStage u h) ∈ T := by
      intro h
      induction h with
      | zero =>
        intro _
        have h0in : natZF 0 ∈ insert (natZF k) (natZF k) := by
          rw [← natZF_succ k, mem_natZF_iff]; exact ⟨0, Nat.zero_lt_succ k, rfl⟩
        obtain ⟨j, S, hp, rfl⟩ := htot (natZF 0) h0in
        have hFS0 : pair (natZF 0) (formStage 0) ∈ formSeq := mem_formSeq_iff.mpr ⟨0, rfl⟩
        have hS : S = satStage u 0 :=
          isSatStep_zero_iff.mp (hzero _ S hp h0eq _ _ hFS0 h0eq)
        exact hS ▸ hp
      | succ h ih =>
        intro hk
        have hhp := ih (Nat.le_of_succ_le hk)
        have hhin : natZF h ∈ natZF k := mem_natZF_iff.mpr ⟨h, hk, rfl⟩
        have hs_in : natZF (h + 1) ∈ insert (natZF k) (natZF k) := by
          rw [← natZF_succ k, mem_natZF_iff]
          exact ⟨h + 1, Nat.lt_succ_of_le hk, rfl⟩
        obtain ⟨j, S', hpS', rfl⟩ := htot (natZF (h + 1)) hs_in
        have hFS : pair (natZF (h + 1)) (formStage (h + 1)) ∈ formSeq :=
          mem_formSeq_iff.mpr ⟨h + 1, rfl⟩
        have hS' : S' = satStage u (h + 1) :=
          isSatStep_succ_iff.mp (hsucc _ _ hhp hhin _ _ hpS' (natZF_succ h) _ _ hFS rfl)
        exact hS' ▸ hpS'
    ext p; rw [mem_satPrefix_iff]
    constructor
    · intro hp
      obtain ⟨j, S, rfl, hj⟩ := hdom p hp
      have hj' : j ∈ insert (natZF k) (natZF k) := mem_insert_iff.mpr hj.symm
      rw [← natZF_succ k, mem_natZF_iff] at hj'
      obtain ⟨h, hh, rfl⟩ := hj'
      have hle : h ≤ k := Nat.le_of_lt_succ hh
      exact ⟨h, hle, congrArg (pair (natZF h)) (hfun _ S hp _ _ (hval h hle) rfl)⟩
    · rintro ⟨h, hk, rfl⟩; exact hval h hk
  · rintro ⟨k, rfl, rfl⟩
    refine ⟨rfl, natZF_mem_omega k, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨h, hk, rfl⟩ := mem_satPrefix_iff.mp hp
      refine ⟨natZF h, satStage u h, rfl, ?_⟩
      have hmem : natZF h ∈ insert (natZF k) (natZF k) := by
        rw [← natZF_succ k, mem_natZF_iff]; exact ⟨h, Nat.lt_succ_of_le hk, rfl⟩
      exact (mem_insert_iff.mp hmem).symm
    · intro j hj
      rw [← natZF_succ k, mem_natZF_iff] at hj
      obtain ⟨h, hh, rfl⟩ := hj
      exact ⟨natZF h, satStage u h,
        mem_satPrefix_iff.mpr ⟨h, Nat.le_of_lt_succ hh, rfl⟩, rfl⟩
    · intro j₁ S₁ hp₁ j₂ S₂ hp₂ heq
      obtain ⟨h₁, _, h1⟩ := mem_satPrefix_iff.mp hp₁
      obtain ⟨h₂, _, h2⟩ := mem_satPrefix_iff.mp hp₂
      obtain ⟨rfl, rfl⟩ := pair_injective h1
      obtain ⟨rfl, rfl⟩ := pair_injective h2
      rw [natZF_injective heq]
    · intro j S hp hj j0 A hFS hj0
      obtain ⟨h, _, h1⟩ := mem_satPrefix_iff.mp hp
      obtain ⟨rfl, rfl⟩ := pair_injective h1
      obtain ⟨h0, h2⟩ := mem_formSeq_iff.mp hFS
      obtain ⟨rfl, rfl⟩ := pair_injective h2
      have hh : h = 0 := natZF_injective (hj.trans h0eq.symm)
      have hh0 : h0 = 0 := natZF_injective (hj0.trans h0eq.symm)
      subst hh; subst hh0; exact isSatStep_zero_iff.mpr rfl
    · intro j S hp _ j' S' hp' hjj' jA A' hFS hjA
      obtain ⟨h, _, h1⟩ := mem_satPrefix_iff.mp hp
      obtain ⟨rfl, rfl⟩ := pair_injective h1
      obtain ⟨h', _, h2⟩ := mem_satPrefix_iff.mp hp'
      obtain ⟨rfl, rfl⟩ := pair_injective h2
      obtain ⟨hA, h3⟩ := mem_formSeq_iff.mp hFS
      obtain ⟨rfl, rfl⟩ := pair_injective h3
      have hh' : h' = h + 1 := natZF_injective (hjj'.trans (natZF_succ h).symm)
      have hhA : hA = h' := natZF_injective hjA
      subst hhA; subst hh'; exact isSatStep_succ_iff.mpr rfl

private lemma satPrefix_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {u : ZFSet.{u}} (hu : u ∈ M) (k : ℕ) : satPrefix u k ∈ M := by
  have hrc := hM.isRudimentaryClosed
  induction k with
  | zero =>
    have hEq : satPrefix u 0 = {pair (natZF 0) (satStage u 0)} := by
      ext p; simp [mem_satPrefix_iff]
    rw [hEq]
    exact hrc.singleton_mem (hrc.pair_mem (natZF_mem_of_isInnerModel hM 0)
      (satStage_mem_of_isInnerModel hM hu 0))
  | succ k ih =>
    have hEq : satPrefix u (k + 1) =
        satPrefix u k ∪ {pair (natZF (k + 1)) (satStage u (k + 1))} := by
      ext p; simp only [mem_satPrefix_iff, mem_union, mem_singleton]
      constructor
      · rintro ⟨h, hh, rfl⟩
        rcases Nat.le_succ_iff.mp hh with hle | rfl
        · exact Or.inl ⟨h, hle, rfl⟩
        · exact Or.inr rfl
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, Nat.le_succ_of_le hj, rfl⟩
        · exact ⟨k + 1, le_rfl, rfl⟩
    rw [hEq]
    exact hrc.union_mem ih (hrc.singleton_mem (hrc.pair_mem
      (natZF_mem_of_isInnerModel hM (k + 1)) (satStage_mem_of_isInnerModel hM hu (k + 1))))

theorem satTable_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {u : ZFSet.{u}} (hu : u ∈ M) : satTable u ∈ M := by
  have hw := omega_mem_of_isInnerModel hM
  have hQ := finSeqs_mem_of_isInnerModel hM hu
  have hFS := formSeq_mem_of_isInnerModel hM
  have he := hM.isRudimentaryClosed.empty_mem
  have hP : IsD0 7 (fun xs : Fin 7 → ZFSet.{u} ↦
      IsSatPrefix (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 0) (xs 1)) :=
    isD0_isSatPrefix.relabel ![2, 3, 4, 5, 6, 0, 1]
  obtain ⟨S, hSM, hS⟩ := hP.replacement_mem hM hw
      ![⟨u, hu⟩, ⟨ZFSet.omega, hw⟩, ⟨finSeqs u, hQ⟩, ⟨formSeq, hFS⟩, ⟨∅, he⟩] fun n hn ↦ by
    obtain ⟨k, rfl⟩ := mem_omega_iff_natZF.mp hn
    refine ⟨satPrefix u k, ⟨satPrefix_mem_of_isInnerModel hM hu k,
      isSatPrefix_iff.mpr ⟨k, rfl, rfl⟩⟩, ?_⟩
    rintro T ⟨_, hT⟩
    change IsSatPrefix u ZFSet.omega (finSeqs u) formSeq ∅ (natZF k) T at hT
    obtain ⟨k', hk', hTeq⟩ := isSatPrefix_iff.mp hT
    rw [hTeq, natZF_injective hk']
  have hEq : satTable u = ⋃₀ S := by
    ext p; rw [mem_satTable_iff, mem_sUnion]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨satPrefix u h, (hS _).mpr ⟨satPrefix_mem_of_isInnerModel hM hu h,
        natZF h, natZF_mem_omega h, isSatPrefix_iff.mpr ⟨h, rfl, rfl⟩⟩,
        mem_satPrefix_iff.mpr ⟨h, le_rfl, rfl⟩⟩
    · rintro ⟨T, hTS, hpT⟩
      obtain ⟨_, n, _, hT⟩ := (hS T).mp hTS
      change IsSatPrefix u ZFSet.omega (finSeqs u) formSeq ∅ n T at hT
      obtain ⟨k, _, hTeq⟩ := isSatPrefix_iff.mp hT
      rw [hTeq] at hpT
      obtain ⟨h, _, rfl⟩ := mem_satPrefix_iff.mp hpT
      exact ⟨h, rfl⟩
  exact hEq ▸ hM.isRudimentaryClosed.sUnion_mem hSM

theorem satAll_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {u : ZFSet.{u}} (hu : u ∈ M) : satAll u ∈ M := by
  have hEq : satAll u = ⋃₀ (zfRan (satTable u)) := by
    ext p; simp only [mem_satAll_iff, mem_sUnion, mem_zfRan_iff, mem_satTable_iff]
    constructor
    · rintro ⟨h, hp⟩; exact ⟨satStage u h, ⟨natZF h, h, rfl⟩, hp⟩
    · rintro ⟨S, ⟨_, h, hpair⟩, hp⟩
      obtain ⟨_, rfl⟩ := pair_injective hpair; exact ⟨h, hp⟩
  exact hEq ▸ hM.isRudimentaryClosed.sUnion_mem
    (zfRan_mem_of_isInnerModel hM (satTable_mem_of_isInnerModel hM hu))

theorem definablePowerset_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {u : ZFSet.{u}} (hu : u ∈ M) : definablePowerset u ∈ M := by
  have hw := omega_mem_of_isInnerModel hM
  have hFA := formAll_mem_of_isInnerModel hM
  have hQ := finSeqs_mem_of_isInnerModel hM hu
  have hSA := satAll_mem_of_isInnerModel hM hu
  have hCell : IsD0 7 (fun xs : Fin 7 → ZFSet.{u} ↦
      ∀ n ∈ xs 2, IsFinSeqW (xs 2) n (xs 1) (xs 6) →
        ∃ s' ∈ xs 3, IsExt (xs 6) n (xs 0) s' ∧ pair (xs 5) s' ∈ xs 4) :=
    IsD0.bdAll (n := 7) 2 <| (isD0_isFinSeqW.relabel ![3, 0, 2, 7]).imp <|
      IsD0.bdEx 4 ((isD0_isExt.relabel ![8, 1, 2, 0]).and (isD0_pair_mem.relabel ![7, 0, 6]))
  have hP : IsD0 6 (fun xs : Fin 6 → ZFSet.{u} ↦
      ∃ c s, xs 0 = pair c s ∧ (∀ z ∈ xs 1, z ∈ xs 2) ∧
        ∀ z ∈ xs 2, z ∈ xs 1 ↔
          ∀ n ∈ xs 3, IsFinSeqW (xs 3) n (xs 2) s →
            ∃ s' ∈ xs 4, IsExt s n z s' ∧ pair c s' ∈ xs 5) :=
    IsD0.bdEx_eq_pair 0 <| (IsD0.bdAll 3 (IsD0.of_mem 0 5)).and <|
      IsD0.bdAll 4 ((IsD0.of_mem 0 4).iff (hCell.relabel ![0, 5, 6, 7, 8, 1, 2]))
  have hCellSep : ∀ {c s : ZFSet.{u}}, c ∈ M → s ∈ M →
      u.sep (fun z ↦ ∀ n ∈ ZFSet.omega, IsFinSeqW ZFSet.omega n u s →
        ∃ s' ∈ finSeqs u, IsExt s n z s' ∧ pair c s' ∈ satAll u) ∈ M := fun {c s} hcM hsM ↦
    hCell.sep_mem_of_comprehension hM.isTransitiveClass hM.satisfiesComprehension hu
      ![⟨u, hu⟩, ⟨ZFSet.omega, hw⟩, ⟨finSeqs u, hQ⟩, ⟨satAll u, hSA⟩, ⟨c, hcM⟩, ⟨s, hsM⟩]
  have hDom : prod formAll (finSeqs u) ∈ M := hM.isRudimentaryClosed.prod_mem hFA hQ
  obtain ⟨S, hSM, hS⟩ := hP.replacement_mem hM hDom
      ![⟨u, hu⟩, ⟨ZFSet.omega, hw⟩, ⟨finSeqs u, hQ⟩, ⟨satAll u, hSA⟩] fun p hp ↦ by
    obtain ⟨c, hc, s, hs, rfl⟩ := mem_prod.mp hp
    have hcM := hM.isTransitiveClass.mem_of_mem hFA hc
    have hsM := hM.isTransitiveClass.mem_of_mem hQ hs
    let y := u.sep (fun z ↦ ∀ n ∈ ZFSet.omega, IsFinSeqW ZFSet.omega n u s →
      ∃ s' ∈ finSeqs u, IsExt s n z s' ∧ pair c s' ∈ satAll u)
    refine ⟨y, ⟨hCellSep hcM hsM, c, s, rfl, fun z hz ↦ by
        change z ∈ y at hz; exact (mem_sep.mp hz).1, fun z hz ↦ ?_⟩, ?_⟩
    · change z ∈ y ↔ ∀ n ∈ ZFSet.omega, IsFinSeqW ZFSet.omega n u s →
        ∃ s' ∈ finSeqs u, IsExt s n z s' ∧ pair c s' ∈ satAll u
      exact ⟨fun h ↦ (mem_sep.mp h).2, fun h ↦ mem_sep.mpr ⟨hz, h⟩⟩
    · rintro y' ⟨_, c', s', hEq, hsub, hiff⟩
      change pair c s = pair c' s' at hEq
      change ∀ z ∈ y', z ∈ u at hsub
      change ∀ z ∈ u, z ∈ y' ↔ ∀ n ∈ ZFSet.omega, IsFinSeqW ZFSet.omega n u s' →
        ∃ s'' ∈ finSeqs u, IsExt s' n z s'' ∧ pair c' s'' ∈ satAll u at hiff
      obtain ⟨rfl, rfl⟩ := pair_injective hEq
      ext z
      by_cases hzu : z ∈ u
      · rw [hiff z hzu]; exact ⟨fun h ↦ mem_sep.mpr ⟨hzu, h⟩, fun h ↦ (mem_sep.mp h).2⟩
      · exact iff_of_false (fun h ↦ hzu (hsub z h)) (fun h ↦ hzu (mem_sep.mp h).1)
  have hEq : definablePowerset u = S := by
    ext y; rw [mem_definablePowerset_iff_satAll, hS]
    constructor
    · rintro ⟨hsub, c, hc, s, hs, hdef⟩
      obtain ⟨m, xs, rfl⟩ := mem_finSeqs_iff.mp hs
      have hYeq : y = u.sep (fun z ↦ ∀ n ∈ ZFSet.omega,
          IsFinSeqW ZFSet.omega n u (encodeTuple xs) →
          ∃ s' ∈ finSeqs u, IsExt (encodeTuple xs) n z s' ∧ pair c s' ∈ satAll u) := by
        ext z; rw [mem_sep]
        constructor
        · intro hzy
          exact ⟨hsub hzy, fun n hn hfin ↦
            (hdef n hn (isFinSeqW_omega_iff.mp hfin) z (hsub hzy)).mp hzy⟩
        · rintro ⟨hzu, hall⟩
          exact (hdef (natZF m) (natZF_mem_omega m) (isFinSeq_encodeTuple xs) z hzu).mpr
            (hall (natZF m) (natZF_mem_omega m) (isFinSeqW_omega_iff.mpr (isFinSeq_encodeTuple xs)))
      have hyM : y ∈ M := hYeq ▸ hCellSep (hM.isTransitiveClass.mem_of_mem hFA hc)
        (hM.isTransitiveClass.mem_of_mem hQ hs)
      refine ⟨hyM, pair c (encodeTuple xs), pair_mem_prod.mpr ⟨hc, hs⟩,
        c, encodeTuple xs, rfl, hsub, fun z hz ↦ ?_⟩
      change z ∈ y ↔ ∀ n ∈ ZFSet.omega, IsFinSeqW ZFSet.omega n u (encodeTuple xs) →
        ∃ s' ∈ finSeqs u, IsExt (encodeTuple xs) n z s' ∧ pair c s' ∈ satAll u
      constructor
      · intro hzy; rw [hYeq] at hzy; exact (mem_sep.mp hzy).2
      · intro hall; rw [hYeq]; exact mem_sep.mpr ⟨hz, hall⟩
    · rintro ⟨_, p, hp, c, s, hpeq, hsub, hiff⟩
      change p = pair c s at hpeq
      change ∀ z ∈ y, z ∈ u at hsub
      change ∀ z ∈ u, z ∈ y ↔ ∀ n ∈ ZFSet.omega, IsFinSeqW ZFSet.omega n u s →
        ∃ s' ∈ finSeqs u, IsExt s n z s' ∧ pair c s' ∈ satAll u at hiff
      rw [hpeq] at hp
      obtain ⟨hc, hs⟩ := pair_mem_prod.mp hp
      obtain ⟨m, xs, rfl⟩ := mem_finSeqs_iff.mp hs
      refine ⟨hsub, c, hc, encodeTuple xs, hs, fun n _ hfin z hz ↦ ?_⟩
      have hn : n = natZF m := isFinSeq_length_unique hfin (isFinSeq_encodeTuple xs)
      subst hn
      rw [hiff z hz]
      exact ⟨fun hall ↦ hall (natZF m) (natZF_mem_omega m)
          (isFinSeqW_omega_iff.mpr (isFinSeq_encodeTuple xs)),
        fun hex n' _ hfin' ↦ by
          have := isFinSeq_length_unique (isFinSeqW_omega_iff.mp hfin') (isFinSeq_encodeTuple xs)
          exact this ▸ hex⟩
  exact hEq ▸ hSM

/-! ### 3. Inner-Model Closure of `constructible α` and Pillar C1 ($L = J$) -/

private def IsSatFull (u w Q FS e T : ZFSet.{u}) : Prop :=
  e = ∅ ∧
  (∀ p ∈ T, ∃ k S, p = pair k S ∧ k ∈ w) ∧
  (∀ k ∈ w, ∃ j S, pair j S ∈ T ∧ j = k) ∧
  (∀ k S₁, pair k S₁ ∈ T → ∀ k' S₂, pair k' S₂ ∈ T → k = k' → S₁ = S₂) ∧
  (∀ k S, pair k S ∈ T → k = e → ∀ k0 A, pair k0 A ∈ FS → k0 = e → IsSatStep u w Q A e S) ∧
  (∀ k S, pair k S ∈ T →
    ∀ k' S', pair k' S' ∈ T → k' = insert k k →
      ∀ kA A', pair kA A' ∈ FS → kA = k' → IsSatStep u w Q A' S S')

private lemma isD0_isSatFull :
    IsD0 6 (fun xs : Fin 6 → ZFSet.{u} ↦
      IsSatFull (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5)) := by
  have h0 := isD0_eq_empty.relabel (n := 6) ![4]
  have h1 := IsD0.bdAll (n := 6) 5 <| IsD0.bdEx_eq_pair 0 (IsD0.of_mem 0 4)
  have h2 := IsD0.bdAll (n := 6) 1 <| IsD0.bdEx_pair_mem 6 (IsD0.of_eq 0 2)
  have h3 := IsD0.bdAll_pair_mem (n := 6) 5 <| IsD0.bdAll_pair_mem 7 <|
    (IsD0.of_eq 2 0).imp (IsD0.of_eq 3 1)
  have h4 := IsD0.bdAll_pair_mem (n := 6) 5 <|
    (IsD0.of_eq 0 6).imp <| IsD0.bdAll_pair_mem 5 <|
      (IsD0.of_eq 0 8).imp (isD0_isSatStep.relabel ![4, 5, 6, 1, 8, 3])
  have h5 := IsD0.bdAll_pair_mem (n := 6) 5 <|
    IsD0.bdAll_pair_mem 7 <| (isD0_eq_insert.relabel ![0, 2, 2]).imp <|
      IsD0.bdAll_pair_mem 7 <| (IsD0.of_eq 0 2).imp (isD0_isSatStep.relabel ![6, 7, 8, 1, 5, 3])
  exact h0.and (h1.and (h2.and (h3.and (h4.and h5))))

private lemma isSatFull_iff {u T : ZFSet.{u}} :
    IsSatFull u ZFSet.omega (finSeqs u) formSeq ∅ T ↔ T = satTable u := by
  have h0eq : natZF.{u} 0 = ∅ := by rw [natZF_def, Nat.cast_zero, Ordinal.toZFSet_zero]
  constructor
  · rintro ⟨_, hdom, htot, hfun, hzero, hsucc⟩
    have hval : ∀ h : ℕ, pair (natZF h) (satStage u h) ∈ T := by
      intro h
      induction h with
      | zero =>
        obtain ⟨j, S, hp, rfl⟩ := htot (natZF 0) (natZF_mem_omega 0)
        have hFS0 : pair (natZF 0) (formStage 0) ∈ formSeq := mem_formSeq_iff.mpr ⟨0, rfl⟩
        exact (isSatStep_zero_iff.mp (hzero _ S hp h0eq _ _ hFS0 h0eq)) ▸ hp
      | succ h ih =>
        obtain ⟨j, S', hp', rfl⟩ := htot (natZF (h + 1)) (natZF_mem_omega (h + 1))
        have hFS : pair (natZF (h + 1)) (formStage (h + 1)) ∈ formSeq :=
          mem_formSeq_iff.mpr ⟨h + 1, rfl⟩
        exact (isSatStep_succ_iff.mp (hsucc _ _ ih _ _ hp' (natZF_succ h) _ _ hFS rfl)) ▸ hp'
    ext p; rw [mem_satTable_iff]
    constructor
    · intro hp
      obtain ⟨j, S, rfl, hj⟩ := hdom p hp
      obtain ⟨h, rfl⟩ := mem_omega_iff_natZF.mp hj
      exact ⟨h, congrArg (pair (natZF h)) (hfun _ S hp _ _ (hval h) rfl)⟩
    · rintro ⟨h, rfl⟩; exact hval h
  · rintro rfl
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨h, rfl⟩ := mem_satTable_iff.mp hp
      exact ⟨natZF h, satStage u h, rfl, natZF_mem_omega h⟩
    · intro k hk
      obtain ⟨h, rfl⟩ := mem_omega_iff_natZF.mp hk
      exact ⟨natZF h, satStage u h, mem_satTable_iff.mpr ⟨h, rfl⟩, rfl⟩
    · intro k₁ S₁ hp₁ k₂ S₂ hp₂ heq
      obtain ⟨h₁, h1⟩ := mem_satTable_iff.mp hp₁
      obtain ⟨h₂, h2⟩ := mem_satTable_iff.mp hp₂
      obtain ⟨rfl, rfl⟩ := pair_injective h1
      obtain ⟨rfl, rfl⟩ := pair_injective h2
      rw [natZF_injective heq]
    · intro k S hp hk k0 A hFS hk0
      obtain ⟨h, h1⟩ := mem_satTable_iff.mp hp
      obtain ⟨rfl, rfl⟩ := pair_injective h1
      obtain ⟨h0, h2⟩ := mem_formSeq_iff.mp hFS
      obtain ⟨rfl, rfl⟩ := pair_injective h2
      have hh : h = 0 := natZF_injective (hk.trans h0eq.symm)
      have hh0 : h0 = 0 := natZF_injective (hk0.trans h0eq.symm)
      subst hh; subst hh0; exact isSatStep_zero_iff.mpr rfl
    · intro k S hp k' S' hp' hkk' kA A' hFS hkA
      obtain ⟨h, h1⟩ := mem_satTable_iff.mp hp
      obtain ⟨rfl, rfl⟩ := pair_injective h1
      obtain ⟨h', h2⟩ := mem_satTable_iff.mp hp'
      obtain ⟨rfl, rfl⟩ := pair_injective h2
      obtain ⟨hA, h3⟩ := mem_formSeq_iff.mp hFS
      obtain ⟨rfl, rfl⟩ := pair_injective h3
      have hh' : h' = h + 1 := natZF_injective (hkk'.trans (natZF_succ h).symm)
      have hhA : hA = h' := natZF_injective hkA
      subst hhA; subst hh'; exact isSatStep_succ_iff.mpr rfl

private def IsDefStep (w FA u₀ Q₀ T₀ u : ZFSet.{u}) : Prop :=
  (∀ y ∈ u, (∀ z ∈ y, z ∈ u₀) ∧
    ∃ c ∈ FA, ∃ s ∈ Q₀, ∀ z ∈ u₀, z ∈ y ↔
      ∀ n ∈ w, IsFinSeqW w n u₀ s →
        ∃ s' ∈ Q₀, IsExt s n z s' ∧ ∃ h S, pair h S ∈ T₀ ∧ pair c s' ∈ S) ∧
  (∀ c ∈ FA, ∀ s ∈ Q₀, ∃ y ∈ u, ∀ z ∈ u₀, z ∈ y ↔
    ∀ n ∈ w, IsFinSeqW w n u₀ s →
      ∃ s' ∈ Q₀, IsExt s n z s' ∧ ∃ h S, pair h S ∈ T₀ ∧ pair c s' ∈ S)

private lemma isD0_isDefStep :
    IsD0 6 (fun xs : Fin 6 → ZFSet.{u} ↦
      IsDefStep (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5)) := by
  have hMatch : IsD0 8 (fun xs : Fin 8 → ZFSet.{u} ↦
      ∀ z ∈ xs 2, z ∈ xs 7 ↔
        ∀ n ∈ xs 0, IsFinSeqW (xs 0) n (xs 2) (xs 6) →
          ∃ s' ∈ xs 3, IsExt (xs 6) n z s' ∧
            ∃ h S, pair h S ∈ xs 4 ∧ pair (xs 5) s' ∈ S) :=
    IsD0.bdAll (n := 8) 2 <| (IsD0.of_mem 0 8).iff <|
      IsD0.bdAll 1 <| (isD0_isFinSeqW.relabel ![2, 0, 4, 8]).imp <|
        IsD0.bdEx 5 <| (isD0_isExt.relabel ![9, 1, 2, 0]).and <|
          IsD0.bdEx_pair_mem 7 (isD0_pair_mem.relabel ![10, 2, 1])
  have h1 := IsD0.bdAll (n := 6) 5 <|
    (IsD0.bdAll 0 (IsD0.of_mem 0 4)).and <|
    IsD0.bdEx 2 <| IsD0.bdEx 5 (hMatch.relabel ![3, 4, 5, 6, 7, 1, 0, 2])
  have h2 := IsD0.bdAll (n := 6) 1 <| IsD0.bdAll (n := 7) 4 <|
    IsD0.bdEx 7 (hMatch.relabel ![3, 4, 5, 6, 7, 2, 1, 0])
  exact h1.and h2

private lemma isDefStep_iff {u₀ u : ZFSet.{u}} :
    IsDefStep ZFSet.omega formAll u₀ (finSeqs u₀) (satTable u₀) u ↔
      u = definablePowerset u₀ := by
  have hSA : ∀ c s', (∃ h S, pair h S ∈ satTable u₀ ∧ pair c s' ∈ S) ↔
      pair c s' ∈ satAll u₀ := fun c s' ↦ by
    rw [mem_satAll_iff]
    constructor
    · rintro ⟨h, S, hp, hmem⟩
      obtain ⟨k, hEq⟩ := mem_satTable_iff.mp hp
      obtain ⟨_, rfl⟩ := pair_injective hEq
      exact ⟨k, hmem⟩
    · rintro ⟨k, hmem⟩
      exact ⟨natZF k, satStage u₀ k, mem_satTable_iff.mpr ⟨k, rfl⟩, hmem⟩
  constructor
  · rintro ⟨hsub, hinc⟩
    ext y; rw [mem_definablePowerset_iff_satAll]
    constructor
    · intro hy
      obtain ⟨hyu, c, hc, s, hs, hiff⟩ := hsub y hy
      obtain ⟨m, xs, rfl⟩ := mem_finSeqs_iff.mp hs
      refine ⟨hyu, c, hc, encodeTuple xs, hs, fun n _ hfin z hz ↦ ?_⟩
      have hn : n = natZF m := isFinSeq_length_unique hfin (isFinSeq_encodeTuple xs)
      subst hn
      rw [hiff z hz]
      constructor
      · intro hall
        obtain ⟨s', hs', hext, hmem⟩ :=
          hall (natZF m) (natZF_mem_omega m) (isFinSeqW_omega_iff.mpr (isFinSeq_encodeTuple xs))
        exact ⟨s', hs', hext, (hSA c s').mp hmem⟩
      · rintro ⟨s', hs', hext, hmem⟩ n' _ hfin'
        have hn' : n' = natZF m :=
          isFinSeq_length_unique (isFinSeqW_omega_iff.mp hfin') (isFinSeq_encodeTuple xs)
        exact hn' ▸ ⟨s', hs', hext, (hSA c s').mpr hmem⟩
    · rintro ⟨hyu, c, hc, s, hs, hdef⟩
      obtain ⟨m, xs, rfl⟩ := mem_finSeqs_iff.mp hs
      obtain ⟨y', hy'u, hiff'⟩ := hinc c hc (encodeTuple xs) hs
      have hy'sub : y' ⊆ u₀ := (hsub y' hy'u).1
      have hEq : y' = y := by
        ext z
        by_cases hz : z ∈ u₀
        · rw [hiff' z hz]
          constructor
          · intro hall
            obtain ⟨s', hs', hext, hmem⟩ :=
              hall (natZF m) (natZF_mem_omega m)
                (isFinSeqW_omega_iff.mpr (isFinSeq_encodeTuple xs))
            exact (hdef (natZF m) (natZF_mem_omega m) (isFinSeq_encodeTuple xs) z hz).mpr
              ⟨s', hs', hext, (hSA c s').mp hmem⟩
          · intro hzy n hn hfin
            obtain ⟨s', hs', hext, hmem⟩ :=
              (hdef n hn (isFinSeqW_omega_iff.mp hfin) z hz).mp hzy
            exact ⟨s', hs', hext, (hSA c s').mpr hmem⟩
        · exact iff_of_false (fun h ↦ hz (hy'sub h)) (fun h ↦ hz (hyu h))
      exact hEq ▸ hy'u
  · rintro rfl
    refine ⟨fun y hy ↦ ?_, fun c hc s hs ↦ ?_⟩
    · obtain ⟨hyu, c, hc, s, hs, hdef⟩ := mem_definablePowerset_iff_satAll.mp hy
      obtain ⟨m, xs, rfl⟩ := mem_finSeqs_iff.mp hs
      refine ⟨hyu, c, hc, encodeTuple xs, hs, fun z hz ↦ ?_⟩
      constructor
      · intro hzy n hn hfin
        obtain ⟨s', hs', hext, hmem⟩ := (hdef n hn (isFinSeqW_omega_iff.mp hfin) z hz).mp hzy
        exact ⟨s', hs', hext, (hSA c s').mpr hmem⟩
      · intro hall
        obtain ⟨s', hs', hext, hmem⟩ :=
          hall (natZF m) (natZF_mem_omega m) (isFinSeqW_omega_iff.mpr (isFinSeq_encodeTuple xs))
        exact (hdef (natZF m) (natZF_mem_omega m) (isFinSeq_encodeTuple xs) z hz).mpr
          ⟨s', hs', hext, (hSA c s').mp hmem⟩
    · obtain ⟨m, xs, rfl⟩ := mem_finSeqs_iff.mp hs
      let y := u₀.sep (fun z ↦ ∃ s' ∈ finSeqs u₀,
        IsExt (encodeTuple xs) (natZF m) z s' ∧ pair c s' ∈ satAll u₀)
      have hy : y ∈ definablePowerset u₀ := by
        refine mem_definablePowerset_iff_satAll.mpr ⟨fun z hz ↦ (mem_sep.mp hz).1,
          c, hc, encodeTuple xs, hs, fun n _ hfin z hz ↦ ?_⟩
        have hn : n = natZF m := isFinSeq_length_unique hfin (isFinSeq_encodeTuple xs)
        subst hn; simp only [y, mem_sep, hz, true_and]
      refine ⟨y, hy, fun z hz ↦ ?_⟩
      simp only [y, mem_sep, hz, true_and]
      constructor
      · rintro ⟨s', hs', hext, hmem⟩ n _ hfin
        have hn : n = natZF m :=
          isFinSeq_length_unique (isFinSeqW_omega_iff.mp hfin) (isFinSeq_encodeTuple xs)
        exact hn ▸ ⟨s', hs', hext, (hSA c s').mpr hmem⟩
      · intro hall
        obtain ⟨s', hs', hext, hmem⟩ :=
          hall (natZF m) (natZF_mem_omega m) (isFinSeqW_omega_iff.mpr (isFinSeq_encodeTuple xs))
        exact ⟨s', hs', hext, (hSA c s').mp hmem⟩

private noncomputable def lFullSeq (α : Ordinal.{u}) : ZFSet.{u} :=
  ⋃ ξ : Set.Iic α,
    ({pair ξ.val.toZFSet (pair (constructible ξ.val)
      (pair (finSeqs (constructible ξ.val)) (satTable (constructible ξ.val))))} : ZFSet.{u})

private lemma mem_lFullSeq_iff {α : Ordinal.{u}} {p : ZFSet.{u}} :
    p ∈ lFullSeq α ↔ ∃ ξ : Ordinal.{u}, ξ ≤ α ∧
      p = pair ξ.toZFSet (pair (constructible ξ)
        (pair (finSeqs (constructible ξ)) (satTable (constructible ξ)))) := by
  simp only [lFullSeq, mem_iUnion, mem_singleton]
  exact ⟨fun ⟨ξ, h⟩ ↦ ⟨ξ.val, ξ.property, h⟩, fun ⟨ξ, hξ, h⟩ ↦ ⟨⟨ξ, hξ⟩, h⟩⟩

private def IsLFullSeq (w FS FA e α F : ZFSet.{u}) : Prop :=
  e = ∅ ∧ α.IsOrdinal ∧
  (∀ p ∈ F, ∃ ξ v, p = pair ξ v ∧ (ξ ∈ α ∨ ξ = α)) ∧
  (∀ ξ ∈ insert α α, ∃ j v, pair j v ∈ F ∧ j = ξ) ∧
  (∀ ξ v₁, pair ξ v₁ ∈ F → ∀ ξ' v₂, pair ξ' v₂ ∈ F → ξ = ξ' → v₁ = v₂) ∧
  (∀ ξ v, pair ξ v ∈ F →
    ∃ u r, v = pair u r ∧ ∃ Q T, r = pair Q T ∧
      IsFinSeqs u w Q ∧ IsSatFull u w Q FS e T) ∧
  (∀ ξ v, pair ξ v ∈ F → ξ = e → ∀ u r, v = pair u r → u = e) ∧
  (∀ ξ v, pair ξ v ∈ F → ∀ η ∈ ξ, ξ = insert η η →
    ∀ u r, v = pair u r →
      ∀ η' v₀, pair η' v₀ ∈ F → η' = η →
        ∀ u₀ r₀, v₀ = pair u₀ r₀ → ∀ Q₀ T₀, r₀ = pair Q₀ T₀ →
          IsDefStep w FA u₀ Q₀ T₀ u) ∧
  (∀ ξ v, pair ξ v ∈ F → ξ ≠ e → (¬ ∃ η ∈ ξ, ξ = insert η η) →
    ∀ u r, v = pair u r →
      (∀ z ∈ u, ∃ η ∈ ξ, ∃ η' v', pair η' v' ∈ F ∧ η' = η ∧
        ∃ u' r', v' = pair u' r' ∧ z ∈ u') ∧
      (∀ η ∈ ξ, ∀ η' v', pair η' v' ∈ F → η' = η →
        ∀ u' r', v' = pair u' r' → ∀ z ∈ u', z ∈ u))

private lemma isD0_isLFullSeq :
    IsD0 6 (fun xs : Fin 6 → ZFSet.{u} ↦
      IsLFullSeq (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5)) := by
  have h0 := isD0_eq_empty.relabel (n := 6) ![3]
  have h1 := isD0_isOrdinal.relabel (n := 6) ![4]
  have h2 := IsD0.bdAll (n := 6) 5 <| IsD0.bdEx_eq_pair 0 <|
    (IsD0.of_mem 0 7).or (IsD0.of_eq 0 7)
  have h3 := IsD0.bdAll_insert_self (n := 6) 4 <| IsD0.bdEx_pair_mem 6 (IsD0.of_eq 0 2)
  have h4 := IsD0.bdAll_pair_mem (n := 6) 5 <| IsD0.bdAll_pair_mem 7 <|
    (IsD0.of_eq 2 0).imp (IsD0.of_eq 3 1)
  have h5 := IsD0.bdAll_pair_mem (n := 6) 5 <| IsD0.bdEx_eq_pair 1 <| IsD0.bdEx_eq_pair 1 <|
    (isD0_isFinSeqs.relabel ![2, 6, 0]).and (isD0_isSatFull.relabel ![2, 6, 0, 7, 9, 1])
  have h6 := IsD0.bdAll_pair_mem (n := 6) 5 <|
    (IsD0.of_eq 0 5).imp <| IsD0.bdAll_eq_pair 1 (IsD0.of_eq 0 7)
  have h7 := IsD0.bdAll_pair_mem (n := 6) 5 <| IsD0.bdAll 0 <|
    (isD0_eq_insert.relabel ![1, 0, 0]).imp <| IsD0.bdAll_eq_pair 2 <|
      IsD0.bdAll_pair_mem 10 <| (IsD0.of_eq 0 4).imp <|
        IsD0.bdAll_eq_pair 1 <| IsD0.bdAll_eq_pair 1 <|
          isD0_isDefStep.relabel ![11, 13, 2, 0, 1, 6]
  have h8 := IsD0.bdAll_pair_mem (n := 6) 5 <|
    (IsD0.of_eq 0 5).not.imp <|
      (IsD0.bdEx 0 (isD0_eq_insert.relabel ![1, 0, 0])).not.imp <|
        IsD0.bdAll_eq_pair 1 <|
          (IsD0.bdAll 0 <| IsD0.bdEx 3 <| IsD0.bdEx_pair_mem 11 <|
            (IsD0.of_eq 0 2).and <| IsD0.bdEx_eq_pair 1 (IsD0.of_mem 5 0)).and <|
          (IsD0.bdAll 2 <| IsD0.bdAll_pair_mem 10 <| (IsD0.of_eq 0 2).imp <|
            IsD0.bdAll_eq_pair 1 <| IsD0.bdAll 0 (IsD0.of_mem 0 6))
  exact h0.and (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and h8)))))))

private lemma isLFullSeq_iff {α F : ZFSet.{u}} :
    IsLFullSeq ZFSet.omega formSeq formAll ∅ α F ↔
      ∃ o : Ordinal.{u}, α = o.toZFSet ∧ F = lFullSeq o := by
  constructor
  · rintro ⟨_, hord, hdom, htot, hfun, hqt, hzero, hsucc, hlim⟩
    obtain ⟨o, rfl⟩ := isOrdinal_exists_toZFSet hord
    refine ⟨o, rfl, ?_⟩
    have hval : ∀ ξ : Ordinal.{u}, ξ ≤ o →
        pair ξ.toZFSet (pair (constructible ξ)
          (pair (finSeqs (constructible ξ)) (satTable (constructible ξ)))) ∈ F := by
      intro ξ
      induction ξ using Ordinal.limitRecOn with
      | zero =>
        intro _
        have h0in : (0 : Ordinal.{u}).toZFSet ∈ insert o.toZFSet o.toZFSet := by
          rw [← toZFSet_add_one_eq_insert, Ordinal.toZFSet_mem_toZFSet_iff]
          exact Order.lt_succ_of_le zero_le
        obtain ⟨j, v, hp, rfl⟩ := htot (0 : Ordinal.{u}).toZFSet h0in
        obtain ⟨u, r, rfl, Q, T, rfl, hQ, hT⟩ := hqt _ _ hp
        have hu : u = ∅ := hzero _ _ hp Ordinal.toZFSet_zero _ _ rfl
        subst hu
        have hQeq := isFinSeqs_iff.mp hQ
        subst hQeq
        rw [isSatFull_iff.mp hT] at hp
        simpa only [constructible_zero] using hp
      | add_one η ih =>
        intro hle
        have hηp := ih (le_of_lt (lt_of_lt_of_le (Order.lt_succ η) hle))
        have hsin : (η + 1).toZFSet ∈ insert o.toZFSet o.toZFSet := by
          rw [← toZFSet_add_one_eq_insert, Ordinal.toZFSet_mem_toZFSet_iff]
          exact Order.lt_succ_of_le hle
        obtain ⟨j, v, hp, rfl⟩ := htot (η + 1).toZFSet hsin
        obtain ⟨u, r, rfl, Q, T, rfl, hQ, hT⟩ := hqt _ _ hp
        have hηin : η.toZFSet ∈ (η + 1).toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ η)
        have hu : u = constructible (η + 1) := by
          rw [constructible_add_one]
          exact isDefStep_iff.mp (hsucc _ _ hp _ hηin (toZFSet_add_one_eq_insert η)
            _ _ rfl _ _ hηp rfl _ _ rfl _ _ rfl)
        subst hu
        have hQeq := isFinSeqs_iff.mp hQ
        subst hQeq
        rw [isSatFull_iff.mp hT] at hp
        exact hp
      | limit l hl ih =>
        intro hle
        have hlin : l.toZFSet ∈ insert o.toZFSet o.toZFSet := by
          rw [← toZFSet_add_one_eq_insert, Ordinal.toZFSet_mem_toZFSet_iff]
          exact Order.lt_succ_of_le hle
        obtain ⟨j, v, hp, rfl⟩ := htot l.toZFSet hlin
        obtain ⟨u, r, rfl, Q, T, rfl, hQ, hT⟩ := hqt _ _ hp
        have hlne : l.toZFSet ≠ ∅ := fun h ↦ hl.ne_bot
          (Ordinal.toZFSet_injective (h.trans Ordinal.toZFSet_zero.symm))
        have hlns : ¬ ∃ η ∈ l.toZFSet, l.toZFSet = insert η η := by
          rintro ⟨η, hη, heq⟩
          obtain ⟨ζ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hη
          have hlEq : l = Order.succ ζ :=
            Ordinal.toZFSet_injective (heq.trans (toZFSet_add_one_eq_insert ζ).symm)
          exact Order.not_isSuccLimit_succ ζ (hlEq ▸ hl)
        obtain ⟨hsub, hsup⟩ := hlim _ _ hp hlne hlns _ _ rfl
        have hu : u = constructible l := by
          rw [constructible_of_isSuccLimit hl]
          ext z; rw [mem_iUnion]
          constructor
          · intro hz
            obtain ⟨η, hηl, η', v', hp', rfl, u', r', rfl, hzu'⟩ := hsub z hz
            obtain ⟨ζ, hζl, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hηl
            have hζp := ih ζ hζl (hζl.le.trans hle)
            have hvEq := hfun _ _ hp' _ _ hζp rfl
            obtain ⟨rfl, _⟩ := pair_injective hvEq
            exact ⟨⟨ζ, hζl⟩, hzu'⟩
          · rintro ⟨⟨ζ, hζl⟩, hz⟩
            have hζp := ih ζ hζl (hζl.le.trans hle)
            exact hsup ζ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hζl)
              _ _ hζp rfl _ _ rfl z hz
        subst hu
        have hQeq := isFinSeqs_iff.mp hQ
        subst hQeq
        rw [isSatFull_iff.mp hT] at hp
        exact hp
    ext p; rw [mem_lFullSeq_iff]
    constructor
    · intro hp
      obtain ⟨j, v, rfl, hj⟩ := hdom p hp
      have hj' : j ∈ insert o.toZFSet o.toZFSet := mem_insert_iff.mpr hj.symm
      rw [← toZFSet_add_one_eq_insert] at hj'
      obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj'
      have hle : ξ ≤ o := Order.le_of_lt_succ hξ
      exact ⟨ξ, hle, congrArg (pair ξ.toZFSet) (hfun _ v hp _ _ (hval ξ hle) rfl)⟩
    · rintro ⟨ξ, hle, rfl⟩; exact hval ξ hle
  · rintro ⟨o, rfl, rfl⟩
    refine ⟨rfl, isOrdinal_toZFSet o, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨ξ, hξ, rfl⟩ := mem_lFullSeq_iff.mp hp
      refine ⟨ξ.toZFSet, _, rfl, ?_⟩
      have hmem : ξ.toZFSet ∈ insert o.toZFSet o.toZFSet := by
        rw [← toZFSet_add_one_eq_insert, Ordinal.toZFSet_mem_toZFSet_iff]
        exact Order.lt_succ_of_le hξ
      exact (mem_insert_iff.mp hmem).symm
    · intro j hj
      rw [← toZFSet_add_one_eq_insert] at hj
      obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
      exact ⟨ξ.toZFSet, _, mem_lFullSeq_iff.mpr ⟨ξ, Order.le_of_lt_succ hξ, rfl⟩, rfl⟩
    · intro j₁ v₁ hp₁ j₂ v₂ hp₂ heq
      obtain ⟨ξ₁, _, h1⟩ := mem_lFullSeq_iff.mp hp₁
      obtain ⟨ξ₂, _, h2⟩ := mem_lFullSeq_iff.mp hp₂
      obtain ⟨rfl, rfl⟩ := pair_injective h1
      obtain ⟨rfl, rfl⟩ := pair_injective h2
      rw [Ordinal.toZFSet_injective heq]
    · intro j v hp
      obtain ⟨ξ, _, h1⟩ := mem_lFullSeq_iff.mp hp
      obtain ⟨rfl, rfl⟩ := pair_injective h1
      exact ⟨constructible ξ, _, rfl, finSeqs (constructible ξ), satTable (constructible ξ), rfl,
        isFinSeqs_iff.mpr rfl, isSatFull_iff.mpr rfl⟩
    · intro j v hp hj u r hv
      obtain ⟨ξ, _, h1⟩ := mem_lFullSeq_iff.mp hp
      obtain ⟨rfl, rfl⟩ := pair_injective h1
      obtain ⟨rfl, _⟩ := pair_injective hv
      have hξ : ξ = 0 := Ordinal.toZFSet_injective (hj.trans Ordinal.toZFSet_zero.symm)
      subst hξ; exact constructible_zero
    · intro j v hp η hη hjeq u r hv η' v₀ hp₀ hη' u₀ r₀ hv₀ Q₀ T₀ hr₀
      obtain ⟨ξ, _, h1⟩ := mem_lFullSeq_iff.mp hp
      obtain ⟨rfl, rfl⟩ := pair_injective h1
      obtain ⟨rfl, _⟩ := pair_injective hv
      obtain ⟨ζ, _, h2⟩ := mem_lFullSeq_iff.mp hp₀
      obtain ⟨rfl, rfl⟩ := pair_injective h2
      obtain ⟨rfl, rfl⟩ := pair_injective hv₀
      obtain ⟨rfl, rfl⟩ := pair_injective hr₀
      subst hη'
      have hξ : ξ = ζ + 1 :=
        Ordinal.toZFSet_injective (hjeq.trans (toZFSet_add_one_eq_insert ζ).symm)
      subst hξ; exact isDefStep_iff.mpr (constructible_add_one ζ)
    · intro j v hp hjne hjns u r hv
      obtain ⟨ξ, hξo, h1⟩ := mem_lFullSeq_iff.mp hp
      obtain ⟨rfl, rfl⟩ := pair_injective h1
      obtain ⟨rfl, _⟩ := pair_injective hv
      have hlim : IsSuccLimit ξ := by
        refine Ordinal.isSuccLimit_iff.mpr ⟨?_, Order.isSuccPrelimit_iff_succ_lt.mpr fun ζ hζ ↦ ?_⟩
        · rintro rfl; exact hjne Ordinal.toZFSet_zero
        · rcases lt_or_eq_of_le (Order.succ_le_of_lt hζ) with hlt | heq
          · exact hlt
          · exact (hjns ⟨ζ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hζ,
              heq ▸ (toZFSet_add_one_eq_insert ζ)⟩).elim
      rw [constructible_of_isSuccLimit hlim]
      constructor
      · intro z hz
        obtain ⟨⟨ζ, hζξ⟩, hzζ⟩ := mem_iUnion.mp hz
        exact ⟨ζ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hζξ, ζ.toZFSet, _,
          mem_lFullSeq_iff.mpr ⟨ζ, hζξ.le.trans hξo, rfl⟩, rfl, constructible ζ, _, rfl, hzζ⟩
      · intro η hη η' v' hp' hη' u' r' hv' z hzu'
        obtain ⟨ζ, hζξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hη
        obtain ⟨ζ', _, h2⟩ := mem_lFullSeq_iff.mp hp'
        obtain ⟨rfl, rfl⟩ := pair_injective h2
        obtain ⟨rfl, _⟩ := pair_injective hv'
        have hEq : ζ' = ζ := Ordinal.toZFSet_injective hη'
        exact mem_iUnion.mpr ⟨⟨ζ', hEq ▸ hζξ⟩, hzu'⟩

private lemma lFullSeq_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    (α : Ordinal.{u}) : lFullSeq α ∈ M ∧ constructible α ∈ M := by
  have hrc := hM.isRudimentaryClosed
  have hw := omega_mem_of_isInnerModel hM
  have hFS := formSeq_mem_of_isInnerModel hM
  have hFA := formAll_mem_of_isInnerModel hM
  have he := hrc.empty_mem
  induction α using Ordinal.limitRecOn with
  | zero =>
    have hL0 : constructible (0 : Ordinal.{u}) ∈ M := constructible_zero.symm ▸ he
    let entry0 : ZFSet.{u} := pair (0 : Ordinal.{u}).toZFSet
      (pair (constructible 0) (pair (finSeqs (constructible 0)) (satTable (constructible 0))))
    have hEq : lFullSeq (0 : Ordinal.{u}) = ({entry0} : ZFSet.{u}) := by
      ext p; simp only [mem_lFullSeq_iff, mem_singleton]
      exact ⟨fun ⟨ξ, hξ, hp⟩ ↦ by obtain rfl := nonpos_iff_eq_zero.mp hξ; exact hp,
        fun hp ↦ ⟨0, le_rfl, hp⟩⟩
    refine ⟨?_, hL0⟩
    rw [hEq]
    exact hrc.singleton_mem (hrc.pair_mem (hM.toZFSet_mem 0)
      (hrc.pair_mem hL0 (hrc.pair_mem (finSeqs_mem_of_isInnerModel hM hL0)
        (satTable_mem_of_isInnerModel hM hL0))))
  | add_one β ih =>
    have hL : constructible (β + 1) ∈ M :=
      constructible_add_one β ▸ definablePowerset_mem_of_isInnerModel hM ih.2
    let entryS : ZFSet.{u} := pair (β + 1).toZFSet
      (pair (constructible (β + 1)) (pair (finSeqs (constructible (β + 1)))
        (satTable (constructible (β + 1)))))
    have hEq : lFullSeq (β + 1) = lFullSeq β ∪ ({entryS} : ZFSet.{u}) := by
      ext p; simp only [mem_lFullSeq_iff, mem_union, mem_singleton]
      constructor
      · rintro ⟨ξ, hξ, rfl⟩
        rcases eq_or_lt_of_le hξ with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨ξ, Order.le_of_lt_succ hlt, rfl⟩
      · rintro (⟨ξ, hξ, rfl⟩ | rfl)
        · exact ⟨ξ, hξ.trans (Order.le_succ β), rfl⟩
        · exact ⟨β + 1, le_rfl, rfl⟩
    refine ⟨?_, hL⟩
    rw [hEq]
    exact hrc.union_mem ih.1 (hrc.singleton_mem (hrc.pair_mem (hM.toZFSet_mem (β + 1))
      (hrc.pair_mem hL (hrc.pair_mem (finSeqs_mem_of_isInnerModel hM hL)
        (satTable_mem_of_isInnerModel hM hL)))))
  | limit o ho ih =>
    have hP : IsD0 6 (fun xs : Fin 6 → ZFSet.{u} ↦
        IsLFullSeq (xs 2) (xs 3) (xs 4) (xs 5) (xs 0) (xs 1)) :=
      isD0_isLFullSeq.relabel ![2, 3, 4, 5, 0, 1]
    obtain ⟨S, hSM, hS⟩ := hP.replacement_mem hM (hM.toZFSet_mem o)
        ![⟨ZFSet.omega, hw⟩, ⟨formSeq, hFS⟩, ⟨formAll, hFA⟩, ⟨∅, he⟩] fun a ha ↦ by
      obtain ⟨ξ, hξo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      refine ⟨lFullSeq ξ, ⟨(ih ξ hξo).1, isLFullSeq_iff.mpr ⟨ξ, rfl, rfl⟩⟩, ?_⟩
      rintro F ⟨_, hF⟩
      change IsLFullSeq ZFSet.omega formSeq formAll ∅ ξ.toZFSet F at hF
      obtain ⟨ξ', hEq, hFeq⟩ := isLFullSeq_iff.mp hF
      rw [hFeq, Ordinal.toZFSet_injective hEq]
    let U : ZFSet.{u} := ⋃₀ S
    have hUM : U ∈ M := hrc.sUnion_mem hSM
    have hUmem : ∀ p, p ∈ U ↔ ∃ ξ < o,
        p = pair ξ.toZFSet (pair (constructible ξ)
          (pair (finSeqs (constructible ξ)) (satTable (constructible ξ)))) := fun p ↦ by
      simp only [U, mem_sUnion]
      constructor
      · rintro ⟨F, hFS, hpF⟩
        obtain ⟨_, a, ha, hF⟩ := (hS F).mp hFS
        change IsLFullSeq ZFSet.omega formSeq formAll ∅ a F at hF
        obtain ⟨η, hηo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
        obtain ⟨η', hEq, hFeq⟩ := isLFullSeq_iff.mp hF
        rw [hFeq] at hpF
        obtain ⟨ξ, hξη', rfl⟩ := mem_lFullSeq_iff.mp hpF
        have hηEq : η = η' := Ordinal.toZFSet_injective hEq
        exact ⟨ξ, hξη'.trans_lt (hηEq ▸ hηo), rfl⟩
      · rintro ⟨ξ, hξo, rfl⟩
        exact ⟨lFullSeq ξ, (hS _).mpr ⟨(ih ξ hξo).1, ξ.toZFSet,
          Ordinal.toZFSet_mem_toZFSet_iff.mpr hξo, isLFullSeq_iff.mpr ⟨ξ, rfl, rfl⟩⟩,
          mem_lFullSeq_iff.mpr ⟨ξ, le_rfl, rfl⟩⟩
    have hLoEq : constructible o = ⋃₀ (zfDom (zfRan U)) := by
      rw [constructible_of_isSuccLimit ho]
      ext z; simp only [mem_iUnion, mem_sUnion, mem_zfDom_iff, mem_zfRan_iff, hUmem]
      constructor
      · rintro ⟨⟨ξ, hξo⟩, hz⟩
        exact ⟨constructible ξ, ⟨pair (finSeqs (constructible ξ)) (satTable (constructible ξ)),
          ξ.toZFSet, ξ, hξo, rfl⟩, hz⟩
      · rintro ⟨u, ⟨r, x, ξ, hξo, hp⟩, hz⟩
        obtain ⟨_, hv⟩ := pair_injective hp
        obtain ⟨rfl, _⟩ := pair_injective hv
        exact ⟨⟨ξ, hξo⟩, hz⟩
    have hLoM : constructible o ∈ M := hLoEq ▸ hrc.sUnion_mem
      (zfDom_mem_of_isInnerModel hM (zfRan_mem_of_isInnerModel hM hUM))
    let entryL : ZFSet.{u} := pair o.toZFSet (pair (constructible o)
      (pair (finSeqs (constructible o)) (satTable (constructible o))))
    have hEq : lFullSeq o = U ∪ ({entryL} : ZFSet.{u}) := by
      ext p; rw [mem_lFullSeq_iff, mem_union, mem_singleton, hUmem]
      constructor
      · rintro ⟨ξ, hξ, rfl⟩
        rcases eq_or_lt_of_le hξ with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨ξ, hlt, rfl⟩
      · rintro (⟨ξ, hlt, rfl⟩ | rfl)
        · exact ⟨ξ, hlt.le, rfl⟩
        · exact ⟨o, le_rfl, rfl⟩
    refine ⟨?_, hLoM⟩
    rw [hEq]
    exact hrc.union_mem hUM (hrc.singleton_mem (hrc.pair_mem (hM.toZFSet_mem o)
      (hrc.pair_mem hLoM (hrc.pair_mem (finSeqs_mem_of_isInnerModel hM hLoM)
        (satTable_mem_of_isInnerModel hM hLoM)))))

/-- Every inner model `M` contains every constructible stage `constructible α`. -/
theorem constructible_mem_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel)
    (α : Ordinal.{u}) : constructible α ∈ M :=
  (lFullSeq_mem_of_isInnerModel hM α).2

/-- Minimality of $L$: Gödel's constructible universe is contained in every inner model. -/
theorem constructibleClass_subset_of_isInnerModel {M : ZFClass.{u}} (hM : M.IsInnerModel) :
    constructibleClass.{u} ⊆ M := fun _ hx ↦ by
  obtain ⟨α, hα⟩ := mem_constructibleClass_iff.mp hx
  exact hM.isTransitiveClass.mem_of_mem (constructible_mem_of_isInnerModel hM α) hα

/-- **Pillar C1**: Gödel's constructible universe and Jensen's constructible hierarchy coincide:
$L = J$. -/
theorem constructibleClass_eq_jensenClass_aux : constructibleClass.{u} = jensenClass.{u} :=
  Set.Subset.antisymm
    (constructibleClass_subset_of_isInnerModel isInnerModel_jensenClass)
    (jensenClass_subset_of_isInnerModel isInnerModel_constructibleClass)

end ZFSet
