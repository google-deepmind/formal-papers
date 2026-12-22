module

public import PaperLib.SetTheory.IteratedProperForcing.CountableSupport.Basic
public import PaperLib.SetTheory.IteratedProperForcing.CountableSupport.Stage
public import PaperLib.SetTheory.IteratedProperForcing.TwoStep.Basic
public import PaperLib.SetTheory.IteratedProperForcing.TwoStep.ChainCondition
public import PaperLib.SetTheory.IteratedProperForcing.TwoStep.GenericFilter

import PaperLib.SetTheory.IteratedProperForcing.ShelahIteration

/-!
# Stage Properness Criteria, Two-Step Properness, and Shelah's Separation Poset

This module develops stage properness criteria for countable-support iterations, the Two-Step
Properness Theorem for `Forcing.TwoStep F` (`P * Q`), and Shelah's separating 2-stage countable-
support iteration poset `Forcing.SeparationPoset` (`Add(ℵ₁, ω₁, {0, 1})` followed by maximal-
antichain names in `{0, 1}^{<ω}`), which is simultaneously `[Nontrivial]`, `IsProper`, `¬ HasCCC`,
and `¬ IsOmegaClosed`.

## Main declarations

- `Forcing.CountableSupportIter.isProperStage_of_exists_lowerBound_nat`,
  `Forcing.CountableSupportIter.isProperStage_of_isBot_of_hasWinningProperStrategy`,
  `Forcing.CountableSupportIter.isProperStage_constIter_of_isBot_of_isOmegaClosed`: forced-`ω`-
  closed and least-stage properness criteria.
- `Forcing.CountableSupportIter.hasStageAntichainMixingAt_of_equiv_maxAntichainName`,
  `Forcing.CountableSupportIter.isProperStage_of_equiv_maxAntichainName`: stagewise antichain
  mixing and stage properness for maximal-antichain names in countable forcing preorders.
- `Forcing.FiberedForcing.FiberProperStrategy`,
  `Forcing.FiberedForcing.FiberProperStrategy.IsWinningFrom`,
  `Forcing.FiberedForcing.HasProperFiber`, `Forcing.MaxAntichainName.hasProperFiber`,
  `Forcing.FiberedForcing.twoStageIter`, `Forcing.FiberedForcing.toTwoStep`,
  `Forcing.FiberedForcing.isDenseEmbedding_toTwoStep`,
  `Forcing.FiberedForcing.isProper_twoStagePoset`, `Forcing.TwoStep.isReduct_inl_fst`,
  `Forcing.TwoStep.isCompleteEmbedding_inl`, `Forcing.TwoStep.isProper`: fiber properness
  strategies, 2-stage countable-support representation, dense embedding into `TwoStep F`, and the
  Two-Step Properness Theorem.
- `Forcing.AlephOneCohenBase`, `Forcing.SeparationFiber`, `Forcing.separationIter`,
  `Forcing.SeparationPoset`, `Forcing.hasProperFiber_separationFiber`,
  `Forcing.nontrivial_isProper_not_hasCCC_not_isOmegaClosed_separationPoset`,
  `Forcing.nontrivial_and_not_isProper_twoStageIter_levyCollapse_set_nat`: `[Nontrivial]`
  separation and negative witnesses.
-/

@[expose] public section

open scoped Cardinal Ordinal

universe u v

namespace Forcing

section StageCriteria

namespace CountableSupportIter

variable {α : Type u} [LinearOrder α] {Q : α → Type v} [∀ a, Top (Q a)]
  (I : CountableSupportIter α Q)

/-- Forced-`ω`-closed stage properness criterion: if stage `a : α` satisfies stagewise antichain
mixing and every sequence `(y_n)_{n ∈ ℕ}` in `Q a` with `y_{n+1} ≤_{a, ⊤} y_n` admits a lower bound
`yStar ≤_{a, ⊤} y_n` for all `n : ℕ`, then stage `a` is proper over `I.InitialLt a`. -/
theorem isProperStage_of_exists_lowerBound_nat {a : α} (hmix : I.HasStageAntichainMixingAt a)
    (hclosed : ∀ y : ℕ → Q a, (∀ n : ℕ, I.StageLeLt a ⊤ (y (n + 1)) (y n)) →
      ∃ yStar : Q a, ∀ n : ℕ, I.StageLeLt a ⊤ yStar (y n)) :
    I.IsProperStage a := fun x₀ ↦ by
  have hstep : ∀ (E : DenseOpenSet (I.InitialLe a)) (y : Q a),
      ∃ yNext : Q a, I.StageLeLt a ⊤ yNext y ∧
        ∀ s₀ : I.InitialLt a, ∃ s₁ ≤ s₀, I.upd s₁ yNext ∈ E.val := fun E y ↦ by
    let D : Set (I.InitialLt a) :=
      {s : I.InitialLt a | ∃ z : Q a, I.StageLeLt a s z y ∧ I.upd s z ∈ E.val}
    have hD_dense : IsDenseBelow (⊤ : I.InitialLt a) D := isDenseBelow_iff.mpr fun s₀ _ ↦ by
      obtain ⟨t, htu, htE⟩ := isDense_iff.mp E.property.1 (I.upd s₀ y)
      have hts₀ : t.val.truncLt a ≤ s₀ :=
        (CountableSupportPoset.truncLt_mono a (Subtype.coe_le_coe.mpr htu)).trans_eq
          (I.truncLt_upd s₀ y)
      have hty : I.StageLeLt a (t.val.truncLt a) (t.val a) y := by
        have h := Subtype.coe_le_coe.mpr htu a
        rwa [I.upd_apply_self] at h
      exact ⟨t.val.truncLt a, hts₀, t.val a, hty, by rwa [I.upd_truncLt_self t]⟩
    obtain ⟨M, hMD, hM_anti, hM_pre⟩ := hD_dense.exists_antichain_isPredenseBelow
    choose zWit hzWit_le hzWit_E using fun u : M ↦ hMD u.property
    obtain ⟨yNext, hyNext_le, hyNext_eq⟩ := hmix y M hM_anti zWit hzWit_le
    refine ⟨yNext, hyNext_le ⊤, fun s₀ ↦ ?_⟩
    obtain ⟨u, huM, hs₀u⟩ := isPredenseBelow_iff.mp hM_pre s₀ le_top
    obtain ⟨s₁, hs₁s₀, hs₁u⟩ := compat_iff.mp hs₀u
    have hupd_le : I.upd s₁ yNext ≤ I.upd u (zWit ⟨u, huM⟩) :=
      I.upd_le_upd hs₁u (I.stageLeLt_mono hs₁u (hyNext_eq ⟨u, huM⟩).1)
    exact ⟨s₁, hs₁s₀, E.property.2 hupd_le (hzWit_E ⟨u, huM⟩)⟩
  choose nextY hnextY_le hnextY_dense using hstep
  let runSeq : ∀ n : ℕ, (Fin (n + 1) → DenseOpenSet (I.InitialLe a)) → Q a :=
    Nat.rec (fun hist ↦ nextY (hist 0) x₀) fun m prev hist ↦
      nextY (hist (Fin.last (m + 1))) (prev (fun j ↦ hist j.castSucc))
  let σ : I.StageProperStrategy a :=
    { move := fun n hist k ↦
        if k.val = n then Set.CountableSubset.singleton (runSeq n hist) else ⊥ }
  refine ⟨σ, fun E ↦ ?_⟩
  let ySeq : ℕ → Q a := Nat.rec x₀ fun n yn ↦ nextY (E n) yn
  have hySeq_eq : ∀ n : ℕ, runSeq n (fun j : Fin (n + 1) ↦ E j.val) = ySeq (n + 1) := by
    intro n; induction n with
    | zero => rfl
    | succ m ihm =>
      change nextY (E (Fin.last (m + 1)).val) (runSeq m (fun j ↦ E j.castSucc.val)) = ySeq (m + 2)
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [ihm]
  have hySeq_step : ∀ n : ℕ, I.StageLeLt a ⊤ (ySeq (n + 1)) (ySeq n) :=
    fun n ↦ hnextY_le (E n) (ySeq n)
  obtain ⟨yStar, hyStar⟩ := hclosed ySeq hySeq_step
  refine ⟨yStar, hyStar 0, fun k t ht ↦ ?_⟩
  obtain ⟨s₁, hs₁, hs₁E⟩ := hnextY_dense (E k) (ySeq k) (t.val.truncLt a)
  let t' : I.InitialLe a := I.spliceLe s₁ t
  have ht't : t' ≤ t := Subtype.mk_le_mk.mpr (CountableSupportPoset.splice_le_right <| by
    rw [CountableSupportPoset.trunc_eq_self_of_initialLt s₁]
    exact Subtype.coe_le_coe.mpr hs₁)
  have ht'_b : I.StageLeLt a (t'.val.truncLt a) (t'.val a) (ySeq (k + 1)) := by
    rw [I.truncLt_spliceLe, I.spliceLe_apply_self]
    exact I.stageLeLt_trans (I.stageLeLt_mono hs₁ ht) (I.stageLeLt_mono le_top (hyStar (k + 1)))
  have hmem : ySeq (k + 1) ∈ ⋃ (n : ℕ) (hnk : k ≤ n),
      (σ.move n (fun j : Fin (n + 1) ↦ E j.val) ⟨k, Nat.lt_succ_of_le hnk⟩ : Set (Q a)) := by
    refine Set.mem_iUnion₂.mpr ⟨k, le_rfl, ?_⟩
    dsimp only [σ]
    rw [ite_eq_left rfl, hySeq_eq k]
    exact Set.CountableSubset.mem_singleton_iff.mpr rfl
  exact ⟨t', ht't, ySeq (k + 1), hmem, ht'_b, by rwa [I.truncLt_spliceLe]⟩


/-- At a least stage `IsBot a`, if `(Q a, ≤_{a, ⊤})` admits winning strategies in Shelah's game
from every `x₀ : Q a`, then stage `a` is proper over `I.InitialLt a`. -/
theorem isProperStage_of_isBot_of_hasWinningProperStrategy {a : α} (ha : IsBot a)
    (hwin : ∀ x₀ : Q a,
      @HasWinningProperStrategy (Q a) (I.stagePreorder a (⊤ : I.InitialLt a).toInitialSegCond) x₀) :
    I.IsProperStage a := by
  let instP₀ : Preorder (Q a) := I.stagePreorder a (⊤ : I.InitialLt a).toInitialSegCond
  have hsub : ∀ r : I.InitialLt a, r = ⊤ := fun r ↦
    Subtype.ext (CountableSupportPoset.ext fun d ↦ r.property d (ha d))
  have heq_le : ∀ {t₁ t₂ : I.InitialLe a}, t₁ ≤ t₂ ↔ I.StageLeLt a ⊤ (t₁.val a) (t₂.val a) := by
    intro t₁ t₂
    refine ⟨fun h ↦ ?_, fun h ↦ Subtype.mk_le_mk.mpr fun d ↦ ?_⟩
    · have ha_le := Subtype.coe_le_coe.mpr h a
      have hseg : t₁.val.truncLt a = ⊤ := hsub _
      rw [← CountableSupportPoset.toInitialSegCond_truncLt, hseg] at ha_le
      exact ha_le
    · rcases eq_or_lt_of_le (ha d) with rfl | hac
      · have hseg : t₁.val.truncLt a = ⊤ := hsub _
        rw [← CountableSupportPoset.toInitialSegCond_truncLt, hseg]
        exact h
      · rw [t₂.property d hac]; exact I.stageLe_top d _ _
  let toLe : Q a → I.InitialLe a := fun y ↦ I.upd ⊤ y
  let pullDO : DenseOpenSet (I.InitialLe a) → @DenseOpenSet (Q a) instP₀ := fun E ↦
    ⟨toLe ⁻¹' E.val,
      (@isDense_iff (Q a) instP₀ _).mpr fun y ↦ by
        obtain ⟨t', ht', ht'E⟩ := isDense_iff.mp E.property.1 (toLe y)
        have hy' : I.StageLeLt a ⊤ (t'.val a) y := by
          have h := heq_le.mp ht'; rwa [I.upd_apply_self] at h
        have ht'_eq : toLe (t'.val a) = t' := by
          change I.upd ⊤ (t'.val a) = t'
          rw [← hsub (t'.val.truncLt a), I.upd_truncLt_self t']
        exact ⟨t'.val a, hy', by change toLe (t'.val a) ∈ E.val; rwa [ht'_eq]⟩,
      fun y₁ y₂ hy hmem ↦ E.property.2 (heq_le.mpr (by
        rw [I.upd_apply_self, I.upd_apply_self]; exact hy)) hmem⟩
  intro x₀
  obtain ⟨σ, hσ⟩ := hwin x₀
  refine ⟨⟨fun n hist k ↦
      ⟨σ.move n (fun j ↦ pullDO (hist j)) k, σ.countable_move n _ k⟩⟩, fun E ↦ ?_⟩
  obtain ⟨yStar, hyStar_x₀, hyStar_win⟩ :=
    (@ProperStrategy.isWinningFrom_iff (Q a) instP₀ σ x₀).mp hσ (fun m ↦ pullDO (E m))
  refine ⟨yStar, hyStar_x₀, fun k t ht ↦ ?_⟩
  rw [hsub (t.val.truncLt a)] at ht
  obtain ⟨b, hbU, htb⟩ :=
    (@isPredenseBelow_iff (Q a) instP₀ yStar _).mp (hyStar_win k) (t.val a) ht
  obtain ⟨z, hzt, hzb⟩ := (@compat_iff (Q a) instP₀ _ _).mp htb
  obtain ⟨n, hkn, hb_move⟩ := Set.mem_iUnion₂.mp hbU
  have hb_E : I.upd ⊤ b ∈ (E k).val :=
    σ.move_subset n (fun j ↦ pullDO (E j.val)) ⟨k, Nat.lt_succ_of_le hkn⟩ hb_move
  let t' : I.InitialLe a := I.upd ⊤ z
  have ht't : t' ≤ t := heq_le.mpr (by rw [I.upd_apply_self]; exact hzt)
  have ht'b : I.StageLeLt a (t'.val.truncLt a) (t'.val a) b := by
    rw [hsub (t'.val.truncLt a), I.upd_apply_self]; exact hzb
  exact ⟨t', ht't, b, hbU, ht'b, by rwa [hsub (t'.val.truncLt a)]⟩

end CountableSupportIter

end StageCriteria

namespace CountableSupportIter

section MaxAntichainStage

variable {α : Type u} [LinearOrder α] {Q : α → Type v} [∀ a, Top (Q a)]
  (I : CountableSupportIter α Q)

/-- Stagewise antichain mixing for any stage `a : α` whose fiber preorders are represented as
maximal-antichain names `MaxAntichainName (I.InitialLt a) R ⊤` in a forcing preorder `(R, ≤, ⊤)`. -/
theorem hasStageAntichainMixingAt_of_equiv_maxAntichainName {a : α} {R : Type*} [Preorder R]
    [OrderTop R] (e : Q a ≃ MaxAntichainName (I.InitialLt a) R ⊤)
    (he_le : ∀ (r : I.InitialLt a) (y x : Q a),
      I.StageLeLt a r y x ↔
        (MaxAntichainName.fiberedForcing (I.InitialLt a) R).res (le_top : r ≤ ⊤) (e y) ≤
          (MaxAntichainName.fiberedForcing (I.InitialLt a) R).res (le_top : r ≤ ⊤) (e x)) :
    I.HasStageAntichainMixingAt a := by
  intro x A hanti y hy
  let F := MaxAntichainName.fiberedForcing (I.InitialLt a) R
  obtain ⟨z, hz_le, hz_eq⟩ := MaxAntichainName.hasAntichainMixing (I.InitialLt a) R ⊤ (e x)
    A (fun _ _ ↦ le_top) hanti (fun u ↦ F.res le_top (e (y u)))
    (fun u ↦ (he_le u.val (y u) x).mp (hy u))
  refine ⟨e.symm z, fun r ↦ ?_, fun u ↦ ?_⟩
  · rw [he_le, e.apply_symm_apply]
    exact (F.res le_top).monotone hz_le
  · rw [he_le, he_le, e.apply_symm_apply]
    exact hz_eq u

/-- Stage properness for any stage `a : α` represented as maximal-antichain names in a countable
forcing preorder `(R, ≤, ⊤)` (`[Countable R]`): playing the fixed countable family of constant
names `{const ⊤ c | c : R}` with `yStar = x₀` wins the fiber game. -/
theorem isProperStage_of_equiv_maxAntichainName {a : α} {R : Type*} [Preorder R] [OrderTop R]
    [Countable R] (e : Q a ≃ MaxAntichainName (I.InitialLt a) R ⊤)
    (he_le : ∀ (r : I.InitialLt a) (y x : Q a),
      I.StageLeLt a r y x ↔
        (MaxAntichainName.fiberedForcing (I.InitialLt a) R).res (le_top : r ≤ ⊤) (e y) ≤
          (MaxAntichainName.fiberedForcing (I.InitialLt a) R).res (le_top : r ≤ ⊤) (e x)) :
    I.IsProperStage a := fun x₀ ↦ by
  let F := MaxAntichainName.fiberedForcing (I.InitialLt a) R
  let constSet : Set.CountableSubset (Q a) :=
    ⟨Set.range fun c : R ↦ e.symm (MaxAntichainName.const ⊤ c), Set.countable_range _⟩
  refine ⟨⟨fun _ _ _ ↦ constSet⟩, fun E ↦ ⟨x₀, I.stageLeLt_refl a ⊤ x₀, fun k t _ ↦ ?_⟩⟩
  obtain ⟨t₁, ht₁t, ht₁E⟩ := isDense_iff.mp (E k).property.1 t
  obtain ⟨r, hr, c, hc⟩ :=
    MaxAntichainName.exists_const_eq_res (F.res (le_top : t₁.val.truncLt a ≤ ⊤) (e (t₁.val a)))
  have hres_r : F.res (le_top : r ≤ ⊤) (e (t₁.val a)) = MaxAntichainName.const r c := by
    rw [← F.res_trans hr le_top]; exact hc
  let b : Q a := e.symm (MaxAntichainName.const ⊤ c)
  have hres_b : F.res (le_top : r ≤ ⊤) (e b) = MaxAntichainName.const r c := by
    rw [e.apply_symm_apply, MaxAntichainName.res_const]
  let t' : I.InitialLe a := I.spliceLe r t₁
  have ht't₁ : t' ≤ t₁ := Subtype.mk_le_mk.mpr (CountableSupportPoset.splice_le_right <| by
    rw [CountableSupportPoset.trunc_eq_self_of_initialLt r]
    exact Subtype.coe_le_coe.mpr hr)
  have ht'_tr : t'.val.truncLt a = r := I.truncLt_spliceLe r t₁
  have ht'_b : I.StageLeLt a (t'.val.truncLt a) (t'.val a) b := by
    rw [ht'_tr, I.spliceLe_apply_self, he_le, hres_r, hres_b]
  have hb_t' : I.StageLeLt a (t'.val.truncLt a) b (t'.val a) := by
    rw [ht'_tr, I.spliceLe_apply_self, he_le, hres_b, hres_r]
  have hupd_le : I.upd (t'.val.truncLt a) b ≤ t₁ := by
    refine (I.upd_le_upd le_rfl hb_t').trans ?_
    rw [I.upd_truncLt_self t']
    exact ht't₁
  exact ⟨t', ht't₁.trans ht₁t, b,
    Set.mem_iUnion₂.mpr ⟨k, le_rfl, Set.mem_range_self c⟩,
    ht'_b, (E k).property.2 hupd_le ht₁E⟩

end MaxAntichainStage

end CountableSupportIter

section TwoStepProperness

namespace FiberedForcing

variable {P : Type u} [Preorder P] [OrderTop P] {Q : P → Type v}
  [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)] (F : FiberedForcing P Q)

/-- Bundled Player II fiber strategy for a two-step fibered forcing family `F : FiberedForcing P Q`,
assigning to each finite prefix of dense open subsets of `TwoStep F` countable subsets of `Q ⊤`. -/
structure FiberProperStrategy : Type (max u v) where
  /-- Countable subset `B_{n, k}(E_0, …, E_n) ∈ [Q ⊤]^{≤ω}` chosen at turn `n`. -/
  move : ∀ (n : ℕ), (Fin (n + 1) → DenseOpenSet (TwoStep F)) → Fin (n + 1) →
    Set.CountableSubset (Q ⊤)

/-- Two fiber properness strategies are equal iff their move assignments agree everywhere. -/
@[ext]
theorem FiberProperStrategy.ext {F : FiberedForcing P Q} {σ τ : F.FiberProperStrategy}
    (h : ∀ n hist k, σ.move n hist k = τ.move n hist k) : σ = τ := by
  cases σ; cases τ
  have hmove : _ = _ := funext fun n ↦ funext fun hist ↦ funext fun k ↦ h n hist k
  subst hmove; rfl

/-- Winning predicate for `σ : F.FiberProperStrategy` starting from `x₀ : Q ⊤`. -/
def FiberProperStrategy.IsWinningFrom {F : FiberedForcing P Q} (σ : F.FiberProperStrategy)
    (x₀ : Q ⊤) : Prop :=
  ∀ E : ℕ → DenseOpenSet (TwoStep F),
    ∃ yStar : Q ⊤, yStar ≤ x₀ ∧
      ∀ (k : ℕ) (t : TwoStep F), t.snd ≤ F.res le_top yStar →
        ∃ t' ≤ t, ∃ b ∈ ⋃ (n : ℕ) (hnk : k ≤ n),
          (σ.move n (fun j : Fin (n + 1) ↦ E j.val) ⟨k, Nat.lt_succ_of_le hnk⟩ : Set (Q ⊤)),
          t'.snd ≤ F.res le_top b ∧ (⟨t'.fst, F.res le_top b⟩ : TwoStep F) ∈ (E k).val

theorem FiberProperStrategy.isWinningFrom_def {F : FiberedForcing P Q} (σ : F.FiberProperStrategy)
    (x₀ : Q ⊤) :
    σ.IsWinningFrom x₀ =
      ∀ E : ℕ → DenseOpenSet (TwoStep F),
        ∃ yStar : Q ⊤, yStar ≤ x₀ ∧
          ∀ (k : ℕ) (t : TwoStep F), t.snd ≤ F.res le_top yStar →
            ∃ t' ≤ t, ∃ b ∈ ⋃ (n : ℕ) (hnk : k ≤ n),
              (σ.move n (fun j : Fin (n + 1) ↦ E j.val) ⟨k, Nat.lt_succ_of_le hnk⟩ : Set (Q ⊤)),
              t'.snd ≤ F.res le_top b ∧ (⟨t'.fst, F.res le_top b⟩ : TwoStep F) ∈ (E k).val := rfl

@[simp, grind =]
theorem FiberProperStrategy.isWinningFrom_iff {F : FiberedForcing P Q} {σ : F.FiberProperStrategy}
    {x₀ : Q ⊤} :
    σ.IsWinningFrom x₀ ↔
      ∀ E : ℕ → DenseOpenSet (TwoStep F),
        ∃ yStar : Q ⊤, yStar ≤ x₀ ∧
          ∀ (k : ℕ) (t : TwoStep F), t.snd ≤ F.res le_top yStar →
            ∃ t' ≤ t, ∃ b ∈ ⋃ (n : ℕ) (hnk : k ≤ n),
              (σ.move n (fun j : Fin (n + 1) ↦ E j.val) ⟨k, Nat.lt_succ_of_le hnk⟩ : Set (Q ⊤)),
              t'.snd ≤ F.res le_top b ∧ (⟨t'.fst, F.res le_top b⟩ : TwoStep F) ∈ (E k).val :=
  Iff.rfl

/-- Stage properness of `F : FiberedForcing P Q` over `P`: every `x₀ : Q ⊤` admits a winning
Player II fiber strategy `σ : F.FiberProperStrategy`. -/
def HasProperFiber : Prop :=
  ∀ x₀ : Q ⊤, ∃ σ : F.FiberProperStrategy, σ.IsWinningFrom x₀

theorem hasProperFiber_def :
    F.HasProperFiber = ∀ x₀ : Q ⊤, ∃ σ : F.FiberProperStrategy, σ.IsWinningFrom x₀ := rfl

@[simp, grind =]
theorem hasProperFiber_iff :
    F.HasProperFiber ↔ ∀ x₀ : Q ⊤, ∃ σ : F.FiberProperStrategy, σ.IsWinningFrom x₀ := Iff.rfl

/-- Coordinate family over `Bool` (`false < true`) with stage `false` equal to `P` and stage `true`
equal to `Q ⊤`. -/
abbrev TwoStageCoord (P : Type u) (Qtop : Type v) : Bool → Type (max u v)
  | false => ULift.{v} P
  | true => ULift.{u} Qtop

/-- Greatest-coordinate `Top` instance at each stage `b : Bool` of `TwoStageCoord P (Q ⊤)`. -/
instance instTopTwoStageCoord (b : Bool) : Top (TwoStageCoord P (Q ⊤) b) :=
  match b with
  | false => ⟨ULift.up ⊤⟩
  | true => ⟨ULift.up ⊤⟩

/-- Canonical two-stage countable-support iteration over `Bool` (`false < true`) associated with
`F : FiberedForcing P Q`. -/
def twoStageIter : CountableSupportIter Bool (TwoStageCoord P (Q ⊤)) where
  stagePreorder b r := match b, r with
    | false, _ => Preorder.lift ULift.down
    | true, r => Preorder.lift (fun y ↦ F.res (le_top : (r.val false).down ≤ ⊤) y.down)
  stage_le_top b r x := match b, r, x with
    | false, _, _ => le_top
    | true, r, x => by
      change F.res le_top x.down ≤ F.res le_top (⊤ : Q ⊤)
      rw [F.res_top]; exact le_top
  stage_le_mono {b r' r} hr {y x} hyx := match b, r', r, hr, y, x, hyx with
    | false, _, _, _, _, _, hyx => hyx
    | true, r', r, hr, y, x, hyx => by
      have hf : (r'.val false).down ≤ (r.val false).down := hr false Bool.false_lt_true
      change F.res le_top y.down ≤ F.res le_top x.down
      rw [← F.res_trans hf le_top y.down, ← F.res_trans hf le_top x.down]
      exact (F.res hf).monotone hyx

/-- Projection `CountableSupportPoset F.twoStageIter → TwoStep F` sending `c` to
`⟨(c false).down, F.res le_top (c true).down⟩`. -/
def toTwoStep (c : CountableSupportPoset F.twoStageIter) : TwoStep F :=
  ⟨(c false).down, F.res le_top (c true).down⟩

theorem toTwoStep_def (c : CountableSupportPoset F.twoStageIter) :
    F.toTwoStep c = ⟨(c false).down, F.res le_top (c true).down⟩ := rfl

@[simp, grind =]
theorem toTwoStep_fst (c : CountableSupportPoset F.twoStageIter) :
    (F.toTwoStep c).fst = (c false).down := rfl

@[simp, grind =]
theorem toTwoStep_snd (c : CountableSupportPoset F.twoStageIter) :
    (F.toTwoStep c).snd = F.res le_top (c true).down := rfl

/-- Two-stage condition constructor from `p : P` and `x : Q ⊤`. -/
def ofPair (p : P) (x : Q ⊤) : CountableSupportPoset F.twoStageIter where
  toCond :=
    { toFun := fun
        | false => ULift.up p
        | true => ULift.up x
      countable_support' := Set.to_countable _ }

@[simp]
theorem ofPair_false (p : P) (x : Q ⊤) : (F.ofPair p x false).down = p := rfl

@[simp]
theorem ofPair_true (p : P) (x : Q ⊤) : (F.ofPair p x true).down = x := rfl

/-- Order characterization `F.toTwoStep c' ≤ F.toTwoStep c ↔ c' ≤ c` on `F.twoStageIter`. -/
theorem toTwoStep_le_iff {c' c : CountableSupportPoset F.twoStageIter} :
    F.toTwoStep c' ≤ F.toTwoStep c ↔ c' ≤ c := by
  rw [TwoStep.le_iff, CountableSupportPoset.le_iff]
  refine ⟨fun ⟨hf, hs⟩ b ↦ ?_, fun h ↦ ?_⟩
  · cases b with
    | false => exact hf
    | true =>
      have htr : ((c'.toCond.truncSeg true).val false).down = (c' false).down := by
        rw [CountableSupportCond.coe_truncSeg,
          CountableSupportCond.trunc_apply_of_lt Bool.false_lt_true]
        rfl
      change F.res (le_top : ((c'.toCond.truncSeg true).val false).down ≤ ⊤) (c' true).down ≤
        F.res le_top (c true).down
      have hEq : ∀ (p₀ : P) (hp₀ : p₀ = (c' false).down),
          F.res (le_top : p₀ ≤ ⊤) (c' true).down ≤ F.res (le_top : p₀ ≤ ⊤) (c true).down := by
        rintro _ rfl
        calc F.res le_top (c' true).down ≤ F.res hf (F.res le_top (c true).down) := hs
          _ = F.res le_top (c true).down := F.res_trans hf le_top (c true).down
      exact hEq _ htr
  · have hf : (c' false).down ≤ (c false).down := h false
    refine ⟨hf, ?_⟩
    have ht := h true
    have htr : ((c'.toCond.truncSeg true).val false).down = (c' false).down := by
      rw [CountableSupportCond.coe_truncSeg,
        CountableSupportCond.trunc_apply_of_lt Bool.false_lt_true]
      rfl
    have hEq : ∀ (p₀ : P) (hp₀ : (c' false).down = p₀),
        (F.res (le_top : p₀ ≤ ⊤) (c' true).down ≤ F.res (le_top : p₀ ≤ ⊤) (c true).down) →
        F.res (le_top : (c' false).down ≤ ⊤) (c' true).down ≤
          F.res hf (F.res le_top (c true).down) := by
      rintro _ rfl hle
      rwa [F.res_trans hf le_top (c true).down]
    exact hEq _ htr.symm ht

/-- Under `F.HasAntichainMixing`, `F.toTwoStep` is a dense embedding from
`CountableSupportPoset F.twoStageIter` onto `TwoStep F`. -/
theorem isDenseEmbedding_toTwoStep (hmix : F.HasAntichainMixing) :
    IsDenseEmbedding F.toTwoStep := by
  refine ⟨fun _ _ h ↦ F.toTwoStep_le_iff.mpr h, fun c₁ c₂ hc ↦ ?_, isDense_iff.mpr fun q ↦ ?_⟩
  · obtain ⟨w, hw₁, hw₂⟩ := compat_iff.mp hc
    obtain ⟨z, -, hz_eq⟩ := hmix ⊤ ⊤ {w.fst} (fun _ _ ↦ le_top) (IsAntichain.singleton)
      (fun a ↦ (Set.mem_singleton_iff.mp a.property).symm ▸ w.snd) (fun _ ↦ by simp)
    have hzw : F.toTwoStep (F.ofPair w.fst z) ≤ w :=
      ⟨le_rfl, (hz_eq ⟨w.fst, rfl⟩).1.trans_eq (F.res_refl w.fst w.snd).symm⟩
    exact compat_iff.mpr ⟨F.ofPair w.fst z,
      F.toTwoStep_le_iff.mp (hzw.trans hw₁), F.toTwoStep_le_iff.mp (hzw.trans hw₂)⟩
  · obtain ⟨z, -, hz_eq⟩ := hmix ⊤ ⊤ {q.fst} (fun _ _ ↦ le_top) (IsAntichain.singleton)
      (fun a ↦ (Set.mem_singleton_iff.mp a.property).symm ▸ q.snd) (fun _ ↦ by simp)
    exact ⟨F.toTwoStep (F.ofPair q.fst z),
      ⟨le_rfl, (hz_eq ⟨q.fst, rfl⟩).1.trans_eq (F.res_refl q.fst q.snd).symm⟩,
      Set.mem_range_self _⟩

/-- `F.HasAntichainMixing` transfers to `F.twoStageIter.HasStageAntichainMixing`. -/
theorem hasStageAntichainMixing_twoStageIter (hmix : F.HasAntichainMixing) :
    F.twoStageIter.HasStageAntichainMixing := by
  rintro (⟨⟩ | ⟨⟩)
  · exact F.twoStageIter.hasStageAntichainMixingAt_of_isBot fun b ↦ Bool.false_le b
  · intro x A hanti y hy
    let eLt : P ≃o F.twoStageIter.InitialLt true :=
      { toFun := fun p ↦ ⟨F.ofPair p ⊤, fun c hc ↦ by
          cases c <;> [exact False.elim (not_lt_of_ge hc Bool.false_lt_true); rfl]⟩
        invFun := fun u ↦ (u.val false).down
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ Subtype.ext (CountableSupportPoset.ext fun b ↦ by
          cases b with
          | false => rfl
          | true => exact (u.property true le_rfl).symm)
        map_rel_iff' := ⟨fun h ↦ Subtype.coe_le_coe.mpr h false,
          fun h ↦ Subtype.mk_le_mk.mpr fun b ↦ by
            cases b <;> [exact h; exact F.twoStageIter.stageLe_top true _ _]⟩ }
    let AP : Set P := eLt ⁻¹' A
    have hAP_anti : IsAntichain Compat AP := by
      rw [isAntichain_compat_iff]
      intro p₁ hp₁ p₂ hp₂ hne ⟨r, hr₁, hr₂⟩
      exact isAntichain_compat_iff.mp hanti hp₁ hp₂ (fun h ↦ hne (eLt.injective h))
        (compat_iff.mpr ⟨eLt r, eLt.monotone hr₁, eLt.monotone hr₂⟩)
    obtain ⟨z, hz_le, hz_eq⟩ := hmix ⊤ x.down AP (fun _ _ ↦ le_top) hAP_anti
      (fun a ↦ F.res le_top (y ⟨eLt a.val, a.property⟩).down)
      (fun a ↦ hy ⟨eLt a.val, a.property⟩)
    refine ⟨ULift.up z, fun r ↦ ?_, fun u ↦ ?_⟩
    · change F.res le_top z ≤ F.res le_top x.down
      exact (F.res le_top).monotone hz_le
    · have hu_AP : eLt.symm u.val ∈ AP := by
        change eLt (eLt.symm u.val) ∈ A; rw [eLt.apply_symm_apply]; exact u.property
      have h := hz_eq ⟨eLt.symm u.val, hu_AP⟩
      have heu : (⟨eLt (eLt.symm u.val), hu_AP⟩ : A) = u := Subtype.ext (eLt.apply_symm_apply u.val)
      rw [heu] at h
      exact h

/-- `F.HasAntichainMixing` and `F.HasProperFiber` imply stage properness at stage `true` of
`F.twoStageIter` (independent of whether `P` itself is proper). -/
theorem isProperStage_twoStageIter_true (hmix : F.HasAntichainMixing)
    (hfiber : F.HasProperFiber) : F.twoStageIter.IsProperStage true := by
  intro x₀
  obtain ⟨σ, hσ⟩ := hfiber x₀.down
  let eLe : CountableSupportPoset F.twoStageIter ≃o F.twoStageIter.InitialLe true :=
    { toFun := fun c ↦ ⟨c, fun b hb ↦ by cases b <;> cases hb⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let hd := F.isDenseEmbedding_toTwoStep hmix
  let pushDO : DenseOpenSet (F.twoStageIter.InitialLe true) → DenseOpenSet (TwoStep F) :=
    fun E ↦ ⟨{q : TwoStep F | ∀ c : CountableSupportPoset F.twoStageIter,
        F.toTwoStep c ≤ q → eLe c ∈ E.val},
      isDense_iff.mpr fun q₀ ↦ by
        obtain ⟨c₀, hc₀⟩ := hd.exists_le q₀
        obtain ⟨t₁, ht₁, ht₁E⟩ := isDense_iff.mp E.property.1 (eLe c₀)
        exact ⟨F.toTwoStep t₁.val, (hd.mono ht₁).trans hc₀, fun c hc ↦
          E.property.2 (Subtype.mk_le_mk.mpr (F.toTwoStep_le_iff.mp hc)) ht₁E⟩,
      fun q₁ q₂ hq hmem c hc ↦ hmem c (hc.trans hq)⟩
  refine ⟨⟨fun n hist k ↦
      Set.CountableSubset.map ULift.up (σ.move n (fun j ↦ pushDO (hist j)) k)⟩, fun E ↦ ?_⟩
  obtain ⟨yStar, hyStar_x₀, hyStar_win⟩ := hσ (fun m ↦ pushDO (E m))
  have hyStar_top : F.twoStageIter.StageLeLt true ⊤ (ULift.up yStar) x₀ := by
    change F.res le_top yStar ≤ F.res le_top x₀.down
    exact (F.res le_top).monotone hyStar_x₀
  refine ⟨ULift.up yStar, hyStar_top, fun k t ht ↦ ?_⟩
  have ht_ts : (F.toTwoStep t.val).snd ≤ F.res le_top yStar := by
    have htr : ((t.val.truncLt true).val false).down = (t.val false).down := by
      change (t.val.trunc true false).down = (t.val false).down
      rw [CountableSupportPoset.trunc_apply_of_lt Bool.false_lt_true]
    change F.res (le_top : ((t.val.truncLt true).val false).down ≤ ⊤) (t.val true).down ≤
      F.res le_top yStar at ht
    have hEq : ∀ (p₀ : P), p₀ = (t.val false).down →
        (F.res (le_top : p₀ ≤ ⊤) (t.val true).down ≤ F.res le_top yStar) →
        F.res (le_top : (t.val false).down ≤ ⊤) (t.val true).down ≤ F.res le_top yStar := by
      rintro _ rfl h; exact h
    exact hEq _ htr ht
  obtain ⟨q', hq't, b, hbU, hq'_b, hupd_Ek⟩ := hyStar_win k (F.toTwoStep t.val) ht_ts
  obtain ⟨c', hc'q'⟩ := hd.exists_le q'
  have hc't : eLe c' ≤ t := Subtype.mk_le_mk.mpr (F.toTwoStep_le_iff.mp (hc'q'.trans hq't))
  obtain ⟨n, hkn, hb_move⟩ := Set.mem_iUnion₂.mp hbU
  have hbU' : ULift.up b ∈ ⋃ (m : ℕ) (hkm : k ≤ m),
      (Set.CountableSubset.map ULift.up
        (σ.move m (fun j ↦ pushDO (E j.val)) ⟨k, Nat.lt_succ_of_le hkm⟩) :
        Set (ULift.{u} (Q ⊤))) :=
    Set.mem_iUnion₂.mpr ⟨n, hkn, Set.CountableSubset.mem_map_iff.mpr ⟨b, hb_move, rfl⟩⟩
  have hc'_b : F.twoStageIter.StageLeLt true (c'.truncLt true) (c' true) (ULift.up b) := by
    have htr : ((c'.truncLt true).val false).down = (c' false).down := by
      change (c'.trunc true false).down = (c' false).down
      rw [CountableSupportPoset.trunc_apply_of_lt Bool.false_lt_true]
    have hqb : F.res (le_top : (c' false).down ≤ ⊤) (c' true).down ≤
        F.res (le_top : (c' false).down ≤ ⊤) b := by
      obtain ⟨hf, hs⟩ := TwoStep.le_iff.mp hc'q'
      calc F.res le_top (c' true).down ≤ F.res hf q'.snd := hs
        _ ≤ F.res hf (F.res le_top b) := (F.res hf).monotone hq'_b
        _ = F.res le_top b := F.res_trans hf le_top b
    change F.res (le_top : ((c'.truncLt true).val false).down ≤ ⊤) (c' true).down ≤
      F.res le_top b
    have hEq : ∀ (p₀ : P), (c' false).down = p₀ →
        (F.res (le_top : (c' false).down ≤ ⊤) (c' true).down ≤
          F.res (le_top : (c' false).down ≤ ⊤) b) →
        F.res (le_top : p₀ ≤ ⊤) (c' true).down ≤ F.res (le_top : p₀ ≤ ⊤) b := by
      rintro _ rfl h; exact h
    exact hEq _ htr.symm hqb
  have hupd_mem : F.twoStageIter.upd (c'.truncLt true) (ULift.up b) ∈ (E k).val := by
    let uCond := (F.twoStageIter.upd (c'.truncLt true) (ULift.up b)).val
    suffices F.toTwoStep uCond ≤ ⟨q'.fst, F.res le_top b⟩ from hupd_Ek uCond this
    have huf : (uCond false).down = (c' false).down := by
      change ((F.twoStageIter.upd (c'.truncLt true) (ULift.up b)).val false).down = _
      rw [F.twoStageIter.upd_apply_of_lt Bool.false_lt_true]
      change (c'.trunc true false).down = _
      rw [CountableSupportPoset.trunc_apply_of_lt Bool.false_lt_true]
    have hut : (uCond true).down = b := by
      change ((F.twoStageIter.upd (c'.truncLt true) (ULift.up b)).val true).down = b
      rw [F.twoStageIter.upd_apply_self]
    refine ⟨huf.trans_le hc'q'.1, ?_⟩
    change F.res le_top (uCond true).down ≤ F.res _ (F.res le_top b)
    rw [hut, F.res_trans]
  exact ⟨eLe c', hc't, ULift.up b, hbU', hc'_b, hupd_mem⟩

/-- `F.HasProperFiber` and `[IsProper P]` imply stage properness at both stages of
`F.twoStageIter`. -/
theorem isProperStage_twoStageIter [IsProper P] (hmix : F.HasAntichainMixing)
    (hfiber : F.HasProperFiber) : ∀ b : Bool, F.twoStageIter.IsProperStage b := by
  rintro (⟨⟩ | ⟨⟩)
  · refine F.twoStageIter.isProperStage_of_isBot_of_hasWinningProperStrategy
      (fun b ↦ Bool.false_le b) fun x₀ ↦ ?_
    let eP : P ≃o ULift.{v} P :=
      { toFun := ULift.up
        invFun := ULift.down
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    let instFalse := F.twoStageIter.stagePreorder false
      (⊤ : F.twoStageIter.InitialLt false).toInitialSegCond
    have hdP : @IsDenseEmbedding P (ULift.{v} P) _ instFalse eP :=
      ⟨fun _ _ h ↦ h, fun _ _ ⟨z, hz₁, hz₂⟩ ↦ ⟨z.down, hz₁, hz₂⟩,
        (@isDense_iff (ULift.{v} P) instFalse _).mpr fun u ↦
          ⟨u, le_rfl, u.down, rfl⟩⟩
    exact hdP.hasWinningProperStrategy_target IsProper.hasWinningProperStrategy x₀
  · exact F.isProperStage_twoStageIter_true hmix hfiber

/-- **Two-Step Properness Theorem (2-Stage Iteration Form)**: if `P` is proper and
`F : FiberedForcing P Q` satisfies `HasAntichainMixing` and `HasProperFiber`, then the 2-stage
countable-support iteration `CountableSupportPoset F.twoStageIter` is proper. -/
theorem isProper_twoStagePoset [IsProper P] (hmix : F.HasAntichainMixing)
    (hfiber : F.HasProperFiber) : IsProper (CountableSupportPoset F.twoStageIter) :=
  F.twoStageIter.isProper_poset (F.hasStageAntichainMixing_twoStageIter hmix)
    (F.isProperStage_twoStageIter hmix hfiber)

end FiberedForcing

/-- For every `q : TwoStep F`, its base coordinate `q.fst : P` is an explicit
`(TwoStep.inl F)`-reduct of `q`. -/
theorem TwoStep.isReduct_inl_fst {P : Type u} [Preorder P] {Q : P → Type v}
    [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)] (F : FiberedForcing P Q) (q : TwoStep F) :
    IsReduct (TwoStep.inl F) q q.fst :=
  isReduct_iff.mpr fun p' hp' ↦ TwoStep.compat_inl_of_le_fst F q p' hp'

/-- The canonical base embedding `TwoStep.inl F : P → TwoStep F` (`p ↦ (p, ⊤)`) is a complete
embedding. -/
theorem TwoStep.isCompleteEmbedding_inl {P : Type u} [Preorder P] {Q : P → Type v}
    [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)] (F : FiberedForcing P Q) :
    IsCompleteEmbedding (TwoStep.inl F) :=
  ⟨fun _ _ h ↦ (TwoStep.inl_le_inl_iff F).mpr h,
    fun _ _ h ↦ (TwoStep.compat_inl_iff F).mp h,
    fun q ↦ ⟨q.fst, TwoStep.isReduct_inl_fst F q⟩⟩

/-- **Two-Step Properness Theorem (`TwoStep F` Form)**: if `P` is a proper forcing preorder with
greatest element `⊤` and `F : FiberedForcing P Q` satisfies `HasAntichainMixing` and
`HasProperFiber`, then `TwoStep F` is proper. -/
theorem TwoStep.isProper {P : Type u} [Preorder P] [OrderTop P] [IsProper P]
    {Q : P → Type v} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)] {F : FiberedForcing P Q}
    (hmix : F.HasAntichainMixing) (hfiber : F.HasProperFiber) : IsProper (TwoStep F) :=
  (F.isDenseEmbedding_toTwoStep hmix).isProper_iff.mp (F.isProper_twoStagePoset hmix hfiber)

/-- Maximal-antichain names `MaxAntichainName P R` in any countable forcing preorder `(R, ≤, ⊤)`
satisfy `HasProperFiber` over `(P, ≤, ⊤)`. -/
theorem MaxAntichainName.hasProperFiber (P : Type u) [Preorder P] [OrderTop P]
    (R : Type v) [Preorder R] [OrderTop R] [Countable R] :
    (MaxAntichainName.fiberedForcing P R).HasProperFiber := fun x₀ ↦ by
  let F := MaxAntichainName.fiberedForcing P R
  let constSet : Set.CountableSubset (MaxAntichainName P R ⊤) :=
    ⟨Set.range fun c : R ↦ MaxAntichainName.const ⊤ c, Set.countable_range _⟩
  refine ⟨⟨fun _ _ _ ↦ constSet⟩, fun E ↦ ⟨x₀, le_rfl, fun k t _ ↦ ?_⟩⟩
  obtain ⟨t₁, ht₁t, ht₁E⟩ := isDense_iff.mp (E k).property.1 t
  obtain ⟨r, hr, c, hc⟩ := MaxAntichainName.exists_const_eq_res t₁.snd
  let b := MaxAntichainName.const (⊤ : P) c
  have hres_b : F.res (le_top : r ≤ ⊤) b = MaxAntichainName.const r c :=
    MaxAntichainName.res_const le_top c
  let t' : TwoStep F := ⟨r, MaxAntichainName.const r c⟩
  have ht't₁ : t' ≤ t₁ := ⟨hr, hc.symm.le⟩
  have hupd_eq : (⟨t'.fst, F.res le_top b⟩ : TwoStep F) = t' := by
    change (⟨r, F.res le_top b⟩ : TwoStep F) = ⟨r, MaxAntichainName.const r c⟩
    rw [hres_b]
  exact ⟨t', ht't₁.trans ht₁t, b,
    Set.mem_iUnion₂.mpr ⟨k, le_rfl, Set.mem_range_self c⟩,
    hres_b.symm.le, hupd_eq.symm ▸ (E k).property.2 ht't₁ ht₁E⟩

end TwoStepProperness

namespace CountableSupportIter
section ConstantOmegaClosed

/-- At any least stage `IsBot a`, the constant-fiber iteration `constIter α R` of an `ω`-closed
forcing preorder `[IsOmegaClosed R]` is proper over `(constIter α R).InitialLt a`. -/
theorem isProperStage_constIter_of_isBot_of_isOmegaClosed {α : Type u} [LinearOrder α]
    {R : Type v} [Preorder R] [OrderTop R] [IsOmegaClosed R] {a : α}
    (ha : IsBot a) : (constIter α R).IsProperStage a :=
  (constIter α R).isProperStage_of_exists_lowerBound_nat
    ((constIter α R).hasStageAntichainMixingAt_of_isBot ha)
    fun y hy ↦ IsOmegaClosed.exists_lowerBound_nat y (antitone_nat_of_succ_le hy)

end ConstantOmegaClosed

end CountableSupportIter

section SeparationWitnesses

/-- Base forcing poset `Add(ℵ₁, ω₁, Bool)`
(`AddPoset (Cardinal.aleph 1) (Cardinal.aleph 1).ord.ToType Bool`)
used as stage `0` of Shelah's separation witness. -/
abbrev AlephOneCohenBase : Type :=
  AddPoset (Cardinal.aleph 1) (Cardinal.aleph 1).ord.ToType Bool

/-- Maximal-antichain name fibered forcing family over `AlephOneCohenBase` with values in
`BinaryTreeCond` (`{0, 1}^{<ω}`). -/
noncomputable abbrev SeparationFiber :
    FiberedForcing AlephOneCohenBase
      (MaxAntichainName AlephOneCohenBase BinaryTreeCond) :=
  MaxAntichainName.fiberedForcing AlephOneCohenBase BinaryTreeCond

/-- Canonical two-stage countable-support iteration combining stage `0` equal to
`Add(ℵ₁, ω₁, Bool)` with stage `1` equal to maximal-antichain names in `{0, 1}^{<ω}`. -/
noncomputable abbrev separationIter :
    CountableSupportIter Bool
      (FiberedForcing.TwoStageCoord AlephOneCohenBase
        (MaxAntichainName AlephOneCohenBase BinaryTreeCond ⊤)) :=
  SeparationFiber.twoStageIter

/-- The countable-support iteration poset `CS(separationIter)` witnessing that a nontrivial
countable-support proper iteration can simultaneously fail `HasCCC` and `IsOmegaClosed`. -/
noncomputable abbrev SeparationPoset : Type :=
  CountableSupportPoset separationIter

private lemma not_hasCCC_alephOneCohenBase : ¬ HasCCC AlephOneCohenBase := by
  intro hccc
  have hlt : Cardinal.aleph0 < #((Cardinal.aleph 1).ord.ToType) := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
    exact Cardinal.aleph0_lt_aleph_one
  have hinf : Infinite (Cardinal.aleph 1).ord.ToType := by
    rw [← Cardinal.aleph0_le_mk_iff]
    exact hlt.le
  let embNat : ℕ ↪ (Cardinal.aleph 1).ord.ToType := Infinite.natEmbedding _
  let rangeNat : Set (Cardinal.aleph 1).ord.ToType := Set.range embNat
  have hcnt_dom : rangeNat.Countable := Set.countable_range embNat
  have hcard_dom : #rangeNat < Cardinal.aleph 1 :=
    Cardinal.lt_aleph_one_iff.mpr (Cardinal.mk_le_aleph0_iff.mpr hcnt_dom.to_subtype)
  let condOf : (ℕ → Bool) → AlephOneCohenBase := fun f ↦
    { toPFun := fun x ↦ ⟨x ∈ rangeNat, fun hx ↦ f (Classical.choose hx)⟩
      card_dom_lt := hcard_dom }
  have hmem_emb : ∀ (f : ℕ → Bool) (n : ℕ), f n ∈ (condOf f).toPFun (embNat n) := fun f n ↦ by
    change ∃ hx : embNat n ∈ rangeNat, f (Classical.choose hx) = f n
    exact ⟨⟨n, rfl⟩,
      congrArg (f) (embNat.injective (Classical.choose_spec (⟨n, rfl⟩ : embNat n ∈ rangeNat)))⟩
  have hinj : Function.Injective condOf := fun f₁ f₂ heq ↦ funext fun n ↦ by
    have hm : f₁ n ∈ (condOf f₂).toPFun (embNat n) := heq ▸ hmem_emb f₁ n
    exact Part.mem_unique hm (hmem_emb f₂ n)
  have hanti : IsAntichain Compat (Set.range condOf) := by
    rw [isAntichain_compat_iff]
    rintro _ ⟨f₁, rfl⟩ _ ⟨f₂, rfl⟩ hne hc
    apply hne; congr 1; ext n
    have h₁ : (condOf f₁).toPFun.fn (embNat n) ⟨n, rfl⟩ = f₁ n :=
      Part.get_eq_of_mem (hmem_emb f₁ n) ⟨n, rfl⟩
    have h₂ : (condOf f₂).toPFun.fn (embNat n) ⟨n, rfl⟩ = f₂ n :=
      Part.get_eq_of_mem (hmem_emb f₂ n) ⟨n, rfl⟩
    exact h₁.symm.trans ((fn_eq_of_compat hc (embNat n) ⟨n, rfl⟩ ⟨n, rfl⟩).trans h₂)
  have hcnt_range : (Set.range condOf).Countable := @HasCCC.countable _ _ hccc _ hanti
  have hcnt_univ : (Set.univ : Set (ℕ → Bool)).Countable :=
    Set.countable_of_injective_of_countable_image
      (fun _ _ _ _ h ↦ hinj h) (hcnt_range.mono (Set.image_subset_range condOf Set.univ))
  have : Countable (ℕ → Bool) := Set.countable_univ_iff.mp hcnt_univ
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  have hcantor : ¬ Function.Surjective g := fun hsurj ↦ by
    obtain ⟨n, hn⟩ := hsurj fun k ↦ !(g k k)
    exact Bool.false_ne_true (by simpa using congrFun hn n)
  exact hcantor hg

/-- `SeparationFiber` satisfies `HasProperFiber` because `BinaryTreeCond` is countable. -/
theorem hasProperFiber_separationFiber : SeparationFiber.HasProperFiber :=
  MaxAntichainName.hasProperFiber AlephOneCohenBase BinaryTreeCond

/-- **Separation Theorem**: `SeparationPoset` (the 2-stage countable-support iteration of
`Add(ℵ₁, ω₁, Bool)` followed by maximal-antichain names in `{0, 1}^{<ω}`) is simultaneously
`[Nontrivial]`, `IsProper`, `¬ HasCCC`, and `¬ IsOmegaClosed`. -/
theorem nontrivial_isProper_not_hasCCC_not_isOmegaClosed_separationPoset :
    Nontrivial SeparationPoset ∧ IsProper SeparationPoset ∧
      ¬ HasCCC SeparationPoset ∧ ¬ IsOmegaClosed SeparationPoset := by
  have hmix : SeparationFiber.HasAntichainMixing :=
    MaxAntichainName.hasAntichainMixing _ _
  have hprop : IsProper SeparationPoset :=
    SeparationFiber.isProper_twoStagePoset hmix hasProperFiber_separationFiber
  have hnontriv : Nontrivial SeparationPoset := by
    let c₀ : SeparationPoset :=
      SeparationFiber.ofPair ⊤ (MaxAntichainName.const ⊤ ⟨[false]⟩)
    let c₁ : SeparationPoset :=
      SeparationFiber.ofPair ⊤ (MaxAntichainName.const ⊤ ⟨[true]⟩)
    refine ⟨c₀, c₁, fun heq ↦ ?_⟩
    have ht : (c₀ true).down = (c₁ true).down :=
      congrArg (fun c : SeparationPoset ↦ (c true).down) heq
    have hlist : ([false] : List Bool) = [true] :=
      congrArg BinaryTreeCond.val (MaxAntichainName.const_inj.mp ht)
    cases hlist
  have hnot_ccc : ¬ HasCCC SeparationPoset := fun hccc ↦ by
    let embLt := separationIter.isCompleteEmbedding_inlLt true
    have hccc_lt : HasCCC (separationIter.InitialLt true) := embLt.hasCCC
    let eLt : AlephOneCohenBase → separationIter.InitialLt true :=
      fun p ↦ ⟨SeparationFiber.ofPair p ⊤,
        fun c hc ↦ by cases c <;> [exact False.elim (not_lt_of_ge hc Bool.false_lt_true); rfl]⟩
    have heLt : IsCompleteEmbedding eLt :=
      ⟨fun p₁ p₂ h ↦ Subtype.mk_le_mk.mpr
          (SeparationFiber.toTwoStep_le_iff.mp ⟨h, le_top⟩),
        fun p₁ p₂ ⟨z, hz₁, hz₂⟩ ↦
          compat_iff.mpr ⟨(z.val false).down, Subtype.coe_le_coe.mpr hz₁ false,
            Subtype.coe_le_coe.mpr hz₂ false⟩,
        fun u ↦ ⟨(u.val false).down, isReduct_iff.mpr fun p' hp' ↦ by
          have heq_u : eLt (u.val false).down = u :=
            Subtype.ext (CountableSupportPoset.ext fun b ↦ by
              cases b with
              | false => rfl
              | true => exact (u.property true le_rfl).symm)
          exact compat_iff.mpr ⟨eLt p', le_rfl,
            heq_u ▸ Subtype.mk_le_mk.mpr (SeparationFiber.toTwoStep_le_iff.mp
              ⟨hp', le_top⟩)⟩⟩⟩
    exact not_hasCCC_alephOneCohenBase (@IsCompleteEmbedding.hasCCC _ _ _ _ eLt heLt hccc_lt)
  have hnot_closed : ¬ IsOmegaClosed SeparationPoset := fun hclosed ↦ by
    let f : ℕ → SeparationPoset := fun n ↦
      SeparationFiber.ofPair ⊤ (MaxAntichainName.const ⊤ ⟨List.replicate n false⟩)
    have hf_anti : Antitone f := fun m n hmn ↦
      SeparationFiber.toTwoStep_le_iff.mp ⟨le_rfl, by
        change SeparationFiber.res le_top (MaxAntichainName.const ⊤ ⟨List.replicate n false⟩) ≤
          SeparationFiber.res le_top
            (SeparationFiber.res le_top (MaxAntichainName.const ⊤ ⟨List.replicate m false⟩))
        simp only [MaxAntichainName.res_const, MaxAntichainName.const_le_const_iff]
        exact binaryTreeCond_le_iff.mpr ⟨List.replicate (n - m) false, by
          rw [← List.replicate_add, Nat.add_sub_of_le hmn]⟩⟩
    obtain ⟨q, hq⟩ := hclosed.exists_lowerBound_nat f hf_anti
    have hq_ts : ∀ n : ℕ, SeparationFiber.toTwoStep q ≤ SeparationFiber.toTwoStep (f n) :=
      fun n ↦ SeparationFiber.toTwoStep_le_iff.mpr (hq n)
    obtain ⟨r, hr, uVal, huVal⟩ :=
      MaxAntichainName.exists_const_eq_res (SeparationFiber.toTwoStep q).snd
    let N := uVal.val.length + 1
    obtain ⟨hqN_fst, hqN_snd⟩ := TwoStep.le_iff.mp (hq_ts N)
    have hconst_le : MaxAntichainName.const r uVal ≤
        MaxAntichainName.const r ⟨List.replicate N false⟩ := by
      calc MaxAntichainName.const r uVal
          = SeparationFiber.res hr (SeparationFiber.toTwoStep q).snd := huVal.symm
        _ ≤ SeparationFiber.res hr
              (SeparationFiber.res hqN_fst (SeparationFiber.toTwoStep (f N)).snd) :=
            (SeparationFiber.res hr).monotone hqN_snd
        _ = SeparationFiber.res (hr.trans hqN_fst)
              (SeparationFiber.res le_top
                (MaxAntichainName.const ⊤ ⟨List.replicate N false⟩)) :=
            SeparationFiber.res_trans hr hqN_fst _
        _ = SeparationFiber.res le_top
              (MaxAntichainName.const ⊤ ⟨List.replicate N false⟩) :=
            SeparationFiber.res_trans (hr.trans hqN_fst) le_top _
        _ = MaxAntichainName.const r ⟨List.replicate N false⟩ :=
            MaxAntichainName.res_const le_top _
    have hbt : uVal ≤ ⟨List.replicate N false⟩ :=
      MaxAntichainName.const_le_const_iff.mp hconst_le
    have hlen : N ≤ uVal.val.length := by
      simpa [N] using (binaryTreeCond_le_iff.mp hbt).length_le
    exact Nat.not_succ_le_self uVal.val.length hlen
  exact ⟨hnontriv, hprop, hnot_ccc, hnot_closed⟩


/-- Negative `[Nontrivial]` witness over `Bool` for `CountableSupportPoset`, `IsProperStage`, and
`TwoStep`: the 2-stage countable-support iteration of `LevyCollapse (Set ℕ)` followed by maximal-
antichain names in `BinaryTreeCond` satisfies `HasStageAntichainMixing`, is `[Nontrivial]`, fails
`IsProperStage false`, and neither `CountableSupportPoset` nor `TwoStep` is proper. -/
theorem nontrivial_and_not_isProper_twoStageIter_levyCollapse_set_nat :
    let F := MaxAntichainName.fiberedForcing (LevyCollapse (Set ℕ)) BinaryTreeCond
    Nontrivial (CountableSupportPoset F.twoStageIter) ∧
      ¬ F.twoStageIter.IsProperStage false ∧
      ¬ IsProper (CountableSupportPoset F.twoStageIter) ∧
      ¬ IsProper (TwoStep F) := by
  let F := MaxAntichainName.fiberedForcing (LevyCollapse (Set ℕ)) BinaryTreeCond
  have hmix : F.HasAntichainMixing := MaxAntichainName.hasAntichainMixing _ _
  have hfiber : F.HasProperFiber := MaxAntichainName.hasProperFiber _ _
  obtain ⟨⟨p₁, p₂, hne⟩, hnot_base⟩ := nontrivial_not_isProper_levyCollapse_set_nat
  have hnontriv : Nontrivial (CountableSupportPoset F.twoStageIter) :=
    ⟨F.ofPair p₁ ⊤, F.ofPair p₂ ⊤, fun h ↦
      hne (congrArg (fun c : CountableSupportPoset F.twoStageIter ↦ (c false).down) h)⟩
  have hnot_ts : ¬ IsProper (TwoStep F) := fun _ ↦
    hnot_base (TwoStep.isCompleteEmbedding_inl F).isProper
  have hnot_cs : ¬ IsProper (CountableSupportPoset F.twoStageIter) := fun hP ↦
    hnot_ts ((F.isDenseEmbedding_toTwoStep hmix).isProper_iff.mp hP)
  have htrue : F.twoStageIter.IsProperStage true :=
    F.isProperStage_twoStageIter_true hmix hfiber
  have hnot_stage : ¬ F.twoStageIter.IsProperStage false := fun hst ↦
    hnot_cs (F.twoStageIter.isProper_poset (F.hasStageAntichainMixing_twoStageIter hmix)
      fun b ↦ by cases b <;> [exact hst; exact htrue])
  exact ⟨hnontriv, hnot_stage, hnot_cs, hnot_ts⟩

end SeparationWitnesses

end Forcing
