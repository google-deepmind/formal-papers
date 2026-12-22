module

public import PaperLib.SetTheory.Forcing.Closure
public import PaperLib.SetTheory.IteratedProperForcing.ProperStage
public import PaperLib.Topology.Cardinal.OmegaOneFree

/-!
# Forced Fiber Properness Criteria, Principal Cones, and Boolean-Valued Countable Collapse

This module develops general stage/fiber properness criteria for two-step iterated forcing
`Forcing.TwoStep F` over proper forcing preorders `[Preorder P] [OrderTop P] [IsProper P]`,
properness of principal lower cones and Boolean-valued regular-open cone fibers, and the
Boolean-valued countable partial-map collapse fiber forcing a surjection from `ω₁` onto any target
type without adding new countable sequences over `P`:

1. **Forced-`ω`-closed and forced-`ccc` fiber properness (`namespace Forcing.FiberedForcing`)**:
   - `Forcing.FiberedForcing.hasProperFiber_of_exists_lowerBound_nat` and
     `Forcing.TwoStep.isProper_of_exists_lowerBound_nat`: any fibered forcing family `F` over
     `[Preorder P] [OrderTop P]` satisfying `HasAntichainMixing` whose top fiber `Q ⊤` admits lower
     bounds for descending `ℕ`-chains satisfies `HasProperFiber` (hence `IsProper (TwoStep F)`
     whenever `[IsProper P]`).
   - `Forcing.FiberedForcing.hasProperFiber_of_hasForcedChainCondition_aleph_one` and
     `Forcing.TwoStep.isProper_of_hasForcedChainCondition_aleph_one`: any fibered forcing family
     `F` over `[Preorder P] [OrderTop P]` satisfying `HasAntichainMixing` and
     `HasForcedChainCondition ℵ₁` satisfies `HasProperFiber` (hence `IsProper (TwoStep F)` whenever
     `[IsProper P]`, without requiring `P` to be `ccc` or `ω`-closed).
2. **Principal lower cones and Boolean-valued cone fibers (`namespace Forcing`)**:
   - `Forcing.isProper_Iic`: every principal lower cone `Set.Iic p₀` in a proper forcing preorder
     `[IsProper P]` is proper.
   - `Forcing.BooleanConeCond` and `Forcing.booleanConeFiber`: given a complete Boolean algebra
     homomorphism `ψ : CompleteLatticeHom (RegularOpenAlgebra P) (RegularOpenAlgebra S)` into a
     proper target `[IsProper S]` and `U : RegularOpenAlgebra S` meeting `ψ b` nontrivially for all
     `b ≠ ⊥`, the relativized cone fiber yields a proper `TwoStep` extension transferring Boolean
     cofinality and pairwise upper bounds from `RegularOpenAlgebra S` to `TwoStep`.
3. **Boolean-valued countable collapse fiber (`Forcing.BVCollapseCond`,
   `Forcing.bvCollapseFiber`)**:
   - Over `[Preorder P] [OrderTop P]` and any type `X`, `BVCollapseCond P X p` consists of
     pairwise-orthogonal `RegularOpenAlgebra P`-valued partial maps from `ω₁` to `X` bounded by
     `toRegularOpen p` with `IsBooleanCountable` domain.
   - `hasAntichainMixing_bvCollapseFiber`, `instIsOmegaClosedBVCollapseCondTop`,
     `instIsProperTwoStepBVCollapseFiber`, relative countable decision lifting over `P`
     (`exists_antichain_seq_bvCollapseFiber`, `exists_regularOpen_seq_eq_bvCollapseFiber`), and
     surjective generic evaluation (`bvCollapseEval`, `bvCollapseEval_inf_eq_bot_of_ne`,
     `exists_le_bvCollapseEval`).

## Main declarations

- `Forcing.FiberedForcing.hasProperFiber_of_exists_lowerBound_nat`,
  `Forcing.TwoStep.isProper_of_exists_lowerBound_nat`,
  `Forcing.FiberedForcing.hasProperFiber_of_hasForcedChainCondition_aleph_one`,
  `Forcing.TwoStep.isProper_of_hasForcedChainCondition_aleph_one`.
- `Forcing.isProper_Iic`, `Forcing.BooleanConeCond`, `Forcing.booleanConeFiber`,
  `Forcing.isProper_twoStep_booleanConeFiber`, `Forcing.exists_twoStep_booleanCone_transfer`.
- `Forcing.BVCollapseCond`, `Forcing.bvCollapseFiber`,
  `Forcing.hasAntichainMixing_bvCollapseFiber`, `Forcing.instIsOmegaClosedBVCollapseCondTop`,
  `Forcing.instIsProperTwoStepBVCollapseFiber`, `Forcing.exists_antichain_seq_bvCollapseFiber`,
  `Forcing.exists_regularOpen_seq_eq_bvCollapseFiber`, `Forcing.bvCollapseEval`,
  `Forcing.bvCollapseEval_inf_eq_bot_of_ne`, `Forcing.exists_le_bvCollapseEval`,
  `Forcing.nontrivial_isProper_twoStep_bvCollapseFiber_binaryTreeCond`.

## References

* Alan Dow, Klaas Pieter Hart, *$\mathsf{PFA}$ and $\omega_1$-free compact spaces*,
  arXiv:2104.13698 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Cardinal Ordinal

universe u v

namespace Forcing

/-! ### 1. Forced-`ω`-Closed and Forced-`ccc` Fiber Properness Criteria -/

section FiberCriteria

private lemma exists_maxAntichain_in_lowerSet {P : Type u} [Preorder P] {S₀ : Set P}
    (hlow : IsLowerSet S₀) :
    ∃ A ⊆ S₀, IsAntichain Compat A ∧ ∀ d ∈ S₀, ∃ a ∈ A, Compat d a := by
  obtain ⟨M, hM⟩ := exists_maxAntichain_compat (P := S₀)
  obtain ⟨hanti, hpre⟩ := isMaxAntichain_compat_iff.mp hM
  refine ⟨Subtype.val '' M, by simp, ?_, fun d hd ↦ ?_⟩
  · rw [isAntichain_compat_iff]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hc
    obtain ⟨r, hra, hrb⟩ := compat_iff.mp hc
    exact isAntichain_compat_iff.mp hanti ha hb (fun h ↦ hne (congrArg Subtype.val h))
      (compat_iff.mpr ⟨⟨r, hlow hra a.property⟩, hra, hrb⟩)
  · obtain ⟨a, ha, hc⟩ := isPredense_iff.mp hpre ⟨d, hd⟩
    obtain ⟨r, hrd, hra⟩ := compat_iff.mp hc
    exact ⟨a.val, Set.mem_image_of_mem _ ha, compat_iff.mpr ⟨r.val, hrd, hra⟩⟩

private lemma countable_lt_aleph_one_ord (α : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType) :
    Countable {β : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType // β < α} := by
  let αo := Ordinal.ToType.toOrd α
  have hlt : αo.val < (Ordinal.omega 1 : Ordinal.{u}) := by
    simpa [Cardinal.ord_aleph] using αo.property
  have : Countable (Set.Iio αo.val) := (Cardinal.countable_Iio_of_lt_omega_one hlt).to_subtype
  have hinj : Function.Injective (fun p : {β // β < α} ↦
      (⟨(Ordinal.ToType.toOrd p.val).val, Ordinal.ToType.mk.symm.lt_iff_lt.mpr p.property⟩ :
        Set.Iio αo.val)) := fun _ _ hpq ↦
    Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext
      (congrArg (Subtype.val : Set.Iio αo.val → _) hpq)))
  exact hinj.countable

namespace FiberedForcing

/-- **Forced-`ω`-Closed Fiber Properness Criterion**: if `F : FiberedForcing P Q` satisfies
`HasAntichainMixing` and every descending `ℕ`-sequence in `Q ⊤` admits a lower bound in `Q ⊤`,
then `F.HasProperFiber` holds. -/
theorem hasProperFiber_of_exists_lowerBound_nat
    {P : Type u} [Preorder P] [OrderTop P]
    {Q : P → Type v} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
    {F : FiberedForcing P Q}
    (hmix : F.HasAntichainMixing)
    (hclosed : ∀ y : ℕ → Q ⊤, (∀ n : ℕ, y (n + 1) ≤ y n) →
      ∃ yStar : Q ⊤, ∀ n : ℕ, yStar ≤ y n) :
    F.HasProperFiber := fun x₀ ↦ by
  have hstep : ∀ (E : DenseOpenSet (TwoStep F)) (y : Q ⊤),
      ∃ yNext : Q ⊤, yNext ≤ y ∧
        ∀ p₀ : P, ∃ p₁ ≤ p₀, (⟨p₁, F.res le_top yNext⟩ : TwoStep F) ∈ E.val := fun E y ↦ by
    let D : Set P := {p : P | ∃ z : Q p, z ≤ F.res le_top y ∧ (⟨p, z⟩ : TwoStep F) ∈ E.val}
    have hD_dense : IsDense D := isDense_iff.mpr fun p₀ ↦ by
      obtain ⟨t, ht, htE⟩ := isDense_iff.mp E.property.1 ⟨p₀, F.res le_top y⟩
      refine ⟨t.fst, ht.1, t.snd, ?_, htE⟩
      exact ht.2.trans_eq (F.res_trans ht.1 le_top y)
    obtain ⟨A, hAD, hA_max⟩ := hD_dense.exists_maxAntichain_subset
    obtain ⟨hA_anti, hA_pre⟩ := isMaxAntichain_compat_iff.mp hA_max
    choose zWit hzWit_le hzWit_E using fun a : A ↦ hAD a.property
    obtain ⟨yNext, hyNext_le, hyNext_eq⟩ :=
      hmix ⊤ y A (fun _ _ ↦ le_top) hA_anti zWit hzWit_le
    refine ⟨yNext, hyNext_le, fun p₀ ↦ ?_⟩
    obtain ⟨a, haA, hc⟩ := isPredense_iff.mp hA_pre p₀
    obtain ⟨p₁, hp₁p₀, hp₁a⟩ := compat_iff.mp hc
    have hle_a : (⟨p₁, F.res le_top yNext⟩ : TwoStep F) ≤ ⟨a, zWit ⟨a, haA⟩⟩ := by
      refine ⟨hp₁a, ?_⟩
      rw [← F.res_trans hp₁a le_top]
      exact (F.res hp₁a).monotone (hyNext_eq ⟨a, haA⟩).1
    exact ⟨p₁, hp₁p₀, E.property.2 hle_a (hzWit_E ⟨a, haA⟩)⟩
  choose nextY hnextY_le hnextY_dense using hstep
  let runSeq : ∀ n : ℕ, (Fin (n + 1) → DenseOpenSet (TwoStep F)) → Q ⊤ :=
    Nat.rec (fun hist ↦ nextY (hist 0) x₀) fun m prev hist ↦
      nextY (hist (Fin.last (m + 1))) (prev (fun j ↦ hist j.castSucc))
  let σ : F.FiberProperStrategy :=
    { move := fun n hist k ↦
        if k.val = n then Set.CountableSubset.singleton (runSeq n hist) else ⊥ }
  refine ⟨σ, fun E ↦ ?_⟩
  let ySeq : ℕ → Q ⊤ := Nat.rec x₀ fun n yn ↦ nextY (E n) yn
  have hySeq_eq : ∀ n : ℕ, runSeq n (fun j : Fin (n + 1) ↦ E j.val) = ySeq (n + 1) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ihm =>
      change nextY (E (Fin.last (m + 1)).val) (runSeq m (fun j ↦ E j.castSucc.val)) = ySeq (m + 2)
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [ihm]
  obtain ⟨yStar, hyStar⟩ := hclosed ySeq fun n ↦ hnextY_le (E n) (ySeq n)
  refine ⟨yStar, hyStar 0, fun k t ht ↦ ?_⟩
  obtain ⟨p₁, hp₁, hp₁E⟩ := hnextY_dense (E k) (ySeq k) t.fst
  let t' : TwoStep F := ⟨p₁, F.res hp₁ t.snd⟩
  have ht't : t' ≤ t := ⟨hp₁, le_rfl⟩
  have ht'b : t'.snd ≤ F.res le_top (ySeq (k + 1)) := by
    calc F.res hp₁ t.snd
        ≤ F.res hp₁ (F.res le_top yStar) := (F.res hp₁).monotone ht
      _ = F.res le_top yStar := F.res_trans hp₁ le_top yStar
      _ ≤ F.res le_top (ySeq (k + 1)) := (F.res le_top).monotone (hyStar (k + 1))
  have hmem : ySeq (k + 1) ∈ ⋃ (n : ℕ) (hnk : k ≤ n),
      (σ.move n (fun j : Fin (n + 1) ↦ E j.val) ⟨k, Nat.lt_succ_of_le hnk⟩ : Set (Q ⊤)) := by
    refine Set.mem_iUnion₂.mpr ⟨k, le_rfl, ?_⟩
    dsimp only [σ]
    rw [ite_eq_left rfl, hySeq_eq k]
    exact Set.CountableSubset.mem_singleton_iff.mpr rfl
  exact ⟨t', ht't, ySeq (k + 1), hmem, ht'b, hp₁E⟩

/-- **Countable Top-Fiber Covering for Forced-`ccc` Fibers**: if `F : FiberedForcing P Q` over
`[Preorder P] [OrderTop P]` satisfies `HasAntichainMixing` and `HasForcedChainCondition ℵ₁`, then
every dense open set `E` of `TwoStep F` admits a sequence `b : ℕ → Q ⊤` such that every
`t : TwoStep F` strengthens to `t' ≤ t` with `t'.snd ≤ F.res le_top (b n)` and
`(⟨t'.fst, F.res le_top (b n)⟩ : TwoStep F) ∈ E.1`. -/
theorem exists_countable_cover_of_hasForcedChainCondition_aleph_one
    {P : Type u} [Preorder P] [OrderTop P]
    {Q : P → Type u} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
    {F : FiberedForcing P Q}
    (hmix : F.HasAntichainMixing)
    (hforced : F.HasForcedChainCondition (Cardinal.aleph 1))
    (E : DenseOpenSet (TwoStep F)) :
    ∃ b : ℕ → Q ⊤, ∀ t : TwoStep F, ∃ t' ≤ t, ∃ n : ℕ,
      t'.snd ≤ F.res le_top (b n) ∧ (⟨t'.fst, F.res le_top (b n)⟩ : TwoStep F) ∈ E.val := by
  classical
  let Good : Set P := {r₀ : P | ∃ y : ℕ → Q r₀,
    ∀ t : TwoStep F, ∀ htr₀ : t.fst ≤ r₀, ∃ (t' : TwoStep F) (ht't : t' ≤ t) (n : ℕ),
      t'.snd ≤ F.res (ht't.1.trans htr₀) (y n) ∧
        (⟨t'.fst, F.res (ht't.1.trans htr₀) (y n)⟩ : TwoStep F) ∈ E.val}
  have hGood_dense : IsDense Good := isDense_iff.mpr fun q₀ ↦ by
    by_contra hno
    let Ω := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType
    let StepCand := {z : Q q₀ // ∀ (r : P) (hr : r ≤ q₀), ∃ (s : P) (hs : s ≤ r),
      (⟨s, F.res (hs.trans hr) z⟩ : TwoStep F) ∈ E.val}
    have hex_step : ∀ (α : Ω) (ih : ∀ β : Ω, β < α → StepCand),
        ∃ s : StepCand, ∀ (r : P) (hr : r ≤ q₀) (β : Ω) (hβ : β < α),
          ¬ Compat (F.res hr s.val) (F.res hr (ih β hβ).val) := fun α ih ↦ by
      have havoid : ∀ r₀ ≤ q₀, ∃ r ≤ r₀, ∃ w : Q r,
          (⟨r, w⟩ : TwoStep F) ∈ E.val ∧
            ∀ (β : Ω) (hβ : β < α), ¬ Compat (⟨r, w⟩ : TwoStep F) ⟨q₀, (ih β hβ).val⟩ := by
        intro r₀ hr₀
        by_contra hall; push Not at hall
        let Sub := {β : Ω // β < α}
        have : Countable Sub := countable_lt_aleph_one_ord α
        rcases isEmpty_or_nonempty Sub with hEmp | hNe
        · obtain ⟨t₁, ht₁, ht₁E⟩ := isDense_iff.mp E.property.1 ⟨r₀, ⊤⟩
          obtain ⟨β, hβ, -⟩ := hall t₁.fst ht₁.1 t₁.snd ht₁E
          exact hEmp.false ⟨β, hβ⟩
        · obtain ⟨e, he⟩ := exists_surjective_nat Sub
          let y : ℕ → Q r₀ := fun n ↦ F.res hr₀ (ih (e n).val (e n).property).val
          refine hno ⟨r₀, hr₀, y, fun t htr₀ ↦ ?_⟩
          obtain ⟨s, hst, hsE⟩ := isDense_iff.mp E.property.1 t
          obtain ⟨β, hβ, hc⟩ := hall s.fst (hst.1.trans htr₀) s.snd hsE
          obtain ⟨n, hn⟩ := he ⟨β, hβ⟩
          obtain ⟨v, hvs, hvq₀⟩ := compat_iff.mp hc
          obtain ⟨s', hs'v, hs'E⟩ := (ih β hβ).property v.fst hvq₀.1
          let t' : TwoStep F := ⟨s', F.res hs'v v.snd⟩
          have ht'v : t' ≤ v := ⟨hs'v, le_rfl⟩
          have ht't : t' ≤ t := ht'v.trans (hvs.trans hst)
          have hyn : y n = F.res hr₀ (ih β hβ).val := by dsimp only [y]; rw [hn]
          refine ⟨t', ht't, n, ?_, ?_⟩
          · rw [hyn, F.res_trans (ht't.1.trans htr₀) hr₀, ← F.res_trans hs'v hvq₀.1]
            exact (F.res hs'v).monotone hvq₀.2
          · rw [hyn, F.res_trans (ht't.1.trans htr₀) hr₀]
            exact hs'E
      let U : Set P := {r : P | r ≤ q₀ ∧ ∃ w : Q r, (⟨r, w⟩ : TwoStep F) ∈ E.val ∧
        ∀ (β : Ω) (hβ : β < α), ¬ Compat (⟨r, w⟩ : TwoStep F) ⟨q₀, (ih β hβ).val⟩}
      have hU_low : IsLowerSet U := by
        rintro r s hsr ⟨hrq₀, w, hwE, hw_inc⟩
        have hle : (⟨s, F.res hsr w⟩ : TwoStep F) ≤ ⟨r, w⟩ := ⟨hsr, le_rfl⟩
        exact ⟨hsr.trans hrq₀, F.res hsr w, E.property.2 hle hwE,
          fun β hβ hc ↦ hw_inc β hβ (hc.of_le_left hle)⟩
      obtain ⟨A, hAU, hA_anti, hA_meet⟩ := exists_maxAntichain_in_lowerSet hU_low
      have hA_le : ∀ a ∈ A, a ≤ q₀ := fun a ha ↦ (hAU ha).1
      have hA_pre : ∀ r₀ ≤ q₀, ∃ a ∈ A, Compat r₀ a := fun r₀ hr₀ ↦ by
        obtain ⟨r, hrr₀, w, hwE, hw_inc⟩ := havoid r₀ hr₀
        obtain ⟨a, haA, hca⟩ := hA_meet r ⟨hrr₀.trans hr₀, w, hwE, hw_inc⟩
        exact ⟨a, haA, hca.of_le_left hrr₀⟩
      choose w hwE hw_inc using fun a : A ↦ (hAU a.property).2
      obtain ⟨z, -, hz⟩ := hmix q₀ ⊤ A hA_le hA_anti w
        (fun _ ↦ le_top.trans_eq (F.res_top _).symm)
      have hz_dense : ∀ (r : P) (hr : r ≤ q₀), ∃ (s : P) (hs : s ≤ r),
          (⟨s, F.res (hs.trans hr) z⟩ : TwoStep F) ∈ E.val := fun r hrq₀ ↦ by
        obtain ⟨a, haA, hca⟩ := hA_pre r hrq₀
        obtain ⟨s, hsr, hsa⟩ := compat_iff.mp hca
        have hle_a : (⟨s, F.res (hsr.trans hrq₀) z⟩ : TwoStep F) ≤ ⟨a, w ⟨a, haA⟩⟩ :=
          ⟨hsa, by
            rw [← F.res_trans hsa (hA_le a haA)]
            exact (F.res hsa).monotone (hz ⟨a, haA⟩).1⟩
        exact ⟨s, hsr, E.property.2 hle_a (hwE ⟨a, haA⟩)⟩
      refine ⟨⟨z, hz_dense⟩, fun r hr β hβ hc ↦ ?_⟩
      obtain ⟨a, haA, hca⟩ := hA_pre r hr
      obtain ⟨r₁, hr₁r, hr₁a⟩ := compat_iff.mp hca
      obtain ⟨u₀, hu₀z, hu₀β⟩ := compat_iff.mp hc
      let u₁ : Q r₁ := F.res hr₁r u₀
      have hle_a : (⟨r₁, u₁⟩ : TwoStep F) ≤ ⟨a, w ⟨a, haA⟩⟩ := by
        refine ⟨hr₁a, ?_⟩
        have h₁ : u₁ ≤ F.res (hr₁r.trans hr) z := by
          change F.res hr₁r u₀ ≤ F.res (hr₁r.trans hr) z
          rw [← F.res_trans hr₁r hr]; exact (F.res hr₁r).monotone hu₀z
        have h₂ : F.res (hr₁a.trans (hA_le a haA)) z ≤ F.res hr₁a (w ⟨a, haA⟩) := by
          rw [← F.res_trans hr₁a (hA_le a haA)]; exact (F.res hr₁a).monotone (hz ⟨a, haA⟩).1
        exact h₁.trans h₂
      have hle_β : (⟨r₁, u₁⟩ : TwoStep F) ≤ ⟨q₀, (ih β hβ).val⟩ := by
        refine ⟨hr₁r.trans hr, ?_⟩
        change F.res hr₁r u₀ ≤ F.res (hr₁r.trans hr) (ih β hβ).val
        rw [← F.res_trans hr₁r hr]; exact (F.res hr₁r).monotone hu₀β
      exact hw_inc ⟨a, haA⟩ β hβ (compat_iff.mpr ⟨⟨r₁, u₁⟩, hle_a, hle_β⟩)
    let step : ∀ (α : Ω), (∀ β : Ω, β < α → StepCand) → StepCand :=
      fun α ih ↦ (hex_step α ih).choose
    let zSeq : Ω → StepCand := WellFounded.fix wellFounded_lt step
    have hzSeq_inc : ∀ (ζ : Ω) (r : P) (hr : r ≤ q₀) (ξ : Ω), ξ < ζ →
        ¬ Compat (F.res hr (zSeq ζ).val) (F.res hr (zSeq ξ).val) := fun ζ ↦ by
      have hfix : zSeq ζ = step ζ (fun ξ _ ↦ zSeq ξ) := WellFounded.fix_eq wellFounded_lt step ζ
      have hspec := (hex_step ζ (fun ξ _ ↦ zSeq ξ)).choose_spec
      dsimp only [step] at hfix; rw [← hfix] at hspec; exact fun r hr ξ hξ ↦ hspec r hr ξ hξ
    obtain ⟨r, hr, ξ, ζ, hne, hc⟩ := hforced q₀ (fun α ↦ (zSeq α).val)
    exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ hzSeq_inc ζ r hr ξ hlt hc.symm)
      fun hgt ↦ hzSeq_inc ξ r hr ζ hgt hc
  obtain ⟨M, hMG, hM_max⟩ := hGood_dense.exists_maxAntichain_subset
  obtain ⟨hM_anti, hM_pre⟩ := isMaxAntichain_compat_iff.mp hM_max
  choose yWit hyWit using fun m : M ↦ hMG m.property
  have hmix_n : ∀ n : ℕ, ∃ b : Q ⊤, ∀ m : M,
      F.res le_top b ≤ yWit m n ∧ yWit m n ≤ F.res le_top b := fun n ↦ by
    obtain ⟨b, -, hb⟩ := hmix ⊤ ⊤ M (fun _ _ ↦ le_top) hM_anti (fun m ↦ yWit m n)
      (fun _ ↦ le_top.trans_eq (F.res_top _).symm)
    exact ⟨b, hb⟩
  choose b hb using hmix_n
  refine ⟨b, fun t ↦ ?_⟩
  obtain ⟨m, hmM, hcm⟩ := isPredense_iff.mp hM_pre t.fst
  obtain ⟨r₁, hr₁t, hr₁m⟩ := compat_iff.mp hcm
  let t₁ : TwoStep F := ⟨r₁, F.res hr₁t t.snd⟩
  have ht₁t : t₁ ≤ t := ⟨hr₁t, le_rfl⟩
  obtain ⟨t', ht't₁, n, ht'snd, ht'E⟩ := hyWit ⟨m, hmM⟩ t₁ hr₁m
  have ht'm : t'.fst ≤ m := ht't₁.1.trans hr₁m
  refine ⟨t', ht't₁.trans ht₁t, n, ?_, ?_⟩
  · calc t'.snd ≤ F.res ht'm (yWit ⟨m, hmM⟩ n) := ht'snd
      _ ≤ F.res ht'm (F.res le_top (b n)) := (F.res ht'm).monotone (hb n ⟨m, hmM⟩).2
      _ = F.res le_top (b n) := F.res_trans ht'm le_top (b n)
  · have hle_E : (⟨t'.fst, F.res le_top (b n)⟩ : TwoStep F) ≤
        ⟨t'.fst, F.res ht'm (yWit ⟨m, hmM⟩ n)⟩ := by
      refine ⟨le_rfl, ?_⟩
      rw [F.res_refl, ← F.res_trans ht'm le_top (b n)]
      exact (F.res ht'm).monotone (hb n ⟨m, hmM⟩).1
    exact E.property.2 hle_E ht'E

/-- **Forced-`ccc` Fiber Properness Criterion**: if `F : FiberedForcing P Q` over `[Preorder P]
[OrderTop P]` satisfies `HasAntichainMixing` and `HasForcedChainCondition ℵ₁`, then
`F.HasProperFiber` holds unconditionally. -/
theorem hasProperFiber_of_hasForcedChainCondition_aleph_one
    {P : Type u} [Preorder P] [OrderTop P]
    {Q : P → Type u} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
    {F : FiberedForcing P Q}
    (hmix : F.HasAntichainMixing)
    (hforced : F.HasForcedChainCondition (Cardinal.aleph 1)) :
    F.HasProperFiber := fun x₀ ↦ by
  classical
  choose bWit hbWit using
    exists_countable_cover_of_hasForcedChainCondition_aleph_one hmix hforced
  let σ : F.FiberProperStrategy :=
    { move := fun _ hist k ↦ ⟨Set.range (bWit (hist k)), Set.countable_range _⟩ }
  refine ⟨σ, fun E ↦ ⟨x₀, le_rfl, fun k t _ ↦ ?_⟩⟩
  obtain ⟨t', ht't, n, ht'b, ht'E⟩ := hbWit (E k) t
  exact ⟨t', ht't, bWit (E k) n,
    Set.mem_iUnion₂.mpr ⟨k, le_rfl, Set.mem_range_self n⟩, ht'b, ht'E⟩

end FiberedForcing

/-- **Two-Step Properness for Forced-`ω`-Closed Fibers**: over `[Preorder P] [OrderTop P]
[IsProper P]`, if `F : FiberedForcing P Q` satisfies `HasAntichainMixing` and descending `ℕ`-chains
in `Q ⊤` admit lower bounds, then `TwoStep F` is proper. -/
theorem TwoStep.isProper_of_exists_lowerBound_nat
    {P : Type u} [Preorder P] [OrderTop P] [IsProper P]
    {Q : P → Type v} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
    {F : FiberedForcing P Q}
    (hmix : F.HasAntichainMixing)
    (hclosed : ∀ y : ℕ → Q ⊤, (∀ n : ℕ, y (n + 1) ≤ y n) →
      ∃ yStar : Q ⊤, ∀ n : ℕ, yStar ≤ y n) :
    IsProper (TwoStep F) :=
  TwoStep.isProper hmix (FiberedForcing.hasProperFiber_of_exists_lowerBound_nat hmix hclosed)

/-- **Two-Step Properness for Forced-`ccc` Fibers**: over `[Preorder P] [OrderTop P] [IsProper P]`,
if `F : FiberedForcing P Q` satisfies `HasAntichainMixing` and `HasForcedChainCondition ℵ₁`, then
`TwoStep F` is proper. -/
theorem TwoStep.isProper_of_hasForcedChainCondition_aleph_one
    {P : Type u} [Preorder P] [OrderTop P] [IsProper P]
    {Q : P → Type u} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
    {F : FiberedForcing P Q}
    (hmix : F.HasAntichainMixing)
    (hforced : F.HasForcedChainCondition (Cardinal.aleph 1)) :
    IsProper (TwoStep F) :=
  TwoStep.isProper hmix
    (FiberedForcing.hasProperFiber_of_hasForcedChainCondition_aleph_one hmix hforced)

end FiberCriteria

/-! ### 2. Principal Lower Cones and Boolean-Valued Cone Fibers -/

section BooleanCone

/-- Every principal lower cone `Set.Iic p₀` in a proper forcing preorder `P` is proper. -/
theorem isProper_Iic {P : Type u} [Preorder P] [IsProper P] (p₀ : P) :
    IsProper (Set.Iic p₀) := by
  rw [isProper_iff_forall_hasWinningProperStrategy]
  intro q₀
  obtain ⟨σ, hσ⟩ := IsProper.hasWinningProperStrategy q₀.val
  let liftDO : DenseOpenSet (Set.Iic p₀) → DenseOpenSet P := fun E ↦
    ⟨{r : P | (∃ hr : r ≤ p₀, (⟨r, hr⟩ : Set.Iic p₀) ∈ E.val) ∨ ¬ Compat r p₀},
      isDense_iff.mpr fun p ↦ by
        by_cases hcp : Compat p p₀
        · obtain ⟨r₁, hr₁p, hr₁p₀⟩ := compat_iff.mp hcp
          obtain ⟨r₂, hr₂r₁, hr₂E⟩ := isDense_iff.mp E.property.1 ⟨r₁, hr₁p₀⟩
          exact ⟨r₂.val, (Subtype.coe_le_coe.mpr hr₂r₁).trans hr₁p, Or.inl ⟨r₂.property, hr₂E⟩⟩
        · exact ⟨p, le_rfl, Or.inr hcp⟩,
      fun r s hsr hr ↦ hr.elim
        (fun ⟨hr₀, hrE⟩ ↦ Or.inl ⟨hsr.trans hr₀, E.property.2 (Subtype.mk_le_mk.mpr hsr) hrE⟩)
        fun hnc ↦ Or.inr fun hc ↦ hnc (hc.of_le_left hsr)⟩
  let τ : ProperStrategy (Set.Iic p₀) :=
    { move := fun n hist k ↦
        {u : Set.Iic p₀ | u.val ∈ σ.move n (fun j ↦ liftDO (hist j)) k ∧ u ∈ (hist k).val}
      countable_move := fun n hist k ↦
        ((σ.countable_move n (fun j ↦ liftDO (hist j)) k).preimage Subtype.val_injective).mono
          fun _ h ↦ h.1
      move_subset := fun _ _ _ _ h ↦ h.2 }
  refine ⟨τ, fun E ↦ ?_⟩
  obtain ⟨q, hqq₀, hq_win⟩ := hσ (fun m ↦ liftDO (E m))
  have hqp₀ : q ≤ p₀ := hqq₀.trans q₀.property
  refine ⟨⟨q, hqp₀⟩, Subtype.mk_le_mk.mpr hqq₀, fun k r hrq ↦ ?_⟩
  obtain ⟨s, hsU, hrs⟩ := hq_win k r.val (Subtype.coe_le_coe.mpr hrq)
  obtain ⟨n, hkn, hs_move⟩ := Set.mem_iUnion₂.mp hsU
  obtain ⟨w, hwr, hws⟩ := compat_iff.mp hrs
  have hwp₀ : w ≤ p₀ := hwr.trans r.property
  have hs_lift := σ.move_subset n (fun j ↦ liftDO (E j.val)) ⟨k, Nat.lt_succ_of_le hkn⟩ hs_move
  rcases hs_lift with ⟨hsp₀, hsE⟩ | hnc
  · exact ⟨⟨s, hsp₀⟩,
      Set.mem_iUnion₂.mpr ⟨n, hkn, hs_move, hsE⟩,
      compat_iff.mpr ⟨⟨w, hwp₀⟩, Subtype.mk_le_mk.mpr hwr, Subtype.mk_le_mk.mpr hws⟩⟩
  · exact False.elim (hnc (compat_iff.mpr ⟨w, hws, hwp₀⟩))

/-- Fiber condition over `p : P` in the relativized Boolean cone below `U : RegularOpenAlgebra S`
along `ψ : CompleteLatticeHom (RegularOpenAlgebra P) (RegularOpenAlgebra S)`. -/
@[ext]
structure BooleanConeCond {P : Type u} [Preorder P] {S : Type v} [Preorder S]
    (ψ : CompleteLatticeHom (RegularOpenAlgebra P) (RegularOpenAlgebra S))
    (U : RegularOpenAlgebra S) (p : P) : Type v where
  /-- Underlying regular-open element in `RegularOpenAlgebra S`. -/
  val : RegularOpenAlgebra S
  /-- Bound by `ψ (toRegularOpen p) ⊓ U`. -/
  le_cone : val ≤ ψ (toRegularOpen p) ⊓ U
  /-- Nonzero intersection against `ψ (toRegularOpen p')` for every `p' ≤ p`. -/
  inter_ne_bot : ∀ p' ≤ p, ψ (toRegularOpen p') ⊓ val ≠ ⊥

namespace BooleanConeCond

variable {P : Type u} [Preorder P] {S : Type v} [Preorder S]
  {ψ : CompleteLatticeHom (RegularOpenAlgebra P) (RegularOpenAlgebra S)}
  {U : RegularOpenAlgebra S}

/-- Partial order on `BooleanConeCond ψ U p` induced from `RegularOpenAlgebra S`. -/
instance instPartialOrder (p : P) : PartialOrder (BooleanConeCond ψ U p) where
  le w₁ w₂ := w₁.val ≤ w₂.val
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := BooleanConeCond.ext (le_antisymm h₁ h₂)

@[simp, grind =]
theorem le_iff {p : P} {w₁ w₂ : BooleanConeCond ψ U p} : w₁ ≤ w₂ ↔ w₁.val ≤ w₂.val := Iff.rfl

/-- Greatest element of `BooleanConeCond ψ U p` when `U` meets `ψ b` nontrivially for every
nonzero `b : RegularOpenAlgebra P`. -/
def topOfInterNeBot (hU : ∀ b : RegularOpenAlgebra P, b ≠ ⊥ → ψ b ⊓ U ≠ ⊥) (p : P) :
    BooleanConeCond ψ U p where
  val := ψ (toRegularOpen p) ⊓ U
  le_cone := le_rfl
  inter_ne_bot p' hp' := by
    have hle : ψ (toRegularOpen p') ≤ ψ (toRegularOpen p) :=
      OrderHomClass.mono ψ (toRegularOpen.monotone hp')
    rw [← inf_assoc, inf_eq_left.mpr hle]
    exact hU (toRegularOpen p') (toRegularOpen_ne_bot p')

/-- `OrderTop` instance on `BooleanConeCond ψ U p` when `Fact (∀ b, b ≠ ⊥ → ψ b ⊓ U ≠ ⊥)` holds. -/
instance instOrderTop [hU : Fact (∀ b : RegularOpenAlgebra P, b ≠ ⊥ → ψ b ⊓ U ≠ ⊥)] (p : P) :
    OrderTop (BooleanConeCond ψ U p) where
  top := topOfInterNeBot hU.out p
  le_top w := w.le_cone

@[simp]
theorem top_val [Fact (∀ b : RegularOpenAlgebra P, b ≠ ⊥ → ψ b ⊓ U ≠ ⊥)] (p : P) :
    (⊤ : BooleanConeCond ψ U p).val = ψ (toRegularOpen p) ⊓ U := rfl

/-- Every element of `BooleanConeCond ψ U p` is nonzero in `RegularOpenAlgebra S`. -/
theorem ne_bot {p : P} (w : BooleanConeCond ψ U p) : w.val ≠ ⊥ := fun hbot ↦
  w.inter_ne_bot p le_rfl (by rw [hbot, inf_bot_eq])

end BooleanConeCond

/-- Contravariant fibered forcing family of relativized Boolean cone conditions over `P`. -/
def booleanConeFiber {P : Type u} [Preorder P] {S : Type v} [Preorder S]
    (ψ : CompleteLatticeHom (RegularOpenAlgebra P) (RegularOpenAlgebra S))
    (U : RegularOpenAlgebra S)
    [Fact (∀ b : RegularOpenAlgebra P, b ≠ ⊥ → ψ b ⊓ U ≠ ⊥)] :
    FiberedForcing P (BooleanConeCond ψ U) where
  res {p' p} hp :=
    { toFun := fun w ↦
        { val := w.val ⊓ ψ (toRegularOpen p')
          le_cone := (inf_le_inf_right _ (w.le_cone.trans inf_le_right)).trans_eq
            (inf_comm U (ψ (toRegularOpen p')))
          inter_ne_bot := fun p'' hp'' ↦ by
            have hle : ψ (toRegularOpen p'') ≤ ψ (toRegularOpen p') :=
              OrderHomClass.mono ψ (toRegularOpen.monotone hp'')
            have heq : ψ (toRegularOpen p'') ⊓ (w.val ⊓ ψ (toRegularOpen p')) =
                ψ (toRegularOpen p'') ⊓ w.val := by
              calc ψ (toRegularOpen p'') ⊓ (w.val ⊓ ψ (toRegularOpen p'))
                  = (ψ (toRegularOpen p'') ⊓ ψ (toRegularOpen p')) ⊓ w.val := by ac_rfl
                _ = ψ (toRegularOpen p'') ⊓ w.val := by rw [inf_eq_left.mpr hle]
            rw [heq]
            exact w.inter_ne_bot p'' (hp''.trans hp) }
      monotone' := fun _ _ hle ↦
        BooleanConeCond.le_iff.mpr
          (inf_le_inf_right (ψ (toRegularOpen p')) (BooleanConeCond.le_iff.mp hle)) }
  res_refl _ w := by
    ext
    exact inf_eq_left.mpr (w.le_cone.trans inf_le_left)
  res_trans {p'' p' _} h₂ _ w := by
    ext
    change (w.val ⊓ ψ (toRegularOpen p')) ⊓ ψ (toRegularOpen p'') =
      w.val ⊓ ψ (toRegularOpen p'')
    rw [inf_assoc, inf_eq_right.mpr (OrderHomClass.mono ψ (toRegularOpen.monotone h₂))]
  res_top {p' p} hp := by
    ext
    change (ψ (toRegularOpen p) ⊓ U) ⊓ ψ (toRegularOpen p') = ψ (toRegularOpen p') ⊓ U
    rw [inf_right_comm, inf_eq_right.mpr (OrderHomClass.mono ψ (toRegularOpen.monotone hp))]

@[simp]
theorem booleanConeFiber_res_val {P : Type u} [Preorder P] {S : Type v} [Preorder S]
    {ψ : CompleteLatticeHom (RegularOpenAlgebra P) (RegularOpenAlgebra S)}
    {U : RegularOpenAlgebra S}
    [Fact (∀ b : RegularOpenAlgebra P, b ≠ ⊥ → ψ b ⊓ U ≠ ⊥)]
    {p' p : P} (hp : p' ≤ p) (w : BooleanConeCond ψ U p) :
    ((booleanConeFiber ψ U).res hp w).val = w.val ⊓ ψ (toRegularOpen p') := rfl

private lemma proj_inter_ne_bot_of_le {P : Type u} [Preorder P] {S : Type v} [Preorder S]
    {ψ : CompleteLatticeHom (RegularOpenAlgebra P) (RegularOpenAlgebra S)}
    {v : RegularOpenAlgebra S} {p : P}
    (hp : toRegularOpen p ≤ ψ.proj v) :
    ∀ p' ≤ p, ψ (toRegularOpen p') ⊓ v ≠ ⊥ := fun p' hp' hdisj ↦ by
  have hle_c : v ≤ ψ (toRegularOpen p')ᶜ := by
    rw [map_compl, le_compl_iff_disjoint_left, disjoint_iff]
    exact hdisj
  have hp'_le_c : toRegularOpen p' ≤ (toRegularOpen p')ᶜ :=
    (toRegularOpen.monotone hp').trans (hp.trans (ψ.proj_le_iff.mpr hle_c))
  exact toRegularOpen_ne_bot p' (le_bot_iff.mp ((le_inf le_rfl hp'_le_c).trans_eq inf_compl_eq_bot))

/-- **Properness of the Relativized Boolean Cone Two-Step Poset**: if `S` is proper and `U` meets
every nonzero `ψ b` nontrivially, then `TwoStep (booleanConeFiber ψ U)` is proper. -/
theorem isProper_twoStep_booleanConeFiber
    {P : Type u} [Preorder P] [OrderTop P]
    {S : Type v} [Preorder S] [IsProper S]
    (ψ : CompleteLatticeHom (RegularOpenAlgebra P) (RegularOpenAlgebra S))
    (U : RegularOpenAlgebra S)
    [hU : Fact (∀ b : RegularOpenAlgebra P, b ≠ ⊥ → ψ b ⊓ U ≠ ⊥)] :
    IsProper (TwoStep (booleanConeFiber ψ U)) := by
  let F := booleanConeFiber ψ U
  have hU_ne : U ≠ ⊥ := fun hbot ↦
    hU.out (toRegularOpen (⊤ : P)) (toRegularOpen_ne_bot ⊤) (by simp [hbot])
  have _ : IsProper (NonzeroRegularOpen S) := isProper_nonzeroRegularOpen_iff.mpr inferInstance
  let u₀ : NonzeroRegularOpen S := ⟨U, hU_ne⟩
  have _ : IsProper (Set.Iic u₀) := isProper_Iic u₀
  let π : TwoStep F → Set.Iic u₀ := fun q ↦
    let nro : NonzeroRegularOpen S := ⟨q.snd.val, q.snd.ne_bot⟩
    ⟨nro, show q.snd.val ≤ U from q.snd.le_cone.trans inf_le_right⟩
  have hπ : IsDenseEmbedding π := by
    refine ⟨fun q₁ q₂ hle ↦ ?_, fun q₁ q₂ hc ↦ ?_, isDense_iff.mpr fun target ↦ ?_⟩
    · exact show q₁.snd.val ≤ q₂.snd.val from (BooleanConeCond.le_iff.mp hle.2).trans inf_le_left
    · obtain ⟨z, hz₁, hz₂⟩ := compat_iff.mp hc
      let v : RegularOpenAlgebra S := z.val.val
      have hv_ne : v ≠ ⊥ := z.val.property
      have hv_le₁ : v ≤ q₁.snd.val := hz₁
      have hv_le₂ : v ≤ q₂.snd.val := hz₂
      have hv_U : v ≤ U := hv_le₁.trans (q₁.snd.le_cone.trans inf_le_right)
      have hproj_ne : ψ.proj v ≠ ⊥ := ψ.proj_ne_bot hv_ne
      have hproj₁ : ψ.proj v ≤ toRegularOpen q₁.fst :=
        ψ.proj_le_iff.mpr (hv_le₁.trans (q₁.snd.le_cone.trans inf_le_left))
      have hproj₂ : ψ.proj v ≤ toRegularOpen q₂.fst :=
        ψ.proj_le_iff.mpr (hv_le₂.trans (q₂.snd.le_cone.trans inf_le_left))
      obtain ⟨r₀, hr₀⟩ := exists_toRegularOpen_le hproj_ne
      obtain ⟨r₁, hr₁r₀, hr₁q₁⟩ :=
        compat_iff.mp ((toRegularOpen_le_iff.mp (hr₀.trans hproj₁)) r₀ le_rfl)
      obtain ⟨p₃, hp₃r₁, hp₃q₂⟩ := compat_iff.mp
        ((toRegularOpen_le_iff.mp ((toRegularOpen.monotone hr₁r₀).trans (hr₀.trans hproj₂)))
          r₁ le_rfl)
      have hp₃_proj : toRegularOpen p₃ ≤ ψ.proj v :=
        (toRegularOpen.monotone (hp₃r₁.trans hr₁r₀)).trans hr₀
      let w₃ : BooleanConeCond ψ U p₃ :=
        { val := v ⊓ ψ (toRegularOpen p₃)
          le_cone := (inf_comm v _).trans_le (inf_le_inf_left _ hv_U)
          inter_ne_bot := fun p' hp' ↦ by
            have hle : ψ (toRegularOpen p') ≤ ψ (toRegularOpen p₃) :=
              OrderHomClass.mono ψ (toRegularOpen.monotone hp')
            have heq : ψ (toRegularOpen p') ⊓ (v ⊓ ψ (toRegularOpen p₃)) =
                ψ (toRegularOpen p') ⊓ v := by
              calc ψ (toRegularOpen p') ⊓ (v ⊓ ψ (toRegularOpen p₃))
                  = (ψ (toRegularOpen p') ⊓ ψ (toRegularOpen p₃)) ⊓ v := by ac_rfl
                _ = ψ (toRegularOpen p') ⊓ v := by rw [inf_eq_left.mpr hle]
            rw [heq]
            exact proj_inter_ne_bot_of_le hp₃_proj p' hp' }
      exact compat_iff.mpr ⟨⟨p₃, w₃⟩,
        ⟨hp₃r₁.trans hr₁q₁, BooleanConeCond.le_iff.mpr (inf_le_inf_right _ hv_le₁)⟩,
        ⟨hp₃q₂, BooleanConeCond.le_iff.mpr (inf_le_inf_right _ hv_le₂)⟩⟩
    · let v : RegularOpenAlgebra S := target.val.val
      have hv_ne : v ≠ ⊥ := target.val.property
      have hv_U : v ≤ U := target.property
      obtain ⟨p, hp⟩ := exists_toRegularOpen_le (ψ.proj_ne_bot hv_ne)
      let w : BooleanConeCond ψ U p :=
        { val := v ⊓ ψ (toRegularOpen p)
          le_cone := (inf_comm v _).trans_le (inf_le_inf_left _ hv_U)
          inter_ne_bot := fun p' hp' ↦ by
            have hle : ψ (toRegularOpen p') ≤ ψ (toRegularOpen p) :=
              OrderHomClass.mono ψ (toRegularOpen.monotone hp')
            have heq : ψ (toRegularOpen p') ⊓ (v ⊓ ψ (toRegularOpen p)) =
                ψ (toRegularOpen p') ⊓ v := by
              calc ψ (toRegularOpen p') ⊓ (v ⊓ ψ (toRegularOpen p))
                  = (ψ (toRegularOpen p') ⊓ ψ (toRegularOpen p)) ⊓ v := by ac_rfl
                _ = ψ (toRegularOpen p') ⊓ v := by rw [inf_eq_left.mpr hle]
            rw [heq]
            exact proj_inter_ne_bot_of_le hp p' hp' }
      exact ⟨π ⟨p, w⟩, show v ⊓ ψ (toRegularOpen p) ≤ v from inf_le_left,
        Set.mem_range_self (f := π) (⟨p, w⟩ : TwoStep F)⟩
  exact hπ.isProper_iff.mpr inferInstance

private lemma inf_map_eq_bot_of_forall {P : Type u} [Preorder P] {S : Type v} [Preorder S]
    (ψ : CompleteLatticeHom (RegularOpenAlgebra P) (RegularOpenAlgebra S))
    (u : RegularOpenAlgebra S) (b : RegularOpenAlgebra P)
    (h : ∀ p' ∈ ((b : LowerSet P) : Set P), u ⊓ ψ (toRegularOpen p') = ⊥) :
    u ⊓ ψ b = ⊥ := by
  have hb : ψ b = ⨆ p' ∈ ((b : LowerSet P) : Set P), ψ (toRegularOpen p') := by
    conv_lhs => rw [eq_biSup_toRegularOpen b]
    simp only [map_iSup]
  rw [hb]
  simp_rw [inf_iSup_eq]
  exact iSup₂_eq_bot.mpr h

private theorem exists_twoStep_booleanCone_transfer_aux
    {P : Type u} [Preorder P] [OrderTop P]
    {S : Type u} [Preorder S] [IsProper S]
    {ι : Type u} [Preorder ι]
    (ψ : CompleteLatticeHom (RegularOpenAlgebra P) (RegularOpenAlgebra S))
    (U : RegularOpenAlgebra S)
    [Fact (∀ b : RegularOpenAlgebra P, b ≠ ⊥ → ψ b ⊓ U ≠ ⊥)]
    (J₀ : ι → RegularOpenAlgebra S)
    (W : ι → ι → ℕ → RegularOpenAlgebra P)
    (hcof₀ : ∀ γ : ι, U ≤ ⨆ α ≥ γ, J₀ α)
    (hpair₀ : ∀ ⦃α β : ι⦄, α ≠ β → J₀ α ⊓ J₀ β ⊓ U ≤ ⨆ n : ℕ, ψ (W α β n)) :
    ∃ (Q : P → Type u) (_ : ∀ p, Preorder (Q p)) (_ : ∀ p, OrderTop (Q p))
      (F : FiberedForcing P Q)
      (J : ι → RegularOpenAlgebra (TwoStep F)),
      IsProper (TwoStep F) ∧
      (∀ γ : ι, ⨆ α ≥ γ, J α = ⊤) ∧
      ∀ ⦃α β : ι⦄, α ≠ β →
        J α ⊓ J β ≤ ⨆ n : ℕ, (TwoStep.isCompleteEmbedding_inl F).regularOpenHom (W α β n) := by
  let F := booleanConeFiber ψ U
  have hsub_le : ∀ (q₀ : TwoStep F) (v : RegularOpenAlgebra S),
      v ≠ ⊥ → v ≤ q₀.snd.val → ∃ q ≤ q₀, q.snd.val ≤ v := fun q₀ v hv_ne hv_le ↦ by
    have hv_U : v ≤ U := hv_le.trans (q₀.snd.le_cone.trans inf_le_right)
    have hproj : ψ.proj v ≤ toRegularOpen q₀.fst :=
      ψ.proj_le_iff.mpr (hv_le.trans (q₀.snd.le_cone.trans inf_le_left))
    obtain ⟨r₀, hr₀⟩ := exists_toRegularOpen_le (ψ.proj_ne_bot hv_ne)
    obtain ⟨p, hpr₀, hpq₀⟩ :=
      compat_iff.mp ((toRegularOpen_le_iff.mp (hr₀.trans hproj)) r₀ le_rfl)
    have hp_proj : toRegularOpen p ≤ ψ.proj v := (toRegularOpen.monotone hpr₀).trans hr₀
    let w : BooleanConeCond ψ U p :=
      { val := v ⊓ ψ (toRegularOpen p)
        le_cone := (inf_comm v _).trans_le (inf_le_inf_left _ hv_U)
        inter_ne_bot := fun p' hp' ↦ by
          have hle : ψ (toRegularOpen p') ≤ ψ (toRegularOpen p) :=
            OrderHomClass.mono ψ (toRegularOpen.monotone hp')
          have heq : ψ (toRegularOpen p') ⊓ (v ⊓ ψ (toRegularOpen p)) =
              ψ (toRegularOpen p') ⊓ v := by
            calc ψ (toRegularOpen p') ⊓ (v ⊓ ψ (toRegularOpen p))
                = (ψ (toRegularOpen p') ⊓ ψ (toRegularOpen p)) ⊓ v := by ac_rfl
              _ = ψ (toRegularOpen p') ⊓ v := by rw [inf_eq_left.mpr hle]
          rw [heq]
          exact proj_inter_ne_bot_of_le hp_proj p' hp' }
    exact ⟨⟨p, w⟩, ⟨hpq₀, BooleanConeCond.le_iff.mpr (inf_le_inf_right _ hv_le)⟩, inf_le_left⟩
  let J : ι → RegularOpenAlgebra (TwoStep F) := fun α ↦
    ⨆ (q : TwoStep F) (_ : q.snd.val ≤ J₀ α), toRegularOpen q
  have hprop : IsProper (TwoStep F) := isProper_twoStep_booleanConeFiber ψ U
  refine ⟨BooleanConeCond ψ U, fun _ ↦ inferInstance, fun _ ↦ inferInstance, F, J, hprop,
    fun γ ↦ ?_, fun {α β} hne ↦ ?_⟩
  · by_contra hne_top
    have hc_ne : (⨆ α ≥ γ, J α)ᶜ ≠ ⊥ := fun hc ↦ hne_top (by simpa using congrArg Compl.compl hc)
    obtain ⟨q₀, hq₀⟩ := exists_toRegularOpen_le hc_ne
    have hle_sup : q₀.snd.val ≤ ⨆ α ≥ γ, J₀ α :=
      (q₀.snd.le_cone.trans inf_le_right).trans (hcof₀ γ)
    have hex_α : ∃ α ≥ γ, q₀.snd.val ⊓ J₀ α ≠ ⊥ := by
      by_contra! hall
      have hbot : q₀.snd.val = ⊥ := by
        calc q₀.snd.val = q₀.snd.val ⊓ ⨆ α ≥ γ, J₀ α := (inf_eq_left.mpr hle_sup).symm
          _ = ⨆ α ≥ γ, (q₀.snd.val ⊓ J₀ α) := by simp_rw [inf_iSup_eq]
          _ = ⊥ := iSup₂_eq_bot.mpr hall
      exact q₀.snd.ne_bot hbot
    obtain ⟨α, hαγ, hv_ne⟩ := hex_α
    obtain ⟨q, hqq₀, hqJ⟩ := hsub_le q₀ (q₀.snd.val ⊓ J₀ α) hv_ne inf_le_left
    have hq_le : toRegularOpen q ≤ ⨆ α' ≥ γ, J α' :=
      le_iSup₂_of_le α hαγ (le_iSup₂_of_le q (hqJ.trans inf_le_right) le_rfl)
    exact toRegularOpen_ne_bot q (le_bot_iff.mp
      ((le_inf hq_le ((toRegularOpen.monotone hqq₀).trans hq₀)).trans_eq inf_compl_eq_bot))
  · conv_lhs => rw [eq_biSup_toRegularOpen (J α ⊓ J β)]
    refine iSup₂_le fun r₀ hr₀ ↦ ?_
    have hr₀_le : toRegularOpen r₀ ≤ J α ⊓ J β := toRegularOpen_le_iff_mem.mpr hr₀
    by_contra hnot
    have hne_c : toRegularOpen r₀ ⊓
        (⨆ n : ℕ, (TwoStep.isCompleteEmbedding_inl F).regularOpenHom (W α β n))ᶜ ≠ ⊥ := by
      rw [← sdiff_eq]
      exact fun hbot ↦ hnot (sdiff_eq_bot_iff.mp hbot)
    obtain ⟨r₁, hr₁⟩ := exists_toRegularOpen_le hne_c
    obtain ⟨r₂, hr₂r₁, hr₂r₀⟩ :=
      compat_iff.mp ((toRegularOpen_le_iff.mp (hr₁.trans inf_le_left)) r₁ le_rfl)
    have hr₂_Jα : toRegularOpen r₂ ⊓ J α ≠ ⊥ := by
      rw [inf_eq_left.mpr (((toRegularOpen.monotone hr₂r₀).trans hr₀_le).trans inf_le_left)]
      exact toRegularOpen_ne_bot r₂
    have hex_qα : ∃ (q : TwoStep F), q.snd.val ≤ J₀ α ∧ toRegularOpen r₂ ⊓ toRegularOpen q ≠ ⊥ := by
      by_contra! hall
      exact hr₂_Jα (by simp only [J, inf_iSup_eq, iSup_eq_bot]; exact fun q hq ↦ hall q hq)
    obtain ⟨qα, hqα, hcα⟩ := hex_qα
    obtain ⟨r₃, hr₃r₂, hr₃qα⟩ := compat_iff.mp (toRegularOpen_inf_ne_bot_iff.mp hcα)
    have hr₃_α : r₃.snd.val ≤ J₀ α :=
      ((BooleanConeCond.le_iff.mp hr₃qα.2).trans inf_le_left).trans hqα
    have hr₃_Jβ : toRegularOpen r₃ ⊓ J β ≠ ⊥ := by
      rw [inf_eq_left.mpr ((((toRegularOpen.monotone (hr₃r₂.trans hr₂r₀)).trans hr₀_le)).trans
        inf_le_right)]
      exact toRegularOpen_ne_bot r₃
    have hex_qβ : ∃ (q : TwoStep F), q.snd.val ≤ J₀ β ∧ toRegularOpen r₃ ⊓ toRegularOpen q ≠ ⊥ := by
      by_contra! hall
      exact hr₃_Jβ (by simp only [J, inf_iSup_eq, iSup_eq_bot]; exact fun q hq ↦ hall q hq)
    obtain ⟨qβ, hqβ, hcβ⟩ := hex_qβ
    obtain ⟨r₄, hr₄r₃, hr₄qβ⟩ := compat_iff.mp (toRegularOpen_inf_ne_bot_iff.mp hcβ)
    have hr₄_α : r₄.snd.val ≤ J₀ α :=
      ((BooleanConeCond.le_iff.mp hr₄r₃.2).trans inf_le_left).trans hr₃_α
    have hr₄_β : r₄.snd.val ≤ J₀ β :=
      ((BooleanConeCond.le_iff.mp hr₄qβ.2).trans inf_le_left).trans hqβ
    have hr₄_U : r₄.snd.val ≤ U := r₄.snd.le_cone.trans inf_le_right
    have hr₄_W : r₄.snd.val ≤ ⨆ n : ℕ, ψ (W α β n) :=
      (le_inf (le_inf hr₄_α hr₄_β) hr₄_U).trans (hpair₀ hne)
    have hex_np : ∃ (n : ℕ), ∃ p' ∈ ((W α β n : LowerSet P) : Set P),
        r₄.snd.val ⊓ ψ (toRegularOpen p') ≠ ⊥ := by
      by_contra! hall
      have hbot : r₄.snd.val = ⊥ := by
        calc r₄.snd.val = r₄.snd.val ⊓ ⨆ n : ℕ, ψ (W α β n) := (inf_eq_left.mpr hr₄_W).symm
          _ = ⨆ n : ℕ, (r₄.snd.val ⊓ ψ (W α β n)) := inf_iSup_eq _ _
          _ = ⊥ := iSup_eq_bot.mpr fun n ↦
              inf_map_eq_bot_of_forall ψ r₄.snd.val (W α β n) (hall n)
      exact r₄.snd.ne_bot hbot
    obtain ⟨n, p', hp'W, hv_ne⟩ := hex_np
    let v : RegularOpenAlgebra S := r₄.snd.val ⊓ ψ (toRegularOpen p')
    have hv_proj : ψ.proj v ≤ toRegularOpen p' := ψ.proj_le_iff.mpr inf_le_right
    have hv_proj₄ : ψ.proj v ≤ toRegularOpen r₄.fst :=
      ψ.proj_le_iff.mpr (inf_le_left.trans (r₄.snd.le_cone.trans inf_le_left))
    obtain ⟨s₀, hs₀⟩ := exists_toRegularOpen_le (ψ.proj_ne_bot hv_ne)
    obtain ⟨s₁, hs₁s₀, hs₁p'⟩ :=
      compat_iff.mp ((toRegularOpen_le_iff.mp (hs₀.trans hv_proj)) s₀ le_rfl)
    obtain ⟨p₅, hp₅s₁, hp₅r₄⟩ := compat_iff.mp
      ((toRegularOpen_le_iff.mp ((toRegularOpen.monotone hs₁s₀).trans (hs₀.trans hv_proj₄)))
        s₁ le_rfl)
    have hp₅_proj : toRegularOpen p₅ ≤ ψ.proj v :=
      (toRegularOpen.monotone (hp₅s₁.trans hs₁s₀)).trans hs₀
    let w₅ : BooleanConeCond ψ U p₅ :=
      { val := v ⊓ ψ (toRegularOpen p₅)
        le_cone := (inf_comm v _).trans_le (inf_le_inf_left _ (inf_le_left.trans hr₄_U))
        inter_ne_bot := fun p'' hp'' ↦ by
          have hle : ψ (toRegularOpen p'') ≤ ψ (toRegularOpen p₅) :=
            OrderHomClass.mono ψ (toRegularOpen.monotone hp'')
          have heq : ψ (toRegularOpen p'') ⊓ (v ⊓ ψ (toRegularOpen p₅)) =
              ψ (toRegularOpen p'') ⊓ v := by
            calc ψ (toRegularOpen p'') ⊓ (v ⊓ ψ (toRegularOpen p₅))
                = (ψ (toRegularOpen p'') ⊓ ψ (toRegularOpen p₅)) ⊓ v := by ac_rfl
              _ = ψ (toRegularOpen p'') ⊓ v := by rw [inf_eq_left.mpr hle]
          rw [heq]
          exact proj_inter_ne_bot_of_le hp₅_proj p'' hp'' }
    let r₅ : TwoStep F := ⟨p₅, w₅⟩
    have hr₅_r₄ : r₅ ≤ r₄ := ⟨hp₅r₄, BooleanConeCond.le_iff.mpr (inf_le_inf_right _ inf_le_left)⟩
    have hr₅_inl : r₅ ≤ TwoStep.inl F p' := by
      refine ⟨hp₅s₁.trans hs₁p', BooleanConeCond.le_iff.mpr ?_⟩
      change v ⊓ ψ (toRegularOpen p₅) ≤ (ψ (toRegularOpen p') ⊓ U) ⊓ ψ (toRegularOpen p₅)
      exact inf_le_inf_right _ (le_inf inf_le_right (inf_le_left.trans hr₄_U))
    have hr₅_emb : toRegularOpen r₅ ≤
        ⨆ m : ℕ, (TwoStep.isCompleteEmbedding_inl F).regularOpenHom (W α β m) :=
      le_iSup_of_le n ((toRegularOpen.monotone hr₅_inl).trans
        (le_biSup (fun x ↦ toRegularOpen (TwoStep.inl F x)) hp'W))
    have hr₅_c : toRegularOpen r₅ ≤
        (⨆ m : ℕ, (TwoStep.isCompleteEmbedding_inl F).regularOpenHom (W α β m))ᶜ :=
      (toRegularOpen.monotone (((hr₅_r₄.trans hr₄r₃).trans hr₃r₂).trans hr₂r₁)).trans
        (hr₁.trans inf_le_right)
    exact toRegularOpen_ne_bot r₅
      (le_bot_iff.mp ((le_inf hr₅_emb hr₅_c).trans_eq inf_compl_eq_bot))

/-- **Boolean Cone Two-Step Transfer Theorem**: given `[Preorder P] [OrderTop P]`, a proper target
`[Preorder S] [IsProper S]` in `Type u`, `ψ : CompleteLatticeHom (RegularOpenAlgebra P)
(RegularOpenAlgebra S)`, `J₀ : ι → RegularOpenAlgebra S`, and `U : RegularOpenAlgebra S` meeting
every nonzero `ψ b` nontrivially, there exist a fibered forcing family `F : FiberedForcing P Q` with
`TwoStep F` proper and a family `J : ι → RegularOpenAlgebra (TwoStep F)` transferring cofinality on
`U` and pairwise bounds `J₀ i ⊓ J₀ j ⊓ U ≤ ⨆ n, ψ (W i j n)`. -/
theorem exists_twoStep_booleanCone_transfer
    {P : Type u} [Preorder P] [OrderTop P]
    {S : Type u} [Preorder S] [IsProper S]
    {ι : Type u} [Preorder ι]
    (ψ : CompleteLatticeHom (RegularOpenAlgebra P) (RegularOpenAlgebra S))
    (U : RegularOpenAlgebra S)
    (hU : ∀ b : RegularOpenAlgebra P, b ≠ ⊥ → ψ b ⊓ U ≠ ⊥)
    (J₀ : ι → RegularOpenAlgebra S)
    (W : ι → ι → ℕ → RegularOpenAlgebra P)
    (hcof₀ : ∀ γ : ι, U ≤ ⨆ α ≥ γ, J₀ α)
    (hpair₀ : ∀ ⦃α β : ι⦄, α ≠ β → J₀ α ⊓ J₀ β ⊓ U ≤ ⨆ n : ℕ, ψ (W α β n)) :
    ∃ (Q : P → Type u) (_ : ∀ p, Preorder (Q p)) (_ : ∀ p, OrderTop (Q p))
      (F : FiberedForcing P Q)
      (J : ι → RegularOpenAlgebra (TwoStep F)),
      IsProper (TwoStep F) ∧
      (∀ γ : ι, ⨆ α ≥ γ, J α = ⊤) ∧
      ∀ ⦃α β : ι⦄, α ≠ β →
        J α ⊓ J β ≤ ⨆ n : ℕ, (TwoStep.isCompleteEmbedding_inl F).regularOpenHom (W α β n) :=
  @exists_twoStep_booleanCone_transfer_aux P _ _ S _ _ ι _ ψ U ⟨hU⟩ J₀ W hcof₀ hpair₀

end BooleanCone

/-! ### 3. Boolean-Valued Countable Collapse Fiber -/

section BVCollapse

/-- Boolean-valued countable partial map condition over `p : P` with domain in `ω₁` and values in
`X`, bounded pointwise by `toRegularOpen p`. -/
@[ext]
structure BVCollapseCond (P : Type u) [Preorder P] (X : Type u) (p : P) : Type u where
  /-- Pointwise Boolean truth value `val ξ x` that the partial map sends `ξ` to `x`. -/
  val : (Ordinal.omega 1 : Ordinal.{u}).ToType → X → RegularOpenAlgebra P
  /-- Every truth value `val ξ x` is bounded by `toRegularOpen p`. -/
  le_base : ∀ ξ x, val ξ x ≤ toRegularOpen p
  /-- Distinct values at the same `ξ` have orthogonal Boolean truth values. -/
  pairwise_disj : ∀ ξ ⦃x₁ x₂ : X⦄, x₁ ≠ x₂ → val ξ x₁ ⊓ val ξ x₂ = ⊥
  /-- The Boolean domain `ξ ↦ ⨆ x, val ξ x` is `RegularOpenAlgebra P`-countable. -/
  booleanCountable_dom : IsBooleanCountable (fun ξ ↦ ⨆ x : X, val ξ x)

namespace BVCollapseCond

variable {P : Type u} [Preorder P] {X : Type u}

/-- Forcing partial order on `BVCollapseCond P X p`: `v ≤ u` means `v` extends `u`
(`∀ ξ x, u.val ξ x ≤ v.val ξ x`). -/
instance instPartialOrder (p : P) : PartialOrder (BVCollapseCond P X p) where
  le v u := ∀ ξ x, u.val ξ x ≤ v.val ξ x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ ξ x := (h₂ ξ x).trans (h₁ ξ x)
  le_antisymm _ _ h₁ h₂ := BVCollapseCond.ext (funext fun ξ ↦ funext fun x ↦
    le_antisymm (h₂ ξ x) (h₁ ξ x))

@[simp, grind =]
theorem le_iff {p : P} {v u : BVCollapseCond P X p} :
    v ≤ u ↔ ∀ ξ x, u.val ξ x ≤ v.val ξ x := Iff.rfl

/-- Greatest (empty) condition `⊤` of `BVCollapseCond P X p` sending all `(ξ, x)` to `⊥`. -/
instance instOrderTop (p : P) : OrderTop (BVCollapseCond P X p) where
  top :=
    { val := fun _ _ ↦ ⊥
      le_base := fun _ _ ↦ bot_le
      pairwise_disj := fun _ _ _ _ ↦ bot_inf_eq _
      booleanCountable_dom :=
        ⟨fun _ ↦ ∅, fun _ w ↦ False.elim w.property, fun _ ↦ Set.pairwise_empty _, fun _ ↦ by
            simp⟩ }
  le_top _ _ _ := bot_le

@[simp]
theorem top_val (p : P) (ξ : (Ordinal.omega 1 : Ordinal.{u}).ToType) (x : X) :
    (⊤ : BVCollapseCond P X p).val ξ x = ⊥ := rfl

end BVCollapseCond

/-- Pointwise monotonicity of `IsBooleanCountable`. -/
theorem isBooleanCountable_mono {B X : Type*} [CompleteBooleanAlgebra B]
    {μ ν : X → B} (hν : IsBooleanCountable ν) (hle : ∀ x, μ x ≤ ν x) :
    IsBooleanCountable μ := by
  obtain ⟨W, g, hdisj, hcov⟩ := hν
  exact ⟨W, g, hdisj, fun x ↦ (hle x).trans (hcov x)⟩

/-- Contravariant fibered forcing family of Boolean-valued countable partial maps from `ω₁` to `X`
over `P`. -/
def bvCollapseFiber (P : Type u) [Preorder P] (X : Type u) :
    FiberedForcing P (BVCollapseCond P X) where
  res {p' p} _ :=
    { toFun := fun u ↦
        { val := fun ξ x ↦ u.val ξ x ⊓ toRegularOpen p'
          le_base := fun _ _ ↦ inf_le_right
          pairwise_disj := fun ξ x₁ x₂ hne ↦ le_bot_iff.mp
            ((inf_le_inf inf_le_left inf_le_left).trans_eq (u.pairwise_disj ξ hne))
          booleanCountable_dom := isBooleanCountable_mono u.booleanCountable_dom
            fun ξ ↦ iSup_le fun x ↦ inf_le_left.trans (le_iSup (u.val ξ) x) }
      monotone' := fun _ _ hle ξ x ↦ inf_le_inf_right _ (hle ξ x) }
  res_refl p u := BVCollapseCond.ext (funext fun ξ ↦ funext fun x ↦
    inf_eq_left.mpr (u.le_base ξ x))
  res_trans {p'' p' _} h₂ _ u := BVCollapseCond.ext (funext fun ξ ↦ funext fun x ↦ by
    change (u.val ξ x ⊓ toRegularOpen p') ⊓ toRegularOpen p'' =
      u.val ξ x ⊓ toRegularOpen p''
    rw [inf_assoc, inf_eq_right.mpr (toRegularOpen.monotone h₂)])
  res_top {_ _} _ := BVCollapseCond.ext (funext fun _ ↦ funext fun _ ↦ bot_inf_eq _)

@[simp]
theorem bvCollapseFiber_res_val {P : Type u} [Preorder P] {X : Type u}
    {p' p : P} (hp : p' ≤ p) (u : BVCollapseCond P X p)
    (ξ : (Ordinal.omega 1 : Ordinal.{u}).ToType) (x : X) :
    ((bvCollapseFiber P X).res hp u).val ξ x = u.val ξ x ⊓ toRegularOpen p' := rfl

/-- `bvCollapseFiber P X` satisfies `HasAntichainMixing` over every forcing preorder `P`. -/
theorem hasAntichainMixing_bvCollapseFiber (P : Type u) [Preorder P] (X : Type u) :
    (bvCollapseFiber P X).HasAntichainMixing := by
  classical
  intro p u A hA hanti y hy
  let supA : RegularOpenAlgebra P := ⨆ a : A, toRegularOpen a.val
  have hanti_disj : ∀ ⦃a₁ a₂ : A⦄, a₁ ≠ a₂ → toRegularOpen a₁.val ⊓ toRegularOpen a₂.val = ⊥ :=
    fun a₁ a₂ hne ↦ disjoint_iff.mp (disjoint_toRegularOpen_iff.mpr
      (isAntichain_compat_iff.mp hanti a₁.property a₂.property (Subtype.ext_iff.not.mp hne)))
  let zVal : (Ordinal.omega 1 : Ordinal.{u}).ToType → X → RegularOpenAlgebra P :=
    fun ξ x ↦ (u.val ξ x ⊓ supAᶜ) ⊔ ⨆ a : A, (y a).val ξ x
  have hz_base : ∀ ξ x, zVal ξ x ≤ toRegularOpen p := fun ξ x ↦
    sup_le (inf_le_left.trans (u.le_base ξ x))
      (iSup_le fun a ↦ ((y a).le_base ξ x).trans (toRegularOpen.monotone (hA a.val a.property)))
  have hz_disj : ∀ ξ ⦃x₁ x₂ : X⦄, x₁ ≠ x₂ → zVal ξ x₁ ⊓ zVal ξ x₂ = ⊥ := fun ξ x₁ x₂ hne ↦ by
    have h1 : (u.val ξ x₁ ⊓ supAᶜ) ⊓ (u.val ξ x₂ ⊓ supAᶜ) = ⊥ :=
      le_bot_iff.mp ((inf_le_inf inf_le_left inf_le_left).trans_eq (u.pairwise_disj ξ hne))
    have h2 : ∀ a : A, (u.val ξ x₁ ⊓ supAᶜ) ⊓ (y a).val ξ x₂ = ⊥ := fun a ↦
      le_bot_iff.mp ((inf_le_inf inf_le_right (((y a).le_base ξ x₂).trans
        (le_iSup (fun b : A ↦ toRegularOpen b.val) a))).trans_eq compl_inf_eq_bot)
    have h3 : ∀ a : A, (y a).val ξ x₁ ⊓ (u.val ξ x₂ ⊓ supAᶜ) = ⊥ := fun a ↦
      le_bot_iff.mp ((inf_le_inf (((y a).le_base ξ x₁).trans
        (le_iSup (fun b : A ↦ toRegularOpen b.val) a)) inf_le_right).trans_eq inf_compl_eq_bot)
    have h4 : ∀ a₁ a₂ : A, (y a₁).val ξ x₁ ⊓ (y a₂).val ξ x₂ = ⊥ := fun a₁ a₂ ↦ by
      by_cases heq : a₁ = a₂
      · subst heq; exact (y a₁).pairwise_disj ξ hne
      · exact le_bot_iff.mp ((inf_le_inf ((y a₁).le_base ξ x₁) ((y a₂).le_base ξ x₂)).trans_eq
          (hanti_disj heq))
    refine le_bot_iff.mp ?_
    dsimp only [zVal]
    rw [inf_sup_left, inf_sup_right, inf_sup_right]
    apply sup_le <;> apply sup_le
    · exact h1.le
    · rw [iSup_inf_eq]; exact iSup_le fun a ↦ (h3 a).le
    · rw [inf_iSup_eq]; exact iSup_le fun a ↦ (h2 a).le
    · rw [iSup_inf_eq]; exact iSup_le fun a₁ ↦ by
        rw [inf_iSup_eq]; exact iSup_le fun a₂ ↦ (h4 a₁ a₂).le
  have hz_cnt : IsBooleanCountable (fun ξ ↦ ⨆ x : X, zVal ξ x) := by
    choose W g hW_disj hW_cov using fun a : A ↦ (y a).booleanCountable_dom
    let W' : ℕ → Set (RegularOpenAlgebra P) := fun n ↦
      {v | v ≠ ⊥ ∧ ∃ (a : A) (w : W a n), v = w.val ⊓ toRegularOpen a.val}
    have hW'_disj : ∀ n, (W' n).Pairwise Disjoint := fun n v₁ hv₁ v₂ hv₂ hne ↦ by
      obtain ⟨_, a₁, w₁, rfl⟩ := hv₁
      obtain ⟨_, a₂, w₂, rfl⟩ := hv₂
      by_cases ha : a₁ = a₂
      · subst ha
        have hw_ne : w₁.val ≠ w₂.val := fun h ↦ hne (congrArg (· ⊓ toRegularOpen a₁.val) h)
        exact (hW_disj a₁ n w₁.property w₂.property hw_ne).mono inf_le_left inf_le_left
      · exact (disjoint_iff.mpr (hanti_disj ha)).mono inf_le_right inf_le_right
    choose aOf wOf hvOf using fun (n : ℕ) (v : W' n) ↦ v.property.2
    have haOf_eq : ∀ (n : ℕ) (v : W' n) (a₀ : A) (w : W a₀ n),
        v.val = w.val ⊓ toRegularOpen a₀.val → g a₀ n w = g (aOf n v) n (wOf n v) :=
      fun n v a₀ w hv ↦ by
        have ha : a₀ = aOf n v := by
          by_contra hne
          exact v.property.1 (le_bot_iff.mp ((le_inf (hv.trans_le inf_le_right)
            ((hvOf n v).trans_le inf_le_right)).trans_eq (hanti_disj hne)))
        have hw_eq : HEq w (wOf n v) := by
          subst ha
          refine heq_of_eq (Subtype.ext ?_)
          by_contra hne
          exact v.property.1 (le_bot_iff.mp ((le_inf (hv.trans_le inf_le_left)
            ((hvOf n v).trans_le inf_le_left)).trans_eq
            (disjoint_iff.mp (hW_disj (aOf n v) n w.property (wOf n v).property hne))))
        cases ha; cases hw_eq; rfl
    let μ_y : (Ordinal.omega 1 : Ordinal.{u}).ToType → RegularOpenAlgebra P :=
      fun ξ ↦ ⨆ (a : A) (x : X), (y a).val ξ x
    have hμ_y : IsBooleanCountable μ_y := by
      refine ⟨W', fun n v ↦ g (aOf n v) n (wOf n v), hW'_disj, fun ξ ↦ iSup_le fun a ↦ ?_⟩
      have hdom_le : (⨆ x : X, (y a).val ξ x) ≤
          (⨆ (n : ℕ) (w : W a n) (_ : g a n w = ξ), w.val) ⊓ toRegularOpen a.val :=
        le_inf (hW_cov a ξ) (iSup_le fun x ↦ (y a).le_base ξ x)
      refine hdom_le.trans ?_
      simp_rw [iSup_inf_eq]
      refine iSup_le fun n ↦ iSup_le fun w ↦ iSup_le fun hg ↦ ?_
      by_cases hbot : w.val ⊓ toRegularOpen a.val = ⊥
      · simp [hbot]
      · let v : W' n := ⟨w.val ⊓ toRegularOpen a.val, hbot, a, w, rfl⟩
        exact le_iSup_of_le n (le_iSup₂_of_le v ((haOf_eq n v a w rfl).symm.trans hg) le_rfl)
    refine isBooleanCountable_mono
      (isBooleanCountable_sup u.booleanCountable_dom hμ_y) fun ξ ↦ iSup_le fun x ↦ ?_
    exact sup_le ((inf_le_left.trans (le_iSup (u.val ξ) x)).trans le_sup_left)
      ((iSup_le fun a ↦ le_iSup₂_of_le a x le_rfl).trans le_sup_right)
  let z : BVCollapseCond P X p := ⟨zVal, hz_base, hz_disj, hz_cnt⟩
  refine ⟨z, fun ξ x ↦ ?_, fun a ↦ ?_⟩
  · calc u.val ξ x = (u.val ξ x ⊓ supAᶜ) ⊔ (u.val ξ x ⊓ supA) := by
          rw [← inf_sup_left, compl_sup_eq_top, inf_top_eq]
      _ ≤ zVal ξ x := sup_le le_sup_left <| by
          rw [inf_iSup_eq]
          exact (iSup_le fun a ↦ (hy a ξ x).trans (le_iSup (fun b : A ↦ (y b).val ξ x) a)).trans
            le_sup_right
  · have hres : (bvCollapseFiber P X).res (hA a.val a.property) z = y a := by
      ext ξ x
      change zVal ξ x ⊓ toRegularOpen a.val = (y a).val ξ x
      have hc0 : (u.val ξ x ⊓ supAᶜ) ⊓ toRegularOpen a.val = ⊥ :=
        le_bot_iff.mp ((inf_le_inf inf_le_right
          (le_iSup (fun b : A ↦ toRegularOpen b.val) a)).trans_eq compl_inf_eq_bot)
      dsimp only [zVal]
      rw [inf_sup_right, hc0, bot_sup_eq, iSup_inf_eq]
      refine le_antisymm (iSup_le fun b ↦ ?_)
        (le_iSup_of_le a (inf_eq_left.mpr ((y a).le_base ξ x)).ge)
      by_cases hab : b = a
      · subst hab; exact inf_le_left
      · exact ((inf_le_inf_right _ ((y b).le_base ξ x)).trans_eq (hanti_disj hab)).trans bot_le
    exact ⟨hres.le, hres.ge⟩

/-- The top fiber `BVCollapseCond P X ⊤` over `[Preorder P] [OrderTop P]` is `ω`-closed. -/
instance instIsOmegaClosedBVCollapseCondTop (P : Type u) [Preorder P] [OrderTop P] (X : Type u) :
    IsOmegaClosed (BVCollapseCond P X ⊤) where
  exists_lowerBound_nat f hf := by
    let valStar : (Ordinal.omega 1 : Ordinal.{u}).ToType → X → RegularOpenAlgebra P :=
      fun ξ x ↦ ⨆ n : ℕ, (f n).val ξ x
    have hdisj : ∀ ξ ⦃x₁ x₂ : X⦄, x₁ ≠ x₂ → valStar ξ x₁ ⊓ valStar ξ x₂ = ⊥ :=
      fun ξ x₁ x₂ hne ↦ by
        simp only [valStar, iSup_inf_eq, inf_iSup_eq, iSup_eq_bot]
        intro m n
        let N := max m n
        exact le_bot_iff.mp ((inf_le_inf (hf (le_max_right m n) ξ x₁)
          (hf (le_max_left m n) ξ x₂)).trans_eq ((f N).pairwise_disj ξ hne))
    have hcnt : IsBooleanCountable (fun ξ ↦ ⨆ x : X, valStar ξ x) := by
      have heq : (fun ξ ↦ ⨆ x : X, valStar ξ x) =
          bvOmegaUnion (fun n ξ ↦ ⨆ x : X, (f n).val ξ x) := by
        ext ξ; simp only [valStar, bvOmegaUnion_apply]; exact iSup_comm
      rw [heq]
      exact isBooleanCountable_bvOmegaUnion fun n ↦ (f n).booleanCountable_dom
    exact ⟨⟨valStar, fun _ _ ↦ le_top.trans_eq (by simp), hdisj, hcnt⟩,
      fun n ξ x ↦ le_iSup (fun k ↦ (f k).val ξ x) n⟩

/-- Over any proper forcing preorder `[Preorder P] [OrderTop P] [IsProper P]`,
`TwoStep (bvCollapseFiber P X)` is proper. -/
instance instIsProperTwoStepBVCollapseFiber (P : Type u) [Preorder P] [OrderTop P] [IsProper P]
    (X : Type u) : IsProper (TwoStep (bvCollapseFiber P X)) :=
  TwoStep.isProper_of_exists_lowerBound_nat (hasAntichainMixing_bvCollapseFiber P X)
    fun y hy ↦ IsOmegaClosed.exists_lowerBound_nat y (antitone_nat_of_succ_le hy)

/-- **Relative Countable Antichain Decision Lifting over `bvCollapseFiber`**: for any `p₀ : P`,
`u₀ : BVCollapseCond P X p₀`, and sequence `E : ℕ → DenseOpenSet (TwoStep (bvCollapseFiber P X))`,
there exist `uStar ≤ u₀` in `BVCollapseCond P X p₀` and predense antichains `M n` below `p₀` in `P`
such that every `a ∈ M n` satisfies `(⟨a, res uStar⟩ : TwoStep (bvCollapseFiber P X)) ∈ (E n).1`. -/
theorem exists_antichain_seq_bvCollapseFiber
    {P : Type u} [Preorder P] [OrderTop P] {X : Type u}
    (p₀ : P) (u₀ : BVCollapseCond P X p₀)
    (E : ℕ → DenseOpenSet (TwoStep (bvCollapseFiber P X))) :
    ∃ (uStar : BVCollapseCond P X p₀), uStar ≤ u₀ ∧
      ∃ (M : ℕ → Set P) (hM_le : ∀ n a, a ∈ M n → a ≤ p₀),
        (∀ n, IsAntichain Compat (M n)) ∧
        (∀ n, IsPredenseBelow p₀ (M n)) ∧
        ∀ (n : ℕ) (a : P) (ha : a ∈ M n),
          (⟨a, (bvCollapseFiber P X).res (hM_le n a ha) uStar⟩ :
            TwoStep (bvCollapseFiber P X)) ∈ (E n).val := by
  let F := bvCollapseFiber P X
  let hmix := hasAntichainMixing_bvCollapseFiber P X
  have hstep : ∀ (n : ℕ) (u : BVCollapseCond P X p₀),
      ∃ (uNext : BVCollapseCond P X p₀), uNext ≤ u ∧
        ∃ (A : Set P) (hAle : ∀ a ∈ A, a ≤ p₀),
          IsAntichain Compat A ∧ IsPredenseBelow p₀ A ∧
          ∀ (a : P) (ha : a ∈ A), (⟨a, F.res (hAle a ha) uNext⟩ : TwoStep F) ∈ (E n).val :=
    fun n u ↦ by
      let S₀ : Set P := {a : P | ∃ ha : a ≤ p₀, ∃ w : BVCollapseCond P X a,
        w ≤ F.res ha u ∧ (⟨a, w⟩ : TwoStep F) ∈ (E n).val}
      have hS₀_low : IsLowerSet S₀ := by
        rintro a b hba ⟨hap₀, w, hw, hwE⟩
        exact ⟨hba.trans hap₀, F.res hba w,
          ((F.res hba).monotone hw).trans_eq (F.res_trans hba hap₀ u),
          (E n).property.2 ⟨hba, le_rfl⟩ hwE⟩
      obtain ⟨A, hAS₀, hA_anti, hA_meet⟩ := exists_maxAntichain_in_lowerSet hS₀_low
      have hAle : ∀ a ∈ A, a ≤ p₀ := fun a ha ↦ (hAS₀ ha).1
      have hA_pre : IsPredenseBelow p₀ A := isPredenseBelow_iff.mpr fun r hrp₀ ↦ by
        obtain ⟨t, ht, htE⟩ := isDense_iff.mp (E n).property.1 ⟨r, F.res hrp₀ u⟩
        have htS₀ : t.fst ∈ S₀ :=
          ⟨ht.1.trans hrp₀, t.snd, ht.2.trans_eq (F.res_trans ht.1 hrp₀ u), htE⟩
        obtain ⟨a, haA, hca⟩ := hA_meet t.fst htS₀
        exact ⟨a, haA, hca.of_le_left ht.1⟩
      choose wWit hwWit_le hwWit_E using fun a : A ↦ (hAS₀ a.property).2
      obtain ⟨uNext, huNext_le, huNext_eq⟩ := hmix p₀ u A hAle hA_anti wWit hwWit_le
      refine ⟨uNext, huNext_le, A, hAle, hA_anti, hA_pre, fun a ha ↦ ?_⟩
      have hle_w : (⟨a, F.res (hAle a ha) uNext⟩ : TwoStep F) ≤ ⟨a, wWit ⟨a, ha⟩⟩ :=
        ⟨le_rfl, (huNext_eq ⟨a, ha⟩).1.trans_eq (F.res_refl a _).symm⟩
      exact (E n).property.2 hle_w (hwWit_E ⟨a, ha⟩)
  choose nextU hnextU_le stepA hstepA_le hstepA_anti hstepA_pre hstepA_E using hstep
  let uSeq : ℕ → BVCollapseCond P X p₀ := Nat.rec u₀ fun n cur ↦ nextU n cur
  let liftTop : BVCollapseCond P X p₀ → BVCollapseCond P X ⊤ := fun u ↦
    ⟨u.val, fun _ _ ↦ le_top.trans_eq (by simp), u.pairwise_disj, u.booleanCountable_dom⟩
  have hanti_top : Antitone (fun n ↦ liftTop (uSeq n)) :=
    antitone_nat_of_succ_le fun n ↦ hnextU_le n (uSeq n)
  obtain ⟨uTop, huTop⟩ := IsOmegaClosed.exists_lowerBound_nat (fun n ↦ liftTop (uSeq n)) hanti_top
  let uStar : BVCollapseCond P X p₀ := F.res le_top uTop
  have huStar_seq : ∀ n : ℕ, uStar ≤ uSeq n := fun n ξ x ↦
    le_inf (huTop n ξ x) ((uSeq n).le_base ξ x)
  refine ⟨uStar, huStar_seq 0, fun n ↦ stepA n (uSeq n), fun n ↦ hstepA_le n (uSeq n),
    fun n ↦ hstepA_anti n (uSeq n), fun n ↦ hstepA_pre n (uSeq n), fun n a ha ↦ ?_⟩
  have hle : (⟨a, F.res (hstepA_le n (uSeq n) a ha) uStar⟩ : TwoStep F) ≤
      ⟨a, F.res (hstepA_le n (uSeq n) a ha) (uSeq (n + 1))⟩ :=
    ⟨le_rfl, ((F.res _).monotone (huStar_seq (n + 1))).trans_eq (F.res_refl a _).symm⟩
  exact (E n).property.2 hle (hstepA_E n (uSeq n) a ha)

/-- **Relative No-New-Reals Theorem for `bvCollapseFiber`**: every countable sequence
`w : ℕ → RegularOpenAlgebra (TwoStep (bvCollapseFiber P X))` agrees below a fiber-only
strengthening `⟨t₀.fst, uStar⟩ ≤ t₀` with the Boolean lift of a base sequence
`w₀ : ℕ → RegularOpenAlgebra P`. -/
theorem exists_regularOpen_seq_eq_bvCollapseFiber
    {P : Type u} [Preorder P] [OrderTop P] {X : Type u}
    (t₀ : TwoStep (bvCollapseFiber P X))
    (w : ℕ → RegularOpenAlgebra (TwoStep (bvCollapseFiber P X))) :
    ∃ (uStar : BVCollapseCond P X t₀.fst), uStar ≤ t₀.snd ∧
      ∃ w₀ : ℕ → RegularOpenAlgebra P, ∀ n : ℕ,
        toRegularOpen (⟨t₀.fst, uStar⟩ : TwoStep (bvCollapseFiber P X)) ⊓ w n =
          toRegularOpen (⟨t₀.fst, uStar⟩ : TwoStep (bvCollapseFiber P X)) ⊓
            (TwoStep.isCompleteEmbedding_inl (bvCollapseFiber P X)).regularOpenHom (w₀ n) := by
  classical
  let F := bvCollapseFiber P X
  let emb := TwoStep.isCompleteEmbedding_inl F
  let E : ℕ → DenseOpenSet (TwoStep F) := fun n ↦
    ⟨{t : TwoStep F | toRegularOpen t ≤ w n ∨ toRegularOpen t ≤ (w n)ᶜ},
      isDense_iff.mpr fun t ↦ by
        by_cases h : toRegularOpen t ⊓ w n = ⊥
        · exact ⟨t, le_rfl, Or.inr (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr h))⟩
        · obtain ⟨s, hs⟩ := exists_toRegularOpen_le h
          obtain ⟨r, hrs, hrt⟩ :=
            compat_iff.mp ((toRegularOpen_le_iff.mp (hs.trans inf_le_left)) s le_rfl)
          exact ⟨r, hrt, Or.inl ((toRegularOpen.monotone hrs).trans (hs.trans inf_le_right))⟩,
      fun r s hsr hr ↦ hr.elim
        (fun h ↦ Or.inl ((toRegularOpen.monotone hsr).trans h))
        fun h ↦ Or.inr ((toRegularOpen.monotone hsr).trans h)⟩
  obtain ⟨uStar, huStar, M, hM_le, hM_anti, hM_pre, hM_E⟩ :=
    exists_antichain_seq_bvCollapseFiber t₀.fst t₀.snd E
  let qStar : TwoStep F := ⟨t₀.fst, uStar⟩
  let w₀ : ℕ → RegularOpenAlgebra P := fun n ↦
    ⨆ (a : P) (ha : a ∈ M n)
      (_ : toRegularOpen (⟨a, F.res (hM_le n a ha) uStar⟩ : TwoStep F) ≤ w n),
      toRegularOpen a
  refine ⟨uStar, huStar, w₀, fun n ↦ ?_⟩
  have hanti_disj : ∀ ⦃a₁ a₂ : P⦄, a₁ ∈ M n → a₂ ∈ M n → a₁ ≠ a₂ →
      toRegularOpen a₁ ⊓ toRegularOpen a₂ = ⊥ := fun a₁ a₂ h₁ h₂ hne ↦
    disjoint_iff.mp (disjoint_toRegularOpen_iff.mpr
      (isAntichain_compat_iff.mp (hM_anti n) h₁ h₂ hne))
  have hcover : toRegularOpen qStar ≤
      ⨆ (a : P) (ha : a ∈ M n), toRegularOpen (⟨a, F.res (hM_le n a ha) uStar⟩ : TwoStep F) := by
    let S_M : Set (TwoStep F) :=
      {q | ∃ (a : P) (ha : a ∈ M n), q = ⟨a, F.res (hM_le n a ha) uStar⟩}
    have hpre_S : IsPredenseBelow qStar S_M := fun r hr ↦ by
      obtain ⟨a, ha, hca⟩ := isPredenseBelow_iff.mp (hM_pre n) r.fst hr.1
      obtain ⟨p₁, hp₁r, hp₁a⟩ := compat_iff.mp hca
      refine ⟨⟨a, F.res (hM_le n a ha) uStar⟩, ⟨a, ha, rfl⟩, ?_⟩
      exact compat_iff.mpr ⟨⟨p₁, F.res hp₁r r.snd⟩, ⟨hp₁r, le_rfl⟩,
        ⟨hp₁a, ((F.res hp₁r).monotone hr.2).trans_eq
          ((F.res_trans hp₁r hr.1 uStar).trans (F.res_trans hp₁a (hM_le n a ha) uStar).symm)⟩⟩
    refine (isPredenseBelow_iff_toRegularOpen_le_biSup.mp hpre_S).trans ?_
    refine iSup₂_le fun q ⟨a, ha, hq⟩ ↦ ?_
    rw [hq]
    exact le_iSup₂_of_le a ha le_rfl
  refine le_antisymm ?_ ?_
  · calc toRegularOpen qStar ⊓ w n
        ≤ (⨆ (a : P) (ha : a ∈ M n),
            toRegularOpen (⟨a, F.res (hM_le n a ha) uStar⟩ : TwoStep F)) ⊓ w n :=
          inf_le_inf_right _ hcover
      _ ≤ toRegularOpen qStar ⊓ emb.regularOpenHom (w₀ n) := by
          simp_rw [iSup_inf_eq]
          refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
          let qa : TwoStep F := ⟨a, F.res (hM_le n a ha) uStar⟩
          have hqa_qStar : qa ≤ qStar := ⟨hM_le n a ha, le_rfl⟩
          have hE_qa : toRegularOpen qa ≤ w n ∨ toRegularOpen qa ≤ (w n)ᶜ := hM_E n a ha
          rcases hE_qa with hle_w | hle_c
          · have ha_w₀ : toRegularOpen a ≤ w₀ n :=
              le_iSup₂_of_le a ha (le_iSup_of_le hle_w le_rfl)
            have hqa_inl : qa ≤ TwoStep.inl F a := ⟨le_rfl, le_top.trans_eq (F.res_top le_rfl).symm⟩
            exact le_inf (inf_le_left.trans (toRegularOpen.monotone hqa_qStar))
              (inf_le_left.trans (((toRegularOpen.monotone hqa_inl).trans
                (emb.toRegularOpen_le_regularOpenHom a)).trans
                (OrderHomClass.mono emb.regularOpenHom ha_w₀)))
          · exact ((inf_le_inf_right _ hle_c).trans_eq compl_inf_eq_bot).trans bot_le
  · calc toRegularOpen qStar ⊓ emb.regularOpenHom (w₀ n)
        ≤ (⨆ (a : P) (ha : a ∈ M n),
            toRegularOpen (⟨a, F.res (hM_le n a ha) uStar⟩ : TwoStep F)) ⊓
            emb.regularOpenHom (w₀ n) := inf_le_inf_right _ hcover
      _ ≤ toRegularOpen qStar ⊓ w n := by
          have hw₀_hom : emb.regularOpenHom (w₀ n) =
              ⨆ (a : P) (ha : a ∈ M n)
                (_ : toRegularOpen (⟨a, F.res (hM_le n a ha) uStar⟩ : TwoStep F) ≤ w n),
                emb.regularOpenHom (toRegularOpen a) := by
            simp only [w₀, map_iSup]
          rw [hw₀_hom]
          simp_rw [iSup_inf_eq, inf_iSup_eq]
          refine iSup_le fun a₁ ↦ iSup_le fun ha₁ ↦ iSup_le fun a₂ ↦ iSup_le fun ha₂ ↦
            iSup_le fun hle₂ ↦ ?_
          let qa₁ : TwoStep F := ⟨a₁, F.res (hM_le n a₁ ha₁) uStar⟩
          have hqa₁_inl_le : qa₁ ≤ TwoStep.inl F a₁ :=
            ⟨le_rfl, le_top.trans_eq (F.res_top le_rfl).symm⟩
          have hqa₁_inl : toRegularOpen qa₁ ≤ emb.regularOpenHom (toRegularOpen a₁) :=
            (toRegularOpen.monotone hqa₁_inl_le).trans (emb.toRegularOpen_le_regularOpenHom a₁)
          by_cases heq : a₁ = a₂
          · subst heq
            exact le_inf (inf_le_left.trans (toRegularOpen.monotone ⟨hM_le n a₁ ha₁, le_rfl⟩))
              (inf_le_left.trans hle₂)
          · have hbot : emb.regularOpenHom (toRegularOpen a₁) ⊓
                emb.regularOpenHom (toRegularOpen a₂) = ⊥ := by
              rw [← map_inf, hanti_disj ha₁ ha₂ heq, map_bot]
            exact ((inf_le_inf_right _ hqa₁_inl).trans_eq hbot).trans bot_le

/-- Boolean truth value in `RegularOpenAlgebra (TwoStep (bvCollapseFiber P X))` that the generic
collapse map evaluates at `ζ` to `x`. -/
def bvCollapseEval {P : Type u} [Preorder P] {X : Type u}
    (ζ : (Ordinal.omega 1 : Ordinal.{u}).ToType) (x : X) :
    RegularOpenAlgebra (TwoStep (bvCollapseFiber P X)) :=
  ⨆ (t : TwoStep (bvCollapseFiber P X)) (_ : toRegularOpen t.fst ≤ t.snd.val ζ x),
    toRegularOpen t

/-- Single-valuedness of `bvCollapseEval`: distinct values `x₁ ≠ x₂` at the same `ζ` are
orthogonal in `RegularOpenAlgebra (TwoStep (bvCollapseFiber P X))`. -/
theorem bvCollapseEval_inf_eq_bot_of_ne {P : Type u} [Preorder P] {X : Type u}
    (ζ : (Ordinal.omega 1 : Ordinal.{u}).ToType) {x₁ x₂ : X} (hne : x₁ ≠ x₂) :
    bvCollapseEval (P := P) ζ x₁ ⊓ bvCollapseEval (P := P) ζ x₂ = ⊥ := by
  rw [bvCollapseEval, bvCollapseEval]
  simp_rw [iSup_inf_eq, inf_iSup_eq]
  refine iSup_eq_bot.mpr fun t₁ ↦ iSup_eq_bot.mpr fun ht₁ ↦
    iSup_eq_bot.mpr fun t₂ ↦ iSup_eq_bot.mpr fun ht₂ ↦ ?_
  by_contra hc_ne
  obtain ⟨r, hrt₁, hrt₂⟩ := compat_iff.mp (toRegularOpen_inf_ne_bot_iff.mp hc_ne)
  have h1 : toRegularOpen r.fst ≤ r.snd.val ζ x₁ :=
    (le_inf ((toRegularOpen.monotone hrt₁.1).trans ht₁) le_rfl).trans (hrt₁.2 ζ x₁)
  have h2 : toRegularOpen r.fst ≤ r.snd.val ζ x₂ :=
    (le_inf ((toRegularOpen.monotone hrt₂.1).trans ht₂) le_rfl).trans (hrt₂.2 ζ x₂)
  exact toRegularOpen_ne_bot r.fst
    (le_bot_iff.mp ((le_inf h1 h2).trans_eq (r.snd.pairwise_disj ζ hne)))

/-- **Surjectivity Density of `bvCollapseEval`**: over `[Preorder P] [IsProper P]`,
every condition `t₀ : TwoStep (bvCollapseFiber P X)` and target element `x₀ : X` admit `t₁ ≤ t₀`
and `ζ : (Ordinal.omega 1).ToType` forcing `bvCollapseEval ζ x₀`. -/
theorem exists_le_bvCollapseEval {P : Type u} [Preorder P] [IsProper P]
    {X : Type u} (t₀ : TwoStep (bvCollapseFiber P X)) (x₀ : X) :
    ∃ (t₁ : TwoStep (bvCollapseFiber P X)), t₁ ≤ t₀ ∧
      ∃ ζ : (Ordinal.omega 1 : Ordinal.{u}).ToType,
        toRegularOpen t₁ ≤ bvCollapseEval ζ x₀ := by
  classical
  let Ω := (Ordinal.omega 1 : Ordinal.{u}).ToType
  obtain ⟨ω₀⟩ := Ordinal.nonempty_omegaOneToType.{u}
  obtain ⟨W, g, hW_disj, hW_cov⟩ := t₀.snd.booleanCountable_dom
  let R : ℕ → P → Ω → Prop := fun n p α ↦
    (∃ w : W n, toRegularOpen p ≤ w.val ∧ g n w = α) ∨ toRegularOpen p ≤ (sSup (W n))ᶜ
  have hR_persist : ∀ n {p q : P} {α : Ω}, q ≤ p → R n p α → R n q α :=
    fun _ {_ _ _} hqp hR ↦ hR.elim
      (fun ⟨w, hw, hg⟩ ↦ Or.inl ⟨w, (toRegularOpen.monotone hqp).trans hw, hg⟩)
      fun hc ↦ Or.inr ((toRegularOpen.monotone hqp).trans hc)
  have hR_dense : ∀ n (p : P), ∃ q ≤ p, ∃ α : Ω, R n q α := fun n p ↦ by
    by_cases hbot : toRegularOpen p ⊓ sSup (W n) = ⊥
    · exact ⟨p, le_rfl, ω₀, Or.inr (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hbot))⟩
    · rw [sSup_eq_iSup', inf_iSup_eq] at hbot
      have hex : ∃ w : W n, toRegularOpen p ⊓ w.val ≠ ⊥ := by
        by_contra! hall; exact hbot (iSup_eq_bot.mpr hall)
      obtain ⟨w, hpw⟩ := hex
      obtain ⟨s, hs⟩ := exists_toRegularOpen_le hpw
      obtain ⟨q, hqs, hqp⟩ :=
        compat_iff.mp ((toRegularOpen_le_iff.mp (hs.trans inf_le_left)) s le_rfl)
      exact ⟨q, hqp, g n w, Or.inl ⟨w, (toRegularOpen.monotone hqs).trans (hs.trans inf_le_right),
        rfl⟩⟩
  obtain ⟨p₁, hp₁, A, hA_cov⟩ :=
    IsProper.exists_countableSubset_covering R hR_persist hR_dense t₀.fst
  obtain ⟨ζ, hζ_gt⟩ := Ordinal.exists_gt_of_countable_omegaOneToType
    (Set.CountableSubset.countable_coe A)
  have hζ_bot : ∀ x : X, t₀.snd.val ζ x ⊓ toRegularOpen p₁ = ⊥ := fun x ↦ by
    refine le_bot_iff.mp ((inf_le_inf_right _ ((le_iSup (t₀.snd.val ζ) x).trans (hW_cov ζ))).trans
      ?_)
    simp_rw [iSup_inf_eq]
    refine iSup_le fun n ↦ iSup_le fun w ↦ iSup_le fun hgw ↦ ?_
    by_contra hnot_le
    have hne_bot : w.val ⊓ toRegularOpen p₁ ≠ ⊥ := fun h0 ↦ hnot_le h0.le
    obtain ⟨r₀, hr₀⟩ := exists_toRegularOpen_le hne_bot
    obtain ⟨r₁, hr₁r₀, hr₁p₁⟩ :=
      compat_iff.mp ((toRegularOpen_le_iff.mp (hr₀.trans inf_le_right)) r₀ le_rfl)
    obtain ⟨s, hsr₁, α, hαA, hRs⟩ := hA_cov n r₁ hr₁p₁
    have hs_w : toRegularOpen s ≤ w.val :=
      (toRegularOpen.monotone (hsr₁.trans hr₁r₀)).trans (hr₀.trans inf_le_left)
    rcases hRs with ⟨w', hw', hgw'⟩ | hsc
    · have hww' : w = w' := Subtype.ext <| by
        by_contra hne
        exact toRegularOpen_ne_bot s
          (le_bot_iff.mp ((le_inf hs_w hw').trans_eq (disjoint_iff.mp
              (hW_disj n w.property w'.property hne))))
      have hα_eq : ζ = α := hgw.symm.trans (hww' ▸ hgw')
      exact lt_irrefl ζ (hα_eq ▸ hζ_gt α hαA)
    · exact toRegularOpen_ne_bot s
        (le_bot_iff.mp ((le_inf (hs_w.trans (le_sSup w.property)) hsc).trans_eq inf_compl_eq_bot))
  let newVal : Ω → X → RegularOpenAlgebra P := fun ξ x ↦
    if ξ = ζ then (if x = x₀ then toRegularOpen p₁ else ⊥)
    else t₀.snd.val ξ x ⊓ toRegularOpen p₁
  have hnew_base : ∀ ξ x, newVal ξ x ≤ toRegularOpen p₁ := fun ξ x ↦ by
    dsimp only [newVal]; split_ifs <;> simp [inf_le_right]
  have hnew_disj : ∀ ξ ⦃x₁ x₂ : X⦄, x₁ ≠ x₂ → newVal ξ x₁ ⊓ newVal ξ x₂ = ⊥ :=
    fun ξ x₁ x₂ hne ↦ by
      dsimp only [newVal]
      split_ifs with hξ hx₁ hx₂
      · exact False.elim (hne (hx₁.trans hx₂.symm))
      · simp
      · simp
      · simp
      · exact le_bot_iff.mp ((inf_le_inf inf_le_left inf_le_left).trans_eq
          (t₀.snd.pairwise_disj ξ hne))
  have hnew_cnt : IsBooleanCountable (fun ξ ↦ ⨆ x : X, newVal ξ x) :=
    isBooleanCountable_mono
      (isBooleanCountable_sup t₀.snd.booleanCountable_dom
        (isBooleanCountable_bvCheckSet (B := RegularOpenAlgebra P) (Set.countable_singleton ζ)))
      fun ξ ↦ iSup_le fun x ↦ by
        dsimp only [newVal]
        by_cases hξ : ξ = ζ
        · subst hξ
          refine le_trans ?_ le_sup_right
          rw [bvCheckSet_of_mem (Set.mem_singleton ξ)]
          exact le_top
        · rw [ite_eq_right hξ]
          exact (inf_le_left.trans (le_iSup (t₀.snd.val ξ) x)).trans le_sup_left
  let u₁ : BVCollapseCond P X p₁ := ⟨newVal, hnew_base, hnew_disj, hnew_cnt⟩
  let t₁ : TwoStep (bvCollapseFiber P X) := ⟨p₁, u₁⟩
  have ht₁_t₀ : t₁ ≤ t₀ := ⟨hp₁, fun ξ x ↦ by
    change t₀.snd.val ξ x ⊓ toRegularOpen p₁ ≤ newVal ξ x
    dsimp only [newVal]
    by_cases hξ : ξ = ζ
    · subst hξ; rw [hζ_bot x]; exact bot_le
    · rw [ite_eq_right hξ]⟩
  have ht₁_eval : toRegularOpen t₁ ≤ bvCollapseEval ζ x₀ := by
    have hval : toRegularOpen t₁.fst ≤ t₁.snd.val ζ x₀ := by
      change toRegularOpen p₁ ≤ newVal ζ x₀
      simp [newVal]
    exact le_iSup₂_of_le t₁ hval le_rfl
  exact ⟨t₁, ht₁_t₀, ζ, ht₁_eval⟩

/-- Concrete `[Nontrivial]` witness: `TwoStep (bvCollapseFiber BinaryTreeCond Bool)` is nontrivial
and proper. -/
theorem nontrivial_isProper_twoStep_bvCollapseFiber_binaryTreeCond :
    Nontrivial (TwoStep (bvCollapseFiber BinaryTreeCond Bool)) ∧
      IsProper (TwoStep (bvCollapseFiber BinaryTreeCond Bool)) := by
  have hnontriv : Nontrivial (TwoStep (bvCollapseFiber BinaryTreeCond Bool)) :=
    ⟨⟨⊤, ⊤⟩, ⟨⟨[false]⟩, ⊤⟩, fun h ↦ by
      have hfst := congrArg TwoStep.fst h
      change (⟨[]⟩ : BinaryTreeCond) = ⟨[false]⟩ at hfst
      cases hfst⟩
  exact ⟨hnontriv, inferInstance⟩

end BVCollapse

end Forcing
