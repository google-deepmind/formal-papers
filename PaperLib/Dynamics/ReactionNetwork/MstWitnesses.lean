module

public import PaperLib.Dynamics.ReactionNetwork.RankOneACR

import Mathlib.Analysis.Real.Sqrt

/-!
# Separation Witnesses for the Meshkat–Shiu–Torres Hypotheses

Concrete rank-one chemical reaction networks witnessing positivity and hypothesis sharpness for the
**Meshkat–Shiu–Torres theorem** (`Dynamics.ReactionNetwork.exists_hasStableACR_iff_of_rank_one`):

1. `Dynamics.mstExamplePositive` (`{B → A, 2A + B → A + 2B}`): rank `1`, projected arrow diagram
   `(→, ←)` in `A`, reactant complexes agreeing outside `A`, and stable ACR in `A` for every
   mass-action kinetics (`mstExamplePositive_hasStableACR`).
2. `Dynamics.mstExampleLengthOne` (`{A → 0, A → 2A}`): rank `1`, reactant agreement outside `A`
   vacuously satisfied, but length-one arrow diagram `(↔)` failing `2 ≤ p` and failing MST
   (`mstExampleLengthOne_not_mst`).
3. `Dynamics.mstExampleDisagreeOutside` (`{B → A, 2A + 2B → A + 3B}`): rank `1`, MST arrow
   diagram `(→, ←)` in `A`, yet failing reactant agreement outside `A` and failing MST
   (`mstExampleDisagreeOutside_not_mst`).

## Main declarations

- `Dynamics.boolPair`
- `Dynamics.mstExamplePositive`, `Dynamics.mstExamplePositive_hasStableACR`
- `Dynamics.mstExampleLengthOne`, `Dynamics.mstExampleLengthOne_not_mst`
- `Dynamics.mstExampleDisagreeOutside`, `Dynamics.mstExampleDisagreeOutside_not_mst`

## References

* Eduardo R. Mendoza, Dylan Antonio SJ. Talabis, Editha C. Jose, Lauro L. Fontanil, *Absolute
  Concentration Robustness in Rank-One Kinetic Systems*, arXiv:2304.03611 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace Dynamics

/-! ### 5. Separation Witnesses for the MST Hypotheses -/

section Witnesses

/-- Two-species multiplicity vector `x ↦ if x then b else a` (`false = A`, `true = B`). -/
def boolPair (a b : ℕ) : Bool → ℕ := fun x ↦ if x then b else a

@[simp]
theorem boolPair_false (a b : ℕ) : boolPair a b false = a := rfl

@[simp]
theorem boolPair_true (a b : ℕ) : boolPair a b true = b := rfl

private lemma boolPair_rank_one (N : ReactionNetwork Bool)
    {r₁ r₂ : (Bool → ℕ) × (Bool → ℕ)} (hr₁ : r₁ ∈ N.reactions)
    (h1 : ReactionNetwork.reactionVector r₁ = fun x ↦ if x then (-1 : ℝ) else 1)
    (h2 : ∀ r ∈ N.reactions, r = r₁ ∨ r = r₂)
    (hr₂ : ReactionNetwork.reactionVector r₂ = fun x ↦ if x then (1 : ℝ) else -1) :
    N.rank = 1 := by
  rw [ReactionNetwork.rank_def]
  let v : Bool → ℝ := fun x ↦ if x then -1 else 1
  have hv : v ∈ N.stoichSubspace := by
    simpa [v, h1] using N.reactionVector_mem_stoichSubspace hr₁
  let e : ↥N.stoichSubspace := ⟨v, hv⟩
  have he_ne : e ≠ 0 := fun h ↦ by simpa [e, v] using congrFun (congrArg Subtype.val h) false
  refine (finrank_eq_one_iff_of_ne_zero' e he_ne).mpr fun w ↦ ?_
  have hsub : N.stoichSubspace ≤ Submodule.span ℝ {v} := by
    rw [N.stoichSubspace_def, Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    rcases h2 r hr with rfl | rfl
    · exact Submodule.mem_span_singleton.mpr ⟨1, by simpa [v] using h1.symm⟩
    · refine Submodule.mem_span_singleton.mpr ⟨-1, ?_⟩
      rw [hr₂]
      ext x; cases x <;> simp [v]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hsub w.property)
  exact ⟨c, Subtype.ext hc⟩

private lemma hasMstPattern_of_proj_zero_one_two_one {S : Type*} (N : ReactionNetwork S)
    {i₀ : S} (hproj : N.projOneSpeciesReactions i₀ = {(0, 1), (2, 1)}) :
    ArrowDiagram.HasMstPattern (N.arrowDiagramAt i₀) := by
  have hreact : oneSpeciesReactants (N.projOneSpeciesReactions i₀) = {0, 2} := by
    rw [hproj]; ext x; simp only [mem_oneSpeciesReactants_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨b, h | h⟩
      · exact Or.inl (congrArg Prod.fst h)
      · exact Or.inr (congrArg Prod.fst h)
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inl rfl⟩
      · exact ⟨1, Or.inr rfl⟩
  have hcard : (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card = 2 := by
    rw [hreact]; exact Finset.card_pair (by decide)
  let j₀ : Fin (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card := ⟨0, by omega⟩
  let j₁ : Fin (oneSpeciesReactants (N.projOneSpeciesReactions i₀)).card := ⟨1, by omega⟩
  have hlt : oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j₀ <
      oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j₁ :=
    oneSpeciesOrderEmb_strictMono _ (by simp [j₀, j₁, Fin.lt_def])
  have hm0 : oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j₀ = 0 ∨
      oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j₀ = 2 := by
    have hm : oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j₀ ∈ ({0, 2} : Finset ℕ) :=
      hreact ▸ oneSpeciesOrderEmb_mem (N.projOneSpeciesReactions i₀) j₀
    simpa using hm
  have hm1 : oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j₁ = 0 ∨
      oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j₁ = 2 := by
    have hm : oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j₁ ∈ ({0, 2} : Finset ℕ) :=
      hreact ▸ oneSpeciesOrderEmb_mem (N.projOneSpeciesReactions i₀) j₁
    simpa using hm
  have h0 : oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j₀ = 0 := by omega
  have h1 : oneSpeciesOrderEmb (N.projOneSpeciesReactions i₀) j₁ = 2 := by omega
  have hr0 : N.arrowDiagramAt i₀ j₀ = .right := by
    rw [ReactionNetwork.arrowDiagramAt_apply, h0, arrowSignAt_eq_right_iff, hproj]
    rintro p hp hpa; simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp at hpa ⊢
  have hl1 : N.arrowDiagramAt i₀ j₁ = .left := by
    rw [ReactionNetwork.arrowDiagramAt_apply, h1, arrowSignAt_eq_left_iff
      (fun _ hp ↦ N.ne_of_mem_projOneSpeciesReactions hp)
      (by rw [hreact]; simp), hproj]
    rintro p hp hpa; simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp at hpa ⊢
  refine (ArrowDiagram.hasMstPattern_iff _).mpr ⟨by omega, ⟨j₁, ?_⟩, ⟨j₀, ?_⟩, fun s t hst ↦ ?_⟩
  · rw [hl1]; decide
  · rw [hr0]; decide
  · have hs : s = j₀ := Fin.ext (by dsimp [j₀]; omega)
    have ht : t = j₁ := Fin.ext (by dsimp [j₁]; omega)
    subst hs; subst ht
    rw [hr0, hl1]; decide

/-- Positive rank-one witness `{B → A, 2A + B → A + 2B}` (`false = A`, `true = B`). -/
def mstExamplePositive : ReactionNetwork Bool where
  complexes := {boolPair 0 1, boolPair 1 0, boolPair 2 1, boolPair 1 2}
  reactions := {(boolPair 0 1, boolPair 1 0), (boolPair 2 1, boolPair 1 2)}
  complexes_nonempty := ⟨boolPair 0 1, by simp⟩
  reactions_subset := by
    rintro r hr; simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp
  loopless := by
    intro y _ hy; simp only [mem_insert, mem_singleton, Prod.ext_iff] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      have := congrFun (h1.symm.trans h2) false <;> simp [boolPair] at this
  no_isolated := by
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨boolPair 1 0, by simp, Or.inl (by simp)⟩
    · exact ⟨boolPair 0 1, by simp, Or.inr (by simp)⟩
    · exact ⟨boolPair 1 2, by simp, Or.inl (by simp)⟩
    · exact ⟨boolPair 2 1, by simp, Or.inr (by simp)⟩

@[simp]
theorem mstExamplePositive_reactions :
    mstExamplePositive.reactions = {(boolPair 0 1, boolPair 1 0), (boolPair 2 1, boolPair 1 2)} :=
  rfl

/-- `mstExamplePositive` has rank `1`, satisfies the MST criterion at `A` (`false`), and has
stable ACR in `A` for *every* mass-action kinetics. -/
theorem mstExamplePositive_hasStableACR :
    mstExamplePositive.rank = 1 ∧
      ∀ K : MassActionKinetics mstExamplePositive,
        mstExamplePositive.HasStableACR K.toPowerLawKinetics.rate false := by
  have hr₁ : (boolPair 0 1, boolPair 1 0) ∈ mstExamplePositive.reactions := by
    simp [mstExamplePositive]
  have hr₂ : (boolPair 2 1, boolPair 1 2) ∈ mstExamplePositive.reactions := by
    simp [mstExamplePositive]
  have hrank : mstExamplePositive.rank = 1 :=
    boolPair_rank_one mstExamplePositive hr₁
      (by ext x; cases x <;> simp [ReactionNetwork.reactionVector_apply, boolPair])
      (fun r hr ↦ by simpa [mstExamplePositive] using hr)
      (by ext x; cases x <;> simp [ReactionNetwork.reactionVector_apply, boolPair] <;> norm_num)
  have hproj_eq : mstExamplePositive.projOneSpeciesReactions false = {(0, 1), (2, 1)} := by
    ext p; simp only [ReactionNetwork.mem_projOneSpeciesReactions_iff, mstExamplePositive,
      mem_insert, mem_singleton]
    constructor
    · rintro ⟨r, rfl | rfl, _, h1, h2⟩
      · exact Or.inl (Prod.ext (by simpa [boolPair] using h1.symm)
          (by simpa [boolPair] using h2.symm))
      · exact Or.inr (Prod.ext (by simpa [boolPair] using h1.symm)
          (by simpa [boolPair] using h2.symm))
    · rintro (rfl | rfl)
      · exact ⟨(boolPair 0 1, boolPair 1 0), Or.inl rfl, by simp [boolPair]⟩
      · exact ⟨(boolPair 2 1, boolPair 1 2), Or.inr rfl, by simp [boolPair]⟩
  have hne : (mstExamplePositive.projOneSpeciesReactions false).Nonempty := by rw [hproj_eq]; simp
  have hpat := hasMstPattern_of_proj_zero_one_two_one mstExamplePositive hproj_eq
  have hagree : mstExamplePositive.ReactantsAgreeOutside false := by
    intro y₁ hy₁ y₂ hy₂ j hj
    have hj_t : j = true := by cases j <;> simp_all
    subst hj_t
    rw [ReactionNetwork.mem_reactantComplexes_iff] at hy₁ hy₂
    obtain ⟨_, hr1⟩ := hy₁; obtain ⟨_, hr2⟩ := hy₂
    simp only [mstExamplePositive, mem_insert, mem_singleton, Prod.ext_iff] at hr1 hr2
    rcases hr1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hr2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  refine ⟨hrank, fun K ↦ ?_⟩
  refine mstExamplePositive.hasStableACR_of_hasMstPattern hrank hne hpat hagree K ?_
  let k₁ := K.rateConst ⟨(boolPair 0 1, boolPair 1 0), hr₁⟩
  let k₂ := K.rateConst ⟨(boolPair 2 1, boolPair 1 2), hr₂⟩
  let u := Real.sqrt (k₁ / k₂)
  have hu : 0 < u := Real.sqrt_pos.mpr (div_pos (K.rateConst_pos _) (K.rateConst_pos _))
  refine ⟨fun b ↦ if b then 1 else u, fun b ↦ by cases b <;> simp [hu], ?_⟩
  ext b
  rw [ReactionNetwork.speciesRate_apply, Pi.zero_apply]
  have hr_ne : (⟨(boolPair 0 1, boolPair 1 0), hr₁⟩ : ↥mstExamplePositive.reactions) ≠
      ⟨(boolPair 2 1, boolPair 1 2), hr₂⟩ := fun h ↦ by
    have := congrFun (congrArg (fun r ↦ r.val.1) h) false; simp [boolPair] at this
  have huniv : (Finset.univ : Finset ↥mstExamplePositive.reactions) =
      {⟨(boolPair 0 1, boolPair 1 0), hr₁⟩, ⟨(boolPair 2 1, boolPair 1 2), hr₂⟩} := by
    ext ⟨r, hr⟩; simp only [mem_univ, mem_insert, mem_singleton, Subtype.ext_iff, true_iff]
    simpa [mstExamplePositive] using hr
  rw [huniv, Finset.sum_pair hr_ne, MassActionKinetics.rate_eq_prod_pow,
    MassActionKinetics.rate_eq_prod_pow, Fintype.prod_bool, Fintype.prod_bool]
  have hu2 : u ^ 2 = k₁ / k₂ := Real.sq_sqrt (div_pos (K.rateConst_pos _) (K.rateConst_pos _)).le
  cases b <;>
    simp only [ReactionNetwork.reactionVector_apply, boolPair_false, boolPair_true,
      Bool.false_eq_true, ite_true, ite_false, k₁, k₂, hu2, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, one_mul, mul_one, pow_zero, pow_one] <;>
    rw [mul_div_cancel₀ _ (K.rateConst_pos ⟨(boolPair 2 1, boolPair 1 2), hr₂⟩).ne'] <;>
    ring

/-- Length-one one-species counterexample `{A → 0, A → 2A}` failing `2 ≤ p`. -/
def mstExampleLengthOne : ReactionNetwork Unit where
  complexes := {fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2}
  reactions := {(fun _ ↦ 1, fun _ ↦ 0), (fun _ ↦ 1, fun _ ↦ 2)}
  complexes_nonempty := ⟨fun _ ↦ 0, by simp⟩
  reactions_subset := by
    rintro r hr; simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp
  loopless := by
    intro y _ hy; simp only [mem_insert, mem_singleton, Prod.ext_iff] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      have := congrFun (h1.symm.trans h2) () <;> simp at this
  no_isolated := by
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨fun _ ↦ 1, by simp, Or.inr (by simp)⟩
    · exact ⟨fun _ ↦ 0, by simp, Or.inl (by simp)⟩
    · exact ⟨fun _ ↦ 1, by simp, Or.inr (by simp)⟩

/-- `mstExampleLengthOne` has rank `1`, has length-one arrow diagram (no MST pattern), and fails
condition (1) of the Meshkat–Shiu–Torres theorem. -/
theorem mstExampleLengthOne_not_mst :
    mstExampleLengthOne.rank = 1 ∧
      ¬ ArrowDiagram.HasMstPattern (mstExampleLengthOne.arrowDiagramAt ()) ∧
      ¬ ((∃ K : MassActionKinetics mstExampleLengthOne,
            (mstExampleLengthOne.posEquilibria K.toPowerLawKinetics.rate).Nonempty) ∧
          ∀ K : MassActionKinetics mstExampleLengthOne,
            (mstExampleLengthOne.posEquilibria K.toPowerLawKinetics.rate).Nonempty →
              ∃ X : Unit, mstExampleLengthOne.HasStableACR K.toPowerLawKinetics.rate X) := by
  have hr₁ : (fun _ : Unit ↦ 1, fun _ : Unit ↦ 0) ∈ mstExampleLengthOne.reactions := by
    simp [mstExampleLengthOne]
  have hrank : mstExampleLengthOne.rank = 1 := by
    rw [ReactionNetwork.rank_def]
    let e : ↥mstExampleLengthOne.stoichSubspace :=
      ⟨ReactionNetwork.reactionVector (fun _ : Unit ↦ 1, fun _ : Unit ↦ 0),
        mstExampleLengthOne.reactionVector_mem_stoichSubspace hr₁⟩
    have he : e ≠ 0 := fun h ↦ by
      have := congrFun (congrArg Subtype.val h) ()
      simp [e, ReactionNetwork.reactionVector_apply] at this
    refine (finrank_eq_one_iff_of_ne_zero' e he).mpr fun w ↦ ⟨-(w.val ()), Subtype.ext ?_⟩
    ext ⟨⟩; simp [e, ReactionNetwork.reactionVector_apply]
  have hproj : mstExampleLengthOne.projOneSpeciesReactions () = {(1, 0), (1, 2)} := by
    ext p; simp only [ReactionNetwork.mem_projOneSpeciesReactions_iff, mstExampleLengthOne,
      mem_insert, mem_singleton]
    constructor
    · rintro ⟨r, rfl | rfl, _, h1, h2⟩
      · exact Or.inl (Prod.ext (by simpa using h1.symm) (by simpa using h2.symm))
      · exact Or.inr (Prod.ext (by simpa using h1.symm) (by simpa using h2.symm))
    · rintro (rfl | rfl)
      · exact ⟨(fun _ ↦ 1, fun _ ↦ 0), Or.inl rfl, by simp⟩
      · exact ⟨(fun _ ↦ 1, fun _ ↦ 2), Or.inr rfl, by simp⟩
  have hnot_pat : ¬ ArrowDiagram.HasMstPattern (mstExampleLengthOne.arrowDiagramAt ()) := by
    rintro ⟨hp, _⟩
    have hreact : oneSpeciesReactants (mstExampleLengthOne.projOneSpeciesReactions ()) = {1} := by
      rw [hproj]; ext x; simp only [mem_oneSpeciesReactants_iff, mem_insert, mem_singleton]
      exact ⟨fun ⟨b, hb⟩ ↦ by rcases hb with h | h <;> exact congrArg Prod.fst h,
        fun h ↦ h ▸ ⟨0, Or.inl rfl⟩⟩
    have hcard : (oneSpeciesReactants (mstExampleLengthOne.projOneSpeciesReactions ())).card =
        1 := by
      rw [hreact]; exact Finset.card_singleton 1
    omega
  refine ⟨hrank, hnot_pat, fun h ↦ ?_⟩
  obtain ⟨⟨⟩, _, hpat, _⟩ := (mstExampleLengthOne.exists_hasStableACR_iff_of_rank_one hrank).mp h
  exact hnot_pat hpat

/-- External-disagreement witness `{B → A, 2A + 2B → A + 3B}` (`false = A`, `true = B`). -/
def mstExampleDisagreeOutside : ReactionNetwork Bool where
  complexes := {boolPair 0 1, boolPair 1 0, boolPair 2 2, boolPair 1 3}
  reactions := {(boolPair 0 1, boolPair 1 0), (boolPair 2 2, boolPair 1 3)}
  complexes_nonempty := ⟨boolPair 0 1, by simp⟩
  reactions_subset := by
    rintro r hr; simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp
  loopless := by
    intro y _ hy; simp only [mem_insert, mem_singleton, Prod.ext_iff] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      have := congrFun (h1.symm.trans h2) false <;> simp [boolPair] at this
  no_isolated := by
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨boolPair 1 0, by simp, Or.inl (by simp)⟩
    · exact ⟨boolPair 0 1, by simp, Or.inr (by simp)⟩
    · exact ⟨boolPair 1 3, by simp, Or.inl (by simp)⟩
    · exact ⟨boolPair 2 2, by simp, Or.inr (by simp)⟩

/-- `mstExampleDisagreeOutside` has rank `1`, has an MST arrow diagram at `A` (`false`), yet
fails reactant agreement outside every species and fails condition (1) of MST. -/
theorem mstExampleDisagreeOutside_not_mst :
    mstExampleDisagreeOutside.rank = 1 ∧
      ArrowDiagram.HasMstPattern (mstExampleDisagreeOutside.arrowDiagramAt false) ∧
      ¬ mstExampleDisagreeOutside.ReactantsAgreeOutside false ∧
      ¬ ((∃ K : MassActionKinetics mstExampleDisagreeOutside,
            (mstExampleDisagreeOutside.posEquilibria K.toPowerLawKinetics.rate).Nonempty) ∧
          ∀ K : MassActionKinetics mstExampleDisagreeOutside,
            (mstExampleDisagreeOutside.posEquilibria K.toPowerLawKinetics.rate).Nonempty →
              ∃ X : Bool, mstExampleDisagreeOutside.HasStableACR K.toPowerLawKinetics.rate X) := by
  have hr₁ : (boolPair 0 1, boolPair 1 0) ∈ mstExampleDisagreeOutside.reactions := by
    simp [mstExampleDisagreeOutside]
  have hr₂ : (boolPair 2 2, boolPair 1 3) ∈ mstExampleDisagreeOutside.reactions := by
    simp [mstExampleDisagreeOutside]
  have hrank : mstExampleDisagreeOutside.rank = 1 :=
    boolPair_rank_one mstExampleDisagreeOutside hr₁
      (by ext x; cases x <;> simp [ReactionNetwork.reactionVector_apply, boolPair])
      (fun r hr ↦ by simpa [mstExampleDisagreeOutside] using hr)
      (by ext x; cases x <;> simp [ReactionNetwork.reactionVector_apply, boolPair] <;> norm_num)
  have hproj_eq : mstExampleDisagreeOutside.projOneSpeciesReactions false = {(0, 1), (2, 1)} := by
    ext p; simp only [ReactionNetwork.mem_projOneSpeciesReactions_iff, mstExampleDisagreeOutside,
      mem_insert, mem_singleton]
    constructor
    · rintro ⟨r, rfl | rfl, _, h1, h2⟩
      · exact Or.inl (Prod.ext (by simpa [boolPair] using h1.symm)
          (by simpa [boolPair] using h2.symm))
      · exact Or.inr (Prod.ext (by simpa [boolPair] using h1.symm)
          (by simpa [boolPair] using h2.symm))
    · rintro (rfl | rfl)
      · exact ⟨(boolPair 0 1, boolPair 1 0), Or.inl rfl, by simp [boolPair]⟩
      · exact ⟨(boolPair 2 2, boolPair 1 3), Or.inr rfl, by simp [boolPair]⟩
  have hpat := hasMstPattern_of_proj_zero_one_two_one mstExampleDisagreeOutside hproj_eq
  have hy1 : boolPair 0 1 ∈ mstExampleDisagreeOutside.reactantComplexes :=
    mstExampleDisagreeOutside.mem_reactantComplexes_iff.mpr ⟨boolPair 1 0, hr₁⟩
  have hy2 : boolPair 2 2 ∈ mstExampleDisagreeOutside.reactantComplexes :=
    mstExampleDisagreeOutside.mem_reactantComplexes_iff.mpr ⟨boolPair 1 3, hr₂⟩
  have hnot_f : ¬ mstExampleDisagreeOutside.ReactantsAgreeOutside false := fun h ↦ by
    have := h _ hy1 _ hy2 true (by decide); simp [boolPair] at this
  have hnot_t : ¬ mstExampleDisagreeOutside.ReactantsAgreeOutside true := fun h ↦ by
    have := h _ hy1 _ hy2 false (by decide); simp [boolPair] at this
  refine ⟨hrank, hpat, hnot_f, fun h ↦ ?_⟩
  obtain ⟨i₀, _, _, hagree⟩ :=
    (mstExampleDisagreeOutside.exists_hasStableACR_iff_of_rank_one hrank).mp h
  cases i₀ <;> [exact hnot_f hagree; exact hnot_t hagree]

end Witnesses

end Dynamics
