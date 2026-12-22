module

public import PaperLib.Optimization.GameTheory.Cooperative
public import PaperLib.Optimization.GameTheory.CooperativeCore
public import PaperLib.Optimization.GameTheory.ShapleyValue

/-!
# Unanimity Basis, Shapley's Uniqueness Theorem, and Core Separation

This module develops the unanimity basis expansion, Shapley's (1953) axiomatic uniqueness theorem,
and Shapley's (1971) core-inclusion and core-separation results for finite transferable-utility
cooperative games `v : Finset ι → ℝ` under standard Lean axioms:

- **Unanimity games and Harsanyi dividends (`unanimityGame`, `harsanyiDividend`)**: compatibility
  wrapper `unanimityGame` factored onto the canonical
  `GameTheory.CooperativeGame.unanimityGame` on nonempty coalitions (`unanimityGame_eq_canonical`),
  groundedness on nonempty coalitions (`isGrounded_unanimityGame`), and Möbius unanimity basis
  expansions over all coalitions (`eq_sum_harsanyiDividend_unanimityGame`) and over nonempty
  coalitions for grounded games (`eq_sum_nonempty_harsanyiDividend_unanimityGame`).
- **Shapley's Uniqueness Theorem (`eq_shapleyValue_of_axioms`, `existsUnique_shapley_axioms`)**:
  closed-form Shapley values on scaled unanimity games (`shapleyValue_smul_unanimityGame`,
  `shapleyValue_unanimityGame`) and uniqueness of `shapleyValue` on grounded games under
  efficiency, equal treatment of symmetric players, the null-player property, and additivity
  (without assuming scalar homogeneity).
- **Supermodular core inclusion and non-core separation**: core membership of `shapleyValue v` for
  every grounded supermodular game (`shapleyValue_mem_coreSet_of_isSupermodularGame`), contrasted
  with the three-player asymmetric glove game (`gloveGame3`), which is grounded and superadditive
  with a nonempty core (`![1, 0, 0] ∈ coreSet gloveGame3`) yet satisfies
  `shapleyValue gloveGame3 ∉ coreSet gloveGame3` (`shapleyValue_gloveGame3_notMem_coreSet`).

## Main declarations

- `CooperativeGame.unanimityGame`, `CooperativeGame.unanimityGame_eq_canonical`,
  `CooperativeGame.unanimityGame_def`, `CooperativeGame.unanimityGame_of_subset`,
  `CooperativeGame.unanimityGame_of_not_subset`, `CooperativeGame.isGrounded_unanimityGame`:
  unanimity game compatibility wrapper factored onto `GameTheory.CooperativeGame.unanimityGame` and
  evaluation lemmas.
- `CooperativeGame.harsanyiDividend`, `CooperativeGame.harsanyiDividend_def`,
  `CooperativeGame.harsanyiDividend_empty`,
  `CooperativeGame.eq_sum_harsanyiDividend_unanimityGame`,
  `CooperativeGame.eq_sum_nonempty_harsanyiDividend_unanimityGame`: Harsanyi dividends and
  unanimity basis expansions.
- `CooperativeGame.shapleyValue_smul_unanimityGame`, `CooperativeGame.shapleyValue_unanimityGame`,
  `CooperativeGame.eq_shapleyValue_of_axioms`, `CooperativeGame.existsUnique_shapley_axioms`:
  Shapley's axiomatic uniqueness theorem on grounded cooperative games.
- `CooperativeGame.shapleyValue_mem_coreSet_of_isSupermodularGame`, `CooperativeGame.gloveGame3`,
  `CooperativeGame.isGrounded_gloveGame3`, `CooperativeGame.isSuperadditive_gloveGame3`,
  `CooperativeGame.mem_coreSet_gloveGame3`, `CooperativeGame.nonempty_coreSet_gloveGame3`,
  `CooperativeGame.shapleyValue_gloveGame3_notMem_coreSet`: supermodular core inclusion and the
  asymmetric three-player glove game separation witness.
-/

public section

namespace CooperativeGame

/-! ### Unanimity games and Harsanyi dividends -/

section UnanimityDefinitions

variable {ι : Type*}

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- The *unanimity game* `unanimityGame T` on coalition `T : Finset ι`, assigning worth `1` to
coalitions `S` containing `T` and worth `0` otherwise. On nonempty coalitions `T`, this is the
characteristic function of the canonical `GameTheory.CooperativeGame.unanimityGame T hT`; at
`T = ∅`, it evaluates constantly to `1` (the empty-coalition basis element of the ungrounded
Möbius expansion). -/
noncomputable abbrev unanimityGame (T S : Finset ι) : ℝ :=
  if hT : T.Nonempty then GameTheory.CooperativeGame.unanimityGame T hT S else 1

/-- On every nonempty coalition `T`, `unanimityGame T` agrees with the characteristic function of
the canonical `GameTheory.CooperativeGame.unanimityGame T hT`. -/
theorem unanimityGame_eq_canonical {T : Finset ι} (hT : T.Nonempty) (S : Finset ι) :
    unanimityGame T S = GameTheory.CooperativeGame.unanimityGame T hT S :=
  dite_eq_left hT

/-- Definitional unfolding of `unanimityGame`. -/
theorem unanimityGame_def [DecidableEq ι] (T S : Finset ι) :
    unanimityGame T S = if T ⊆ S then 1 else 0 := by
  by_cases hT : T.Nonempty
  · rw [unanimityGame_eq_canonical hT, GameTheory.CooperativeGame.unanimityGame_def]
  · have hTeq : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    subst hTeq
    simp

/-- Evaluating `unanimityGame T S` when `T ⊆ S` yields `1`. -/
@[simp]
theorem unanimityGame_of_subset {T S : Finset ι} (h : T ⊆ S) :
    unanimityGame T S = 1 := by
  by_cases hT : T.Nonempty
  · rw [unanimityGame_eq_canonical hT, GameTheory.CooperativeGame.unanimityGame_of_subset hT h]
  · exact dite_eq_right hT

/-- Evaluating `unanimityGame T S` when `¬ T ⊆ S` yields `0`. -/
@[simp]
theorem unanimityGame_of_not_subset {T S : Finset ι} (h : ¬ T ⊆ S) :
    unanimityGame T S = 0 := by
  have hT : T.Nonempty :=
    Finset.ne_empty_iff_nonempty.mp fun hTeq ↦ h (hTeq ▸ Finset.empty_subset S)
  rw [unanimityGame_eq_canonical hT, GameTheory.CooperativeGame.unanimityGame_of_not_subset hT h]

/-- Every unanimity game on a nonempty coalition `T` is grounded (`unanimityGame T ∅ = 0`). -/
theorem isGrounded_unanimityGame {T : Finset ι} (hT : T.Nonempty) :
    IsGrounded (unanimityGame T) := by
  rw [isGrounded_iff, unanimityGame_eq_canonical hT]
  exact (GameTheory.CooperativeGame.unanimityGame T hT).val_empty

/-- The *Harsanyi dividend* (Möbius transform) `harsanyiDividend v T` of game `v` on coalition
`T`, defined by `∑ R ∈ T.powerset, (-1) ^ (T.card - R.card) * v R`. -/
def harsanyiDividend (v : Finset ι → ℝ) (T : Finset ι) : ℝ :=
  ∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * v R

/-- Definitional unfolding of `harsanyiDividend`. -/
theorem harsanyiDividend_def (v : Finset ι → ℝ) (T : Finset ι) :
    harsanyiDividend v T = ∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * v R := by
  rfl

/-- At the empty coalition `∅`, `harsanyiDividend v ∅` equals `v ∅`. -/
@[simp, grind =]
theorem harsanyiDividend_empty (v : Finset ι → ℝ) :
    harsanyiDividend v ∅ = v ∅ := by
  rw [harsanyiDividend_def]
  simp

private lemma sum_powerset_neg_one_pow [DecidableEq ι] (A : Finset ι) :
    ∑ U ∈ A.powerset, (-1 : ℝ) ^ U.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hdisj : Disjoint t.powerset (t.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro U hU hmem
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨V, _, rfl⟩
      rw [Finset.mem_powerset] at hU
      exact hat (hU (Finset.mem_insert_self a V))
    have hinj : ∀ U₁ ∈ t.powerset, ∀ U₂ ∈ t.powerset, insert a U₁ = insert a U₂ → U₁ = U₂ := by
      intro U₁ hU₁ U₂ hU₂ heq
      rw [Finset.mem_powerset] at hU₁ hU₂
      have ha₁ : a ∉ U₁ := fun h ↦ hat (hU₁ h)
      have ha₂ : a ∉ U₂ := fun h ↦ hat (hU₂ h)
      have herase := congrArg (fun X : Finset ι ↦ X.erase a) heq
      simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using herase
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hcard : ∀ U ∈ t.powerset,
        (-1 : ℝ) ^ (insert a U).card = -((-1 : ℝ) ^ U.card) := by
      intro U hU
      rw [Finset.mem_powerset] at hU
      have haU : a ∉ U := fun h ↦ hat (hU h)
      rw [Finset.card_insert_of_notMem haU, pow_succ]
      ring
    rw [Finset.sum_congr rfl hcard, Finset.sum_neg_distrib, add_neg_cancel]
    simp

private lemma sum_powerset_harsanyiDividend (v : Finset ι → ℝ) (S : Finset ι) :
    ∑ T ∈ S.powerset, harsanyiDividend v T = v S := by
  classical
  simp_rw [harsanyiDividend_def]
  have hpair :
      ∑ T ∈ S.powerset, ∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * v R =
        ∑ R ∈ S.powerset,
          v R * ∑ T ∈ S.powerset.filter (fun T ↦ R ⊆ T), (-1 : ℝ) ^ (T.card - R.card) := by
    calc
      ∑ T ∈ S.powerset, ∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * v R
          = ∑ T ∈ S.powerset, ∑ R ∈ S.powerset,
              if R ⊆ T then (-1 : ℝ) ^ (T.card - R.card) * v R else 0 := by
            refine Finset.sum_congr rfl fun T hT ↦ ?_
            rw [Finset.mem_powerset] at hT
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext R
            simp only [Finset.mem_powerset, Finset.mem_filter]
            exact ⟨fun hRT ↦ ⟨Finset.Subset.trans hRT hT, hRT⟩, And.right⟩
      _ = ∑ R ∈ S.powerset, ∑ T ∈ S.powerset,
            if R ⊆ T then (-1 : ℝ) ^ (T.card - R.card) * v R else 0 := Finset.sum_comm
      _ = ∑ R ∈ S.powerset,
            v R * ∑ T ∈ S.powerset.filter (fun T ↦ R ⊆ T), (-1 : ℝ) ^ (T.card - R.card) := by
            refine Finset.sum_congr rfl fun R _ ↦ ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            ring
  rw [hpair]
  have hinner : ∀ R ∈ S.powerset,
      ∑ T ∈ S.powerset.filter (fun T ↦ R ⊆ T), (-1 : ℝ) ^ (T.card - R.card) =
        if R = S then 1 else 0 := by
    intro R hR
    rw [Finset.mem_powerset] at hR
    have hbij : ∑ T ∈ S.powerset.filter (fun T ↦ R ⊆ T), (-1 : ℝ) ^ (T.card - R.card) =
        ∑ U ∈ (S \ R).powerset, (-1 : ℝ) ^ U.card := by
      symm
      refine Finset.sum_bij (fun U _ ↦ R ∪ U) ?_ ?_ ?_ ?_
      · intro U hU
        rw [Finset.mem_powerset] at hU
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset hR (Finset.Subset.trans hU Finset.sdiff_subset),
          Finset.subset_union_left⟩
      · intro U₁ hU₁ U₂ hU₂ heq
        rw [Finset.mem_powerset] at hU₁ hU₂
        have hd₁ : Disjoint R U₁ := Finset.disjoint_sdiff.mono_right hU₁
        have hd₂ : Disjoint R U₂ := Finset.disjoint_sdiff.mono_right hU₂
        have hsdiff := congrArg (fun X : Finset ι ↦ X \ R) heq
        simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using hsdiff
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        refine ⟨T \ R, Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff hT.1 (Finset.Subset.refl R)), ?_⟩
        exact Finset.union_sdiff_of_subset hT.2
      · intro U hU
        rw [Finset.mem_powerset] at hU
        have hd : Disjoint R U := Finset.disjoint_sdiff.mono_right hU
        rw [Finset.card_union_of_disjoint hd, Nat.add_sub_cancel_left]
    rw [hbij, sum_powerset_neg_one_pow]
    have hsdiff_empty : S \ R = ∅ ↔ R = S := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun hSR ↦ Finset.Subset.antisymm hR hSR,
        fun hRS ↦ hRS ▸ Finset.Subset.refl S⟩
    by_cases hRS : R = S
    · subst hRS
      simp
    · have hne : S \ R ≠ ∅ := mt hsdiff_empty.mp hRS
      simp [hne, hRS]
  have hsum_ite :
      ∑ R ∈ S.powerset, v R * (∑ T ∈ S.powerset.filter (fun T ↦ R ⊆ T),
        (-1 : ℝ) ^ (T.card - R.card)) =
      ∑ R ∈ S.powerset, if R = S then v R else 0 := by
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    rw [hinner R hR]
    split_ifs <;> ring
  rw [hsum_ite]
  simp

end UnanimityDefinitions

/-! ### Unanimity basis expansion and Shapley's uniqueness theorem -/

section UnanimityAndUniqueness

variable {ι : Type*} [Fintype ι]

/-- **Unanimity Basis Expansion**: every cooperative game `v : Finset ι → ℝ` expands uniquely in
the unanimity basis with Harsanyi dividend coefficients:
`v S = ∑ T : Finset ι, harsanyiDividend v T * unanimityGame T S`. -/
theorem eq_sum_harsanyiDividend_unanimityGame (v : Finset ι → ℝ) (S : Finset ι) :
    v S = ∑ T : Finset ι, harsanyiDividend v T * unanimityGame T S := by
  classical
  have hfilter :
      ∑ T : Finset ι, harsanyiDividend v T * unanimityGame T S =
        ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ T ⊆ S), harsanyiDividend v T := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hTS : T ⊆ S
    · simp [hTS]
    · simp [hTS]
  have hpow : Finset.univ.filter (fun T : Finset ι ↦ T ⊆ S) = S.powerset := by
    ext T
    simp
  rw [hfilter, hpow, sum_powerset_harsanyiDividend]

/-- **Grounded Unanimity Basis Expansion**: every grounded cooperative game `v` (`IsGrounded v`) is
the finite sum of scaled unanimity games `harsanyiDividend v T • unanimityGame T` over all
*nonempty* coalitions `T : Finset ι`. -/
theorem eq_sum_nonempty_harsanyiDividend_unanimityGame {v : Finset ι → ℝ} (hg : IsGrounded v) :
    v = ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ T.Nonempty),
      harsanyiDividend v T • unanimityGame T := by
  classical
  ext S
  rw [Finset.sum_apply, eq_sum_harsanyiDividend_unanimityGame v S]
  have hsplit :
      ∑ T : Finset ι, harsanyiDividend v T * unanimityGame T S =
        ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ T.Nonempty),
          harsanyiDividend v T * unanimityGame T S := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset ι ↦ T.Nonempty)]
    have hempty :
        ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ ¬ T.Nonempty),
          harsanyiDividend v T * unanimityGame T S = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      rw [Finset.mem_filter] at hT
      have hTeq : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT.2
      rw [hTeq, harsanyiDividend_empty, isGrounded_iff.mp hg, zero_mul]
    rw [hempty, add_zero]
  rw [hsplit]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp [Pi.smul_apply, smul_eq_mul]

section DecidableEq

variable [DecidableEq ι]

/-- Any operator `Φ` on grounded games satisfying efficiency, equal treatment of symmetric players,
and the null-player property assigns `c / T.card` to members of `T` and `0` outside `T` on every
scaled unanimity game `c • unanimityGame T` with `T.Nonempty` (without assuming homogeneity). -/
private lemma apply_smul_unanimityGame_of_axioms
    (Φ : (Finset ι → ℝ) → (ι → ℝ))
    (heff : ∀ v, IsGrounded v → IsEfficient v (Φ v))
    (hsym : ∀ v, IsGrounded v → ∀ i j : ι,
      (∀ S : Finset ι, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) → Φ v i = Φ v j)
    (hnull : ∀ v, IsGrounded v → ∀ i : ι,
      (∀ S : Finset ι, i ∉ S → v (insert i S) = v S) → Φ v i = 0)
    (c : ℝ) {T : Finset ι} (hT : T.Nonempty) (i : ι) :
    Φ (c • unanimityGame T) i = if i ∈ T then c / (T.card : ℝ) else 0 := by
  let g : Finset ι → ℝ := c • unanimityGame T
  have hg : IsGrounded g := (isGrounded_unanimityGame hT).smul c
  have hout : ∀ j ∉ T, Φ g j = 0 := by
    intro j hjT
    refine hnull g hg j fun S hjS ↦ ?_
    have hiff : T ⊆ insert j S ↔ T ⊆ S := by
      constructor
      · intro hsub x hxT
        rcases Finset.mem_insert.mp (hsub hxT) with rfl | hxS
        · exact False.elim (hjT hxT)
        · exact hxS
      · exact fun hsub ↦ hsub.trans (Finset.subset_insert j S)
    by_cases hTS : T ⊆ S
    · simp [g, hTS, hiff.mpr hTS]
    · have hnot : ¬ T ⊆ insert j S := fun h ↦ hTS (hiff.mp h)
      simp [g, hTS, hnot]
  have hin_eq : ∀ j ∈ T, ∀ k ∈ T, Φ g j = Φ g k := by
    intro j hjT k hkT
    refine hsym g hg j k fun S hjS hkS ↦ ?_
    by_cases hjk : j = k
    · subst hjk; rfl
    · have hnot_j : ¬ T ⊆ insert j S := by
        intro hsub
        have hk_mem := hsub hkT
        rw [Finset.mem_insert] at hk_mem
        exact hk_mem.elim (fun hkj ↦ hjk hkj.symm) hkS
      have hnot_k : ¬ T ⊆ insert k S := by
        intro hsub
        have hj_mem := hsub hjT
        rw [Finset.mem_insert] at hj_mem
        exact hj_mem.elim hjk hjS
      simp [g, hnot_j, hnot_k]
  by_cases hiT : i ∈ T
  · simp only [hiT, ↓reduceIte]
    have hsum_univ : ∑ j : ι, Φ g j = c := by
      have he := isEfficient_iff.mp (heff g hg)
      simpa [g, Finset.subset_univ T] using he
    have hsum_split : ∑ j : ι, Φ g j = (T.card : ℝ) * Φ g i := by
      rw [← Finset.sum_subset (Finset.subset_univ T) (fun j _ hj ↦ hout j hj)]
      have hconst : ∀ j ∈ T, Φ g j = Φ g i := fun j hj ↦ hin_eq j hj i hiT
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_ne : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
    rw [eq_div_iff hcard_ne]
    linarith
  · simp only [hiT, ↓reduceIte]
    exact hout i hiT

/-- Explicit formula for the Shapley value of any scaled unanimity game `c • unanimityGame T` on a
nonempty coalition `T`. -/
theorem shapleyValue_smul_unanimityGame (c : ℝ) {T : Finset ι} (hT : T.Nonempty) (i : ι) :
    shapleyValue (c • unanimityGame T) i = if i ∈ T then c / (T.card : ℝ) else 0 :=
  apply_smul_unanimityGame_of_axioms shapleyValue
    (fun _ hv ↦ isEfficient_shapleyValue hv)
    (fun _ _ _ _ h ↦ shapleyValue_eq_of_symmetric h)
    (fun _ _ _ h ↦ shapleyValue_eq_zero_of_nullPlayer h)
    c hT i

/-- Explicit formula for the Shapley value of a unanimity game `unanimityGame T` on a nonempty
coalition `T`. -/
theorem shapleyValue_unanimityGame {T : Finset ι} (hT : T.Nonempty) (i : ι) :
    shapleyValue (unanimityGame T) i = if i ∈ T then 1 / (T.card : ℝ) else 0 := by
  simpa using shapleyValue_smul_unanimityGame 1 hT i

/-- **Shapley's Uniqueness Theorem**: if `Φ : (Finset ι → ℝ) → (ι → ℝ)` satisfies efficiency,
symmetry (equal treatment of symmetric players), the null-player property, and additivity on all
grounded games, then `Φ v = shapleyValue v` for every grounded game `v` (with no scalar-homogeneity
assumption required). -/
theorem eq_shapleyValue_of_axioms
    (Φ : (Finset ι → ℝ) → (ι → ℝ))
    (heff : ∀ v, IsGrounded v → IsEfficient v (Φ v))
    (hsym : ∀ v, IsGrounded v → ∀ i j : ι,
      (∀ S : Finset ι, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) → Φ v i = Φ v j)
    (hnull : ∀ v, IsGrounded v → ∀ i : ι,
      (∀ S : Finset ι, i ∉ S → v (insert i S) = v S) → Φ v i = 0)
    (hadd : ∀ u w, IsGrounded u → IsGrounded w → Φ (u + w) = Φ u + Φ w)
    {v : Finset ι → ℝ} (hg : IsGrounded v) :
    Φ v = shapleyValue v := by
  have hzero : Φ 0 = 0 := by
    ext i
    exact hnull 0 isGrounded_zero i fun _ _ ↦ rfl
  have hsum : ∀ (F : Finset (Finset ι)) (f : Finset ι → Finset ι → ℝ),
      (∀ T ∈ F, IsGrounded (f T)) →
      Φ (∑ T ∈ F, f T) = ∑ T ∈ F, Φ (f T) := by
    intro F f
    induction F using Finset.induction_on with
    | empty =>
      intro _
      simpa using hzero
    | insert A B hAB ih =>
      intro hf
      have hA : IsGrounded (f A) := hf A (Finset.mem_insert_self A B)
      have hB_each : ∀ T ∈ B, IsGrounded (f T) :=
        fun T hT ↦ hf T (Finset.mem_insert_of_mem hT)
      have hB : IsGrounded (∑ T ∈ B, f T) := IsGrounded.sum hB_each
      rw [Finset.sum_insert hAB, hadd _ _ hA hB, ih hB_each, Finset.sum_insert hAB]
  let F : Finset (Finset ι) := Finset.univ.filter fun T : Finset ι ↦ T.Nonempty
  have hF_grounded : ∀ T ∈ F, IsGrounded (harsanyiDividend v T • unanimityGame T) := by
    intro T hT
    rw [Finset.mem_filter] at hT
    exact (isGrounded_unanimityGame hT.2).smul (harsanyiDividend v T)
  have hexp := eq_sum_nonempty_harsanyiDividend_unanimityGame hg
  rw [hexp, hsum F _ hF_grounded, shapleyValue_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [Finset.mem_filter] at hT
  ext i
  rw [apply_smul_unanimityGame_of_axioms Φ heff hsym hnull (harsanyiDividend v T) hT.2 i,
    shapleyValue_smul_unanimityGame (harsanyiDividend v T) hT.2 i]

/-- **Existential-Uniqueness Form of Shapley's Theorem**: on the subtype `{v // IsGrounded v}` of
grounded cooperative games, `fun v ↦ shapleyValue v.1` is the unique value operator satisfying
efficiency, symmetry, the null-player property, and additivity. -/
theorem existsUnique_shapley_axioms :
    ∃! Φ : {v : Finset ι → ℝ // IsGrounded v} → (ι → ℝ),
      (∀ v, IsEfficient v.val (Φ v)) ∧
      (∀ v (i j : ι),
        (∀ S : Finset ι, i ∉ S → j ∉ S → v.val (insert i S) = v.val (insert j S)) →
          Φ v i = Φ v j) ∧
      (∀ v (i : ι),
        (∀ S : Finset ι, i ∉ S → v.val (insert i S) = v.val S) → Φ v i = 0) ∧
      (∀ u w, Φ ⟨u.val + w.val, u.property.add w.property⟩ = Φ u + Φ w) := by
  refine ⟨fun v ↦ shapleyValue v.val, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v
    exact isEfficient_shapleyValue v.property
  · intro v i j hsym
    exact shapleyValue_eq_of_symmetric hsym
  · intro v i hnull
    exact shapleyValue_eq_zero_of_nullPlayer hnull
  · intro u w
    exact shapleyValue_add u.val w.val
  · rintro Φ ⟨heff, hsym, hnull, hadd⟩
    classical
    ext ⟨v, hv⟩ i
    let Ψ : (Finset ι → ℝ) → (ι → ℝ) := fun w ↦
      if hw : IsGrounded w then Φ ⟨w, hw⟩ else 0
    have hΨ : ∀ w (hw : IsGrounded w), Ψ w = Φ ⟨w, hw⟩ := by
      intro w hw
      dsimp only [Ψ]
      split_ifs
      rfl
    have hΨ_eq : Ψ v = shapleyValue v := by
      refine eq_shapleyValue_of_axioms Ψ ?_ ?_ ?_ ?_ hv
      · intro w hw
        rw [hΨ w hw]
        exact heff ⟨w, hw⟩
      · intro w hw a b hab
        rw [hΨ w hw]
        exact hsym ⟨w, hw⟩ a b hab
      · intro w hw a ha
        rw [hΨ w hw]
        exact hnull ⟨w, hw⟩ a ha
      · intro u' w' hu' hw'
        have huw : IsGrounded (u' + w') := hu'.add hw'
        rw [hΨ (u' + w') huw, hΨ u' hu', hΨ w' hw']
        exact hadd ⟨u', hu'⟩ ⟨w', hw'⟩
    rw [← hΨ v hv, hΨ_eq]

/-! ### Supermodular core membership and three-player glove game separation -/

/-- **Shapley's Core-Inclusion Theorem for Convex Games**: if `v` is grounded and supermodular,
then `shapleyValue v` belongs to Gillies' core `coreSet v`. -/
theorem shapleyValue_mem_coreSet_of_isSupermodularGame {v : Finset ι → ℝ}
    (hg : IsGrounded v) (hsm : IsSupermodularGame v) :
    shapleyValue v ∈ coreSet v := by
  rw [mem_coreSet_iff_forall_finset]
  refine ⟨isEfficient_iff.mp (isEfficient_shapleyValue hg), fun S ↦ ?_⟩
  simp_rw [shapleyValue_eq_avg_marginalVector, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hle :
      ∑ _σ : Fin (Fintype.card ι) ≃ ι, v S ≤
        ∑ σ : Fin (Fintype.card ι) ≃ ι, ∑ i ∈ S, marginalVector v σ i := by
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    have hmem : IsInCore v (marginalVector v σ) :=
      isInCore_iff.mpr (marginalVector_mem_coreSet_of_isSupermodularGame hg hsm σ)
    exact hmem.le_sum S
  have hcard :
      ∑ _σ : Fin (Fintype.card ι) ≃ ι, v S = ((Fintype.card ι).factorial : ℝ) * v S := by
    rw [Finset.sum_const, Finset.card_univ,
      Fintype.card_equiv (Fintype.equivFin ι).symm, Fintype.card_fin, nsmul_eq_mul]
  have hfac_pos : (0 : ℝ) < ((Fintype.card ι).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hmul := mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hfac_pos.le)
  rw [hcard, ← mul_assoc, one_div_mul_cancel hfac_pos.ne', one_mul] at hmul
  exact hmul

end DecidableEq

end UnanimityAndUniqueness

/-! ### Three-player asymmetric glove game separation witness -/

section GloveGameSeparation

/-- The three-player asymmetric glove game on `Fin 3` (player `0` holds the unique left glove and
players `1, 2` each hold a right glove): a coalition `S` has worth `1` if `0 ∈ S` and
`(1 ∈ S ∨ 2 ∈ S)`, and worth `0` otherwise. -/
def gloveGame3 (S : Finset (Fin 3)) : ℝ :=
  if (0 : Fin 3) ∈ S ∧ ((1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S) then 1 else 0

/-- Definitional unfolding of `gloveGame3`. -/
theorem gloveGame3_def (S : Finset (Fin 3)) :
    gloveGame3 S = if (0 : Fin 3) ∈ S ∧ ((1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S) then 1 else 0 := by
  rfl

private lemma gloveGame3_le_one (S : Finset (Fin 3)) : gloveGame3 S ≤ 1 := by
  rw [gloveGame3_def]
  split_ifs <;> norm_num

private lemma gloveGame3_mono {S T : Finset (Fin 3)} (hST : S ⊆ T) :
    gloveGame3 S ≤ gloveGame3 T := by
  rw [gloveGame3_def, gloveGame3_def]
  split_ifs with hS hT
  · exact le_rfl
  · exfalso
    exact hT ⟨hST hS.1, hS.2.imp (fun h ↦ hST h) (fun h ↦ hST h)⟩
  · norm_num
  · exact le_rfl

/-- The three-player glove game is grounded (`gloveGame3 ∅ = 0`). -/
theorem isGrounded_gloveGame3 : IsGrounded gloveGame3 := by
  rw [isGrounded_iff, gloveGame3_def]
  simp

/-- The three-player glove game is superadditive. -/
theorem isSuperadditive_gloveGame3 : IsSuperadditive gloveGame3 := by
  rw [isSuperadditive_iff]
  intro S T hST
  by_cases h0S : (0 : Fin 3) ∈ S
  · have h0T : (0 : Fin 3) ∉ T := Finset.disjoint_left.mp hST h0S
    have hT0 : gloveGame3 T = 0 := by simp [gloveGame3_def, h0T]
    rw [hT0, add_zero]
    exact gloveGame3_mono Finset.subset_union_left
  · have hS0 : gloveGame3 S = 0 := by simp [gloveGame3_def, h0S]
    rw [hS0, zero_add]
    exact gloveGame3_mono Finset.subset_union_right

/-- The monopoly allocation `![1, 0, 0]` belongs to Gillies' core `coreSet gloveGame3`. -/
theorem mem_coreSet_gloveGame3 : (![1, 0, 0] : Fin 3 → ℝ) ∈ coreSet gloveGame3 := by
  rw [mem_coreSet_iff_forall_finset]
  refine ⟨?_, fun S ↦ ?_⟩
  · rw [Fin.sum_univ_three]
    have huniv : gloveGame3 Finset.univ = 1 := by
      rw [gloveGame3_def]
      simp
    rw [huniv]
    norm_num
  · by_cases h0 : (0 : Fin 3) ∈ S
    · have hnonneg : ∀ i ∈ S.erase 0, (0 : ℝ) ≤ (![1, 0, 0] : Fin 3 → ℝ) i := by
        intro i _
        fin_cases i <;> norm_num
      have hsum : (1 : ℝ) ≤ ∑ i ∈ S, (![1, 0, 0] : Fin 3 → ℝ) i := by
        rw [← Finset.add_sum_erase S _ h0]
        have hsum_er : 0 ≤ ∑ i ∈ S.erase 0, (![1, 0, 0] : Fin 3 → ℝ) i :=
          Finset.sum_nonneg hnonneg
        have hval0 : (![1, 0, 0] : Fin 3 → ℝ) 0 = 1 := rfl
        linarith
      exact (gloveGame3_le_one S).trans hsum
    · have hS0 : gloveGame3 S = 0 := by simp [gloveGame3_def, h0]
      rw [hS0]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      fin_cases i <;> norm_num

/-- Gillies' core of `gloveGame3` is nonempty. -/
theorem nonempty_coreSet_gloveGame3 : (coreSet gloveGame3).Nonempty :=
  ⟨![1, 0, 0], mem_coreSet_gloveGame3⟩

private lemma shapleyValue_gloveGame3_zero : shapleyValue gloveGame3 0 = 2 / 3 := by
  have herase : (Finset.univ.erase (0 : Fin 3)).powerset = {∅, {1}, {2}, {1, 2}} := by decide
  rw [shapleyValue_def, herase]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hc : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have hw0 : shapleyWeight 3 (∅ : Finset (Fin 3)).card = 1 / 3 := by
    rw [shapleyWeight_def]
    norm_num [Nat.factorial]
  have hw1 : shapleyWeight 3 ({1} : Finset (Fin 3)).card = 1 / 6 := by
    rw [shapleyWeight_def]
    norm_num [Nat.factorial]
  have hw2 : shapleyWeight 3 ({2} : Finset (Fin 3)).card = 1 / 6 := by
    have hcard : ({2} : Finset (Fin 3)).card = 1 := rfl
    rw [hcard, shapleyWeight_def]
    norm_num [Nat.factorial]
  have hw12 : shapleyWeight 3 ({1, 2} : Finset (Fin 3)).card = 1 / 3 := by
    have hcard : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    rw [hcard, shapleyWeight_def]
    norm_num [Nat.factorial]
  have hv_empty : gloveGame3 (insert 0 ∅) - gloveGame3 ∅ = 0 := by
    simp [gloveGame3_def]
  have hv_1 : gloveGame3 (insert 0 {1}) - gloveGame3 {1} = 1 := by
    have h1 : gloveGame3 (insert 0 {1}) = 1 := by simp [gloveGame3_def]
    have h2 : gloveGame3 {1} = 0 := by simp [gloveGame3_def]
    linarith
  have hv_2 : gloveGame3 (insert 0 {2}) - gloveGame3 {2} = 1 := by
    have h1 : gloveGame3 (insert 0 {2}) = 1 := by simp [gloveGame3_def]
    have h2 : gloveGame3 {2} = 0 := by simp [gloveGame3_def]
    linarith
  have hv_12 : gloveGame3 (insert 0 {1, 2}) - gloveGame3 {1, 2} = 1 := by
    have h1 : gloveGame3 (insert 0 {1, 2}) = 1 := by simp [gloveGame3_def]
    have h2 : gloveGame3 {1, 2} = 0 := by simp [gloveGame3_def]
    linarith
  rw [hc, hw0, hw1, hw2, hw12, hv_empty, hv_1, hv_2, hv_12]
  norm_num

private lemma shapleyValue_gloveGame3_one : shapleyValue gloveGame3 1 = 1 / 6 := by
  have hsym : shapleyValue gloveGame3 1 = shapleyValue gloveGame3 2 := by
    refine shapleyValue_eq_of_symmetric fun S h1 h2 ↦ ?_
    simp [gloveGame3_def, h1, h2]
  have heff : ∑ i : Fin 3, shapleyValue gloveGame3 i = gloveGame3 Finset.univ :=
    isEfficient_iff.mp (isEfficient_shapleyValue isGrounded_gloveGame3)
  have huniv : gloveGame3 Finset.univ = 1 := by simp [gloveGame3_def]
  rw [Fin.sum_univ_three, huniv, shapleyValue_gloveGame3_zero, ← hsym] at heff
  linarith

/-- **Non-Core Separation of the Shapley Value**: although `gloveGame3` is grounded, superadditive,
and has a nonempty core, its Shapley value `(2/3, 1/6, 1/6)` lies strictly outside
`coreSet gloveGame3` (violating coalitional rationality on `{0, 1}`). -/
theorem shapleyValue_gloveGame3_notMem_coreSet :
    shapleyValue gloveGame3 ∉ coreSet gloveGame3 := by
  intro hmem
  have hcore : IsInCore gloveGame3 (shapleyValue gloveGame3) := isInCore_iff.mpr hmem
  have h01 := hcore.le_sum {0, 1}
  have hv01 : gloveGame3 {0, 1} = 1 := by simp [gloveGame3_def]
  have hsum01 :
      ∑ i ∈ ({0, 1} : Finset (Fin 3)), shapleyValue gloveGame3 i =
        shapleyValue gloveGame3 0 + shapleyValue gloveGame3 1 := by
    rw [Finset.sum_pair (by decide)]
  rw [hv01, hsum01, shapleyValue_gloveGame3_zero, shapleyValue_gloveGame3_one] at h01
  linarith

end GloveGameSeparation

end CooperativeGame
