module

public import PaperLib.SetTheory.IteratedProperForcing.ModelCardArith

/-!
# Atomic Weak Forcing, Uniform Definability, and Atomic Truth Lemma

Atomic weak forcing relations (under standard Lean axioms) over an arbitrary transitive
$\mathrm{ZF}$-model `M : ZFClass.{u}` and an internal forcing preorder `(pSet, leSet, one) ∈ M`,
matching `ZFSet.nameVal` and `ZFClass.genericExtension`:

1. **Atomic weak forcing (`ForcesSub`, `ForcesEq`, `ForcesMem`)**:
   single-recursion well-founded definition of `p ⊩* σ ⊆ τ` on `max σ.rank τ.rank`, deriving
   `ForcesEq` and `ForcesMem`, together with monotonicity, dense-openness, and reflexivity.
2. **Internal computability & uniform definability**:
   `IsZFModel.exists_forcesSub_table` via `exists_wfRec` and parameter-free uniform definability
   `uDef_forcesSub`, `uDef_forcesEq`, `uDef_forcesMem` across all `ZF`-models.
3. **Atomic Truth Lemma**:
   `forcesSub_truth_iff`, `pfaEq_truth_iff`, `pfaMem_truth_iff` for every `M`-generic filter.
-/

public section

universe u

open FirstOrder FirstOrder.Language

namespace ZFClass

/-! ### 1. Atomic Weak Forcing (`ForcesSub`, `ForcesEq`, `ForcesMem`) -/

section AtomicForcing

private noncomputable def pairRank (x : ZFSet.{u} × ZFSet.{u}) : Ordinal.{u} :=
  max x.1.rank x.2.rank

private theorem wf_pairRank : WellFounded (InvImage (· < ·) pairRank.{u}) :=
  InvImage.wf pairRank wellFounded_lt

private theorem pairRank_lt {π s σ π' s' τ : ZFSet.{u}}
    (h1 : ZFSet.pair π s ∈ σ) (h2 : ZFSet.pair π' s' ∈ τ) :
    pairRank (π, π') < pairRank (σ, τ) :=
  max_lt_iff.mpr
    ⟨(ZFSet.rank_lt_of_pair_mem h1).trans_le (le_max_left _ _),
     (ZFSet.rank_lt_of_pair_mem h2).trans_le (le_max_right _ _)⟩

private theorem pairRank_lt_swap {π s σ π' s' τ : ZFSet.{u}}
    (h1 : ZFSet.pair π s ∈ σ) (h2 : ZFSet.pair π' s' ∈ τ) :
    pairRank (π', π) < pairRank (σ, τ) :=
  max_lt_iff.mpr
    ⟨(ZFSet.rank_lt_of_pair_mem h2).trans_le (le_max_right _ _),
     (ZFSet.rank_lt_of_pair_mem h1).trans_le (le_max_left _ _)⟩

private noncomputable def forcesSubAux (pSet leSet : ZFSet.{u}) :
    ZFSet.{u} × ZFSet.{u} → ZFSet.{u} → Prop :=
  WellFounded.fix wf_pairRank fun x ih p ↦
    p ∈ pSet ∧
    ∀ π s : ZFSet.{u}, (h1 : ZFSet.pair π s ∈ x.1) → s ∈ pSet →
      ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet → ZFSet.pair q s ∈ leSet →
        ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧
          ∃ π' s' : ZFSet.{u}, ∃ h2 : ZFSet.pair π' s' ∈ x.2, s' ∈ pSet ∧
            ZFSet.pair r s' ∈ leSet ∧
            ih (π, π') (pairRank_lt h1 h2) r ∧
            ih (π', π) (pairRank_lt_swap h1 h2) r

/-- Atomic weak forcing of inclusion: `p ⊩* σ ⊆ τ` for a forcing preorder `(pSet, leSet)` and
arbitrary sets `σ, τ` interpreted as forcing names via `ZFSet.nameVal`. -/
def ForcesSub (pSet leSet p σ τ : ZFSet.{u}) : Prop :=
  forcesSubAux pSet leSet (σ, τ) p

theorem forcesSub_iff {pSet leSet p σ τ : ZFSet.{u}} :
    ForcesSub pSet leSet p σ τ ↔
      p ∈ pSet ∧
      ∀ π s : ZFSet.{u}, ZFSet.pair π s ∈ σ → s ∈ pSet →
        ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet → ZFSet.pair q s ∈ leSet →
          ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧
            ∃ π' s' : ZFSet.{u}, ZFSet.pair π' s' ∈ τ ∧ s' ∈ pSet ∧
              ZFSet.pair r s' ∈ leSet ∧
              ForcesSub pSet leSet r π π' ∧
              ForcesSub pSet leSet r π' π := by
  unfold ForcesSub
  conv_lhs => rw [forcesSubAux, WellFounded.fix_eq]
  simp only [exists_prop]
  rfl

/-- Atomic weak forcing of equality: `p ⊩* σ = τ`. -/
@[expose] def ForcesEq (pSet leSet p σ τ : ZFSet.{u}) : Prop :=
  ForcesSub pSet leSet p σ τ ∧ ForcesSub pSet leSet p τ σ

theorem forcesEq_def (pSet leSet p σ τ : ZFSet.{u}) :
    ForcesEq pSet leSet p σ τ =
      (ForcesSub pSet leSet p σ τ ∧ ForcesSub pSet leSet p τ σ) := rfl

@[grind =]
theorem forcesEq_iff {pSet leSet p σ τ : ZFSet.{u}} :
    ForcesEq pSet leSet p σ τ ↔
      ForcesSub pSet leSet p σ τ ∧ ForcesSub pSet leSet p τ σ := Iff.rfl

/-- Atomic weak forcing of membership: `p ⊩* σ ∈ τ`. -/
@[expose] def ForcesMem (pSet leSet p σ τ : ZFSet.{u}) : Prop :=
  p ∈ pSet ∧
  ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
    ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧
      ∃ π' s' : ZFSet.{u}, ZFSet.pair π' s' ∈ τ ∧ s' ∈ pSet ∧
        ZFSet.pair r s' ∈ leSet ∧ ForcesEq pSet leSet r σ π'

theorem forcesMem_def (pSet leSet p σ τ : ZFSet.{u}) :
    ForcesMem pSet leSet p σ τ =
      (p ∈ pSet ∧
        ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
          ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧
            ∃ π' s' : ZFSet.{u}, ZFSet.pair π' s' ∈ τ ∧ s' ∈ pSet ∧
              ZFSet.pair r s' ∈ leSet ∧ ForcesEq pSet leSet r σ π') := rfl

@[grind =]
theorem forcesMem_iff {pSet leSet p σ τ : ZFSet.{u}} :
    ForcesMem pSet leSet p σ τ ↔
      p ∈ pSet ∧
      ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧
          ∃ π' s' : ZFSet.{u}, ZFSet.pair π' s' ∈ τ ∧ s' ∈ pSet ∧
            ZFSet.pair r s' ∈ leSet ∧ ForcesEq pSet leSet r σ π' := Iff.rfl

@[simp]
theorem not_forcesSub_empty_pSet (leSet p σ τ : ZFSet.{u}) :
    ¬ ForcesSub ∅ leSet p σ τ := fun h ↦
  ZFSet.notMem_empty p (forcesSub_iff.mp h).1

@[simp]
theorem not_forcesEq_empty_pSet (leSet p σ τ : ZFSet.{u}) :
    ¬ ForcesEq ∅ leSet p σ τ := fun h ↦
  not_forcesSub_empty_pSet leSet p σ τ h.1

@[simp]
theorem not_forcesMem_empty_pSet (leSet p σ τ : ZFSet.{u}) :
    ¬ ForcesMem ∅ leSet p σ τ := fun h ↦
  ZFSet.notMem_empty p h.1

theorem ForcesSub.mem_pSet {pSet leSet p σ τ : ZFSet.{u}}
    (h : ForcesSub pSet leSet p σ τ) : p ∈ pSet :=
  (forcesSub_iff.mp h).1

theorem ForcesEq.mem_pSet {pSet leSet p σ τ : ZFSet.{u}}
    (h : ForcesEq pSet leSet p σ τ) : p ∈ pSet :=
  h.1.mem_pSet

theorem ForcesMem.mem_pSet {pSet leSet p σ τ : ZFSet.{u}}
    (h : ForcesMem pSet leSet p σ τ) : p ∈ pSet :=
  h.1

theorem ForcesEq.symm {pSet leSet p σ τ : ZFSet.{u}}
    (h : ForcesEq pSet leSet p σ τ) : ForcesEq pSet leSet p τ σ :=
  ⟨h.2, h.1⟩

theorem ForcesSub.mono {pSet leSet one p q σ τ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hq : q ∈ pSet) (hqp : ZFSet.pair q p ∈ leSet) (h : ForcesSub pSet leSet p σ τ) :
    ForcesSub pSet leSet q σ τ := by
  obtain ⟨hp, hsub⟩ := forcesSub_iff.mp h
  refine forcesSub_iff.mpr ⟨hq, fun π s hπs hs q' hq' hq'q hq's ↦ ?_⟩
  exact hsub π s hπs hs q' hq' (hP.2.2.2.1 q' hq' q hq p hp hq'q hqp) hq's

theorem ForcesEq.mono {pSet leSet one p q σ τ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hq : q ∈ pSet) (hqp : ZFSet.pair q p ∈ leSet) (h : ForcesEq pSet leSet p σ τ) :
    ForcesEq pSet leSet q σ τ :=
  ⟨h.1.mono hP hq hqp, h.2.mono hP hq hqp⟩

theorem ForcesMem.mono {pSet leSet one p q σ τ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hq : q ∈ pSet) (hqp : ZFSet.pair q p ∈ leSet) (h : ForcesMem pSet leSet p σ τ) :
    ForcesMem pSet leSet q σ τ :=
  ⟨hq, fun q' hq' hq'q ↦ h.2 q' hq' (hP.2.2.2.1 q' hq' q hq p h.1 hq'q hqp)⟩

theorem forcesSub_of_dense {pSet leSet one p σ τ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet)
    (hd : ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
      ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ ForcesSub pSet leSet r σ τ) :
    ForcesSub pSet leSet p σ τ := by
  refine forcesSub_iff.mpr ⟨hp, fun π s hπs hs q hq hqp hqs ↦ ?_⟩
  obtain ⟨r₁, hr₁, hr₁q, hr₁sub⟩ := hd q hq hqp
  obtain ⟨r, hr, hrr₁, hrest⟩ := (forcesSub_iff.mp hr₁sub).2 π s hπs hs r₁ hr₁
    (hP.2.2.1 r₁ hr₁) (hP.2.2.2.1 r₁ hr₁ q hq s hs hr₁q hqs)
  exact ⟨r, hr, hP.2.2.2.1 r hr r₁ hr₁ q hq hrr₁ hr₁q, hrest⟩

theorem forcesEq_of_dense {pSet leSet one p σ τ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet)
    (hd : ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
      ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ ForcesEq pSet leSet r σ τ) :
    ForcesEq pSet leSet p σ τ :=
  ⟨forcesSub_of_dense hP hp fun q hq hqp ↦
      let ⟨r, hr, hrq, hEq⟩ := hd q hq hqp; ⟨r, hr, hrq, hEq.1⟩,
   forcesSub_of_dense hP hp fun q hq hqp ↦
      let ⟨r, hr, hrq, hEq⟩ := hd q hq hqp; ⟨r, hr, hrq, hEq.2⟩⟩

theorem forcesMem_of_dense {pSet leSet one p σ τ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet)
    (hd : ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
      ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ ForcesMem pSet leSet r σ τ) :
    ForcesMem pSet leSet p σ τ := by
  refine ⟨hp, fun q hq hqp ↦ ?_⟩
  obtain ⟨r₁, hr₁, hr₁q, hr₁m⟩ := hd q hq hqp
  obtain ⟨r, hr, hrr₁, hrest⟩ := hr₁m.2 r₁ hr₁ (hP.2.2.1 r₁ hr₁)
  exact ⟨r, hr, hP.2.2.2.1 r hr r₁ hr₁ q hq hrr₁ hr₁q, hrest⟩

theorem forcesSub_refl {pSet leSet one p σ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet) :
    ForcesSub pSet leSet p σ σ := by
  induction σ using
      (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction generalizing p with
  | h σ ih =>
    refine forcesSub_iff.mpr ⟨hp, fun π s hπs hs q hq _ hqs ↦ ?_⟩
    exact ⟨q, hq, hP.2.2.1 q hq, π, s, hπs, hs, hqs,
      ih π (ZFSet.rank_lt_of_pair_mem hπs) hq,
      ih π (ZFSet.rank_lt_of_pair_mem hπs) hq⟩

theorem forcesEq_refl {pSet leSet one p σ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet) :
    ForcesEq pSet leSet p σ σ :=
  ⟨forcesSub_refl hP hp, forcesSub_refl hP hp⟩

end AtomicForcing

/-! ### 2. Internal Computability and Uniform Definability of Atomic Forcing -/

section AtomicDefinability

lemma pair_fst_mem_of_isTransitive {T a b c : ZFSet.{u}}
    (hT : T.IsTransitive) (hc : c ∈ T) (hp : ZFSet.pair a b ∈ c) : a ∈ T := by
  have h1 : ZFSet.pair a b ∈ T := hT c hc hp
  have h2 : ({a} : ZFSet.{u}) ∈ T := hT _ h1 (by rw [ZFSet.pair]; exact ZFSet.mem_insert _ _)
  exact hT _ h2 (ZFSet.mem_singleton.mpr rfl)

lemma pair_snd_mem_of_isTransitive {T a b c : ZFSet.{u}}
    (hT : T.IsTransitive) (hc : c ∈ T) (hp : ZFSet.pair a b ∈ c) : b ∈ T := by
  have h1 : ZFSet.pair a b ∈ T := hT c hc hp
  have h2 : ({a, b} : ZFSet.{u}) ∈ T :=
    hT _ h1 (by rw [ZFSet.pair]; exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))
  exact hT _ h2 (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))

lemma pair_fst_mem_of_isTransitiveClass {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {a b c : ZFSet.{u}} (hc : c ∈ M) (hp : ZFSet.pair a b ∈ c) : a ∈ M := by
  have h1 : ZFSet.pair a b ∈ M := hM.mem_of_mem hc hp
  have h2 : ({a} : ZFSet.{u}) ∈ M :=
    hM.mem_of_mem h1 (by rw [ZFSet.pair]; exact ZFSet.mem_insert _ _)
  exact hM.mem_of_mem h2 (ZFSet.mem_singleton.mpr rfl)

lemma pair_snd_mem_of_isTransitiveClass {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {a b c : ZFSet.{u}} (hc : c ∈ M) (hp : ZFSet.pair a b ∈ c) : b ∈ M := by
  have h1 : ZFSet.pair a b ∈ M := hM.mem_of_mem hc hp
  have h2 : ({a, b} : ZFSet.{u}) ∈ M := hM.mem_of_mem h1
    (by rw [ZFSet.pair]; exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))
  exact hM.mem_of_mem h2 (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))

private lemma fst_mem_of_pair_mem_class {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {a b : ZFSet.{u}} (hp : ZFSet.pair a b ∈ M) : a ∈ M :=
  hM.mem_of_mem (hM.mem_of_mem hp (by rw [ZFSet.pair]; exact ZFSet.mem_insert _ _))
    (ZFSet.mem_singleton.mpr rfl)

private lemma snd_mem_of_pair_mem_class {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {a b : ZFSet.{u}} (hp : ZFSet.pair a b ∈ M) : b ∈ M :=
  hM.mem_of_mem (hM.mem_of_mem hp
    (by rw [ZFSet.pair]; exact ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)))
    (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))

private theorem uDef_pairOfPairs :
    UniformDef IsTransitiveClass.{u} 5
      (fun _ xs ↦ (xs 4).val = ZFSet.pair (ZFSet.pair (xs 0).val (xs 1).val)
        (ZFSet.pair (xs 2).val (xs 3).val)) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h ↦ ⟨⟨ZFSet.pair (xs 0).val (xs 1).val, fst_mem_of_pair_mem_class hM (h ▸
        (xs 4).property)⟩,
      ⟨ZFSet.pair (xs 2).val (xs 3).val, snd_mem_of_pair_mem_class hM (h ▸
          (xs 4).property)⟩, rfl, rfl, h⟩,
      fun ⟨_, _, hu, hv, hp⟩ ↦ by rw [hp, hu, hv]⟩)
    (UniformDef.ex (UniformDef.ex
      ((uDef_isPair.relabel ![2, 3, 1]).and
        ((uDef_isPair.relabel ![4, 5, 0]).and (uDef_isPair.relabel ![1, 0, 6])))))

private theorem uDef_pairPairMem :
    UniformDef IsTransitiveClass.{u} 4
      (fun _ xs ↦ ZFSet.pair (ZFSet.pair (xs 0).val (xs 1).val) (xs 2).val ∈ (xs 3).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun h ↦ ⟨⟨_, pair_fst_mem_of_isTransitiveClass hM (xs 3).property h⟩, rfl, h⟩,
      fun ⟨_, hu, h⟩ ↦ hu ▸ h⟩)
    (UniformDef.ex ((uDef_isPair.relabel ![1, 2, 0]).and (uDef_pairMem.relabel ![0, 3, 4])))

private theorem uDef_memFst :
    UniformDef IsTransitiveClass.{u} 2
      (fun _ xs ↦ ∃ s : ZFSet.{u}, ZFSet.pair (xs 0).val s ∈ (xs 1).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨⟨s, pair_snd_mem_of_isTransitiveClass hM (xs 1).property hs⟩, hs⟩,
      fun ⟨s, hs⟩ ↦ ⟨s.val, hs⟩⟩)
    (UniformDef.ex (uDef_pairMem.relabel ![1, 0, 2]))

private def ForcesSubBody (pSet leSet c d F q : ZFSet.{u}) : Prop :=
  q ∈ pSet ∧
  ∀ π s : ZFSet.{u}, ZFSet.pair π s ∈ c → s ∈ pSet →
    ∀ q' ∈ pSet, ZFSet.pair q' q ∈ leSet → ZFSet.pair q' s ∈ leSet →
      ∃ r ∈ pSet, ZFSet.pair r q' ∈ leSet ∧
        ∃ π' s' : ZFSet.{u}, ZFSet.pair π' s' ∈ d ∧ s' ∈ pSet ∧
          ZFSet.pair r s' ∈ leSet ∧
          (∃ S1, ZFSet.pair (ZFSet.pair π π') S1 ∈ F ∧ r ∈ S1) ∧
          (∃ S2, ZFSet.pair (ZFSet.pair π' π) S2 ∈ F ∧ r ∈ S2)

private def ForcesSubStep (pSet leSet c d F S : ZFSet.{u}) : Prop :=
  ∀ q : ZFSet.{u}, q ∈ S ↔ ForcesSubBody pSet leSet c d F q

private theorem uDef_forcesSubBody :
    UniformDef IsTransitiveClass.{u} 6
      (fun _ xs ↦ ForcesSubBody (xs 0).val (xs 1).val (xs 2).val (xs 3).val (xs 4).val
          (xs 5).val) := by
  have hinner : UniformDef IsTransitiveClass.{u} 9
      (fun M ys ↦
        ∃ r : M, r.val ∈ (ys 3).val ∧ ZFSet.pair r.val (ys 0).val ∈ (ys 4).val ∧
          ∃ π' s' : M, ZFSet.pair π'.val s'.val ∈ (ys 6).val ∧ s'.val ∈ (ys 3).val ∧
            ZFSet.pair r.val s'.val ∈ (ys 4).val ∧
            (∃ S1 : M, ZFSet.pair (ZFSet.pair (ys 2).val π'.val) S1.val ∈ (ys 7).val ∧
                r.val ∈ S1.val) ∧
            (∃ S2 : M, ZFSet.pair (ZFSet.pair π'.val (ys 2).val) S2.val ∈ (ys 7).val ∧
                r.val ∈ S2.val)) :=
    UniformDef.congr (fun _ _ ys ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      UniformDef.ex ((UniformDef.of_mem 0 4).and <|
        (uDef_pairMem.relabel ![0, 1, 5]).and <|
        UniformDef.ex (UniformDef.ex
          ((uDef_pairMem.relabel ![1, 0, 9]).and <|
          (UniformDef.of_mem 0 6).and <|
          (uDef_pairMem.relabel ![2, 0, 7]).and <|
          (UniformDef.ex ((uDef_pairPairMem.relabel ![6, 2, 0, 11]).and
            (UniformDef.of_mem 3 0))).and <|
          (UniformDef.ex ((uDef_pairPairMem.relabel ![2, 6, 0, 11]).and
            (UniformDef.of_mem 3 0))))))
  refine UniformDef.congr (fun _ hM xs ↦ by
    simp only [ForcesSubBody, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine and_congr_right fun _ ↦ ⟨fun h π s hπs hs q' hq' hq'q hq's ↦ ?_,
      fun h π s hπs hs q' hq' hq'q hq's ↦ ?_⟩
    · obtain ⟨r, hr, hrq', π', s', hπ's', hs', hrs', ⟨S1, hS1, hrS1⟩, ⟨S2, hS2, hrS2⟩⟩ :=
        h π.val s.val hπs hs q'.val hq' hq'q hq's
      exact ⟨⟨r, hM.mem_of_mem (xs 0).property hr⟩, hr, hrq',
        ⟨π', pair_fst_mem_of_isTransitiveClass hM (xs 3).property hπ's'⟩,
        ⟨s', pair_snd_mem_of_isTransitiveClass hM (xs 3).property hπ's'⟩,
        hπ's', hs', hrs',
        ⟨⟨S1, pair_snd_mem_of_isTransitiveClass hM (xs 4).property hS1⟩, hS1, hrS1⟩,
        ⟨⟨S2, pair_snd_mem_of_isTransitiveClass hM (xs 4).property hS2⟩, hS2, hrS2⟩⟩
    · obtain ⟨r, hr, hrq', π', s', hπ's', hs', hrs', ⟨S1, hS1, hrS1⟩, ⟨S2, hS2, hrS2⟩⟩ :=
        h ⟨π, pair_fst_mem_of_isTransitiveClass hM (xs 2).property hπs⟩
          ⟨s, pair_snd_mem_of_isTransitiveClass hM (xs 2).property hπs⟩ hπs hs
          ⟨q', hM.mem_of_mem (xs 0).property hq'⟩ hq' hq'q hq's
      exact ⟨r.val, hr, hrq', π'.val, s'.val, hπ's', hs', hrs',
        ⟨S1.val, hS1, hrS1⟩, ⟨S2.val, hS2, hrS2⟩⟩) <|
    (UniformDef.of_mem 5 0).and <|
    UniformDef.all (UniformDef.all
      ((uDef_pairMem.relabel ![1, 0, 4]).imp <|
      (UniformDef.of_mem 0 2).imp <|
      UniformDef.all
        ((UniformDef.of_mem 0 3).imp <|
        (uDef_pairMem.relabel ![0, 8, 4]).imp <|
        (uDef_pairMem.relabel ![0, 1, 4]).imp hinner)))

private theorem uDef_forcesSubStep :
    UniformDef IsTransitiveClass.{u} 6
      (fun _ xs ↦ ForcesSubStep (xs 0).val (xs 1).val (xs 2).val (xs 3).val (xs 4).val
          (xs 5).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    simp only [ForcesSubStep, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine ⟨fun h q ↦ h q.val, fun h q ↦ ⟨fun hqS ↦ (h ⟨q, hM.mem_of_mem
        (xs 5).property hqS⟩).mp hqS,
      fun hB ↦ (h ⟨q, hM.mem_of_mem (xs 0).property hB.1⟩).mpr hB⟩⟩) <|
    UniformDef.all ((UniformDef.of_mem 0 6).iff (uDef_forcesSubBody.relabel ![1, 2, 3, 4, 5, 0]))

private lemma forcesSub_table_match {pSet leSet T F : ZFSet.{u}}
    (hTtr : T.IsTransitive)
    (hFfunc : ∀ a ∈ T.prod T, ∃! S, ZFSet.pair a S ∈ F)
    (hFstep : ∀ c ∈ T, ∀ d ∈ T, ∀ S, ZFSet.pair (ZFSet.pair c d) S ∈ F →
      ForcesSubStep pSet leSet c d F S) :
    ∀ x : ZFSet.{u} × ZFSet.{u}, x.1 ∈ T → x.2 ∈ T →
      ∀ S, ZFSet.pair (ZFSet.pair x.1 x.2) S ∈ F →
        ∀ q, q ∈ S ↔ ForcesSub pSet leSet q x.1 x.2 := by
  intro x
  induction x using wf_pairRank.induction with
  | h x ih =>
    intro hcT hdT S hS q
    rw [hFstep x.1 hcT x.2 hdT S hS q, forcesSub_iff]
    refine and_congr_right fun _ ↦
      forall_congr' fun π ↦ forall_congr' fun s ↦
      imp_congr_right fun hπs ↦ imp_congr_right fun _ ↦
      forall_congr' fun q' ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ exists_congr fun r ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ exists_congr fun π' ↦ exists_congr fun s' ↦
      and_congr_right fun hπ's' ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have hπT : π ∈ T := pair_fst_mem_of_isTransitive hTtr hcT hπs
    have hπ'T : π' ∈ T := pair_fst_mem_of_isTransitive hTtr hdT hπ's'
    obtain ⟨S1, hS1, hS1u⟩ := hFfunc (ZFSet.pair π π') (ZFSet.pair_mem_prod.mpr ⟨hπT, hπ'T⟩)
    obtain ⟨S2, hS2, hS2u⟩ := hFfunc (ZFSet.pair π' π) (ZFSet.pair_mem_prod.mpr ⟨hπ'T, hπT⟩)
    exact and_congr
      ⟨fun ⟨S1', hS1', hrS1'⟩ ↦ (ih (π, π') (pairRank_lt hπs hπ's') hπT hπ'T S1 hS1 r).mp
          (hS1u S1' hS1' ▸ hrS1'),
       fun hr ↦ ⟨S1, hS1, (ih (π, π') (pairRank_lt hπs hπ's') hπT hπ'T S1 hS1 r).mpr hr⟩⟩
      ⟨fun ⟨S2', hS2', hrS2'⟩ ↦ (ih (π', π) (pairRank_lt_swap hπs hπ's') hπ'T hπT S2 hS2 r).mp
          (hS2u S2' hS2' ▸ hrS2'),
       fun hr ↦ ⟨S2, hS2, (ih (π', π) (pairRank_lt_swap hπs hπ's') hπ'T hπT S2 hS2 r).mpr hr⟩⟩

private lemma exists_forcesSub_table_step {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet T : ZFSet.{u}} (hpSet : pSet ∈ M) (hleSet : leSet ∈ M)
    (hT : T ∈ M) (hTtr : T.IsTransitive) :
    ∃ F ∈ M, ZFSet.IsFunc (T.prod T) (powersetM M pSet) F ∧
      ∀ c ∈ T, ∀ d ∈ T, ∀ S, ZFSet.pair (ZFSet.pair c d) S ∈ F →
        ForcesSubStep pSet leSet c d F S ∧
        ∀ q, q ∈ S ↔ ForcesSub pSet leSet q c d := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let A := T.prod T
  have hAM : A ∈ M := hrud.prod_mem hT hT
  let E := (A.prod A).sep fun z ↦
    ∃ a b c d : ZFSet.{u}, z = ZFSet.pair (ZFSet.pair a b) (ZFSet.pair c d) ∧
      (((∃ s, ZFSet.pair a s ∈ c) ∧ (∃ s', ZFSet.pair b s' ∈ d)) ∨
       ((∃ s, ZFSet.pair b s ∈ c) ∧ (∃ s', ZFSet.pair a s' ∈ d)))
  have hEM : E ∈ M := by
    have hEdef : ModelDef M 1 (fun xs ↦
        ∃ a b c d : M, (xs 0).val = ZFSet.pair (ZFSet.pair a.val b.val) (ZFSet.pair c.val d.val) ∧
          (((∃ s, ZFSet.pair a.val s ∈ c.val) ∧ (∃ s', ZFSet.pair b.val s' ∈ d.val)) ∨
           ((∃ s, ZFSet.pair b.val s ∈ c.val) ∧ (∃ s', ZFSet.pair a.val s' ∈ d.val)))) :=
      ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
        <| ModelDef.ex (ModelDef.ex (ModelDef.ex (ModelDef.ex
          (((uDef_pairOfPairs.toModelDef htr).relabel ![3, 2, 1, 0, 4]).and
            ((((uDef_memFst.toModelDef htr).relabel ![3, 1]).and
              ((uDef_memFst.toModelDef htr).relabel ![2, 0])).or
             (((uDef_memFst.toModelDef htr).relabel ![2, 1]).and
              ((uDef_memFst.toModelDef htr).relabel ![3, 0])))))))
    refine (ModelDef.congr (fun xs ↦ ⟨fun ⟨a, b, c, d, hz, hcond⟩ ↦ ?_,
      fun ⟨a, b, c, d, hz, hcond⟩ ↦ ⟨a.val, b.val, c.val, d.val, hz, hcond⟩⟩) hEdef).sep_mem
      htr hM.satisfiesComprehension (hrud.prod_mem hAM hAM)
    have h1 : ZFSet.pair a b ∈ M := fst_mem_of_pair_mem_class htr (hz ▸ (xs 0).property)
    have h2 : ZFSet.pair c d ∈ M := snd_mem_of_pair_mem_class htr (hz ▸ (xs 0).property)
    exact ⟨⟨a, fst_mem_of_pair_mem_class htr h1⟩, ⟨b, snd_mem_of_pair_mem_class htr h1⟩,
      ⟨c, fst_mem_of_pair_mem_class htr h2⟩, ⟨d, snd_mem_of_pair_mem_class htr h2⟩, hz, hcond⟩
  have hwfV : WellFounded (fun u v : A ↦ ZFSet.pair u.val v.val ∈ E) := by
    let rk : A → Ordinal.{u} := fun u ↦ by
      classical
      have hex := ZFSet.mem_prod.mp u.property
      exact max (Classical.choose hex).rank (Classical.choose (Classical.choose_spec hex).2).rank
    have hrk_pair : ∀ a b (ha : a ∈ T) (hb : b ∈ T),
        rk ⟨ZFSet.pair a b, ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩⟩ = max a.rank b.rank := by
      intro a b ha hb
      classical
      dsimp only [rk]
      set hex := ZFSet.mem_prod.mp (ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩)
      have hspec := Classical.choose_spec hex
      have hspec2 := Classical.choose_spec hspec.2
      obtain ⟨h1, h2⟩ := ZFSet.pair_injective hspec2.2
      exact congrArg₂ max (congrArg ZFSet.rank h1.symm) (congrArg ZFSet.rank h2.symm)
    refine Subrelation.wf (r := InvImage (· < ·) rk) (fun {u v} huv ↦ ?_)
      (InvImage.wf rk wellFounded_lt)
    obtain ⟨_, a, b, c, d, hp, hcond⟩ := ZFSet.mem_sep.mp huv
    obtain ⟨huEq, hvEq⟩ := ZFSet.pair_injective hp
    have huP := ZFSet.pair_mem_prod.mp (huEq ▸ u.property)
    have hvP := ZFSet.pair_mem_prod.mp (hvEq ▸ v.property)
    have hru : rk u = max a.rank b.rank := by
      have : u = ⟨ZFSet.pair a b, ZFSet.pair_mem_prod.mpr huP⟩ := Subtype.ext huEq
      rw [this, hrk_pair a b huP.1 huP.2]
    have hrv : rk v = max c.rank d.rank := by
      have : v = ⟨ZFSet.pair c d, ZFSet.pair_mem_prod.mpr hvP⟩ := Subtype.ext hvEq
      rw [this, hrk_pair c d hvP.1 hvP.2]
    change rk u < rk v
    rw [hru, hrv]
    rcases hcond with ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩ | ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩
    · exact pairRank_lt hs hs'
    · exact pairRank_lt_swap hs hs'
  have hwfM : IsModelWellFounded M A E := isModelWellFounded_of_wellFounded M hwfV
  let G : M → M → M → Prop := fun a h y ↦
    ∃ c d : M, a.val = ZFSet.pair c.val d.val ∧ ForcesSubStep pSet leSet c.val d.val h.val y.val
  have hGdef : ModelDef M 3 (fun xs ↦ G (xs 0) (xs 1) (xs 2)) :=
    ModelDef.congr (fun xs ↦ by
      simp only [G, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      ModelDef.ex (ModelDef.ex
        (((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and
          (((((uDef_forcesSubStep.toModelDef htr).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩).relabel
            ![1, 0, 3, 4]))))
  have htot : ∀ a : M, a.val ∈ A → ∀ h : M, ZFSet.IsZFPartialFunc h.val →
      ZFSet.pfaDm h.val = ZFSet.predRel A E a.val → ∃! y : M, G a h y := by
    intro a haA h _ _
    obtain ⟨c, hcT, d, hdT, haEq⟩ := ZFSet.mem_prod.mp haA
    have hcM : c ∈ M := htr.mem_of_mem hT hcT
    have hdM : d ∈ M := htr.mem_of_mem hT hdT
    let S := pSet.sep (ForcesSubBody pSet leSet c d h.val)
    have hSM : S ∈ M :=
      (((((uDef_forcesSubBody.toModelDef htr).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩).fix
        ⟨c, hcM⟩).fix ⟨d, hdM⟩).fix h |>.sep_mem htr hM.satisfiesComprehension hpSet
    refine ⟨⟨S, hSM⟩, ⟨⟨c, hcM⟩, ⟨d, hdM⟩, haEq, fun q ↦ by
      rw [ZFSet.mem_sep]; exact ⟨fun hq ↦ hq.2, fun hq ↦ ⟨hq.1, hq⟩⟩⟩, ?_⟩
    rintro y ⟨c', d', haEq', hstep⟩
    obtain ⟨hcEq, hdEq⟩ := ZFSet.pair_injective (haEq.symm.trans haEq')
    refine Subtype.ext (ZFSet.ext fun q ↦ ?_)
    rw [hstep q, ← hcEq, ← hdEq, ZFSet.mem_sep]
    exact ⟨fun hB ↦ ⟨hB.1, hB⟩, fun hq ↦ hq.2⟩
  obtain ⟨F, hFM, hFpf, hFdom, hFrec⟩ := hM.exists_wfRec hAM hEM hwfM hGdef htot
  have hFstep : ∀ c ∈ T, ∀ d ∈ T, ∀ S, ZFSet.pair (ZFSet.pair c d) S ∈ F →
      ForcesSubStep pSet leSet c d F S := by
    intro c hcT d hdT S hcdS
    have hcdA : ZFSet.pair c d ∈ A := ZFSet.pair_mem_prod.mpr ⟨hcT, hdT⟩
    obtain ⟨c', d', hp, hstep⟩ := hFrec ⟨ZFSet.pair c d, htr.mem_of_mem hAM hcdA⟩ hcdA
    obtain ⟨hcEq, hdEq⟩ := ZFSet.pair_injective hp
    have hSEq : ZFSet.zfApp F (ZFSet.pair c d) = S :=
      hFpf.2 _ _ S (ZFSet.pair_zfApp_mem (hFdom.symm ▸ hcdA)) hcdS
    intro q
    rw [← hSEq, hstep q, ← hcEq, ← hdEq]
    refine and_congr_right fun _ ↦
      forall_congr' fun π ↦ forall_congr' fun s ↦
      imp_congr_right fun hπs ↦ imp_congr_right fun _ ↦
      forall_congr' fun q' ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ exists_congr fun r ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ exists_congr fun π' ↦ exists_congr fun s' ↦
      and_congr_right fun hπ's' ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have hπT : π ∈ T := pair_fst_mem_of_isTransitive hTtr hcT hπs
    have hπ'T : π' ∈ T := pair_fst_mem_of_isTransitive hTtr hdT hπ's'
    have hpred1 : ZFSet.pair π π' ∈ ZFSet.predRel A E (ZFSet.pair c d) := by
      refine ZFSet.mem_predRel_iff.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hπT, hπ'T⟩, ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hπT, hπ'T⟩, hcdA⟩,
         π, π', c, d, rfl, .inl ⟨⟨s, hπs⟩, ⟨s', hπ's'⟩⟩⟩⟩
    have hpred2 : ZFSet.pair π' π ∈ ZFSet.predRel A E (ZFSet.pair c d) := by
      refine ZFSet.mem_predRel_iff.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hπ'T, hπT⟩, ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hπ'T, hπT⟩, hcdA⟩,
         π', π, c, d, rfl, .inr ⟨⟨s, hπs⟩, ⟨s', hπ's'⟩⟩⟩⟩
    exact and_congr
      (exists_congr fun S1 ↦ and_congr_left fun _ ↦ by
        rw [ZFSet.mem_zfRestrict_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, _, hpred1, _, rfl⟩⟩)
      (exists_congr fun S2 ↦ and_congr_left fun _ ↦ by
        rw [ZFSet.mem_zfRestrict_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, _, hpred2, _, rfl⟩⟩)
  have hFfunc : ZFSet.IsFunc A (powersetM M pSet) F := by
    refine ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨u, S, rfl⟩ := hFpf.1 p hp
      have huA : u ∈ A := hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨S, hp⟩
      obtain ⟨c, hcT, d, hdT, rfl⟩ := ZFSet.mem_prod.mp huA
      refine ZFSet.pair_mem_prod.mpr ⟨huA, mem_powersetM_iff.mpr
        ⟨fun q hqS ↦ ((hFstep c hcT d hdT S hp q).mp hqS).1,
         pair_snd_mem_of_isTransitiveClass htr hFM hp⟩⟩
    · obtain ⟨S, haS⟩ := ZFSet.pfa_mem_dom_i.mp (hFdom.symm ▸ ha)
      exact ⟨S, haS, fun S' haS' ↦ hFpf.2 a S' S haS' haS⟩
  have hFmatch := forcesSub_table_match hTtr hFfunc.2 hFstep
  exact ⟨F, hFM, hFfunc,
    fun c hcT d hdT S hS ↦ ⟨hFstep c hcT d hdT S hS, hFmatch (c, d) hcT hdT S hS⟩⟩

/-- Internal recursive computation of `ForcesSub` on `T × T` for any transitive set `T ∈ M`. -/
theorem IsZFModel.exists_forcesSub_table {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet T : ZFSet.{u}} (hpSet : pSet ∈ M) (hleSet : leSet ∈ M)
    (hT : T ∈ M) (hTtr : T.IsTransitive) :
    ∃ F ∈ M, ZFSet.IsFunc (T.prod T) (powersetM M pSet) F ∧
      ∀ c ∈ T, ∀ d ∈ T, ∀ S, ZFSet.pair (ZFSet.pair c d) S ∈ F →
        ∀ q, q ∈ S ↔ ForcesSub pSet leSet q c d := by
  obtain ⟨F, hFM, hFfunc, hFspec⟩ := exists_forcesSub_table_step hM hpSet hleSet hT hTtr
  exact ⟨F, hFM, hFfunc, fun c hc d hd S hS ↦ (hFspec c hc d hd S hS).2⟩

private lemma forcesSub_iff_table_exists {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet p σ τ : ZFSet.{u}}
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M) (hσ : σ ∈ M) (hτ : τ ∈ M) :
    ForcesSub pSet leSet p σ τ ↔
      ∃ T F : M, T.val.IsTransitive ∧ σ ∈ T.val ∧ τ ∈ T.val ∧
        ZFSet.IsFunc (T.val.prod T.val) (powersetM M pSet) F.val ∧
        (∀ c d S : M, c.val ∈ T.val → d.val ∈ T.val →
            ZFSet.pair (ZFSet.pair c.val d.val) S.val ∈ F.val →
          ForcesSubStep pSet leSet c.val d.val F.val S.val) ∧
        ∃ S : M, ZFSet.pair (ZFSet.pair σ τ) S.val ∈ F.val ∧ p ∈ S.val := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  constructor
  · intro hfor
    let T := ZFSet.trcl ({σ, τ} : ZFSet.{u})
    have hTM : T ∈ M := hM.trcl_mem (hrud.upair_mem hσ hτ)
    have hTtr : T.IsTransitive := ZFSet.isTransitive_trcl _
    have hσT : σ ∈ T := ZFSet.subset_trcl _ (ZFSet.mem_insert_iff.mpr (.inl rfl))
    have hτT : τ ∈ T :=
      ZFSet.subset_trcl _ (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
    obtain ⟨F, hFM, hFfunc, hFspec⟩ := exists_forcesSub_table_step hM hpSet hleSet hTM hTtr
    obtain ⟨S, hS, _⟩ := hFfunc.2 (ZFSet.pair σ τ) (ZFSet.pair_mem_prod.mpr ⟨hσT, hτT⟩)
    exact ⟨⟨T, hTM⟩, ⟨F, hFM⟩, hTtr, hσT, hτT, hFfunc,
      fun c d S' hc hd hS' ↦ (hFspec c.val hc d.val hd S'.val hS').1,
      ⟨S, pair_snd_mem_of_isTransitiveClass htr hFM hS⟩, hS,
      (hFspec σ hσT τ hτT S hS).2 p |>.mpr hfor⟩
  · rintro ⟨T, F, hTtr, hσT, hτT, hFfunc, hFstep, S, hS, hpS⟩
    have hstep' : ∀ c ∈ T.val, ∀ d ∈ T.val, ∀ S', ZFSet.pair (ZFSet.pair c d) S' ∈ F.val →
        ForcesSubStep pSet leSet c d F.val S' := fun c hc d hd S' hS' ↦
      hFstep ⟨c, htr.mem_of_mem T.property hc⟩ ⟨d, htr.mem_of_mem T.property hd⟩
        ⟨S', pair_snd_mem_of_isTransitiveClass htr F.property hS'⟩ hc hd hS'
    exact (forcesSub_table_match hTtr hFfunc.2 hstep' (σ, τ) hσT hτT S.val hS p).mp hpS

/-- `ForcesSub` is uniformly definable across all transitive `ZF`-models. -/
theorem uDef_forcesSub :
    UniformDef IsZFModel.{u} 5
      (fun _ xs ↦ ForcesSub (xs 0).val (xs 1).val (xs 2).val (xs 3).val (xs 4).val) := by
  have hFunc : UniformDef IsZFModel.{u} 7
      (fun M xs ↦ ZFSet.IsFunc (xs 1).val (powersetM M (xs 2).val) (xs 0).val) :=
    UniformDef.congr (fun M hM xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun h ↦ ⟨⟨_, hM.powersetM_mem (xs 2).property⟩, rfl, h⟩, fun ⟨_, hp, h⟩ ↦ hp ▸ h⟩) <|
      UniformDef.ex (((uDef_isPowersetM.mono fun _ h ↦ h.isTransitiveClass).relabel ![3, 0]).and
        ((uDef_isFunc.mono fun _ h ↦ h.isTransitiveClass).relabel ![2, 0, 1]))
  have hFuncProd : UniformDef IsZFModel.{u} 7
      (fun M xs ↦ ZFSet.IsFunc ((xs 1).val.prod (xs 1).val) (powersetM M (xs 2).val) (xs 0).val) :=
    UniformDef.congr (fun M hM xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun h ↦ ⟨⟨_, hM.isRudimentaryClosed.prod_mem (xs 1).property (xs 1).property⟩, rfl, h⟩,
        fun ⟨_, hp, h⟩ ↦ hp ▸ h⟩) <|
      UniformDef.ex (((uDef_isProd.mono fun _ h ↦ h.isTransitiveClass).relabel ![2, 2, 0]).and
        (hFunc.relabel ![1, 0, 3, 4, 5, 6, 7]))
  refine UniformDef.congr (fun M hM xs ↦ by
    rw [forcesSub_iff_table_exists hM (xs 0).property (xs 1).property (xs 3).property
        (xs 4).property]
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
    UniformDef.ex (UniformDef.ex
      (((uDef_isTransitive.mono fun _ h ↦ h.isTransitiveClass).relabel ![1]).and <|
      (UniformDef.of_mem 5 1).and <|
      (UniformDef.of_mem 6 1).and <|
      hFuncProd.and <|
      (UniformDef.all (UniformDef.all (UniformDef.all
        ((UniformDef.of_mem 2 4).imp <|
        (UniformDef.of_mem 1 4).imp <|
        ((uDef_pairPairMem.mono fun _ h ↦ h.isTransitiveClass).relabel ![2, 1, 0, 3]).imp
          ((uDef_forcesSubStep.mono fun _ h ↦ h.isTransitiveClass).relabel
            ![5, 6, 2, 1, 3, 0]))))).and <|
      UniformDef.ex (((uDef_pairPairMem.mono fun _ h ↦ h.isTransitiveClass).relabel
        ![6, 7, 0, 1]).and (UniformDef.of_mem 5 0))))

/-- `ForcesEq` is uniformly definable across all transitive `ZF`-models. -/
theorem uDef_forcesEq :
    UniformDef IsZFModel.{u} 5
      (fun _ xs ↦ ForcesEq (xs 0).val (xs 1).val (xs 2).val (xs 3).val (xs 4).val) :=
  UniformDef.congr (fun _ _ _ ↦ forcesEq_iff)
    (uDef_forcesSub.and (uDef_forcesSub.relabel ![0, 1, 2, 4, 3]))

/-- `ForcesMem` is uniformly definable across all transitive `ZF`-models. -/
theorem uDef_forcesMem :
    UniformDef IsZFModel.{u} 5
      (fun _ xs ↦ ForcesMem (xs 0).val (xs 1).val (xs 2).val (xs 3).val (xs 4).val) :=
  UniformDef.congr (fun _ hM xs ↦ by
    let htr := hM.isTransitiveClass
    simp only [forcesMem_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine and_congr_right fun _ ↦ ⟨fun h q hq hqp ↦ ?_, fun h q hq hqp ↦ ?_⟩
    · obtain ⟨r, hr, hrq, π', s', hπ's', hs', hrs', hEq⟩ := h q.val hq hqp
      exact ⟨⟨r, htr.mem_of_mem (xs 0).property hr⟩, hr, hrq,
        ⟨π', pair_fst_mem_of_isTransitiveClass htr (xs 4).property hπ's'⟩,
        ⟨s', pair_snd_mem_of_isTransitiveClass htr (xs 4).property hπ's'⟩,
        hπ's', hs', hrs', hEq⟩
    · obtain ⟨r, hr, hrq, π', s', hπ's', hs', hrs', hEq⟩ :=
        h ⟨q, htr.mem_of_mem (xs 0).property hq⟩ hq hqp
      exact ⟨r.val, hr, hrq, π'.val, s'.val, hπ's', hs', hrs', hEq⟩) <|
    (UniformDef.of_mem 2 0).and <|
    UniformDef.all ((UniformDef.of_mem 0 1).imp <|
      ((uDef_pairMem.mono fun _ h ↦ h.isTransitiveClass).relabel ![0, 3, 2]).imp <|
      UniformDef.ex ((UniformDef.of_mem 0 2).and <|
        ((uDef_pairMem.mono fun _ h ↦ h.isTransitiveClass).relabel ![0, 1, 3]).and <|
        UniformDef.ex (UniformDef.ex
          (((uDef_pairMem.mono fun _ h ↦ h.isTransitiveClass).relabel ![1, 0, 8]).and <|
          (UniformDef.of_mem 0 4).and <|
          ((uDef_pairMem.mono fun _ h ↦ h.isTransitiveClass).relabel ![2, 0, 5]).and <|
          (uDef_forcesEq.relabel ![4, 5, 2, 7, 1])))))

end AtomicDefinability

/-! ### 3. Atomic Truth Lemma -/

section AtomicTruth

private lemma mDef_incomp {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {pSet leSet q : ZFSet.{u}} (hpSet : pSet ∈ M) (hleSet : leSet ∈ M) (hqM : q ∈ M) :
    ModelDef M 1 fun xs ↦
      ∀ u ∈ pSet, ZFSet.pair u (xs 0).val ∈ leSet → ZFSet.pair u q ∉ leSet :=
  ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h u hu hur ↦ h u.val hu hur,
      fun h u hu hur ↦ h ⟨u, hM.mem_of_mem hpSet hu⟩ hu hur⟩) <|
    ModelDef.all ((ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).imp <|
      (mDef_pairMem_const hM ⟨leSet, hleSet⟩ 0 1).imp
        ((mDef_pairMem_const hM ⟨leSet, hleSet⟩ 1 0).fix ⟨q, hqM⟩ |>.relabel ![0]).not)

/-- Atomic Truth Lemma for `ForcesSub`: for every `M`-generic filter `G` and `σ, τ ∈ M`,
`nameVal G σ ⊆ nameVal G τ` iff some `p ∈ G` forces `σ ⊆ τ`. -/
theorem forcesSub_truth_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G)
    {σ τ : ZFSet.{u}} (hσ : σ ∈ M) (hτ : τ ∈ M) :
    ZFSet.nameVal G σ ⊆ ZFSet.nameVal G τ ↔ ∃ p ∈ G, ForcesSub pSet leSet p σ τ := by
  let htr := hM.isTransitiveClass
  suffices h : ∀ x : ZFSet.{u} × ZFSet.{u}, x.1 ∈ M → x.2 ∈ M →
      (ZFSet.nameVal G x.1 ⊆ ZFSet.nameVal G x.2 ↔ ∃ p ∈ G, ForcesSub pSet leSet p x.1 x.2) from
    h (σ, τ) hσ hτ
  intro x
  induction x using wf_pairRank.induction with
  | h x ih =>
    intro hx1 hx2
    constructor
    · intro hsub
      let D := pSet.sep fun r ↦
        ForcesSub pSet leSet r x.1 x.2 ∨
        ∃ π s : ZFSet.{u}, ZFSet.pair π s ∈ x.1 ∧ s ∈ pSet ∧ ZFSet.pair r s ∈ leSet ∧
          ∀ u ∈ pSet, ZFSet.pair u r ∈ leSet →
            ¬ ∃ π' s' : ZFSet.{u}, ZFSet.pair π' s' ∈ x.2 ∧ s' ∈ pSet ∧
              ZFSet.pair u s' ∈ leSet ∧
              ForcesSub pSet leSet u π π' ∧ ForcesSub pSet leSet u π' π
      have hDM : D ∈ M := by
        have hF1 : ModelDef M 1 (fun xs ↦ ForcesSub pSet leSet (xs 0).val x.1 x.2) :=
          ModelDef.congr (fun xs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]) <|
            (((((uDef_forcesSub.toModelDef hM).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩).relabel
              ![2, 0, 1]).fix ⟨x.1, hx1⟩).fix ⟨x.2, hx2⟩
        have hEx : ModelDef M 3 (fun ys ↦
            ∃ π' s' : M, ZFSet.pair π'.val s'.val ∈ x.2 ∧ s'.val ∈ pSet ∧
              ZFSet.pair (ys 0).val s'.val ∈ leSet ∧
              ForcesSub pSet leSet (ys 0).val (ys 2).val π'.val ∧
              ForcesSub pSet leSet (ys 0).val π'.val (ys 2).val) :=
          ModelDef.congr (fun ys ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]) <|
            ModelDef.ex (ModelDef.ex
              ((mDef_pairMem_const htr ⟨x.2, hx2⟩ 1 0).and <|
              (ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).and <|
              (mDef_pairMem_const htr ⟨leSet, hleSet⟩ 2 0).and <|
              ((((uDef_forcesSub.toModelDef hM).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩).relabel
                ![2, 4, 1]).and <|
              ((((uDef_forcesSub.toModelDef hM).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩).relabel
                ![2, 1, 4])))
        have hF2 : ModelDef M 1 (fun xs ↦
            ∃ π s : M, ZFSet.pair π.val s.val ∈ x.1 ∧ s.val ∈ pSet ∧
              ZFSet.pair (xs 0).val s.val ∈ leSet ∧
              ∀ u : M, u.val ∈ pSet → ZFSet.pair u.val (xs 0).val ∈ leSet →
                ¬ ∃ π' s' : M, ZFSet.pair π'.val s'.val ∈ x.2 ∧ s'.val ∈ pSet ∧
                  ZFSet.pair u.val s'.val ∈ leSet ∧
                  ForcesSub pSet leSet u.val π.val π'.val ∧
                      ForcesSub pSet leSet u.val π'.val π.val) :=
          ModelDef.congr (fun xs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]) <|
            ModelDef.ex (ModelDef.ex
              ((mDef_pairMem_const htr ⟨x.1, hx1⟩ 1 0).and <|
              (ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).and <|
              (mDef_pairMem_const htr ⟨leSet, hleSet⟩ 2 0).and <|
              ModelDef.all ((ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).imp <|
                (mDef_pairMem_const htr ⟨leSet, hleSet⟩ 0 3).imp
                  (hEx.relabel ![0, 1, 2]).not)))
        refine (ModelDef.congr (fun xs ↦ or_congr_right
          ⟨fun ⟨π, s, hπs, hs, hrs, hall⟩ ↦
            ⟨⟨π, pair_fst_mem_of_isTransitiveClass htr hx1 hπs⟩,
             ⟨s, pair_snd_mem_of_isTransitiveClass htr hx1 hπs⟩, hπs, hs, hrs,
             fun u hu hur ⟨π', s', hπ's', hs', hus', h1, h2⟩ ↦
              hall u.val hu hur ⟨π'.val, s'.val, hπ's', hs', hus', h1, h2⟩⟩,
           fun ⟨π, s, hπs, hs, hrs, hall⟩ ↦
            ⟨π.val, s.val, hπs, hs, hrs, fun u hu hur ⟨π', s', hπ's', hs', hus', h1, h2⟩ ↦
              hall ⟨u, htr.mem_of_mem hpSet hu⟩ hu hur
                ⟨⟨π', pair_fst_mem_of_isTransitiveClass htr hx2 hπ's'⟩,
                 ⟨s', pair_snd_mem_of_isTransitiveClass htr hx2 hπ's'⟩,
                 hπ's', hs', hus', h1, h2⟩⟩⟩) (hF1.or hF2)).sep_mem
          htr hM.satisfiesComprehension hpSet
      have hDdense : ∀ p ∈ pSet, ∃ d ∈ D, ZFSet.pair d p ∈ leSet := fun p hp ↦ by
        by_cases hfp : ForcesSub pSet leSet p x.1 x.2
        · exact ⟨p, ZFSet.mem_sep.mpr ⟨hp, .inl hfp⟩, hP.2.2.1 p hp⟩
        · rw [forcesSub_iff] at hfp
          push Not at hfp
          obtain ⟨π, s, hπs, hs, q, hq, hqp, hqs, hno⟩ := hfp hp
          refine ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inr ⟨π, s, hπs, hs, hqs, fun u hu huq hex ↦ ?_⟩⟩, hqp⟩
          obtain ⟨π', s', hπ's', hs', hus', h1, h2⟩ := hex
          exact hno u hu huq π' s' hπ's' hs' hus' h1 h2
      obtain ⟨r, hrG, hrD⟩ := hG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
      obtain ⟨hrp, hfor | ⟨π, s, hπs, hs, hrs, hno⟩⟩ := ZFSet.mem_sep.mp hrD
      · exact ⟨r, hrG, hfor⟩
      · exfalso
        have hsG : s ∈ G := hG.2.2.1 r hrG s hs hrs
        have hmem : ZFSet.nameVal G π ∈ ZFSet.nameVal G x.2 :=
          hsub (ZFSet.mem_nameVal_iff.mpr ⟨π, s, hsG, hπs, rfl⟩)
        obtain ⟨π', s', hs'G, hπ's', hvalEq⟩ := ZFSet.mem_nameVal_iff.mp hmem
        have hπM : π ∈ M := pair_fst_mem_of_isTransitiveClass htr hx1 hπs
        have hπ'M : π' ∈ M := pair_fst_mem_of_isTransitiveClass htr hx2 hπ's'
        obtain ⟨p₁, hp₁G, hp₁⟩ :=
          (ih (π, π') (pairRank_lt hπs hπ's') hπM hπ'M).mp (by rw [hvalEq])
        obtain ⟨p₂, hp₂G, hp₂⟩ :=
          (ih (π', π) (pairRank_lt_swap hπs hπ's') hπ'M hπM).mp (by rw [hvalEq])
        obtain ⟨u₁, hu₁G, hu₁r, hu₁s'⟩ := hG.2.2.2.1 r hrG s' hs'G
        obtain ⟨u₂, hu₂G, hu₂p₁, hu₂p₂⟩ := hG.2.2.2.1 p₁ hp₁G p₂ hp₂G
        obtain ⟨u, huG, huu₁, huu₂⟩ := hG.2.2.2.1 u₁ hu₁G u₂ hu₂G
        have hu : u ∈ pSet := hG.1 u huG
        have hu₁ : u₁ ∈ pSet := hG.1 u₁ hu₁G
        have hu₂ : u₂ ∈ pSet := hG.1 u₂ hu₂G
        have hs' : s' ∈ pSet := hG.1 s' hs'G
        exact hno u hu (hP.2.2.2.1 u hu u₁ hu₁ r hrp huu₁ hu₁r)
          ⟨π', s', hπ's', hs', hP.2.2.2.1 u hu u₁ hu₁ s' hs' huu₁ hu₁s',
           hp₁.mono hP hu (hP.2.2.2.1 u hu u₂ hu₂ p₁ (hG.1 p₁ hp₁G) huu₂ hu₂p₁),
           hp₂.mono hP hu (hP.2.2.2.1 u hu u₂ hu₂ p₂ (hG.1 p₂ hp₂G) huu₂ hu₂p₂)⟩
    · rintro ⟨p, hpG, hpfor⟩ y hy
      obtain ⟨π, s, hsG, hπs, rfl⟩ := ZFSet.mem_nameVal_iff.mp hy
      obtain ⟨q, hqG, hqp, hqs⟩ := hG.2.2.2.1 p hpG s hsG
      have hq : q ∈ pSet := hG.1 q hqG
      have hs : s ∈ pSet := hG.1 s hsG
      have hqM : q ∈ M := htr.mem_of_mem hpSet hq
      have hπM : π ∈ M := pair_fst_mem_of_isTransitiveClass htr hx1 hπs
      let D := pSet.sep fun r ↦
        (∀ u ∈ pSet, ZFSet.pair u r ∈ leSet → ZFSet.pair u q ∉ leSet) ∨
        (ZFSet.pair r q ∈ leSet ∧
          ∃ π' s' : ZFSet.{u}, ZFSet.pair π' s' ∈ x.2 ∧ s' ∈ pSet ∧
            ZFSet.pair r s' ∈ leSet ∧
            ForcesSub pSet leSet r π π' ∧ ForcesSub pSet leSet r π' π)
      have hDM : D ∈ M := by
        have hD2 : ModelDef M 1 (fun xs ↦
            ZFSet.pair (xs 0).val q ∈ leSet ∧
            ∃ π' s' : M, ZFSet.pair π'.val s'.val ∈ x.2 ∧ s'.val ∈ pSet ∧
              ZFSet.pair (xs 0).val s'.val ∈ leSet ∧
              ForcesSub pSet leSet (xs 0).val π π'.val ∧
              ForcesSub pSet leSet (xs 0).val π'.val π) :=
          ModelDef.congr (fun xs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]) <|
            ((mDef_pairMem_const htr ⟨leSet, hleSet⟩ 1 0).fix ⟨q, hqM⟩).and <|
            ModelDef.ex (ModelDef.ex
              ((mDef_pairMem_const htr ⟨x.2, hx2⟩ 1 0).and <|
              (ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).and <|
              (mDef_pairMem_const htr ⟨leSet, hleSet⟩ 2 0).and <|
              (((((uDef_forcesSub.toModelDef hM).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩).relabel
                ![1, 0, 2]).fix ⟨π, hπM⟩ |>.relabel ![2, 1]).and <|
              (((((uDef_forcesSub.toModelDef hM).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩).relabel
                ![1, 2, 0]).fix ⟨π, hπM⟩ |>.relabel ![2, 1])))
        refine (ModelDef.congr (fun xs ↦ or_congr_right (and_congr_right fun _ ↦
            ⟨fun ⟨π', s', hπ's', hs', hrs', h1, h2⟩ ↦
              ⟨⟨π', pair_fst_mem_of_isTransitiveClass htr hx2 hπ's'⟩,
               ⟨s', pair_snd_mem_of_isTransitiveClass htr hx2 hπ's'⟩,
               hπ's', hs', hrs', h1, h2⟩,
             fun ⟨π', s', hπ's', hs', hrs', h1, h2⟩ ↦
              ⟨π'.val, s'.val, hπ's', hs', hrs', h1, h2⟩⟩))
          ((mDef_incomp htr hpSet hleSet hqM).or hD2)).sep_mem htr hM.satisfiesComprehension hpSet
      have hDdense : ∀ u ∈ pSet, ∃ d ∈ D, ZFSet.pair d u ∈ leSet := fun u hu ↦ by
        by_cases hcomp : ∃ w ∈ pSet, ZFSet.pair w u ∈ leSet ∧ ZFSet.pair w q ∈ leSet
        · obtain ⟨w, hw, hwu, hwq⟩ := hcomp
          obtain ⟨r, hr, hrw, π', s', hπ's', hs', hrs', h1, h2⟩ :=
            (forcesSub_iff.mp hpfor).2 π s hπs hs w hw
              (hP.2.2.2.1 w hw q hq p (hG.1 p hpG) hwq hqp)
              (hP.2.2.2.1 w hw q hq s hs hwq hqs)
          exact ⟨r, ZFSet.mem_sep.mpr ⟨hr, .inr ⟨hP.2.2.2.1 r hr w hw q hq hrw hwq,
            π', s', hπ's', hs', hrs', h1, h2⟩⟩, hP.2.2.2.1 r hr w hw u hu hrw hwu⟩
        · push Not at hcomp
          exact ⟨u, ZFSet.mem_sep.mpr ⟨hu, .inl hcomp⟩, hP.2.2.1 u hu⟩
      obtain ⟨r, hrG, hrD⟩ := hG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
      obtain ⟨_, hincomp | ⟨_, π', s', hπ's', hs', hrs', h1, h2⟩⟩ := ZFSet.mem_sep.mp hrD
      · exfalso
        obtain ⟨u, huG, hur, huq⟩ := hG.2.2.2.1 r hrG q hqG
        exact hincomp u (hG.1 u huG) hur huq
      · have hs'G : s' ∈ G := hG.2.2.1 r hrG s' hs' hrs'
        have hπ'M : π' ∈ M := pair_fst_mem_of_isTransitiveClass htr hx2 hπ's'
        have hsub1 : ZFSet.nameVal G π ⊆ ZFSet.nameVal G π' :=
          (ih (π, π') (pairRank_lt hπs hπ's') hπM hπ'M).mpr ⟨r, hrG, h1⟩
        have hsub2 : ZFSet.nameVal G π' ⊆ ZFSet.nameVal G π :=
          (ih (π', π) (pairRank_lt_swap hπs hπ's') hπ'M hπM).mpr ⟨r, hrG, h2⟩
        exact ZFSet.mem_nameVal_iff.mpr
          ⟨π', s', hs'G, hπ's', ZFSet.ext fun z ↦ ⟨fun hz ↦ hsub2 hz, fun hz ↦ hsub1 hz⟩⟩

/-- Atomic Truth Lemma for `ForcesEq`. -/
theorem pfaEq_truth_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G)
    {σ τ : ZFSet.{u}} (hσ : σ ∈ M) (hτ : τ ∈ M) :
    ZFSet.nameVal G σ = ZFSet.nameVal G τ ↔ ∃ p ∈ G, ForcesEq pSet leSet p σ τ := by
  constructor
  · intro hEq
    obtain ⟨p₁, hp₁G, hp₁⟩ := (forcesSub_truth_iff hM hP hpSet hleSet hG hσ hτ).mp (by rw [hEq])
    obtain ⟨p₂, hp₂G, hp₂⟩ := (forcesSub_truth_iff hM hP hpSet hleSet hG hτ hσ).mp (by rw [hEq])
    obtain ⟨r, hrG, hrp₁, hrp₂⟩ := hG.2.2.2.1 p₁ hp₁G p₂ hp₂G
    exact ⟨r, hrG, hp₁.mono hP (hG.1 r hrG) hrp₁, hp₂.mono hP (hG.1 r hrG) hrp₂⟩
  · rintro ⟨p, hpG, h1, h2⟩
    have hsub1 := (forcesSub_truth_iff hM hP hpSet hleSet hG hσ hτ).mpr ⟨p, hpG, h1⟩
    have hsub2 := (forcesSub_truth_iff hM hP hpSet hleSet hG hτ hσ).mpr ⟨p, hpG, h2⟩
    exact ZFSet.ext fun z ↦ ⟨fun hz ↦ hsub1 hz, fun hz ↦ hsub2 hz⟩

/-- Atomic Truth Lemma for `ForcesMem`. -/
theorem pfaMem_truth_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G)
    {σ τ : ZFSet.{u}} (hσ : σ ∈ M) (hτ : τ ∈ M) :
    ZFSet.nameVal G σ ∈ ZFSet.nameVal G τ ↔ ∃ p ∈ G, ForcesMem pSet leSet p σ τ := by
  let htr := hM.isTransitiveClass
  constructor
  · intro hmem
    obtain ⟨π', s', hs'G, hπ's', hvalEq⟩ := ZFSet.mem_nameVal_iff.mp hmem
    have hπ'M : π' ∈ M := pair_fst_mem_of_isTransitiveClass htr hτ hπ's'
    obtain ⟨p₁, hp₁G, hp₁⟩ :=
      (pfaEq_truth_iff hM hP hpSet hleSet hG hσ hπ'M).mp hvalEq.symm
    obtain ⟨p, hpG, hpp₁, hps'⟩ := hG.2.2.2.1 p₁ hp₁G s' hs'G
    have hp : p ∈ pSet := hG.1 p hpG
    have hs' : s' ∈ pSet := hG.1 s' hs'G
    refine ⟨p, hpG, hp, fun q hq hqp ↦ ⟨q, hq, hP.2.2.1 q hq, π', s', hπ's', hs',
      hP.2.2.2.1 q hq p hp s' hs' hqp hps',
      hp₁.mono hP hq (hP.2.2.2.1 q hq p hp p₁ (hG.1 p₁ hp₁G) hqp hpp₁)⟩⟩
  · rintro ⟨p, hpG, hpm⟩
    have hp : p ∈ pSet := hG.1 p hpG
    have hpM : p ∈ M := htr.mem_of_mem hpSet hp
    let D := pSet.sep fun r ↦
      (∀ u ∈ pSet, ZFSet.pair u r ∈ leSet → ZFSet.pair u p ∉ leSet) ∨
      (ZFSet.pair r p ∈ leSet ∧
        ∃ π' s' : ZFSet.{u}, ZFSet.pair π' s' ∈ τ ∧ s' ∈ pSet ∧
          ZFSet.pair r s' ∈ leSet ∧ ForcesEq pSet leSet r σ π')
    have hDM : D ∈ M := by
      have hD2 : ModelDef M 1 (fun xs ↦
          ZFSet.pair (xs 0).val p ∈ leSet ∧
          ∃ π' s' : M, ZFSet.pair π'.val s'.val ∈ τ ∧ s'.val ∈ pSet ∧
            ZFSet.pair (xs 0).val s'.val ∈ leSet ∧ ForcesEq pSet leSet (xs 0).val σ π'.val) :=
        ModelDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]) <|
          ((mDef_pairMem_const htr ⟨leSet, hleSet⟩ 1 0).fix ⟨p, hpM⟩).and <|
          ModelDef.ex (ModelDef.ex
            ((mDef_pairMem_const htr ⟨τ, hτ⟩ 1 0).and <|
            (ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).and <|
            (mDef_pairMem_const htr ⟨leSet, hleSet⟩ 2 0).and <|
            (((((uDef_forcesEq.toModelDef hM).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩).relabel
              ![1, 0, 2]).fix ⟨σ, hσ⟩ |>.relabel ![2, 1])))
      refine (ModelDef.congr (fun xs ↦ or_congr_right (and_congr_right fun _ ↦
          ⟨fun ⟨π', s', hπ's', hs', hrs', hEq⟩ ↦
            ⟨⟨π', pair_fst_mem_of_isTransitiveClass htr hτ hπ's'⟩,
             ⟨s', pair_snd_mem_of_isTransitiveClass htr hτ hπ's'⟩,
             hπ's', hs', hrs', hEq⟩,
           fun ⟨π', s', hπ's', hs', hrs', hEq⟩ ↦
            ⟨π'.val, s'.val, hπ's', hs', hrs', hEq⟩⟩))
        ((mDef_incomp htr hpSet hleSet hpM).or hD2)).sep_mem htr hM.satisfiesComprehension hpSet
    have hDdense : ∀ u ∈ pSet, ∃ d ∈ D, ZFSet.pair d u ∈ leSet := fun u hu ↦ by
      by_cases hcomp : ∃ w ∈ pSet, ZFSet.pair w u ∈ leSet ∧ ZFSet.pair w p ∈ leSet
      · obtain ⟨w, hw, hwu, hwp⟩ := hcomp
        obtain ⟨r, hr, hrw, π', s', hπ's', hs', hrs', hEq⟩ := hpm.2 w hw hwp
        exact ⟨r, ZFSet.mem_sep.mpr ⟨hr, .inr ⟨hP.2.2.2.1 r hr w hw p hp hrw hwp,
          π', s', hπ's', hs', hrs', hEq⟩⟩, hP.2.2.2.1 r hr w hw u hu hrw hwu⟩
      · push Not at hcomp
        exact ⟨u, ZFSet.mem_sep.mpr ⟨hu, .inl hcomp⟩, hP.2.2.1 u hu⟩
    obtain ⟨r, hrG, hrD⟩ := hG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
    obtain ⟨_, hincomp | ⟨_, π', s', hπ's', hs', hrs', hEq⟩⟩ := ZFSet.mem_sep.mp hrD
    · exfalso
      obtain ⟨u, huG, hur, hup⟩ := hG.2.2.2.1 r hrG p hpG
      exact hincomp u (hG.1 u huG) hur hup
    · have hs'G : s' ∈ G := hG.2.2.1 r hrG s' hs' hrs'
      have hπ'M : π' ∈ M := pair_fst_mem_of_isTransitiveClass htr hτ hπ's'
      have hvalEq : ZFSet.nameVal G σ = ZFSet.nameVal G π' :=
        (pfaEq_truth_iff hM hP hpSet hleSet hG hσ hπ'M).mpr ⟨r, hrG, hEq⟩
      exact ZFSet.mem_nameVal_iff.mpr ⟨π', s', hs'G, hπ's', hvalEq.symm⟩

end AtomicTruth

end ZFClass
