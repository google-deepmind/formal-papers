module

public import PaperLib.SetTheory.IteratedProperForcing.ModelDefinability

/-!
# Syntactic Forcing Relation, Definability Lemma, and Truth Lemma

Syntactic weak forcing (`ZFSet.ForcesEq`, `ZFSet.ForcesMem`, `ZFClass.Forces`), uniform
first-order definability (`ZFClass.zfDef_forces`), and Cohen's Truth Lemma.

## Main declarations

- `ZFSet.ForcesEq`, `ZFSet.forcesEq_iff`, `ZFSet.ForcesEq.mono`, `ZFSet.ForcesEq.of_dense`,
  `ZFSet.forcesEq_symm`: weak forcing relation for atomic equality and its density/symmetry laws.
- `ZFSet.ForcesMem`, `ZFSet.forcesMem_iff`, `ZFSet.ForcesMem.mono`, `ZFSet.ForcesMem.of_dense`:
  weak forcing relation for atomic membership.
- `ZFClass.Forces`, `ZFClass.Forces.mono`, `ZFClass.Forces.of_dense`: weak forcing for arbitrary
  first-order set-theoretic formulas.
- `ZFClass.zfDef_forcesEq`, `ZFClass.zfDef_forcesMem`, `ZFClass.zfDef_forces`,
  `ZFClass.isDef_forces_addCases`, `ZFClass.isDef_forces_fixed`: Cohen's Definability Lemma.
- `ZFClass.truth_forcesEq`, `ZFClass.truth_forcesMem`,
  `ZFClass.forces_iff_realize_genericExtension`: Cohen's Truth Lemma.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Ordinal

namespace ZFSet

/-- Weak forcing relation for equality `p ⊩* (τ₁ = τ₂)` by well-founded recursion on `τ₁.rank`. -/
def ForcesEq (pSet leSet : ZFSet.{u}) (p τ₁ τ₂ : ZFSet.{u}) : Prop :=
  WellFounded.fix (C := fun _ ↦ ZFSet.{u} → ZFSet.{u} → Prop)
    (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u})))
    (fun x ih ↦ fun p y ↦
      p ∈ pSet ∧
      (∀ σ s (hσ : pair σ s ∈ x), ∀ q ∈ pSet, pair q p ∈ leSet → pair q s ∈ leSet →
        ∃ r ∈ pSet, pair r q ∈ leSet ∧ ∃ π t, pair π t ∈ y ∧ pair r t ∈ leSet ∧
          ih σ (rank_lt_of_pair_mem hσ) r π) ∧
      (∀ π t, pair π t ∈ y → ∀ q ∈ pSet, pair q p ∈ leSet → pair q t ∈ leSet →
        ∃ r ∈ pSet, pair r q ∈ leSet ∧ ∃ σ s, ∃ (hσ : pair σ s ∈ x), pair r s ∈ leSet ∧
          ih σ (rank_lt_of_pair_mem hσ) r π))
    τ₁ p τ₂

/-- Recursive unfolding of the weak equality-forcing relation `ForcesEq`. -/
theorem forcesEq_iff {pSet leSet p τ₁ τ₂ : ZFSet.{u}} :
    ForcesEq pSet leSet p τ₁ τ₂ ↔
      p ∈ pSet ∧
      (∀ σ s, pair σ s ∈ τ₁ → ∀ q ∈ pSet, pair q p ∈ leSet → pair q s ∈ leSet →
        ∃ r ∈ pSet, pair r q ∈ leSet ∧ ∃ π t, pair π t ∈ τ₂ ∧ pair r t ∈ leSet ∧
          ForcesEq pSet leSet r σ π) ∧
      (∀ π t, pair π t ∈ τ₂ → ∀ q ∈ pSet, pair q p ∈ leSet → pair q t ∈ leSet →
        ∃ r ∈ pSet, pair r q ∈ leSet ∧ ∃ σ s, pair σ s ∈ τ₁ ∧ pair r s ∈ leSet ∧
          ForcesEq pSet leSet r σ π) := by
  conv_lhs => rw [ForcesEq, WellFounded.fix_eq]
  refine and_congr_right fun _ ↦ and_congr Iff.rfl ?_
  refine forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ ?_
  exact ⟨fun ⟨hσ, hrs, hEq⟩ ↦ ⟨hσ, hrs, hEq⟩, fun ⟨hσ, hrs, hEq⟩ ↦ ⟨hσ, hrs, hEq⟩⟩

theorem ForcesEq.mem_pSet {pSet leSet p τ₁ τ₂ : ZFSet.{u}} (h : ForcesEq pSet leSet p τ₁ τ₂) :
    p ∈ pSet := (forcesEq_iff.mp h).1

/-- Downward monotonicity of weak equality forcing: `p ⊩* (τ₁ = τ₂)` and `q ≤ p` imply
`q ⊩* (τ₁ = τ₂)`. -/
theorem ForcesEq.mono {pSet leSet one p q τ₁ τ₂ : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (h : ForcesEq pSet leSet p τ₁ τ₂)
    (hq : q ∈ pSet) (hqp : pair q p ∈ leSet) : ForcesEq pSet leSet q τ₁ τ₂ := by
  obtain ⟨hp, h1, h2⟩ := forcesEq_iff.mp h
  refine forcesEq_iff.mpr ⟨hq, fun σ s hσ q' hq' hq'q hq's ↦
      h1 σ s hσ q' hq' (hP.2.2.2.1 q' hq' q hq p hp hq'q hqp) hq's,
    fun π t hπ q' hq' hq'q hq't ↦
      h2 π t hπ q' hq' (hP.2.2.2.1 q' hq' q hq p hp hq'q hqp) hq't⟩

/-- Density closure of weak equality forcing: if conditions forcing `τ₁ = τ₂` are dense below `p`,
then `p ⊩* (τ₁ = τ₂)`. -/
theorem ForcesEq.of_dense {pSet leSet one p τ₁ τ₂ : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet)
    (hd : ∀ q ∈ pSet, pair q p ∈ leSet →
      ∃ r ∈ pSet, pair r q ∈ leSet ∧ ForcesEq pSet leSet r τ₁ τ₂) :
    ForcesEq pSet leSet p τ₁ τ₂ := by
  refine forcesEq_iff.mpr ⟨hp, fun σ s hσ q hq hqp hqs ↦ ?_, fun π t hπ q hq hqp hqt ↦ ?_⟩
  · obtain ⟨r₀, hr₀, hr₀q, hEq⟩ := hd q hq hqp
    have hs : s ∈ pSet := (pair_mem_prod.mp (hP.2.1 hqs)).2
    have hr₀s : pair r₀ s ∈ leSet := hP.2.2.2.1 r₀ hr₀ q hq s hs hr₀q hqs
    obtain ⟨r, hr, hrr₀, π, t, hπ, hrt, hσπ⟩ :=
      (forcesEq_iff.mp hEq).2.1 σ s hσ r₀ hr₀ (hP.2.2.1 r₀ hr₀) hr₀s
    exact ⟨r, hr, hP.2.2.2.1 r hr r₀ hr₀ q hq hrr₀ hr₀q, π, t, hπ, hrt, hσπ⟩
  · obtain ⟨r₀, hr₀, hr₀q, hEq⟩ := hd q hq hqp
    have ht : t ∈ pSet := (pair_mem_prod.mp (hP.2.1 hqt)).2
    have hr₀t : pair r₀ t ∈ leSet := hP.2.2.2.1 r₀ hr₀ q hq t ht hr₀q hqt
    obtain ⟨r, hr, hrr₀, σ, s, hσ, hrs, hσπ⟩ :=
      (forcesEq_iff.mp hEq).2.2 π t hπ r₀ hr₀ (hP.2.2.1 r₀ hr₀) hr₀t
    exact ⟨r, hr, hP.2.2.2.1 r hr r₀ hr₀ q hq hrr₀ hr₀q, σ, s, hσ, hrs, hσπ⟩

/-- Symmetry of weak equality forcing: `p ⊩* (τ₁ = τ₂)` implies `p ⊩* (τ₂ = τ₁)`. -/
theorem forcesEq_symm {pSet leSet p τ₁ τ₂ : ZFSet.{u}}
    (h : ForcesEq pSet leSet p τ₁ τ₂) : ForcesEq pSet leSet p τ₂ τ₁ := by
  induction τ₁ using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction
    generalizing p τ₂ with
  | h τ₁ ih =>
    obtain ⟨hp, h1, h2⟩ := forcesEq_iff.mp h
    refine forcesEq_iff.mpr ⟨hp, fun π t hπ q hq hqp hqt ↦ ?_, fun σ s hσ q hq hqp hqs ↦ ?_⟩
    · obtain ⟨r, hr, hrq, σ, s, hσ, hrs, hEq⟩ := h2 π t hπ q hq hqp hqt
      exact ⟨r, hr, hrq, σ, s, hσ, hrs, ih σ (rank_lt_of_pair_mem hσ) hEq⟩
    · obtain ⟨r, hr, hrq, π, t, hπ, hrt, hEq⟩ := h1 σ s hσ q hq hqp hqs
      exact ⟨r, hr, hrq, π, t, hπ, hrt, ih σ (rank_lt_of_pair_mem hσ) hEq⟩

/-- Weak forcing relation for membership `p ⊩* (τ₁ ∈ τ₂)`. -/
def ForcesMem (pSet leSet p τ₁ τ₂ : ZFSet.{u}) : Prop :=
  p ∈ pSet ∧ ∀ q ∈ pSet, pair q p ∈ leSet →
    ∃ r ∈ pSet, pair r q ∈ leSet ∧ ∃ π t, pair π t ∈ τ₂ ∧ pair r t ∈ leSet ∧
      ForcesEq pSet leSet r τ₁ π

/-- Unfolding characterization of the weak membership-forcing relation `ForcesMem`. -/
theorem forcesMem_iff {pSet leSet p τ₁ τ₂ : ZFSet.{u}} :
    ForcesMem pSet leSet p τ₁ τ₂ ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, pair q p ∈ leSet →
        ∃ r ∈ pSet, pair r q ∈ leSet ∧ ∃ π t, pair π t ∈ τ₂ ∧ pair r t ∈ leSet ∧
          ForcesEq pSet leSet r τ₁ π := Iff.rfl

theorem ForcesMem.mem_pSet {pSet leSet p τ₁ τ₂ : ZFSet.{u}} (h : ForcesMem pSet leSet p τ₁ τ₂) :
    p ∈ pSet := h.1

/-- Downward monotonicity of weak membership forcing: `p ⊩* (τ₁ ∈ τ₂)` and `q ≤ p` imply
`q ⊩* (τ₁ ∈ τ₂)`. -/
theorem ForcesMem.mono {pSet leSet one p q τ₁ τ₂ : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (h : ForcesMem pSet leSet p τ₁ τ₂)
    (hq : q ∈ pSet) (hqp : pair q p ∈ leSet) : ForcesMem pSet leSet q τ₁ τ₂ :=
  ⟨hq, fun q' hq' hq'q ↦ h.2 q' hq' (hP.2.2.2.1 q' hq' q hq p h.1 hq'q hqp)⟩

/-- Density closure of weak membership forcing: if conditions forcing `τ₁ ∈ τ₂` are dense below `p`,
then `p ⊩* (τ₁ ∈ τ₂)`. -/
theorem ForcesMem.of_dense {pSet leSet one p τ₁ τ₂ : ZFSet.{u}}
    (hP : IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet)
    (hd : ∀ q ∈ pSet, pair q p ∈ leSet →
      ∃ r ∈ pSet, pair r q ∈ leSet ∧ ForcesMem pSet leSet r τ₁ τ₂) :
    ForcesMem pSet leSet p τ₁ τ₂ := by
  refine ⟨hp, fun q hq hqp ↦ ?_⟩
  obtain ⟨r₀, hr₀, hr₀q, hMem⟩ := hd q hq hqp
  obtain ⟨r, hr, hrr₀, π, t, hπ, hrt, hEq⟩ := hMem.2 r₀ hr₀ (hP.2.2.1 r₀ hr₀)
  exact ⟨r, hr, hP.2.2.2.1 r hr r₀ hr₀ q hq hrr₀ hr₀q, π, t, hπ, hrt, hEq⟩

end ZFSet

/-! ### 2. Uniform First-Order Definability of `ForcesEq`, `ForcesMem`, and `Forces` -/

namespace ZFClass

private def ForcesEqStep (pSet leSet E p x y : ZFSet.{u}) : Prop :=
  (∀ σ s, ZFSet.pair σ s ∈ x → ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet → ZFSet.pair q s ∈ leSet →
    ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ ∃ π t, ZFSet.pair π t ∈ y ∧ ZFSet.pair r t ∈ leSet ∧
      ZFSet.pair r (ZFSet.pair σ π) ∈ E) ∧
  (∀ π t, ZFSet.pair π t ∈ y → ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet → ZFSet.pair q t ∈ leSet →
    ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ ∃ σ s, ZFSet.pair σ s ∈ x ∧ ZFSet.pair r s ∈ leSet ∧
      ZFSet.pair r (ZFSet.pair σ π) ∈ E)

private def IsForcesEqTable (pSet leSet T E : ZFSet.{u}) : Prop :=
  T.IsTransitive ∧
  (∀ z ∈ E, ∃ p ∈ pSet, ∃ x ∈ T, ∃ y ∈ T, z = ZFSet.pair p (ZFSet.pair x y)) ∧
  ∀ p ∈ pSet, ∀ x ∈ T, ∀ y ∈ T,
    ZFSet.pair p (ZFSet.pair x y) ∈ E ↔ ForcesEqStep pSet leSet E p x y

private lemma isForcesEqTable_sound {pSet leSet T E : ZFSet.{u}}
    (htab : IsForcesEqTable pSet leSet T E) :
    ∀ x ∈ T, ∀ y ∈ T, ∀ p ∈ pSet,
      ZFSet.pair p (ZFSet.pair x y) ∈ E ↔ ZFSet.ForcesEq pSet leSet p x y := by
  intro x
  induction x using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h x ih =>
    intro hx y hy p hp
    rw [htab.2.2 p hp x hx y hy, ZFSet.forcesEq_iff, and_iff_right hp]
    have hmemT : ∀ {a b c}, c ∈ T → ZFSet.pair a b ∈ c → a ∈ T := fun hc hpair ↦
      htab.1.mem_trans (ZFSet.mem_singleton.mpr rfl) <|
        htab.1.mem_trans (ZFSet.mem_insert _ _) (htab.1.mem_trans hpair hc)
    refine and_congr ?_ ?_
    · refine forall₂_congr fun σ s ↦ imp_congr_right fun hσ ↦
        forall₂_congr fun q _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
        exists_congr fun r ↦ and_congr_right fun hr ↦ and_congr_right fun _ ↦
        exists_congr fun π ↦ exists_congr fun t ↦ and_congr_right fun hπ ↦
        and_congr_right fun _ ↦
        ih σ (ZFSet.rank_lt_of_pair_mem hσ) (hmemT hx hσ) π (hmemT hy hπ) r hr
    · refine forall₂_congr fun π t ↦ imp_congr_right fun hπ ↦
        forall₂_congr fun q _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
        exists_congr fun r ↦ and_congr_right fun hr ↦ and_congr_right fun _ ↦
        exists_congr fun σ ↦ exists_congr fun s ↦ and_congr_right fun hσ ↦
        and_congr_right fun _ ↦
        ih σ (ZFSet.rank_lt_of_pair_mem hσ) (hmemT hx hσ) π (hmemT hy hπ) r hr

private lemma zfDef_forcesEqHalf {P : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hP : ZFDef.{u} 4 (fun _ _ xs ↦ P (xs 0).val (xs 1).val (xs 2).val (xs 3).val)) :
    ZFDef.{u} 6 (fun _ _ xs ↦
      ∀ σ s, ZFSet.pair σ s ∈ (xs 4).val →
        ∀ q ∈ (xs 0).val, ZFSet.pair q (xs 3).val ∈ (xs 1).val → ZFSet.pair q s ∈ (xs 1).val →
          ∃ r ∈ (xs 0).val, ZFSet.pair r q ∈ (xs 1).val ∧
            ∃ π t, ZFSet.pair π t ∈ (xs 5).val ∧ ZFSet.pair r t ∈ (xs 1).val ∧
              P r σ π (xs 2).val) :=
  ZFDef.congr (fun _ hM xs ↦ by
    let htr := hM.isTransitiveClass
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro h σ s hσ q hq hqp hqs
      obtain ⟨r, hr, hrq, π, t, hπ, hrt, hE⟩ := h σ.val s.val hσ q.val hq hqp hqs
      exact ⟨⟨r, htr.mem_of_mem (xs 0).property hr⟩, hr, hrq,
        ⟨π, pair_left_mem_of_isTransitive htr (htr.mem_of_mem (xs 5).property hπ)⟩,
        ⟨t, pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 5).property hπ)⟩, hπ, hrt, hE⟩
    · intro h σ s hσ q hq hqp hqs
      obtain ⟨r, hr, hrq, π, t, hπ, hrt, hE⟩ :=
        h ⟨σ, pair_left_mem_of_isTransitive htr (htr.mem_of_mem (xs 4).property hσ)⟩
          ⟨s, pair_right_mem_of_isTransitive htr (htr.mem_of_mem (xs 4).property hσ)⟩ hσ
          ⟨q, htr.mem_of_mem (xs 0).property hq⟩ hq hqp hqs
      exact ⟨r.val, hr, hrq, π.val, t.val, hπ, hrt, hE⟩) <|
    ZFDef.all (ZFDef.all ((zfDef_pairMem.relabel ![1, 0, 6]).imp <|
      ZFDef.all ((ZFDef.of_mem 0 3).imp ((zfDef_pairMem.relabel ![0, 6, 4]).imp
        ((zfDef_pairMem.relabel ![0, 1, 4]).imp <|
          ZFDef.ex ((ZFDef.of_mem 0 4).and ((zfDef_pairMem.relabel ![0, 1, 5]).and <|
            ZFDef.ex (ZFDef.ex ((zfDef_pairMem.relabel ![1, 0, 11]).and
              ((zfDef_pairMem.relabel ![2, 0, 7]).and (hP.relabel ![2, 5, 1, 8])))))))))))

private lemma zfDef_forcesEqStep :
    ZFDef.{u} 6
      (fun _ _ xs ↦ ForcesEqStep (xs 0).val (xs 1).val (xs 2).val (xs 3).val (xs 4).val
          (xs 5).val) :=
  have h1 := zfDef_forcesEqHalf
    (P := fun r σ π e ↦ ZFSet.pair r (ZFSet.pair σ π) ∈ e) zfDef_pairPairMem
  have hswap : ZFDef.{u} 4 (fun _ _ xs ↦ ZFSet.pair (xs 0).val (ZFSet.pair (xs 2).val (xs 1).val) ∈
      (xs 3).val) :=
    (zfDef_pairPairMem.relabel ![0, 2, 1, 3]).congr fun _ _ _ ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h2 := zfDef_forcesEqHalf
    (P := fun r σ π e ↦ ZFSet.pair r (ZFSet.pair π σ) ∈ e) hswap
  ZFDef.congr (fun _ _ _ ↦ by
      simp only [ForcesEqStep, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    h1.and (h2.relabel ![0, 1, 2, 3, 5, 4])

private lemma zfDef_isForcesEqTable :
    ZFDef.{u} 4 (fun _ _ xs ↦ IsForcesEqTable (xs 0).val (xs 1).val (xs 2).val (xs 3).val) :=
  ZFDef.congr (fun _ hM xs ↦ by
    let htr := hM.isTransitiveClass
    simp only [IsForcesEqTable, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · exact ⟨fun h z hz ↦ let ⟨p, hp, x, hx, y, hy, e⟩ := h z.val hz
          ⟨⟨p, htr.mem_of_mem (xs 0).property hp⟩, hp, ⟨x, htr.mem_of_mem (xs 2).property hx⟩, hx,
            ⟨y, htr.mem_of_mem (xs 2).property hy⟩, hy, e⟩,
        fun h z hz ↦ let ⟨p, hp, x, hx, y, hy, e⟩ := h ⟨z, htr.mem_of_mem (xs 3).property hz⟩ hz
          ⟨p.val, hp, x.val, hx, y.val, hy, e⟩⟩
    · exact ⟨fun h p hp x hx y hy ↦ h p.val hp x.val hx y.val hy,
        fun h p hp x hx y hy ↦ h ⟨p, htr.mem_of_mem (xs 0).property hp⟩ hp
          ⟨x, htr.mem_of_mem (xs 2).property hx⟩ hx ⟨y, htr.mem_of_mem (xs 2).property hy⟩ hy⟩) <|
    (zfDef_isTrans.relabel ![2]).and <|
    (ZFDef.all ((ZFDef.of_mem 0 4).imp (ZFDef.ex ((ZFDef.of_mem 0 2).and
      (ZFDef.ex ((ZFDef.of_mem 0 5).and (ZFDef.ex ((ZFDef.of_mem 0 6).and
        (zfDef_isPairPair.relabel ![2, 1, 0, 3]))))))))).and <|
    (ZFDef.all ((ZFDef.of_mem 0 1).imp (ZFDef.all ((ZFDef.of_mem 0 4).imp
      (ZFDef.all ((ZFDef.of_mem 0 5).imp ((zfDef_pairPairMem.relabel ![2, 1, 0, 6]).iff
        (zfDef_forcesEqStep.relabel ![3, 4, 6, 2, 1, 0]))))))))

private lemma forcesEqStep_mono {pSet leSet E₁ E₂ p x y : ZFSet.{u}} (hsub : E₁ ⊆ E₂)
    (h : ForcesEqStep pSet leSet E₁ p x y) : ForcesEqStep pSet leSet E₂ p x y :=
  ⟨fun σ s hσ q hq hqp hqs ↦
    let ⟨r, hr, hrq, π, t, hπ, hrt, hE⟩ := h.1 σ s hσ q hq hqp hqs
    ⟨r, hr, hrq, π, t, hπ, hrt, hsub hE⟩,
   fun π t hπ q hq hqp hqt ↦
    let ⟨r, hr, hrq, σ, s, hσ, hrs, hE⟩ := h.2 π t hπ q hq hqp hqt
    ⟨r, hr, hrq, σ, s, hσ, hrs, hsub hE⟩⟩

private lemma exists_isForcesEqTable {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet T : ZFSet.{u}} (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (hTM : T ∈ M) (hTtr : T.IsTransitive) :
    ∃ E ∈ M, IsForcesEqTable pSet leSet T E := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  let U : ZFSet.{u} := pSet.prod (T.prod T)
  have hUM : U ∈ M := hrud.prod_mem hpM (hrud.prod_mem hTM hTM)
  let Pow : ZFSet.{u} := U.powerset.sep (· ∈ M)
  have hPowM : Pow ∈ M := hM.satisfiesPowerset U hUM
  have hdStep := zfDef_forcesEqStep.toIsDef hM
  have hdPP := zfDef_isPairPair.toIsDef hM
  have hdPPM := zfDef_pairPairMem.toIsDef hM
  let Closed (X : ZFSet.{u}) : Prop :=
    ∀ p ∈ pSet, ∀ x ∈ T, ∀ y ∈ T,
      ForcesEqStep pSet leSet X p x y → ZFSet.pair p (ZFSet.pair x y) ∈ X
  let 𝒞 : ZFSet.{u} := Pow.sep Closed
  have h𝒞M : 𝒞 ∈ M :=
    (IsDef.all_mem htr ⟨pSet, hpM⟩ <| IsDef.all_mem htr ⟨T, hTM⟩ <| IsDef.all_mem htr ⟨T, hTM⟩ <|
      ((((hdStep.fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).relabel ![3, 2, 1, 0]).imp
        (hdPPM.relabel ![2, 1, 0, 3])).congr fun _ ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]; rfl).sep_mem htr hM.satisfiesComprehension hPowM
  let E₀ : ZFSet.{u} := U.sep fun z ↦ ∀ X ∈ 𝒞, z ∈ X
  have hE₀M : E₀ ∈ M :=
    (IsDef.all_mem htr ⟨𝒞, h𝒞M⟩ (IsDef.of_mem 1 0)).sep_mem htr hM.satisfiesComprehension hUM
  let ΦE₀ : ZFSet.{u} := U.sep fun z ↦
    ∃ p ∈ pSet, ∃ x ∈ T, ∃ y ∈ T,
      z = ZFSet.pair p (ZFSet.pair x y) ∧ ForcesEqStep pSet leSet E₀ p x y
  have hΦE₀M : ΦE₀ ∈ M :=
    (IsDef.ex_mem htr ⟨pSet, hpM⟩ <| IsDef.ex_mem htr ⟨T, hTM⟩ <| IsDef.ex_mem htr ⟨T, hTM⟩ <|
      ((hdPP.relabel ![2, 1, 0, 3]).and
        ((((hdStep.fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).fix ⟨E₀, hE₀M⟩).relabel ![2, 1, 0])).congr
        fun _ ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]; rfl).sep_mem htr hM.satisfiesComprehension hUM
  have hΦ_sub : ΦE₀ ⊆ E₀ := fun z hz ↦ by
    obtain ⟨hzU, p, hp, x, hx, y, hy, rfl, hstep⟩ := ZFSet.mem_sep.mp hz
    refine ZFSet.mem_sep.mpr ⟨hzU, fun X hX ↦ ?_⟩
    have hE₀X : E₀ ⊆ X := fun w hw ↦ (ZFSet.mem_sep.mp hw).2 X hX
    exact (ZFSet.mem_sep.mp hX).2 p hp x hx y hy (forcesEqStep_mono hE₀X hstep)
  have hΦ_mem : ΦE₀ ∈ 𝒞 := ZFSet.mem_sep.mpr
    ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hΦE₀M⟩,
      fun p hp x hx y hy hstep ↦ ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hp, ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩⟩,
          p, hp, x, hx, y, hy, rfl, forcesEqStep_mono hΦ_sub hstep⟩⟩
  have hE₀_sub : E₀ ⊆ ΦE₀ := fun z hz ↦ (ZFSet.mem_sep.mp hz).2 ΦE₀ hΦ_mem
  refine ⟨E₀, hE₀M, hTtr, fun z hz ↦ ?_, fun p hp x hx y hy ↦ ?_⟩
  · obtain ⟨p, hp, q, hq, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.sep_subset hz)
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hq
    exact ⟨p, hp, x, hx, y, hy, rfl⟩
  · constructor
    · intro hmem
      obtain ⟨_, p', _, x', _, y', _, hEq, hs⟩ := ZFSet.mem_sep.mp (hE₀_sub hmem)
      obtain ⟨rfl, hxy⟩ := ZFSet.pair_injective hEq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hxy
      exact hs
    · intro hstep
      exact hΦ_sub (ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hp, ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩⟩,
          p, hp, x, hx, y, hy, rfl, hstep⟩)

/-- Uniform first-order definability of atomic equality forcing `ZFSet.ForcesEq` across
transitive `ZF` models. -/
theorem zfDef_forcesEq :
    ZFDef.{u} 5 (fun _ _ xs ↦ ZFSet.ForcesEq (xs 0).val (xs 1).val (xs 2).val (xs 3).val
        (xs 4).val) :=
  ZFDef.congr (fun M hM xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro hEq
      have hUpM : ({(xs 3).val, (xs 4).val} : ZFSet.{u}) ∈ M :=
        hM.isRudimentaryClosed.upair_mem (xs 3).property (xs 4).property
      let T := ({(xs 3).val, (xs 4).val} : ZFSet.{u}).transitiveClosure
      have hTM : T ∈ M := hM.transitiveClosure_mem hUpM
      have hTtr : T.IsTransitive := ZFSet.isTransitive_transitiveClosure _
      have h3T : (xs 3).val ∈ T :=
        ZFSet.subset_transitiveClosure _ (ZFSet.mem_insert_iff.mpr (.inl rfl))
      have h4T : (xs 4).val ∈ T :=
        ZFSet.subset_transitiveClosure _ (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))
      obtain ⟨E, hEM, htab⟩ := exists_isForcesEqTable hM (xs 0).property (xs 1).property hTM hTtr
      exact ⟨⟨T, hTM⟩, ⟨E, hEM⟩, hEq.mem_pSet, h3T, h4T, htab,
        (isForcesEqTable_sound htab _ h3T _ h4T _ hEq.mem_pSet).mpr hEq⟩
    · rintro ⟨T, E, hp, h3T, h4T, htab, hmem⟩
      exact (isForcesEqTable_sound htab _ h3T _ h4T _ hp).mp hmem) <|
    ZFDef.ex (ZFDef.ex ((ZFDef.of_mem 4 2).and ((ZFDef.of_mem 5 1).and ((ZFDef.of_mem 6 1).and
      ((zfDef_isForcesEqTable.relabel ![2, 3, 1, 0]).and
        (zfDef_pairPairMem.relabel ![4, 5, 6, 0]))))))

/-- Uniform first-order definability of atomic membership forcing `ZFSet.ForcesMem` across
transitive `ZF` models. -/
theorem zfDef_forcesMem :
    ZFDef.{u} 5 (fun _ _ xs ↦ ZFSet.ForcesMem (xs 0).val (xs 1).val (xs 2).val (xs 3).val
        (xs 4).val) :=
  ZFDef.congr (fun _ hM xs ↦ by
    let htr := hM.isTransitiveClass
    simp only [ZFSet.forcesMem_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine and_congr_right fun _ ↦
      ⟨fun h q hq hqp ↦ let ⟨r, hr, hrq, π, t, hπ, hrt, hEq⟩ := h q.val hq hqp
          ⟨⟨r, htr.mem_of_mem (xs 0).property hr⟩, hr, hrq,
            ⟨π, pair_left_mem_of_isTransitive htr (htr.mem_of_mem (xs 4).property hπ)⟩,
            ⟨t, pair_right_mem_of_isTransitive htr (htr.mem_of_mem
                (xs 4).property hπ)⟩, hπ, hrt, hEq⟩,
       fun h q hq hqp ↦
          let ⟨r, hr, hrq, π, t, hπ, hrt, hEq⟩ := h ⟨q, htr.mem_of_mem (xs 0).property hq⟩ hq hqp
          ⟨r.val, hr, hrq, π.val, t.val, hπ, hrt, hEq⟩⟩) <|
    (ZFDef.of_mem 2 0).and <|
    ZFDef.all ((ZFDef.of_mem 0 1).imp ((zfDef_pairMem.relabel ![0, 3, 2]).imp <|
      ZFDef.ex ((ZFDef.of_mem 0 2).and ((zfDef_pairMem.relabel ![0, 1, 3]).and <|
        ZFDef.ex (ZFDef.ex ((zfDef_pairMem.relabel ![1, 0, 8]).and
          ((zfDef_pairMem.relabel ![2, 0, 5]).and
            (zfDef_forcesEq.relabel ![4, 5, 2, 7, 1]))))))))

/-- Syntactic weak forcing relation `p ⊩* φ[τ]` for `φ : Language.set.BoundedFormula Empty n`
over a ground class `M` and forcing poset `(pSet, leSet, one)`. -/
def Forces (M : ZFClass.{u}) (pSet leSet one : ZFSet.{u}) (p : ZFSet.{u}) :
    ∀ {n : ℕ}, Language.set.BoundedFormula Empty n → (Fin n → M) → Prop
  | _, .falsum, _ => False
  | _, .equal t₁ t₂, τ =>
      ZFSet.ForcesEq pSet leSet p (τ (BoundedFormula.termIdx t₁)).val
        (τ (BoundedFormula.termIdx t₂)).val
  | _, .rel R ts, τ => match R with
      | .mem => ZFSet.ForcesMem pSet leSet p (τ (BoundedFormula.termIdx (ts 0))).val
          (τ (BoundedFormula.termIdx (ts 1))).val
  | _, .imp φ₁ φ₂, τ =>
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        Forces M pSet leSet one q φ₁ τ → Forces M pSet leSet one q φ₂ τ
  | _, .all φ, τ =>
      p ∈ pSet ∧ ∀ σ : M, Forces M pSet leSet one p φ (Fin.snoc τ σ)

@[simp]
theorem forces_imp {M : ZFClass.{u}} {pSet leSet one p : ZFSet.{u}} {n : ℕ}
    (φ₁ φ₂ : Language.set.BoundedFormula Empty n) (τ : Fin n → M) :
    Forces M pSet leSet one p (φ₁.imp φ₂) τ ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        Forces M pSet leSet one q φ₁ τ → Forces M pSet leSet one q φ₂ τ := Iff.rfl

@[simp]
theorem forces_all {M : ZFClass.{u}} {pSet leSet one p : ZFSet.{u}} {n : ℕ}
    (φ : Language.set.BoundedFormula Empty (n + 1)) (τ : Fin n → M) :
    Forces M pSet leSet one p φ.all τ ↔
      p ∈ pSet ∧ ∀ σ : M, Forces M pSet leSet one p φ (Fin.snoc τ σ) := Iff.rfl

theorem Forces.mem_pSet {M : ZFClass.{u}} {pSet leSet one p : ZFSet.{u}} {n : ℕ}
    {φ : Language.set.BoundedFormula Empty n} {τ : Fin n → M}
    (h : Forces M pSet leSet one p φ τ) : p ∈ pSet := by
  cases φ with
  | falsum => exact h.elim
  | equal => exact ZFSet.ForcesEq.mem_pSet h
  | rel R ts => cases R; exact ZFSet.ForcesMem.mem_pSet h
  | imp => exact h.1
  | all => exact h.1

/-- Downward monotonicity of weak syntactic forcing `Forces` for arbitrary formulas. -/
theorem Forces.mono {M : ZFClass.{u}} {pSet leSet one p q : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) {n : ℕ}
    {φ : Language.set.BoundedFormula Empty n} {τ : Fin n → M}
    (h : Forces M pSet leSet one p φ τ) (hq : q ∈ pSet) (hqp : ZFSet.pair q p ∈ leSet) :
    Forces M pSet leSet one q φ τ := by
  induction φ generalizing p q with
  | falsum => exact h.elim
  | equal => exact ZFSet.ForcesEq.mono hP h hq hqp
  | rel R ts => cases R; exact ZFSet.ForcesMem.mono hP h hq hqp
  | imp φ₁ φ₂ _ _ =>
    exact ⟨hq, fun r hr hrq h1 ↦ h.2 r hr (hP.2.2.2.1 r hr q hq p h.1 hrq hqp) h1⟩
  | all φ ih =>
    exact ⟨hq, fun σ ↦ ih (h.2 σ) hq hqp⟩

/-- Density closure of weak syntactic forcing `Forces`: if conditions forcing `φ(τ)` are dense
below `p`, then `p` forces `φ(τ)`. -/
theorem Forces.of_dense {M : ZFClass.{u}} {pSet leSet one p : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet) {n : ℕ}
    {φ : Language.set.BoundedFormula Empty n} {τ : Fin n → M}
    (hd : ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
      ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ Forces M pSet leSet one r φ τ) :
    Forces M pSet leSet one p φ τ := by
  induction φ generalizing p with
  | falsum =>
    obtain ⟨_, _, _, hbot⟩ := hd p hp (hP.2.2.1 p hp)
    exact hbot
  | equal => exact ZFSet.ForcesEq.of_dense hP hp hd
  | rel R ts => cases R; exact ZFSet.ForcesMem.of_dense hP hp hd
  | imp φ₁ φ₂ _ ih₂ =>
    refine ⟨hp, fun q hq hqp h1 ↦ ih₂ hq fun q' hq' hq'q ↦ ?_⟩
    obtain ⟨r, hr, hrq', hImp⟩ := hd q' hq' (hP.2.2.2.1 q' hq' q hq p hp hq'q hqp)
    exact ⟨r, hr, hrq', hImp.2 r hr (hP.2.2.1 r hr)
      (h1.mono hP hr (hP.2.2.2.1 r hr q' hq' q hq hrq' hq'q))⟩
  | all φ ih =>
    refine ⟨hp, fun σ ↦ ih hp fun q hq hqp ↦ ?_⟩
    obtain ⟨r, hr, hrq, hAll⟩ := hd q hq hqp
    exact ⟨r, hr, hrq, hAll.2 σ⟩

/-- **Cohen's Definability Lemma**: for every bounded first-order formula `φ`, the syntactic
forcing relation `p ⊩*_M φ(τ)` is uniformly first-order definable over transitive `ZF` models. -/
theorem zfDef_forces : ∀ (n : ℕ) (φ : Language.set.BoundedFormula Empty n),
    ZFDef.{u} (n + 4) (fun M _ xs ↦
      Forces M (xs 1).val (xs 2).val (xs 3).val (xs 0).val φ
          (fun i ↦ xs i.succ.succ.succ.succ)) := by
  intro n φ
  induction φ with
  | falsum => exact ZFDef.bot
  | @equal k t₁ t₂ =>
    let i₁ : Fin (k + 4) := (BoundedFormula.termIdx t₁).succ.succ.succ.succ
    let i₂ : Fin (k + 4) := (BoundedFormula.termIdx t₂).succ.succ.succ.succ
    exact (zfDef_forcesEq.relabel ![1, 2, 0, i₁, i₂]).congr fun _ _ _ ↦ Iff.rfl
  | @rel k l R ts =>
    cases R
    let i₁ : Fin (k + 4) := (BoundedFormula.termIdx (ts 0)).succ.succ.succ.succ
    let i₂ : Fin (k + 4) := (BoundedFormula.termIdx (ts 1)).succ.succ.succ.succ
    exact (zfDef_forcesMem.relabel ![1, 2, 0, i₁, i₂]).congr fun _ _ _ ↦ Iff.rfl
  | @imp k φ₁ φ₂ ih₁ ih₂ =>
    let stepMap : Fin (k + 4) → Fin (k + 4 + 1) :=
      Fin.cases 0 (fun j ↦ j.succ.succ)
    have hcomp : ∀ (M : ZFClass.{u}) (xs : Fin (k + 4) → M) (q : M),
        (Matrix.vecCons q xs ∘ stepMap) 0 = q ∧
        (Matrix.vecCons q xs ∘ stepMap) 1 = xs 1 ∧
        (Matrix.vecCons q xs ∘ stepMap) 2 = xs 2 ∧
        (Matrix.vecCons q xs ∘ stepMap) 3 = xs 3 ∧
        ∀ i : Fin k,
          (Matrix.vecCons q xs ∘ stepMap) i.succ.succ.succ.succ = xs i.succ.succ.succ.succ :=
      fun _ _ _ ↦ ⟨rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩
    refine ZFDef.congr (fun M hM xs ↦ ?_) <|
      (ZFDef.of_mem 0 1).and <|
      ZFDef.all ((ZFDef.of_mem 0 2).imp ((zfDef_pairMem.relabel ![0, 1, 3]).imp
        ((ih₁.relabel stepMap).imp (ih₂.relabel stepMap))))
    simp only [forces_imp, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine and_congr_right fun _ ↦ ⟨fun h q hq hqp h1 ↦ ?_, fun h q hq hqp h1 ↦ ?_⟩
    · have hc := hcomp M xs q
      simp only [Function.comp_apply] at hc
      simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2] at h1 ⊢
      exact h q.val hq hqp h1
    · have hc := hcomp M xs ⟨q, hM.isTransitiveClass.mem_of_mem (xs 1).property hq⟩
      simp only [Function.comp_apply] at hc
      have h' := h ⟨q, hM.isTransitiveClass.mem_of_mem (xs 1).property hq⟩ hq hqp
      simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2] at h'
      exact h' h1
  | @all k ψ ih =>
    refine ZFDef.congr (fun M _ xs ↦ ?_) ((ZFDef.of_mem 0 1).and (ZFDef.all_snoc ih))
    simp only [forces_all]
    refine and_congr_right fun _ ↦ forall_congr' fun σ ↦ ?_
    have h0 : Fin.snoc (α := fun _ ↦ M) xs σ 0 = xs 0 := by
      rw [show (0 : Fin (k + 4 + 1)) = (0 : Fin (k + 4)).castSucc from Fin.ext rfl,
        Fin.snoc_castSucc]
    have h1 : Fin.snoc (α := fun _ ↦ M) xs σ 1 = xs 1 := by
      rw [show (1 : Fin (k + 4 + 1)) = (1 : Fin (k + 4)).castSucc from
        Fin.ext (by simp [Nat.mod_eq_of_lt]), Fin.snoc_castSucc]
    have h2 : Fin.snoc (α := fun _ ↦ M) xs σ 2 = xs 2 := by
      rw [show (2 : Fin (k + 4 + 1)) = (2 : Fin (k + 4)).castSucc from
        Fin.ext (by simp [Nat.mod_eq_of_lt]), Fin.snoc_castSucc]
    have h3 : Fin.snoc (α := fun _ ↦ M) xs σ 3 = xs 3 := by
      rw [show (3 : Fin (k + 4 + 1)) = (3 : Fin (k + 4)).castSucc from
        Fin.ext (by simp [Nat.mod_eq_of_lt]), Fin.snoc_castSucc]
    have htail : (fun i : Fin (k + 1) ↦ Fin.snoc (α := fun _ ↦ M) xs σ i.succ.succ.succ.succ) =
        Fin.snoc (α := fun _ ↦ M) (fun i : Fin k ↦ xs i.succ.succ.succ.succ) σ :=
      funext fun i ↦ Fin.lastCases (by simp [Fin.succ_last])
        (fun j ↦ by simp only [Fin.succ_castSucc, Fin.snoc_castSucc]) i
    simp only [h0, h1, h2, h3, htail]

private lemma isDef_forcesEq_poset {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet : ZFSet.{u}} (hpM : pSet ∈ M) (hleM : leSet ∈ M) :
    IsDef M 3 (fun xs ↦ ZFSet.ForcesEq pSet leSet (xs 0).val (xs 1).val (xs 2).val) :=
  (((zfDef_forcesEq.toIsDef hM).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).congr fun _ ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma mem_nameVal_of_forcesMem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter pSet leSet one G) {τ₁ τ₂ p : ZFSet.{u}}
    (hτ₁ : τ₁ ∈ M) (hτ₂ : τ₂ ∈ M) (hpG : p ∈ G) (hfm : ZFSet.ForcesMem pSet leSet p τ₁ τ₂)
    (hIH : ∀ π ∈ M, (∃ t, ZFSet.pair π t ∈ τ₂) →
      (∃ r ∈ G, ZFSet.ForcesEq pSet leSet r τ₁ π) → ZFSet.nameVal G τ₁ = ZFSet.nameVal G π) :
    ZFSet.nameVal G τ₁ ∈ ZFSet.nameVal G τ₂ := by
  let htr := hM.isTransitiveClass
  have hdEq3 := isDef_forcesEq_poset hM hpM hleM
  have hpM' := htr.mem_of_mem hpM (hG.1 p hpG)
  let D : ZFSet.{u} := pSet.sep fun r ↦
    (∃ π t, ZFSet.pair π t ∈ τ₂ ∧ ZFSet.pair r t ∈ leSet ∧ ZFSet.ForcesEq pSet leSet r τ₁ π) ∨
    ¬ ∃ u ∈ pSet, ZFSet.pair u r ∈ leSet ∧ ZFSet.pair u p ∈ leSet
  have hDM : D ∈ M := by
    have hd1 : IsDef M 1 (fun xs ↦
        ∃ π t, ZFSet.pair π t ∈ τ₂ ∧ ZFSet.pair (xs 0).val t ∈ leSet ∧
          ZFSet.ForcesEq pSet leSet (xs 0).val τ₁ π) :=
      IsDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun ⟨π, t, hπ, hrt, hEq⟩ ↦
            ⟨⟨π, pair_left_mem_of_isTransitive htr (htr.mem_of_mem hτ₂ hπ)⟩,
             ⟨t, pair_right_mem_of_isTransitive htr (htr.mem_of_mem hτ₂ hπ)⟩, hπ, hrt, hEq⟩,
          fun ⟨π, t, hπ, hrt, hEq⟩ ↦ ⟨π.val, t.val, hπ, hrt, hEq⟩⟩) <|
      IsDef.ex (IsDef.ex ((isDef_pairMem_const hM ⟨τ₂, hτ₂⟩ 1 0).and
        ((isDef_pairMem_const hM ⟨leSet, hleM⟩ 2 0).and
          (((hdEq3.relabel ![1, 0, 2]).fix ⟨τ₁, hτ₁⟩).relabel ![2, 1]))))
    have hd2 : IsDef M 1 (fun xs ↦
        ¬ ∃ u ∈ pSet, ZFSet.pair u (xs 0).val ∈ leSet ∧ ZFSet.pair u p ∈ leSet) :=
      (IsDef.ex_mem htr ⟨pSet, hpM⟩ <|
        ((isDef_pairMem_const hM ⟨leSet, hleM⟩ 0 1).and
          ((isDef_pairMem_fixedRight hM ⟨leSet, hleM⟩ ⟨p, hpM'⟩).relabel ![0])).congr fun _ ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero]; rfl).not
    exact (hd1.or hd2).sep_mem htr hM.satisfiesComprehension hpM
  have hDdense : ∀ q ∈ pSet, ∃ d ∈ D, ZFSet.pair d q ∈ leSet := fun q hq ↦ by
    by_cases hcomp : ∃ u ∈ pSet, ZFSet.pair u q ∈ leSet ∧ ZFSet.pair u p ∈ leSet
    · obtain ⟨u, hu, huq, hup⟩ := hcomp
      obtain ⟨r, hr, hru, π, t, hπ, hrt, hEq⟩ := hfm.2 u hu hup
      exact ⟨r, ZFSet.mem_sep.mpr ⟨hr, .inl ⟨π, t, hπ, hrt, hEq⟩⟩,
        hP.2.2.2.1 r hr u hu q hq hru huq⟩
    · exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inr hcomp⟩, hP.2.2.1 q hq⟩
  obtain ⟨r, hrG, hrD⟩ := hG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
  rcases (ZFSet.mem_sep.mp hrD).2 with ⟨π, t, hπ, hrt, hEq⟩ | hno
  · have htG : t ∈ G := hG.2.2.1 r hrG t (ZFSet.pair_mem_prod.mp (hP.2.1 hrt)).2 hrt
    have hπM := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hτ₂ hπ)
    exact ZFSet.mem_nameVal_iff.mpr ⟨π, t, htG, hπ, (hIH π hπM ⟨t, hπ⟩ ⟨r, hrG, hEq⟩).symm⟩
  · obtain ⟨u, huG, hur, hup⟩ := hG.2.2.2.1 r hrG p hpG
    exact (hno ⟨u, hG.1 u huG, hur, hup⟩).elim

private lemma isDef_forcesEq_fail {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet a b : ZFSet.{u}} (hpM : pSet ∈ M) (hleM : leSet ∈ M) (ha : a ∈ M) (hb : b ∈ M) :
    IsDef M 1 (fun xs ↦
      ∃ σ s, ZFSet.pair σ s ∈ a ∧ ZFSet.pair (xs 0).val s ∈ leSet ∧
        ∀ r ∈ pSet, ZFSet.pair r (xs 0).val ∈ leSet →
          ¬ ∃ π t, ZFSet.pair π t ∈ b ∧ ZFSet.pair r t ∈ leSet ∧
            ZFSet.ForcesEq pSet leSet r σ π) :=
  let htr := hM.isTransitiveClass
  let hdEq3 := isDef_forcesEq_poset hM hpM hleM
  IsDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨σ, s, hσ, hps, hno⟩
      exact ⟨⟨σ, pair_left_mem_of_isTransitive htr (htr.mem_of_mem ha hσ)⟩,
        ⟨s, pair_right_mem_of_isTransitive htr (htr.mem_of_mem ha hσ)⟩, hσ, hps,
        fun r hr hrp ⟨π, t, hπ, hrt, hEq⟩ ↦ hno r.val hr hrp ⟨π.val, t.val, hπ, hrt, hEq⟩⟩
    · rintro ⟨σ, s, hσ, hps, hno⟩
      exact ⟨σ.val, s.val, hσ, hps, fun r hr hrp ⟨π, t, hπ, hrt, hEq⟩ ↦
        hno ⟨r, htr.mem_of_mem hpM hr⟩ hr hrp
          ⟨⟨π, pair_left_mem_of_isTransitive htr (htr.mem_of_mem hb hπ)⟩,
           ⟨t, pair_right_mem_of_isTransitive htr (htr.mem_of_mem hb hπ)⟩, hπ, hrt, hEq⟩⟩) <|
  IsDef.ex (IsDef.ex ((isDef_pairMem_const hM ⟨a, ha⟩ 1 0).and
    ((isDef_pairMem_const hM ⟨leSet, hleM⟩ 2 0).and <|
      IsDef.all ((IsDef.of_mem_const 0 ⟨pSet, hpM⟩).imp
        ((isDef_pairMem_const hM ⟨leSet, hleM⟩ 0 3).imp <|
          (IsDef.ex (IsDef.ex ((isDef_pairMem_const hM ⟨b, hb⟩ 1 0).and
            ((isDef_pairMem_const hM ⟨leSet, hleM⟩ 2 0).and (hdEq3.relabel ![2, 4, 1]))))).not)))))

/-- Atomic equality Truth Lemma: `val_G τ₁ = val_G τ₂` iff some `p ∈ G` forces `τ₁ = τ₂`. -/
theorem truth_forcesEq {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter pSet leSet one G) :
    ∀ τ₁ ∈ M, ∀ τ₂ ∈ M,
      ZFSet.nameVal G τ₁ = ZFSet.nameVal G τ₂ ↔
        ∃ p ∈ G, ZFSet.ForcesEq pSet leSet p τ₁ τ₂ := by
  let htr := hM.isTransitiveClass
  have hdEq3 := isDef_forcesEq_poset hM hpM hleM
  suffices hmain : ∀ α : Ordinal.{u}, ∀ τ₁ ∈ M, ∀ τ₂ ∈ M, max τ₁.rank τ₂.rank = α →
      (ZFSet.nameVal G τ₁ = ZFSet.nameVal G τ₂ ↔ ∃ p ∈ G, ZFSet.ForcesEq pSet leSet p τ₁ τ₂) from
    fun τ₁ hτ₁ τ₂ hτ₂ ↦ hmain _ τ₁ hτ₁ τ₂ hτ₂ rfl
  intro α
  induction α using (wellFounded_lt (α := Ordinal.{u})).induction with
  | h α ih =>
    intro τ₁ hτ₁ τ₂ hτ₂ hα
    have hih12 : ∀ σ s, ZFSet.pair σ s ∈ τ₁ → ∀ π t, ZFSet.pair π t ∈ τ₂ →
        (ZFSet.nameVal G σ = ZFSet.nameVal G π ↔ ∃ r ∈ G, ZFSet.ForcesEq pSet leSet r σ π) :=
      fun σ _ hσ π _ hπ ↦ ih (max σ.rank π.rank)
        (hα ▸ max_lt (lt_of_lt_of_le (ZFSet.rank_lt_of_pair_mem hσ) (le_max_left _ _))
          (lt_of_lt_of_le (ZFSet.rank_lt_of_pair_mem hπ) (le_max_right _ _)))
        σ (pair_left_mem_of_isTransitive htr (htr.mem_of_mem hτ₁ hσ))
        π (pair_left_mem_of_isTransitive htr (htr.mem_of_mem hτ₂ hπ)) rfl
    have hih21 : ∀ π t, ZFSet.pair π t ∈ τ₂ → ∀ σ s, ZFSet.pair σ s ∈ τ₁ →
        (ZFSet.nameVal G π = ZFSet.nameVal G σ ↔ ∃ r ∈ G, ZFSet.ForcesEq pSet leSet r π σ) :=
      fun π t hπ σ s hσ ↦ (eq_comm.trans (hih12 σ s hσ π t hπ)).trans
        (exists_congr fun _ ↦ and_congr_right fun _ ↦ ⟨ZFSet.forcesEq_symm, ZFSet.forcesEq_symm⟩)
    constructor
    · intro hvalEq
      let D : ZFSet.{u} := pSet.sep fun p ↦
        ZFSet.ForcesEq pSet leSet p τ₁ τ₂ ∨
        (∃ σ s, ZFSet.pair σ s ∈ τ₁ ∧ ZFSet.pair p s ∈ leSet ∧
          ∀ r ∈ pSet, ZFSet.pair r p ∈ leSet →
            ¬ ∃ π t, ZFSet.pair π t ∈ τ₂ ∧ ZFSet.pair r t ∈ leSet ∧
              ZFSet.ForcesEq pSet leSet r σ π) ∨
        (∃ π t, ZFSet.pair π t ∈ τ₂ ∧ ZFSet.pair p t ∈ leSet ∧
          ∀ r ∈ pSet, ZFSet.pair r p ∈ leSet →
            ¬ ∃ σ s, ZFSet.pair σ s ∈ τ₁ ∧ ZFSet.pair r s ∈ leSet ∧
              ZFSet.ForcesEq pSet leSet r π σ)
      have hDM : D ∈ M := by
        have hd1 : IsDef M 1 (fun xs ↦ ZFSet.ForcesEq pSet leSet (xs 0).val τ₁ τ₂) :=
          (((hdEq3.relabel ![2, 0, 1]).fix ⟨τ₁, hτ₁⟩).fix ⟨τ₂, hτ₂⟩).congr fun _ ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
        exact (hd1.or ((isDef_forcesEq_fail hM hpM hleM hτ₁ hτ₂).or
          (isDef_forcesEq_fail hM hpM hleM hτ₂ hτ₁))).sep_mem htr hM.satisfiesComprehension hpM
      have hDdense : ∀ p ∈ pSet, ∃ d ∈ D, ZFSet.pair d p ∈ leSet := fun p hp ↦ by
        by_cases hfe : ZFSet.ForcesEq pSet leSet p τ₁ τ₂
        · exact ⟨p, ZFSet.mem_sep.mpr ⟨hp, .inl hfe⟩, hP.2.2.1 p hp⟩
        · rw [ZFSet.forcesEq_iff] at hfe; push Not at hfe
          rcases Classical.em (∀ σ s, ZFSet.pair σ s ∈ τ₁ → ∀ q ∈ pSet,
              ZFSet.pair q p ∈ leSet → ZFSet.pair q s ∈ leSet →
              ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ ∃ π t, ZFSet.pair π t ∈ τ₂ ∧
                ZFSet.pair r t ∈ leSet ∧ ZFSet.ForcesEq pSet leSet r σ π) with h1 | h1
          · obtain ⟨π, t, hπ, q, hq, hqp, hqt, hno⟩ := hfe hp h1
            exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inr (.inr ⟨π, t, hπ, hqt,
              fun r hr hrq ⟨σ, s, hσ, hrs, hEq⟩ ↦
                hno r hr hrq σ s hσ hrs (ZFSet.forcesEq_symm hEq)⟩)⟩, hqp⟩
          · push Not at h1
            obtain ⟨σ, s, hσ, q, hq, hqp, hqs, hno⟩ := h1
            exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inr (.inl ⟨σ, s, hσ, hqs,
              fun r hr hrq ⟨π, t, hπ, hrt, hEq⟩ ↦ hno r hr hrq π t hπ hrt hEq⟩)⟩, hqp⟩
      have hcontra : ∀ {a b : ZFSet.{u}}, ZFSet.nameVal G a = ZFSet.nameVal G b →
          (∀ σ s, ZFSet.pair σ s ∈ a → ∀ π t, ZFSet.pair π t ∈ b →
            ZFSet.nameVal G σ = ZFSet.nameVal G π → ∃ w ∈ G, ZFSet.ForcesEq pSet leSet w σ π) →
          ∀ {p : ZFSet.{u}}, p ∈ G →
            ¬ (∃ σ s, ZFSet.pair σ s ∈ a ∧ ZFSet.pair p s ∈ leSet ∧
              ∀ r ∈ pSet, ZFSet.pair r p ∈ leSet →
                ¬ ∃ π t, ZFSet.pair π t ∈ b ∧ ZFSet.pair r t ∈ leSet ∧
                  ZFSet.ForcesEq pSet leSet r σ π) := by
        rintro a b hab hih p hpG ⟨σ, s, hσ, hps, hno⟩
        have hsG : s ∈ G := hG.2.2.1 p hpG s (ZFSet.pair_mem_prod.mp (hP.2.1 hps)).2 hps
        obtain ⟨π, t, htG, hπ, hval⟩ :=
          ZFSet.mem_nameVal_iff.mp (hab ▸ ZFSet.mem_nameVal_iff.mpr ⟨σ, s, hsG, hσ, rfl⟩)
        obtain ⟨w, hwG, hfeW⟩ := hih σ s hσ π t hπ hval.symm
        obtain ⟨u, huG, hup, hut⟩ := hG.2.2.2.1 p hpG t htG
        obtain ⟨r, hrG, hru, hrw⟩ := hG.2.2.2.1 u huG w hwG
        exact hno r (hG.1 r hrG) (hP.2.2.2.1 r (hG.1 r hrG) u (hG.1 u huG) p (hG.1 p hpG) hru hup)
          ⟨π, t, hπ, hP.2.2.2.1 r (hG.1 r hrG) u (hG.1 u huG) t (hG.1 t htG) hru hut,
            hfeW.mono hP (hG.1 r hrG) hrw⟩
      obtain ⟨p, hpG, hpD⟩ := hG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
      rcases (ZFSet.mem_sep.mp hpD).2 with hfe | hfail | hfail
      · exact ⟨p, hpG, hfe⟩
      · exact (hcontra hvalEq (fun σ s hσ π t hπ ↦ (hih12 σ s hσ π t hπ).mp) hpG hfail).elim
      · exact (hcontra hvalEq.symm (fun π t hπ σ s hσ ↦ (hih21 π t hπ σ s hσ).mp) hpG hfail).elim
    · rintro ⟨p, hpG, hfe⟩
      have hsub : ∀ {a b : ZFSet.{u}}, a ∈ M → b ∈ M → ZFSet.ForcesEq pSet leSet p a b →
          (∀ σ s, ZFSet.pair σ s ∈ a → ∀ π t, ZFSet.pair π t ∈ b →
            (∃ r ∈ G, ZFSet.ForcesEq pSet leSet r σ π) → ZFSet.nameVal G σ = ZFSet.nameVal G π) →
          ∀ {y}, y ∈ ZFSet.nameVal G a → y ∈ ZFSet.nameVal G b := by
        intro a b ha hb hfe' hih y hy
        obtain ⟨σ, s, hsG, hσ, rfl⟩ := ZFSet.mem_nameVal_iff.mp hy
        obtain ⟨p₀, hp₀G, hp₀p, hp₀s⟩ := hG.2.2.2.1 p hpG s hsG
        have hfm : ZFSet.ForcesMem pSet leSet p₀ σ b :=
          ⟨hG.1 p₀ hp₀G, fun q hq hqp₀ ↦ (ZFSet.forcesEq_iff.mp hfe').2.1 σ s hσ q hq
            (hP.2.2.2.1 q hq p₀ (hG.1 p₀ hp₀G) p (hG.1 p hpG) hqp₀ hp₀p)
            (hP.2.2.2.1 q hq p₀ (hG.1 p₀ hp₀G) s (hG.1 s hsG) hqp₀ hp₀s)⟩
        exact mem_nameVal_of_forcesMem hM hP hpM hleM hG
          (pair_left_mem_of_isTransitive htr (htr.mem_of_mem ha hσ)) hb hp₀G hfm
          (fun π _ ⟨t, hπ⟩ hr ↦ hih σ s hσ π t hπ hr)
      exact ZFSet.ext fun _ ↦
        ⟨hsub hτ₁ hτ₂ hfe (fun σ s hσ π t hπ ↦ (hih12 σ s hσ π t hπ).mpr),
         hsub hτ₂ hτ₁ (ZFSet.forcesEq_symm hfe) (fun π t hπ σ s hσ ↦ (hih21 π t hπ σ s hσ).mpr)⟩

/-- Atomic membership Truth Lemma: `val_G τ₁ ∈ val_G τ₂` iff some `p ∈ G` forces `τ₁ ∈ τ₂`. -/
theorem truth_forcesMem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter pSet leSet one G) {τ₁ τ₂ : ZFSet.{u}} (hτ₁ : τ₁ ∈ M) (hτ₂ : τ₂ ∈ M) :
    ZFSet.nameVal G τ₁ ∈ ZFSet.nameVal G τ₂ ↔
      ∃ p ∈ G, ZFSet.ForcesMem pSet leSet p τ₁ τ₂ := by
  let htr := hM.isTransitiveClass
  constructor
  · intro hmem
    obtain ⟨π, t, htG, hπ, hvalEq⟩ := ZFSet.mem_nameVal_iff.mp hmem
    have hπM := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hτ₂ hπ)
    obtain ⟨w, hwG, hfeW⟩ := (truth_forcesEq hM hP hpM hleM hG τ₁ hτ₁ π hπM).mp hvalEq.symm
    obtain ⟨p, hpG, hpt, hpw⟩ := hG.2.2.2.1 t htG w hwG
    refine ⟨p, hpG, hG.1 p hpG, fun q hq hqp ↦ ⟨q, hq, hP.2.2.1 q hq, π, t, hπ,
      hP.2.2.2.1 q hq p (hG.1 p hpG) t (hG.1 t htG) hqp hpt,
      hfeW.mono hP hq (hP.2.2.2.1 q hq p (hG.1 p hpG) w (hG.1 w hwG) hqp hpw)⟩⟩
  · rintro ⟨p, hpG, hfm⟩
    exact mem_nameVal_of_forcesMem hM hP hpM hleM hG hτ₁ hτ₂ hpG hfm
      (fun π hπM _ hr ↦ (truth_forcesEq hM hP hpM hleM hG τ₁ hτ₁ π hπM).mpr hr)

/-- Definability in `M` of the forcing relation with fixed leading name parameters `σ`. -/
theorem isDef_forces_addCases {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {m k : ℕ} (ψ : Language.set.BoundedFormula Empty (m + k)) (σ : Fin m → M) :
    IsDef M (k + 1) (fun xs ↦
      Forces M pSet leSet one (xs 0).val ψ (Fin.addCases σ (fun i : Fin k ↦ xs i.succ))) := by
  let f : Fin ((m + k) + 4) → Fin ((m + 3) + (k + 1)) :=
    Fin.cases (Fin.natAdd (m + 3) 0) (Fin.cases (Fin.castAdd (k + 1) 0)
      (Fin.cases (Fin.castAdd (k + 1) 1) (Fin.cases (Fin.castAdd (k + 1) 2)
        (Fin.addCases (fun a : Fin m ↦ Fin.castAdd (k + 1) a.succ.succ.succ)
          (fun b : Fin k ↦ Fin.natAdd (m + 3) b.succ)))))
  let cs : Fin (m + 3) → M :=
    Matrix.vecCons ⟨pSet, hpM⟩ (Matrix.vecCons ⟨leSet, hleM⟩ (Matrix.vecCons ⟨one, honeM⟩ σ))
  refine ((((zfDef_forces (m + k) ψ).toIsDef hM).relabel f).fixLeft cs).congr fun xs ↦ ?_
  have h0 : Fin.addCases cs xs (f 0) = xs 0 := by simp [f]
  have h1 : Fin.addCases cs xs (f 1) = (⟨pSet, hpM⟩ : M) := by
    rw [show f 1 = Fin.castAdd (k + 1) (0 : Fin (m + 3)) from rfl, Fin.addCases_left]; rfl
  have h2 : Fin.addCases cs xs (f 2) = (⟨leSet, hleM⟩ : M) := by
    rw [show f 2 = Fin.castAdd (k + 1) (1 : Fin (m + 3)) from rfl, Fin.addCases_left]; rfl
  have h3 : Fin.addCases cs xs (f 3) = (⟨one, honeM⟩ : M) := by
    rw [show f 3 = Fin.castAdd (k + 1) (2 : Fin (m + 3)) from rfl, Fin.addCases_left]; rfl
  have htail : (fun i : Fin (m + k) ↦ Fin.addCases cs xs (f i.succ.succ.succ.succ)) =
      Fin.addCases σ (fun i : Fin k ↦ xs i.succ) :=
    funext fun i ↦ Fin.addCases (fun a ↦ by simp [f, cs]) (fun b ↦ by simp [f]) i
  simp only [Function.comp_apply, h0, h1, h2, h3, htail]

/-- For fixed formula `φ` and names `τ`, the set of conditions `p` forcing `φ(τ)` is definable
in `M`. -/
theorem isDef_forces_fixed {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {n : ℕ} (φ : Language.set.BoundedFormula Empty n) (τ : Fin n → M) :
    IsDef M 1 (fun xs ↦ Forces M pSet leSet one (xs 0).val φ τ) :=
  (isDef_forces_addCases (k := 0) hM hpM hleM honeM φ τ).congr fun xs ↦
    iff_of_eq (congrArg (Forces M pSet leSet one (xs 0).val φ)
      (funext fun i ↦ by simp [Fin.addCases]; congr))

/-- **Cohen's Truth Lemma**: a bounded first-order formula `φ` holds of `val_G τ` in
`M.genericExtension G` iff some condition `p ∈ G` forces `φ(τ)` in `M`. -/
theorem forces_iff_realize_genericExtension {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    ∀ {n : ℕ} (φ : Language.set.BoundedFormula Empty n) (τ : Fin n → M),
      φ.Realize Empty.elim
          (fun i ↦ (⟨ZFSet.nameVal G (τ i).val,
            mem_genericExtension_iff.mpr ⟨(τ i).val, (τ i).property, rfl⟩⟩ :
            M.genericExtension G)) ↔
        ∃ p ∈ G, Forces M pSet leSet one p φ τ := by
  let htr := hM.isTransitiveClass
  intro n φ
  induction φ with
  | falsum => intro τ; exact ⟨False.elim, fun ⟨_, _, h⟩ ↦ h⟩
  | equal t₁ t₂ =>
    intro τ
    simp only [BoundedFormula.Realize, BoundedFormula.realize_termIdx, Subtype.ext_iff]
    exact truth_forcesEq hM hP hpM hleM hG _ (τ _).property _ (τ _).property
  | rel R ts =>
    cases R
    intro τ
    simp only [BoundedFormula.Realize, relMap_memSymb, BoundedFormula.realize_termIdx, Forces]
    exact truth_forcesMem hM hP hpM hleM hG (τ _).property (τ _).property
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro τ
    simp only [BoundedFormula.realize_imp, ih₁ τ, ih₂ τ, forces_imp]
    constructor
    · intro himp
      let D : ZFSet.{u} := pSet.sep fun p ↦
        Forces M pSet leSet one p (φ₁.imp φ₂) τ ∨
        (Forces M pSet leSet one p φ₁ τ ∧
          ∀ r ∈ pSet, ZFSet.pair r p ∈ leSet → ¬ Forces M pSet leSet one r φ₂ τ)
      have hDM : D ∈ M := by
        have hdImp := isDef_forces_fixed hM hpM hleM honeM (φ₁.imp φ₂) τ
        have hd1 := isDef_forces_fixed hM hpM hleM honeM φ₁ τ
        have hd2 := isDef_forces_fixed hM hpM hleM honeM φ₂ τ
        have hdNo : IsDef M 1 (fun xs ↦
            ∀ r ∈ pSet, ZFSet.pair r (xs 0).val ∈ leSet → ¬ Forces M pSet leSet one r φ₂ τ) :=
          IsDef.all_mem htr ⟨pSet, hpM⟩ <|
            ((isDef_pairMem_const hM ⟨leSet, hleM⟩ 0 1).imp ((hd2.relabel ![0]).not)).congr
              fun _ ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero]; rfl
        exact (hdImp.or (hd1.and hdNo)).sep_mem htr hM.satisfiesComprehension hpM
      have hDdense : ∀ p ∈ pSet, ∃ d ∈ D, ZFSet.pair d p ∈ leSet := fun p hp ↦ by
        by_cases hfi : Forces M pSet leSet one p (φ₁.imp φ₂) τ
        · exact ⟨p, ZFSet.mem_sep.mpr ⟨hp, .inl hfi⟩, hP.2.2.1 p hp⟩
        · rw [forces_imp] at hfi; push Not at hfi
          obtain ⟨q, hq, hqp, h1, hnot2⟩ := hfi hp
          have hnotdense : ¬ ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
              ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ Forces M pSet leSet one s φ₂ τ :=
            fun hd ↦ hnot2 (Forces.of_dense hP hq hd)
          push Not at hnotdense
          obtain ⟨r, hr, hrq, hno⟩ := hnotdense
          exact ⟨r, ZFSet.mem_sep.mpr ⟨hr, .inr ⟨h1.mono hP hr hrq, hno⟩⟩,
            hP.2.2.2.1 r hr q hq p hp hrq hqp⟩
      obtain ⟨p, hpG, hpD⟩ := hG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
      rcases (ZFSet.mem_sep.mp hpD).2 with hfi | ⟨h1, hno⟩
      · exact ⟨p, hpG, hfi⟩
      · obtain ⟨q, hqG, h2⟩ := himp ⟨p, hpG, h1⟩
        obtain ⟨r, hrG, hrp, hrq⟩ := hG.2.2.2.1 p hpG q hqG
        exact (hno r (hG.1 r hrG) hrp (h2.mono hP (hG.1 r hrG) hrq)).elim
    · rintro ⟨p, hpG, _, hfi⟩ ⟨q, hqG, h1⟩
      obtain ⟨r, hrG, hrp, hrq⟩ := hG.2.2.2.1 p hpG q hqG
      exact ⟨r, hrG, hfi r (hG.1 r hrG) hrp (h1.mono hP (hG.1 r hrG) hrq)⟩
  | all ψ ih =>
    intro τ
    simp only [BoundedFormula.realize_all, forces_all]
    constructor
    · intro hall
      let D : ZFSet.{u} := pSet.sep fun p ↦
        Forces M pSet leSet one p ψ.all τ ∨
        ∃ σ : M, ∀ r ∈ pSet, ZFSet.pair r p ∈ leSet →
          ¬ Forces M pSet leSet one r ψ (Fin.snoc τ σ)
      have hDM : D ∈ M := by
        have hdAll := isDef_forces_fixed hM hpM hleM honeM ψ.all τ
        have hdPsi : IsDef M 2 (fun xs ↦
            Forces M pSet leSet one (xs 0).val ψ (Fin.snoc τ (xs 1))) :=
          (isDef_forces_addCases (k := 1) hM hpM hleM honeM ψ τ).congr fun xs ↦
            iff_of_eq (congrArg (Forces M pSet leSet one (xs 0).val ψ)
              (funext fun i ↦ Fin.lastCases
                (by rw [Fin.snoc_last, show Fin.last _ = Fin.natAdd _ 0 from Fin.ext (by simp),
                  Fin.addCases_right]; rfl)
                (fun j ↦ by rw [Fin.snoc_castSucc,
                  show j.castSucc = Fin.castAdd 1 j from Fin.ext rfl, Fin.addCases_left]) i))
        have hdEx : IsDef M 1 (fun xs ↦
            ∃ σ : M, ∀ r ∈ pSet, ZFSet.pair r (xs 0).val ∈ leSet →
              ¬ Forces M pSet leSet one r ψ (Fin.snoc τ σ)) :=
          (IsDef.ex <| IsDef.all_mem (P := fun r ys ↦ ZFSet.pair r (ys 1).val ∈ leSet →
              ¬ Forces M pSet leSet one r ψ (Fin.snoc τ (ys 0))) htr ⟨pSet, hpM⟩ <|
            ((isDef_pairMem_const hM ⟨leSet, hleM⟩ 0 2).imp ((hdPsi.relabel ![0, 1]).not)).congr
              fun _ ↦ by
                simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
                rfl).congr
            fun _ ↦ by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        exact (hdAll.or hdEx).sep_mem htr hM.satisfiesComprehension hpM
      have hDdense : ∀ p ∈ pSet, ∃ d ∈ D, ZFSet.pair d p ∈ leSet := fun p hp ↦ by
        by_cases hfa : Forces M pSet leSet one p ψ.all τ
        · exact ⟨p, ZFSet.mem_sep.mpr ⟨hp, .inl hfa⟩, hP.2.2.1 p hp⟩
        · rw [forces_all] at hfa; push Not at hfa
          obtain ⟨σ, hnot⟩ := hfa hp
          have hnotdense : ¬ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
              ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ Forces M pSet leSet one r ψ (Fin.snoc τ σ) :=
            fun hd ↦ hnot (Forces.of_dense hP hp hd)
          push Not at hnotdense
          obtain ⟨q, hq, hqp, hno⟩ := hnotdense
          exact ⟨q, ZFSet.mem_sep.mpr ⟨hq, .inr ⟨σ, hno⟩⟩, hqp⟩
      obtain ⟨p, hpG, hpD⟩ := hG.2.2.2.2 D hDM ZFSet.sep_subset hDdense
      rcases (ZFSet.mem_sep.mp hpD).2 with hfa | ⟨σ, hno⟩
      · exact ⟨p, hpG, hfa⟩
      · have hreal : ψ.Realize Empty.elim (fun i ↦
            (⟨ZFSet.nameVal G (Fin.snoc (α := fun _ ↦ M) τ σ i).val,
              mem_genericExtension_iff.mpr
                ⟨_, (Fin.snoc (α := fun _ ↦ M) τ σ i).property, rfl⟩⟩ :
              M.genericExtension G)) := by
          convert hall ⟨ZFSet.nameVal G σ.val, mem_genericExtension_iff.mpr ⟨σ.val, σ.property,
              rfl⟩⟩ using 1
          exact funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
        obtain ⟨q, hqG, hqψ⟩ := (ih (Fin.snoc τ σ)).mp hreal
        obtain ⟨r, hrG, hrp, hrq⟩ := hG.2.2.2.1 p hpG q hqG
        exact (hno r (hG.1 r hrG) hrp (hqψ.mono hP (hG.1 r hrG) hrq)).elim
    · rintro ⟨p, hpG, _, hfa⟩ ⟨y, hy⟩
      obtain ⟨σ, hσM, rfl⟩ := mem_genericExtension_iff.mp hy
      convert (ih (Fin.snoc τ ⟨σ, hσM⟩)).mpr ⟨p, hpG, hfa ⟨σ, hσM⟩⟩ using 1
      exact funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i

end ZFClass
