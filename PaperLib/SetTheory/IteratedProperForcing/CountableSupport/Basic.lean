module

public import PaperLib.SetTheory.IteratedProperForcing.ProperPoset

/-!
# Countable-Support Iteration Systems, Truncations, and Splicing

This module develops the core coordinate, iteration-system, truncation, and splicing primitives for
countable-support transfinite iterations of forcing notions over an arbitrary linearly ordered
index type `(α, <)`: predense antichain extraction below a condition, countable-support coordinate
conditions `Forcing.CountableSupportCond`, contravariant stage-preorder iteration systems
`Forcing.CountableSupportIter`, and the countable-support iteration forcing poset
`Forcing.CountableSupportPoset` (`CS(I)`) with its open and closed truncation and splicing
operations.

## Main declarations

- `Forcing.IsDenseBelow.exists_antichain_isPredenseBelow`: Zorn extraction of a predense antichain
  inside any dense-below subset.
- `Forcing.CountableSupportCond`, `Forcing.InitialSegCond`, `Forcing.CountableSupportCond.supp`,
  `Forcing.CountableSupportCond.trunc`, `Forcing.CountableSupportCond.truncSeg`: countable-support
  coordinate assignments, bundled supports in `[α]^{≤ω}`, and initial-segment truncations.
- `Forcing.CountableSupportIter`, `Forcing.CountableSupportIter.StageLe`,
  `Forcing.CountableSupportIter.constIter`: countable-support iteration systems and constant-fiber
  iterations.
- `Forcing.CountableSupportPoset`, `Forcing.CountableSupportPoset.instPreorder`,
  `Forcing.CountableSupportPoset.instOrderTop`, `Forcing.CountableSupportPoset.trunc`,
  `Forcing.CountableSupportPoset.truncLe`, `Forcing.CountableSupportPoset.trunc_mono`,
  `Forcing.CountableSupportPoset.truncLe_mono`, `Forcing.CountableSupportPoset.splice`,
  `Forcing.CountableSupportPoset.spliceAfter`, `Forcing.CountableSupportPoset.splice_le_right`,
  `Forcing.CountableSupportPoset.splice_le_left`,
  `Forcing.CountableSupportPoset.spliceAfter_le_right`,
  `Forcing.CountableSupportPoset.spliceAfter_le_left`: the countable-support forcing preorder
  `CS(I)` and its open/closed truncation and splicing operations.
-/

@[expose] public section

open Function

universe u v

namespace Forcing

/-- Every subset `L ⊆ P` that is dense below `q : P` contains a forcing antichain `A ⊆ L` that is
predense below `q`. -/
theorem IsDenseBelow.exists_antichain_isPredenseBelow {P : Type*} [Preorder P]
    {q : P} {L : Set P} (hL_dense : IsDenseBelow q L) :
    ∃ A : Set P, A ⊆ L ∧ IsAntichain Compat A ∧ IsPredenseBelow q A := by
  let 𝒜 : Set (Set P) := {B : Set P | B ⊆ L ∧ IsAntichain Compat B}
  obtain ⟨A, -, hA_max⟩ := zorn_subset_nonempty 𝒜 (fun c hc hchain ⟨_, _⟩ ↦
    ⟨⋃₀ c, ⟨fun x ⟨B, hBc, hxB⟩ ↦ (hc hBc).1 hxB, isAntichain_compat_iff.mpr
      fun x ⟨Bx, hBx, hx⟩ y ⟨By, hBy, hy⟩ hxy ↦ by
        obtain rfl | hne := eq_or_ne Bx By
        · exact isAntichain_compat_iff.mp (hc hBx).2 hx hy hxy
        · rcases hchain hBx hBy hne with hsub | hsub <;>
            [exact isAntichain_compat_iff.mp (hc hBy).2 (hsub hx) hy hxy;
             exact isAntichain_compat_iff.mp (hc hBx).2 hx (hsub hy) hxy]⟩,
      fun B hB ↦ Set.subset_sUnion_of_mem hB⟩) ∅ ⟨Set.empty_subset _, IsAntichain.empty⟩
  refine ⟨A, hA_max.prop.1, hA_max.prop.2, isPredenseBelow_iff.mpr fun r hrq ↦ ?_⟩
  obtain ⟨s, hsr, hsL⟩ := isDenseBelow_iff.mp hL_dense r hrq
  by_cases hsA : s ∈ A
  · exact ⟨s, hsA, compat_of_le_left hsr⟩
  · by_contra! hnc
    have hins : insert s A ∈ 𝒜 := ⟨Set.insert_subset hsL hA_max.prop.1,
      hA_max.prop.2.insert_of_symm fun a ha _ hsa ↦ hnc a ha (hsa.of_le_left hsr)⟩
    exact hsA (hA_max.le_of_ge hins (Set.subset_insert s A) (Set.mem_insert s A))

/-! ### Countable-support coordinate conditions, iteration systems, and initial segments -/

/-- A countable-support coordinate condition `p ∈ ∏_{a : α} Q a` with countable support
`{a : α | p a ≠ ⊤}`. -/
structure CountableSupportCond {α : Type u} (Q : α → Type v) [∀ a, Top (Q a)] :
    Type (max u v) where
  /-- Coordinate assignment across stages `a : α`. -/
  toFun : ∀ a, Q a
  /-- Countability of `{a : α | toFun a ≠ ⊤}`. -/
  countable_support' : (support toFun).Countable

namespace CountableSupportCond

section Basic

variable {α : Type u} {Q : α → Type v} [∀ a, Top (Q a)]

/-- `DFunLike` coercion evaluating a countable-support coordinate condition at each stage `a`. -/
instance instDFunLike : DFunLike (CountableSupportCond Q) α Q where
  coe p := p.toFun
  coe_injective := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by subst h; rfl

@[simp]
theorem toFun_eq_coe (p : CountableSupportCond Q) : p.toFun = p := rfl

@[simp, grind =]
theorem mk_apply (f : ∀ a, Q a) (hf : (support f).Countable) (a : α) :
    (⟨f, hf⟩ : CountableSupportCond Q) a = f a := rfl

/-- Two countable-support coordinate conditions are equal iff they agree at every stage. -/
@[ext, grind ext]
theorem ext {p q : CountableSupportCond Q} (h : ∀ a, p a = q a) : p = q :=
  DFunLike.ext p q h

/-- Bundled countable support `supp(p) ∈ [α]^{≤ω}`. -/
def supp (p : CountableSupportCond Q) : Set.CountableSubset α := ⟨support p, p.countable_support'⟩

theorem supp_def (p : CountableSupportCond Q) : p.supp = ⟨support p, p.countable_support'⟩ := rfl

@[simp, norm_cast, grind =]
theorem coe_supp (p : CountableSupportCond Q) : (p.supp : Set α) = support p := rfl

@[simp, grind =]
theorem mem_supp_iff {p : CountableSupportCond Q} {a : α} : a ∈ p.supp ↔ p a ≠ ⊤ := Iff.rfl

/-- Trivial coordinate condition `a ↦ ⊤` of empty support. -/
instance instTop : Top (CountableSupportCond Q) where
  top := ⟨⊤, by rw [support_top]; exact Set.countable_empty⟩

@[simp, grind =]
theorem top_apply (a : α) : (⊤ : CountableSupportCond Q) a = ⊤ := rfl

@[simp]
theorem supp_top : (⊤ : CountableSupportCond Q).supp = ⊥ := by ext a; simp

end Basic

section OrderOps

variable {α : Type u} [LinearOrder α] {Q : α → Type v} [∀ a, Top (Q a)]

/-- Truncation `p ↾ b` agreeing with `p` below `b` and taking value `⊤` from `b` onward. -/
noncomputable def trunc (b : α) (p : CountableSupportCond Q) : CountableSupportCond Q where
  toFun c := if c < b then p c else ⊤
  countable_support' := p.countable_support'.mono fun c hc ↦ by
    by_cases hcb : c < b
    · simpa [mem_support_iff, hcb] using hc
    · exact False.elim (hc (by simp [hcb]))

theorem trunc_def (b : α) (p : CountableSupportCond Q) (c : α) :
    p.trunc b c = if c < b then p c else ⊤ := rfl

@[simp, grind =]
theorem trunc_apply_of_lt {b c : α} (h : c < b) (p : CountableSupportCond Q) :
    p.trunc b c = p c := ite_eq_left h

@[simp, grind =]
theorem trunc_apply_of_ge {b c : α} (h : b ≤ c) (p : CountableSupportCond Q) :
    p.trunc b c = ⊤ := ite_eq_right (not_lt.mpr h)

@[simp]
theorem trunc_top (b : α) : (⊤ : CountableSupportCond Q).trunc b = ⊤ := by
  ext c; by_cases h : c < b <;> [simp [h]; simp [le_of_not_gt h]]

@[simp]
theorem trunc_trunc_of_le {b₁ b₂ : α} (h : b₁ ≤ b₂) (p : CountableSupportCond Q) :
    (p.trunc b₂).trunc b₁ = p.trunc b₁ := by
  ext c; by_cases hc : c < b₁ <;> [simp [hc, hc.trans_le h]; simp [le_of_not_gt hc]]

end OrderOps

end CountableSupportCond

/-- Raw initial-segment coordinate carrier `{p : CountableSupportCond Q // ∀ c, b ≤ c → p c = ⊤}`.
-/
abbrev InitialSegCond {α : Type u} [LinearOrder α] (Q : α → Type v) [∀ a, Top (Q a)] (b : α) :
    Type (max u v) := {p : CountableSupportCond Q // ∀ c, b ≤ c → p c = ⊤}

/-- Truncation `p ↾ b` bundled in `InitialSegCond Q b`. -/
noncomputable def CountableSupportCond.truncSeg {α : Type u} [LinearOrder α] {Q : α → Type v}
    [∀ a, Top (Q a)] (b : α) (p : CountableSupportCond Q) : InitialSegCond Q b :=
  ⟨p.trunc b, fun _ hbc ↦ p.trunc_apply_of_ge hbc⟩

theorem CountableSupportCond.truncSeg_def {α : Type u} [LinearOrder α] {Q : α → Type v}
    [∀ a, Top (Q a)] (b : α) (p : CountableSupportCond Q) :
    p.truncSeg b = ⟨p.trunc b, fun _ hbc ↦ p.trunc_apply_of_ge hbc⟩ := rfl

@[simp]
theorem CountableSupportCond.coe_truncSeg {α : Type u} [LinearOrder α] {Q : α → Type v}
    [∀ a, Top (Q a)] (b : α) (p : CountableSupportCond Q) : (p.truncSeg b).val = p.trunc b := rfl

/-- Two coordinate conditions agreeing strictly below `a` have equal bundled truncations in
`InitialSegCond Q a`. -/
theorem CountableSupportCond.truncSeg_eq_of_forall_lt {α : Type u} [LinearOrder α] {Q : α → Type v}
    [∀ a, Top (Q a)] {a : α} {p q : CountableSupportCond Q} (h : ∀ c < a, p c = q c) :
    p.truncSeg a = q.truncSeg a := Subtype.ext (CountableSupportCond.ext fun c ↦ by
  rw [CountableSupportCond.coe_truncSeg, CountableSupportCond.coe_truncSeg]
  by_cases hca : c < a <;> [simp [hca, h c hca]; simp [le_of_not_gt hca]])

/-- A countable-support iteration `(Q_a, ⊤_a, ≤_{a, ·})_{a ∈ α}` over a linearly ordered index
type `α`, assigning to each stage `a : α` and `r : InitialSegCond Q a` a stage preorder on `Q a`
with greatest element `⊤` that is contravariantly monotone along strengthenings below `a`. -/
structure CountableSupportIter (α : Type u) [LinearOrder α] (Q : α → Type v)
    [∀ a, Top (Q a)] : Type (max u v) where
  /-- Stage preorder `≤_{a, r}` on `Q a` over `r : InitialSegCond Q a`. -/
  stagePreorder : ∀ (a : α), InitialSegCond Q a → Preorder (Q a)
  /-- Greatest-element law `x ≤_{a, r} ⊤` in every stage preorder. -/
  stage_le_top : ∀ (a : α) (r : InitialSegCond Q a) (x : Q a),
    @LE.le (Q a) (stagePreorder a r).toLE x ⊤
  /-- Contravariant restriction monotonicity of `≤_{a, r}` along prefix strengthenings below `a`. -/
  stage_le_mono : ∀ {a : α} {r' r : InitialSegCond Q a},
    (∀ b < a, @LE.le (Q b) (stagePreorder b (r'.val.truncSeg b)).toLE (r'.val b) (r.val b)) →
    ∀ {y x : Q a}, @LE.le (Q a) (stagePreorder a r).toLE y x →
      @LE.le (Q a) (stagePreorder a r').toLE y x

namespace CountableSupportIter

section Basic

variable {α : Type u} [LinearOrder α] {Q : α → Type v} [∀ a, Top (Q a)]
  (I : CountableSupportIter α Q)

/-- Stagewise inequality `y ≤_{a, r} x` in `Q a` over `r : InitialSegCond Q a`. -/
def StageLe (a : α) (r : InitialSegCond Q a) (y x : Q a) : Prop :=
  @LE.le (Q a) (I.stagePreorder a r).toLE y x

theorem stageLe_def (a : α) (r : InitialSegCond Q a) (y x : Q a) :
    I.StageLe a r y x = @LE.le (Q a) (I.stagePreorder a r).toLE y x := rfl

/-- Reflexivity of `I.StageLe a r`. -/
theorem stageLe_refl (a : α) (r : InitialSegCond Q a) (x : Q a) : I.StageLe a r x x :=
  (I.stagePreorder a r).le_refl x

/-- Transitivity of `I.StageLe a r`. -/
theorem stageLe_trans {a : α} {r : InitialSegCond Q a} {z y x : Q a}
    (hzy : I.StageLe a r z y) (hyx : I.StageLe a r y x) : I.StageLe a r z x :=
  (I.stagePreorder a r).le_trans z y x hzy hyx

@[simp]
theorem stageLe_top (a : α) (r : InitialSegCond Q a) (x : Q a) : I.StageLe a r x ⊤ :=
  I.stage_le_top a r x

/-- Contravariant restriction monotonicity for `I.StageLe`. -/
theorem stageLe_mono {a : α} {r' r : InitialSegCond Q a}
    (hr : ∀ b < a, I.StageLe b (r'.val.truncSeg b) (r'.val b) (r.val b)) {y x : Q a}
    (hyx : I.StageLe a r y x) : I.StageLe a r' y x := I.stage_le_mono hr hyx

end Basic

section ConstIter

/-- Constant-fiber countable-support iteration over `α` with fixed stage preorder `(R, ≤, ⊤)`. -/
def constIter (α : Type u) [LinearOrder α] (R : Type v) [Preorder R] [OrderTop R] :
    CountableSupportIter α (fun _ ↦ R) where
  stagePreorder _ _ := inferInstance
  stage_le_top _ _ _ := le_top
  stage_le_mono {_ _ _} _ {_ _} hyx := hyx

@[simp, grind =]
theorem stageLe_constIter_iff {α : Type u} [LinearOrder α] {R : Type v} [Preorder R] [OrderTop R]
    {a : α} {r : InitialSegCond (fun _ : α ↦ R) a} {y x : R} :
    (constIter α R).StageLe a r y x ↔ y ≤ x := Iff.rfl

end ConstIter

end CountableSupportIter

/-- The countable-support iteration forcing poset `CS(I)` of `I : CountableSupportIter α Q`. -/
structure CountableSupportPoset {α : Type u} [LinearOrder α] {Q : α → Type v} [∀ a, Top (Q a)]
    (I : CountableSupportIter α Q) : Type (max u v) where
  /-- Underlying countable-support coordinate condition. -/
  toCond : CountableSupportCond Q

namespace CountableSupportPoset

variable {α : Type u} [LinearOrder α] {Q : α → Type v} [∀ a, Top (Q a)]
  {I : CountableSupportIter α Q}

/-- `DFunLike` coercion evaluating `p : CountableSupportPoset I` at each stage `a : α`. -/
instance instDFunLike : DFunLike (CountableSupportPoset I) α Q where
  coe p := p.toCond
  coe_injective := fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk (DFunLike.coe_injective h)

@[simp]
theorem coe_toCond (p : CountableSupportPoset I) : (p.toCond : ∀ a, Q a) = p := rfl

@[simp, grind =]
theorem mk_apply (c : CountableSupportCond Q) (a : α) :
    (⟨c⟩ : CountableSupportPoset I) a = c a := rfl

/-- Two conditions in `CountableSupportPoset I` are equal iff they agree at every stage. -/
@[ext, grind ext]
theorem ext {p q : CountableSupportPoset I} (h : ∀ a, p a = q a) : p = q :=
  DFunLike.ext p q h

/-- Bundled countable support `supp(p) ∈ [α]^{≤ω}` of `p : CountableSupportPoset I`. -/
def supp (p : CountableSupportPoset I) : Set.CountableSubset α := p.toCond.supp

theorem supp_def (p : CountableSupportPoset I) : p.supp = p.toCond.supp := rfl

@[simp, norm_cast, grind =]
theorem coe_supp (p : CountableSupportPoset I) : (p.supp : Set α) = support p := rfl

@[simp, grind =]
theorem mem_supp_iff {p : CountableSupportPoset I} {a : α} : a ∈ p.supp ↔ p a ≠ ⊤ := Iff.rfl

/-- Countable-support iteration preorder `q ≤ p ↔ ∀ a, q a ≤_{a, q ↾ a} p a`. -/
instance instPreorder : Preorder (CountableSupportPoset I) where
  le q p := ∀ a : α, I.StageLe a (q.toCond.truncSeg a) (q a) (p a)
  le_refl p a := I.stageLe_refl a (p.toCond.truncSeg a) (p a)
  le_trans s q p hsq hqp a := I.stageLe_trans (hsq a) (I.stageLe_mono (fun b hba ↦ by
    rw [CountableSupportCond.coe_truncSeg,
      show (s.toCond.trunc a).truncSeg b = s.toCond.truncSeg b from
        Subtype.ext (s.toCond.trunc_trunc_of_le hba.le),
      s.toCond.trunc_apply_of_lt hba, CountableSupportCond.coe_truncSeg,
      q.toCond.trunc_apply_of_lt hba]
    exact hsq b) (hqp a))

theorem le_def {q p : CountableSupportPoset I} :
    (q ≤ p) = ∀ a : α, I.StageLe a (q.toCond.truncSeg a) (q a) (p a) := rfl

@[simp, grind =]
theorem le_iff {q p : CountableSupportPoset I} :
    q ≤ p ↔ ∀ a : α, I.StageLe a (q.toCond.truncSeg a) (q a) (p a) := Iff.rfl

/-- Greatest element `⊤` of `CountableSupportPoset I` given by `a ↦ ⊤`. -/
instance instOrderTop : OrderTop (CountableSupportPoset I) where
  top := ⟨⊤⟩
  le_top p a := I.stageLe_top a (p.toCond.truncSeg a) (p a)

@[simp, grind =]
theorem top_apply (a : α) : (⊤ : CountableSupportPoset I) a = ⊤ := rfl

@[simp]
theorem toCond_top : (⊤ : CountableSupportPoset I).toCond = ⊤ := rfl

@[simp]
theorem supp_top : (⊤ : CountableSupportPoset I).supp = ⊥ := CountableSupportCond.supp_top

/-- Open truncation `p ↾ b` in `CountableSupportPoset I` agreeing with `p` on `< b` and `⊤` on
`≥ b`. -/
noncomputable def trunc (b : α) (p : CountableSupportPoset I) : CountableSupportPoset I :=
  ⟨p.toCond.trunc b⟩

theorem trunc_def (b : α) (p : CountableSupportPoset I) : p.trunc b = ⟨p.toCond.trunc b⟩ := rfl

@[simp]
theorem toCond_trunc (b : α) (p : CountableSupportPoset I) :
    (p.trunc b).toCond = p.toCond.trunc b := rfl

@[simp, grind =]
theorem trunc_apply_of_lt {b c : α} (h : c < b) (p : CountableSupportPoset I) :
    p.trunc b c = p c := p.toCond.trunc_apply_of_lt h

@[simp, grind =]
theorem trunc_apply_of_ge {b c : α} (h : b ≤ c) (p : CountableSupportPoset I) :
    p.trunc b c = ⊤ := p.toCond.trunc_apply_of_ge h

@[simp]
theorem trunc_top (b : α) : (⊤ : CountableSupportPoset I).trunc b = ⊤ :=
  congrArg mk (CountableSupportCond.trunc_top b)

@[simp]
theorem trunc_trunc_of_le {b₁ b₂ : α} (h : b₁ ≤ b₂) (p : CountableSupportPoset I) :
    (p.trunc b₂).trunc b₁ = p.trunc b₁ := congrArg mk (p.toCond.trunc_trunc_of_le h)

/-- Closed truncation `p ↾ (≤ b)` agreeing with `p` on `≤ b` and taking value `⊤` strictly above
`b`. -/
noncomputable def truncLe (b : α) (p : CountableSupportPoset I) : CountableSupportPoset I :=
  ⟨⟨fun c ↦ if c ≤ b then p c else ⊤, p.toCond.countable_support'.mono fun c hc ↦ by
    by_cases hcb : c ≤ b
    · simpa [mem_support_iff, hcb] using hc
    · exact False.elim (hc (by simp [hcb]))⟩⟩

theorem truncLe_def (b : α) (p : CountableSupportPoset I) (c : α) :
    p.truncLe b c = if c ≤ b then p c else ⊤ := rfl

@[simp, grind =]
theorem truncLe_apply_of_le {b c : α} (h : c ≤ b) (p : CountableSupportPoset I) :
    p.truncLe b c = p c := ite_eq_left h

@[simp, grind =]
theorem truncLe_apply_of_gt {b c : α} (h : b < c) (p : CountableSupportPoset I) :
    p.truncLe b c = ⊤ := ite_eq_right (not_le.mpr h)

/-- Every condition `p` extends its open truncation `p.trunc b`. -/
theorem le_trunc (b : α) (p : CountableSupportPoset I) : p ≤ p.trunc b := fun a ↦ by
  by_cases hab : a < b <;>
    [exact (trunc_apply_of_lt hab p).symm ▸ I.stageLe_refl a _ _;
     exact (trunc_apply_of_ge (le_of_not_gt hab) p).symm ▸ I.stageLe_top a _ _]

/-- Open truncation `p ↦ p.trunc b` is monotone on `CountableSupportPoset I`. -/
theorem trunc_mono (b : α) : Monotone (trunc (I := I) b) := fun q p hqp a ↦ by
  by_cases hab : a < b
  · rw [show (q.trunc b).toCond.truncSeg a = q.toCond.truncSeg a from
      Subtype.ext (q.toCond.trunc_trunc_of_le hab.le), trunc_apply_of_lt hab, trunc_apply_of_lt hab]
    exact hqp a
  · rw [p.trunc_apply_of_ge (le_of_not_gt hab)]; exact I.stageLe_top a _ _

/-- Closed truncation `p ↦ p.truncLe b` is monotone on `CountableSupportPoset I`. -/
theorem truncLe_mono (b : α) : Monotone (truncLe (I := I) b) := fun q p hqp a ↦ by
  by_cases hab : a ≤ b
  · rw [CountableSupportCond.truncSeg_eq_of_forall_lt
      fun c hca ↦ q.truncLe_apply_of_le (hca.le.trans hab),
      truncLe_apply_of_le hab, truncLe_apply_of_le hab]
    exact hqp a
  · rw [p.truncLe_apply_of_gt (lt_of_not_ge hab)]; exact I.stageLe_top a _ _

/-- Spliced condition `splice b u p` agreeing with `u` below `b` and with `p` at and above `b`. -/
noncomputable def splice (b : α) (u p : CountableSupportPoset I) : CountableSupportPoset I :=
  ⟨⟨fun c ↦ if c < b then u c else p c,
    (u.toCond.countable_support'.union p.toCond.countable_support').mono fun c hc ↦ by
      by_cases hcb : c < b <;> [exact Or.inl (by simpa [mem_support_iff, hcb] using hc);
        exact Or.inr (by simpa [mem_support_iff, hcb] using hc)]⟩⟩

theorem splice_def (b : α) (u p : CountableSupportPoset I) (c : α) :
    splice b u p c = if c < b then u c else p c := rfl

@[simp, grind =]
theorem splice_apply_of_lt {b c : α} (h : c < b) (u p : CountableSupportPoset I) :
    splice b u p c = u c := ite_eq_left h

@[simp, grind =]
theorem splice_apply_of_ge {b c : α} (h : b ≤ c) (u p : CountableSupportPoset I) :
    splice b u p c = p c := ite_eq_right (not_lt.mpr h)

@[simp]
theorem trunc_splice_of_le {b₁ b₂ : α} (h : b₁ ≤ b₂) (u p : CountableSupportPoset I) :
    (splice b₂ u p).trunc b₁ = u.trunc b₁ := by
  ext c; by_cases hc : c < b₁ <;> [simp [hc, hc.trans_le h]; simp [le_of_not_gt hc]]

/-- Closed spliced condition `spliceAfter b u p` agreeing with `u` on `≤ b` and with `p` strictly
above `b`. -/
noncomputable def spliceAfter (b : α) (u p : CountableSupportPoset I) : CountableSupportPoset I :=
  ⟨⟨fun c ↦ if c ≤ b then u c else p c,
    (u.toCond.countable_support'.union p.toCond.countable_support').mono fun c hc ↦ by
      by_cases hcb : c ≤ b <;> [exact Or.inl (by simpa [mem_support_iff, hcb] using hc);
        exact Or.inr (by simpa [mem_support_iff, hcb] using hc)]⟩⟩

theorem spliceAfter_def (b : α) (u p : CountableSupportPoset I) (c : α) :
    spliceAfter b u p c = if c ≤ b then u c else p c := rfl

@[simp, grind =]
theorem spliceAfter_apply_of_le {b c : α} (h : c ≤ b) (u p : CountableSupportPoset I) :
    spliceAfter b u p c = u c := ite_eq_left h

@[simp, grind =]
theorem spliceAfter_apply_of_gt {b c : α} (h : b < c) (u p : CountableSupportPoset I) :
    spliceAfter b u p c = p c := ite_eq_right (not_le.mpr h)

/-- Right splicing bound: if `u.trunc b ≤ q.trunc b`, then `splice b u q ≤ q`. -/
theorem splice_le_right {b : α} {u q : CountableSupportPoset I} (huq : u.trunc b ≤ q.trunc b) :
    splice b u q ≤ q := fun a ↦ by
  by_cases hab : a < b
  · rw [CountableSupportCond.truncSeg_eq_of_forall_lt fun c hca ↦
      (splice_apply_of_lt (hca.trans hab) u q).trans (trunc_apply_of_lt (hca.trans hab) u).symm,
      splice_apply_of_lt hab]
    have h := huq a; rwa [trunc_apply_of_lt hab, trunc_apply_of_lt hab] at h
  · rw [splice_apply_of_ge (le_of_not_gt hab)]; exact I.stageLe_refl a _ (q a)

/-- Left splicing bound: if `u` vanishes at and above `b`, then `splice b u q ≤ u`. -/
theorem splice_le_left {b : α} {u : CountableSupportPoset I} (hu : ∀ c, b ≤ c → u c = ⊤)
    (q : CountableSupportPoset I) : splice b u q ≤ u := fun a ↦ by
  by_cases hab : a < b
  · rw [CountableSupportCond.truncSeg_eq_of_forall_lt
      fun c hca ↦ splice_apply_of_lt (hca.trans hab) u q, splice_apply_of_lt hab]
    exact I.stageLe_refl a _ (u a)
  · rw [hu a (le_of_not_gt hab)]; exact I.stageLe_top a _ _

/-- Closed right splicing bound: if `u.truncLe b ≤ q.truncLe b`, then `spliceAfter b u q ≤ q`. -/
theorem spliceAfter_le_right {b : α} {u q : CountableSupportPoset I}
    (huq : u.truncLe b ≤ q.truncLe b) : spliceAfter b u q ≤ q := fun a ↦ by
  by_cases hab : a ≤ b
  · rw [CountableSupportCond.truncSeg_eq_of_forall_lt fun c hca ↦
      (spliceAfter_apply_of_le (hca.le.trans hab) u q).trans
      (truncLe_apply_of_le (hca.le.trans hab) u).symm, spliceAfter_apply_of_le hab]
    have h := huq a; rwa [truncLe_apply_of_le hab, truncLe_apply_of_le hab] at h
  · rw [spliceAfter_apply_of_gt (lt_of_not_ge hab)]; exact I.stageLe_refl a _ (q a)

/-- Closed left splicing bound: if `u` vanishes strictly above `b`, then `spliceAfter b u q ≤ u`. -/
theorem spliceAfter_le_left {b : α} {u : CountableSupportPoset I} (hu : ∀ c, b < c → u c = ⊤)
    (q : CountableSupportPoset I) : spliceAfter b u q ≤ u := fun a ↦ by
  by_cases hab : a ≤ b
  · rw [CountableSupportCond.truncSeg_eq_of_forall_lt
      fun c hca ↦ spliceAfter_apply_of_le (hca.le.trans hab) u q, spliceAfter_apply_of_le hab]
    exact I.stageLe_refl a _ (u a)
  · rw [hu a (lt_of_not_ge hab)]; exact I.stageLe_top a _ _

end CountableSupportPoset

end Forcing
