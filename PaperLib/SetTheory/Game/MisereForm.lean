module

public import PaperLib.SetTheory.Game.Short

/-!
# Augmented Combinatorial Pre-Games and Misère Outcomes

This module formalizes Siegel's augmented combinatorial game forms `SetTheory.AugGame`, the
canonical quotient of hereditarily finite two-player game trees adorned with Left and Right
tombstone flags under structural form isomorphism, together with misère outcome algebra and the
bridge to plain short pre-games in `SetTheory.PGame`:

1. **Extensional augmented game forms (`SetTheory.AugGame`)**: quotient of raw finite augmented
   trees `RawAugGame` by recursive set-of-options and tombstone isomorphism, equipped with the
   constructor `AugGame.mk (L R : Finset AugGame) (tL tR : Bool)`, projections `leftOpts`,
   `rightOpts`, `hasLeftTomb`, `hasRightTomb`, extensionality `@[ext]`, `DecidableEq`, `Countable`,
   and well-founded induction along `formalBirthday : AugGame → ℕ`.
2. **Disjunctive sum and role-swapping conjugation**: commutative monoid addition `AddCommMonoid`
   on `AugGame` with Siegel's tombstone propagation rules, end-likeness predicates `IsLeftEnd`,
   `IsRightEnd`, `IsLeftEndLike`, `IsRightEndLike`, and involutive conjugation `AugGame.conj`
   (`G + H` and `conj G` satisfying `(G + H).IsLeftEndLike ↔ G.IsLeftEndLike ∧ H.IsLeftEndLike`
   and `conj (G + H) = conj G + conj H`).
3. **Misère outcomes (`SetTheory.MisereOutcome`)**: four-element outcome poset
   `{L, N, P, R}` (`R < N < L`, `R < P < L`, `N` and `P` incomparable), recursive Left-first
   and Right-first misère win predicates `winsLeft` / `winsRight`, outcome maps `outcomeL`,
   `outcomeR`, and `outcome`, and conjugation symmetry.
4. **Plain short games and `SetTheory.PGame` bridge**: predicate `AugGame.IsPlain` characterizing
   tombstone-free forms, translations `AugGame.toPGame : AugGame → SetTheory.PGame.{u}` and
   `SetTheory.PGame.toAugGame (x : PGame.{u}) [IsShort x] : AugGame`, with `PGame.IsShort` and
   `AugGame.IsPlain` preservation.

## Main declarations

- `SetTheory.AugGame`, `SetTheory.AugGame.mk`, `SetTheory.AugGame.leftOpts`,
  `SetTheory.AugGame.rightOpts`, `SetTheory.AugGame.hasLeftTomb`, `SetTheory.AugGame.hasRightTomb`,
  `SetTheory.AugGame.ext`, `SetTheory.AugGame.formalBirthday`, `SetTheory.AugGame.inductionOn`:
  extensional augmented forms and formal birthday recursion.
- `SetTheory.AugGame.IsLeftEnd`, `SetTheory.AugGame.IsRightEnd`,
  `SetTheory.AugGame.IsLeftEndLike`, `SetTheory.AugGame.IsRightEndLike`,
  `SetTheory.AugGame.instAddCommMonoid`, `SetTheory.AugGame.conj`, `SetTheory.AugGame.star`:
  end-likeness, disjunctive sum, conjugation, and fundamental forms.
- `SetTheory.MisereOutcome`, `SetTheory.AugGame.winsLeft`, `SetTheory.AugGame.winsRight`,
  `SetTheory.AugGame.outcomeL`, `SetTheory.AugGame.outcomeR`, `SetTheory.AugGame.outcome`:
  misère outcomes and recursive play evaluation.
- `SetTheory.AugGame.IsPlain`, `SetTheory.AugGame.toPGame`, `SetTheory.PGame.toAugGame`:
  identification of tombstone-free augmented forms with short `SetTheory.PGame` trees.

## References

* Alfie Davies, Vishal Yadav, *Invertibility in the Misère Multiverse*, arXiv:2410.06924 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace SetTheory

/-! ### 1. Raw Augmented Trees and Form-Isomorphism Quotient -/

/-- Raw finite augmented game tree with lists of Left and Right ordinary options and Boolean
Left and Right tombstone flags. -/
private inductive RawAugGame : Type
  | mk (L R : List RawAugGame) (tL tR : Bool) : RawAugGame

namespace RawAugGame

private def leftList : RawAugGame → List RawAugGame
  | mk L _ _ _ => L

private def rightList : RawAugGame → List RawAugGame
  | mk _ R _ _ => R

private def hasLeftTomb : RawAugGame → Bool
  | mk _ _ tL _ => tL

private def hasRightTomb : RawAugGame → Bool
  | mk _ _ _ tR => tR

private def height : RawAugGame → ℕ
  | mk L R _ _ =>
      max (L.foldr (fun x m ↦ max (height x + 1) m) 0)
        (R.foldr (fun y m ↦ max (height y + 1) m) 0)

private theorem height_pos_of_mem_left {x : RawAugGame} :
    ∀ {L R : List RawAugGame} {tL tR : Bool}, x ∈ L → height x < height (mk L R tL tR) := by
  intro L R tL tR hx
  simp only [height, lt_max_iff]
  left
  induction L with
  | nil => cases hx
  | cons a L ih =>
    simp only [List.foldr_cons, lt_max_iff]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl (Nat.lt_succ_self _)
    · exact Or.inr (ih hx)

private theorem height_pos_of_mem_right {y : RawAugGame} :
    ∀ {L R : List RawAugGame} {tL tR : Bool}, y ∈ R → height y < height (mk L R tL tR) := by
  intro L R tL tR hy
  simp only [height, lt_max_iff]
  right
  induction R with
  | nil => cases hy
  | cons a R ih =>
    simp only [List.foldr_cons, lt_max_iff]
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inl (Nat.lt_succ_self _)
    · exact Or.inr (ih hy)

/-- Structural form-isomorphism relation on raw augmented game trees. -/
private def Iso : RawAugGame → RawAugGame → Prop
  | mk L₁ R₁ tL₁ tR₁, mk L₂ R₂ tL₂ tR₂ =>
      tL₁ = tL₂ ∧ tR₁ = tR₂ ∧
        (∀ x : {x // x ∈ L₁}, ∃ y : {y // y ∈ L₂}, Iso x.val y.val) ∧
        (∀ y : {y // y ∈ L₂}, ∃ x : {x // x ∈ L₁}, Iso x.val y.val) ∧
        (∀ x : {x // x ∈ R₁}, ∃ y : {y // y ∈ R₂}, Iso x.val y.val) ∧
        (∀ y : {y // y ∈ R₂}, ∃ x : {x // x ∈ R₁}, Iso x.val y.val)
termination_by a b => height a + height b
decreasing_by
  all_goals
    first
    | exact Nat.add_lt_add (height_pos_of_mem_left x.property) (height_pos_of_mem_left y.property)
    | exact Nat.add_lt_add (height_pos_of_mem_right x.property) (height_pos_of_mem_right y.property)

private theorem iso_mk_iff (L₁ R₁ : List RawAugGame) (tL₁ tR₁ : Bool)
    (L₂ R₂ : List RawAugGame) (tL₂ tR₂ : Bool) :
    Iso (mk L₁ R₁ tL₁ tR₁) (mk L₂ R₂ tL₂ tR₂) ↔
      tL₁ = tL₂ ∧ tR₁ = tR₂ ∧
        (∀ x ∈ L₁, ∃ y ∈ L₂, Iso x y) ∧
        (∀ y ∈ L₂, ∃ x ∈ L₁, Iso x y) ∧
        (∀ x ∈ R₁, ∃ y ∈ R₂, Iso x y) ∧
        (∀ y ∈ R₂, ∃ x ∈ R₁, Iso x y) := by
  rw [Iso]
  simp

private theorem iso_refl : ∀ a : RawAugGame, Iso a a
  | mk L R tL tR => by
    rw [iso_mk_iff]
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro x hx; exact ⟨x, hx, iso_refl x⟩
    · intro y hy; exact ⟨y, hy, iso_refl y⟩
    · intro x hx; exact ⟨x, hx, iso_refl x⟩
    · intro y hy; exact ⟨y, hy, iso_refl y⟩

private theorem iso_symm : ∀ {a b : RawAugGame}, Iso a b → Iso b a
  | mk L₁ R₁ tL₁ tR₁, mk L₂ R₂ tL₂ tR₂, h => by
    rw [iso_mk_iff] at h ⊢
    rcases h with ⟨hL, hR, h1, h2, h3, h4⟩
    refine ⟨hL.symm, hR.symm, ?_, ?_, ?_, ?_⟩
    · intro y hy; obtain ⟨x, hx, hxy⟩ := h2 y hy; exact ⟨x, hx, iso_symm hxy⟩
    · intro x hx; obtain ⟨y, hy, hxy⟩ := h1 x hx; exact ⟨y, hy, iso_symm hxy⟩
    · intro y hy; obtain ⟨x, hx, hxy⟩ := h4 y hy; exact ⟨x, hx, iso_symm hxy⟩
    · intro x hx; obtain ⟨y, hy, hxy⟩ := h3 x hx; exact ⟨y, hy, iso_symm hxy⟩

private theorem iso_trans : ∀ {a b c : RawAugGame}, Iso a b → Iso b c → Iso a c
  | mk L₁ R₁ tL₁ tR₁, mk L₂ R₂ tL₂ tR₂, mk L₃ R₃ tL₃ tR₃, hab, hbc => by
    rw [iso_mk_iff] at hab hbc ⊢
    rcases hab with ⟨hL₁, hR₁, ha1, ha2, ha3, ha4⟩
    rcases hbc with ⟨hL₂, hR₂, hb1, hb2, hb3, hb4⟩
    refine ⟨hL₁.trans hL₂, hR₁.trans hR₂, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := ha1 x hx
      obtain ⟨z, hz, hyz⟩ := hb1 y hy
      exact ⟨z, hz, iso_trans hxy hyz⟩
    · intro z hz
      obtain ⟨y, hy, hyz⟩ := hb2 z hz
      obtain ⟨x, hx, hxy⟩ := ha2 y hy
      exact ⟨x, hx, iso_trans hxy hyz⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := ha3 x hx
      obtain ⟨z, hz, hyz⟩ := hb3 y hy
      exact ⟨z, hz, iso_trans hxy hyz⟩
    · intro z hz
      obtain ⟨y, hy, hyz⟩ := hb4 z hz
      obtain ⟨x, hx, hxy⟩ := ha4 y hy
      exact ⟨x, hx, iso_trans hxy hyz⟩

private instance instSetoid : Setoid RawAugGame where
  r := Iso
  iseqv := ⟨iso_refl, @iso_symm, @iso_trans⟩

end RawAugGame

/-- An augmented combinatorial game form `G ∈ ℳ_aug` (Siegel 2023, Definition 5.1): a hereditarily
finite two-player game tree adorned at each node with Boolean Left and Right tombstone flags,
taken modulo structural form isomorphism. -/
def AugGame : Type := Quotient RawAugGame.instSetoid

namespace AugGame

private def ofRaw (t : RawAugGame) : AugGame := Quotient.mk RawAugGame.instSetoid t

private theorem ofRaw_eq_iff {a b : RawAugGame} : ofRaw a = ofRaw b ↔ RawAugGame.Iso a b :=
  Quotient.eq

noncomputable instance instDecidableEq : DecidableEq AugGame := by
  classical exact Classical.decEq AugGame

/-- Construct an augmented game form from finite sets of Left and Right ordinary options and
Boolean Left and Right tombstone flags. -/
noncomputable def mk (L R : Finset AugGame) (tL tR : Bool) : AugGame :=
  ofRaw (RawAugGame.mk
    (L.toList.map Quotient.out)
    (R.toList.map Quotient.out) tL tR)

/-- The finite set of Left ordinary options of `G`. -/
noncomputable def leftOpts (G : AugGame) : Finset AugGame :=
  Quotient.liftOn G
    (fun t ↦ (t.leftList.map ofRaw).toFinset)
    (fun a b hab ↦ by
      cases a with
      | mk L₁ R₁ tL₁ tR₁ =>
        cases b with
        | mk L₂ R₂ tL₂ tR₂ =>
          change RawAugGame.Iso _ _ at hab
          rw [RawAugGame.iso_mk_iff] at hab
          rcases hab with ⟨_, _, h1, h2, _, _⟩
          ext z
          simp only [List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨x, hx, rfl⟩
            obtain ⟨y, hy, hxy⟩ := h1 x hx
            exact ⟨y, hy, (ofRaw_eq_iff.mpr hxy).symm⟩
          · rintro ⟨y, hy, rfl⟩
            obtain ⟨x, hx, hxy⟩ := h2 y hy
            exact ⟨x, hx, ofRaw_eq_iff.mpr hxy⟩)

/-- The finite set of Right ordinary options of `G`. -/
noncomputable def rightOpts (G : AugGame) : Finset AugGame :=
  Quotient.liftOn G
    (fun t ↦ (t.rightList.map ofRaw).toFinset)
    (fun a b hab ↦ by
      cases a with
      | mk L₁ R₁ tL₁ tR₁ =>
        cases b with
        | mk L₂ R₂ tL₂ tR₂ =>
          change RawAugGame.Iso _ _ at hab
          rw [RawAugGame.iso_mk_iff] at hab
          rcases hab with ⟨_, _, _, _, h3, h4⟩
          ext z
          simp only [List.mem_toFinset, List.mem_map]
          constructor
          · rintro ⟨x, hx, rfl⟩
            obtain ⟨y, hy, hxy⟩ := h3 x hx
            exact ⟨y, hy, (ofRaw_eq_iff.mpr hxy).symm⟩
          · rintro ⟨y, hy, rfl⟩
            obtain ⟨x, hx, hxy⟩ := h4 y hy
            exact ⟨x, hx, ofRaw_eq_iff.mpr hxy⟩)

/-- Whether `G` carries a Left tombstone flag `■` at the root. -/
def hasLeftTomb (G : AugGame) : Bool :=
  Quotient.liftOn G RawAugGame.hasLeftTomb fun a b hab ↦ by
    cases a; cases b; change RawAugGame.Iso _ _ at hab
    rw [RawAugGame.iso_mk_iff] at hab; exact hab.1

/-- Whether `G` carries a Right tombstone flag `■` at the root. -/
def hasRightTomb (G : AugGame) : Bool :=
  Quotient.liftOn G RawAugGame.hasRightTomb fun a b hab ↦ by
    cases a; cases b; change RawAugGame.Iso _ _ at hab
    rw [RawAugGame.iso_mk_iff] at hab; exact hab.2.1

@[simp] theorem leftOpts_mk (L R : Finset AugGame) (tL tR : Bool) :
    (mk L R tL tR).leftOpts = L := by
  ext z
  simp only [mk, leftOpts, ofRaw, Quotient.liftOn_mk, RawAugGame.leftList, List.mem_toFinset,
    List.mem_map]
  constructor
  · rintro ⟨w, hw, h2⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    rw [← h2, Quotient.out_eq]
    exact Finset.mem_toList.mp hu
  · intro hz
    exact ⟨z.out, List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩, Quotient.out_eq z⟩

@[simp] theorem rightOpts_mk (L R : Finset AugGame) (tL tR : Bool) :
    (mk L R tL tR).rightOpts = R := by
  ext z
  simp only [mk, rightOpts, ofRaw, Quotient.liftOn_mk, RawAugGame.rightList, List.mem_toFinset,
    List.mem_map]
  constructor
  · rintro ⟨w, hw, h2⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    rw [← h2, Quotient.out_eq]
    exact Finset.mem_toList.mp hu
  · intro hz
    exact ⟨z.out, List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩, Quotient.out_eq z⟩

@[simp] theorem hasLeftTomb_mk (L R : Finset AugGame) (tL tR : Bool) :
    (mk L R tL tR).hasLeftTomb = tL := by
  unfold mk hasLeftTomb ofRaw
  rw [Quotient.liftOn_mk]
  rfl

@[simp] theorem hasRightTomb_mk (L R : Finset AugGame) (tL tR : Bool) :
    (mk L R tL tR).hasRightTomb = tR := by
  unfold mk hasRightTomb ofRaw
  rw [Quotient.liftOn_mk]
  rfl

/-- Eta reconstruction of an augmented form from its Left/Right option sets and tombstone flags. -/
@[simp] theorem mk_eta (G : AugGame) :
    mk G.leftOpts G.rightOpts G.hasLeftTomb G.hasRightTomb = G := by
  refine Quotient.inductionOn G fun t ↦ ?_
  cases t with
  | mk L R tL tR =>
    have h1 : (leftOpts (Quotient.mk RawAugGame.instSetoid (RawAugGame.mk L R tL tR))) =
        (L.map ofRaw).toFinset := by
      simp only [leftOpts, Quotient.liftOn_mk]; rfl
    have h2 : (rightOpts (Quotient.mk RawAugGame.instSetoid (RawAugGame.mk L R tL tR))) =
        (R.map ofRaw).toFinset := by
      simp only [rightOpts, Quotient.liftOn_mk]; rfl
    have h3 : (hasLeftTomb (Quotient.mk RawAugGame.instSetoid (RawAugGame.mk L R tL tR))) = tL :=
      by simp only [hasLeftTomb, Quotient.liftOn_mk]; rfl
    have h4 : (hasRightTomb (Quotient.mk RawAugGame.instSetoid (RawAugGame.mk L R tL tR))) = tR :=
      by simp only [hasRightTomb, Quotient.liftOn_mk]; rfl
    unfold mk
    apply Quotient.sound
    change RawAugGame.Iso _ _
    rw [h1, h2, h3, h4, RawAugGame.iso_mk_iff]
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      let u' : AugGame := u
      have hu' : u' ∈ (L.map ofRaw).toFinset := Finset.mem_toList.mp hu
      obtain ⟨x, hx, hux⟩ := List.mem_map.mp (List.mem_toFinset.mp hu')
      exact ⟨x, hx, Quotient.exact ((Quotient.out_eq u').trans hux.symm)⟩
    · intro x hx
      have hmem : ofRaw x ∈ (L.map ofRaw).toFinset :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
      exact ⟨(ofRaw x).out, List.mem_map.mpr ⟨ofRaw x, Finset.mem_toList.mpr hmem, rfl⟩,
        Quotient.exact (Quotient.out_eq (ofRaw x))⟩
    · intro w hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      let u' : AugGame := u
      have hu' : u' ∈ (R.map ofRaw).toFinset := Finset.mem_toList.mp hu
      obtain ⟨y, hy, huy⟩ := List.mem_map.mp (List.mem_toFinset.mp hu')
      exact ⟨y, hy, Quotient.exact ((Quotient.out_eq u').trans huy.symm)⟩
    · intro y hy
      have hmem : ofRaw y ∈ (R.map ofRaw).toFinset :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩)
      exact ⟨(ofRaw y).out, List.mem_map.mpr ⟨ofRaw y, Finset.mem_toList.mpr hmem, rfl⟩,
        Quotient.exact (Quotient.out_eq (ofRaw y))⟩

/-- Extensionality for augmented game forms: two forms are equal iff they have the same Left and
Right ordinary option sets and the same Left and Right tombstone flags. -/
@[ext] theorem ext {G H : AugGame}
    (hL : G.leftOpts = H.leftOpts) (hR : G.rightOpts = H.rightOpts)
    (htL : G.hasLeftTomb = H.hasLeftTomb) (htR : G.hasRightTomb = H.hasRightTomb) : G = H := by
  rw [← mk_eta G, ← mk_eta H, hL, hR, htL, htR]

theorem mk_eq_mk_iff {L₁ R₁ L₂ R₂ : Finset AugGame} {tL₁ tR₁ tL₂ tR₂ : Bool} :
    mk L₁ R₁ tL₁ tR₁ = mk L₂ R₂ tL₂ tR₂ ↔
      L₁ = L₂ ∧ R₁ = R₂ ∧ tL₁ = tL₂ ∧ tR₁ = tR₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h1, h2, h3, h4⟩ ↦ by rw [h1, h2, h3, h4]⟩
  · simpa using congrArg leftOpts h
  · simpa using congrArg rightOpts h
  · simpa using congrArg hasLeftTomb h
  · simpa using congrArg hasRightTomb h

private def RawAugGame.formalBirthday : RawAugGame → ℕ
  | RawAugGame.mk L R tL tR =>
      max
        (max (L.foldr (fun x m ↦ max (RawAugGame.formalBirthday x + 1) m) 0)
          (R.foldr (fun y m ↦ max (RawAugGame.formalBirthday y + 1) m) 0))
        (if tL || tR then 1 else 0)

private theorem RawAugGame.mem_le_fold (b : RawAugGame) (bs : List RawAugGame) (hb : b ∈ bs) :
    RawAugGame.formalBirthday b + 1 ≤
      bs.foldr (fun y m ↦ max (RawAugGame.formalBirthday y + 1) m) 0 := by
  induction bs with
  | nil => cases hb
  | cons c cs ihb =>
    simp only [List.foldr_cons, le_max_iff]
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Or.inl (le_refl _)
    · exact Or.inr (ihb hb)

private theorem RawAugGame.fold_le_of_iso (as bs : List RawAugGame)
    (h : ∀ a ∈ as, ∃ b ∈ bs, RawAugGame.formalBirthday a = RawAugGame.formalBirthday b) :
    as.foldr (fun x m ↦ max (RawAugGame.formalBirthday x + 1) m) 0 ≤
      bs.foldr (fun y m ↦ max (RawAugGame.formalBirthday y + 1) m) 0 := by
  induction as with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    simp only [List.foldr_cons, max_le_iff]
    obtain ⟨b, hb, heq⟩ := h a (List.mem_cons_self ..)
    refine ⟨?_, ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))⟩
    rw [heq]
    exact RawAugGame.mem_le_fold b bs hb

private theorem RawAugGame.formalBirthday_congr :
    ∀ {a b : RawAugGame}, RawAugGame.Iso a b →
      RawAugGame.formalBirthday a = RawAugGame.formalBirthday b
  | RawAugGame.mk L₁ R₁ tL₁ tR₁, RawAugGame.mk L₂ R₂ tL₂ tR₂, hab => by
    rw [RawAugGame.Iso] at hab
    rcases hab with ⟨hL, hR, h1, h2, h3, h4⟩
    have eqL := Nat.le_antisymm
      (RawAugGame.fold_le_of_iso L₁ L₂ fun a ha ↦ by
        obtain ⟨y, hab'⟩ := h1 ⟨a, ha⟩
        exact ⟨y.val, y.property, RawAugGame.formalBirthday_congr hab'⟩)
      (RawAugGame.fold_le_of_iso L₂ L₁ fun a ha ↦ by
        obtain ⟨x, hab'⟩ := h2 ⟨a, ha⟩
        exact ⟨x.val, x.property, (RawAugGame.formalBirthday_congr hab').symm⟩)
    have eqR := Nat.le_antisymm
      (RawAugGame.fold_le_of_iso R₁ R₂ fun a ha ↦ by
        obtain ⟨y, hab'⟩ := h3 ⟨a, ha⟩
        exact ⟨y.val, y.property, RawAugGame.formalBirthday_congr hab'⟩)
      (RawAugGame.fold_le_of_iso R₂ R₁ fun a ha ↦ by
        obtain ⟨x, hab'⟩ := h4 ⟨a, ha⟩
        exact ⟨x.val, x.property, (RawAugGame.formalBirthday_congr hab').symm⟩)
    simp only [RawAugGame.formalBirthday, hL, hR, eqL, eqR]
termination_by a b => RawAugGame.height a + RawAugGame.height b
decreasing_by
  all_goals
    first
    | exact Nat.add_lt_add (RawAugGame.height_pos_of_mem_left ha)
        (RawAugGame.height_pos_of_mem_left y.property)
    | exact Nat.add_lt_add (RawAugGame.height_pos_of_mem_left x.property)
        (RawAugGame.height_pos_of_mem_left ha)
    | exact Nat.add_lt_add (RawAugGame.height_pos_of_mem_right ha)
        (RawAugGame.height_pos_of_mem_right y.property)
    | exact Nat.add_lt_add (RawAugGame.height_pos_of_mem_right x.property)
        (RawAugGame.height_pos_of_mem_right ha)

/-- The formal birthday `b̃(G) ∈ ℕ` of an augmented form `G`: `0` for `0 = {· | ·}`, and
otherwise `max (max_{Gᴸ} (b̃(Gᴸ) + 1)) (max_{Gᴿ} (b̃(Gᴿ) + 1))` clamped below by `1` when `G`
carries a Left or Right tombstone. -/
def formalBirthday (G : AugGame) : ℕ :=
  Quotient.liftOn G RawAugGame.formalBirthday (fun _ _ hab ↦ RawAugGame.formalBirthday_congr hab)

@[simp] theorem formalBirthday_mk (L R : Finset AugGame) (tL tR : Bool) :
    formalBirthday (mk L R tL tR) =
      max (max (L.sup fun x ↦ formalBirthday x + 1) (R.sup fun y ↦ formalBirthday y + 1))
        (if tL || tR then 1 else 0) := by
  have fold_sup : ∀ (S : Finset AugGame),
      (S.toList.map Quotient.out).foldr
        (fun x m ↦ max (RawAugGame.formalBirthday x + 1) m) 0 =
        S.sup fun x ↦ formalBirthday x + 1 := by
    intro S
    have hmem : ∀ (l : List RawAugGame),
        l.foldr (fun x m ↦ max (RawAugGame.formalBirthday x + 1) m) 0 =
          (l.map ofRaw).toFinset.sup fun x ↦ formalBirthday x + 1 := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.foldr_cons, List.map_cons, List.toFinset_cons, Finset.sup_insert, ih]
        rfl
    rw [hmem]
    congr 1
    ext z
    simp only [List.mem_toFinset, List.mem_map]
    refine ⟨?_, fun hz ↦ ⟨z.out, List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩,
      Quotient.out_eq z⟩⟩
    rintro ⟨w, hw, h2⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    have huout : ofRaw u.out = u := Quotient.out_eq u
    rw [← h2, huout]
    exact Finset.mem_toList.mp hu
  simp only [formalBirthday, mk, ofRaw, Quotient.liftOn_mk, RawAugGame.formalBirthday, fold_sup]

theorem formalBirthday_lt_of_mem_left {G x : AugGame} (hx : x ∈ G.leftOpts) :
    formalBirthday x < formalBirthday G := by
  rw [← mk_eta G] at hx ⊢
  rw [leftOpts_mk] at hx
  rw [formalBirthday_mk]
  have hle : formalBirthday x + 1 ≤ G.leftOpts.sup fun z ↦ formalBirthday z + 1 :=
    Finset.le_sup (f := fun z ↦ formalBirthday z + 1) hx
  omega

theorem formalBirthday_lt_of_mem_right {G y : AugGame} (hy : y ∈ G.rightOpts) :
    formalBirthday y < formalBirthday G := by
  rw [← mk_eta G] at hy ⊢
  rw [rightOpts_mk] at hy
  rw [formalBirthday_mk]
  have hle : formalBirthday y + 1 ≤ G.rightOpts.sup fun z ↦ formalBirthday z + 1 :=
    Finset.le_sup (f := fun z ↦ formalBirthday z + 1) hy
  omega

/-- Strong structural induction on `AugGame` along `formalBirthday`. -/
@[elab_as_elim] theorem inductionOn {motive : AugGame → Prop}
    (h : ∀ G, (∀ x ∈ G.leftOpts, motive x) → (∀ y ∈ G.rightOpts, motive y) → motive G)
    (G : AugGame) : motive G := by
  suffices ∀ n G, formalBirthday G ≤ n → motive G from this (formalBirthday G) G (le_refl _)
  intro n
  induction n with
  | zero =>
    intro G hG
    refine h G (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · have := formalBirthday_lt_of_mem_left hx; omega
    · have := formalBirthday_lt_of_mem_right hy; omega
  | succ n ih =>
    intro G hG
    refine h G (fun x hx ↦ ih x ?_) (fun y hy ↦ ih y ?_)
    · have := formalBirthday_lt_of_mem_left hx; omega
    · have := formalBirthday_lt_of_mem_right hy; omega

private def RawAugGame.encode : RawAugGame → ℕ
  | RawAugGame.mk L R tL tR =>
      Nat.pair
        (Nat.pair (Encodable.encode (L.map RawAugGame.encode))
          (Encodable.encode (R.map RawAugGame.encode)))
        (Nat.pair (Encodable.encode tL) (Encodable.encode tR))

private theorem RawAugGame.encode_injective :
    ∀ {a b : RawAugGame}, RawAugGame.encode a = RawAugGame.encode b → a = b
  | RawAugGame.mk L₁ R₁ tL₁ tR₁, RawAugGame.mk L₂ R₂ tL₂ tR₂, h => by
    simp only [RawAugGame.encode, Nat.pair_eq_pair, Encodable.encode_inj] at h
    rcases h with ⟨⟨hL, hR⟩, htL, htR⟩
    subst htL htR
    have hL' : ∀ (as bs : List RawAugGame),
        (∀ x ∈ as, RawAugGame.height x < RawAugGame.height (RawAugGame.mk L₁ R₁ tL₁ tR₁)) →
        as.map RawAugGame.encode = bs.map RawAugGame.encode → as = bs := by
      intro as
      induction as with
      | nil => intro bs _ hmap; cases bs <;> simp_all
      | cons x xs ih =>
        intro bs hlt hmap
        cases bs with
        | nil => simp at hmap
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          have hlt_x : RawAugGame.height x < RawAugGame.height (RawAugGame.mk L₁ R₁ tL₁ tR₁) :=
            hlt x (List.mem_cons_self ..)
          have hx := RawAugGame.encode_injective (a := x) (b := y) hmap.1
          rw [hx, ih ys (fun z hz ↦ hlt z (List.mem_cons_of_mem x hz)) hmap.2]
    have hR' : ∀ (as bs : List RawAugGame),
        (∀ y ∈ as, RawAugGame.height y < RawAugGame.height (RawAugGame.mk L₁ R₁ tL₁ tR₁)) →
        as.map RawAugGame.encode = bs.map RawAugGame.encode → as = bs := by
      intro as
      induction as with
      | nil => intro bs _ hmap; cases bs <;> simp_all
      | cons x xs ih =>
        intro bs hlt hmap
        cases bs with
        | nil => simp at hmap
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          have hlt_x : RawAugGame.height x < RawAugGame.height (RawAugGame.mk L₁ R₁ tL₁ tR₁) :=
            hlt x (List.mem_cons_self ..)
          have hx := RawAugGame.encode_injective (a := x) (b := y) hmap.1
          rw [hx, ih ys (fun z hz ↦ hlt z (List.mem_cons_of_mem x hz)) hmap.2]
    rw [hL' L₁ L₂ (fun x hx ↦ RawAugGame.height_pos_of_mem_left hx) hL,
      hR' R₁ R₂ (fun y hy ↦ RawAugGame.height_pos_of_mem_right hy) hR]
termination_by a => RawAugGame.height a
decreasing_by
  all_goals exact hlt_x

private instance RawAugGame.instCountable : Countable RawAugGame :=
  Function.Injective.countable (fun _ _ h ↦ RawAugGame.encode_injective h)

instance instCountable : Countable AugGame :=
  Quotient.countable

/-! ### 2. End-Likeness, Disjunctive Sum, and Conjugation -/

/-- `G` is a *Left end* (`G^L = ∅` as ordinary options). -/
def IsLeftEnd (G : AugGame) : Prop := G.leftOpts = ∅

/-- `G` is a *Right end* (`G^R = ∅` as ordinary options). -/
def IsRightEnd (G : AugGame) : Prop := G.rightOpts = ∅

/-- `G` is *Left end-like*: either `G^L = ∅` or `G` has a Left tombstone `■` (Siegel 2023). -/
def IsLeftEndLike (G : AugGame) : Prop := G.leftOpts = ∅ ∨ G.hasLeftTomb = true

/-- `G` is *Right end-like*: either `G^R = ∅` or `G` has a Right tombstone `■` (Siegel 2023). -/
def IsRightEndLike (G : AugGame) : Prop := G.rightOpts = ∅ ∨ G.hasRightTomb = true

noncomputable instance instDecidableIsLeftEnd (G : AugGame) : Decidable G.IsLeftEnd :=
  inferInstanceAs (Decidable (G.leftOpts = ∅))

noncomputable instance instDecidableIsRightEnd (G : AugGame) : Decidable G.IsRightEnd :=
  inferInstanceAs (Decidable (G.rightOpts = ∅))

noncomputable instance instDecidableIsLeftEndLike (G : AugGame) : Decidable G.IsLeftEndLike :=
  inferInstanceAs (Decidable (G.leftOpts = ∅ ∨ G.hasLeftTomb = true))

noncomputable instance instDecidableIsRightEndLike (G : AugGame) : Decidable G.IsRightEndLike :=
  inferInstanceAs (Decidable (G.rightOpts = ∅ ∨ G.hasRightTomb = true))

@[simp] theorem isLeftEnd_mk (L R : Finset AugGame) (tL tR : Bool) :
    (mk L R tL tR).IsLeftEnd ↔ L = ∅ := by
  simp [IsLeftEnd]

@[simp] theorem isRightEnd_mk (L R : Finset AugGame) (tL tR : Bool) :
    (mk L R tL tR).IsRightEnd ↔ R = ∅ := by
  simp [IsRightEnd]

@[simp] theorem isLeftEndLike_mk (L R : Finset AugGame) (tL tR : Bool) :
    (mk L R tL tR).IsLeftEndLike ↔ L = ∅ ∨ tL = true := by
  simp [IsLeftEndLike]

@[simp] theorem isRightEndLike_mk (L R : Finset AugGame) (tL tR : Bool) :
    (mk L R tL tR).IsRightEndLike ↔ R = ∅ ∨ tR = true := by
  simp [IsRightEndLike]

theorem IsLeftEnd.isLeftEndLike {G : AugGame} (h : G.IsLeftEnd) : G.IsLeftEndLike :=
  Or.inl h

theorem IsRightEnd.isRightEndLike {G : AugGame} (h : G.IsRightEnd) : G.IsRightEndLike :=
  Or.inl h

/-- The zero augmented game form `0 = {· | ·}` with no options and no tombstones. -/
noncomputable instance instZero : Zero AugGame := ⟨mk ∅ ∅ false false⟩

theorem zero_def : (0 : AugGame) = mk ∅ ∅ false false := rfl

@[simp] theorem leftOpts_zero : (0 : AugGame).leftOpts = ∅ := leftOpts_mk ∅ ∅ false false

@[simp] theorem rightOpts_zero : (0 : AugGame).rightOpts = ∅ := rightOpts_mk ∅ ∅ false false

@[simp] theorem hasLeftTomb_zero : (0 : AugGame).hasLeftTomb = false := by simp [zero_def]

@[simp] theorem hasRightTomb_zero : (0 : AugGame).hasRightTomb = false := by simp [zero_def]

@[simp] theorem formalBirthday_zero : formalBirthday 0 = 0 := by simp [zero_def]

@[simp] theorem isLeftEnd_zero : (0 : AugGame).IsLeftEnd := leftOpts_zero

@[simp] theorem isRightEnd_zero : (0 : AugGame).IsRightEnd := rightOpts_zero

@[simp] theorem isLeftEndLike_zero : (0 : AugGame).IsLeftEndLike := Or.inl leftOpts_zero

@[simp] theorem isRightEndLike_zero : (0 : AugGame).IsRightEndLike := Or.inl rightOpts_zero

/-- Disjunctive sum `G + H` of augmented game forms (Siegel 2023, Definition 5.3):
ordinary options are `{G^L + H, G + H^L | G^R + H, G + H^R}` and `G + H` carries a Left (resp.
Right) tombstone iff at least one summand does and both summands are Left (resp. Right) end-like. -/
noncomputable def add (G H : AugGame) : AugGame :=
  mk
    (G.leftOpts.attach.image (fun ⟨x, hx⟩ ↦
      have : formalBirthday x + formalBirthday H < formalBirthday G + formalBirthday H :=
        Nat.add_lt_add_right (formalBirthday_lt_of_mem_left hx) _
      add x H) ∪
     H.leftOpts.attach.image (fun ⟨x, hx⟩ ↦
      have : formalBirthday G + formalBirthday x < formalBirthday G + formalBirthday H :=
        Nat.add_lt_add_left (formalBirthday_lt_of_mem_left hx) _
      add G x))
    (G.rightOpts.attach.image (fun ⟨y, hy⟩ ↦
      have : formalBirthday y + formalBirthday H < formalBirthday G + formalBirthday H :=
        Nat.add_lt_add_right (formalBirthday_lt_of_mem_right hy) _
      add y H) ∪
     H.rightOpts.attach.image (fun ⟨y, hy⟩ ↦
      have : formalBirthday G + formalBirthday y < formalBirthday G + formalBirthday H :=
        Nat.add_lt_add_left (formalBirthday_lt_of_mem_right hy) _
      add G y))
    ((G.hasLeftTomb || H.hasLeftTomb) && decide G.IsLeftEndLike && decide H.IsLeftEndLike)
    ((G.hasRightTomb || H.hasRightTomb) && decide G.IsRightEndLike && decide H.IsRightEndLike)
termination_by formalBirthday G + formalBirthday H

noncomputable instance instAdd : Add AugGame := ⟨add⟩

theorem add_def (G H : AugGame) : G + H = add G H := rfl

@[simp] theorem leftOpts_add (G H : AugGame) :
    (G + H).leftOpts = G.leftOpts.image (· + H) ∪ H.leftOpts.image (G + ·) := by
  change (add G H).leftOpts = _
  rw [add.eq_def, leftOpts_mk]
  ext z
  simp [add_def]

@[simp] theorem rightOpts_add (G H : AugGame) :
    (G + H).rightOpts = G.rightOpts.image (· + H) ∪ H.rightOpts.image (G + ·) := by
  change (add G H).rightOpts = _
  rw [add.eq_def, rightOpts_mk]
  ext z
  simp [add_def]

@[simp] theorem hasLeftTomb_add (G H : AugGame) :
    (G + H).hasLeftTomb =
      ((G.hasLeftTomb || H.hasLeftTomb) &&
        decide G.IsLeftEndLike && decide H.IsLeftEndLike) := by
  change (add G H).hasLeftTomb = _
  rw [add.eq_def, hasLeftTomb_mk]

@[simp] theorem hasRightTomb_add (G H : AugGame) :
    (G + H).hasRightTomb =
      ((G.hasRightTomb || H.hasRightTomb) &&
        decide G.IsRightEndLike && decide H.IsRightEndLike) := by
  change (add G H).hasRightTomb = _
  rw [add.eq_def, hasRightTomb_mk]

@[simp] theorem isLeftEndLike_add {G H : AugGame} :
    (G + H).IsLeftEndLike ↔ G.IsLeftEndLike ∧ H.IsLeftEndLike := by
  cases G.hasLeftTomb <;> cases H.hasLeftTomb <;>
    by_cases hGL : G.leftOpts = ∅ <;> by_cases hHL : H.leftOpts = ∅ <;>
    simp [IsLeftEndLike, hGL, hHL] <;> tauto

@[simp] theorem isRightEndLike_add {G H : AugGame} :
    (G + H).IsRightEndLike ↔ G.IsRightEndLike ∧ H.IsRightEndLike := by
  cases G.hasRightTomb <;> cases H.hasRightTomb <;>
    by_cases hGR : G.rightOpts = ∅ <;> by_cases hHR : H.rightOpts = ∅ <;>
    simp [IsRightEndLike, hGR, hHR] <;> tauto

theorem add_zero_aug (G : AugGame) : G + 0 = G := by
  induction G using inductionOn with
  | h G ihL ihR =>
    ext z
    · simp only [leftOpts_add, leftOpts_zero, Finset.image_empty, Finset.union_empty,
        Finset.mem_image]
      refine ⟨?_, fun hz ↦ ⟨z, hz, ihL z hz⟩⟩
      rintro ⟨x, hx, rfl⟩
      rwa [ihL x hx]
    · simp only [rightOpts_add, rightOpts_zero, Finset.image_empty, Finset.union_empty,
        Finset.mem_image]
      refine ⟨?_, fun hz ↦ ⟨z, hz, ihR z hz⟩⟩
      rintro ⟨y, hy, rfl⟩
      rwa [ihR y hy]
    · by_cases hG : G.leftOpts = ∅ <;> cases h : G.hasLeftTomb <;> simp [IsLeftEndLike, hG, h]
    · by_cases hG : G.rightOpts = ∅ <;> cases h : G.hasRightTomb <;> simp [IsRightEndLike, hG, h]

theorem add_comm_aug (G H : AugGame) : G + H = H + G := by
  suffices ∀ n G H, formalBirthday G + formalBirthday H ≤ n → G + H = H + G from
    this _ G H (le_refl _)
  intro n
  induction n with
  | zero =>
    intro G H hGH
    ext z
    · simp only [leftOpts_add, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨x, hx, _⟩ | ⟨x, hx, _⟩) <;>
          [have := formalBirthday_lt_of_mem_left hx; have := formalBirthday_lt_of_mem_left hx] <;>
          omega
      · rintro (⟨x, hx, _⟩ | ⟨x, hx, _⟩) <;>
          [have := formalBirthday_lt_of_mem_left hx; have := formalBirthday_lt_of_mem_left hx] <;>
          omega
    · simp only [rightOpts_add, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨y, hy, _⟩ | ⟨y, hy, _⟩) <;>
          [have := formalBirthday_lt_of_mem_right hy; have := formalBirthday_lt_of_mem_right hy] <;>
          omega
      · rintro (⟨y, hy, _⟩ | ⟨y, hy, _⟩) <;>
          [have := formalBirthday_lt_of_mem_right hy; have := formalBirthday_lt_of_mem_right hy] <;>
          omega
    · simp only [hasLeftTomb_add]; cases G.hasLeftTomb <;> cases H.hasLeftTomb <;>
        cases decide G.IsLeftEndLike <;> cases decide H.IsLeftEndLike <;> rfl
    · simp only [hasRightTomb_add]; cases G.hasRightTomb <;> cases H.hasRightTomb <;>
        cases decide G.IsRightEndLike <;> cases decide H.IsRightEndLike <;> rfl
  | succ n ih =>
    intro G H hGH
    ext z
    · simp only [leftOpts_add, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · right; refine ⟨x, hx, ih H x ?_⟩
          have := formalBirthday_lt_of_mem_left hx; omega
        · left; refine ⟨x, hx, ih x G ?_⟩
          have := formalBirthday_lt_of_mem_left hx; omega
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · right; refine ⟨x, hx, ih G x ?_⟩
          have := formalBirthday_lt_of_mem_left hx; omega
        · left; refine ⟨x, hx, ih x H ?_⟩
          have := formalBirthday_lt_of_mem_left hx; omega
    · simp only [rightOpts_add, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        · right; refine ⟨y, hy, ih H y ?_⟩
          have := formalBirthday_lt_of_mem_right hy; omega
        · left; refine ⟨y, hy, ih y G ?_⟩
          have := formalBirthday_lt_of_mem_right hy; omega
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        · right; refine ⟨y, hy, ih G y ?_⟩
          have := formalBirthday_lt_of_mem_right hy; omega
        · left; refine ⟨y, hy, ih y H ?_⟩
          have := formalBirthday_lt_of_mem_right hy; omega
    · simp only [hasLeftTomb_add]; cases G.hasLeftTomb <;> cases H.hasLeftTomb <;>
        cases decide G.IsLeftEndLike <;> cases decide H.IsLeftEndLike <;> rfl
    · simp only [hasRightTomb_add]; cases G.hasRightTomb <;> cases H.hasRightTomb <;>
        cases decide G.IsRightEndLike <;> cases decide H.IsRightEndLike <;> rfl

theorem add_assoc_aug (G H K : AugGame) : G + H + K = G + (H + K) := by
  suffices ∀ n G H K,
      formalBirthday G + formalBirthday H + formalBirthday K ≤ n → G + H + K = G + (H + K) from
    this _ G H K (le_refl _)
  intro n
  induction n with
  | zero =>
    intro G H K hGHK
    ext z
    · simp only [leftOpts_add, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨_, (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩), rfl⟩ | ⟨x, hx, rfl⟩) <;>
          [have := formalBirthday_lt_of_mem_left hx;
           have := formalBirthday_lt_of_mem_left hx;
           have := formalBirthday_lt_of_mem_left hx] <;> omega
      · rintro (⟨x, hx, rfl⟩ | ⟨_, (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩), rfl⟩) <;>
          [have := formalBirthday_lt_of_mem_left hx;
           have := formalBirthday_lt_of_mem_left hx;
           have := formalBirthday_lt_of_mem_left hx] <;> omega
    · simp only [rightOpts_add, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨_, (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩), rfl⟩ | ⟨y, hy, rfl⟩) <;>
          [have := formalBirthday_lt_of_mem_right hy;
           have := formalBirthday_lt_of_mem_right hy;
           have := formalBirthday_lt_of_mem_right hy] <;> omega
      · rintro (⟨y, hy, rfl⟩ | ⟨_, (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩), rfl⟩) <;>
          [have := formalBirthday_lt_of_mem_right hy;
           have := formalBirthday_lt_of_mem_right hy;
           have := formalBirthday_lt_of_mem_right hy] <;> omega
    · have h1 : decide (G + H).IsLeftEndLike =
          (decide G.IsLeftEndLike && decide H.IsLeftEndLike) := by
        cases hG : decide G.IsLeftEndLike <;> cases hH : decide H.IsLeftEndLike <;>
          simp_all [isLeftEndLike_add]
      have h2 : decide (H + K).IsLeftEndLike =
          (decide H.IsLeftEndLike && decide K.IsLeftEndLike) := by
        cases hH : decide H.IsLeftEndLike <;> cases hK : decide K.IsLeftEndLike <;>
          simp_all [isLeftEndLike_add]
      simp only [hasLeftTomb_add, h1, h2]
      cases G.hasLeftTomb <;> cases H.hasLeftTomb <;> cases K.hasLeftTomb <;>
        cases decide G.IsLeftEndLike <;> cases decide H.IsLeftEndLike <;>
        cases decide K.IsLeftEndLike <;> rfl
    · have h1 : decide (G + H).IsRightEndLike =
          (decide G.IsRightEndLike && decide H.IsRightEndLike) := by
        cases hG : decide G.IsRightEndLike <;> cases hH : decide H.IsRightEndLike <;>
          simp_all [isRightEndLike_add]
      have h2 : decide (H + K).IsRightEndLike =
          (decide H.IsRightEndLike && decide K.IsRightEndLike) := by
        cases hH : decide H.IsRightEndLike <;> cases hK : decide K.IsRightEndLike <;>
          simp_all [isRightEndLike_add]
      simp only [hasRightTomb_add, h1, h2]
      cases G.hasRightTomb <;> cases H.hasRightTomb <;> cases K.hasRightTomb <;>
        cases decide G.IsRightEndLike <;> cases decide H.IsRightEndLike <;>
        cases decide K.IsRightEndLike <;> rfl
  | succ n ih =>
    intro G H K hGHK
    ext z
    · simp only [leftOpts_add, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨_, (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩), rfl⟩ | ⟨x, hx, rfl⟩)
        · left; refine ⟨x, hx, (ih x H K ?_).symm⟩
          have := formalBirthday_lt_of_mem_left hx; omega
        · right; refine ⟨x + K, Or.inl ⟨x, hx, rfl⟩, (ih G x K ?_).symm⟩
          have := formalBirthday_lt_of_mem_left hx; omega
        · right; refine ⟨H + x, Or.inr ⟨x, hx, rfl⟩, (ih G H x ?_).symm⟩
          have := formalBirthday_lt_of_mem_left hx; omega
      · rintro (⟨x, hx, rfl⟩ | ⟨_, (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩), rfl⟩)
        · left; refine ⟨x + H, Or.inl ⟨x, hx, rfl⟩, ih x H K ?_⟩
          have := formalBirthday_lt_of_mem_left hx; omega
        · left; refine ⟨G + x, Or.inr ⟨x, hx, rfl⟩, ih G x K ?_⟩
          have := formalBirthday_lt_of_mem_left hx; omega
        · right; refine ⟨x, hx, ih G H x ?_⟩
          have := formalBirthday_lt_of_mem_left hx; omega
    · simp only [rightOpts_add, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨_, (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩), rfl⟩ | ⟨y, hy, rfl⟩)
        · left; refine ⟨y, hy, (ih y H K ?_).symm⟩
          have := formalBirthday_lt_of_mem_right hy; omega
        · right; refine ⟨y + K, Or.inl ⟨y, hy, rfl⟩, (ih G y K ?_).symm⟩
          have := formalBirthday_lt_of_mem_right hy; omega
        · right; refine ⟨H + y, Or.inr ⟨y, hy, rfl⟩, (ih G H y ?_).symm⟩
          have := formalBirthday_lt_of_mem_right hy; omega
      · rintro (⟨y, hy, rfl⟩ | ⟨_, (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩), rfl⟩)
        · left; refine ⟨y + H, Or.inl ⟨y, hy, rfl⟩, ih y H K ?_⟩
          have := formalBirthday_lt_of_mem_right hy; omega
        · left; refine ⟨G + y, Or.inr ⟨y, hy, rfl⟩, ih G y K ?_⟩
          have := formalBirthday_lt_of_mem_right hy; omega
        · right; refine ⟨y, hy, ih G H y ?_⟩
          have := formalBirthday_lt_of_mem_right hy; omega
    · have h1 : decide (G + H).IsLeftEndLike =
          (decide G.IsLeftEndLike && decide H.IsLeftEndLike) := by
        cases hG : decide G.IsLeftEndLike <;> cases hH : decide H.IsLeftEndLike <;>
          simp_all [isLeftEndLike_add]
      have h2 : decide (H + K).IsLeftEndLike =
          (decide H.IsLeftEndLike && decide K.IsLeftEndLike) := by
        cases hH : decide H.IsLeftEndLike <;> cases hK : decide K.IsLeftEndLike <;>
          simp_all [isLeftEndLike_add]
      simp only [hasLeftTomb_add, h1, h2]
      cases G.hasLeftTomb <;> cases H.hasLeftTomb <;> cases K.hasLeftTomb <;>
        cases decide G.IsLeftEndLike <;> cases decide H.IsLeftEndLike <;>
        cases decide K.IsLeftEndLike <;> rfl
    · have h1 : decide (G + H).IsRightEndLike =
          (decide G.IsRightEndLike && decide H.IsRightEndLike) := by
        cases hG : decide G.IsRightEndLike <;> cases hH : decide H.IsRightEndLike <;>
          simp_all [isRightEndLike_add]
      have h2 : decide (H + K).IsRightEndLike =
          (decide H.IsRightEndLike && decide K.IsRightEndLike) := by
        cases hH : decide H.IsRightEndLike <;> cases hK : decide K.IsRightEndLike <;>
          simp_all [isRightEndLike_add]
      simp only [hasRightTomb_add, h1, h2]
      cases G.hasRightTomb <;> cases H.hasRightTomb <;> cases K.hasRightTomb <;>
        cases decide G.IsRightEndLike <;> cases decide H.IsRightEndLike <;>
        cases decide K.IsRightEndLike <;> rfl

noncomputable instance instAddCommMonoid : AddCommMonoid AugGame where
  add_assoc := add_assoc_aug
  zero_add G := (add_comm_aug 0 G).trans (add_zero_aug G)
  add_zero := add_zero_aug
  add_comm := add_comm_aug
  nsmul := nsmulRec

/-- Role-swapping conjugation `Ḡ` of an augmented game form (interchanging Left and Right options
and Left and Right tombstone flags recursively). -/
noncomputable def conj (G : AugGame) : AugGame :=
  mk
    (G.rightOpts.attach.image fun ⟨y, hy⟩ ↦
      have : formalBirthday y < formalBirthday G := formalBirthday_lt_of_mem_right hy
      conj y)
    (G.leftOpts.attach.image fun ⟨x, hx⟩ ↦
      have : formalBirthday x < formalBirthday G := formalBirthday_lt_of_mem_left hx
      conj x)
    G.hasRightTomb
    G.hasLeftTomb
termination_by formalBirthday G

@[simp] theorem leftOpts_conj (G : AugGame) : (conj G).leftOpts = G.rightOpts.image conj := by
  rw [conj.eq_def, leftOpts_mk]; ext z; simp

@[simp] theorem rightOpts_conj (G : AugGame) : (conj G).rightOpts = G.leftOpts.image conj := by
  rw [conj.eq_def, rightOpts_mk]; ext z; simp

@[simp] theorem hasLeftTomb_conj (G : AugGame) : (conj G).hasLeftTomb = G.hasRightTomb := by
  rw [conj.eq_def, hasLeftTomb_mk]

@[simp] theorem hasRightTomb_conj (G : AugGame) : (conj G).hasRightTomb = G.hasLeftTomb := by
  rw [conj.eq_def, hasRightTomb_mk]

@[simp] theorem conj_mk (L R : Finset AugGame) (tL tR : Bool) :
    conj (mk L R tL tR) = mk (R.image conj) (L.image conj) tR tL := by
  ext <;> simp

@[simp] theorem conj_zero : conj 0 = 0 := by simp [zero_def]

@[simp] theorem conj_conj (G : AugGame) : conj (conj G) = G := by
  induction G using inductionOn with
  | h G ihL ihR =>
    ext z
    · simp only [leftOpts_conj, rightOpts_conj, Finset.mem_image]
      refine ⟨?_, fun hz ↦ ⟨conj z, ⟨z, hz, rfl⟩, ihL z hz⟩⟩
      rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [ihL x hx]
    · simp only [rightOpts_conj, leftOpts_conj, Finset.mem_image]
      refine ⟨?_, fun hz ↦ ⟨conj z, ⟨z, hz, rfl⟩, ihR z hz⟩⟩
      rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [ihR y hy]
    · simp
    · simp

@[simp] theorem formalBirthday_conj (G : AugGame) : formalBirthday (conj G) = formalBirthday G := by
  induction G using inductionOn with
  | h G ihL ihR =>
    conv_lhs => rw [← mk_eta (conj G)]
    conv_rhs => rw [← mk_eta G]
    simp only [formalBirthday_mk, leftOpts_conj, rightOpts_conj, hasLeftTomb_conj,
      hasRightTomb_conj, Finset.sup_image, Function.comp_def, Bool.or_comm]
    have hL : (G.leftOpts.sup fun x ↦ formalBirthday (conj x) + 1) =
        G.leftOpts.sup fun x ↦ formalBirthday x + 1 :=
      Finset.sup_congr rfl fun x hx ↦ by rw [ihL x hx]
    have hR : (G.rightOpts.sup fun y ↦ formalBirthday (conj y) + 1) =
        G.rightOpts.sup fun y ↦ formalBirthday y + 1 :=
      Finset.sup_congr rfl fun y hy ↦ by rw [ihR y hy]
    rw [hL, hR, max_comm (G.rightOpts.sup _) (G.leftOpts.sup _)]

@[simp] theorem isLeftEnd_conj {G : AugGame} : (conj G).IsLeftEnd ↔ G.IsRightEnd := by
  simp [IsLeftEnd, IsRightEnd]

@[simp] theorem isRightEnd_conj {G : AugGame} : (conj G).IsRightEnd ↔ G.IsLeftEnd := by
  simp [IsLeftEnd, IsRightEnd]

@[simp] theorem isLeftEndLike_conj {G : AugGame} :
    (conj G).IsLeftEndLike ↔ G.IsRightEndLike := by
  simp [IsLeftEndLike, IsRightEndLike]

@[simp] theorem isRightEndLike_conj {G : AugGame} :
    (conj G).IsRightEndLike ↔ G.IsLeftEndLike := by
  simp [IsLeftEndLike, IsRightEndLike]

theorem conj_add (G H : AugGame) : conj (G + H) = conj G + conj H := by
  suffices ∀ n G H, formalBirthday G + formalBirthday H ≤ n → conj (G + H) = conj G + conj H from
    this _ G H (le_refl _)
  intro n
  induction n with
  | zero =>
    intro G H hGH
    ext z
    · simp only [leftOpts_conj, rightOpts_add, leftOpts_add, Finset.image_union,
        Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨_, ⟨y, hy, rfl⟩, _⟩ | ⟨_, ⟨y, hy, rfl⟩, _⟩) <;>
          [have := formalBirthday_lt_of_mem_right hy; have := formalBirthday_lt_of_mem_right hy] <;>
          omega
      · rintro (⟨_, ⟨y, hy, rfl⟩, _⟩ | ⟨_, ⟨y, hy, rfl⟩, _⟩) <;>
          [have := formalBirthday_lt_of_mem_right hy; have := formalBirthday_lt_of_mem_right hy] <;>
          omega
    · simp only [rightOpts_conj, leftOpts_add, rightOpts_add, Finset.image_union,
        Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨_, ⟨x, hx, rfl⟩, _⟩ | ⟨_, ⟨x, hx, rfl⟩, _⟩) <;>
          [have := formalBirthday_lt_of_mem_left hx; have := formalBirthday_lt_of_mem_left hx] <;>
          omega
      · rintro (⟨_, ⟨x, hx, rfl⟩, _⟩ | ⟨_, ⟨x, hx, rfl⟩, _⟩) <;>
          [have := formalBirthday_lt_of_mem_left hx; have := formalBirthday_lt_of_mem_left hx] <;>
          omega
    · have hG : decide G.IsRightEndLike = decide (conj G).IsLeftEndLike := by
        cases h : decide G.IsRightEndLike <;> simp_all
      have hH : decide H.IsRightEndLike = decide (conj H).IsLeftEndLike := by
        cases h : decide H.IsRightEndLike <;> simp_all
      simp [hG, hH]
    · have hG : decide G.IsLeftEndLike = decide (conj G).IsRightEndLike := by
        cases h : decide G.IsLeftEndLike <;> simp_all
      have hH : decide H.IsLeftEndLike = decide (conj H).IsRightEndLike := by
        cases h : decide H.IsLeftEndLike <;> simp_all
      simp [hG, hH]
  | succ n ih =>
    intro G H hGH
    ext z
    · simp only [leftOpts_conj, rightOpts_add, leftOpts_add, Finset.image_union,
        Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨_, ⟨y, hy, rfl⟩, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
        · left; refine ⟨conj y, ⟨y, hy, rfl⟩, (ih y H ?_).symm⟩
          have := formalBirthday_lt_of_mem_right hy; omega
        · right; refine ⟨conj y, ⟨y, hy, rfl⟩, (ih G y ?_).symm⟩
          have := formalBirthday_lt_of_mem_right hy; omega
      · rintro (⟨_, ⟨y, hy, rfl⟩, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
        · left; refine ⟨y + H, ⟨y, hy, rfl⟩, ih y H ?_⟩
          have := formalBirthday_lt_of_mem_right hy; omega
        · right; refine ⟨G + y, ⟨y, hy, rfl⟩, ih G y ?_⟩
          have := formalBirthday_lt_of_mem_right hy; omega
    · simp only [rightOpts_conj, leftOpts_add, rightOpts_add, Finset.image_union,
        Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
        · left; refine ⟨conj x, ⟨x, hx, rfl⟩, (ih x H ?_).symm⟩
          have := formalBirthday_lt_of_mem_left hx; omega
        · right; refine ⟨conj x, ⟨x, hx, rfl⟩, (ih G x ?_).symm⟩
          have := formalBirthday_lt_of_mem_left hx; omega
      · rintro (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
        · left; refine ⟨x + H, ⟨x, hx, rfl⟩, ih x H ?_⟩
          have := formalBirthday_lt_of_mem_left hx; omega
        · right; refine ⟨G + x, ⟨x, hx, rfl⟩, ih G x ?_⟩
          have := formalBirthday_lt_of_mem_left hx; omega
    · have hG : decide G.IsRightEndLike = decide (conj G).IsLeftEndLike := by
        cases h : decide G.IsRightEndLike <;> simp_all
      have hH : decide H.IsRightEndLike = decide (conj H).IsLeftEndLike := by
        cases h : decide H.IsRightEndLike <;> simp_all
      simp [hG, hH]
    · have hG : decide G.IsLeftEndLike = decide (conj G).IsRightEndLike := by
        cases h : decide G.IsLeftEndLike <;> simp_all
      have hH : decide H.IsLeftEndLike = decide (conj H).IsRightEndLike := by
        cases h : decide H.IsLeftEndLike <;> simp_all
      simp [hG, hH]

/-- Canonical form `1 = {0 | ·}`. -/
@[expose] noncomputable def one : AugGame := mk {0} ∅ false false

/-- Canonical form `1̄ = {· | 0}`. -/
@[expose] noncomputable def minusOne : AugGame := mk ∅ {0} false false

/-- Canonical form `* = {0 | 0}`. -/
@[expose] noncomputable def star : AugGame := mk {0} {0} false false

theorem one_def : one = mk {0} ∅ false false := rfl

theorem minusOne_def : minusOne = mk ∅ {0} false false := rfl

theorem star_def : star = mk {0} {0} false false := rfl

@[simp] theorem leftOpts_one : one.leftOpts = {0} := by simp [one]

@[simp] theorem rightOpts_one : one.rightOpts = ∅ := by simp [one]

@[simp] theorem hasLeftTomb_one : one.hasLeftTomb = false := by simp [one]

@[simp] theorem hasRightTomb_one : one.hasRightTomb = false := by simp [one]

@[simp] theorem leftOpts_minusOne : minusOne.leftOpts = ∅ := by simp [minusOne]

@[simp] theorem rightOpts_minusOne : minusOne.rightOpts = {0} := by simp [minusOne]

@[simp] theorem hasLeftTomb_minusOne : minusOne.hasLeftTomb = false := by simp [minusOne]

@[simp] theorem hasRightTomb_minusOne : minusOne.hasRightTomb = false := by simp [minusOne]

@[simp] theorem leftOpts_star : star.leftOpts = {0} := by simp [star]

@[simp] theorem rightOpts_star : star.rightOpts = {0} := by simp [star]

@[simp] theorem hasLeftTomb_star : star.hasLeftTomb = false := by simp [star]

@[simp] theorem hasRightTomb_star : star.hasRightTomb = false := by simp [star]

@[simp] theorem conj_one : conj one = minusOne := by simp [one, minusOne]

@[simp] theorem conj_minusOne : conj minusOne = one := by simp [one, minusOne]

@[simp] theorem conj_star : conj star = star := by simp [star]

end AugGame

/-! ### 3. Misère Outcomes and Recursive Play Evaluation -/

/-- The four-element combinatorial game outcome class poset `{L, N, P, R}`, ordered by Left
preference (`R < N < L`, `R < P < L`, with `N` and `P` incomparable). -/
inductive MisereOutcome : Type
  | L : MisereOutcome
  | N : MisereOutcome
  | P : MisereOutcome
  | R : MisereOutcome
  deriving DecidableEq, Repr

namespace MisereOutcome

/-- Partial order on `MisereOutcome` ordered by Left preference (`R ≤ N, P ≤ L`). -/
def le : MisereOutcome → MisereOutcome → Prop
  | R, _ => True
  | _, L => True
  | N, N => True
  | P, P => True
  | _, _ => False

instance instLE : LE MisereOutcome := ⟨le⟩

instance instDecidableLE (a b : MisereOutcome) : Decidable (a ≤ b) :=
  match a, b with
  | .R, _ => isTrue (by simp [LE.le, le])
  | a, .L => isTrue (by cases a <;> simp [LE.le, le])
  | .N, .N => isTrue (by simp [LE.le, le])
  | .P, .P => isTrue (by simp [LE.le, le])
  | .L, .N | .L, .P | .L, .R
  | .N, .P | .N, .R
  | .P, .N | .P, .R => isFalse (by intro h; simp [LE.le, le] at h)

instance instPartialOrder : PartialOrder MisereOutcome where
  le := le
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all [le]
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all [le]

/-- Role-swapping involution on `MisereOutcome` interchanging `L` and `R` while fixing `N` and
`P`. -/
def conj : MisereOutcome → MisereOutcome
  | L => R
  | N => N
  | P => P
  | R => L

@[simp] theorem conj_conj (o : MisereOutcome) : conj (conj o) = o := by cases o <;> rfl

theorem conj_le_conj_iff {a b : MisereOutcome} : conj a ≤ conj b ↔ b ≤ a := by
  cases a <;> cases b <;> simp [conj, LE.le, le]

end MisereOutcome

namespace AugGame

mutual
/-- Left wins `G` moving first under misère play (either `G` is Left end-like or Left has an
option `Gᴸ` from which Right loses moving first). -/
def winsLeft (G : AugGame) : Prop :=
  G.IsLeftEndLike ∨ ∃ x : {x // x ∈ G.leftOpts}, ¬ winsRight x.val
termination_by formalBirthday G
decreasing_by
  exact formalBirthday_lt_of_mem_left x.property

/-- Right wins `G` moving first under misère play (either `G` is Right end-like or Right has an
option `Gᴿ` from which Left loses moving first). -/
def winsRight (G : AugGame) : Prop :=
  G.IsRightEndLike ∨ ∃ y : {y // y ∈ G.rightOpts}, ¬ winsLeft y.val
termination_by formalBirthday G
decreasing_by
  exact formalBirthday_lt_of_mem_right y.property
end

theorem winsLeft_iff {G : AugGame} :
    G.winsLeft ↔ G.IsLeftEndLike ∨ ∃ x ∈ G.leftOpts, ¬ x.winsRight := by
  rw [winsLeft]
  simp

theorem winsRight_iff {G : AugGame} :
    G.winsRight ↔ G.IsRightEndLike ∨ ∃ y ∈ G.rightOpts, ¬ y.winsLeft := by
  rw [winsRight]
  simp

@[simp] theorem winsLeft_zero : (0 : AugGame).winsLeft := by
  rw [winsLeft_iff]; exact Or.inl isLeftEndLike_zero

@[simp] theorem winsRight_zero : (0 : AugGame).winsRight := by
  rw [winsRight_iff]; exact Or.inl isRightEndLike_zero

private theorem wins_conj_iff_both (G : AugGame) :
    ((conj G).winsLeft ↔ G.winsRight) ∧ ((conj G).winsRight ↔ G.winsLeft) := by
  induction G using inductionOn with
  | h G ihL ihR =>
    refine ⟨?_, ?_⟩
    · rw [winsLeft_iff, winsRight_iff, isLeftEndLike_conj, leftOpts_conj]
      simp only [Finset.mem_image]
      constructor
      · rintro (hE | ⟨_, ⟨y, hy, rfl⟩, hwin⟩)
        · exact Or.inl hE
        · right; exact ⟨y, hy, fun hL ↦ hwin ((ihR y hy).2.mpr hL)⟩
      · rintro (hE | ⟨y, hy, hwin⟩)
        · exact Or.inl hE
        · right; exact ⟨conj y, ⟨y, hy, rfl⟩, fun hR ↦ hwin ((ihR y hy).2.mp hR)⟩
    · rw [winsRight_iff, winsLeft_iff, isRightEndLike_conj, rightOpts_conj]
      simp only [Finset.mem_image]
      constructor
      · rintro (hE | ⟨_, ⟨x, hx, rfl⟩, hwin⟩)
        · exact Or.inl hE
        · right; exact ⟨x, hx, fun hR ↦ hwin ((ihL x hx).1.mpr hR)⟩
      · rintro (hE | ⟨x, hx, hwin⟩)
        · exact Or.inl hE
        · right; exact ⟨conj x, ⟨x, hx, rfl⟩, fun hL ↦ hwin ((ihL x hx).1.mp hL)⟩

theorem winsLeft_conj_iff (G : AugGame) : (conj G).winsLeft ↔ G.winsRight :=
  (wins_conj_iff_both G).1

theorem winsRight_conj_iff (G : AugGame) : (conj G).winsRight ↔ G.winsLeft :=
  (wins_conj_iff_both G).2

/-- Left-first misère outcome `o^L(G) ∈ {L, R}` (`L` if Left wins moving first, `R` otherwise). -/
noncomputable def outcomeL (G : AugGame) : MisereOutcome :=
  by classical exact if G.winsLeft then MisereOutcome.L else MisereOutcome.R

/-- Right-first misère outcome `o^R(G) ∈ {L, R}` (`L` if Right loses moving first, `R` if Right
wins moving first). -/
noncomputable def outcomeR (G : AugGame) : MisereOutcome :=
  by classical exact if G.winsRight then MisereOutcome.R else MisereOutcome.L

/-- Full misère outcome class `o(G) ∈ {L, N, P, R}` combining Left-first and Right-first play. -/
noncomputable def outcome (G : AugGame) : MisereOutcome :=
  by classical
  exact if G.winsLeft then
    if G.winsRight then MisereOutcome.N else MisereOutcome.L
  else
    if G.winsRight then MisereOutcome.R else MisereOutcome.P

@[simp] theorem outcomeL_eq_L_iff {G : AugGame} :
    G.outcomeL = MisereOutcome.L ↔ G.winsLeft := by
  classical simp [outcomeL]

@[simp] theorem outcomeL_eq_R_iff {G : AugGame} :
    G.outcomeL = MisereOutcome.R ↔ ¬ G.winsLeft := by
  classical simp [outcomeL]

@[simp] theorem outcomeR_eq_R_iff {G : AugGame} :
    G.outcomeR = MisereOutcome.R ↔ G.winsRight := by
  classical simp [outcomeR]

@[simp] theorem outcomeR_eq_L_iff {G : AugGame} :
    G.outcomeR = MisereOutcome.L ↔ ¬ G.winsRight := by
  classical simp [outcomeR]

theorem outcomeL_le_outcomeL_iff {G H : AugGame} :
    G.outcomeL ≤ H.outcomeL ↔ (G.winsLeft → H.winsLeft) := by
  classical
  simp only [outcomeL]
  by_cases hG : G.winsLeft <;> by_cases hH : H.winsLeft <;> simp [hG, hH, LE.le, MisereOutcome.le]

theorem outcomeR_le_outcomeR_iff {G H : AugGame} :
    G.outcomeR ≤ H.outcomeR ↔ (H.winsRight → G.winsRight) := by
  classical
  simp only [outcomeR]
  by_cases hG : G.winsRight <;> by_cases hH : H.winsRight <;> simp [hG, hH, LE.le, MisereOutcome.le]

theorem outcome_le_outcome_iff {G H : AugGame} :
    G.outcome ≤ H.outcome ↔ G.outcomeL ≤ H.outcomeL ∧ G.outcomeR ≤ H.outcomeR := by
  classical
  simp only [outcome, outcomeL, outcomeR]
  by_cases hGL : G.winsLeft <;> by_cases hGR : G.winsRight <;>
    by_cases hHL : H.winsLeft <;> by_cases hHR : H.winsRight <;>
    simp [hGL, hGR, hHL, hHR, LE.le, MisereOutcome.le]

@[simp] theorem outcomeL_conj (G : AugGame) :
    (conj G).outcomeL = MisereOutcome.conj G.outcomeR := by
  classical
  simp only [outcomeL, outcomeR, winsLeft_conj_iff]
  split_ifs <;> rfl

@[simp] theorem outcomeR_conj (G : AugGame) :
    (conj G).outcomeR = MisereOutcome.conj G.outcomeL := by
  classical
  simp only [outcomeL, outcomeR, winsRight_conj_iff]
  split_ifs <;> rfl

@[simp] theorem outcome_conj (G : AugGame) :
    (conj G).outcome = MisereOutcome.conj G.outcome := by
  classical
  simp only [outcome, winsLeft_conj_iff, winsRight_conj_iff]
  split_ifs <;> rfl

@[simp] theorem outcome_zero : (0 : AugGame).outcome = MisereOutcome.N := by
  classical simp [outcome]

/-! ### 4. Plain Short Games and `SetTheory.PGame` Bridge -/

/-- A form `G : AugGame` is *plain* (`G ∈ ℳ`) if neither `G` nor any of its subpositions carries a
Left or Right tombstone. -/
def IsPlain (G : AugGame) : Prop :=
  G.hasLeftTomb = false ∧ G.hasRightTomb = false ∧
    (∀ x ∈ G.leftOpts, IsPlain x) ∧ (∀ y ∈ G.rightOpts, IsPlain y)
termination_by formalBirthday G
decreasing_by
  all_goals first
    | exact formalBirthday_lt_of_mem_left ‹_›
    | exact formalBirthday_lt_of_mem_right ‹_›

theorem isPlain_iff {G : AugGame} :
    G.IsPlain ↔
      G.hasLeftTomb = false ∧ G.hasRightTomb = false ∧
        (∀ x ∈ G.leftOpts, x.IsPlain) ∧ (∀ y ∈ G.rightOpts, y.IsPlain) := by
  rw [IsPlain]

@[simp] theorem isPlain_mk_iff {L R : Finset AugGame} {tL tR : Bool} :
    (mk L R tL tR).IsPlain ↔
      tL = false ∧ tR = false ∧ (∀ x ∈ L, x.IsPlain) ∧ (∀ y ∈ R, y.IsPlain) := by
  rw [isPlain_iff]; simp

@[simp] theorem isPlain_zero : (0 : AugGame).IsPlain := by
  rw [isPlain_iff]; simp

theorem IsPlain.add {G H : AugGame} (hG : G.IsPlain) (hH : H.IsPlain) : (G + H).IsPlain := by
  suffices ∀ n G H, formalBirthday G + formalBirthday H ≤ n →
      G.IsPlain → H.IsPlain → (G + H).IsPlain from
    this _ G H (le_refl _) hG hH
  intro n
  induction n with
  | zero =>
    intro G H hGH hG hH
    rw [isPlain_iff] at hG hH ⊢
    rcases hG with ⟨htLG, htRG, hLG, hRG⟩
    rcases hH with ⟨htLH, htRH, hLH, hRH⟩
    refine ⟨by simp [htLG, htLH], by simp [htRG, htRH], ?_, ?_⟩
    · simp only [leftOpts_add, Finset.mem_union, Finset.mem_image]
      rintro z (⟨x, hx, _⟩ | ⟨x, hx, _⟩) <;>
        [have := formalBirthday_lt_of_mem_left hx; have := formalBirthday_lt_of_mem_left hx] <;>
        omega
    · simp only [rightOpts_add, Finset.mem_union, Finset.mem_image]
      rintro z (⟨y, hy, _⟩ | ⟨y, hy, _⟩) <;>
        [have := formalBirthday_lt_of_mem_right hy; have := formalBirthday_lt_of_mem_right hy] <;>
        omega
  | succ n ih =>
    intro G H hGH hG hH
    rw [isPlain_iff] at hG hH ⊢
    rcases hG with ⟨htLG, htRG, hLG, hRG⟩
    rcases hH with ⟨htLH, htRH, hLH, hRH⟩
    refine ⟨by simp [htLG, htLH], by simp [htRG, htRH], ?_, ?_⟩
    · simp only [leftOpts_add, Finset.mem_union, Finset.mem_image]
      rintro z (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ih x H (by have := formalBirthday_lt_of_mem_left hx; omega) (hLG x hx)
          (isPlain_iff.mpr ⟨htLH, htRH, hLH, hRH⟩)
      · exact ih G x (by have := formalBirthday_lt_of_mem_left hx; omega)
          (isPlain_iff.mpr ⟨htLG, htRG, hLG, hRG⟩) (hLH x hx)
    · simp only [rightOpts_add, Finset.mem_union, Finset.mem_image]
      rintro z (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ih y H (by have := formalBirthday_lt_of_mem_right hy; omega) (hRG y hy)
          (isPlain_iff.mpr ⟨htLH, htRH, hLH, hRH⟩)
      · exact ih G y (by have := formalBirthday_lt_of_mem_right hy; omega)
          (isPlain_iff.mpr ⟨htLG, htRG, hLG, hRG⟩) (hRH y hy)

theorem IsPlain.conj {G : AugGame} (hG : G.IsPlain) : (conj G).IsPlain := by
  induction G using inductionOn with
  | h G ihL ihR =>
    rw [isPlain_iff] at hG ⊢
    rcases hG with ⟨htL, htR, hL, hR⟩
    refine ⟨by simp [htR], by simp [htL], ?_, ?_⟩
    · simp only [leftOpts_conj, Finset.mem_image]
      rintro _ ⟨y, hy, rfl⟩; exact ihR y hy (hR y hy)
    · simp only [rightOpts_conj, Finset.mem_image]
      rintro _ ⟨x, hx, rfl⟩; exact ihL x hx (hL x hx)

universe u

/-- Canonical embedding of an augmented game form `G` (forgetting tombstones) into short
pre-games `SetTheory.PGame.{u}`. -/
noncomputable def toPGame (G : AugGame) : PGame.{u} :=
  PGame.mk (ULift.{u} G.leftOpts) (ULift.{u} G.rightOpts)
    (fun i ↦
      have : formalBirthday i.down.val < formalBirthday G :=
          formalBirthday_lt_of_mem_left i.down.property
      toPGame i.down.val)
    (fun j ↦
      have : formalBirthday j.down.val < formalBirthday G :=
          formalBirthday_lt_of_mem_right j.down.property
      toPGame j.down.val)
termination_by formalBirthday G

instance instIsShortToPGame (G : AugGame) : PGame.IsShort (G.toPGame.{u}) := by
  induction G using inductionOn with
  | h G ihL ihR =>
    rw [toPGame, PGame.isShort_mk_iff]
    exact ⟨inferInstance, inferInstance, fun i ↦ ihL i.down.val i.down.property,
      fun j ↦ ihR j.down.val j.down.property⟩

end AugGame

namespace PGame

universe u

/-- Canonical projection of any short combinatorial pre-game `x : PGame.{u}` to an extensional
plain augmented form `x.toAugGame : AugGame`. -/
noncomputable def toAugGame (x : PGame.{u}) [hx : PGame.IsShort x] :
    AugGame := by
  classical
  exact PGame.rec (motive := fun x ↦ PGame.IsShort x → AugGame)
    (fun xl xr xL xR ihL ihR hx ↦
      have hfinL : Finite xl := (PGame.isShort_mk_iff.mp hx).1
      have hfinR : Finite xr := (PGame.isShort_mk_iff.mp hx).2.1
      let _ := Fintype.ofFinite xl
      let _ := Fintype.ofFinite xr
      AugGame.mk (Finset.univ.image fun i ↦ ihL i ((PGame.isShort_mk_iff.mp hx).2.2.1 i))
                 (Finset.univ.image fun j ↦ ihR j ((PGame.isShort_mk_iff.mp hx).2.2.2 j))
                 false false) x hx

theorem toAugGame_isPlain (x : PGame.{u}) [hx : PGame.IsShort x] :
    x.toAugGame.IsPlain := by
  classical
  induction hx with
  | @mk x hfinL hfinR hL hR ihL ihR =>
    cases x with
    | mk xl xr xL xR =>
      simp only [toAugGame, AugGame.isPlain_mk_iff, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun _ ⟨i, hi⟩ ↦ hi ▸ ihL i, fun _ ⟨j, hj⟩ ↦ hj ▸ ihR j⟩

end PGame

end SetTheory
