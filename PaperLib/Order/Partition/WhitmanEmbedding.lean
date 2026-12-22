module

public import PaperLib.Order.FreeLattice.Basic
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Order.WithBot

/-!
# Whitman--Jónsson Lattice Embeddings into Equivalence Relations and Partitions

Explicit colimit proof under standard Lean axioms of Whitman's lattice representation theorem
(1946) via Jónsson's four-step equivalence-relation handle extension (1953), in both bounded and
unbounded forms, together with equational completeness of equivalence-relation and set-partition
lattices for lattice and bounded-lattice identities.

## Main declarations

- `Lattice.WhitmanCarrier`, `Lattice.WhitmanCarrier.instNontrivial`: direct-limit universe `U`
  constructed by iterating Jónsson's simultaneous four-edge handle extension over all join defects.
- `Lattice.whitmanBoundedSetoidHom`, `Lattice.whitmanBoundedSetoidEmbedding`,
  `Lattice.exists_boundedSetoidEmbedding`: every bounded lattice `L` embeds into
  `Setoid (WhitmanCarrier L)` preserving `⊥`, `⊤`, `⊓`, and `⊔` (with nontrivial carrier whenever
  `L` is nontrivial).
- `Lattice.whitmanBoundedPartitionHom`, `Lattice.whitmanBoundedPartitionEmbedding`,
  `Lattice.exists_boundedPartitionEmbedding`: dual `{⊥, ⊤, ⊓, ⊔}`-preserving order embedding of
  every bounded lattice `L` into the refinement partition lattice
  `(Setoid.Partitions (WhitmanCarrier Lᵒᵈ))ᵒᵈ`, with nontrivial carrier when `L` is nontrivial,
  together with sharpness for subsingleton lattices
  (`Lattice.not_exists_boundedSetoidEmbedding_of_subsingleton`,
  `Lattice.not_exists_boundedPartitionEmbedding_of_subsingleton`).
- `Lattice.whitmanSetoidHom`, `Lattice.whitmanSetoidEmbedding`, `Lattice.exists_setoidEmbedding`,
  `Lattice.whitmanPartitionHom`, `Lattice.whitmanPartitionEmbedding`,
  `Lattice.exists_partitionEmbedding`: Whitman's theorem for arbitrary lattices `L` via
  `WithBot (WithTop L)`.
- `LatticeTerm.evalBounded`, `LatticeTerm.eval_eq_of_forall_setoid`,
  `LatticeTerm.eval_eq_of_forall_partitions`, `LatticeTerm.evalBounded_eq_of_forall_setoid`,
  `LatticeTerm.evalBounded_eq_of_forall_partitions`: equational completeness of equivalence-relation
  and partition lattices across arbitrary universes.

## References

* David Ellerman, *Negation and Implication in Partition Logic*, arXiv:2007.05192 (2020) (source
  licensed under CC0 1.0).
-/

public section

namespace Lattice

universe u v

noncomputable section JonssonConstruction

private structure StepState (L : Type u) [Lattice L] [BoundedOrder L] where
  V : Type u
  rel : L → Setoid V
  hbot : rel ⊥ = ⊥
  htop : rel ⊤ = ⊤
  hinf : ∀ x y : L, rel (x ⊓ y) = rel x ⊓ rel y

private lemma StepState.mono {L : Type u} [Lattice L] [BoundedOrder L] (S : StepState L)
    {x y : L} (hxy : x ≤ y) : S.rel x ≤ S.rel y := by
  have h : S.rel x = S.rel x ⊓ S.rel y := by rw [← S.hinf, inf_eq_left.mpr hxy]
  exact h.symm ▸ inf_le_right

private def initSupport {L : Type u} [Lattice L] [BoundedOrder L] (x : L) :
    Set (Option {d : L // d ≠ ⊥}) :=
  {v | ∀ d : {d : L // d ≠ ⊥}, v = some d → d.val ≤ x}

private lemma mem_initSupport_none {L : Type u} [Lattice L] [BoundedOrder L] (x : L) :
    (none : Option {d : L // d ≠ ⊥}) ∈ initSupport x :=
  fun _ h ↦ nomatch h

private lemma mem_initSupport_some_iff {L : Type u} [Lattice L] [BoundedOrder L] (x : L)
    (d : {d : L // d ≠ ⊥}) :
    (some d : Option {d : L // d ≠ ⊥}) ∈ initSupport x ↔ d.val ≤ x :=
  ⟨fun h ↦ h d rfl, fun h _ hd ↦ Option.some.inj hd ▸ h⟩

private def initSetoid {L : Type u} [Lattice L] [BoundedOrder L] (x : L) :
    Setoid (Option {d : L // d ≠ ⊥}) where
  r u v := u = v ∨ (u ∈ initSupport x ∧ v ∈ initSupport x)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm) fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩
      trans := by
        rintro u v w (rfl | ⟨hu, hv⟩) (rfl | ⟨hv', hw⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hv', hw⟩
        · exact Or.inr ⟨hu, hv⟩
        · exact Or.inr ⟨hu, hw⟩ }

private def initState (L : Type u) [Lattice L] [BoundedOrder L] : StepState L where
  V := Option {d : L // d ≠ ⊥}
  rel := initSetoid
  hbot := by
    ext u v
    change (u = v ∨ (u ∈ initSupport (⊥ : L) ∧ v ∈ initSupport (⊥ : L))) ↔ u = v
    refine ⟨fun h ↦ h.elim id fun ⟨hu, hv⟩ ↦ ?_, fun h ↦ Or.inl h⟩
    have hun : u = none := by
      cases u with
      | none => rfl
      | some d => exact False.elim (d.property (le_bot_iff.mp
          ((mem_initSupport_some_iff ⊥ d).mp hu)))
    have hvn : v = none := by
      cases v with
      | none => rfl
      | some d => exact False.elim (d.property (le_bot_iff.mp
          ((mem_initSupport_some_iff ⊥ d).mp hv)))
    exact hun.trans hvn.symm
  htop := by
    ext u v
    change (u = v ∨ (u ∈ initSupport (⊤ : L) ∧ v ∈ initSupport (⊤ : L))) ↔ True
    exact iff_of_true (Or.inr ⟨fun _ _ ↦ le_top, fun _ _ ↦ le_top⟩) trivial
  hinf x y := by
    ext u v
    change (u = v ∨ (u ∈ initSupport (x ⊓ y) ∧ v ∈ initSupport (x ⊓ y))) ↔
      (u = v ∨ (u ∈ initSupport x ∧ v ∈ initSupport x)) ∧
        (u = v ∨ (u ∈ initSupport y ∧ v ∈ initSupport y))
    have hsupp : ∀ w : Option {d : L // d ≠ ⊥},
        w ∈ initSupport (x ⊓ y) ↔ w ∈ initSupport x ∧ w ∈ initSupport y := by
      rintro (_ | d)
      · exact iff_of_true (mem_initSupport_none _) ⟨mem_initSupport_none x, mem_initSupport_none y⟩
      · simp only [mem_initSupport_some_iff, le_inf_iff]
    rw [hsupp u, hsupp v]
    tauto

private lemma initState_le_iff {L : Type u} [Lattice L] [BoundedOrder L] {x y : L} :
    (initState L).rel x ≤ (initState L).rel y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ (initState L).mono h⟩
  by_cases hx : x = ⊥
  · exact hx ▸ bot_le
  · let d : {d : L // d ≠ ⊥} := ⟨x, hx⟩
    have hrel : (initState L).rel x none (some d) :=
      Or.inr ⟨mem_initSupport_none x, (mem_initSupport_some_iff x d).mpr le_rfl⟩
    rcases h hrel with heq | ⟨_, hd⟩
    · exact nomatch heq
    · exact (mem_initSupport_some_iff y d).mp hd

private structure Defect {L : Type u} [Lattice L] [BoundedOrder L] (S : StepState L) :
    Type u where
  a : L
  b : L
  p : S.V
  q : S.V
  ha : a ≠ ⊥
  hb : b ≠ ⊥
  hpq : p ≠ q
  hjoin : S.rel (a ⊔ b) p q

private inductive HandlePos : Type
  | left | mid | right
  deriving DecidableEq

private abbrev NextCarrier {L : Type u} [Lattice L] [BoundedOrder L] (S : StepState L) : Type u :=
  S.V ⊕ (Defect S × HandlePos)

private def attachCond {L : Type u} [Lattice L] [BoundedOrder L] {S : StepState L} (z : L) :
    NextCarrier S → Prop
  | .inl _ => True
  | .inr (i, .left) => i.a ≤ z
  | .inr (i, .mid) => i.a ≤ z ∧ i.b ≤ z
  | .inr (i, .right) => i.b ≤ z

private lemma attachCond_inf {L : Type u} [Lattice L] [BoundedOrder L] {S : StepState L}
    (x y : L) (w : NextCarrier S) :
    attachCond (x ⊓ y) w ↔ attachCond x w ∧ attachCond y w := by
  rcases w with _ | ⟨i, _ | _ | _⟩ <;> simp [attachCond, le_inf_iff]; tauto

private def anchor {L : Type u} [Lattice L] [BoundedOrder L] {S : StepState L} :
    NextCarrier S → S.V
  | .inl v => v
  | .inr (i, .left) => i.p
  | .inr (i, .mid) => i.p
  | .inr (i, .right) => i.q

private def coreRel {L : Type u} [Lattice L] [BoundedOrder L] (S : StepState L) (z : L)
    (w₁ w₂ : NextCarrier S) : Prop :=
  attachCond z w₁ ∧ attachCond z w₂ ∧ S.rel z (anchor w₁) (anchor w₂)

private lemma coreRel_symm {L : Type u} [Lattice L] [BoundedOrder L] {S : StepState L} {z : L}
    {w₁ w₂ : NextCarrier S} (h : coreRel S z w₁ w₂) : coreRel S z w₂ w₁ :=
  ⟨h.2.1, h.1, (S.rel z).symm' h.2.2⟩

private lemma coreRel_trans {L : Type u} [Lattice L] [BoundedOrder L] {S : StepState L} {z : L}
    {w₁ w₂ w₃ : NextCarrier S} (h₁ : coreRel S z w₁ w₂) (h₂ : coreRel S z w₂ w₃) :
    coreRel S z w₁ w₃ :=
  ⟨h₁.1, h₂.2.1, (S.rel z).trans' h₁.2.2 h₂.2.2⟩

private lemma coreRel_inf {L : Type u} [Lattice L] [BoundedOrder L] {S : StepState L}
    (x y : L) (w₁ w₂ : NextCarrier S) :
    coreRel S (x ⊓ y) w₁ w₂ ↔ coreRel S x w₁ w₂ ∧ coreRel S y w₁ w₂ := by
  have hrel : S.rel (x ⊓ y) (anchor w₁) (anchor w₂) ↔
      S.rel x (anchor w₁) (anchor w₂) ∧ S.rel y (anchor w₁) (anchor w₂) := by
    rw [S.hinf]
    rfl
  simp only [coreRel, attachCond_inf, hrel]
  tauto

private def localRel {L : Type u} [Lattice L] [BoundedOrder L] (S : StepState L) (z : L) :
    NextCarrier S → NextCarrier S → Prop
  | .inl u, .inl v => u = v
  | .inr (i, p), .inr (j, q) =>
      i = j ∧ (p = q ∨ match p, q with
        | .left, .mid | .mid, .left => i.b ≤ z
        | .mid, .right | .right, .mid => i.a ≤ z
        | _, _ => False)
  | _, _ => False

private lemma localRel_refl {L : Type u} [Lattice L] [BoundedOrder L] (S : StepState L) (z : L) :
    ∀ w : NextCarrier S, localRel S z w w
  | .inl _ => rfl
  | .inr _ => ⟨rfl, Or.inl rfl⟩

private lemma localRel_symm {L : Type u} [Lattice L] [BoundedOrder L] {S : StepState L} {z : L} :
    ∀ {w₁ w₂ : NextCarrier S}, localRel S z w₁ w₂ → localRel S z w₂ w₁
  | .inl _, .inl _, h => h.symm
  | .inr (_, p), .inr (_, q), ⟨hEq, h⟩ => by
      subst hEq
      refine ⟨rfl, ?_⟩
      rcases h with rfl | hpq
      · exact Or.inl rfl
      · right; cases p <;> cases q <;> exact hpq

private lemma coreRel_of_localRel_of_attachCond {L : Type u} [Lattice L] [BoundedOrder L]
    {S : StepState L} {z : L} :
    ∀ {w₁ w₂ : NextCarrier S}, localRel S z w₁ w₂ → attachCond z w₂ → coreRel S z w₁ w₂
  | .inl u, .inl v, h, _ => by
      subst h; exact ⟨trivial, trivial, (S.rel z).refl' u⟩
  | .inr (i, p), .inr (j, q), ⟨hEq, hpq⟩, hcond => by
      subst hEq
      rcases hpq with rfl | hpq
      · exact ⟨hcond, hcond, (S.rel z).refl' _⟩
      · cases p <;> cases q
        · exact False.elim hpq
        · exact ⟨hcond.1, hcond, (S.rel z).refl' i.p⟩
        · exact False.elim hpq
        · exact ⟨⟨hcond, hpq⟩, hcond, (S.rel z).refl' i.p⟩
        · exact False.elim hpq
        · exact ⟨⟨hpq, hcond⟩, hcond, S.mono (sup_le hpq hcond) i.hjoin⟩
        · exact False.elim hpq
        · exact ⟨hcond.2, hcond, (S.rel z).symm' (S.mono (sup_le hcond.1 hcond.2) i.hjoin)⟩
        · exact False.elim hpq

private lemma localRel_trans_step {L : Type u} [Lattice L] [BoundedOrder L]
    {S : StepState L} {z : L} :
    ∀ {w₁ w₂ w₃ : NextCarrier S},
      localRel S z w₁ w₂ → localRel S z w₂ w₃ →
        localRel S z w₁ w₃ ∨ coreRel S z w₁ w₃
  | .inl _, .inl _, .inl _, h₁, h₂ => Or.inl (h₁.trans h₂)
  | .inr (i, p₁), .inr (j, p₂), .inr (k, p₃), ⟨hij, h₁⟩, ⟨hjk, h₂⟩ => by
      subst hij; subst hjk
      rcases h₁ with rfl | h₁
      · exact Or.inl ⟨rfl, h₂⟩
      · rcases h₂ with rfl | h₂
        · exact Or.inl ⟨rfl, Or.inr h₁⟩
        · cases p₁ <;> cases p₂
          · exact False.elim h₁
          · cases p₃
            · exact Or.inl ⟨rfl, Or.inl rfl⟩
            · exact False.elim h₂
            · exact Or.inr ⟨h₂, h₁, S.mono (sup_le h₂ h₁) i.hjoin⟩
          · exact False.elim h₁
          · cases p₃
            · exact False.elim h₂
            · exact Or.inl ⟨rfl, Or.inl rfl⟩
            · exact False.elim h₂
          · exact False.elim h₁
          · cases p₃
            · exact False.elim h₂
            · exact Or.inl ⟨rfl, Or.inl rfl⟩
            · exact False.elim h₂
          · exact False.elim h₁
          · cases p₃
            · exact Or.inr ⟨h₂, h₁, (S.rel z).symm' (S.mono (sup_le h₁ h₂) i.hjoin)⟩
            · exact False.elim h₂
            · exact Or.inl ⟨rfl, Or.inl rfl⟩
          · exact False.elim h₁

private lemma localRel_inf {L : Type u} [Lattice L] [BoundedOrder L] {S : StepState L}
    (x y : L) :
    ∀ (w₁ w₂ : NextCarrier S),
      localRel S (x ⊓ y) w₁ w₂ ↔ localRel S x w₁ w₂ ∧ localRel S y w₁ w₂
  | .inl u, .inl v => ⟨fun h ↦ ⟨h, h⟩, fun h ↦ h.1⟩
  | .inl _, .inr _ => ⟨False.elim, fun h ↦ h.1⟩
  | .inr _, .inl _ => ⟨False.elim, fun h ↦ h.1⟩
  | .inr (i, p), .inr (j, q) => by
      cases p <;> cases q <;> simp [localRel, le_inf_iff] <;> tauto

private lemma localRel_of_localRel_of_coreRel {L : Type u} [Lattice L] [BoundedOrder L]
    {S : StepState L} {x y : L} :
    ∀ {w₁ w₂ : NextCarrier S},
      localRel S x w₁ w₂ → coreRel S y w₁ w₂ → localRel S (x ⊓ y) w₁ w₂
  | .inl _, .inl _, h, _ => h
  | .inr (i, p), .inr (j, q), ⟨hij, hpq⟩, ⟨hc₁, hc₂, _⟩ => by
      subst hij
      refine ⟨rfl, ?_⟩
      rcases hpq with rfl | hpq
      · exact Or.inl rfl
      · right
        cases p <;> cases q
        · exact False.elim hpq
        · exact le_inf hpq hc₂.2
        · exact False.elim hpq
        · exact le_inf hpq hc₁.2
        · exact False.elim hpq
        · exact le_inf hpq hc₁.1
        · exact False.elim hpq
        · exact le_inf hpq hc₂.1
        · exact False.elim hpq

private def nextSetoid {L : Type u} [Lattice L] [BoundedOrder L] (S : StepState L) (z : L) :
    Setoid (NextCarrier S) where
  r w₁ w₂ := localRel S z w₁ w₂ ∨ coreRel S z w₁ w₂
  iseqv :=
    { refl := fun w ↦ Or.inl (localRel_refl S z w)
      symm := fun h ↦ h.imp localRel_symm coreRel_symm
      trans := by
        rintro w₁ w₂ w₃ (hl₁ | hc₁) (hl₂ | hc₂)
        · exact localRel_trans_step hl₁ hl₂
        · exact Or.inr (coreRel_trans (coreRel_of_localRel_of_attachCond hl₁ hc₂.1) hc₂)
        · exact Or.inr (coreRel_trans hc₁
            (coreRel_symm (coreRel_of_localRel_of_attachCond (localRel_symm hl₂) hc₁.2.1)))
        · exact Or.inr (coreRel_trans hc₁ hc₂) }

private def nextState {L : Type u} [Lattice L] [BoundedOrder L] (S : StepState L) :
    StepState L where
  V := NextCarrier S
  rel := nextSetoid S
  hbot := by
    ext w₁ w₂
    change (localRel S ⊥ w₁ w₂ ∨ coreRel S ⊥ w₁ w₂) ↔ w₁ = w₂
    refine ⟨?_, fun h ↦ h ▸ Or.inl (localRel_refl S ⊥ w₁)⟩
    rintro (hl | ⟨hc₁, hc₂, hrel⟩)
    · rcases w₁ with u | ⟨i, p⟩ <;> rcases w₂ with v | ⟨j, q⟩
      · exact congrArg Sum.inl hl
      · exact False.elim hl
      · exact False.elim hl
      · obtain ⟨hij, hpq⟩ := hl
        subst hij
        rcases hpq with rfl | hpq
        · rfl
        · cases p <;> cases q
          · exact False.elim hpq
          · exact False.elim (i.hb (le_bot_iff.mp hpq))
          · exact False.elim hpq
          · exact False.elim (i.hb (le_bot_iff.mp hpq))
          · exact False.elim hpq
          · exact False.elim (i.ha (le_bot_iff.mp hpq))
          · exact False.elim hpq
          · exact False.elim (i.ha (le_bot_iff.mp hpq))
          · exact False.elim hpq
    · have hw₁ : ∃ u₁, w₁ = .inl u₁ := by
        rcases w₁ with u₁ | ⟨i, _ | _ | _⟩
        · exact ⟨u₁, rfl⟩
        · exact False.elim (i.ha (le_bot_iff.mp hc₁))
        · exact False.elim (i.ha (le_bot_iff.mp hc₁.1))
        · exact False.elim (i.hb (le_bot_iff.mp hc₁))
      have hw₂ : ∃ u₂, w₂ = .inl u₂ := by
        rcases w₂ with u₂ | ⟨i, _ | _ | _⟩
        · exact ⟨u₂, rfl⟩
        · exact False.elim (i.ha (le_bot_iff.mp hc₂))
        · exact False.elim (i.ha (le_bot_iff.mp hc₂.1))
        · exact False.elim (i.hb (le_bot_iff.mp hc₂))
      obtain ⟨u₁, rfl⟩ := hw₁
      obtain ⟨u₂, rfl⟩ := hw₂
      change S.rel ⊥ u₁ u₂ at hrel
      rw [S.hbot] at hrel
      exact congrArg Sum.inl hrel
  htop := by
    ext w₁ w₂
    change (localRel S ⊤ w₁ w₂ ∨ coreRel S ⊤ w₁ w₂) ↔ True
    refine iff_of_true (Or.inr ⟨?_, ?_, ?_⟩) trivial
    · rcases w₁ with _ | ⟨_, _ | _ | _⟩ <;> simp [attachCond]
    · rcases w₂ with _ | ⟨_, _ | _ | _⟩ <;> simp [attachCond]
    · rw [S.htop]; trivial
  hinf x y := by
    ext w₁ w₂
    change (localRel S (x ⊓ y) w₁ w₂ ∨ coreRel S (x ⊓ y) w₁ w₂) ↔
      (localRel S x w₁ w₂ ∨ coreRel S x w₁ w₂) ∧ (localRel S y w₁ w₂ ∨ coreRel S y w₁ w₂)
    refine ⟨?_, ?_⟩
    · rintro (hl | hc)
      · have hl' := (localRel_inf x y w₁ w₂).mp hl
        exact ⟨Or.inl hl'.1, Or.inl hl'.2⟩
      · have hc' := (coreRel_inf x y w₁ w₂).mp hc
        exact ⟨Or.inr hc'.1, Or.inr hc'.2⟩
    · rintro ⟨hlx | hcx, hly | hcy⟩
      · exact Or.inl ((localRel_inf x y w₁ w₂).mpr ⟨hlx, hly⟩)
      · exact Or.inl (localRel_of_localRel_of_coreRel hlx hcy)
      · exact Or.inl (inf_comm y x ▸ localRel_of_localRel_of_coreRel hly hcx)
      · exact Or.inr ((coreRel_inf x y w₁ w₂).mpr ⟨hcx, hcy⟩)

private lemma nextState_inl_iff {L : Type u} [Lattice L] [BoundedOrder L] (S : StepState L)
    (z : L) (u v : S.V) :
    (nextState S).rel z (.inl u) (.inl v) ↔ S.rel z u v := by
  change localRel S z (.inl u) (.inl v) ∨ coreRel S z (.inl u) (.inl v) ↔ S.rel z u v
  refine ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ (S.rel z).refl' u) fun hc ↦ hc.2.2,
    fun h ↦ Or.inr ⟨trivial, trivial, h⟩⟩

private lemma nextState_sup_inl {L : Type u} [Lattice L] [BoundedOrder L] (S : StepState L)
    {a b : L} {p q : S.V} (hab : S.rel (a ⊔ b) p q) :
    ((nextState S).rel a ⊔ (nextState S).rel b) (.inl p) (.inl q) := by
  rw [Setoid.sup_eq_eqvGen]
  by_cases hpq : p = q
  · exact hpq ▸ Relation.EqvGen.refl _
  · by_cases ha : a = ⊥
    · subst ha; rw [bot_sup_eq] at hab
      exact Relation.EqvGen.rel _ _ (Or.inr ((nextState_inl_iff S b p q).mpr hab))
    · by_cases hb : b = ⊥
      · subst hb; rw [sup_bot_eq] at hab
        exact Relation.EqvGen.rel _ _ (Or.inl ((nextState_inl_iff S a p q).mpr hab))
      · let i : Defect S := ⟨a, b, p, q, ha, hb, hpq, hab⟩
        have h₁ : (nextState S).rel a (.inl p) (.inr (i, .left)) :=
          Or.inr ⟨trivial, le_rfl, (S.rel a).refl' p⟩
        have h₂ : (nextState S).rel b (.inr (i, .left)) (.inr (i, .mid)) :=
          Or.inl ⟨rfl, Or.inr le_rfl⟩
        have h₃ : (nextState S).rel a (.inr (i, .mid)) (.inr (i, .right)) :=
          Or.inl ⟨rfl, Or.inr le_rfl⟩
        have h₄ : (nextState S).rel b (.inr (i, .right)) (.inl q) :=
          Or.inr ⟨le_rfl, trivial, (S.rel b).refl' q⟩
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl h₁))
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr h₂))
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl h₃))
              (Relation.EqvGen.rel _ _ (Or.inr h₄))))

private def stateSeq (L : Type u) [Lattice L] [BoundedOrder L] : ℕ → StepState L
  | 0 => initState L
  | n + 1 => nextState (stateSeq L n)

private structure CarrierImpl (L : Type u) [Lattice L] [BoundedOrder L] : Type u where
  raw : (stateSeq L 0).V ⊕ Σ n : ℕ, Defect (stateSeq L n) × HandlePos

/-- Direct-limit set carrier for the Whitman--Jónsson representation of a bounded lattice `L`,
formed as the union of the initial basepoint-plus-nonzero-elements set with all iterated handle
vertices. -/
def WhitmanCarrier (L : Type u) [Lattice L] [BoundedOrder L] : Type u :=
  CarrierImpl L

/-- Whenever `L` is a nontrivial bounded lattice (`⊥ ≠ ⊤`), `WhitmanCarrier L` has at least two
distinct elements. -/
instance WhitmanCarrier.instNontrivial {L : Type u} [Lattice L] [BoundedOrder L] [Nontrivial L] :
    Nontrivial (WhitmanCarrier L) :=
  ⟨⟨⟨.inl none⟩, ⟨.inl (some ⟨⊤, top_ne_bot⟩)⟩, fun h ↦ by cases h⟩⟩

private def birth {L : Type u} [Lattice L] [BoundedOrder L] : WhitmanCarrier L → ℕ
  | ⟨.inl _⟩ => 0
  | ⟨.inr ⟨n, _⟩⟩ => n + 1

private def toCarrier {L : Type u} [Lattice L] [BoundedOrder L] :
    ∀ n : ℕ, (stateSeq L n).V → WhitmanCarrier L
  | 0, v => ⟨.inl v⟩
  | n + 1, .inl v => toCarrier n v
  | n + 1, .inr h => ⟨.inr ⟨n, h⟩⟩

private lemma birth_toCarrier_le {L : Type u} [Lattice L] [BoundedOrder L] :
    ∀ (n : ℕ) (v : (stateSeq L n).V), birth (toCarrier n v) ≤ n
  | 0, _ => le_rfl
  | n + 1, .inl v => (birth_toCarrier_le n v).trans (Nat.le_succ n)
  | _ + 1, .inr _ => le_rfl

private lemma toCarrier_injective {L : Type u} [Lattice L] [BoundedOrder L] :
    ∀ n : ℕ, Function.Injective (toCarrier (L := L) n)
  | 0, _, _, h => Sum.inl.inj (congrArg CarrierImpl.raw h)
  | n + 1, .inl v₁, .inl v₂, h => congrArg Sum.inl (toCarrier_injective n h)
  | n + 1, .inr _, .inr _, h =>
      congrArg Sum.inr (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (congrArg CarrierImpl.raw h))).2)
  | n + 1, .inl v₁, .inr _, h => by
      have hb : birth (toCarrier (n + 1) (.inl v₁)) ≤ n := birth_toCarrier_le n v₁
      rw [h] at hb
      exact absurd hb (Nat.not_succ_le_self n)
  | n + 1, .inr _, .inl v₂, h => by
      have hb : birth (toCarrier (n + 1) (.inl v₂)) ≤ n := birth_toCarrier_le n v₂
      rw [← h] at hb
      exact absurd hb (Nat.not_succ_le_self n)

private def pushAdd {L : Type u} [Lattice L] [BoundedOrder L] (m : ℕ) :
    ∀ k : ℕ, (stateSeq L m).V → (stateSeq L (m + k)).V
  | 0, v => v
  | k + 1, v => .inl (pushAdd m k v)

private lemma toCarrier_pushAdd {L : Type u} [Lattice L] [BoundedOrder L] (m : ℕ) :
    ∀ (k : ℕ) (v : (stateSeq L m).V), toCarrier (m + k) (pushAdd m k v) = toCarrier m v
  | 0, _ => rfl
  | k + 1, v => toCarrier_pushAdd m k v

private lemma rel_pushAdd_iff {L : Type u} [Lattice L] [BoundedOrder L] (m : ℕ) (z : L) :
    ∀ (k : ℕ) (v₁ v₂ : (stateSeq L m).V),
      (stateSeq L (m + k)).rel z (pushAdd m k v₁) (pushAdd m k v₂) ↔
        (stateSeq L m).rel z v₁ v₂
  | 0, _, _ => Iff.rfl
  | k + 1, v₁, v₂ =>
      (nextState_inl_iff (stateSeq L (m + k)) z _ _).trans (rel_pushAdd_iff m z k v₁ v₂)

private def stageAt {L : Type u} [Lattice L] [BoundedOrder L] :
    ∀ (n : ℕ) (u : WhitmanCarrier L), birth u ≤ n → (stateSeq L n).V
  | 0, ⟨.inl v⟩, _ => v
  | 0, ⟨.inr ⟨k, _⟩⟩, h => absurd h (Nat.not_succ_le_zero k)
  | n + 1, ⟨.inl v⟩, _ => .inl (stageAt n ⟨.inl v⟩ (Nat.zero_le n))
  | n + 1, ⟨.inr ⟨k, x⟩⟩, h =>
      if hk : k = n then
        hk ▸ .inr x
      else
        .inl (stageAt n ⟨.inr ⟨k, x⟩⟩
          (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h (mt Nat.succ.inj hk))))

private lemma toCarrier_stageAt {L : Type u} [Lattice L] [BoundedOrder L] :
    ∀ (n : ℕ) (u : WhitmanCarrier L) (h : birth u ≤ n), toCarrier n (stageAt n u h) = u
  | 0, ⟨.inl _⟩, _ => rfl
  | 0, ⟨.inr ⟨k, _⟩⟩, h => absurd h (Nat.not_succ_le_zero k)
  | n + 1, ⟨.inl v⟩, _ => toCarrier_stageAt n ⟨.inl v⟩ (Nat.zero_le n)
  | n + 1, ⟨.inr ⟨k, x⟩⟩, h => by
      by_cases hk : k = n
      · subst hk
        simp only [stageAt, ↓reduceDIte]
        rfl
      · simp only [stageAt, hk, ↓reduceDIte]
        exact toCarrier_stageAt n ⟨.inr ⟨k, x⟩⟩ _

private lemma rel_congr_of_toCarrier_eq {L : Type u} [Lattice L] [BoundedOrder L] (z : L)
    {m n : ℕ} (hmn : m ≤ n) {v₁ v₂ : (stateSeq L m).V} {w₁ w₂ : (stateSeq L n).V}
    (h₁ : toCarrier n w₁ = toCarrier m v₁) (h₂ : toCarrier n w₂ = toCarrier m v₂) :
    (stateSeq L n).rel z w₁ w₂ ↔ (stateSeq L m).rel z v₁ v₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hw₁ : w₁ = pushAdd m k v₁ :=
    toCarrier_injective (m + k) (h₁.trans (toCarrier_pushAdd m k v₁).symm)
  have hw₂ : w₂ = pushAdd m k v₂ :=
    toCarrier_injective (m + k) (h₂.trans (toCarrier_pushAdd m k v₂).symm)
  rw [hw₁, hw₂]
  exact rel_pushAdd_iff m z k v₁ v₂

private def colimitRel {L : Type u} [Lattice L] [BoundedOrder L] (z : L)
    (u₁ u₂ : WhitmanCarrier L) : Prop :=
  let m := max (birth u₁) (birth u₂)
  (stateSeq L m).rel z (stageAt m u₁ (le_max_left _ _)) (stageAt m u₂ (le_max_right _ _))

private lemma colimitRel_toCarrier_iff {L : Type u} [Lattice L] [BoundedOrder L] (z : L)
    (n : ℕ) (v₁ v₂ : (stateSeq L n).V) :
    colimitRel z (toCarrier n v₁) (toCarrier n v₂) ↔ (stateSeq L n).rel z v₁ v₂ := by
  dsimp [colimitRel]
  have hm : max (birth (toCarrier n v₁)) (birth (toCarrier n v₂)) ≤ n :=
    max_le (birth_toCarrier_le n v₁) (birth_toCarrier_le n v₂)
  exact (rel_congr_of_toCarrier_eq z hm (toCarrier_stageAt _ _ _).symm
    (toCarrier_stageAt _ _ _).symm).symm

private lemma colimitRel_stageAt_iff {L : Type u} [Lattice L] [BoundedOrder L] (z : L)
    {u₁ u₂ : WhitmanCarrier L} (n : ℕ) (h₁ : birth u₁ ≤ n) (h₂ : birth u₂ ≤ n) :
    colimitRel z u₁ u₂ ↔ (stateSeq L n).rel z (stageAt n u₁ h₁) (stageAt n u₂ h₂) := by
  have h := colimitRel_toCarrier_iff z n (stageAt n u₁ h₁) (stageAt n u₂ h₂)
  rwa [toCarrier_stageAt, toCarrier_stageAt] at h

private def colimitSetoid {L : Type u} [Lattice L] [BoundedOrder L] (z : L) :
    Setoid (WhitmanCarrier L) where
  r := colimitRel z
  iseqv :=
    { refl := fun u ↦ (colimitRel_stageAt_iff z (birth u) le_rfl le_rfl).mpr
        ((stateSeq L (birth u)).rel z |>.refl' _)
      symm := fun {u₁ u₂} h ↦ by
        let m := max (birth u₁) (birth u₂)
        have hm := (colimitRel_stageAt_iff z m (le_max_left _ _) (le_max_right _ _)).mp h
        exact (colimitRel_stageAt_iff z m (le_max_right _ _) (le_max_left _ _)).mpr
          ((stateSeq L m).rel z |>.symm' hm)
      trans := fun {u₁ u₂ u₃} h₁ h₂ ↦ by
        let m := max (max (birth u₁) (birth u₂)) (birth u₃)
        have hb₁ : birth u₁ ≤ m := (le_max_left _ _).trans (le_max_left _ _)
        have hb₂ : birth u₂ ≤ m := (le_max_right _ _).trans (le_max_left _ _)
        have hb₃ : birth u₃ ≤ m := le_max_right _ _
        exact (colimitRel_stageAt_iff z m hb₁ hb₃).mpr
          ((stateSeq L m).rel z |>.trans'
            ((colimitRel_stageAt_iff z m hb₁ hb₂).mp h₁)
            ((colimitRel_stageAt_iff z m hb₂ hb₃).mp h₂)) }

/-- Bounded lattice homomorphism `L → Setoid (WhitmanCarrier L)` sending `⊥ ↦ ⊥`, `⊤ ↦ ⊤`,
`x ⊓ y ↦ f x ⊓ f y`, and `x ⊔ y ↦ f x ⊔ f y` for any bounded lattice `L`. -/
def whitmanBoundedSetoidHom (L : Type u) [Lattice L] [BoundedOrder L] :
    BoundedLatticeHom L (Setoid (WhitmanCarrier L)) where
  toFun := colimitSetoid
  map_sup' a b := by
    apply le_antisymm
    · intro u₁ u₂ h
      let m := max (birth u₁) (birth u₂)
      have hab : (stateSeq L m).rel (a ⊔ b)
          (stageAt m u₁ (le_max_left _ _)) (stageAt m u₂ (le_max_right _ _)) :=
        (colimitRel_stageAt_iff (a ⊔ b) m (le_max_left _ _) (le_max_right _ _)).mp h
      have hstep := nextState_sup_inl (stateSeq L m) hab
      rw [Setoid.sup_eq_eqvGen] at hstep ⊢
      change Relation.EqvGen _ _ _ at hstep ⊢
      have hpush : ∀ w₁ w₂ : (stateSeq L (m + 1)).V,
          Relation.EqvGen
            (fun x y ↦ (stateSeq L (m + 1)).rel a x y ∨ (stateSeq L (m + 1)).rel b x y) w₁ w₂ →
          Relation.EqvGen
            (fun x y ↦ colimitSetoid a x y ∨ colimitSetoid b x y)
            (toCarrier (m + 1) w₁) (toCarrier (m + 1) w₂) := by
        intro w₁ w₂ hw
        induction hw with
        | rel x y hxy =>
          exact Relation.EqvGen.rel _ _
            (hxy.imp (colimitRel_toCarrier_iff a (m + 1) x y).mpr
              (colimitRel_toCarrier_iff b (m + 1) x y).mpr)
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
      have hfin := hpush (.inl (stageAt m u₁ (le_max_left _ _)))
        (.inl (stageAt m u₂ (le_max_right _ _))) hstep
      change Relation.EqvGen _ (toCarrier m (stageAt m u₁ _))
        (toCarrier m (stageAt m u₂ _)) at hfin
      rwa [toCarrier_stageAt, toCarrier_stageAt] at hfin
    · have hmono : ∀ {x y : L}, x ≤ y → colimitSetoid x ≤ colimitSetoid y :=
        fun {x y} hxy u₁ u₂ h ↦ by
          let m := max (birth u₁) (birth u₂)
          exact (colimitRel_stageAt_iff y m (le_max_left _ _) (le_max_right _ _)).mpr
            ((stateSeq L m).mono hxy
              ((colimitRel_stageAt_iff x m (le_max_left _ _) (le_max_right _ _)).mp h))
      exact sup_le (hmono le_sup_left) (hmono le_sup_right)
  map_inf' x y := by
    ext u₁ u₂
    let m := max (birth u₁) (birth u₂)
    change colimitRel (x ⊓ y) u₁ u₂ ↔ colimitRel x u₁ u₂ ∧ colimitRel y u₁ u₂
    rw [colimitRel_stageAt_iff (x ⊓ y) m (le_max_left _ _) (le_max_right _ _),
      colimitRel_stageAt_iff x m (le_max_left _ _) (le_max_right _ _),
      colimitRel_stageAt_iff y m (le_max_left _ _) (le_max_right _ _),
      (stateSeq L m).hinf x y, Setoid.inf_iff_and]
  map_top' := by
    ext u₁ u₂
    let m := max (birth u₁) (birth u₂)
    change colimitRel ⊤ u₁ u₂ ↔ True
    rw [colimitRel_stageAt_iff ⊤ m (le_max_left _ _) (le_max_right _ _), (stateSeq L m).htop]
    rfl
  map_bot' := by
    ext u₁ u₂
    let m := max (birth u₁) (birth u₂)
    change colimitRel ⊥ u₁ u₂ ↔ u₁ = u₂
    rw [colimitRel_stageAt_iff ⊥ m (le_max_left _ _) (le_max_right _ _), (stateSeq L m).hbot]
    change stageAt m u₁ (le_max_left _ _) = stageAt m u₂ (le_max_right _ _) ↔ u₁ = u₂
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
    have h' := congrArg (toCarrier m) h
    rwa [toCarrier_stageAt, toCarrier_stageAt] at h'

/-- `whitmanBoundedSetoidHom L` reflects and preserves order (`f x ≤ f y ↔ x ≤ y`). -/
theorem whitmanBoundedSetoidHom_le_iff {L : Type u} [Lattice L] [BoundedOrder L] {x y : L} :
    whitmanBoundedSetoidHom L x ≤ whitmanBoundedSetoidHom L y ↔ x ≤ y := by
  refine ⟨fun h ↦ initState_le_iff.mp fun u v huv ↦ ?_, fun h ↦ OrderHomClass.mono _ h⟩
  exact (colimitRel_toCarrier_iff y 0 u v).mp (h ((colimitRel_toCarrier_iff x 0 u v).mpr huv))

/-- `whitmanBoundedSetoidHom L` is injective on every bounded lattice `L`. -/
theorem whitmanBoundedSetoidHom_injective (L : Type u) [Lattice L] [BoundedOrder L] :
    Function.Injective (whitmanBoundedSetoidHom L) :=
  fun _ _ h ↦ le_antisymm
    (whitmanBoundedSetoidHom_le_iff.mp h.le)
    (whitmanBoundedSetoidHom_le_iff.mp h.ge)

/-- **Jónsson--Whitman Bounded Equivalence-Relation Embedding**: every bounded lattice `L` embeds
into `Setoid (WhitmanCarrier L)` preserving `⊥`, `⊤`, `⊓`, and `⊔` (with `WhitmanCarrier L`
nontrivial whenever `L` is nontrivial). -/
def whitmanBoundedSetoidEmbedding (L : Type u) [Lattice L] [BoundedOrder L] :
    L ↪o Setoid (WhitmanCarrier L) :=
  OrderEmbedding.ofMapLEIff (whitmanBoundedSetoidHom L) fun _ _ ↦ whitmanBoundedSetoidHom_le_iff

/-- Evaluation agreement between `whitmanBoundedSetoidEmbedding` and `whitmanBoundedSetoidHom`. -/
theorem whitmanBoundedSetoidEmbedding_apply {L : Type u} [Lattice L] [BoundedOrder L] (x : L) :
    whitmanBoundedSetoidEmbedding L x = whitmanBoundedSetoidHom L x :=
  (rfl)

@[simp]
theorem whitmanBoundedSetoidEmbedding_bot (L : Type u) [Lattice L] [BoundedOrder L] :
    whitmanBoundedSetoidEmbedding L ⊥ = ⊥ :=
  map_bot (whitmanBoundedSetoidHom L)

@[simp]
theorem whitmanBoundedSetoidEmbedding_top (L : Type u) [Lattice L] [BoundedOrder L] :
    whitmanBoundedSetoidEmbedding L ⊤ = ⊤ :=
  map_top (whitmanBoundedSetoidHom L)

@[simp]
theorem whitmanBoundedSetoidEmbedding_inf {L : Type u} [Lattice L] [BoundedOrder L] (x y : L) :
    whitmanBoundedSetoidEmbedding L (x ⊓ y) =
      whitmanBoundedSetoidEmbedding L x ⊓ whitmanBoundedSetoidEmbedding L y :=
  map_inf (whitmanBoundedSetoidHom L) x y

@[simp]
theorem whitmanBoundedSetoidEmbedding_sup {L : Type u} [Lattice L] [BoundedOrder L] (x y : L) :
    whitmanBoundedSetoidEmbedding L (x ⊔ y) =
      whitmanBoundedSetoidEmbedding L x ⊔ whitmanBoundedSetoidEmbedding L y :=
  map_sup (whitmanBoundedSetoidHom L) x y

/-- Existential form of the Jónsson--Whitman bounded equivalence-relation embedding theorem for
nontrivial bounded lattices. -/
theorem exists_boundedSetoidEmbedding (L : Type u) [Lattice L] [BoundedOrder L] [Nontrivial L] :
    ∃ (U : Type u) (_ : Nontrivial U) (f : L ↪o Setoid U),
      f ⊥ = ⊥ ∧ f ⊤ = ⊤ ∧ (∀ x y : L, f (x ⊓ y) = f x ⊓ f y) ∧
        ∀ x y : L, f (x ⊔ y) = f x ⊔ f y :=
  ⟨WhitmanCarrier L, inferInstance, whitmanBoundedSetoidEmbedding L,
    whitmanBoundedSetoidEmbedding_bot L, whitmanBoundedSetoidEmbedding_top L,
    whitmanBoundedSetoidEmbedding_inf, whitmanBoundedSetoidEmbedding_sup⟩

end JonssonConstruction

noncomputable section PartitionAndGeneralEmbeddings

/-- **Jónsson--Whitman Bounded Partition-Lattice Embedding**: every bounded lattice `L` embeds into
the refinement lattice `(Setoid.Partitions (WhitmanCarrier Lᵒᵈ))ᵒᵈ` preserving `⊥`, `⊤`, `⊓`, and
`⊔` (with `WhitmanCarrier Lᵒᵈ` nontrivial whenever `L` is nontrivial). -/
def whitmanBoundedPartitionEmbedding (L : Type u) [Lattice L] [BoundedOrder L] :
    L ↪o (Setoid.Partitions (WhitmanCarrier Lᵒᵈ))ᵒᵈ where
  toFun x := OrderDual.toDual
    (Setoid.Partition.orderIso (WhitmanCarrier Lᵒᵈ)
      (whitmanBoundedSetoidEmbedding Lᵒᵈ (OrderDual.toDual x)))
  inj' _ _ h :=
    OrderDual.toDual.injective ((whitmanBoundedSetoidEmbedding Lᵒᵈ).injective
      ((Setoid.Partition.orderIso _).injective (OrderDual.toDual.injective h)))
  map_rel_iff' := by
    intro x y
    change OrderDual.toDual (Setoid.Partition.orderIso _ _) ≤
      OrderDual.toDual (Setoid.Partition.orderIso _ _) ↔ x ≤ y
    rw [OrderDual.toDual_le_toDual, (Setoid.Partition.orderIso _).map_rel_iff,
      (whitmanBoundedSetoidEmbedding Lᵒᵈ).map_rel_iff, OrderDual.toDual_le_toDual]

@[simp]
theorem whitmanBoundedPartitionEmbedding_bot (L : Type u) [Lattice L] [BoundedOrder L] :
    whitmanBoundedPartitionEmbedding L ⊥ = ⊥ := by
  change OrderDual.toDual
    (Setoid.Partition.orderIso _ (whitmanBoundedSetoidEmbedding Lᵒᵈ ⊤)) = ⊥
  rw [whitmanBoundedSetoidEmbedding_top]
  exact congrArg OrderDual.toDual (map_top (Setoid.Partition.orderIso _))

@[simp]
theorem whitmanBoundedPartitionEmbedding_top (L : Type u) [Lattice L] [BoundedOrder L] :
    whitmanBoundedPartitionEmbedding L ⊤ = ⊤ := by
  change OrderDual.toDual
    (Setoid.Partition.orderIso _ (whitmanBoundedSetoidEmbedding Lᵒᵈ ⊥)) = ⊤
  rw [whitmanBoundedSetoidEmbedding_bot]
  exact congrArg OrderDual.toDual (map_bot (Setoid.Partition.orderIso _))

@[simp]
theorem whitmanBoundedPartitionEmbedding_inf {L : Type u} [Lattice L] [BoundedOrder L] (x y : L) :
    whitmanBoundedPartitionEmbedding L (x ⊓ y) =
      whitmanBoundedPartitionEmbedding L x ⊓ whitmanBoundedPartitionEmbedding L y := by
  change OrderDual.toDual
    (Setoid.Partition.orderIso _
      (whitmanBoundedSetoidEmbedding Lᵒᵈ (OrderDual.toDual x ⊔ OrderDual.toDual y))) = _
  rw [whitmanBoundedSetoidEmbedding_sup, map_sup]
  rfl

@[simp]
theorem whitmanBoundedPartitionEmbedding_sup {L : Type u} [Lattice L] [BoundedOrder L] (x y : L) :
    whitmanBoundedPartitionEmbedding L (x ⊔ y) =
      whitmanBoundedPartitionEmbedding L x ⊔ whitmanBoundedPartitionEmbedding L y := by
  change OrderDual.toDual
    (Setoid.Partition.orderIso _
      (whitmanBoundedSetoidEmbedding Lᵒᵈ (OrderDual.toDual x ⊓ OrderDual.toDual y))) = _
  rw [whitmanBoundedSetoidEmbedding_inf, map_inf]
  rfl

/-- Bounded lattice homomorphism version of `whitmanBoundedPartitionEmbedding`. -/
def whitmanBoundedPartitionHom (L : Type u) [Lattice L] [BoundedOrder L] :
    BoundedLatticeHom L (Setoid.Partitions (WhitmanCarrier Lᵒᵈ))ᵒᵈ where
  toFun := whitmanBoundedPartitionEmbedding L
  map_sup' := whitmanBoundedPartitionEmbedding_sup
  map_inf' := whitmanBoundedPartitionEmbedding_inf
  map_top' := whitmanBoundedPartitionEmbedding_top L
  map_bot' := whitmanBoundedPartitionEmbedding_bot L

/-- Existential form of the Jónsson--Whitman bounded partition-lattice embedding theorem for
nontrivial bounded lattices. -/
theorem exists_boundedPartitionEmbedding (L : Type u) [Lattice L] [BoundedOrder L] [Nontrivial L] :
    ∃ (U : Type u) (_ : Nontrivial U) (f : L ↪o (Setoid.Partitions U)ᵒᵈ),
      f ⊥ = ⊥ ∧ f ⊤ = ⊤ ∧ (∀ x y : L, f (x ⊓ y) = f x ⊓ f y) ∧
        ∀ x y : L, f (x ⊔ y) = f x ⊔ f y :=
  ⟨WhitmanCarrier Lᵒᵈ, inferInstance, whitmanBoundedPartitionEmbedding L,
    whitmanBoundedPartitionEmbedding_bot L, whitmanBoundedPartitionEmbedding_top L,
    whitmanBoundedPartitionEmbedding_inf, whitmanBoundedPartitionEmbedding_sup⟩

/-- Sharpness of `[Nontrivial L]` for bounded equivalence-relation embeddings: no subsingleton
bounded lattice admits a `{⊥, ⊤}`-preserving map into `Setoid U` on a nontrivial universe `U`. -/
theorem not_exists_boundedSetoidEmbedding_of_subsingleton (L : Type u) [Lattice L] [BoundedOrder L]
    [Subsingleton L] :
    ¬ ∃ (U : Type v) (_ : Nontrivial U) (f : L → Setoid U), f ⊥ = ⊥ ∧ f ⊤ = ⊤ := by
  rintro ⟨U, ⟨u, v, huv⟩, f, hbot, htop⟩
  have hEq : (⊥ : Setoid U) = ⊤ :=
    hbot.symm.trans ((congrArg f (Subsingleton.elim ⊥ ⊤)).trans htop)
  have hbot_uv : (⊥ : Setoid U) u v := hEq ▸ trivial
  exact huv hbot_uv

/-- Sharpness of `[Nontrivial L]` for bounded partition-lattice embeddings: no subsingleton
bounded lattice admits a `{⊥, ⊤}`-preserving map into `(Setoid.Partitions U)ᵒᵈ` on a nontrivial
universe `U`. -/
theorem not_exists_boundedPartitionEmbedding_of_subsingleton (L : Type u) [Lattice L]
    [BoundedOrder L] [Subsingleton L] :
    ¬ ∃ (U : Type v) (_ : Nontrivial U) (f : L → (Setoid.Partitions U)ᵒᵈ),
        f ⊥ = ⊥ ∧ f ⊤ = ⊤ := by
  rintro ⟨U, ⟨u, v, huv⟩, f, hbot, htop⟩
  have hEq : (⊥ : (Setoid.Partitions U)ᵒᵈ) = ⊤ :=
    hbot.symm.trans ((congrArg f (Subsingleton.elim ⊥ ⊤)).trans htop)
  have hSetoid : (⊤ : Setoid U) = ⊥ := by
    have h₁ : (Setoid.Partition.orderIso U).symm (⊤ : Setoid.Partitions U) = ⊤ := map_top _
    have h₂ : (Setoid.Partition.orderIso U).symm (⊥ : Setoid.Partitions U) = ⊥ := map_bot _
    exact h₁.symm.trans
      ((congrArg ((Setoid.Partition.orderIso U).symm ∘ OrderDual.ofDual) hEq).trans h₂)
  have hbot_uv : (⊥ : Setoid U) u v := hSetoid ▸ trivial
  exact huv hbot_uv

private def coeWithBotWithTop (L : Type u) [Lattice L] : L ↪o WithBot (WithTop L) where
  toFun x := ((x : WithTop L) : WithBot (WithTop L))
  inj' _ _ h := WithTop.coe_injective (WithBot.coe_injective h)
  map_rel_iff' := by
    intro x y
    exact (WithBot.coe_le_coe (a := (x : WithTop L)) (b := (y : WithTop L))).trans
      WithTop.coe_le_coe

/-- **Whitman's Lattice Embedding Theorem (Setoid form)**: every lattice `L` embeds as a sublattice
into `Setoid (WhitmanCarrier (WithBot (WithTop L)))` on a nontrivial set. -/
def whitmanSetoidEmbedding (L : Type u) [Lattice L] :
    L ↪o Setoid (WhitmanCarrier (WithBot (WithTop L))) :=
  (coeWithBotWithTop L).trans (whitmanBoundedSetoidEmbedding (WithBot (WithTop L)))

@[simp]
theorem whitmanSetoidEmbedding_inf {L : Type u} [Lattice L] (x y : L) :
    whitmanSetoidEmbedding L (x ⊓ y) =
      whitmanSetoidEmbedding L x ⊓ whitmanSetoidEmbedding L y := by
  change whitmanBoundedSetoidEmbedding _ (((x ⊓ y : L) : WithTop L) : WithBot (WithTop L)) = _
  rw [WithTop.coe_inf, WithBot.coe_inf, whitmanBoundedSetoidEmbedding_inf]
  rfl

@[simp]
theorem whitmanSetoidEmbedding_sup {L : Type u} [Lattice L] (x y : L) :
    whitmanSetoidEmbedding L (x ⊔ y) =
      whitmanSetoidEmbedding L x ⊔ whitmanSetoidEmbedding L y := by
  change whitmanBoundedSetoidEmbedding _ (((x ⊔ y : L) : WithTop L) : WithBot (WithTop L)) = _
  rw [WithTop.coe_sup, WithBot.coe_sup, whitmanBoundedSetoidEmbedding_sup]
  rfl

/-- Bundled `LatticeHom` form of `whitmanSetoidEmbedding`. -/
def whitmanSetoidHom (L : Type u) [Lattice L] :
    LatticeHom L (Setoid (WhitmanCarrier (WithBot (WithTop L)))) where
  toFun := whitmanSetoidEmbedding L
  map_sup' := whitmanSetoidEmbedding_sup
  map_inf' := whitmanSetoidEmbedding_inf

/-- Existential form of Whitman's lattice embedding theorem into equivalence relations. -/
theorem exists_setoidEmbedding (L : Type u) [Lattice L] :
    ∃ (U : Type u) (_ : Nontrivial U) (f : L ↪o Setoid U),
      (∀ x y : L, f (x ⊓ y) = f x ⊓ f y) ∧ ∀ x y : L, f (x ⊔ y) = f x ⊔ f y :=
  ⟨WhitmanCarrier (WithBot (WithTop L)), inferInstance, whitmanSetoidEmbedding L,
    whitmanSetoidEmbedding_inf, whitmanSetoidEmbedding_sup⟩

/-- **Whitman's Lattice Embedding Theorem (Partition form)**: every lattice `L` embeds as a
sublattice into the refinement partition lattice
`(Setoid.Partitions (WhitmanCarrier (WithBot (WithTop L))ᵒᵈ))ᵒᵈ` on a nontrivial set. -/
def whitmanPartitionEmbedding (L : Type u) [Lattice L] :
    L ↪o (Setoid.Partitions (WhitmanCarrier (WithBot (WithTop L))ᵒᵈ))ᵒᵈ :=
  (coeWithBotWithTop L).trans (whitmanBoundedPartitionEmbedding (WithBot (WithTop L)))

@[simp]
theorem whitmanPartitionEmbedding_inf {L : Type u} [Lattice L] (x y : L) :
    whitmanPartitionEmbedding L (x ⊓ y) =
      whitmanPartitionEmbedding L x ⊓ whitmanPartitionEmbedding L y := by
  change whitmanBoundedPartitionEmbedding _ (((x ⊓ y : L) : WithTop L) : WithBot (WithTop L)) = _
  rw [WithTop.coe_inf, WithBot.coe_inf, whitmanBoundedPartitionEmbedding_inf]
  rfl

@[simp]
theorem whitmanPartitionEmbedding_sup {L : Type u} [Lattice L] (x y : L) :
    whitmanPartitionEmbedding L (x ⊔ y) =
      whitmanPartitionEmbedding L x ⊔ whitmanPartitionEmbedding L y := by
  change whitmanBoundedPartitionEmbedding _ (((x ⊔ y : L) : WithTop L) : WithBot (WithTop L)) = _
  rw [WithTop.coe_sup, WithBot.coe_sup, whitmanBoundedPartitionEmbedding_sup]
  rfl

/-- Bundled `LatticeHom` form of `whitmanPartitionEmbedding`. -/
def whitmanPartitionHom (L : Type u) [Lattice L] :
    LatticeHom L (Setoid.Partitions (WhitmanCarrier (WithBot (WithTop L))ᵒᵈ))ᵒᵈ where
  toFun := whitmanPartitionEmbedding L
  map_sup' := whitmanPartitionEmbedding_sup
  map_inf' := whitmanPartitionEmbedding_inf

/-- Existential form of Whitman's lattice embedding theorem into refinement partition lattices. -/
theorem exists_partitionEmbedding (L : Type u) [Lattice L] :
    ∃ (U : Type u) (_ : Nontrivial U) (f : L ↪o (Setoid.Partitions U)ᵒᵈ),
      (∀ x y : L, f (x ⊓ y) = f x ⊓ f y) ∧ ∀ x y : L, f (x ⊔ y) = f x ⊔ f y :=
  ⟨WhitmanCarrier (WithBot (WithTop L))ᵒᵈ, inferInstance, whitmanPartitionEmbedding L,
    whitmanPartitionEmbedding_inf, whitmanPartitionEmbedding_sup⟩

end PartitionAndGeneralEmbeddings

end Lattice

namespace LatticeTerm

universe u v

/-- Evaluates a bounded-lattice term `t : LatticeTerm (P ⊕ Bool)` (with `Sum.inr false` denoting
`⊥` and `Sum.inr true` denoting `⊤`) in any bounded lattice `L`. -/
def evalBounded {P : Type*} {L : Type*} [Lattice L] [BoundedOrder L] (v : P → L)
    (t : LatticeTerm (P ⊕ Bool)) : L :=
  t.eval (Sum.elim v fun b ↦ if b then ⊤ else ⊥)

/-- Definitional unfolding of `LatticeTerm.evalBounded`. -/
theorem evalBounded_def {P : Type*} {L : Type*} [Lattice L] [BoundedOrder L] (v : P → L)
    (t : LatticeTerm (P ⊕ Bool)) :
    evalBounded v t = t.eval (Sum.elim v fun b ↦ if b then ⊤ else ⊥) :=
  (rfl)

@[simp]
theorem evalBounded_var_inl {P : Type*} {L : Type*} [Lattice L] [BoundedOrder L] (v : P → L)
    (p : P) : evalBounded v (.var (Sum.inl p)) = v p :=
  (rfl)

@[simp]
theorem evalBounded_var_false {P : Type*} {L : Type*} [Lattice L] [BoundedOrder L] (v : P → L) :
    evalBounded v (.var (Sum.inr false) : LatticeTerm (P ⊕ Bool)) = ⊥ :=
  (rfl)

@[simp]
theorem evalBounded_var_true {P : Type*} {L : Type*} [Lattice L] [BoundedOrder L] (v : P → L) :
    evalBounded v (.var (Sum.inr true) : LatticeTerm (P ⊕ Bool)) = ⊤ :=
  (rfl)

@[simp]
theorem evalBounded_sup {P : Type*} {L : Type*} [Lattice L] [BoundedOrder L] (v : P → L)
    (s t : LatticeTerm (P ⊕ Bool)) :
    evalBounded v (s.sup t) = evalBounded v s ⊔ evalBounded v t :=
  (rfl)

@[simp]
theorem evalBounded_inf {P : Type*} {L : Type*} [Lattice L] [BoundedOrder L] (v : P → L)
    (s t : LatticeTerm (P ⊕ Bool)) :
    evalBounded v (s.inf t) = evalBounded v s ⊓ evalBounded v t :=
  (rfl)

private lemma map_eval {α : Type*} {L M : Type*} [Lattice L] [Lattice M] {F : Type*}
    [FunLike F L M] [LatticeHomClass F L M] (f : F) (v : α → L) (t : LatticeTerm α) :
    f (t.eval v) = t.eval (f ∘ v) := by
  induction t with
  | var _ => rfl
  | sup _ _ ih₁ ih₂ => rw [eval_sup, map_sup, ih₁, ih₂, eval_sup]
  | inf _ _ ih₁ ih₂ => rw [eval_inf, map_inf, ih₁, ih₂, eval_inf]

private lemma map_evalBounded {P : Type*} {L M : Type*} [Lattice L] [BoundedOrder L]
    [Lattice M] [BoundedOrder M] {F : Type*} [FunLike F L M] [BoundedLatticeHomClass F L M]
    (f : F) (v : P → L) (t : LatticeTerm (P ⊕ Bool)) :
    f (evalBounded v t) = evalBounded (f ∘ v) t := by
  induction t with
  | var x =>
    rcases x with p | (_ | _)
    · rfl
    · exact map_bot f
    · exact map_top f
  | sup _ _ ih₁ ih₂ => rw [evalBounded_sup, map_sup, ih₁, ih₂, evalBounded_sup]
  | inf _ _ ih₁ ih₂ => rw [evalBounded_inf, map_inf, ih₁, ih₂, evalBounded_inf]

private def pVars {P : Type*} : LatticeTerm (P ⊕ Bool) → List P
  | .var (Sum.inl p) => [p]
  | .var (Sum.inr _) => []
  | .sup r₁ r₂ => pVars r₁ ++ pVars r₂
  | .inf r₁ r₂ => pVars r₁ ++ pVars r₂

private lemma evalBounded_congr_pVars {P : Type*} {L : Type*} [Lattice L] [BoundedOrder L]
    {v₁ v₂ : P → L} {t : LatticeTerm (P ⊕ Bool)} (h : ∀ p ∈ pVars t, v₁ p = v₂ p) :
    evalBounded v₁ t = evalBounded v₂ t := by
  induction t with
  | var x =>
    rcases x with p | (_ | _)
    · exact h p (List.mem_singleton.mpr rfl)
    · rfl
    · rfl
  | sup r₁ r₂ ih₁ ih₂ =>
    rw [evalBounded_sup, evalBounded_sup,
      ih₁ fun p hp ↦ h p (List.mem_append_left _ hp),
      ih₂ fun p hp ↦ h p (List.mem_append_right _ hp)]
  | inf r₁ r₂ ih₁ ih₂ =>
    rw [evalBounded_inf, evalBounded_inf,
      ih₁ fun p hp ↦ h p (List.mem_append_left _ hp),
      ih₂ fun p hp ↦ h p (List.mem_append_right _ hp)]

private structure GenQuot {L : Type v} [Lattice L] [BoundedOrder L] {n : ℕ}
    (g : Fin n → L) : Type u where
  val : ULift.{u} (Quotient (Setoid.ker (evalBounded g)))

private def mkGenQuot {L : Type v} [Lattice L] [BoundedOrder L] {n : ℕ} (g : Fin n → L)
    (e : LatticeTerm (Fin n ⊕ Bool)) : GenQuot.{u} g :=
  ⟨ULift.up (Quotient.mk _ e)⟩

private def genVal {L : Type v} [Lattice L] [BoundedOrder L] {n : ℕ} (g : Fin n → L)
    (x : GenQuot.{u} g) : L :=
  Quotient.lift (evalBounded g) (fun _ _ h ↦ h) x.val.down

private lemma genVal_injective {L : Type v} [Lattice L] [BoundedOrder L] {n : ℕ} (g : Fin n → L) :
    Function.Injective (genVal.{u} g) := by
  rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ h
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact congrArg (GenQuot.mk ∘ ULift.up) (Quotient.sound h)

private local instance instLatticeGenQuot {L : Type v} [Lattice L] [BoundedOrder L] {n : ℕ}
    (g : Fin n → L) : Lattice (GenQuot.{u} g) where
  le x y := genVal g x ≤ genVal g y
  lt x y := genVal g x < genVal g y
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := genVal_injective g (le_antisymm h₁ h₂)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup x y := ⟨ULift.up (Quotient.map₂ LatticeTerm.sup (fun _ _ h₁ _ _ h₂ ↦ by
    change evalBounded g _ ⊔ evalBounded g _ = evalBounded g _ ⊔ evalBounded g _
    rw [h₁, h₂]) x.val.down y.val.down)⟩
  le_sup_left := fun ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ↦ by
    induction x using Quotient.ind
    induction y using Quotient.ind
    exact le_sup_left
  le_sup_right := fun ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ↦ by
    induction x using Quotient.ind
    induction y using Quotient.ind
    exact le_sup_right
  sup_le := fun ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨c⟩⟩ ↦ by
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    exact sup_le
  inf x y := ⟨ULift.up (Quotient.map₂ LatticeTerm.inf (fun _ _ h₁ _ _ h₂ ↦ by
    change evalBounded g _ ⊓ evalBounded g _ = evalBounded g _ ⊓ evalBounded g _
    rw [h₁, h₂]) x.val.down y.val.down)⟩
  inf_le_left := fun ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ↦ by
    induction x using Quotient.ind
    induction y using Quotient.ind
    exact inf_le_left
  inf_le_right := fun ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ↦ by
    induction x using Quotient.ind
    induction y using Quotient.ind
    exact inf_le_right
  le_inf := fun ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨c⟩⟩ ↦ by
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    exact le_inf

private local instance instBoundedOrderGenQuot {L : Type v} [Lattice L] [BoundedOrder L] {n : ℕ}
    (g : Fin n → L) : BoundedOrder (GenQuot.{u} g) where
  top := mkGenQuot g (.var (Sum.inr true))
  le_top := fun ⟨⟨x⟩⟩ ↦ by induction x using Quotient.ind; exact le_top
  bot := mkGenQuot g (.var (Sum.inr false))
  bot_le := fun ⟨⟨x⟩⟩ ↦ by induction x using Quotient.ind; exact bot_le

private def genValHom {L : Type v} [Lattice L] [BoundedOrder L] {n : ℕ} (g : Fin n → L) :
    BoundedLatticeHom (GenQuot.{u} g) L where
  toFun := genVal g
  map_sup' := fun ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ↦ by
    induction x using Quotient.ind
    induction y using Quotient.ind
    rfl
  map_inf' := fun ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ↦ by
    induction x using Quotient.ind
    induction y using Quotient.ind
    rfl
  map_top' := rfl
  map_bot' := rfl

private lemma evalBounded_eq_of_forall_nontrivial {P : Type*} {s t : LatticeTerm (P ⊕ Bool)}
    (hQ : ∀ (Q : Type u) [Lattice Q] [BoundedOrder Q] [Nontrivial Q] (w : P → Q),
      evalBounded w s = evalBounded w t)
    (L : Type v) [Lattice L] [BoundedOrder L] (v : P → L) :
    evalBounded v s = evalBounded v t := by
  classical
  let ps := pVars s ++ pVars t
  let g : Fin ps.length → L := fun i ↦ v (ps.get i)
  let Q := GenQuot.{u} g
  let wQ : P → Q := fun p ↦
    if hp : p ∈ ps then
      mkGenQuot g (.var (Sum.inl (List.mem_iff_get.mp hp).choose))
    else
      ⊥
  have hwQ_val : ∀ p ∈ ps, genValHom g (wQ p) = v p := fun p hp ↦ by
    simp only [wQ, hp, ↓reduceDIte]
    exact congrArg v (List.mem_iff_get.mp hp).choose_spec
  have hs : evalBounded v s = genValHom g (evalBounded wQ s) := by
    rw [map_evalBounded]
    exact evalBounded_congr_pVars fun p hp ↦ (hwQ_val p (List.mem_append_left _ hp)).symm
  have ht : evalBounded v t = genValHom g (evalBounded wQ t) := by
    rw [map_evalBounded]
    exact evalBounded_congr_pVars fun p hp ↦ (hwQ_val p (List.mem_append_right _ hp)).symm
  rw [hs, ht]
  congr 1
  by_cases hnt : Nontrivial Q
  · exact hQ Q wQ
  · have : Subsingleton Q := not_nontrivial_iff_subsingleton.mp hnt
    exact Subsingleton.elim _ _

/-- **Whitman's Equational Completeness Theorem for Bounded Lattices (Partition Form)**: any
bounded-lattice identity `s = t` holding across all nontrivial refinement partition lattices
`(Setoid.Partitions U)ᵒᵈ` in `Type u` holds in every bounded lattice `L` in `Type v`. -/
theorem evalBounded_eq_of_forall_partitions {P : Type*} {s t : LatticeTerm (P ⊕ Bool)}
    (h : ∀ (U : Type u) [Nontrivial U] (v : P → (Setoid.Partitions U)ᵒᵈ),
      evalBounded v s = evalBounded v t)
    (L : Type v) [Lattice L] [BoundedOrder L] (v : P → L) :
    evalBounded v s = evalBounded v t :=
  evalBounded_eq_of_forall_nontrivial.{u, v} (fun Q _ _ _ w ↦ by
    apply (Lattice.whitmanBoundedPartitionEmbedding Q).injective
    change Lattice.whitmanBoundedPartitionHom Q (evalBounded w s) =
      Lattice.whitmanBoundedPartitionHom Q (evalBounded w t)
    rw [map_evalBounded, map_evalBounded]
    exact h (Lattice.WhitmanCarrier Qᵒᵈ) _) L v

/-- **Whitman's Equational Completeness Theorem for Bounded Lattices (Setoid Form)**: any
bounded-lattice identity `s = t` holding across all nontrivial equivalence-relation lattices
`Setoid U` in `Type u` holds in every bounded lattice `L` in `Type v`. -/
theorem evalBounded_eq_of_forall_setoid {P : Type*} {s t : LatticeTerm (P ⊕ Bool)}
    (h : ∀ (U : Type u) [Nontrivial U] (v : P → Setoid U),
      evalBounded v s = evalBounded v t)
    (L : Type v) [Lattice L] [BoundedOrder L] (v : P → L) :
    evalBounded v s = evalBounded v t :=
  evalBounded_eq_of_forall_nontrivial.{u, v} (fun Q _ _ _ w ↦ by
    apply Lattice.whitmanBoundedSetoidHom_injective Q
    rw [map_evalBounded, map_evalBounded]
    exact h (Lattice.WhitmanCarrier Q) _) L v

private def embedUnboundedTerm {P : Type*} : LatticeTerm P → LatticeTerm (P ⊕ Bool)
  | .var p => .var (Sum.inl p)
  | .sup r₁ r₂ => (embedUnboundedTerm r₁).sup (embedUnboundedTerm r₂)
  | .inf r₁ r₂ => (embedUnboundedTerm r₁).inf (embedUnboundedTerm r₂)

private lemma evalBounded_embedUnboundedTerm {P : Type*} {M : Type*} [Lattice M] [BoundedOrder M]
    (w : P → M) (r : LatticeTerm P) :
    evalBounded w (embedUnboundedTerm r) = r.eval w := by
  induction r with
  | var _ => rfl
  | sup _ _ ih₁ ih₂ => rw [embedUnboundedTerm, evalBounded_sup, eval_sup, ih₁, ih₂]
  | inf _ _ ih₁ ih₂ => rw [embedUnboundedTerm, evalBounded_inf, eval_inf, ih₁, ih₂]

private lemma lift_unbounded_identity {P : Type*} {s t : LatticeTerm P} {L : Type v} [Lattice L]
    (v : P → L)
    (hb : ∀ (w : P → WithBot (WithTop L)),
      evalBounded w (embedUnboundedTerm s) = evalBounded w (embedUnboundedTerm t)) :
    s.eval v = t.eval v := by
  let coeL : LatticeHom L (WithBot (WithTop L)) :=
    { toFun := fun x ↦ ((x : WithTop L) : WithBot (WithTop L))
      map_sup' := fun _ _ ↦ rfl
      map_inf' := fun _ _ ↦ rfl }
  have hcoe_inj : Function.Injective coeL :=
    fun _ _ hxy ↦ WithTop.coe_injective (WithBot.coe_injective hxy)
  apply hcoe_inj
  rw [map_eval, map_eval, ← evalBounded_embedUnboundedTerm (coeL ∘ v) s,
    ← evalBounded_embedUnboundedTerm (coeL ∘ v) t]
  exact hb (coeL ∘ v)

/-- **Whitman's Equational Completeness Theorem for Lattices (Partition Form)**: any lattice
identity `s = t` holding across all nontrivial refinement partition lattices
`(Setoid.Partitions U)ᵒᵈ` in `Type u` holds in every lattice `L` in `Type v`. -/
theorem eval_eq_of_forall_partitions {P : Type*} {s t : LatticeTerm P}
    (h : ∀ (U : Type u) [Nontrivial U] (v : P → (Setoid.Partitions U)ᵒᵈ),
      s.eval v = t.eval v)
    (L : Type v) [Lattice L] (v : P → L) :
    s.eval v = t.eval v :=
  lift_unbounded_identity v fun w ↦
    evalBounded_eq_of_forall_partitions.{u, v}
      (fun U _ u ↦ by
        rw [evalBounded_embedUnboundedTerm, evalBounded_embedUnboundedTerm]
        exact h U u)
      (WithBot (WithTop L)) w

/-- **Whitman's Equational Completeness Theorem for Lattices (Setoid Form)**: any lattice identity
`s = t` holding across all nontrivial equivalence-relation lattices `Setoid U` in `Type u` holds
in every lattice `L` in `Type v`. -/
theorem eval_eq_of_forall_setoid {P : Type*} {s t : LatticeTerm P}
    (h : ∀ (U : Type u) [Nontrivial U] (v : P → Setoid U), s.eval v = t.eval v)
    (L : Type v) [Lattice L] (v : P → L) :
    s.eval v = t.eval v :=
  lift_unbounded_identity v fun w ↦
    evalBounded_eq_of_forall_setoid.{u, v}
      (fun U _ u ↦ by
        rw [evalBounded_embedUnboundedTerm, evalBounded_embedUnboundedTerm]
        exact h U u)
      (WithBot (WithTop L)) w

end LatticeTerm
