module

public import PaperLib.SetTheory.FineStructureDeterminacy.Rudimentary.Closure
public import PaperLib.SetTheory.InnerModel.Constructible

/-!
# Constructible-Stage Bounds and Sharpness Witnesses for Rudimentary Closure

Composition-free normal form for syntactic rudimentary codes, first-order membership definability
over transitive sets, constructible-stage containment of rudimentary closure
(`ZFSet.rudClosure_subset_constructible_add_omega0`), Cantor's non-rudimentarity of powerset
(`ZFSet.not_isRudimentary_powerset`), and non-vacuity / sharpness witnesses for rudimentary
operations and rudimentarily closed sets.

## Main declarations

* `ZFSet.rudClosure_subset_constructible_add_omega0`: constructible-stage bound
  `rudClosure u ⊆ constructible (α + Ordinal.omega0)` whenever `u ⊆ constructible α`.
* `ZFSet.not_isRudClosedSet_empty`, `ZFSet.not_isRudClosedSet_singleton_empty`: sharpness
  witnesses showing `∅` and `{∅}` fail to be rudimentarily closed.
* `ZFSet.not_isRudimentary_powerset`: Cantor's theorem that unary `ZFSet.powerset` is not
  rudimentary.
* `ZFSet.exists_nonempty_isRudClosedSet`, `ZFSet.exists_nonempty_not_isRudClosedSet`,
  `ZFSet.exists_isRudimentary`, `ZFSet.exists_not_isRudimentary`: non-vacuity and non-tautology
  witnesses.
-/

@[expose] public section

universe u

open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

namespace RudCode
private def formulaToBounded {α β : Type*} {r : ℕ} (f : α → β ⊕ Fin r)
    (φ : Language.set.Formula α) : Language.set.BoundedFormula β r :=
  BoundedFormula.relabel f φ

private lemma realize_formulaToBounded {α β M : Type*} [Language.set.Structure M] {r : ℕ}
    (f : α → β ⊕ Fin r) (φ : Language.set.Formula α) (v : β → M) (ys : Fin r → M) :
    (formulaToBounded f φ).Realize v ys ↔ φ.Realize (Sum.elim v ys ∘ f) := by
  rw [formulaToBounded, Formula.Realize, BoundedFormula.realize_relabel]
  have hcast : (ys ∘ Fin.castAdd 0) = ys := funext fun _ ↦ congrArg ys (Fin.ext rfl)
  exact iff_of_eq (congr (congrArg (BoundedFormula.Realize φ)
    (congrArg (· ∘ f) (congrArg (Sum.elim v) hcast))) (Subsingleton.elim _ default))

private inductive NormRud : ℕ → Type
  | empty {n : ℕ} : NormRud n
  | proj {n : ℕ} (i : Fin n) : NormRud n
  | sdiff {n : ℕ} (c₁ c₂ : NormRud n) : NormRud n
  | upair {n : ℕ} (c₁ c₂ : NormRud n) : NormRud n
  | biUnion {n : ℕ} (b : NormRud n) (g : NormRud (n + 1)) : NormRud n

private noncomputable def NormRud.eval : {n : ℕ} → NormRud n → (Fin n → ZFSet.{u}) → ZFSet.{u}
  | _, .empty, _ => ∅
  | _, .proj i, xs => xs i
  | _, .sdiff c₁ c₂, xs => eval c₁ xs \ eval c₂ xs
  | _, .upair c₁ c₂, xs => {eval c₁ xs, eval c₂ xs}
  | _, .biUnion b g, xs => ⋃ z : eval b xs, eval g (Fin.cons z.val xs)

private def NormRud.rename : {k n : ℕ} → (Fin k → Fin n) → NormRud k → NormRud n
  | _, _, _, .empty => .empty
  | _, _, π, .proj i => .proj (π i)
  | _, _, π, .sdiff c₁ c₂ => .sdiff (rename π c₁) (rename π c₂)
  | _, _, π, .upair c₁ c₂ => .upair (rename π c₁) (rename π c₂)
  | _, _, π, .biUnion b g => .biUnion (rename π b) (rename (Fin.cons 0 (Fin.succ ∘ π)) g)

private lemma NormRud.eval_rename :
    ∀ {k n : ℕ} (π : Fin k → Fin n) (c : NormRud k) (xs : Fin n → ZFSet.{u}),
      (c.rename π).eval xs = c.eval (xs ∘ π)
  | _, _, _, .empty, _ => rfl
  | _, _, _, .proj _, _ => rfl
  | _, _, π, .sdiff c₁ c₂, xs => by simp only [rename, eval, eval_rename π c₁, eval_rename π c₂]
  | _, _, π, .upair c₁ c₂, xs => by simp only [rename, eval, eval_rename π c₁, eval_rename π c₂]
  | _, _, π, .biUnion b g, xs => by
      have hb := eval_rename π b xs
      dsimp only [rename]; rw [NormRud.eval, NormRud.eval]; ext w; rw [mem_iUnion, mem_iUnion]
      have harg : ∀ y : ZFSet.{u},
          (g.rename (Fin.cons 0 (Fin.succ ∘ π))).eval (Fin.cons y xs) =
            g.eval (Fin.cons y (xs ∘ π)) := fun y ↦ by
        rw [eval_rename]; exact congrArg g.eval (funext (Fin.cases rfl fun _ ↦ rfl))
      exact ⟨fun ⟨z, hz⟩ ↦ ⟨⟨z.val, hb ▸ z.property⟩, harg z.val ▸ hz⟩,
        fun ⟨z, hz⟩ ↦ ⟨⟨z.val, hb.symm ▸ z.property⟩, (harg z.val).symm ▸ hz⟩⟩

private def NormRud.subst : {k n : ℕ} → NormRud k → (Fin k → NormRud n) → NormRud n
  | _, _, .empty, _ => .empty
  | _, _, .proj i, hs => hs i
  | _, _, .sdiff c₁ c₂, hs => .sdiff (subst c₁ hs) (subst c₂ hs)
  | _, _, .upair c₁ c₂, hs => .upair (subst c₁ hs) (subst c₂ hs)
  | _, _, .biUnion b g, hs =>
      .biUnion (subst b hs) (subst g (Fin.cons (.proj 0) (fun j ↦ (hs j).rename Fin.succ)))

private lemma NormRud.eval_subst :
    ∀ {k n : ℕ} (c : NormRud k) (hs : Fin k → NormRud n) (xs : Fin n → ZFSet.{u}),
      (c.subst hs).eval xs = c.eval (fun j ↦ (hs j).eval xs)
  | _, _, .empty, _, _ => rfl
  | _, _, .proj _, _, _ => rfl
  | _, _, .sdiff c₁ c₂, hs, xs => by simp only [subst, eval, eval_subst c₁, eval_subst c₂]
  | _, _, .upair c₁ c₂, hs, xs => by simp only [subst, eval, eval_subst c₁, eval_subst c₂]
  | _, _, .biUnion b g, hs, xs => by
      have hb := eval_subst b hs xs
      dsimp only [subst]; rw [NormRud.eval, NormRud.eval]; ext w; rw [mem_iUnion, mem_iUnion]
      have harg : ∀ y : ZFSet.{u},
          (g.subst (Fin.cons (.proj 0) (fun j ↦ (hs j).rename Fin.succ))).eval (Fin.cons y xs) =
            g.eval (Fin.cons y (fun j ↦ (hs j).eval xs)) := fun y ↦ by
        rw [eval_subst]
        refine congrArg g.eval (funext (Fin.cases rfl fun j' ↦ ?_))
        simpa using eval_rename Fin.succ (hs j') (Fin.cons y xs)
      exact ⟨fun ⟨z, hz⟩ ↦ ⟨⟨z.val, hb ▸ z.property⟩, harg z.val ▸ hz⟩,
        fun ⟨z, hz⟩ ↦ ⟨⟨z.val, hb.symm ▸ z.property⟩, (harg z.val).symm ▸ hz⟩⟩

private def toNormRud : {n : ℕ} → RudCode n → NormRud n
  | _, .empty => .empty
  | _, .proj i => .proj i
  | _, .sdiff c₁ c₂ => .sdiff (toNormRud c₁) (toNormRud c₂)
  | _, .upair c₁ c₂ => .upair (toNormRud c₁) (toNormRud c₂)
  | _, .comp g hs => (toNormRud g).subst (fun j ↦ toNormRud (hs j))
  | _, .biUnion g => .biUnion (.proj 0) ((toNormRud g).rename (Fin.cons 0 (Fin.succ ∘ Fin.succ)))

private lemma eval_toNormRud :
    ∀ {n : ℕ} (c : RudCode n) (xs : Fin n → ZFSet.{u}), (toNormRud c).eval xs = c.eval xs
  | _, .empty, _ => rfl
  | _, .proj _, _ => rfl
  | _, .sdiff c₁ c₂, xs => by
      simp [toNormRud, NormRud.eval, eval_sdiff, eval_toNormRud c₁, eval_toNormRud c₂]
  | _, .upair c₁ c₂, xs => by
      simp [toNormRud, NormRud.eval, eval_upair, eval_toNormRud c₁, eval_toNormRud c₂]
  | _, .comp g hs, xs => by
      simp only [toNormRud, eval_comp, NormRud.eval_subst, eval_toNormRud g]
      exact congrArg g.eval (funext fun j ↦ eval_toNormRud (hs j) xs)
  | _, .biUnion g, xs => by
      dsimp only [toNormRud]; rw [NormRud.eval, eval_biUnion]
      ext w; rw [mem_iUnion, mem_iUnion]
      refine ⟨fun ⟨z, hz⟩ ↦ ⟨⟨z.val, z.property⟩, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨⟨z.val, z.property⟩, ?_⟩⟩
      · rw [NormRud.eval_rename, eval_toNormRud g] at hz
        exact (congrArg (w ∈ g.eval ·) (funext (Fin.cases rfl fun _ ↦ rfl))).mp hz
      · rw [NormRud.eval_rename, eval_toNormRud g]
        exact (congrArg (w ∈ g.eval ·) (funext (Fin.cases rfl fun _ ↦ rfl))).mpr hz

private def NormRud.memFormula : {n : ℕ} → NormRud n → Language.set.Formula (Fin n ⊕ Unit)
  | _, .empty => ⊥
  | _, .proj i => (Term.var (Sum.inl (Sum.inr ()))).bdMem (Term.var (Sum.inl (Sum.inl i)))
  | _, .sdiff c₁ c₂ => memFormula c₁ ⊓ (memFormula c₂).not
  | n, .upair c₁ c₂ =>
      let eqOf (φ : Language.set.Formula (Fin n ⊕ Unit)) : Language.set.Formula (Fin n ⊕ Unit) :=
        (((Term.var (Sum.inr 0)).bdMem (Term.var (Sum.inl (Sum.inr ())))).iff
          (formulaToBounded (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ ↦ Sum.inr 0)) φ)).all
      eqOf (memFormula c₁) ⊔ eqOf (memFormula c₂)
  | n, .biUnion b g =>
      let bForm : Language.set.BoundedFormula (Fin n ⊕ Unit) 1 :=
        formulaToBounded (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ ↦ Sum.inr 0)) (memFormula b)
      let gForm : Language.set.BoundedFormula (Fin n ⊕ Unit) 1 :=
        formulaToBounded
          (Sum.elim (Fin.cases (Sum.inr 0) (Sum.inl ∘ Sum.inl)) (Sum.inl ∘ Sum.inr)) (memFormula g)
      (bForm ⊓ gForm).ex

private def NormRud.SubSub (M : ZFSet.{u}) : {n : ℕ} → NormRud n → (Fin n → ZFSet.{u}) → Prop
  | _, .empty, _ => True
  | _, .proj _, _ => True
  | _, .sdiff c₁ c₂, xs => SubSub M c₁ xs ∧ SubSub M c₂ xs
  | _, .upair c₁ c₂, xs =>
      SubSub M c₁ xs ∧ SubSub M c₂ xs ∧ c₁.eval xs ⊆ M ∧ c₂.eval xs ⊆ M
  | _, .biUnion b g, xs =>
      SubSub M b xs ∧ b.eval xs ⊆ M ∧ ∀ z : b.eval xs, SubSub M g (Fin.cons z.val xs)

private lemma NormRud.subSub_mono {M N : ZFSet.{u}} (hMN : M ⊆ N) :
    ∀ {n : ℕ} (c : NormRud n) {xs : Fin n → ZFSet.{u}}, c.SubSub M xs → c.SubSub N xs
  | _, .empty, _, _ => trivial
  | _, .proj _, _, _ => trivial
  | _, .sdiff c₁ c₂, _, h => ⟨subSub_mono hMN c₁ h.1, subSub_mono hMN c₂ h.2⟩
  | _, .upair c₁ c₂, _, h =>
      ⟨subSub_mono hMN c₁ h.1, subSub_mono hMN c₂ h.2.1, h.2.2.1.trans hMN, h.2.2.2.trans hMN⟩
  | _, .biUnion b g, _, h =>
      ⟨subSub_mono hMN b h.1, h.2.1.trans hMN, fun z ↦ subSub_mono hMN g (h.2.2 z)⟩

private lemma NormRud.realize_memFormula {M : ZFSet.{u}} (hM : M.IsTransitive) :
    ∀ {n : ℕ} (c : NormRud n) (xs : Fin n → (M : ZFClass.{u})),
      c.SubSub M (Subtype.val ∘ xs) → ∀ w : (M : ZFClass.{u}),
        c.memFormula.Realize (Sum.elim xs (fun _ : Unit ↦ w)) ↔
          w.val ∈ c.eval (Subtype.val ∘ xs) := by
  intro n c; induction c with
  | empty => intro _ _ _; simp [NormRud.memFormula, NormRud.eval]
  | proj _ => intro _ _ _; exact Iff.rfl
  | sdiff c₁ c₂ ih₁ ih₂ =>
    intro xs ⟨h₁, h₂⟩ w
    simp only [NormRud.memFormula, Formula.realize_inf, Formula.realize_not, NormRud.eval,
      mem_sdiff, ih₁ xs h₁ w, ih₂ xs h₂ w]
  | upair c₁ c₂ ih₁ ih₂ =>
    intro xs ⟨h₁, h₂, hs₁, hs₂⟩ w
    have heq_case : ∀ (d : NormRud _)
        (ihd : ∀ w : (M : ZFClass.{u}), d.memFormula.Realize (Sum.elim xs fun _ : Unit ↦ w) ↔
          w.val ∈ d.eval (Subtype.val ∘ xs))
        (hsd : d.eval (Subtype.val ∘ xs) ⊆ M),
        Formula.Realize
          (((Term.var (Sum.inr 0)).bdMem (Term.var (Sum.inl (Sum.inr ())))).iff
            (formulaToBounded (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ ↦ Sum.inr 0)) d.memFormula)).all
          (Sum.elim xs (fun _ : Unit ↦ w)) ↔ w.val = d.eval (Subtype.val ∘ xs) := fun d ihd hsd ↦ by
      simp only [Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_iff,
        realize_formulaToBounded, Term.realize_bdMem, ZFClass.relMap_memSymb,
        Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
      have hsnoc0 : ∀ u : (M : ZFClass.{u}),
          Fin.snoc (α := fun _ ↦ (M : ZFClass.{u})) default u 0 = u := fun u ↦ by
        change Fin.snoc (α := fun _ ↦ (M : ZFClass.{u})) default u (Fin.last 0) = u
        rw [Fin.snoc_last]
      have hstep : ∀ u : (M : ZFClass.{u}),
          d.memFormula.Realize (Sum.elim (Sum.elim xs fun _ : Unit ↦ w)
            (Fin.snoc (default : Fin 0 → (M : ZFClass.{u})) u) ∘
            Sum.elim (Sum.inl ∘ Sum.inl) fun _ ↦ Sum.inr 0) ↔
            u.val ∈ d.eval (Subtype.val ∘ xs) := fun u ↦ by
        refine (iff_of_eq (congrArg (Formula.Realize d.memFormula) (funext fun x ↦ ?_))).trans
          (ihd u)
        exact x.casesOn (fun _ ↦ rfl) fun _ ↦ hsnoc0 u
      refine ⟨fun hall ↦ ?_, fun heq u ↦ ?_⟩
      · ext u
        exact ⟨fun huw ↦
          (hstep ⟨u, hM.mem_trans huw w.property⟩).mp
              ((hall ⟨u, hM.mem_trans huw w.property⟩).mp huw),
          fun hud ↦ (hall ⟨u, hsd hud⟩).mpr ((hstep ⟨u, hsd hud⟩).mpr hud)⟩
      · rw [congrArg Subtype.val (hsnoc0 u), heq]; exact (hstep u).symm
    dsimp only [NormRud.memFormula]
    rw [Formula.realize_sup, heq_case c₁ (ih₁ xs h₁) hs₁, heq_case c₂ (ih₂ xs h₂) hs₂,
      NormRud.eval, mem_insert_iff, mem_singleton]
  | biUnion b g ihb ihg =>
    intro xs ⟨hb, hsb, hg⟩ w
    simp only [NormRud.memFormula, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_formulaToBounded, NormRud.eval, mem_iUnion]
    have hsnoc0 : ∀ z : (M : ZFClass.{u}),
        Fin.snoc (α := fun _ ↦ (M : ZFClass.{u})) default z 0 = z := fun z ↦ by
      change Fin.snoc (α := fun _ ↦ (M : ZFClass.{u})) default z (Fin.last 0) = z
      rw [Fin.snoc_last]
    have hb_step : ∀ z : (M : ZFClass.{u}),
        b.memFormula.Realize (Sum.elim (Sum.elim xs fun _ : Unit ↦ w)
          (Fin.snoc (default : Fin 0 → (M : ZFClass.{u})) z) ∘
          Sum.elim (Sum.inl ∘ Sum.inl) fun _ ↦ Sum.inr 0) ↔
          z.val ∈ b.eval (Subtype.val ∘ xs) := fun z ↦ by
      refine (iff_of_eq (congrArg (Formula.Realize b.memFormula) (funext fun x ↦ ?_))).trans
        (ihb xs hb z)
      exact x.casesOn (fun _ ↦ rfl) fun _ ↦ hsnoc0 z
    have hg_step : ∀ (z : (M : ZFClass.{u})) (hz : z.val ∈ b.eval (Subtype.val ∘ xs)),
        g.memFormula.Realize (Sum.elim (Sum.elim xs fun _ : Unit ↦ w)
          (Fin.snoc (default : Fin 0 → (M : ZFClass.{u})) z) ∘
          Sum.elim (Fin.cases (Sum.inr 0) (Sum.inl ∘ Sum.inl)) (Sum.inl ∘ Sum.inr)) ↔
          w.val ∈ g.eval (Fin.cons z.val (Subtype.val ∘ xs)) := fun z hz ↦ by
      have hcons : Subtype.val ∘ Fin.cons z xs = Fin.cons z.val (Subtype.val ∘ xs) :=
        funext (Fin.cases rfl fun _ ↦ rfl)
      have hrel := ihg (Fin.cons z xs) (hcons.symm ▸ hg ⟨z.val, hz⟩) w
      rw [hcons] at hrel
      refine (iff_of_eq (congrArg (Formula.Realize g.memFormula) (funext fun x ↦ ?_))).trans hrel
      exact x.casesOn (Fin.cases (hsnoc0 z) fun _ ↦ rfl) fun _ ↦ rfl
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hzb, hzg⟩
      have hz : z.val ∈ b.eval (Subtype.val ∘ xs) := (hb_step z).mp hzb
      exact ⟨⟨z.val, hz⟩, (hg_step z hz).mp hzg⟩
    · rintro ⟨⟨z, hz⟩, hw⟩
      let zM : (M : ZFClass.{u}) := ⟨z, hsb hz⟩
      exact ⟨zM, (hb_step zM).mpr hz, (hg_step zM hz).mpr hw⟩

private lemma NormRud.eval_mem_definablePowerset {M : ZFSet.{u}} (hM : M.IsTransitive)
    {n : ℕ} (d : NormRud n) {xs : Fin n → ZFSet.{u}}
    (hxs : ∀ i, xs i ∈ M) (hd : d.SubSub M xs) (hsub : d.eval xs ⊆ M) :
    d.eval xs ∈ M.definablePowerset := by
  let xsM : Fin n → (M : ZFClass.{u}) := fun i ↦ ⟨xs i, hxs i⟩
  let φ : Language.set.Formula ((M : ZFClass.{u}) ⊕ Fin 1) :=
    Formula.relabel (Sum.elim (fun i ↦ Sum.inl (xsM i)) (fun _ ↦ Sum.inr 0)) d.memFormula
  refine mem_definablePowerset_iff.mpr ⟨hsub, φ, fun w ↦ ?_⟩
  rw [Formula.realize_relabel]
  have hxs_eq : Subtype.val ∘ xsM = xs := rfl
  have hrel := NormRud.realize_memFormula hM d xsM (hxs_eq ▸ hd) w
  rw [hxs_eq] at hrel
  exact hrel.symm.trans (iff_of_eq (congrArg (Formula.Realize d.memFormula)
    (by ext (_ | _) <;> rfl)))

private def NormRud.sBound : {n : ℕ} → NormRud n → ℕ
  | _, .empty => 0
  | _, .proj _ => 0
  | _, .sdiff c₁ c₂ => max (sBound c₁) (sBound c₂)
  | _, .upair c₁ c₂ => max (sBound c₁) (sBound c₂) + 1
  | _, .biUnion b g => sBound b + sBound g

private lemma NormRud.subSub_and_subset_constructible {n : ℕ} (c : NormRud n) :
    ∀ {β : Ordinal.{u}} (xs : Fin n → ZFSet.{u}), (∀ i, xs i ∈ constructible β) →
      c.SubSub (constructible (β + c.sBound)) xs ∧ c.eval xs ⊆ constructible (β + c.sBound) := by
  induction c with
  | empty => intro _ _ _; exact ⟨trivial, empty_subset _⟩
  | proj i =>
    intro β xs hxs; refine ⟨trivial, ?_⟩
    change xs i ⊆ constructible (β + 0)
    simpa using (isTransitive_constructible β).subset_of_mem (hxs i)
  | sdiff c₁ c₂ ih₁ ih₂ =>
    intro β xs hxs
    obtain ⟨hs₁, hsub₁⟩ := ih₁ xs hxs; obtain ⟨hs₂, _⟩ := ih₂ xs hxs
    have h₁ := constructible_subset_of_le
      (add_le_add_right (Nat.cast_le.mpr (le_max_left c₁.sBound c₂.sBound)) β)
    have h₂ := constructible_subset_of_le
      (add_le_add_right (Nat.cast_le.mpr (le_max_right c₁.sBound c₂.sBound)) β)
    exact ⟨⟨subSub_mono h₁ c₁ hs₁, subSub_mono h₂ c₂ hs₂⟩,
      fun _ hz ↦ h₁ (hsub₁ (mem_sdiff.mp hz).1)⟩
  | upair c₁ c₂ ih₁ ih₂ =>
    intro β xs hxs; let d := max c₁.sBound c₂.sBound
    obtain ⟨hs₁, hsub₁⟩ := ih₁ xs hxs; obtain ⟨hs₂, hsub₂⟩ := ih₂ xs hxs
    have h₁ := constructible_subset_of_le
      (add_le_add_right (Nat.cast_le.mpr (le_max_left c₁.sBound c₂.sBound)) β)
    have h₂ := constructible_subset_of_le
      (add_le_add_right (Nat.cast_le.mpr (le_max_right c₁.sBound c₂.sBound)) β)
    let M := constructible (β + (d : Ordinal.{u}))
    have hxsM : ∀ i, xs i ∈ M := fun i ↦ constructible_subset_of_le le_self_add (hxs i)
    have hm₁ : c₁.eval xs ∈ constructible (β + (d : Ordinal.{u}) + 1) :=
      constructible_add_one _ ▸ eval_mem_definablePowerset (isTransitive_constructible _)
        c₁ hxsM (subSub_mono h₁ c₁ hs₁) (hsub₁.trans h₁)
    have hm₂ : c₂.eval xs ∈ constructible (β + (d : Ordinal.{u}) + 1) :=
      constructible_add_one _ ▸ eval_mem_definablePowerset (isTransitive_constructible _)
        c₂ hxsM (subSub_mono h₂ c₂ hs₂) (hsub₂.trans h₂)
    have heq : β + ((d + 1 : ℕ) : Ordinal.{u}) = β + (d : Ordinal.{u}) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    have hle : M ⊆ constructible (β + ((d + 1 : ℕ) : Ordinal.{u})) :=
      constructible_subset_of_le (heq ▸ le_self_add)
    refine ⟨⟨subSub_mono (h₁.trans hle) c₁ hs₁, subSub_mono (h₂.trans hle) c₂ hs₂,
      hsub₁.trans (h₁.trans hle), hsub₂.trans (h₂.trans hle)⟩, ?_⟩
    intro w hw; rw [NormRud.eval, mem_insert_iff, mem_singleton] at hw
    change w ∈ constructible (β + ((d + 1 : ℕ) : Ordinal.{u})); rw [heq]
    exact hw.elim (fun h ↦ h ▸ hm₁) (fun h ↦ h ▸ hm₂)
  | biUnion b g ihb ihg =>
    intro β xs hxs
    obtain ⟨hsb, hsub_b⟩ := ihb xs hxs
    have heq : β + ((b.sBound + g.sBound : ℕ) : Ordinal.{u}) =
        β + (b.sBound : Ordinal.{u}) + (g.sBound : Ordinal.{u}) := by rw [Nat.cast_add, ← add_assoc]
    have hle : constructible (β + (b.sBound : Ordinal.{u})) ⊆
        constructible (β + ((b.sBound + g.sBound : ℕ) : Ordinal.{u})) :=
      constructible_subset_of_le (heq ▸ le_self_add)
    have hg_all : ∀ z : b.eval xs,
        g.SubSub (constructible (β + (b.sBound : Ordinal.{u}) + (g.sBound : Ordinal.{u})))
          (Fin.cons z.val xs) ∧
        g.eval (Fin.cons z.val xs) ⊆
          constructible (β + (b.sBound : Ordinal.{u}) + (g.sBound : Ordinal.{u})) := fun z ↦
      ihg (Fin.cons z.val xs)
        (Fin.cases (hsub_b z.property) fun i ↦ constructible_subset_of_le le_self_add (hxs i))
    refine ⟨⟨subSub_mono hle b hsb, hsub_b.trans hle, fun z ↦ heq.symm ▸ (hg_all z).1⟩, ?_⟩
    intro w hw; obtain ⟨z, hwz⟩ := mem_iUnion.mp hw
    change w ∈ constructible (β + ((b.sBound + g.sBound : ℕ) : Ordinal.{u}))
    rw [heq]; exact (hg_all z).2 hwz

private lemma eval_mem_constructible_add {n : ℕ} (c : RudCode n) {α : Ordinal.{u}}
    {xs : Fin n → ZFSet.{u}} (hxs : ∀ i, xs i ∈ constructible α) :
    c.eval xs ∈ constructible (α + ((toNormRud c).sBound + 1 : ℕ)) := by
  let d := toNormRud c
  obtain ⟨hd, hsub⟩ := NormRud.subSub_and_subset_constructible d xs hxs
  have hmem : d.eval xs ∈ constructible (α + (d.sBound : Ordinal.{u}) + 1) :=
    constructible_add_one _ ▸ NormRud.eval_mem_definablePowerset (isTransitive_constructible _)
      d (fun i ↦ constructible_subset_of_le le_self_add (hxs i)) hd hsub
  rw [← eval_toNormRud c xs, Nat.cast_add, Nat.cast_one, ← add_assoc]
  exact hmem

end RudCode
/-- **Constructible Stage Bound for Rudimentary Closure**: for every ordinal `α` and set
`u ⊆ constructible α`, one has `rudClosure u ⊆ constructible (α + Ordinal.omega0)`. -/
theorem rudClosure_subset_constructible_add_omega0 {α : Ordinal.{u}} {u : ZFSet.{u}}
    (hu : u ⊆ constructible α) : rudClosure u ⊆ constructible (α + Ordinal.omega0) := by
  intro z hz; obtain ⟨_, c, xs, hxs, rfl⟩ := mem_rudClosure_iff_exists_rudCode.mp hz
  exact constructible_subset_of_le (add_le_add_right (Ordinal.natCast_lt_omega0 _).le α)
    (RudCode.eval_mem_constructible_add c fun i ↦ hu (hxs i))

/-- The empty set `∅` is not rudimentarily closed (since `∅ ∉ ∅`). -/
theorem not_isRudClosedSet_empty : ¬ (∅ : ZFSet.{u}).IsRudClosedSet :=
  fun h ↦ notMem_empty ∅ h.empty_mem

/-- The nonempty set `{∅}` is not rudimentarily closed (since `{{∅}} ∉ {∅}`). -/
theorem not_isRudClosedSet_singleton_empty : ¬ ({∅} : ZFSet.{u}).IsRudClosedSet := fun h ↦ by
  have h0 : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := mem_singleton.mpr rfl
  exact mem_irrefl ({∅} : ZFSet.{u}) (h.singleton_mem h0)

/-- **Cantor's Non-Rudimentarity of `powerset`**: unary `powerset` is not rudimentary. -/
theorem not_isRudimentary_powerset :
    ¬ IsRudimentary (fun xs : Fin 1 → ZFSet.{u} ↦ (xs 0).powerset) := by
  intro hpow
  let u : ZFSet.{u} := insert ZFSet.omega ZFSet.omega
  have hpow_mem : (ZFSet.omega : ZFSet.{u}).powerset ∈ rudClosure u :=
    (isRudClosedSet_rudClosure u) hpow ![ZFSet.omega]
      (Fin.forall_fin_one.mpr (subset_rudClosure u (mem_insert ZFSet.omega ZFSet.omega)))
  have hpow_sub : (ZFSet.omega : ZFSet.{u}).powerset ⊆ rudClosure u :=
    isTransitive_omega.isTransitive_rudClosure_insert.subset_of_mem hpow_mem
  have hcard_omega : (ZFSet.omega : ZFSet.{u}).card = ℵ₀ := by
    rw [omega_eq_toZFSet_omega0, Ordinal.card_toZFSet, Ordinal.card_omega0]
  have hcard_u : u.card ≤ ℵ₀ :=
    card_insert_le.trans (hcard_omega ▸ (Cardinal.add_eq_left le_rfl one_le_aleph0).le)
  have hpow_le : (ZFSet.omega : ZFSet.{u}).powerset.card ≤ ℵ₀ :=
    (card_mono hpow_sub).trans ((card_rudClosure_le u).trans (max_le le_rfl hcard_u))
  rw [card_powerset, hcard_omega] at hpow_le
  exact (Cardinal.cantor ℵ₀).not_ge hpow_le

/-- Non-vacuity witness: there exists a nonempty rudimentarily closed ZFC set (`V_ω`). -/
theorem exists_nonempty_isRudClosedSet : ∃ m : ZFSet.{u}, m.Nonempty ∧ m.IsRudClosedSet :=
  ⟨vonNeumann Ordinal.omega0, ⟨∅, isRudClosedSet_vonNeumann_omega0.empty_mem⟩,
    isRudClosedSet_vonNeumann_omega0⟩

/-- Non-tautology witness: there exists a nonempty ZFC set (`{∅}`) that is not rudimentarily
closed. -/
theorem exists_nonempty_not_isRudClosedSet : ∃ m : ZFSet.{u}, m.Nonempty ∧ ¬ m.IsRudClosedSet :=
  ⟨{∅}, singleton_nonempty ∅, not_isRudClosedSet_singleton_empty⟩

/-- Non-vacuity witness: there exists a unary rudimentary operation on `ZFSet.{u}`. -/
theorem exists_isRudimentary : ∃ F : (Fin 1 → ZFSet.{u}) → ZFSet.{u}, IsRudimentary F :=
  ⟨fun xs ↦ xs 0, IsRudimentary.proj 0⟩

/-- Non-tautology witness: there exists a unary operation on `ZFSet.{u}` that is not rudimentary. -/
theorem exists_not_isRudimentary : ∃ F : (Fin 1 → ZFSet.{u}) → ZFSet.{u}, ¬ IsRudimentary F :=
  ⟨fun xs ↦ (xs 0).powerset, not_isRudimentary_powerset⟩

end ZFSet
