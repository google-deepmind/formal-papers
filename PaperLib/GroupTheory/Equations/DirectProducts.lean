module

public import PaperLib.GroupTheory.Equations.EquationReduction
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.Basic.Finite.Sum

/-!
# Direct-Product Transfer for `DP(G, ab)` and Decidable Base Witnesses

Proves direct-product undecidability transfer: if either
factor of a direct product `G₁ × G₂` has an undecidable Diophantine problem with abelianisation
constraints (`DP(Gᵢ, ab)`), then so does `G₁ × G₂` relative to any finite generating set. Also
provides the (under standard Lean axioms) decidable base `isDecidableDPAb_punit` and nontrivial
satisfiability /
unsatisfiability witnesses over `FreeGroup (Fin 2)` and `ℤ`.

## Main declarations

- **Product generating sets & direct-product transfer**:
  `Group.Generators.prod`, `isDecidableDPAb_of_prod_left`, `isDecidableDPAb_of_prod_right`,
  `not_isDecidableDPAb_prod_of_left`, `not_isDecidableDPAb_prod_of_right`,
  `not_isDecidableDPAb_of_prod_left_finite`, `not_isDecidableDPAb_of_prod_right_finite`.
- **Decidable base and (under standard Lean axioms) separation witnesses**: `isDecidableDPAb_punit`,
  `exists_satisfiable_and_unsatisfiable_abelian_freeGroup2`,
  `exists_satisfiable_and_unsatisfiable_ring_int`.

## References

* Laura Ciobanu, Albert Garreta, *Group equations with abelian predicates*, arXiv:2204.13946
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Encodable

namespace Group.Generators

/-- Canonical generating family of a direct product `G₁ × G₂` from generating families of `G₁` and
`G₂`. -/
def prod {G₁ G₂ ι₁ ι₂ : Type*} [Group G₁] [Group G₂]
    (P₁ : Group.Generators G₁ ι₁) (P₂ : Group.Generators G₂ ι₂) :
    Group.Generators (G₁ × G₂) (ι₁ ⊕ ι₂) where
  val := Sum.elim (fun a ↦ (P₁.val a, 1)) (fun b ↦ (1, P₂.val b))
  closure_eq_top := by
    rw [eq_top_iff]
    rintro ⟨g₁, g₂⟩ -
    have h₁ : (g₁, (1 : G₂)) ∈ Subgroup.closure (Set.range (Sum.elim (fun a ↦ (P₁.val a, (1 : G₂)))
        (fun b ↦ ((1 : G₁), P₂.val b)))) := by
      have hg₁ : g₁ ∈ Subgroup.closure (Set.range P₁.val) := by
        rw [P₁.closure_eq_top]; trivial
      induction hg₁ using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        exact Subgroup.subset_closure ⟨.inl a, rfl⟩
      | one => exact Subgroup.one_mem _
      | mul x y _ _ ihx ihy => simpa [Prod.mk_mul_mk] using Subgroup.mul_mem _ ihx ihy
      | inv x _ ihx => simpa using Subgroup.inv_mem _ ihx
    have h₂ : ((1 : G₁), g₂) ∈ Subgroup.closure (Set.range (Sum.elim (fun a ↦ (P₁.val a, (1 : G₂)))
        (fun b ↦ ((1 : G₁), P₂.val b)))) := by
      have hg₂ : g₂ ∈ Subgroup.closure (Set.range P₂.val) := by
        rw [P₂.closure_eq_top]; trivial
      induction hg₂ using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨b, rfl⟩ := hy
        exact Subgroup.subset_closure ⟨.inr b, rfl⟩
      | one => exact Subgroup.one_mem _
      | mul x y _ _ ihx ihy => simpa [Prod.mk_mul_mk] using Subgroup.mul_mem _ ihx ihy
      | inv y _ ihy => simpa using Subgroup.inv_mem _ ihy
    simpa [Prod.mk_mul_mk] using Subgroup.mul_mem _ h₁ h₂

@[simp, grind =] theorem prod_val_inl {G₁ G₂ ι₁ ι₂ : Type*} [Group G₁] [Group G₂]
    (P₁ : Group.Generators G₁ ι₁) (P₂ : Group.Generators G₂ ι₂) (a : ι₁) :
    (P₁.prod P₂).val (.inl a) = (P₁.val a, 1) := rfl

@[simp, grind =] theorem prod_val_inr {G₁ G₂ ι₁ ι₂ : Type*} [Group G₁] [Group G₂]
    (P₁ : Group.Generators G₁ ι₁) (P₂ : Group.Generators G₂ ι₂) (b : ι₂) :
    (P₁.prod P₂).val (.inr b) = (1, P₂.val b) := rfl

end Group.Generators

/-- **Direct-Product Transfer (Left Factor)**: if
`DP(G₁ × G₂, ab)` is decidable relative to `P₁.prod P₂`, then `DP(G₁, ab)` is decidable relative
to `P₁`. -/
theorem isDecidableDPAb_of_prod_left {G₁ G₂ ι₁ ι₂ : Type*} [Group G₁] [Group G₂]
    [Primcodable ι₁] [Primcodable ι₂]
    (P₁ : Group.Generators G₁ ι₁) (P₂ : Group.Generators G₂ ι₂)
    (h : IsDecidableDPAb (P₁.prod P₂)) : IsDecidableDPAb P₁ := by
  let g : ι₁ ⊕ ℕ → (ι₁ ⊕ ι₂) ⊕ ℕ := Sum.map Sum.inl id
  let trW : GroupEqWord ι₁ →* GroupEqWord (ι₁ ⊕ ι₂) := FreeGroup.map g
  let trA : GroupRelAtom ι₁ → GroupRelAtom (ι₁ ⊕ ι₂) := fun a ↦ ⟨a.rel, a.args.map trW⟩
  let trC : GroupEqClause ι₁ → GroupEqClause (ι₁ ⊕ ι₂) :=
    fun c ↦ ⟨c.eqs.map trW, c.atoms.map trA⟩
  have hg : Computable g :=
    ((Primrec.sumCasesOn Primrec.id
      (Primrec.sumInl.comp (Primrec.sumInl.comp Primrec.snd)).to₂
      (Primrec.sumInr.comp Primrec.snd).to₂).of_eq fun x ↦ by cases x <;> rfl).to_comp
  have htrW : Computable trW :=
    (FreeGroup.computable_lift (FreeGroup.computable_of.comp hg)).of_eq fun w ↦ by
      dsimp only [trW]; rw [FreeGroup.map_eq_lift]; rfl
  have htrA : Computable trA :=
    GroupRelAtom.primrec₂_mk.to_comp.comp GroupRelAtom.primrec_rel.to_comp
      (Computable.list_map GroupRelAtom.primrec_args.to_comp (htrW.comp Computable.snd).to₂)
  have htrC : Computable trC :=
    GroupEqClause.primrec₂_mk.to_comp.comp
      (Computable.list_map GroupEqClause.primrec_eqs.to_comp (htrW.comp Computable.snd).to₂)
      (Computable.list_map GroupEqClause.primrec_atoms.to_comp (htrA.comp Computable.snd).to₂)
  have heval_inl (σ₁ : ℕ → G₁) (w : GroupEqWord ι₁) :
      GroupEqWord.eval (P₁.prod P₂) (fun v ↦ (σ₁ v, 1)) (trW w) =
        (GroupEqWord.eval P₁ σ₁ w, 1) := by
    rw [GroupEqWord.eval_def, GroupEqWord.eval_def]
    change ((FreeGroup.lift _).comp (FreeGroup.map g)) w =
      (MonoidHom.inl G₁ G₂).comp (FreeGroup.lift (Sum.elim P₁.val σ₁)) w
    congr 1; apply FreeGroup.ext_hom; intro x; cases x <;> simp [g, FreeGroup.map.of]
  have heval_fst (σ : ℕ → G₁ × G₂) (w : GroupEqWord ι₁) :
      (GroupEqWord.eval (P₁.prod P₂) σ (trW w)).1 =
        GroupEqWord.eval P₁ (fun v ↦ (σ v).1) w := by
    rw [GroupEqWord.eval_def, GroupEqWord.eval_def]
    change ((MonoidHom.fst G₁ G₂).comp ((FreeGroup.lift _).comp (FreeGroup.map g))) w =
      FreeGroup.lift (Sum.elim P₁.val fun v ↦ (σ v).1) w
    congr 1; apply FreeGroup.ext_hom; intro x; cases x <;> simp [g, FreeGroup.map.of]
  refine ComputablePred.computable_of_manyOneReducible ⟨trC, htrC, fun c ↦ ?_⟩ h
  constructor
  · rintro ⟨σ₁, heqs, hatoms⟩
    refine ⟨fun v ↦ (σ₁ v, 1), fun w hw ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
      rw [heval_inl, heqs w₀ hw₀]; rfl
    · obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      have ha₀' := hatoms a₀ ha₀
      rw [GroupRelAtom.satisfies_def, abelianPredSpec_def] at ha₀' ⊢
      rcases a₀ with ⟨rel, args⟩
      cases rel with
      | zero =>
        simp only [trA, List.getElem?_cons_zero, List.length_map] at ha₀' ⊢
        obtain ⟨hlen, hEq⟩ := ha₀'
        refine ⟨hlen, ?_⟩
        simp only [trA, List.getElem_map, heval_inl]
        have hEq' : Group.Abelianization.of (GroupEqWord.eval P₁ σ₁ (args[0]'(by omega))) =
            Group.Abelianization.of (GroupEqWord.eval P₁ σ₁ (args[1]'(by omega))) := hEq
        have hmap := congrArg (Group.Abelianization.map (MonoidHom.inl G₁ G₂)) hEq'
        simpa [Group.Abelianization.map_of] using hmap
      | succ k => simp at ha₀'
  · rintro ⟨σ, heqs, hatoms⟩
    refine ⟨fun v ↦ (σ v).1, fun w hw ↦ ?_, fun a ha ↦ ?_⟩
    · have h1 := heqs (trW w) (List.mem_map.mpr ⟨w, hw, rfl⟩)
      rw [← heval_fst σ w, h1]; rfl
    · have ha' := hatoms (trA a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
      rw [GroupRelAtom.satisfies_def, abelianPredSpec_def] at ha' ⊢
      rcases a with ⟨rel, args⟩
      cases rel with
      | zero =>
        simp only [trA, List.getElem?_cons_zero, List.length_map] at ha' ⊢
        obtain ⟨hlen, hEq⟩ := ha'
        refine ⟨hlen, ?_⟩
        simp only [List.getElem_map] at hEq
        have hmap := congrArg (Group.Abelianization.map (MonoidHom.fst G₁ G₂)) hEq
        simpa [Group.Abelianization.map_of, heval_fst] using hmap
      | succ k => simp [trA] at ha'

/-- **Direct-Product Transfer (Right Factor)**: if
`DP(G₁ × G₂, ab)` is decidable relative to `P₁.prod P₂`, then `DP(G₂, ab)` is decidable relative
to `P₂`. -/
theorem isDecidableDPAb_of_prod_right {G₁ G₂ ι₁ ι₂ : Type*} [Group G₁] [Group G₂]
    [Primcodable ι₁] [Primcodable ι₂]
    (P₁ : Group.Generators G₁ ι₁) (P₂ : Group.Generators G₂ ι₂)
    (h : IsDecidableDPAb (P₁.prod P₂)) : IsDecidableDPAb P₂ := by
  let g : ι₂ ⊕ ℕ → (ι₁ ⊕ ι₂) ⊕ ℕ := Sum.map Sum.inr id
  let trW : GroupEqWord ι₂ →* GroupEqWord (ι₁ ⊕ ι₂) := FreeGroup.map g
  let trA : GroupRelAtom ι₂ → GroupRelAtom (ι₁ ⊕ ι₂) := fun a ↦ ⟨a.rel, a.args.map trW⟩
  let trC : GroupEqClause ι₂ → GroupEqClause (ι₁ ⊕ ι₂) :=
    fun c ↦ ⟨c.eqs.map trW, c.atoms.map trA⟩
  have hg : Computable g :=
    ((Primrec.sumCasesOn Primrec.id
      (Primrec.sumInl.comp (Primrec.sumInr.comp Primrec.snd)).to₂
      (Primrec.sumInr.comp Primrec.snd).to₂).of_eq fun x ↦ by cases x <;> rfl).to_comp
  have htrW : Computable trW :=
    (FreeGroup.computable_lift (FreeGroup.computable_of.comp hg)).of_eq fun w ↦ by
      dsimp only [trW]; rw [FreeGroup.map_eq_lift]; rfl
  have htrA : Computable trA :=
    GroupRelAtom.primrec₂_mk.to_comp.comp GroupRelAtom.primrec_rel.to_comp
      (Computable.list_map GroupRelAtom.primrec_args.to_comp (htrW.comp Computable.snd).to₂)
  have htrC : Computable trC :=
    GroupEqClause.primrec₂_mk.to_comp.comp
      (Computable.list_map GroupEqClause.primrec_eqs.to_comp (htrW.comp Computable.snd).to₂)
      (Computable.list_map GroupEqClause.primrec_atoms.to_comp (htrA.comp Computable.snd).to₂)
  have heval_inr (σ₂ : ℕ → G₂) (w : GroupEqWord ι₂) :
      GroupEqWord.eval (P₁.prod P₂) (fun v ↦ (1, σ₂ v)) (trW w) =
        (1, GroupEqWord.eval P₂ σ₂ w) := by
    rw [GroupEqWord.eval_def, GroupEqWord.eval_def]
    change ((FreeGroup.lift _).comp (FreeGroup.map g)) w =
      (MonoidHom.inr G₁ G₂).comp (FreeGroup.lift (Sum.elim P₂.val σ₂)) w
    congr 1; apply FreeGroup.ext_hom; intro x; cases x <;> simp [g, FreeGroup.map.of]
  have heval_snd (σ : ℕ → G₁ × G₂) (w : GroupEqWord ι₂) :
      (GroupEqWord.eval (P₁.prod P₂) σ (trW w)).2 =
        GroupEqWord.eval P₂ (fun v ↦ (σ v).2) w := by
    rw [GroupEqWord.eval_def, GroupEqWord.eval_def]
    change ((MonoidHom.snd G₁ G₂).comp ((FreeGroup.lift _).comp (FreeGroup.map g))) w =
      FreeGroup.lift (Sum.elim P₂.val fun v ↦ (σ v).2) w
    congr 1; apply FreeGroup.ext_hom; intro x; cases x <;> simp [g, FreeGroup.map.of]
  refine ComputablePred.computable_of_manyOneReducible ⟨trC, htrC, fun c ↦ ?_⟩ h
  constructor
  · rintro ⟨σ₂, heqs, hatoms⟩
    refine ⟨fun v ↦ (1, σ₂ v), fun w hw ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
      rw [heval_inr, heqs w₀ hw₀]; rfl
    · obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      have ha₀' := hatoms a₀ ha₀
      rw [GroupRelAtom.satisfies_def, abelianPredSpec_def] at ha₀' ⊢
      rcases a₀ with ⟨rel, args⟩
      cases rel with
      | zero =>
        simp only [trA, List.getElem?_cons_zero, List.length_map] at ha₀' ⊢
        obtain ⟨hlen, hEq⟩ := ha₀'
        refine ⟨hlen, ?_⟩
        simp only [trA, List.getElem_map, heval_inr]
        have hEq' : Group.Abelianization.of (GroupEqWord.eval P₂ σ₂ (args[0]'(by omega))) =
            Group.Abelianization.of (GroupEqWord.eval P₂ σ₂ (args[1]'(by omega))) := hEq
        have hmap := congrArg (Group.Abelianization.map (MonoidHom.inr G₁ G₂)) hEq'
        simpa [Group.Abelianization.map_of] using hmap
      | succ k => simp at ha₀'
  · rintro ⟨σ, heqs, hatoms⟩
    refine ⟨fun v ↦ (σ v).2, fun w hw ↦ ?_, fun a ha ↦ ?_⟩
    · have h1 := heqs (trW w) (List.mem_map.mpr ⟨w, hw, rfl⟩)
      rw [← heval_snd σ w, h1]; rfl
    · have ha' := hatoms (trA a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
      rw [GroupRelAtom.satisfies_def, abelianPredSpec_def] at ha' ⊢
      rcases a with ⟨rel, args⟩
      cases rel with
      | zero =>
        simp only [trA, List.getElem?_cons_zero, List.length_map] at ha' ⊢
        obtain ⟨hlen, hEq⟩ := ha'
        refine ⟨hlen, ?_⟩
        simp only [List.getElem_map] at hEq
        have hmap := congrArg (Group.Abelianization.map (MonoidHom.snd G₁ G₂)) hEq
        simpa [Group.Abelianization.map_of, heval_snd] using hmap
      | succ k => simp [trA] at ha'

/-- Contrapositive left-factor undecidability transfer for `DP(G₁ × G₂, ab)`. -/
theorem not_isDecidableDPAb_prod_of_left {G₁ G₂ ι₁ ι₂ : Type*} [Group G₁] [Group G₂]
    [Primcodable ι₁] [Primcodable ι₂]
    (P₁ : Group.Generators G₁ ι₁) (P₂ : Group.Generators G₂ ι₂)
    (h : ¬ IsDecidableDPAb P₁) : ¬ IsDecidableDPAb (P₁.prod P₂) :=
  fun hp ↦ h (isDecidableDPAb_of_prod_left P₁ P₂ hp)

/-- Contrapositive right-factor undecidability transfer for `DP(G₁ × G₂, ab)`. -/
theorem not_isDecidableDPAb_prod_of_right {G₁ G₂ ι₁ ι₂ : Type*} [Group G₁] [Group G₂]
    [Primcodable ι₁] [Primcodable ι₂]
    (P₁ : Group.Generators G₁ ι₁) (P₂ : Group.Generators G₂ ι₂)
    (h : ¬ IsDecidableDPAb P₂) : ¬ IsDecidableDPAb (P₁.prod P₂) :=
  fun hp ↦ h (isDecidableDPAb_of_prod_right P₁ P₂ hp)

/-- Direct-product undecidability transfer for any finite
generating set of `G₁ × G₂` when `G₁` has undecidable `DP(G₁, ab)`. -/
theorem not_isDecidableDPAb_of_prod_left_finite {G₁ G₂ ι₁ ι₂ ι : Type*} [Group G₁] [Group G₂]
    [Finite ι₁] [Primcodable ι₁] [Finite ι₂] [Primcodable ι₂] [Finite ι] [Primcodable ι]
    (P₁ : Group.Generators G₁ ι₁) (P₂ : Group.Generators G₂ ι₂)
    (P : Group.Generators (G₁ × G₂) ι)
    (h : ¬ IsDecidableDPAb P₁) : ¬ IsDecidableDPAb P :=
  fun hp ↦ h (isDecidableDPAb_of_prod_left P₁ P₂
    ((isDecidableDPAb_iff_of_generators P (P₁.prod P₂)).mp hp))

/-- Direct-product undecidability transfer for any finite
generating set of `G₁ × G₂` when `G₂` has undecidable `DP(G₂, ab)`. -/
theorem not_isDecidableDPAb_of_prod_right_finite {G₁ G₂ ι₁ ι₂ ι : Type*} [Group G₁] [Group G₂]
    [Finite ι₁] [Primcodable ι₁] [Finite ι₂] [Primcodable ι₂] [Finite ι] [Primcodable ι]
    (P₁ : Group.Generators G₁ ι₁) (P₂ : Group.Generators G₂ ι₂)
    (P : Group.Generators (G₁ × G₂) ι)
    (h : ¬ IsDecidableDPAb P₂) : ¬ IsDecidableDPAb P :=
  fun hp ↦ h (isDecidableDPAb_of_prod_right P₁ P₂
    ((isDecidableDPAb_iff_of_generators P (P₁.prod P₂)).mp hp))

/-- Under standard Lean axioms, decidability of `DP(PUnit, ab)`: every equation holds trivially,
and satisfiability
of a clause reduces to every atom having relation index `0` and arity `2`. -/
theorem isDecidableDPAb_punit {ι : Type*} [Primcodable ι] (P : Group.Generators PUnit ι) :
    IsDecidableDPAb P := by
  let pred : GroupEqClause ι → Bool := fun c ↦
    c.atoms.all fun a ↦ decide (a.rel = 0) && decide (a.args.length = 2)
  have hpred : Primrec pred := by
    have ha : Primrec fun a : GroupRelAtom ι ↦
        decide (a.rel = 0) && decide (a.args.length = 2) :=
      Primrec.and.comp
        (PrimrecPred.decide (Primrec.eq.comp GroupRelAtom.primrec_rel (Primrec.const 0)))
        (PrimrecPred.decide (Primrec.eq.comp
          (Primrec.list_length.comp GroupRelAtom.primrec_args) (Primrec.const 2)))
    have hstep : Primrec₂ fun (_ : GroupEqClause ι) (p : Bool × Bool) ↦ p.1 && p.2 :=
      Primrec₂.mk <| Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
    refine (Primrec.list_foldr
      (Primrec.list_map GroupEqClause.primrec_atoms (ha.comp Primrec.snd).to₂)
      (Primrec.const true) hstep).of_eq fun c ↦ ?_
    suffices h : ∀ L : List (GroupRelAtom ι),
        (L.map fun a ↦ decide (a.rel = 0) && decide (a.args.length = 2)).foldr
          (fun b s ↦ b && s) true =
        L.all fun a ↦ decide (a.rel = 0) && decide (a.args.length = 2) from h c.atoms
    intro L; induction L with
    | nil => rfl
    | cons hd tl ih => simp [ih]
  refine ComputablePred.computable_of_manyOneReducible
    ⟨id, Computable.id, fun c ↦ ?_⟩ (Primrec.eq.comp hpred (Primrec.const true)).computablePred
  simp only [id_eq, pred, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    GroupEqClause.isSatisfiable_def, GroupEqClause.satisfies_def]
  constructor
  · rintro ⟨σ, -, hatoms⟩ a ha
    have ha' := hatoms a ha
    rw [GroupRelAtom.satisfies_def, abelianPredSpec_def] at ha'
    rcases a with ⟨rel, args⟩
    cases rel with
    | zero => exact ⟨rfl, ha'.1⟩
    | succ k => simp at ha'
  · intro h
    refine ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ trivial, fun a ha ↦ ?_⟩
    obtain ⟨hr, hl⟩ := h a ha
    rw [GroupRelAtom.satisfies_def, abelianPredSpec_def, hr]
    exact ⟨hl, Subsingleton.elim _ _⟩

/-- Under standard Lean axioms, separation witness in `FreeGroup (Fin 2)`: there exist both a
satisfiable clause with
a nontrivial abelianisation constraint and an unsatisfiable clause in
`DP(FreeGroup (Fin 2), ab)`. -/
theorem exists_satisfiable_and_unsatisfiable_abelian_freeGroup2
    (P : Group.Generators (FreeGroup (Fin 2)) (Fin 2))
    (hP : P.val = FreeGroup.of) :
    (∃ c : GroupEqClause (Fin 2), c.IsSatisfiable P (abelianPredSpec (FreeGroup (Fin 2)))) ∧
      (∃ c : GroupEqClause (Fin 2), ¬ c.IsSatisfiable P (abelianPredSpec (FreeGroup (Fin 2)))) := by
  let a₀ : GroupEqWord (Fin 2) := FreeGroup.of (.inl 0)
  let a₁ : GroupEqWord (Fin 2) := FreeGroup.of (.inl 1)
  let x₀ : GroupEqWord (Fin 2) := FreeGroup.of (.inr 0)
  refine ⟨⟨⟨[x₀ * (a₀ * a₁)⁻¹], [⟨0, [x₀, a₁ * a₀]⟩]⟩, fun _ ↦ FreeGroup.of 0 * FreeGroup.of 1,
      ?_⟩, ⟨⟨[], [⟨0, [a₀, a₁]⟩]⟩, ?_⟩⟩
  · simp only [GroupEqClause.satisfies_def, List.mem_singleton, forall_eq, GroupEqWord.eval_mul,
      GroupEqWord.eval_inv, GroupEqWord.eval_of_inl, GroupEqWord.eval_of_inr, hP, x₀, a₀, a₁,
      mul_inv_cancel, true_and, GroupRelAtom.satisfies_def, abelianPredSpec_def,
      List.getElem?_cons_zero, List.length_cons, List.length_nil, exists_true_left]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
      List.getElem_cons_succ, GroupEqWord.eval_mul, GroupEqWord.eval_of_inl,
      GroupEqWord.eval_of_inr, hP, map_mul]
    rw [mul_comm]
  · rintro ⟨σ, -, hatom⟩
    have ha := hatom ⟨0, [a₀, a₁]⟩ (by simp)
    rw [GroupRelAtom.satisfies_def, abelianPredSpec_def] at ha
    simp only [List.getElem?_cons_zero] at ha
    obtain ⟨_, hEq⟩ := ha
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
      List.getElem_cons_succ, GroupEqWord.eval_of_inl, hP, a₀, a₁] at hEq
    let f : FreeGroup (Fin 2) →* Multiplicative ℤ :=
      FreeGroup.lift (fun i : Fin 2 ↦ if i = 0 then Multiplicative.ofAdd 1 else 1)
    have hf := congrArg (Group.Abelianization.lift f) hEq
    simp [f] at hf

/-- Under standard Lean axioms, separation witness in `ℤ`: there exist both a satisfiable and an
unsatisfiable
`RingEqClause` over `ℤ`. -/
theorem exists_satisfiable_and_unsatisfiable_ring_int :
    (∃ c : RingEqClause, c.IsSatisfiable ℤ []) ∧
      (∃ c : RingEqClause, ¬ c.IsSatisfiable ℤ []) := by
  refine ⟨⟨⟨[(.mul (.var 0) (.var 0), .const 4)], []⟩, fun _ ↦ 2, by simp⟩,
    ⟨⟨[(.const 0, .const 1)], []⟩, ?_⟩⟩
  rintro ⟨σ, heq, -⟩
  have h01 := heq (.const 0, .const 1) (by simp)
  simp at h01
