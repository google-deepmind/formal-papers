module

public import PaperLib.ModelTheory.Algebra.ValuedFieldUltrapower
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.HahnSeries.Basic
public import Mathlib.RingTheory.HahnSeries.Summable

import PaperLib.Analysis.CStarModelTheory.ShelahConsistency
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# The Keisler–Shelah Ultrapower Isomorphism Theorem and Valued-Field Specializations

This module proves Shelah's GCH-free Keisler–Shelah ultrapower isomorphism theorem inside
`namespace PaperLib`, strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on `FirstOrder.Language.ElementarilyEquivalent`, establishes base cases and
hypothesis-sharpness counterexamples, and derives the full biconditional characterization together
with valued-field ultrapower isomorphism bridges for `RingElemEquiv` and `ValElemEquiv`.

## Main results

- `PaperLib.FirstOrder.Language.exists_ultrapower_equiv_of_equiv`: isomorphic first-order
  structures admit isomorphic ultrapowers along a principal ultrafilter.
- `PaperLib.FirstOrder.Language.elementarilyEquivalent_of_exists_ultrapower_equiv`: converse
  direction of Keisler–Shelah via Łoś's theorem.
- `PaperLib.FirstOrder.Language.not_exists_ultrapower_equiv_of_not_elementarilyEquivalent`:
  necessity of elementary equivalence for admitting isomorphic ultrapowers.
- `PaperLib.FirstOrder.Language.ElementarilyEquivalent.exists_ultrapower_equiv`: the
  Keisler–Shelah ultrapower isomorphism theorem (Shelah 1971; Hodges 1993, Theorem 9.5.7).
- `PaperLib.FirstOrder.Language.elementarilyEquivalent_iff_exists_ultrapower_equiv`: full
  Keisler–Shelah characterization of elementary equivalence.
- `PaperLib.FirstOrder.ValuedField.not_exists_ultrapowerField_ringEquiv_zmod`: sharpness of
  elementary equivalence (`ZMod 2` and `ZMod 3` are not ring-elementarily equivalent and admit no
  ring-isomorphic `UltrapowerField`s over any index universe).
- `PaperLib.FirstOrder.ValuedField.ringElemEquiv_and_not_nonempty_ringEquiv_algClosure`: sharpness
  of passing to an ultrapower (`AlgebraicClosure ℚ` and `AlgebraicClosure (HahnSeries ℤ ℚ)` are
  elementarily equivalent fields that are not directly ring-isomorphic).
- `PaperLib.FirstOrder.ValuedField.ValElemEquiv.exists_ultrapower_ringEquiv`: elementarily
  equivalent valued fields `(K, A)` and `(L, B)` admit a common ultrafilter `U` and a ring
  isomorphism `e : UltrapowerField U K ≃+* UltrapowerField U L` identifying `ultrapower U A` with
  `(ultrapower U B).comap e.toRingHom`.
- `PaperLib.FirstOrder.ValuedField.RingElemEquiv.exists_ultrapowerField_ringEquiv`: elementarily
  equivalent fields admit ring-isomorphic `UltrapowerField`s.
- `PaperLib.FirstOrder.ValuedField.exists_ultrapowerField_ringEquiv_algClosure_and_not_equiv`:
  non-degenerate witness combining sharpness with the Keisler–Shelah ultrapower isomorphism for
  `AlgebraicClosure ℚ` and `AlgebraicClosure (HahnSeries ℤ ℚ)`.

## References

- S. Shelah, *Every two elementarily equivalent models have isomorphic ultrapowers*, Israel J.
  Math. **10** (1971), 224–233.
- W. Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications, vol. **42**,
  Cambridge Univ. Press, 1993, Theorem 9.5.7.
* Gessica Alecci, Ihsane Hadeg, Franziska Jahnke, Margarete Ketelsen, Isabella Negrini,
  *Definability via the tilting correspondence*, arXiv:2605.23466 (2026) (source licensed under
  CC BY 4.0).
-/

section KeislerShelahProof

open Cardinal CStarAlgebra Filter FirstOrder FirstOrder.Language Set

namespace PaperLib.FirstOrder.Language

universe u v w z w1 w2

private def conjFin {L : Language.{u, v}} {α : Type*} {n : ℕ} :
    ∀ {r : ℕ}, (Fin r → L.BoundedFormula α n) → L.BoundedFormula α n
  | 0, _ => ⊤
  | _ + 1, f => f 0 ⊓ conjFin (fun j ↦ f j.succ)

private lemma conjFin_realize {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {α : Type*} {n r : ℕ} (f : Fin r → L.BoundedFormula α n)
    (v : α → M) (xs : Fin n → M) :
    (conjFin f).Realize v xs ↔ ∀ j : Fin r, (f j).Realize v xs := by
  induction r with
  | zero => simp [conjFin]
  | succ r ih =>
    simp only [conjFin, BoundedFormula.realize_inf, ih, Fin.forall_fin_succ]

private lemma formula_relabel_realize_one {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {k K : ℕ} (g : Fin (k + 1) → Fin K ⊕ Fin 1) (φ : L.Formula (Fin (k + 1)))
    (v : Fin K → M) (a : M) :
    (BoundedFormula.relabel g φ : L.BoundedFormula (Fin K) 1).Realize v
        (Fin.snoc (Fin.elim0 : Fin 0 → M) a) ↔
      φ.Realize (Sum.elim v (fun _ : Fin 1 ↦ a) ∘ g) := by
  rw [BoundedFormula.realize_relabel]
  have h1 : (Fin.snoc (α := fun _ ↦ M) Fin.elim0 a ∘ Fin.castAdd 0) = (fun _ : Fin 1 ↦ a) := by
    ext i
    fin_cases i
    rfl
  have h2 : (Fin.snoc (α := fun _ ↦ M) Fin.elim0 a ∘ Fin.natAdd (m := 0) 1) = default :=
    Subsingleton.elim _ _
  rw [h1, h2]
  rfl

private def FormulaAgreeMod (L : Language.{u, v}) {I M₁ M₂ Idx : Type (max u v w)}
    [L.Structure M₁] [L.Structure M₂]
    (x_fam : Idx → I → M₁) (y_fam : Idx → I → M₂) (D : Filter I) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (Fin n)) (ρ : Fin n → Idx),
    { i : I | φ.Realize (fun k ↦ x_fam (ρ k) i) ↔ φ.Realize (fun k ↦ y_fam (ρ k) i) } ∈ D

private structure StepCond (L : Language.{u, v}) (Idx : Type (max u v w)) :
    Type (max u v w) where
  k : ULift.{max u v w} ℕ
  ψ : ULift.{w, max u v} (L.Formula (Fin (k.down + 1)))
  ρ : Fin k.down → Idx

private def stepCondSet (L : Language.{u, v}) {I M₁ M₂ Idx : Type (max u v w)}
    [L.Structure M₁] [L.Structure M₂]
    (x_fam : Idx → I → M₁) (y_fam : Idx → I → M₂)
    (x_new : I → M₁) (y_new : I → M₂) (c : StepCond L Idx) : Set I :=
  { i : I | c.ψ.down.Realize (Fin.cons (x_new i) (fun r ↦ x_fam (c.ρ r) i)) ↔
            c.ψ.down.Realize (Fin.cons (y_new i) (fun r ↦ y_fam (c.ρ r) i)) }

private def realizableSet (L : Language.{u, v}) {I M₁ M₂ Idx : Type (max u v w)}
    [L.Structure M₁] [L.Structure M₂]
    (x_fam : Idx → I → M₁) (y_fam : Idx → I → M₂)
    (x_new : I → M₁) (s₁ : Finset (StepCond L Idx)) : Set I :=
  { i : I | ∃ b : M₂, ∀ c ∈ s₁,
      c.ψ.down.Realize (Fin.cons (x_new i) (fun r ↦ x_fam (c.ρ r) i)) ↔
      c.ψ.down.Realize (Fin.cons b (fun r ↦ y_fam (c.ρ r) i)) }

private lemma realizableSet_mem {L : Language.{u, v}} {I M₁ M₂ Idx : Type (max u v w)}
    [L.Structure M₁] [L.Structure M₂] [Nonempty M₂]
    {x_fam : Idx → I → M₁} {y_fam : Idx → I → M₂} {D : Filter I}
    (hAgree : FormulaAgreeMod L x_fam y_fam D)
    (x_new : I → M₁) (s₁ : Finset (StepCond L Idx)) :
    realizableSet L x_fam y_fam x_new s₁ ∈ D := by
  classical
  rcases s₁.eq_empty_or_nonempty with rfl | _
  · have huniv : realizableSet L x_fam y_fam x_new ∅ = Set.univ := by
      ext i
      simp only [realizableSet, mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨Classical.arbitrary M₂, fun _ hc ↦ (Finset.notMem_empty _ hc).elim⟩
    rw [huniv]
    exact Filter.univ_mem
  · let r : ℕ := s₁.card
    let eS : Fin r ≃ s₁ := s₁.equivFin.symm
    let PIdx := Σ j : Fin r, Fin (eS j).val.k.down
    let K : ℕ := Fintype.card PIdx
    let eP : PIdx ≃ Fin K := Fintype.equivFin PIdx
    let ρ_all : Fin K → Idx := fun u ↦ (eS (eP.symm u).1).val.ρ (eP.symm u).2
    let g_of : ∀ j : Fin r, Fin ((eS j).val.k.down + 1) → Fin K ⊕ Fin 1 := fun j ↦
      Fin.cons (Sum.inr 0) (fun q ↦ Sum.inl (eP ⟨j, q⟩))
    let ψ_of : Fin r → L.BoundedFormula (Fin K) 1 := fun j ↦
      BoundedFormula.relabel (g_of j) (eS j).val.ψ.down
    have hψ_realize : ∀ {M : Type (max u v w)} [L.Structure M]
        (fam : Idx → I → M) (j : Fin r) (i : I) (a : M),
        (ψ_of j).Realize (fun u ↦ fam (ρ_all u) i) (Fin.snoc (Fin.elim0 : Fin 0 → M) a) ↔
          (eS j).val.ψ.down.Realize (Fin.cons a (fun q ↦ fam ((eS j).val.ρ q) i)) := by
      intro M _ fam j i a
      rw [formula_relabel_realize_one]
      have harg : (Sum.elim (fun u ↦ fam (ρ_all u) i) (fun _ : Fin 1 ↦ a) ∘ g_of j) =
          Fin.cons a (fun q ↦ fam ((eS j).val.ρ q) i) := by
        ext t
        refine Fin.cases rfl (fun q ↦ ?_) t
        dsimp only [Function.comp_apply, g_of, ρ_all]
        rw [Fin.cons_succ, Fin.cons_succ, Sum.elim_inl, eP.symm_apply_apply ⟨j, q⟩]
      rw [harg]
    let θFormula : (Fin r → Bool) → L.Formula (Fin K) := fun σ ↦
      (conjFin (fun j : Fin r ↦ if σ j then ψ_of j else (ψ_of j).not)).ex
    have h_inter : (⋂ σ ∈ (Finset.univ : Finset (Fin r → Bool)),
        { i : I | (θFormula σ).Realize (fun u ↦ x_fam (ρ_all u) i) ↔
                  (θFormula σ).Realize (fun u ↦ y_fam (ρ_all u) i) }) ∈ D :=
      (Filter.biInter_finset_mem _).mpr fun σ _ ↦ hAgree K (θFormula σ) ρ_all
    refine Filter.mem_of_superset h_inter fun i hi ↦ ?_
    let σ_i : Fin r → Bool := fun j ↦
      decide ((eS j).val.ψ.down.Realize (Fin.cons (x_new i) (fun q ↦ x_fam ((eS j).val.ρ q) i)))
    have hi_σ := Set.mem_iInter₂.mp hi σ_i (Finset.mem_univ σ_i)
    have hM₁ : (θFormula σ_i).Realize (fun u ↦ x_fam (ρ_all u) i) := by
      change (conjFin (fun j : Fin r ↦ if σ_i j then ψ_of j else (ψ_of j).not)).ex.Realize
        (fun u ↦ x_fam (ρ_all u) i) Fin.elim0
      rw [BoundedFormula.realize_ex]
      refine ⟨x_new i, (conjFin_realize _ _ _).mpr fun j ↦ ?_⟩
      by_cases hval :
          (eS j).val.ψ.down.Realize (Fin.cons (x_new i) (fun q ↦ x_fam ((eS j).val.ρ q) i))
      · have hσ : σ_i j = true := decide_eq_true hval
        simp only [hσ, ↓reduceIte]
        exact (hψ_realize x_fam j i (x_new i)).mpr hval
      · have hσ : σ_i j = false := decide_eq_false hval
        simp only [hσ, Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_not]
        exact fun h' ↦ hval ((hψ_realize x_fam j i (x_new i)).mp h')
    have hM₂ : (θFormula σ_i).Realize (fun u ↦ y_fam (ρ_all u) i) := hi_σ.mp hM₁
    change (conjFin (fun j : Fin r ↦ if σ_i j then ψ_of j else (ψ_of j).not)).ex.Realize
      (fun u ↦ y_fam (ρ_all u) i) Fin.elim0 at hM₂
    rw [BoundedFormula.realize_ex] at hM₂
    obtain ⟨b, hb⟩ := hM₂
    have hb_all := (conjFin_realize _ _ _).mp hb
    refine ⟨b, fun c hc ↦ ?_⟩
    let j : Fin r := eS.symm ⟨c, hc⟩
    have hj_c : (eS j).val = c := congrArg Subtype.val (eS.apply_symm_apply ⟨c, hc⟩)
    have hbj := hb_all j
    rw [← hj_c]
    by_cases hval :
        (eS j).val.ψ.down.Realize (Fin.cons (x_new i) (fun q ↦ x_fam ((eS j).val.ρ q) i))
    · have hσ : σ_i j = true := decide_eq_true hval
      simp only [hσ, ↓reduceIte] at hbj
      exact ⟨fun _ ↦ (hψ_realize y_fam j i b).mp hbj, fun _ ↦ hval⟩
    · have hσ : σ_i j = false := decide_eq_false hval
      simp only [hσ, Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_not] at hbj
      exact ⟨fun h ↦ (hval h).elim, fun h ↦ (hbj ((hψ_realize y_fam j i b).mpr h)).elim⟩

private lemma mk_finset_le_card {α : Type z} {κ : Cardinal.{z}}
    (hκ : ℵ₀ ≤ κ) (hα : #α ≤ κ) : #(Finset α) ≤ κ := by
  rcases finite_or_infinite α with _ | _
  · cases nonempty_fintype α; exact (mk_lt_aleph0 (Finset α)).le.trans hκ
  · exact (Cardinal.mk_finset_of_infinite α).le.trans hα

private lemma mk_stepCond_le {L : Language.{u, v}} {θ : Cardinal.{max u v w}} (hθ : ℵ₀ ≤ θ)
    (hFml : #(ULift.{w, max u v} (Σ n : ℕ, L.Formula (Fin n))) ≤ θ)
    {Idx : Type (max u v w)} {κ : Cardinal.{max u v w}}
    (hmu_le : shelahMu θ ≤ κ) (hIdx : #Idx ≤ κ) :
    #(StepCond L Idx) ≤ κ := by
  have hκ_inf : ℵ₀ ≤ κ := (aleph0_lt_shelahMu hθ).le.trans hmu_le
  have hθ_le_κ : θ ≤ κ := theta_lt_shelahMu.le.trans hmu_le
  let eCond : StepCond L Idx ≃
      Σ p : ULift.{w, max u v} (Σ n : ℕ, L.Formula (Fin (n + 1))),
        (ULift.{max u v w} (Fin p.down.1) → Idx) :=
    { toFun := fun c ↦ ⟨⟨⟨c.k.down, c.ψ.down⟩⟩, fun q ↦ c.ρ q.down⟩
      invFun := fun q ↦ ⟨⟨q.1.down.1⟩, ⟨q.1.down.2⟩, fun t ↦ q.2 ⟨t⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hFml1 : #(ULift.{w, max u v} (Σ n : ℕ, L.Formula (Fin (n + 1)))) ≤ κ := by
    let emb : ULift.{w, max u v} (Σ n : ℕ, L.Formula (Fin (n + 1))) →
        ULift.{w, max u v} (Σ n : ℕ, L.Formula (Fin n)) :=
      fun p ↦ ⟨⟨p.down.1 + 1, p.down.2⟩⟩
    have hinj : Function.Injective emb := fun p₁ p₂ hEq ↦ by
      rcases p₁ with ⟨⟨n₁, φ₁⟩⟩
      rcases p₂ with ⟨⟨n₂, φ₂⟩⟩
      dsimp only [emb] at hEq
      injection hEq with hsig
      have hn : n₁ = n₂ := Nat.succ.inj (congrArg Sigma.fst hsig)
      subst hn
      exact congrArg
        (fun ψ ↦ (ULift.up ⟨n₁, ψ⟩ : ULift.{w, max u v} (Σ n : ℕ, L.Formula (Fin (n + 1)))))
        (eq_of_heq (Sigma.mk.inj hsig).2)
    exact (Cardinal.mk_le_of_injective hinj).trans (hFml.trans hθ_le_κ)
  rw [Cardinal.mk_congr eCond, Cardinal.mk_sigma]
  have hfib : ∀ p : ULift.{w, max u v} (Σ n : ℕ, L.Formula (Fin (n + 1))),
      #(ULift.{max u v w} (Fin p.down.1) → Idx) ≤ κ := fun p ↦ by
    simp only [mk_arrow, Cardinal.lift_id, Cardinal.mk_uLift,
      mk_fintype (Fin p.down.1), Fintype.card_fin, Cardinal.lift_natCast]
    rcases Nat.eq_zero_or_pos p.down.1 with hn0 | hnpos
    · rw [hn0]; simp [one_le_aleph0.trans hκ_inf]
    · exact (power_le_power_right hIdx).trans_eq (power_nat_eq hκ_inf hnpos)
  calc
    (Cardinal.sum fun p ↦ #(ULift.{max u v w} (Fin p.down.1) → Idx))
        ≤ Cardinal.sum fun _ ↦ κ := Cardinal.sum_le_sum _ _ hfib
    _ = #(ULift.{w, max u v} (Σ n : ℕ, L.Formula (Fin (n + 1)))) * κ := sum_const' _ _
    _ ≤ κ * κ := mul_le_mul' hFml1 le_rfl
    _ = κ := mul_eq_self hκ_inf

private lemma formula_relabel_step_realize {L : Language.{u, v}} {M : Type (max u v w)}
    [L.Structure M] {I Idx : Type (max u v w)}
    (fam : Idx → I → M) (z_new : I → M) {n : ℕ} (φ : L.Formula (Fin n))
    (ρ' : Fin n → Option Idx) (i : I) :
    let sOld : Finset (Fin n) := Finset.univ.filter fun r ↦ (ρ' r).isSome
    let eOld : Fin sOld.card ≃ sOld := sOld.equivFin.symm
    let ρ_old : Fin sOld.card → Idx := fun q ↦
      Option.get (ρ' (eOld q).val) (Finset.mem_filter.mp (eOld q).property).2
    let σ : Fin n → Fin (sOld.card + 1) := fun r ↦
      if hr : (ρ' r).isSome then
        (eOld.symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩).succ
      else 0
    (φ.relabel σ).Realize (Fin.cons (z_new i) (fun q ↦ fam (ρ_old q) i)) ↔
      φ.Realize (fun r ↦ Option.elim (ρ' r) z_new fam i) := by
  intro sOld eOld ρ_old σ
  rw [Formula.realize_relabel]
  have harg : (Fin.cons (z_new i) (fun q ↦ fam (ρ_old q) i) ∘ σ) =
      (fun r ↦ Option.elim (ρ' r) z_new fam i) := by
    ext r
    dsimp only [Function.comp_apply, σ]
    by_cases hr : (ρ' r).isSome = true
    · rw [dite_eq_left hr]
      simp only [Fin.cons_succ, ρ_old, eOld.apply_symm_apply]
      conv_rhs => rw [← Option.some_get hr]
      rfl
    · rw [dite_eq_right hr]
      have hnone : ρ' r = none := Option.not_isSome_iff_eq_none.mp hr
      rw [hnone]
      rfl
  rw [harg]

private lemma exists_forth_step {L : Language.{u, v}} {θ : Cardinal.{max u v w}} (hθ : ℵ₀ ≤ θ)
    (hFml : #(ULift.{w, max u v} (Σ n : ℕ, L.Formula (Fin n))) ≤ θ)
    {M₁ M₂ : Type (max u v w)} [L.Structure M₁] [L.Structure M₂] [Nonempty M₂]
    (hM₂_card : #M₂ ≤ θ)
    {Idx : Type (max u v w)} {x_fam : Idx → ShelahIndex θ → M₁}
    {y_fam : Idx → ShelahIndex θ → M₂}
    {F : Set (ShelahTag θ)} {G : Set (ShelahIndex θ → ShelahSmall θ)}
    {E : Set (Set (ShelahIndex θ))} {κ : Cardinal.{max u v w}}
    (hmu_le : shelahMu θ ≤ κ) (hκ_lt : κ < (2 : Cardinal.{max u v w}) ^ shelahLam θ)
    (hIdx : #Idx ≤ κ) (hFc : #(↑(Fᶜ) : Type (max u v w)) ≤ κ) (hG : #G ≤ κ) (hE : #E ≤ κ)
    (hcons : IsShelahConsistent hθ F G (Filter.generate E))
    (hAgree : FormulaAgreeMod L x_fam y_fam (Filter.generate E))
    (x_new : ShelahIndex θ → M₁) :
    ∃ (y_new : ShelahIndex θ → M₂)
      (F' : Set (ShelahTag θ)) (G' : Set (ShelahIndex θ → ShelahSmall θ))
      (E' : Set (Set (ShelahIndex θ))),
      F' ⊆ F ∧ G ⊆ G' ∧ E ⊆ E' ∧
      #(↑(F'ᶜ) : Type (max u v w)) ≤ κ ∧ #G' ≤ κ ∧ #E' ≤ κ ∧
      IsShelahConsistent hθ F' G' (Filter.generate E') ∧
      FormulaAgreeMod L (fun o : Option Idx ↦ Option.elim o x_new x_fam)
        (fun o : Option Idx ↦ Option.elim o y_new y_fam) (Filter.generate E') := by
  classical
  have hκ_inf : ℵ₀ ≤ κ := (aleph0_lt_shelahMu hθ).le.trans hmu_le
  let I := ShelahIndex θ
  have hM₂_le : #M₂ ≤ #(ShelahSmall θ) := by rwa [mk_shelahSmall]
  obtain ⟨eM₂⟩ : Nonempty (M₂ ↪ ShelahSmall θ) := (Cardinal.le_def M₂ (ShelahSmall θ)).mp hM₂_le
  let toM : M₂ → ShelahTarget θ := fun b ↦ shelahEmbed (eM₂ b)
  have htoM_inj : Function.Injective toM := shelahEmbed.injective.comp eM₂.injective
  let πM₂ : ShelahTarget θ → M₂ := Function.invFun toM
  have hπ_left : ∀ b : M₂, πM₂ (shelahEmbed (eM₂ b)) = b :=
    Function.leftInverse_invFun htoM_inj
  have hP_mem : ∀ s₁ : Finset (StepCond L Idx), realizableSet L x_fam y_fam x_new s₁ ∈
      Filter.generate E := realizableSet_mem hAgree x_new
  let y_wit : Finset (StepCond L Idx) → I → M₂ := fun s₁ i ↦
    @dite _ (i ∈ realizableSet L x_fam y_fam x_new s₁) (Classical.propDecidable _)
      (fun hi ↦ Classical.choose hi)
      (fun _ ↦ Classical.arbitrary M₂)
  let g_wit : Finset (StepCond L Idx) → (I → ShelahSmall θ) := fun s₁ i ↦ eM₂ (y_wit s₁ i)
  let G_new : Set (I → ShelahSmall θ) := Set.range g_wit
  have hCond_le : #(StepCond L Idx) ≤ κ := mk_stepCond_le hθ hFml hmu_le hIdx
  have hFinCond_le : #(Finset (StepCond L Idx)) ≤ κ := mk_finset_le_card hκ_inf hCond_le
  have hG_new_le : #G_new ≤ κ := mk_range_le.trans hFinCond_le
  obtain ⟨F₁, hF₁_sub, hF₁_diff, hcons₁⟩ :=
    exists_isShelahConsistent_union hθ hmu_le hE hG hG_new_le hcons
  have hF₁c_le : #(↑(F₁ᶜ) : Type (max u v w)) ≤ κ := by
    have hcov : F₁ᶜ ⊆ Fᶜ ∪ (F \ F₁) := fun A hA ↦
      if hAF : A ∈ F then Or.inr ⟨hAF, hA⟩ else Or.inl hAF
    calc
      #(↑(F₁ᶜ) : Type (max u v w)) ≤ #(↑(Fᶜ ∪ (F \ F₁)) : Type (max u v w)) :=
        mk_le_mk_of_subset hcov
      _ ≤ #(↑(Fᶜ) : Type (max u v w)) + #(↑(F \ F₁) : Type (max u v w)) := mk_union_le _ _
      _ ≤ κ + κ := add_le_add hFc hF₁_diff
      _ = κ := add_eq_self hκ_inf
  have hF₁_ne : F₁.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hc_univ : (F₁ᶜ : Set (ShelahTag θ)) = Set.univ := by simp [hemp]
    rw [hc_univ, mk_univ, mk_shelahTag] at hF₁c_le
    exact not_le_of_gt hκ_lt hF₁c_le
  obtain ⟨B_star, hB_star⟩ := hF₁_ne
  let y_new : I → M₂ := fun i ↦ πM₂ (shelahEval hθ B_star i)
  let F' : Set (ShelahTag θ) := F₁ \ {B_star}
  let G' : Set (I → ShelahSmall θ) := G ∪ G_new
  let E_new : Set (Set I) := Set.range (stepCondSet L x_fam y_fam x_new y_new)
  let E' : Set (Set I) := E ∪ E_new
  have hF'c_le : #(↑(F'ᶜ) : Type (max u v w)) ≤ κ := by
    have hcov : F'ᶜ = F₁ᶜ ∪ {B_star} := by
      ext A
      by_cases hA : A ∈ F₁ <;> simp [F', hA]
    rw [hcov]
    calc
      #(↑(F₁ᶜ ∪ {B_star}) : Type (max u v w))
          ≤ #(↑(F₁ᶜ) : Type (max u v w)) + #({B_star} : Set _) := mk_union_le _ _
      _ ≤ κ + 1 := add_le_add hF₁c_le (by simp)
      _ ≤ κ + κ := add_le_add le_rfl (one_le_aleph0.trans hκ_inf)
      _ = κ := add_eq_self hκ_inf
  have hG'_le : #G' ≤ κ :=
    (mk_union_le G G_new).trans ((add_le_add hG hG_new_le).trans_eq (add_eq_self hκ_inf))
  have hE'_le : #E' ≤ κ :=
    (mk_union_le E E_new).trans
      ((add_le_add hE (mk_range_le.trans hCond_le)).trans_eq (add_eq_self hκ_inf))
  refine ⟨y_new, F', G', E', Set.sdiff_subset.trans hF₁_sub, Set.subset_union_left,
    Set.subset_union_left, hF'c_le, hG'_le, hE'_le, ?_, ?_⟩
  · rw [Filter.generate_union]
    refine isShelahConsistent_sdiff_singleton hB_star (fun u hu ↦ ?_) hcons₁
    choose c_of hc_of using fun Z : u ↦ hu Z.property
    let s₁ : Finset (StepCond L Idx) := Finset.univ.image c_of
    refine ⟨g_wit s₁, Or.inr ⟨s₁, rfl⟩, realizableSet L x_fam y_fam x_new s₁, hP_mem s₁,
      fun p hpP hp_star Z hZu ↦ ?_⟩
    have hy_eq : y_new p = y_wit s₁ p := by
      change πM₂ (shelahEval hθ B_star p) = y_wit s₁ p
      rw [hp_star]
      exact hπ_left (y_wit s₁ p)
    have hd : y_wit s₁ p = Classical.choose hpP := dite_eq_left hpP
    let Zsub : u := ⟨Z, hZu⟩
    have hc_mem : c_of Zsub ∈ s₁ := Finset.mem_image_of_mem c_of (Finset.mem_univ Zsub)
    have hZ_eq : stepCondSet L x_fam y_fam x_new y_new (c_of Zsub) = Z := hc_of Zsub
    rw [← hZ_eq]
    change _ ↔ _
    rw [hy_eq, hd]
    exact Classical.choose_spec hpP (c_of Zsub) hc_mem
  · intro n φ ρ'
    let sOld : Finset (Fin n) := Finset.univ.filter fun r ↦ (ρ' r).isSome
    let eOld : Fin sOld.card ≃ sOld := sOld.equivFin.symm
    let ρ_old : Fin sOld.card → Idx := fun q ↦
      Option.get (ρ' (eOld q).val) (Finset.mem_filter.mp (eOld q).property).2
    let σ : Fin n → Fin (sOld.card + 1) := fun r ↦
      if hr : (ρ' r).isSome then
        (eOld.symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩).succ
      else 0
    let c : StepCond L Idx := ⟨⟨sOld.card⟩, ⟨φ.relabel σ⟩, ρ_old⟩
    have hc_mem : stepCondSet L x_fam y_fam x_new y_new c ∈ Filter.generate E' :=
      Filter.mem_generate_of_mem (Or.inr ⟨c, rfl⟩)
    refine Filter.mem_of_superset hc_mem fun i hi ↦ ?_
    have hEq₁ := formula_relabel_step_realize x_fam x_new φ ρ' i
    have hEq₂ := formula_relabel_step_realize y_fam y_new φ ρ' i
    dsimp only at hEq₁ hEq₂
    change _ ↔ _ at hi ⊢
    dsimp only [c] at hi
    exact hEq₁.symm.trans (hi.trans hEq₂)

private structure BFStage (θ : Cardinal.{z}) (M N : Type z) (α : Ordinal.{z}) : Type z where
  F : Set (ShelahTag θ)
  G : Set (ShelahIndex θ → ShelahSmall θ)
  E : Set (Set (ShelahIndex θ))
  xMap : α.ToType → ShelahIndex θ → M
  yMap : α.ToType → ShelahIndex θ → N

private lemma formulaAgreeMod_congr_equiv {L : Language.{u, v}}
    {I M₁ M₂ Idx₁ Idx₂ : Type (max u v w)} [L.Structure M₁] [L.Structure M₂] (e : Idx₂ ≃ Idx₁)
    {x_fam : Idx₁ → I → M₁} {y_fam : Idx₁ → I → M₂} {D : Filter I}
    (h : FormulaAgreeMod L x_fam y_fam D) :
    FormulaAgreeMod L (x_fam ∘ e) (y_fam ∘ e) D :=
  fun n φ ρ ↦ h n φ (e ∘ ρ)

private lemma mk_arrow_shelahIndex_le {θ : Cardinal.{z}} (hθ : ℵ₀ ≤ θ)
    {M : Type z} (hM : #M ≤ θ) :
    #(ShelahIndex θ → M) ≤ (2 : Cardinal.{z}) ^ shelahLam θ := by
  have hLam_inf : ℵ₀ ≤ shelahLam θ := (aleph0_lt_shelahLam hθ).le
  simp only [mk_arrow, Cardinal.lift_id]
  calc
    #M ^ #(ShelahIndex θ)
        ≤ shelahLam θ ^ shelahLam θ := by
          refine (power_le_power_right (hM.trans theta_lt_shelahLam.le)).trans ?_
          exact power_le_power_left (aleph0_pos.trans (aleph0_lt_shelahLam hθ)).ne'
            (mk_shelahIndex_le hθ)
    _ = ((2 : Cardinal.{z}) ^ θ) ^ shelahLam θ := by rw [← shelahLam_eq]
    _ = (2 : Cardinal.{z}) ^ (θ * shelahLam θ) := by rw [← power_mul]
    _ = (2 : Cardinal.{z}) ^ shelahLam θ := by
          have hmul : θ * shelahLam θ = shelahLam θ :=
            le_antisymm
              ((mul_le_mul' theta_lt_shelahLam.le le_rfl).trans_eq (mul_eq_self hLam_inf))
              ((one_mul _).symm.trans_le (mul_le_mul' (one_le_aleph0.trans hθ) le_rfl))
          rw [hmul]

private lemma mk_iUnion_le_of_forall_le {ι α : Type z} {κ : Cardinal.{z}}
    (hκ : ℵ₀ ≤ κ) (hι : #ι ≤ κ) {S : ι → Set α} (hS : ∀ i, #(S i) ≤ κ) :
    #(⋃ i, S i) ≤ κ := by
  calc
    #(⋃ i, S i) ≤ Cardinal.sum fun i ↦ #(S i) := mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum fun _ : ι ↦ κ := Cardinal.sum_le_sum _ _ hS
    _ = #ι * κ := sum_const' _ _
    _ ≤ κ * κ := mul_le_mul' hι le_rfl
    _ = κ := mul_eq_self hκ

private lemma ord_lt_add_one (α : Ordinal.{z}) : α < α + 1 :=
  Order.lt_add_one_iff.mpr le_rfl

private lemma generate_le_generate {α : Type z} {s t : Set (Set α)} (h : s ⊆ t) :
    Filter.generate t ≤ Filter.generate s :=
  Filter.le_generate_iff.mpr fun _ hZ ↦ Filter.mem_generate_of_mem (h hZ)

private noncomputable def optEquivSucc (α : Ordinal.{z}) :
    (α + 1).ToType ≃ Option α.ToType where
  toFun b :=
    if hlt : (Ordinal.ToType.toOrd b).val < α then
      some (Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd b).val, Set.mem_Iio.mpr hlt⟩)
    else none
  invFun
    | none => Ordinal.ToType.mk ⟨α, Set.mem_Iio.mpr (ord_lt_add_one α)⟩
    | some a => Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd a).val,
        Set.mem_Iio.mpr ((Set.mem_Iio.mp (Ordinal.ToType.toOrd a).property).trans
            (ord_lt_add_one α))⟩
  left_inv b := by
    dsimp only
    by_cases hlt : (Ordinal.ToType.toOrd b).val < α
    · rw [dite_eq_left hlt]
      let pb : Set.Iio α := ⟨(Ordinal.ToType.toOrd b).val, Set.mem_Iio.mpr hlt⟩
      have hmk : (Ordinal.ToType.toOrd (Ordinal.ToType.mk pb)).val = (Ordinal.ToType.toOrd b).val :=
        congrArg (fun s : Set.Iio α ↦ s.val) ((Ordinal.ToType.mk (o := α)).symm_apply_apply pb)
      apply (Ordinal.ToType.mk (o := α + 1)).symm.injective
      rw [OrderIso.symm_apply_apply]
      exact Subtype.ext hmk
    · rw [dite_eq_right hlt]
      have hEq : α = (Ordinal.ToType.toOrd b).val :=
        le_antisymm (not_lt.mp hlt) (Order.lt_add_one_iff.mp (Ordinal.ToType.toOrd b).property)
      apply (Ordinal.ToType.mk (o := α + 1)).symm.injective
      rw [OrderIso.symm_apply_apply]
      exact Subtype.ext hEq
  right_inv o := by
    rcases o with _ | a
    · dsimp only
      let p0 : Set.Iio (α + 1) := ⟨α, Set.mem_Iio.mpr (ord_lt_add_one α)⟩
      have hmk : (Ordinal.ToType.toOrd (Ordinal.ToType.mk p0)).val = α :=
        congrArg (fun s : Set.Iio (α + 1) ↦ s.val)
          ((Ordinal.ToType.mk (o := α + 1)).symm_apply_apply p0)
      have hnlt : ¬ (Ordinal.ToType.toOrd (Ordinal.ToType.mk p0)).val < α := by
        rw [hmk]; exact lt_irrefl α
      exact dite_eq_right hnlt
    · dsimp only
      let pa : Set.Iio (α + 1) := ⟨(Ordinal.ToType.toOrd a).val,
        Set.mem_Iio.mpr ((Set.mem_Iio.mp (Ordinal.ToType.toOrd a).property).trans
            (ord_lt_add_one α))⟩
      have hmk : (Ordinal.ToType.toOrd (Ordinal.ToType.mk pa)).val = (Ordinal.ToType.toOrd a).val :=
        congrArg (fun s : Set.Iio (α + 1) ↦ s.val)
          ((Ordinal.ToType.mk (o := α + 1)).symm_apply_apply pa)
      have hlt : (Ordinal.ToType.toOrd (Ordinal.ToType.mk pa)).val < α := by
        rw [hmk]; exact Set.mem_Iio.mp (Ordinal.ToType.toOrd a).property
      rw [dite_eq_left hlt]
      congr 1
      apply (Ordinal.ToType.mk (o := α)).symm.injective
      rw [OrderIso.symm_apply_apply]
      exact Subtype.ext hmk

private lemma exists_task_step {L : Language.{u, v}} {θ : Cardinal.{max u v w}} (hθ : ℵ₀ ≤ θ)
    (hFml : #(ULift.{w, max u v} (Σ n : ℕ, L.Formula (Fin n))) ≤ θ)
    {M N : Type (max u v w)} [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    (hM_card : #M ≤ θ) (hN_card : #N ≤ θ)
    {Idx : Type (max u v w)} {x_fam : Idx → ShelahIndex θ → M}
    {y_fam : Idx → ShelahIndex θ → N}
    {F : Set (ShelahTag θ)} {G : Set (ShelahIndex θ → ShelahSmall θ)}
    {E : Set (Set (ShelahIndex θ))} {κ : Cardinal.{max u v w}}
    (hmu_le : shelahMu θ ≤ κ) (hκ_lt : κ < (2 : Cardinal.{max u v w}) ^ shelahLam θ)
    (hIdx : #Idx ≤ κ) (hFc : #(↑(Fᶜ) : Type (max u v w)) ≤ κ) (hG : #G ≤ κ) (hE : #E ≤ κ)
    (hcons : IsShelahConsistent hθ F G (Filter.generate E))
    (hAgree : FormulaAgreeMod L x_fam y_fam (Filter.generate E))
    (t : (ShelahIndex θ → M) ⊕ (ShelahIndex θ → N)) :
    ∃ (x_new : ShelahIndex θ → M) (y_new : ShelahIndex θ → N)
      (F' : Set (ShelahTag θ)) (G' : Set (ShelahIndex θ → ShelahSmall θ))
      (E' : Set (Set (ShelahIndex θ))),
      (∀ x, t = Sum.inl x → x_new = x) ∧ (∀ y, t = Sum.inr y → y_new = y) ∧
      F' ⊆ F ∧ G ⊆ G' ∧ E ⊆ E' ∧
      #(↑(F'ᶜ) : Type (max u v w)) ≤ κ ∧ #G' ≤ κ ∧ #E' ≤ κ ∧
      IsShelahConsistent hθ F' G' (Filter.generate E') ∧
      FormulaAgreeMod L (fun o : Option Idx ↦ Option.elim o x_new x_fam)
        (fun o : Option Idx ↦ Option.elim o y_new y_fam) (Filter.generate E') := by
  rcases t with x_new | y_new
  · obtain ⟨y_new, F', G', E', hF', hG', hE', hFc', hGc', hEc', hcons', hAg'⟩ :=
      exists_forth_step hθ hFml hN_card hmu_le hκ_lt hIdx hFc hG hE hcons hAgree x_new
    exact ⟨x_new, y_new, F', G', E', fun _ h ↦ Sum.inl.inj h,
      fun _ h ↦ (by cases h), hF', hG', hE', hFc', hGc', hEc', hcons', hAg'⟩
  · have hSymm : FormulaAgreeMod L y_fam x_fam (Filter.generate E) :=
      fun n φ ρ ↦ Filter.mem_of_superset (hAgree n φ ρ) fun _ hi ↦ hi.symm
    obtain ⟨x_new, F', G', E', hF', hG', hE', hFc', hGc', hEc', hcons', hAg'⟩ :=
      exists_forth_step hθ hFml hM_card hmu_le hκ_lt hIdx hFc hG hE hcons hSymm y_new
    have hAg_symm : FormulaAgreeMod L (fun o : Option Idx ↦ Option.elim o x_new x_fam)
        (fun o : Option Idx ↦ Option.elim o y_new y_fam) (Filter.generate E') :=
      fun n φ ρ ↦ Filter.mem_of_superset (hAg' n φ ρ) fun _ hi ↦ hi.symm
    exact ⟨x_new, y_new, F', G', E', fun _ h ↦ (by cases h),
      fun _ h ↦ Sum.inr.inj h, hF', hG', hE', hFc', hGc', hEc', hcons', hAg_symm⟩

private lemma exists_ultrapower_equiv_same_univ {L : Language.{u, v}}
    {M N : Type (max u v w)} [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    (hMN : M ≅[L] N) :
    ∃ (I : Type (max u v w)) (U : Ultrafilter I),
      Nonempty (Language.Ultrapower U M ≃[L] Language.Ultrapower U N) := by
  classical
  let FmlType := ULift.{w, max u v} (Σ n : ℕ, L.Formula (Fin n))
  let θ : Cardinal.{max u v w} := max ℵ₀ (max #M (max #N #FmlType))
  have hθ : ℵ₀ ≤ θ := le_max_left _ _
  have hM_card : #M ≤ θ := (le_max_left #M _).trans (le_max_right ℵ₀ _)
  have hN_card : #N ≤ θ :=
    ((le_max_left #N _).trans (le_max_right #M _)).trans (le_max_right ℵ₀ _)
  have hFml_card : #FmlType ≤ θ :=
    ((le_max_right #N _).trans (le_max_right #M _)).trans (le_max_right ℵ₀ _)
  let I : Type (max u v w) := ShelahIndex θ
  let Tasks : Type (max u v w) := (I → M) ⊕ (I → N)
  have hLam_inf : ℵ₀ ≤ shelahLam θ := (aleph0_lt_shelahLam hθ).le
  have hTasks_le : #Tasks ≤ (2 : Cardinal.{max u v w}) ^ shelahLam θ := by
    simp only [Tasks, mk_sum, Cardinal.lift_id]
    have h2Lam_inf : ℵ₀ ≤ (2 : Cardinal.{max u v w}) ^ shelahLam θ :=
      hLam_inf.trans (Cardinal.cantor (shelahLam θ)).le
    exact (add_le_add (mk_arrow_shelahIndex_le hθ hM_card)
      (mk_arrow_shelahIndex_le hθ hN_card)).trans_eq (add_eq_self h2Lam_inf)
  let τ : Ordinal.{max u v w} := (#Tasks).ord
  obtain ⟨taskEnum⟩ : Nonempty (τ.ToType ≃ Tasks) := Cardinal.eq.mp (Cardinal.mk_ord_toType #Tasks)
  let zeroM : I → M := fun _ ↦ Classical.arbitrary M
  let zeroN : I → N := fun _ ↦ Classical.arbitrary N
  let taskAt : Ordinal.{max u v w} → Tasks := fun α ↦
    @dite _ (α < τ) (Classical.propDecidable _)
      (fun hα ↦ taskEnum (Ordinal.ToType.mk ⟨α, hα⟩))
      (fun _ ↦ Sum.inl zeroM)
  let κOf : Ordinal.{max u v w} → Cardinal.{max u v w} := fun α ↦ max (shelahMu θ) α.card
  have hκ_lt_of_lt : ∀ {α : Ordinal.{max u v w}}, α < τ →
      κOf α < (2 : Cardinal.{max u v w}) ^ shelahLam θ := fun {α} hα ↦
    max_lt (shelahMu_le_shelahLam.trans_lt (Cardinal.cantor (shelahLam θ)))
      ((Cardinal.lt_ord.mp hα).trans_le hTasks_le)
  let stepOK : ∀ α : Ordinal.{max u v w}, BFStage θ M N α → Prop := fun α st ↦
    α < τ ∧ #(↑(st.Fᶜ) : Type (max u v w)) ≤ κOf α ∧ #st.G ≤ κOf α ∧ #st.E ≤ κOf α ∧
      IsShelahConsistent hθ st.F st.G (Filter.generate st.E) ∧
      FormulaAgreeMod L st.xMap st.yMap (Filter.generate st.E)
  let stepWitness := fun (α : Ordinal.{max u v w}) (st : BFStage θ M N α) (hok : stepOK α st) ↦
    exists_task_step hθ hFml_card hM_card hN_card (le_max_left _ _) (hκ_lt_of_lt hok.1)
      ((Cardinal.mk_toType α).trans_le (le_max_right _ _)) hok.2.1 hok.2.2.1 hok.2.2.2.1
      hok.2.2.2.2.1 hok.2.2.2.2.2 (taskAt α)
  let stepBF : ∀ (α : Ordinal.{max u v w}), BFStage θ M N α → BFStage θ M N (α + 1) := fun α st ↦
    @dite _ (stepOK α st) (Classical.propDecidable _)
      (fun hok ↦
        let hex := stepWitness α st hok
        let x_new := Classical.choose hex
        let r1 := Classical.choose_spec hex
        let y_new := Classical.choose r1
        let r2 := Classical.choose_spec r1
        let F' := Classical.choose r2
        let r3 := Classical.choose_spec r2
        let G' := Classical.choose r3
        let r4 := Classical.choose_spec r3
        let E' := Classical.choose r4
        ⟨F', G', E',
          fun b ↦ Option.elim (optEquivSucc α b) x_new st.xMap,
          fun b ↦ Option.elim (optEquivSucc α b) y_new st.yMap⟩)
      (fun _ ↦
        ⟨st.F, st.G, st.E,
          fun b ↦ Option.elim (optEquivSucc α b) zeroM st.xMap,
          fun b ↦ Option.elim (optEquivSucc α b) zeroN st.yMap⟩)
  let stage0 : BFStage θ M N 0 :=
    ⟨Set.univ, ∅, ∅,
      fun b ↦ False.elim (not_lt_of_ge zero_le (Set.mem_Iio.mp (Ordinal.ToType.toOrd b).property)),
      fun b ↦ False.elim (not_lt_of_ge zero_le (Set.mem_Iio.mp (Ordinal.ToType.toOrd b).property))⟩
  let limBF : ∀ (lam : Ordinal.{max u v w}), Order.IsSuccLimit lam →
      (∀ β < lam, BFStage θ M N β) → BFStage θ M N lam := fun lam hlam f ↦
    ⟨⋂ b : lam.ToType, (f (Ordinal.ToType.toOrd b).val (Ordinal.ToType.toOrd b).property).F,
     ⋃ b : lam.ToType, (f (Ordinal.ToType.toOrd b).val (Ordinal.ToType.toOrd b).property).G,
     ⋃ b : lam.ToType, (f (Ordinal.ToType.toOrd b).val (Ordinal.ToType.toOrd b).property).E,
     fun b ↦
       let o := (Ordinal.ToType.toOrd b).val
       (f (o + 1) (hlam.add_one_lt (Ordinal.ToType.toOrd b).property)).xMap
         (Ordinal.ToType.mk ⟨o, Set.mem_Iio.mpr (ord_lt_add_one o)⟩),
     fun b ↦
       let o := (Ordinal.ToType.toOrd b).val
       (f (o + 1) (hlam.add_one_lt (Ordinal.ToType.toOrd b).property)).yMap
         (Ordinal.ToType.mk ⟨o, Set.mem_Iio.mpr (ord_lt_add_one o)⟩)⟩
  let bfStage : ∀ α : Ordinal.{max u v w}, BFStage θ M N α := fun α ↦
    Ordinal.limitRecOn α stage0 stepBF limBF
  have hbf_zero : bfStage 0 = stage0 := Ordinal.limitRecOn_zero _ _ _
  have hbf_succ : ∀ α, bfStage (α + 1) = stepBF α (bfStage α) :=
    fun α ↦ Ordinal.limitRecOn_add_one α _ _ _
  have hbf_lim : ∀ {lam} (hlam : Order.IsSuccLimit lam),
      bfStage lam = limBF lam hlam (fun β _ ↦ bfStage β) :=
    fun hlam ↦ Ordinal.limitRecOn_limit _ _ _ _ hlam
  have hstep_sub : ∀ α,
      (stepBF α (bfStage α)).F ⊆ (bfStage α).F ∧
      (bfStage α).G ⊆ (stepBF α (bfStage α)).G ∧
      (bfStage α).E ⊆ (stepBF α (bfStage α)).E ∧
      (∀ ξ (hξ : ξ < α),
        (stepBF α (bfStage α)).xMap
          (Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr (hξ.trans (ord_lt_add_one α))⟩) =
          (bfStage α).xMap (Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr hξ⟩) ∧
        (stepBF α (bfStage α)).yMap
          (Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr (hξ.trans (ord_lt_add_one α))⟩) =
          (bfStage α).yMap (Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr hξ⟩)) := fun α ↦ by
    have hopt_lt : ∀ ξ (hξ : ξ < α),
        optEquivSucc α (Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr (hξ.trans (ord_lt_add_one α))⟩) =
          some (Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr hξ⟩) := fun ξ hξ ↦ by
      have hsymm : (optEquivSucc α).symm (some (Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr hξ⟩)) =
          Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr (hξ.trans (ord_lt_add_one α))⟩ := by
        dsimp only [optEquivSucc, Equiv.coe_fn_symm_mk]
        apply (Ordinal.ToType.mk (o := α + 1)).symm.injective
        rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
        apply Subtype.ext
        exact congrArg (fun s : Set.Iio α ↦ s.val)
          ((Ordinal.ToType.mk (o := α)).symm_apply_apply ⟨ξ, Set.mem_Iio.mpr hξ⟩)
      rw [← hsymm, _root_.Equiv.apply_symm_apply]
    by_cases hok : stepOK α (bfStage α)
    · have hd : stepBF α (bfStage α) = _ := dite_eq_left hok
      rw [hd]
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (stepWitness α (bfStage α) hok)))))
      refine ⟨hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, fun ξ hξ ↦ ?_⟩
      dsimp only
      rw [hopt_lt ξ hξ]
      exact ⟨rfl, rfl⟩
    · have hd : stepBF α (bfStage α) = _ := dite_eq_right hok
      rw [hd]
      refine ⟨subset_rfl, subset_rfl, subset_rfl, fun ξ hξ ↦ ?_⟩
      dsimp only
      rw [hopt_lt ξ hξ]
      exact ⟨rfl, rfl⟩
  have hbf_mono : ∀ {α β : Ordinal.{max u v w}} (hβα : β ≤ α),
      (bfStage α).F ⊆ (bfStage β).F ∧
      (bfStage β).G ⊆ (bfStage α).G ∧
      (bfStage β).E ⊆ (bfStage α).E ∧
      ∀ ξ (hξβ : ξ < β),
        (bfStage α).xMap (Ordinal.ToType.mk ⟨ξ, hξβ.trans_le hβα⟩) =
          (bfStage β).xMap (Ordinal.ToType.mk ⟨ξ, hξβ⟩) ∧
        (bfStage α).yMap (Ordinal.ToType.mk ⟨ξ, hξβ.trans_le hβα⟩) =
          (bfStage β).yMap (Ordinal.ToType.mk ⟨ξ, hξβ⟩) := by
    intro α
    induction α using Ordinal.limitRecOn with
    | zero =>
      intro β hβ
      obtain rfl : β = 0 := le_antisymm hβ zero_le
      exact ⟨subset_rfl, subset_rfl, subset_rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
    | add_one α ih =>
      intro β hβ
      rcases lt_or_eq_of_le hβ with hlt | rfl
      · have hle : β ≤ α := Order.le_of_lt_succ hlt
        rw [hbf_succ]
        have hs := hstep_sub α
        have hi := ih hle
        refine ⟨hs.1.trans hi.1, hi.2.1.trans hs.2.1, hi.2.2.1.trans hs.2.2.1, fun ξ hξβ ↦ ?_⟩
        have hξα : ξ < α := hξβ.trans_le hle
        exact ⟨(hs.2.2.2 ξ hξα).1.trans (hi.2.2.2 ξ hξβ).1,
          (hs.2.2.2 ξ hξα).2.trans (hi.2.2.2 ξ hξβ).2⟩
      · exact ⟨subset_rfl, subset_rfl, subset_rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
    | limit lam hlam ih =>
      intro β hβ
      rcases lt_or_eq_of_le hβ with hlt | rfl
      · rw [hbf_lim hlam]
        let bβ : lam.ToType := Ordinal.ToType.mk ⟨β, Set.mem_Iio.mpr hlt⟩
        have hbβ : (Ordinal.ToType.toOrd bβ).val = β :=
          congrArg (fun s : Set.Iio lam ↦ s.val)
            ((Ordinal.ToType.mk (o := lam)).symm_apply_apply ⟨β, Set.mem_Iio.mpr hlt⟩)
        refine ⟨(Set.iInter_subset (fun b : lam.ToType ↦ (bfStage (Ordinal.ToType.toOrd b).val).F)
            bβ).trans_eq (by rw [hbβ]),
          hbβ ▸ Set.subset_iUnion (fun b : lam.ToType ↦ (bfStage
              (Ordinal.ToType.toOrd b).val).G) bβ,
          hbβ ▸ Set.subset_iUnion (fun b : lam.ToType ↦ (bfStage
              (Ordinal.ToType.toOrd b).val).E) bβ,
          fun ξ hξβ ↦ ?_⟩
        dsimp only [limBF]
        let pξ : Set.Iio lam := ⟨ξ, Set.mem_Iio.mpr (hξβ.trans hlt)⟩
        have hmk : (Ordinal.ToType.toOrd (Ordinal.ToType.mk pξ)).val = ξ :=
          congrArg (fun s : Set.Iio lam ↦ s.val)
            ((Ordinal.ToType.mk (o := lam)).symm_apply_apply pξ)
        have hi_β := (ih β hlt (Order.add_one_le_of_lt hξβ)).2.2.2 ξ (ord_lt_add_one ξ)
        have h_cast : ∀ {C : Type (max u v w)}
            (m : ∀ γ, BFStage θ M N γ → γ.ToType → I → C),
            (let o := (Ordinal.ToType.toOrd (Ordinal.ToType.mk pξ)).val
             m (o + 1) (bfStage (o + 1))
               (Ordinal.ToType.mk ⟨o, Set.mem_Iio.mpr (ord_lt_add_one o)⟩)) =
            m (ξ + 1) (bfStage (ξ + 1))
              (Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr (ord_lt_add_one ξ)⟩) := by
          intro C m
          dsimp only
          revert hmk
          generalize (Ordinal.ToType.toOrd (Ordinal.ToType.mk pξ)).val = o₀
          intro ho₀; subst ho₀; rfl
        exact ⟨(h_cast fun _ s ↦ s.xMap).trans hi_β.1.symm,
          (h_cast fun _ s ↦ s.yMap).trans hi_β.2.symm⟩
      · exact ⟨subset_rfl, subset_rfl, subset_rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  have h0_eval : ∀ (fM : Fin 0 → M) (fN : Fin 0 → N) (φ : L.Formula (Fin 0)),
      φ.Realize fM ↔ φ.Realize fN := fun fM fN φ ↦ by
    let σ : L.Sentence := φ.relabel Fin.elim0
    have hM_σ : φ.Realize fM ↔ M ⊨ σ := by
      have hf : fM = (default : Empty → M) ∘ Fin.elim0 := Subsingleton.elim _ _
      rw [hf]
      exact (Formula.realize_relabel (g := Fin.elim0) (φ := φ) (v := (default : Empty → M))).symm
    have hN_σ : φ.Realize fN ↔ N ⊨ σ := by
      have hf : fN = (default : Empty → N) ∘ Fin.elim0 := Subsingleton.elim _ _
      rw [hf]
      exact (Formula.realize_relabel (g := Fin.elim0) (φ := φ) (v := (default : Empty → N))).symm
    exact hM_σ.trans ((hMN.realize_sentence σ).trans hN_σ.symm)
  have hbf_inv : ∀ α ≤ τ,
      #(↑((bfStage α).Fᶜ) : Type (max u v w)) ≤ κOf α ∧
      #(bfStage α).G ≤ κOf α ∧
      #(bfStage α).E ≤ κOf α ∧
      IsShelahConsistent hθ (bfStage α).F (bfStage α).G (Filter.generate (bfStage α).E) ∧
      FormulaAgreeMod L (bfStage α).xMap (bfStage α).yMap (Filter.generate (bfStage α).E) := by
    intro α
    induction α using Ordinal.limitRecOn with
    | zero =>
      intro _
      rw [hbf_zero]
      dsimp only [stage0]
      rw [Filter.generate_empty]
      refine ⟨by simp, by simp, by simp, isShelahConsistent_univ hθ, fun n φ ρ ↦ ?_⟩
      cases n with
      | succ _ =>
        exact False.elim (not_lt_of_ge zero_le (Set.mem_Iio.mp (Ordinal.ToType.toOrd
            (ρ 0)).property))
      | zero => exact Filter.univ_mem' fun _ ↦ h0_eval _ _ φ
    | add_one α ih =>
      intro hα1
      have hα_lt : α < τ := lt_of_lt_of_le (ord_lt_add_one α) hα1
      have hih := ih hα_lt.le
      have hok : stepOK α (bfStage α) :=
        ⟨hα_lt, hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2⟩
      have hκ_mono : κOf α ≤ κOf (α + 1) :=
        max_le_max_left _ (Ordinal.card_le_card (ord_lt_add_one α).le)
      rw [hbf_succ]
      have hd : stepBF α (bfStage α) = _ := dite_eq_left hok
      rw [hd]
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (stepWitness α (bfStage α) hok)))))
      exact ⟨hspec.2.2.2.2.2.1.trans hκ_mono, hspec.2.2.2.2.2.2.1.trans hκ_mono,
        hspec.2.2.2.2.2.2.2.1.trans hκ_mono, hspec.2.2.2.2.2.2.2.2.1,
        formulaAgreeMod_congr_equiv (optEquivSucc α) hspec.2.2.2.2.2.2.2.2.2⟩
    | limit lam hlam ih =>
      intro hlam_le
      have hκ_inf : ℵ₀ ≤ κOf lam := (aleph0_lt_shelahMu hθ).le.trans (le_max_left _ _)
      have hlam_card : #(lam.ToType) ≤ κOf lam :=
        (Cardinal.mk_toType lam).trans_le (le_max_right _ _)
      have hne_lam : Nonempty lam.ToType := ⟨Ordinal.ToType.mk ⟨0, hlam.pos⟩⟩
      have hFc_lim : #(↑(((bfStage lam).F)ᶜ) : Type (max u v w)) ≤ κOf lam := by
        rw [hbf_lim hlam]; dsimp only [limBF]; rw [Set.compl_iInter]
        exact mk_iUnion_le_of_forall_le hκ_inf hlam_card fun b ↦
          let hb := (Ordinal.ToType.toOrd b).property
          (ih _ hb (hb.le.trans hlam_le)).1.trans (max_le_max_left _ (Ordinal.card_le_card hb.le))
      have hG_lim : #(bfStage lam).G ≤ κOf lam := by
        rw [hbf_lim hlam]; dsimp only [limBF]
        exact mk_iUnion_le_of_forall_le hκ_inf hlam_card fun b ↦
          let hb := (Ordinal.ToType.toOrd b).property
          (ih _ hb (hb.le.trans hlam_le)).2.1.trans (max_le_max_left _ (Ordinal.card_le_card hb.le))
      have hE_lim : #(bfStage lam).E ≤ κOf lam := by
        rw [hbf_lim hlam]; dsimp only [limBF]
        exact mk_iUnion_le_of_forall_le hκ_inf hlam_card fun b ↦
          let hb := (Ordinal.ToType.toOrd b).property
          (ih _ hb (hb.le.trans hlam_le)).2.2.1.trans
            (max_le_max_left _ (Ordinal.card_le_card hb.le))
      have hgen_iUnion : Filter.generate (bfStage lam).E =
          ⨅ b : lam.ToType, Filter.generate (bfStage (Ordinal.ToType.toOrd b).val).E := by
        rw [hbf_lim hlam]; dsimp only [limBF]
        refine le_antisymm (le_iInf fun b ↦ generate_le_generate
          (Set.subset_iUnion (fun b' : lam.ToType ↦ (bfStage
              (Ordinal.ToType.toOrd b').val).E) b)) ?_
        rw [Filter.le_generate_iff]
        rintro Z hZ
        obtain ⟨b, hbZ⟩ := Set.mem_iUnion.mp hZ
        exact iInf_le (fun b' : lam.ToType ↦
          Filter.generate (bfStage (Ordinal.ToType.toOrd b').val).E) b
          (Filter.mem_generate_of_mem hbZ)
      have hcons_lim : IsShelahConsistent hθ (bfStage lam).F (bfStage lam).G
          (Filter.generate (bfStage lam).E) := by
        rw [hgen_iUnion, hbf_lim hlam]; dsimp only [limBF]
        refine isShelahConsistent_directed
          (F := fun b : lam.ToType ↦ (bfStage (Ordinal.ToType.toOrd b).val).F)
          (G := fun b : lam.ToType ↦ (bfStage (Ordinal.ToType.toOrd b).val).G)
          (D := fun b : lam.ToType ↦ Filter.generate (bfStage (Ordinal.ToType.toOrd b).val).E)
          ?_ fun b ↦ (ih _ (Ordinal.ToType.toOrd b).property
            ((Ordinal.ToType.toOrd b).property.le.trans hlam_le)).2.2.2.1
        intro b₁ b₂
        let o₁ := (Ordinal.ToType.toOrd b₁).val
        let o₂ := (Ordinal.ToType.toOrd b₂).val
        have ho₁ : o₁ < lam := (Ordinal.ToType.toOrd b₁).property
        have ho₂ : o₂ < lam := (Ordinal.ToType.toOrd b₂).property
        let bm : lam.ToType := Ordinal.ToType.mk ⟨max o₁ o₂, Set.mem_Iio.mpr (max_lt ho₁ ho₂)⟩
        have hbm : (Ordinal.ToType.toOrd bm).val = max o₁ o₂ :=
          congrArg Subtype.val ((Ordinal.ToType.mk (o := lam)).symm_apply_apply _)
        have hm₁ := hbf_mono (hbm.symm ▸ le_max_left o₁ o₂ : o₁ ≤ (Ordinal.ToType.toOrd bm).val)
        have hm₂ := hbf_mono (hbm.symm ▸ le_max_right o₁ o₂ : o₂ ≤ (Ordinal.ToType.toOrd bm).val)
        exact ⟨bm, hm₁.1, hm₂.1, hm₁.2.1, hm₂.2.1, generate_le_generate hm₁.2.2.1,
          generate_le_generate hm₂.2.2.1⟩
      have hAgree_lim : FormulaAgreeMod L (bfStage lam).xMap (bfStage lam).yMap
          (Filter.generate (bfStage lam).E) := by
        intro n φ ρ
        cases n with
        | zero => exact Filter.univ_mem' fun _ ↦ h0_eval _ _ φ
        | succ k =>
          have huniv : (Finset.univ : Finset (Fin (k + 1))).Nonempty := Finset.univ_nonempty
          let o_max : Ordinal.{max u v w} :=
            Finset.univ.sup' huniv (fun r ↦ (Ordinal.ToType.toOrd (ρ r)).val)
          have ho_max_lt : o_max < lam :=
            (Finset.sup'_lt_iff huniv).mpr fun r _ ↦ Set.mem_Iio.mp (Ordinal.ToType.toOrd
                (ρ r)).property
          let β : Ordinal.{max u v w} := o_max + 1
          have hβ_lt : β < lam := hlam.add_one_lt ho_max_lt
          let ρ_β : Fin (k + 1) → β.ToType := fun r ↦
            Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd (ρ r)).val,
              Set.mem_Iio.mpr ((Finset.le_sup' (fun r' ↦ (Ordinal.ToType.toOrd (ρ r')).val)
                (Finset.mem_univ r)).trans_lt (ord_lt_add_one o_max))⟩
          have hmem_lam := generate_le_generate (hbf_mono hβ_lt.le).2.2.1
            ((ih β hβ_lt (hβ_lt.le.trans hlam_le)).2.2.2.2 (k + 1) φ ρ_β)
          refine Filter.mem_of_superset hmem_lam fun i hi ↦ ?_
          have hpair : ∀ r : Fin (k + 1),
              (bfStage lam).xMap (ρ r) i = (bfStage β).xMap (ρ_β r) i ∧
              (bfStage lam).yMap (ρ r) i = (bfStage β).yMap (ρ_β r) i := fun r ↦ by
            let ξ := (Ordinal.ToType.toOrd (ρ r)).val
            have hξβ : ξ < β :=
              (Finset.le_sup' (fun r' ↦ (Ordinal.ToType.toOrd (ρ r')).val)
                (Finset.mem_univ r)).trans_lt (ord_lt_add_one o_max)
            have hmk_r : Ordinal.ToType.mk ⟨ξ, Set.mem_Iio.mpr (hξβ.trans hβ_lt)⟩ = ρ r :=
              (Ordinal.ToType.mk (o := lam)).apply_symm_apply (ρ r)
            have hcoh := (hbf_mono hβ_lt.le).2.2.2 ξ hξβ
            rw [hmk_r] at hcoh
            exact ⟨congrFun hcoh.1 i, congrFun hcoh.2 i⟩
          have hx_eq : (fun r ↦ (bfStage lam).xMap (ρ r) i) =
              fun r ↦ (bfStage β).xMap (ρ_β r) i := funext fun r ↦ (hpair r).1
          have hy_eq : (fun r ↦ (bfStage lam).yMap (ρ r) i) =
              fun r ↦ (bfStage β).yMap (ρ_β r) i := funext fun r ↦ (hpair r).2
          simpa only [mem_ofPred_eq, hx_eq, hy_eq] using hi
      exact ⟨hFc_lim, hG_lim, hE_lim, hcons_lim, hAgree_lim⟩
  have hτ_inv := hbf_inv τ le_rfl
  let D_final : Filter I := Filter.generate (bfStage τ).E
  have hD_neBot : D_final.NeBot := hτ_inv.2.2.2.1.neBot
  let U : Ultrafilter I := Ultrafilter.of D_final
  have hU_le : (U : Filter I) ≤ D_final := Ultrafilter.of_le D_final
  let xPair : τ.ToType → I → M := (bfStage τ).xMap
  let yPair : τ.ToType → I → N := (bfStage τ).yMap
  have htask_match : ∀ idx : τ.ToType,
      (∀ x : I → M, taskEnum idx = Sum.inl x → xPair idx = x) ∧
      (∀ y : I → N, taskEnum idx = Sum.inr y → yPair idx = y) := fun idx ↦ by
    let α := (Ordinal.ToType.toOrd idx).val
    have hα_lt : α < τ := Set.mem_Iio.mp (Ordinal.ToType.toOrd idx).property
    have hmk_idx : Ordinal.ToType.mk ⟨α, Set.mem_Iio.mpr hα_lt⟩ = idx :=
      (Ordinal.ToType.mk (o := τ)).apply_symm_apply idx
    have hcoh := (hbf_mono (Order.add_one_le_of_lt hα_lt)).2.2.2 α (ord_lt_add_one α)
    rw [hmk_idx] at hcoh
    have hih := hbf_inv α hα_lt.le
    have hok : stepOK α (bfStage α) :=
      ⟨hα_lt, hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2⟩
    have hopt_top : optEquivSucc α
        (Ordinal.ToType.mk ⟨α, Set.mem_Iio.mpr (ord_lt_add_one α)⟩) = none := by
      have hsymm : (optEquivSucc α).symm none =
          Ordinal.ToType.mk ⟨α, Set.mem_Iio.mpr (ord_lt_add_one α)⟩ := rfl
      rw [← hsymm, _root_.Equiv.apply_symm_apply]
    have htask_α : taskAt α = taskEnum idx := by
      dsimp only [taskAt]; rw [dite_eq_left hα_lt, hmk_idx]
    have hd : stepBF α (bfStage α) = _ := dite_eq_left hok
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (stepWitness α (bfStage α) hok)))))
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · change (bfStage τ).xMap idx = x
      rw [hcoh.1, hbf_succ α, hd]; dsimp only; rw [hopt_top]
      exact hspec.1 x (htask_α.trans hx)
    · change (bfStage τ).yMap idx = y
      rw [hcoh.2, hbf_succ α, hd]; dsimp only; rw [hopt_top]
      exact hspec.2.1 y (htask_α.trans hy)
  let toUltM : τ.ToType → Language.Ultrapower U M := fun idx ↦ (xPair idx : Language.Ultrapower U M)
  let toUltN : τ.ToType → Language.Ultrapower U N := fun idx ↦ (yPair idx : Language.Ultrapower U N)
  have hrealize_eq : ∀ {n : ℕ} (φ : L.Formula (Fin n)) (ρ : Fin n → τ.ToType),
      φ.Realize (fun k ↦ toUltM (ρ k)) ↔ φ.Realize (fun k ↦ toUltN (ρ k)) := by
    intro n φ ρ
    have hmem : ∀ᶠ i in (U : Filter I),
        φ.Realize (fun k ↦ xPair (ρ k) i) ↔ φ.Realize (fun k ↦ yPair (ρ k) i) :=
      hU_le (hτ_inv.2.2.2.2 n φ ρ)
    have hM : φ.Realize (fun k ↦ toUltM (ρ k)) ↔ ∀ᶠ i in (U : Filter I),
        φ.Realize (fun k ↦ xPair (ρ k) i) :=
      Ultraproduct.realize_formula_cast (u := U) φ (fun k ↦ xPair (ρ k))
    have hN : φ.Realize (fun k ↦ toUltN (ρ k)) ↔ ∀ᶠ i in (U : Filter I),
        φ.Realize (fun k ↦ yPair (ρ k) i) :=
      Ultraproduct.realize_formula_cast (u := U) φ (fun k ↦ yPair (ρ k))
    exact hM.trans ((Filter.eventually_congr hmem).trans hN.symm)
  have hsurjM : Function.Surjective toUltM := fun q ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    let idx : τ.ToType := taskEnum.symm (Sum.inl x)
    have hx_eq : xPair idx = x := (htask_match idx).1 x (taskEnum.apply_symm_apply (Sum.inl x))
    exact ⟨idx, congrArg (fun f : I → M ↦ (f : Language.Ultrapower U M)) hx_eq⟩
  have hsurjN : Function.Surjective toUltN := fun q ↦ by
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    let idx : τ.ToType := taskEnum.symm (Sum.inr y)
    have hy_eq : yPair idx = y := (htask_match idx).2 y (taskEnum.apply_symm_apply (Sum.inr y))
    exact ⟨idx, congrArg (fun f : I → N ↦ (f : Language.Ultrapower U N)) hy_eq⟩
  have heq_iff : ∀ idx₁ idx₂ : τ.ToType,
      toUltM idx₁ = toUltM idx₂ ↔ toUltN idx₁ = toUltN idx₂ := fun idx₁ idx₂ ↦ by
    have h := hrealize_eq ((Term.var (0 : Fin 2)).equal (Term.var 1)) ![idx₁, idx₂]
    simpa [Formula.realize_equal] using h
  choose secM hsecM using hsurjM
  choose secN hsecN using hsurjN
  let eEquiv : Language.Ultrapower U M ≃ Language.Ultrapower U N :=
    { toFun := fun q ↦ toUltN (secM q)
      invFun := fun q' ↦ toUltM (secN q')
      left_inv := fun q ↦ by
        have hN : toUltN (secN (toUltN (secM q))) = toUltN (secM q) := hsecN _
        exact ((heq_iff _ _).mpr hN).trans (hsecM q)
      right_inv := fun q' ↦ by
        have hM : toUltM (secM (toUltM (secN q'))) = toUltM (secN q') := hsecM _
        exact ((heq_iff _ _).mp hM).trans (hsecN q') }
  let e : Language.Ultrapower U M ≃[L] Language.Ultrapower U N :=
    { toEquiv := eEquiv
      map_fun' := fun {n} f xs ↦ by
        let ρ : Fin (n + 1) → τ.ToType :=
          Fin.cons (secM (Structure.funMap f xs)) (fun k ↦ secM (xs k))
        let φ : L.Formula (Fin (n + 1)) :=
          (Term.func f (fun k ↦ Term.var k.succ)).equal (Term.var 0)
        have hM : φ.Realize (fun j ↦ toUltM (ρ j)) := by
          simp only [φ, Formula.realize_equal, Term.realize_func, Term.realize_var, ρ,
            Fin.cons_succ, Fin.cons_zero, hsecM]
        have hN := (hrealize_eq φ ρ).mp hM
        simp only [φ, Formula.realize_equal, Term.realize_func, Term.realize_var, ρ,
          Fin.cons_succ, Fin.cons_zero] at hN
        exact hN.symm
      map_rel' := fun {n} r xs ↦ by
        let φ : L.Formula (Fin n) := r.formula (fun k ↦ Term.var k)
        have hR := (hrealize_eq φ (fun k ↦ secM (xs k))).symm
        simp only [φ, Formula.Realize, Relations.formula, Relations.boundedFormula,
          BoundedFormula.Realize, Term.realize_relabel, Term.realize_var, hsecM] at hR
        exact hR }
  exact ⟨I, U, ⟨e⟩⟩

@[instance_reducible]
private def uliftStructure (L : Language.{u, v}) (M : Type w1) [L.Structure M] :
    L.Structure (ULift.{w2, w1} M) where
  funMap f xs := ULift.up (Structure.funMap f (fun i ↦ (xs i).down))
  RelMap r xs := Structure.RelMap r (fun i ↦ (xs i).down)

private def uliftEquiv (L : Language.{u, v}) (M : Type w1) [L.Structure M] :
    let _ := uliftStructure.{u, v, w1, w2} L M
    ULift.{w2, w1} M ≃[L] M := by
  let _ := uliftStructure.{u, v, w1, w2} L M
  exact { toEquiv := Equiv.ulift, map_fun' := fun _ _ ↦ rfl, map_rel' := fun _ _ ↦ Iff.rfl }

end PaperLib.FirstOrder.Language

end KeislerShelahProof

public section

noncomputable section

universe u v w w1 w2

open Filter FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

/-! ### 1. Base Cases and Sharpness Witnesses Under Standard Lean Axioms -/

/-- **Base case**: any first-order isomorphism `M ≃[L] N` induces an ultrapower isomorphism along
the principal ultrafilter on `ULift PUnit`. -/
theorem exists_ultrapower_equiv_of_equiv {L : Language.{u, v}} {M : Type w1} {N : Type w2}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    ∃ (I : Type (max u v w1 w2)) (U : Ultrafilter I),
      Nonempty (Language.Ultrapower U M ≃[L] Language.Ultrapower U N) :=
  ⟨ULift.{max u v w1 w2} PUnit, pure (ULift.up PUnit.unit),
    ⟨e.ultrapowerEquiv (pure (ULift.up PUnit.unit))⟩⟩

/-- **Łoś converse**: if two structures admit isomorphic ultrapowers along some ultrafilter `U`,
then they are elementarily equivalent under standard Lean axioms. -/
theorem elementarilyEquivalent_of_exists_ultrapower_equiv {L : Language.{u, v}}
    {M : Type w1} {N : Type w2} [L.Structure M] [L.Structure N]
    (h : ∃ (I : Type w) (U : Ultrafilter I),
      Nonempty (Language.Ultrapower U M ≃[L] Language.Ultrapower U N)) :
    M ≅[L] N := by
  obtain ⟨I, U, hEquiv⟩ := h
  exact Language.Ultrapower.elementarilyEquivalent_of_nonempty_equiv U hEquiv

/-- **Hypothesis-sharpness lemma (necessity of `M ≅[L] N`)**: non-elementarily-equivalent
`L`-structures admit no ultrafilter `U` with isomorphic ultrapowers. -/
theorem not_exists_ultrapower_equiv_of_not_elementarilyEquivalent {L : Language.{u, v}}
    {M : Type w1} {N : Type w2} [L.Structure M] [L.Structure N] (hnot : ¬ (M ≅[L] N)) :
    ¬ ∃ (I : Type w) (U : Ultrafilter I),
      Nonempty (Language.Ultrapower U M ≃[L] Language.Ultrapower U N) :=
  fun h ↦ hnot (elementarilyEquivalent_of_exists_ultrapower_equiv h)

/-! ### 2. The Keisler–Shelah Ultrapower Isomorphism Theorem -/

/-- **Keisler–Shelah Ultrapower Isomorphism Theorem** (S. Shelah, *Every two elementarily
equivalent models have isomorphic ultrapowers*, Israel J. Math. **10** (1971), 224–233;
W. Hodges, *Model Theory*, Cambridge Univ. Press, 1993, Theorem 9.5.7):
any two elementarily equivalent `L`-structures `M` and `N` admit an index set `I` and an
ultrafilter `U` on `I` whose ultrapowers `Language.Ultrapower U M` and `Language.Ultrapower U N`
are isomorphic as `L`-structures.

Proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via
Shelah's `< μ`-consistent function family (`CStarAlgebra.IsShelahConsistent`) and transfinite
back-and-forth type realization. -/
theorem ElementarilyEquivalent.exists_ultrapower_equiv
    {L : Language.{u, v}} {M : Type w1} {N : Type w2}
    [L.Structure M] [L.Structure N] (h : M ≅[L] N) :
    ∃ (I : Type (max u v w1 w2)) (U : Ultrafilter I),
      Nonempty (Language.Ultrapower U M ≃[L] Language.Ultrapower U N) := by
  have hEmpty_iff : IsEmpty M ↔ IsEmpty N := by
    let σ : L.Sentence := BoundedFormula.all ⊥
    have hM : M ⊨ σ ↔ IsEmpty M := by
      simp [σ, Sentence.Realize, Formula.Realize, BoundedFormula.Realize, isEmpty_iff]
    have hN : N ⊨ σ ↔ IsEmpty N := by
      simp [σ, Sentence.Realize, Formula.Realize, BoundedFormula.Realize, isEmpty_iff]
    exact hM.symm.trans ((h.realize_sentence σ).trans hN)
  rcases isEmpty_or_nonempty M with hE | hNE
  · have hEN : IsEmpty N := hEmpty_iff.mp hE
    let e : M ≃[L] N :=
      { toEquiv := Equiv.equivOfIsEmpty M N
        map_fun' := fun {n} f xs ↦ isEmptyElim (Structure.funMap f xs)
        map_rel' := fun {n} r xs ↦ by
          cases n with
          | zero =>
            have hsent := h.realize_sentence (r.formula Fin.elim0)
            have hM : M ⊨ r.formula Fin.elim0 ↔ Structure.RelMap r xs := by
              have harg : (fun i : Fin 0 ↦
                  (Term.relabel Sum.inl (Fin.elim0 i : L.Term Empty)).realize
                    (Sum.elim (default : Empty → M) (default : Fin 0 → M))) = xs :=
                Subsingleton.elim _ _
              simpa only [Sentence.Realize, Formula.Realize, Relations.formula,
                Relations.boundedFormula, BoundedFormula.Realize] using (by rw [harg] : _)
            have hN : N ⊨ r.formula Fin.elim0 ↔
                Structure.RelMap r ((Equiv.equivOfIsEmpty M N) ∘ xs) := by
              have harg : (fun i : Fin 0 ↦
                  (Term.relabel Sum.inl (Fin.elim0 i : L.Term Empty)).realize
                    (Sum.elim (default : Empty → N) (default : Fin 0 → N))) =
                  ((Equiv.equivOfIsEmpty M N) ∘ xs) := Subsingleton.elim _ _
              simpa only [Sentence.Realize, Formula.Realize, Relations.formula,
                Relations.boundedFormula, BoundedFormula.Realize] using (by rw [harg] : _)
            exact hN.symm.trans (hsent.symm.trans hM)
          | succ _ => exact isEmptyElim (xs 0) }
    exact exists_ultrapower_equiv_of_equiv e
  · have hNN : Nonempty N :=
      not_isEmpty_iff.mp (fun hEN ↦ (not_isEmpty_iff.mpr hNE) (hEmpty_iff.mpr hEN))
    let _ : L.Structure (ULift.{max u v w2, w1} M) := uliftStructure.{u, v, w1, max u v w2} L M
    let _ : L.Structure (ULift.{max u v w1, w2} N) := uliftStructure.{u, v, w2, max u v w1} L N
    let eM : ULift.{max u v w2, w1} M ≃[L] M := uliftEquiv.{u, v, w1, max u v w2} L M
    let eN : ULift.{max u v w1, w2} N ≃[L] N := uliftEquiv.{u, v, w2, max u v w1} L N
    have hMN' : ULift.{max u v w2, w1} M ≅[L] ULift.{max u v w1, w2} N :=
      eM.toElementaryEmbedding.elementarilyEquivalent.trans
        (h.trans eN.symm.toElementaryEmbedding.elementarilyEquivalent)
    obtain ⟨I, U, ⟨eUlt⟩⟩ :=
      exists_ultrapower_equiv_same_univ.{u, v, max w1 w2} (L := L) hMN'
    exact ⟨I, U, ⟨(eN.ultrapowerEquiv U).comp (eUlt.comp (eM.symm.ultrapowerEquiv U))⟩⟩

/-- **Full Keisler–Shelah equivalence**: two `L`-structures are elementarily equivalent if and only
if they have isomorphic ultrapowers along some ultrafilter. -/
theorem elementarilyEquivalent_iff_exists_ultrapower_equiv
    {L : Language.{u, v}} {M : Type w1} {N : Type w2} [L.Structure M] [L.Structure N] :
    (M ≅[L] N) ↔
      ∃ (I : Type (max u v w1 w2)) (U : Ultrafilter I),
        Nonempty (Language.Ultrapower U M ≃[L] Language.Ultrapower U N) :=
  ⟨ElementarilyEquivalent.exists_ultrapower_equiv,
    elementarilyEquivalent_of_exists_ultrapower_equiv⟩

end PaperLib.FirstOrder.Language

/-! ### 3. Sharpness of Ultrapower Passage and Valued-Field Keisler–Shelah Bridges -/

namespace PaperLib.FirstOrder.ValuedField

open _root_.FirstOrder.ValuedField

/-- **Sharpness of passing to an ultrapower (under standard Lean axioms)**: the fields
`AlgebraicClosure ℚ` and `AlgebraicClosure (HahnSeries ℤ ℚ)` satisfy `RingElemEquiv` (both being
algebraically closed of characteristic zero), yet are NOT directly ring-isomorphic because the
former is countable while the latter has cardinality at least continuum. -/
theorem ringElemEquiv_and_not_nonempty_ringEquiv_algClosure :
    RingElemEquiv (AlgebraicClosure ℚ) (AlgebraicClosure (HahnSeries ℤ ℚ)) ∧
      ¬ Nonempty (AlgebraicClosure ℚ ≃+* AlgebraicClosure (HahnSeries ℤ ℚ)) := by
  have hCZ1 : CharZero (HahnSeries ℤ ℚ) :=
    ⟨fun a b hab ↦ Nat.cast_injective (R := ℚ) <| HahnSeries.C_injective (by simpa using hab)⟩
  have hCZ2 : CharZero (AlgebraicClosure (HahnSeries ℤ ℚ)) :=
    ⟨fun a b hab ↦ Nat.cast_injective (R := HahnSeries ℤ ℚ) <|
      (algebraMap (HahnSeries ℤ ℚ) (AlgebraicClosure (HahnSeries ℤ ℚ))).injective
        (by simpa using hab)⟩
  have hCP : CharP (AlgebraicClosure (HahnSeries ℤ ℚ)) 0 :=
    CharP.ofCharZero (AlgebraicClosure (HahnSeries ℤ ℚ))
  refine ⟨RingElemEquiv.of_isAlgClosed_same_char 0, ?_⟩
  rintro ⟨e⟩
  have hcard_eq : Cardinal.mk (AlgebraicClosure ℚ) =
      Cardinal.mk (AlgebraicClosure (HahnSeries ℤ ℚ)) :=
    Cardinal.mk_congr e.toEquiv
  have hle_aleph0 : Cardinal.mk (AlgebraicClosure ℚ) ≤ Cardinal.aleph0 := by
    calc
      Cardinal.mk (AlgebraicClosure ℚ) ≤ max (Cardinal.mk ℚ) Cardinal.aleph0 :=
        Algebra.IsAlgebraic.cardinalMk_le_max ℚ (AlgebraicClosure ℚ)
      _ = Cardinal.aleph0 := max_eq_right (Cardinal.mk_le_aleph0 (α := ℚ))
  have hinj_seq : Function.Injective
      (fun (f : ℕ → Bool) ↦
        algebraMap (HahnSeries ℤ ℚ) (AlgebraicClosure (HahnSeries ℤ ℚ))
          (HahnSeries.ofSuppBddBelow
            (fun z : ℤ ↦ if 0 ≤ z then (if f z.toNat then (1 : ℚ) else 0) else 0)
            ⟨0, fun z hz ↦ by
              by_contra hlt
              have hzneg : ¬ (0 ≤ z) := not_le.mpr (lt_of_not_ge hlt)
              exact hz (by simp [hzneg])⟩)) := by
    intro f g hfg
    have hfg' := (algebraMap (HahnSeries ℤ ℚ) (AlgebraicClosure (HahnSeries ℤ ℚ))).injective hfg
    ext n
    have hc := congrArg (fun s : HahnSeries ℤ ℚ ↦ s.coeff (n : ℤ)) hfg'
    change (if 0 ≤ (n : ℤ) then (if f (n : ℤ).toNat then (1 : ℚ) else 0) else 0) =
      (if 0 ≤ (n : ℤ) then (if g (n : ℤ).toNat then (1 : ℚ) else 0) else 0) at hc
    simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at hc
    cases hb₁ : f n <;> cases hb₂ : g n <;> simp_all
  have hcont_le : Cardinal.continuum ≤ Cardinal.mk (AlgebraicClosure (HahnSeries ℤ ℚ)) := by
    calc
      Cardinal.continuum = (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by rw [Cardinal.continuum]
      _ = Cardinal.mk (ℕ → Bool) := by simp
      _ ≤ Cardinal.mk (AlgebraicClosure (HahnSeries ℤ ℚ)) :=
        Cardinal.mk_le_of_injective hinj_seq
  have hbad : Cardinal.continuum ≤ Cardinal.aleph0 :=
    hcont_le.trans (hcard_eq.symm.trans_le hle_aleph0)
  exact Cardinal.aleph0_lt_continuum.not_ge hbad

/-- Canonical $\mathcal{L}_{\mathrm{val}}$-isomorphism between
`(UltrapowerField U K, ultrapower U A)` and `Language.Ultrapower U K` equipped with
`valStructure A`. -/
private def ultrapowerValStructureEquiv {I : Type v} (U : Ultrafilter I) {K : Type u}
    [_root_.Field K] (A : ValuationSubring K) :
    let _ := valStructure A
    let _ := valStructure (ultrapower U A)
    Language.valuedRing.Equiv (UltrapowerField U K) (Language.Ultrapower U K) := by
  let _ := valStructure A
  let _ := valStructure (ultrapower U A)
  refine
    { toEquiv := UltrapowerField.toUltrapower U K
      map_fun' := ?_
      map_rel' := ?_ }
  · intro n f x
    choose g hg using fun j : Fin n ↦ UltrapowerField.exists_ofFun (x j)
    have hx_eq : x = fun j ↦ UltrapowerField.ofFun U (g j) := funext fun j ↦ (hg j).symm
    rw [hx_eq]
    have hcomp : ((UltrapowerField.toUltrapower U K).toFun ∘
        fun j ↦ UltrapowerField.ofFun U (g j)) =
        fun j ↦ ((g j : (U : Filter I).Product (fun _ ↦ K)) : Language.Ultrapower U K) := rfl
    rw [hcomp]
    have hcast := Language.Ultraproduct.funMap_cast
      (L := Language.valuedRing) (M := fun _ ↦ K) (u := U) f g
    refine Eq.trans ?_ hcast.symm
    rcases f with f | f
    · rw [valStructure_funMap_inl]
      cases f <;> rfl
    · exact Empty.elim f
  · intro n r x
    rcases r with r | r
    · exact Empty.elim r
    · cases n with
      | zero => exact Empty.elim r
      | succ m =>
        cases m with
        | zero =>
          rcases r with ⟨⟩
          have hr : (Sum.inr () : Language.valuedRing.Relations 1) =
              Language.valuedRing.valRel := Language.valuedRing.valRel_def.symm
          rw [hr, valStructure_relMap_valRel]
          obtain ⟨g, hg⟩ := UltrapowerField.exists_ofFun (x 0)
          have h0eq : ((UltrapowerField.toUltrapower U K).toFun ∘ x) =
              fun _ : Fin 1 ↦ (g : Language.Ultrapower U K) := by
            ext i
            fin_cases i
            exact congrArg (UltrapowerField.toUltrapower U K) hg.symm
          rw [h0eq, ← hg]
          change (∀ᶠ j in (U : Filter I),
              @Language.Structure.RelMap _ K (valStructure A) 1
                Language.valuedRing.valRel (fun _ : Fin 1 ↦ g j)) ↔
            UltrapowerField.ofFun U g ∈ ultrapower U A
          have h1 : ∀ j : I, (fun _ : Fin 1 ↦ g j) = ![g j] := fun j ↦ by
            ext k; fin_cases k; rfl
          simp_rw [h1, valStructure_relMap_valRel, Matrix.cons_val_zero, mem_ultrapower_ofFun_iff]
        | succ k => exact Empty.elim r

/-- Extract a ring isomorphism and valuation-subring compatibility from an
$\mathcal{L}_{\mathrm{val}}$-isomorphism between valued fields. -/
private def ringEquivOfValuedRingEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] (A : ValuationSubring K) (B : ValuationSubring L)
    (e : @Language.Equiv Language.valuedRing K L (valStructure A) (valStructure B)) :
    { φ : K ≃+* L // B.comap φ.toRingHom = A } := by
  let _ := valStructure A
  let _ := valStructure B
  refine ⟨{ toEquiv := e.toEquiv
            map_mul' := fun x y ↦ e.map_fun (Sum.inl FirstOrder.Ring.mulFunc) ![x, y]
            map_add' := fun x y ↦ e.map_fun (Sum.inl FirstOrder.Ring.addFunc) ![x, y] }, ?_⟩
  ext x
  have hcomp : (⇑e ∘ ![x]) = ![e x] := by
    ext i
    fin_cases i
    rfl
  have hrel := e.map_rel Language.valuedRing.valRel ![x]
  rw [hcomp] at hrel
  change (valStructure B).RelMap Language.valuedRing.valRel ![e x] ↔
    (valStructure A).RelMap Language.valuedRing.valRel ![x] at hrel
  rw [valStructure_relMap_valRel, valStructure_relMap_valRel] at hrel
  exact hrel

/-- **Valued-Field Keisler–Shelah Theorem**: if two valued fields `(K, A)` and `(L, B)` satisfy
`ValElemEquiv A B`, there exist an index type `I`, an ultrafilter `U : Ultrafilter I`, and a ring
isomorphism `φ : UltrapowerField U K ≃+* UltrapowerField U L` identifying `ultrapower U A` with
`(ultrapower U B).comap φ.toRingHom`. -/
theorem ValElemEquiv.exists_ultrapower_ringEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] {A : ValuationSubring K} {B : ValuationSubring L}
    (hAB : ValElemEquiv A B) :
    ∃ (I : Type (max u v)) (U : Ultrafilter I)
      (φ : UltrapowerField U K ≃+* UltrapowerField U L),
      (ultrapower U B).comap φ.toRingHom = ultrapower U A := by
  let _ := valStructure A
  let _ := valStructure B
  have hElem : @Language.ElementarilyEquivalent Language.valuedRing K L
      (valStructure A) (valStructure B) := hAB
  obtain ⟨I, U, ⟨eUlt⟩⟩ :=
    PaperLib.FirstOrder.Language.ElementarilyEquivalent.exists_ultrapower_equiv hElem
  let _ := valStructure (ultrapower U A)
  let _ := valStructure (ultrapower U B)
  let eK := ultrapowerValStructureEquiv U A
  let eL := ultrapowerValStructureEquiv U B
  let eComp : @Language.Equiv Language.valuedRing (UltrapowerField U K) (UltrapowerField U L)
      (valStructure (ultrapower U A)) (valStructure (ultrapower U B)) :=
    eL.symm.comp (eUlt.comp eK)
  obtain ⟨φ, hφ⟩ := ringEquivOfValuedRingEquiv (ultrapower U A) (ultrapower U B) eComp
  exact ⟨I, U, φ, hφ⟩

/-- **Field Keisler–Shelah Theorem**: if two fields `K` and `L` satisfy `RingElemEquiv K L`, there
exist an index type `I`, an ultrafilter `U : Ultrafilter I`, and a ring isomorphism
`UltrapowerField U K ≃+* UltrapowerField U L`. -/
theorem RingElemEquiv.exists_ultrapowerField_ringEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] (hKL : RingElemEquiv K L) :
    ∃ (I : Type (max u v)) (U : Ultrafilter I),
      Nonempty (UltrapowerField U K ≃+* UltrapowerField U L) := by
  have hTopDef : (⊤ : ValuationSubring K).IsZeroDefinable :=
    ⟨BoundedFormula.equal (Term.var (Sum.inl (0 : Fin 1))) (Term.var (Sum.inl (0 : Fin 1))),
      fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ ValuationSubring.mem_top _⟩⟩
  have hTop : ValElemEquiv (⊤ : ValuationSubring K) (⊤ : ValuationSubring L) := by
    obtain ⟨B, -, hAB⟩ := hTopDef.exists_valElemEquiv_of_ringElemEquiv hKL
    have hB_top : B = ⊤ := by
      by_contra hne
      exact (hAB.ne_top_iff.mpr hne) rfl
    rwa [hB_top] at hAB
  obtain ⟨I, U, φ, -⟩ := ValElemEquiv.exists_ultrapower_ringEquiv hTop
  exact ⟨I, U, ⟨φ⟩⟩

private lemma not_nonempty_ultrapowerField_ringEquiv_zmod_aux {I : Type*} (U : Ultrafilter I) :
    ¬ Nonempty (UltrapowerField U (ZMod 2) ≃+* UltrapowerField U (ZMod 3)) := by
  have h20 : (2 : ZMod 2) = 0 := by decide
  have h23 : (2 : ZMod 3) ≠ 0 := by decide
  rintro ⟨e⟩
  have h0_2 : (1 + 1 : UltrapowerField U (ZMod 2)) = 0 := by
    change UltrapowerField.ofFun U (fun _ ↦ (1 + 1 : ZMod 2)) =
      UltrapowerField.ofFun U (fun _ ↦ 0)
    exact (UltrapowerField.ofFun_eq_iff U).mpr (Filter.Eventually.of_forall fun _ ↦ h20)
  have h0_3 : (1 + 1 : UltrapowerField U (ZMod 3)) = 0 := by
    have hmap : e (1 + 1) = 1 + 1 := by rw [map_add, map_one]
    rw [h0_2, map_zero] at hmap
    exact hmap.symm
  have hev : ∀ᶠ _ : I in (U : Filter I), (1 + 1 : ZMod 3) = 0 :=
    (UltrapowerField.ofFun_eq_iff U).mp h0_3
  obtain ⟨_, hbad⟩ := hev.exists
  exact h23 hbad

/-- **Hypothesis-sharpness counterexample (necessity of `RingElemEquiv`)**: `ZMod 2` and `ZMod 3`
do not satisfy `RingElemEquiv` and admit no ultrafilter `U` over any index universe with
ring-isomorphic `UltrapowerField`s. -/
theorem not_exists_ultrapowerField_ringEquiv_zmod :
    ¬ RingElemEquiv (ZMod 2) (ZMod 3) ∧
      ¬ ∃ (I : Type u) (U : Ultrafilter I),
        Nonempty (UltrapowerField U (ZMod 2) ≃+* UltrapowerField U (ZMod 3)) :=
  ⟨fun hRing ↦
      let ⟨_, U₀, hne⟩ := RingElemEquiv.exists_ultrapowerField_ringEquiv hRing
      not_nonempty_ultrapowerField_ringEquiv_zmod_aux U₀ hne,
    fun ⟨_, U, hne⟩ ↦ not_nonempty_ultrapowerField_ringEquiv_zmod_aux U hne⟩

/-- **Non-degenerate witness for Keisler–Shelah (under standard Lean axioms)**: the non-isomorphic
algebraically closed characteristic-zero fields `AlgebraicClosure ℚ` and
`AlgebraicClosure (HahnSeries ℤ ℚ)` admit ring-isomorphic `UltrapowerField`s along a common
ultrafilter. -/
theorem exists_ultrapowerField_ringEquiv_algClosure_and_not_equiv :
    (∃ (I : Type) (U : Ultrafilter I),
        Nonempty (UltrapowerField U (AlgebraicClosure ℚ) ≃+*
          UltrapowerField U (AlgebraicClosure (HahnSeries ℤ ℚ)))) ∧
      ¬ Nonempty (AlgebraicClosure ℚ ≃+* AlgebraicClosure (HahnSeries ℤ ℚ)) :=
  ⟨RingElemEquiv.exists_ultrapowerField_ringEquiv
      ringElemEquiv_and_not_nonempty_ringEquiv_algClosure.1,
    ringElemEquiv_and_not_nonempty_ringEquiv_algClosure.2⟩

end PaperLib.FirstOrder.ValuedField
