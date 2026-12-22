module

public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.EffectiveAmalgProd
public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.EffectiveHNN
public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.EffectiveMem
public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.HaltingBenign
public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.HigmanBaseEffective
public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.StrongBenign
public import TauCeti.Computability.RE

import PaperLib.Computability.EffectiveAlgebra.Basic
import PaperLib.GroupTheory.Presentation.FinitelyPresented.Basic
import PaperLib.GroupTheory.Presentation.FinitelyPresented.Extension
import Mathlib.Computability.Primrec.List
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.FinCases
import TauCeti.Computability.Partrec.List
import TauCeti.GroupTheory.HNNExtension.Basic
import TauCeti.GroupTheory.HNNExtension.Centralizer
import TauCeti.GroupTheory.HNNExtension.DehnTwist
import TauCeti.GroupTheory.HNNExtension.Double
import TauCeti.GroupTheory.HNNExtension.FreeFactor
import TauCeti.GroupTheory.HNNExtension.Map
import TauCeti.GroupTheory.HNNExtension.Torsion

/-!
# Decidable Subgroups of Free Groups Are Strongly Benign

Every subgroup `R ≤ FreeGroup (Fin n)` with `ComputablePred (· ∈ R)` is strongly benign
(`ClaphamEmbedding.isStronglyBenign_of_computablePred`), building on
`ClaphamEmbedding.isStronglyBenign_of_computablePred_nat` from `HaltingBenign`:

1. **Base-`(2n + 1)` word coding and word graph**: `wordCode`, primitive recursive partial inverse
   `decodeWordCode`, and `isStronglyBenign_wordGraph`.
2. **Amalgamated-product projection and main theorem**: effective membership for sup-subgroups in
   amalgamated products, yielding `isStronglyBenign_of_computablePred`.

All proofs use only standard Lean axioms.
-/

public section
open scoped Monoid.Coprod Pointwise
namespace PaperLib.ClaphamEmbedding

/-! ### 0. Shared Computability and Algebraic Helpers -/
section Helpers
private lemma primrec_intEquiv : Primrec Equiv.intEquivNatSumNat :=
  Primrec.encode_iff.1 <| Primrec.encode.of_eq fun z ↦ by cases z <;> rfl

private lemma primrec_int_toNat : Primrec Int.toNat :=
  (Primrec.sumCasesOn primrec_intEquiv Primrec.snd.to₂ (Primrec.const 0).to₂).of_eq fun z ↦ by
    cases z <;> rfl

private lemma primrec_int_natAbs : Primrec Int.natAbs :=
  (Primrec.sumCasesOn primrec_intEquiv Primrec.snd.to₂ (Primrec.succ.comp Primrec.snd).to₂).of_eq
    fun z ↦ by cases z <;> rfl

private lemma primrecPred_int_nonneg : PrimrecPred fun z : ℤ ↦ 0 ≤ z :=
  (Primrec.eq.comp (Primrec.sumCasesOn primrec_intEquiv (Primrec.const true).to₂
    (Primrec.const false).to₂) (Primrec.const true)).of_eq fun
      | .ofNat n => iff_of_true rfl (Int.natCast_nonneg n)
      | .negSucc _ => iff_of_false Bool.false_ne_true (by omega)

private lemma primrec_fin_eval {m : ℕ} {σ : Type*} [Primcodable σ] (i : Fin m) :
    Primrec fun v : Fin m → σ ↦ v i := Primrec.fin_app.comp Primrec.id (Primrec.const i)

private lemma computablePred_comap {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} {P : β → Prop} {Q : α → Prop} (hf : Computable f) (hP : ComputablePred P)
    (h : ∀ a, P (f a) ↔ Q a) : ComputablePred Q :=
  (ComputablePred.computable_of_manyOneReducible ⟨f, hf, fun _ ↦ Iff.rfl⟩ hP).of_eq h

private lemma computable_bool_and {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ f a && g a :=
  (Computable.cond hf hg (Computable.const false)).of_eq fun a ↦ by cases f a <;> rfl

private lemma computable_list_foldl_simple {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β → α} (hf : Computable fun p : α × β ↦ f p.1 p.2) :
    Computable fun p : α × List β ↦ p.2.foldl f p.1 :=
  Computable.list_foldl Computable.snd Computable.fst (hf.comp Computable.snd).to₂

private lemma hasSolvableWordProblem_prod {A B : Type*} [Group A] [Group B]
    (hA : Group.HasSolvableWordProblem A) (hB : Group.HasSolvableWordProblem B) :
    Group.HasSolvableWordProblem (A × B) :=
  Group.hasDecidableMem_singleton_one_iff.mp <| (show ({1} : Set (A × B)) =
      ({1} : Set A) ×ˢ ({1} : Set B) by ext ⟨a, b⟩; exact Prod.mk_eq_one) ▸
    (Group.hasDecidableMem_singleton_one_iff.mpr hA).prod_set
      (Group.hasDecidableMem_singleton_one_iff.mpr hB)

private lemma hasDecidableMem_map_of_injective {A B : Type*} [Group A] [Group B] [Group.FG A]
    {j : A →* B} (hj : Function.Injective j) (hWPB : Group.HasSolvableWordProblem B)
    (hj_range : Group.HasDecidableMem (j.range : Set B)) {S : Set A}
    (hS : Group.HasDecidableMem S) : Group.HasDecidableMem (j '' S) := by
  obtain ⟨_, φA, hφA, hS_comp⟩ := hS; obtain ⟨_, φB, hφB, _⟩ := id hWPB
  have : Group.FG j.range := Group.fg_of_surjective j.rangeRestrict_surjective
  obtain ⟨lift, hlift_comp, hlift_spec⟩ := Group.exists_computable_lift_of_fg hφB hφA hWPB
    hj_range (MonoidHom.ofInjective hj).symm.toMonoidHom
  have hlift_j : ∀ w, φB w ∈ j.range → j (φA (lift w)) = φB w := fun w hr ↦ by
    have h2 : j (φA (lift w)) = ((MonoidHom.ofInjective hj)
        ((MonoidHom.ofInjective hj).symm ⟨φB w, hr⟩) : B) := by rw [hlift_spec w hr]; rfl
    simpa using h2
  exact (Group.hasDecidableMem_iff_of_surjective hφB).mpr
    ((((Group.hasDecidableMem_iff_of_surjective hφB).mp hj_range).and
      (computablePred_comap hlift_comp hS_comp fun _ ↦ Iff.rfl)).of_eq fun w ↦
      ⟨fun ⟨hr, hs⟩ ↦ ⟨φA (lift w), hs, hlift_j w hr⟩,
        fun ⟨a, ha, hja⟩ ↦ ⟨⟨a, hja⟩, hj ((hlift_j w ⟨a, hja⟩).trans hja.symm) ▸ ha⟩⟩)

private lemma subgroup_map_mul_image {A B : Type*} [Group A] [Group B]
    (j : A →* B) (S T : Subgroup A) :
    ((S.map j : Subgroup B) : Set B) * ((T.map j : Subgroup B) : Set B) =
      j '' ((S : Set A) * (T : Set A)) := by
  ext x; simp only [Set.mem_mul, SetLike.mem_coe, Subgroup.mem_map, Set.mem_image]
  exact ⟨fun ⟨_, ⟨a, ha, h1⟩, _, ⟨b, hb, h2⟩, h3⟩ ↦ ⟨a * b, ⟨a, ha, b, hb, rfl⟩, by
      rw [map_mul, h1, h2]; exact h3⟩,
    fun ⟨_, ⟨a, ha, b, hb, h1⟩, h2⟩ ↦ ⟨j a, ⟨a, ha, rfl⟩, j b, ⟨b, hb, rfl⟩, by
      rw [← map_mul, h1]; exact h2⟩⟩

private lemma fg_zpowers {G : Type*} [Group G] (g : G) : Group.FG (Subgroup.zpowers g) :=
  Group.fg_of_surjective (f := (zpowersHom G g).rangeRestrict)
    (zpowersHom G g).rangeRestrict_surjective

private lemma fg_sup {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    (h₁ : Group.FG H₁) (h₂ : Group.FG H₂) : Group.FG (H₁ ⊔ H₂ : Subgroup G) := by
  obtain ⟨T₁, hT₁, hF₁⟩ := Group.fg_iff.mp h₁; obtain ⟨T₂, hT₂, hF₂⟩ := Group.fg_iff.mp h₂
  let i₁ : H₁ →* (H₁ ⊔ H₂ : Subgroup G) := Subgroup.inclusion le_sup_left
  let i₂ : H₂ →* (H₁ ⊔ H₂ : Subgroup G) := Subgroup.inclusion le_sup_right
  refine Group.fg_iff.mpr ⟨i₁ '' T₁ ∪ i₂ '' T₂, ?_, (hF₁.image i₁).union (hF₂.image i₂)⟩
  have hle : H₁ ⊔ H₂ ≤ (Subgroup.closure (i₁ '' T₁ ∪ i₂ '' T₂)).map (H₁ ⊔ H₂).subtype :=
    sup_le (fun x hx ↦ ⟨i₁ ⟨x, hx⟩, Subgroup.closure_mono Set.subset_union_left
        (by rw [← MonoidHom.map_closure, hT₁]; exact ⟨⟨x, hx⟩, trivial, rfl⟩), rfl⟩)
      (fun x hx ↦ ⟨i₂ ⟨x, hx⟩, Subgroup.closure_mono Set.subset_union_right
        (by rw [← MonoidHom.map_closure, hT₂]; exact ⟨⟨x, hx⟩, trivial, rfl⟩), rfl⟩)
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ (hle x.property).elim fun _ ⟨hy, h⟩ ↦ Subtype.ext h ▸ hy⟩

private lemma freeGroup_mk_cons {α : Type*} (a : α) (b : Bool) (l : List (α × Bool)) :
    FreeGroup.mk ((a, b) :: l) =
      (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) * FreeGroup.mk l := by
  cases b
  · change FreeGroup.mk ([(a, false)] ++ l) = (FreeGroup.mk [(a, true)])⁻¹ * FreeGroup.mk l
    rw [← FreeGroup.mul_mk, FreeGroup.inv_mk]; rfl
  · change FreeGroup.mk ([(a, true)] ++ l) = FreeGroup.mk [(a, true)] * FreeGroup.mk l
    exact FreeGroup.mul_mk.symm

private lemma fin1Vec_injective : Function.Injective (fun z : ℤ ↦ (![z] : Fin 1 → ℤ)) :=
  fun _ _ h ↦ by simpa using congrFun h 0

private lemma freeGroup_map_fin1Vec_injective :
    Function.Injective (FreeGroup.map (fun z : ℤ ↦ (![z] : Fin 1 → ℤ))) := fun a b hab ↦ by
  classical
  have h1 := congrArg FreeGroup.toWord hab
  rw [freeGroup_toWord_map_of_injective fin1Vec_injective,
    freeGroup_toWord_map_of_injective fin1Vec_injective] at h1
  rw [← FreeGroup.mk_toWord (x := a), ← FreeGroup.mk_toWord (x := b),
    List.map_injective_iff.mpr (fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Prod.ext (fin1Vec_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2) h1]

private lemma freeGroup_map_congr_toWord {α β : Type*} [DecidableEq α] {f g : α → β}
    {w : FreeGroup α} (h : ∀ p ∈ w.toWord, f p.1 = g p.1) :
    FreeGroup.map f w = FreeGroup.map g w := by
  rw [← FreeGroup.mk_toWord (x := w)]; generalize w.toWord = l at h
  induction l with | nil => rfl | cons p t ih =>
    rcases p with ⟨a, b⟩
    rw [freeGroup_mk_cons, map_mul, map_mul, ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)]
    have ha := h (a, b) (List.mem_cons_self ..); cases b <;> simp [ha]
end Helpers

/-! ### 1. Base-`(2n + 1)` Word Coding, Computable Decoder, and Word Graph -/
section WordCoding
/-- Base `2 * n + 1` used to encode signed words over `Fin n × Bool` as natural numbers. -/
def wordBase (n : ℕ) : ℕ := 2 * n + 1

/-- Definitional unfolding of `ClaphamEmbedding.wordBase`. -/
theorem wordBase_def (n : ℕ) : wordBase n = 2 * n + 1 := (rfl)

/-- Nonzero digit in `{1, ..., 2n}` assigned to a signed letter `ℓ : Fin n × Bool`. -/
def letterDigit {n : ℕ} (ℓ : Fin n × Bool) : ℕ := 2 * ℓ.1.val + if ℓ.2 then 1 else 2

/-- Definitional unfolding of `ClaphamEmbedding.letterDigit`. -/
theorem letterDigit_def {n : ℕ} (ℓ : Fin n × Bool) :
    letterDigit ℓ = 2 * ℓ.1.val + if ℓ.2 then 1 else 2 := (rfl)

/-- Every letter digit is at least `1`. -/
theorem letterDigit_pos {n : ℕ} (ℓ : Fin n × Bool) : 1 ≤ letterDigit ℓ := by
  rw [letterDigit_def]; split_ifs <;> omega

/-- Every letter digit is strictly less than `wordBase n = 2 * n + 1`. -/
theorem letterDigit_lt_wordBase {n : ℕ} (ℓ : Fin n × Bool) : letterDigit ℓ < wordBase n := by
  have := ℓ.1.isLt; rw [letterDigit_def, wordBase_def]; split_ifs <;> omega

/-- Distinct signed letters receive distinct digits in `{1, ..., 2n}`. -/
theorem letterDigit_injective {n : ℕ} : Function.Injective (letterDigit (n := n)) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h; rw [letterDigit_def, letterDigit_def] at h
  cases b₁ <;> cases b₂ <;> simp at h <;> first | omega | exact Prod.ext (Fin.ext (by omega)) rfl

/-- Injective base-`(2n + 1)` Gödel code of a signed word `w : List (Fin n × Bool)`. -/
def wordCode {n : ℕ} : List (Fin n × Bool) → ℕ
  | [] => 0
  | ℓ :: ws => wordBase n * wordCode ws + letterDigit ℓ

@[simp, grind =] theorem wordCode_nil (n : ℕ) : wordCode ([] : List (Fin n × Bool)) = 0 := (rfl)

@[simp, grind =] theorem wordCode_cons {n : ℕ} (ℓ : Fin n × Bool) (ws : List (Fin n × Bool)) :
    wordCode (ℓ :: ws) = wordBase n * wordCode ws + letterDigit ℓ := (rfl)

/-- Unique base-`(2n + 1)` decomposition of a nonzero word code into leading letter and tail. -/
theorem wordCode_eq_add_iff {n : ℕ} (w : List (Fin n × Bool)) (m : ℕ) (ℓ : Fin n × Bool) :
    wordCode w = wordBase n * m + letterDigit ℓ ↔ ∃ ws, w = ℓ :: ws ∧ wordCode ws = m := by
  refine ⟨fun h ↦ ?_, by rintro ⟨ws, rfl, rfl⟩; rfl⟩
  cases w with
  | nil => have := letterDigit_pos ℓ; simp only [wordCode_nil] at h; omega
  | cons ℓ' ws =>
    simp only [wordCode_cons] at h
    have hmod := congrArg (· % wordBase n) h; have hdiv := congrArg (· / wordBase n) h
    have hB : 0 < wordBase n := by rw [wordBase_def]; omega
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (letterDigit_lt_wordBase ℓ'),
      Nat.mod_eq_of_lt (letterDigit_lt_wordBase ℓ)] at hmod
    rw [Nat.mul_add_div hB, Nat.mul_add_div hB, Nat.div_eq_of_lt (letterDigit_lt_wordBase ℓ'),
      Nat.div_eq_of_lt (letterDigit_lt_wordBase ℓ), Nat.add_zero, Nat.add_zero] at hdiv
    exact ⟨ws, by rw [letterDigit_injective hmod], hdiv⟩

/-- `wordCode` is injective on `List (Fin n × Bool)`. -/
theorem wordCode_injective {n : ℕ} : Function.Injective (wordCode (n := n)) := by
  intro w₁; induction w₁ with
  | nil => intro w₂ h; cases w₂ with | nil => rfl | cons ℓ _ =>
      have := letterDigit_pos ℓ; simp only [wordCode_nil, wordCode_cons] at h; omega
  | cons ℓ₁ ws₁ ih =>
    intro w₂ h; obtain ⟨ws₂, rfl, hws⟩ := (wordCode_eq_add_iff w₂ (wordCode ws₁) ℓ₁).mp h.symm
    rw [ih hws.symm]

private def decodeDigit (n r : ℕ) : Option (Fin n × Bool) :=
  if h : 1 ≤ r ∧ r < wordBase n then
    if r % 2 = 1 then some (⟨(r - 1) / 2, by rw [wordBase_def] at h; omega⟩, true)
    else some (⟨(r - 2) / 2, by rw [wordBase_def] at h; omega⟩, false)
  else none

private lemma decodeDigit_eq_some_iff {n r : ℕ} {ℓ : Fin n × Bool} :
    decodeDigit n r = some ℓ ↔ letterDigit ℓ = r := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · dsimp only [decodeDigit] at h; split_ifs at h with h1 h2 <;>
      [obtain rfl := Option.some.inj h; obtain rfl := Option.some.inj h] <;>
      (rw [letterDigit_def]; simp; omega)
  · subst h; rcases ℓ with ⟨i, b⟩
    have hlt := letterDigit_lt_wordBase (i, b); have hpos := letterDigit_pos (i, b)
    dsimp only [decodeDigit]; split_ifs with h1 h2
    · cases b with
      | false => rw [letterDigit_def] at h2; simp at h2
      | true => exact congrArg some (Prod.ext (Fin.ext (by dsimp; rw [letterDigit_def]; simp)) rfl)
    · cases b with
      | true => rw [letterDigit_def] at h2; simp at h2
      | false => exact congrArg some (Prod.ext (Fin.ext (by dsimp; rw [letterDigit_def]; simp)) rfl)
    · exact (h1 ⟨hpos, hlt⟩).elim

private lemma primrec_decodeDigit (n : ℕ) : Primrec (decodeDigit n) := by
  have hmin : Primrec fun r : ℕ ↦ (⟨min r (wordBase n), by omega⟩ : Fin (wordBase n + 1)) :=
    Primrec.fin_val_iff.1 <| (Primrec.ite (Primrec.nat_le.comp Primrec.id
      (Primrec.const (wordBase n))) Primrec.id (Primrec.const (wordBase n))).of_eq fun r ↦ by
      simp only [id_eq]; split_ifs <;> omega
  refine ((Primrec.dom_finite fun j : Fin (wordBase n + 1) ↦
    decodeDigit n j.val).comp hmin).of_eq fun r ↦ ?_
  by_cases hr : r < wordBase n
  · simp [Nat.min_eq_left (Nat.le_of_lt hr)]
  · simp [Nat.min_eq_right (Nat.le_of_not_lt hr), decodeDigit, hr]

private def decodeStep (n : ℕ) (st : ℕ × Option (List (Fin n × Bool))) :
    ℕ × Option (List (Fin n × Bool)) :=
  if st.1 = 0 then st else match decodeDigit n (st.1 % wordBase n), st.2 with
    | some ℓ, some acc => (st.1 / wordBase n, some (ℓ :: acc)) | _, _ => (0, none)

private lemma primrec_decodeStep (n : ℕ) : Primrec (decodeStep n) := by
  let S := ℕ × Option (List (Fin n × Bool))
  have hmod : Primrec fun st : S ↦ decodeDigit n (st.1 % wordBase n) :=
    (primrec_decodeDigit n).comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const (wordBase n)))
  have hdiv : Primrec fun st : S ↦ st.1 / wordBase n :=
    Primrec.nat_div.comp Primrec.fst (Primrec.const (wordBase n))
  have hinner : Primrec fun p : S × (Fin n × Bool) ↦ Option.casesOn (motive := fun _ ↦ S) p.1.2
      (0, none) fun acc ↦ (p.1.1 / wordBase n, some (p.2 :: acc)) :=
    Primrec.option_casesOn (Primrec.snd.comp Primrec.fst) (Primrec.const (0, none))
      ((hdiv.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.option_some.comp
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂
  exact (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) Primrec.id
    (Primrec.option_casesOn hmod (Primrec.const (0, none)) hinner.to₂)).of_eq fun ⟨k, o⟩ ↦ by
      dsimp only [decodeStep]; split_ifs with hk
      · rfl
      · cases decodeDigit n (k % wordBase n) <;> cases o <;> rfl

/-- Computable partial inverse to `ClaphamEmbedding.wordCode`, returning `some w` if `k = wordCode
w` and `none` otherwise. -/
def decodeWordCode (n k : ℕ) : Option (List (Fin n × Bool)) :=
  (((decodeStep n)^[k] (k, some [])).2).map List.reverse

private lemma decodeStep_iter_zero (n : ℕ) (o : Option (List (Fin n × Bool))) :
    ∀ t : ℕ, (decodeStep n)^[t] (0, o) = (0, o)
  | 0 => rfl
  | t + 1 => by rw [Function.iterate_succ_apply]; simp [decodeStep, decodeStep_iter_zero]

private lemma decodeStep_iter_fst_zero (n : ℕ) :
    ∀ (t k : ℕ) (acc : List (Fin n × Bool)), k ≤ t → ((decodeStep n)^[t] (k, some acc)).1 = 0
  | 0, k, _, hk => by obtain rfl := Nat.eq_zero_of_le_zero hk; rfl
  | t + 1, k, acc, hk => by
    rw [Function.iterate_succ_apply]; by_cases hk0 : k = 0
    · subst hk0; simp only [decodeStep, ↓reduceIte]; rw [decodeStep_iter_zero]
    · simp only [decodeStep, hk0, ↓reduceIte]; cases hd : decodeDigit n (k % wordBase n) with
      | none => simp only [decodeStep_iter_zero]
      | some ℓ =>
        have hB2 : 2 ≤ wordBase n := by have := ℓ.1.isLt; rw [wordBase_def]; omega
        have hlt : k / wordBase n < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk0) hB2
        exact decodeStep_iter_fst_zero n t (k / wordBase n) (ℓ :: acc) (by omega)

private lemma decodeStep_iter_of_wordCode (n : ℕ) :
    ∀ (w : List (Fin n × Bool)) (t : ℕ) (acc : List (Fin n × Bool)), w.length ≤ t →
      (decodeStep n)^[t] (wordCode w, some acc) = (0, some (w.reverse ++ acc))
  | [], t, acc, _ => by simpa using decodeStep_iter_zero n (some acc) t
  | _ :: _, 0, _, hle => by simp at hle
  | ℓ :: ws, t + 1, acc, hle => by
    rw [Function.iterate_succ_apply]
    have hpos : wordCode (ℓ :: ws) ≠ 0 := by have := letterDigit_pos ℓ; simp; omega
    have hB : 0 < wordBase n := by rw [wordBase_def]; omega
    have hmod : wordCode (ℓ :: ws) % wordBase n = letterDigit ℓ := by
      rw [wordCode_cons, Nat.mul_add_mod, Nat.mod_eq_of_lt (letterDigit_lt_wordBase ℓ)]
    have hdiv : wordCode (ℓ :: ws) / wordBase n = wordCode ws := by
      rw [wordCode_cons, Nat.mul_add_div hB, Nat.div_eq_of_lt (letterDigit_lt_wordBase ℓ),
        Nat.add_zero]
    simp only [decodeStep, hpos, ↓reduceIte, decodeDigit_eq_some_iff.mpr hmod.symm, hdiv]
    rw [decodeStep_iter_of_wordCode n ws t (ℓ :: acc) (by simpa using hle)]
    simp [List.reverse_cons]

private lemma length_le_wordCode {n : ℕ} : ∀ w : List (Fin n × Bool), w.length ≤ wordCode w
  | [] => le_rfl
  | ℓ :: ws => by
    have ih := length_le_wordCode ws; have h1 := letterDigit_pos ℓ
    have := Nat.le_mul_of_pos_left (wordCode ws) (show 0 < wordBase n by rw [wordBase_def]; omega)
    simp only [List.length_cons, wordCode_cons]; omega

private lemma decodeStep_iter_sound (n : ℕ) :
    ∀ (t k : ℕ) (acc res : List (Fin n × Bool)), (decodeStep n)^[t] (k, some acc) = (0, some res) →
      ∃ w : List (Fin n × Bool), wordCode w = k ∧ res = w.reverse ++ acc
  | 0, k, acc, res, h => by
    simp only [Function.iterate_zero, id_eq, Prod.mk.injEq, Option.some.injEq] at h
    exact ⟨[], h.1.symm, h.2.symm⟩
  | t + 1, k, acc, res, h => by
    rw [Function.iterate_succ_apply] at h; by_cases hk0 : k = 0
    · subst hk0; simp only [decodeStep, ↓reduceIte] at h; rw [decodeStep_iter_zero] at h
      exact ⟨[], rfl, (Option.some.inj (Prod.mk.inj h).2).symm⟩
    · simp only [decodeStep, hk0, ↓reduceIte] at h; cases hd : decodeDigit n (k % wordBase n) with
      | none => simp only [hd, decodeStep_iter_zero] at h; cases h
      | some ℓ =>
        simp only [hd] at h
        obtain ⟨ws, hws, hres⟩ := decodeStep_iter_sound n t (k / wordBase n) (ℓ :: acc) res h
        refine ⟨ℓ :: ws, ?_, by simpa [List.reverse_cons] using hres⟩
        rw [wordCode_cons, hws, decodeDigit_eq_some_iff.mp hd]; exact Nat.div_add_mod k (wordBase n)

/-- `decodeWordCode n k = some w` if and only if `wordCode w = k`. -/
theorem decodeWordCode_eq_some_iff {n k : ℕ} {w : List (Fin n × Bool)} :
    decodeWordCode n k = some w ↔ wordCode w = k := by
  dsimp only [decodeWordCode]; constructor
  · intro h; obtain ⟨res, hres, hrev⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨w', hw', hres'⟩ := decodeStep_iter_sound n k k [] res
      (Prod.ext (decodeStep_iter_fst_zero n k k [] le_rfl) hres)
    exact (show w' = w by simpa [hres'] using hrev) ▸ hw'
  · rintro rfl; rw [decodeStep_iter_of_wordCode n w (wordCode w) [] (length_le_wordCode w)]; simp

/-- `decodeWordCode n` is primitive recursive. -/
theorem primrec_decodeWordCode (n : ℕ) : Primrec (decodeWordCode n) := by
  have hrec : Primrec₂ fun (k t : ℕ) ↦ (decodeStep n)^[t] (k, some []) := by
    refine (Primrec.nat_rec (Primrec.id.pair (Primrec.const (some [])))
      ((primrec_decodeStep n).comp (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun k t ↦ ?_
    induction t with
    | zero => rfl
    | succ t ih => dsimp only at ih ⊢; rw [Function.iterate_succ_apply', ih]
  exact Primrec.option_map (Primrec.snd.comp (hrec.comp Primrec.id Primrec.id))
    (Primrec.list_reverse.comp Primrec.snd).to₂

/-- The range of `wordCode (n := n)` is a computable predicate on `ℕ`. -/
theorem computablePred_range_wordCode (n : ℕ) :
    ComputablePred (· ∈ Set.range (wordCode (n := n))) := by
  refine (Primrec.eq.comp (Primrec.option_isSome.comp (primrec_decodeWordCode n))
    (Primrec.const true)).computablePred.of_eq fun k ↦ ?_
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, decodeWordCode_eq_some_iff.mp hw⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, decodeWordCode_eq_some_iff.mpr hw⟩⟩

private def fxEquiv (n : ℕ) : FreeGroup (Option (Fin n)) ≃* FreeGroup (Fin n) ∗ Multiplicative ℤ :=
  let fwd : FreeGroup (Option (Fin n)) →* FreeGroup (Fin n) ∗ Multiplicative ℤ :=
    FreeGroup.lift fun o ↦ match o with
      | none => Monoid.Coprod.inr (.ofAdd 1) | some i => Monoid.Coprod.inl (FreeGroup.of i)
  let bwd : FreeGroup (Fin n) ∗ Multiplicative ℤ →* FreeGroup (Option (Fin n)) :=
    Monoid.Coprod.lift (FreeGroup.map Option.some) (zpowersHom _ (FreeGroup.of none))
  { toFun := fwd, invFun := bwd, map_mul' := fwd.map_mul
    left_inv := fun w ↦ DFunLike.congr_fun (show bwd.comp fwd = MonoidHom.id _ from by
      ext o; cases o <;> simp [fwd, bwd, zpowersHom_apply]) w
    right_inv := fun z ↦ DFunLike.congr_fun (show fwd.comp bwd = MonoidHom.id _ from
      Monoid.Coprod.hom_ext (by ext i; simp [fwd, bwd])
        (MonoidHom.ext_mint (by simp [fwd, bwd, zpowersHom_apply]))) z }

private lemma fxEquiv_of_none (n : ℕ) :
    fxEquiv n (FreeGroup.of none) = Monoid.Coprod.inr (.ofAdd 1) := by simp [fxEquiv]

private lemma fxEquiv_map_some (n : ℕ) (w : FreeGroup (Fin n)) :
    fxEquiv n (FreeGroup.map Option.some w) = Monoid.Coprod.inl w :=
  DFunLike.congr_fun (show (fxEquiv n).toMonoidHom.comp (FreeGroup.map Option.some) =
    Monoid.Coprod.inl by ext i; simp [fxEquiv]) w

private lemma isFinitelyPresented_freeGroup_fin (α : Type) [Finite α] :
    Group.IsFinitelyPresented (FreeGroup α) :=
  Group.IsFinitelyPresented.of_surjective (.id _) Function.surjective_id
    ⟨∅, Set.finite_empty, by simp⟩

private lemma hasSolvableWordProblem_freeGroup_prim (α : Type) [Finite α] [Primcodable α] :
    Group.HasSolvableWordProblem (FreeGroup α) :=
  (Group.hasSolvableWordProblem_iff_of_surjective (φ := MonoidHom.id (FreeGroup α))
    Function.surjective_id).mpr (Computable.id.computablePred_eq (Computable.const 1))

private lemma isFinitelyPresented_fx (n : ℕ) :
    Group.IsFinitelyPresented (FreeGroup (Fin n) ∗ Multiplicative ℤ) :=
  have := isFinitelyPresented_freeGroup_fin (Option (Fin n))
  Group.IsFinitelyPresented.equiv (fxEquiv n)

private lemma hasSolvableWordProblem_fx (n : ℕ) :
    Group.HasSolvableWordProblem (FreeGroup (Fin n) ∗ Multiplicative ℤ) :=
  (fxEquiv n).hasSolvableWordProblem_iff.mp (hasSolvableWordProblem_freeGroup_prim (Option (Fin n)))

private def nfStep1 (acc : FreeGroup ℤ × ℤ) (c : Option (Fin 1) × Bool) : FreeGroup ℤ × ℤ :=
  match c with
  | (none, true) => (acc.1 * FreeGroup.of (-acc.2), acc.2)
  | (none, false) => (acc.1 * (FreeGroup.of (-acc.2))⁻¹, acc.2)
  | (some _, true) => (acc.1, acc.2 + 1) | (some _, false) => (acc.1, acc.2 - 1)

private def higmanBaseNF1 (w : FreeGroup (Option (Fin 1))) : FreeGroup ℤ × ℤ :=
  w.primToWord.foldl nfStep1 (1, 0)

private lemma computable_higmanBaseNF1 : Computable higmanBaseNF1 := by
  have hstep : Computable fun p : (FreeGroup ℤ × ℤ) × (Option (Fin 1) × Bool) ↦
      nfStep1 p.1 p.2 := by
    have hF : Computable (Prod.fst : (FreeGroup ℤ × ℤ) × (Option (Fin 1) × Bool) → _) := .fst
    have hS : Computable (Prod.snd : (FreeGroup ℤ × ℤ) × (Option (Fin 1) × Bool) → _) := .snd
    have hW := Computable.fst.comp hF; have hV := Computable.snd.comp hF
    have hO := Computable.fst.comp hS; have hB := Computable.snd.comp hS
    have hof := FreeGroup.computable_of.comp hV.neg
    exact (Computable.option_casesOn hO ((hW.mul (Computable.cond hB hof hof.inv)).pair hV)
      ((hW.pair (Computable.cond hB (hV.add (Computable.const 1))
        (hV.sub (Computable.const 1)))).comp Computable.fst).to₂).of_eq fun ⟨⟨_, _⟩, ⟨o, b⟩⟩ ↦ by
      cases o <;> cases b <;> rfl
  exact (computable_list_foldl_simple hstep).comp
    ((Computable.const (1, 0)).pair FreeGroup.computable_primToWord)

private lemma higmanBaseNF1_spec (w : FreeGroup (Option (Fin 1))) :
    higmanBaseEquiv 1 (higmanBaseSurj 1 w) =
      ⟨FreeGroup.map (fun z : ℤ ↦ ![z]) (higmanBaseNF1 w).1,
        Multiplicative.ofAdd ![(higmanBaseNF1 w).2]⟩ := by
  let mkP : FreeGroup ℤ × ℤ → FreeGroup (Fin 1 → ℤ) ⋊[shiftAct 1] Multiplicative (Fin 1 → ℤ) :=
    fun p ↦ ⟨FreeGroup.map (fun z : ℤ ↦ ![z]) p.1, Multiplicative.ofAdd ![p.2]⟩
  have hstep : ∀ acc c, mkP (nfStep1 acc c) =
      mkP acc * higmanBaseEquiv 1 (higmanBaseSurj 1 (FreeGroup.mk [c])) := fun ⟨u, v⟩ ⟨o, b⟩ ↦ by
    have hv : (0 : Fin 1 → ℤ) - ![v] = ![-v] := by ext i; fin_cases i; simp
    cases o with
    | none =>
      cases b <;>
        [change mkP (u * (FreeGroup.of (-v))⁻¹, v) =
          mkP (u, v) * higmanBaseEquiv 1 (higmanBaseSurj 1 (FreeGroup.of none)⁻¹);
         change mkP (u * FreeGroup.of (-v), v) =
          mkP (u, v) * higmanBaseEquiv 1 (higmanBaseSurj 1 (FreeGroup.of none))] <;>
        simp only [mkP, map_mul, map_inv, FreeGroup.map.of, higmanBaseSurj_of_none,
          higmanBaseEquiv_baseC] <;>
        exact SemidirectProduct.ext (by simp [SemidirectProduct.mul_left, hv]) (by simp)
    | some i =>
      fin_cases i; cases b
      · change mkP (u, v - 1) =
          mkP (u, v) * higmanBaseEquiv 1 (higmanBaseSurj 1 (FreeGroup.of (some 0))⁻¹)
        simp only [mkP, map_inv, higmanBaseSurj_of_some, higmanBaseEquiv_baseVec]
        exact SemidirectProduct.ext (by simp [SemidirectProduct.mul_left])
          (Multiplicative.toAdd.injective <| by ext j; fin_cases j; simp; omega)
      · change mkP (u, v + 1) =
          mkP (u, v) * higmanBaseEquiv 1 (higmanBaseSurj 1 (FreeGroup.of (some 0)))
        simp only [mkP, higmanBaseSurj_of_some, higmanBaseEquiv_baseVec]
        exact SemidirectProduct.ext (by simp [SemidirectProduct.mul_left])
          (Multiplicative.toAdd.injective <| by ext j; fin_cases j; simp)
  have hfold : ∀ l, mkP (l.foldl nfStep1 (1, 0)) =
      higmanBaseEquiv 1 (higmanBaseSurj 1 (FreeGroup.mk l)) := fun l ↦
    List.reverseRecOn l (by
        change mkP (1, 0) = higmanBaseEquiv 1 (higmanBaseSurj 1 1); simp only [mkP, map_one]
        exact SemidirectProduct.ext rfl
          (Multiplicative.toAdd.injective <| by ext j; fin_cases j; simp))
      fun l' c ih ↦ by
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hstep, ih,
          show FreeGroup.mk (l' ++ [c]) = FreeGroup.mk l' * FreeGroup.mk [c] from rfl,
          map_mul, map_mul]
  have h := (hfold w.primToWord).symm; rwa [FreeGroup.mk_primToWord] at h

/-- Ascending word-scaling HNN extension of `HigmanBase 1` using `ascendingEquiv`. -/
abbrev scaleHNN (n : ℕ) : Type :=
  HNNExtension (HigmanBase 1) ⊤ (wordScaleHom n).range (ascendingEquiv (wordScaleHom_injective n))

private lemma hasDecidableMem_wordScaleHom_range (n : ℕ) :
    Group.HasDecidableMem ((wordScaleHom n).range : Set (HigmanBase 1)) := by
  let B : ℕ := 2 * n + 1; have hB_ne : (B : ℤ) ≠ 0 := by positivity
  have hwordScale_equiv : ∀ g : HigmanBase 1, higmanBaseEquiv 1 (wordScaleHom n g) =
      ⟨FreeGroup.map (fun v : Fin 1 → ℤ ↦ fun i ↦ (B : ℤ) * v i) (higmanBaseEquiv 1 g).left,
        Multiplicative.ofAdd (fun i ↦ (B : ℤ) * (higmanBaseEquiv 1 g).right.toAdd i)⟩ := fun g ↦ by
    rcases hgE : higmanBaseEquiv 1 g with ⟨u, v⟩
    have hg : g = conjCHom 1 u * baseVec 1 v.toAdd := (higmanBaseEquiv 1).injective <| by
      rw [hgE, map_mul, higmanBaseEquiv_conjCHom, higmanBaseEquiv_baseVec, ofAdd_toAdd]
      exact SemidirectProduct.ext (by simp [SemidirectProduct.mul_left]) (by simp)
    have hcomp : (wordScaleHom n).comp (conjCHom 1) =
        (conjCHom 1).comp (FreeGroup.map fun w : Fin 1 → ℤ ↦ fun i ↦ (B : ℤ) * w i) := by
      ext w; simp [conjC_def, B]
    conv_lhs => rw [hg, map_mul, wordScaleHom_baseVec]
    rw [show wordScaleHom n (conjCHom 1 u) =
        conjCHom 1 (FreeGroup.map (fun w i ↦ (B : ℤ) * w i) u) from DFunLike.congr_fun hcomp u,
      map_mul, higmanBaseEquiv_conjCHom, higmanBaseEquiv_baseVec]
    exact SemidirectProduct.ext (by simp [SemidirectProduct.mul_left]) (by simp [B])
  have hdvd : ∀ z : ℤ, z.natAbs % B = 0 ↔ (B : ℤ) ∣ z := fun z ↦ by
    rw [← Nat.dvd_iff_mod_eq_zero, Int.natCast_dvd]
  have hmem_iff : ∀ w : FreeGroup (Option (Fin 1)), higmanBaseSurj 1 w ∈ (wordScaleHom n).range ↔
      (higmanBaseNF1 w).2.natAbs % B = 0 ∧
        ∀ p ∈ (higmanBaseNF1 w).1.primToWord, p.1.natAbs % B = 0 := fun w ↦ by
    have hnf := higmanBaseNF1_spec w
    have hmul_inj : Function.Injective (fun v : Fin 1 → ℤ ↦ fun i ↦ (B : ℤ) * v i) :=
      fun _ _ h ↦ funext fun i ↦ mul_left_cancel₀ hB_ne (congrFun h i)
    constructor
    · rintro ⟨g₀, hg₀⟩
      have heq := (congrArg (higmanBaseEquiv 1) hg₀).symm.trans (hwordScale_equiv g₀)
      rw [hnf] at heq
      have hR := congrArg (fun x : _ ⋊[shiftAct 1] _ ↦ Multiplicative.toAdd x.right 0) heq
      have hL := congrArg (fun x : _ ⋊[shiftAct 1] _ ↦ x.left.toWord) heq
      dsimp only at hR hL; rw [toAdd_ofAdd, toAdd_ofAdd, Matrix.cons_val_zero] at hR
      rw [freeGroup_toWord_map_of_injective fin1Vec_injective,
        freeGroup_toWord_map_of_injective hmul_inj] at hL
      refine ⟨(hdvd _).mpr ⟨_, hR⟩, fun p hp ↦ ?_⟩; rw [FreeGroup.primToWord_eq_toWord] at hp
      obtain ⟨q, _, hq⟩ := List.mem_map.mp (hL ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      have h0 := congrFun (Prod.mk.inj hq).1 0; simp only [Matrix.cons_val_zero] at h0
      exact (hdvd _).mpr ⟨_, h0.symm⟩
    · rintro ⟨hv, hu⟩
      refine ⟨(higmanBaseEquiv 1).symm ⟨FreeGroup.map (fun z : ℤ ↦ ![z / (B : ℤ)])
          (higmanBaseNF1 w).1, Multiplicative.ofAdd ![(higmanBaseNF1 w).2 / (B : ℤ)]⟩,
        (higmanBaseEquiv 1).injective ?_⟩
      rw [hwordScale_equiv, hnf, (higmanBaseEquiv 1).apply_symm_apply]
      refine SemidirectProduct.ext ?_ (congrArg Multiplicative.ofAdd <| funext fun i ↦ by
        fin_cases i; simpa [B] using Int.mul_ediv_cancel' ((hdvd _).mp hv))
      dsimp only
      rw [show FreeGroup.map (fun v i ↦ (B : ℤ) * v i)
          (FreeGroup.map (fun z : ℤ ↦ ![z / (B : ℤ)]) (higmanBaseNF1 w).1) =
        FreeGroup.map (fun z : ℤ ↦ ![(B : ℤ) * (z / (B : ℤ))]) (higmanBaseNF1 w).1 from
        DFunLike.congr_fun (show (FreeGroup.map fun v : Fin 1 → ℤ ↦ fun i ↦ (B : ℤ) * v i).comp
            (FreeGroup.map fun z : ℤ ↦ ![z / (B : ℤ)]) =
          FreeGroup.map fun z : ℤ ↦ ![(B : ℤ) * (z / (B : ℤ))] by
          ext z; simp only [MonoidHom.comp_apply, FreeGroup.map.of]; congr 1
          ext i; fin_cases i; simp) _]
      exact freeGroup_map_congr_toWord fun p hp ↦ by
        rw [← FreeGroup.primToWord_eq_toWord] at hp
        rw [Int.mul_ediv_cancel' ((hdvd _).mp (hu p hp))]
  have hmod_c : Computable fun z : ℤ ↦ z.natAbs % B :=
    (Primrec.nat_mod.comp primrec_int_natAbs (Primrec.const B)).to_comp
  exact (Group.hasDecidableMem_iff_of_surjective (higmanBaseSurj_surjective 1)).mpr <|
    (((hmod_c.comp (Computable.snd.comp computable_higmanBaseNF1)).computablePred_eq
        (Computable.const 0)).and (ComputablePred.forall_mem_list
      (FreeGroup.computable_primToWord.comp (Computable.fst.comp computable_higmanBaseNF1))
      ((hmod_c.comp (Computable.fst.comp Computable.snd)).computablePred_eq
        (Computable.const 0)))).of_eq fun w ↦ (hmem_iff w).symm

private lemma fg_top_higmanBase1 : Group.FG (⊤ : Subgroup (HigmanBase 1)) :=
  have : Group.FG (HigmanBase 1) := (hasSolvableWordProblem_higmanBase 1).fg
  Group.fg_of_surjective (f := (Subgroup.topEquiv (G := HigmanBase 1)).symm.toMonoidHom)
    (Subgroup.topEquiv (G := HigmanBase 1)).symm.surjective

private lemma isFinitelyPresented_scaleHNN (n : ℕ) : Group.IsFinitelyPresented (scaleHNN n) :=
  have := isFinitelyPresented_higmanBase 1; have := fg_top_higmanBase1
  isFinitelyPresented_hnnExtension ⊤ (wordScaleHom n).range
    (ascendingEquiv (wordScaleHom_injective n))

private lemma hasSolvableWordProblem_scaleHNN (n : ℕ) :
    Group.HasSolvableWordProblem (scaleHNN n) :=
  have := (hasSolvableWordProblem_higmanBase 1).fg; have := fg_top_higmanBase1
  hasSolvableWordProblem_hnnExtension ⊤ (wordScaleHom n).range
    (ascendingEquiv (wordScaleHom_injective n)) (hasSolvableWordProblem_higmanBase 1)
    (Subgroup.coe_top (G := HigmanBase 1) ▸ Group.hasDecidableMem_univ)
    (hasDecidableMem_wordScaleHom_range n)

private lemma hasDecidableMem_of_range_scaleHNN (n : ℕ) :
    Group.HasDecidableMem (((HNNExtension.of : HigmanBase 1 →* scaleHNN n).range : Subgroup _) :
      Set (scaleHNN n)) :=
  have := (hasSolvableWordProblem_higmanBase 1).fg; have := fg_top_higmanBase1
  hasDecidableMem_of_range_hnnExtension ⊤ (wordScaleHom n).range
    (ascendingEquiv (wordScaleHom_injective n)) (hasSolvableWordProblem_higmanBase 1)
    (Subgroup.coe_top (G := HigmanBase 1) ▸ Group.hasDecidableMem_univ)
    (hasDecidableMem_wordScaleHom_range n)

/-! #### Strong Benignness of the Word Graph Subgroup -/
/-- Generator pairing `x * inl (FreeGroup.mk w)` with `HNNExtension.of (conjC 1 ![wordCode w])`
in `(FreeGroup (Fin n) ∗ Multiplicative ℤ) × scaleHNN n`. -/
noncomputable def wordGraphGen (n : ℕ) (w : List (Fin n × Bool)) :
    (FreeGroup (Fin n) ∗ Multiplicative ℤ) × scaleHNN n :=
  (Monoid.Coprod.inr (.ofAdd 1) * Monoid.Coprod.inl (FreeGroup.mk w),
    HNNExtension.of (φ := ascendingEquiv (wordScaleHom_injective n))
      (conjC 1 ![(wordCode w : ℤ)]))

/-- Definitional unfolding of `ClaphamEmbedding.wordGraphGen`. -/
theorem wordGraphGen_def (n : ℕ) (w : List (Fin n × Bool)) : wordGraphGen n w =
    (Monoid.Coprod.inr (.ofAdd 1) * Monoid.Coprod.inl (FreeGroup.mk w),
      HNNExtension.of (φ := ascendingEquiv (wordScaleHom_injective n))
        (conjC 1 ![(wordCode w : ℤ)])) := (rfl)

private def letterVal {n : ℕ} (ℓ : Fin n × Bool) : FreeGroup (Fin n) :=
  if ℓ.2 then FreeGroup.of ℓ.1 else (FreeGroup.of ℓ.1)⁻¹

private def letterAut {n : ℕ} (ℓ : Fin n × Bool) :
    MulAut (FreeGroup (Fin n) ∗ Multiplicative ℤ) :=
  let x : FreeGroup (Fin n) ∗ Multiplicative ℤ := Monoid.Coprod.inr (.ofAdd 1)
  let mk (g : FreeGroup (Fin n)) :=
    Monoid.Coprod.lift Monoid.Coprod.inl (zpowersHom _ (x * Monoid.Coprod.inl g))
  have hcomp : ∀ g : FreeGroup (Fin n), (mk g⁻¹).comp (mk g) = MonoidHom.id _ := fun g ↦
    Monoid.Coprod.hom_ext (MonoidHom.ext fun _ ↦ by simp [mk]) (MonoidHom.ext_mint (by
      change mk g⁻¹ (mk g x) = x
      simp only [mk, x, Monoid.Coprod.lift_apply_inr, zpowersHom_apply, toAdd_ofAdd, zpow_one,
        map_mul, Monoid.Coprod.lift_apply_inl]
      rw [mul_assoc, ← map_mul, inv_mul_cancel,
        (Monoid.Coprod.inl : FreeGroup (Fin n) →* _).map_one, mul_one]))
  { toFun := mk (letterVal ℓ), invFun := mk (letterVal ℓ)⁻¹, map_mul' := (mk _).map_mul
    left_inv := fun y ↦ DFunLike.congr_fun (hcomp (letterVal ℓ)) y
    right_inv := fun y ↦ DFunLike.congr_fun (by simpa using hcomp (letterVal ℓ)⁻¹) y }

private lemma letterAut_apply {n : ℕ} (ℓ : Fin n × Bool) (w : FreeGroup (Fin n)) :
    letterAut ℓ (Monoid.Coprod.inr (.ofAdd 1) * Monoid.Coprod.inl w) =
      Monoid.Coprod.inr (.ofAdd 1) * Monoid.Coprod.inl (letterVal ℓ * w) := by
  rw [map_mul, show letterAut ℓ (Monoid.Coprod.inr (.ofAdd 1)) = Monoid.Coprod.inr (.ofAdd 1) *
      Monoid.Coprod.inl (letterVal ℓ) by simp [letterAut, zpowersHom_apply],
    show letterAut ℓ (Monoid.Coprod.inl w) = Monoid.Coprod.inl w by simp [letterAut],
    mul_assoc, ← map_mul]

private noncomputable def scaleConjAut {n : ℕ} (ℓ : Fin n × Bool) : MulAut (scaleHNN n) :=
  MulAut.conj ((HNNExtension.of (φ := ascendingEquiv (wordScaleHom_injective n))
    (baseVec 1 ![(letterDigit ℓ : ℤ)]))⁻¹ *
      HNNExtension.t (φ := ascendingEquiv (wordScaleHom_injective n)))

private lemma scaleConjAut_of_conjC {n : ℕ} (ℓ : Fin n × Bool) (m : ℤ) :
    scaleConjAut ℓ (HNNExtension.of (φ := ascendingEquiv (wordScaleHom_injective n))
        (conjC 1 ![m])) = HNNExtension.of (φ := ascendingEquiv (wordScaleHom_injective n))
      (conjC 1 ![(wordBase n : ℤ) * m + (letterDigit ℓ : ℤ)]) := by
  let ofE : HigmanBase 1 →* scaleHNN n := HNNExtension.of; let tE : scaleHNN n := HNNExtension.t
  have hsc : wordScaleHom n (conjC 1 ![m]) = conjC 1 ![(wordBase n : ℤ) * m] := by
    rw [conjC_def, map_mul, map_mul, map_inv, wordScaleHom_baseC, wordScaleHom_baseVec, ← conjC_def]
    congr 1; ext i; fin_cases i; simp [wordBase_def]
  have ht : tE * ofE (conjC 1 ![m]) * tE⁻¹ = ofE (conjC 1 ![(wordBase n : ℤ) * m]) := by
    have hc := (HNNExtension.equiv_eq_conj (φ := ascendingEquiv (wordScaleHom_injective n))
      ⟨conjC 1 ![m], Subgroup.mem_top _⟩).symm; rwa [ascendingEquiv_apply, hsc] at hc
  let b := ofE (baseVec 1 ![(letterDigit ℓ : ℤ)])
  change (b⁻¹ * tE) * ofE (conjC 1 ![m]) * (b⁻¹ * tE)⁻¹ = _
  rw [show (b⁻¹ * tE) * ofE (conjC 1 ![m]) * (b⁻¹ * tE)⁻¹ =
      b⁻¹ * (tE * ofE (conjC 1 ![m]) * tE⁻¹) * b by group, ht]
  dsimp only [b]; rw [← map_inv, ← map_mul, ← map_mul]; congr 1
  rw [conjC_def, conjC_def, show ![(wordBase n : ℤ) * m + (letterDigit ℓ : ℤ)] =
      ![(wordBase n : ℤ) * m] + ![(letterDigit ℓ : ℤ)] by ext i; fin_cases i; simp,
    baseVec_add, mul_inv_rev]; group

private lemma wordGraph_range_eq_lift {n : ℕ} :
    Subgroup.closure (Set.range (wordGraphGen n)) = (FreeGroup.lift (wordGraphGen n)).range :=
  le_antisymm ((Subgroup.closure_le _).mpr fun _ ⟨w, h⟩ ↦ h ▸ ⟨FreeGroup.of w, by simp⟩)
    fun _ ⟨u, h⟩ ↦ h ▸ FreeGroup.induction_on u (by simp)
      (fun w ↦ by rw [FreeGroup.lift_apply_of]; exact Subgroup.subset_closure ⟨w, rfl⟩)
      (fun _ ih ↦ by rw [map_inv]; exact inv_mem ih)
      (fun _ _ a b ↦ by rw [map_mul]; exact mul_mem a b)

private lemma wordGraph_inf_snd {n : ℕ} (X : Set (Fin 1 → ℤ)) :
    let ofE : HigmanBase 1 →* scaleHNN n := HNNExtension.of
    Subgroup.closure (Set.range (wordGraphGen n)) ⊓
        (⊤ : Subgroup (FreeGroup (Fin n) ∗ Multiplicative ℤ)).prod ((conjSubgroup 1 X).map ofE) =
      Subgroup.closure (wordGraphGen n '' {w | ![(wordCode w : ℤ)] ∈ X}) := by
  classical
  intro ofE
  refine le_antisymm ?_ (le_inf (Subgroup.closure_mono fun _ ⟨w, _, h⟩ ↦ ⟨w, h⟩)
    ((Subgroup.closure_le _).mpr fun _ ⟨w, hwX, h⟩ ↦ h ▸ ⟨trivial, conjC 1 ![(wordCode w : ℤ)],
      (conjC_mem_conjSubgroup_iff 1 X _).mpr hwX, rfl⟩))
  let γ := FreeGroup.lift (wordGraphGen n); let enc (w : List (Fin n × Bool)) := ![(wordCode w : ℤ)]
  have henc_inj : Function.Injective enc := fun _ _ h ↦
    wordCode_injective (Int.ofNat.inj (congrFun h 0))
  rintro z ⟨hzW, hzP⟩; obtain ⟨u, rfl⟩ := (wordGraph_range_eq_lift ▸ hzW : z ∈ γ.range)
  have hsnd : (γ u).2 = ofE (conjCHom 1 (FreeGroup.map enc u)) := DFunLike.congr_fun
    (show (MonoidHom.snd _ _).comp γ = (ofE.comp (conjCHom 1)).comp (FreeGroup.map enc) by
      ext w; simp [γ, wordGraphGen_def, enc, ofE]) u
  have hu_mem : FreeGroup.map enc u ∈ Subgroup.closure (FreeGroup.of '' X) := by
    obtain ⟨_, hy, hyEq⟩ : ofE (conjCHom 1 (FreeGroup.map enc u)) ∈ (conjSubgroup 1 X).map ofE :=
      hsnd ▸ hzP.2
    obtain ⟨_, hv, hvEq⟩ := (conjSubgroup_eq_map 1 X) ▸ ((HNNExtension.of_injective _ hyEq) ▸ hy)
    exact (conjCHom_injective 1 hvEq) ▸ hv
  have hu_sub : u ∈ Subgroup.closure (FreeGroup.of '' {w | enc w ∈ X}) := by
    rw [freeGroup_mem_closure_of_image_iff, freeGroup_toWord_map_of_injective henc_inj] at hu_mem
    rw [freeGroup_mem_closure_of_image_iff]
    exact fun p hp ↦ hu_mem (enc p.1, p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  exact (show (Subgroup.closure (FreeGroup.of '' {w | enc w ∈ X})).map γ ≤
      Subgroup.closure (wordGraphGen n '' {w | enc w ∈ X}) by
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨w, hwX, rfl⟩, rfl⟩; exact Subgroup.subset_closure ⟨w, hwX, by simp [γ]⟩)
    ⟨u, hu_sub, rfl⟩

private lemma computablePred_wordCodeVec (n : ℕ) :
    ComputablePred (· ∈ ({v : Fin 1 → ℤ | ∃ w : List (Fin n × Bool), v 0 = (wordCode w : ℤ)} :
      Set (Fin 1 → ℤ))) :=
  (((primrecPred_int_nonneg.comp (primrec_fin_eval (0 : Fin 1))).computablePred).and
    (computablePred_comap (primrec_int_toNat.comp (primrec_fin_eval (0 : Fin 1))).to_comp
      (computablePred_range_wordCode n) fun _ ↦ Iff.rfl)).of_eq fun v ↦
    ⟨fun ⟨h0, w, hw⟩ ↦ ⟨w, by rw [hw, Int.toNat_of_nonneg h0]⟩,
      fun ⟨w, hv⟩ ↦ ⟨by omega, w, by simp [hv]⟩⟩

private lemma hasDecidableMem_wordGraph_mul_top_prod (n : ℕ) {Y : Set (Fin 1 → ℤ)}
    (hY : ComputablePred (· ∈ Y)) :
    let ofE : HigmanBase 1 →* scaleHNN n := HNNExtension.of
    Group.HasDecidableMem ((Subgroup.closure (Set.range (wordGraphGen n)) :
        Set ((FreeGroup (Fin n) ∗ Multiplicative ℤ) × scaleHNN n)) *
      (((⊤ : Subgroup (FreeGroup (Fin n) ∗ Multiplicative ℤ)).prod
        ((conjSubgroup 1 Y).map ofE) : Subgroup _) : Set _)) := by
  intro ofE
  have := (hasSolvableWordProblem_fx n).fg; have := (hasSolvableWordProblem_higmanBase 1).fg
  let X_W : Set (Fin 1 → ℤ) := {v | ∃ w : List (Fin n × Bool), v 0 = (wordCode w : ℤ)}
  let W := Subgroup.closure (Set.range (wordGraphGen n))
  have hWsnd : W.map (MonoidHom.snd _ _) = (conjSubgroup 1 X_W).map ofE := by
    rw [show W = Subgroup.closure (Set.range (wordGraphGen n)) from rfl, MonoidHom.map_closure,
      conjSubgroup_def, MonoidHom.map_closure]
    congr 1; ext e; simp only [Set.mem_image, Set.mem_range, wordGraphGen_def]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨conjC 1 ![(wordCode w : ℤ)], ⟨![(wordCode w : ℤ)], ⟨w, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, ⟨w, hw⟩, rfl⟩, rfl⟩
      have hv : v = ![(wordCode w : ℤ)] := by ext i; fin_cases i; simpa using hw
      exact ⟨wordGraphGen n w, ⟨w, rfl⟩, by simp [wordGraphGen_def, hv, ofE]⟩
  have hprod_eq : (W : Set _) * (((⊤ : Subgroup (FreeGroup (Fin n) ∗ Multiplicative ℤ)).prod
        ((conjSubgroup 1 Y).map ofE) : Subgroup _) : Set _) =
      (Set.univ : Set (FreeGroup (Fin n) ∗ Multiplicative ℤ)) ×ˢ
        (ofE '' ((conjSubgroup 1 X_W : Set _) * (conjSubgroup 1 Y : Set _))) := by
    rw [← subgroup_map_mul_image ofE, ← hWsnd]
    ext ⟨a, e⟩; simp only [Set.mem_mul, Set.mem_prod, Set.mem_univ, true_and, SetLike.mem_coe,
      Subgroup.mem_prod, Subgroup.mem_top]
    exact ⟨fun ⟨⟨a, b⟩, h1, ⟨_, c⟩, h2, h⟩ ↦ ⟨b, ⟨(a, b), h1, rfl⟩, c, h2, (Prod.mk.inj h).2⟩,
      fun ⟨_, ⟨⟨a₁, e₁⟩, h1, h1'⟩, e₂, h2, h⟩ ↦
        ⟨(a₁, e₁), h1, (a₁⁻¹ * a, e₂), h2, Prod.ext (by simp) (by simpa [← h1'] using h)⟩⟩
  rw [hprod_eq]; exact Group.hasDecidableMem_univ.prod_set (hasDecidableMem_map_of_injective
    (HNNExtension.of_injective _) (hasSolvableWordProblem_scaleHNN n)
    (hasDecidableMem_of_range_scaleHNN n)
    (hasDecidableMem_mul_conjSubgroup 1 (computablePred_wordCodeVec n) hY))

private def genFxWord (n : ℕ) (w : List (Fin n × Bool)) : FreeGroup (Option (Fin n)) :=
  FreeGroup.of none * FreeGroup.mk (w.map fun p ↦ (some p.1, p.2))

private lemma fxEquiv_genFxWord (n : ℕ) (w : List (Fin n × Bool)) :
    fxEquiv n (genFxWord n w) = (wordGraphGen n w).1 := by
  rw [genFxWord, wordGraphGen_def, map_mul, fxEquiv_of_none]; congr 1
  have hm : FreeGroup.mk (w.map fun p ↦ (some p.1, p.2)) =
      FreeGroup.map Option.some (FreeGroup.mk w) := by
    induction w with | nil => rfl | cons p t ih =>
      rcases p with ⟨i, b⟩; rw [List.map_cons, freeGroup_mk_cons, freeGroup_mk_cons, map_mul, ih]
      cases b <;> simp
  rw [hm, fxEquiv_map_some]

private def decodeFxHom (n : ℕ) : FreeGroup ℤ →* FreeGroup (Option (Fin n)) :=
  FreeGroup.lift fun z : ℤ ↦ genFxWord n ((decodeWordCode n z.toNat).getD [])

private lemma computable_decodeFxHom (n : ℕ) : Computable (decodeFxHom n) :=
  FreeGroup.computable_lift <| ((Computable.const (FreeGroup.of none)).mul
    (FreeGroup.computable_mk.comp (Primrec.list_map Primrec.id
      ((Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd)).to₂).to_comp)).comp
    (Computable.option_getD ((primrec_decodeWordCode n).comp primrec_int_toNat).to_comp (.const []))

private lemma hasDecidableMem_wordGraph (n : ℕ) :
    Group.HasDecidableMem (Subgroup.closure (Set.range (wordGraphGen n)) :
      Set ((FreeGroup (Fin n) ∗ Multiplicative ℤ) × scaleHNN n)) := by
  let Fx := FreeGroup (Fin n) ∗ Multiplicative ℤ
  let ofE : HigmanBase 1 →* scaleHNN n := HNNExtension.of
  let W : Subgroup (Fx × scaleHNN n) := Subgroup.closure (Set.range (wordGraphGen n))
  let X_W : Set (Fin 1 → ℤ) := {v | ∃ w : List (Fin n × Bool), v 0 = (wordCode w : ℤ)}
  have := (hasSolvableWordProblem_higmanBase 1).fg
  have : Group.FG ofE.range := Group.fg_of_surjective ofE.rangeRestrict_surjective
  obtain ⟨mE, φE, hφE, _⟩ := id (hasSolvableWordProblem_scaleHNN n)
  let eH : Option (Fin 1) ≃ Fin 2 :=
    { toFun := Option.elim' 0 (fun _ ↦ 1), invFun := fun i ↦ if i = 0 then none else some 0
      left_inv := fun o ↦ by cases o with | none => rfl | some i => fin_cases i; rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let toOpt := (FreeGroup.freeGroupCongr eH.symm).toMonoidHom
  obtain ⟨liftE, hliftE_c, hliftE_s⟩ := Group.exists_computable_lift_of_fg hφE
    (φ₂ := (higmanBaseSurj 1).comp toOpt)
    ((higmanBaseSurj_surjective 1).comp (FreeGroup.freeGroupCongr eH.symm).surjective)
    (hasSolvableWordProblem_scaleHNN n) (hasDecidableMem_of_range_scaleHNN n)
    (MonoidHom.ofInjective (HNNExtension.of_injective _)).symm.toMonoidHom
  have hliftE_eq : ∀ wE, φE wE ∈ ofE.range → ofE (higmanBaseSurj 1 (toOpt (liftE wE))) = φE wE :=
    fun wE hr ↦ by
      have h2 : ofE (((higmanBaseSurj 1).comp toOpt) (liftE wE)) =
          (((MonoidHom.ofInjective (HNNExtension.of_injective _))
            ((MonoidHom.ofInjective (HNNExtension.of_injective _)).symm ⟨φE wE, hr⟩) :
              ofE.range) : scaleHNN n) := by rw [hliftE_s wE hr]; rfl
      simpa using h2
  let φProd : FreeGroup (Option (Fin n) ⊕ Fin mE) →* Fx × scaleHNN n := FreeGroup.lift
    (Sum.elim (fun o ↦ (fxEquiv n (FreeGroup.of o), 1)) (fun i ↦ (1, φE (FreeGroup.of i))))
  have hφProd_surj : Function.Surjective φProd := fun ⟨a, e⟩ ↦ by
    obtain ⟨wE, rfl⟩ := hφE e
    refine ⟨FreeGroup.map Sum.inl ((fxEquiv n).symm a) * FreeGroup.map Sum.inr wE, ?_⟩
    rw [map_mul, show φProd (FreeGroup.map Sum.inl ((fxEquiv n).symm a)) = (a, 1) by
        simpa using DFunLike.congr_fun (show φProd.comp (FreeGroup.map Sum.inl) =
          (MonoidHom.inl Fx (scaleHNN n)).comp (fxEquiv n).toMonoidHom by ext o <;> simp [φProd])
          ((fxEquiv n).symm a), show φProd (FreeGroup.map Sum.inr wE) = (1, φE wE) from
        DFunLike.congr_fun (show φProd.comp (FreeGroup.map Sum.inr) =
          (MonoidHom.inr Fx (scaleHNN n)).comp φE by ext i <;> simp [φProd]) wE]; simp
  let projL : FreeGroup (Option (Fin n) ⊕ Fin mE) →* FreeGroup (Option (Fin n)) :=
    FreeGroup.lift (Sum.elim FreeGroup.of 1)
  let projR : FreeGroup (Option (Fin n) ⊕ Fin mE) →* FreeGroup (Fin mE) :=
    FreeGroup.lift (Sum.elim 1 FreeGroup.of)
  have hφProd_eq : ∀ w, φProd w = (fxEquiv n (projL w), φE (projR w)) := fun w ↦ Prod.ext
    (DFunLike.congr_fun (show (MonoidHom.fst Fx (scaleHNN n)).comp φProd =
      (fxEquiv n).toMonoidHom.comp projL by ext s; cases s <;> simp [φProd, projL]) w)
    (DFunLike.congr_fun (show (MonoidHom.snd Fx (scaleHNN n)).comp φProd = φE.comp projR by
      ext s; cases s <;> simp [φProd, projR]) w)
  have hprojL_c : Computable projL := FreeGroup.computable_lift (Primrec.dom_finite _).to_comp
  have hprojR_c : Computable projR := FreeGroup.computable_lift (Primrec.dom_finite _).to_comp
  have hKW_dec : Group.HasDecidableMem (ofE '' (conjSubgroup 1 X_W : Set (HigmanBase 1))) :=
    hasDecidableMem_map_of_injective (HNNExtension.of_injective _)
      (hasSolvableWordProblem_scaleHNN n) (hasDecidableMem_of_range_scaleHNN n)
      (hasDecidableMem_conjSubgroup 1 (computablePred_wordCodeVec n))
  let nf1 (w : FreeGroup (Option (Fin n) ⊕ Fin mE)) := (higmanBaseNF1 (toOpt (liftE (projR w)))).1
  have hnf1_c : Computable nf1 := Computable.fst.comp <| computable_higmanBaseNF1.comp
    ((FreeGroup.computable_map (Primrec.dom_finite eH.symm).to_comp).comp (hliftE_c.comp hprojR_c))
  refine (Group.hasDecidableMem_iff_of_surjective hφProd_surj).mpr
    (((computablePred_comap hprojR_c ((Group.hasDecidableMem_iff_of_surjective hφE).mp hKW_dec)
      fun _ ↦ Iff.rfl).and (((computable_decodeFxHom n).comp hnf1_c).computablePred_eq hprojL_c)
      ).of_eq fun w ↦ ?_)
  rw [hφProd_eq w]; let γ := FreeGroup.lift (wordGraphGen n)
  have hsnd_γ : ∀ u, (γ u).2 = ofE (conjCHom 1 (FreeGroup.map (fun ws ↦ ![(wordCode ws : ℤ)]) u)) :=
    fun u ↦ DFunLike.congr_fun (show (MonoidHom.snd _ _).comp γ =
      (ofE.comp (conjCHom 1)).comp (FreeGroup.map fun ws ↦ ![(wordCode ws : ℤ)]) by
      ext ws; simp [γ, wordGraphGen_def, ofE]) u
  refine ⟨?_, fun hW ↦ ?_⟩
  · rintro ⟨⟨g, hgX, hgEq⟩, haeq⟩
    have hgb : higmanBaseSurj 1 (toOpt (liftE (projR w))) = g :=
      HNNExtension.of_injective _ ((hliftE_eq (projR w) ⟨g, hgEq⟩).trans hgEq.symm)
    have hnf := higmanBaseNF1_spec (toOpt (liftE (projR w))); rw [hgb] at hnf
    have hmem := (mem_conjSubgroup_iff 1 X_W g).mp hgX; rw [hnf] at hmem
    let dec : ℤ → List (Fin n × Bool) := fun z ↦ (decodeWordCode n z.toNat).getD []
    let u := FreeGroup.map dec (nf1 w)
    have hfst : (γ u).1 = fxEquiv n (projL w) := by
      rw [← haeq]; exact DFunLike.congr_fun (show ((MonoidHom.fst Fx (scaleHNN n)).comp γ).comp
          (FreeGroup.map dec) = (fxEquiv n).toMonoidHom.comp (decodeFxHom n) by
        ext z; simp [γ, dec, decodeFxHom, fxEquiv_genFxWord]) (nf1 w)
    have hmap_eq : FreeGroup.map (fun ws ↦ ![(wordCode ws : ℤ)]) u =
        FreeGroup.map (fun z : ℤ ↦ ![z]) (nf1 w) := by
      rw [show FreeGroup.map (fun ws ↦ ![(wordCode ws : ℤ)]) u =
          FreeGroup.map (fun z : ℤ ↦ ![(wordCode (dec z) : ℤ)]) (nf1 w) from DFunLike.congr_fun
        (show (FreeGroup.map fun ws ↦ ![(wordCode ws : ℤ)]).comp (FreeGroup.map dec) =
          FreeGroup.map fun z : ℤ ↦ ![(wordCode (dec z) : ℤ)] by ext z; simp) (nf1 w)]
      exact freeGroup_map_congr_toWord fun p hp ↦ by
        obtain ⟨ws, hws⟩ := hmem.2 (![p.1], p.2) (by
          rw [freeGroup_toWord_map_of_injective fin1Vec_injective]
          exact List.mem_map.mpr ⟨p, hp, rfl⟩)
        have hws' : p.1 = (wordCode ws : ℤ) := by simpa using hws
        simp only [dec]
        rw [decodeWordCode_eq_some_iff.mpr (by omega : wordCode ws = p.1.toNat),
          Option.getD_some, hws']
    have hsnd : (γ u).2 = φE (projR w) := by
      rw [hsnd_γ, hmap_eq, ← hgEq]; congr 1; apply (higmanBaseEquiv 1).injective
      rw [hnf, higmanBaseEquiv_conjCHom]; exact SemidirectProduct.ext rfl hmem.1.symm
    change (fxEquiv n (projL w), φE (projR w)) ∈ W; dsimp only [W]; rw [wordGraph_range_eq_lift]
    exact ⟨u, Prod.ext hfst hsnd⟩
  · obtain ⟨u, hu⟩ := (wordGraph_range_eq_lift ▸ hW : (fxEquiv n (projL w), φE (projR w)) ∈ γ.range)
    have hKW : φE (projR w) ∈ ofE '' (conjSubgroup 1 X_W : Set (HigmanBase 1)) := by
      refine ⟨conjCHom 1 (FreeGroup.map (fun ws ↦ ![(wordCode ws : ℤ)]) u), ?_,
        by rw [← hsnd_γ u, hu]⟩
      change _ ∈ conjSubgroup 1 X_W; rw [conjSubgroup_eq_map]; refine ⟨_, ?_, rfl⟩
      change _ ∈ Subgroup.closure (FreeGroup.of '' X_W)
      rw [freeGroup_mem_closure_of_image_iff, freeGroup_toWord_map_of_injective
        (fun _ _ h ↦ wordCode_injective (by exact_mod_cast fin1Vec_injective h))]
      rintro _ hp; obtain ⟨⟨ws, _⟩, _, rfl⟩ := List.mem_map.mp hp; exact ⟨ws, rfl⟩
    have hnf_eq : ⟨FreeGroup.map (fun z : ℤ ↦ ![z]) (nf1 w),
          Multiplicative.ofAdd ![(higmanBaseNF1 (toOpt (liftE (projR w)))).2]⟩ =
        (SemidirectProduct.inl (FreeGroup.map (fun ws ↦ ![(wordCode ws : ℤ)]) u) :
          FreeGroup (Fin 1 → ℤ) ⋊[shiftAct 1] Multiplicative (Fin 1 → ℤ)) := by
      rw [← higmanBaseNF1_spec (toOpt (liftE (projR w))),
        HNNExtension.of_injective _ ((hliftE_eq (projR w) ⟨_, by rw [← hsnd_γ u, hu]⟩).trans
          ((congrArg Prod.snd hu).symm.trans (hsnd_γ u))), higmanBaseEquiv_conjCHom]
    have hu_eq : nf1 w = FreeGroup.map (fun ws : List (Fin n × Bool) ↦ (wordCode ws : ℤ)) u :=
      freeGroup_map_fin1Vec_injective <| by
        rw [show FreeGroup.map (fun z : ℤ ↦ ![z]) (nf1 w) =
            FreeGroup.map (fun ws ↦ ![(wordCode ws : ℤ)]) u from
          congrArg SemidirectProduct.left hnf_eq]
        exact (DFunLike.congr_fun (show (FreeGroup.map (fun z : ℤ ↦ ![z])).comp
          (FreeGroup.map fun ws : List (Fin n × Bool) ↦ (wordCode ws : ℤ)) =
          FreeGroup.map fun ws : List (Fin n × Bool) ↦ ![(wordCode ws : ℤ)] by ext ws; simp) u).symm
    refine ⟨hKW, (fxEquiv n).injective ?_⟩; rw [hu_eq]; trans (γ u).1
    · exact DFunLike.congr_fun (show ((fxEquiv n).toMonoidHom.comp (decodeFxHom n)).comp
          (FreeGroup.map fun ws : List (Fin n × Bool) ↦ (wordCode ws : ℤ)) =
        (MonoidHom.fst Fx (scaleHNN n)).comp γ by
        ext ws; simp only [MonoidHom.comp_apply, FreeGroup.map.of, decodeFxHom,
          FreeGroup.lift_apply_of, γ]
        rw [decodeWordCode_eq_some_iff.mpr (show wordCode ws = (wordCode ws : ℤ).toNat by simp),
          Option.getD_some]; exact fxEquiv_genFxWord n ws) u
    · exact congrArg Prod.fst hu

/-- **Strong Benignness of the Word Graph**: `Subgroup.closure (Set.range (wordGraphGen n))` is
strongly benign in `(FreeGroup (Fin n) ∗ Multiplicative ℤ) × scaleHNN n`. -/
theorem isStronglyBenign_wordGraph (n : ℕ) :
    IsStronglyBenign (Subgroup.closure (Set.range (wordGraphGen n))) := by
  let Fx := FreeGroup (Fin n) ∗ Multiplicative ℤ; let Γ := Fx × scaleHNN n
  let ofE : HigmanBase 1 →* scaleHNN n := HNNExtension.of
  let W : Subgroup Γ := Subgroup.closure (Set.range (wordGraphGen n))
  have := isFinitelyPresented_fx n; have := isFinitelyPresented_scaleHNN n
  have := (hasSolvableWordProblem_higmanBase 1).fg
  have hWP_Γ := hasSolvableWordProblem_prod (hasSolvableWordProblem_fx n)
    (hasSolvableWordProblem_scaleHNN n)
  let S₀ : Subgroup Γ := Subgroup.zpowers (wordGraphGen n [])
  have hS₀_fg : Group.FG S₀ := fg_zpowers (wordGraphGen n [])
  let eIdx : Fin (n + n) ≃ Fin n × Bool := (finSumFinEquiv (m := n) (n := n)).symm.trans
    { toFun := Sum.elim (fun i ↦ (i, true)) (fun i ↦ (i, false))
      invFun := fun p ↦ if p.2 then Sum.inl p.1 else Sum.inr p.1
      left_inv := fun s ↦ by cases s <;> rfl, right_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl }
  let K_nat : Subgroup (scaleHNN n) := (conjSubgroup 1 {v : Fin 1 → ℤ | 0 ≤ v 0}).map ofE
  have hK_nat : IsStronglyBenign K_nat := (isStronglyBenign_iff.mpr <|
    (show {v : Fin 1 → ℤ | 0 ≤ v 0} = {v : Fin 1 → ℤ | (∀ i ∈ (∅ : Finset (Fin 1)), v i =
          (0 : Fin 1 → ℤ) i) ∧ (∀ i ∉ (∅ : Finset (Fin 1)), (0 : Fin 1 → ℤ) i ≤ v i)} by
        ext v; simp only [Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff, forall_const,
          not_false_eq_true, Pi.zero_apply, true_and]
        exact ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩) ▸
      exists_strongBenign_box 1 ∅ 0).map_of_injective (hasSolvableWordProblem_scaleHNN n)
      (HNNExtension.of_injective _) (hasDecidableMem_of_range_scaleHNN n)
  let A : Fin (n + n) → Subgroup Γ := fun _ ↦ (⊤ : Subgroup Fx).prod K_nat
  let Φ : Fin (n + n) → MulAut Γ :=
    fun idx ↦ MulEquiv.prodCongr (letterAut (eIdx idx)) (scaleConjAut (eIdx idx))
  let B : Fin (n + n) → Subgroup Γ := fun idx ↦ (A idx).map (Φ idx).toMonoidHom
  have hA : ∀ idx, IsStronglyBenign (A idx) := fun _ ↦
    (IsStronglyBenign.top (hasSolvableWordProblem_fx n)).prod hK_nat
  have hΦ_gen : ∀ (idx : Fin (n + n)) (w : List (Fin n × Bool)),
      Φ idx (wordGraphGen n w) = wordGraphGen n (eIdx idx :: w) := fun idx w ↦ Prod.ext
    (by change letterAut (eIdx idx)
          (Monoid.Coprod.inr (.ofAdd 1) * Monoid.Coprod.inl (FreeGroup.mk w)) = _
        rcases eIdx idx with ⟨i, b⟩; rw [letterAut_apply, wordGraphGen_def, freeGroup_mk_cons]; rfl)
    (by change scaleConjAut (eIdx idx) (ofE (conjC 1 ![(wordCode w : ℤ)])) = _
        rw [scaleConjAut_of_conjC]
        exact congrArg ofE (congrArg (conjC 1) (by ext i; fin_cases i; simp [wordCode_cons])))
  have hB_eq : ∀ idx : Fin (n + n), B idx = (⊤ : Subgroup Fx).prod ((conjSubgroup 1
      {v : Fin 1 → ℤ | ∃ m : ℕ, v 0 = (wordBase n : ℤ) * m + letterDigit (eIdx idx)}).map ofE) :=
    fun idx ↦ by
      have hK_B : K_nat.map (scaleConjAut (eIdx idx)).toMonoidHom = (conjSubgroup 1 {v : Fin 1 → ℤ |
          ∃ m : ℕ, v 0 = (wordBase n : ℤ) * m + letterDigit (eIdx idx)}).map ofE := by
        simp only [K_nat, conjSubgroup_def, MonoidHom.map_closure]; congr 1; ext e
        simp only [Set.mem_image, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨_, ⟨v, hv0, rfl⟩, rfl⟩, rfl⟩; obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hv0
          rw [show v = ![(m : ℤ)] by ext i; fin_cases i; simpa using hm]
          exact ⟨conjC 1 ![(wordBase n : ℤ) * m + letterDigit (eIdx idx)], ⟨_, ⟨m, by simp⟩, rfl⟩,
            (scaleConjAut_of_conjC (eIdx idx) (m : ℤ)).symm⟩
        · rintro ⟨_, ⟨v, ⟨m, hm⟩, rfl⟩, rfl⟩
          rw [show v = ![(wordBase n : ℤ) * m + letterDigit (eIdx idx)] by
            ext i; fin_cases i; simpa using hm]
          exact ⟨ofE (conjC 1 ![(m : ℤ)]), ⟨conjC 1 ![(m : ℤ)], ⟨![(m : ℤ)], by simp, rfl⟩, rfl⟩,
            scaleConjAut_of_conjC (eIdx idx) (m : ℤ)⟩
      ext ⟨a, e⟩; simp only [B, A, Φ, ← hK_B, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
      exact ⟨fun ⟨⟨_, e₀⟩, he₀, hEq⟩ ↦ ⟨trivial, e₀, he₀.2, (Prod.mk.inj hEq).2⟩,
        fun ⟨_, e₀, he₀, he⟩ ↦ ⟨((letterAut (eIdx idx))⁻¹ a, e₀), ⟨trivial, he₀⟩,
          Prod.ext (by change (letterAut (eIdx idx)) ((letterAut (eIdx idx)).symm a) = a; simp)
            he⟩⟩
  have hEq : W = partialAutClosure S₀ A B Φ := le_antisymm
    (by rw [Subgroup.closure_le]; rintro _ ⟨w, rfl⟩; induction w with
        | nil => exact le_partialAutClosure (Subgroup.mem_zpowers _)
        | cons ℓ ws ih =>
          let idx := eIdx.symm ℓ
          have hstep := partialAutClosure_map_le idx ⟨wordGraphGen n ws,
            ⟨ih, ⟨Subgroup.mem_top _, conjC 1 ![(wordCode ws : ℤ)],
              (conjC_mem_conjSubgroup_iff _ _ _).mpr (by simp), rfl⟩⟩, rfl⟩
          change Φ idx (wordGraphGen n ws) ∈ partialAutClosure S₀ A B Φ at hstep
          rwa [hΦ_gen, eIdx.apply_symm_apply] at hstep)
    (partialAutClosure_le (Subgroup.zpowers_le.mpr (Subgroup.subset_closure ⟨[], rfl⟩))
      (fun idx ↦ (Subgroup.map_mono inf_le_left).trans (by
        rw [show W = Subgroup.closure (Set.range (wordGraphGen n)) from rfl, MonoidHom.map_closure,
          Subgroup.closure_le]
        rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩; change Φ idx (wordGraphGen n w) ∈ W
        rw [hΦ_gen]; exact Subgroup.subset_closure ⟨eIdx idx :: w, rfl⟩))
      (fun idx ↦ by
        rw [hB_eq idx, wordGraph_inf_snd, MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨_, ⟨w, ⟨m, hm⟩, rfl⟩, rfl⟩
        have hm' : wordCode w = wordBase n * m + letterDigit (eIdx idx) := by
          have h1 : (wordCode w : ℤ) = (wordBase n : ℤ) * m + letterDigit (eIdx idx) := by
            simpa using hm
          exact_mod_cast h1
        obtain ⟨ws, rfl, -⟩ := (wordCode_eq_add_iff w m (eIdx idx)).mp hm'
        change (Φ idx)⁻¹ (wordGraphGen n (eIdx idx :: ws)) ∈ W
        rw [← hΦ_gen idx ws, MulAut.inv_apply_self]; exact Subgroup.subset_closure ⟨ws, rfl⟩))
  have hY_B : ∀ idx, ComputablePred (· ∈ ({v : Fin 1 → ℤ |
      ∃ m : ℕ, v 0 = (wordBase n : ℤ) * m + letterDigit (eIdx idx)} : Set (Fin 1 → ℤ))) := fun idx ↦
    ((primrecPred_int_nonneg.comp (primrec_fin_eval (0 : Fin 1))).and
      (Primrec.eq.comp (Primrec.nat_mod.comp (primrec_int_toNat.comp (primrec_fin_eval 0))
        (Primrec.const (wordBase n)))
          (Primrec.const (letterDigit (eIdx idx))))).computablePred.of_eq
      fun v ↦ ⟨fun ⟨h0, hm⟩ ↦ ⟨(v 0).toNat / wordBase n, by
          have hdiv := Nat.div_add_mod (v 0).toNat (wordBase n); rw [hm] at hdiv
          have : ((v 0).toNat : ℤ) = (wordBase n : ℤ) * ((v 0).toNat / wordBase n : ℕ) +
              (letterDigit (eIdx idx) : ℤ) := by exact_mod_cast hdiv.symm
          rwa [Int.toNat_of_nonneg h0] at this⟩,
        fun ⟨m, hm⟩ ↦ ⟨by rw [hm]; positivity, by
          have hto : (v 0).toNat = wordBase n * m + letterDigit (eIdx idx) := by omega
          rw [hto, Nat.mul_add_mod, Nat.mod_eq_of_lt (letterDigit_lt_wordBase (eIdx idx))]⟩⟩
  change IsStronglyBenign W; rw [hEq]
  exact isStronglyBenign_partialAutClosure hWP_Γ A B Φ hA (fun i ↦ (hA i).of_mulEquiv (Φ i))
    (fun _ ↦ rfl) (hEq ▸ hasDecidableMem_wordGraph n)
    (fun _ ↦ hEq ▸ hasDecidableMem_wordGraph_mul_top_prod n
      (primrecPred_int_nonneg.comp (primrec_fin_eval (0 : Fin 1))).computablePred)
    (fun idx ↦ hEq ▸ (hB_eq idx ▸ hasDecidableMem_wordGraph_mul_top_prod n (hY_B idx)))
end WordCoding

/-! ### 2. Amalgamated-Product Sup-Subgroup Decidability -/
section AmalgSupBenign
private lemma hasSolvableWordProblem_mint : Group.HasSolvableWordProblem (Multiplicative ℤ) :=
  let eZ : FreeGroup (Fin 1) ≃* Multiplicative ℤ :=
    { toFun := FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
      invFun := fun z ↦ FreeGroup.of (0 : Fin 1) ^ Multiplicative.toAdd z, map_mul' := map_mul _
      left_inv := fun w ↦ FreeGroup.induction_on w (by simp) (fun i ↦ by fin_cases i; simp)
        (fun i ↦ by fin_cases i; simp) (fun _ _ a b ↦ by simp [map_mul, toAdd_mul, zpow_add, a, b])
      right_inv := fun z ↦ by
        rw [map_zpow, FreeGroup.lift_apply_of, ← ofAdd_zsmul, zsmul_eq_mul, mul_one,
          Int.cast_id, ofAdd_toAdd] }
  eZ.hasSolvableWordProblem_iff.mp (hasSolvableWordProblem_freeGroup_prim (Fin 1))

private lemma amalg_sup_benign_props {H G₁ G₂ : Type} [Group H] [Group G₁] [Group G₂] [Group.FG H]
    (hWP₁ : Group.HasSolvableWordProblem G₁) (hWP₂ : Group.HasSolvableWordProblem G₂)
    {f₁ : H →* G₁} {f₂ : H →* G₂} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hmem₁ : Group.HasDecidableMem (f₁.range : Set G₁))
    (hmem₂ : Group.HasDecidableMem (f₂.range : Set G₂))
    {A B : Subgroup G₁} {D₂ : Subgroup G₂} {H₀ : Subgroup H} (hAB : A ≤ B)
    (hA_inf : A ⊓ f₁.range = H₀.map f₁) (hB_inf : B ⊓ f₁.range = H₀.map f₁)
    (hD₂_inf : D₂ ⊓ f₂.range = H₀.map f₂) (hA : Group.HasDecidableMem (A : Set G₁))
    (hB : Group.HasDecidableMem (B : Set G₁)) (hD₂ : Group.HasDecidableMem (D₂ : Set G₂))
    (hBf₁ : Group.HasDecidableMem ((B : Set G₁) * (f₁.range : Set G₁)))
    (hD₂f₂ : Group.HasDecidableMem ((D₂ : Set G₂) * (f₂.range : Set G₂))) :
    let L' := A.map (AmalgProd.inl f₁ f₂) ⊔ D₂.map (AmalgProd.inr f₁ f₂)
    (AmalgProd.inl f₁ f₂).range ⊓ L' = A.map (AmalgProd.inl f₁ f₂) ∧
      Group.HasDecidableMem (L' : Set (AmalgProd f₁ f₂)) ∧
      Group.HasDecidableMem (((B.map (AmalgProd.inl f₁ f₂) : Subgroup _) : Set _) *
        (L' : Set (AmalgProd f₁ f₂))) := by
  classical
  intro L'
  have : Group.FG f₁.range := Group.fg_of_surjective f₁.rangeRestrict_surjective
  obtain ⟨n₁, φ₁, hφ₁, _⟩ := id hWP₁; obtain ⟨n₂, φ₂, hφ₂, _⟩ := id hWP₂
  obtain ⟨split, hsplit_c, hsplit_s⟩ := Group.exists_computable_factor_mul_fg hφ₁ hB hBf₁
  have hAB_inf : A ⊓ f₁.range = B ⊓ f₁.range := hA_inf.trans hB_inf.symm
  have hAf₁ : Group.HasDecidableMem ((A : Set G₁) * (f₁.range : Set G₁)) := by
    refine (Group.hasDecidableMem_iff_of_surjective hφ₁).mpr
      ((((Group.hasDecidableMem_iff_of_surjective hφ₁).mp hBf₁).and
        (computablePred_comap (Computable.id.mul hsplit_c.inv)
          ((Group.hasDecidableMem_iff_of_surjective hφ₁).mp hA) fun _ ↦ Iff.rfl)).of_eq fun u ↦ ?_)
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨φ₁ u * (φ₁ (split u))⁻¹, by simpa [map_mul, map_inv] using h2,
        φ₁ (split u), (hsplit_s u h1).1, by group⟩, fun ⟨a, ha, h, hh, hu⟩ ↦ ?_⟩
    have huB : φ₁ u ∈ (B : Set G₁) * (f₁.range : Set G₁) := ⟨a, hAB ha, h, hh, hu⟩
    obtain ⟨hh', hb'⟩ := hsplit_s u huB
    have hd : a⁻¹ * (φ₁ u * (φ₁ (split u))⁻¹) ∈ A :=
      (show _ ∈ A ⊓ f₁.range from hAB_inf ▸ ⟨B.mul_mem (B.inv_mem (hAB ha)) hb', by
        rw [← hu, show a⁻¹ * (a * h * (φ₁ (split u))⁻¹) = h * (φ₁ (split u))⁻¹ by group]
        exact f₁.range.mul_mem hh (f₁.range.inv_mem hh')⟩).1
    exact ⟨huB, by simpa [map_mul, map_inv, mul_assoc] using A.mul_mem ha hd⟩
  have hL'_dec := (hasDecidableMem_sup_amalgProd hWP₁ hWP₂ hf₁ hf₂ hmem₁ hmem₂
    hA_inf hD₂_inf hA hD₂ hAf₁ hD₂f₂).2.1
  let inl := AmalgProd.inl f₁ f₂; let inr := AmalgProd.inr f₁ f₂
  let AllAD : List (G₁ ⊕ G₂) → Prop := fun l ↦ ∀ s ∈ l, Sum.elim (· ∈ A) (· ∈ D₂) s
  have hall_mem : ∀ l, AllAD l → AmalgProd.eval f₁ f₂ l ∈ L' := fun l ↦ by
    induction l with | nil => exact fun _ ↦ one_mem _ | cons s t ih =>
      intro h; rw [AmalgProd.eval_cons]
      refine mul_mem ?_ (ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq))
      cases s with
      | inl a => exact Subgroup.mem_sup_left ⟨a, h _ (List.mem_cons_self ..), rfl⟩
      | inr b => exact Subgroup.mem_sup_right ⟨b, h _ (List.mem_cons_self ..), rfl⟩
  have hhd_r : ∀ (b : G₂) (r : List (G₁ ⊕ G₂)) s, s ∈ (Sum.inr b :: r).head? → s.isRight :=
    fun _ _ _ hs ↦ by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs; subst hs; rfl
  have hrep : ∀ d ∈ L', ∃ (a₀ : G₁) (l' : List (G₁ ⊕ G₂)), a₀ ∈ A ∧
      AmalgProd.IsAlternatingReduced f₁ f₂ l' ∧ (∀ s ∈ l'.head?, s.isRight) ∧ AllAD l' ∧
      inl a₀ * AmalgProd.eval f₁ f₂ l' = d := by
    let g₁ : H₀ →* A :=
      { toFun := fun h ↦ ⟨f₁ h.val,
          (show f₁ h.val ∈ A ⊓ f₁.range from hA_inf ▸ ⟨h.val, h.property, rfl⟩).1⟩
        map_one' := Subtype.ext (map_one f₁), map_mul' := fun _ _ ↦ Subtype.ext (map_mul f₁ _ _) }
    let g₂ : H₀ →* D₂ :=
      { toFun := fun h ↦ ⟨f₂ h.val,
          (show f₂ h.val ∈ D₂ ⊓ f₂.range from hD₂_inf ▸ ⟨h.val, h.property, rfl⟩).1⟩
        map_one' := Subtype.ext (map_one f₂), map_mul' := fun _ _ ↦ Subtype.ext (map_mul f₂ _ _) }
    have hg₁ : Function.Injective g₁ := fun _ _ h ↦ Subtype.ext (hf₁ (congrArg Subtype.val h))
    have hg₂ : Function.Injective g₂ := fun _ _ h ↦ Subtype.ext (hf₂ (congrArg Subtype.val h))
    let ψ : AmalgProd g₁ g₂ →* AmalgProd f₁ f₂ := AmalgProd.lift (inl.comp A.subtype)
      (inr.comp D₂.subtype) (MonoidHom.ext fun h ↦ AmalgProd.inl_apply_eq_inr f₁ f₂ h.val)
    have hψ_eval : ∀ l : List (A ⊕ D₂), ψ (AmalgProd.eval g₁ g₂ l) =
        AmalgProd.eval f₁ f₂ (l.map (Sum.map Subtype.val Subtype.val)) := fun l ↦ by
      induction l with | nil => simp | cons s t ih =>
        rw [AmalgProd.eval_cons, map_mul, ih, List.map_cons, AmalgProd.eval_cons]
        cases s <;> simp [ψ, inl, inr]
    have hψ_red : ∀ {l : List (A ⊕ D₂)}, AmalgProd.IsAlternatingReduced g₁ g₂ l →
        AmalgProd.IsAlternatingReduced f₁ f₂ (l.map (Sum.map Subtype.val Subtype.val)) := by
      intro l ⟨hch, hne⟩; refine ⟨?_, fun s hs ↦ ?_⟩
      · clear hne; induction l with | nil => exact .nil | cons a t ih => cases t with
          | nil => exact .singleton _
          | cons b t' =>
            have h1 := List.isChain_cons_cons.mp hch
            refine List.isChain_cons_cons.mpr ⟨?_, ih h1.2⟩; cases a <;> cases b <;> simp at h1 ⊢
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs; have hnq := hne q hq; cases q with
        | inl a => rintro ⟨h, hh⟩; obtain ⟨h', h0, hh'⟩ := show a.val ∈ H₀.map f₁ from
                     hA_inf ▸ ⟨a.property, h, hh⟩; exact hnq ⟨⟨h', h0⟩, Subtype.ext hh'⟩
        | inr b => rintro ⟨h, hh⟩; obtain ⟨h', h0, hh'⟩ := show b.val ∈ H₀.map f₂ from
                     hD₂_inf ▸ ⟨b.property, h, hh⟩; exact hnq ⟨⟨h', h0⟩, Subtype.ext hh'⟩
    have hL'_le : L' ≤ ψ.range := sup_le
      (fun _ ⟨a, ha, h⟩ ↦ h ▸ ⟨AmalgProd.inl g₁ g₂ ⟨a, ha⟩, by simp [ψ, inl]⟩)
      (fun _ ⟨b, hb, h⟩ ↦ h ▸ ⟨AmalgProd.inr g₁ g₂ ⟨b, hb⟩, by simp [ψ, inr]⟩)
    intro d hd; obtain ⟨y, rfl⟩ := hL'_le hd
    obtain ⟨h, l, hrl, rfl⟩ := AmalgProd.exists_base_mul_alternatingReduced hg₁ hg₂ y
    have hmap_all : ∀ r : List (A ⊕ D₂), AllAD (r.map (Sum.map Subtype.val Subtype.val)) :=
      fun r s hs ↦ by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs; cases q with
        | inl a => exact a.property | inr b => exact b.property
    cases l with
    | nil => exact ⟨(g₁ h).val, [],
        (g₁ h).property, ⟨.nil, by simp⟩, by simp, by simp [AllAD], by simp [ψ]⟩
    | cons s r => cases s with
      | inr b => exact ⟨(g₁ h).val, (Sum.inr b :: r).map (Sum.map Subtype.val Subtype.val),
          (g₁ h).property,
          hψ_red hrl, hhd_r _ _, hmap_all _, by rw [map_mul, hψ_eval]; simp [ψ]⟩
      | inl a =>
        have hhr : ∀ u ∈ (r.map (Sum.map Subtype.val Subtype.val)).head?, u.isRight := fun u hu ↦ by
          cases r with | nil => simp at hu | cons v _ =>
            simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hu
            subst hu; have hv := (List.isChain_cons_cons.mp hrl.1).1; cases v <;> simp_all
        refine ⟨(g₁ h).val * a.val, r.map (Sum.map Subtype.val Subtype.val), A.mul_mem
            (g₁ h).property a.property,
          hψ_red ⟨(List.isChain_cons.mp hrl.1).2, fun q hq ↦ hrl.2 q (List.mem_cons_of_mem _ hq)⟩,
          hhr, hmap_all _, ?_⟩
        rw [map_mul, map_mul, AmalgProd.eval_cons, map_mul, hψ_eval]; simp [ψ, mul_assoc]
  have hinf_inl : inl.range ⊓ L' = A.map inl := le_antisymm (by
    rintro _ ⟨⟨x, rfl⟩, hd⟩; obtain ⟨a₀, l', ha₀, hrl, hhd, _, heq⟩ := hrep _ hd
    have heq' : inl (a₀⁻¹ * x) = AmalgProd.eval f₁ f₂ l' := by rw [map_mul, map_inv, ← heq]; group
    cases l' with
    | nil => exact ⟨x, (eq_of_inv_mul_eq_one
        (AmalgProd.inl_injective hf₁ hf₂ (by simpa [inl] using heq'))) ▸ ha₀, rfl⟩
    | cons s r => cases s with
      | inl _ => exact absurd (hhd _ rfl) (by simp)
      | inr b₁ =>
        exfalso; by_cases hax : a₀⁻¹ * x ∈ f₁.range
        · obtain ⟨h, hh⟩ := hax
          exact AmalgProd.eval_not_mem_base_range hf₁ hf₂ (by simp) hrl ⟨h, by simp [inl, hh, heq']⟩
        · have hsing : AmalgProd.IsAlternatingReduced f₁ f₂ [Sum.inl (a₀⁻¹ * x)] :=
            ⟨.singleton _, fun _ hq ↦ (List.mem_singleton.mp hq) ▸ hax⟩
          obtain ⟨_, hside, _⟩ := AmalgProd.alternatingReduced_cons_eq_cons hf₁ hf₂ (h := 1)
            hsing hrl (by simpa [inl] using heq')
          rcases hside with ⟨_, _, _, h2, _⟩ | ⟨_, _, h1, _, _⟩ <;> [cases h2; cases h1])
    (le_inf (fun _ ⟨a, _, h⟩ ↦ ⟨a, h⟩) le_sup_left)
  refine ⟨hinf_inl, hL'_dec, ?_⟩
  obtain ⟨red, hred_c, hred⟩ := exists_computable_amalgReduce hφ₁ hφ₂ hWP₁ hWP₂ hf₁ hf₂ hmem₁ hmem₂
  let toWord : List (FreeGroup (Fin n₁) ⊕ FreeGroup (Fin n₂)) → FreeGroup (Fin n₁ ⊕ Fin n₂) :=
    fun l ↦ l.foldl (fun acc s ↦ acc * Sum.elim (FreeGroup.map Sum.inl) (FreeGroup.map Sum.inr) s) 1
  have hstep_c : Computable (fun p : FreeGroup (Fin n₁ ⊕ Fin n₂) ×
      (FreeGroup (Fin n₁) ⊕ FreeGroup (Fin n₂)) ↦
      p.1 * Sum.elim (FreeGroup.map Sum.inl) (FreeGroup.map Sum.inr) p.2) :=
    Computable.fst.mul <| (Computable.sumCasesOn Computable.snd
      ((FreeGroup.computable_map (Primrec.dom_finite Sum.inl).to_comp).comp Computable.snd).to₂
      ((FreeGroup.computable_map (Primrec.dom_finite Sum.inr).to_comp).comp Computable.snd).to₂
      ).of_eq fun ⟨_, s⟩ ↦ by cases s <;> rfl
  have htoWord_c : Computable toWord :=
    (computable_list_foldl_simple hstep_c).comp ((Computable.const 1).pair Computable.id)
  have htoWord_eval : ∀ l, amalgSurj f₁ f₂ φ₁ φ₂ (toWord l) =
      AmalgProd.eval f₁ f₂ (l.map (Sum.map φ₁ φ₂)) := fun l ↦
    List.reverseRecOn l (by simp [toWord]) fun t s ih ↦ by
      dsimp only [toWord] at ih ⊢
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, map_mul, ih, List.map_append,
        List.map_singleton, AmalgProd.eval_append, AmalgProd.eval_cons, AmalgProd.eval_nil, mul_one]
      congr 1; cases s with
      | inl a => exact DFunLike.congr_fun (show (amalgSurj f₁ f₂ φ₁ φ₂).comp (FreeGroup.map Sum.inl)
          = inl.comp φ₁ by ext i; simp [inl]) a
      | inr b => exact DFunLike.congr_fun (show (amalgSurj f₁ f₂ φ₁ φ₂).comp (FreeGroup.map Sum.inr)
          = inr.comp φ₂ by ext j; simp [inr]) b
  let inB (u : FreeGroup (Fin n₁)) := decide (φ₁ u ∈ B)
  let inBf₁ (u : FreeGroup (Fin n₁)) := decide (φ₁ u ∈ (B : Set G₁) * (f₁.range : Set G₁))
  let inL' (w : FreeGroup (Fin n₁ ⊕ Fin n₂)) := decide (amalgSurj f₁ f₂ φ₁ φ₂ w ∈ L')
  have hinB_c : Computable inB :=
    computablePred_iff_computable_decide.mp ((Group.hasDecidableMem_iff_of_surjective hφ₁).mp hB)
  have hinBf₁_c : Computable inBf₁ :=
    computablePred_iff_computable_decide.mp ((Group.hasDecidableMem_iff_of_surjective hφ₁).mp hBf₁)
  have hinL'_c : Computable inL' := computablePred_iff_computable_decide.mp
    ((Group.hasDecidableMem_iff_of_surjective
      (amalgSurj_surjective (f₁ := f₁) (f₂ := f₂) hφ₁ hφ₂)).mp hL'_dec)
  let test : FreeGroup (Fin n₁ ⊕ Fin n₂) → Bool := fun w ↦ match (red w).2 with
    | [] => inB (red w).1 | Sum.inr _ :: _ => inL' w
    | Sum.inl a :: t => inBf₁ a && inL' (FreeGroup.map Sum.inl (split a) * toWord t)
  have htest_c : Computable test := by
    let D := FreeGroup (Fin n₁ ⊕ Fin n₂) × (FreeGroup (Fin n₁) ⊕ FreeGroup (Fin n₂))
    have hl : Computable (fun p : D × FreeGroup (Fin n₁) ↦
        inBf₁ p.2 && inL' (FreeGroup.map Sum.inl (split p.2) * toWord (red p.1.1).2.tail)) :=
      computable_bool_and (hinBf₁_c.comp Computable.snd)
        (hinL'_c.comp (((FreeGroup.computable_map (Primrec.dom_finite Sum.inl).to_comp).comp
          (hsplit_c.comp Computable.snd)).mul (htoWord_c.comp
          ((Primrec.list_tail.to_comp.comp (Computable.snd.comp hred_c)).comp
            (Computable.fst.comp Computable.fst)))))
    exact (Computable.option_casesOn (Primrec.list_head?.to_comp.comp (Computable.snd.comp hred_c))
      (hinB_c.comp (Computable.fst.comp hred_c)) (Computable.sumCasesOn Computable.snd hl.to₂
        (hinL'_c.comp (Computable.fst.comp Computable.fst)).to₂).to₂).of_eq fun w ↦ by
      dsimp only [test]; cases hrw : (red w).2 with
      | nil => simp | cons s t => cases s <;> simp
  have hcons_inl : ∀ {x : G₁} {l' : List (G₁ ⊕ G₂)}, x ∉ f₁.range →
      AmalgProd.IsAlternatingReduced f₁ f₂ l' → (∀ s ∈ l'.head?, s.isRight) →
      AmalgProd.IsAlternatingReduced f₁ f₂ (Sum.inl x :: l') := fun {x l'} hx hrl' hhd' ↦ by
    refine ⟨?_, fun u hu ↦ (List.mem_cons.mp hu).elim (· ▸ hx) (hrl'.2 u)⟩
    cases l' with | nil => exact .singleton _ | cons v _ =>
      exact List.isChain_cons_cons.mpr ⟨by have := hhd' v rfl; cases v <;> simp_all, hrl'.1⟩
  refine (Group.hasDecidableMem_iff_of_surjective
    (amalgSurj_surjective (f₁ := f₁) (f₂ := f₂) hφ₁ hφ₂)).mpr
    ((htest_c.computablePred_eq (Computable.const true)).of_eq fun w ↦ ?_)
  obtain ⟨heval, hrl, _, hne⟩ := hred w
  have hinl_surj : ∀ u, amalgSurj f₁ f₂ φ₁ φ₂ (FreeGroup.map Sum.inl u) = inl (φ₁ u) := fun u ↦
    DFunLike.congr_fun (show (amalgSurj f₁ f₂ φ₁ φ₂).comp (FreeGroup.map Sum.inl) = inl.comp φ₁ by
      ext i; simp [inl]) u
  dsimp only [test]; cases hrw : (red w).2 with
  | nil =>
    rw [hrw, List.map_nil, AmalgProd.eval_nil, mul_one] at heval
    simp only [inB, decide_eq_true_eq, Set.mem_mul, SetLike.mem_coe, Subgroup.mem_map, ← heval]
    refine ⟨fun hb ↦ ⟨inl (φ₁ (red w).1), ⟨_, hb, rfl⟩, 1, one_mem _, mul_one _⟩, ?_⟩
    rintro ⟨_, ⟨b, hb, rfl⟩, d, hd, hEq⟩
    obtain ⟨a, ha, haEq⟩ : inl (b⁻¹ * φ₁ (red w).1) ∈ A.map inl := hinf_inl ▸
      (show inl (b⁻¹ * φ₁ (red w).1) ∈ inl.range ⊓ L' from
        ⟨⟨_, rfl⟩, by rw [map_mul, map_inv, ← hEq]; simpa [inl] using hd⟩)
    rw [← mul_inv_cancel_left b (φ₁ (red w).1)]
    exact B.mul_mem hb ((AmalgProd.inl_injective hf₁ hf₂ haEq.symm) ▸ hAB ha)
  | cons s t =>
    have h1 : (red w).1 = 1 := hne (by simp [hrw])
    rw [hrw, h1, map_one, map_one, one_mul, List.map_cons] at heval; rw [hrw, List.map_cons] at hrl
    cases s with
    | inr b₁ =>
      simp only [inL', decide_eq_true_eq, Set.mem_mul, SetLike.mem_coe, Subgroup.mem_map]
      refine ⟨fun h ↦ ⟨1, ⟨1, B.one_mem, map_one _⟩, _, h, one_mul _⟩, ?_⟩
      rintro ⟨_, ⟨b, hb, rfl⟩, d, hd, hEq⟩; obtain ⟨a₀, l', ha₀, hrl', hhd', _, rfl⟩ := hrep d hd
      have hba₀ : b * a₀ ∈ f₁.range := by
        by_contra hnot
        obtain ⟨_, hside, _⟩ := AmalgProd.alternatingReduced_cons_eq_cons hf₁ hf₂ (h := 1) hrl
          (hcons_inl hnot hrl' hhd') (by rw [map_one, map_one, one_mul, heval, ← hEq,
            AmalgProd.eval_cons, Sum.elim_inl, map_mul, mul_assoc])
        rcases hside with ⟨_, _, h1, _, _⟩ | ⟨_, _, _, h2, _⟩ <;> [cases h1; cases h2]
      have hba₀A : b * a₀ ∈ A :=
        (show b * a₀ ∈ A ⊓ f₁.range from hAB_inf ▸ ⟨B.mul_mem hb (hAB ha₀), hba₀⟩).1
      rw [← hEq]; exact mul_mem (Subgroup.mem_sup_left ⟨b,
        (by simpa [mul_assoc] using A.mul_mem hba₀A (A.inv_mem ha₀)), rfl⟩) hd
    | inl a =>
      simp only [Bool.and_eq_true, inBf₁, inL', decide_eq_true_eq, map_mul, hinl_surj, htoWord_eval,
        Set.mem_mul, SetLike.mem_coe, Subgroup.mem_map]
      constructor
      · rintro ⟨haBL, htailL'⟩; obtain ⟨_, hb⟩ := hsplit_s a haBL
        refine ⟨inl (φ₁ a * (φ₁ (split a))⁻¹), ⟨_, hb, rfl⟩, _, htailL', ?_⟩
        rw [← heval, AmalgProd.eval_cons, Sum.map_inl, Sum.elim_inl, ← mul_assoc]
        dsimp only [inl]; rw [← map_mul, inv_mul_cancel_right]
      · rintro ⟨_, ⟨b', hb', rfl⟩, d, hd, hEq⟩
        obtain ⟨a₀, l', ha₀, hrl', hhd', hall', rfl⟩ := hrep d hd
        have hba₀n : b' * a₀ ∉ f₁.range := fun ⟨h, hh⟩ ↦ by
          cases l' with
          | nil =>
            exact AmalgProd.eval_not_mem_base_range hf₁ hf₂ (by simp) hrl
              ⟨h, by rw [heval, ← hEq, AmalgProd.eval_nil, mul_one]; simp [inl, hh]⟩
          | cons v r' => cases v with
            | inl _ => exact absurd (hhd' _ rfl) (by simp)
            | inr _ =>
              obtain ⟨_, hside, _⟩ := AmalgProd.alternatingReduced_cons_eq_cons hf₁ hf₂ (h := h⁻¹)
                hrl hrl' (by rw [heval, ← hEq]; dsimp only [inl]; rw [← mul_assoc, ← map_mul,
                  ← mul_assoc, ← map_mul, mul_assoc, ← hh, map_inv, inv_mul_cancel, map_one,
                  one_mul])
              rcases hside with ⟨_, _, _, h2, _⟩ | ⟨_, _, h1, _, _⟩ <;> [cases h2; cases h1]
        obtain ⟨u, hside, htail⟩ := AmalgProd.alternatingReduced_cons_eq_cons hf₁ hf₂ (h := 1) hrl
          (hcons_inl hba₀n hrl' hhd') (by rw [map_one, map_one, one_mul, heval, ← hEq,
            AmalgProd.eval_cons, Sum.elim_inl, map_mul, mul_assoc])
        have haEq : φ₁ a = (b' * a₀) * f₁ u := by
          rcases hside with ⟨_, _, h1, h2, hab⟩ | ⟨_, _, h1, _, _⟩
          · obtain rfl := Sum.inl.inj h1; obtain rfl := Sum.inl.inj h2; simpa using hab
          · cases h1
        have haBL : φ₁ a ∈ (B : Set G₁) * (f₁.range : Set G₁) :=
          ⟨b' * a₀, B.mul_mem hb' (hAB ha₀), f₁ u, ⟨u, rfl⟩, haEq.symm⟩
        obtain ⟨hh'L, hb⟩ := hsplit_s a haBL
        have hdA : φ₁ (split a) * (f₁ u)⁻¹ ∈ A := (show _ ∈ A ⊓ f₁.range from hAB_inf ▸ ⟨by
          rw [show φ₁ (split a) * (f₁ u)⁻¹ = (φ₁ a * (φ₁ (split a))⁻¹)⁻¹ * (b' * a₀) by
            rw [haEq]; group]
          exact B.mul_mem (B.inv_mem hb) (B.mul_mem hb' (hAB ha₀)),
          f₁.range.mul_mem hh'L (f₁.range.inv_mem ⟨u, rfl⟩)⟩).1
        refine ⟨haBL, ?_⟩
        rw [show inl (φ₁ (split a)) * AmalgProd.eval f₁ f₂ (t.map (Sum.map φ₁ φ₂)) =
            inl (φ₁ (split a) * (f₁ u)⁻¹) * (inl (f₁ u) *
              AmalgProd.eval f₁ f₂ (t.map (Sum.map φ₁ φ₂))) by
          rw [map_mul, map_inv, mul_assoc]; group, htail]
        exact mul_mem (Subgroup.mem_sup_left ⟨_, hdA, rfl⟩) (hall_mem l' hall')

private lemma hasDecidableMem_PR_and_inl_mul {n : ℕ} {R : Subgroup (FreeGroup (Fin n))}
    (hR : ComputablePred (· ∈ R)) :
    let Fx := FreeGroup (Fin n) ∗ Multiplicative ℤ
    let P_R : Subgroup Fx :=
      R.map Monoid.Coprod.inl ⊔ Subgroup.zpowers (Monoid.Coprod.inr (.ofAdd 1))
    Group.HasDecidableMem (P_R : Set Fx) ∧
      Group.HasDecidableMem (((Monoid.Coprod.inl : FreeGroup (Fin n) →* Fx).range : Set Fx) *
        (P_R : Set Fx)) := by
  intro Fx P_R; let F := FreeGroup (Fin n)
  let f₁ : Unit →* F := 1; let f₂ : Unit →* Multiplicative ℤ := 1
  have hWP₁ := hasSolvableWordProblem_freeGroup_prim (Fin n)
  have hWP₂ := hasSolvableWordProblem_mint; have := hWP₁.fg; have := hWP₂.fg
  have : Group.FG Unit :=
    Group.fg_of_surjective (f := (1 : FreeGroup (Fin 0) →* Unit)) fun _ ↦ ⟨1, rfl⟩
  obtain ⟨_, h1, h2⟩ := amalg_sup_benign_props hWP₁ hWP₂ (f₁ := f₁) (f₂ := f₂) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) ((show (f₁.range : Set F) = {1} by ext x; simp [f₁]) ▸
      Group.hasDecidableMem_singleton_one_iff.mpr hWP₁)
    ((show (f₂.range : Set (Multiplicative ℤ)) = {1} by ext x; simp [f₂]) ▸
      Group.hasDecidableMem_singleton_one_iff.mpr hWP₂) (A := R) (B := ⊤) (D₂ := ⊤) (H₀ := ⊥)
    le_top (by ext x; simp [f₁]) (by ext x; simp [f₁]) (by ext x; simp [f₂])
    ((Group.hasDecidableMem_freeGroup_fin_iff _).mpr hR)
    Group.hasDecidableMem_univ Group.hasDecidableMem_univ
    (by convert Group.hasDecidableMem_univ (G := F)
        ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, trivial, 1, one_mem _, mul_one x⟩⟩)
    (by convert Group.hasDecidableMem_univ (G := Multiplicative ℤ)
        ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, trivial, 1, one_mem _, mul_one x⟩⟩)
  let D : Subgroup (AmalgProd f₁ f₂) :=
    R.map (AmalgProd.inl f₁ f₂) ⊔ (⊤ : Subgroup (Multiplicative ℤ)).map (AmalgProd.inr f₁ f₂)
  let fwd : AmalgProd f₁ f₂ →* Fx :=
    AmalgProd.lift Monoid.Coprod.inl Monoid.Coprod.inr (by ext; simp [f₁, f₂])
  let bwd : Fx →* AmalgProd f₁ f₂ := Monoid.Coprod.lift (AmalgProd.inl f₁ f₂) (AmalgProd.inr f₁ f₂)
  let eA : AmalgProd f₁ f₂ ≃* Fx :=
    { toFun := fwd, invFun := bwd, map_mul' := fwd.map_mul
      left_inv := fun z ↦ DFunLike.congr_fun (show bwd.comp fwd = MonoidHom.id _ from
        AmalgProd.hom_ext
          (by rw [MonoidHom.comp_assoc, show fwd.comp (AmalgProd.inl f₁ f₂) = Monoid.Coprod.inl
                by ext x; simp [fwd], Monoid.Coprod.lift_comp_inl]; rfl)
          (by rw [MonoidHom.comp_assoc, show fwd.comp (AmalgProd.inr f₁ f₂) = Monoid.Coprod.inr
                by ext; simp [fwd], Monoid.Coprod.lift_comp_inr]; rfl)) z
      right_inv := fun z ↦ DFunLike.congr_fun (show fwd.comp bwd = MonoidHom.id _ from
        Monoid.Coprod.hom_ext
          (MonoidHom.ext fun x ↦ by simp [fwd, bwd, Monoid.Coprod.lift_apply_inl])
          (MonoidHom.ext fun y ↦ by simp [fwd, bwd, Monoid.Coprod.lift_apply_inr])) z }
  have hmap_D : D.map eA.toMonoidHom = P_R := by
    simp only [D, P_R, Subgroup.map_sup, Subgroup.map_map]; congr 1
    ext z; simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, Subgroup.mem_zpowers_iff]
    refine ⟨fun ⟨m, hm⟩ ↦ ⟨m.toAdd, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨.ofAdd k, ?_⟩⟩
    · rw [← hm, ← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id, ofAdd_toAdd]
      simp [eA, fwd]
    · rw [← hk, ← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]; simp [eA, fwd]
  have hmap_inl : ((⊤ : Subgroup F).map (AmalgProd.inl f₁ f₂)).map eA.toMonoidHom =
      (Monoid.Coprod.inl : F →* Fx).range := by rw [Subgroup.map_map, Subgroup.map_top]; congr 1
  exact ⟨(show eA '' (D : Set _) = (P_R : Set Fx) by rw [← hmap_D]; rfl) ▸ h1.of_mulEquiv eA,
    (show eA '' ((((⊤ : Subgroup F).map (AmalgProd.inl f₁ f₂) : Subgroup _) : Set _) *
        (D : Set _)) = ((Monoid.Coprod.inl : F →* Fx).range : Set Fx) * (P_R : Set Fx) by
      change eA.toMonoidHom '' _ = _; rw [← subgroup_map_mul_image, hmap_inl, hmap_D]) ▸
      h2.of_mulEquiv eA⟩
end AmalgSupBenign

/-! ### 3. Main Theorem: Every Decidable Subgroup of `FreeGroup (Fin n)` Is Strongly Benign -/
section MainTheorem
/-- **Decidable Subgroups of Free Groups Are Strongly Benign**: every subgroup `R ≤ FreeGroup
(Fin n)` with computable membership predicate `ComputablePred (· ∈ R)` is strongly benign. -/
theorem isStronglyBenign_of_computablePred {n : ℕ} {R : Subgroup (FreeGroup (Fin n))}
    (hR : ComputablePred (· ∈ R)) : IsStronglyBenign R := by
  let F := FreeGroup (Fin n); let Fx := F ∗ Multiplicative ℤ; let Γ := Fx × scaleHNN n
  let x : Fx := Monoid.Coprod.inr (.ofAdd 1); let inlF : F →* Fx := Monoid.Coprod.inl
  let ofE : HigmanBase 1 →* scaleHNN n := HNNExtension.of
  have := isFinitelyPresented_fx n; have := isFinitelyPresented_scaleHNN n
  have := (hasSolvableWordProblem_higmanBase 1).fg; have :=
    (hasSolvableWordProblem_freeGroup_prim (Fin n)).fg
  have hWP_Γ := hasSolvableWordProblem_prod (hasSolvableWordProblem_fx n)
    (hasSolvableWordProblem_scaleHNN n)
  let C_R : Set ℕ := {k | ∃ w : List (Fin n × Bool), wordCode w = k ∧ FreeGroup.mk w ∈ R}
  have hC_R : ComputablePred (· ∈ C_R) := (ComputablePred.exists_eq_some_and
    (primrec_decodeWordCode n).to_comp (computablePred_comap (FreeGroup.computable_mk.comp .snd)
      hR fun _ ↦ Iff.rfl)).of_eq fun k ↦ ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, decodeWordCode_eq_some_iff.mp hw, h⟩,
    fun ⟨w, hw, h⟩ ↦ ⟨w, decodeWordCode_eq_some_iff.mpr hw, h⟩⟩
  let X_R : Set (Fin 1 → ℤ) := {v | ∃ k : ℕ, v 0 = (k : ℤ) ∧ k ∈ C_R}
  have hX_R_comp : ComputablePred (· ∈ X_R) := (((primrecPred_int_nonneg.comp
      (primrec_fin_eval (0 : Fin 1))).computablePred).and (computablePred_comap
      (primrec_int_toNat.comp (primrec_fin_eval (0 : Fin 1))).to_comp hC_R fun _ ↦ Iff.rfl)).of_eq
    fun v ↦ ⟨fun ⟨h0, hk⟩ ↦ ⟨(v 0).toNat, (Int.toNat_of_nonneg h0).symm, hk⟩,
      fun ⟨k, hv, hk⟩ ↦ ⟨by omega, by simpa [hv] using hk⟩⟩
  let K_R : Subgroup (scaleHNN n) := (conjSubgroup 1 X_R).map ofE
  have hK_R := (isStronglyBenign_of_computablePred_nat hC_R).map_of_injective
    (hasSolvableWordProblem_scaleHNN n) (HNNExtension.of_injective _)
    (hasDecidableMem_of_range_scaleHNN n)
  let W : Subgroup Γ := Subgroup.closure (Set.range (wordGraphGen n))
  let W_R : Subgroup Γ := W ⊓ (⊤ : Subgroup Fx).prod K_R
  have hW_R_sb := (isStronglyBenign_wordGraph n).inf hWP_Γ
    ((IsStronglyBenign.top (hasSolvableWordProblem_fx n)).prod hK_R)
    ((Group.hasDecidableMem_mul_subgroup_comm _ _).mp
      (hasDecidableMem_wordGraph_mul_top_prod n hX_R_comp))
  have hW_R_eq : W_R = Subgroup.closure (wordGraphGen n '' {w | FreeGroup.mk w ∈ R}) := by
    rw [show W_R = W ⊓ (⊤ : Subgroup Fx).prod ((conjSubgroup 1 X_R).map ofE) from rfl,
      wordGraph_inf_snd]; congr 2; ext w
    simp only [Set.mem_ofPred_eq, X_R, C_R, Matrix.cons_val_zero]
    exact ⟨fun ⟨k, hk, w', hw', h⟩ ↦
        (wordCode_injective (show wordCode w' = wordCode w by omega)) ▸ h,
      fun hwR ↦ ⟨wordCode w, rfl, w, rfl, hwR⟩⟩
  let P_R : Subgroup Fx := R.map inlF ⊔ Subgroup.zpowers x
  have hPR_fst : P_R = W_R.map (MonoidHom.fst Fx (scaleHNN n)) := by
    rw [hW_R_eq, MonoidHom.map_closure]
    let S_R := MonoidHom.fst Fx (scaleHNN n) '' (wordGraphGen n '' {w | FreeGroup.mk w ∈ R})
    have hnil1 : FreeGroup.mk ([] : List (Fin n × Bool)) = 1 := rfl
    have hx : x ∈ Subgroup.closure S_R := Subgroup.subset_closure ⟨wordGraphGen n [],
      ⟨[], by change FreeGroup.mk [] ∈ R; rw [hnil1]; exact R.one_mem, rfl⟩,
      by simp only [MonoidHom.coe_fst, wordGraphGen_def, hnil1, map_one, mul_one, x]⟩
    refine le_antisymm (sup_le (fun _ ⟨r, hr, hre⟩ ↦ hre ▸ ?_) (Subgroup.zpowers_le.mpr hx))
      ((Subgroup.closure_le _).mpr fun _ ⟨_, ⟨w, hwR, h1⟩, h2⟩ ↦ h2 ▸ h1 ▸ mul_mem
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers x)) (Subgroup.mem_sup_left ⟨_, hwR, rfl⟩))
    have hxr : x * inlF r ∈ Subgroup.closure S_R := Subgroup.subset_closure
      ⟨wordGraphGen n r.toWord, ⟨r.toWord, show FreeGroup.mk r.toWord ∈ R by
        rwa [FreeGroup.mk_toWord], rfl⟩,
      by simp only [MonoidHom.coe_fst, wordGraphGen_def, x, inlF, FreeGroup.mk_toWord]⟩
    rw [show inlF r = x⁻¹ * (x * inlF r) by group]; exact mul_mem (inv_mem hx) hxr
  obtain ⟨hPR_dec, hinlPR_dec⟩ := hasDecidableMem_PR_and_inl_mul hR
  obtain ⟨K, _, _, ι, L, hWP_K, hι, hFG_L, hinf, hL, hιr, hprod⟩ :=
    isStronglyBenign_iff_type0.mp hW_R_sb
  let f := L.subtype; have hf : Function.Injective f := Subtype.val_injective
  have hfrS : (f.range : Set K) = (L : Set K) := congrArg SetLike.coe (Subgroup.range_subtype L)
  have hL_f : Group.HasDecidableMem (f.range : Set K) := hfrS.symm ▸ hL
  let K₁ := AmalgProd f f; let inlK := AmalgProd.inl f f; let inrK := AmalgProd.inr f f
  let A_K : Subgroup K := (P_R.prod (⊤ : Subgroup (scaleHNN n))).map ι; let B_K := ι.range
  let E_bot : Subgroup Γ := (⊥ : Subgroup Fx).prod (⊤ : Subgroup (scaleHNN n))
  let L' : Subgroup K₁ := E_bot.map (inlK.comp ι) ⊔ B_K.map inrK
  let ι_Fx : Fx →* K₁ := (inlK.comp ι).comp (MonoidHom.inl Fx (scaleHNN n))
  have hAB : A_K ≤ B_K := fun _ ⟨g, _, h⟩ ↦ ⟨g, h⟩
  have hWR_le : W_R ≤ P_R.prod ⊤ := fun ⟨a, _⟩ h ↦ ⟨hPR_fst.symm ▸ ⟨_, h, rfl⟩, trivial⟩
  have hinfAB : A_K ⊓ L = B_K ⊓ L :=
    le_antisymm (inf_le_inf_right L hAB) (le_inf (hinf ▸ Subgroup.map_mono hWR_le) inf_le_right)
  have hL'_eq : L' = A_K.map inlK ⊔ B_K.map inrK := by
    have hWE : W_R ⊔ E_bot = P_R.prod ⊤ := le_antisymm
      (sup_le hWR_le fun ⟨a, _⟩ ⟨ha, _⟩ ↦ ⟨(show a = 1 from ha) ▸ P_R.one_mem, trivial⟩)
      fun ⟨a, e⟩ ⟨ha, _⟩ ↦ by
        obtain ⟨⟨a', e'⟩, hwe, ha'⟩ := hPR_fst ▸ ha; rw [MonoidHom.coe_fst] at ha'; subst ha'
        rw [show (a', e) = (a', e') * (1, e'⁻¹ * e) by simp]
        exact mul_mem (Subgroup.mem_sup_left hwe) (Subgroup.mem_sup_right ⟨rfl, trivial⟩)
    have hWR_inr : W_R.map (inlK.comp ι) ≤ B_K.map inrK := fun _ ⟨g, hg, h⟩ ↦ h ▸
      ⟨ι g, ⟨g, rfl⟩, (AmalgProd.inl_apply_eq_inr f f
        ⟨ι g, (show ι g ∈ ι.range ⊓ L from hinf.symm ▸ ⟨g, hg, rfl⟩).2⟩).symm⟩
    have hA_map : A_K.map inlK = (W_R ⊔ E_bot).map (inlK.comp ι) := by rw [hWE, Subgroup.map_map]
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
    · rw [← Subgroup.map_map]
      exact (Subgroup.map_mono (Subgroup.map_mono (hWE ▸ le_sup_right))).trans le_sup_left
    · rw [hA_map, Subgroup.map_sup]; exact sup_le (hWR_inr.trans le_sup_right) le_sup_left
  have hAK_dec : Group.HasDecidableMem (A_K : Set K) :=
    hasDecidableMem_map_of_injective hι hWP_K hιr (hPR_dec.prod_set Group.hasDecidableMem_univ)
  have hWP_K₁ := hasSolvableWordProblem_amalgProd hWP_K hWP_K hf hf hL_f hL_f
  have hA_inf : A_K ⊓ f.range = (A_K.comap f).map f := by
    rw [show f.range = L from Subgroup.range_subtype L]; ext k
    exact ⟨fun ⟨ha, hl⟩ ↦ ⟨⟨k, hl⟩, ha, rfl⟩, fun ⟨⟨_, hl⟩, ha, hk⟩ ↦ hk ▸ ⟨ha, hl⟩⟩
  have hB_inf : B_K ⊓ f.range = (A_K.comap f).map f :=
    (show B_K ⊓ f.range = A_K ⊓ f.range by
      rw [show f.range = L from Subgroup.range_subtype L, hinfAB]).trans hA_inf
  have hprod_f : Group.HasDecidableMem ((B_K : Set K) * (f.range : Set K)) := hfrS.symm ▸ hprod
  obtain ⟨hinf_inl, hL'_dec0, hBL'_dec0⟩ := amalg_sup_benign_props hWP_K hWP_K hf hf hL_f hL_f
    hAB hA_inf hB_inf hB_inf hAK_dec hιr hιr hprod_f hprod_f
  have hFG_L' : Group.FG L' := by
    have : Group.FG B_K := Group.fg_of_surjective ι.rangeRestrict_surjective
    have hfgE : Group.FG E_bot := (show E_bot = (MonoidHom.inr Fx (scaleHNN n)).range by
      ext ⟨a, e⟩; exact ⟨fun ⟨ha, _⟩ ↦ ⟨e, Prod.ext ha.symm rfl⟩,
        fun ⟨_, h⟩ ↦ ⟨(Prod.mk.inj h).1.symm, trivial⟩⟩) ▸
      Group.fg_of_surjective (MonoidHom.inr Fx (scaleHNN n)).rangeRestrict_surjective
    exact fg_sup (Group.fg_of_surjective (f := (inlK.comp ι).subgroupMap E_bot)
        fun ⟨_, ⟨x, hx, rfl⟩⟩ ↦ ⟨⟨x, hx⟩, rfl⟩)
      (Group.fg_of_surjective (f := inrK.subgroupMap B_K) fun ⟨_, ⟨x, hx, rfl⟩⟩ ↦ ⟨⟨x, hx⟩, rfl⟩)
  have hιFx_dec : Group.HasDecidableMem (ι_Fx.range : Set K₁) := (show (ι_Fx.range : Set K₁) =
      inlK '' (ι '' (((⊤ : Subgroup Fx).prod (⊥ : Subgroup (scaleHNN n)) : Subgroup Γ) : Set Γ)) by
    ext z; simp only [SetLike.mem_coe, MonoidHom.mem_range, Set.mem_image, ι_Fx]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨ι (a, 1), ⟨(a, 1), ⟨trivial, rfl⟩, rfl⟩, ha⟩,
      fun ⟨_, ⟨⟨a, e⟩, he, rfl⟩, hz⟩ ↦ ⟨a, by have he1 : e = 1 := he.2; subst he1; exact hz⟩⟩) ▸
    hasDecidableMem_map_of_injective (AmalgProd.inl_injective hf hf) hWP_K₁
      (hasDecidableMem_amalgProd_inl_range hWP_K hWP_K hf hf hL_f hL_f)
      (hasDecidableMem_map_of_injective hι hWP_K hιr (Group.hasDecidableMem_univ.prod_set
        (Group.hasDecidableMem_singleton_one_iff.mpr (hasSolvableWordProblem_scaleHNN n))))
  have hPR_sb : IsStronglyBenign P_R := by
    refine ⟨K₁, inferInstance, isFinitelyPresented_amalgProd f f, ι_Fx, L', hWP_K₁,
      ((AmalgProd.inl_injective hf hf).comp hι).comp (Prod.mk_left_injective 1), hFG_L',
      ?_, hL'_eq.symm ▸ hL'_dec0, hιFx_dec, ?_⟩
    · ext z; refine ⟨fun ⟨⟨a, ha⟩, hzL'⟩ ↦ ?_, fun ⟨a, ha, hz⟩ ↦ hz ▸ ⟨⟨a, rfl⟩, hL'_eq ▸
        Subgroup.mem_sup_left ⟨ι (a, 1), ⟨(a, 1), ⟨ha, trivial⟩, rfl⟩, rfl⟩⟩⟩
      subst ha; obtain ⟨_, ⟨⟨_, _⟩, ⟨ha', _⟩, rfl⟩, hkEq⟩ :=
        show ι_Fx a ∈ A_K.map inlK from hinf_inl ▸ ⟨⟨ι (a, 1), rfl⟩, hL'_eq ▸ hzL'⟩
      exact ⟨a, (Prod.mk.inj (hι (AmalgProd.inl_injective hf hf hkEq))).1 ▸ ha', rfl⟩
    · exact (show ((B_K.map inlK : Subgroup K₁) : Set K₁) *
          ((A_K.map inlK ⊔ B_K.map inrK : Subgroup K₁) : Set K₁) =
          (ι_Fx.range : Set K₁) * (L' : Set K₁) by
        rw [← hL'_eq]; ext z
        simp only [Set.mem_mul, SetLike.mem_coe, Subgroup.mem_map, MonoidHom.mem_range]
        exact ⟨fun ⟨_, ⟨_, ⟨⟨a, e⟩, rfl⟩, rfl⟩, d, hd, hEq⟩ ↦ hEq ▸
            ⟨ι_Fx a, ⟨a, rfl⟩, inlK (ι (1, e)) * d,
              mul_mem (Subgroup.mem_sup_left ⟨(1, e), ⟨rfl, trivial⟩, rfl⟩) hd, by
                simp only [ι_Fx, MonoidHom.comp_apply, ← mul_assoc, ← map_mul]; congr 3
                exact Prod.ext (mul_one a) (one_mul e)⟩, fun ⟨_, ⟨a, rfl⟩, d, hd, hEq⟩ ↦
            ⟨ι_Fx a, ⟨ι (a, 1), ⟨(a, 1), rfl⟩, rfl⟩, d, hd, hEq⟩⟩) ▸ hBL'_dec0
  let πF : Fx →* F := Monoid.Coprod.lift (MonoidHom.id F) 1
  have hcomap : P_R.comap inlF = R := le_antisymm (fun g hg ↦ by
      have hmg : πF (inlF g) ∈ R := (sup_le (fun _ ⟨r, hr, h⟩ ↦ h ▸ (by
          change πF (inlF r) ∈ R; rwa [Monoid.Coprod.lift_apply_inl]))
        (Subgroup.zpowers_le.mpr (by
          change πF x ∈ R; rw [Monoid.Coprod.lift_apply_inr]; exact R.one_mem)) :
          P_R ≤ R.comap πF) hg
      rwa [Monoid.Coprod.lift_apply_inl] at hmg) fun r hr ↦ Subgroup.mem_sup_left ⟨r, hr, rfl⟩
  rw [← hcomap]; exact hPR_sb.comap_of_injective
    (Function.LeftInverse.injective (g := πF) fun g ↦ Monoid.Coprod.lift_apply_inl _ _ g)
    (hasDecidableMem_coprod_inl_range (hasSolvableWordProblem_freeGroup_prim (Fin n))
      hasSolvableWordProblem_mint) hinlPR_dec
end MainTheorem
end PaperLib.ClaphamEmbedding
end
