module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Partition Classification of Subalgebras of Finite Pointwise Function Algebras

This module classifies `K`-subalgebras of the pointwise function algebra `α → K` in terms of
equivalence relations (`Setoid α`) on `α`, developing both the general Galois correspondence over
an arbitrary commutative semiring `K` and the exact anti-isomorphism over a field `K` when `α` is
finite:

1. **Setoid-to-subalgebra correspondence (`Subalgebra.ofSetoid`, `Subalgebra.ofSetoidAlgEquiv`)**:
   for any commutative semiring `K` and equivalence relation `r : Setoid α`, the subalgebra
   `Subalgebra.ofSetoid K r` consists of functions `α → K` constant on `r`-equivalence classes,
   is antitone in `r`, maps `⊥` to `⊤` and `⊤` to `⊥`, contains the indicator function of every
   `r`-class, and is canonically isomorphic as a `K`-algebra to `Quotient r → K`.
2. **Subalgebra-to-setoid correspondence and Galois connection
   (`Subalgebra.indistinguishableSetoid`, `Subalgebra.le_ofSetoid_iff`,
   `Subalgebra.galoisConnection_indistinguishableSetoid_ofSetoid`)**: every subalgebra
   `S : Subalgebra K (α → K)` determines the indistinguishability relation
   `a ≈ b ↔ ∀ f ∈ S, f a = f b`, forming a Galois connection with `Subalgebra.ofSetoid K`.
   Whenever `K` is nontrivial, `indistinguishableSetoid (ofSetoid K r) = r` and `ofSetoid K` is
   injective. For any subset `s`, `indistinguishableSetoid (Algebra.adjoin K s)` is the infimum of
   the function kernels `Setoid.ker f` (`f ∈ s`).
3. **Partition--subalgebra anti-isomorphism over a field
   (`Subalgebra.setoidOrderIsoPiSubalgebra`)**: when `K` is a field and `α` is finite, every
   subalgebra `S : Subalgebra K (α → K)` contains the indicator function of every equivalence class
   of `indistinguishableSetoid S`, yielding `ofSetoid K (indistinguishableSetoid S) = S` and an
   order isomorphism `(Setoid α)ᵒᵈ ≃o Subalgebra K (α → K)`.
4. **Finiteness, dimension, and primitive generators (`Subalgebra.finite_pi_of_field`,
   `Subalgebra.finrank_ofSetoid`, `Subalgebra.adjoin_singleton_eq_ofSetoid_ker`,
   `Subalgebra.adjoin_singleton_eq_top_iff_injective`,
   `Subalgebra.exists_mem_adjoin_singleton_eq`)**: over a field `K` and finite `α`,
   `Subalgebra K (α → K)` is finite, `Module.finrank K (ofSetoid K r) = Nat.card (Quotient r)`,
   `Algebra.adjoin K {f} = ofSetoid K (Setoid.ker f)`, `Algebra.adjoin K {f} = ⊤` if and only if
   `f` is injective, and over an infinite field every subalgebra is singly generated.
5. **Non-vacuity and sharpness witnesses**: concrete examples on `Fin 3 → ℚ` of dimensions `2` and
   `3` separating injective and non-injective generators, together with a finite-field
   counterexample on `Fin 3 → ZMod 2` demonstrating sharpness of the `[Infinite K]` hypothesis for
   primitive generators.

## Main declarations

* `Subalgebra.ofSetoid`: the `K`-subalgebra of functions `α → K` constant on `r`-equivalence
  classes.
* `Subalgebra.ofSetoidAlgEquiv`: the canonical `K`-algebra isomorphism
  `Subalgebra.ofSetoid K r ≃ₐ[K] (Quotient r → K)`.
* `Subalgebra.indistinguishableSetoid`: the equivalence relation on `α` identifying points not
  separated by a subalgebra `S : Subalgebra K (α → K)`.
* `Subalgebra.le_ofSetoid_iff`,
  `Subalgebra.galoisConnection_indistinguishableSetoid_ofSetoid`: the Galois connection between
  `indistinguishableSetoid` and `ofSetoid K`.
* `Subalgebra.indistinguishableSetoid_ofSetoid`, `Subalgebra.ofSetoid_injective`,
  `Subalgebra.injective_of_adjoin_singleton_eq_top`: left-inverse and injectivity of `ofSetoid K`
  over any nontrivial commutative semiring, plus necessity of injectivity for a primitive generator
  of `⊤`.
* `Subalgebra.indicator_indistinguishableSetoid_mem`, `Subalgebra.ofSetoid_indistinguishableSetoid`,
  `Subalgebra.setoidOrderIsoPiSubalgebra`: indicator separation and the anti-isomorphism
  `(Setoid α)ᵒᵈ ≃o Subalgebra K (α → K)` over a field for finite `α`.
* `Subalgebra.finite_pi_of_field`, `Subalgebra.finrank_ofSetoid`,
  `Subalgebra.finrank_eq_natCard_quotient_indistinguishableSetoid`: finiteness of the subalgebra
  lattice and exact dimension formula.
* `Subalgebra.indistinguishableSetoid_adjoin`,
  `Subalgebra.indistinguishableSetoid_adjoin_singleton`,
  `Subalgebra.adjoin_singleton_eq_ofSetoid_ker`,
  `Subalgebra.adjoin_singleton_eq_top_iff_injective`,
  `Subalgebra.exists_mem_adjoin_singleton_eq`: kernel characterization of singly generated
  subalgebras and existence of primitive generators over infinite fields.
* `Subalgebra.adjoin_singleton_finThree_rat_eq_top`,
  `Subalgebra.finrank_ofSetoid_bot_finThree_rat`,
  `Subalgebra.adjoin_singleton_finThree_rat_ne_top_and_ne_bot`,
  `Subalgebra.finrank_ofSetoid_ker_finThree_rat`,
  `Subalgebra.not_exists_adjoin_singleton_eq_top_zmodTwo`: non-vacuity and sharpness witnesses.
-/

@[expose] public section

namespace Subalgebra

/-! ### Setoid-to-subalgebra map and quotient isomorphism -/

section CommSemiring

variable (K : Type*) [CommSemiring K] {α : Type*}

/-- The `K`-subalgebra of `α → K` consisting of functions that are constant on every equivalence
class of the setoid `r`. -/
def ofSetoid (r : Setoid α) : Subalgebra K (α → K) where
  carrier := {f : α → K | ∀ a b, r a b → f a = f b}
  mul_mem' hf hg a b hab := by
    simp only [Pi.mul_apply]
    rw [hf a b hab, hg a b hab]
  one_mem' _ _ _ := rfl
  add_mem' hf hg a b hab := by
    simp only [Pi.add_apply]
    rw [hf a b hab, hg a b hab]
  zero_mem' _ _ _ := rfl
  algebraMap_mem' _ _ _ _ := rfl

/-- Definitional carrier characterization of `Subalgebra.ofSetoid`. -/
theorem ofSetoid_def (r : Setoid α) :
    (ofSetoid K r : Set (α → K)) = {f : α → K | ∀ a b, r a b → f a = f b} :=
  rfl

@[simp, grind =]
theorem mem_ofSetoid_iff {r : Setoid α} {f : α → K} :
    f ∈ ofSetoid K r ↔ ∀ a b, r a b → f a = f b :=
  Iff.rfl

/-- `Subalgebra.ofSetoid K` is antitone: coarser equivalence relations yield smaller subalgebras. -/
theorem ofSetoid_antitone : Antitone (ofSetoid K (α := α)) :=
  fun _ _ hle _ hf a b hab ↦ hf a b (hle hab)

@[simp]
theorem ofSetoid_bot : ofSetoid K (⊥ : Setoid α) = ⊤ := by
  ext f
  simp only [mem_ofSetoid_iff, Setoid.bot_def, Algebra.mem_top, iff_true]
  rintro a _ rfl
  rfl

@[simp]
theorem ofSetoid_top : ofSetoid K (⊤ : Setoid α) = ⊥ := by
  ext f
  simp only [mem_ofSetoid_iff, Setoid.top_def, Pi.top_apply, Prop.top_eq_true, forall_true_left,
    Algebra.mem_bot, Set.mem_range]
  constructor
  · intro hf
    rcases isEmpty_or_nonempty α with hα | hα
    · exact ⟨0, funext fun a ↦ isEmptyElim a⟩
    · obtain ⟨a₀⟩ := hα
      exact ⟨f a₀, funext fun a ↦ (hf a a₀).symm⟩
  · rintro ⟨c, rfl⟩ a b
    rfl

/-- The indicator function of any `r`-equivalence class belongs to `Subalgebra.ofSetoid K r`. -/
theorem indicator_mem_ofSetoid (r : Setoid α) (a : α) :
    Set.indicator {x : α | r a x} (fun _ ↦ (1 : K)) ∈ ofSetoid K r := by
  intro x y hxy
  classical
  simp only [Set.indicator, Set.mem_ofPred_eq]
  have hiff : r a x ↔ r a y := ⟨fun hax ↦ r.trans' hax hxy, fun hay ↦ r.trans' hay (r.symm' hxy)⟩
  simp [hiff]

/-- The canonical `K`-algebra isomorphism identifying `Subalgebra.ofSetoid K r` with the function
algebra `Quotient r → K`. -/
def ofSetoidAlgEquiv (r : Setoid α) : ofSetoid K r ≃ₐ[K] (Quotient r → K) where
  toFun f := Quotient.lift f.val fun a b hab ↦ (mem_ofSetoid_iff K).mp f.property a b hab
  invFun g := ⟨fun a ↦ g (Quotient.mk r a), fun _ _ hab ↦ congrArg g (Quotient.sound hab)⟩
  left_inv _ := Subtype.ext <| funext fun _ ↦ rfl
  right_inv _ := funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
  map_mul' _ _ := funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
  map_add' _ _ := funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
  map_smul' _ _ := funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

/-- Definitional formula for the forward map of `Subalgebra.ofSetoidAlgEquiv`. -/
theorem ofSetoidAlgEquiv_def (r : Setoid α) (f : ofSetoid K r) :
    ofSetoidAlgEquiv K r f =
      Quotient.lift f.val (fun a b hab ↦ (mem_ofSetoid_iff K).mp f.property a b hab) :=
  rfl

@[simp]
theorem ofSetoidAlgEquiv_apply_mk (r : Setoid α) (f : ofSetoid K r) (a : α) :
    ofSetoidAlgEquiv K r f (Quotient.mk r a) = f.val a :=
  rfl

@[simp]
theorem ofSetoidAlgEquiv_symm_apply (r : Setoid α) (g : Quotient r → K) (a : α) :
    ((ofSetoidAlgEquiv K r).symm g : α → K) a = g (Quotient.mk r a) :=
  rfl

/-! ### Indistinguishability setoid and Galois connection -/

variable {K}

/-- The equivalence relation on `α` identifying two elements whenever every function in the
subalgebra `S : Subalgebra K (α → K)` takes the same value on both. -/
def indistinguishableSetoid (S : Subalgebra K (α → K)) : Setoid α where
  r a b := ∀ f ∈ S, f a = f b
  iseqv :=
    ⟨fun _ _ _ ↦ rfl,
     fun h f hf ↦ (h f hf).symm,
     fun h₁ h₂ f hf ↦ (h₁ f hf).trans (h₂ f hf)⟩

/-- Definitional relation characterization of `Subalgebra.indistinguishableSetoid`. -/
theorem indistinguishableSetoid_def (S : Subalgebra K (α → K)) :
    ⇑(indistinguishableSetoid S) = fun a b ↦ ∀ f ∈ S, f a = f b :=
  rfl

@[simp]
theorem indistinguishableSetoid_iff {S : Subalgebra K (α → K)} {a b : α} :
    indistinguishableSetoid S a b ↔ ∀ f ∈ S, f a = f b :=
  Iff.rfl

private lemma exists_mem_ne_of_not_indistinguishable {S : Subalgebra K (α → K)} {a b : α}
    (h : ¬ indistinguishableSetoid S a b) : ∃ f ∈ S, f a ≠ f b := by
  rw [indistinguishableSetoid_iff] at h
  push Not at h
  exact h

/-- `Subalgebra.indistinguishableSetoid` is antitone: larger subalgebras separate more points. -/
theorem indistinguishableSetoid_antitone :
    Antitone (indistinguishableSetoid (K := K) (α := α)) :=
  fun _ _ hle _ _ hab f hf ↦ hab f (hle hf)

@[simp]
theorem indistinguishableSetoid_bot :
    indistinguishableSetoid (⊥ : Subalgebra K (α → K)) = ⊤ := by
  ext a b
  simp only [indistinguishableSetoid_iff, Algebra.mem_bot, Set.mem_range, Setoid.top_def,
    Pi.top_apply, Prop.top_eq_true, iff_true]
  rintro _ ⟨_, rfl⟩
  rfl

/-- Galois adjunction between `Subalgebra.ofSetoid` and `Subalgebra.indistinguishableSetoid`: a
subalgebra `S` is contained in `ofSetoid K r` if and only if `r` refines
`indistinguishableSetoid S`. -/
theorem le_ofSetoid_iff {S : Subalgebra K (α → K)} {r : Setoid α} :
    S ≤ ofSetoid K r ↔ r ≤ indistinguishableSetoid S :=
  ⟨fun h _ _ hab _ hf ↦ h hf _ _ hab, fun h _ hf _ _ hab ↦ h hab _ hf⟩

/-- The Galois connection between `Subalgebra.indistinguishableSetoid` (into `(Setoid α)ᵒᵈ`) and
`Subalgebra.ofSetoid K` (from `(Setoid α)ᵒᵈ`). -/
theorem galoisConnection_indistinguishableSetoid_ofSetoid :
    GaloisConnection
      (OrderDual.toDual ∘ indistinguishableSetoid (K := K) (α := α))
      (ofSetoid K ∘ OrderDual.ofDual) :=
  fun _ _ ↦ le_ofSetoid_iff.symm

/-- Every subalgebra `S` of `α → K` is contained in `ofSetoid K (indistinguishableSetoid S)`. -/
theorem le_ofSetoid_indistinguishableSetoid (S : Subalgebra K (α → K)) :
    S ≤ ofSetoid K (indistinguishableSetoid S) :=
  le_ofSetoid_iff.mpr le_rfl

/-- The indistinguishability relation of the subalgebra generated by a set `s` of functions is the
infimum of the kernels of the functions in `s`. -/
theorem indistinguishableSetoid_adjoin (s : Set (α → K)) :
    indistinguishableSetoid (Algebra.adjoin K s) = ⨅ f ∈ s, Setoid.ker f := by
  apply le_antisymm
  · refine le_iInf fun f ↦ le_iInf fun hf a b hab ↦ ?_
    exact hab f (Algebra.subset_adjoin hf)
  · rw [← le_ofSetoid_iff, Algebra.adjoin_le_iff]
    intro f hf a b hab
    have hker : (⨅ g ∈ s, Setoid.ker g) ≤ Setoid.ker f := biInf_le _ hf
    exact hker hab

@[simp]
theorem indistinguishableSetoid_adjoin_singleton (f : α → K) :
    indistinguishableSetoid (Algebra.adjoin K ({f} : Set (α → K))) = Setoid.ker f := by
  rw [indistinguishableSetoid_adjoin, iInf_singleton]

end CommSemiring

section NontrivialCommSemiring

variable {K α : Type*} [CommSemiring K] [Nontrivial K]

@[simp]
theorem indistinguishableSetoid_ofSetoid (r : Setoid α) :
    indistinguishableSetoid (ofSetoid K r) = r := by
  apply le_antisymm
  · intro a b hab
    have hind := hab _ (indicator_mem_ofSetoid K r a)
    classical
    simp only [Set.indicator, Set.mem_ofPred_eq, r.refl' a, ↓reduceIte] at hind
    by_contra hnab
    simp only [hnab, ↓reduceIte] at hind
    exact one_ne_zero hind
  · exact le_ofSetoid_iff.mp le_rfl

@[simp]
theorem indistinguishableSetoid_top :
    indistinguishableSetoid (⊤ : Subalgebra K (α → K)) = ⊥ := by
  rw [← ofSetoid_bot K, indistinguishableSetoid_ofSetoid]

/-- Over a nontrivial commutative semiring, `Subalgebra.ofSetoid K` is injective on `Setoid α`. -/
theorem ofSetoid_injective : Function.Injective (ofSetoid K (α := α)) :=
  Function.LeftInverse.injective (indistinguishableSetoid_ofSetoid (K := K) (α := α))

/-- Over any nontrivial commutative semiring `K`, if a single function `f : α → K` generates
`⊤ : Subalgebra K (α → K)`, then `f` is injective. -/
theorem injective_of_adjoin_singleton_eq_top {f : α → K}
    (hf : Algebra.adjoin K ({f} : Set (α → K)) = ⊤) : Function.Injective f := by
  rw [← Setoid.ker_eq_bot_iff, ← indistinguishableSetoid_adjoin_singleton (K := K) f, hf,
    indistinguishableSetoid_top]

end NontrivialCommSemiring

/-! ### Anti-isomorphism over a field on a finite domain -/

section FieldFinite

variable {K α : Type*} [Field K] [Finite α]

/-- Over a field `K` and finite domain `α`, every subalgebra `S` of `α → K` contains the indicator
function of each equivalence class of `indistinguishableSetoid S`. -/
theorem indicator_indistinguishableSetoid_mem (S : Subalgebra K (α → K)) (a : α) :
    Set.indicator {x : α | indistinguishableSetoid S a x} (fun _ ↦ (1 : K)) ∈ S := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let B : Finset α := Finset.univ.filter fun b ↦ ¬ indistinguishableSetoid S a b
  let g : α → α → K := fun b ↦
    if hb : ¬ indistinguishableSetoid S a b then
      let f := (exists_mem_ne_of_not_indistinguishable hb).choose
      (f a - f b)⁻¹ • (f - algebraMap K (α → K) (f b))
    else 1
  have hg_mem : ∀ b ∈ B, g b ∈ S := by
    intro b hb
    have hnb : ¬ indistinguishableSetoid S a b := (Finset.mem_filter.mp hb).2
    simp only [g, dite_eq_left hnb]
    have hf : (exists_mem_ne_of_not_indistinguishable hnb).choose ∈ S :=
      (exists_mem_ne_of_not_indistinguishable hnb).choose_spec.1
    exact S.smul_mem (S.sub_mem hf (S.algebraMap_mem _)) _
  have hprod_mem : (∏ b ∈ B, g b) ∈ S := S.prod_mem hg_mem
  have hprod_eq :
      (∏ b ∈ B, g b) = Set.indicator {x : α | indistinguishableSetoid S a x} (fun _ ↦ (1 : K)) := by
    funext x
    rw [Finset.prod_apply]
    by_cases hax : indistinguishableSetoid S a x
    · rw [Set.indicator_of_mem (Set.mem_ofPred_eq.mpr hax)]
      apply Finset.prod_eq_one
      intro b hb
      have hnb : ¬ indistinguishableSetoid S a b := (Finset.mem_filter.mp hb).2
      simp only [g, dite_eq_left hnb]
      set f := (exists_mem_ne_of_not_indistinguishable hnb).choose
      have hf_mem : f ∈ S := (exists_mem_ne_of_not_indistinguishable hnb).choose_spec.1
      have hf_ne : f a ≠ f b := (exists_mem_ne_of_not_indistinguishable hnb).choose_spec.2
      have hfx : f x = f a := (hax f hf_mem).symm
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, smul_eq_mul, hfx]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hf_ne)
    · rw [Set.indicator_of_notMem (by rwa [Set.mem_ofPred_eq])]
      have hxB : x ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hax⟩
      apply Finset.prod_eq_zero hxB
      simp only [g, dite_eq_left hax, Pi.smul_apply, Pi.sub_apply, Pi.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, sub_self, smul_zero]
  rwa [← hprod_eq]

@[simp]
theorem ofSetoid_indistinguishableSetoid (S : Subalgebra K (α → K)) :
    ofSetoid K (indistinguishableSetoid S) = S := by
  apply le_antisymm _ (le_ofSetoid_indistinguishableSetoid S)
  intro f hf
  classical
  let r := indistinguishableSetoid S
  let _ : Fintype (Quotient r) := Fintype.ofFinite (Quotient r)
  have hsum_mem :
      (∑ q : Quotient r,
        f q.out • Set.indicator {x : α | r q.out x} (fun _ ↦ (1 : K))) ∈ S :=
    S.sum_mem fun q _ ↦ S.smul_mem (indicator_indistinguishableSetoid_mem S q.out) _
  have hsum_eq :
      (∑ q : Quotient r,
        f q.out • Set.indicator {x : α | r q.out x} (fun _ ↦ (1 : K))) = f := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single (Quotient.mk r x)]
    · have hrel : r (Quotient.mk r x).out x := Quotient.mk_out x
      have hmem : x ∈ {y : α | r (Quotient.mk r x).out y} := Set.mem_ofPred_eq.mpr hrel
      simp only [Pi.smul_apply, Set.indicator_of_mem hmem, smul_eq_mul, mul_one]
      exact hf _ _ hrel
    · intro q _ hq
      have hnr : x ∉ {y : α | r q.out y} := by
        rw [Set.mem_ofPred_eq]
        intro hrel
        apply hq
        rw [← Quotient.out_eq q]
        exact Quotient.sound hrel
      simp only [Pi.smul_apply, Set.indicator_of_notMem hnr, smul_zero]
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  rwa [← hsum_eq]

/-- Over a field `K` and finite domain `α`, `Subalgebra.indistinguishableSetoid` is injective. -/
theorem indistinguishableSetoid_injective :
    Function.Injective (indistinguishableSetoid (K := K) (α := α)) :=
  Function.LeftInverse.injective (ofSetoid_indistinguishableSetoid (K := K) (α := α))

variable (K α)

/-- Over a field `K` and finite domain `α`, the complete lattice of `K`-subalgebras of `α → K` is
order-isomorphic to the order dual `(Setoid α)ᵒᵈ` of equivalence relations on `α`. -/
def setoidOrderIsoPiSubalgebra : (Setoid α)ᵒᵈ ≃o Subalgebra K (α → K) where
  toFun r := ofSetoid K (OrderDual.ofDual r)
  invFun S := OrderDual.toDual (indistinguishableSetoid S)
  left_inv r := by
    dsimp only
    rw [indistinguishableSetoid_ofSetoid, OrderDual.toDual_ofDual]
  right_inv S := by
    dsimp only
    rw [OrderDual.ofDual_toDual, ofSetoid_indistinguishableSetoid]
  map_rel_iff' := by
    intro r₁ r₂
    simp only [Equiv.coe_fn_mk, le_ofSetoid_iff, indistinguishableSetoid_ofSetoid]
    rfl

@[simp]
theorem setoidOrderIsoPiSubalgebra_apply (r : (Setoid α)ᵒᵈ) :
    setoidOrderIsoPiSubalgebra K α r = ofSetoid K (OrderDual.ofDual r) :=
  rfl

@[simp]
theorem setoidOrderIsoPiSubalgebra_symm_apply (S : Subalgebra K (α → K)) :
    (setoidOrderIsoPiSubalgebra K α).symm S = OrderDual.toDual (indistinguishableSetoid S) :=
  rfl

/-! ### Finiteness, dimension, and primitive generators -/

/-- Over a field `K` and finite domain `α`, the set of all `K`-subalgebras of `α → K` is finite. -/
theorem finite_pi_of_field : Finite (Subalgebra K (α → K)) := by
  have hrel : Finite (α → α → Prop) := inferInstance
  have hsetoid : Finite (Setoid α) :=
    Finite.of_injective (fun r : Setoid α ↦ (r : α → α → Prop))
      fun _ _ h ↦ Setoid.eq_iff_rel_eq.mpr h
  have hdual : Finite (Setoid α)ᵒᵈ := Finite.of_equiv (Setoid α) OrderDual.toDual
  exact Finite.of_equiv (Setoid α)ᵒᵈ (setoidOrderIsoPiSubalgebra K α).toEquiv

variable {α}

/-- Over a field `K` and finite domain `α`, the `K`-dimension of `Subalgebra.ofSetoid K r` equals
the number of equivalence classes of `r`. -/
theorem finrank_ofSetoid (r : Setoid α) :
    Module.finrank K (ofSetoid K r) = Nat.card (Quotient r) := by
  let _ : Fintype (Quotient r) := Fintype.ofFinite (Quotient r)
  rw [(ofSetoidAlgEquiv K r).toLinearEquiv.finrank_eq, Module.finrank_pi,
    Nat.card_eq_fintype_card]

variable {K}

/-- Over a field `K` and finite domain `α`, the `K`-dimension of any subalgebra
`S : Subalgebra K (α → K)` equals the number of equivalence classes of
`indistinguishableSetoid S`. -/
theorem finrank_eq_natCard_quotient_indistinguishableSetoid (S : Subalgebra K (α → K)) :
    Module.finrank K S = Nat.card (Quotient (indistinguishableSetoid S)) := by
  conv_lhs => rw [← ofSetoid_indistinguishableSetoid S]
  exact finrank_ofSetoid K (indistinguishableSetoid S)

/-- Over a field `K` and finite domain `α`, the subalgebra generated by a single function
`f : α → K` equals `Subalgebra.ofSetoid K (Setoid.ker f)`. -/
theorem adjoin_singleton_eq_ofSetoid_ker (f : α → K) :
    Algebra.adjoin K ({f} : Set (α → K)) = ofSetoid K (Setoid.ker f) := by
  rw [← indistinguishableSetoid_adjoin_singleton f, ofSetoid_indistinguishableSetoid]

/-- Over a field `K` and finite domain `α`, a single function `f : α → K` generates the full
function algebra `α → K` as a `K`-algebra if and only if `f` is injective. -/
theorem adjoin_singleton_eq_top_iff_injective {f : α → K} :
    Algebra.adjoin K ({f} : Set (α → K)) = ⊤ ↔ Function.Injective f := by
  rw [adjoin_singleton_eq_ofSetoid_ker, ← ofSetoid_bot K, ofSetoid_injective.eq_iff,
    Setoid.ker_eq_bot_iff]

/-- Over an infinite field `K` and finite domain `α`, every `K`-subalgebra of `α → K` is generated
by a single element. -/
theorem exists_mem_adjoin_singleton_eq [Infinite K] (S : Subalgebra K (α → K)) :
    ∃ f ∈ S, Algebra.adjoin K ({f} : Set (α → K)) = S := by
  let r := indistinguishableSetoid S
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient r)
  let g : Quotient r → K := fun q ↦ Infinite.natEmbedding K (e q : ℕ)
  have hg_inj : Function.Injective g :=
    (Infinite.natEmbedding K).injective.comp (Fin.val_injective.comp e.injective)
  let f : α → K := fun a ↦ g (Quotient.mk r a)
  have hker : Setoid.ker f = r := by
    ext a b
    simp only [Setoid.ker_def, f]
    rw [hg_inj.eq_iff, Quotient.eq]
  have hf_mem : f ∈ S := by
    rw [← ofSetoid_indistinguishableSetoid S]
    intro a b hab
    exact congrArg g (Quotient.sound hab)
  refine ⟨f, hf_mem, ?_⟩
  rw [adjoin_singleton_eq_ofSetoid_ker, hker, ofSetoid_indistinguishableSetoid]

end FieldFinite

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- On `Fin 3 → ℚ`, the injective function `![0, 1, 2]` generates the entire algebra `⊤`. -/
theorem adjoin_singleton_finThree_rat_eq_top :
    Algebra.adjoin ℚ ({![(0 : ℚ), 1, 2]} : Set (Fin 3 → ℚ)) = ⊤ := by
  rw [adjoin_singleton_eq_top_iff_injective]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- On `Fin 3 → ℚ`, the subalgebra `ofSetoid ℚ ⊥` (i.e., `⊤`) has dimension `3`. -/
theorem finrank_ofSetoid_bot_finThree_rat :
    Module.finrank ℚ (ofSetoid ℚ (⊥ : Setoid (Fin 3))) = 3 := by
  rw [finrank_ofSetoid, Nat.card_congr Setoid.quotientBotEquiv, Nat.card_fin]

/-- On `Fin 3 → ℚ`, the non-injective, non-constant function `![0, 0, 1]` generates a proper
nontrivial subalgebra (neither `⊤` nor `⊥`). -/
theorem adjoin_singleton_finThree_rat_ne_top_and_ne_bot :
    Algebra.adjoin ℚ ({![(0 : ℚ), 0, 1]} : Set (Fin 3 → ℚ)) ≠ ⊤ ∧
      Algebra.adjoin ℚ ({![(0 : ℚ), 0, 1]} : Set (Fin 3 → ℚ)) ≠ ⊥ := by
  refine ⟨?_, ?_⟩
  · rw [ne_eq, adjoin_singleton_eq_top_iff_injective]
    intro hinj
    have h01 : (0 : Fin 3) = 1 := hinj (by simp)
    exact absurd h01 (by decide)
  · intro hbot
    have hmem : (![(0 : ℚ), 0, 1] : Fin 3 → ℚ) ∈ (⊥ : Subalgebra ℚ (Fin 3 → ℚ)) :=
      hbot ▸ Algebra.self_mem_adjoin_singleton ℚ _
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hmem
    have h0 : c = 0 := by simpa using congrFun hc 0
    have h2 : c = 1 := by simpa using congrFun hc 2
    exact absurd (h0.symm.trans h2) (by norm_num)

/-- On `Fin 3 → ℚ`, the subalgebra `ofSetoid ℚ (Setoid.ker ![0, 0, 1])` has dimension `2`. -/
theorem finrank_ofSetoid_ker_finThree_rat :
    Module.finrank ℚ (ofSetoid ℚ (Setoid.ker ![(0 : ℚ), 0, 1])) = 2 := by
  rw [finrank_ofSetoid]
  let f : Fin 3 → ℚ := ![0, 0, 1]
  let e : Quotient (Setoid.ker f) ≃ Fin 2 :=
    { toFun := Quotient.lift (fun i : Fin 3 ↦ if i = 2 then (1 : Fin 2) else 0) (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [f])
      invFun := fun k ↦ if k = 0 then Quotient.mk _ 0 else Quotient.mk _ 2
      left_inv := fun q ↦ Quotient.inductionOn q fun i ↦ by
        fin_cases i
        · rfl
        · exact Quotient.sound (by simp [f])
        · rfl
      right_inv := fun k ↦ by
        fin_cases k <;> rfl }
  rw [Nat.card_congr e, Nat.card_fin]

/-- Sharpness of `[Infinite K]` for primitive generators: over the finite field `ZMod 2`, no
single function generates `⊤ : Subalgebra (ZMod 2) (Fin 3 → ZMod 2)`. -/
theorem not_exists_adjoin_singleton_eq_top_zmodTwo :
    ¬ ∃ f : Fin 3 → ZMod 2, Algebra.adjoin (ZMod 2) ({f} : Set (Fin 3 → ZMod 2)) = ⊤ := by
  rintro ⟨f, hf⟩
  have hinj : Function.Injective f := injective_of_adjoin_singleton_eq_top hf
  have hle : Fintype.card (Fin 3) ≤ Fintype.card (ZMod 2) := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, ZMod.card] at hle
  omega

end Witnesses

end Subalgebra
