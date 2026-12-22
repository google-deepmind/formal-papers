module

public import PaperLib.Algebra.Band.Defs
public import PaperLib.Algebra.Band.FormalSum

import Mathlib.Algebra.BigOperators.Fin

/-!
# Null Ideals, Band Morphisms, and Band Equivalences

This module establishes the ideal-theoretic reformulation of band null sets via
`PointedFormalSum`, together with the morphism (`BandHom`, `→ᵇ`) and isomorphism (`BandEquiv`,
`≃ᵇ`) API for `Band` and `Band.IsIdyll`:

1. **Null ideals (`Band.nullIdeal`, `Band.ofNullIdeal`)**: equivalence between the multiset
   formulation `Band.nullSet` (`Band.Defs`) and ideals `I : Ideal (PointedFormalSum B)` admitting
   unique additive inverses `PointedFormalSum.of a + PointedFormalSum.of b ∈ I`.
2. **Idyll and nontriviality characterizations**: `Band.isIdyll_iff`, `Band.IsIdyll.nontrivial`,
   and characterization of `Nontrivial B` via `{1} ∉ Band.nullSet` (`1 ∉ Band.nullIdeal B`).
3. **Band morphisms (`BandHom`, `B →ᵇ C`)**: pointed multiplicative homomorphisms preserving
   `Band.nullSet`, automatically preserving `Band.addInv` and `Band.eps`, inducing `unitsMap`,
   and reflecting zeros out of idylls (`BandHom.map_eq_zero_iff`).
4. **Null reflection and band isomorphisms (`BandHom.ReflectsNull`, `BandEquiv`, `B ≃ᵇ C`)**:
   equivalence between two-sided invertibility and bijectivity plus null reflection
   (`BandHom.exists_inv_iff_bijective_and_reflectsNull`, `BandEquiv.ofBijectiveReflects`), mutual
   inverse constructor `BandEquiv.ofBandHom`, and transport of `Band.IsIdyll` along `≃ᵇ`.

## Main declarations

- `Band.filter_ne_zero_mem_nullSet`, `Band.nullIdeal`, `Band.mem_nullIdeal_iff`,
  `Band.multiset_sum_map_of_mem_nullIdeal_iff`, `Band.sum_of_mem_nullIdeal_iff`,
  `Band.ofNullIdeal`, `Band.nullIdeal_ofNullIdeal`: null-ideal correspondence.
- `Band.IsIdyll.nontrivial`, `Band.isIdyll_iff`, `Band.nontrivial_iff_one_notMem_nullSet`,
  `Band.nontrivial_iff_one_notMem_nullIdeal`: idyll and nontriviality characterizations.
- `BandHom`, `BandHom.map_nullSet`, `BandHom.map_null`, `BandHom.map_isNullFamily`,
  `BandHom.ofNullIdeal`, `BandHom.map_addInv`, `BandHom.map_eps`, `BandHom.id`, `BandHom.comp`,
  `BandHom.unitsMap`, `BandHom.ReflectsNull`, `BandHom.reflectsNull_iff_forall_fin`,
  `BandHom.map_eq_zero_iff`, `BandHom.exists_inv_iff_bijective_and_reflectsNull`.
- `BandEquiv`, `BandEquiv.toBandHom`, `BandEquiv.refl`, `BandEquiv.symm`, `BandEquiv.trans`,
  `BandEquiv.unitsEquiv`, `BandEquiv.ofBandHom`, `BandEquiv.ofBijectiveReflects`,
  `BandEquiv.ofNullSet`, `BandEquiv.ofNullIdeal`, `BandEquiv.isIdyll`.

## References

* Toshiro Hiranouchi, *Krasner Completions of Filtered Bands*, arXiv:2609.00820 (2026) (source
  licensed under CC BY 4.0).
-/

universe u v w

namespace Band

section NullIdeal

private theorem replicate_zero_add_mem_nullSet {B : Type u} [Band B] (n : ℕ) (s : Multiset B) :
    Multiset.replicate n (0 : B) + s ∈ Band.nullSet ↔ s ∈ Band.nullSet := by
  induction n with
  | zero => simp
  | succ n ih => rw [Multiset.replicate_succ, Multiset.cons_add, zero_cons_mem_nullSet, ih]

/-- Filtering out zero entries from a multiset preserves membership in `Band.nullSet`. -/
public theorem filter_ne_zero_mem_nullSet {B : Type u} [Band B] (m : Multiset B)
    [DecidablePred (· ≠ (0 : B))] :
    m.filter (· ≠ 0) ∈ Band.nullSet ↔ m ∈ Band.nullSet := by
  classical
  have hdecomp : Multiset.replicate (m.count 0) (0 : B) + m.filter (· ≠ 0) = m := by
    apply Multiset.ext.mpr
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · simp [hx, Multiset.mem_replicate]
  have h := replicate_zero_add_mem_nullSet (m.count 0) (m.filter (· ≠ 0))
  rw [hdecomp] at h
  exact h.symm

private lemma mul_left_of_mem_nullSet {B : Type u} [Band B] (a : B) {s : PointedFormalSum B}
    (hs : s.toMultiset ∈ Band.nullSet) :
    (PointedFormalSum.of a * s).toMultiset ∈ Band.nullSet := by
  classical
  rw [PointedFormalSum.toMultiset_mul_left_of, filter_ne_zero_mem_nullSet]
  exact Band.mul_mem_nullSet a s.toMultiset hs

private lemma smul_mem_nullSet_of_ideal {B : Type u} [Band B] (r s : PointedFormalSum B)
    (hs : s.toMultiset ∈ Band.nullSet) : (r * s).toMultiset ∈ Band.nullSet := by
  induction r using PointedFormalSum.induction_on with
  | zero => simp
  | of_ne a _ => exact mul_left_of_mem_nullSet a hs
  | add r₁ r₂ h₁ h₂ =>
      rw [add_mul, PointedFormalSum.toMultiset_add]
      exact Band.add_mem_nullSet _ _ h₁ h₂

/-- The null ideal of a band `B` inside the formal-sum semiring `PointedFormalSum B`. -/
@[expose] public noncomputable def nullIdeal (B : Type u) [Band B] :
    Ideal (PointedFormalSum B) where
  carrier := {s : PointedFormalSum B | s.toMultiset ∈ Band.nullSet}
  zero_mem' := by simp
  add_mem' := fun {s t} hs ht ↦ by
    change (s + t).toMultiset ∈ Band.nullSet
    rw [PointedFormalSum.toMultiset_add]
    exact Band.add_mem_nullSet _ _ hs ht
  smul_mem' := fun r s hs ↦ by exact smul_mem_nullSet_of_ideal r s hs

/-- Membership in `Band.nullIdeal B` is equivalent to multiset nullity of `s.toMultiset`. -/
@[simp, grind =]
public theorem mem_nullIdeal_iff {B : Type u} [Band B] {s : PointedFormalSum B} :
    s ∈ nullIdeal B ↔ s.toMultiset ∈ Band.nullSet :=
  Iff.rfl

/-- Evaluating a multiset inside `PointedFormalSum B` lies in `Band.nullIdeal B` iff the
multiset belongs to `Band.nullSet`. -/
public theorem multiset_sum_map_of_mem_nullIdeal_iff {B : Type u} [Band B] (m : Multiset B) :
    (m.map PointedFormalSum.of).sum ∈ nullIdeal B ↔ m ∈ Band.nullSet := by
  classical
  rw [mem_nullIdeal_iff, PointedFormalSum.toMultiset_sum_map_of_eq_filter,
    filter_ne_zero_mem_nullSet]

/-- A finite formal sum `∑ i ∈ s, PointedFormalSum.of (f i)` belongs to `Band.nullIdeal B` iff
`f` is a null family on `s`. -/
public theorem sum_of_mem_nullIdeal_iff {B : Type u} [Band B] {ι : Type*}
    (s : Finset ι) (f : ι → B) :
    (∑ i ∈ s, PointedFormalSum.of (f i)) ∈ nullIdeal B ↔ IsNullFamily s f := by
  rw [Finset.sum_eq_multiset_sum, isNullFamily_def]
  have hmap : s.val.map (fun i ↦ PointedFormalSum.of (f i)) =
      (s.val.map f).map PointedFormalSum.of := (Multiset.map_map PointedFormalSum.of f s.val).symm
  rw [hmap, multiset_sum_map_of_mem_nullIdeal_iff]

private lemma sum_map_of_map_mul {B : Type u} [CommMonoidWithZero B] (a : B) (s : Multiset B) :
    ((s.map (a * ·)).map PointedFormalSum.of).sum =
      PointedFormalSum.of a * (s.map PointedFormalSum.of).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons,
        Multiset.sum_cons, mul_add, PointedFormalSum.of_mul]

/-- Construct a `Band B` structure on a `CommMonoidWithZero B` from a null ideal
`I : Ideal (PointedFormalSum B)` satisfying unique additive inverses `of a + of b ∈ I`. -/
@[expose, instance_reducible]
public noncomputable def ofNullIdeal {B : Type u} [CommMonoidWithZero B]
    (I : Ideal (PointedFormalSum B))
    (hadd : ∀ a : B, ∃! b : B, PointedFormalSum.of a + PointedFormalSum.of b ∈ I) : Band B where
  nullSet := {m : Multiset B | (m.map PointedFormalSum.of).sum ∈ I}
  zero_mem_nullSet := by simp
  zero_cons_mem_nullSet s := by simp
  add_mem_nullSet s t hs ht := by
    change ((s + t).map PointedFormalSum.of).sum ∈ I
    rw [Multiset.map_add, Multiset.sum_add]
    exact I.add_mem hs ht
  mul_mem_nullSet a s hs := by
    change ((s.map (a * ·)).map PointedFormalSum.of).sum ∈ I
    have hmul := sum_map_of_map_mul a s
    rw [hmul]
    exact I.mul_mem_left _ hs
  existsUnique_add_mem_nullSet a := by
    simpa [Multiset.insert_eq_cons] using hadd a

/-- Null-set characterization of `Band.ofNullIdeal`. -/
public theorem mem_nullSet_ofNullIdeal_iff {B : Type u} [CommMonoidWithZero B]
    (I : Ideal (PointedFormalSum B))
    (hadd : ∀ a : B, ∃! b : B, PointedFormalSum.of a + PointedFormalSum.of b ∈ I)
    {m : Multiset B} :
    m ∈ (@Band.nullSet B (ofNullIdeal I hadd)) ↔ (m.map PointedFormalSum.of).sum ∈ I :=
  Iff.rfl

/-- Recovering the null ideal of `Band.ofNullIdeal I hadd` returns `I`. -/
@[simp]
public theorem nullIdeal_ofNullIdeal {B : Type u} [CommMonoidWithZero B]
    (I : Ideal (PointedFormalSum B))
    (hadd : ∀ a : B, ∃! b : B, PointedFormalSum.of a + PointedFormalSum.of b ∈ I) :
    @nullIdeal B (ofNullIdeal I hadd) = I := by
  ext s
  change (s.toMultiset.map PointedFormalSum.of).sum ∈ I ↔ s ∈ I
  rw [PointedFormalSum.sum_map_of_toMultiset s]

end NullIdeal

section IdyllNontrivial

/-- Every band satisfying `Band.IsIdyll` is nontrivial (`0 ≠ 1`). -/
public theorem IsIdyll.nontrivial (B : Type u) [Band B] [IsIdyll B] : Nontrivial B :=
  inferInstance

/-- Characterization of `Band.IsIdyll B` by nontriviality and invertibility of nonzero elements. -/
@[grind =]
public theorem isIdyll_iff (B : Type u) [Band B] :
    IsIdyll B ↔ Nontrivial B ∧ ∀ a : B, a ≠ 0 → IsUnit a :=
  ⟨fun h ↦ ⟨h.toNontrivial, h.isUnit_of_ne_zero⟩,
    fun ⟨hne, hu⟩ ↦ @IsIdyll.mk B _ hne hu⟩

/-- A band `B` is nontrivial if and only if `{1}` is not in `Band.nullSet`. -/
public theorem nontrivial_iff_one_notMem_nullSet {B : Type u} [Band B] :
    Nontrivial B ↔ ({(1 : B)} : Multiset B) ∉ Band.nullSet := by
  rw [singleton_mem_nullSet_iff, nontrivial_iff_exists_ne (0 : B)]
  refine ⟨fun ⟨x, hx⟩ h10 ↦ hx ?_, fun h10 ↦ ⟨1, h10⟩⟩
  simpa [h10] using (mul_one x).symm

/-- A band `B` is nontrivial if and only if `1` is not in `Band.nullIdeal B`. -/
public theorem nontrivial_iff_one_notMem_nullIdeal {B : Type u} [Band B] :
    Nontrivial B ↔ (1 : PointedFormalSum B) ∉ nullIdeal B := by
  rw [nontrivial_iff_one_notMem_nullSet, ← multiset_sum_map_of_mem_nullIdeal_iff {(1 : B)},
    Multiset.map_singleton, Multiset.sum_singleton, PointedFormalSum.of_one]

end IdyllNontrivial

end Band

@[expose] public section

/-- A morphism of bands `B →ᵇ C` is a pointed multiplicative homomorphism `B →*₀ C` that sends
multisets in `Band.nullSet` to multisets in `Band.nullSet`. -/
structure BandHom (B : Type u) (C : Type v) [Band B] [Band C] extends B →*₀ C where
  /-- Null multisets in `B` map to null multisets in `C`. -/
  map_nullSet' : ∀ s : Multiset B, s ∈ Band.nullSet → s.map toFun ∈ Band.nullSet

/-- Scoped notation `B →ᵇ C` for `BandHom B C`. -/
scoped[Band] infixr:25 " →ᵇ " => BandHom

/-- An isomorphism of bands `B ≃ᵇ C` is a multiplicative equivalence `B ≃* C` whose forward map
both preserves and reflects `Band.nullSet`. -/
structure BandEquiv (B : Type u) (C : Type v) [Band B] [Band C] extends B ≃* C where
  /-- Null multisets in `B` correspond bijectively to null multisets in `C`. -/
  map_nullSet_iff' : ∀ s : Multiset B, s.map toFun ∈ Band.nullSet ↔ s ∈ Band.nullSet

/-- Scoped notation `B ≃ᵇ C` for `BandEquiv B C`. -/
scoped[Band] infixl:25 " ≃ᵇ " => BandEquiv

end

open scoped Band

private lemma map_multiset_sum_map_of {B : Type u} {C : Type v}
    [CommMonoidWithZero B] [CommMonoidWithZero C] (f : B →*₀ C) (m : Multiset B) :
    PointedFormalSum.map f (m.map PointedFormalSum.of).sum =
      ((m.map f).map PointedFormalSum.of).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, map_add, PointedFormalSum.map_of, ih,
        Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons]

private lemma exists_fin_univ_map {α : Type*} (m : Multiset α) :
    ∃ (r : ℕ) (a : Fin r → α), (Finset.univ : Finset (Fin r)).val.map a = m := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep m
  refine ⟨l.length, l.get, ?_⟩
  change (List.finRange l.length : Multiset (Fin l.length)).map l.get = (l : Multiset α)
  rw [Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get]

namespace BandHom

section Basic

variable {B : Type u} {C : Type v} {D : Type w} [Band B] [Band C] [Band D]

@[expose] public section

instance instFunLike : FunLike (B →ᵇ C) B C where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with
    | mk f₀ _ =>
      cases g with
      | mk g₀ _ =>
        congr
        exact DFunLike.coe_injective h

instance instMonoidWithZeroHomClass : MonoidWithZeroHomClass (B →ᵇ C) B C where
  map_zero f := f.map_zero'
  map_one f := f.map_one'
  map_mul f := f.map_mul'

end

/-- Extensionality for `BandHom`: two band morphisms agreeing pointwise are equal. -/
@[ext]
public theorem ext {f g : B →ᵇ C} (h : ∀ a : B, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp]
public theorem coe_toMonoidWithZeroHom (f : B →ᵇ C) : ⇑f.toMonoidWithZeroHom = f :=
  rfl

/-- A band morphism maps `0` to `0`. -/
@[simp, grind =]
public theorem map_zero (f : B →ᵇ C) : f 0 = 0 :=
  f.map_zero'

/-- A band morphism maps `1` to `1`. -/
@[simp, grind =]
public theorem map_one (f : B →ᵇ C) : f 1 = 1 :=
  f.map_one'

/-- A band morphism preserves multiplication. -/
@[simp, grind =]
public theorem map_mul (f : B →ᵇ C) (a b : B) : f (a * b) = f a * f b :=
  f.map_mul' a b

/-- A band morphism maps multisets in `Band.nullSet` into `Band.nullSet`. -/
public theorem map_nullSet (f : B →ᵇ C) {s : Multiset B} (hs : s ∈ Band.nullSet) :
    s.map f ∈ Band.nullSet :=
  f.map_nullSet' s hs

/-- A band morphism induces a map from `Band.nullIdeal B` into `Band.nullIdeal C`. -/
public theorem map_null (f : B →ᵇ C) {s : PointedFormalSum B} (hs : s ∈ Band.nullIdeal B) :
    PointedFormalSum.map f.toMonoidWithZeroHom s ∈ Band.nullIdeal C := by
  classical
  rw [Band.mem_nullIdeal_iff] at hs ⊢
  rw [PointedFormalSum.toMultiset_map, coe_toMonoidWithZeroHom, Band.filter_ne_zero_mem_nullSet]
  exact f.map_nullSet hs

/-- A band morphism maps null families in `B` to null families in `C`. -/
public theorem map_isNullFamily (f : B →ᵇ C) {ι : Type*} {s : Finset ι} {g : ι → B}
    (hg : Band.IsNullFamily s g) : Band.IsNullFamily s (fun i ↦ f (g i)) := by
  rw [Band.isNullFamily_def] at hg ⊢
  change s.val.map ((f : B → C) ∘ g) ∈ Band.nullSet
  rw [← Multiset.map_map (f : B → C) g s.val]
  exact f.map_nullSet hg

/-- Construct a `BandHom` from a `MonoidWithZeroHom` preserving `Band.nullIdeal`. -/
public noncomputable def ofNullIdeal (f : B →*₀ C)
    (hnull : ∀ s ∈ Band.nullIdeal B, PointedFormalSum.map f s ∈ Band.nullIdeal C) : B →ᵇ C where
  toMonoidWithZeroHom := f
  map_nullSet' m hm := by
    have hs : (m.map PointedFormalSum.of).sum ∈ Band.nullIdeal B :=
      (Band.multiset_sum_map_of_mem_nullIdeal_iff m).mpr hm
    have hmem := hnull _ hs
    rw [map_multiset_sum_map_of f m, Band.multiset_sum_map_of_mem_nullIdeal_iff] at hmem
    exact hmem

@[simp, grind =]
public theorem ofNullIdeal_apply (f : B →*₀ C)
    (hnull : ∀ s ∈ Band.nullIdeal B, PointedFormalSum.map f s ∈ Band.nullIdeal C) (a : B) :
    ofNullIdeal f hnull a = f a := by
  rfl

/-- Every band morphism preserves `Band.addInv`: `f (Band.addInv a) = Band.addInv (f a)`. -/
@[simp, grind =]
public theorem map_addInv (f : B →ᵇ C) (a : B) : f (Band.addInv a) = Band.addInv (f a) := by
  apply Band.addInv_unique
  have h := f.map_nullSet (Band.add_addInv_mem_nullSet a)
  simpa [Multiset.insert_eq_cons] using h

/-- Every band morphism maps `Band.eps B` to `Band.eps C`. -/
@[simp, grind =]
public theorem map_eps (f : B →ᵇ C) : f (Band.eps B) = Band.eps C := by
  symm
  apply Band.eps_eq_iff.mpr
  have h := f.map_nullSet Band.one_add_eps_mem_nullSet
  simpa [Multiset.insert_eq_cons] using h

end Basic

section Ops

@[expose] public section

/-- Identity band morphism on `B`. -/
protected def id (B : Type u) [Band B] : B →ᵇ B where
  toMonoidWithZeroHom := MonoidWithZeroHom.id B
  map_nullSet' s hs := by simpa using hs

/-- Composition `g.comp f : B →ᵇ D` of band morphisms. -/
def comp {B : Type u} {C : Type v} {D : Type w} [Band B] [Band C] [Band D]
    (g : C →ᵇ D) (f : B →ᵇ C) : B →ᵇ D where
  toMonoidWithZeroHom := g.toMonoidWithZeroHom.comp f.toMonoidWithZeroHom
  map_nullSet' s hs := by
    have hcomp : s.map (fun x ↦ g (f x)) = (s.map f).map g := (Multiset.map_map g f s).symm
    exact hcomp ▸ g.map_nullSet (f.map_nullSet hs)

/-- Multiplicative homomorphism `Bˣ →* Cˣ` on unit groups induced by `f : B →ᵇ C`. -/
def unitsMap {B : Type u} {C : Type v} [Band B] [Band C] (f : B →ᵇ C) : Bˣ →* Cˣ :=
  Units.map f.toMonoidHom

end

end Ops

section OpLemmas

variable {B : Type u} {C : Type v} {D : Type w} [Band B] [Band C] [Band D]

@[simp, grind =]
public theorem id_apply (a : B) : BandHom.id B a = a :=
  rfl

@[simp, grind =]
public theorem comp_apply (g : C →ᵇ D) (f : B →ᵇ C) (a : B) : g.comp f a = g (f a) :=
  rfl

@[simp]
public theorem comp_id (f : B →ᵇ C) : f.comp (BandHom.id B) = f :=
  ext fun _ ↦ rfl

@[simp]
public theorem id_comp (f : B →ᵇ C) : (BandHom.id C).comp f = f :=
  ext fun _ ↦ rfl

/-- Associativity of composition of band morphisms. -/
public theorem comp_assoc {E : Type*} [Band E] (h : D →ᵇ E) (g : C →ᵇ D) (f : B →ᵇ C) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext fun _ ↦ rfl

@[simp, grind =]
public theorem val_unitsMap_apply (f : B →ᵇ C) (u : Bˣ) : (f.unitsMap u : C) = f (u : B) :=
  rfl

@[simp]
public theorem unitsMap_id : (BandHom.id B).unitsMap = MonoidHom.id Bˣ :=
  MonoidHom.ext fun _ ↦ Units.ext rfl

@[simp]
public theorem unitsMap_comp (g : C →ᵇ D) (f : B →ᵇ C) :
    (g.comp f).unitsMap = g.unitsMap.comp f.unitsMap :=
  MonoidHom.ext fun _ ↦ Units.ext rfl

@[simp, grind =]
public theorem unitsMap_comp_apply (g : C →ᵇ D) (f : B →ᵇ C) (u : Bˣ) :
    g.unitsMap (f.unitsMap u) = (g.comp f).unitsMap u :=
  rfl

/-- Any band morphism out of an idyll into a nontrivial band reflects zero. -/
@[simp, grind =]
public theorem map_eq_zero_iff [Band.IsIdyll B] [Nontrivial C] (f : B →ᵇ C) {a : B} :
    f a = 0 ↔ a = 0 := by
  refine ⟨fun hfa ↦ ?_, fun ha ↦ by rw [ha, f.map_zero]⟩
  by_contra ha
  obtain ⟨u, rfl⟩ := Band.IsIdyll.isUnit_of_ne_zero a ha
  exact Units.ne_zero (f.unitsMap u) hfa

end OpLemmas

section ReflectsNull

/-- A band morphism `f : B →ᵇ C` reflects null relations if every multiset `s` in `B` whose
image `s.map f` is null in `C` is already null in `B`. -/
public def ReflectsNull {B : Type u} {C : Type v} [Band B] [Band C] (f : B →ᵇ C) : Prop :=
  ∀ ⦃s : Multiset B⦄, s.map f ∈ Band.nullSet → s ∈ Band.nullSet

public theorem reflectsNull_def {B : Type u} {C : Type v} [Band B] [Band C] (f : B →ᵇ C) :
    f.ReflectsNull ↔ ∀ ⦃s : Multiset B⦄, s.map f ∈ Band.nullSet → s ∈ Band.nullSet := by
  rfl

/-- The identity band morphism reflects null relations. -/
public theorem reflectsNull_id (B : Type u) [Band B] : (BandHom.id B).ReflectsNull := by
  intro s hs
  change s.map id ∈ Band.nullSet at hs
  rwa [Multiset.map_id] at hs

section ReflectsNullAux

variable {B : Type u} {C : Type v} {D : Type w} [Band B] [Band C] [Band D]

/-- Null reflection expressed via `Band.nullIdeal`. -/
public theorem reflectsNull_iff_nullIdeal (f : B →ᵇ C) :
    f.ReflectsNull ↔
      ∀ ⦃s : PointedFormalSum B⦄, PointedFormalSum.map f.toMonoidWithZeroHom s ∈
        Band.nullIdeal C → s ∈ Band.nullIdeal B := by
  constructor
  · intro hf s hs
    classical
    rw [Band.mem_nullIdeal_iff, PointedFormalSum.toMultiset_map, coe_toMonoidWithZeroHom,
      Band.filter_ne_zero_mem_nullSet] at hs
    exact (Band.mem_nullIdeal_iff).mpr (hf hs)
  · intro hf m hm
    have hmem : PointedFormalSum.map f.toMonoidWithZeroHom (m.map PointedFormalSum.of).sum ∈
        Band.nullIdeal C := by
      rw [map_multiset_sum_map_of f.toMonoidWithZeroHom m,
        Band.multiset_sum_map_of_mem_nullIdeal_iff]
      exact hm
    exact (Band.multiset_sum_map_of_mem_nullIdeal_iff m).mp (hf hmem)

/-- Null reflection expressed via `Band.IsNullFamily`. -/
public theorem reflectsNull_iff_isNullFamily (f : B →ᵇ C) :
    f.ReflectsNull ↔
      ∀ {ι : Type*} (s : Finset ι) (a : ι → B),
        Band.IsNullFamily s (fun i ↦ f (a i)) → Band.IsNullFamily s a := by
  constructor
  · intro hf ι s a ha
    rw [Band.isNullFamily_def] at ha ⊢
    change s.val.map ((f : B → C) ∘ a) ∈ Band.nullSet at ha
    rw [← Multiset.map_map (f : B → C) a s.val] at ha
    exact hf ha
  · intro hf m hm
    obtain ⟨r, a, ha⟩ := exists_fin_univ_map m
    let u : Finset (ULift (Fin r)) := Finset.univ
    let au : ULift (Fin r) → B := fun i ↦ a i.down
    have hmap : (Finset.univ : Finset (Fin r)) = u.map Equiv.ulift.toEmbedding := by
      ext i; simp [u]
    have hu : u.val.map au = m := by
      calc
        u.val.map au = (u.val.map Equiv.ulift).map a := (Multiset.map_map a Equiv.ulift u.val).symm
        _ = (Finset.univ : Finset (Fin r)).val.map a := by
          have hmv : (u.map Equiv.ulift.toEmbedding).val = u.val.map Equiv.ulift := rfl
          rw [← hmv, ← hmap]
        _ = m := ha
    have hfa : Band.IsNullFamily u (fun i ↦ f (au i)) := by
      rw [Band.isNullFamily_def]
      change u.val.map ((f : B → C) ∘ au) ∈ Band.nullSet
      rw [← Multiset.map_map (f : B → C) au u.val, hu]
      exact hm
    have has := hf u au hfa
    rw [Band.isNullFamily_def, hu] at has
    exact has

/-- Null reflection expressed via finite `Fin r`-tuples `(r : ℕ)`. -/
public theorem reflectsNull_iff_forall_fin (f : B →ᵇ C) :
    f.ReflectsNull ↔
      ∀ (r : ℕ) (a : Fin r → B),
        Band.IsNullFamily Finset.univ (fun i ↦ f (a i)) → Band.IsNullFamily Finset.univ a := by
  constructor
  · intro hf r a ha
    exact (reflectsNull_iff_isNullFamily f).mp hf Finset.univ a ha
  · intro hf m hm
    obtain ⟨r, a, ha⟩ := exists_fin_univ_map m
    have hfa : Band.IsNullFamily (Finset.univ : Finset (Fin r)) (fun i ↦ f (a i)) := by
      rw [Band.isNullFamily_def]
      change (Finset.univ : Finset (Fin r)).val.map ((f : B → C) ∘ a) ∈ Band.nullSet
      rw [← Multiset.map_map (f : B → C) a Finset.univ.val, ha]
      exact hm
    have has := hf r a hfa
    rw [Band.isNullFamily_def, ha] at has
    exact has

/-- Null reflection expressed via nonempty finite tuples (`1 ≤ r`). -/
public theorem reflectsNull_iff_forall_fin_one_le (f : B →ᵇ C) :
    f.ReflectsNull ↔
      ∀ (r : ℕ), 1 ≤ r → ∀ (a : Fin r → B),
        Band.IsNullFamily Finset.univ (fun i ↦ f (a i)) → Band.IsNullFamily Finset.univ a := by
  rw [reflectsNull_iff_forall_fin]
  refine ⟨fun h r _ a ha ↦ h r a ha, fun h r a ha ↦ ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact (Band.isNullFamily_congr Finset.univ_eq_empty (fun i _ ↦ i.elim0)).mp
      (Band.isNullFamily_empty a)
  · exact h r hr a ha

/-- Null reflection is preserved under composition of band morphisms. -/
public theorem reflectsNull_comp {g : C →ᵇ D} {f : B →ᵇ C} (hg : g.ReflectsNull)
    (hf : f.ReflectsNull) : (g.comp f).ReflectsNull := by
  intro s hs
  have hcomp : s.map (g.comp f) = (s.map f).map g := (Multiset.map_map g f s).symm
  rw [hcomp] at hs
  exact hf (hg hs)

end ReflectsNullAux

end ReflectsNull

end BandHom

namespace BandEquiv

section Basic

variable {B : Type u} {C : Type v} {D : Type w} [Band B] [Band C] [Band D]

@[expose] public section

instance instEquivLike : EquivLike (B ≃ᵇ C) B C where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁ with
    | mk m₁ _ =>
      cases e₂ with
      | mk m₂ _ =>
        congr
        exact DFunLike.coe_injective h₁

instance instMulEquivClass : MulEquivClass (B ≃ᵇ C) B C where
  map_mul e := e.map_mul'

/-- View a band equivalence `B ≃ᵇ C` as a forward band morphism `B →ᵇ C`. -/
def toBandHom (e : B ≃ᵇ C) : B →ᵇ C where
  toMonoidWithZeroHom := e.toMulEquiv.toMonoidWithZeroHom
  map_nullSet' s hs := (e.map_nullSet_iff' s).mpr hs

end

/-- Extensionality for `BandEquiv`: two equivalences agreeing pointwise are equal. -/
@[ext]
public theorem ext {e₁ e₂ : B ≃ᵇ C} (h : ∀ a : B, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp]
public theorem coe_toMulEquiv (e : B ≃ᵇ C) : ⇑e.toMulEquiv = e :=
  rfl

@[simp]
public theorem coe_toBandHom (e : B ≃ᵇ C) : ⇑e.toBandHom = e :=
  rfl

public theorem toBandHom_injective : Function.Injective (toBandHom (B := B) (C := C)) :=
  fun _ _ h ↦ ext fun a ↦ DFunLike.congr_fun h a

@[simp, grind =]
public theorem map_zero (e : B ≃ᵇ C) : e 0 = 0 :=
  e.toBandHom.map_zero

@[simp, grind =]
public theorem map_one (e : B ≃ᵇ C) : e 1 = 1 :=
  e.toBandHom.map_one

@[simp, grind =]
public theorem map_mul (e : B ≃ᵇ C) (a b : B) : e (a * b) = e a * e b :=
  e.map_mul' a b

@[simp, grind =]
public theorem map_addInv (e : B ≃ᵇ C) (a : B) : e (Band.addInv a) = Band.addInv (e a) :=
  e.toBandHom.map_addInv a

@[simp, grind =]
public theorem map_eps (e : B ≃ᵇ C) : e (Band.eps B) = Band.eps C :=
  e.toBandHom.map_eps

/-- A band equivalence preserves and reflects membership in `Band.nullSet`. -/
public theorem map_nullSet_iff (e : B ≃ᵇ C) {s : Multiset B} :
    s.map e ∈ Band.nullSet ↔ s ∈ Band.nullSet :=
  e.map_nullSet_iff' s

/-- A band equivalence preserves and reflects membership in `Band.nullIdeal`. -/
public theorem map_null_iff (e : B ≃ᵇ C) {s : PointedFormalSum B} :
    PointedFormalSum.map e.toBandHom.toMonoidWithZeroHom s ∈ Band.nullIdeal C ↔
      s ∈ Band.nullIdeal B := by
  classical
  rw [Band.mem_nullIdeal_iff, Band.mem_nullIdeal_iff, PointedFormalSum.toMultiset_map,
    BandHom.coe_toMonoidWithZeroHom, coe_toBandHom, Band.filter_ne_zero_mem_nullSet]
  exact e.map_nullSet_iff

/-- A band equivalence preserves and reflects `Band.IsNullFamily`. -/
public theorem map_isNullFamily_iff (e : B ≃ᵇ C) {ι : Type*} (s : Finset ι) (g : ι → B) :
    Band.IsNullFamily s (fun i ↦ e (g i)) ↔ Band.IsNullFamily s g := by
  rw [Band.isNullFamily_def, Band.isNullFamily_def]
  change s.val.map ((e : B → C) ∘ g) ∈ Band.nullSet ↔ s.val.map g ∈ Band.nullSet
  rw [← Multiset.map_map (e : B → C) g s.val]
  exact e.map_nullSet_iff

end Basic

section Refl

@[expose] public section

/-- Identity band equivalence `B ≃ᵇ B`. -/
protected def refl (B : Type u) [Band B] : B ≃ᵇ B where
  toMulEquiv := MulEquiv.refl B
  map_nullSet_iff' s := by simp

end

end Refl

section Ops

variable {B : Type u} {C : Type v} {D : Type w} [Band B] [Band C] [Band D]

@[expose] public section

/-- Inverse band equivalence `C ≃ᵇ B` of `e : B ≃ᵇ C`. -/
def symm (e : B ≃ᵇ C) : C ≃ᵇ B where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_mul' := e.toMulEquiv.symm.map_mul
  map_nullSet_iff' s := by
    have hcomp : (s.map e.invFun).map e.toFun = s := by
      rw [Multiset.map_map]
      have hcongr : s.map (e.toFun ∘ e.invFun) = s.map id :=
        Multiset.map_congr rfl fun c _ ↦ e.right_inv c
      rw [hcongr, Multiset.map_id]
    have heq := e.map_nullSet_iff' (s.map e.invFun)
    rw [hcomp] at heq
    exact heq.symm

/-- Composition `e₁.trans e₂ : B ≃ᵇ D` of band equivalences. -/
def trans (e₁ : B ≃ᵇ C) (e₂ : C ≃ᵇ D) : B ≃ᵇ D where
  toFun := fun a ↦ e₂ (e₁ a)
  invFun := fun d ↦ e₁.symm (e₂.symm d)
  left_inv a := by
    change e₁.invFun (e₂.invFun (e₂.toFun (e₁.toFun a))) = a
    rw [e₂.left_inv, e₁.left_inv]
  right_inv d := by
    change e₂.toFun (e₁.toFun (e₁.invFun (e₂.invFun d))) = d
    rw [e₁.right_inv, e₂.right_inv]
  map_mul' a b := by simp
  map_nullSet_iff' s := by
    change s.map (fun x ↦ e₂ (e₁ x)) ∈ Band.nullSet ↔ s ∈ Band.nullSet
    have hcomp : s.map (fun x ↦ e₂ (e₁ x)) = (s.map e₁).map e₂ := (Multiset.map_map e₂ e₁ s).symm
    rw [hcomp]
    exact (e₂.map_nullSet_iff).trans (e₁.map_nullSet_iff)

/-- Multiplicative isomorphism `Bˣ ≃* Cˣ` on unit groups induced by `e : B ≃ᵇ C`. -/
def unitsEquiv (e : B ≃ᵇ C) : Bˣ ≃* Cˣ :=
  Units.mapEquiv e.toMulEquiv

end

@[simp, grind =]
public theorem refl_apply (a : B) : BandEquiv.refl B a = a :=
  rfl

@[simp, grind =]
public theorem symm_apply_apply (e : B ≃ᵇ C) (a : B) : e.symm (e a) = a :=
  e.left_inv a

@[simp, grind =]
public theorem apply_symm_apply (e : B ≃ᵇ C) (c : C) : e (e.symm c) = c :=
  e.right_inv c

@[simp, grind =]
public theorem trans_apply (e₁ : B ≃ᵇ C) (e₂ : C ≃ᵇ D) (a : B) : e₁.trans e₂ a = e₂ (e₁ a) :=
  rfl

@[simp]
public theorem symm_symm (e : B ≃ᵇ C) : e.symm.symm = e :=
  ext fun _ ↦ rfl

@[simp]
public theorem toBandHom_refl : (BandEquiv.refl B).toBandHom = BandHom.id B :=
  BandHom.ext fun _ ↦ rfl

@[simp]
public theorem toBandHom_trans (e₁ : B ≃ᵇ C) (e₂ : C ≃ᵇ D) :
    (e₁.trans e₂).toBandHom = e₂.toBandHom.comp e₁.toBandHom :=
  BandHom.ext fun _ ↦ rfl

@[simp]
public theorem symm_trans (e₁ : B ≃ᵇ C) (e₂ : C ≃ᵇ D) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm :=
  ext fun _ ↦ rfl

@[simp, grind =]
public theorem val_unitsEquiv_apply (e : B ≃ᵇ C) (u : Bˣ) : (e.unitsEquiv u : C) = e (u : B) :=
  rfl

@[simp, grind =]
public theorem val_unitsEquiv_symm_apply (e : B ≃ᵇ C) (v : Cˣ) :
    (e.unitsEquiv.symm v : B) = e.symm (v : C) :=
  rfl

end Ops

section Constructors

variable {B : Type u} {C : Type v} [Band B] [Band C]

@[expose] public section

/-- Construct a `BandEquiv` from mutually inverse `BandHom`s `f : B →ᵇ C` and `g : C →ᵇ B`. -/
def ofBandHom (f : B →ᵇ C) (g : C →ᵇ B) (hgf : g.comp f = .id B) (hfg : f.comp g = .id C) :
    B ≃ᵇ C where
  toFun := f
  invFun := g
  left_inv := DFunLike.congr_fun hgf
  right_inv := DFunLike.congr_fun hfg
  map_mul' := f.map_mul
  map_nullSet_iff' s := by
    refine ⟨fun hs ↦ ?_, fun hs ↦ f.map_nullSet hs⟩
    have hcomp : (s.map f).map g = s := by
      rw [Multiset.map_map]
      have hcongr : s.map ((g : C → B) ∘ (f : B → C)) = s.map id :=
        Multiset.map_congr rfl fun a _ ↦ DFunLike.congr_fun hgf a
      rw [hcongr, Multiset.map_id]
    exact hcomp ▸ g.map_nullSet hs

/-- Construct a `BandEquiv` from a `MulEquiv` preserving and reflecting `Band.nullSet`. -/
def ofNullSet (e : B ≃* C) (hnull : ∀ s : Multiset B, s.map e ∈ Band.nullSet ↔ s ∈ Band.nullSet) :
    B ≃ᵇ C where
  toFun := e
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply
  map_mul' := e.map_mul
  map_nullSet_iff' := hnull

end

@[simp, grind =]
public theorem ofBandHom_apply (f : B →ᵇ C) (g : C →ᵇ B) (hgf : g.comp f = .id B)
    (hfg : f.comp g = .id C) (a : B) :
    ofBandHom f g hgf hfg a = f a :=
  rfl

@[simp, grind =]
public theorem ofBandHom_symm_apply (f : B →ᵇ C) (g : C →ᵇ B) (hgf : g.comp f = .id B)
    (hfg : f.comp g = .id C) (c : C) :
    (ofBandHom f g hgf hfg).symm c = g c :=
  rfl

@[simp]
public theorem toBandHom_ofBandHom (f : B →ᵇ C) (g : C →ᵇ B) (hgf : g.comp f = .id B)
    (hfg : f.comp g = .id C) :
    (ofBandHom f g hgf hfg).toBandHom = f :=
  BandHom.ext fun _ ↦ rfl

public theorem symm_ofBandHom (f : B →ᵇ C) (g : C →ᵇ B) (hgf : g.comp f = .id B)
    (hfg : f.comp g = .id C) :
    (ofBandHom f g hgf hfg).symm = ofBandHom g f hfg hgf :=
  ext fun _ ↦ rfl

@[simp, grind =]
public theorem ofNullSet_apply (e : B ≃* C)
    (hnull : ∀ s : Multiset B, s.map e ∈ Band.nullSet ↔ s ∈ Band.nullSet) (a : B) :
    ofNullSet e hnull a = e a :=
  rfl

@[simp, grind =]
public theorem ofNullSet_symm_apply (e : B ≃* C)
    (hnull : ∀ s : Multiset B, s.map e ∈ Band.nullSet ↔ s ∈ Band.nullSet) (c : C) :
    (ofNullSet e hnull).symm c = e.symm c :=
  rfl

/-- Construct a `BandEquiv` from a `MulEquiv` preserving and reflecting `Band.nullIdeal`. -/
public noncomputable def ofNullIdeal (e : B ≃* C)
    (hnull : ∀ s : PointedFormalSum B,
      PointedFormalSum.map (e : B →*₀ C) s ∈ Band.nullIdeal C ↔ s ∈ Band.nullIdeal B) :
    B ≃ᵇ C :=
  ofNullSet e fun m ↦ by
    have hiff := hnull (m.map PointedFormalSum.of).sum
    rwa [map_multiset_sum_map_of (e : B →*₀ C) m, Band.multiset_sum_map_of_mem_nullIdeal_iff,
      Band.multiset_sum_map_of_mem_nullIdeal_iff] at hiff

@[simp, grind =]
public theorem ofNullIdeal_apply (e : B ≃* C)
    (hnull : ∀ s : PointedFormalSum B,
      PointedFormalSum.map (e : B →*₀ C) s ∈ Band.nullIdeal C ↔ s ∈ Band.nullIdeal B) (a : B) :
    ofNullIdeal e hnull a = e a := by
  rfl

@[simp, grind =]
public theorem ofNullIdeal_symm_apply (e : B ≃* C)
    (hnull : ∀ s : PointedFormalSum B,
      PointedFormalSum.map (e : B →*₀ C) s ∈ Band.nullIdeal C ↔ s ∈ Band.nullIdeal B) (c : C) :
    (ofNullIdeal e hnull).symm c = e.symm c := by
  rfl

/-- Promote a bijective null-reflecting band morphism `f : B →ᵇ C` to a `BandEquiv`. -/
public noncomputable def ofBijectiveReflects (f : B →ᵇ C) (hf_bij : Function.Bijective f)
    (hf_null : f.ReflectsNull) : B ≃ᵇ C :=
  ofNullSet (MulEquiv.ofBijective f hf_bij) fun _s ↦
    ⟨fun hs ↦ hf_null hs, fun hs ↦ f.map_nullSet hs⟩

@[simp, grind =]
public theorem ofBijectiveReflects_apply (f : B →ᵇ C) (hf_bij : Function.Bijective f)
    (hf_null : f.ReflectsNull) (a : B) :
    ofBijectiveReflects f hf_bij hf_null a = f a := by
  rfl

@[simp]
public theorem toBandHom_ofBijectiveReflects (f : B →ᵇ C) (hf_bij : Function.Bijective f)
    (hf_null : f.ReflectsNull) :
    (ofBijectiveReflects f hf_bij hf_null).toBandHom = f :=
  BandHom.ext fun _ ↦ by rfl

/-- Transport the `Band.IsIdyll` property along a band equivalence `B ≃ᵇ C`. -/
public theorem isIdyll (e : B ≃ᵇ C) [Band.IsIdyll B] : Band.IsIdyll C := by
  rw [Band.isIdyll_iff]
  refine ⟨⟨⟨e 0, e 1, fun h ↦ zero_ne_one (e.injective h)⟩⟩, fun c hc ↦ ?_⟩
  have hne : e.symm c ≠ 0 := fun h ↦ hc (by simpa [h] using (e.apply_symm_apply c).symm)
  obtain ⟨u, hu⟩ := Band.IsIdyll.isUnit_of_ne_zero (e.symm c) hne
  have huc : (u : B) = e.symm c := hu
  simpa [huc] using (e.unitsEquiv u).isUnit

end Constructors

end BandEquiv

namespace BandHom

/-- A band morphism `f : B →ᵇ C` has a two-sided inverse iff it is bijective and reflects null
relations. -/
public theorem exists_inv_iff_bijective_and_reflectsNull {B : Type u} {C : Type v} [Band B] [Band C]
    (f : B →ᵇ C) :
    (∃ g : C →ᵇ B, g.comp f = .id B ∧ f.comp g = .id C) ↔
      Function.Bijective f ∧ f.ReflectsNull := by
  constructor
  · rintro ⟨g, hgf, hfg⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a₁ a₂ h
      calc
        a₁ = g (f a₁) := (DFunLike.congr_fun hgf a₁).symm
        _ = g (f a₂) := congrArg g h
        _ = a₂ := DFunLike.congr_fun hgf a₂
    · intro c
      exact ⟨g c, DFunLike.congr_fun hfg c⟩
    · intro s hs
      have hcomp : (s.map f).map g = s := by
        rw [Multiset.map_map]
        have hcongr : s.map ((g : C → B) ∘ (f : B → C)) = s.map id :=
          Multiset.map_congr rfl fun a _ ↦ DFunLike.congr_fun hgf a
        rw [hcongr, Multiset.map_id]
      exact hcomp ▸ g.map_nullSet hs
  · rintro ⟨hf_bij, hf_null⟩
    let e := BandEquiv.ofBijectiveReflects f hf_bij hf_null
    refine ⟨e.symm.toBandHom, ?_, ?_⟩
    · ext a; exact e.symm_apply_apply a
    · ext c; exact e.apply_symm_apply c

end BandHom
