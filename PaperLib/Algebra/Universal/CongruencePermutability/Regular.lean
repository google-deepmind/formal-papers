module

public import PaperLib.Algebra.Universal.CongruencePermutability.Basic
public import PaperLib.Algebra.Universal.Pixley

/-!
# Congruence Classes, Regular Varieties, and Werner–Csákány Characterizations

This module builds on `PaperLib.Algebra.Universal.CongruencePermutability.Basic` and
`PaperLib.Algebra.Universal.Pixley` to develop Werner's reflexive compatible relation theorem,
congruence equivalence classes, regular structures and varieties, Csákány's ternary quasi-equational
characterization of regular varieties, and the Chajda–Eigenthaler–Länger characterization of
congruence-permutable weakly regular varieties over `FirstOrder.Language`, implemented in
`PaperLib.Algebra.Universal.CongruencePermutability.Regular` under standard Lean axioms.

## Main definitions

- `PaperLib.FirstOrder.Language.IsMaltsevTermOn.congruenceOfReflCompat`: bundled `L`-congruence
  from a reflexive operation-compatible relation on an `L`-structure admitting a Mal'cev term.
- `PaperLib.FirstOrder.Language.Congruence.equivClass`,
  `PaperLib.FirstOrder.Language.IsRegularStructure`,
  `PaperLib.FirstOrder.Language.IsRegularClass`: congruence equivalence classes `[a]_θ`, regular
  `L`-structures, and regular classes of bundled `L`-structures.
- `PaperLib.FirstOrder.Language.IsCsakanyTermSeqOn`,
  `PaperLib.FirstOrder.Language.IsCsakanyTermSeq`: Csákány ternary term sequences characterizing
  equality via simultaneous evaluation to `z`.
- `PaperLib.FirstOrder.Language.IsPermutableWeaklyRegularTermsOn`,
  `PaperLib.FirstOrder.Language.IsPermutableWeaklyRegularTerms`,
  `PaperLib.FirstOrder.Language.permutableWeaklyRegularMaltsevTerm`,
  `PaperLib.FirstOrder.Language.IsPermutableWeaklyRegularTermsOn.maltsevTerm`: permutable weakly
  regular term tuples `(tbin, trecon)` at `c` and their induced syntactic Mal'cev term.
- `PaperLib.FirstOrder.Language.ringCsakanyTerms`,
  `PaperLib.FirstOrder.Language.ringAddReconTerm`: canonical ring Csákány sequence and additive
  reconstruction term over `Language.ring`.

## Main results

- `PaperLib.FirstOrder.Language.IsMaltsevTermOn.{realize_left, realize_right, realize_self,`
  `symm_of_refl_compat, trans_of_refl_compat, equivalence_of_refl_compat}`: Werner's reflexive
  compatible relation theorem.
- `PaperLib.FirstOrder.Language.Congruence.{equivClass_eq_iff, equivClass_sup_eq_right,`
  `equivClass_realize_empty}`, `PaperLib.FirstOrder.Language.{IsRegularStructure.isWeaklyRegularAt,`
  `IsRegularClass.isWeaklyRegularClassAt, IsRegularStructure.of_surjective,`
  `Equiv.isRegularStructure_iff, Equiv.isWeaklyRegularAt_iff,`
  `isRegularClass_iff_of_quotient_closed, isWeaklyRegularClassAt_iff_of_quotient_closed}`:
  congruence-class calculus, surjective descent, isomorphism invariance, and quotient reductions.
- `PaperLib.FirstOrder.Language.{IsCsakanyTermSeqOn.eq_bot_of_equivClass_eq_singleton,`
  `isRegularClass_of_isCsakanyTermSeq_of_quotient_closed,`
  `IsEquationalVariety.isRegularClass_iff, isRegularClass_classHSP_iff}`: Csákány's regularity
  characterization for equational varieties and `classHSP`.
- `PaperLib.FirstOrder.Language.{IsPermutableWeaklyRegularTermsOn.isWeaklyRegularAt,`
  `IsPermutableWeaklyRegularTermsOn.isMaltsevTermOn,`
  `IsPermutableWeaklyRegularTermsOn.isCongruencePermutable,`
  `isCongruencePermutable_and_isWeaklyRegular_classHSP_iff,`
  `IsEquationalVariety.isCongruencePermutable_and_isWeaklyRegular_iff}`: the
  Chajda–Eigenthaler–Länger characterization of congruence-permutable weakly regular varieties.
- `PaperLib.FirstOrder.Language.{isCsakanyTermSeqOn_of_compatibleRing,`
  `isRegularStructure_of_compatibleRing, isRegularClass_ringClass,`
  `isPermutableWeaklyRegularTermsOn_of_compatibleRing, not_isRegularStructure_boolLatChain3,`
  `not_isRegularClass_classHSP_boolLat}`: positive ring witnesses and the non-regular `3`-element
  distributive chain countermodel `boolLatChain3`.

## References

- H. Werner, *A Mal'cev condition for admissible relations*, Algebra Universalis **3** (1973),
  263, `doi:10.1007/bf02945125`.
- B. Csákány, *Characterizations of regular varieties*, Acta Sci. Math. (Szeged) **31** (1970),
  187–189.
- I. Chajda, *Congruence kernels in weakly regular varieties*, Southeast Asian Bull. Math. **24**
  (2000), no. 1, 15–18, `doi:10.1007/s10012-000-0015-8`.
- I. Chajda, G. Eigenthaler, and H. Länger, *Congruence Classes in Universal Algebra*, Research
  and Exposition in Mathematics **26**, Heldermann Verlag, Lemgo, 2003.
- S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in
  Mathematics **78**, Springer, 1981, `doi:10.1007/978-1-4613-8130-3`.
* Václav Cenker, Ivan Chajda, Helmut Länger, *The variety of complemented lattices where the
  Sasaki operations form an adjoint pair*, arXiv:2412.15764 (2024) (source licensed under CC BY
  4.0).

## Tags

universal algebra, regular varieties, weak regularity, congruence permutability,
Werner theorem, Csakany theorem
-/

public section

universe u v w w'

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder
open _root_.FirstOrder.Language
open scoped _root_.FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Werner's Reflexive Compatible Relation Theorem -/

section WernerReflexiveCompat

private lemma realize_term_of_funMap_compat {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {R : M → M → Prop}
    (hcompat : ∀ {k : ℕ} (f : L.Functions k) {u v : Fin k → M},
      (∀ j, R (u j) (v j)) → R (Structure.funMap f u) (Structure.funMap f v))
    {α : Type*} (t : L.Term α) {v₁ v₂ : α → M} (hv : ∀ a, R (v₁ a) (v₂ a)) :
    R (t.realize v₁) (t.realize v₂) := by
  induction t with | var a => exact hv a | func f _ ih => exact hcompat f ih

namespace IsMaltsevTermOn
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {p : L.Term (Fin 3)}

/-- Left Mal'cev cancellation identity `p(x, x, z) = z`. -/
theorem realize_left (hp : IsMaltsevTermOn L M p) (x z : M) : p.realize ![x, x, z] = z :=
  (isMaltsevTermOn_iff.mp hp x z).1

/-- Right Mal'cev cancellation identity `p(x, z, z) = x`. -/
theorem realize_right (hp : IsMaltsevTermOn L M p) (x z : M) : p.realize ![x, z, z] = x :=
  (isMaltsevTermOn_iff.mp hp x z).2

/-- Idempotence `p(x, x, x) = x` of a Mal'cev term on `M`. -/
theorem realize_self (hp : IsMaltsevTermOn L M p) (x : M) : p.realize ![x, x, x] = x :=
  realize_left hp x x

/-- **Werner's Symmetry Lemma**: on an `L`-structure `M` admitting a Mal'cev term `p`, every
reflexive operation-compatible binary relation `R` on `M` is symmetric. -/
theorem symm_of_refl_compat (hp : IsMaltsevTermOn L M p) {R : M → M → Prop} (hrefl : ∀ x, R x x)
    (hcompat : ∀ {k : ℕ} (f : L.Functions k) {u v : Fin k → M},
      (∀ j, R (u j) (v j)) → R (Structure.funMap f u) (Structure.funMap f v))
    {x y : M} (hxy : R x y) : R y x := by
  have h := realize_term_of_funMap_compat hcompat p (v₁ := ![x, x, y]) (v₂ := ![x, y, y])
    fun j ↦ by fin_cases j; exacts [hrefl x, hxy, hrefl y]
  rwa [realize_left hp x y, realize_right hp x y] at h

/-- **Werner's Transitivity Lemma**: on an `L`-structure `M` admitting a Mal'cev term `p`, every
reflexive operation-compatible binary relation `R` on `M` is transitive. -/
theorem trans_of_refl_compat (hp : IsMaltsevTermOn L M p) {R : M → M → Prop} (hrefl : ∀ x, R x x)
    (hcompat : ∀ {k : ℕ} (f : L.Functions k) {u v : Fin k → M},
      (∀ j, R (u j) (v j)) → R (Structure.funMap f u) (Structure.funMap f v))
    {x y z : M} (hxy : R x y) (hyz : R y z) : R x z := by
  have h := realize_term_of_funMap_compat hcompat p (v₁ := ![x, y, y]) (v₂ := ![y, y, z])
    fun j ↦ by fin_cases j; exacts [hxy, hrefl y, hyz]
  rwa [realize_right hp x y, realize_left hp y z] at h

/-- **Werner's Equivalence Theorem**: on an `L`-structure `M` admitting a Mal'cev term `p`, every
reflexive operation-compatible binary relation `R` on `M` is an equivalence relation. -/
theorem equivalence_of_refl_compat (hp : IsMaltsevTermOn L M p) {R : M → M → Prop}
    (hrefl : ∀ x, R x x)
    (hcompat : ∀ {k : ℕ} (f : L.Functions k) {u v : Fin k → M},
      (∀ j, R (u j) (v j)) → R (Structure.funMap f u) (Structure.funMap f v)) :
    Equivalence R :=
  ⟨hrefl, symm_of_refl_compat hp hrefl hcompat, trans_of_refl_compat hp hrefl hcompat⟩

/-- **Werner's Reflexive Compatible Relation Theorem**: bundled `L`-congruence on `M` constructed
from any reflexive, operation-compatible binary relation `R : M → M → Prop` when `M` admits `p`. -/
def congruenceOfReflCompat (hp : IsMaltsevTermOn L M p) (R : M → M → Prop) (hrefl : ∀ x, R x x)
    (hcompat : ∀ {k : ℕ} (f : L.Functions k) {u v : Fin k → M},
      (∀ j, R (u j) (v j)) → R (Structure.funMap f u) (Structure.funMap f v)) :
    L.Congruence M where
  toSetoid := ⟨R, equivalence_of_refl_compat hp hrefl hcompat⟩
  fun_equiv' {_} f {_ _} h := hcompat f h

theorem congruenceOfReflCompat_def (hp : IsMaltsevTermOn L M p) (R : M → M → Prop)
    (hrefl : ∀ x, R x x)
    (hcompat : ∀ {k : ℕ} (f : L.Functions k) {u v : Fin k → M},
      (∀ j, R (u j) (v j)) → R (Structure.funMap f u) (Structure.funMap f v)) :
    (congruenceOfReflCompat hp R hrefl hcompat : M → M → Prop) = R := by rfl

@[simp, grind =] theorem congruenceOfReflCompat_rel (hp : IsMaltsevTermOn L M p)
    {R : M → M → Prop} (hrefl : ∀ x, R x x)
    (hcompat : ∀ {k : ℕ} (f : L.Functions k) {u v : Fin k → M},
      (∀ j, R (u j) (v j)) → R (Structure.funMap f u) (Structure.funMap f v))
    {x y : M} : congruenceOfReflCompat hp R hrefl hcompat x y ↔ R x y := Iff.rfl
end IsMaltsevTermOn

end WernerReflexiveCompat

/-! ### Congruence Classes, Regularity, and Quotient Reductions -/

namespace Congruence

section EquivClass
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- The `θ`-congruence class `[a]_θ = {x : M | θ x a}` of `a : M`. -/
def equivClass (θ : L.Congruence M) (a : M) : Set M := {x : M | θ x a}

theorem equivClass_def (θ : L.Congruence M) (a : M) : equivClass θ a = {x : M | θ x a} := by rfl

@[simp, grind =] theorem mem_equivClass_iff {θ : L.Congruence M} {a x : M} :
    x ∈ equivClass θ a ↔ θ x a := Iff.rfl

/-- Every element `a` belongs to its own `θ`-congruence class `equivClass θ a`. -/
theorem self_mem_equivClass (θ : L.Congruence M) (a : M) : a ∈ equivClass θ a := θ.refl a

/-- Every `θ`-congruence class is nonempty. -/
theorem equivClass_nonempty (θ : L.Congruence M) (a : M) : (equivClass θ a).Nonempty :=
  ⟨a, θ.refl a⟩

/-- Monotonicity of congruence classes with respect to congruence inclusion `θ ≤ φ`. -/
theorem equivClass_mono {θ φ : L.Congruence M} (h : θ ≤ φ) (a : M) :
    equivClass θ a ⊆ equivClass φ a := fun _ hx ↦ h hx

/-- Two congruence classes `equivClass θ a` and `equivClass θ b` are equal iff `θ a b`. -/
@[simp, grind =] theorem equivClass_eq_iff {θ : L.Congruence M} {a b : M} :
    equivClass θ a = equivClass θ b ↔ θ a b :=
  ⟨fun h ↦ by simpa only [mem_equivClass_iff] using (Set.ext_iff.mp h a).mp (θ.refl a),
   fun hab ↦ Set.ext fun x ↦ ⟨fun hxa ↦ θ.trans hxa hab, fun hxb ↦ θ.trans hxb (θ.symm hab)⟩⟩

/-- Congruence class of `a` under `⊥` is the singleton `{a}`. -/
@[simp] theorem equivClass_bot (a : M) : equivClass (⊥ : L.Congruence M) a = {a} :=
  Set.ext fun _ ↦ Iff.rfl

/-- Congruence class of `a` under `⊤` is `Set.univ`. -/
@[simp] theorem equivClass_top (a : M) : equivClass (⊤ : L.Congruence M) a = Set.univ :=
  Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩

/-- Congruence class of `a` under `θ ⊓ φ` is the intersection of the classes. -/
@[simp] theorem equivClass_inf (θ φ : L.Congruence M) (a : M) :
    equivClass (θ ⊓ φ) a = equivClass θ a ∩ equivClass φ a := by rfl

/-- Congruence class under pullback `φ.comap f` equals the preimage
`f ⁻¹' equivClass φ (f a)`. -/
theorem equivClass_comap (f : M →[L] N) (φ : L.Congruence N) (a : M) :
    equivClass (φ.comap f) a = f ⁻¹' equivClass φ (f a) := by rfl

/-- Along a surjective `L`-homomorphism `f : M →[L] N`, preimages of `θ, φ`-classes at `f a` agree
iff the classes at `f a` agree. -/
theorem equivClass_comap_eq_iff_of_surjective {f : M →[L] N} (hf : Function.Surjective f)
    {θ φ : L.Congruence N} {a : M} :
    equivClass (θ.comap f) a = equivClass (φ.comap f) a ↔
      equivClass θ (f a) = equivClass φ (f a) := by
  rw [equivClass_comap, equivClass_comap]; exact hf.preimage_injective.eq_iff

/-- If `equivClass θ a = equivClass φ a`, then `equivClass (θ ⊔ φ) a = equivClass φ a`. -/
theorem equivClass_sup_eq_right {θ φ : L.Congruence M} {a : M}
    (h : equivClass θ a = equivClass φ a) : equivClass (θ ⊔ φ) a = equivClass φ a := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (equivClass_mono le_sup_right a)
  suffices ∀ w : M, Relation.ReflTransGen (fun u v ↦ θ u v ∨ φ u v) a w → w ∈ equivClass φ a from
    this x (_root_.FirstOrder.Language.Congruence.sup_rel_iff_reflTransGen.mp ((θ ⊔ φ).symm hx))
  intro w hchain; induction hchain with
  | refl => exact φ.refl a
  | @tail u v _ hs ih =>
    rcases hs with hθuv | hφuv
    · have hua : θ u a := mem_equivClass_iff.mp (h.symm ▸ ih)
      have hva : v ∈ equivClass θ a := θ.trans (θ.symm hθuv) hua
      rwa [h] at hva
    · exact φ.trans (φ.symm hφuv) ih

/-- Congruence class of `φ.quotMk a` under `quotCongruence h` (`φ ≤ ψ`) pulls back to
`equivClass ψ a`. -/
theorem mem_equivClass_quotCongruence_quotMk {φ ψ : L.Congruence M} (h : φ ≤ ψ) (a x : M) :
    φ.quotMk x ∈ equivClass (_root_.FirstOrder.Language.Congruence.quotCongruence h) (φ.quotMk a) ↔
      x ∈ equivClass ψ a :=
  _root_.FirstOrder.Language.Congruence.quotCongruence_quotMk h x a

/-- The congruence class at a closed constant term `c : L.Term Empty` coincides with
`constClass θ c`. -/
@[simp] theorem equivClass_realize_empty (θ : L.Congruence M) (c : L.Term Empty) :
    equivClass θ (c.realize Empty.elim) = constClass θ c :=
  Set.ext fun _ ↦ by simp only [mem_equivClass_iff, mem_constClass_iff]
end EquivClass

end Congruence

section RegularAndWeaklyRegular
/-- An `L`-structure `M` is *regular* if every congruence on `M` is uniquely determined by any
single congruence class: `Congruence.equivClass θ a = Congruence.equivClass φ a → θ = φ`. -/
def IsRegularStructure (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (a : M) (θ φ : L.Congruence M), Congruence.equivClass θ a = Congruence.equivClass φ a → θ = φ

theorem isRegularStructure_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsRegularStructure L M =
      ∀ (a : M) (θ φ : L.Congruence M),
        Congruence.equivClass θ a = Congruence.equivClass φ a → θ = φ := by rfl

@[grind =] theorem isRegularStructure_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] : IsRegularStructure L M ↔
      ∀ (a : M) (θ φ : L.Congruence M),
        Congruence.equivClass θ a = Congruence.equivClass φ a → θ = φ := Iff.rfl

/-- A class `K` of bundled `L`-structures is *regular* if every `A ∈ K` is regular. -/
def IsRegularClass {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ A ∈ K, IsRegularStructure L A

theorem isRegularClass_def {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) :
    IsRegularClass K = ∀ A ∈ K, IsRegularStructure L A := by rfl

@[grind =] theorem isRegularClass_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} :
    IsRegularClass K ↔ ∀ A ∈ K, IsRegularStructure L A := Iff.rfl

/-- Every regular `L`-structure is weakly regular at every closed term `c : L.Term Empty`. -/
theorem IsRegularStructure.isWeaklyRegularAt {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hM : IsRegularStructure L M) (c : L.Term Empty) : IsWeaklyRegularAt L M c :=
  isWeaklyRegularAt_iff.mpr fun θ φ h ↦
    hM (c.realize Empty.elim) θ φ (by simp only [Congruence.equivClass_realize_empty, h])

/-- Every regular class `K` is weakly regular at every closed term `c : L.Term Empty`. -/
theorem IsRegularClass.isWeaklyRegularClassAt {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} (hK : IsRegularClass K) (c : L.Term Empty) :
    IsWeaklyRegularClassAt K c :=
  isWeaklyRegularClassAt_iff.mpr fun A hA ↦ (hK A hA).isWeaklyRegularAt c

/-- Regularity descends along surjective `L`-homomorphisms `f : M →[L] N`. -/
theorem IsRegularStructure.of_surjective {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {f : M →[L] N} (hf : Function.Surjective f)
    (hM : IsRegularStructure L M) : IsRegularStructure L N := fun b θ φ h ↦ by
  obtain ⟨a, rfl⟩ := hf b
  exact Congruence.comap_injective_of_surjective hf <|
    hM a (θ.comap f) (φ.comap f) ((Congruence.equivClass_comap_eq_iff_of_surjective hf).mpr h)

/-- Regularity is invariant under `L`-isomorphisms `e : M ≃[L] N`. -/
theorem Equiv.isRegularStructure_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    IsRegularStructure L M ↔ IsRegularStructure L N :=
  ⟨IsRegularStructure.of_surjective (f := e.toHom) e.surjective,
   IsRegularStructure.of_surjective (f := e.symm.toHom) e.symm.surjective⟩

/-- Pointed weak regularity at `c` is invariant under `L`-isomorphisms `e : M ≃[L] N`. -/
theorem Equiv.isWeaklyRegularAt_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) {c : L.Term Empty} :
    IsWeaklyRegularAt L M c ↔ IsWeaklyRegularAt L N c :=
  ⟨IsWeaklyRegularAt.of_surjective (f := e.toHom) e.surjective,
   IsWeaklyRegularAt.of_surjective (f := e.symm.toHom) e.symm.surjective⟩

private lemma le_of_equivClass_eq_via_quotient {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {a : M} {θ φ : L.Congruence M} (h : Congruence.equivClass θ a = Congruence.equivClass φ a)
    (hQ : ∀ η : L.Congruence φ.Quotient,
      Congruence.equivClass η (φ.quotMk a) = {φ.quotMk a} → η = ⊥) :
    θ ≤ φ := by
  have hsup : Congruence.equivClass (θ ⊔ φ) a = Congruence.equivClass φ a :=
    Congruence.equivClass_sup_eq_right h
  let η : L.Congruence φ.Quotient := Congruence.quotCongruence (le_sup_right : φ ≤ θ ⊔ φ)
  have hη : Congruence.equivClass η (φ.quotMk a) = {φ.quotMk a} := by
    ext q; induction q using Congruence.induction_on with | h x
    rw [Congruence.mem_equivClass_iff, Set.mem_singleton_iff]
    change Congruence.quotCongruence _ (φ.quotMk x) (φ.quotMk a) ↔ φ.quotMk x = φ.quotMk a
    rw [Congruence.quotCongruence_quotMk, φ.quotMk_eq_iff, ← Congruence.mem_equivClass_iff, hsup,
      Congruence.mem_equivClass_iff]
  have hbot := hQ η hη
  intro x y hxy
  have hq : η (φ.quotMk x) (φ.quotMk y) :=
    (Congruence.quotCongruence_quotMk le_sup_right x y).mpr (le_sup_left (a := θ) hxy)
  rw [hbot, Congruence.bot_rel, φ.quotMk_eq_iff] at hq; exact hq

/-- On any quotient-closed class `K`, `IsRegularClass K` holds iff singleton congruence classes
force `θ = ⊥` across `K`. -/
theorem isRegularClass_iff_of_quotient_closed {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)}
    (hq : ∀ A ∈ K, ∀ φ : L.Congruence A, Bundled.of (c := L.Structure) φ.Quotient ∈ K) :
    IsRegularClass K ↔
      ∀ A ∈ K, ∀ (a : A) (θ : L.Congruence A), Congruence.equivClass θ a = {a} → θ = ⊥ :=
  ⟨fun hK A hA a θ hθ ↦ hK A hA a θ ⊥ (hθ.trans (Congruence.equivClass_bot a).symm),
   fun hsing A hA a θ φ h ↦ le_antisymm
     (le_of_equivClass_eq_via_quotient h (hsing _ (hq A hA φ) (φ.quotMk a)))
     (le_of_equivClass_eq_via_quotient h.symm (hsing _ (hq A hA θ) (θ.quotMk a)))⟩

/-- On any quotient-closed class `K`, `IsWeaklyRegularClassAt K c` holds iff singleton `c`-classes
`Congruence.constClass θ c = {c.realize Empty.elim}` force `θ = ⊥` across `K`. -/
theorem isWeaklyRegularClassAt_iff_of_quotient_closed {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {c : L.Term Empty}
    (hq : ∀ A ∈ K, ∀ φ : L.Congruence A, Bundled.of (c := L.Structure) φ.Quotient ∈ K) :
    IsWeaklyRegularClassAt K c ↔ ∀ A ∈ K, ∀ θ : L.Congruence A,
      Congruence.constClass θ c = {c.realize Empty.elim} → θ = ⊥ := by
  refine ⟨fun hK A hA θ hθ ↦
    isWeaklyRegularAt_iff.mp (isWeaklyRegularClassAt_iff.mp hK A hA) θ ⊥
      (hθ.trans (Congruence.constClass_bot c).symm),
    fun hsing ↦ isWeaklyRegularClassAt_iff.mpr fun A hA ↦
      isWeaklyRegularAt_iff.mpr fun θ φ h ↦ ?_⟩
  have hqc : ∀ ψ : L.Congruence A,
      ψ.quotMk (c.realize Empty.elim) = (c.realize Empty.elim : ψ.Quotient) := fun ψ ↦ by
    rw [← HomClass.realize_term ψ.quotMk]; exact congrArg c.realize (funext fun e ↦ Empty.elim e)
  have heq : Congruence.equivClass θ (c.realize Empty.elim) =
      Congruence.equivClass φ (c.realize Empty.elim) := by
    simp only [Congruence.equivClass_realize_empty, h]
  exact le_antisymm
    (le_of_equivClass_eq_via_quotient heq fun η hη ↦
      hsing _ (hq A hA φ) η (by
        rw [hqc φ, Congruence.equivClass_realize_empty] at hη; exact hη))
    (le_of_equivClass_eq_via_quotient heq.symm fun η hη ↦
      hsing _ (hq A hA θ) η (by
        rw [hqc θ, Congruence.equivClass_realize_empty] at hη; exact hη))
end RegularAndWeaklyRegular

/-! ### Csákány's Characterization of Regular Varieties -/

section Csakany
/-- `t : Fin n → L.Term (Fin 3)` is a *Csákány term sequence* on `M` if for all `x, y, z : M`,
`(∀ i, (t i).realize ![x, y, z] = z) ↔ x = y`. -/
def IsCsakanyTermSeqOn (L : Language.{u, v}) (M : Type w) [L.Structure M] {n : ℕ}
    (t : Fin n → L.Term (Fin 3)) : Prop :=
  ∀ x y z : M, (∀ i : Fin n, (t i).realize ![x, y, z] = z) ↔ x = y

theorem isCsakanyTermSeqOn_def (L : Language.{u, v}) (M : Type w) [L.Structure M] {n : ℕ}
    (t : Fin n → L.Term (Fin 3)) : IsCsakanyTermSeqOn L M t =
      ∀ x y z : M, (∀ i : Fin n, (t i).realize ![x, y, z] = z) ↔ x = y := by rfl

@[grind =] theorem isCsakanyTermSeqOn_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {t : Fin n → L.Term (Fin 3)} : IsCsakanyTermSeqOn L M t ↔
      ∀ x y z : M, (∀ i : Fin n, (t i).realize ![x, y, z] = z) ↔ x = y := Iff.rfl

/-- `t : Fin n → L.Term (Fin 3)` is a *Csákány term sequence* for `K` if `IsCsakanyTermSeqOn L A t`
holds for every `A ∈ K`. -/
def IsCsakanyTermSeq {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) {n : ℕ}
    (t : Fin n → L.Term (Fin 3)) : Prop := ∀ A ∈ K, IsCsakanyTermSeqOn L A t

theorem isCsakanyTermSeq_def {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) {n : ℕ}
    (t : Fin n → L.Term (Fin 3)) :
    IsCsakanyTermSeq K t = ∀ A ∈ K, IsCsakanyTermSeqOn L A t := by rfl

@[grind =] theorem isCsakanyTermSeq_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {n : ℕ} {t : Fin n → L.Term (Fin 3)} :
    IsCsakanyTermSeq K t ↔ ∀ A ∈ K, IsCsakanyTermSeqOn L A t := Iff.rfl

/-- On any `M` satisfying `IsCsakanyTermSeqOn L M t`, if `Congruence.equivClass θ b = {b}`,
then `θ = ⊥`. -/
theorem IsCsakanyTermSeqOn.eq_bot_of_equivClass_eq_singleton {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {n : ℕ} {t : Fin n → L.Term (Fin 3)} (ht : IsCsakanyTermSeqOn L M t)
    {b : M} {θ : L.Congruence M} (hb : Congruence.equivClass θ b = {b}) : θ = ⊥ := by
  refine eq_bot_iff.mpr fun x y hxy ↦ Congruence.bot_rel.mpr ((ht x y b).mp fun i ↦ ?_)
  have hdiag : (t i).realize ![x, x, b] = b := (ht x x b).mpr rfl i
  have hrel : θ ((t i).realize ![x, y, b]) b := by
    have hc := θ.realize_term_equiv (t i) (v₁ := ![x, y, b]) (v₂ := ![x, x, b]) fun j ↦ by
      fin_cases j; exacts [θ.refl x, θ.symm hxy, θ.refl b]
    rwa [hdiag] at hc
  have hmem : (t i).realize ![x, y, b] ∈ Congruence.equivClass θ b :=
    Congruence.mem_equivClass_iff.mpr hrel
  exact Set.mem_singleton_iff.mp (hb ▸ hmem)

/-- **Csákány Sufficiency on Quotient-Closed Classes**: if `K` is closed under congruence quotients
and admits a Csákány term sequence `t`, then `IsRegularClass K`. -/
theorem isRegularClass_of_isCsakanyTermSeq_of_quotient_closed {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)}
    (hq : ∀ A ∈ K, ∀ φ : L.Congruence A, Bundled.of (c := L.Structure) φ.Quotient ∈ K)
    {n : ℕ} {t : Fin n → L.Term (Fin 3)} (ht : IsCsakanyTermSeq K t) : IsRegularClass K :=
  (isRegularClass_iff_of_quotient_closed hq).mpr fun A hA _ _ hθ ↦
    (ht A hA).eq_bot_of_equivClass_eq_singleton hθ

/-- If an equational variety `V` admits a Csákány term sequence `t`, then `IsRegularClass V`. -/
theorem IsCsakanyTermSeq.isRegularClass_of_isEquationalVariety {L : Language.{u, v}}
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V) {n : ℕ}
    {t : Fin n → L.Term (Fin 3)} (ht : IsCsakanyTermSeq V t) : IsRegularClass V :=
  isRegularClass_of_isCsakanyTermSeq_of_quotient_closed (fun _ hA φ ↦ hV.quotient_mem hA φ) ht

/-- If `classHSP K` admits a Csákány term sequence `t`, then `IsRegularClass (classHSP K)`. -/
theorem IsCsakanyTermSeq.isRegularClass_classHSP {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {n : ℕ} {t : Fin n → L.Term (Fin 3)}
    (ht : IsCsakanyTermSeq (classHSP K) t) : IsRegularClass (classHSP K) :=
  isRegularClass_of_isCsakanyTermSeq_of_quotient_closed (fun _ hA χ ↦ quotient_mem_classHSP hA χ) ht

private def finFreeHomReg {L : Language.{u, v}}
    (K : Set (Bundled.{max u w} L.Structure)) {k : ℕ} (r : ℕ) (τ : Fin k → Fin r) :
    FreeAlgebra K (ULift.{max u w} (Fin k)) →[L] FreeAlgebra K (ULift.{max u w} (Fin r)) :=
  FreeAlgebra.lift (fun _ _ ht ↦ FreeAlgebra.satisfiesEquation_of_equationalCongruence _ ht)
    (FreeAlgebra.iot K _ ∘ fun i ↦ ULift.up (τ i.down))

private lemma realize_relabel_eq_of_ker_finFreeHomReg {L : Language.{u, v}}
    {K : Set (Bundled.{max u w} L.Structure)} {k r : ℕ} (τ : Fin k → Fin r)
    {s₁ s₂ : L.Term (ULift.{max u w} (Fin k))} {A : Bundled.{max u w} L.Structure} (hA : A ∈ K)
    (h : Congruence.ker (finFreeHomReg K r τ)
      (FreeAlgebra.quotMk K _ s₁) (FreeAlgebra.quotMk K _ s₂)) (ν : Fin r → A) :
    (s₁.relabel ULift.down).realize (ν ∘ τ) = (s₂.relabel ULift.down).realize (ν ∘ τ) := by
  rw [Congruence.ker_rel, finFreeHomReg, FreeAlgebra.lift_quotMk, FreeAlgebra.lift_quotMk,
    ← Term.realize_relabel, ← Term.realize_relabel, FreeAlgebra.realize_iot,
    FreeAlgebra.realize_iot] at h
  simpa only [Term.realize_relabel, Function.comp_def] using
    FreeAlgebra.quotMk_eq_iff.mp h A hA (ν ∘ ULift.down)

private lemma exists_fin_principal_cover_of_equivClass_eq {L : Language.{u, v}} {F : Type*}
    [L.Structure F] {x₀ y₀ b₀ : F}
    (hreg : ∀ θ φ : L.Congruence F,
      Congruence.equivClass θ b₀ = Congruence.equivClass φ b₀ → θ = φ) :
    ∃ (n : ℕ) (_ : 0 < n) (w : Fin n → F),
      (∀ i, Congruence.principal (L := L) x₀ y₀ (w i) b₀) ∧
      Congruence.principal (L := L) x₀ y₀ ≤ ⨆ i, Congruence.principal (L := L) (w i) b₀ := by
  classical
  let φ : L.Congruence F := Congruence.principal x₀ y₀
  let C : Set (L.Congruence F) := {ψ | ∃ u : F, φ u b₀ ∧ ψ = Congruence.principal u b₀}
  have hcls : Congruence.equivClass (sSup C) b₀ = Congruence.equivClass φ b₀ := by
    refine Set.Subset.antisymm ?_ fun u hu ↦ Congruence.mem_equivClass_iff.mpr <|
      le_sSup (s := C) ⟨u, Congruence.mem_equivClass_iff.mp hu, rfl⟩
        (Congruence.self_principal u b₀)
    refine Congruence.equivClass_mono (sSup_le fun ψ hψ ↦ ?_) b₀
    rcases hψ with ⟨u, hu, rfl⟩; exact Congruence.principal_le_iff.mpr hu
  have hle : φ ≤ sSup C := (hreg (sSup C) φ hcls).symm.le
  obtain ⟨S₀, hS₀C, hle_sup⟩ :=
    (isCompactElement_iff_exists_le_sSup_of_le_sSup φ).mp
      (Congruence.isCompactElement_principal x₀ y₀) C hle
  let S : Finset (L.Congruence F) := insert (Congruence.principal b₀ b₀) S₀
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨_, Finset.mem_insert_self _ _⟩
  let e : Fin S.card ≃ S := S.equivFin.symm
  have hex : ∀ i : Fin S.card, ∃ u : F, φ u b₀ ∧ (e i).val = Congruence.principal u b₀ := fun i ↦ by
    rcases Finset.mem_insert.mp (e i).property with hmem | hmem
    · exact ⟨b₀, φ.refl b₀, hmem⟩
    · exact hS₀C hmem
  choose w hwφ hw_eq using hex
  refine ⟨S.card, hpos, w, hwφ, hle_sup.trans (Finset.sup_le_iff.mpr fun ψ hψ ↦ ?_)⟩
  let qS : S := ⟨ψ, Finset.mem_insert_of_mem hψ⟩
  let i : Fin S.card := e.symm qS
  have hψ_eq : ψ = (e i).val := congrArg Subtype.val (e.apply_symm_apply qS).symm
  rw [id_eq, hψ_eq, hw_eq i]
  exact le_iSup (fun j ↦ Congruence.principal (L := L) (w j) b₀) i

/-- **Csákány's Regular Variety Theorem**: over an algebraic language `L`, an equational variety `V`
in universe `max u w` is regular if and only if `V` admits a positive-length Csákány term sequence
`t : Fin n → L.Term (Fin 3)`. -/
theorem IsEquationalVariety.isRegularClass_iff {L : Language.{u, v}} [L.IsAlgebraic]
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V) :
    IsRegularClass V ↔
      ∃ (n : ℕ) (_ : 0 < n) (t : Fin n → L.Term (Fin 3)), IsCsakanyTermSeq V t := by
  refine ⟨fun hreg ↦ ?_, fun ⟨_, _, _, ht⟩ ↦ ht.isRegularClass_of_isEquationalVariety hV⟩
  let V3 := ULift.{max u w} (Fin 3); let F := FreeAlgebra V V3
  have hF_mem : Bundled.of (c := L.Structure) F ∈ V :=
    (Set.ext_iff.mp (isEquationalVariety_iff_eq_classHSP.mp hV) _).mpr
      (freeAlgebra_mem_classHSP V V3)
  let x₀ : F := FreeAlgebra.iot V V3 (ULift.up 0)
  let y₀ : F := FreeAlgebra.iot V V3 (ULift.up 1)
  let z₀ : F := FreeAlgebra.iot V V3 (ULift.up 2)
  obtain ⟨n, hn, w, hwφ, hle⟩ := exists_fin_principal_cover_of_equivClass_eq
    (x₀ := x₀) (y₀ := y₀) (b₀ := z₀) (fun θ φ h ↦ hreg _ hF_mem z₀ θ φ h)
  choose s₀ hs₀ using fun i ↦ FreeAlgebra.quotMk_surjective V V3 (w i)
  refine ⟨n, hn, fun i ↦ (s₀ i).relabel ULift.down, fun A hA x y z ↦ ⟨fun heq ↦ ?_, ?_⟩⟩
  · let ν : F →[L] A := FreeAlgebra.liftOfMem hA
      fun idx ↦ match idx.down with | 0 => x | 1 => y | 2 => z
    have hsup_le : (⨆ i, Congruence.principal (L := L) (w i) z₀) ≤ Congruence.ker ν :=
      iSup_le fun i ↦ Congruence.principal_le_iff.mpr <| by
        rw [Congruence.ker_rel, ← hs₀ i, FreeAlgebra.liftOfMem_quotMk]
        have heval :
            (s₀ i).realize (fun idx : V3 ↦ match idx.down with | 0 => x | 1 => y | 2 => z) =
              ((s₀ i).relabel ULift.down).realize ![x, y, z] := by
          rw [Term.realize_relabel]; refine congrArg (s₀ i).realize (funext fun ⟨k⟩ ↦ ?_)
          fin_cases k <;> rfl
        exact heval.trans (heq i)
    exact (Congruence.ker_rel ν).mp ((hle.trans hsup_le) (Congruence.self_principal x₀ y₀))
  · rintro rfl i
    have hker : Congruence.principal (L := L) x₀ y₀ ≤
        Congruence.ker (finFreeHomReg V 2 ![0, 0, 1]) :=
      Congruence.principal_le_iff.mpr ((Congruence.ker_rel _).mpr rfl)
    have hEq := realize_relabel_eq_of_ker_finFreeHomReg ![0, 0, 1] hA
      (s₁ := s₀ i) (s₂ := Term.var (ULift.up 2)) (hs₀ i ▸ hker (hwφ i)) ![x, z]
    have hfn : (![x, z] ∘ (![0, 0, 1] : Fin 3 → Fin 2)) = ![x, x, z] :=
      funext fun j ↦ by fin_cases j <;> rfl
    rw [hfn] at hEq; exact hEq

/-- Csákány's regularity characterization for `classHSP K` over an algebraic language `L`. -/
theorem isRegularClass_classHSP_iff {L : Language.{u, v}} [L.IsAlgebraic]
    (K : Set (Bundled.{max u w} L.Structure)) :
    IsRegularClass (classHSP K) ↔
      ∃ (n : ℕ) (_ : 0 < n) (t : Fin n → L.Term (Fin 3)), IsCsakanyTermSeq (classHSP K) t :=
  IsEquationalVariety.isRegularClass_iff (isEquationalVariety_classHSP K)
end Csakany

/-! ### Chajda–Eigenthaler–Länger Characterization of Permutable Weakly Regular Varieties -/

section PermutableWeaklyRegular
/-- Binary terms `tbin : Fin n → L.Term (Fin 2)` and reconstruction term
`trecon : L.Term (Fin (n + 2))` form *permutable weakly regular terms at `c`* on `M` if:
(1) `tbin i (x, x) = c_M`, (2) `trecon(x, y, tbin(x, y)) = x`, and (3) `trecon(x, y, c_M) = y`. -/
def IsPermutableWeaklyRegularTermsOn (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (c : L.Term Empty) {n : ℕ} (tbin : Fin n → L.Term (Fin 2))
    (trecon : L.Term (Fin (n + 2))) : Prop :=
  (∀ (i : Fin n) (x : M), (tbin i).realize ![x, x] = c.realize Empty.elim) ∧
  (∀ x y : M, trecon.realize (Fin.cons x (Fin.cons y fun i ↦ (tbin i).realize ![x, y])) = x) ∧
  (∀ x y : M, trecon.realize (Fin.cons x (Fin.cons y fun _ ↦ c.realize Empty.elim)) = y)

theorem isPermutableWeaklyRegularTermsOn_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (c : L.Term Empty) {n : ℕ} (tbin : Fin n → L.Term (Fin 2)) (trecon : L.Term (Fin (n + 2))) :
    IsPermutableWeaklyRegularTermsOn L M c tbin trecon =
      ((∀ (i : Fin n) (x : M), (tbin i).realize ![x, x] = c.realize Empty.elim) ∧
       (∀ x y : M, trecon.realize (Fin.cons x (Fin.cons y fun i ↦ (tbin i).realize ![x, y])) = x) ∧
       (∀ x y : M, trecon.realize (Fin.cons x (Fin.cons y fun _ ↦ c.realize Empty.elim)) = y)) := by
  rfl

@[grind =] theorem isPermutableWeaklyRegularTermsOn_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {c : L.Term Empty} {n : ℕ} {tbin : Fin n → L.Term (Fin 2)}
    {trecon : L.Term (Fin (n + 2))} :
    IsPermutableWeaklyRegularTermsOn L M c tbin trecon ↔
      (∀ (i : Fin n) (x : M), (tbin i).realize ![x, x] = c.realize Empty.elim) ∧
      (∀ x y : M, trecon.realize (Fin.cons x (Fin.cons y fun i ↦ (tbin i).realize ![x, y])) = x) ∧
      (∀ x y : M, trecon.realize (Fin.cons x (Fin.cons y fun _ ↦ c.realize Empty.elim)) = y) :=
  Iff.rfl

/-- `(tbin, trecon)` forms *permutable weakly regular terms at `c`* across `K` if
`IsPermutableWeaklyRegularTermsOn L A c tbin trecon` holds for every `A ∈ K`. -/
def IsPermutableWeaklyRegularTerms {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure))
    (c : L.Term Empty) {n : ℕ} (tbin : Fin n → L.Term (Fin 2))
    (trecon : L.Term (Fin (n + 2))) : Prop :=
  ∀ A ∈ K, IsPermutableWeaklyRegularTermsOn L A c tbin trecon

theorem isPermutableWeaklyRegularTerms_def {L : Language.{u, v}}
    (K : Set (Bundled.{w} L.Structure)) (c : L.Term Empty) {n : ℕ}
    (tbin : Fin n → L.Term (Fin 2)) (trecon : L.Term (Fin (n + 2))) :
    IsPermutableWeaklyRegularTerms K c tbin trecon =
      ∀ A ∈ K, IsPermutableWeaklyRegularTermsOn L A c tbin trecon := by rfl

@[grind =] theorem isPermutableWeaklyRegularTerms_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {c : L.Term Empty} {n : ℕ}
    {tbin : Fin n → L.Term (Fin 2)} {trecon : L.Term (Fin (n + 2))} :
    IsPermutableWeaklyRegularTerms K c tbin trecon ↔
      ∀ A ∈ K, IsPermutableWeaklyRegularTermsOn L A c tbin trecon := Iff.rfl

/-- Syntactic Mal'cev term `trecon(x₀, x₂, tbin₀(x₀, x₁), ..., tbin_{n-1}(x₀, x₁))` constructed
from `(tbin, trecon)`. -/
def permutableWeaklyRegularMaltsevTerm {L : Language.{u, v}} {n : ℕ}
    (tbin : Fin n → L.Term (Fin 2)) (trecon : L.Term (Fin (n + 2))) : L.Term (Fin 3) :=
  trecon.subst (Fin.cons (Term.var 0) (Fin.cons (Term.var 2) fun i ↦ (tbin i).relabel ![0, 1]))

theorem permutableWeaklyRegularMaltsevTerm_def {L : Language.{u, v}} {n : ℕ}
    (tbin : Fin n → L.Term (Fin 2)) (trecon : L.Term (Fin (n + 2))) :
    permutableWeaklyRegularMaltsevTerm tbin trecon =
      trecon.subst
        (Fin.cons (Term.var 0) (Fin.cons (Term.var 2) fun i ↦ (tbin i).relabel ![0, 1])) := by rfl

@[simp, grind =] theorem realize_permutableWeaklyRegularMaltsevTerm {L : Language.{u, v}}
    {M : Type w} [L.Structure M] {n : ℕ} (tbin : Fin n → L.Term (Fin 2))
    (trecon : L.Term (Fin (n + 2))) (v : Fin 3 → M) :
    (permutableWeaklyRegularMaltsevTerm tbin trecon).realize v =
      trecon.realize (Fin.cons (v 0) (Fin.cons (v 2) fun i ↦ (tbin i).realize ![v 0, v 1])) := by
  rw [permutableWeaklyRegularMaltsevTerm_def, Term.realize_subst]
  refine congrArg trecon.realize (funext (Fin.cases rfl (Fin.cases rfl fun i ↦ ?_)))
  simp only [Fin.cons_succ, Term.realize_relabel]
  exact congrArg (tbin i).realize (funext fun j ↦ by fin_cases j <;> rfl)

private def pwrFinEqs {L : Language.{u, v}} (c : L.Term Empty) {n : ℕ}
    (tbin : Fin n → L.Term (Fin 2)) (trecon : L.Term (Fin (n + 2))) : Set L.FinEquation :=
  Set.range (fun i : Fin n ↦
    (⟨1, (tbin i).relabel ![0, 0], c.relabel Empty.elim⟩ : L.FinEquation)) ∪
  {⟨2, trecon.subst (Fin.cons (Term.var 0) (Fin.cons (Term.var 1) tbin)), Term.var 0⟩,
   ⟨2, trecon.subst (Fin.cons (Term.var 0) (Fin.cons (Term.var 1) fun _ ↦ c.relabel Empty.elim)),
     Term.var 1⟩}

private lemma isPermutableWeaklyRegularTermsOn_iff_pwrFinEqs {L : Language.{u, v}}
    {M : Type w} [L.Structure M] {c : L.Term Empty} {n : ℕ} {tbin : Fin n → L.Term (Fin 2)}
    {trecon : L.Term (Fin (n + 2))} :
    IsPermutableWeaklyRegularTermsOn L M c tbin trecon ↔
      ∀ e ∈ pwrFinEqs c tbin trecon, SatisfiesEquation M e.2.1 e.2.2 := by
  have hc : ∀ {k : ℕ} (u : Fin k → M), (c.relabel Empty.elim).realize u = c.realize Empty.elim :=
    fun u ↦ by rw [Term.realize_relabel]; exact congrArg c.realize (funext fun e ↦ Empty.elim e)
  have ht2 : ∀ u : Fin 2 → M, ![u 0, u 1] = u := fun u ↦ funext fun j ↦ by fin_cases j <;> rfl
  let seq₁ : Fin (n + 2) → L.Term (Fin 2) := Fin.cons (Term.var 0) (Fin.cons (Term.var 1) tbin)
  let seq₂ : Fin (n + 2) → L.Term (Fin 2) :=
    Fin.cons (Term.var 0) (Fin.cons (Term.var 1) fun _ ↦ c.relabel Empty.elim)
  have hcons₁ : ∀ u : Fin 2 → M, (fun k ↦ (seq₁ k).realize u) =
      Fin.cons (u 0) (Fin.cons (u 1) fun i ↦ (tbin i).realize ![u 0, u 1]) := fun u ↦ by
    refine funext (Fin.cases rfl (Fin.cases rfl fun i ↦ ?_))
    simp only [seq₁, Fin.cons_succ]; rw [ht2 u]
  have hcons₂ : ∀ u : Fin 2 → M, (fun k ↦ (seq₂ k).realize u) =
      Fin.cons (u 0) (Fin.cons (u 1) fun _ ↦ c.realize Empty.elim) := fun u ↦
    funext (Fin.cases rfl (Fin.cases rfl fun _ ↦ by simp only [seq₂, Fin.cons_succ]; exact hc u))
  refine ⟨fun ⟨h1, h2, h3⟩ e he ↦ ?_, fun h ↦ ⟨fun i x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
  · rcases he with ⟨i, rfl⟩ | (rfl | rfl)
    · exact satisfiesEquation_iff.mpr fun u ↦ by
        rw [Term.realize_relabel, hc u]
        have hu : (u ∘ (![0, 0] : Fin 2 → Fin 1)) = ![u 0, u 0] :=
          funext fun j ↦ by fin_cases j <;> rfl
        rw [hu]; exact h1 i (u 0)
    · exact satisfiesEquation_iff.mpr fun u ↦ by
        rw [Term.realize_subst, hcons₁ u]; exact h2 (u 0) (u 1)
    · exact satisfiesEquation_iff.mpr fun u ↦ by
        rw [Term.realize_subst, hcons₂ u]; exact h3 (u 0) (u 1)
  · have h₀ := satisfiesEquation_iff.mp (h _ (.inl ⟨i, rfl⟩)) ![x]
    rw [Term.realize_relabel, hc] at h₀
    have hx : (![x] ∘ (![0, 0] : Fin 2 → Fin 1)) = ![x, x] :=
      funext fun j ↦ by fin_cases j <;> rfl
    rwa [hx] at h₀
  · have h₀ := satisfiesEquation_iff.mp (h _ (.inr (.inl rfl))) ![x, y]
    rwa [Term.realize_subst, hcons₁ (![x, y])] at h₀
  · have h₀ := satisfiesEquation_iff.mp (h _ (.inr (.inr rfl))) ![x, y]
    rwa [Term.realize_subst, hcons₂ (![x, y])] at h₀

namespace IsPermutableWeaklyRegularTermsOn
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {c : L.Term Empty} {n : ℕ}
  {tbin : Fin n → L.Term (Fin 2)} {trecon : L.Term (Fin (n + 2))}

/-- Diagonal identity `(tbin i).realize ![x, x] = c.realize Empty.elim`. -/
theorem realize_tbin_self (h : IsPermutableWeaklyRegularTermsOn L M c tbin trecon)
    (i : Fin n) (x : M) : (tbin i).realize ![x, x] = c.realize Empty.elim := h.1 i x

/-- Left reconstruction identity `trecon(x, y, tbin(x, y)) = x`. -/
theorem realize_trecon_tbin (h : IsPermutableWeaklyRegularTermsOn L M c tbin trecon) (x y : M) :
    trecon.realize (Fin.cons x (Fin.cons y fun i ↦ (tbin i).realize ![x, y])) = x := h.2.1 x y

/-- Constant reconstruction identity `trecon(x, y, c_M, ..., c_M) = y`. -/
theorem realize_trecon_const (h : IsPermutableWeaklyRegularTermsOn L M c tbin trecon) (x y : M) :
    trecon.realize (Fin.cons x (Fin.cons y fun _ ↦ c.realize Empty.elim)) = y := h.2.2 x y

private lemma le_of_constClass_eq (h : IsPermutableWeaklyRegularTermsOn L M c tbin trecon)
    {θ φ : L.Congruence M} (heq : Congruence.constClass θ c = Congruence.constClass φ c) :
    θ ≤ φ := by
  intro x y hxy
  have hφ_bin : ∀ i : Fin n, φ ((tbin i).realize ![x, y]) (c.realize Empty.elim) := fun i ↦ by
    have hθ_i : θ ((tbin i).realize ![x, y]) (c.realize Empty.elim) := by
      rw [← h.realize_tbin_self i y]
      exact θ.realize_term_equiv (tbin i) fun j ↦ by fin_cases j; exacts [hxy, θ.refl y]
    rwa [← Congruence.mem_constClass_iff, heq, Congruence.mem_constClass_iff] at hθ_i
  have hrec := φ.realize_term_equiv trecon
    (v₁ := Fin.cons x (Fin.cons y fun i ↦ (tbin i).realize ![x, y]))
    (v₂ := Fin.cons x (Fin.cons y fun _ ↦ c.realize Empty.elim))
    (Fin.cases (φ.refl x) (Fin.cases (φ.refl y) hφ_bin))
  rwa [h.realize_trecon_tbin x y, h.realize_trecon_const x y] at hrec

/-- Pointwise sufficiency (part 1): any `M` admitting permutable weakly regular terms at `c` is
weakly regular at `c` (proved directly on `M` without quotients). -/
theorem isWeaklyRegularAt (h : IsPermutableWeaklyRegularTermsOn L M c tbin trecon) :
    IsWeaklyRegularAt L M c :=
  isWeaklyRegularAt_iff.mpr fun _ _ heq ↦
    le_antisymm (h.le_of_constClass_eq heq) (h.le_of_constClass_eq heq.symm)

/-- Chosen syntactic Mal'cev term `p(x, y, z) := trecon(x, z, tbin(x, y))` extracted from
`IsPermutableWeaklyRegularTermsOn L M c tbin trecon`. -/
def maltsevTerm (_ : IsPermutableWeaklyRegularTermsOn L M c tbin trecon) : L.Term (Fin 3) :=
  permutableWeaklyRegularMaltsevTerm tbin trecon

theorem maltsevTerm_def (h : IsPermutableWeaklyRegularTermsOn L M c tbin trecon) :
    h.maltsevTerm = permutableWeaklyRegularMaltsevTerm tbin trecon := by rfl

/-- Pointwise sufficiency (part 2): `permutableWeaklyRegularMaltsevTerm tbin trecon` is a Mal'cev
term on `M`. -/
theorem isMaltsevTermOn (h : IsPermutableWeaklyRegularTermsOn L M c tbin trecon) :
    IsMaltsevTermOn L M (permutableWeaklyRegularMaltsevTerm tbin trecon) :=
  isMaltsevTermOn_iff.mpr fun x z ↦ by
    simp only [realize_permutableWeaklyRegularMaltsevTerm, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨?_, h.realize_trecon_tbin x z⟩
    have hdiag : (fun i : Fin n ↦ (tbin i).realize ![x, x]) = fun _ ↦ c.realize Empty.elim :=
      funext fun i ↦ h.realize_tbin_self i x
    rw [hdiag, h.realize_trecon_const x z]

/-- Specification lemma for `h.maltsevTerm`: `IsMaltsevTermOn L M h.maltsevTerm`. -/
theorem isMaltsevTermOn_maltsevTerm (h : IsPermutableWeaklyRegularTermsOn L M c tbin trecon) :
    IsMaltsevTermOn L M h.maltsevTerm := h.isMaltsevTermOn

/-- Every `L`-structure `M` admitting permutable weakly regular terms at `c` is
congruence-permutable. -/
theorem isCongruencePermutable (h : IsPermutableWeaklyRegularTermsOn L M c tbin trecon) :
    IsCongruencePermutable L M := h.isMaltsevTermOn.isCongruencePermutable
end IsPermutableWeaklyRegularTermsOn

/-- Every `IsPermutableWeaklyRegularTerms K c tbin trecon` persists across `classHSP K`. -/
theorem IsPermutableWeaklyRegularTerms.on_of_mem_classHSP {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {c : L.Term Empty} {n : ℕ}
    {tbin : Fin n → L.Term (Fin 2)} {trecon : L.Term (Fin (n + 2))}
    (ht : IsPermutableWeaklyRegularTerms K c tbin trecon) {B : Bundled.{w} L.Structure}
    (hB : B ∈ classHSP K) : IsPermutableWeaklyRegularTermsOn L B c tbin trecon :=
  isPermutableWeaklyRegularTermsOn_iff_pwrFinEqs.mpr fun e he ↦
    mem_modelsFinEquations_iff.mp (classHSP_subset_modelsFinEquations_finEquationalTheory K hB) e
      (mem_finEquationalTheory_iff.mpr fun A hA ↦
        isPermutableWeaklyRegularTermsOn_iff_pwrFinEqs.mp (ht A hA) e he)

/-- **Chajda–Eigenthaler–Länger Permutable Weakly Regular Variety Theorem (`classHSP` form)**: over
an algebraic language `L`, `classHSP K` is congruence-permutable and weakly regular at `c` if and
only if `K` admits permutable weakly regular terms `(tbin, trecon)` at `c` with `0 < n`. -/
theorem isCongruencePermutable_and_isWeaklyRegular_classHSP_iff {L : Language.{u, v}}
    [L.IsAlgebraic] (K : Set (Bundled.{max u w} L.Structure)) (c : L.Term Empty) :
    IsCongruencePermutableClass (classHSP K) ∧ IsWeaklyRegularClassAt (classHSP K) c ↔
      ∃ (n : ℕ) (_ : 0 < n) (tbin : Fin n → L.Term (Fin 2)) (trecon : L.Term (Fin (n + 2))),
        IsPermutableWeaklyRegularTerms K c tbin trecon := by
  refine ⟨fun ⟨hperm, hwr⟩ ↦ ?_, fun ⟨n, _, tbin, trecon, ht⟩ ↦
    ⟨isCongruencePermutableClass_iff.mpr fun B hB ↦
      (ht.on_of_mem_classHSP hB).isCongruencePermutable,
     isWeaklyRegularClassAt_iff.mpr fun B hB ↦ (ht.on_of_mem_classHSP hB).isWeaklyRegularAt⟩⟩
  let V2 := ULift.{max u w} (Fin 2); let F2 := FreeAlgebra K V2
  have hF2_mem : Bundled.of (c := L.Structure) F2 ∈ classHSP K := freeAlgebra_mem_classHSP K V2
  let x₀ : F2 := FreeAlgebra.iot K V2 (ULift.up 0)
  let y₀ : F2 := FreeAlgebra.iot K V2 (ULift.up 1)
  let cF2 : F2 := c.realize Empty.elim
  have hF2_wr : ∀ θ φ : L.Congruence F2,
      Congruence.equivClass θ cF2 = Congruence.equivClass φ cF2 → θ = φ :=
    fun θ φ h ↦ isWeaklyRegularAt_iff.mp (isWeaklyRegularClassAt_iff.mp hwr _ hF2_mem) θ φ
      (by simpa only [cF2, Congruence.equivClass_realize_empty] using h)
  obtain ⟨n, hn, w, hwφ, hle⟩ := exists_fin_principal_cover_of_equivClass_eq
    (x₀ := x₀) (y₀ := y₀) (b₀ := cF2) hF2_wr
  choose sbin hsbin using fun i ↦ FreeAlgebra.quotMk_surjective K V2 (w i)
  let tbin : Fin n → L.Term (Fin 2) := fun i ↦ (sbin i).relabel ULift.down
  have hc_quot : FreeAlgebra.quotMk K V2 (c.relabel Empty.elim) = cF2 := by
    rw [← FreeAlgebra.realize_iot (K := K) (α := V2), Term.realize_relabel]
    exact congrArg c.realize (funext fun e ↦ Empty.elim e)
  have htbin_diag : ∀ A ∈ K, ∀ (i : Fin n) (x : A),
      (tbin i).realize ![x, x] = c.realize Empty.elim := fun A hA i x ↦ by
    have hker : Congruence.principal (L := L) x₀ y₀ ≤ Congruence.ker (finFreeHomReg K 1 ![0, 0]) :=
      Congruence.principal_le_iff.mpr ((Congruence.ker_rel _).mpr rfl)
    have hEq := realize_relabel_eq_of_ker_finFreeHomReg ![0, 0] hA
      (s₁ := sbin i) (s₂ := c.relabel Empty.elim)
      (hsbin i ▸ hc_quot.symm ▸ hker (hwφ i)) ![x]
    have hfn : (![x] ∘ (![0, 0] : Fin 2 → Fin 1)) = ![x, x] :=
      funext fun j ↦ by fin_cases j <;> rfl
    rw [hfn] at hEq; refine hEq.trans ?_
    rw [Term.relabel_relabel, Term.realize_relabel]
    exact congrArg c.realize (funext fun e ↦ Empty.elim e)
  have hcg : ∀ (B : Bundled.{max u w} L.Structure), B ∈ classHSP K → ∀ u v : B,
      Congruence.principal (L := L) u v ≤
        ⨆ i, Congruence.principal (L := L) ((tbin i).realize ![u, v]) (c.realize Empty.elim) := by
    intro B hB u v
    have hSat :
        ∀ ⦃t₁ t₂ : L.Term V2⦄, equationalCongruence K V2 t₁ t₂ → SatisfiesEquation B t₁ t₂ :=
      fun _ _ ht ↦ satisfiesEquation_of_finEquationalTheory
        (mem_modelsFinEquations_iff.mp
          (classHSP_subset_modelsFinEquations_finEquationalTheory K hB)) ht
    let ψ : F2 →[L] B := FreeAlgebra.lift hSat fun idx ↦ (![u, v] : Fin 2 → B) idx.down
    have hψc : ψ cF2 = c.realize Empty.elim := by
      rw [← HomClass.realize_term ψ]; exact congrArg c.realize (funext fun e ↦ Empty.elim e)
    have hψw : ∀ i, ψ (w i) = (tbin i).realize ![u, v] := fun i ↦ by
      rw [← hsbin i, FreeAlgebra.lift_quotMk]; dsimp [tbin]; rw [Term.realize_relabel]; rfl
    have hmap := Congruence.map_mono ψ hle
    rw [Congruence.map_principal, Congruence.map_iSup] at hmap
    simpa only [Congruence.map_principal, hψw, hψc,
      show ψ x₀ = u from rfl, show ψ y₀ = v from rfl] using hmap
  let Vn2 := ULift.{max u w} (Fin (n + 2)); let Fn2 := FreeAlgebra K Vn2
  have hFn2_perm : IsCongruencePermutable L Fn2 :=
    isCongruencePermutableClass_iff.mp hperm _ (freeAlgebra_mem_classHSP K Vn2)
  let gx : Fn2 := FreeAlgebra.iot K Vn2 (ULift.up 0)
  let gy : Fn2 := FreeAlgebra.iot K Vn2 (ULift.up 1)
  let gz : Fin n → Fn2 := fun i ↦ FreeAlgebra.iot K Vn2 (ULift.up i.succ.succ)
  let hSatF2 : ∀ ⦃t₁ t₂ : L.Term Vn2⦄,
      equationalCongruence K Vn2 t₁ t₂ → SatisfiesEquation F2 t₁ t₂ :=
    fun _ _ ht ↦ FreeAlgebra.satisfiesEquation_of_equationalCongruence V2 ht
  let valα : Fin (n + 2) → F2 := Fin.cons x₀ (Fin.cons y₀ fun i ↦ (tbin i).realize ![x₀, y₀])
  let valβ : Fin (n + 2) → F2 := Fin.cons x₀ (Fin.cons y₀ fun _ ↦ cF2)
  let πα : Fn2 →[L] F2 := FreeAlgebra.lift hSatF2 fun idx ↦ valα idx.down
  let πβ : Fn2 →[L] F2 := FreeAlgebra.lift hSatF2 fun idx ↦ valβ idx.down
  let α : L.Congruence Fn2 := Congruence.ker πα
  let β : L.Congruence Fn2 := Congruence.ker πβ
  have hxy_sup : (α ⊔ β) gx gy := by
    refine (hcg (Bundled.of Fn2) (freeAlgebra_mem_classHSP K Vn2) gx gy).trans
      (iSup_le fun i ↦ Congruence.principal_le_iff.mpr ?_) (Congruence.self_principal gx gy)
    have hαi : α ((tbin i).realize ![gx, gy]) (gz i) := by
      rw [Congruence.ker_rel, ← HomClass.realize_term πα]
      have hxy_α : πα ∘ ![gx, gy] = ![x₀, y₀] := funext fun j ↦ by fin_cases j <;> rfl
      rw [hxy_α]; rfl
    have hβi : β (gz i) (c.realize Empty.elim) := by
      rw [Congruence.ker_rel, ← HomClass.realize_term πβ]
      exact (congrArg c.realize (funext fun e ↦ Empty.elim e)).symm
    exact (α ⊔ β).trans (le_sup_left (a := α) hαi) (le_sup_right (b := β) hβi)
  obtain ⟨q, hαxq, hβqy⟩ :=
    (Congruence.permutes_iff_sup_eq_relComp.mp (isCongruencePermutable_iff.mp hFn2_perm α β)
      gx gy).mp hxy_sup
  obtain ⟨srec, hsrec⟩ := FreeAlgebra.quotMk_surjective K Vn2 q
  let trecon : L.Term (Fin (n + 2)) := srec.relabel ULift.down
  refine ⟨n, hn, tbin, trecon, fun A hA ↦ ⟨htbin_diag A hA, fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
  · let νA : F2 →[L] A := FreeAlgebra.liftOfMem hA fun idx ↦ (![x, y] : Fin 2 → A) idx.down
    have hq_eq : πα q = x₀ := (Congruence.ker_rel πα).mp (α.symm hαxq)
    rw [← hsrec, FreeAlgebra.lift_quotMk] at hq_eq
    have hν := congrArg νA hq_eq
    rw [← HomClass.realize_term νA] at hν
    refine (Eq.symm ?_).trans hν
    rw [Term.realize_relabel]; refine congrArg srec.realize (funext fun ⟨k⟩ ↦ ?_)
    refine Fin.cases rfl (Fin.cases rfl (fun i ↦ ?_)) k
    simp only [valα, Fin.cons_succ, Function.comp_apply, ← HomClass.realize_term νA]
    exact congrArg (tbin i).realize (funext fun j ↦ by fin_cases j <;> rfl)
  · let νA : F2 →[L] A := FreeAlgebra.liftOfMem hA fun idx ↦ (![x, y] : Fin 2 → A) idx.down
    have hq_eq : πβ q = y₀ := (Congruence.ker_rel πβ).mp hβqy
    rw [← hsrec, FreeAlgebra.lift_quotMk] at hq_eq
    have hν := congrArg νA hq_eq
    rw [← HomClass.realize_term νA] at hν
    refine (Eq.symm ?_).trans hν
    rw [Term.realize_relabel]; refine congrArg srec.realize (funext fun ⟨k⟩ ↦ ?_)
    refine Fin.cases rfl (Fin.cases rfl (fun _ ↦ ?_)) k
    simp only [valβ, Fin.cons_succ, Function.comp_apply, cF2, ← HomClass.realize_term νA]
    exact congrArg c.realize (funext fun e ↦ Empty.elim e)

/-- **Chajda–Eigenthaler–Länger Permutable Weakly Regular Variety Theorem**: over an algebraic
language `L`, an equational variety `V` in universe `max u w` is congruence-permutable and weakly
regular at `c` iff `V` admits permutable weakly regular terms `(tbin, trecon)` at `c` (`0 < n`). -/
theorem IsEquationalVariety.isCongruencePermutable_and_isWeaklyRegular_iff {L : Language.{u, v}}
    [L.IsAlgebraic] {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V)
    (c : L.Term Empty) :
    IsCongruencePermutableClass V ∧ IsWeaklyRegularClassAt V c ↔
      ∃ (n : ℕ) (_ : 0 < n) (tbin : Fin n → L.Term (Fin 2)) (trecon : L.Term (Fin (n + 2))),
        IsPermutableWeaklyRegularTerms V c tbin trecon := by
  conv_lhs => rw [isEquationalVariety_iff_eq_classHSP.mp hV]
  exact isCongruencePermutable_and_isWeaklyRegular_classHSP_iff V c
end PermutableWeaklyRegular

/-! ### Separation Witnesses on Rings and `boolLatChain3` -/

section SeparationModels

private lemma realize_ringMalcevTerm_eq {R : Type w} [Ring R] [Ring.CompatibleRing R]
    (x y z : R) : ringMalcevTerm.realize ![x, y, z] = (x + -y) + z := by
  change ((Term.var 0 + -Term.var 1) + Term.var 2 : Language.ring.Term (Fin 3)).realize ![x, y, z] =
    (x + -y) + z
  simp

private lemma realize_ringSubTerm_eq {R : Type w} [Ring R] [Ring.CompatibleRing R]
    (x y : R) : ringSubTerm.realize ![x, y] = x + -y := by
  change (Term.var 0 + -Term.var 1 : Language.ring.Term (Fin 2)).realize ![x, y] = x + -y
  simp

/-- Single-term Csákány sequence `![ringMalcevTerm]` (`(x₀ + -x₁) + x₂`) over `Language.ring`. -/
def ringCsakanyTerms : Fin 1 → Language.ring.Term (Fin 3) := ![ringMalcevTerm]

theorem ringCsakanyTerms_def : ringCsakanyTerms = ![ringMalcevTerm] := by rfl

@[simp, grind =] theorem ringCsakanyTerms_zero : ringCsakanyTerms 0 = ringMalcevTerm := by rfl

/-- Every associative unital ring `R` with `Ring.CompatibleRing R` satisfies
`IsCsakanyTermSeqOn Language.ring R ringCsakanyTerms`. -/
theorem isCsakanyTermSeqOn_of_compatibleRing (R : Type w) [Ring R] [Ring.CompatibleRing R] :
    IsCsakanyTermSeqOn Language.ring R ringCsakanyTerms := fun x y z ↦ by
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · have h0 := h 0
    rw [ringCsakanyTerms_zero, realize_ringMalcevTerm_eq] at h0
    exact eq_of_sub_eq_zero <| by
      rw [sub_eq_add_neg]; exact add_right_cancel (h0.trans (zero_add z).symm)
  · subst h; rw [Subsingleton.elim i 0, ringCsakanyTerms_zero, realize_ringMalcevTerm_eq,
      add_neg_cancel, zero_add]

/-- Every associative unital ring `R` with `Ring.CompatibleRing R` is a regular structure over
`Language.ring`. -/
theorem isRegularStructure_of_compatibleRing (R : Type w) [Ring R] [Ring.CompatibleRing R] :
    IsRegularStructure Language.ring R := fun a θ φ h ↦ Congruence.ext fun x y ↦ by
  have hiff : ∀ ψ : Language.ring.Congruence R,
      ψ x y ↔ (x + -y) + a ∈ Congruence.equivClass ψ a := fun ψ ↦
    ⟨fun hxy ↦ by
       have hc := ψ.realize_term_equiv ringMalcevTerm (v₁ := ![x, y, a]) (v₂ := ![y, y, a])
         fun j ↦ by fin_cases j; exacts [hxy, ψ.refl y, ψ.refl a]
       rw [realize_ringMalcevTerm_eq, realize_ringMalcevTerm_eq, add_neg_cancel, zero_add] at hc
       exact Congruence.mem_equivClass_iff.mpr hc,
     fun hmem ↦ by
       have hc := ψ.realize_term_equiv (Term.var 0 + -Term.var 2 + Term.var 1 :
         Language.ring.Term (Fin 3)) (v₁ := ![(x + -y) + a, y, a]) (v₂ := ![a, y, a])
         fun j ↦ by fin_cases j; exacts [Congruence.mem_equivClass_iff.mp hmem, ψ.refl y, ψ.refl a]
       simpa [add_assoc] using hc⟩
  rw [hiff θ, h, ← hiff φ]

private lemma exists_ring_of_mem_ringClass_reg {R : Type w} {str : Language.ring.Structure R}
    (hA : Bundled.mk R str ∈ ringClass.{w}) :
    ∃ inst : Ring R, (@Ring.compatibleRingOfRing R
      inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero).toStructure = str :=
  mem_ringClass_iff.mp hA

/-- The equational variety `ringClass` of associative unital rings is regular. -/
theorem isRegularClass_ringClass : IsRegularClass ringClass.{w} := by
  rintro ⟨R, str⟩ hA
  obtain ⟨inst, rfl⟩ := exists_ring_of_mem_ringClass_reg hA
  exact @isRegularStructure_of_compatibleRing R inst (@Ring.compatibleRingOfRing R
    inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero)

/-- Reconstruction term `t(x₀, x₁, z₀) = z₀ + x₁` over `Language.ring`. -/
def ringAddReconTerm : Language.ring.Term (Fin 3) := Term.var 2 + Term.var 1

theorem ringAddReconTerm_def : ringAddReconTerm = Term.var 2 + Term.var 1 := by rfl

@[simp, grind =] theorem realize_ringAddReconTerm (R : Type w) [Ring R] [Ring.CompatibleRing R]
    (v : Fin 3 → R) : ringAddReconTerm.realize v = v 2 + v 1 := by
  rw [ringAddReconTerm_def, Ring.realize_add, Term.realize_var, Term.realize_var]

/-- Every associative unital ring `R` with `Ring.CompatibleRing R` satisfies the
Chajda–Eigenthaler–Länger identities at `0 : Language.ring.Term Empty` via `![ringSubTerm]` and
`ringAddReconTerm`. -/
theorem isPermutableWeaklyRegularTermsOn_of_compatibleRing (R : Type w) [Ring R]
    [Ring.CompatibleRing R] :
    IsPermutableWeaklyRegularTermsOn Language.ring R (0 : Language.ring.Term Empty)
      ![ringSubTerm] ringAddReconTerm :=
  ⟨fun i x ↦ by
     rw [Subsingleton.elim i 0]
     simp only [Matrix.cons_val_zero, realize_ringSubTerm_eq, add_neg_cancel, Ring.realize_zero],
   fun x y ↦ by
     rw [realize_ringAddReconTerm, show (2 : Fin 3) = (0 : Fin 1).succ.succ from rfl,
       show (1 : Fin 3) = (0 : Fin 2).succ from rfl]
     simp only [Fin.cons_succ, Fin.cons_zero, Matrix.cons_val_zero, realize_ringSubTerm_eq,
       add_assoc, neg_add_cancel, add_zero],
   fun x y ↦ by
     rw [realize_ringAddReconTerm, show (2 : Fin 3) = (0 : Fin 1).succ.succ from rfl,
       show (1 : Fin 3) = (0 : Fin 2).succ from rfl]
     simp only [Fin.cons_succ, Fin.cons_zero, Ring.realize_zero, zero_add]⟩

/-- The `3`-element distributive chain `boolLatChain3` over `latLanguage` is *not* regular: the
first-projection kernel and `⊥` share `{e₂}` as the congruence class of the top element `e₂`, yet
differ on `(e₀, e₁)`. -/
theorem not_isRegularStructure_boolLatChain3 : ¬ IsRegularStructure latLanguage boolLatChain3 := by
  intro hreg
  let φ : boolLatChain3 →[latLanguage] BoolLat :=
    (Hom.fst latLanguage BoolLat BoolLat).comp boolLatChain3.subtype.toHom
  let θ : latLanguage.Congruence boolLatChain3 := Congruence.ker φ
  let e₀ : boolLatChain3 := ⟨(⟨false⟩, ⟨false⟩), id⟩
  let e₁ : boolLatChain3 := ⟨(⟨false⟩, ⟨true⟩), fun _ ↦ rfl⟩
  let e₂ : boolLatChain3 := ⟨(⟨true⟩, ⟨true⟩), id⟩
  have hcls : Congruence.equivClass θ e₂ =
      Congruence.equivClass (⊥ : latLanguage.Congruence boolLatChain3) e₂ := by
    ext ⟨⟨⟨a⟩, ⟨b⟩⟩, hab⟩
    have hφ : ∀ q : boolLatChain3, φ q = q.val.1 := fun _ ↦ rfl
    rw [Congruence.mem_equivClass_iff, Congruence.mem_equivClass_iff, Congruence.bot_rel,
      Congruence.ker_rel, hφ, hφ, BoolLat.ext_iff, Subtype.ext_iff, Prod.ext_iff,
      BoolLat.ext_iff, BoolLat.ext_iff]
    exact ⟨fun ha ↦ ⟨ha, hab ha⟩, fun ⟨ha, _⟩ ↦ ha⟩
  have heq := isRegularStructure_iff.mp hreg e₂ θ ⊥ hcls
  have h01 : θ e₀ e₁ := (Congruence.ker_rel φ).mpr rfl
  rw [heq, Congruence.bot_rel] at h01
  exact Bool.false_ne_true (congrArg (fun q : boolLatChain3 ↦ q.val.2.toBool) h01)

/-- The variety `classHSP {Bundled.of BoolLat}` of distributive lattices over `latLanguage` is not
regular. -/
theorem not_isRegularClass_classHSP_boolLat :
    ¬ IsRegularClass (classHSP {Bundled.of (c := latLanguage.Structure) BoolLat}) := by
  intro hreg
  have hmem := subset_classHSP _
    (Set.mem_singleton (Bundled.of (c := latLanguage.Structure) BoolLat))
  exact not_isRegularStructure_boolLatChain3 <|
    isRegularClass_iff.mp hreg (Bundled.of (c := latLanguage.Structure) boolLatChain3)
      ((isEquationalVariety_classHSP _).substructure_mem (prod_mem_classHSP hmem hmem)
        boolLatChain3)

end SeparationModels

end PaperLib.FirstOrder.Language
