/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.RegularCategory.SemiAbelian
public import PaperLib.ModelTheory.UniversalAlgebra.Protomodular
public import TauCeti.ModelTheory.Algebra.Group.Basic

/-!
# Ideal-Determined Varieties, Ursini Terms, and Pointed Semi-Abelian Varieties

Universal-algebraic theory of `0`-ideal terms, `0`-ideals, ideal-determined (BIT) varieties,
syntactic Ursini (`0`-coherent / BIT speciale) terms, pointed varieties, and the Bourn–Janelidze
characterization of semi-abelian varieties over a first-order language `L : Language.{u, v}`,
established unconditionally under standard Lean axioms.

## Main definitions

* `FirstOrder.Language.closedEval`: realization of a closed `L`-term in an `L`-structure.
* `FirstOrder.Language.SplitTerm`: partitioned term `t(x₁, …, xₘ; y₁, …, yₙ)` separating parameter
  variables from ideal variables, with `IsIdealTermIn` and `ClosedSet`.
* `FirstOrder.Language.Variety.IsIdealTerm`, `FirstOrder.Language.Variety.IsZeroIdeal`,
  `FirstOrder.Language.Variety.DeterminesIdeals`: `0`-ideal terms, `0`-ideals, and
  ideal-determining term sets of an equational variety.
* `FirstOrder.Language.Congruence.kerClass`, `FirstOrder.Language.Variety.IsIdealDetermined`:
  congruence `0`-kernel classes and ideal-determined varieties.
* `FirstOrder.Language.UrsiniTerms`, `FirstOrder.Language.SatisfiesUrsiniTerms`,
  `FirstOrder.Language.Variety.HasUrsiniTerms`: syntactic Ursini (`0`-coherent) terms and their
  satisfaction.
* `FirstOrder.Language.Variety.IsPointed`, `FirstOrder.Language.Variety.IsNormalSubalgebra`:
  pointed varieties and normal subalgebras (congruence kernels).
* `FirstOrder.Language.ringUrsiniTerms`, `FirstOrder.Language.groupVariety`,
  `FirstOrder.Language.groupUrsiniTerms`: concrete Ursini terms for unital rings and groups.

## Main results

* `FirstOrder.Language.Variety.IsIdealDetermined.congruenceOrderIso`: Gumm–Ursini order
  isomorphism between congruences and `0`-ideals in any ideal-determined variety.
* `FirstOrder.Language.SatisfiesUrsiniTerms.isBournProtomodular`,
  `FirstOrder.Language.UrsiniTerms.idealCongruence`,
  `FirstOrder.Language.SatisfiesUrsiniTerms.isIdealDetermined`: Bourn-protomodular bridge, explicit
  congruence construction from a `0`-ideal, and Ursini's ideal-determinedness theorem.
* `FirstOrder.Language.Variety.hasZeroObject_iff_exists_isPointed`,
  `FirstOrder.Language.Variety.exists_isSemiAbelian_iff`: zero-object and Bourn–Janelidze
  semi-abelian characterization of pointed varieties admitting Ursini terms.
* `FirstOrder.Language.ringVariety_isIdealDetermined`,
  `FirstOrder.Language.not_exists_isSemiAbelian_ringVariety`,
  `FirstOrder.Language.groupVariety_isIdealDetermined`,
  `FirstOrder.Language.groupVariety_isSemiAbelian`: separation witnesses showing associative unital
  rings are ideal-determined without being semi-abelian, whereas groups are both ideal-determined
  and semi-abelian.

## References

* A. Ursini, *Sulle varietà di algebre con una buona teoria degli ideali*, Bollettino della Unione
  Matematica Italiana (1972).
* H. P. Gumm and A. Ursini, *Ideals in universal algebras*, Algebra Universalis **19** (1984),
  45–54, doi:10.1007/bf01191491.
* G. Janelidze, L. Márki, and W. Tholen, *Semi-abelian categories*, Journal of Pure and Applied
  Algebra **168** (2002), no. 2–3, 367–386, doi:10.1016/s0022-4049(01)00103-7.
* D. Bourn and G. Janelidze, *Characterization of protomodular varieties of universal algebras*,
  Theory and Applications of Categories **11** (2003), no. 6, 143–147, doi:10.70930/tac/1w5r7rpd.
* F. Borceux and D. Bourn, *Mal'cev, Protomodular, Homological and Semi-Abelian Categories*,
  Springer, 2004, doi:10.1007/978-1-4020-1962-3.
* Dali Zangurashvili, *Ideals in BIT speciale varieties*, arXiv:2103.01561 (2021) (source
  licensed under CC BY 4.0).

## Tags

universal algebra, ideal-determined variety, Ursini terms, pointed variety, semi-abelian variety
-/

public section

universe u v w w'
open CategoryTheory CategoryTheory.Limits FirstOrder

namespace FirstOrder.Language

/-! ### Closed Constant Evaluation, Split Terms, and `0`-Ideals -/

section ClosedTermsAndSplitTerms

variable {L : Language.{u, v}}

/-- Realization of a closed term `c : L.Term Empty` in an `L`-structure `M`. -/
@[expose] def closedEval (c : L.Term Empty) (M : Type w) [L.Structure M] : M :=
  c.realize Empty.elim

/-- Definitional equality for `closedEval`. -/
theorem closedEval_def (c : L.Term Empty) (M : Type w) [L.Structure M] :
    closedEval c M = c.realize Empty.elim := by rfl

/-- `L`-homomorphisms preserve `closedEval`. -/
@[simp, grind =] theorem map_closedEval {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (φ : M →[L] N) (c : L.Term Empty) : φ (closedEval c M) = closedEval c N := by
  rw [closedEval_def, closedEval_def, ← HomClass.realize_term φ]; congr 1; funext e; exact e.elim

/-- Every `L`-substructure contains `closedEval c M` for any closed term `c`. -/
theorem mem_substructure_closedEval {M : Type w} [L.Structure M] (c : L.Term Empty)
    (S : L.Substructure M) : closedEval c M ∈ S := by
  rw [← map_closedEval S.subtype.toHom c]; exact (closedEval c S).property

/-- Partitioned term `t(x₁, …, xₘ; y₁, …, yₙ)` separating parameter and ideal variables. -/
@[ext] structure SplitTerm (L : Language.{u, v}) : Type u where
  /-- Number `m` of parameter variables `x₁, …, xₘ`. -/
  paramArity : ℕ
  /-- Number `n` of ideal variables `y₁, …, yₙ`. -/
  idealArity : ℕ
  /-- Underlying `L`-term on `Fin paramArity ⊕ Fin idealArity`. -/
  term : L.Term (Fin paramArity ⊕ Fin idealArity)

namespace SplitTerm

variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Evaluate a split term `t` on parameter tuple `x` and ideal tuple `y` in `M`. -/
@[expose] def eval (t : L.SplitTerm) (x : Fin t.paramArity → M) (y : Fin t.idealArity → M) : M :=
  t.term.realize (Sum.elim x y)

/-- Definitional equality for `SplitTerm.eval`. -/
theorem eval_def (t : L.SplitTerm) (x : Fin t.paramArity → M) (y : Fin t.idealArity → M) :
    t.eval x y = t.term.realize (Sum.elim x y) := by rfl

/-- Evaluate a split term constructed by `SplitTerm.mk`. -/
@[simp, grind =] theorem eval_mk (m n : ℕ) (term : L.Term (Fin m ⊕ Fin n)) (x : Fin m → M)
    (y : Fin n → M) : (SplitTerm.mk m n term).eval x y = term.realize (Sum.elim x y) := by rfl

/-- `L`-homomorphisms commute with `SplitTerm.eval`. -/
@[simp, grind =] theorem map_eval (φ : M →[L] N) (t : L.SplitTerm) (x : Fin t.paramArity → M)
    (y : Fin t.idealArity → M) : φ (t.eval x y) = t.eval (φ ∘ x) (φ ∘ y) := by
  rw [eval_def, eval_def, ← HomClass.realize_term φ]; congr 1; funext s; cases s <;> rfl

/-- Congruences respect `SplitTerm.eval` in both parameter and ideal arguments. -/
theorem congruence_eval (θ : L.Congruence M) (t : L.SplitTerm)
    {x₁ x₂ : Fin t.paramArity → M} {y₁ y₂ : Fin t.idealArity → M}
    (hx : ∀ i, θ (x₁ i) (x₂ i)) (hy : ∀ j, θ (y₁ j) (y₂ j)) :
    θ (t.eval x₁ y₁) (t.eval x₂ y₂) := by
  rw [eval_def, eval_def]; exact θ.realize_term_equiv t.term fun s ↦ by
    cases s with | inl i => exact hx i | inr j => exact hy j

/-- `t` is a `c`-ideal term in `A` iff `t(x; c, …, c) = c` for all `x`. -/
def IsIdealTermIn (t : L.SplitTerm) (c : L.Term Empty) (A : Type w) [L.Structure A] : Prop :=
  ∀ x, t.eval x (fun _ ↦ closedEval c A) = closedEval c A

/-- Equivalence unfolding `SplitTerm.IsIdealTermIn`. -/
@[grind =] theorem isIdealTermIn_iff (t : L.SplitTerm) (c : L.Term Empty) (A : Type w)
    [L.Structure A] :
    t.IsIdealTermIn c A ↔ ∀ x, t.eval x (fun _ ↦ closedEval c A) = closedEval c A := by rfl

/-- `H : Set M` is closed under `t` iff `t.eval x y ∈ H` whenever all `y j ∈ H`. -/
def ClosedSet (t : L.SplitTerm) (H : Set M) : Prop := ∀ x y, (∀ j, y j ∈ H) → t.eval x y ∈ H

/-- Equivalence unfolding `SplitTerm.ClosedSet`. -/
@[grind =] theorem closedSet_iff (t : L.SplitTerm) (H : Set M) :
    t.ClosedSet H ↔ ∀ x y, (∀ j, y j ∈ H) → t.eval x y ∈ H := by rfl

end SplitTerm

namespace Variety

variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- `t` is a `c`-ideal term of `V` (Ursini 1972) iff `t.IsIdealTermIn c A` in all `V`-models. -/
def IsIdealTerm (V : L.Variety) (c : L.Term Empty) (t : L.SplitTerm) : Prop :=
  ∀ (A : Type u) [L.Structure A], V.Models A → t.IsIdealTermIn c A

/-- Equivalence unfolding `Variety.IsIdealTerm`. -/
@[grind =] theorem isIdealTerm_iff (V : L.Variety) (c : L.Term Empty) (t : L.SplitTerm) :
    V.IsIdealTerm c t ↔ ∀ (A : Type u) [L.Structure A], V.Models A → t.IsIdealTermIn c A := by rfl

/-- Transfer `V.IsIdealTerm c t` to a model `M` in any carrier universe `w`. -/
theorem IsIdealTerm.holdsIn {V : L.Variety} {c : L.Term Empty} {t : L.SplitTerm}
    (ht : V.IsIdealTerm c t) (hM : V.Models M) : t.IsIdealTermIn c M := by
  rw [SplitTerm.isIdealTermIn_iff]; intro x
  let F := V.toQuasivariety.freeObj (Fin t.paramArity)
  let B := Quasivariety.ModelCat.of V.toQuasivariety M ((V.toQuasivariety_models_iff M).mpr hM)
  let φ : F →[L] B := Quasivariety.freeLift (B := B) x
  have hF := (SplitTerm.isIdealTermIn_iff t c F).mp
    ((isIdealTerm_iff V c t).mp ht F ((V.toQuasivariety_models_iff F).mp F.models))
    (V.toQuasivariety.freeVar (Fin t.paramArity))
  have h0 := (t.map_eval φ _ _).symm.trans ((congrArg φ hF).trans (map_closedEval φ c))
  rwa [show (φ ∘ V.toQuasivariety.freeVar _) = x from
      funext (Quasivariety.freeLift_freeVar (B := B) x),
    show (φ ∘ fun _ : Fin t.idealArity ↦ closedEval c F) = fun _ ↦ closedEval c M from
      funext fun _ ↦ map_closedEval φ c] at h0

/-- `H : Set M` is a `0`-ideal (with respect to `c`) in `V` (Ursini 1972; Gumm–Ursini 1984). -/
def IsZeroIdeal (V : L.Variety) (c : L.Term Empty) (H : Set M) : Prop :=
  H.Nonempty ∧ ∀ t : L.SplitTerm, V.IsIdealTerm c t → t.ClosedSet H

/-- Equivalence unfolding `Variety.IsZeroIdeal`. -/
@[grind =] theorem isZeroIdeal_iff (V : L.Variety) (c : L.Term Empty) (H : Set M) :
    V.IsZeroIdeal c H ↔ H.Nonempty ∧ ∀ t, V.IsIdealTerm c t → t.ClosedSet H := by rfl

/-- `T : Set L.SplitTerm` determines `c`-ideals of `V` in carrier universe `w`. -/
def DeterminesIdeals (V : L.Variety) (c : L.Term Empty) (T : Set L.SplitTerm) : Prop :=
  (∀ t ∈ T, V.IsIdealTerm c t) ∧ ∀ (A : Type w) [L.Structure A], V.Models A →
    ∀ H : Set A, H.Nonempty → ((∀ t ∈ T, t.ClosedSet H) ↔ V.IsZeroIdeal c H)

/-- Equivalence unfolding `Variety.DeterminesIdeals`. -/
@[grind =] theorem determinesIdeals_iff (V : L.Variety) (c : L.Term Empty) (T : Set L.SplitTerm) :
    DeterminesIdeals.{u, v, w} V c T ↔ (∀ t ∈ T, V.IsIdealTerm c t) ∧ ∀ (A : Type w)
      [L.Structure A], V.Models A → ∀ H : Set A, H.Nonempty →
        ((∀ t ∈ T, t.ClosedSet H) ↔ V.IsZeroIdeal c H) := by rfl

private theorem eval_zeroSplit (c : L.Term Empty) {A : Type*} [L.Structure A]
    (x y : Fin 0 → A) : (SplitTerm.mk 0 0 (c.relabel Empty.elim)).eval x y = closedEval c A := by
  rw [SplitTerm.eval_mk, Term.realize_relabel, closedEval_def]; congr 1; funext e; exact e.elim

private theorem zero_mem_of_forall_closed {V : L.Variety} {c : L.Term Empty} {H : Set M}
    (h : ∀ t : L.SplitTerm, V.IsIdealTerm c t → t.ClosedSet H) : closedEval c M ∈ H := by
  let z : L.SplitTerm := ⟨0, 0, c.relabel Empty.elim⟩
  have ht : V.IsIdealTerm c z := (isIdealTerm_iff V c z).mpr fun A _ _ ↦
    (SplitTerm.isIdealTermIn_iff z c A).mpr fun x ↦ eval_zeroSplit c x _
  have h0 := (SplitTerm.closedSet_iff z H).mp (h z ht) Fin.elim0 Fin.elim0 fun j ↦ j.elim0
  rwa [eval_zeroSplit c] at h0

section ZeroIdealClosure

variable {V : L.Variety} {c : L.Term Empty} {T : Set L.SplitTerm}

/-- A `0`-ideal is nonempty. -/
theorem IsZeroIdeal.nonempty {H : Set M} (hH : V.IsZeroIdeal c H) : H.Nonempty :=
  ((isZeroIdeal_iff V c H).mp hH).1

/-- A `0`-ideal is closed under every `c`-ideal term of `V`. -/
theorem IsZeroIdeal.closed {H : Set M} (hH : V.IsZeroIdeal c H) {t : L.SplitTerm}
    (ht : V.IsIdealTerm c t) : t.ClosedSet H := ((isZeroIdeal_iff V c H).mp hH).2 t ht

/-- A `0`-ideal automatically contains the distinguished constant `closedEval c M`. -/
theorem IsZeroIdeal.zero_mem {H : Set M} (hH : V.IsZeroIdeal c H) : closedEval c M ∈ H :=
  zero_mem_of_forall_closed ((isZeroIdeal_iff V c H).mp hH).2

/-- A subset `H` is a `0`-ideal iff it is closed under all `c`-ideal terms of `V`. -/
theorem isZeroIdeal_iff_forall_closed (V : L.Variety) (c : L.Term Empty) (H : Set M) :
    V.IsZeroIdeal c H ↔ ∀ t : L.SplitTerm, V.IsIdealTerm c t → t.ClosedSet H :=
  ⟨fun h ↦ ((isZeroIdeal_iff V c H).mp h).2,
    fun h ↦ (isZeroIdeal_iff V c H).mpr ⟨⟨closedEval c M, zero_mem_of_forall_closed h⟩, h⟩⟩

/-- Indexed intersections of `0`-ideals are `0`-ideals. -/
theorem IsZeroIdeal.iInter {ι : Sort*} {H : ι → Set M} (hH : ∀ i, V.IsZeroIdeal c (H i)) :
    V.IsZeroIdeal c (⋂ i, H i) :=
  (V.isZeroIdeal_iff_forall_closed c _).mpr fun t ht ↦ (SplitTerm.closedSet_iff t _).mpr
    fun x y hy ↦ Set.mem_iInter.mpr fun i ↦ (SplitTerm.closedSet_iff t (H i)).mp
      ((hH i).closed ht) x y fun j ↦ Set.mem_iInter.mp (hy j) i

/-- Arbitrary intersections of `0`-ideals are `0`-ideals. -/
theorem IsZeroIdeal.sInter {𝒮 : Set (Set M)} (h𝒮 : ∀ H ∈ 𝒮, V.IsZeroIdeal c H) :
    V.IsZeroIdeal c (⋂₀ 𝒮) := by
  rw [Set.sInter_eq_biInter]; exact IsZeroIdeal.iInter fun H ↦ IsZeroIdeal.iInter (h𝒮 H)

/-- Binary intersections of `0`-ideals are `0`-ideals. -/
theorem IsZeroIdeal.inter {H₁ H₂ : Set M} (h₁ : V.IsZeroIdeal c H₁) (h₂ : V.IsZeroIdeal c H₂) :
    V.IsZeroIdeal c (H₁ ∩ H₂) := by
  rw [Set.inter_eq_iInter]; exact IsZeroIdeal.iInter fun b ↦ by cases b <;> assumption

/-- Preimages of `0`-ideals under `L`-homomorphisms are `0`-ideals. -/
theorem IsZeroIdeal.preimage (φ : M →[L] N) {H : Set N} (hH : V.IsZeroIdeal c H) :
    V.IsZeroIdeal c (φ ⁻¹' H) :=
  (V.isZeroIdeal_iff_forall_closed c _).mpr fun t ht ↦ (SplitTerm.closedSet_iff t _).mpr
    fun x y hy ↦ by
      change φ (t.eval x y) ∈ H; rw [t.map_eval]
      exact (SplitTerm.closedSet_iff t H).mp (hH.closed ht) (φ ∘ x) (φ ∘ y) hy

/-- Direct images of `0`-ideals under surjective `L`-homomorphisms are `0`-ideals. -/
theorem IsZeroIdeal.image_of_surjective {φ : M →[L] N} (hφ : Function.Surjective φ) {H : Set M}
    (hH : V.IsZeroIdeal c H) : V.IsZeroIdeal c (φ '' H) :=
  (V.isZeroIdeal_iff_forall_closed c _).mpr fun t ht ↦ (SplitTerm.closedSet_iff t _).mpr
    fun x y hy ↦ by
      choose x' hx' using fun i ↦ hφ (x i); choose y' hy'H hy' using hy
      refine ⟨t.eval x' y', (SplitTerm.closedSet_iff t H).mp (hH.closed ht) x' y' hy'H, ?_⟩
      rw [t.map_eval]; congr 1; exacts [funext hx', funext hy']

/-- Any term in an ideal-determining set `T` is a `c`-ideal term of `V`. -/
theorem DeterminesIdeals.isIdealTerm (hT : DeterminesIdeals.{u, v, w} V c T) {t : L.SplitTerm}
    (ht : t ∈ T) : V.IsIdealTerm c t := ((determinesIdeals_iff V c T).mp hT).1 t ht

/-- Characterization of `0`-ideals via closure under an ideal-determining term set `T`. -/
theorem DeterminesIdeals.isZeroIdeal_iff (hT : DeterminesIdeals.{u, v, w} V c T) (hM : V.Models M)
    {H : Set M} (hne : H.Nonempty) : V.IsZeroIdeal c H ↔ ∀ t ∈ T, t.ClosedSet H :=
  (((determinesIdeals_iff V c T).mp hT).2 M hM H hne).symm

end ZeroIdealClosure

end Variety

end ClosedTermsAndSplitTerms

/-! ### Congruence Kernels and Ideal-Determined (BIT) Varieties -/

section CongruenceKernelsAndIdealDetermined

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

namespace Congruence

/-- The `0`-kernel class `[closedEval c M]_θ = {x ∈ M | θ x (closedEval c M)}` of `θ`. -/
def kerClass (c : L.Term Empty) (θ : L.Congruence M) : Set M := {x : M | θ x (closedEval c M)}

/-- Definitional equality for `Congruence.kerClass`. -/
theorem kerClass_def (c : L.Term Empty) (θ : L.Congruence M) :
    θ.kerClass c = {x : M | θ x (closedEval c M)} := by rfl

/-- Membership characterization for `Congruence.kerClass`. -/
@[simp, grind =] theorem mem_kerClass_iff {c : L.Term Empty} {θ : L.Congruence M} {x : M} :
    x ∈ θ.kerClass c ↔ θ x (closedEval c M) := by rfl

/-- `closedEval c M` belongs to every congruence `0`-kernel class. -/
theorem closedEval_mem_kerClass (c : L.Term Empty) (θ : L.Congruence M) :
    closedEval c M ∈ θ.kerClass c := mem_kerClass_iff.mpr (θ.refl (closedEval c M))

/-- Every congruence `0`-kernel class is nonempty. -/
theorem kerClass_nonempty (c : L.Term Empty) (θ : L.Congruence M) : (θ.kerClass c).Nonempty :=
  ⟨closedEval c M, θ.closedEval_mem_kerClass c⟩

/-- The `0`-kernel class of the bottom congruence `⊥` is the singleton `{closedEval c M}`. -/
@[simp] theorem kerClass_bot (c : L.Term Empty) :
    (⊥ : L.Congruence M).kerClass c = {closedEval c M} := by ext; simp

/-- The `0`-kernel class of the top congruence `⊤` is `Set.univ`. -/
@[simp] theorem kerClass_top (c : L.Term Empty) :
    (⊤ : L.Congruence M).kerClass c = Set.univ := by ext; simp

/-- The `0`-kernel class of a homomorphism kernel `ker φ` is `{x | φ x = closedEval c N}`. -/
@[simp] theorem kerClass_ker (φ : M →[L] N) (c : L.Term Empty) :
    (Congruence.ker φ).kerClass c = {x : M | φ x = closedEval c N} := by ext; simp [ker_rel]

/-- Kernel class distributes over meets of congruences. -/
@[simp] theorem kerClass_inf (c : L.Term Empty) (θ₁ θ₂ : L.Congruence M) :
    (θ₁ ⊓ θ₂).kerClass c = θ₁.kerClass c ∩ θ₂.kerClass c := by ext; simp

/-- Every congruence `0`-kernel class in a `V`-model is a `0`-ideal. -/
theorem isZeroIdeal_kerClass {V : L.Variety} (c : L.Term Empty) (hM : V.Models M)
    (θ : L.Congruence M) : V.IsZeroIdeal c (θ.kerClass c) := by
  rw [Variety.isZeroIdeal_iff]; refine ⟨θ.kerClass_nonempty c, fun t ht ↦ ?_⟩
  rw [SplitTerm.closedSet_iff]; intro x y hy; rw [mem_kerClass_iff]
  have h1 := t.congruence_eval θ (fun i ↦ θ.refl (x i)) fun j ↦ mem_kerClass_iff.mp (hy j)
  rwa [(SplitTerm.isIdealTermIn_iff t c M).mp (ht.holdsIn hM) x] at h1

end Congruence

namespace Variety

/-- `V` is ideal-determined (Ursini 1972) with respect to `c` in carrier universe `w`. -/
def IsIdealDetermined (V : L.Variety) (c : L.Term Empty) : Prop :=
  ∀ (A : Type w) [L.Structure A], V.Models A →
    ∀ H : Set A, V.IsZeroIdeal c H → ∃! θ : L.Congruence A, θ.kerClass c = H

/-- Equivalence unfolding `Variety.IsIdealDetermined`. -/
@[grind =] theorem isIdealDetermined_iff (V : L.Variety) (c : L.Term Empty) :
    IsIdealDetermined.{u, v, w} V c ↔ ∀ (A : Type w) [L.Structure A], V.Models A →
      ∀ H : Set A, V.IsZeroIdeal c H → ∃! θ : L.Congruence A, θ.kerClass c = H := by rfl

section DetAPI

variable {V : L.Variety} {c : L.Term Empty}

/-- In an ideal-determined variety, congruences are uniquely determined by their `0`-kernels. -/
theorem IsIdealDetermined.congruence_eq_of_kerClass_eq (hV : IsIdealDetermined.{u, v, w} V c)
    (hM : V.Models M) {θ₁ θ₂ : L.Congruence M} (hker : θ₁.kerClass c = θ₂.kerClass c) : θ₁ = θ₂ :=
  ((isIdealDetermined_iff V c).mp hV M hM _ (θ₂.isZeroIdeal_kerClass c hM)).unique hker rfl

/-- In an ideal-determined variety, `0`-ideals coincide with congruence `0`-kernel classes. -/
theorem IsIdealDetermined.isZeroIdeal_iff_exists_congruence (hV : IsIdealDetermined.{u, v, w} V c)
    (hM : V.Models M) (H : Set M) :
    V.IsZeroIdeal c H ↔ ∃ θ : L.Congruence M, θ.kerClass c = H :=
  ⟨fun hH ↦ ((isIdealDetermined_iff V c).mp hV M hM H hH).exists,
    fun ⟨θ, hθ⟩ ↦ hθ ▸ θ.isZeroIdeal_kerClass c hM⟩

/-- Gumm–Ursini lattice isomorphism `L.Congruence M ≃o {H : Set M // V.IsZeroIdeal c H}`. -/
noncomputable def IsIdealDetermined.congruenceOrderIso (hV : IsIdealDetermined.{u, v, w} V c)
    (hM : V.Models M) : L.Congruence M ≃o {H : Set M // V.IsZeroIdeal c H} where
  toFun θ := ⟨θ.kerClass c, θ.isZeroIdeal_kerClass c hM⟩
  invFun H := ((isIdealDetermined_iff V c).mp hV M hM H.val H.property).choose
  left_inv θ := hV.congruence_eq_of_kerClass_eq hM ((isIdealDetermined_iff V c).mp hV M hM
    (θ.kerClass c) (θ.isZeroIdeal_kerClass c hM)).choose_spec.1
  right_inv H := Subtype.ext ((isIdealDetermined_iff V c).mp hV M hM H.val H.property).choose_spec.1
  map_rel_iff' {θ₁ θ₂} := by
    change θ₁.kerClass c ⊆ θ₂.kerClass c ↔ θ₁ ≤ θ₂
    refine ⟨fun hsub ↦ inf_eq_left.mp (hV.congruence_eq_of_kerClass_eq hM ?_),
      fun h _ hx ↦ Congruence.mem_kerClass_iff.mpr (h (Congruence.mem_kerClass_iff.mp hx))⟩
    rw [Congruence.kerClass_inf, Set.inter_eq_left]; exact hsub

end DetAPI

end Variety

end CongruenceKernelsAndIdealDetermined

/-! ### Syntactic Ursini (`0`-Coherent / BIT Speciale) Terms and Protomodular Bridge -/

section UrsiniTermsAndProtomodularBridge

variable {L : Language.{u, v}}

/-- Syntactic Ursini (`0`-coherent) terms over `L` (Ursini 1973; Beutler 1978). -/
structure UrsiniTerms (L : Language.{u, v}) : Type u where
  /-- Number `n` of binary terms `α₁, …, αₙ`. -/
  arity : ℕ
  /-- Distinguished closed constant term `0 : L.Term Empty`. -/
  zero : L.Term Empty
  /-- Binary terms `αᵢ(x, y) : L.Term (Fin 2)`. -/
  alpha : Fin arity → L.Term (Fin 2)
  /-- Reconstruction `(arity + 1)`-ary term `θ(z₁, …, zₙ, y) : L.Term (Fin (arity + 1))`. -/
  theta : L.Term (Fin (arity + 1))

namespace UrsiniTerms

variable {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Evaluate `ut.zero` in `A`. -/
@[expose] def evalZero (ut : L.UrsiniTerms) (A : Type w) [L.Structure A] : A := closedEval ut.zero A

/-- Definitional equality for `UrsiniTerms.evalZero`. -/
theorem evalZero_def (ut : L.UrsiniTerms) (A : Type w) [L.Structure A] :
    ut.evalZero A = closedEval ut.zero A := rfl

/-- `L`-homomorphisms preserve `UrsiniTerms.evalZero`. -/
@[simp, grind =] theorem map_evalZero (φ : M →[L] N) (ut : L.UrsiniTerms) :
    φ (ut.evalZero M) = ut.evalZero N := map_closedEval φ ut.zero

/-- Evaluate `αᵢ(x, y)` in `M`. -/
@[expose] def evalAlpha (ut : L.UrsiniTerms) (i : Fin ut.arity) (x y : M) : M :=
  (ut.alpha i).realize ![x, y]

/-- Definitional equality for `UrsiniTerms.evalAlpha`. -/
theorem evalAlpha_def (ut : L.UrsiniTerms) (i : Fin ut.arity) (x y : M) :
    ut.evalAlpha i x y = (ut.alpha i).realize ![x, y] := rfl

/-- `L`-homomorphisms commute with `UrsiniTerms.evalAlpha`. -/
@[simp, grind =] theorem map_evalAlpha (φ : M →[L] N) (ut : L.UrsiniTerms) (i : Fin ut.arity)
    (x y : M) : φ (ut.evalAlpha i x y) = ut.evalAlpha i (φ x) (φ y) := by
  rw [evalAlpha_def, evalAlpha_def, ← HomClass.realize_term φ]
  congr 1; funext j; fin_cases j <;> rfl

/-- Congruences respect `UrsiniTerms.evalAlpha`. -/
theorem congruence_evalAlpha (θ : L.Congruence M) (ut : L.UrsiniTerms) (i : Fin ut.arity)
    {x₁ x₂ y₁ y₂ : M} (hx : θ x₁ x₂) (hy : θ y₁ y₂) :
    θ (ut.evalAlpha i x₁ y₁) (ut.evalAlpha i x₂ y₂) :=
  θ.realize_term_equiv (ut.alpha i) fun j ↦ by fin_cases j; exacts [hx, hy]

/-- Evaluate `θ(h₁, …, hₙ, y)` in `M`. -/
@[expose] def evalTheta (ut : L.UrsiniTerms) (h : Fin ut.arity → M) (y : M) : M :=
  ut.theta.realize (Fin.snoc h y)

/-- Definitional equality for `UrsiniTerms.evalTheta`. -/
theorem evalTheta_def (ut : L.UrsiniTerms) (h : Fin ut.arity → M) (y : M) :
    ut.evalTheta h y = ut.theta.realize (Fin.snoc h y) := rfl

/-- `L`-homomorphisms commute with `UrsiniTerms.evalTheta`. -/
@[simp, grind =] theorem map_evalTheta (φ : M →[L] N) (ut : L.UrsiniTerms) (h : Fin ut.arity → M)
    (y : M) : φ (ut.evalTheta h y) = ut.evalTheta (φ ∘ h) (φ y) := by
  rw [evalTheta_def, evalTheta_def, ← HomClass.realize_term φ]
  congr 1; funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

/-- Congruences respect `UrsiniTerms.evalTheta`. -/
theorem congruence_evalTheta (θ : L.Congruence M) (ut : L.UrsiniTerms) {h₁ h₂ : Fin ut.arity → M}
    {y₁ y₂ : M} (hh : ∀ i, θ (h₁ i) (h₂ i)) (hy : θ y₁ y₂) :
    θ (ut.evalTheta h₁ y₁) (ut.evalTheta h₂ y₂) :=
  θ.realize_term_equiv ut.theta fun j ↦ Fin.lastCases (by simpa using hy)
    (fun i ↦ by simpa using hh i) j

/-- `ut` holds in `A` iff `αᵢ(x, x) = 0` and `θ(α₁(x, y), …, αₙ(x, y), y) = x` in `A`. -/
def HoldsIn (ut : L.UrsiniTerms) (A : Type w) [L.Structure A] : Prop :=
  (∀ i x, ut.evalAlpha i x x = ut.evalZero A) ∧
    ∀ x y : A, ut.evalTheta (fun i ↦ ut.evalAlpha i x y) y = x

/-- Equivalence unfolding `UrsiniTerms.HoldsIn`. -/
@[grind =] theorem holdsIn_iff (ut : L.UrsiniTerms) (A : Type w) [L.Structure A] :
    ut.HoldsIn A ↔ (∀ i x, ut.evalAlpha i x x = ut.evalZero A) ∧
      ∀ x y : A, ut.evalTheta (fun i ↦ ut.evalAlpha i x y) y = x := by rfl

/-- Diagonal identity `αᵢ(x, x) = 0` extracted from `ut.HoldsIn M`. -/
theorem HoldsIn.alpha_diag {ut : L.UrsiniTerms} (h : ut.HoldsIn M) (i : Fin ut.arity) (x : M) :
    ut.evalAlpha i x x = ut.evalZero M := ((holdsIn_iff ut M).mp h).1 i x

/-- Reconstruction identity `θ(α₁(x, y), …, αₙ(x, y), y) = x` extracted from `ut.HoldsIn M`. -/
theorem HoldsIn.theta_alpha {ut : L.UrsiniTerms} (h : ut.HoldsIn M) (x y : M) :
    ut.evalTheta (fun i ↦ ut.evalAlpha i x y) y = x := ((holdsIn_iff ut M).mp h).2 x y

/-- Zero-shift identity `θ(0, …, 0, a) = a` derived from `ut.HoldsIn M`. -/
theorem HoldsIn.theta_zero {ut : L.UrsiniTerms} (h : ut.HoldsIn M) (a : M) :
    ut.evalTheta (fun _ ↦ ut.evalZero M) a = a := by
  have h0 := h.theta_alpha a a; simp only [h.alpha_diag] at h0; exact h0

/-- Convert `ut : L.UrsiniTerms` into syntactic `L.BournTerms`. -/
@[expose] def toBournTerms (ut : L.UrsiniTerms) : L.BournTerms :=
  ⟨ut.arity, fun _ ↦ ut.zero, fun i ↦ (ut.alpha i).relabel ![1, 0],
    ut.theta.relabel (Fin.lastCases 0 Fin.succ)⟩

/-- Arity of `ut.toBournTerms`. -/
@[simp, grind =] theorem toBournTerms_arity (ut : L.UrsiniTerms) :
    ut.toBournTerms.arity = ut.arity := rfl

/-- `ut.toBournTerms` holds in `A` iff `ut` holds in `A`. -/
@[simp, grind =] theorem toBournTerms_holdsIn_iff (ut : L.UrsiniTerms) (A : Type w)
    [L.Structure A] : ut.toBournTerms.HoldsIn A ↔ ut.HoldsIn A := by
  rw [BournTerms.holdsIn_iff, holdsIn_iff]; dsimp [toBournTerms]
  have hbin (i : Fin ut.arity) (a b : A) :
      ((ut.alpha i).relabel ![1, 0]).realize ![a, b] = ut.evalAlpha i b a := by
    rw [Term.realize_relabel, evalAlpha_def]; congr 1; funext j; fin_cases j <;> rfl
  have hrec (a : A) (z : Fin ut.arity → A) :
      (ut.theta.relabel (Fin.lastCases 0 Fin.succ)).realize (Fin.cons a z) =
        ut.evalTheta z a := by
    rw [Term.realize_relabel, evalTheta_def]
    congr 1; funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  simp only [hbin, hrec, evalZero_def, closedEval_def]
  exact ⟨fun ⟨hd, hr⟩ ↦ ⟨hd, fun x y ↦ hr y x⟩, fun ⟨hd, hr⟩ ↦ ⟨hd, fun x y ↦ hr y x⟩⟩

/-- Canonical arity-`1` Ursini terms from group-like operations `(e, inv, mul)`. -/
@[expose] def ofGroupTerms (e : L.Term Empty) (inv : L.Term (Fin 1)) (mul : L.Term (Fin 2)) :
    L.UrsiniTerms := ⟨1, e, fun _ ↦ mul.subst ![Term.var 0, inv.relabel (fun _ ↦ 1)], mul⟩

/-- Arity of `UrsiniTerms.ofGroupTerms`. -/
@[simp, grind =] theorem ofGroupTerms_arity (e : L.Term Empty) (inv : L.Term (Fin 1))
    (mul : L.Term (Fin 2)) : (ofGroupTerms e inv mul).arity = 1 := rfl

/-- Distinguished constant of `UrsiniTerms.ofGroupTerms`. -/
@[simp, grind =] theorem ofGroupTerms_zero (e : L.Term Empty) (inv : L.Term (Fin 1))
    (mul : L.Term (Fin 2)) : (ofGroupTerms e inv mul).zero = e := rfl

end UrsiniTerms

/-- `V` satisfies `ut : L.UrsiniTerms` iff `ut.HoldsIn A` in every `V`-model in `Type u`. -/
def SatisfiesUrsiniTerms (V : L.Variety) (ut : L.UrsiniTerms) : Prop :=
  ∀ (A : Type u) [L.Structure A], V.Models A → ut.HoldsIn A

/-- Equivalence unfolding `SatisfiesUrsiniTerms`. -/
@[grind =] theorem satisfiesUrsiniTerms_iff (V : L.Variety) (ut : L.UrsiniTerms) :
    SatisfiesUrsiniTerms V ut ↔
      ∀ (A : Type u) [L.Structure A], V.Models A → ut.HoldsIn A := by rfl

/-- `V` admits syntactic Ursini terms iff `∃ ut, SatisfiesUrsiniTerms V ut`. -/
def Variety.HasUrsiniTerms (V : L.Variety) : Prop :=
  ∃ ut : L.UrsiniTerms, SatisfiesUrsiniTerms V ut

/-- Equivalence unfolding `Variety.HasUrsiniTerms`. -/
@[grind =] theorem Variety.hasUrsiniTerms_iff (V : L.Variety) :
    V.HasUrsiniTerms ↔ ∃ ut : L.UrsiniTerms, SatisfiesUrsiniTerms V ut := by rfl

section BridgeAPI

variable {V : L.Variety} {ut : L.UrsiniTerms}

/-- `SatisfiesUrsiniTerms V ut` induces `SatisfiesBournTerms V.toQuasivariety ut.toBournTerms`. -/
theorem SatisfiesUrsiniTerms.satisfiesBournTerms (hut : SatisfiesUrsiniTerms V ut) :
    SatisfiesBournTerms V.toQuasivariety ut.toBournTerms :=
  fun A _ hA ↦ (ut.toBournTerms_holdsIn_iff A).mpr
    ((satisfiesUrsiniTerms_iff V ut).mp hut A ((V.toQuasivariety_models_iff A).mp hA))

/-- Universe-polymorphic transfer of `SatisfiesUrsiniTerms` to any `V`-model `M : Type w`. -/
theorem SatisfiesUrsiniTerms.holdsIn (hut : SatisfiesUrsiniTerms V ut) {M : Type w}
    [L.Structure M] (hM : V.Models M) : ut.HoldsIn M :=
  (ut.toBournTerms_holdsIn_iff M).mp
    (hut.satisfiesBournTerms.holdsIn M ((V.toQuasivariety_models_iff M).mpr hM))

/-- `V` satisfies `ut` iff `ut` holds in the free `V`-algebra on two generators. -/
theorem satisfiesUrsiniTerms_iff_holdsIn_freeObj_fin2 (V : L.Variety) (ut : L.UrsiniTerms) :
    SatisfiesUrsiniTerms V ut ↔ ut.HoldsIn (V.toQuasivariety.freeObj (Fin 2)) := by
  rw [← ut.toBournTerms_holdsIn_iff,
    ← satisfiesBournTerms_iff_holdsIn_freeObj_fin2 V.toQuasivariety ut.toBournTerms]
  exact ⟨fun h ↦ h.satisfiesBournTerms, fun h ↦ (satisfiesUrsiniTerms_iff V ut).mpr fun A _ hA ↦
    (ut.toBournTerms_holdsIn_iff A).mp (h A ((V.toQuasivariety_models_iff A).mpr hA))⟩

/-- Any variety satisfying Ursini terms over an algebraic language is Bourn-protomodular. -/
theorem SatisfiesUrsiniTerms.isBournProtomodular [L.IsAlgebraic]
    (hut : SatisfiesUrsiniTerms V ut) : IsBournProtomodular (Variety.ModelCat.{u, v, w} V) :=
  hut.satisfiesBournTerms.isBournProtomodular

/-- `Variety.HasUrsiniTerms` implies `Quasivariety.HasBournTerms`. -/
theorem Variety.HasUrsiniTerms.hasBournTerms (h : V.HasUrsiniTerms) :
    V.toQuasivariety.HasBournTerms :=
  let ⟨ut, hut⟩ := (Variety.hasUrsiniTerms_iff V).mp h; ⟨ut.toBournTerms, hut.satisfiesBournTerms⟩

/-- Any variety admitting Ursini terms over an algebraic language is Bourn-protomodular. -/
theorem Variety.HasUrsiniTerms.isBournProtomodular [L.IsAlgebraic] (h : V.HasUrsiniTerms) :
    IsBournProtomodular (Variety.ModelCat.{u, v, w} V) :=
  let ⟨_, hut⟩ := (Variety.hasUrsiniTerms_iff V).mp h; hut.isBournProtomodular

end BridgeAPI

/-- Group-like right-inverse and right-cancellation laws yield arity-`1` Ursini terms. -/
theorem Variety.satisfiesUrsiniTerms_of_groupTerms {V : L.Variety}
    (e : L.Term Empty) (inv : L.Term (Fin 1)) (mul : L.Term (Fin 2))
    (hInvRight : ∀ (A : Type u) [L.Structure A], V.Models A → ∀ x : A,
      mul.realize ![x, inv.realize ![x] ] = closedEval e A)
    (hCancelRight : ∀ (A : Type u) [L.Structure A], V.Models A → ∀ x y : A,
      mul.realize ![mul.realize ![x, inv.realize ![y] ], y] = x) :
    SatisfiesUrsiniTerms V (UrsiniTerms.ofGroupTerms e inv mul) := by
  have hAlpha {A : Type u} [L.Structure A] (i : Fin (UrsiniTerms.ofGroupTerms e inv mul).arity)
      (x y : A) : (UrsiniTerms.ofGroupTerms e inv mul).evalAlpha i x y =
        mul.realize ![x, inv.realize ![y] ] := by
    change (mul.subst ![Term.var 0, inv.relabel (fun _ ↦ 1)]).realize ![x, y] = _
    rw [Term.realize_subst]; congr 1; funext j; fin_cases j; · rfl
    change (inv.relabel (fun _ ↦ 1)).realize ![x, y] = inv.realize ![y]
    rw [Term.realize_relabel]; congr 1; funext k; fin_cases k; rfl
  rw [satisfiesUrsiniTerms_iff]; intro A _ hA; rw [UrsiniTerms.holdsIn_iff]
  refine ⟨fun i x ↦ by rw [hAlpha i x x, UrsiniTerms.evalZero_def]; exact hInvRight A hA x,
    fun x y ↦ ?_⟩
  change mul.realize (Fin.snoc (fun i : Fin 1 ↦
    (UrsiniTerms.ofGroupTerms e inv mul).evalAlpha i x y) y) = x
  have hvec : Fin.snoc (fun i : Fin 1 ↦ (UrsiniTerms.ofGroupTerms e inv mul).evalAlpha i x y) y =
      ![mul.realize ![x, inv.realize ![y] ], y] := by
    funext j; fin_cases j; exacts [hAlpha ⟨0, Nat.zero_lt_one⟩ x y, rfl]
  rw [hvec]; exact hCancelRight A hA x y

end UrsiniTermsAndProtomodularBridge

/-! ### Ursini–Beutler Congruence Characterization and Ideal-Determinedness -/

section UrsiniBeutlerCongruenceCharacterization

variable {L : Language.{u, v}}

namespace UrsiniTerms

variable {M : Type w} [L.Structure M] {ut : L.UrsiniTerms}

/-- Reconstruction coset `θ(H, …, H, b) = {θ(h₁, …, hₙ, b) | ∀ i, hᵢ ∈ H}`. -/
def thetaSet (ut : L.UrsiniTerms) (H : Set M) (b : M) : Set M :=
  {a : M | ∃ h, (∀ i, h i ∈ H) ∧ ut.evalTheta h b = a}

/-- Definitional equality for `UrsiniTerms.thetaSet`. -/
theorem thetaSet_def (ut : L.UrsiniTerms) (H : Set M) (b : M) :
    ut.thetaSet H b = {a : M | ∃ h, (∀ i, h i ∈ H) ∧ ut.evalTheta h b = a} := by rfl

/-- Membership characterization for `UrsiniTerms.thetaSet`. -/
@[simp, grind =] theorem mem_thetaSet_iff (ut : L.UrsiniTerms) {H : Set M} {a b : M} :
    a ∈ ut.thetaSet H b ↔ ∃ h, (∀ i, h i ∈ H) ∧ ut.evalTheta h b = a := by rfl

/-- Under `ut.HoldsIn M`, `θ a b` iff `ut.evalAlpha i a b ∈ θ.kerClass ut.zero` for all `i`. -/
theorem HoldsIn.congruence_iff_forall_evalAlpha_mem_kerClass (hM : ut.HoldsIn M)
    (θ : L.Congruence M) (a b : M) : θ a b ↔ ∀ i, ut.evalAlpha i a b ∈ θ.kerClass ut.zero := by
  refine ⟨fun hab i ↦ ?_, fun hα ↦ ?_⟩
  · rw [Congruence.mem_kerClass_iff, ← evalZero_def, ← hM.alpha_diag i b]
    exact ut.congruence_evalAlpha θ i hab (θ.refl b)
  · have h1 := ut.congruence_evalTheta θ
      (fun i ↦ Congruence.mem_kerClass_iff.mp (hα i)) (θ.refl b)
    rwa [← evalZero_def, hM.theta_alpha a b, hM.theta_zero b] at h1

/-- Under `ut.HoldsIn M`, `θ a b` holds iff `a ∈ ut.thetaSet (θ.kerClass ut.zero) b`. -/
theorem HoldsIn.congruence_iff_mem_thetaSet_kerClass (hM : ut.HoldsIn M) (θ : L.Congruence M)
    (a b : M) : θ a b ↔ a ∈ ut.thetaSet (θ.kerClass ut.zero) b := by
  rw [ut.mem_thetaSet_iff]; refine ⟨fun hab ↦ ⟨fun i ↦ ut.evalAlpha i a b,
    (hM.congruence_iff_forall_evalAlpha_mem_kerClass θ a b).mp hab, hM.theta_alpha a b⟩, ?_⟩
  rintro ⟨h, hh, rfl⟩
  have h1 := ut.congruence_evalTheta θ (fun i ↦ Congruence.mem_kerClass_iff.mp (hh i)) (θ.refl b)
  rwa [← evalZero_def, hM.theta_zero b] at h1

/-- Symmetric coset characterization `θ a b ↔ b ∈ ut.thetaSet (θ.kerClass ut.zero) a`. -/
theorem HoldsIn.congruence_iff_mem_thetaSet_kerClass_symm (hM : ut.HoldsIn M) (θ : L.Congruence M)
    (a b : M) : θ a b ↔ b ∈ ut.thetaSet (θ.kerClass ut.zero) a :=
  ⟨fun hab ↦ (hM.congruence_iff_mem_thetaSet_kerClass θ b a).mp (θ.symm hab),
    fun hba ↦ θ.symm ((hM.congruence_iff_mem_thetaSet_kerClass θ b a).mpr hba)⟩

/-- Symmetry of coset membership `a ∈ ut.thetaSet (θ.kerClass ut.zero) b`. -/
theorem HoldsIn.mem_thetaSet_kerClass_comm (hM : ut.HoldsIn M) (θ : L.Congruence M) (a b : M) :
    a ∈ ut.thetaSet (θ.kerClass ut.zero) b ↔ b ∈ ut.thetaSet (θ.kerClass ut.zero) a :=
  (hM.congruence_iff_mem_thetaSet_kerClass θ a b).symm.trans
    (hM.congruence_iff_mem_thetaSet_kerClass_symm θ a b)

/-- Under `ut.HoldsIn M`, congruences are uniquely determined by their `ut.zero`-kernels. -/
theorem HoldsIn.congruence_eq_of_kerClass_eq (hM : ut.HoldsIn M) {θ₁ θ₂ : L.Congruence M}
    (hker : θ₁.kerClass ut.zero = θ₂.kerClass ut.zero) : θ₁ = θ₂ := by
  ext a b; rw [hM.congruence_iff_forall_evalAlpha_mem_kerClass θ₁ a b, hker,
    ← hM.congruence_iff_forall_evalAlpha_mem_kerClass θ₂ a b]

private def zeroTerm (ut : L.UrsiniTerms) {α : Type*} : L.Term α := ut.zero.relabel Empty.elim

@[simp] private theorem realize_zeroTerm (ut : L.UrsiniTerms) {α : Type*} (v : α → M) :
    (ut.zeroTerm : L.Term α).realize v = ut.evalZero M := by
  rw [zeroTerm, Term.realize_relabel]; congr 1; funext e; exact e.elim

private def alphaTerm (ut : L.UrsiniTerms) {α : Type*} (i : Fin ut.arity) (t₁ t₂ : L.Term α) :
    L.Term α := (ut.alpha i).subst ![t₁, t₂]

@[simp] private theorem realize_alphaTerm (ut : L.UrsiniTerms) {α : Type*} (i : Fin ut.arity)
    (t₁ t₂ : L.Term α) (v : α → M) :
    (ut.alphaTerm i t₁ t₂).realize v = ut.evalAlpha i (t₁.realize v) (t₂.realize v) := by
  rw [alphaTerm, Term.realize_subst, evalAlpha_def]; congr 1; funext j; fin_cases j <;> rfl

private def thetaTerm (ut : L.UrsiniTerms) {α : Type*} (ts : Fin ut.arity → L.Term α)
    (t₀ : L.Term α) : L.Term α := ut.theta.subst (Fin.snoc ts t₀)

@[simp] private theorem realize_thetaTerm (ut : L.UrsiniTerms) {α : Type*}
    (ts : Fin ut.arity → L.Term α) (t₀ : L.Term α) (v : α → M) :
    (ut.thetaTerm ts t₀).realize v = ut.evalTheta (fun i ↦ (ts i).realize v) (t₀.realize v) := by
  rw [thetaTerm, Term.realize_subst]
  congr 1; funext j; refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp

private theorem mk_isIdealTerm {V : L.Variety} (hut : SatisfiesUrsiniTerms V ut) (t : L.SplitTerm)
    (ht : ∀ (A : Type u) [L.Structure A], ut.HoldsIn A →
      ∀ x : Fin t.paramArity → A, t.eval x (fun _ ↦ ut.evalZero A) = ut.evalZero A) :
    V.IsIdealTerm ut.zero t :=
  (Variety.isIdealTerm_iff V ut.zero t).mpr fun A _ hA ↦
    (SplitTerm.isIdealTermIn_iff t ut.zero A).mpr (ht A (hut.holdsIn hA))

/-- Explicit congruence for a `0`-ideal `H` (`a ≡ b ↔ ∀ i, αᵢ(a, b) ∈ H`). -/
def idealCongruence (ut : L.UrsiniTerms) {V : L.Variety} (hut : SatisfiesUrsiniTerms V ut)
    (hM : V.Models M) {H : Set M} (hH : V.IsZeroIdeal ut.zero H) : L.Congruence M where
  r a b := ∀ i, ut.evalAlpha i a b ∈ H
  iseqv :=
    ⟨fun a i ↦ by rw [(hut.holdsIn hM).alpha_diag i a]; exact hH.zero_mem,
     fun {a b} hab i ↦ by
       let t : L.SplitTerm := ⟨1, ut.arity, ut.alphaTerm i (Term.var (Sum.inl 0))
         (ut.thetaTerm (fun j ↦ Term.var (Sum.inr j)) (Term.var (Sum.inl 0)))⟩
       have ht := mk_isIdealTerm hut t fun _ _ hA _ ↦ by simp [t, hA.theta_zero, hA.alpha_diag]
       simpa [t, (hut.holdsIn hM).theta_alpha a b] using (SplitTerm.closedSet_iff t H).mp
         (hH.closed ht) ![b] (fun j ↦ ut.evalAlpha j a b) hab,
     fun {a b d} hab hbd i ↦ by
       let e := finSumFinEquiv (m := ut.arity) (n := ut.arity)
       let t : L.SplitTerm := ⟨1, ut.arity + ut.arity, ut.alphaTerm i
         (ut.thetaTerm (fun j ↦ Term.var (Sum.inr (e (Sum.inl j))))
           (ut.thetaTerm (fun j ↦ Term.var (Sum.inr (e (Sum.inr j))))
             (Term.var (Sum.inl 0)))) (Term.var (Sum.inl 0))⟩
       have ht := mk_isIdealTerm hut t fun _ _ hA _ ↦ by simp [t, hA.theta_zero, hA.alpha_diag]
       let yz := Sum.elim (fun j ↦ ut.evalAlpha j a b) (fun j ↦ ut.evalAlpha j b d) ∘ e.symm
       have hmem := (SplitTerm.closedSet_iff t H).mp (hH.closed ht) ![d] yz fun k ↦ by
         rcases h : e.symm k with j | j <;> simp [yz, h, hab, hbd]
       simpa [t, yz, (hut.holdsIn hM).theta_alpha b d,
         (hut.holdsIn hM).theta_alpha a b] using hmem⟩
  fun_equiv' {k} f {a b} hab i := by
    let e := finProdFinEquiv (m := k) (n := ut.arity)
    let t : L.SplitTerm := ⟨k, k * ut.arity, ut.alphaTerm i
      (Term.func f fun m ↦ ut.thetaTerm (fun j ↦ Term.var (Sum.inr (e (m, j))))
        (Term.var (Sum.inl m))) (Term.func f fun m ↦ Term.var (Sum.inl m))⟩
    have ht := mk_isIdealTerm hut t fun _ _ hA _ ↦ by simp [t, hA.theta_zero, hA.alpha_diag]
    let y := fun r ↦ ut.evalAlpha (e.symm r).2 (a (e.symm r).1) (b (e.symm r).1)
    have hmem := (SplitTerm.closedSet_iff t H).mp (hH.closed ht) b y
      fun r ↦ hab (e.symm r).1 (e.symm r).2
    have hvec : (fun m ↦ ut.evalTheta (fun j ↦ y (e (m, j))) (b m)) = a := funext fun m ↦ by
      simpa [y] using (hut.holdsIn hM).theta_alpha (a m) (b m)
    simpa [t, hvec] using hmem

/-- Relation characterization of `UrsiniTerms.idealCongruence`. -/
@[simp, grind =] theorem idealCongruence_rel (ut : L.UrsiniTerms) {V : L.Variety}
    (hut : SatisfiesUrsiniTerms V ut) (hM : V.Models M) {H : Set M}
    (hH : V.IsZeroIdeal ut.zero H) (a b : M) :
    ut.idealCongruence hut hM hH a b ↔ ∀ i, ut.evalAlpha i a b ∈ H := by rfl

/-- The `0`-kernel class of `ut.idealCongruence` recovers `H`. -/
@[simp, grind =] theorem kerClass_idealCongruence (ut : L.UrsiniTerms) {V : L.Variety}
    (hut : SatisfiesUrsiniTerms V ut) (hM : V.Models M) {H : Set M}
    (hH : V.IsZeroIdeal ut.zero H) : (ut.idealCongruence hut hM hH).kerClass ut.zero = H := by
  ext a; rw [Congruence.mem_kerClass_iff, idealCongruence_rel, ← evalZero_def]
  refine ⟨fun hα ↦ ?_, fun ha i ↦ ?_⟩
  · let t : L.SplitTerm := ⟨0, ut.arity, ut.thetaTerm (fun j ↦ Term.var (Sum.inr j)) ut.zeroTerm⟩
    have ht := mk_isIdealTerm hut t fun _ _ hA _ ↦ by simp [t, hA.theta_zero]
    simpa [t, (hut.holdsIn hM).theta_alpha a (ut.evalZero M)] using
      (SplitTerm.closedSet_iff t H).mp (hH.closed ht) Fin.elim0
        (fun j ↦ ut.evalAlpha j a (ut.evalZero M)) hα
  · let t : L.SplitTerm := ⟨0, 1, ut.alphaTerm i (Term.var (Sum.inr 0)) ut.zeroTerm⟩
    have ht := mk_isIdealTerm hut t fun _ _ hA _ ↦ by simp [t, hA.alpha_diag]
    simpa [t] using (SplitTerm.closedSet_iff t H).mp (hH.closed ht) Fin.elim0 ![a]
      fun j ↦ by fin_cases j; exact ha

end UrsiniTerms

section UrsiniDetermined

variable {V : L.Variety} {ut : L.UrsiniTerms} {M : Type w} [L.Structure M]

/-- **Ursini's Ideal-Determinedness Theorem** (Ursini 1973; Gumm–Ursini 1984). -/
theorem SatisfiesUrsiniTerms.isIdealDetermined (hut : SatisfiesUrsiniTerms V ut) :
    Variety.IsIdealDetermined.{u, v, w} V ut.zero :=
  (Variety.isIdealDetermined_iff V ut.zero).mpr fun _ _ hM _ hH ↦
    ⟨ut.idealCongruence hut hM hH, ut.kerClass_idealCongruence hut hM hH,
      fun _ hθ ↦ (hut.holdsIn hM).congruence_eq_of_kerClass_eq
        (hθ.trans (ut.kerClass_idealCongruence hut hM hH).symm)⟩

/-- For a variety satisfying Ursini terms, `0`-ideals coincide with congruence `0`-kernels. -/
theorem SatisfiesUrsiniTerms.isZeroIdeal_iff_exists_congruence (hut : SatisfiesUrsiniTerms V ut)
    (hM : V.Models M) (H : Set M) :
    V.IsZeroIdeal ut.zero H ↔ ∃ θ : L.Congruence M, θ.kerClass ut.zero = H :=
  hut.isIdealDetermined.isZeroIdeal_iff_exists_congruence hM H

/-- Equivalence between difference membership and coset membership for a `0`-ideal. -/
theorem SatisfiesUrsiniTerms.forall_evalAlpha_mem_iff_mem_thetaSet
    (hut : SatisfiesUrsiniTerms V ut) (hM : V.Models M) {H : Set M}
    (hH : V.IsZeroIdeal ut.zero H) (a b : M) :
    (∀ i, ut.evalAlpha i a b ∈ H) ↔ a ∈ ut.thetaSet H b := by
  have hiff := (hut.holdsIn hM).congruence_iff_mem_thetaSet_kerClass
    (ut.idealCongruence hut hM hH) a b
  rwa [ut.kerClass_idealCongruence hut hM hH, ut.idealCongruence_rel hut hM hH a b] at hiff

/-- Symmetry of reconstruction coset membership `a ∈ ut.thetaSet H b` for any `0`-ideal `H`. -/
theorem SatisfiesUrsiniTerms.mem_thetaSet_comm (hut : SatisfiesUrsiniTerms V ut) (hM : V.Models M)
    {H : Set M} (hH : V.IsZeroIdeal ut.zero H) (a b : M) :
    a ∈ ut.thetaSet H b ↔ b ∈ ut.thetaSet H a := by
  have hiff := (hut.holdsIn hM).mem_thetaSet_kerClass_comm (ut.idealCongruence hut hM hH) a b
  rwa [ut.kerClass_idealCongruence hut hM hH] at hiff

end UrsiniDetermined

end UrsiniBeutlerCongruenceCharacterization

/-! ### Pointed Varieties, Normal Subalgebras, and Bourn–Janelidze Semi-Abelianity -/

section PointedAndSemiAbelianVarieties

variable {L : Language.{u, v}}

/-- Convert `bt : L.BournTerms` and a closed constant `c : L.Term Empty` into `L.UrsiniTerms`. -/
@[expose] def BournTerms.toUrsiniTerms (bt : L.BournTerms) (c : L.Term Empty) : L.UrsiniTerms :=
  ⟨bt.arity, c, fun i ↦ (bt.bin i).relabel ![1, 0],
    bt.recon.relabel (Fin.cases (Fin.last bt.arity) Fin.castSucc)⟩

/-- Arity of `BournTerms.toUrsiniTerms`. -/
@[simp, grind =] theorem BournTerms.toUrsiniTerms_arity (bt : L.BournTerms) (c : L.Term Empty) :
    (bt.toUrsiniTerms c).arity = bt.arity := rfl

/-- Distinguished constant of `BournTerms.toUrsiniTerms`. -/
@[simp, grind =] theorem BournTerms.toUrsiniTerms_zero (bt : L.BournTerms) (c : L.Term Empty) :
    (bt.toUrsiniTerms c).zero = c := rfl

namespace Variety

/-- `V` is pointed at `c : L.Term Empty` iff `closedEval d A = closedEval c A` in all models. -/
def IsPointed (V : L.Variety) (c : L.Term Empty) : Prop :=
  ∀ d : L.Term Empty, ∀ (A : Type u) [L.Structure A], V.Models A → closedEval d A = closedEval c A

/-- Equivalence unfolding `Variety.IsPointed`. -/
@[grind =] theorem isPointed_iff (V : L.Variety) (c : L.Term Empty) : V.IsPointed c ↔
    ∀ d : L.Term Empty, ∀ (A : Type u) [L.Structure A], V.Models A →
      closedEval d A = closedEval c A := by rfl

/-- `H : Set M` is a normal `c`-subalgebra (congruence kernel) iff `H = θ.kerClass c`. -/
def IsNormalSubalgebra (_V : L.Variety) (c : L.Term Empty) {M : Type w} [L.Structure M]
    (H : Set M) : Prop := ∃ θ : L.Congruence M, θ.kerClass c = H

/-- Equivalence unfolding `Variety.IsNormalSubalgebra`. -/
@[grind =] theorem isNormalSubalgebra_iff (V : L.Variety) (c : L.Term Empty) {M : Type w}
    [L.Structure M] (H : Set M) :
    V.IsNormalSubalgebra c H ↔ ∃ θ : L.Congruence M, θ.kerClass c = H := by rfl

section PointedAPI

variable {V : L.Variety} {c : L.Term Empty} {M : Type w} [L.Structure M]

/-- Universe-polymorphic transfer of `V.IsPointed c` to any `V`-model `M : Type w`. -/
theorem IsPointed.closedEval_eq (hc : V.IsPointed c) (d : L.Term Empty) (hM : V.Models M) :
    closedEval d M = closedEval c M := by
  let F := V.toQuasivariety.freeObj PEmpty.{1}
  let B := Quasivariety.ModelCat.of V.toQuasivariety M ((V.toQuasivariety_models_iff M).mpr hM)
  let φ : F →[L] B := Quasivariety.freeLift (B := B) PEmpty.elim
  exact (map_closedEval φ d).symm.trans ((congrArg φ
    ((isPointed_iff V c).mp hc d F ((V.toQuasivariety_models_iff F).mp F.models))).trans
    (map_closedEval φ c))

/-- In a pointed variety, every basic operation preserves the distinguished constant. -/
theorem IsPointed.funMap_closedEval (hc : V.IsPointed c) {k : ℕ} (f : L.Functions k)
    (hM : V.Models M) : Structure.funMap f (fun _ ↦ closedEval c M) = closedEval c M := by
  have hd : closedEval (Term.func f (fun _ ↦ c)) M =
      Structure.funMap f (fun _ ↦ closedEval c M) := by simp [closedEval_def]
  exact hd.symm.trans (hc.closedEval_eq (Term.func f (fun _ ↦ c)) hM)

/-- One-element `L`-substructure `{closedEval c M}` of a `V`-model `M` when `V.IsPointed c`. -/
def IsPointed.singletonSubstructure (hc : V.IsPointed c) (hM : V.Models M) : L.Substructure M :=
  ⟨{closedEval c M}, fun f x hx ↦ by
    rw [show x = fun _ ↦ closedEval c M from funext hx]; exact hc.funMap_closedEval f hM⟩

/-- Underlying set of `IsPointed.singletonSubstructure`. -/
@[simp, grind =] theorem IsPointed.coe_singletonSubstructure (hc : V.IsPointed c)
    (hM : V.Models M) : (hc.singletonSubstructure hM : Set M) = {closedEval c M} := by rfl

/-- Membership in `IsPointed.singletonSubstructure`. -/
@[simp, grind =] theorem IsPointed.mem_singletonSubstructure_iff (hc : V.IsPointed c)
    (hM : V.Models M) {x : M} : x ∈ hc.singletonSubstructure hM ↔ x = closedEval c M := by rfl

/-- Every normal `c`-subalgebra of a `V`-model is a `0`-ideal. -/
theorem IsNormalSubalgebra.isZeroIdeal (hM : V.Models M) {H : Set M}
    (hH : V.IsNormalSubalgebra c H) : V.IsZeroIdeal c H := by
  obtain ⟨θ, rfl⟩ := (isNormalSubalgebra_iff V c H).mp hH; exact θ.isZeroIdeal_kerClass c hM

/-- Congruence kernel `θ.kerClass c` as an `L`-substructure in a pointed variety. -/
def IsPointed.kerSubstructure (hc : V.IsPointed c) (hM : V.Models M)
    (θ : L.Congruence M) : L.Substructure M :=
  ⟨θ.kerClass c, fun f _ hx ↦ by
    rw [Congruence.mem_kerClass_iff, ← hc.funMap_closedEval f hM]
    exact θ.fun_equiv f fun j ↦ Congruence.mem_kerClass_iff.mp (hx j)⟩

/-- Underlying set of `IsPointed.kerSubstructure`. -/
@[simp, grind =] theorem IsPointed.coe_kerSubstructure (hc : V.IsPointed c) (hM : V.Models M)
    (θ : L.Congruence M) : (hc.kerSubstructure hM θ : Set M) = θ.kerClass c := by rfl

/-- Membership in `IsPointed.kerSubstructure`. -/
@[simp, grind =] theorem IsPointed.mem_kerSubstructure_iff (hc : V.IsPointed c) (hM : V.Models M)
    (θ : L.Congruence M) {x : M} : x ∈ hc.kerSubstructure hM θ ↔ θ x (closedEval c M) := by rfl

/-- In a pointed variety, every `0`-ideal is the underlying set of an `L`-substructure. -/
theorem IsZeroIdeal.exists_substructure_of_isPointed (hc : V.IsPointed c) {H : Set M}
    (hH : V.IsZeroIdeal c H) : ∃ S : L.Substructure M, (S : Set M) = H := by
  refine ⟨⟨H, fun {k} f y hy ↦ ?_⟩, rfl⟩
  let t : L.SplitTerm := ⟨0, k, Term.func f fun j ↦ Term.var (Sum.inr j)⟩
  have ht := (isIdealTerm_iff V c t).mpr fun A _ hA ↦
    (SplitTerm.isIdealTermIn_iff t c A).mpr fun _ ↦ by simpa [t] using hc.funMap_closedEval f hA
  simpa [t] using (SplitTerm.closedSet_iff t H).mp (hH.closed ht) Fin.elim0 y hy

end PointedAPI

/-- `V` is pointed at `c` iff `{closedEval c A}` is an `L`-substructure in every `V`-model. -/
theorem isPointed_iff_singleton_substructure (V : L.Variety) (c : L.Term Empty) :
    V.IsPointed c ↔ ∀ (A : Type u) [L.Structure A], V.Models A →
      ∃ S : L.Substructure A, (S : Set A) = {closedEval c A} := by
  rw [isPointed_iff]; refine ⟨fun hc A _ hA ↦ ⟨((isPointed_iff V c).mpr hc).singletonSubstructure
    hA, IsPointed.coe_singletonSubstructure _ hA⟩, fun h d A _ hA ↦ ?_⟩
  obtain ⟨S, hS⟩ := h A hA
  have hmem : closedEval d A ∈ (S : Set A) := mem_substructure_closedEval d S
  rwa [hS, Set.mem_singleton_iff] at hmem

/-- Pointedness converts Bourn terms into Ursini terms with distinguished constant `c`. -/
theorem IsPointed.satisfiesUrsiniTerms_of_satisfiesBournTerms {V : L.Variety} {c : L.Term Empty}
    (hc : V.IsPointed c) {bt : L.BournTerms} (hbt : SatisfiesBournTerms V.toQuasivariety bt) :
    SatisfiesUrsiniTerms V (bt.toUrsiniTerms c) := by
  rcases bt with ⟨n, const, bin, recon⟩; rw [satisfiesUrsiniTerms_iff]; intro M _ hM
  rw [UrsiniTerms.holdsIn_iff]; have hBM := hbt M ((V.toQuasivariety_models_iff M).mpr hM)
  have hbin (i : Fin n) (a b : M) :
      ((BournTerms.mk n const bin recon).toUrsiniTerms c).evalAlpha i a b =
        (bin i).realize ![b, a] := by
    change ((bin i).relabel ![1, 0]).realize ![a, b] = (bin i).realize ![b, a]
    rw [Term.realize_relabel]; congr 1; funext j; fin_cases j <;> rfl
  refine ⟨fun i x ↦ by rw [hbin i x x, hBM.bin_diag i x, ← closedEval_def,
      (isPointed_iff V c).mp hc (const i) M hM, UrsiniTerms.evalZero_def]; rfl, fun x y ↦ ?_⟩
  change (recon.relabel (Fin.cases (Fin.last n) Fin.castSucc)).realize (Fin.snoc (fun i : Fin n ↦
    ((BournTerms.mk n const bin recon).toUrsiniTerms c).evalAlpha i x y) y) = x
  rw [Term.realize_relabel]
  have hvec : (Fin.snoc (fun i : Fin n ↦
      ((BournTerms.mk n const bin recon).toUrsiniTerms c).evalAlpha i x y) y ∘
      Fin.cases (Fin.last n) Fin.castSucc) = Fin.cons y (fun i ↦ (bin i).realize ![y, x]) := by
    funext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [hbin]
  rw [hvec]; exact hBM.recon_eq y x

/-- `V` admits pointed Ursini terms iff `V` is pointed and admits Bourn terms. -/
theorem exists_satisfiesUrsiniTerms_and_isPointed_iff (V : L.Variety) :
    (∃ ut : L.UrsiniTerms, SatisfiesUrsiniTerms V ut ∧ V.IsPointed ut.zero) ↔
      (∃ c : L.Term Empty, V.IsPointed c) ∧ V.toQuasivariety.HasBournTerms :=
  ⟨fun ⟨ut, hut, hp⟩ ↦ ⟨⟨ut.zero, hp⟩, ⟨ut.toBournTerms, hut.satisfiesBournTerms⟩⟩,
    fun ⟨⟨c, hc⟩, ⟨bt, hbt⟩⟩ ↦
      ⟨bt.toUrsiniTerms c, hc.satisfiesUrsiniTerms_of_satisfiesBournTerms hbt, hc⟩⟩

section CatAPI

variable [L.IsAlgebraic] {V : L.Variety} {c : L.Term Empty}

/-- Constant zero `L`-homomorphism `A →[L] B` sending all elements to `closedEval c B`. -/
def IsPointed.constZeroHom (hc : V.IsPointed c) (A : Type w) [L.Structure A] {B : Type w'}
    [L.Structure B] (hB : V.Models B) : A →[L] B :=
  ⟨fun _ ↦ closedEval c B, fun f _ ↦ (hc.funMap_closedEval f hB).symm, fun r ↦ isEmptyElim r⟩

/-- Evaluation of `IsPointed.constZeroHom`. -/
@[simp, grind =] theorem IsPointed.constZeroHom_apply (hc : V.IsPointed c) (A : Type w)
    [L.Structure A] {B : Type w'} [L.Structure B] (hB : V.Models B) (a : A) :
    hc.constZeroHom A hB a = closedEval c B := by rfl

/-- When `V.IsPointed c`, the one-element model is a zero object of `Variety.ModelCat V`. -/
theorem IsPointed.isZeroPUnitObj (hc : V.IsPointed c) :
    IsZero (Quasivariety.ModelCat.punitObj.{u, v, w} V.toQuasivariety) := by
  let P : Variety.ModelCat.{u, v, w} V := Quasivariety.ModelCat.punitObj V.toQuasivariety
  have hSubP : Subsingleton P := inferInstanceAs (Subsingleton PUnit.{w + 1})
  refine ⟨fun B ↦ ⟨Unique.mk ⟨Quasivariety.ModelCat.ofHom
    (hc.constZeroHom P (Variety.ModelCat.models_variety B))⟩ ?_⟩,
    fun B ↦ ⟨Unique.mk ⟨Quasivariety.ModelCat.ofHom (Language.Hom.terminal L B)⟩ ?_⟩⟩
  · exact fun g ↦ Quasivariety.ModelCat.hom_ext fun x ↦ by
      rw [hSubP.elim x (closedEval c P), map_closedEval g.hom c]
      exact (hc.constZeroHom_apply P (Variety.ModelCat.models_variety B) _).symm
  · exact fun _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ hSubP.elim _ _

/-- Pointedness yields `HasZeroObject (Variety.ModelCat V)` in any carrier universe `w`. -/
theorem IsPointed.hasZeroObject (hc : V.IsPointed c) :
    HasZeroObject (Variety.ModelCat.{u, v, w} V) :=
  ⟨Quasivariety.ModelCat.punitObj V.toQuasivariety, hc.isZeroPUnitObj⟩

/-- Canonical computable `HasZeroMorphisms` on `Variety.ModelCat.{u, v, w} V` when pointed. -/
@[instance_reducible] def IsPointed.hasZeroMorphisms (hc : V.IsPointed c) :
    HasZeroMorphisms (Variety.ModelCat.{u, v, w} V) where
  zero A B := ⟨Quasivariety.ModelCat.ofHom
    (hc.constZeroHom A (Variety.ModelCat.models_variety B))⟩
  comp_zero f Z := Quasivariety.ModelCat.hom_ext fun x ↦ by
    change (hc.constZeroHom _ (Variety.ModelCat.models_variety Z)) (f.hom x) =
      (hc.constZeroHom _ (Variety.ModelCat.models_variety Z)) x; simp
  zero_comp X {Y Z} g := Quasivariety.ModelCat.hom_ext fun x ↦ by
    change g.hom ((hc.constZeroHom X (Variety.ModelCat.models_variety Y)) x) =
      (hc.constZeroHom X (Variety.ModelCat.models_variety Z)) x; simp

/-- `Variety.ModelCat.{u, v, max u w} V` has a zero object iff `V` is pointed at some term. -/
theorem hasZeroObject_max_iff_exists_isPointed (V : L.Variety) :
    Nonempty (HasZeroObject (Variety.ModelCat.{u, v, max u w} V)) ↔
      ∃ c : L.Term Empty, V.IsPointed c := by
  refine ⟨fun ⟨hZ⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ⟨hc.hasZeroObject⟩⟩; obtain ⟨Z, hZObj⟩ := hZ.zero
  let F₀ : Variety.ModelCat.{u, v, max u w} V := V.toQuasivariety.freeObj PEmpty.{w + 1}
  let P : Variety.ModelCat.{u, v, max u w} V := Quasivariety.ModelCat.punitObj V.toQuasivariety
  let eqv : F₀ ≃[L] P := Quasivariety.ModelCat.equivOfIso
    (((Quasivariety.isInitialFreeEmpty _).uniqueUpToIso hZObj.isInitial) ≪≫
      (hZObj.isTerminal.uniqueUpToIso (Quasivariety.ModelCat.isTerminalPUnitObj _)))
  have _ : Subsingleton P := inferInstanceAs (Subsingleton PUnit.{max u w + 1})
  have hSub : Subsingleton F₀ := eqv.toEquiv.subsingleton
  obtain ⟨t₀, _⟩ := (V.toQuasivariety.qCong
    (⊥ : L.Congruence (L.Term PEmpty.{w + 1}))).quotMk_surjective (eqv.symm PUnit.unit)
  refine ⟨t₀.relabel PEmpty.elim, (isPointed_iff V _).mpr fun d M _ hM ↦ ?_⟩
  let B := Quasivariety.ModelCat.of V.toQuasivariety M ((V.toQuasivariety_models_iff M).mpr hM)
  let φ : F₀ →[L] B := Quasivariety.freeLift (B := B) PEmpty.elim
  exact (map_closedEval φ d).symm.trans ((congrArg φ (hSub.elim _ _)).trans (map_closedEval φ _))

/-- `Variety.ModelCat.{u, v, u} V` has a zero object iff `V` is pointed at some closed term. -/
theorem hasZeroObject_iff_exists_isPointed (V : L.Variety) :
    Nonempty (HasZeroObject (Variety.ModelCat.{u, v, u} V)) ↔ ∃ c : L.Term Empty, V.IsPointed c :=
  hasZeroObject_max_iff_exists_isPointed.{u, v, u} V

/-- A pointed variety satisfying Ursini terms is semi-abelian in universe `max u w`. -/
theorem IsPointed.isSemiAbelian {ut : L.UrsiniTerms} (hut : SatisfiesUrsiniTerms V ut)
    (hp : V.IsPointed ut.zero) :
    @IsSemiAbelian (Variety.ModelCat.{u, v, max u w} V) _ hp.hasZeroMorphisms := by
  let _ : HasZeroMorphisms (Variety.ModelCat.{u, v, max u w} V) := hp.hasZeroMorphisms
  let _ : HasZeroObject (Variety.ModelCat.{u, v, max u w} V) := hp.hasZeroObject
  exact ⟨⟨hp.hasZeroObject⟩, IsBournProtomodular.isProtomodular hut.isBournProtomodular,
    Variety.ModelCat.isBarrExact V, inferInstance, inferInstance⟩

/-- **Bourn–Janelidze Theorem on Semi-Abelian Varieties** (Bourn–Janelidze 2003;
Janelidze–Márki–Tholen 2002; Borceux–Bourn 2004) in carrier universe `max u w`. -/
theorem exists_isSemiAbelian_max_iff (V : L.Variety) :
    (∃ (hz : HasZeroMorphisms (Variety.ModelCat.{u, v, max u w} V)),
      @IsSemiAbelian (Variety.ModelCat.{u, v, max u w} V) _ hz) ↔
      ∃ ut : L.UrsiniTerms, SatisfiesUrsiniTerms V ut ∧ V.IsPointed ut.zero := by
  refine ⟨fun ⟨hz, hSA⟩ ↦ ?_, fun ⟨ut, hut, hp⟩ ↦ ⟨hp.hasZeroMorphisms, hp.isSemiAbelian hut⟩⟩
  let _ : HasZeroMorphisms (Variety.ModelCat.{u, v, max u w} V) := hz
  let _ : HasZeroObject (Variety.ModelCat.{u, v, max u w} V) := hSA.hasZeroObject
  obtain ⟨c, hc⟩ := (hasZeroObject_max_iff_exists_isPointed.{u, v, w} V).mp ⟨hSA.hasZeroObject⟩
  exact (exists_satisfiesUrsiniTerms_and_isPointed_iff V).mpr ⟨⟨c, hc⟩,
    (Variety.isBournProtomodular_max_iff_hasBournTerms.{u, v, w} V).mp
      hSA.isProtomodular.isBournProtomodular⟩

/-- **Bourn–Janelidze Theorem on Semi-Abelian Varieties** in carrier universe `u`. -/
theorem exists_isSemiAbelian_iff (V : L.Variety) :
    (∃ (hz : HasZeroMorphisms (Variety.ModelCat.{u, v, u} V)),
      @IsSemiAbelian (Variety.ModelCat.{u, v, u} V) _ hz) ↔
      ∃ ut : L.UrsiniTerms, SatisfiesUrsiniTerms V ut ∧ V.IsPointed ut.zero :=
  exists_isSemiAbelian_max_iff.{u, v, u} V

end CatAPI

end Variety

/-- In a model `M` of a variety `V` satisfying Ursini terms `ut`, a subset `H : Set M` is a
`0`-ideal if and only if it is a normal `ut.zero`-subalgebra (congruence kernel). -/
theorem SatisfiesUrsiniTerms.isZeroIdeal_iff_isNormalSubalgebra {V : L.Variety} {M : Type w}
    [L.Structure M] {ut : L.UrsiniTerms} (hut : SatisfiesUrsiniTerms V ut) (hM : V.Models M)
    (H : Set M) : V.IsZeroIdeal ut.zero H ↔ V.IsNormalSubalgebra ut.zero H :=
  (hut.isZeroIdeal_iff_exists_congruence hM H).trans
    (Variety.isNormalSubalgebra_iff V ut.zero H).symm

end PointedAndSemiAbelianVarieties

/-! ### Concrete Separating Witnesses: Associative Unital Rings vs Groups -/

section RingAndGroupWitnesses

/-- Canonical arity-`1` Ursini terms for `ringVariety` (`0`, `x + (-y)`, `z + y`). -/
@[expose] def ringUrsiniTerms : Language.ring.UrsiniTerms :=
  UrsiniTerms.ofGroupTerms 0 (-Term.var 0) (Term.var 0 + Term.var 1)

/-- Arity of `ringUrsiniTerms`. -/
@[simp, grind =] theorem ringUrsiniTerms_arity : ringUrsiniTerms.arity = 1 := rfl

/-- Distinguished constant of `ringUrsiniTerms`. -/
@[simp, grind =] theorem ringUrsiniTerms_zero :
    ringUrsiniTerms.zero = (0 : Language.ring.Term Empty) := rfl

private theorem ringVariety_exists_ring_u {A : Type} [str : Language.ring.Structure A]
    (hA : ringVariety.Models A) : ∃ inst : Ring A,
      (@FirstOrder.Ring.compatibleRingOfRing A inst.toAdd inst.toMul inst.toNeg inst.toOne
        inst.toZero).toStructure = str :=
  mem_ringClass_iff.mp (show Bundled.mk A str ∈ ringClass.{0} by
    rw [ringClass_def, mem_modelsFinEquations_iff]; exact hA)

/-- `ringVariety` satisfies `ringUrsiniTerms`. -/
theorem ringVariety_satisfiesUrsiniTerms : SatisfiesUrsiniTerms ringVariety ringUrsiniTerms := by
  refine Variety.satisfiesUrsiniTerms_of_groupTerms _ _ _ ?_ ?_
  · intro A _ hA x; obtain ⟨inst, hstr⟩ := ringVariety_exists_ring_u hA; subst hstr
    let _ : Ring A := inst
    let _ := FirstOrder.Ring.compatibleRingOfRing A
    simp [closedEval_def]
  · intro A _ hA x y; obtain ⟨inst, hstr⟩ := ringVariety_exists_ring_u hA; subst hstr
    let _ : Ring A := inst
    let _ := FirstOrder.Ring.compatibleRingOfRing A
    simp

/-- `ringVariety` is ideal-determined with respect to `0` in any carrier universe `w`. -/
theorem ringVariety_isIdealDetermined :
    Variety.IsIdealDetermined.{0, 0, w} ringVariety ringUrsiniTerms.zero :=
  ringVariety_satisfiesUrsiniTerms.isIdealDetermined

private theorem not_isPointed_ringVariety_any (c : Language.ring.Term Empty) :
    ¬ ringVariety.IsPointed c := fun hc ↦ by
  let _ : Language.ring.Structure ℤ := ringStructureOfRing ℤ
  let _ := FirstOrder.Ring.compatibleRingOfRing ℤ
  have hc' := (Variety.isPointed_iff _ c).mp hc
  have h01 := (hc' 0 ℤ int_models_ringVariety).trans (hc' 1 ℤ int_models_ringVariety).symm
  simp only [closedEval_def, FirstOrder.Ring.realize_zero, FirstOrder.Ring.realize_one] at h01
  exact zero_ne_one h01

/-- `ringVariety` is not pointed at `0`. -/
theorem not_isPointed_ringVariety : ¬ ringVariety.IsPointed ringUrsiniTerms.zero :=
  not_isPointed_ringVariety_any _

/-- The category of associative unital rings has no zero object. -/
theorem not_hasZeroObject_ringVariety :
    ¬ Nonempty (HasZeroObject (Variety.ModelCat.{0, 0, w} ringVariety)) :=
  (Variety.hasZeroObject_max_iff_exists_isPointed.{0, 0, w} ringVariety).not.mpr
    fun ⟨c, hc⟩ ↦ not_isPointed_ringVariety_any c hc

/-- The category of associative unital rings is not semi-abelian. -/
theorem not_exists_isSemiAbelian_ringVariety :
    ¬ ∃ (hz : HasZeroMorphisms (Variety.ModelCat.{0, 0, w} ringVariety)),
      @IsSemiAbelian (Variety.ModelCat.{0, 0, w} ringVariety) _ hz :=
  fun ⟨hz, hSA⟩ ↦ not_hasZeroObject_ringVariety.{w} ⟨@IsSemiAbelian.hasZeroObject _ _ hz hSA⟩

/-- Indexing type for the three left-hand equational axioms of groups over `Language.group`. -/
inductive GroupEquationalAxiom : Type
  /-- Associativity `(x * y) * z ≈ x * (y * z)`. -/ | mulAssoc
  /-- Left identity `1 * x ≈ x`. -/ | oneMul
  /-- Left inverse `x⁻¹ * x ≈ 1`. -/ | invMulCancel

/-- Convert a `GroupEquationalAxiom` to a finitary equation in `Language.group`. -/
def GroupEquationalAxiom.toFinEquation : GroupEquationalAxiom → Language.group.FinEquation
  | .mulAssoc =>
      ⟨3, (Term.var 0 * Term.var 1) * Term.var 2, Term.var 0 * (Term.var 1 * Term.var 2)⟩
  | .oneMul => ⟨1, 1 * Term.var 0, Term.var 0⟩
  | .invMulCancel => ⟨1, (Term.var 0)⁻¹ * Term.var 0, 1⟩

/-- Defining set of finitary equations for the variety of groups over `Language.group`. -/
def groupFinEquations : Set Language.group.FinEquation :=
  Set.range GroupEquationalAxiom.toFinEquation

/-- Definitional equality for `groupFinEquations`. -/
theorem groupFinEquations_def :
    groupFinEquations = Set.range GroupEquationalAxiom.toFinEquation := by rfl

/-- The equational variety of groups over `Language.group`. -/
def groupVariety : Language.group.Variety := ⟨groupFinEquations⟩

/-- Definitional equality for `groupVariety`. -/
theorem groupVariety_def : groupVariety = ⟨groupFinEquations⟩ := by rfl

local instance instIsAlgebraicLanguageGroup : Language.group.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Every `Group G` gives a model of `groupVariety` via `TauCeti.Group.structureOfGroup G`. -/
theorem models_groupVariety_of_group (G : Type w) [Group G] :
    @Variety.Models Language.group groupVariety G (TauCeti.Group.structureOfGroup G) := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  rw [Variety.models_iff, groupVariety_def, groupFinEquations_def]; rintro _ ⟨ax, rfl⟩
  cases ax <;> rw [GroupEquationalAxiom.toFinEquation, satisfiesEquation_iff] <;> intro v <;>
    simp [TauCeti.Group.realize_mul, TauCeti.Group.realize_one, TauCeti.Group.realize_inv,
      mul_assoc]

/-- Every model of `groupVariety` arises from a `Group` instance on its carrier. -/
theorem exists_group_of_models_groupVariety {G : Type w} [str : Language.group.Structure G]
    (hG : groupVariety.Models G) : ∃ inst : Group G,
      @TauCeti.Group.structureOfGroup G inst.toOne inst.toInv inst.toMul = str := by
  let _ : One G := TauCeti.Group.oneOfStructure G
  let _ : Inv G := TauCeti.Group.invOfStructure G
  let _ : Mul G := TauCeti.Group.mulOfStructure G
  have hstr := TauCeti.Group.structureOfGroup_ofStructure G
  rw [Variety.models_iff, groupVariety_def, groupFinEquations_def] at hG
  have hEq (ax : GroupEquationalAxiom) := satisfiesEquation_iff.mp (hG ax.toFinEquation ⟨ax, rfl⟩)
  refine ⟨Group.ofLeftAxioms (fun a b c ↦ ?_) (fun a ↦ ?_) (fun a ↦ ?_), hstr⟩
  · have h0 := hEq .mulAssoc ![a, b, c]; rw [← hstr] at h0
    simpa [GroupEquationalAxiom.toFinEquation, TauCeti.Group.realize_mul] using h0
  · have h0 := hEq .oneMul ![a]; rw [← hstr] at h0
    simpa [GroupEquationalAxiom.toFinEquation, TauCeti.Group.realize_mul,
      TauCeti.Group.realize_one] using h0
  · have h0 := hEq .invMulCancel ![a]; rw [← hstr] at h0
    simpa [GroupEquationalAxiom.toFinEquation, TauCeti.Group.realize_mul,
      TauCeti.Group.realize_inv, TauCeti.Group.realize_one] using h0

/-- Models of `groupVariety` coincide with `Group` structures. -/
theorem models_groupVariety_iff (G : Type w) [str : Language.group.Structure G] :
    groupVariety.Models G ↔ ∃ inst : Group G,
      @TauCeti.Group.structureOfGroup G inst.toOne inst.toInv inst.toMul = str :=
  ⟨exists_group_of_models_groupVariety, fun ⟨inst, hstr⟩ ↦ by
    subst hstr; exact @models_groupVariety_of_group G inst⟩

/-- `Variety.ModelCat.{0, 0, w} groupVariety` is nontrivial (`PUnit` vs `Multiplicative ℤ`). -/
instance instNontrivialGroupVarietyModelCat :
    Nontrivial (Variety.ModelCat.{0, 0, w} groupVariety) := by
  let M := Multiplicative (ULift.{w} ℤ)
  let _ : Language.group.Structure M := TauCeti.Group.structureOfGroup M
  have hM := (groupVariety.toQuasivariety_models_iff M).mpr (models_groupVariety_of_group M)
  refine ⟨⟨Quasivariety.ModelCat.punitObj _, Quasivariety.ModelCat.of _ M hM, fun h ↦ ?_⟩⟩
  have hcar : PUnit.{w + 1} = M := congrArg Quasivariety.ModelCat.carrier h
  have hsub : Subsingleton M := hcar ▸ (inferInstance : Subsingleton PUnit.{w + 1})
  exact zero_ne_one (congrArg ULift.down (Multiplicative.toAdd.injective (hsub.elim
    (Multiplicative.ofAdd (ULift.up (0 : ℤ))) (Multiplicative.ofAdd (ULift.up (1 : ℤ))))))

/-- Canonical arity-`1` Ursini terms for `groupVariety` (`1`, `x * y⁻¹`, `z * y`). -/
@[expose] def groupUrsiniTerms : Language.group.UrsiniTerms :=
  UrsiniTerms.ofGroupTerms 1 (Term.var 0)⁻¹ (Term.var 0 * Term.var 1)

/-- Arity of `groupUrsiniTerms`. -/
@[simp, grind =] theorem groupUrsiniTerms_arity : groupUrsiniTerms.arity = 1 := rfl

/-- Distinguished constant of `groupUrsiniTerms`. -/
@[simp, grind =] theorem groupUrsiniTerms_zero :
    groupUrsiniTerms.zero = (1 : Language.group.Term Empty) := rfl

/-- `groupVariety` satisfies `groupUrsiniTerms`. -/
theorem groupVariety_satisfiesUrsiniTerms :
    SatisfiesUrsiniTerms groupVariety groupUrsiniTerms := by
  refine Variety.satisfiesUrsiniTerms_of_groupTerms _ _ _ ?_ ?_
  · intro A _ hA x; obtain ⟨inst, hstr⟩ := exists_group_of_models_groupVariety hA; subst hstr
    let _ : Group A := inst
    let _ : Language.group.Structure A := TauCeti.Group.structureOfGroup A
    simp [closedEval_def, TauCeti.Group.realize_mul, TauCeti.Group.realize_inv,
      TauCeti.Group.realize_one]
  · intro A _ hA x y; obtain ⟨inst, hstr⟩ := exists_group_of_models_groupVariety hA; subst hstr
    let _ : Group A := inst
    let _ : Language.group.Structure A := TauCeti.Group.structureOfGroup A
    simp [TauCeti.Group.realize_mul, TauCeti.Group.realize_inv]

/-- `groupVariety` is ideal-determined with respect to `1` in any carrier universe `w`. -/
theorem groupVariety_isIdealDetermined :
    Variety.IsIdealDetermined.{0, 0, w} groupVariety groupUrsiniTerms.zero :=
  groupVariety_satisfiesUrsiniTerms.isIdealDetermined

private theorem group_closedTerm_realize_eq_one {G : Type w} [Group G]
    (t : Language.group.Term Empty) :
    @Term.realize Language.group G (TauCeti.Group.structureOfGroup G) Empty Empty.elim t = 1 := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  induction t with
  | var e => exact e.elim
  | func f ts ih => cases f with
    | one => exact TauCeti.Group.funMap_one _
    | inv => exact (TauCeti.Group.funMap_inv _).trans (by rw [ih 0, inv_one])
    | mul => exact (TauCeti.Group.funMap_mul _).trans (by rw [ih 0, ih 1, mul_one])

/-- `groupVariety` is pointed at `1`. -/
theorem groupVariety_isPointed : groupVariety.IsPointed groupUrsiniTerms.zero := by
  rw [Variety.isPointed_iff]; intro d M _ hM
  obtain ⟨inst, hstr⟩ := exists_group_of_models_groupVariety hM; subst hstr
  let _ : Group M := inst
  rw [closedEval_def, closedEval_def, groupUrsiniTerms_zero,
    group_closedTerm_realize_eq_one d, group_closedTerm_realize_eq_one 1]

/-- `Variety.ModelCat.{0, 0, w} groupVariety` is semi-abelian. -/
theorem groupVariety_isSemiAbelian :
    @IsSemiAbelian (Variety.ModelCat.{0, 0, w} groupVariety) _
      groupVariety_isPointed.hasZeroMorphisms :=
  groupVariety_isPointed.isSemiAbelian.{0, 0, w} groupVariety_satisfiesUrsiniTerms

/-- `Variety.ModelCat.{0, 0, w} groupVariety` admits zero morphisms making it semi-abelian. -/
theorem exists_isSemiAbelian_groupVariety :
    ∃ (hz : HasZeroMorphisms (Variety.ModelCat.{0, 0, w} groupVariety)),
      @IsSemiAbelian (Variety.ModelCat.{0, 0, w} groupVariety) _ hz :=
  ⟨groupVariety_isPointed.hasZeroMorphisms, groupVariety_isSemiAbelian⟩

end RingAndGroupWitnesses

end FirstOrder.Language
