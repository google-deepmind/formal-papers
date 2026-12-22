module

public import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Order

import PaperLib.ModelTheory.Definability.Svenonius
import PaperLib.ModelTheory.Saturation.KeislerShelah
import Mathlib.ModelTheory.Encoding

/-!
# Ultrapower Automorphism Invariance and Parameter-Free Definability

This module develops the ultrapower relation extension
`PaperLib.FirstOrder.Language.Ultrapower.relExtension` inside `namespace PaperLib`, its
preservation under parameter-free first-order definability, and András Simon's ultrapower
criterion for parameter-free definability (Madarász, Stannett, and Székely 2026, Theorem 6.12)
together with base cases and hypothesis-sharpness counterexamples, proved strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.FirstOrder.Language.Ultrapower.relExtension`: the ultrapower extension
  $R^{\mathcal{U}} \subseteq (M^{\mathcal{U}})^n$ of an $n$-ary relation $R \subseteq M^n$.
- `PaperLib.FirstOrder.Language.Ultrapower.principalEquiv`: canonical $L$-isomorphism for
  principal ultrapowers $M^{\mathrm{pure}\,i_0} \simeq_L M$.
- `PaperLib.FirstOrder.Language.Ultrapower.mapULiftEquiv`: canonical $L$-isomorphism for
  universe-lifted index types $M^{\mathcal{U}.\mathrm{map}\,\mathrm{up}} \simeq_L M^{\mathcal{U}}$.

## Main results

- `PaperLib.FirstOrder.Language.Ultrapower.relExtension_def`,
  `PaperLib.FirstOrder.Language.Ultrapower.mem_relExtension_iff_mem_starTupleSet`,
  `PaperLib.FirstOrder.Language.Ultrapower.mem_relExtension_iff`,
  `PaperLib.FirstOrder.Language.Ultrapower.coe_mem_relExtension_iff`,
  `PaperLib.FirstOrder.Language.Ultrapower.const_mem_relExtension_iff`,
  `PaperLib.FirstOrder.Language.Ultrapower.const_comp_mem_relExtension_iff`: membership
  characterizations of $R^{\mathcal{U}}$ via filter germs, representatives, and constant tuples.
- `PaperLib.FirstOrder.Language.Ultrapower.relExtension_empty`,
  `PaperLib.FirstOrder.Language.Ultrapower.relExtension_univ`,
  `PaperLib.FirstOrder.Language.Ultrapower.relExtension_mono`,
  `PaperLib.FirstOrder.Language.Ultrapower.relExtension_subset_relExtension_iff`,
  `PaperLib.FirstOrder.Language.Ultrapower.relExtension_inj`,
  `PaperLib.FirstOrder.Language.Ultrapower.relExtension_injective`,
  `PaperLib.FirstOrder.Language.Ultrapower.relExtension_union`,
  `PaperLib.FirstOrder.Language.Ultrapower.relExtension_inter`,
  `PaperLib.FirstOrder.Language.Ultrapower.relExtension_compl`,
  `PaperLib.FirstOrder.Language.Ultrapower.relExtension_sdiff`,
  `PaperLib.FirstOrder.Language.Ultrapower.relExtension_nonempty_iff`: Boolean algebra and
  monotonicity calculus for ultrapower relation extensions.
- `PaperLib.FirstOrder.Language.Ultrapower.relExtension_eq_setOfPred_of_formula`,
  `PaperLib.FirstOrder.Language.Ultrapower.relExtension_image_ultrapowerEquiv`,
  `PaperLib.FirstOrder.Language.Ultrapower.principalEquiv_coe`,
  `PaperLib.FirstOrder.Language.Ultrapower.principalEquiv_const`,
  `PaperLib.FirstOrder.Language.Ultrapower.principalEquiv_symm_apply`,
  `PaperLib.FirstOrder.Language.Ultrapower.relExtension_principalEquiv_iff`,
  `PaperLib.FirstOrder.Language.Ultrapower.mapULiftEquiv_coe`,
  `PaperLib.FirstOrder.Language.Ultrapower.mapULiftEquiv_symm_coe`,
  `PaperLib.FirstOrder.Language.Ultrapower.mapULiftEquiv_const`,
  `PaperLib.FirstOrder.Language.Ultrapower.relExtension_mapULift_iff`: Łoś-theorem
  identification on definable sets, isomorphism equivariance, and evaluation lemmas for
  principal and universe-lifted ultrapowers.
- `PaperLib.FirstOrder.Language.image_comp_equiv_eq_self_iff`,
  `PaperLib.FirstOrder.Language.empty_definable_aut_invariant`,
  `PaperLib.FirstOrder.Language.empty_definable_image_equiv`,
  `PaperLib.FirstOrder.Language.ultrapower_aut_invariant_of_empty_definable`,
  `PaperLib.FirstOrder.Language.ultrapower_image_invariant_of_empty_definable`: forward
  invariance under structure automorphisms and all ultrapower automorphisms for parameter-free
  definable relations (under standard Lean axioms).
- `PaperLib.FirstOrder.Language.empty_definable_of_isEmpty`,
  `PaperLib.FirstOrder.Language.empty_definable_of_zero_arity`,
  `PaperLib.FirstOrder.Language.empty_definable_of_forall_equiv_of_finite`: unconditional base
  cases for empty structures, nullary relations, and finite structures (under standard Lean
  axioms).
- `PaperLib.FirstOrder.Language.order_equiv_nat_apply`,
  `PaperLib.FirstOrder.Language.exists_not_empty_definable_order_nat`,
  `PaperLib.FirstOrder.Language.exists_not_empty_definable_pure_ultrapower_order_nat`: sharpness
  counterexamples on $(\mathbb{N}, \le)$ showing that invariance under $\mathrm{Aut}(M)$ alone or
  under principal ultrapowers does not imply parameter-free definability (under standard Lean
  axioms).
- `PaperLib.FirstOrder.Language.empty_definable_of_forall_ultrapower_aut_invariant`,
  `PaperLib.FirstOrder.Language.empty_definable_iff_forall_ultrapower_aut_invariant`,
  `PaperLib.FirstOrder.Language.empty_definable_of_forall_ultrapower_image_invariant`,
  `PaperLib.FirstOrder.Language.empty_definable_iff_forall_ultrapower_image_invariant`,
  `PaperLib.FirstOrder.Language.empty_definable_of_forall_ultrapower_aut_invariant_ulift`:
  Simon's ultrapower criterion (Madarász, Stannett, and Székely 2026, Theorem 6.12) in pointwise,
  biconditional, image, and universe-lifted forms, proved from Svenonius's definability theorem
  and the Keisler–Shelah ultrapower isomorphism theorem under standard Lean axioms.

## References

- Judit X. Madarász, Mike Stannett, and Gergely Székely (2026),
  *Definable coordinate geometries over fields*, The Review of Symbolic Logic, pp. 1–32,
  `doi:10.1017/S175502032610118X`, Theorem 6.12 (due to András Simon).
* Mike Stannett, *Definability from Factorised Symmetry in Ultrapowers*, arXiv:2607.29366 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter FirstOrder FirstOrder.Language FirstOrder.Language.Ultrapower

namespace PaperLib.FirstOrder.Language

universe u v w w' z z'

namespace Ultrapower

section RelExtension

variable {I : Type z} {M : Type w}

/-- Given an ultrafilter $\mathcal{U}$ on $I$ and an $n$-ary relation $R \subseteq M^n$, its
ultrapower extension $R^{\mathcal{U}} \subseteq (M^{\mathcal{U}})^n$ consists of all $n$-tuples
$xs : \mathrm{Fin}\,n \to M^{\mathcal{U}}$ whose germ tuple lies in `U.starTupleSet R`. -/
def relExtension (U : Ultrafilter I) {n : ℕ} (R : Set (Fin n → M)) :
    Set (Fin n → Ultrapower U M) :=
  (fun xs k ↦ germEquiv M U (xs k)) ⁻¹' U.starTupleSet R

/-- Definitional equality for `PaperLib.FirstOrder.Language.Ultrapower.relExtension`. -/
theorem relExtension_def (U : Ultrafilter I) {n : ℕ} (R : Set (Fin n → M)) :
    relExtension U R = (fun xs k ↦ germEquiv M U (xs k)) ⁻¹' U.starTupleSet R :=
  (rfl)

/-- An $n$-tuple $xs : \mathrm{Fin}\,n \to M^{\mathcal{U}}$ lies in `relExtension U R` if and only
if its germ tuple lies in `U.starTupleSet R`. -/
@[grind =]
theorem mem_relExtension_iff_mem_starTupleSet (U : Ultrafilter I) {n : ℕ}
    {R : Set (Fin n → M)} {xs : Fin n → Ultrapower U M} :
    xs ∈ relExtension U R ↔ (fun k ↦ germEquiv M U (xs k)) ∈ U.starTupleSet R :=
  Iff.rfl

/-- An $n$-tuple $xs : \mathrm{Fin}\,n \to M^{\mathcal{U}}$ lies in `relExtension U R` if and only
if it has coordinatewise representatives $f : \mathrm{Fin}\,n \to I \to M$ such that
$i \mapsto (f_0(i), \dots, f_{n-1}(i))$ belongs to $R$ $\mathcal{U}$-almost everywhere. -/
theorem mem_relExtension_iff (U : Ultrafilter I) {n : ℕ} {R : Set (Fin n → M)}
    {xs : Fin n → Ultrapower U M} :
    xs ∈ relExtension U R ↔
      ∃ f : Fin n → I → M,
        (∀ k, (f k : Ultrapower U M) = xs k) ∧ ∀ᶠ i in U, (fun k ↦ f k i) ∈ R := by
  rw [mem_relExtension_iff_mem_starTupleSet, Ultrafilter.starTupleSet_def]
  rfl

/-- A tuple of coerced functions $k \mapsto [f_k]_{\mathcal{U}}$ lies in `relExtension U R` if
and only if $i \mapsto (f_0(i), \dots, f_{n-1}(i))$ belongs to $R$ $\mathcal{U}$-almost
everywhere. -/
theorem coe_mem_relExtension_iff (U : Ultrafilter I) {n : ℕ} {R : Set (Fin n → M)}
    (f : Fin n → I → M) :
    (fun k ↦ (f k : Ultrapower U M)) ∈ relExtension U R ↔ ∀ᶠ i in U, (fun k ↦ f k i) ∈ R :=
  Ultrafilter.coe_mem_starTupleSet U R f

/-- A tuple of constant ultrapower elements $k \mapsto \mathrm{const}_{\mathcal{U}}(a_k)$ lies in
`relExtension U R` if and only if $a \in R$. -/
@[simp]
theorem const_mem_relExtension_iff (U : Ultrafilter I) {n : ℕ} {R : Set (Fin n → M)}
    (a : Fin n → M) :
    (fun k ↦ const U (a k)) ∈ relExtension U R ↔ a ∈ R := by
  rw [mem_relExtension_iff_mem_starTupleSet]
  simpa only [germEquiv_const] using Ultrafilter.const_mem_starTupleSet U (A := R) (a := a)

/-- The diagonal tuple `const U ∘ a` lies in `relExtension U R` if and only if `a ∈ R`. -/
theorem const_comp_mem_relExtension_iff (U : Ultrafilter I) {n : ℕ} {R : Set (Fin n → M)}
    (a : Fin n → M) :
    (const U ∘ a) ∈ relExtension U R ↔ a ∈ R :=
  const_mem_relExtension_iff U a

/-- The ultrapower extension of the empty $n$-ary relation is empty. -/
@[simp]
theorem relExtension_empty (U : Ultrafilter I) {n : ℕ} :
    relExtension U (∅ : Set (Fin n → M)) = ∅ := by
  ext xs
  simp [mem_relExtension_iff_mem_starTupleSet]

/-- The ultrapower extension of the universal $n$-ary relation is the full tuple space. -/
@[simp]
theorem relExtension_univ (U : Ultrafilter I) {n : ℕ} :
    relExtension U (Set.univ : Set (Fin n → M)) = Set.univ := by
  ext xs
  simp [mem_relExtension_iff_mem_starTupleSet]

/-- The ultrapower extension of $n$-ary relations is monotone under subset inclusion. -/
theorem relExtension_mono (U : Ultrafilter I) {n : ℕ} {R S : Set (Fin n → M)} (hRS : R ⊆ S) :
    relExtension U R ⊆ relExtension U S := fun _ hx ↦
  Ultrafilter.starTupleSet_mono U hRS hx

/-- For $n$-ary relations $R, S \subseteq M^n$, $R^{\mathcal{U}} \subseteq S^{\mathcal{U}}$ if
and only if $R \subseteq S$. -/
@[simp]
theorem relExtension_subset_relExtension_iff (U : Ultrafilter I) {n : ℕ}
    {R S : Set (Fin n → M)} :
    relExtension U R ⊆ relExtension U S ↔ R ⊆ S :=
  ⟨fun h _ ha ↦ (const_mem_relExtension_iff U _).mp (h ((const_mem_relExtension_iff U _).mpr ha)),
    relExtension_mono U⟩

/-- For $n$-ary relations $R, S \subseteq M^n$, $R^{\mathcal{U}} = S^{\mathcal{U}}$ if and only
if $R = S$. -/
@[simp]
theorem relExtension_inj (U : Ultrafilter I) {n : ℕ} {R S : Set (Fin n → M)} :
    relExtension U R = relExtension U S ↔ R = S :=
  ⟨fun h ↦ Set.Subset.antisymm ((relExtension_subset_relExtension_iff U).mp h.subset)
      ((relExtension_subset_relExtension_iff U).mp h.symm.subset),
    fun h ↦ h ▸ rfl⟩

/-- The ultrapower extension map $R \mapsto R^{\mathcal{U}}$ is injective on $n$-ary relations. -/
theorem relExtension_injective (U : Ultrafilter I) (n : ℕ) :
    Function.Injective (relExtension U (M := M) (n := n)) :=
  fun _ _ h ↦ (relExtension_inj U).mp h

/-- The ultrapower extension commutes with binary unions. -/
@[simp]
theorem relExtension_union (U : Ultrafilter I) {n : ℕ} (R S : Set (Fin n → M)) :
    relExtension U (R ∪ S) = relExtension U R ∪ relExtension U S := by
  ext xs
  simp [mem_relExtension_iff_mem_starTupleSet]

/-- The ultrapower extension commutes with binary intersections. -/
@[simp]
theorem relExtension_inter (U : Ultrafilter I) {n : ℕ} (R S : Set (Fin n → M)) :
    relExtension U (R ∩ S) = relExtension U R ∩ relExtension U S := by
  ext xs
  simp [mem_relExtension_iff_mem_starTupleSet]

/-- The ultrapower extension commutes with complements. -/
@[simp]
theorem relExtension_compl (U : Ultrafilter I) {n : ℕ} (R : Set (Fin n → M)) :
    relExtension U Rᶜ = (relExtension U R)ᶜ := by
  ext xs
  simp [mem_relExtension_iff_mem_starTupleSet]

/-- The ultrapower extension commutes with set differences. -/
@[simp]
theorem relExtension_sdiff (U : Ultrafilter I) {n : ℕ} (R S : Set (Fin n → M)) :
    relExtension U (R \ S) = relExtension U R \ relExtension U S := by
  ext xs
  simp [mem_relExtension_iff_mem_starTupleSet]

/-- For an $n$-ary relation $R \subseteq M^n$, $R^{\mathcal{U}}$ is nonempty if and only if $R$ is
nonempty. -/
@[simp]
theorem relExtension_nonempty_iff (U : Ultrafilter I) {n : ℕ} {R : Set (Fin n → M)} :
    (relExtension U R).Nonempty ↔ R.Nonempty := by
  rw [← Set.ne_empty_iff_nonempty, ← Set.ne_empty_iff_nonempty, ← relExtension_empty U, ne_eq,
    relExtension_inj]

end RelExtension

section RelExtensionModelTheory

variable {L : Language.{u, v}} {I : Type z} {M : Type w} {N : Type w'}
  [L.Structure M] [L.Structure N]

/-- **Łoś's Theorem for Ultrapower Relation Extensions**: if a relation $R \subseteq M^n$ is
defined without parameters by a first-order formula
$\varphi \in L.\mathrm{Formula}\,(\mathrm{Fin}\,n)$, then its ultrapower extension
$R^{\mathcal{U}} \subseteq (M^{\mathcal{U}})^n$ coincides with the set of tuples satisfying
$\varphi$ in $M^{\mathcal{U}}$. Holds for all $L$-structures $M$, including empty structures. -/
theorem relExtension_eq_setOfPred_of_formula (U : Ultrafilter I) {n : ℕ}
    (φ : L.Formula (Fin n)) :
    relExtension U (Set.ofPred (fun x : Fin n → M ↦ φ.Realize x)) =
      Set.ofPred (fun x : Fin n → Ultrapower U M ↦ φ.Realize x) := by
  ext xs
  rcases isEmpty_or_nonempty M with hE | hNE
  · have _ : IsEmpty (Ultrapower U M) := (isEmpty_iff M U).mpr hE
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hxs : xs = fun k ↦ const U (Fin.elim0 k) :=
        Subsingleton.elim _ _
      rw [hxs, const_mem_relExtension_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      exact (formula_realize_const U φ Fin.elim0).symm
    · have _ : IsEmpty (Fin n → Ultrapower U M) := ⟨fun g ↦ isEmptyElim (g ⟨0, hn⟩)⟩
      exact isEmptyElim xs
  · refine Quotient.induction_on_pi xs fun f ↦ ?_
    change (fun k ↦ (f k : Ultrapower U M)) ∈ relExtension U _ ↔
      (fun k ↦ (f k : Ultrapower U M)) ∈ _
    rw [coe_mem_relExtension_iff]
    simp only [Set.mem_ofPred_eq]
    exact (Ultraproduct.realize_formula_cast φ f).symm

/-- Lifting an $L$-isomorphism $e : M \simeq_L N$ to ultrapowers maps `relExtension U R` onto
`relExtension U ((fun y ↦ e ∘ y) '' R)`. -/
theorem relExtension_image_ultrapowerEquiv (U : Ultrafilter I) (e : M ≃[L] N) {n : ℕ}
    (R : Set (Fin n → M)) (xs : Fin n → Ultrapower U M) :
    (e.ultrapowerEquiv U ∘ xs) ∈ relExtension U ((fun y ↦ e ∘ y) '' R) ↔
      xs ∈ relExtension U R := by
  refine Quotient.induction_on_pi xs fun f ↦ ?_
  have h1 :
      (e.ultrapowerEquiv U ∘ fun k ↦ (f k : Ultrapower U M)) ∈
        relExtension U ((fun y ↦ e ∘ y) '' R) ↔
      ∀ᶠ i in U, (fun k ↦ e (f k i)) ∈ (fun y ↦ e ∘ y) '' R := by
    change (fun k ↦ ((fun i ↦ e (f k i)) : Ultrapower U N)) ∈ _ ↔ _
    exact coe_mem_relExtension_iff U (fun k i ↦ e (f k i))
  have h2 : (fun k ↦ (f k : Ultrapower U M)) ∈ relExtension U R ↔
      ∀ᶠ i in U, (fun k ↦ f k i) ∈ R :=
    coe_mem_relExtension_iff U f
  refine h1.trans (Iff.trans ?_ h2.symm)
  refine eventually_congr (Eventually.of_forall fun i ↦ ?_)
  constructor
  · rintro ⟨y, hy, heq⟩
    have hy' : y = fun k ↦ f k i := by
      ext k
      exact e.injective (congrFun heq k)
    exact hy' ▸ hy
  · intro hmem
    exact ⟨fun k ↦ f k i, hmem, rfl⟩

end RelExtensionModelTheory

section UltrapowerBridgeEquivs

variable {I : Type z}

/-- Canonical $L$-isomorphism between the principal ultrapower $M^{\mathrm{pure}\,i_0}$ and the
base structure $M$. -/
def principalEquiv (L : Language.{u, v}) (M : Type w) [L.Structure M] (i₀ : I) :
    Ultrapower (pure i₀ : Ultrafilter I) M ≃[L] M where
  toFun x := Quotient.liftOn' x (fun f ↦ f i₀) fun _ _ h ↦ h
  invFun := const (pure i₀)
  left_inv x := Quotient.inductionOn x fun _ ↦ Quotient.sound' (mem_pure.mpr rfl)
  right_inv _ := rfl
  map_fun' {_} f xs := Quotient.induction_on_pi xs fun g ↦ by
    change Quotient.liftOn' (Structure.funMap f fun k ↦ (g k : Ultrapower (pure i₀) M))
        (fun h ↦ h i₀) _ = Structure.funMap f fun k ↦ g k i₀
    rw [Ultraproduct.funMap_cast]
    rfl
  map_rel' {_} r xs := Quotient.induction_on_pi xs fun g ↦ by
    change Structure.RelMap r (fun k ↦ g k i₀) ↔
      Structure.RelMap r (fun k ↦ (g k : Ultrapower (pure i₀ : Ultrafilter I) M))
    have h := relMap_quotient_mk'
      ((pure i₀ : Ultrafilter I).toFilter.productSetoid fun _ ↦ M) r g
    have hev : (∀ᶠ i in (pure i₀ : Ultrafilter I).toFilter,
        Structure.RelMap r fun k ↦ g k i) ↔ Structure.RelMap r (fun k ↦ g k i₀) := by
      change (∀ᶠ i in (pure i₀ : Filter I), Structure.RelMap r fun k ↦ g k i) ↔ _
      exact eventually_pure
    exact hev.symm.trans h.symm

/-- Evaluating `PaperLib.FirstOrder.Language.Ultrapower.principalEquiv` on a coerced
representative `f : I → M` returns `f i₀`. -/
@[simp, grind =]
theorem principalEquiv_coe (L : Language.{u, v}) (M : Type w) [L.Structure M] {i₀ : I}
    (f : I → M) :
    principalEquiv L M i₀ (f : Ultrapower (pure i₀) M) = f i₀ :=
  (rfl)

/-- Evaluating `PaperLib.FirstOrder.Language.Ultrapower.principalEquiv` on a constant ultrapower
element returns the base element. -/
@[simp, grind =]
theorem principalEquiv_const (L : Language.{u, v}) (M : Type w) [L.Structure M] {i₀ : I}
    (m : M) :
    principalEquiv L M i₀ (const (pure i₀) m) = m :=
  (rfl)

/-- Evaluating the inverse of `PaperLib.FirstOrder.Language.Ultrapower.principalEquiv` yields
`FirstOrder.Language.Ultrapower.const`. -/
@[simp]
theorem principalEquiv_symm_apply (L : Language.{u, v}) (M : Type w) [L.Structure M] {i₀ : I}
    (m : M) :
    (principalEquiv L M i₀).symm m = const (pure i₀) m :=
  (rfl)

/-- Under `PaperLib.FirstOrder.Language.Ultrapower.principalEquiv`, membership in
`relExtension (pure i₀) R` reduces directly to membership in `R`. -/
theorem relExtension_principalEquiv_iff (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (i₀ : I) {n : ℕ} (R : Set (Fin n → M)) (xs : Fin n → Ultrapower (pure i₀) M) :
    xs ∈ relExtension (pure i₀) R ↔ (principalEquiv L M i₀ ∘ xs) ∈ R := by
  refine Quotient.induction_on_pi xs fun f ↦ ?_
  change (fun k ↦ (f k : Ultrapower (pure i₀) M)) ∈ relExtension (pure i₀) R ↔
    (principalEquiv L M i₀ ∘ fun k ↦ (f k : Ultrapower (pure i₀) M)) ∈ R
  rw [coe_mem_relExtension_iff]
  rfl

/-- Canonical $L$-isomorphism between the ultrapower along `U.map ULift.up` on `ULift.{z'} I`
and the ultrapower along `U` on `I`. -/
def mapULiftEquiv (L : Language.{u, v}) (M : Type w) [L.Structure M] (U : Ultrafilter I) :
    Ultrapower (U.map ULift.up : Ultrafilter (ULift.{z', z} I)) M ≃[L] Ultrapower U M where
  toFun := Quotient.map' (fun g i ↦ g (ULift.up i)) fun _ _ h ↦ h
  invFun := Quotient.map' (fun f j ↦ f j.down) fun _ _ h ↦ h
  left_inv x := Quotient.inductionOn x fun _ ↦ Quotient.sound' <|
    Filter.Eventually.of_forall fun _ ↦ rfl
  right_inv x := Quotient.inductionOn x fun _ ↦ Quotient.sound' <|
    Filter.Eventually.of_forall fun _ ↦ rfl
  map_fun' {_} f xs := Quotient.induction_on_pi xs fun g ↦ by
    change Quotient.map' (fun h i ↦ h (ULift.up i)) _
        (Structure.funMap f fun k ↦ (g k : Ultrapower (U.map ULift.up) M)) =
      Structure.funMap f fun k ↦ (fun i ↦ g k (ULift.up i) : Ultrapower U M)
    rw [Ultraproduct.funMap_cast, Ultraproduct.funMap_cast]
    rfl
  map_rel' {_} r xs := Quotient.induction_on_pi xs fun g ↦ by
    change Structure.RelMap r (fun k ↦ ((fun i ↦ g k (ULift.up i)) : Ultrapower U M)) ↔
      Structure.RelMap r (fun k ↦ (g k : Ultrapower (U.map ULift.up) M))
    have h1 := relMap_quotient_mk' (U.toFilter.productSetoid fun _ ↦ M) r
      (fun k i ↦ g k (ULift.up i))
    have h2 := relMap_quotient_mk' ((U.map ULift.up).toFilter.productSetoid fun _ ↦ M) r g
    exact h1.trans h2.symm

/-- Evaluating `PaperLib.FirstOrder.Language.Ultrapower.mapULiftEquiv` on a coerced
representative `g : ULift I → M` precomposes with `ULift.up`. -/
@[simp, grind =]
theorem mapULiftEquiv_coe (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (U : Ultrafilter I) (g : ULift.{z', z} I → M) :
    mapULiftEquiv.{u, v, w, z, z'} L M U (g : Ultrapower (U.map ULift.up) M) =
      (fun i ↦ g (ULift.up i) : Ultrapower U M) :=
  (rfl)

/-- Evaluating the inverse of `PaperLib.FirstOrder.Language.Ultrapower.mapULiftEquiv` on a
coerced representative `f : I → M` precomposes with `ULift.down`. -/
@[simp, grind =]
theorem mapULiftEquiv_symm_coe (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (U : Ultrafilter I) (f : I → M) :
    (mapULiftEquiv.{u, v, w, z, z'} L M U).symm (f : Ultrapower U M) =
      (fun j : ULift.{z', z} I ↦ f j.down : Ultrapower (U.map ULift.up) M) :=
  (rfl)

/-- Evaluating `PaperLib.FirstOrder.Language.Ultrapower.mapULiftEquiv` on a constant element
recovers the corresponding constant element in `Ultrapower U M`. -/
@[simp, grind =]
theorem mapULiftEquiv_const (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (U : Ultrafilter I) (m : M) :
    mapULiftEquiv.{u, v, w, z, z'} L M U (const (U.map ULift.up) m) = const U m :=
  (rfl)

/-- Under `PaperLib.FirstOrder.Language.Ultrapower.mapULiftEquiv`, membership in
`relExtension U R` matches membership in `relExtension (U.map ULift.up) R`. -/
theorem relExtension_mapULift_iff (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (U : Ultrafilter I) {n : ℕ} (R : Set (Fin n → M))
    (xs : Fin n → Ultrapower (U.map ULift.up) M) :
    (mapULiftEquiv.{u, v, w, z, z'} L M U ∘ xs) ∈ relExtension U R ↔
      xs ∈ relExtension (U.map ULift.up) R := by
  refine Quotient.induction_on_pi xs fun g ↦ ?_
  have h1 :
      (mapULiftEquiv.{u, v, w, z, z'} L M U ∘
          fun k ↦ (g k : Ultrapower (U.map ULift.up) M)) ∈ relExtension U R ↔
        ∀ᶠ i in U, (fun k ↦ g k (ULift.up i)) ∈ R := by
    change (fun k ↦ ((fun i ↦ g k (ULift.up i)) : Ultrapower U M)) ∈ relExtension U R ↔ _
    exact coe_mem_relExtension_iff U (fun k i ↦ g k (ULift.up i))
  have h2 : (fun k ↦ (g k : Ultrapower (U.map ULift.up) M)) ∈
        relExtension (U.map ULift.up) R ↔
      ∀ᶠ i in U.map ULift.up, (fun k ↦ g k i) ∈ R :=
    coe_mem_relExtension_iff (U.map ULift.up) g
  exact h1.trans h2.symm

end UltrapowerBridgeEquivs

end Ultrapower

section ForwardInvariance

/-- A subset `S` is setwise invariant under a bijection `α` if and only if membership in `S` is
preserved pointwise under composition with `α`. -/
theorem image_comp_equiv_eq_self_iff {N : Type*} {n : ℕ} (α : N ≃ N)
    (S : Set (Fin n → N)) :
    (fun x ↦ α ∘ x) '' S = S ↔ ∀ x : Fin n → N, (α ∘ x) ∈ S ↔ x ∈ S := by
  constructor
  · intro h x
    constructor
    · intro hx
      have hx' : (α ∘ x) ∈ (fun y ↦ α ∘ y) '' S := h.symm ▸ hx
      obtain ⟨y, hy, hyx⟩ := hx'
      have hy_eq : y = x := by
        ext k
        exact α.injective (congrFun hyx k)
      exact hy_eq ▸ hy
    · intro hx
      exact h ▸ ⟨x, hx, rfl⟩
  · intro h
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (h y).mpr hy
    · intro hx
      have hcomp : α ∘ (α.symm ∘ x) = x := by
        ext k
        simp
      refine ⟨α.symm ∘ x, (h (α.symm ∘ x)).mp ?_, hcomp⟩
      simpa only [hcomp] using hx

/-- Any $\emptyset$-definable $n$-ary relation $R \subseteq M^n$ is preserved pointwise by every
$L$-automorphism of $M$. -/
theorem empty_definable_aut_invariant {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {R : Set (Fin n → M)} (hdef : (∅ : Set M).Definable L R)
    (α : M ≃[L] M) (x : Fin n → M) :
    (α ∘ x) ∈ R ↔ x ∈ R := by
  obtain ⟨φ, rfl⟩ := Set.empty_definable_iff.mp hdef
  exact StrongHomClass.realize_formula α φ

/-- Any $\emptyset$-definable $n$-ary relation $R \subseteq M^n$ satisfies $\alpha(R) = R$ for
every $L$-automorphism $\alpha : M \simeq_L M$. -/
theorem empty_definable_image_equiv {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {R : Set (Fin n → M)} (hdef : (∅ : Set M).Definable L R)
    (α : M ≃[L] M) :
    (fun x ↦ α ∘ x) '' R = R :=
  (image_comp_equiv_eq_self_iff α.toEquiv R).mpr (empty_definable_aut_invariant hdef α)

/-- **Forward Direction of Simon's Criterion**: if $R \subseteq M^n$ is $\emptyset$-definable in
$M$, then for every index type $I$, every ultrafilter $\mathcal{U}$ on $I$, and every
$L$-automorphism $\alpha : M^{\mathcal{U}} \simeq_L M^{\mathcal{U}}$, the ultrapower extension
$R^{\mathcal{U}}$ is pointwise invariant under $\alpha$. -/
theorem ultrapower_aut_invariant_of_empty_definable {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {n : ℕ} {R : Set (Fin n → M)} (hdef : (∅ : Set M).Definable L R)
    {I : Type z} (U : Ultrafilter I) (α : Ultrapower U M ≃[L] Ultrapower U M)
    (x : Fin n → Ultrapower U M) :
    (α ∘ x) ∈ Ultrapower.relExtension U R ↔ x ∈ Ultrapower.relExtension U R := by
  obtain ⟨φ, rfl⟩ := Set.empty_definable_iff.mp hdef
  rw [Ultrapower.relExtension_eq_setOfPred_of_formula U φ]
  exact StrongHomClass.realize_formula α φ

/-- Image form of `PaperLib.FirstOrder.Language.ultrapower_aut_invariant_of_empty_definable`: if
$R \subseteq M^n$ is $\emptyset$-definable in $M$, then $\alpha(R^{\mathcal{U}}) = R^{\mathcal{U}}$
for every ultrafilter $\mathcal{U}$ and every $\alpha \in \mathrm{Aut}_L(M^{\mathcal{U}})$. -/
theorem ultrapower_image_invariant_of_empty_definable {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {n : ℕ} {R : Set (Fin n → M)} (hdef : (∅ : Set M).Definable L R)
    {I : Type z} (U : Ultrafilter I) (α : Ultrapower U M ≃[L] Ultrapower U M) :
    (fun x ↦ α ∘ x) '' Ultrapower.relExtension U R = Ultrapower.relExtension U R :=
  (image_comp_equiv_eq_self_iff α.toEquiv (Ultrapower.relExtension U R)).mpr
    (ultrapower_aut_invariant_of_empty_definable hdef U α)

end ForwardInvariance

section StandardAxiomBaseCases

/-- Over an empty $L$-structure $M$, every $n$-ary relation $R \subseteq M^n$ is unconditionally
$\emptyset$-definable. -/
theorem empty_definable_of_isEmpty {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [IsEmpty M] {n : ℕ} (R : Set (Fin n → M)) :
    (∅ : Set M).Definable L R := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases hmem : (Fin.elim0 : Fin 0 → M) ∈ R
    · have hR : R = Set.univ := Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x Fin.elim0 ▸ hmem
      exact hR ▸ Set.definable_univ
    · have hR : R = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
        hmem (Subsingleton.elim x Fin.elim0 ▸ hx)
      exact hR ▸ Set.definable_empty
  · have _ : IsEmpty (Fin n → M) := ⟨fun x ↦ isEmptyElim (x ⟨0, hn⟩)⟩
    have hR : R = ∅ := Set.eq_empty_of_forall_notMem fun x ↦ isEmptyElim x
    exact hR ▸ Set.definable_empty

/-- Every $0$-ary relation $R \subseteq (\mathrm{Fin}\,0 \to M)$ on any $L$-structure $M$ is
unconditionally $\emptyset$-definable. -/
theorem empty_definable_of_zero_arity {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (R : Set (Fin 0 → M)) :
    (∅ : Set M).Definable L R := by
  by_cases hmem : (Fin.elim0 : Fin 0 → M) ∈ R
  · have hR : R = Set.univ := Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x Fin.elim0 ▸ hmem
    exact hR ▸ Set.definable_univ
  · have hR : R = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
      hmem (Subsingleton.elim x Fin.elim0 ▸ hx)
    exact hR ▸ Set.definable_empty

private lemma exists_empty_definable_separator_of_not_equiv
    {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ} (e : Fin k ≃ M)
    (π : M ≃ M) (hπ : ¬ ∃ α : M ≃[L] M, α.toEquiv = π) :
    ∃ S : Set (Fin k → M), (∅ : Set M).Definable L S ∧ (e : Fin k → M) ∈ S ∧ (π ∘ e) ∉ S := by
  classical
  have hfail :
      (∃ (m : ℕ) (f : L.Functions m) (xs : Fin m → M),
        π (Structure.funMap f xs) ≠ Structure.funMap f (π ∘ xs)) ∨
      (∃ (m : ℕ) (r : L.Relations m) (xs : Fin m → M),
        ¬ (Structure.RelMap r (π ∘ xs) ↔ Structure.RelMap r xs)) := by
    by_contra hok
    push Not at hok
    let α : M ≃[L] M :=
      { toEquiv := π
        map_fun' := fun {m} f xs ↦ hok.1 m f xs
        map_rel' := fun {m} r xs ↦ hok.2 m r xs }
    exact hπ ⟨α, rfl⟩
  rcases hfail with ⟨m, f, xs, hne⟩ | ⟨m, r, xs, hrel⟩
  · let idx : Fin m → Fin k := fun j ↦ e.symm (xs j)
    let j₀ : Fin k := e.symm (Structure.funMap f xs)
    let φ : L.Formula (Fin k) :=
      (Term.func f (fun j ↦ Term.var (idx j))).equal (Term.var j₀)
    refine ⟨Set.ofPred φ.Realize, Set.empty_definable_iff.mpr ⟨φ, rfl⟩, ?_, ?_⟩
    · simp only [φ, Set.mem_ofPred_eq, Formula.realize_equal, Term.realize_func, Term.realize_var]
      simp [idx, j₀]
    · simp only [φ, Set.mem_ofPred_eq, Formula.realize_equal, Term.realize_func, Term.realize_var,
        Function.comp_apply]
      simpa [idx, j₀, Function.comp_def] using hne.symm
  · let idx : Fin m → Fin k := fun j ↦ e.symm (xs j)
    let φ₀ : L.Formula (Fin k) := r.formula (fun j ↦ Term.var (idx j))
    by_cases hr : Structure.RelMap r xs
    · have hrπ : ¬ Structure.RelMap r (π ∘ xs) := fun h ↦ hrel ⟨fun _ ↦ hr, fun _ ↦ h⟩
      refine ⟨Set.ofPred φ₀.Realize, Set.empty_definable_iff.mpr ⟨φ₀, rfl⟩, ?_, ?_⟩
      · simpa [φ₀, idx] using hr
      · simpa [φ₀, idx, Function.comp_def] using hrπ
    · have hrπ : Structure.RelMap r (π ∘ xs) := by
        by_contra hnot
        exact hrel ⟨fun h ↦ False.elim (hnot h), fun h ↦ False.elim (hr h)⟩
      refine ⟨Set.ofPred φ₀.not.Realize, Set.empty_definable_iff.mpr ⟨φ₀.not, rfl⟩, ?_, ?_⟩
      · simpa [φ₀, idx] using hr
      · simpa [φ₀, idx, Function.comp_def] using hrπ

/-- **Finite Base Case**: over any finite $L$-structure $M$ (in any language $L$, without
restricting the cardinality of $L$), every $n$-ary relation $R \subseteq M^n$ invariant under
$\mathrm{Aut}_L(M)$ is $\emptyset$-definable in $M$. Proved strictly under standard Lean axioms. -/
theorem empty_definable_of_forall_equiv_of_finite {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Finite M] {n : ℕ} {R : Set (Fin n → M)}
    (hinv : ∀ (α : M ≃[L] M) (x : Fin n → M), (α ∘ x) ∈ R ↔ x ∈ R) :
    (∅ : Set M).Definable L R := by
  classical
  rcases isEmpty_or_nonempty M with hE | _
  · exact empty_definable_of_isEmpty R
  let _ : Fintype M := Fintype.ofFinite M
  let _ : Fintype (M ≃ M) := Fintype.ofFinite (M ≃ M)
  let _ : Fintype (Fin n → M) := Fintype.ofFinite (Fin n → M)
  let k : ℕ := Fintype.card M
  let e : Fin k ≃ M := (Fintype.equivFin M).symm
  let eqPairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hInjDef : (∅ : Set M).Definable L {v : Fin k → M | Function.Injective v} := by
    have hEq :
        {v : Fin k → M | Function.Injective v} =
          ⋂ p ∈ eqPairs, {v : Fin k → M | v p.1 ≠ v p.2} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ,
        true_and, eqPairs]
      constructor
      · intro hv p hp hval
        exact hp (hv hval)
      · intro hv i j hval
        by_contra hp
        exact hv (i, j) hp hval
    rw [hEq]
    refine Set.definable_biInter_finset (fun p ↦ ?_) eqPairs
    have hNe : (∅ : Set M).Definable L ({v : Fin k → M | v p.1 = v p.2}ᶜ) := by
      refine Set.Definable.compl ?_
      exact Set.empty_definable_iff.mpr ⟨(Term.var p.1).equal (Term.var p.2), by ext v; simp⟩
    exact hNe
  let bad : Finset (M ≃ M) := Finset.univ.filter fun π ↦ ¬ ∃ α : M ≃[L] M, α.toEquiv = π
  have hSep : ∀ π : M ≃ M, ∃ S : Set (Fin k → M),
      (∅ : Set M).Definable L S ∧ (π ∈ bad → (e : Fin k → M) ∈ S ∧ (π ∘ e) ∉ S) := fun π ↦ by
    by_cases hπ : π ∈ bad
    · have hπ' : ¬ ∃ α : M ≃[L] M, α.toEquiv = π := (Finset.mem_filter.mp hπ).2
      obtain ⟨S, hSdef, heS, hπS⟩ := exists_empty_definable_separator_of_not_equiv e π hπ'
      exact ⟨S, hSdef, fun _ ↦ ⟨heS, hπS⟩⟩
    · exact ⟨Set.univ, Set.definable_univ, fun h ↦ False.elim (hπ h)⟩
  choose sep hSepDef hSepSpec using hSep
  let diagSet : Set (Fin k → M) :=
    {v : Fin k → M | Function.Injective v} ∩ ⋂ π ∈ bad, sep π
  have hDiagDef : (∅ : Set M).Definable L diagSet :=
    hInjDef.inter (Set.definable_biInter_finset (fun π ↦ hSepDef π) bad)
  have hDiagSpec : ∀ v : Fin k → M, v ∈ diagSet ↔ ∃ α : M ≃[L] M, v = α ∘ e := by
    intro v
    constructor
    · rintro ⟨hvInj, hvBad⟩
      have hvBij : Function.Bijective v :=
        (Fintype.bijective_iff_injective_and_card v).mpr ⟨hvInj, by simp [k]⟩
      let π : M ≃ M := e.symm.trans (Equiv.ofBijective v hvBij)
      have hπe : π ∘ e = v := by
        ext i
        simp [π]
      have hNotBad : π ∉ bad := by
        intro hmem
        have hvSep : v ∈ sep π := Set.mem_iInter₂.mp hvBad π hmem
        exact (hSepSpec π hmem).2 (hπe ▸ hvSep)
      have hEquiv : ∃ α : M ≃[L] M, α.toEquiv = π := by
        by_contra hnone
        exact hNotBad (Finset.mem_filter.mpr ⟨Finset.mem_univ π, hnone⟩)
      obtain ⟨α, hα⟩ := hEquiv
      refine ⟨α, ?_⟩
      rw [← hπe, ← hα]
      rfl
    · rintro ⟨α, rfl⟩
      refine ⟨α.injective.comp e.injective, Set.mem_iInter₂.mpr fun π hπ ↦ ?_⟩
      obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.mp (hSepDef π)
      have heMem : (e : Fin k → M) ∈ sep π := (hSepSpec π hπ).1
      rw [hφ, Set.mem_ofPred_eq] at heMem ⊢
      exact (StrongHomClass.realize_formula α φ).mpr heMem
  let orbitSet : (Fin n → M) → Set (Fin n → M) :=
    fun a ↦ {x : Fin n → M | ∃ v : Fin k → M, v ∈ diagSet ∧ ∀ j : Fin n, x j = v (e.symm (a j))}
  have hOrbitDef : ∀ a : Fin n → M, (∅ : Set M).Definable L (orbitSet a) := fun a ↦ by
    let T : Set ((Fin n ⊕ Fin k) → M) :=
      {w | w ∘ Sum.inr ∈ diagSet} ∩
        ⋂ j ∈ (Finset.univ : Finset (Fin n)), {w | w (Sum.inl j) = w (Sum.inr (e.symm (a j)))}
    have hTDef : (∅ : Set M).Definable L T := by
      refine (hDiagDef.preimage_comp Sum.inr).inter (Set.definable_biInter_finset (fun j ↦ ?_) _)
      exact Set.empty_definable_iff.mpr
        ⟨(Term.var (Sum.inl j)).equal (Term.var (Sum.inr (e.symm (a j)))), by ext w; simp⟩
    have hEqOrbit : orbitSet a = {x : Fin n → M | ∃ v : Fin k → M, Sum.elim x v ∈ T} := by
      ext x
      simp only [orbitSet, T, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_univ, forall_true_left, Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr]
    rw [hEqOrbit]
    exact Set.Definable.exists_of_finite hTDef
  let rFin : Finset (Fin n → M) := Finset.univ.filter (· ∈ R)
  have hR : R = ⋃ a ∈ rFin, orbitSet a := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, rFin]
    constructor
    · intro hx
      refine ⟨x, hx, (Language.Equiv.refl L M) ∘ e,
        (hDiagSpec _).mpr ⟨Language.Equiv.refl L M, rfl⟩, fun j ↦ ?_⟩
      simp
    · rintro ⟨a, haR, v, hvDiag, hvEq⟩
      obtain ⟨α, rfl⟩ := (hDiagSpec v).mp hvDiag
      have hxEq : x = α ∘ a := by
        ext j
        rw [hvEq j]
        simp
      rw [hxEq]
      exact (hinv α a).mpr haR
  rw [hR]
  exact Set.definable_biUnion_finset (fun a ↦ hOrbitDef a) rFin

end StandardAxiomBaseCases

section SharpnessCounterexamples

attribute [local instance] Language.orderStructure

/-- Every automorphism of $(\mathbb{N}, \le)$ in `FirstOrder.Language.order` is the identity. -/
theorem order_equiv_nat_apply (α : ℕ ≃[Language.order] ℕ) (k : ℕ) : α k = k := by
  have hmono : ∀ (β : ℕ ≃[Language.order] ℕ) (x y : ℕ), x ≤ y ↔ β x ≤ β y := fun β x y ↦ by
    have hrel := β.map_rel Language.orderRel.le ![x, y]
    change (β x ≤ β y) ↔ (x ≤ y) at hrel
    exact hrel.symm
  have hle : ∀ (β : ℕ ≃[Language.order] ℕ) (k : ℕ), k ≤ β k := by
    intro β k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt : β k < β (k + 1) := lt_of_le_of_ne
        ((hmono β k (k + 1)).mp (Nat.le_succ k))
        (fun heq ↦ Nat.ne_of_lt (Nat.lt_succ_self k) (β.injective heq))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)
  refine le_antisymm ?_ (hle α k)
  simpa using hle α.symm (α k)

/-- **Sharpness Counterexample (Base-Structure Automorphisms Alone)**: on $(\mathbb{N}, \le)$,
there exists a unary relation $R \subseteq \mathbb{N}^1$ that is invariant under every
automorphism of $(\mathbb{N}, \le)$ (in fact $\mathrm{Aut}(\mathbb{N}, \le) = \{\mathrm{id}\}$),
yet is not $\emptyset$-definable in `FirstOrder.Language.order`. Proved strictly under standard
Lean axioms via countable diagonalization over `Language.order.Formula (Fin 1)`. -/
theorem exists_not_empty_definable_order_nat :
    ∃ R : Set (Fin 1 → ℕ),
      (∀ (α : ℕ ≃[Language.order] ℕ) (x : Fin 1 → ℕ), (α ∘ x) ∈ R ↔ x ∈ R) ∧
        ¬ (∅ : Set ℕ).Definable Language.order R := by
  have _ : Nonempty (Language.order.Formula (Fin 1)) := ⟨⊥⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Language.order.Formula (Fin 1))
  let R : Set (Fin 1 → ℕ) := {x | ¬ (enum (x 0)).Realize x}
  refine ⟨R, fun α x ↦ ?_, fun hdef ↦ ?_⟩
  · have hEq : α ∘ x = x := funext fun j ↦ order_equiv_nat_apply α (x j)
    rw [hEq]
  · obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.mp hdef
    obtain ⟨k, rfl⟩ := henum φ
    have hk := Set.ext_iff.mp hφ (fun _ ↦ k)
    simp only [R, Set.mem_ofPred_eq] at hk
    exact iff_not_self hk.symm

/-- **Sharpness Counterexample (Principal Ultrapowers)**: on $(\mathbb{N}, \le)$, there exists a
unary relation $R \subseteq \mathbb{N}^1$ whose principal ultrapower extensions
$R^{\mathrm{pure}\,i_0}$ are preserved by all automorphisms of $\mathbb{N}^{\mathrm{pure}\,i_0}$
for every index set $I : \mathrm{Type}\,z$ and $i_0 \in I$, yet $R$ is not $\emptyset$-definable.
Proved strictly under standard Lean axioms. -/
theorem exists_not_empty_definable_pure_ultrapower_order_nat :
    ∃ R : Set (Fin 1 → ℕ),
      (∀ {I : Type z} (i₀ : I)
        (α : Ultrapower (pure i₀) ℕ ≃[Language.order] Ultrapower (pure i₀) ℕ)
        (x : Fin 1 → Ultrapower (pure i₀) ℕ),
        (α ∘ x) ∈ Ultrapower.relExtension (pure i₀) R ↔
          x ∈ Ultrapower.relExtension (pure i₀) R) ∧
        ¬ (∅ : Set ℕ).Definable Language.order R := by
  obtain ⟨R, _, hnotdef⟩ := exists_not_empty_definable_order_nat
  refine ⟨R, fun {I} i₀ α x ↦ ?_, hnotdef⟩
  let e : Ultrapower (pure i₀) ℕ ≃[Language.order] ℕ :=
    Ultrapower.principalEquiv Language.order ℕ i₀
  let β : ℕ ≃[Language.order] ℕ := (e.comp α).comp e.symm
  have hα : α ∘ x = x := by
    ext j
    have hβ : β (e (x j)) = e (x j) := order_equiv_nat_apply β (e (x j))
    have hEq : e (α (x j)) = e (x j) := by simpa [β] using hβ
    exact e.injective hEq
  rw [hα]

end SharpnessCounterexamples

section SimonUltrapowerCriterion

private theorem ultrapower_addRel_isExpansionOn {L : Language.{u, v}} {n : ℕ}
    {M : Type w} [L.Structure M] [(addRelLang L n).Structure M]
    [(addRelLHom L n).IsExpansionOn M] {I : Type z} (U : Ultrafilter I) :
    (addRelLHom L n).IsExpansionOn (Ultrapower U M) := by
  refine ⟨fun {m} f xs ↦ ?_, fun {m} r xs ↦ ?_⟩
  · refine Quotient.induction_on_pi xs fun g ↦ ?_
    have hL : @Structure.funMap (addRelLang L n) (Ultrapower U M) _ m
          ((addRelLHom L n).onFunction f) (fun k ↦ (g k : Ultrapower U M)) =
        ((fun i ↦ @Structure.funMap (addRelLang L n) M _ m
          ((addRelLHom L n).onFunction f) (fun k ↦ g k i)) : Ultrapower U M) :=
      Ultraproduct.funMap_cast ((addRelLHom L n).onFunction f) g
    have hR : @Structure.funMap L (Ultrapower U M) _ m f (fun k ↦ (g k : Ultrapower U M)) =
        ((fun i ↦ @Structure.funMap L M _ m f (fun k ↦ g k i)) : Ultrapower U M) :=
      Ultraproduct.funMap_cast f g
    have hfun : (fun i ↦ @Structure.funMap (addRelLang L n) M _ m
          ((addRelLHom L n).onFunction f) (fun k ↦ g k i)) =
        (fun i ↦ @Structure.funMap L M _ m f (fun k ↦ g k i)) :=
      funext fun i ↦ LHom.map_onFunction (addRelLHom L n) f (fun k ↦ g k i)
    exact (hL.trans (by rw [hfun])).trans hR.symm
  · refine Quotient.induction_on_pi xs fun g ↦ propext ?_
    have h1 := relMap_quotient_mk' (U.toFilter.productSetoid fun _ ↦ M)
      ((addRelLHom L n).onRelation r) g
    have h2 := relMap_quotient_mk' (U.toFilter.productSetoid fun _ ↦ M) r g
    refine h1.trans (Iff.trans ?_ h2.symm)
    refine eventually_congr (Eventually.of_forall fun i ↦ ?_)
    exact eq_iff_iff.mp (LHom.map_onRelation (addRelLHom L n) r (fun k ↦ g k i))

/-- **Simon's Ultrapower Criterion for Parameter-Free Definability** (Madarász, Stannett, and
Székely (2026), "Definable coordinate geometries over fields", *The Review of Symbolic Logic*,
pp. 1–32, DOI: 10.1017/S175502032610118X, Theorem 6.12, due to András Simon): an $n$-ary relation
$R \subseteq M^n$ on an $L$-structure $M : \mathrm{Type}\,w$ in language
$L : \mathrm{Language}.\{u, v\}$ is $\emptyset$-definable in $M$ whenever for every index type
$I : \mathrm{Type}\,(\max u\,v\,w)$, every ultrafilter $\mathcal{U}$ on $I$, and every
$L$-automorphism $\alpha$ of $M^{\mathcal{U}}$, the ultrapower extension $R^{\mathcal{U}}$ is
pointwise invariant under $\alpha$.

Proved by combining Svenonius's definability theorem
(`FirstOrder.Language.svenonius_exists_equiv_not_preserve`) with the Keisler–Shelah ultrapower
isomorphism theorem
(`PaperLib.FirstOrder.Language.ElementarilyEquivalent.exists_ultrapower_equiv`). -/
theorem empty_definable_of_forall_ultrapower_aut_invariant
    {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ} {R : Set (Fin n → M)}
    (hinv : ∀ {I : Type (max u v w)} (U : Ultrafilter I)
      (α : Ultrapower U M ≃[L] Ultrapower U M) (x : Fin n → Ultrapower U M),
      (α ∘ x) ∈ Ultrapower.relExtension U R ↔ x ∈ Ultrapower.relExtension U R) :
    (∅ : Set M).Definable L R := by
  classical
  by_contra hndef
  let L' := addRelLang L n
  obtain ⟨D, sD, β, x, hEquiv, hx, hβx⟩ := svenonius_exists_equiv_not_preserve hndef
  let _ : L'.Structure D := sD
  let _ : L.Structure D := (addRelLHom L n).reduct D
  let _ : L'.Structure M := addRelStructure L M R
  have _ : (addRelLHom L n).IsExpansionOn M := addRelLHom_isExpansionOn L M R
  have _ : (addRelLHom L n).IsExpansionOn D := addRelLHom_reduct_isExpansionOn D
  obtain ⟨I, U, ⟨ψ⟩⟩ :=
    PaperLib.FirstOrder.Language.ElementarilyEquivalent.exists_ultrapower_equiv hEquiv
  have _ : (addRelLHom L n).IsExpansionOn (Ultrapower U M) := ultrapower_addRel_isExpansionOn U
  have _ : (addRelLHom L n).IsExpansionOn (Ultrapower U D) := ultrapower_addRel_isExpansionOn U
  let ψL : Ultrapower U M ≃[L] Ultrapower U D :=
    { toEquiv := ψ.toEquiv
      map_fun' := fun {m} f xs ↦ by
        rw [← LHom.map_onFunction (addRelLHom L n) f,
          ← LHom.map_onFunction (addRelLHom L n) f]
        exact ψ.map_fun ((addRelLHom L n).onFunction f) xs
      map_rel' := fun {m} r xs ↦ by
        rw [← LHom.map_onRelation (addRelLHom L n) r,
          ← LHom.map_onRelation (addRelLHom L n) r]
        exact ψ.map_rel ((addRelLHom L n).onRelation r) xs }
  let α : Ultrapower U M ≃[L] Ultrapower U M := (ψL.symm.comp (β.ultrapowerEquiv U)).comp ψL
  have hψ_relExt : ∀ ys : Fin n → Ultrapower U M,
      ys ∈ Ultrapower.relExtension U R ↔
        (ψ ∘ ys) ∈ Ultrapower.relExtension U (addRelPred L D) := by
    intro ys
    refine Quotient.induction_on_pi ys fun g ↦ ?_
    obtain ⟨h, hh⟩ : ∃ h : Fin n → I → D,
        (fun k ↦ (h k : Ultrapower U D)) = ψ ∘ fun k ↦ (g k : Ultrapower U M) := by
      choose h hh using fun k ↦ Quotient.exists_rep (ψ (g k : Ultrapower U M))
      exact ⟨h, funext hh⟩
    have hM' : (∀ᶠ i in U, (fun k ↦ g k i) ∈ R) ↔
        Structure.RelMap (addRelSymb L n) (fun k ↦ (g k : Ultrapower U M)) :=
      (relMap_quotient_mk' (U.toFilter.productSetoid fun _ ↦ M) (addRelSymb L n) g).symm
    have hD' : Structure.RelMap (addRelSymb L n) (fun k ↦ (h k : Ultrapower U D)) ↔
        (∀ᶠ i in U, (fun k ↦ h k i) ∈ addRelPred L D) :=
      relMap_quotient_mk' (U.toFilter.productSetoid fun _ ↦ D) (addRelSymb L n) h
    have hψRel : Structure.RelMap (addRelSymb L n) (fun k ↦ (h k : Ultrapower U D)) ↔
        Structure.RelMap (addRelSymb L n) (fun k ↦ (g k : Ultrapower U M)) := by
      rw [hh]
      exact ψ.map_rel (addRelSymb L n) (fun k ↦ (g k : Ultrapower U M))
    have hMem_eq :
        (fun k ↦ (h k : Ultrapower U D)) ∈ Ultrapower.relExtension U (addRelPred L D) ↔
          (ψ ∘ fun k ↦ (g k : Ultrapower U M)) ∈ Ultrapower.relExtension U (addRelPred L D) := by
      rw [hh]
      exact Iff.rfl
    exact (Ultrapower.coe_mem_relExtension_iff U g).trans
      (hM'.trans (hψRel.symm.trans
        (hD'.trans ((Ultrapower.coe_mem_relExtension_iff U h).symm.trans hMem_eq))))
  let zs : Fin n → Ultrapower U D := Language.Ultrapower.const U ∘ x
  let ys : Fin n → Ultrapower U M := ψL.symm ∘ zs
  have hψys : (ψ ∘ ys) = zs := by
    ext k
    change ψ (ψ.symm (zs k)) = zs k
    simp
  have hαys : (ψ ∘ (α ∘ ys)) = (β.ultrapowerEquiv U ∘ zs) := by
    ext k
    change ψ (ψ.symm (β.ultrapowerEquiv U (ψ (ψ.symm (zs k))))) = β.ultrapowerEquiv U (zs k)
    simp
  have hβUzs : (β.ultrapowerEquiv U ∘ zs) = Language.Ultrapower.const U ∘ (β ∘ x) := by
    ext k
    exact β.ultrapowerEquiv_const U (x k)
  have hInvYs := hinv U α ys
  rw [hψ_relExt ys, hψys, hψ_relExt (α ∘ ys), hαys, hβUzs,
    Ultrapower.const_comp_mem_relExtension_iff,
    Ultrapower.const_comp_mem_relExtension_iff] at hInvYs
  exact hβx (hInvYs.mpr hx)

/-- **Simon's Ultrapower Criterion (Biconditional Pointwise Form)**: an $n$-ary relation
$R \subseteq M^n$ is $\emptyset$-definable in $M$ if and only if for every index type
$I : \mathrm{Type}\,(\max u\,v\,w)$, every ultrafilter $\mathcal{U}$ on $I$, and every
$L$-automorphism $\alpha$ of $M^{\mathcal{U}}$, $R^{\mathcal{U}}$ is pointwise invariant under
$\alpha$. -/
theorem empty_definable_iff_forall_ultrapower_aut_invariant
    {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ} {R : Set (Fin n → M)} :
    (∅ : Set M).Definable L R ↔
      ∀ {I : Type (max u v w)} (U : Ultrafilter I)
        (α : Ultrapower U M ≃[L] Ultrapower U M) (x : Fin n → Ultrapower U M),
        (α ∘ x) ∈ Ultrapower.relExtension U R ↔ x ∈ Ultrapower.relExtension U R :=
  ⟨fun hdef _ U α x ↦ ultrapower_aut_invariant_of_empty_definable hdef U α x,
    empty_definable_of_forall_ultrapower_aut_invariant⟩

/-- **Simon's Ultrapower Criterion (Setwise Image Form)**: if for every index type
$I : \mathrm{Type}\,(\max u\,v\,w)$, every ultrafilter $\mathcal{U}$ on $I$, and every
$L$-automorphism $\alpha$ of $M^{\mathcal{U}}$ one has $\alpha(R^{\mathcal{U}}) = R^{\mathcal{U}}$,
then $R$ is $\emptyset$-definable in $M$. -/
theorem empty_definable_of_forall_ultrapower_image_invariant
    {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ} {R : Set (Fin n → M)}
    (hinv : ∀ {I : Type (max u v w)} (U : Ultrafilter I)
      (α : Ultrapower U M ≃[L] Ultrapower U M),
      (fun x ↦ α ∘ x) '' Ultrapower.relExtension U R = Ultrapower.relExtension U R) :
    (∅ : Set M).Definable L R :=
  empty_definable_of_forall_ultrapower_aut_invariant fun U α ↦
    (image_comp_equiv_eq_self_iff α.toEquiv (Ultrapower.relExtension U R)).mp (hinv U α)

/-- **Simon's Ultrapower Criterion (Biconditional Setwise Image Form)**: an $n$-ary relation
$R \subseteq M^n$ is $\emptyset$-definable in $M$ if and only if $\alpha(R^{\mathcal{U}}) =
R^{\mathcal{U}}$ for every index type $I : \mathrm{Type}\,(\max u\,v\,w)$, every ultrafilter
$\mathcal{U}$ on $I$, and every $L$-automorphism $\alpha$ of $M^{\mathcal{U}}$. -/
theorem empty_definable_iff_forall_ultrapower_image_invariant
    {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ} {R : Set (Fin n → M)} :
    (∅ : Set M).Definable L R ↔
      ∀ {I : Type (max u v w)} (U : Ultrafilter I)
        (α : Ultrapower U M ≃[L] Ultrapower U M),
        (fun x ↦ α ∘ x) '' Ultrapower.relExtension U R = Ultrapower.relExtension U R :=
  ⟨fun hdef _ U α ↦ ultrapower_image_invariant_of_empty_definable hdef U α,
    empty_definable_of_forall_ultrapower_image_invariant⟩

/-- **Simon's Ultrapower Criterion (Universe-Lifted Form)**: invariance of $R^{\mathcal{U}}$ under
automorphisms of $M^{\mathcal{U}}$ for all index types $I : \mathrm{Type}\,(\max u\,v\,w\,z)$ at
any higher universe level $\max u\,v\,w\,z$ implies $\emptyset$-definability of $R$ in $M$. -/
theorem empty_definable_of_forall_ultrapower_aut_invariant_ulift
    {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ} {R : Set (Fin n → M)}
    (hinv : ∀ {I : Type (max u v w z)} (U : Ultrafilter I)
      (α : Ultrapower U M ≃[L] Ultrapower U M) (x : Fin n → Ultrapower U M),
      (α ∘ x) ∈ Ultrapower.relExtension U R ↔ x ∈ Ultrapower.relExtension U R) :
    (∅ : Set M).Definable L R := by
  refine empty_definable_of_forall_ultrapower_aut_invariant fun {I} U α x ↦ ?_
  let e : Ultrapower (U.map ULift.up : Ultrafilter (ULift.{z, max u v w} I)) M ≃[L]
      Ultrapower U M :=
    Ultrapower.mapULiftEquiv.{u, v, w, max u v w, z} L M U
  let β : Ultrapower (U.map ULift.up : Ultrafilter (ULift.{z, max u v w} I)) M ≃[L]
      Ultrapower (U.map ULift.up : Ultrafilter (ULift.{z, max u v w} I)) M :=
    (e.symm.comp α).comp e
  have hβ := hinv (U.map ULift.up) β (e.symm ∘ x)
  have h1 : (β ∘ (e.symm ∘ x)) ∈ Ultrapower.relExtension (U.map ULift.up) R ↔
      (α ∘ x) ∈ Ultrapower.relExtension U R := by
    have hcomp : β ∘ (e.symm ∘ x) = e.symm ∘ (α ∘ x) := by
      ext j
      simp [β]
    rw [hcomp]
    have hcomp2 : e ∘ (e.symm ∘ (α ∘ x)) = α ∘ x := by
      ext j
      simp
    have hrel : (e ∘ (e.symm ∘ (α ∘ x))) ∈ Ultrapower.relExtension U R ↔
        (e.symm ∘ (α ∘ x)) ∈ Ultrapower.relExtension (U.map ULift.up) R :=
      Ultrapower.relExtension_mapULift_iff.{u, v, w, max u v w, z} L M U R (e.symm ∘ (α ∘ x))
    rw [hcomp2] at hrel
    exact hrel.symm
  have h2 : (e.symm ∘ x) ∈ Ultrapower.relExtension (U.map ULift.up) R ↔
      x ∈ Ultrapower.relExtension U R := by
    have hcomp2 : e ∘ (e.symm ∘ x) = x := by
      ext j
      simp
    have hrel : (e ∘ (e.symm ∘ x)) ∈ Ultrapower.relExtension U R ↔
        (e.symm ∘ x) ∈ Ultrapower.relExtension (U.map ULift.up) R :=
      Ultrapower.relExtension_mapULift_iff.{u, v, w, max u v w, z} L M U R (e.symm ∘ x)
    rw [hcomp2] at hrel
    exact hrel.symm
  exact h1.symm.trans (hβ.trans h2)

end SimonUltrapowerCriterion

end PaperLib.FirstOrder.Language
