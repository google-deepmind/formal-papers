module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Heyting.Hom
public import Mathlib.Order.PFilter

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice

/-!
# Heyting Homomorphisms, Implicative Filters, Oprema, Terms, and Local Finiteness

This module develops dual upset Heyting implication (`UpperSet.mem_ofDual_himp_iff`), indexed
product `HeytingHom`s (`HeytingHom.eval`, `HeytingHom.pi`), unbundled Heyting homomorphisms
(`HeytingAlgebra.IsHeytingHom`), implicative filters (`HeytingAlgebra.IsImplicativeFilter`) and
their canonical bridges to Mathlib's `Order.IsPFilter` / `Order.PFilter`, oprema
(`HeytingAlgebra.IsOpremum`) and their equivalence with `IsGreatest {x : H | x < ⊤}`, subdirect
irreducibility (`HeytingAlgebra.IsSubdirectlyIrreducible`), algebraic Heyting terms
(`HeytingAlgebra.Term`), bounded implication-depth spans (`HeytingAlgebra.heytingBoundedSpan`), and
Birkhoff closure of locally and uniformly finite Heyting algebras (`HeytingAlgebra.IsLocallyFinite`,
`HeytingAlgebra.IsUniformlyFinite`).

## Main declarations

- `UpperSet.mem_sdiff_iff`, `UpperSet.mem_hnot_iff`, `UpperSet.mem_ofDual_himp_iff`,
  `UpperSet.mem_ofDual_compl_iff`, `UpperSet.nontrivial_orderDual_of_nonempty`.
- `HeytingHom.eval`, `HeytingHom.pi`, `HeytingHom.eval_comp_pi`: indexed product `HeytingHom`s.
- `HeytingAlgebra.IsHeytingHom`, `HeytingHomClass.isHeytingHom`, `HeytingHom.ofIsHeytingHom`,
  `HeytingAlgebra.IsImplicativeFilter`, `HeytingAlgebra.isImplicativeFilter_iff_isPFilter`,
  `HeytingAlgebra.IsImplicativeFilter.toPFilter`, `Order.PFilter.isImplicativeFilter`,
  `Order.PFilter.mp_mem`, `Order.PFilter.himp_mem_of_mem`,
  `HeytingAlgebra.IsHeytingHom.isPFilter_ker`, `HeytingHomClass.isPFilter_ker`,
  `HeytingAlgebra.IsOpremum`, `HeytingAlgebra.isOpremum_iff_isGreatest_lt_top`,
  `HeytingAlgebra.IsSubdirectlyIrreducible`: morphisms, filters, `Order.PFilter` bridges, oprema,
  subdirect irreducibility.
- `HeytingAlgebra.Term`, `HeytingAlgebra.heytingSpan`, `HeytingAlgebra.heytingBoundedSpan`,
  `HeytingAlgebra.IsLocallyFinite`, `HeytingAlgebra.IsUniformlyFinite`: terms, spans, finiteness.

## References

* Dafina Trufaş, *Intuitionistic Propositional Logic in Lean*, arXiv:2410.23765 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace UpperSet

section Preorder

variable {P : Type*} [Preorder P]

/-- Co-Heyting subtraction in `UpperSet P` is upward-closed pointwise implication. -/
@[simp, grind =] theorem mem_sdiff_iff (U V : UpperSet P) (x : P) :
    x ∈ V \ U ↔ ∀ ⦃y : P⦄, x ≤ y → y ∈ U → y ∈ V := by
  refine ⟨fun hx y hxy hyU ↦ ?_, fun h ↦ ?_⟩
  · let W : OrderDual (UpperSet P) :=
      OrderDual.toDual ⟨{z : P | x ≤ z}, fun _ _ hab ha ↦ ha.trans hab⟩
    have hW : W ≤ OrderDual.toDual U ⇨ OrderDual.toDual V := fun _ hz ↦ (V \ U).upper hz hx
    exact (le_himp_iff.mp hW) ⟨hxy, hyU⟩
  · let W : OrderDual (UpperSet P) :=
      OrderDual.toDual ⟨{z : P | x ≤ z}, fun _ _ hab ha ↦ ha.trans hab⟩
    exact (le_himp_iff.mpr (fun _ hy ↦ h hy.1 hy.2) :
      W ≤ OrderDual.toDual U ⇨ OrderDual.toDual V) le_rfl

/-- Co-Heyting negation in `UpperSet P` consists of points with no upper bound in `U`. -/
@[simp, grind =] theorem mem_hnot_iff (U : UpperSet P) (x : P) :
    x ∈ ￢U ↔ ∀ ⦃y : P⦄, x ≤ y → y ∉ U := by
  rw [← top_sdiff']; simpa only [notMem_top, imp_false] using mem_sdiff_iff U ⊤ x

/-- Heyting implication in `OrderDual (UpperSet P)` is upward-closed pointwise implication. -/
@[grind =] theorem mem_ofDual_himp_iff (U V : OrderDual (UpperSet P)) (x : P) :
    x ∈ (OrderDual.ofDual (U ⇨ V) : UpperSet P) ↔
      ∀ ⦃y : P⦄, x ≤ y → y ∈ (OrderDual.ofDual U : UpperSet P) →
        y ∈ (OrderDual.ofDual V : UpperSet P) :=
  mem_sdiff_iff (OrderDual.ofDual U) (OrderDual.ofDual V) x

/-- Heyting pseudocomplement in `OrderDual (UpperSet P)`. -/
@[grind =] theorem mem_ofDual_compl_iff (U : OrderDual (UpperSet P)) (x : P) :
    x ∈ (OrderDual.ofDual Uᶜ : UpperSet P) ↔
      ∀ ⦃y : P⦄, x ≤ y → y ∉ (OrderDual.ofDual U : UpperSet P) :=
  mem_hnot_iff (OrderDual.ofDual U) x

/-- For any nonempty preorder `P`, `OrderDual (UpperSet P)` is nontrivial (`⊥ ≠ ⊤`). -/
theorem nontrivial_orderDual_of_nonempty [Nonempty P] : Nontrivial (OrderDual (UpperSet P)) := by
  obtain ⟨x⟩ := ‹Nonempty P›
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have h' : (⊤ : UpperSet P) = ⊥ := congrArg OrderDual.ofDual h
  exact UpperSet.notMem_top (h' ▸ UpperSet.mem_bot : x ∈ (⊤ : UpperSet P))

end Preorder

end UpperSet

namespace HeytingHom

section Eval

variable {ι : Type*}

/-- Coordinate evaluation `HeytingHom` from an indexed product of Heyting algebras. -/
def eval (Q : ι → Type*) [∀ i, HeytingAlgebra (Q i)] (i : ι) : HeytingHom (∀ j, Q j) (Q i) where
  toFun x := x i; map_sup' _ _ := rfl; map_inf' _ _ := rfl; map_bot' := rfl; map_himp' _ _ := rfl

/-- Unfolding equation for `HeytingHom.eval`. -/
lemma eval_def (Q : ι → Type*) [∀ i, HeytingAlgebra (Q i)] (i : ι) :
    ⇑(eval Q i) = fun x ↦ x i := rfl

@[simp, grind =] lemma eval_apply {Q : ι → Type*} [∀ i, HeytingAlgebra (Q i)] (i : ι)
    (x : ∀ j, Q j) : eval Q i x = x i := rfl

end Eval

section Pi

variable {ι A : Type*} [HeytingAlgebra A] {Q : ι → Type*} [∀ i, HeytingAlgebra (Q i)]

/-- Universal product `HeytingHom` into an indexed product of Heyting algebras. -/
def pi (f : ∀ i, HeytingHom A (Q i)) : HeytingHom A (∀ i, Q i) where
  toFun a i := f i a
  map_sup' a b := funext fun i ↦ map_sup (f i) a b
  map_inf' a b := funext fun i ↦ map_inf (f i) a b
  map_bot' := funext fun i ↦ map_bot (f i)
  map_himp' a b := funext fun i ↦ map_himp (f i) a b

/-- Unfolding equation for `HeytingHom.pi`. -/
lemma pi_def (f : ∀ i, HeytingHom A (Q i)) : ⇑(pi f) = fun a i ↦ f i a := rfl

@[simp, grind =] lemma pi_apply (f : ∀ i, HeytingHom A (Q i)) (a : A) (i : ι) :
    pi f a i = f i a := rfl

/-- Composing coordinate evaluation `HeytingHom.eval Q i` with `HeytingHom.pi f` recovers `f i`. -/
@[simp] theorem eval_comp_pi (f : ∀ i, HeytingHom A (Q i)) (i : ι) :
    (eval Q i).comp (pi f) = f i := HeytingHom.ext fun _ ↦ rfl

end Pi

end HeytingHom

namespace HeytingAlgebra

section Morphisms

variable {H H₁ H₂ H₃ : Type*} [HeytingAlgebra H] [HeytingAlgebra H₁] [HeytingAlgebra H₂]
  [HeytingAlgebra H₃]

/-- A map $f : H_1 \to H_2$ between Heyting algebras is a Heyting homomorphism if it preserves
$\top$, $\bot$, $\sqcap$, $\sqcup$, and Heyting implication $\Rightarrow$. -/
def IsHeytingHom (f : H₁ → H₂) : Prop :=
  f ⊤ = ⊤ ∧ f ⊥ = ⊥ ∧ (∀ x y, f (x ⊓ y) = f x ⊓ f y) ∧
    (∀ x y, f (x ⊔ y) = f x ⊔ f y) ∧ (∀ x y, f (x ⇨ y) = f x ⇨ f y)

/-- Unfolding equation for `HeytingAlgebra.IsHeytingHom`. -/
lemma isHeytingHom_def (f : H₁ → H₂) :
    IsHeytingHom f = (f ⊤ = ⊤ ∧ f ⊥ = ⊥ ∧ (∀ x y, f (x ⊓ y) = f x ⊓ f y) ∧
      (∀ x y, f (x ⊔ y) = f x ⊔ f y) ∧ (∀ x y, f (x ⇨ y) = f x ⇨ f y)) := rfl

@[simp, grind =] lemma isHeytingHom_iff {f : H₁ → H₂} :
    IsHeytingHom f ↔ f ⊤ = ⊤ ∧ f ⊥ = ⊥ ∧ (∀ x y, f (x ⊓ y) = f x ⊓ f y) ∧
      (∀ x y, f (x ⊔ y) = f x ⊔ f y) ∧ (∀ x y, f (x ⇨ y) = f x ⇨ f y) := Iff.rfl

/-- Every Heyting homomorphism preserves `⊤`. -/
lemma IsHeytingHom.map_top {f : H₁ → H₂} (hf : IsHeytingHom f) : f ⊤ = ⊤ := hf.1

/-- Every Heyting homomorphism preserves `⊥`. -/
lemma IsHeytingHom.map_bot {f : H₁ → H₂} (hf : IsHeytingHom f) : f ⊥ = ⊥ := hf.2.1

/-- Every Heyting homomorphism preserves binary meets `⊓`. -/
lemma IsHeytingHom.map_inf {f : H₁ → H₂} (hf : IsHeytingHom f) (x y : H₁) :
    f (x ⊓ y) = f x ⊓ f y := hf.2.2.1 x y

/-- Every Heyting homomorphism preserves binary joins `⊔`. -/
lemma IsHeytingHom.map_sup {f : H₁ → H₂} (hf : IsHeytingHom f) (x y : H₁) :
    f (x ⊔ y) = f x ⊔ f y := hf.2.2.2.1 x y

/-- Every Heyting homomorphism preserves Heyting implication `⇨`. -/
lemma IsHeytingHom.map_himp {f : H₁ → H₂} (hf : IsHeytingHom f) (x y : H₁) :
    f (x ⇨ y) = f x ⇨ f y := hf.2.2.2.2 x y

/-- Every Heyting homomorphism is monotone. -/
theorem IsHeytingHom.monotone {f : H₁ → H₂} (hf : IsHeytingHom f) : Monotone f := fun _ _ hxy ↦
  himp_eq_top_iff.mp ((hf.map_himp _ _).symm.trans ((himp_eq_top_iff.mpr hxy).symm ▸ hf.map_top))

/-- The identity map on a Heyting algebra is a Heyting homomorphism. -/
theorem isHeytingHom_id : IsHeytingHom (id : H → H) :=
  ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Composition of Heyting homomorphisms is a Heyting homomorphism. -/
theorem IsHeytingHom.comp {g : H₂ → H₃} {f : H₁ → H₂} (hg : IsHeytingHom g) (hf : IsHeytingHom f) :
    IsHeytingHom (g ∘ f) :=
  ⟨by simp [hf.map_top, hg.map_top], by simp [hf.map_bot, hg.map_bot],
    fun x y ↦ by simp [hf.map_inf, hg.map_inf], fun x y ↦ by simp [hf.map_sup, hg.map_sup],
    fun x y ↦ by simp [hf.map_himp, hg.map_himp]⟩

/-- First projection from a product of Heyting algebras is a Heyting homomorphism. -/
theorem isHeytingHom_fst : IsHeytingHom (Prod.fst : H₁ × H₂ → H₁) :=
  ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Second projection from a product of Heyting algebras is a Heyting homomorphism. -/
theorem isHeytingHom_snd : IsHeytingHom (Prod.snd : H₁ × H₂ → H₂) :=
  ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Coordinate evaluation on an indexed product of Heyting algebras is a Heyting homomorphism. -/
theorem isHeytingHom_eval {ι : Type*} {A : ι → Type*} [∀ i, HeytingAlgebra (A i)] (i : ι) :
    IsHeytingHom (fun (x : ∀ j, A j) ↦ x i) :=
  ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Every `HeytingHomClass` morphism satisfies `HeytingAlgebra.IsHeytingHom`. -/
theorem _root_.HeytingHomClass.isHeytingHom {F : Type*} [FunLike F H₁ H₂] [HeytingHomClass F H₁ H₂]
    (f : F) : IsHeytingHom f :=
  ⟨map_top f, map_bot f, map_inf f, map_sup f, map_himp f⟩

/-- Bundled `HeytingHom` constructed from `HeytingAlgebra.IsHeytingHom`. -/
def _root_.HeytingHom.ofIsHeytingHom {f : H₁ → H₂} (hf : IsHeytingHom f) : HeytingHom H₁ H₂ where
  toFun := f; map_sup' := hf.map_sup; map_inf' := hf.map_inf; map_bot' := hf.map_bot
  map_himp' := hf.map_himp

@[simp] lemma _root_.HeytingHom.coe_ofIsHeytingHom {f : H₁ → H₂} (hf : IsHeytingHom f) :
    ⇑(HeytingHom.ofIsHeytingHom hf) = f := rfl

/-- Non-vacuity witness: the identity map on `Bool` is a Heyting homomorphism. -/
theorem isHeytingHom_id_bool : IsHeytingHom (id : Bool → Bool) := isHeytingHom_id

/-- Non-tautology witness: Boolean negation `!` on `Bool` is not a Heyting homomorphism. -/
theorem not_isHeytingHom_not_bool : ¬ IsHeytingHom (! · : Bool → Bool) :=
  fun h ↦ Bool.false_ne_true h.1

end Morphisms

section ImplicativeFiltersAndOprema

variable {H H₁ H₂ : Type*} [HeytingAlgebra H] [HeytingAlgebra H₁] [HeytingAlgebra H₂]

/-- A subset $F \subseteq H$ is an implicative filter if $\top \in F$ and $F$ is closed under
Modus Ponens ($x \in F$ and $x \Rightarrow y \in F$ imply $y \in F$). -/
def IsImplicativeFilter (F : Set H) : Prop := ⊤ ∈ F ∧ ∀ ⦃x y : H⦄, x ∈ F → x ⇨ y ∈ F → y ∈ F

/-- Unfolding equation for `HeytingAlgebra.IsImplicativeFilter`. -/
lemma isImplicativeFilter_def (F : Set H) :
    IsImplicativeFilter F = (⊤ ∈ F ∧ ∀ ⦃x y : H⦄, x ∈ F → x ⇨ y ∈ F → y ∈ F) := rfl

@[simp, grind =] lemma isImplicativeFilter_iff {F : Set H} :
    IsImplicativeFilter F ↔ ⊤ ∈ F ∧ ∀ ⦃x y : H⦄, x ∈ F → x ⇨ y ∈ F → y ∈ F := Iff.rfl

/-- Every implicative filter contains `⊤`. -/
lemma IsImplicativeFilter.top_mem {F : Set H} (hF : IsImplicativeFilter F) : ⊤ ∈ F := hF.1

/-- Every implicative filter is closed under Modus Ponens. -/
lemma IsImplicativeFilter.mp_mem {F : Set H} (hF : IsImplicativeFilter F) {x y : H}
    (hx : x ∈ F) (hxy : x ⇨ y ∈ F) : y ∈ F := hF.2 hx hxy

/-- Every implicative filter is upward-closed. -/
lemma IsImplicativeFilter.mem_of_le {F : Set H} (hF : IsImplicativeFilter F) {x y : H}
    (hx : x ∈ F) (hxy : x ≤ y) : y ∈ F :=
  hF.mp_mem hx ((himp_eq_top_iff.mpr hxy).symm ▸ hF.top_mem)

/-- Every implicative filter is closed under binary meets `⊓`. -/
lemma IsImplicativeFilter.inf_mem {F : Set H} (hF : IsImplicativeFilter F) {x y : H}
    (hx : x ∈ F) (hy : y ∈ F) : x ⊓ y ∈ F :=
  hF.mp_mem hx (hF.mem_of_le hy (le_himp_iff.mpr (inf_comm y x).le))

/-- A subset $F \subseteq H$ of a Heyting algebra is an implicative filter if and only if it is a
lattice filter (it contains $\top$, is upward-closed, and is closed under binary meets). -/
theorem isImplicativeFilter_iff_latticeFilter (F : Set H) :
    IsImplicativeFilter F ↔
      ⊤ ∈ F ∧ (∀ ⦃x y : H⦄, x ∈ F → x ≤ y → y ∈ F) ∧ ∀ ⦃x y : H⦄, x ∈ F → y ∈ F → x ⊓ y ∈ F :=
  ⟨fun hF ↦ ⟨hF.top_mem, fun _ _ ↦ hF.mem_of_le, fun _ _ ↦ hF.inf_mem⟩,
    fun ⟨htop, hup, hinf⟩ ↦ ⟨htop, fun _ _ hx hxy ↦ hup (hinf hx hxy) inf_himp_le⟩⟩

/-- A subset $F \subseteq H$ of a Heyting algebra is an implicative filter if and only if it is a
Mathlib order filter (`Order.IsPFilter F`). -/
theorem isImplicativeFilter_iff_isPFilter (F : Set H) :
    IsImplicativeFilter F ↔ Order.IsPFilter F := by
  rw [isImplicativeFilter_iff_latticeFilter]
  refine ⟨fun ⟨htop, hup, hinf⟩ ↦ Order.IsPFilter.of_def ⟨⊤, htop⟩
      (fun x hx y hy ↦ ⟨x ⊓ y, hinf hx hy, inf_le_left, inf_le_right⟩) (fun hxy hx ↦ hup hx hxy),
    fun hF ↦ ?_⟩
  let P : Order.PFilter H := hF.toPFilter
  exact ⟨P.top_mem, fun _ _ hx hxy ↦ P.mem_of_le hxy hx, fun _ _ hx hy ↦ P.inf_mem hx hy⟩

/-- Bundle an implicative filter predicate `IsImplicativeFilter F` as a Mathlib
`Order.PFilter H`. -/
def IsImplicativeFilter.toPFilter {F : Set H} (hF : IsImplicativeFilter F) : Order.PFilter H :=
  ((isImplicativeFilter_iff_isPFilter F).mp hF).toPFilter

/-- Unfolding equation for `HeytingAlgebra.IsImplicativeFilter.toPFilter`. -/
lemma IsImplicativeFilter.toPFilter_def {F : Set H} (hF : IsImplicativeFilter F) :
    hF.toPFilter = ((isImplicativeFilter_iff_isPFilter F).mp hF).toPFilter := rfl

@[simp, norm_cast] lemma IsImplicativeFilter.coe_toPFilter {F : Set H}
    (hF : IsImplicativeFilter F) : (hF.toPFilter : Set H) = F := rfl

@[simp] lemma IsImplicativeFilter.mem_toPFilter {F : Set H} (hF : IsImplicativeFilter F)
    {x : H} : x ∈ hF.toPFilter ↔ x ∈ F := Iff.rfl

/-- Every Mathlib order filter `Order.PFilter H` on a Heyting algebra is an implicative filter. -/
theorem _root_.Order.PFilter.isImplicativeFilter (F : Order.PFilter H) :
    IsImplicativeFilter (F : Set H) :=
  (isImplicativeFilter_iff_isPFilter _).mpr F.isPFilter

/-- Every Mathlib order filter `Order.PFilter H` on a Heyting algebra is closed under Modus
Ponens. -/
theorem _root_.Order.PFilter.mp_mem (F : Order.PFilter H) {x y : H} (hx : x ∈ F)
    (hxy : x ⇨ y ∈ F) : y ∈ F :=
  F.isImplicativeFilter.mp_mem hx hxy

/-- In a Heyting algebra, if $y \in F$ for an `Order.PFilter` $F$, then $x \Rightarrow y \in F$
for every $x \in H$. -/
theorem _root_.Order.PFilter.himp_mem_of_mem (F : Order.PFilter H) {x y : H} (hy : y ∈ F) :
    x ⇨ y ∈ F :=
  F.mem_of_le le_himp hy

/-- For every $a \in H$, the principal upset $\mathrm{Ici}\,a$ is an implicative filter. -/
theorem isImplicativeFilter_Ici (a : H) : IsImplicativeFilter (Set.Ici a) :=
  (isImplicativeFilter_iff_latticeFilter _).mpr
    ⟨le_top, fun _ _ hx hxy ↦ hx.trans hxy, fun _ _ hx hy ↦ le_inf hx hy⟩

/-- For any Heyting homomorphism $f : H_1 \to H_2$, the kernel $f^{-1}(\{\top\})$ is an
implicative filter. -/
theorem IsHeytingHom.isImplicativeFilter_ker {f : H₁ → H₂} (hf : IsHeytingHom f) :
    IsImplicativeFilter (f ⁻¹' {⊤}) :=
  ⟨hf.map_top, fun x y (hx : f x = ⊤) (hxy : f (x ⇨ y) = ⊤) ↦ by
    rwa [hf.map_himp, hx, top_himp] at hxy⟩

/-- For any `HeytingHomClass` morphism $f$, the kernel $f^{-1}(\{\top\})$ is an implicative
filter. -/
theorem _root_.HeytingHomClass.isImplicativeFilter_ker {F : Type*} [FunLike F H₁ H₂]
    [HeytingHomClass F H₁ H₂] (f : F) : IsImplicativeFilter (f ⁻¹' {⊤}) :=
  (HeytingHomClass.isHeytingHom f).isImplicativeFilter_ker

/-- For any Heyting homomorphism $f : H_1 \to H_2$, the kernel $f^{-1}(\{\top\})$ is a Mathlib
order filter (`Order.IsPFilter`). -/
theorem IsHeytingHom.isPFilter_ker {f : H₁ → H₂} (hf : IsHeytingHom f) :
    Order.IsPFilter (f ⁻¹' {⊤}) :=
  (isImplicativeFilter_iff_isPFilter _).mp hf.isImplicativeFilter_ker

/-- For any `HeytingHomClass` morphism $f$, the kernel $f^{-1}(\{\top\})$ is a Mathlib order
filter (`Order.IsPFilter`). -/
theorem _root_.HeytingHomClass.isPFilter_ker {F : Type*} [FunLike F H₁ H₂]
    [HeytingHomClass F H₁ H₂] (f : F) : Order.IsPFilter (f ⁻¹' {⊤}) :=
  (HeytingHomClass.isHeytingHom f).isPFilter_ker

/-- Non-vacuity witness: `Set.Ici (1 : Fin 3)` is an implicative filter on `Fin 3`. -/
theorem isImplicativeFilter_Ici_one_fin_three : IsImplicativeFilter (Set.Ici (1 : Fin 3)) :=
  isImplicativeFilter_Ici (1 : Fin 3)

/-- Non-tautology witness: `{(0 : Fin 3)}` omits `⊤` and is not an implicative filter. -/
theorem not_isImplicativeFilter_singleton_zero_fin_three :
    ¬ IsImplicativeFilter ({(0 : Fin 3)} : Set (Fin 3)) :=
  fun h ↦ Fin.ne_of_val_ne (by decide : (⊤ : Fin 3).val ≠ (0 : Fin 3).val) h.1

/-- An element $s \in H$ is a second-largest element (opremum) if $s < \top$ and every $x < \top$
satisfies $x \le s$. -/
def IsOpremum (s : H) : Prop := s < ⊤ ∧ ∀ x : H, x < ⊤ → x ≤ s

/-- Unfolding equation for `HeytingAlgebra.IsOpremum`. -/
lemma isOpremum_def (s : H) : IsOpremum s = (s < ⊤ ∧ ∀ x : H, x < ⊤ → x ≤ s) := rfl

@[simp, grind =] lemma isOpremum_iff {s : H} : IsOpremum s ↔ s < ⊤ ∧ ∀ x : H, x < ⊤ → x ≤ s :=
  Iff.rfl

/-- An opremum lies strictly below `⊤`. -/
lemma IsOpremum.lt_top {s : H} (hs : IsOpremum s) : s < ⊤ := hs.1

/-- Every element strictly below `⊤` lies below the opremum `s`. -/
lemma IsOpremum.le_of_lt_top {s : H} (hs : IsOpremum s) {x : H} (hx : x < ⊤) : x ≤ s := hs.2 x hx

/-- An element $s \in H$ is an opremum if and only if it is the greatest element of
$\{x \in H \mid x < \top\}$. -/
theorem isOpremum_iff_isGreatest_lt_top (s : H) : IsOpremum s ↔ IsGreatest {x : H | x < ⊤} s :=
  Iff.rfl

/-- Uniqueness of the opremum in a Heyting algebra. -/
theorem IsOpremum.unique {s₁ s₂ : H} (h₁ : IsOpremum s₁) (h₂ : IsOpremum s₂) : s₁ = s₂ :=
  le_antisymm (h₂.le_of_lt_top h₁.lt_top) (h₁.le_of_lt_top h₂.lt_top)

/-- If $s$ is an opremum of $H$, then every $x \in H$ satisfies $x = \top$ or $x \le s$. -/
theorem IsOpremum.eq_top_or_le {s : H} (hs : IsOpremum s) (x : H) : x = ⊤ ∨ x ≤ s :=
  (eq_or_lt_of_le (le_top : x ≤ ⊤)).imp_right hs.le_of_lt_top

/-- If $s$ is an opremum of $H$, then $\top$ is join-prime:
$x \sqcup y = \top \iff x = \top \lor y = \top$. -/
theorem IsOpremum.sup_eq_top_iff {s : H} (hs : IsOpremum s) {x y : H} :
    x ⊔ y = ⊤ ↔ x = ⊤ ∨ y = ⊤ := by
  refine ⟨fun hsup ↦ ?_, fun h ↦ h.elim (fun hx ↦ hx ▸ top_sup_eq y) (fun hy ↦ hy ▸ sup_top_eq x)⟩
  rcases hs.eq_top_or_le x with rfl | hx
  · exact Or.inl rfl
  · exact (hs.eq_top_or_le y).elim Or.inr fun hy ↦
      (hs.lt_top.ne (top_unique (hsup ▸ sup_le hx hy))).elim

/-- If $s$ is an opremum of $H$, then for every $x \in H$, $x \Rightarrow s = s$ (when $x = \top$)
or $x \Rightarrow s = \top$ (when $x \le s$). -/
theorem IsOpremum.himp_eq_self_or_eq_top {s : H} (hs : IsOpremum s) (x : H) :
    x ⇨ s = s ∨ x ⇨ s = ⊤ :=
  (hs.eq_top_or_le x).elim (fun h ↦ Or.inl (h ▸ top_himp)) (fun h ↦ Or.inr (himp_eq_top_iff.mpr h))

/-- An element $s \in H$ is an opremum if and only if $s < \top$ and $\mathrm{Ici}\,s$ is the
minimum nontrivial implicative filter of $H$. -/
theorem isOpremum_iff_least_nontrivial_implicativeFilter (s : H) :
    IsOpremum s ↔
      s < ⊤ ∧ ∀ F : Set H, IsImplicativeFilter F → (∃ x ∈ F, x < ⊤) → Set.Ici s ⊆ F :=
  ⟨fun hs ↦ ⟨hs.lt_top, fun _ hF ⟨_, hxF, hxlt⟩ _ hy ↦
      hF.mem_of_le hxF ((hs.le_of_lt_top hxlt).trans hy)⟩,
    fun ⟨hslt, hmin⟩ ↦ ⟨hslt, fun x hxlt ↦
      hmin (Set.Ici x) (isImplicativeFilter_Ici x) ⟨x, le_rfl, hxlt⟩ le_rfl⟩⟩

/-- Opremum injectivity criterion: if $s \in H_1$ is an opremum and $f : H_1 \to H_2$ is a Heyting
homomorphism, then $f$ is injective if and only if $f(s) < \top$. -/
theorem IsOpremum.injective_iff_apply_lt_top {s : H₁} (hs : IsOpremum s) {f : H₁ → H₂}
    (hf : IsHeytingHom f) : Function.Injective f ↔ f s < ⊤ := by
  refine ⟨fun hinj ↦ lt_of_le_of_ne le_top fun htop ↦
      hs.lt_top.ne (hinj (htop.trans hf.map_top.symm)), fun hlt a b hab ↦ ?_⟩
  by_contra hne
  have hbi_lt : (a ⇨ b) ⊓ (b ⇨ a) < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop ↦ hne ?_
    rw [inf_eq_top_iff, himp_eq_top_iff, himp_eq_top_iff] at htop
    exact le_antisymm htop.1 htop.2
  have hf_top : f ((a ⇨ b) ⊓ (b ⇨ a)) = ⊤ := by
    rw [hf.map_inf, hf.map_himp, hf.map_himp, hab, himp_self, top_inf_eq]
  exact hlt.ne (top_unique (hf_top ▸ hf.monotone (hs.le_of_lt_top hbi_lt)))

/-- Opremum injectivity criterion for `HeytingHomClass` morphisms: if $s \in H_1$ is an opremum,
then $f$ is injective if and only if $f(s) < \top$. -/
theorem IsOpremum.injective_iff_apply_lt_top_of_heytingHomClass {F : Type*} [FunLike F H₁ H₂]
    [HeytingHomClass F H₁ H₂] {s : H₁} (hs : IsOpremum s) (f : F) :
    Function.Injective f ↔ f s < ⊤ :=
  hs.injective_iff_apply_lt_top (HeytingHomClass.isHeytingHom f)

end ImplicativeFiltersAndOprema

/-- A Heyting algebra $H$ is subdirectly irreducible if it possesses an opremum $s < \top$. -/
def IsSubdirectlyIrreducible (H : Type*) [HeytingAlgebra H] : Prop := ∃ s : H, IsOpremum s

/-- Unfolding equation for `HeytingAlgebra.IsSubdirectlyIrreducible`. -/
lemma isSubdirectlyIrreducible_def (H : Type*) [HeytingAlgebra H] :
    IsSubdirectlyIrreducible H = (∃ s : H, IsOpremum s) := rfl

@[simp, grind =] lemma isSubdirectlyIrreducible_iff {H : Type*} [HeytingAlgebra H] :
    IsSubdirectlyIrreducible H ↔ ∃ s : H, IsOpremum s := Iff.rfl

/-- Non-vacuity witness: `false` is the unique opremum of `Bool`. -/
theorem isOpremum_bool_false : IsOpremum false :=
  ⟨by decide, fun x hx ↦ match x with | false => le_rfl | true => (hx.ne rfl).elim⟩

/-- Non-tautology witness: `true = ⊤` is not an opremum of `Bool`. -/
theorem not_isOpremum_bool_true : ¬ IsOpremum true := fun h ↦ h.lt_top.ne rfl

/-- Non-vacuity witness: `Bool` is subdirectly irreducible. -/
theorem isSubdirectlyIrreducible_bool : IsSubdirectlyIrreducible Bool :=
  ⟨false, isOpremum_bool_false⟩

/-- Non-tautology witness: `Bool × Bool` has no opremum and is not subdirectly irreducible. -/
theorem not_isSubdirectlyIrreducible_bool_prod : ¬ IsSubdirectlyIrreducible (Bool × Bool) :=
  fun ⟨_, hs⟩ ↦ (hs.sup_eq_top_iff.mp (rfl : (true, false) ⊔ (false, true) = ⊤)).elim
    (fun h₁ ↦ Bool.false_ne_true (congrArg Prod.snd h₁))
    (fun h₂ ↦ Bool.false_ne_true (congrArg Prod.fst h₂))

/-- Algebraic Heyting terms over propositional variable indices in `ℕ`. -/
inductive Term : Type
  | var (i : ℕ)
  | top
  | bot
  | inf (A B : Term)
  | sup (A B : Term)
  | himp (A B : Term)
  deriving DecidableEq

namespace Term

/-- Pseudocomplement term `A.himp .bot`. -/
def compl (A : Term) : Term := A.himp .bot

/-- Unfolding equation for `HeytingAlgebra.Term.compl`. -/
lemma compl_def (A : Term) : A.compl = A.himp .bot := rfl

/-- Bi-implication term `(A.himp B).inf (B.himp A)`. -/
def biimp (A B : Term) : Term := (A.himp B).inf (B.himp A)

/-- Unfolding equation for `HeytingAlgebra.Term.biimp`. -/
lemma biimp_def (A B : Term) : A.biimp B = (A.himp B).inf (B.himp A) := rfl

/-- Finite meet of a family of terms `t : Fin m → Term`, folded over `List.finRange m`. -/
def finInf {m : ℕ} (t : Fin m → Term) : Term :=
  (List.finRange m).foldr (fun i acc ↦ (t i).inf acc) .top

/-- Unfolding equation for `HeytingAlgebra.Term.finInf`. -/
lemma finInf_def {m : ℕ} (t : Fin m → Term) :
    finInf t = (List.finRange m).foldr (fun i acc ↦ (t i).inf acc) .top := rfl

/-- Implication nesting depth of a Heyting term. -/
def impDepth : Term → ℕ
  | var _ | top | bot => 0
  | inf A B | sup A B => max A.impDepth B.impDepth
  | himp A B => max A.impDepth B.impDepth + 1

@[simp, grind =] lemma impDepth_var (i : ℕ) : (var i).impDepth = 0 := rfl

@[simp, grind =] lemma impDepth_top : top.impDepth = 0 := rfl

@[simp, grind =] lemma impDepth_bot : bot.impDepth = 0 := rfl

@[simp, grind =] lemma impDepth_inf (A B : Term) :
    (inf A B).impDepth = max A.impDepth B.impDepth := rfl

@[simp, grind =] lemma impDepth_sup (A B : Term) :
    (sup A B).impDepth = max A.impDepth B.impDepth := rfl

@[simp, grind =] lemma impDepth_himp (A B : Term) :
    (himp A B).impDepth = max A.impDepth B.impDepth + 1 := rfl

/-- Finite set of variable indices occurring in a Heyting term. -/
def vars : Term → Finset ℕ
  | var i => {i}
  | top | bot => ∅
  | inf A B | sup A B | himp A B => A.vars ∪ B.vars

@[simp, grind =] lemma vars_var (i : ℕ) : (var i).vars = {i} := rfl

@[simp, grind =] lemma vars_top : top.vars = ∅ := rfl

@[simp, grind =] lemma vars_bot : bot.vars = ∅ := rfl

@[simp, grind =] lemma vars_inf (A B : Term) : (inf A B).vars = A.vars ∪ B.vars := rfl

@[simp, grind =] lemma vars_sup (A B : Term) : (sup A B).vars = A.vars ∪ B.vars := rfl

@[simp, grind =] lemma vars_himp (A B : Term) : (himp A B).vars = A.vars ∪ B.vars := rfl

section Eval

variable {H : Type*} [HeytingAlgebra H] (v : ℕ → H)

/-- Evaluate a Heyting term in a Heyting algebra `H` under valuation `v : ℕ → H`. -/
def eval : Term → H
  | var i => v i
  | top => ⊤
  | bot => ⊥
  | inf A B => A.eval ⊓ B.eval
  | sup A B => A.eval ⊔ B.eval
  | himp A B => A.eval ⇨ B.eval

@[simp, grind =] lemma eval_var (i : ℕ) : (var i).eval v = v i := rfl

@[simp, grind =] lemma eval_top : top.eval v = ⊤ := rfl

@[simp, grind =] lemma eval_bot : bot.eval v = ⊥ := rfl

@[simp, grind =] lemma eval_inf (A B : Term) : (inf A B).eval v = A.eval v ⊓ B.eval v := rfl

@[simp, grind =] lemma eval_sup (A B : Term) : (sup A B).eval v = A.eval v ⊔ B.eval v := rfl

@[simp, grind =] lemma eval_himp (A B : Term) : (himp A B).eval v = A.eval v ⇨ B.eval v := rfl

@[simp, grind =] lemma eval_compl (A : Term) : A.compl.eval v = (A.eval v)ᶜ := by simp [compl]

@[simp] lemma eval_finInf_eq_top_iff {m : ℕ} (t : Fin m → Term) :
    (finInf t).eval v = ⊤ ↔ ∀ i : Fin m, (t i).eval v = ⊤ := by
  rw [finInf_def]
  suffices ∀ l : List (Fin m),
      (l.foldr (fun i acc ↦ (t i).inf acc) .top).eval v = ⊤ ↔ ∀ i ∈ l, (t i).eval v = ⊤ by
    simpa only [List.mem_finRange, forall_const] using this (List.finRange m)
  intro l; induction l with
  | nil => simp
  | cons _ _ ih => simp [inf_eq_top_iff, ih]

@[simp] lemma eval_biimp_eq_top_iff (A B : Term) :
    (A.biimp B).eval v = ⊤ ↔ A.eval v = B.eval v := by
  simp only [biimp, eval_inf, eval_himp, inf_eq_top_iff, himp_eq_top_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂, fun h ↦ ⟨h.le, h.ge⟩⟩

end Eval

section EvalSyntax

variable {α : Type*} (bot : α) (and or imp : α → α → α) (v : ℕ → α)

/-- Syntactic interpretation of a Heyting term into a carrier `α` equipped with primitive
operations `(bot, and, or, imp)`, interpreting `Term.top` as `imp bot bot`. -/
def evalSyntax : Term → α
  | var i => v i
  | top => imp bot bot
  | .bot => bot
  | inf A B => and A.evalSyntax B.evalSyntax
  | sup A B => or A.evalSyntax B.evalSyntax
  | himp A B => imp A.evalSyntax B.evalSyntax

@[simp, grind =] lemma evalSyntax_var (i : ℕ) : evalSyntax bot and or imp v (var i) = v i := rfl

@[simp, grind =] lemma evalSyntax_top : evalSyntax bot and or imp v top = imp bot bot := rfl

@[simp, grind =] lemma evalSyntax_bot : evalSyntax bot and or imp v .bot = bot := rfl

@[simp, grind =] lemma evalSyntax_inf (A B : Term) :
    evalSyntax bot and or imp v (inf A B) =
      and (evalSyntax bot and or imp v A) (evalSyntax bot and or imp v B) := rfl

@[simp, grind =] lemma evalSyntax_sup (A B : Term) :
    evalSyntax bot and or imp v (sup A B) =
      or (evalSyntax bot and or imp v A) (evalSyntax bot and or imp v B) := rfl

@[simp, grind =] lemma evalSyntax_himp (A B : Term) :
    evalSyntax bot and or imp v (himp A B) =
      imp (evalSyntax bot and or imp v A) (evalSyntax bot and or imp v B) := rfl

end EvalSyntax

end Term

section SpansAndLocalFiniteness

variable {H H₁ H₂ : Type*} [HeytingAlgebra H] [HeytingAlgebra H₁] [HeytingAlgebra H₂]

/-- Any Heyting homomorphism commutes with evaluation of Heyting terms. -/
theorem IsHeytingHom.map_eval {f : H₁ → H₂} (hf : IsHeytingHom f) (v : ℕ → H₁) (t : Term) :
    f (t.eval v) = t.eval (f ∘ v) := by
  induction t with
  | var _ => rfl
  | top => exact hf.map_top
  | bot => exact hf.map_bot
  | inf A B ihA ihB => simp [hf.map_inf, ihA, ihB]
  | sup A B ihA ihB => simp [hf.map_sup, ihA, ihB]
  | himp A B ihA ihB => simp [hf.map_himp, ihA, ihB]

/-- Any `HeytingHomClass` morphism commutes with evaluation of Heyting terms. -/
theorem _root_.HeytingHomClass.map_eval {F : Type*} [FunLike F H₁ H₂] [HeytingHomClass F H₁ H₂]
    (f : F) (v : ℕ → H₁) (t : Term) : f (t.eval v) = t.eval (f ∘ v) :=
  (HeytingHomClass.isHeytingHom f).map_eval v t

/-- The Heyting subalgebra carrier $\langle v(S) \rangle \subseteq H$ generated by `v : ℕ → H` over
a finite variable set `S : Finset ℕ`. -/
def heytingSpan (v : ℕ → H) (S : Finset ℕ) : Set H :=
  {x : H | ∃ t : Term, t.vars ⊆ S ∧ t.eval v = x}

/-- Unfolding equation for `HeytingAlgebra.heytingSpan`. -/
lemma heytingSpan_def (v : ℕ → H) (S : Finset ℕ) :
    heytingSpan v S = {x : H | ∃ t : Term, t.vars ⊆ S ∧ t.eval v = x} := rfl

@[simp, grind =] lemma mem_heytingSpan_iff {v : ℕ → H} {S : Finset ℕ} {x : H} :
    x ∈ heytingSpan v S ↔ ∃ t : Term, t.vars ⊆ S ∧ t.eval v = x := Iff.rfl

/-- The `n`-bounded implication-depth span $\langle v(S) \rangle_{\le n} \subseteq H$ generated by
terms of implication depth at most `n` with variables in `S`. -/
def heytingBoundedSpan (n : ℕ) (v : ℕ → H) (S : Finset ℕ) : Set H :=
  {x : H | ∃ t : Term, t.vars ⊆ S ∧ t.impDepth ≤ n ∧ t.eval v = x}

/-- Unfolding equation for `HeytingAlgebra.heytingBoundedSpan`. -/
lemma heytingBoundedSpan_def (n : ℕ) (v : ℕ → H) (S : Finset ℕ) :
    heytingBoundedSpan n v S =
      {x : H | ∃ t : Term, t.vars ⊆ S ∧ t.impDepth ≤ n ∧ t.eval v = x} := rfl

@[simp, grind =] lemma mem_heytingBoundedSpan_iff {n : ℕ} {v : ℕ → H} {S : Finset ℕ} {x : H} :
    x ∈ heytingBoundedSpan n v S ↔ ∃ t : Term, t.vars ⊆ S ∧ t.impDepth ≤ n ∧ t.eval v = x :=
  Iff.rfl

/-- Every `n`-bounded implication-depth span is contained in the full Heyting span. -/
theorem heytingBoundedSpan_subset_heytingSpan (n : ℕ) (v : ℕ → H) (S : Finset ℕ) :
    heytingBoundedSpan n v S ⊆ heytingSpan v S :=
  fun _ ⟨t, hvars, _, heval⟩ ↦ ⟨t, hvars, heval⟩

/-- Monotonicity of `heytingBoundedSpan n v S` in the implication-depth bound `n`. -/
theorem heytingBoundedSpan_mono {m n : ℕ} {v : ℕ → H} {S : Finset ℕ} (hmn : m ≤ n) :
    heytingBoundedSpan m v S ⊆ heytingBoundedSpan n v S :=
  fun _ ⟨t, hvars, hdepth, heval⟩ ↦ ⟨t, hvars, hdepth.trans hmn, heval⟩

section DNF

variable [DecidableEq H]

private def meetClosure (G : Finset H) : Finset H := G.powerset.image fun s ↦ s.inf id

private def dnfClosure (G : Finset H) : Finset H := (meetClosure G).powerset.image fun t ↦ t.sup id

private lemma mem_meetClosure_of_mem {G : Finset H} {x : H} (hx : x ∈ G) : x ∈ meetClosure G :=
  Finset.mem_image.mpr ⟨{x}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx),
    Finset.inf_singleton⟩

private lemma top_mem_meetClosure (G : Finset H) : ⊤ ∈ meetClosure G :=
  Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.inf_empty⟩

private lemma inf_mem_meetClosure {G : Finset H} {x y : H}
    (hx : x ∈ meetClosure G) (hy : y ∈ meetClosure G) : x ⊓ y ∈ meetClosure G := by
  rcases Finset.mem_image.mp hx with ⟨s₁, hs₁, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨s₂, hs₂, rfl⟩
  refine Finset.mem_image.mpr ⟨s₁ ∪ s₂, Finset.mem_powerset.mpr ?_, Finset.inf_union⟩
  exact Finset.union_subset (Finset.mem_powerset.mp hs₁) (Finset.mem_powerset.mp hs₂)

private lemma mem_dnfClosure_of_mem_meetClosure {G : Finset H} {x : H} (hx : x ∈ meetClosure G) :
    x ∈ dnfClosure G :=
  Finset.mem_image.mpr ⟨{x}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx),
    Finset.sup_singleton⟩

private lemma mem_dnfClosure_of_mem {G : Finset H} {x : H} (hx : x ∈ G) : x ∈ dnfClosure G :=
  mem_dnfClosure_of_mem_meetClosure (mem_meetClosure_of_mem hx)

private lemma top_mem_dnfClosure (G : Finset H) : ⊤ ∈ dnfClosure G :=
  mem_dnfClosure_of_mem_meetClosure (top_mem_meetClosure G)

private lemma bot_mem_dnfClosure (G : Finset H) : ⊥ ∈ dnfClosure G :=
  Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.sup_empty⟩

private lemma sup_mem_dnfClosure {G : Finset H} {x y : H}
    (hx : x ∈ dnfClosure G) (hy : y ∈ dnfClosure G) : x ⊔ y ∈ dnfClosure G := by
  rcases Finset.mem_image.mp hx with ⟨t₁, ht₁, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨t₂, ht₂, rfl⟩
  refine Finset.mem_image.mpr ⟨t₁ ∪ t₂, Finset.mem_powerset.mpr ?_, Finset.sup_union⟩
  exact Finset.union_subset (Finset.mem_powerset.mp ht₁) (Finset.mem_powerset.mp ht₂)

private lemma inf_mem_dnfClosure_of_mem_meetClosure {G : Finset H} {x m : H}
    (hx : x ∈ dnfClosure G) (hm : m ∈ meetClosure G) : x ⊓ m ∈ dnfClosure G := by
  rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
  have hsub : t ⊆ meetClosure G := Finset.mem_powerset.mp ht
  clear hx ht
  induction t using Finset.induction_on with
  | empty => simpa using bot_mem_dnfClosure G
  | insert a s _ ih =>
    rw [Finset.sup_insert, inf_sup_right]
    exact sup_mem_dnfClosure (mem_dnfClosure_of_mem_meetClosure
      (inf_mem_meetClosure (hsub (Finset.mem_insert_self a s)) hm))
      (ih fun z hz ↦ hsub (Finset.mem_insert_of_mem hz))

private lemma inf_mem_dnfClosure {G : Finset H} {x y : H}
    (hx : x ∈ dnfClosure G) (hy : y ∈ dnfClosure G) : x ⊓ y ∈ dnfClosure G := by
  rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
  have hsub : t ⊆ meetClosure G := Finset.mem_powerset.mp ht
  clear hy ht
  induction t using Finset.induction_on with
  | empty => simpa using bot_mem_dnfClosure G
  | insert m s _ ih =>
    rw [Finset.sup_insert, inf_sup_left]
    exact sup_mem_dnfClosure
      (inf_mem_dnfClosure_of_mem_meetClosure hx (hsub (Finset.mem_insert_self m s)))
      (ih fun z hz ↦ hsub (Finset.mem_insert_of_mem hz))

private def boundedGenFinset : ℕ → (ℕ → H) → Finset ℕ → Finset H
  | 0, v, S => S.image v
  | n + 1, v, S =>
    let P := dnfClosure (boundedGenFinset n v S)
    S.image v ∪ (P ×ˢ P).image fun p ↦ p.1 ⇨ p.2

private def boundedSpanFinset (n : ℕ) (v : ℕ → H) (S : Finset ℕ) : Finset H :=
  dnfClosure (boundedGenFinset n v S)

private lemma eval_mem_boundedSpanFinset (v : ℕ → H) (S : Finset ℕ) :
    ∀ {t : Term} {n : ℕ}, t.vars ⊆ S → t.impDepth ≤ n → t.eval v ∈ boundedSpanFinset n v S := by
  intro t
  induction t with
  | var i =>
    intro n hvars _
    have hi : v i ∈ S.image v := Finset.mem_image.mpr ⟨i, hvars (Finset.mem_singleton_self i), rfl⟩
    cases n with
    | zero => exact mem_dnfClosure_of_mem hi
    | succ _ => exact mem_dnfClosure_of_mem (Finset.mem_union_left _ hi)
  | top => exact fun _ _ ↦ top_mem_dnfClosure (boundedGenFinset _ v S)
  | bot => exact fun _ _ ↦ bot_mem_dnfClosure (boundedGenFinset _ v S)
  | inf A B ihA ihB =>
    intro n hvars hdepth
    rw [Term.vars_inf, Finset.union_subset_iff] at hvars
    rw [Term.impDepth_inf, max_le_iff] at hdepth
    exact inf_mem_dnfClosure (ihA hvars.1 hdepth.1) (ihB hvars.2 hdepth.2)
  | sup A B ihA ihB =>
    intro n hvars hdepth
    rw [Term.vars_sup, Finset.union_subset_iff] at hvars
    rw [Term.impDepth_sup, max_le_iff] at hdepth
    exact sup_mem_dnfClosure (ihA hvars.1 hdepth.1) (ihB hvars.2 hdepth.2)
  | himp A B ihA ihB =>
    intro n hvars hdepth
    rw [Term.vars_himp, Finset.union_subset_iff] at hvars
    cases n with
    | zero => exact (Nat.succ_ne_zero _ (Nat.le_zero.mp hdepth)).elim
    | succ m =>
      rw [Term.impDepth_himp, Nat.add_le_add_iff_right, max_le_iff] at hdepth
      have hpair : (A.eval v, B.eval v) ∈ boundedSpanFinset m v S ×ˢ boundedSpanFinset m v S :=
        Finset.mem_product.mpr ⟨ihA hvars.1 hdepth.1, ihB hvars.2 hdepth.2⟩
      exact mem_dnfClosure_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(A.eval v, B.eval v), hpair, rfl⟩))

end DNF

/-- For every Heyting algebra `H`, depth bound `n : ℕ`, valuation `v : ℕ → H`, and finite variable
set `S : Finset ℕ`, the `n`-bounded implication-depth span `heytingBoundedSpan n v S` is finite. -/
theorem heytingBoundedSpan_finite (n : ℕ) (v : ℕ → H) (S : Finset ℕ) :
    (heytingBoundedSpan n v S).Finite := by
  classical
  exact (boundedSpanFinset n v S).finite_toSet.subset fun _ ⟨_, hvars, hdepth, heval⟩ ↦
    heval ▸ eval_mem_boundedSpanFinset v S hvars hdepth

end SpansAndLocalFiniteness

/-- A Heyting algebra `H` is locally finite if every finitely generated subalgebra
`heytingSpan v S` is finite. -/
def IsLocallyFinite (H : Type*) [HeytingAlgebra H] : Prop :=
  ∀ (S : Finset ℕ) (v : ℕ → H), (heytingSpan v S).Finite

/-- Unfolding equation for `HeytingAlgebra.IsLocallyFinite`. -/
lemma isLocallyFinite_def (H : Type*) [HeytingAlgebra H] :
    IsLocallyFinite H = ∀ (S : Finset ℕ) (v : ℕ → H), (heytingSpan v S).Finite := rfl

@[simp, grind =] lemma isLocallyFinite_iff {H : Type*} [HeytingAlgebra H] :
    IsLocallyFinite H ↔ ∀ (S : Finset ℕ) (v : ℕ → H), (heytingSpan v S).Finite := Iff.rfl

/-- A Heyting algebra `H` is `n`-uniformly finite if every finitely generated subalgebra
`heytingSpan v S` coincides with `heytingBoundedSpan n v S`. -/
def IsUniformlyFinite (n : ℕ) (H : Type*) [HeytingAlgebra H] : Prop :=
  ∀ (S : Finset ℕ) (v : ℕ → H), heytingSpan v S = heytingBoundedSpan n v S

/-- Unfolding equation for `HeytingAlgebra.IsUniformlyFinite`. -/
lemma isUniformlyFinite_def (n : ℕ) (H : Type*) [HeytingAlgebra H] :
    IsUniformlyFinite n H =
      ∀ (S : Finset ℕ) (v : ℕ → H), heytingSpan v S = heytingBoundedSpan n v S := rfl

@[simp, grind =] lemma isUniformlyFinite_iff {n : ℕ} {H : Type*} [HeytingAlgebra H] :
    IsUniformlyFinite n H ↔
      ∀ (S : Finset ℕ) (v : ℕ → H), heytingSpan v S = heytingBoundedSpan n v S := Iff.rfl

section BirkhoffClosure

variable {H H₁ H₂ : Type*} [HeytingAlgebra H] [HeytingAlgebra H₁] [HeytingAlgebra H₂]

/-- Every `n`-uniformly finite Heyting algebra is locally finite. -/
theorem IsUniformlyFinite.isLocallyFinite {n : ℕ} (h : IsUniformlyFinite n H) :
    IsLocallyFinite H := fun S v ↦ h S v ▸ heytingBoundedSpan_finite n v S

/-- Every finite Heyting algebra is locally finite. -/
theorem IsLocallyFinite.of_finite [Finite H] : IsLocallyFinite H :=
  fun S v ↦ Set.toFinite (heytingSpan v S)

/-- Local finiteness is preserved under injective Heyting homomorphisms (subalgebras). -/
theorem IsLocallyFinite.of_injective {f : H₁ → H₂} (hf : IsHeytingHom f)
    (hinj : Function.Injective f) (h₂ : IsLocallyFinite H₂) : IsLocallyFinite H₁ := by
  intro S v
  refine Set.Finite.of_finite_image ((h₂ S (f ∘ v)).subset ?_) hinj.injOn
  rintro _ ⟨_, ⟨t, hvars, rfl⟩, rfl⟩
  exact ⟨t, hvars, (hf.map_eval v t).symm⟩

/-- Local finiteness is preserved under surjective Heyting homomorphisms (homomorphic images). -/
theorem IsLocallyFinite.of_surjective {f : H₁ → H₂} (hf : IsHeytingHom f)
    (hsurj : Function.Surjective f) (h₁ : IsLocallyFinite H₁) : IsLocallyFinite H₂ := fun S w ↦ by
  choose g hg using hsurj
  have hfg : f ∘ (g ∘ w) = w := funext fun i ↦ hg (w i)
  refine ((h₁ S (g ∘ w)).image f).subset ?_
  rintro _ ⟨t, hvars, rfl⟩
  exact ⟨t.eval (g ∘ w), ⟨t, hvars, rfl⟩, by rw [hf.map_eval, hfg]⟩

/-- Local finiteness is preserved under binary products of Heyting algebras. -/
theorem IsLocallyFinite.prod (h₁ : IsLocallyFinite H₁) (h₂ : IsLocallyFinite H₂) :
    IsLocallyFinite (H₁ × H₂) := fun S v ↦
  ((h₁ S (Prod.fst ∘ v)).biUnion fun a _ ↦ (h₂ S (Prod.snd ∘ v)).image (Prod.mk a)).subset
    fun ⟨x₁, x₂⟩ ⟨t, hv, ht⟩ ↦ Set.mem_iUnion₂.mpr ⟨x₁, ⟨t, hv,
      (isHeytingHom_fst.map_eval v t).symm.trans (congrArg Prod.fst ht)⟩, x₂, ⟨t, hv,
      (isHeytingHom_snd.map_eval v t).symm.trans (congrArg Prod.snd ht)⟩, rfl⟩

/-- Local finiteness is preserved under finite indexed products of Heyting algebras. -/
theorem IsLocallyFinite.pi {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, HeytingAlgebra (A i)]
    (h : ∀ i, IsLocallyFinite (A i)) : IsLocallyFinite (∀ i, A i) := fun S v ↦
  (Set.Finite.pi fun i ↦ h i S fun k ↦ v k i).subset fun _ ⟨t, hvars, ht⟩ i _ ↦
    ⟨t, hvars, ((isHeytingHom_eval i).map_eval v t).symm.trans (congrFun ht i)⟩

/-- `n`-uniform finiteness is preserved under injective Heyting homomorphisms (subalgebras). -/
theorem IsUniformlyFinite.of_injective {n : ℕ} {f : H₁ → H₂} (hf : IsHeytingHom f)
    (hinj : Function.Injective f) (h₂ : IsUniformlyFinite n H₂) : IsUniformlyFinite n H₁ := by
  intro S v
  apply Set.Subset.antisymm _ (heytingBoundedSpan_subset_heytingSpan n v S)
  rintro _ ⟨t, hvars, rfl⟩
  have hmem : t.eval (f ∘ v) ∈ heytingBoundedSpan n (f ∘ v) S := h₂ S (f ∘ v) ▸ ⟨t, hvars, rfl⟩
  rcases hmem with ⟨u, huvars, hudepth, hueq⟩
  exact ⟨u, huvars, hudepth, hinj ((hf.map_eval v u).trans (hueq.trans (hf.map_eval v t).symm))⟩

/-- `n`-uniform finiteness is preserved under surjective Heyting homomorphisms. -/
theorem IsUniformlyFinite.of_surjective {n : ℕ} {f : H₁ → H₂} (hf : IsHeytingHom f)
    (hsurj : Function.Surjective f) (h₁ : IsUniformlyFinite n H₁) : IsUniformlyFinite n H₂ := by
  intro S w; choose g hg using hsurj
  have hfg : f ∘ (g ∘ w) = w := funext fun i ↦ hg (w i)
  apply Set.Subset.antisymm _ (heytingBoundedSpan_subset_heytingSpan n w S)
  rintro _ ⟨t, hvars, rfl⟩
  rcases (h₁ S (g ∘ w) ▸ ⟨t, hvars, rfl⟩ : t.eval (g ∘ w) ∈ heytingBoundedSpan n (g ∘ w) S) with
    ⟨u, huvars, hudepth, hueq⟩
  exact ⟨u, huvars, hudepth, by rw [← hfg, ← hf.map_eval, hueq, hf.map_eval, hfg]⟩

/-- Non-vacuity witness: `Bool` is locally finite. -/
theorem isLocallyFinite_bool : IsLocallyFinite Bool := IsLocallyFinite.of_finite

/-- Non-vacuity witness: `Bool` is `0`-uniformly finite (`⊥` and `⊤` have `impDepth = 0`). -/
theorem isUniformlyFinite_zero_bool : IsUniformlyFinite 0 Bool := fun S v ↦ by
  have hb : heytingBoundedSpan 0 v S = Set.univ := Set.eq_univ_of_forall fun
    | false => ⟨.bot, Finset.empty_subset S, le_rfl, rfl⟩
    | true => ⟨.top, Finset.empty_subset S, le_rfl, rfl⟩
  exact (Set.univ_subset_iff.mp (hb ▸ heytingBoundedSpan_subset_heytingSpan 0 v S)).trans hb.symm

private lemma eval_snd_le_fst_of_impDepth_eq_zero (t : Term) (ht : t.impDepth = 0) :
    (t.eval fun _ ↦ (true, false)).2 ≤ (t.eval fun _ ↦ (true, false)).1 := by
  induction t with
  | var _ => exact Bool.false_le true
  | top | bot => exact le_rfl
  | inf A B ihA ihB =>
    rw [Term.impDepth_inf, Nat.max_eq_zero_iff] at ht; exact inf_le_inf (ihA ht.1) (ihB ht.2)
  | sup A B ihA ihB =>
    rw [Term.impDepth_sup, Nat.max_eq_zero_iff] at ht; exact sup_le_sup (ihA ht.1) (ihB ht.2)
  | himp _ _ => exact (Nat.succ_ne_zero _ ht).elim

/-- Non-tautology witness: `Bool × Bool` is not `0`-uniformly finite (`(false, true)` is omitted
by all `impDepth = 0` terms on `v _ = (true, false)`). -/
theorem not_isUniformlyFinite_zero_bool_prod : ¬ IsUniformlyFinite 0 (Bool × Bool) := fun h ↦ by
  have hmem : (false, true) ∈ heytingBoundedSpan 0 (fun _ ↦ (true, false)) {0} :=
    h {0} _ ▸ ⟨(Term.var 0).compl, by simp [Term.compl], rfl⟩
  obtain ⟨t, _, hdepth, heval⟩ := hmem
  have hle := eval_snd_le_fst_of_impDepth_eq_zero t (Nat.le_zero.mp hdepth)
  rw [heval] at hle
  exact (by decide : ¬ ((true : Bool) ≤ false)) hle

end BirkhoffClosure

end HeytingAlgebra
