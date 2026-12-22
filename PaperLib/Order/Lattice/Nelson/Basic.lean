/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Lattice.InvolutionLattice

import Mathlib.Order.PrimeSeparator

/-!
# Nelson Algebras, Sholander's Distributive Lattice Characterization, and Morphisms

This module formalizes Sholander's two-axiom characterization of distributive lattices, Nelson
algebras (`PaperLib.NelsonAlgebra`) as Kleene lattices equipped with a weak Nelson implication
`nImp` ($x \Rightarrow_{\mathrm{N}} y$) satisfying `(N6)`–`(N8)`, Monteiro--Monteiro's
eight-axiom constructor (`PaperLib.NelsonAlgebra.ofAxioms`), the equational and order-theoretic
calculus of Nelson implication, the canonical bridge from `BooleanAlgebra`, morphisms and
equivalences (`PaperLib.NelsonHom`, `PaperLib.NelsonHomClass`, `PaperLib.NelsonEquiv`), and the
three-element non-Boolean Nelson algebra witness on `KleeneThreeChain`.

Deliberately, `PaperLib.BooleanAlgebra.toNelsonAlgebra` is marked `@[instance_reducible] def`
rather than a global instance so that it never creates typeclass diamonds with custom
`PaperLib.NelsonAlgebra` instances on Boolean carriers, while sharing the canonical `KleeneLattice`
structure on `BooleanAlgebra` definitionally.

## Main declarations

- `PaperLib.DistribLattice.ofSholander`, `PaperLib.DistribLattice.ofSholander_inf`,
  `PaperLib.DistribLattice.ofSholander_sup`, `PaperLib.DistribLattice.ofSholander_le_iff`:
  Sholander's two-axiom construction of a distributive lattice preserving the given meet and join
  operations definitionally.
- `PaperLib.NelsonAlgebra`, `PaperLib.NelsonAlgebra.nImp`, `PaperLib.NelsonAlgebra.ext`,
  `PaperLib.NelsonAlgebra.bot_eq_inv_top`, `PaperLib.NelsonAlgebra.ofAxioms`: typeclass of Nelson
  algebras, extensionality on underlying order and implication, and Monteiro--Monteiro's
  raw-operation constructor from axioms `(N1)`–`(N8)`.
- Equational and order calculus: `PaperLib.NelsonAlgebra.top_nImp`,
  `PaperLib.NelsonAlgebra.nImp_top`, `PaperLib.NelsonAlgebra.bot_nImp`,
  `PaperLib.NelsonAlgebra.nImp_eq_top_of_le`, `PaperLib.NelsonAlgebra.le_inv_sup_of_nImp_eq_top`,
  `PaperLib.NelsonAlgebra.nImp_eq_top_iff_le_inv_sup`,
  `PaperLib.KleeneLattice.le_of_le_inv_sup_of_inv_le_sup_inv`,
  `PaperLib.NelsonAlgebra.le_of_nImp_eq_top`, `PaperLib.NelsonAlgebra.le_iff_nImp_eq_top`,
  `PaperLib.NelsonAlgebra.eq_of_nImp_eq_top`, `PaperLib.NelsonAlgebra.nImp_trans_eq_top`,
  `PaperLib.NelsonAlgebra.nImp_monotone_right`, `PaperLib.NelsonAlgebra.nImp_antitone_left`,
  `PaperLib.NelsonAlgebra.le_nImp_iff`.
- Bridges, morphisms, and non-Boolean witness: `PaperLib.BooleanAlgebra.toNelsonAlgebra`,
  `PaperLib.NelsonHom`, `PaperLib.NelsonHomClass`, `PaperLib.NelsonEquiv`,
  `PaperLib.KleeneThreeChain.instNelsonAlgebra`, `PaperLib.NelsonAlgebra.exists_nonBoolean`.

## References

- Marlow Sholander, *Postulates for distributive lattices*, Canadian Journal of Mathematics,
  1951, `doi:10.4153/cjm-1951-003-5`.
- Helena Rasiowa, *N-lattices and constructive logic with strong negation*, Fundamenta
  Mathematicae, 1958, `doi:10.4064/fm-46-1-61-80`.
- Diana Brignole and António Monteiro, *Caractérisation des algèbres de Nelson par des
  égalités, I*, Proceedings of the Japan Academy, 1967, `doi:10.3792/pja/1195521624`.
- Roberto Cignoli, *The class of Kleene algebras satisfying an interpolation property and Nelson
  algebras*, Algebra Universalis, 1986, `doi:10.1007/bf01230621`.
- Andrzej Sendlewski, *Nelson algebras through Heyting ones: I*, Studia Logica, 1990,
  `doi:10.1007/bf00401557`.
* Juan Manuel Cornejo, Andrés Gallardo, Ignacio Viglizzo, *A Categorial Equivalence for
  semi-Nelson algebras*, arXiv:2007.14459 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### Sholander's two-axiom characterization of distributive lattices -/

section Sholander

/-- Sholander's two-axiom characterization of distributive lattices: any binary operations
`inf` and `sup` satisfying absorption $x \wedge (x \vee y) = x$ and twisted distributivity
$x \wedge (y \vee z) = (z \wedge x) \vee (y \wedge x)$ induce a `DistribLattice` with
$\wedge = \mathrm{inf}$ and $\vee = \mathrm{sup}$ definitionally. -/
@[expose, instance_reducible]
def DistribLattice.ofSholander {α : Type*} (inf sup : α → α → α)
    (h_abs : ∀ x y, inf x (sup x y) = x)
    (h_dist : ∀ x y z, inf x (sup y z) = sup (inf z x) (inf y x)) : DistribLattice α :=
  have h_sup_inf_self : ∀ x z : α, sup (inf z x) (inf x x) = x := fun x z ↦
    (h_dist x x z).symm.trans (h_abs x z)
  have h_sup_inf_idem : ∀ x : α, sup (inf x x) (inf x x) = x := fun x ↦ h_sup_inf_self x x
  have h_inf_idem : ∀ x : α, inf x x = x := fun x ↦ by
    have h1 : inf (inf x x) x = inf x x := by
      calc
        inf (inf x x) x = inf (inf x x) (sup (inf x x) (inf x x)) := by
          rw [h_sup_inf_idem]
        _ = sup (inf (inf x x) (inf x x)) (inf (inf x x) (inf x x)) := h_dist _ _ _
        _ = inf x x := h_sup_inf_idem _
    calc
      inf x x = inf x (sup (inf x x) (inf x x)) := by rw [h_sup_inf_idem]
      _ = sup (inf (inf x x) x) (inf (inf x x) x) := h_dist _ _ _
      _ = sup (inf x x) (inf x x) := by rw [h1]
      _ = x := h_sup_inf_idem x
  have h_sup_inf_left : ∀ z x : α, sup (inf z x) x = x := fun z x ↦ by
    have h := h_sup_inf_self x z
    rwa [h_inf_idem] at h
  have h_sup_idem : ∀ x : α, sup x x = x := fun x ↦ by
    have h := h_sup_inf_left x x
    rwa [h_inf_idem] at h
  have h_inf_comm : ∀ x y : α, inf x y = inf y x := fun x y ↦ by
    calc
      inf x y = inf x (sup y y) := by rw [h_sup_idem]
      _ = sup (inf y x) (inf y x) := h_dist x y y
      _ = inf y x := h_sup_idem _
  have h_sup_eq_sup_inf_abs : ∀ x y : α, sup x y = sup (inf y (sup x y)) x := fun x y ↦ by
    calc
      sup x y = inf (sup x y) (sup x y) := (h_inf_idem _).symm
      _ = sup (inf y (sup x y)) (inf x (sup x y)) := h_dist (sup x y) x y
      _ = sup (inf y (sup x y)) x := by rw [h_abs x y]
  have h_sup_inf_self_right : ∀ x z : α, sup x (inf z x) = x := fun x z ↦ by
    calc
      sup x (inf z x) = sup (inf x (sup (inf z x) x)) (inf z x) := by
        rw [h_sup_inf_left z x, h_inf_idem]
      _ = sup (inf z x) x := (h_sup_eq_sup_inf_abs (inf z x) x).symm
      _ = x := h_sup_inf_left z x
  have h_sup_comm : ∀ x y : α, sup x y = sup y x := fun x y ↦ by
    have h : inf y (sup x y) = y := by
      calc
        inf y (sup x y) = sup (inf y y) (inf x y) := h_dist y x y
        _ = sup y (inf x y) := by rw [h_inf_idem]
        _ = y := h_sup_inf_self_right y x
    calc
      sup x y = sup (inf y (sup x y)) x := h_sup_eq_sup_inf_abs x y
      _ = sup y x := by rw [h]
  have h_inf_sup_left : ∀ x y z : α, inf x (sup y z) = sup (inf x y) (inf x z) := fun x y z ↦ by
    calc
      inf x (sup y z) = sup (inf z x) (inf y x) := h_dist x y z
      _ = sup (inf y x) (inf z x) := h_sup_comm _ _
      _ = sup (inf x y) (inf x z) := by rw [h_inf_comm y x, h_inf_comm z x]
  have h_inf_eq_iff_sup_eq : ∀ x y : α, inf x y = x ↔ sup x y = y := fun x y ↦ by
    constructor
    · intro h
      rw [← h, h_sup_comm]
      exact h_sup_inf_self_right y x
    · intro h
      rw [← h, h_abs x y]
  let L : Lattice α :=
    { le := fun x y ↦ inf x y = x
      le_refl := h_inf_idem
      le_trans := fun x y z hxy hyz ↦ by
        have hyz' : sup y z = z := (h_inf_eq_iff_sup_eq y z).mp hyz
        calc
          inf x z = inf x (sup y z) := by rw [hyz']
          _ = sup (inf x y) (inf x z) := h_inf_sup_left x y z
          _ = sup x (inf x z) := by rw [hxy]
          _ = x := by
            rw [h_inf_comm x z]
            exact h_sup_inf_self_right x z
      le_antisymm := fun x y hxy hyx ↦ by rw [← hxy, h_inf_comm x y, hyx]
      sup := sup
      le_sup_left := fun a b ↦ h_abs a b
      le_sup_right := fun a b ↦ by
        show inf b (sup a b) = b
        rw [h_sup_comm a b]
        exact h_abs b a
      sup_le := fun a b c hac hbc ↦ by
        show inf (sup a b) c = sup a b
        calc
          inf (sup a b) c = inf c (sup a b) := h_inf_comm _ _
          _ = sup (inf b c) (inf a c) := h_dist c a b
          _ = sup b a := by rw [hac, hbc]
          _ = sup a b := h_sup_comm b a
      inf := inf
      inf_le_left := fun a b ↦ by
        show inf (inf a b) a = inf a b
        rw [h_inf_eq_iff_sup_eq, h_inf_comm a b]
        exact h_sup_inf_left b a
      inf_le_right := fun a b ↦ by
        show inf (inf a b) b = inf a b
        rw [h_inf_eq_iff_sup_eq]
        exact h_sup_inf_left a b
      le_inf := fun a b c hab hac ↦ by
        show inf a (inf b c) = a
        rw [h_inf_eq_iff_sup_eq]
        have hac' : sup a c = c := (h_inf_eq_iff_sup_eq a c).mp hac
        calc
          sup a (inf b c) = sup (inf b a) (inf b c) := by rw [h_inf_comm b a, hab]
          _ = inf b (sup a c) := (h_inf_sup_left b a c).symm
          _ = inf b c := by rw [hac'] }
  { toLattice := L
    le_sup_inf := (@DistribLattice.ofInfSupLe α L
      (fun a b c ↦ (h_inf_sup_left a b c).le)).le_sup_inf }

/-- Evaluation of meet in `DistribLattice.ofSholander`. -/
@[simp]
theorem DistribLattice.ofSholander_inf {α : Type*} (inf sup : α → α → α)
    (h_abs : ∀ x y, inf x (sup x y) = x)
    (h_dist : ∀ x y z, inf x (sup y z) = sup (inf z x) (inf y x)) (x y : α) :
    @Min.min α (DistribLattice.ofSholander inf sup h_abs h_dist).toMin x y = inf x y :=
  rfl

/-- Evaluation of join in `DistribLattice.ofSholander`. -/
@[simp]
theorem DistribLattice.ofSholander_sup {α : Type*} (inf sup : α → α → α)
    (h_abs : ∀ x y, inf x (sup x y) = x)
    (h_dist : ∀ x y z, inf x (sup y z) = sup (inf z x) (inf y x)) (x y : α) :
    @Max.max α (DistribLattice.ofSholander inf sup h_abs h_dist).toMax x y = sup x y :=
  rfl

/-- Order characterization in `DistribLattice.ofSholander`: $x \le y \iff x \wedge y = x$. -/
theorem DistribLattice.ofSholander_le_iff {α : Type*} (inf sup : α → α → α)
    (h_abs : ∀ x y, inf x (sup x y) = x)
    (h_dist : ∀ x y z, inf x (sup y z) = sup (inf z x) (inf y x)) (x y : α) :
    @LE.le α (DistribLattice.ofSholander inf sup h_abs h_dist).toLE x y ↔ inf x y = x :=
  Iff.rfl

end Sholander

/-! ### Nelson algebras, extensionality, and Monteiro--Monteiro's constructor -/

/-- A **Nelson algebra** is a Kleene lattice equipped with a weak implication operation `nImp`
($x \Rightarrow_{\mathrm{N}} y$) satisfying `(N6)` $x \Rightarrow_{\mathrm{N}} x = \top$,
`(N7)` $x \Rightarrow_{\mathrm{N}} (y \Rightarrow_{\mathrm{N}} z) =
(x \wedge y) \Rightarrow_{\mathrm{N}} z$, and `(N8)`
$x \wedge (x \Rightarrow_{\mathrm{N}} y) = x \wedge (x' \vee y)$. -/
class NelsonAlgebra (A : Type*) extends KleeneLattice A where
  /-- The weak Nelson implication operation $x \Rightarrow_{\mathrm{N}} y$. -/
  nImp : A → A → A
  /-- Reflexivity axiom `(N6)`: $x \Rightarrow_{\mathrm{N}} x = \top$. -/
  nImp_self : ∀ x : A, nImp x x = ⊤
  /-- Importation-exportation axiom `(N7)`:
  $x \Rightarrow_{\mathrm{N}} (y \Rightarrow_{\mathrm{N}} z) =
  (x \wedge y) \Rightarrow_{\mathrm{N}} z$. -/
  nImp_nImp : ∀ x y z : A, nImp x (nImp y z) = nImp (x ⊓ y) z
  /-- Weak absorption axiom `(N8)`:
  $x \wedge (x \Rightarrow_{\mathrm{N}} y) = x \wedge (x' \vee y)$. -/
  inf_nImp_self : ∀ x y : A, x ⊓ nImp x y = x ⊓ (InvolutionLattice.inv x ⊔ y)

namespace NelsonAlgebra

/-- Scoped notation for Nelson implication `NelsonAlgebra.nImp`. -/
scoped infixr:60 " ⇨ₙ " => NelsonAlgebra.nImp

attribute [simp, grind =] nImp_self

section PrimePairUniqueness

private def dualPrimePair {A : Type*} [DistribLattice A] [BoundedOrder A]
    (i : A → A) (hi_anti : ∀ ⦃a b : A⦄, a ≤ b → i b ≤ i a) (hi_inv : ∀ a : A, i (i a) = a)
    (P : Order.Ideal.PrimePair A) : Order.Ideal.PrimePair A :=
  let instInv : InvolutionLattice A := ⟨i, hi_anti, hi_inv⟩
  let instB : BoundedInvolutionLattice A :=
    { toInvolutionLattice := instInv, toBoundedOrder := ‹BoundedOrder A› }
  let F' : Order.PFilter A :=
    (Order.IsPFilter.of_def
      (F := {x : A | i x ∈ P.I})
      ⟨⊤, by
        have htop : i ⊤ = ⊥ := @InvolutionLattice.inv_top A instB
        rw [Set.mem_ofPred_eq, htop]
        exact P.I.bot_mem⟩
      (by
        intro x hx y hy
        refine ⟨x ⊓ y, ?_, inf_le_left, inf_le_right⟩
        have hinf : i (x ⊓ y) = i x ⊔ i y := @InvolutionLattice.inv_inf A instInv x y
        rw [Set.mem_ofPred_eq, hinf]
        exact P.I.sup_mem hx hy)
      (fun hxy hx ↦ P.I.lower (hi_anti hxy) hx)).toPFilter
  let hI' : Order.IsIdeal {x : A | i x ∈ P.F} :=
    { IsLowerSet := fun _ _ hxy hx ↦ P.F.mem_of_le (hi_anti hxy) hx
      Nonempty := ⟨⊥, by
        have hbot : i ⊥ = ⊤ := @InvolutionLattice.inv_bot A instB
        rw [Set.mem_ofPred_eq, hbot]
        exact P.F.top_mem⟩
      Directed := fun x hx y hy ↦ by
        refine ⟨x ⊔ y, ?_, le_sup_left, le_sup_right⟩
        have hsup : i (x ⊔ y) = i x ⊓ i y := @InvolutionLattice.inv_sup A instInv x y
        rw [Set.mem_ofPred_eq, hsup]
        exact P.F.inf_mem hx hy }
  let I' : Order.Ideal A := hI'.toIdeal
  { I := I'
    F := F'
    isCompl_I_F := by
      have hcomp : (I' : Set A) = (F' : Set A)ᶜ := by
        ext x
        have hp : i x ∈ P.F ↔ ¬ i x ∈ P.I := by
          rw [← SetLike.mem_coe, ← SetLike.mem_coe, ← P.compl_I_eq_F]
          rfl
        exact hp
      rw [hcomp]
      exact isCompl_compl.symm }

private lemma dualPrimePair_mem_F {A : Type*} [DistribLattice A] [BoundedOrder A]
    (i : A → A) (hi_anti : ∀ ⦃a b : A⦄, a ≤ b → i b ≤ i a) (hi_inv : ∀ a : A, i (i a) = a)
    (P : Order.Ideal.PrimePair A) (x : A) :
    x ∈ (dualPrimePair i hi_anti hi_inv P).F ↔ i x ∉ P.F := by
  change i x ∈ P.I ↔ i x ∉ P.F
  rw [← SetLike.mem_coe, ← SetLike.mem_coe, ← P.compl_F_eq_I]
  rfl

private lemma dualPrimePair_dualPrimePair {A : Type*} [DistribLattice A] [BoundedOrder A]
    (i : A → A) (hi_anti : ∀ ⦃a b : A⦄, a ≤ b → i b ≤ i a) (hi_inv : ∀ a : A, i (i a) = a)
    (P : Order.Ideal.PrimePair A) :
    (dualPrimePair i hi_anti hi_inv (dualPrimePair i hi_anti hi_inv P)).F = P.F := by
  ext x
  rw [SetLike.mem_coe, dualPrimePair_mem_F, SetLike.mem_coe]
  rw [dualPrimePair_mem_F, hi_inv, not_not]

private lemma dualPrimePair_congr_F {A : Type*} [DistribLattice A] [BoundedOrder A]
    (i : A → A) (hi_anti : ∀ ⦃a b : A⦄, a ≤ b → i b ≤ i a) (hi_inv : ∀ a : A, i (i a) = a)
    {P Q : Order.Ideal.PrimePair A} (hPQ : P.F = Q.F) :
    (dualPrimePair i hi_anti hi_inv P).F = (dualPrimePair i hi_anti hi_inv Q).F := by
  ext x
  rw [SetLike.mem_coe, dualPrimePair_mem_F, SetLike.mem_coe, dualPrimePair_mem_F, hPQ]

private lemma inv_eq_of_inf_inv_eq {A : Type*} [DistribLattice A] [BoundedOrder A]
    (i₁ i₂ : A → A)
    (ha₁ : ∀ ⦃a b : A⦄, a ≤ b → i₁ b ≤ i₁ a) (hi₁ : ∀ a : A, i₁ (i₁ a) = a)
    (ha₂ : ∀ ⦃a b : A⦄, a ≤ b → i₂ b ≤ i₂ a) (hi₂ : ∀ a : A, i₂ (i₂ a) = a)
    (h_inf : ∀ x : A, x ⊓ i₁ x = x ⊓ i₂ x) : i₁ = i₂ := by
  let φ₁ := dualPrimePair i₁ ha₁ hi₁
  let φ₂ := dualPrimePair i₂ ha₂ hi₂
  have hmem : ∀ (P : Order.Ideal.PrimePair A) (x : A),
      x ∈ P.F → (i₁ x ∈ P.F ↔ i₂ x ∈ P.F) := by
    intro P x hx
    constructor
    · intro h1
      have h2 : x ⊓ i₂ x ∈ P.F := by rw [← h_inf]; exact P.F.inf_mem hx h1
      exact P.F.mem_of_le inf_le_right h2
    · intro h2
      have h1 : x ⊓ i₁ x ∈ P.F := by rw [h_inf]; exact P.F.inf_mem hx h2
      exact P.F.mem_of_le inf_le_right h1
  have hcase1 : ∀ P : Order.Ideal.PrimePair A,
      (¬ ((P.F : Set A) ⊆ (φ₁ P).F) ∨ ¬ ((P.F : Set A) ⊆ (φ₂ P).F)) →
      (φ₁ P).F = (φ₂ P).F := by
    have hsub : ∀ (j₁ j₂ : A → A)
        (ja₁ : ∀ ⦃a b : A⦄, a ≤ b → j₁ b ≤ j₁ a) (ji₁ : ∀ a : A, j₁ (j₁ a) = a)
        (ja₂ : ∀ ⦃a b : A⦄, a ≤ b → j₂ b ≤ j₂ a) (ji₂ : ∀ a : A, j₂ (j₂ a) = a)
        (hj_inf : ∀ x : A, x ⊓ j₁ x = x ⊓ j₂ x) (P : Order.Ideal.PrimePair A),
        ¬ ((P.F : Set A) ⊆ (dualPrimePair j₁ ja₁ ji₁ P).F) →
        ((dualPrimePair j₁ ja₁ ji₁ P).F : Set A) ⊆ (dualPrimePair j₂ ja₂ ji₂ P).F := by
      intro j₁ j₂ ja₁ ji₁ ja₂ ji₂ hj_inf P hnot y hy
      let instj₁ : InvolutionLattice A := ⟨j₁, ja₁, ji₁⟩
      let instj₂ : InvolutionLattice A := ⟨j₂, ja₂, ji₂⟩
      rw [Set.not_subset] at hnot
      obtain ⟨x, hxP, hxnot⟩ := hnot
      rw [SetLike.mem_coe, dualPrimePair_mem_F, not_not] at hxnot
      have hx2 : j₂ x ∈ P.F := by
        have h : x ⊓ j₂ x ∈ P.F := by rw [← hj_inf]; exact P.F.inf_mem hxP hxnot
        exact P.F.mem_of_le inf_le_right h
      rw [SetLike.mem_coe, dualPrimePair_mem_F] at hy ⊢
      intro hy2
      have hzP : x ⊔ y ∈ P.F := P.F.mem_of_le le_sup_left hxP
      have hj2z : j₂ (x ⊔ y) ∈ P.F := by
        have hsup : j₂ (x ⊔ y) = j₂ x ⊓ j₂ y := @InvolutionLattice.inv_sup A instj₂ x y
        rw [hsup]
        exact P.F.inf_mem hx2 hy2
      have hj1z : j₁ (x ⊔ y) ∈ P.F := by
        have h : (x ⊔ y) ⊓ j₁ (x ⊔ y) ∈ P.F := by
          rw [hj_inf]
          exact P.F.inf_mem hzP hj2z
        exact P.F.mem_of_le inf_le_right h
      have hj1sup : j₁ (x ⊔ y) = j₁ x ⊓ j₁ y := @InvolutionLattice.inv_sup A instj₁ x y
      rw [hj1sup] at hj1z
      exact hy (P.F.mem_of_le inf_le_right hj1z)
    intro P hnot
    have hnot1 : ¬ ((P.F : Set A) ⊆ (φ₁ P).F) := by
      rcases hnot with h1 | h2
      · exact h1
      · rw [Set.not_subset] at h2 ⊢
        obtain ⟨x, hxP, hxnot⟩ := h2
        rw [SetLike.mem_coe, dualPrimePair_mem_F, not_not] at hxnot
        refine ⟨x, hxP, ?_⟩
        rw [SetLike.mem_coe, dualPrimePair_mem_F, not_not]
        exact (hmem P x hxP).mpr hxnot
    have hnot2 : ¬ ((P.F : Set A) ⊆ (φ₂ P).F) := by
      rw [Set.not_subset] at hnot1 ⊢
      obtain ⟨x, hxP, hxnot⟩ := hnot1
      rw [SetLike.mem_coe, dualPrimePair_mem_F, not_not] at hxnot
      refine ⟨x, hxP, ?_⟩
      rw [SetLike.mem_coe, dualPrimePair_mem_F, not_not]
      exact (hmem P x hxP).mp hxnot
    exact SetLike.coe_injective (Set.Subset.antisymm
      (hsub i₁ i₂ ha₁ hi₁ ha₂ hi₂ h_inf P hnot1)
      (hsub i₂ i₁ ha₂ hi₂ ha₁ hi₁ (fun x ↦ (h_inf x).symm) P hnot2))
  have hφ : ∀ P : Order.Ideal.PrimePair A, (φ₁ P).F = (φ₂ P).F := by
    intro P
    by_cases h1 : (P.F : Set A) ⊆ (φ₁ P).F
    · by_cases h1eq : (φ₁ P).F = P.F
      · by_cases h2eq : (φ₂ P).F = P.F
        · rw [h1eq, h2eq]
        · have h2sub : (P.F : Set A) ⊆ (φ₂ P).F := by
            intro x hx
            rw [SetLike.mem_coe, dualPrimePair_mem_F]
            intro hx2
            have hx1 : i₁ x ∈ P.F := (hmem P x hx).mpr hx2
            have hxφ1 : x ∉ (φ₁ P).F := by rw [dualPrimePair_mem_F, not_not]; exact hx1
            rw [h1eq] at hxφ1
            exact hxφ1 hx
          have hnot : ¬ (((φ₂ P).F : Set A) ⊆ (φ₂ (φ₂ P)).F) := by
            rw [dualPrimePair_dualPrimePair]
            intro hle
            exact h2eq (SetLike.coe_injective (Set.Subset.antisymm hle h2sub))
          have hq := hcase1 (φ₂ P) (Or.inr hnot)
          rw [dualPrimePair_dualPrimePair] at hq
          have h1q : (φ₁ (φ₁ (φ₂ P))).F = (φ₁ P).F := dualPrimePair_congr_F i₁ ha₁ hi₁ hq
          rw [dualPrimePair_dualPrimePair, h1eq] at h1q
          exact absurd h1q h2eq
      · have hnot : ¬ (((φ₁ P).F : Set A) ⊆ (φ₁ (φ₁ P)).F) := by
          rw [dualPrimePair_dualPrimePair]
          intro hle
          exact h1eq (SetLike.coe_injective (Set.Subset.antisymm hle h1))
        have hq := hcase1 (φ₁ P) (Or.inl hnot)
        rw [dualPrimePair_dualPrimePair] at hq
        have h2q : (φ₂ (φ₂ (φ₁ P))).F = (φ₂ P).F := dualPrimePair_congr_F i₂ ha₂ hi₂ hq.symm
        rw [dualPrimePair_dualPrimePair] at h2q
        exact h2q
    · exact hcase1 P (Or.inl h1)
  have hle_all : ∀ (j₁ j₂ : A → A)
      (ja₁ : ∀ ⦃a b : A⦄, a ≤ b → j₁ b ≤ j₁ a) (ji₁ : ∀ a : A, j₁ (j₁ a) = a)
      (ja₂ : ∀ ⦃a b : A⦄, a ≤ b → j₂ b ≤ j₂ a) (ji₂ : ∀ a : A, j₂ (j₂ a) = a)
      (hφ_eq : ∀ P : Order.Ideal.PrimePair A,
        (dualPrimePair j₁ ja₁ ji₁ P).F = (dualPrimePair j₂ ja₂ ji₂ P).F),
      ∀ a : A, j₁ a ≤ j₂ a := by
    intro j₁ j₂ ja₁ ji₁ ja₂ ji₂ hφ_eq a
    by_contra hnot
    let F := Order.PFilter.principal (j₁ a)
    let I := Order.Ideal.principal (j₂ a)
    have hdisj : Disjoint (F : Set A) (I : Set A) := by
      rw [Set.disjoint_left]
      intro x hxF hxI
      exact hnot (le_trans hxF hxI)
    obtain ⟨J, hJprime, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj
    let P := hJprime.toPrimePair
    have h1 : j₁ a ∈ P.F := by
      change j₁ a ∈ (J : Set A)ᶜ
      exact Set.disjoint_left.mp hFJ (Order.PFilter.mem_principal.mpr le_rfl)
    have h2 : j₂ a ∈ P.I := hIJ Order.Ideal.mem_principal_self
    have ha1 : a ∉ (dualPrimePair j₁ ja₁ ji₁ P).F := by
      rw [dualPrimePair_mem_F, not_not]
      exact h1
    have ha2 : a ∈ (dualPrimePair j₂ ja₂ ji₂ P).F := by
      rw [dualPrimePair_mem_F]
      change j₂ a ∈ (P.F : Set A)ᶜ
      rw [P.compl_F_eq_I]
      exact h2
    rw [← hφ_eq P] at ha2
    exact ha1 ha2
  funext a
  exact le_antisymm
    (hle_all i₁ i₂ ha₁ hi₁ ha₂ hi₂ hφ a)
    (hle_all i₂ i₁ ha₂ hi₂ ha₁ hi₁ (fun P ↦ (hφ P).symm) a)

end PrimePairUniqueness

/-- Two `NelsonAlgebra` structures on the same carrier coincide whenever their underlying order
relations and weak Nelson implications agree pointwise. -/
@[ext]
theorem ext {A : Type*} :
    ∀ {N₁ N₂ : NelsonAlgebra A},
      (∀ x y : A, @LE.le A N₁.toLE x y ↔ @LE.le A N₂.toLE x y) →
      (∀ x y : A, @nImp A N₁ x y = @nImp A N₂ x y) → N₁ = N₂
  | { toKleeneLattice :=
        { toPseudoKleeneAlgebra :=
            { toBoundedInvolutionLattice :=
                { toInvolutionLattice :=
                    { toLattice := l₁, inv := i₁, inv_antitone := ia₁, inv_inv := ii₁ },
                  toBoundedOrder := b₁ },
              kleene_cond := k₁ },
          le_sup_inf := d₁ },
      nImp := f₁, nImp_self := ns₁, nImp_nImp := nn₁, inf_nImp_self := in₁ },
    { toKleeneLattice :=
        { toPseudoKleeneAlgebra :=
            { toBoundedInvolutionLattice :=
                { toInvolutionLattice :=
                    { toLattice := l₂, inv := i₂, inv_antitone := ia₂, inv_inv := ii₂ },
                  toBoundedOrder := b₂ },
              kleene_cond := k₂ },
          le_sup_inf := d₂ },
      nImp := f₂, nImp_self := ns₂, nImp_nImp := nn₂, inf_nImp_self := in₂ }, hle, hImp => by
    have hl : l₁ = l₂ := Lattice.ext hle
    subst hl
    have hb : b₁ = b₂ :=
      @Subsingleton.elim _ (@BoundedOrder.instSubsingleton A l₁.toPartialOrder) b₁ b₂
    subst hb
    have hf : f₁ = f₂ := funext fun x ↦ funext fun y ↦ hImp x y
    subst hf
    let d : DistribLattice A := { toLattice := l₁, le_sup_inf := d₁ }
    have hinf_eq : ∀ x : A, @Min.min A l₁.toMin x (i₁ x) = @Min.min A l₁.toMin x (i₂ x) := by
      intro x
      have h1 := in₁ x b₁.bot
      have h2 := in₂ x b₁.bot
      change @Min.min A l₁.toMin x (f₁ x b₁.bot) =
        @Min.min A l₁.toMin x (@Max.max A l₁.toMax (i₁ x) b₁.bot) at h1
      change @Min.min A l₁.toMin x (f₁ x b₁.bot) =
        @Min.min A l₁.toMin x (@Max.max A l₁.toMax (i₂ x) b₁.bot) at h2
      have hbot1 : @Max.max A l₁.toMax (i₁ x) b₁.bot = i₁ x :=
        @sup_bot_eq A l₁.toSemilatticeSup b₁.toOrderBot (i₁ x)
      have hbot2 : @Max.max A l₁.toMax (i₂ x) b₁.bot = i₂ x :=
        @sup_bot_eq A l₁.toSemilatticeSup b₁.toOrderBot (i₂ x)
      rw [hbot1] at h1
      rw [hbot2] at h2
      exact h1.symm.trans h2
    have hi : i₁ = i₂ := @inv_eq_of_inf_inv_eq A d b₁ i₁ i₂ ia₁ ii₁ ia₂ ii₂ hinf_eq
    subst hi
    rfl

/-- In any Nelson algebra, $\bot = \top'$. -/
theorem bot_eq_inv_top {A : Type*} [NelsonAlgebra A] :
    (⊥ : A) = InvolutionLattice.inv (⊤ : A) :=
  InvolutionLattice.inv_top.symm

/-- Monteiro--Monteiro's eight-axiom constructor for `NelsonAlgebra` from raw operations
`(inf, sup, imp, neg, one)` satisfying `(N1)`–`(N8)`. -/
@[expose, instance_reducible]
def ofAxioms {A : Type*} (inf sup imp : A → A → A) (neg : A → A) (one : A)
    (h1 : ∀ x y, inf x (sup x y) = x)
    (h2 : ∀ x y z, inf x (sup y z) = sup (inf z x) (inf y x))
    (h3 : ∀ x, neg (neg x) = x)
    (h4 : ∀ x y, neg (inf x y) = sup (neg x) (neg y))
    (h5 : ∀ x y, inf x (neg x) = inf (inf x (neg x)) (sup y (neg y)))
    (h6 : ∀ x, imp x x = one)
    (h7 : ∀ x y z, imp x (imp y z) = imp (inf x y) z)
    (h8 : ∀ x y, inf x (imp x y) = inf x (sup (neg x) y)) : NelsonAlgebra A :=
  let d : DistribLattice A := DistribLattice.ofSholander inf sup h1 h2
  let i : InvolutionLattice A :=
    @InvolutionLattice.ofInvInf A d.toLattice neg h3 h4
  let hle_top : ∀ x : A, @LE.le A d.toLE x one := fun x ↦ by
    change inf x one = x
    have hsc : sup (neg x) x = sup x (neg x) := @sup_comm A d.toSemilatticeSup (neg x) x
    calc
      inf x one = inf x (imp x x) := by rw [h6 x]
      _ = inf x (sup (neg x) x) := h8 x x
      _ = inf x (sup x (neg x)) := by rw [hsc]
      _ = x := h1 x (neg x)
  let hbot_le : ∀ x : A, @LE.le A d.toLE (neg one) x := fun x ↦ by
    have hle : @LE.le A d.toLE (neg x) one := hle_top (neg x)
    have hanti : @LE.le A d.toLE (neg one) (neg (neg x)) := i.inv_antitone hle
    rwa [h3 x] at hanti
  let b : BoundedOrder A :=
    { top := one
      bot := neg one
      le_top := hle_top
      bot_le := hbot_le }
  { toDistribLattice := d
    toBoundedOrder := b
    inv := neg
    inv_antitone := i.inv_antitone
    inv_inv := h3
    kleene_cond := fun x y ↦ (h5 x y).symm
    nImp := imp
    nImp_self := h6
    nImp_nImp := h7
    inf_nImp_self := h8 }

/-- Evaluation of meet in `NelsonAlgebra.ofAxioms`. -/
@[simp]
theorem ofAxioms_inf {A : Type*} (inf sup imp : A → A → A) (neg : A → A) (one : A)
    (h1 : ∀ x y, inf x (sup x y) = x)
    (h2 : ∀ x y z, inf x (sup y z) = sup (inf z x) (inf y x))
    (h3 : ∀ x, neg (neg x) = x)
    (h4 : ∀ x y, neg (inf x y) = sup (neg x) (neg y))
    (h5 : ∀ x y, inf x (neg x) = inf (inf x (neg x)) (sup y (neg y)))
    (h6 : ∀ x, imp x x = one)
    (h7 : ∀ x y z, imp x (imp y z) = imp (inf x y) z)
    (h8 : ∀ x y, inf x (imp x y) = inf x (sup (neg x) y)) (x y : A) :
    @Min.min A (ofAxioms inf sup imp neg one h1 h2 h3 h4 h5 h6 h7 h8).toMin x y = inf x y :=
  rfl

/-- Evaluation of join in `NelsonAlgebra.ofAxioms`. -/
@[simp]
theorem ofAxioms_sup {A : Type*} (inf sup imp : A → A → A) (neg : A → A) (one : A)
    (h1 : ∀ x y, inf x (sup x y) = x)
    (h2 : ∀ x y z, inf x (sup y z) = sup (inf z x) (inf y x))
    (h3 : ∀ x, neg (neg x) = x)
    (h4 : ∀ x y, neg (inf x y) = sup (neg x) (neg y))
    (h5 : ∀ x y, inf x (neg x) = inf (inf x (neg x)) (sup y (neg y)))
    (h6 : ∀ x, imp x x = one)
    (h7 : ∀ x y z, imp x (imp y z) = imp (inf x y) z)
    (h8 : ∀ x y, inf x (imp x y) = inf x (sup (neg x) y)) (x y : A) :
    @Max.max A (ofAxioms inf sup imp neg one h1 h2 h3 h4 h5 h6 h7 h8).toMax x y = sup x y :=
  rfl

/-- Evaluation of top element in `NelsonAlgebra.ofAxioms`. -/
@[simp]
theorem ofAxioms_top {A : Type*} (inf sup imp : A → A → A) (neg : A → A) (one : A)
    (h1 : ∀ x y, inf x (sup x y) = x)
    (h2 : ∀ x y z, inf x (sup y z) = sup (inf z x) (inf y x))
    (h3 : ∀ x, neg (neg x) = x)
    (h4 : ∀ x y, neg (inf x y) = sup (neg x) (neg y))
    (h5 : ∀ x y, inf x (neg x) = inf (inf x (neg x)) (sup y (neg y)))
    (h6 : ∀ x, imp x x = one)
    (h7 : ∀ x y z, imp x (imp y z) = imp (inf x y) z)
    (h8 : ∀ x y, inf x (imp x y) = inf x (sup (neg x) y)) :
    @Top.top A (ofAxioms inf sup imp neg one h1 h2 h3 h4 h5 h6 h7 h8).toTop = one :=
  rfl

/-- Evaluation of bottom element in `NelsonAlgebra.ofAxioms`. -/
@[simp]
theorem ofAxioms_bot {A : Type*} (inf sup imp : A → A → A) (neg : A → A) (one : A)
    (h1 : ∀ x y, inf x (sup x y) = x)
    (h2 : ∀ x y z, inf x (sup y z) = sup (inf z x) (inf y x))
    (h3 : ∀ x, neg (neg x) = x)
    (h4 : ∀ x y, neg (inf x y) = sup (neg x) (neg y))
    (h5 : ∀ x y, inf x (neg x) = inf (inf x (neg x)) (sup y (neg y)))
    (h6 : ∀ x, imp x x = one)
    (h7 : ∀ x y z, imp x (imp y z) = imp (inf x y) z)
    (h8 : ∀ x y, inf x (imp x y) = inf x (sup (neg x) y)) :
    @Bot.bot A (ofAxioms inf sup imp neg one h1 h2 h3 h4 h5 h6 h7 h8).toBot = neg one :=
  rfl

/-- Evaluation of involution in `NelsonAlgebra.ofAxioms`. -/
@[simp]
theorem ofAxioms_inv {A : Type*} (inf sup imp : A → A → A) (neg : A → A) (one : A)
    (h1 : ∀ x y, inf x (sup x y) = x)
    (h2 : ∀ x y z, inf x (sup y z) = sup (inf z x) (inf y x))
    (h3 : ∀ x, neg (neg x) = x)
    (h4 : ∀ x y, neg (inf x y) = sup (neg x) (neg y))
    (h5 : ∀ x y, inf x (neg x) = inf (inf x (neg x)) (sup y (neg y)))
    (h6 : ∀ x, imp x x = one)
    (h7 : ∀ x y z, imp x (imp y z) = imp (inf x y) z)
    (h8 : ∀ x y, inf x (imp x y) = inf x (sup (neg x) y)) (x : A) :
    @InvolutionLattice.inv A
      (ofAxioms inf sup imp neg one h1 h2 h3 h4 h5 h6 h7 h8).toInvolutionLattice x = neg x :=
  rfl

/-- Evaluation of Nelson implication in `NelsonAlgebra.ofAxioms`. -/
@[simp]
theorem ofAxioms_nImp {A : Type*} (inf sup imp : A → A → A) (neg : A → A) (one : A)
    (h1 : ∀ x y, inf x (sup x y) = x)
    (h2 : ∀ x y z, inf x (sup y z) = sup (inf z x) (inf y x))
    (h3 : ∀ x, neg (neg x) = x)
    (h4 : ∀ x y, neg (inf x y) = sup (neg x) (neg y))
    (h5 : ∀ x y, inf x (neg x) = inf (inf x (neg x)) (sup y (neg y)))
    (h6 : ∀ x, imp x x = one)
    (h7 : ∀ x y z, imp x (imp y z) = imp (inf x y) z)
    (h8 : ∀ x y, inf x (imp x y) = inf x (sup (neg x) y)) (x y : A) :
    @nImp A (ofAxioms inf sup imp neg one h1 h2 h3 h4 h5 h6 h7 h8) x y = imp x y :=
  rfl

/-- Order characterization in `NelsonAlgebra.ofAxioms`. -/
theorem ofAxioms_le_iff {A : Type*} (inf sup imp : A → A → A) (neg : A → A) (one : A)
    (h1 : ∀ x y, inf x (sup x y) = x)
    (h2 : ∀ x y z, inf x (sup y z) = sup (inf z x) (inf y x))
    (h3 : ∀ x, neg (neg x) = x)
    (h4 : ∀ x y, neg (inf x y) = sup (neg x) (neg y))
    (h5 : ∀ x y, inf x (neg x) = inf (inf x (neg x)) (sup y (neg y)))
    (h6 : ∀ x, imp x x = one)
    (h7 : ∀ x y z, imp x (imp y z) = imp (inf x y) z)
    (h8 : ∀ x y, inf x (imp x y) = inf x (sup (neg x) y)) (x y : A) :
    @LE.le A (ofAxioms inf sup imp neg one h1 h2 h3 h4 h5 h6 h7 h8).toLE x y ↔ inf x y = x :=
  Iff.rfl

end NelsonAlgebra

/-! ### Kleene order criterion and Nelson implication calculus -/

namespace KleeneLattice

/-- In any Kleene lattice, if $x \le x' \vee y$ and $y' \le y \vee x'$, then $x \le y$. -/
theorem le_of_le_inv_sup_of_inv_le_sup_inv {L : Type*} [KleeneLattice L] {x y : L}
    (h1 : x ≤ InvolutionLattice.inv x ⊔ y)
    (h2 : InvolutionLattice.inv y ≤ y ⊔ InvolutionLattice.inv x) : x ≤ y := by
  have h2' : x ⊓ InvolutionLattice.inv y ≤ y := by
    have hanti := InvolutionLattice.inv_antitone h2
    rw [InvolutionLattice.inv_sup, InvolutionLattice.inv_inv,
      InvolutionLattice.inv_inv, inf_comm] at hanti
    exact hanti
  have hk : x ⊓ InvolutionLattice.inv x ≤ y := by
    calc
      x ⊓ InvolutionLattice.inv x
          = (x ⊓ InvolutionLattice.inv x) ⊓ (y ⊔ InvolutionLattice.inv y) :=
        (inf_eq_left.mpr (PseudoKleeneAlgebra.kleene_cond x y)).symm
      _ = ((x ⊓ InvolutionLattice.inv x) ⊓ y) ⊔
            ((x ⊓ InvolutionLattice.inv x) ⊓ InvolutionLattice.inv y) := inf_sup_left _ _ _
      _ ≤ y ⊔ (x ⊓ InvolutionLattice.inv y) :=
        sup_le_sup inf_le_right (inf_le_inf_right _ inf_le_left)
      _ ≤ y ⊔ y := sup_le_sup_left h2' y
      _ = y := sup_idem y
  calc
    x ≤ x ⊓ (InvolutionLattice.inv x ⊔ y) := le_inf le_rfl h1
    _ = (x ⊓ InvolutionLattice.inv x) ⊔ (x ⊓ y) := inf_sup_left _ _ _
    _ ≤ y ⊔ y := sup_le_sup hk inf_le_right
    _ = y := sup_idem y

end KleeneLattice

namespace NelsonAlgebra

section Calculus

variable {A : Type*} [NelsonAlgebra A]

/-- Weak Nelson implication from $\top$ is the identity: $\top \Rightarrow_{\mathrm{N}} x = x$. -/
@[simp, grind =]
theorem top_nImp (x : A) : nImp (⊤ : A) x = x := by
  have h := inf_nImp_self (⊤ : A) x
  simpa only [top_inf_eq, InvolutionLattice.inv_top, bot_sup_eq] using h

/-- Weak Nelson implication into $\top$ equals $\top$: $x \Rightarrow_{\mathrm{N}} \top = \top$. -/
@[simp, grind =]
theorem nImp_top (x : A) : nImp x (⊤ : A) = ⊤ := by
  calc
    nImp x (⊤ : A) = nImp x (nImp x x) := by rw [nImp_self]
    _ = nImp (x ⊓ x) x := nImp_nImp x x x
    _ = nImp x x := by rw [inf_idem]
    _ = ⊤ := nImp_self x

/-- Iterated self-implication collapses on the left:
$x \Rightarrow_{\mathrm{N}} (x \Rightarrow_{\mathrm{N}} y) = x \Rightarrow_{\mathrm{N}} y$. -/
@[simp, grind =]
theorem nImp_nImp_self (x y : A) : nImp x (nImp x y) = nImp x y := by
  rw [nImp_nImp, inf_idem]

/-- Order implies top Nelson implication: if $x \le y$, then
$x \Rightarrow_{\mathrm{N}} y = \top$. -/
theorem nImp_eq_top_of_le {x y : A} (h : x ≤ y) : nImp x y = ⊤ := by
  calc
    nImp x y = nImp (x ⊓ y) y := by rw [inf_eq_left.mpr h]
    _ = nImp x (nImp y y) := (nImp_nImp x y y).symm
    _ = nImp x ⊤ := by rw [nImp_self]
    _ = ⊤ := nImp_top x

/-- Weak Nelson implication from $\bot$ equals $\top$: $\bot \Rightarrow_{\mathrm{N}} x = \top$. -/
@[simp, grind =]
theorem bot_nImp (x : A) : nImp (⊥ : A) x = ⊤ :=
  nImp_eq_top_of_le bot_le

/-- If $x \Rightarrow_{\mathrm{N}} y = \top$, then $x \le x' \vee y$. -/
theorem le_inv_sup_of_nImp_eq_top {x y : A} (h : nImp x y = ⊤) :
    x ≤ InvolutionLattice.inv x ⊔ y := by
  have hinf := inf_nImp_self x y
  rw [h, inf_top_eq] at hinf
  exact inf_eq_left.mp hinf.symm

/-- Characterization of $x \Rightarrow_{\mathrm{N}} y = \top$:
$x \Rightarrow_{\mathrm{N}} y = \top \iff x \le x' \vee y$. -/
theorem nImp_eq_top_iff_le_inv_sup {x y : A} :
    nImp x y = ⊤ ↔ x ≤ InvolutionLattice.inv x ⊔ y := by
  constructor
  · exact le_inv_sup_of_nImp_eq_top
  · intro h
    have hinf : x ⊓ nImp x y = x := by
      rw [inf_nImp_self, inf_eq_left.mpr h]
    have hle : x ≤ nImp x y := inf_eq_left.mp hinf
    calc
      nImp x y = nImp x (nImp x y) := (nImp_nImp_self x y).symm
      _ = ⊤ := nImp_eq_top_of_le hle

/-- Order deduction from Nelson implication: if $x \Rightarrow_{\mathrm{N}} y = \top$ and
$y' \Rightarrow_{\mathrm{N}} x' = \top$, then $x \le y$. -/
theorem le_of_nImp_eq_top {x y : A} (hxy : nImp x y = ⊤)
    (hiyx : nImp (InvolutionLattice.inv y) (InvolutionLattice.inv x) = ⊤) : x ≤ y := by
  have h1 : x ≤ InvolutionLattice.inv x ⊔ y := le_inv_sup_of_nImp_eq_top hxy
  have h2 : InvolutionLattice.inv y ≤ y ⊔ InvolutionLattice.inv x := by
    have h2' := le_inv_sup_of_nImp_eq_top hiyx
    rwa [InvolutionLattice.inv_inv] at h2'
  exact KleeneLattice.le_of_le_inv_sup_of_inv_le_sup_inv h1 h2

/-- Order characterization via Nelson implication:
$x \le y \iff x \Rightarrow_{\mathrm{N}} y = \top \land y' \Rightarrow_{\mathrm{N}} x' = \top$. -/
theorem le_iff_nImp_eq_top {x y : A} :
    x ≤ y ↔
      nImp x y = ⊤ ∧ nImp (InvolutionLattice.inv y) (InvolutionLattice.inv x) = ⊤ :=
  ⟨fun h ↦ ⟨nImp_eq_top_of_le h, nImp_eq_top_of_le (InvolutionLattice.inv_antitone h)⟩,
   fun ⟨hxy, hiyx⟩ ↦ le_of_nImp_eq_top hxy hiyx⟩

/-- Antisymmetric equality criterion via Nelson implication: if
$x \Rightarrow_{\mathrm{N}} y = \top$, $y \Rightarrow_{\mathrm{N}} x = \top$,
$x' \Rightarrow_{\mathrm{N}} y' = \top$, and $y' \Rightarrow_{\mathrm{N}} x' = \top$, then
$x = y$. -/
theorem eq_of_nImp_eq_top {x y : A} (hxy : nImp x y = ⊤) (hyx : nImp y x = ⊤)
    (hixy : nImp (InvolutionLattice.inv x) (InvolutionLattice.inv y) = ⊤)
    (hiyx : nImp (InvolutionLattice.inv y) (InvolutionLattice.inv x) = ⊤) : x = y :=
  le_antisymm (le_of_nImp_eq_top hxy hiyx) (le_of_nImp_eq_top hyx hixy)

/-- Transitivity of top Nelson implication: if $x \Rightarrow_{\mathrm{N}} y = \top$ and
$y \Rightarrow_{\mathrm{N}} z = \top$, then $x \Rightarrow_{\mathrm{N}} z = \top$. -/
theorem nImp_trans_eq_top {x y z : A} (hxy : nImp x y = ⊤) (hyz : nImp y z = ⊤) :
    nImp x z = ⊤ := by
  have hx : x ≤ InvolutionLattice.inv x ⊔ y := le_inv_sup_of_nImp_eq_top hxy
  have hy : y ≤ InvolutionLattice.inv y ⊔ z := le_inv_sup_of_nImp_eq_top hyz
  have hxy_inv : x ⊓ InvolutionLattice.inv y ≤ InvolutionLattice.inv x := by
    have hanti := InvolutionLattice.inv_antitone hx
    rwa [InvolutionLattice.inv_sup, InvolutionLattice.inv_inv] at hanti
  have hxz : x ≤ InvolutionLattice.inv x ⊔ z := by
    calc
      x ≤ x ⊓ (InvolutionLattice.inv x ⊔ y) := le_inf le_rfl hx
      _ ≤ x ⊓ (InvolutionLattice.inv x ⊔ (InvolutionLattice.inv y ⊔ z)) :=
        inf_le_inf_left x (sup_le_sup_left hy _)
      _ = (x ⊓ InvolutionLattice.inv x) ⊔ (x ⊓ InvolutionLattice.inv y) ⊔ (x ⊓ z) := by
        rw [inf_sup_left, inf_sup_left, sup_assoc]
      _ ≤ InvolutionLattice.inv x ⊔ InvolutionLattice.inv x ⊔ z :=
        sup_le_sup (sup_le_sup inf_le_right hxy_inv) inf_le_right
      _ = InvolutionLattice.inv x ⊔ z := by rw [sup_idem]
  exact nImp_eq_top_iff_le_inv_sup.mpr hxz

/-- Contradiction on the left implies top: $(x \wedge x') \Rightarrow_{\mathrm{N}} y = \top$. -/
@[simp, grind =]
theorem inf_inv_nImp_eq_top (x y : A) : nImp (x ⊓ InvolutionLattice.inv x) y = ⊤ := by
  rw [nImp_eq_top_iff_le_inv_sup, InvolutionLattice.inv_inf, InvolutionLattice.inv_inv,
    sup_comm (InvolutionLattice.inv x) x]
  exact le_sup_of_le_left inf_le_sup

/-- Involution of a Nelson implication lies below its antecedent:
$(x \Rightarrow_{\mathrm{N}} y)' \le x$. -/
theorem inv_nImp_le_left (x y : A) : InvolutionLattice.inv (nImp x y) ≤ x := by
  have h1 : nImp (InvolutionLattice.inv x) (nImp x y) = ⊤ := by
    rw [nImp_nImp, inf_comm, inf_inv_nImp_eq_top]
  have hinvx : InvolutionLattice.inv x ≤ x ⊔ nImp x y := by
    have h := le_inv_sup_of_nImp_eq_top h1
    rwa [InvolutionLattice.inv_inv] at h
  have hinv_le : InvolutionLattice.inv (nImp x y) ≤ InvolutionLattice.inv x ⊔ x := by
    have h8 := congrArg InvolutionLattice.inv (inf_nImp_self x y)
    rw [InvolutionLattice.inv_inf, InvolutionLattice.inv_inf, InvolutionLattice.inv_sup,
      InvolutionLattice.inv_inv] at h8
    calc
      InvolutionLattice.inv (nImp x y)
          ≤ InvolutionLattice.inv x ⊔ InvolutionLattice.inv (nImp x y) := le_sup_right
      _ = InvolutionLattice.inv x ⊔ (x ⊓ InvolutionLattice.inv y) := h8
      _ ≤ InvolutionLattice.inv x ⊔ x := sup_le_sup_left inf_le_left _
  have h2 : nImp (InvolutionLattice.inv (nImp x y)) x = ⊤ := by
    rw [nImp_eq_top_iff_le_inv_sup, InvolutionLattice.inv_inv]
    calc
      InvolutionLattice.inv (nImp x y) ≤ InvolutionLattice.inv x ⊔ x := hinv_le
      _ ≤ (x ⊔ nImp x y) ⊔ x := sup_le_sup_right hinvx x
      _ = nImp x y ⊔ x := by rw [sup_comm x (nImp x y), sup_assoc, sup_idem]
  have h1' :
      nImp (InvolutionLattice.inv x) (InvolutionLattice.inv (InvolutionLattice.inv (nImp x y))) =
        ⊤ := by
    rwa [InvolutionLattice.inv_inv]
  exact le_of_nImp_eq_top h2 h1'

/-- Involution of the antecedent lies below any implication from it:
$x' \le x \Rightarrow_{\mathrm{N}} y$. -/
theorem inv_le_nImp (x y : A) : InvolutionLattice.inv x ≤ nImp x y := by
  have h := InvolutionLattice.inv_antitone (inv_nImp_le_left x y)
  rwa [InvolutionLattice.inv_inv] at h

/-- Weakening law: $y \le x \Rightarrow_{\mathrm{N}} y$. -/
theorem le_nImp_right (x y : A) : y ≤ nImp x y := by
  have h1 : nImp y (nImp x y) = ⊤ := by
    rw [nImp_nImp]
    exact nImp_eq_top_of_le inf_le_left
  have hy : y ≤ InvolutionLattice.inv y ⊔ nImp x y := le_inv_sup_of_nImp_eq_top h1
  have hinv_le : InvolutionLattice.inv (nImp x y) ≤ x ⊓
      (InvolutionLattice.inv x ⊔ (x ⊓ InvolutionLattice.inv y)) := by
    have h8 := congrArg InvolutionLattice.inv (inf_nImp_self x y)
    rw [InvolutionLattice.inv_inf, InvolutionLattice.inv_inf, InvolutionLattice.inv_sup,
      InvolutionLattice.inv_inv] at h8
    refine le_inf (inv_nImp_le_left x y) ?_
    calc
      InvolutionLattice.inv (nImp x y)
          ≤ InvolutionLattice.inv x ⊔ InvolutionLattice.inv (nImp x y) := le_sup_right
      _ = InvolutionLattice.inv x ⊔ (x ⊓ InvolutionLattice.inv y) := h8
  have h2 : nImp (InvolutionLattice.inv (nImp x y)) (InvolutionLattice.inv y) = ⊤ := by
    rw [nImp_eq_top_iff_le_inv_sup, InvolutionLattice.inv_inv]
    calc
      InvolutionLattice.inv (nImp x y)
          ≤ x ⊓ (InvolutionLattice.inv x ⊔ (x ⊓ InvolutionLattice.inv y)) := hinv_le
      _ = (x ⊓ InvolutionLattice.inv x) ⊔ (x ⊓ (x ⊓ InvolutionLattice.inv y)) := inf_sup_left _ _ _
      _ ≤ (y ⊔ InvolutionLattice.inv y) ⊔ InvolutionLattice.inv y :=
        sup_le_sup (PseudoKleeneAlgebra.kleene_cond x y) (inf_le_right.trans inf_le_right)
      _ ≤ (InvolutionLattice.inv y ⊔ nImp x y ⊔ InvolutionLattice.inv y) ⊔
            InvolutionLattice.inv y :=
        sup_le_sup_right (sup_le_sup_right hy _) _
      _ = nImp x y ⊔ InvolutionLattice.inv y := by
        rw [sup_comm (InvolutionLattice.inv y) (nImp x y), sup_assoc, sup_assoc, sup_idem,
          sup_idem]
  exact le_of_nImp_eq_top h1 h2

/-- Upper bound on the involution of an implication:
$(x \Rightarrow_{\mathrm{N}} y)' \le x \wedge y'$. -/
theorem inv_nImp_le_inf_inv (x y : A) :
    InvolutionLattice.inv (nImp x y) ≤ x ⊓ InvolutionLattice.inv y :=
  le_inf (inv_nImp_le_left x y) (InvolutionLattice.inv_le_inv_iff.mpr (le_nImp_right x y))

/-- Monotonicity of `NelsonAlgebra.nImp` in the second argument:
$y \le z \implies (x \Rightarrow_{\mathrm{N}} y) \le (x \Rightarrow_{\mathrm{N}} z)$. -/
theorem nImp_monotone_right {x y z : A} (hyz : y ≤ z) : nImp x y ≤ nImp x z := by
  have h1 : nImp (nImp x y) (nImp x z) = ⊤ := by
    rw [nImp_nImp, inf_comm, inf_nImp_self, nImp_eq_top_iff_le_inv_sup]
    have hinf_le : x ⊓ (InvolutionLattice.inv x ⊔ y) ≤ x := inf_le_left
    have hinv_le : InvolutionLattice.inv x ≤
        InvolutionLattice.inv (x ⊓ (InvolutionLattice.inv x ⊔ y)) :=
      InvolutionLattice.inv_antitone hinf_le
    calc
      x ⊓ (InvolutionLattice.inv x ⊔ y)
          = (x ⊓ InvolutionLattice.inv x) ⊔ (x ⊓ y) := inf_sup_left _ _ _
      _ ≤ InvolutionLattice.inv x ⊔ z := sup_le_sup inf_le_right (inf_le_right.trans hyz)
      _ ≤ InvolutionLattice.inv (x ⊓ (InvolutionLattice.inv x ⊔ y)) ⊔ z :=
        sup_le_sup_right hinv_le z
  have h2 : nImp (InvolutionLattice.inv (nImp x z)) (InvolutionLattice.inv (nImp x y)) = ⊤ := by
    rw [nImp_eq_top_iff_le_inv_sup, InvolutionLattice.inv_inv]
    have h8 := congrArg InvolutionLattice.inv (inf_nImp_self x y)
    rw [InvolutionLattice.inv_inf, InvolutionLattice.inv_inf, InvolutionLattice.inv_sup,
      InvolutionLattice.inv_inv] at h8
    have hxz : InvolutionLattice.inv (nImp x z) ≤
        (x ⊓ InvolutionLattice.inv x) ⊔ (x ⊓ InvolutionLattice.inv z) := by
      have hz := inf_le_inf_left x (inv_nImp_le_inf_inv x z)
      rw [← inf_assoc, inf_idem] at hz
      have h8z := congrArg InvolutionLattice.inv (inf_nImp_self x z)
      rw [InvolutionLattice.inv_inf, InvolutionLattice.inv_inf, InvolutionLattice.inv_sup,
        InvolutionLattice.inv_inv] at h8z
      calc
        InvolutionLattice.inv (nImp x z)
            ≤ x ⊓ (InvolutionLattice.inv x ⊔ (x ⊓ InvolutionLattice.inv z)) :=
          le_inf (inv_nImp_le_left x z) (h8z ▸ le_sup_right)
        _ = (x ⊓ InvolutionLattice.inv x) ⊔ (x ⊓ (x ⊓ InvolutionLattice.inv z)) :=
          inf_sup_left _ _ _
        _ = (x ⊓ InvolutionLattice.inv x) ⊔ (x ⊓ InvolutionLattice.inv z) := by
          rw [← inf_assoc, inf_idem]
    calc
      InvolutionLattice.inv (nImp x z)
          ≤ (x ⊓ InvolutionLattice.inv x) ⊔ (x ⊓ InvolutionLattice.inv z) := hxz
      _ ≤ InvolutionLattice.inv x ⊔ (x ⊓ InvolutionLattice.inv y) :=
        sup_le_sup inf_le_right (inf_le_inf_left x (InvolutionLattice.inv_antitone hyz))
      _ = InvolutionLattice.inv x ⊔ InvolutionLattice.inv (nImp x y) := h8.symm
      _ ≤ nImp x z ⊔ InvolutionLattice.inv (nImp x y) :=
        sup_le_sup_right (inv_le_nImp x z) _
  exact le_of_nImp_eq_top h1 h2

/-- Antitonicity of `NelsonAlgebra.nImp` in the first argument:
$x_1 \le x_2 \implies (x_2 \Rightarrow_{\mathrm{N}} y) \le (x_1 \Rightarrow_{\mathrm{N}} y)$. -/
theorem nImp_antitone_left {x₁ x₂ y : A} (hx : x₁ ≤ x₂) : nImp x₂ y ≤ nImp x₁ y := by
  have h1 : nImp (nImp x₂ y) (nImp x₁ y) = ⊤ := by
    rw [nImp_nImp, inf_comm, ← inf_eq_left.mpr hx, inf_assoc, inf_nImp_self,
      nImp_eq_top_iff_le_inv_sup]
    have hinf_le : x₁ ⊓ (x₂ ⊓ nImp x₂ y) ≤ x₁ := inf_le_left
    have hinv_le : InvolutionLattice.inv x₁ ≤
        InvolutionLattice.inv (x₁ ⊓ (x₂ ⊓ (InvolutionLattice.inv x₂ ⊔ y))) := by
      have hle : x₁ ⊓ (x₂ ⊓ (InvolutionLattice.inv x₂ ⊔ y)) ≤ x₁ := inf_le_left
      exact InvolutionLattice.inv_antitone hle
    calc
      x₁ ⊓ (x₂ ⊓ (InvolutionLattice.inv x₂ ⊔ y))
          = (x₁ ⊓ x₂) ⊓ (InvolutionLattice.inv x₂ ⊔ y) := (inf_assoc _ _ _).symm
      _ = x₁ ⊓ (InvolutionLattice.inv x₂ ⊔ y) := by rw [inf_eq_left.mpr hx]
      _ = (x₁ ⊓ InvolutionLattice.inv x₂) ⊔ (x₁ ⊓ y) := inf_sup_left _ _ _
      _ ≤ InvolutionLattice.inv x₁ ⊔ y :=
        sup_le_sup (inf_le_right.trans (InvolutionLattice.inv_antitone hx)) inf_le_right
      _ ≤ InvolutionLattice.inv (x₁ ⊓ (x₂ ⊓ (InvolutionLattice.inv x₂ ⊔ y))) ⊔ y :=
        sup_le_sup_right hinv_le y
  have h2 : nImp (InvolutionLattice.inv (nImp x₁ y)) (InvolutionLattice.inv (nImp x₂ y)) = ⊤ := by
    rw [nImp_eq_top_iff_le_inv_sup, InvolutionLattice.inv_inv]
    have h8x₂ := congrArg InvolutionLattice.inv (inf_nImp_self x₂ y)
    rw [InvolutionLattice.inv_inf, InvolutionLattice.inv_inf, InvolutionLattice.inv_sup,
      InvolutionLattice.inv_inv] at h8x₂
    have hx1 : InvolutionLattice.inv (nImp x₁ y) ≤
        (x₁ ⊓ InvolutionLattice.inv x₁) ⊔ (x₁ ⊓ InvolutionLattice.inv y) := by
      have h8x₁ := congrArg InvolutionLattice.inv (inf_nImp_self x₁ y)
      rw [InvolutionLattice.inv_inf, InvolutionLattice.inv_inf, InvolutionLattice.inv_sup,
        InvolutionLattice.inv_inv] at h8x₁
      calc
        InvolutionLattice.inv (nImp x₁ y)
            ≤ x₁ ⊓ (InvolutionLattice.inv x₁ ⊔ (x₁ ⊓ InvolutionLattice.inv y)) :=
          le_inf (inv_nImp_le_left x₁ y) (h8x₁ ▸ le_sup_right)
        _ = (x₁ ⊓ InvolutionLattice.inv x₁) ⊔ (x₁ ⊓ (x₁ ⊓ InvolutionLattice.inv y)) :=
          inf_sup_left _ _ _
        _ = (x₁ ⊓ InvolutionLattice.inv x₁) ⊔ (x₁ ⊓ InvolutionLattice.inv y) := by
          rw [← inf_assoc, inf_idem]
    calc
      InvolutionLattice.inv (nImp x₁ y)
          ≤ (x₁ ⊓ InvolutionLattice.inv x₁) ⊔ (x₁ ⊓ InvolutionLattice.inv y) := hx1
      _ ≤ InvolutionLattice.inv x₁ ⊔ (x₂ ⊓ InvolutionLattice.inv y) :=
        sup_le_sup inf_le_right (inf_le_inf_right _ hx)
      _ ≤ InvolutionLattice.inv x₁ ⊔ (InvolutionLattice.inv x₂ ⊔ (x₂ ⊓ InvolutionLattice.inv y)) :=
        sup_le_sup_left le_sup_right _
      _ = InvolutionLattice.inv x₁ ⊔
            (InvolutionLattice.inv x₂ ⊔ InvolutionLattice.inv (nImp x₂ y)) := by rw [← h8x₂]
      _ ≤ InvolutionLattice.inv x₁ ⊔
            (InvolutionLattice.inv x₁ ⊔ InvolutionLattice.inv (nImp x₂ y)) :=
        sup_le_sup_left (sup_le_sup_right (InvolutionLattice.inv_antitone hx) _) _
      _ = InvolutionLattice.inv x₁ ⊔ InvolutionLattice.inv (nImp x₂ y) := by
        rw [← sup_assoc, sup_idem]
      _ ≤ nImp x₁ y ⊔ InvolutionLattice.inv (nImp x₂ y) :=
        sup_le_sup_right (inv_le_nImp x₁ y) _
  exact le_of_nImp_eq_top h1 h2

/-- Residuation characterization of weak Nelson implication:
$a \le b \Rightarrow_{\mathrm{N}} c \iff a \wedge b \le b' \vee c$. -/
theorem le_nImp_iff (a b c : A) :
    a ≤ nImp b c ↔ a ⊓ b ≤ InvolutionLattice.inv b ⊔ c := by
  constructor
  · intro h
    calc
      a ⊓ b ≤ nImp b c ⊓ b := inf_le_inf_right b h
      _ = b ⊓ nImp b c := inf_comm _ _
      _ = b ⊓ (InvolutionLattice.inv b ⊔ c) := inf_nImp_self b c
      _ ≤ InvolutionLattice.inv b ⊔ c := inf_le_right
  · intro h
    refine le_of_nImp_eq_top ?_ ?_
    · rw [nImp_nImp, nImp_eq_top_iff_le_inv_sup, InvolutionLattice.inv_inf]
      exact h.trans (sup_le_sup_right le_sup_right c)
    · rw [nImp_eq_top_iff_le_inv_sup, InvolutionLattice.inv_inv]
      have hinv :
          b ⊓ InvolutionLattice.inv c ≤ InvolutionLattice.inv a ⊔ InvolutionLattice.inv b := by
        have h' := InvolutionLattice.inv_antitone h
        rwa [InvolutionLattice.inv_sup, InvolutionLattice.inv_inv,
          InvolutionLattice.inv_inf] at h'
      calc
        InvolutionLattice.inv (nImp b c) ≤ b ⊓ InvolutionLattice.inv c :=
          inv_nImp_le_inf_inv b c
        _ ≤ InvolutionLattice.inv a ⊔ InvolutionLattice.inv b := hinv
        _ ≤ InvolutionLattice.inv a ⊔ nImp b c := sup_le_sup_left (inv_le_nImp b c) _
        _ = nImp b c ⊔ InvolutionLattice.inv a := sup_comm _ _

end Calculus

end NelsonAlgebra

/-! ### Bridge from Boolean algebras -/

namespace BooleanAlgebra

/-- Equip any `BooleanAlgebra` with its canonical `NelsonAlgebra` structure using its canonical
`KleeneLattice` structure (`inv x = xᶜ`) and Boolean implication `nImp x y := xᶜ ⊔ y`. Marked
`@[instance_reducible] def` rather than a global instance to prevent typeclass diamonds. -/
@[expose, instance_reducible]
def toNelsonAlgebra (A : Type*) [BooleanAlgebra A] : NelsonAlgebra A where
  __ := _root_.BooleanAlgebra.toKleeneLattice
  nImp x y := xᶜ ⊔ y
  nImp_self x := compl_sup_eq_top
  nImp_nImp x y z := by rw [compl_inf, sup_assoc]
  inf_nImp_self x y := by rw [_root_.BooleanAlgebra.inv_eq_compl]

/-- Evaluation of Nelson implication in `BooleanAlgebra.toNelsonAlgebra`. -/
@[simp, grind =]
theorem nImp_toNelsonAlgebra {A : Type*} [BooleanAlgebra A] (x y : A) :
    @NelsonAlgebra.nImp A (toNelsonAlgebra A) x y = xᶜ ⊔ y :=
  rfl

end BooleanAlgebra

/-! ### Morphisms and equivalences of Nelson algebras -/

section Hom

/-- A **Nelson algebra homomorphism** is a bounded lattice homomorphism preserving the Kleene
involution `InvolutionLattice.inv` and Nelson implication `NelsonAlgebra.nImp`. -/
structure NelsonHom (A B : Type*) [NelsonAlgebra A] [NelsonAlgebra B] extends
    BoundedLatticeHom A B where
  /-- Preservation of `InvolutionLattice.inv`. -/
  protected map_inv' : ∀ a : A,
    toFun (InvolutionLattice.inv a) = InvolutionLattice.inv (toFun a)
  /-- Preservation of `NelsonAlgebra.nImp`. -/
  protected map_nImp' : ∀ a b : A,
    toFun (NelsonAlgebra.nImp a b) = NelsonAlgebra.nImp (toFun a) (toFun b)

/-- Typeclass asserting that `F` is a type of Nelson algebra homomorphisms from `A` to `B`. -/
class NelsonHomClass (F A B : Type*) [NelsonAlgebra A] [NelsonAlgebra B] [FunLike F A B] :
    Prop where
  /-- Underlying bounded lattice homomorphism structure. -/
  toBoundedLatticeHomClass : BoundedLatticeHomClass F A B
  /-- Preservation of `InvolutionLattice.inv`. -/
  map_inv (f : F) : ∀ a : A, f (InvolutionLattice.inv a) = InvolutionLattice.inv (f a)
  /-- Preservation of `NelsonAlgebra.nImp`. -/
  map_nImp (f : F) : ∀ a b : A,
    f (NelsonAlgebra.nImp a b) = NelsonAlgebra.nImp (f a) (f b)

attribute [simp] NelsonHomClass.map_inv NelsonHomClass.map_nImp

namespace NelsonHom

variable {A B C D : Type*} [NelsonAlgebra A] [NelsonAlgebra B] [NelsonAlgebra C]
  [NelsonAlgebra D]

/-- Coercion of a `NelsonHom` to its underlying function. -/
instance instFunLike : FunLike (NelsonHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _, _⟩ := f
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _, _⟩ := g
    congr

/-- Bundled `NelsonHom` is a `BoundedLatticeHomClass`. -/
instance instBoundedLatticeHomClass : BoundedLatticeHomClass (NelsonHom A B) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'

/-- Bundled `NelsonHom` is a `NelsonHomClass`. -/
instance instNelsonHomClass : NelsonHomClass (NelsonHom A B) A B where
  toBoundedLatticeHomClass := inferInstance
  map_inv f := f.map_inv'
  map_nImp f := f.map_nImp'

/-- Extensionality for `NelsonHom`. -/
@[ext]
theorem ext {f g : NelsonHom A B} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion to `BoundedLatticeHom`. -/
@[simp]
theorem coe_toBoundedLatticeHom (f : NelsonHom A B) :
    (f.toBoundedLatticeHom : A → B) = f :=
  rfl

/-- Coercion from the constructor `NelsonHom.mk`. -/
@[simp]
theorem coe_mk (f : BoundedLatticeHom A B)
    (hi : ∀ a : A, f (InvolutionLattice.inv a) = InvolutionLattice.inv (f a))
    (hn : ∀ a b : A, f (NelsonAlgebra.nImp a b) = NelsonAlgebra.nImp (f a) (f b)) :
    (⟨f, hi, hn⟩ : NelsonHom A B) = (f : A → B) :=
  rfl

variable (A) in
/-- The identity homomorphism of a Nelson algebra. -/
@[expose]
def id : NelsonHom A A where
  __ := BoundedLatticeHom.id A
  map_inv' _ := rfl
  map_nImp' _ _ := rfl

/-- Evaluation of `NelsonHom.id`. -/
@[simp]
theorem coe_id : (id A : A → A) = _root_.id :=
  rfl

/-- Composition of Nelson algebra homomorphisms. -/
@[expose]
def comp (g : NelsonHom B C) (f : NelsonHom A B) : NelsonHom A C where
  __ := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_inv' a := by
    change g (f (InvolutionLattice.inv a)) = InvolutionLattice.inv (g (f a))
    rw [NelsonHomClass.map_inv, NelsonHomClass.map_inv]
  map_nImp' a b := by
    change g (f (NelsonAlgebra.nImp a b)) = NelsonAlgebra.nImp (g (f a)) (g (f b))
    rw [NelsonHomClass.map_nImp, NelsonHomClass.map_nImp]

/-- Coercion of a composition of Nelson homomorphisms. -/
@[simp]
theorem coe_comp (g : NelsonHom B C) (f : NelsonHom A B) :
    (g.comp f : A → C) = g ∘ f :=
  rfl

/-- Associativity of composition for `NelsonHom`. -/
@[simp]
theorem comp_assoc (h : NelsonHom C D) (g : NelsonHom B C) (f : NelsonHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

/-- Left identity of composition for `NelsonHom`. -/
@[simp]
theorem id_comp (f : NelsonHom A B) : (id B).comp f = f :=
  ext fun _ ↦ rfl

/-- Right identity of composition for `NelsonHom`. -/
@[simp]
theorem comp_id (f : NelsonHom A B) : f.comp (id A) = f :=
  ext fun _ ↦ rfl

end NelsonHom

/-- A **Nelson algebra isomorphism** is an order isomorphism preserving `InvolutionLattice.inv`
and `NelsonAlgebra.nImp`. -/
structure NelsonEquiv (A B : Type*) [NelsonAlgebra A] [NelsonAlgebra B] extends A ≃o B where
  /-- Preservation of `InvolutionLattice.inv`. -/
  protected map_inv' : ∀ a : A,
    toFun (InvolutionLattice.inv a) = InvolutionLattice.inv (toFun a)
  /-- Preservation of `NelsonAlgebra.nImp`. -/
  protected map_nImp' : ∀ a b : A,
    toFun (NelsonAlgebra.nImp a b) = NelsonAlgebra.nImp (toFun a) (toFun b)

namespace NelsonEquiv

variable {A B C : Type*} [NelsonAlgebra A] [NelsonAlgebra B] [NelsonAlgebra C]

/-- Equivalence coercion for `NelsonEquiv`. -/
instance instEquivLike : EquivLike (NelsonEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _, _⟩ := e₁
    obtain ⟨⟨⟨_, _, _, _⟩, _⟩, _, _⟩ := e₂
    congr

/-- Every `NelsonEquiv` is an `OrderIsoClass`. -/
instance instOrderIsoClass : OrderIsoClass (NelsonEquiv A B) A B where
  map_le_map_iff e := e.map_rel_iff'

/-- Every `NelsonEquiv` is a `NelsonHomClass`. -/
instance instNelsonHomClass : NelsonHomClass (NelsonEquiv A B) A B where
  toBoundedLatticeHomClass := inferInstance
  map_inv e := e.map_inv'
  map_nImp e := e.map_nImp'

/-- Extensionality for `NelsonEquiv`. -/
@[ext]
theorem ext {e₁ e₂ : NelsonEquiv A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying `NelsonHom` of a `NelsonEquiv`. -/
@[expose]
def toNelsonHom (e : NelsonEquiv A B) : NelsonHom A B where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e
  map_inv' := e.map_inv'
  map_nImp' := e.map_nImp'

/-- Coercion to `NelsonHom` agrees pointwise. -/
@[simp]
theorem coe_toNelsonHom (e : NelsonEquiv A B) :
    (e.toNelsonHom : A → B) = e :=
  rfl

variable (A) in
/-- Identity isomorphism of a Nelson algebra. -/
@[expose]
def refl : NelsonEquiv A A where
  __ := OrderIso.refl A
  map_inv' _ := rfl
  map_nImp' _ _ := rfl

/-- Evaluation of `NelsonEquiv.refl`. -/
@[simp]
theorem coe_refl : (refl A : A → A) = id :=
  rfl

/-- Inverse of a Nelson algebra isomorphism. -/
@[expose]
def symm (e : NelsonEquiv A B) : NelsonEquiv B A where
  __ := e.toRelIso.symm
  map_inv' a := by
    apply e.injective
    have ha : e (e.toRelIso.symm a) = a := e.right_inv a
    have hia : e (e.toRelIso.symm (InvolutionLattice.inv a)) = InvolutionLattice.inv a :=
      e.right_inv _
    calc
      e (e.toRelIso.symm (InvolutionLattice.inv a)) = InvolutionLattice.inv a := hia
      _ = InvolutionLattice.inv (e (e.toRelIso.symm a)) := by rw [ha]
      _ = e (InvolutionLattice.inv (e.toRelIso.symm a)) := (NelsonHomClass.map_inv e _).symm
  map_nImp' a b := by
    apply e.injective
    have ha : e (e.toRelIso.symm a) = a := e.right_inv a
    have hb : e (e.toRelIso.symm b) = b := e.right_inv b
    have hab : e (e.toRelIso.symm (NelsonAlgebra.nImp a b)) = NelsonAlgebra.nImp a b :=
      e.right_inv _
    calc
      e (e.toRelIso.symm (NelsonAlgebra.nImp a b)) = NelsonAlgebra.nImp a b := hab
      _ = NelsonAlgebra.nImp (e (e.toRelIso.symm a)) (e (e.toRelIso.symm b)) := by rw [ha, hb]
      _ = e (NelsonAlgebra.nImp (e.toRelIso.symm a) (e.toRelIso.symm b)) :=
        (NelsonHomClass.map_nImp e _ _).symm

/-- Left cancellation `e.symm (e x) = x`. -/
@[simp]
theorem symm_apply_apply (e : NelsonEquiv A B) (x : A) : e.symm (e x) = x :=
  e.left_inv x

/-- Right cancellation `e (e.symm y) = y`. -/
@[simp]
theorem apply_symm_apply (e : NelsonEquiv A B) (y : B) : e (e.symm y) = y :=
  e.right_inv y

/-- Composition of Nelson algebra isomorphisms. -/
@[expose]
def trans (e₁ : NelsonEquiv A B) (e₂ : NelsonEquiv B C) : NelsonEquiv A C where
  __ := e₁.toRelIso.trans e₂.toRelIso
  map_inv' a := by
    change e₂ (e₁ (InvolutionLattice.inv a)) = InvolutionLattice.inv (e₂ (e₁ a))
    rw [NelsonHomClass.map_inv, NelsonHomClass.map_inv]
  map_nImp' a b := by
    change e₂ (e₁ (NelsonAlgebra.nImp a b)) = NelsonAlgebra.nImp (e₂ (e₁ a)) (e₂ (e₁ b))
    rw [NelsonHomClass.map_nImp, NelsonHomClass.map_nImp]

/-- Coercion of `NelsonEquiv.trans`. -/
@[simp]
theorem coe_trans (e₁ : NelsonEquiv A B) (e₂ : NelsonEquiv B C) :
    (e₁.trans e₂ : A → C) = e₂ ∘ e₁ :=
  rfl

end NelsonEquiv

end Hom

/-! ### Three-element non-Boolean Nelson algebra witness -/

namespace KleeneThreeChain

/-- Weak Nelson implication on `KleeneThreeChain` ($\bot \Rightarrow_{\mathrm{N}} y = \top$,
$m \Rightarrow_{\mathrm{N}} y = \top$, $\top \Rightarrow_{\mathrm{N}} y = y$). -/
@[expose]
def nImp : KleeneThreeChain → KleeneThreeChain → KleeneThreeChain
  | .bot, _ => .top
  | .mid, _ => .top
  | .top, y => y

/-- Evaluation of `KleeneThreeChain.nImp` on `KleeneThreeChain.bot`. -/
@[simp, grind =]
lemma nImp_bot (y : KleeneThreeChain) : nImp .bot y = .top :=
  rfl

/-- Evaluation of `KleeneThreeChain.nImp` on `KleeneThreeChain.mid`. -/
@[simp, grind =]
lemma nImp_mid (y : KleeneThreeChain) : nImp .mid y = .top :=
  rfl

/-- Evaluation of `KleeneThreeChain.nImp` on `KleeneThreeChain.top`. -/
@[simp, grind =]
lemma nImp_top (y : KleeneThreeChain) : nImp .top y = y :=
  rfl

/-- `KleeneThreeChain` is a `NelsonAlgebra` under `KleeneThreeChain.nImp`. -/
instance instNelsonAlgebra : NelsonAlgebra KleeneThreeChain where
  __ := _root_.KleeneThreeChain.instKleeneLattice
  nImp := nImp
  nImp_self x := by cases x <;> rfl
  nImp_nImp x y z := by cases x <;> cases y <;> cases z <;> rfl
  inf_nImp_self x y := by cases x <;> cases y <;> rfl

/-- Evaluation of `NelsonAlgebra.nImp` on `KleeneThreeChain`. -/
theorem nImp_eq (x y : KleeneThreeChain) : NelsonAlgebra.nImp x y = nImp x y :=
  rfl

end KleeneThreeChain

/-- Witness of a nontrivial non-Boolean Nelson algebra: `KleeneThreeChain` carries a
`NelsonAlgebra` structure while admitting no `BooleanAlgebra` structure. -/
theorem NelsonAlgebra.exists_nonBoolean :
    ∃ (A : Type) (_ : Nontrivial A) (_ : NelsonAlgebra A), IsEmpty (BooleanAlgebra A) :=
  ⟨KleeneThreeChain, inferInstance, inferInstance, _root_.KleeneThreeChain.isEmpty_booleanAlgebra⟩

end PaperLib
