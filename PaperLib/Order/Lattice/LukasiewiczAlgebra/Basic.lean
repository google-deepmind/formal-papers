module

public import PaperLib.Order.Lattice.InvolutionLattice
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.Hom.Bounded

/-!
# Three-Valued Łukasiewicz Algebras, Moisil Determination, Heyting Structure, and Centers

This module formalizes three-valued Łukasiewicz algebras (`Order.ThreeValuedLukasiewiczAlgebra`),
the necessity operator $\Delta x := (\nabla x')'$ (`Order.ThreeValuedLukasiewiczAlgebra.delta`),
Moisil's determination principle, Kleene regularity, the Boolean algebra of $\nabla$-invariant
elements (`Order.ThreeValuedLukasiewiczAlgebra.NablaInvariant`), Heyting and regular double Stone
structures, centers (`Order.ThreeValuedLukasiewiczAlgebra.IsCenter`,
`Order.CenteredThreeValuedLukasiewiczAlgebra`), bundled homomorphisms and isomorphisms
(`Order.LukasiewiczThreeHom`, `Order.LukasiewiczThreeEquiv`), and canonical separating models on
`BooleanAlgebra`, `KleeneThreeChain`, and `DeMorganDiamond`.

## Main declarations

- `Order.ThreeValuedLukasiewiczAlgebra`, `Order.ThreeValuedLukasiewiczAlgebra.delta`: axioms and
  $(\nabla, \Delta)$-calculus (`le_nabla`, `nabla_mono`, `nabla_top`, `nabla_bot`, `nabla_nabla`,
  `nabla_sup`, `delta_le`, `delta_mono`, `delta_top`, `delta_bot`, `delta_inf`, `delta_sup`,
  `delta_delta`, `inv_delta`, `inv_nabla`, `nabla_delta`, `delta_nabla`, `delta_le_nabla`).
- `Order.ThreeValuedLukasiewiczAlgebra.isKleeneRegular`,
  `Order.ThreeValuedLukasiewiczAlgebra.toKleeneLattice`,
  `Order.ThreeValuedLukasiewiczAlgebra.le_of_nabla_le_of_delta_le`,
  `Order.ThreeValuedLukasiewiczAlgebra.le_iff_nabla_le_and_delta_le`,
  `Order.ThreeValuedLukasiewiczAlgebra.eq_of_nabla_eq_of_delta_eq`,
  `Order.ThreeValuedLukasiewiczAlgebra.eq_iff_nabla_eq_and_delta_eq`: Kleene regularity and Moisil
  determination.
- `Order.ThreeValuedLukasiewiczAlgebra.nablaFixedSet`,
  `Order.ThreeValuedLukasiewiczAlgebra.mem_nablaFixedSet_iff_isCompl`,
  `Order.ThreeValuedLukasiewiczAlgebra.NablaInvariant`,
  `Order.ThreeValuedLukasiewiczAlgebra.NablaInvariant.instBooleanAlgebra`,
  `Order.ThreeValuedLukasiewiczAlgebra.nablaToInvariant`,
  `Order.ThreeValuedLukasiewiczAlgebra.deltaToInvariant`: Boolean algebra of invariant elements.
- `Order.ThreeValuedLukasiewiczAlgebra.lukasiewiczHImp`,
  `Order.ThreeValuedLukasiewiczAlgebra.le_lukasiewiczHImp_iff`,
  `Order.ThreeValuedLukasiewiczAlgebra.toHeytingAlgebra`,
  `Order.ThreeValuedLukasiewiczAlgebra.stone_identity`,
  `Order.ThreeValuedLukasiewiczAlgebra.dualPseudocompl`,
  `Order.ThreeValuedLukasiewiczAlgebra.sup_eq_top_iff_dualPseudocompl_le`,
  `Order.ThreeValuedLukasiewiczAlgebra.dualPseudocompl_inf_dualPseudocompl_dualPseudocompl`,
  `Order.ThreeValuedLukasiewiczAlgebra.eq_of_inv_nabla_eq_of_dualPseudocompl_eq`: Heyting and
  regular double Stone structure.
- `Order.ThreeValuedLukasiewiczAlgebra.IsCenter`, `Order.CenteredThreeValuedLukasiewiczAlgebra`,
  `Order.CenteredThreeValuedLukasiewiczAlgebra.eq_delta_sup_center_inf_nabla`,
  `Order.LukasiewiczThreeHom`, `Order.LukasiewiczThreeEquiv`: centers, homomorphisms, and
  isomorphisms.
- `BooleanAlgebra.toThreeValuedLukasiewiczAlgebra`, `KleeneThreeChain.nabla`,
  `KleeneThreeChain.instCenteredThreeValuedLukasiewiczAlgebra`,
  `Order.ThreeValuedLukasiewiczAlgebra.exists_nontrivial_centered_nonBoolean`,
  `DeMorganDiamond.isEmpty_threeValuedLukasiewiczAlgebra`,
  `Order.ThreeValuedLukasiewiczAlgebra.exists_deMorganAlgebra_not_threeValuedLukasiewiczAlgebra`:
  Boolean, three-element chain, and De Morgan diamond models.

## References

* Luisa Iturrioz, *Rough sets and three-valued structures*, arXiv:1905.09926 (2019) (source
  licensed under CC0 1.0).
-/

@[expose] public section

namespace Order

section LukasiewiczAlgebraClass

/-- A **three-valued Łukasiewicz algebra** (or **3-valued Moisil algebra**) is a De Morgan algebra
equipped with a unary possibility operator $\nabla : L \to L$ satisfying $x' \vee \nabla x = 1$,
$x \wedge x' = x' \wedge \nabla x$, and $\nabla(x \wedge y) = \nabla x \wedge \nabla y$. -/
class ThreeValuedLukasiewiczAlgebra (L : Type*) extends InvolutionLattice.DeMorganAlgebra L where
  /-- The possibility (closure) operator $\nabla$ on a three-valued Łukasiewicz algebra. -/
  nabla : L → L
  /-- Complementation-like join law $x' \vee \nabla x = 1$. -/
  inv_sup_nabla : ∀ x : L, InvolutionLattice.inv x ⊔ nabla x = ⊤
  /-- Absorption-meet law $x \wedge x' = x' \wedge \nabla x$. -/
  inf_inv_eq_inv_inf_nabla :
    ∀ x : L, x ⊓ InvolutionLattice.inv x = InvolutionLattice.inv x ⊓ nabla x
  /-- Possibility distributes over binary meets: $\nabla(x \wedge y) = \nabla x \wedge \nabla y$. -/
  nabla_inf : ∀ x y : L, nabla (x ⊓ y) = nabla x ⊓ nabla y

attribute [simp, grind =] ThreeValuedLukasiewiczAlgebra.inv_sup_nabla
  ThreeValuedLukasiewiczAlgebra.nabla_inf

end LukasiewiczAlgebraClass

namespace ThreeValuedLukasiewiczAlgebra

open InvolutionLattice

section CoreCalculus

variable {L : Type*} [ThreeValuedLukasiewiczAlgebra L]

/-- The dual necessity (interior) operator $\Delta x := (\nabla x')'$. -/
def delta (x : L) : L := inv (nabla (inv x))

theorem delta_def (x : L) : delta x = inv (nabla (inv x)) := rfl

/-- Every element is bounded above by its possibility: $x \le \nabla x$. -/
theorem le_nabla (x : L) : x ≤ nabla x := by
  calc
    x = x ⊓ (inv x ⊔ nabla x) := by rw [inv_sup_nabla, inf_top_eq]
    _ = (x ⊓ inv x) ⊔ (x ⊓ nabla x) := inf_sup_left x (inv x) (nabla x)
    _ = (inv x ⊓ nabla x) ⊔ (x ⊓ nabla x) := by rw [inf_inv_eq_inv_inf_nabla]
    _ = (inv x ⊔ x) ⊓ nabla x := (inf_sup_right (inv x) x (nabla x)).symm
    _ ≤ nabla x := inf_le_right

/-- The possibility operator $\nabla$ is monotone. -/
theorem nabla_mono : Monotone (nabla : L → L) := by
  intro x y hxy
  have h : nabla x = nabla x ⊓ nabla y := by rw [← nabla_inf, inf_eq_left.mpr hxy]
  exact inf_eq_left.mp h.symm

@[gcongr] theorem nabla_le_nabla {x y : L} (h : x ≤ y) : nabla x ≤ nabla y := nabla_mono h

/-- Possibility preserves the top element: $\nabla \top = \top$. -/
@[simp, grind =] theorem nabla_top : nabla (⊤ : L) = ⊤ := eq_top_iff.mpr (le_nabla ⊤)

/-- Possibility preserves the bottom element: $\nabla \bot = \bot$. -/
@[simp, grind =] theorem nabla_bot : nabla (⊥ : L) = ⊥ := by
  have h := inf_inv_eq_inv_inf_nabla (⊥ : L)
  rwa [bot_inf_eq, inv_bot, top_inf_eq, eq_comm] at h

/-- Every element is disjoint from $(\nabla x)'$: $x \wedge (\nabla x)' = \bot$. -/
@[grind =] theorem inf_inv_nabla_eq_bot (x : L) : x ⊓ inv (nabla x) = ⊥ := by
  have h := congrArg inv (inv_sup_nabla x)
  simpa only [inv_sup, InvolutionLattice.inv_inv, inv_top] using h

/-- In a three-valued Łukasiewicz algebra, $\nabla x \wedge (\nabla x)' = \bot$. -/
@[grind =] theorem nabla_inf_inv_nabla (x : L) : nabla x ⊓ inv (nabla x) = ⊥ := by
  apply le_bot_iff.mp
  calc
    nabla x ⊓ inv (nabla x) ≤ nabla x ⊓ nabla (inv (nabla x)) :=
      inf_le_inf_left (nabla x) (le_nabla (inv (nabla x)))
    _ = nabla (x ⊓ inv (nabla x)) := (nabla_inf x (inv (nabla x))).symm
    _ = ⊥ := by rw [inf_inv_nabla_eq_bot, nabla_bot]

/-- In a three-valued Łukasiewicz algebra, $\nabla x \vee (\nabla x)' = \top$. -/
@[grind =] theorem sup_inv_nabla (x : L) : nabla x ⊔ inv (nabla x) = ⊤ :=
  sup_inv_eq_top_iff_inf_inv_eq_bot.mpr (nabla_inf_inv_nabla x)

/-- For every $x \in L$, $(\nabla x)'$ is a Boolean complement of $\nabla x$. -/
theorem isCompl_nabla_inv (x : L) : IsCompl (nabla x) (inv (nabla x)) :=
  isCompl_inv_iff_inf_eq_bot.mpr (nabla_inf_inv_nabla x)

/-- Possibility is idempotent: $\nabla(\nabla x) = \nabla x$. -/
@[simp, grind =] theorem nabla_nabla (x : L) : nabla (nabla x) = nabla x := by
  apply le_antisymm _ (le_nabla (nabla x))
  have hdisj : Disjoint (nabla (nabla x)) (inv (nabla x)) := by
    rw [disjoint_iff, inf_comm, ← inf_inv_eq_inv_inf_nabla, nabla_inf_inv_nabla]
  exact hdisj.le_of_codisjoint (isCompl_nabla_inv x).codisjoint.symm

/-- Possibility distributes over binary joins: $\nabla(x \vee y) = \nabla x \vee \nabla y$. -/
@[simp, grind =] theorem nabla_sup (x y : L) : nabla (x ⊔ y) = nabla x ⊔ nabla y := by
  apply le_antisymm _ (sup_le (nabla_mono le_sup_left) (nabla_mono le_sup_right))
  have hbot : (x ⊔ y) ⊓ (inv (nabla x) ⊓ inv (nabla y)) = ⊥ := by
    rw [inf_sup_right, ← inf_assoc, inf_inv_nabla_eq_bot, bot_inf_eq, bot_sup_eq,
      inf_left_comm, inf_inv_nabla_eq_bot, inf_bot_eq]
  have hdisj : Disjoint (nabla (x ⊔ y)) (inv (nabla x) ⊓ inv (nabla y)) := by
    rw [disjoint_iff]
    apply le_bot_iff.mp
    calc
      nabla (x ⊔ y) ⊓ (inv (nabla x) ⊓ inv (nabla y))
        ≤ nabla (x ⊔ y) ⊓ nabla (inv (nabla x) ⊓ inv (nabla y)) :=
          inf_le_inf_left _ (le_nabla _)
      _ = nabla ((x ⊔ y) ⊓ (inv (nabla x) ⊓ inv (nabla y))) := (nabla_inf _ _).symm
      _ = ⊥ := by rw [hbot, nabla_bot]
  have hcodisj : Codisjoint (inv (nabla x) ⊓ inv (nabla y)) (nabla x ⊔ nabla y) := by
    rw [codisjoint_iff, sup_inf_right, sup_comm _ (nabla x ⊔ nabla y), sup_right_comm,
      sup_inv_nabla, top_sup_eq, sup_comm (inv (nabla y)), sup_assoc, sup_inv_nabla, sup_top_eq,
      top_inf_eq]
  exact hdisj.le_of_codisjoint hcodisj

/-- Every element bounds its necessity from above: $\Delta x \le x$. -/
theorem delta_le (x : L) : delta x ≤ x := by
  rw [delta_def]
  exact (inv_antitone (le_nabla (inv x))).trans_eq (InvolutionLattice.inv_inv x)

/-- The necessity operator $\Delta$ is monotone. -/
theorem delta_mono : Monotone (delta : L → L) :=
  fun _ _ h ↦ inv_antitone (nabla_mono (inv_antitone h))

@[gcongr] theorem delta_le_delta {x y : L} (h : x ≤ y) : delta x ≤ delta y := delta_mono h

/-- Necessity preserves the top element: $\Delta \top = \top$. -/
@[simp, grind =] theorem delta_top : delta (⊤ : L) = ⊤ := by
  rw [delta_def, inv_top, nabla_bot, inv_bot]

/-- Necessity preserves the bottom element: $\Delta \bot = \bot$. -/
@[simp, grind =] theorem delta_bot : delta (⊥ : L) = ⊥ := by
  rw [delta_def, inv_bot, nabla_top, inv_top]

/-- Necessity distributes over binary meets: $\Delta(x \wedge y) = \Delta x \wedge \Delta y$. -/
@[simp, grind =] theorem delta_inf (x y : L) : delta (x ⊓ y) = delta x ⊓ delta y := by
  rw [delta_def, inv_inf, nabla_sup, inv_sup, delta_def, delta_def]

/-- Necessity distributes over binary joins: $\Delta(x \vee y) = \Delta x \vee \Delta y$. -/
@[simp, grind =] theorem delta_sup (x y : L) : delta (x ⊔ y) = delta x ⊔ delta y := by
  rw [delta_def, inv_sup, nabla_inf, inv_inf, delta_def, delta_def]

/-- Necessity is idempotent: $\Delta(\Delta x) = \Delta x$. -/
@[simp, grind =] theorem delta_delta (x : L) : delta (delta x) = delta x := by
  rw [delta_def, delta_def, InvolutionLattice.inv_inv, nabla_nabla]

/-- Involution intertwines necessity and possibility: $(\Delta x)' = \nabla(x')$. -/
@[simp, grind =] theorem inv_delta (x : L) : inv (delta x) = nabla (inv x) := by
  rw [delta_def, InvolutionLattice.inv_inv]

/-- Involution intertwines possibility and necessity: $(\nabla x)' = \Delta(x')$. -/
@[simp, grind =] theorem inv_nabla (x : L) : inv (nabla x) = delta (inv x) := by
  rw [delta_def, InvolutionLattice.inv_inv]

@[simp, grind =] theorem inf_delta_inv_eq_bot (x : L) : x ⊓ delta (inv x) = ⊥ := by
  rw [← inv_nabla]; exact inf_inv_nabla_eq_bot x

@[simp, grind =] theorem nabla_inf_delta_inv (x : L) : nabla x ⊓ delta (inv x) = ⊥ := by
  rw [← inv_nabla]; exact nabla_inf_inv_nabla x

@[simp, grind =] theorem nabla_sup_delta_inv (x : L) : nabla x ⊔ delta (inv x) = ⊤ := by
  rw [← inv_nabla]; exact sup_inv_nabla x

/-- For every $x \in L$, $(\Delta x)'$ is a Boolean complement of $\Delta x$. -/
theorem isCompl_delta_inv (x : L) : IsCompl (delta x) (inv (delta x)) := by
  rw [inv_delta]; exact (isCompl_nabla_inv (inv x)).symm

/-- In a three-valued Łukasiewicz algebra, $\Delta x \wedge (\Delta x)' = \bot$. -/
@[grind =] theorem delta_inf_inv_delta (x : L) : delta x ⊓ inv (delta x) = ⊥ :=
  (isCompl_delta_inv x).inf_eq_bot

/-- In a three-valued Łukasiewicz algebra, $\Delta x \vee (\Delta x)' = \top$. -/
@[grind =] theorem delta_sup_inv_delta (x : L) : delta x ⊔ inv (delta x) = ⊤ :=
  (isCompl_delta_inv x).sup_eq_top

@[simp, grind =] theorem delta_inf_nabla_inv (x : L) : delta x ⊓ nabla (inv x) = ⊥ := by
  rw [← inv_delta]; exact delta_inf_inv_delta x

@[simp, grind =] theorem delta_sup_nabla_inv (x : L) : delta x ⊔ nabla (inv x) = ⊤ := by
  rw [← inv_delta]; exact delta_sup_inv_delta x

/-- Applying $\nabla$ after $\Delta$ leaves $\Delta x$ fixed: $\nabla(\Delta x) = \Delta x$. -/
@[simp, grind =] theorem nabla_delta (x : L) : nabla (delta x) = delta x := by
  apply le_antisymm _ (le_nabla (delta x))
  have hdisj : Disjoint (nabla (delta x)) (inv (delta x)) := by
    rw [disjoint_iff, inf_comm, ← inf_inv_eq_inv_inf_nabla]; exact delta_inf_inv_delta x
  exact hdisj.le_of_codisjoint (isCompl_delta_inv x).codisjoint.symm

/-- Applying $\Delta$ after $\nabla$ leaves $\nabla x$ fixed: $\Delta(\nabla x) = \nabla x$. -/
@[simp, grind =] theorem delta_nabla (x : L) : delta (nabla x) = nabla x := by
  apply InvolutionLattice.inv_inj.mp; rw [inv_delta, inv_nabla, nabla_delta]

/-- Necessity is always below possibility: $\Delta x \le \nabla x$. -/
theorem delta_le_nabla (x : L) : delta x ≤ nabla x := (delta_le x).trans (le_nabla x)

end CoreCalculus

section MoisilDetermination

variable {L : Type*} [ThreeValuedLukasiewiczAlgebra L]

/-- **Moisil's determination principle** (order form): if $\nabla x \le \nabla y$ and
$\Delta x \le \Delta y$, then $x \le y$. -/
theorem le_of_nabla_le_of_delta_le {x y : L}
    (hnabla : nabla x ≤ nabla y) (hdelta : delta x ≤ delta y) : x ≤ y := by
  have hxy : x ⊓ inv y ≤ y := by
    calc
      x ⊓ inv y ≤ nabla x ⊓ inv y := inf_le_inf_right (inv y) (le_nabla x)
      _ ≤ nabla y ⊓ inv y := inf_le_inf_right (inv y) hnabla
      _ = y ⊓ inv y := by rw [inf_comm, ← inf_inv_eq_inv_inf_nabla]
      _ ≤ y := inf_le_left
  have hnablaInv : nabla (inv y) ≤ nabla (inv x) := by
    rw [← inv_delta, ← inv_delta]
    exact inv_antitone hdelta
  have hswap : x ⊓ nabla (inv x) = inv x ⊓ nabla x := by
    calc
      x ⊓ nabla (inv x) = inv (inv x) ⊓ nabla (inv x) := by rw [InvolutionLattice.inv_inv]
      _ = inv x ⊓ inv (inv x) := (inf_inv_eq_inv_inf_nabla (inv x)).symm
      _ = x ⊓ inv x := by rw [InvolutionLattice.inv_inv, inf_comm]
      _ = inv x ⊓ nabla x := inf_inv_eq_inv_inf_nabla x
  have hxInvY : x ⊓ nabla (inv y) ≤ y := by
    have h₁ : x ⊓ nabla (inv y) ≤ inv x ⊓ nabla x :=
      (inf_le_inf_left x hnablaInv).trans_eq hswap
    have h₂ : x ⊓ nabla (inv y) ≤ inv x ⊓ nabla (x ⊓ inv y) := by
      rw [nabla_inf, ← inf_assoc]
      exact le_inf h₁ inf_le_right
    calc
      x ⊓ nabla (inv y) ≤ inv (x ⊓ inv y) ⊓ nabla (x ⊓ inv y) :=
        h₂.trans (inf_le_inf_right _ (inv_antitone inf_le_left))
      _ = (x ⊓ inv y) ⊓ inv (x ⊓ inv y) := (inf_inv_eq_inv_inf_nabla (x ⊓ inv y)).symm
      _ ≤ y := inf_le_left.trans hxy
  calc
    x = x ⊓ (delta y ⊔ nabla (inv y)) := by rw [delta_sup_nabla_inv, inf_top_eq]
    _ = (x ⊓ delta y) ⊔ (x ⊓ nabla (inv y)) := inf_sup_left x (delta y) (nabla (inv y))
    _ ≤ delta y ⊔ y := sup_le_sup inf_le_right hxInvY
    _ = y := sup_eq_right.mpr (delta_le y)

/-- Order characterization via Moisil's determination principle:
$x \le y \iff \nabla x \le \nabla y \wedge \Delta x \le \Delta y$. -/
theorem le_iff_nabla_le_and_delta_le {x y : L} :
    x ≤ y ↔ nabla x ≤ nabla y ∧ delta x ≤ delta y :=
  ⟨fun h ↦ ⟨nabla_mono h, delta_mono h⟩, fun ⟨h₁, h₂⟩ ↦ le_of_nabla_le_of_delta_le h₁ h₂⟩

/-- **Moisil's determination principle** (equality form): if $\nabla x = \nabla y$ and
$\Delta x = \Delta y$, then $x = y$. -/
theorem eq_of_nabla_eq_of_delta_eq {x y : L}
    (hnabla : nabla x = nabla y) (hdelta : delta x = delta y) : x = y :=
  le_antisymm
    (le_of_nabla_le_of_delta_le hnabla.le hdelta.le)
    (le_of_nabla_le_of_delta_le hnabla.ge hdelta.ge)

/-- Equality characterization via Moisil's determination principle:
$x = y \iff \nabla x = \nabla y \wedge \Delta x = \Delta y$. -/
theorem eq_iff_nabla_eq_and_delta_eq {x y : L} :
    x = y ↔ nabla x = nabla y ∧ delta x = delta y :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ eq_of_nabla_eq_of_delta_eq h₁ h₂⟩

variable (L) in
/-- Every three-valued Łukasiewicz algebra satisfies Kleene regularity
($a \wedge a' \le b \vee b'$). -/
theorem isKleeneRegular : InvolutionLattice.IsKleeneRegular L := by
  rw [isKleeneRegular_iff]
  intro a b
  have htop : ∀ z : L, nabla (inv z) ⊔ nabla z = ⊤ := fun z ↦
    eq_top_iff.mpr ((inv_sup_nabla z).ge.trans (sup_le_sup_right (le_nabla (inv z)) (nabla z)))
  apply le_of_nabla_le_of_delta_le
  · rw [nabla_sup, sup_comm, htop]; exact le_top
  · rw [delta_def, inv_inf, InvolutionLattice.inv_inv, nabla_sup, htop, inv_top]; exact bot_le

variable (L) in
/-- Every three-valued Łukasiewicz algebra can be viewed as a `KleeneLattice`. -/
@[instance_reducible]
def toKleeneLattice : KleeneLattice L where
  kleene_cond := isKleeneRegular L

end MoisilDetermination

section InvariantBooleanAlgebra

/-- The set of $\nabla$-invariant elements $\{x \in L \mid \nabla x = x\}$. -/
def nablaFixedSet (L : Type*) [ThreeValuedLukasiewiczAlgebra L] : Set L := {x : L | nabla x = x}

theorem nablaFixedSet_def (L : Type*) [ThreeValuedLukasiewiczAlgebra L] :
    nablaFixedSet L = {x : L | nabla x = x} := rfl

@[simp, grind =] theorem mem_nablaFixedSet_iff {L : Type*} [ThreeValuedLukasiewiczAlgebra L]
    {x : L} : x ∈ nablaFixedSet L ↔ nabla x = x := Iff.rfl

/-- An element of a three-valued Łukasiewicz algebra is $\nabla$-invariant if and only if it is
complemented in the underlying bounded lattice. -/
theorem mem_nablaFixedSet_iff_isCompl {L : Type*} [ThreeValuedLukasiewiczAlgebra L] {x : L} :
    x ∈ nablaFixedSet L ↔ ∃ y : L, IsCompl x y := by
  rw [mem_nablaFixedSet_iff]
  constructor
  · intro hx
    refine ⟨inv x, ?_⟩
    simpa only [hx] using isCompl_nabla_inv x
  · rintro ⟨y, hy⟩
    apply le_antisymm _ (le_nabla x)
    have hdisj : Disjoint (nabla x) y := by
      rw [disjoint_iff]
      apply le_bot_iff.mp
      calc
        nabla x ⊓ y ≤ nabla x ⊓ nabla y := inf_le_inf_left _ (le_nabla y)
        _ = nabla (x ⊓ y) := (nabla_inf x y).symm
        _ = ⊥ := by rw [hy.inf_eq_bot, nabla_bot]
    exact hdisj.le_of_codisjoint hy.codisjoint.symm

/-- The set of $\nabla$-invariant elements coincides with the range of $\nabla$. -/
theorem nablaFixedSet_eq_range_nabla (L : Type*) [ThreeValuedLukasiewiczAlgebra L] :
    nablaFixedSet L = Set.range (nabla : L → L) := by
  ext x; rw [mem_nablaFixedSet_iff, Set.mem_range]
  exact ⟨fun hx ↦ ⟨x, hx⟩, fun ⟨z, hz⟩ ↦ by rw [← hz, nabla_nabla]⟩

/-- The set of $\nabla$-invariant elements coincides with the range of $\Delta$. -/
theorem nablaFixedSet_eq_range_delta (L : Type*) [ThreeValuedLukasiewiczAlgebra L] :
    nablaFixedSet L = Set.range (delta : L → L) := by
  ext x; rw [mem_nablaFixedSet_iff, Set.mem_range]
  exact ⟨fun hx ↦ ⟨x, by rw [← hx, delta_nabla, hx]⟩, fun ⟨z, hz⟩ ↦ by rw [← hz, nabla_delta]⟩

/-- The subtype of $\nabla$-invariant (equivalently, complemented) elements of $L$. -/
def NablaInvariant (L : Type*) [ThreeValuedLukasiewiczAlgebra L] : Type _ := {x : L // nabla x = x}

namespace NablaInvariant

variable {L : Type*} [ThreeValuedLukasiewiczAlgebra L]

/-- Underlying element in $L$ of a $\nabla$-invariant element. -/
@[coe] def val (x : NablaInvariant L) : L := Subtype.val x

theorem val_def (x : NablaInvariant L) : val x = Subtype.val x := rfl

/-- Coercion from `NablaInvariant L` to `L`. -/
instance instCoeOut : CoeOut (NablaInvariant L) L := ⟨val⟩

/-- The coercion `NablaInvariant.val` is injective. -/
theorem val_injective : Function.Injective (val (L := L)) := Subtype.coe_injective

/-- Extensionality for `NablaInvariant L`. -/
@[ext] theorem ext {x y : NablaInvariant L} (h : (x : L) = y) : x = y := val_injective h

@[simp, norm_cast] theorem val_inj {x y : NablaInvariant L} : (x : L) = y ↔ x = y :=
  val_injective.eq_iff

/-- Partial order on `NablaInvariant L` inherited from `L`. -/
instance instPartialOrder : PartialOrder (NablaInvariant L) := PartialOrder.lift val val_injective

@[simp, norm_cast] theorem val_le_val {x y : NablaInvariant L} : (x : L) ≤ y ↔ x ≤ y := Iff.rfl

@[simp, norm_cast] theorem val_lt_val {x y : NablaInvariant L} : (x : L) < y ↔ x < y := Iff.rfl

/-- Default element `⊥` of `NablaInvariant L`. -/
instance instInhabited : Inhabited (NablaInvariant L) := ⟨⟨⊥, nabla_bot⟩⟩

/-- The $\nabla$-invariant elements of a three-valued Łukasiewicz algebra form a Boolean algebra
with complementation given by $x \mapsto x'$. -/
instance instBooleanAlgebra : BooleanAlgebra (NablaInvariant L) :=
  { instPartialOrder with
    top := ⟨⊤, nabla_top⟩
    bot := ⟨⊥, nabla_bot⟩
    sup x y := ⟨Subtype.val x ⊔ Subtype.val y, by rw [nabla_sup, x.property, y.property]⟩
    inf x y := ⟨Subtype.val x ⊓ Subtype.val y, by rw [nabla_inf, x.property, y.property]⟩
    compl x := ⟨inv (Subtype.val x), by rw [← inv_delta, ← x.property, delta_nabla, x.property]⟩
    sdiff x y := ⟨Subtype.val x ⊓ inv (Subtype.val y), by
      rw [nabla_inf, x.property, ← inv_delta, ← y.property, delta_nabla, y.property]⟩
    himp x y := ⟨inv (Subtype.val x) ⊔ Subtype.val y, by
      rw [nabla_sup, ← inv_delta, ← x.property, delta_nabla, x.property, y.property]⟩
    le_sup_left _ _ := le_sup_left
    le_sup_right _ _ := le_sup_right
    sup_le _ _ _ := sup_le
    inf_le_left _ _ := inf_le_left
    inf_le_right _ _ := inf_le_right
    le_inf _ _ _ := le_inf
    le_sup_inf x y z := le_sup_inf (x := Subtype.val x) (y := Subtype.val y) (z := Subtype.val z)
    le_top x := le_top (a := Subtype.val x)
    bot_le x := bot_le (a := Subtype.val x)
    inf_compl_le_bot x := by
      change Subtype.val x ⊓ inv (Subtype.val x) ≤ ⊥
      rw [← x.property, nabla_inf_inv_nabla]
    top_le_sup_compl x := by
      change ⊤ ≤ Subtype.val x ⊔ inv (Subtype.val x)
      rw [← x.property, sup_inv_nabla]
    sdiff_eq _ _ := rfl
    himp_eq x y := ext (sup_comm (inv (Subtype.val x)) (Subtype.val y)) }

@[simp, norm_cast] theorem val_top : ((⊤ : NablaInvariant L) : L) = ⊤ := rfl

@[simp, norm_cast] theorem val_bot : ((⊥ : NablaInvariant L) : L) = ⊥ := rfl

@[simp, norm_cast] theorem val_sup (x y : NablaInvariant L) :
    ((x ⊔ y : NablaInvariant L) : L) = (x : L) ⊔ y := rfl

@[simp, norm_cast] theorem val_inf (x y : NablaInvariant L) :
    ((x ⊓ y : NablaInvariant L) : L) = (x : L) ⊓ y := rfl

@[simp, norm_cast] theorem val_compl (x : NablaInvariant L) :
    ((xᶜ : NablaInvariant L) : L) = inv (x : L) := rfl

@[simp, norm_cast] theorem val_sdiff (x y : NablaInvariant L) :
    ((x \ y : NablaInvariant L) : L) = (x : L) ⊓ inv (y : L) := rfl

@[simp, norm_cast] theorem val_himp (x y : NablaInvariant L) :
    ((x ⇨ y : NablaInvariant L) : L) = inv (x : L) ⊔ (y : L) := rfl

end NablaInvariant

variable {L : Type*} [ThreeValuedLukasiewiczAlgebra L]

/-- Canonical projection $x \mapsto \nabla x$ into `NablaInvariant L`. -/
def nablaToInvariant (x : L) : NablaInvariant L := ⟨nabla x, nabla_nabla x⟩

theorem nablaToInvariant_def (x : L) : nablaToInvariant x = ⟨nabla x, nabla_nabla x⟩ := rfl

@[simp, norm_cast] theorem val_nablaToInvariant (x : L) :
    (nablaToInvariant x : L) = nabla x := rfl

/-- Canonical projection $x \mapsto \Delta x$ into `NablaInvariant L`. -/
def deltaToInvariant (x : L) : NablaInvariant L := ⟨delta x, nabla_delta x⟩

theorem deltaToInvariant_def (x : L) : deltaToInvariant x = ⟨delta x, nabla_delta x⟩ := rfl

@[simp, norm_cast] theorem val_deltaToInvariant (x : L) :
    (deltaToInvariant x : L) = delta x := rfl

end InvariantBooleanAlgebra

section HeytingAndStone

variable {L : Type*} [ThreeValuedLukasiewiczAlgebra L]

/-- Explicit Heyting implication on a three-valued Łukasiewicz algebra:
$x \Rightarrow y := (\nabla x)' \vee y \vee (\nabla(x') \wedge \nabla y)$. -/
def lukasiewiczHImp (x y : L) : L := inv (nabla x) ⊔ y ⊔ (nabla (inv x) ⊓ nabla y)

theorem lukasiewiczHImp_def (x y : L) :
    lukasiewiczHImp x y = inv (nabla x) ⊔ y ⊔ (nabla (inv x) ⊓ nabla y) := rfl

/-- Adjunction characterizing `lukasiewiczHImp`: $z \le (x \Rightarrow y) \iff z \wedge x \le y$.
-/
theorem le_lukasiewiczHImp_iff (z x y : L) : z ≤ lukasiewiczHImp x y ↔ z ⊓ x ≤ y := by
  have hnablaH : nabla (lukasiewiczHImp x y) = inv (nabla x) ⊔ nabla y := by
    rw [lukasiewiczHImp_def, nabla_sup, nabla_sup, nabla_inf, inv_nabla, nabla_delta,
      ← inv_nabla, nabla_nabla, nabla_nabla, sup_assoc]
    exact congrArg (inv (nabla x) ⊔ ·) (sup_of_le_left inf_le_right)
  have hdeltaH :
      delta (lukasiewiczHImp x y) = inv (nabla x) ⊔ delta y ⊔ (nabla (inv x) ⊓ nabla y) := by
    rw [lukasiewiczHImp_def, delta_sup, delta_sup, delta_inf, inv_nabla, delta_delta,
      ← inv_nabla, delta_nabla, delta_nabla]
  have hdeltaLe : delta (lukasiewiczHImp x y) ≤ nabla (inv x) ⊔ delta y := by
    rw [hdeltaH]
    refine sup_le (sup_le ?_ le_sup_right) (inf_le_left.trans le_sup_left)
    rw [inv_nabla]; exact (delta_le_nabla (inv x)).trans le_sup_left
  have hmeetLe : (inv (nabla x) ⊔ nabla y) ⊓ (nabla (inv x) ⊔ delta y) ≤
      delta (lukasiewiczHImp x y) := by
    rw [hdeltaH, inf_sup_right, inf_sup_left, inf_sup_left]
    refine sup_le (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
      (inf_le_right.trans (le_sup_right.trans le_sup_left)))
      (sup_le (by rw [inf_comm]; exact le_sup_right)
        (inf_le_right.trans (le_sup_right.trans le_sup_left)))
  rw [le_iff_nabla_le_and_delta_le (x := z) (y := lukasiewiczHImp x y),
    le_iff_nabla_le_and_delta_le (x := z ⊓ x) (y := y), nabla_inf, delta_inf, hnablaH]
  constructor
  · rintro ⟨hn, hd⟩
    refine ⟨?_, ?_⟩
    · calc
        nabla z ⊓ nabla x ≤ (inv (nabla x) ⊔ nabla y) ⊓ nabla x := inf_le_inf_right _ hn
        _ = (inv (nabla x) ⊓ nabla x) ⊔ (nabla y ⊓ nabla x) := inf_sup_right _ _ _
        _ = nabla y ⊓ nabla x := by rw [inf_comm (inv (nabla x)), nabla_inf_inv_nabla, bot_sup_eq]
        _ ≤ nabla y := inf_le_left
    · calc
        delta z ⊓ delta x ≤ (nabla (inv x) ⊔ delta y) ⊓ delta x :=
          inf_le_inf_right _ (hd.trans hdeltaLe)
        _ = (nabla (inv x) ⊓ delta x) ⊔ (delta y ⊓ delta x) := inf_sup_right _ _ _
        _ = delta y ⊓ delta x := by rw [inf_comm (nabla (inv x)), delta_inf_nabla_inv, bot_sup_eq]
        _ ≤ delta y := inf_le_left
  · rintro ⟨hn, hd⟩
    have hn' : nabla z ≤ inv (nabla x) ⊔ nabla y := by
      calc
        nabla z = nabla z ⊓ (inv (nabla x) ⊔ nabla x) := by
          rw [sup_comm, sup_inv_nabla, inf_top_eq]
        _ = (nabla z ⊓ inv (nabla x)) ⊔ (nabla z ⊓ nabla x) := inf_sup_left _ _ _
        _ ≤ inv (nabla x) ⊔ nabla y := sup_le_sup inf_le_right hn
    have hd' : delta z ≤ nabla (inv x) ⊔ delta y := by
      calc
        delta z = delta z ⊓ (nabla (inv x) ⊔ delta x) := by
          rw [sup_comm, delta_sup_nabla_inv, inf_top_eq]
        _ = (delta z ⊓ nabla (inv x)) ⊔ (delta z ⊓ delta x) := inf_sup_left _ _ _
        _ ≤ nabla (inv x) ⊔ delta y := sup_le_sup inf_le_right hd
    exact ⟨hn', (le_inf (delta_le_nabla z) hd').trans
      ((inf_le_inf_right _ hn').trans hmeetLe)⟩

variable (L) in
/-- Every three-valued Łukasiewicz algebra carries a canonical `HeytingAlgebra` structure with
implication `lukasiewiczHImp` and pseudocomplement `x ↦ (∇ x)'`. -/
@[instance_reducible]
def toHeytingAlgebra : HeytingAlgebra L where
  himp := lukasiewiczHImp
  compl x := inv (nabla x)
  le_himp_iff := le_lukasiewiczHImp_iff
  himp_bot x := by rw [lukasiewiczHImp_def, nabla_bot, inf_bot_eq, sup_bot_eq, sup_bot_eq]

/-- **Stone identity**: $(\nabla x)' \vee (\nabla ((\nabla x)'))' = \top$. -/
theorem stone_identity (x : L) : inv (nabla x) ⊔ inv (nabla (inv (nabla x))) = ⊤ := by
  rw [inv_nabla, nabla_delta, inv_delta, InvolutionLattice.inv_inv, sup_comm]
  exact nabla_sup_delta_inv x

/-- The dual pseudocomplement $x^+ := (\Delta x)' = \nabla(x')$. -/
def dualPseudocompl (x : L) : L := inv (delta x)

theorem dualPseudocompl_def (x : L) : dualPseudocompl x = inv (delta x) := rfl

/-- Characterization of the dual pseudocomplement: $x \vee y = \top \iff x^+ \le y$. -/
theorem sup_eq_top_iff_dualPseudocompl_le (x y : L) : x ⊔ y = ⊤ ↔ dualPseudocompl x ≤ y := by
  rw [dualPseudocompl_def]
  constructor
  · intro hsup
    have hdisj : Disjoint (inv (delta x)) (delta x) := by
      rw [disjoint_iff, inf_comm]; exact delta_inf_inv_delta x
    have hcodisj : Codisjoint (delta x) (delta y) := by
      rw [codisjoint_iff, ← delta_sup, hsup, delta_top]
    exact (hdisj.le_of_codisjoint hcodisj).trans (delta_le y)
  · intro hle
    have htop : x ⊔ inv (delta x) = ⊤ := by
      rw [inv_delta]
      calc
        x ⊔ nabla (inv x) = inv (inv x) ⊔ nabla (inv x) := by rw [InvolutionLattice.inv_inv]
        _ = ⊤ := inv_sup_nabla (inv x)
    exact eq_top_iff.mpr (htop.ge.trans (sup_le_sup_left hle x))

/-- **Dual Stone identity**: $x^+ \wedge x^{++} = \bot$. -/
theorem dualPseudocompl_inf_dualPseudocompl_dualPseudocompl (x : L) :
    dualPseudocompl x ⊓ dualPseudocompl (dualPseudocompl x) = ⊥ := by
  rw [dualPseudocompl_def, dualPseudocompl_def, inv_delta, delta_nabla]
  exact nabla_inf_inv_nabla (inv x)

/-- **Regular double Stone determination**: if $(\nabla x)' = (\nabla y)'$ and $x^+ = y^+$, then
$x = y$. -/
theorem eq_of_inv_nabla_eq_of_dualPseudocompl_eq {x y : L}
    (h1 : inv (nabla x) = inv (nabla y)) (h2 : dualPseudocompl x = dualPseudocompl y) : x = y := by
  rw [dualPseudocompl_def, dualPseudocompl_def] at h2
  exact eq_of_nabla_eq_of_delta_eq
    (InvolutionLattice.inv_inj.mp h1) (InvolutionLattice.inv_inj.mp h2)

end HeytingAndStone

section Centers

variable {L : Type*} [ThreeValuedLukasiewiczAlgebra L]

/-- A **center** of a three-valued Łukasiewicz algebra is a fixed point $c' = c$. -/
def IsCenter (c : L) : Prop := inv c = c

@[simp, grind =] theorem isCenter_iff {c : L} : IsCenter c ↔ inv c = c := Iff.rfl

/-- Every center satisfies $\nabla c = \top$. -/
theorem IsCenter.nabla_eq_top {c : L} (hc : IsCenter c) : nabla c = ⊤ := by
  have h : c ⊔ nabla c = ⊤ := by
    calc
      c ⊔ nabla c = inv c ⊔ nabla c := by rw [isCenter_iff.mp hc]
      _ = ⊤ := inv_sup_nabla c
  rwa [sup_eq_right.mpr (le_nabla c)] at h

/-- Every center satisfies $\Delta c = \bot$. -/
theorem IsCenter.delta_eq_bot {c : L} (hc : IsCenter c) : delta c = ⊥ := by
  rw [delta_def, isCenter_iff.mp hc, hc.nabla_eq_top, inv_top]

/-- A three-valued Łukasiewicz algebra has at most one center. -/
theorem IsCenter.unique {c₁ c₂ : L} (hc₁ : IsCenter c₁) (hc₂ : IsCenter c₂) : c₁ = c₂ :=
  eq_of_nabla_eq_of_delta_eq
    (hc₁.nabla_eq_top.trans hc₂.nabla_eq_top.symm)
    (hc₁.delta_eq_bot.trans hc₂.delta_eq_bot.symm)

/-- **Post representation of order 3**: $x = (\Delta x \vee c) \wedge \nabla x$. -/
theorem IsCenter.eq_delta_sup_center_inf_nabla {c : L} (hc : IsCenter c) (x : L) :
    x = (delta x ⊔ c) ⊓ nabla x := by
  apply eq_of_nabla_eq_of_delta_eq
  · rw [nabla_inf, nabla_sup, nabla_delta, hc.nabla_eq_top, sup_top_eq, top_inf_eq, nabla_nabla]
  · rw [delta_inf, delta_sup, delta_delta, hc.delta_eq_bot, sup_bot_eq, delta_nabla,
      inf_eq_left.mpr (delta_le_nabla x)]

end Centers

end ThreeValuedLukasiewiczAlgebra

section CenteredAlgebras

/-- A **centered three-valued Łukasiewicz algebra** (or **Post algebra of order 3**) is a
three-valued Łukasiewicz algebra with a distinguished center $c$ satisfying $c' = c$. -/
class CenteredThreeValuedLukasiewiczAlgebra (L : Type*)
    extends ThreeValuedLukasiewiczAlgebra L where
  /-- The unique center element $c$ with $c' = c$. -/
  center : L
  /-- The defining fixed-point property $c' = c$ of the center. -/
  inv_center : InvolutionLattice.inv center = center

namespace CenteredThreeValuedLukasiewiczAlgebra

variable {L : Type*} [CenteredThreeValuedLukasiewiczAlgebra L]

/-- The distinguished center satisfies `ThreeValuedLukasiewiczAlgebra.IsCenter`. -/
theorem isCenter_center : ThreeValuedLukasiewiczAlgebra.IsCenter (center : L) := inv_center

/-- Uniqueness of the center in a `CenteredThreeValuedLukasiewiczAlgebra`. -/
theorem center_unique {c : L} (hc : ThreeValuedLukasiewiczAlgebra.IsCenter c) :
    c = (center : L) := hc.unique isCenter_center

/-- **Post representation of order 3**: $x = (\Delta x \vee c) \wedge \nabla x$. -/
theorem eq_delta_sup_center_inf_nabla (x : L) :
    x = (ThreeValuedLukasiewiczAlgebra.delta x ⊔ (center : L)) ⊓
      ThreeValuedLukasiewiczAlgebra.nabla x :=
  isCenter_center.eq_delta_sup_center_inf_nabla x

end CenteredThreeValuedLukasiewiczAlgebra

end CenteredAlgebras

section HomomorphismsAndIsomorphisms

/-- A homomorphism of three-valued Łukasiewicz algebras is a bounded lattice homomorphism
preserving the involution $(\cdot)'$ and possibility $\nabla$. -/
structure LukasiewiczThreeHom (A B : Type*) [ThreeValuedLukasiewiczAlgebra A]
    [ThreeValuedLukasiewiczAlgebra B] extends BoundedLatticeHom A B where
  /-- A 3-valued Łukasiewicz homomorphism preserves the involution $(\cdot)'$. -/
  map_inv' : ∀ a : A, toFun (InvolutionLattice.inv a) = InvolutionLattice.inv (toFun a)
  /-- A 3-valued Łukasiewicz homomorphism preserves the possibility operator $\nabla$. -/
  map_nabla' : ∀ a : A,
    toFun (ThreeValuedLukasiewiczAlgebra.nabla a) = ThreeValuedLukasiewiczAlgebra.nabla (toFun a)

namespace LukasiewiczThreeHom

variable {A B C D : Type*}
  [ThreeValuedLukasiewiczAlgebra A] [ThreeValuedLukasiewiczAlgebra B]
  [ThreeValuedLukasiewiczAlgebra C] [ThreeValuedLukasiewiczAlgebra D]

/-- `FunLike` instance for `LukasiewiczThreeHom`. -/
instance instFunLike : FunLike (LukasiewiczThreeHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `BoundedLatticeHomClass` instance for `LukasiewiczThreeHom`. -/
instance instBoundedLatticeHomClass : BoundedLatticeHomClass (LukasiewiczThreeHom A B) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'

@[ext] theorem ext {f g : LukasiewiczThreeHom A B} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

theorem coe_toBoundedLatticeHom (f : LukasiewiczThreeHom A B) : ⇑f.toBoundedLatticeHom = f := rfl

theorem toBoundedLatticeHom_apply (f : LukasiewiczThreeHom A B) (a : A) :
    f.toBoundedLatticeHom a = f a := rfl

@[simp, grind =] theorem map_inv (f : LukasiewiczThreeHom A B) (a : A) :
    f (InvolutionLattice.inv a) = InvolutionLattice.inv (f a) := f.map_inv' a

@[simp, grind =] theorem map_nabla (f : LukasiewiczThreeHom A B) (a : A) :
    f (ThreeValuedLukasiewiczAlgebra.nabla a) = ThreeValuedLukasiewiczAlgebra.nabla (f a) :=
  f.map_nabla' a

@[simp, grind =] theorem map_delta (f : LukasiewiczThreeHom A B) (a : A) :
    f (ThreeValuedLukasiewiczAlgebra.delta a) = ThreeValuedLukasiewiczAlgebra.delta (f a) := by
  rw [ThreeValuedLukasiewiczAlgebra.delta_def, map_inv, map_nabla, map_inv,
    ThreeValuedLukasiewiczAlgebra.delta_def]

variable (A) in
/-- Identity homomorphism on a three-valued Łukasiewicz algebra. -/
protected def id : LukasiewiczThreeHom A A where
  toBoundedLatticeHom := BoundedLatticeHom.id A
  map_inv' _ := rfl
  map_nabla' _ := rfl

/-- Default inhabitant `LukasiewiczThreeHom.id A`. -/
instance instInhabited : Inhabited (LukasiewiczThreeHom A A) := ⟨LukasiewiczThreeHom.id A⟩

/-- Composition of 3-valued Łukasiewicz algebra homomorphisms. -/
def comp (g : LukasiewiczThreeHom B C) (f : LukasiewiczThreeHom A B) :
    LukasiewiczThreeHom A C where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_inv' a := by
    change g (f (InvolutionLattice.inv a)) = InvolutionLattice.inv (g (f a))
    rw [f.map_inv, g.map_inv]
  map_nabla' a := by
    change g (f (ThreeValuedLukasiewiczAlgebra.nabla a)) =
      ThreeValuedLukasiewiczAlgebra.nabla (g (f a))
    rw [f.map_nabla, g.map_nabla]

@[simp] theorem coe_id : ⇑(LukasiewiczThreeHom.id A) = id := rfl

@[simp] theorem id_apply (a : A) : LukasiewiczThreeHom.id A a = a := rfl

@[simp] theorem coe_comp (g : LukasiewiczThreeHom B C) (f : LukasiewiczThreeHom A B) :
    ⇑(g.comp f) = g ∘ f := rfl

@[simp] theorem comp_apply (g : LukasiewiczThreeHom B C) (f : LukasiewiczThreeHom A B) (a : A) :
    (g.comp f) a = g (f a) := rfl

@[simp] theorem comp_assoc (h : LukasiewiczThreeHom C D) (g : LukasiewiczThreeHom B C)
    (f : LukasiewiczThreeHom A B) : (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] theorem comp_id (f : LukasiewiczThreeHom A B) :
    f.comp (LukasiewiczThreeHom.id A) = f := ext fun _ ↦ rfl

@[simp] theorem id_comp (f : LukasiewiczThreeHom A B) :
    (LukasiewiczThreeHom.id B).comp f = f := ext fun _ ↦ rfl

end LukasiewiczThreeHom

/-- An isomorphism of three-valued Łukasiewicz algebras is an order isomorphism preserving the
involution $(\cdot)'$ and possibility $\nabla$. -/
structure LukasiewiczThreeEquiv (A B : Type*) [ThreeValuedLukasiewiczAlgebra A]
    [ThreeValuedLukasiewiczAlgebra B] extends A ≃o B where
  /-- A 3-valued Łukasiewicz isomorphism preserves the involution $(\cdot)'$. -/
  map_inv' : ∀ a : A, toFun (InvolutionLattice.inv a) = InvolutionLattice.inv (toFun a)
  /-- A 3-valued Łukasiewicz isomorphism preserves the possibility operator $\nabla$. -/
  map_nabla' : ∀ a : A,
    toFun (ThreeValuedLukasiewiczAlgebra.nabla a) = ThreeValuedLukasiewiczAlgebra.nabla (toFun a)

namespace LukasiewiczThreeEquiv

variable {A B C : Type*}
  [ThreeValuedLukasiewiczAlgebra A] [ThreeValuedLukasiewiczAlgebra B]
  [ThreeValuedLukasiewiczAlgebra C]

/-- `EquivLike` instance for `LukasiewiczThreeEquiv`. -/
instance instEquivLike : EquivLike (LukasiewiczThreeEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact DFunLike.ext' h₁

/-- `OrderIsoClass` instance for `LukasiewiczThreeEquiv`. -/
instance instOrderIsoClass : OrderIsoClass (LukasiewiczThreeEquiv A B) A B where
  map_le_map_iff e := e.map_rel_iff'

@[ext] theorem ext {e₁ e₂ : LukasiewiczThreeEquiv A B} (h : ∀ a : A, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

theorem coe_toRelIso (e : LukasiewiczThreeEquiv A B) : ⇑e.toRelIso = e := rfl

theorem toRelIso_apply (e : LukasiewiczThreeEquiv A B) (a : A) : e.toRelIso a = e a := rfl

@[simp, grind =] theorem map_inv (e : LukasiewiczThreeEquiv A B) (a : A) :
    e (InvolutionLattice.inv a) = InvolutionLattice.inv (e a) := e.map_inv' a

@[simp, grind =] theorem map_nabla (e : LukasiewiczThreeEquiv A B) (a : A) :
    e (ThreeValuedLukasiewiczAlgebra.nabla a) = ThreeValuedLukasiewiczAlgebra.nabla (e a) :=
  e.map_nabla' a

@[simp, grind =] theorem map_delta (e : LukasiewiczThreeEquiv A B) (a : A) :
    e (ThreeValuedLukasiewiczAlgebra.delta a) = ThreeValuedLukasiewiczAlgebra.delta (e a) := by
  rw [ThreeValuedLukasiewiczAlgebra.delta_def, map_inv, map_nabla, map_inv,
    ThreeValuedLukasiewiczAlgebra.delta_def]

/-- Reinterpret a `LukasiewiczThreeEquiv` as a `LukasiewiczThreeHom`. -/
def toLukasiewiczThreeHom (e : LukasiewiczThreeEquiv A B) : LukasiewiczThreeHom A B where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e
  map_inv' := e.map_inv'
  map_nabla' := e.map_nabla'

theorem coe_toLukasiewiczThreeHom (e : LukasiewiczThreeEquiv A B) :
    ⇑e.toLukasiewiczThreeHom = e := rfl

theorem toLukasiewiczThreeHom_apply (e : LukasiewiczThreeEquiv A B) (a : A) :
    e.toLukasiewiczThreeHom a = e a := rfl

variable (A) in
/-- Identity isomorphism on a three-valued Łukasiewicz algebra. -/
@[refl]
def refl : LukasiewiczThreeEquiv A A where
  toRelIso := OrderIso.refl A
  map_inv' _ := rfl
  map_nabla' _ := rfl

/-- Default inhabitant `LukasiewiczThreeEquiv.refl A`. -/
instance instInhabited : Inhabited (LukasiewiczThreeEquiv A A) := ⟨LukasiewiczThreeEquiv.refl A⟩

@[simp] theorem refl_apply (a : A) : LukasiewiczThreeEquiv.refl A a = a := rfl

/-- Inverse of a three-valued Łukasiewicz algebra isomorphism. -/
def symm (e : LukasiewiczThreeEquiv A B) : LukasiewiczThreeEquiv B A where
  toRelIso := e.toRelIso.symm
  map_inv' b := by
    apply e.toRelIso.injective
    change e.toRelIso (e.toRelIso.symm (InvolutionLattice.inv b)) =
      e.toRelIso (InvolutionLattice.inv (e.toRelIso.symm b))
    rw [e.toRelIso.apply_symm_apply, coe_toRelIso, map_inv, ← coe_toRelIso,
      e.toRelIso.apply_symm_apply]
  map_nabla' b := by
    apply e.toRelIso.injective
    change e.toRelIso (e.toRelIso.symm (ThreeValuedLukasiewiczAlgebra.nabla b)) =
      e.toRelIso (ThreeValuedLukasiewiczAlgebra.nabla (e.toRelIso.symm b))
    rw [e.toRelIso.apply_symm_apply, coe_toRelIso, map_nabla, ← coe_toRelIso,
      e.toRelIso.apply_symm_apply]

@[simp] theorem apply_symm_apply (e : LukasiewiczThreeEquiv A B) (b : B) : e (e.symm b) = b :=
  e.right_inv b

@[simp] theorem symm_apply_apply (e : LukasiewiczThreeEquiv A B) (a : A) : e.symm (e a) = a :=
  e.left_inv a

@[simp] theorem symm_symm (e : LukasiewiczThreeEquiv A B) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Composition of two three-valued Łukasiewicz algebra isomorphisms. -/
def trans (e₁ : LukasiewiczThreeEquiv A B) (e₂ : LukasiewiczThreeEquiv B C) :
    LukasiewiczThreeEquiv A C where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_inv' a := by
    change e₂ (e₁ (InvolutionLattice.inv a)) = InvolutionLattice.inv (e₂ (e₁ a))
    rw [e₁.map_inv, e₂.map_inv]
  map_nabla' a := by
    change e₂ (e₁ (ThreeValuedLukasiewiczAlgebra.nabla a)) =
      ThreeValuedLukasiewiczAlgebra.nabla (e₂ (e₁ a))
    rw [e₁.map_nabla, e₂.map_nabla]

@[simp] theorem trans_apply (e₁ : LukasiewiczThreeEquiv A B) (e₂ : LukasiewiczThreeEquiv B C)
    (a : A) : (e₁.trans e₂) a = e₂ (e₁ a) := rfl

/-- Promote a bijective `LukasiewiczThreeHom` to a `LukasiewiczThreeEquiv`. -/
noncomputable def ofBijective (f : LukasiewiczThreeHom A B) (hf : Function.Bijective f) :
    LukasiewiczThreeEquiv A B where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {a b} :=
    ⟨fun h ↦ inf_eq_left.mp (hf.injective (by
      have h' : f a ≤ f b := h; rw [map_inf, inf_eq_left.mpr h'])),
      fun h ↦ OrderHomClass.mono f h⟩
  map_inv' := f.map_inv'
  map_nabla' := f.map_nabla'

@[simp] theorem coe_ofBijective (f : LukasiewiczThreeHom A B) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := rfl

end LukasiewiczThreeEquiv

end HomomorphismsAndIsomorphisms

end Order

section ConcreteModelsAndWitnesses

/-- Every `BooleanAlgebra` is canonically a three-valued Łukasiewicz algebra with
$\nabla = \mathrm{id}$ and $x' = x^{\mathrm{c}}$ matching `BooleanAlgebra.toKleeneLattice`. -/
@[instance_reducible]
def BooleanAlgebra.toThreeValuedLukasiewiczAlgebra (A : Type*) [BooleanAlgebra A] :
    Order.ThreeValuedLukasiewiczAlgebra A where
  __ := BooleanAlgebra.toKleeneLattice.toDeMorganAlgebra
  nabla := id
  inv_sup_nabla x := by rw [BooleanAlgebra.inv_eq_compl, id_eq, sup_comm, sup_compl_eq_top]
  inf_inv_eq_inv_inf_nabla x := by
    rw [BooleanAlgebra.inv_eq_compl, id_eq, inf_compl_eq_bot, compl_inf_eq_bot]
  nabla_inf _ _ := rfl

namespace KleeneThreeChain

/-- Possibility operator $\nabla$ on `KleeneThreeChain`: $\bot \mapsto \bot$ and
$\mathrm{mid}, \top \mapsto \top$. -/
def nabla : KleeneThreeChain → KleeneThreeChain
  | .bot => .bot
  | .mid => .top
  | .top => .top

@[simp, grind =] theorem nabla_bot : nabla .bot = .bot := rfl

@[simp, grind =] theorem nabla_mid : nabla .mid = .top := rfl

@[simp, grind =] theorem nabla_top : nabla .top = .top := rfl

/-- Canonical centered three-valued Łukasiewicz algebra structure on `KleeneThreeChain`
($\mathcal{L}_3$) with center `KleeneThreeChain.mid`. -/
instance instCenteredThreeValuedLukasiewiczAlgebra :
    Order.CenteredThreeValuedLukasiewiczAlgebra KleeneThreeChain where
  __ := instKleeneLattice.toDeMorganAlgebra
  nabla := nabla
  inv_sup_nabla x := by cases x <;> rfl
  inf_inv_eq_inv_inf_nabla x := by cases x <;> rfl
  nabla_inf x y := by cases x <;> cases y <;> rfl
  center := .mid
  inv_center := rfl

end KleeneThreeChain

/-- Non-vacuity witness: `KleeneThreeChain` is a nontrivial centered three-valued Łukasiewicz
algebra that admits no `BooleanAlgebra` structure. -/
theorem Order.ThreeValuedLukasiewiczAlgebra.exists_nontrivial_centered_nonBoolean :
    ∃ (L : Type) (_ : Nontrivial L) (_ : Order.CenteredThreeValuedLukasiewiczAlgebra L),
      IsEmpty (BooleanAlgebra L) :=
  ⟨KleeneThreeChain, inferInstance, inferInstance, KleeneThreeChain.isEmpty_booleanAlgebra⟩

/-- Negative sharpness witness: `DeMorganDiamond`'s canonical De Morgan algebra cannot be expanded
to a three-valued Łukasiewicz algebra. -/
theorem DeMorganDiamond.isEmpty_threeValuedLukasiewiczAlgebra :
    IsEmpty { A : Order.ThreeValuedLukasiewiczAlgebra DeMorganDiamond //
      A.toDeMorganAlgebra = DeMorganDiamond.instDeMorganAlgebra } := by
  refine ⟨fun ⟨A, hA⟩ ↦ DeMorganDiamond.not_isKleeneRegular ?_⟩
  have hk : @InvolutionLattice.IsKleeneRegular DeMorganDiamond A.toInvolutionLattice :=
    @Order.ThreeValuedLukasiewiczAlgebra.isKleeneRegular DeMorganDiamond A
  have hinv : A.toInvolutionLattice = DeMorganDiamond.instDeMorganAlgebra.toInvolutionLattice :=
    congrArg (·.toInvolutionLattice) hA
  rwa [hinv] at hk

/-- Separation witness: there exists a nontrivial `DeMorganAlgebra` (`DeMorganDiamond`) that
admits no expansion to a `ThreeValuedLukasiewiczAlgebra`. -/
theorem
    Order.ThreeValuedLukasiewiczAlgebra.exists_deMorganAlgebra_not_threeValuedLukasiewiczAlgebra :
    ∃ (L : Type) (_ : Nontrivial L) (D : InvolutionLattice.DeMorganAlgebra L),
      IsEmpty { A : Order.ThreeValuedLukasiewiczAlgebra L // A.toDeMorganAlgebra = D } :=
  ⟨DeMorganDiamond, inferInstance, DeMorganDiamond.instDeMorganAlgebra,
    DeMorganDiamond.isEmpty_threeValuedLukasiewiczAlgebra⟩

end ConcreteModelsAndWitnesses
