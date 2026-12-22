module

public import PaperLib.Logic.QuantumAlgebra.BEAlgebra
public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Order.Ortholattice.Basic

/-!
# Implicative Ortholattices, Orthomodular Lattices, and Boolean Algebras

This module develops implicative BE algebras, implicative ortholattices, implicative orthomodular
lattices, implicative Boolean algebras, and complete implicative ortholattices inside the
implicational framework of involutive BE algebras, together with term-equivalences with
`Ortholattice`, `ComplOrthomodularLattice`, `BooleanAlgebra`, and `CompleteOrtholattice`,
subalgebras, isomorphisms, and separating witnesses. All proofs use only standard Lean axioms.

## Main declarations

- `QuantumAlgebra.leL`: lattice order $x \le_L y \iff x = (x \to y^*)^*$ on involutive BE algebras.
- `QuantumAlgebra.ImplicativeBEAlgebra`, `QuantumAlgebra.ImplicativeOrtholattice`: implicative BE
  algebras and implicative ortholattices, with `leLPartialOrder` and `equivOrtholattice`.
- `QuantumAlgebra.ImplicativeOrthomodularLattice`, `equivComplOrthomodularLattice`: implicative
  orthomodular lattices and their term-equivalence with `ComplOrthomodularLattice`.
- `QuantumAlgebra.ImplicativeBooleanAlgebra`, `equivBooleanAlgebra`: implicative Boolean algebras,
  the divisibility law, and term-equivalence with `BooleanAlgebra`.
- `QuantumAlgebra.CompleteImplicativeOrtholattice`,
  `QuantumAlgebra.CompleteImplicativeOrthomodularLattice`: complete implicative ortholattices and
  conversions with `CompleteOrtholattice`.
- `QuantumAlgebra.ImplicativeSubalgebra`, `QuantumAlgebra.ImplicativeOrtholatticeEquiv`:
  subalgebras (including Boolean subalgebras) and isomorphisms of implicative ortholattices.
- `QuantumAlgebra.Bool.instImplicativeBooleanAlgebra`,
  `QuantumAlgebra.benzeneO6ImplicativeOrtholattice`,
  `QuantumAlgebra.not_cap_imp_self_benzeneO6`: concrete models and sharpness witnesses.

## References

* Lavinia Corina Ciungu (2026), Implicative-ortholattices as orthogonality spaces,
  arXiv:2503.01848 (direct source paper whose Section 2 framework, notation, term-equivalences,
  and separating witnesses were extracted)
* Afrodita Iorgulescu (cited as [Ior30], [Ior35] in arXiv:2503.01848), foundational m-BE /
  implicative-ortholattice framework and term-equivalence theorems (Thm. 17.1.1, Cor. 17.1.3)
-/

public section

namespace QuantumAlgebra

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

/-! ### Lattice-order relation `leL` on involutive BE algebras -/

section LatticeOrder

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- The lattice-order relation $x \le_L y \iff x = (x \to y^*)^*$ on an involutive BE algebra. -/
def leL (x y : X) : Prop := x = bCompl (imp x (bCompl y))

/-- Definitional characterization of `leL`. -/
lemma leL_iff {x y : X} : leL x y ↔ x = bCompl (imp x (bCompl y)) := by rfl

/-- Characterization of `leL` via the derived product $\odot$: $x \le_L y \iff x = x \odot y$. -/
lemma leL_iff_odot {x y : X} : leL x y ↔ x = odot x y := by rw [leL_iff, odot_def]

/-- Complemented characterization of `leL`: $x \le_L y \iff x^* = x \to y^*$. -/
lemma leL_iff_bCompl {x y : X} : leL x y ↔ bCompl x = imp x (bCompl y) := by
  rw [leL_iff, ← bCompl_inj, bCompl_bCompl]

/-- Decidability of `leL` when equality on `X` is decidable. -/
instance instDecidableLeL [DecidableEq X] (x y : X) : Decidable (leL x y) :=
  inferInstanceAs (Decidable (x = bCompl (imp x (bCompl y))))

/-- The lattice order implies the BE preorder: $x \le_L y \implies x \le y$. -/
theorem le_of_leL {x y : X} (h : leL x y) : x ≤ y := by
  rw [le_iff_imp_eq_one]
  conv_lhs => rw [leL_iff.mp h]
  rw [bCompl_imp_comm, imp_imp_self]

/-- Antisymmetry of `leL`: $x \le_L y$ and $y \le_L x$ imply $x = y$. -/
theorem leL_antisymm {x y : X} (hxy : leL x y) (hyx : leL y x) : x = y := by
  rw [leL_iff_odot.mp hxy, odot_comm, ← leL_iff_odot.mp hyx]

/-- Transitivity of `leL`: $x \le_L y$ and $y \le_L z$ imply $x \le_L z$. -/
theorem leL_trans {x y z : X} (hxy : leL x y) (hyz : leL y z) : leL x z := by
  rw [leL_iff_odot] at hxy hyz ⊢
  calc x = odot x y := hxy
    _ = odot x (odot y z) := by rw [← hyz]
    _ = odot (odot x y) z := (odot_assoc x y z).symm
    _ = odot x z := by rw [← hxy]

/-- Lower bound preservation under $\odot$: $z \le_L x$ and $z \le_L y$ imply
$z \le_L x \odot y$. -/
theorem leL_odot_of_leL {x y z : X} (hzx : leL z x) (hzy : leL z y) : leL z (odot x y) := by
  rw [leL_iff_odot] at hzx hzy ⊢
  calc z = odot z y := hzy
    _ = odot (odot z x) y := by rw [← hzx]
    _ = odot z (odot x y) := odot_assoc z x y

/-- Bottom element law for `leL`: $0 \le_L x$. -/
@[simp] theorem zero_leL (x : X) : leL (0 : X) x := leL_iff_odot.mpr (zero_odot x).symm

/-- Top element law for `leL`: $x \le_L 1$. -/
@[simp] theorem leL_one (x : X) : leL x (1 : X) := leL_iff_odot.mpr (odot_one x).symm

end LatticeOrder

/-! ### Implicative BE algebras and implicative ortholattices -/

/-- An *implicative BE algebra* is a BE algebra satisfying $(x \to y) \to x = x$. -/
class ImplicativeBEAlgebra (X : Type*) extends BEAlgebra X where
  /-- Implicative axiom: $(x \to y) \to x = x$. -/
  imp_imp_self_left (x y : X) : imp (imp x y) x = x

attribute [simp, grind =] ImplicativeBEAlgebra.imp_imp_self_left

namespace ImplicativeBEAlgebra

/-- Extensionality for `ImplicativeBEAlgebra` instances on the same carrier `X`. -/
@[ext] theorem ext {X : Type*} {A B : ImplicativeBEAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A; cases B; congr; exact BEAlgebra.ext h1 himp

end ImplicativeBEAlgebra

/-- An *implicative ortholattice* is an involutive BE algebra that is also an implicative BE
algebra. -/
class ImplicativeOrtholattice (X : Type*) extends
    ImplicativeBEAlgebra X, InvolutiveBEAlgebra X

namespace ImplicativeOrtholattice

/-- Extensionality for `ImplicativeOrtholattice` instances on the same carrier `X`. -/
@[ext] theorem ext {X : Type*} {A B : ImplicativeOrtholattice X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A; cases B
  rename_i iA zA _ _ iB zB _ _
  have hi : iA = iB := ImplicativeBEAlgebra.ext h1 himp
  subst hi
  have hz : zA = zB := by cases zA; cases zB; exact congrArg Zero.mk h0
  subst hz; rfl

section Basic

variable {X : Type*} [ImplicativeOrtholattice X]

/-- Excluded-middle implication identity: $x^* \to x = x$. -/
@[simp, grind =] theorem bCompl_imp_self (x : X) : imp (bCompl x) x = x := by
  rw [bCompl_def]; exact ImplicativeBEAlgebra.imp_imp_self_left x 0

/-- Dual implication identity: $x \to x^* = x^*$. -/
@[simp, grind =] theorem imp_bCompl_self (x : X) : imp x (bCompl x) = bCompl x := by
  calc imp x (bCompl x) = imp (bCompl (bCompl x)) (bCompl x) := by rw [bCompl_bCompl]
    _ = bCompl x := bCompl_imp_self (bCompl x)

/-- Idempotence of $\odot$: $x \odot x = x$. -/
@[simp, grind =] theorem odot_self (x : X) : odot x x = x := by
  rw [odot_def, imp_bCompl_self, bCompl_bCompl]

/-- Contraction law: $x \to (x \to y) = x \to y$. -/
@[simp, grind =] theorem imp_imp_eq_imp (x y : X) : imp x (imp x y) = imp x y := by
  rw [imp_imp_eq_bCompl_imp_bCompl_imp, ← odot_def, odot_self]

/-- Reflexivity of `leL`: $x \le_L x$. -/
@[simp] theorem leL_refl (x : X) : leL x x := leL_iff_odot.mpr (odot_self x).symm

private lemma bCompl_leL_bCompl {x y : X} (h : leL x y) : leL (bCompl y) (bCompl x) := by
  have hx : bCompl x = imp y (bCompl x) := (leL_iff_bCompl.mp h).trans (imp_bCompl_comm x y)
  rw [leL_iff_bCompl]
  calc bCompl (bCompl y) = y := bCompl_bCompl y
    _ = imp (imp y (bCompl x)) y := (ImplicativeBEAlgebra.imp_imp_self_left y (bCompl x)).symm
    _ = imp (bCompl x) y := by rw [← hx]
    _ = imp (bCompl y) x := bCompl_imp_comm x y
    _ = imp (bCompl y) (bCompl (bCompl x)) := by rw [bCompl_bCompl]

/-- Order-reversing characterization of complementation under `leL`:
$y^* \le_L x^* \iff x \le_L y$. -/
@[simp] theorem bCompl_leL_bCompl_iff {x y : X} : leL (bCompl y) (bCompl x) ↔ leL x y :=
  ⟨fun h ↦ by simpa only [bCompl_bCompl] using bCompl_leL_bCompl h, bCompl_leL_bCompl⟩

/-- Left meet bound for $\odot$: $x \odot y \le_L x$. -/
theorem odot_leL_left (x y : X) : leL (odot x y) x := by
  rw [leL_iff_odot, odot_comm (odot x y) x, ← odot_assoc, odot_self]

/-- Right meet bound for $\odot$: $x \odot y \le_L y$. -/
theorem odot_leL_right (x y : X) : leL (odot x y) y := by
  rw [odot_comm]; exact odot_leL_left y x

/-- Left join bound for $\oplus$: $x \le_L x \oplus y$. -/
theorem leL_oplus_left (x y : X) : leL x (oplus x y) := by
  rw [← bCompl_leL_bCompl_iff, oplus_eq_bCompl_odot, bCompl_bCompl]
  exact odot_leL_left (bCompl x) (bCompl y)

/-- Right join bound for $\oplus$: $y \le_L x \oplus y$. -/
theorem leL_oplus_right (x y : X) : leL y (oplus x y) := by
  rw [oplus_comm]; exact leL_oplus_left y x

/-- Least upper bound property for $\oplus$: $x \le_L z$ and $y \le_L z$ imply
$x \oplus y \le_L z$. -/
theorem oplus_leL {x y z : X} (hxz : leL x z) (hyz : leL y z) : leL (oplus x y) z := by
  rw [← bCompl_leL_bCompl_iff, oplus_eq_bCompl_odot, bCompl_bCompl]
  exact leL_odot_of_leL (bCompl_leL_bCompl_iff.mpr hxz) (bCompl_leL_bCompl_iff.mpr hyz)

/-- Characterization of `leL` via $\oplus$: $x \le_L y \iff x \oplus y = y$. -/
theorem leL_iff_oplus_eq_right {x y : X} : leL x y ↔ oplus x y = y := by
  rw [← bCompl_leL_bCompl_iff, leL_iff_odot, odot_comm, ← bCompl_inj, bCompl_bCompl,
    ← oplus_eq_bCompl_odot, eq_comm]

end Basic

/-- The partial order induced by `leL` on an implicative ortholattice (defined as a `def` rather
than a global instance to avoid diamonds with `BEAlgebra.toLE`). -/
@[instance_reducible]
def leLPartialOrder (X : Type*) [ImplicativeOrtholattice X] : PartialOrder X where
  le := leL
  le_refl := leL_refl
  le_trans _ _ _ := leL_trans
  le_antisymm _ _ := leL_antisymm

/-! ### Term-equivalence between implicative ortholattices and ortholattices -/

/-- The `Ortholattice` induced by an `ImplicativeOrtholattice`, with order `leL`, meet `odot`,
join `oplus`, orthocomplement `bCompl`, bottom `0`, and top `1`. -/
@[instance_reducible]
def toOrtholattice {X : Type*} (A : ImplicativeOrtholattice X) : _root_.Ortholattice X where
  le := @leL X A.toInvolutiveBEAlgebra
  le_refl := @leL_refl X A
  le_trans _ _ _ h1 h2 := @leL_trans X A.toInvolutiveBEAlgebra _ _ _ h1 h2
  le_antisymm _ _ h1 h2 := @leL_antisymm X A.toInvolutiveBEAlgebra _ _ h1 h2
  inf := @odot X A.toInvolutiveBEAlgebra
  inf_le_left := @odot_leL_left X A
  inf_le_right := @odot_leL_right X A
  le_inf _ _ _ h1 h2 := @leL_odot_of_leL X A.toInvolutiveBEAlgebra _ _ _ h1 h2
  sup := @oplus X A.toInvolutiveBEAlgebra
  le_sup_left := @leL_oplus_left X A
  le_sup_right := @leL_oplus_right X A
  sup_le _ _ _ h1 h2 := @oplus_leL X A _ _ _ h1 h2
  bot := @Zero.zero X A.toZero
  top := @One.one X A.toOne
  bot_le := @zero_leL X A.toInvolutiveBEAlgebra
  le_top := @leL_one X A.toInvolutiveBEAlgebra
  compl := @bCompl X A.toBoundedBEAlgebra
  compl_compl := @InvolutiveBEAlgebra.bCompl_bCompl X A.toInvolutiveBEAlgebra
  compl_anti := (@bCompl_leL_bCompl_iff X A _ _).mpr
  inf_compl_eq_bot := @odot_bCompl_self X A.toInvolutiveBEAlgebra
  sup_compl_eq_top := @oplus_bCompl_self X A.toInvolutiveBEAlgebra

/-- The order of `A.toOrtholattice` is `leL`. -/
@[simp] lemma toOrtholattice_le {X : Type*} (A : ImplicativeOrtholattice X) (x y : X) :
    @LE.le X A.toOrtholattice.toLE x y ↔ @leL X A.toInvolutiveBEAlgebra x y := by rfl

/-- The meet of `A.toOrtholattice` is `odot`. -/
@[simp] lemma toOrtholattice_inf {X : Type*} (A : ImplicativeOrtholattice X) (x y : X) :
    @Min.min X A.toOrtholattice.toMin x y = @odot X A.toInvolutiveBEAlgebra x y := by rfl

/-- The join of `A.toOrtholattice` is `oplus`. -/
@[simp] lemma toOrtholattice_sup {X : Type*} (A : ImplicativeOrtholattice X) (x y : X) :
    @Max.max X A.toOrtholattice.toMax x y = @oplus X A.toInvolutiveBEAlgebra x y := by rfl

/-- The orthocomplement of `A.toOrtholattice` is `bCompl`. -/
@[simp] lemma toOrtholattice_compl {X : Type*} (A : ImplicativeOrtholattice X) (x : X) :
    @Compl.compl X A.toOrtholattice.toCompl x = @bCompl X A.toBoundedBEAlgebra x := by rfl

/-- The bottom element of `A.toOrtholattice` is `0`. -/
@[simp] lemma toOrtholattice_bot {X : Type*} (A : ImplicativeOrtholattice X) :
    @Bot.bot X A.toOrtholattice.toBot = @Zero.zero X A.toZero := by rfl

/-- The top element of `A.toOrtholattice` is `1`. -/
@[simp] lemma toOrtholattice_top {X : Type*} (A : ImplicativeOrtholattice X) :
    @Top.top X A.toOrtholattice.toTop = @One.one X A.toOne := by rfl

end ImplicativeOrtholattice

namespace Ortholattice

/-- The `ImplicativeOrtholattice` induced by an `Ortholattice`, with implication
$x \to y := (x \sqcap y^\perp)^\perp$, bottom $\bot$, and top $\top$. -/
@[instance_reducible]
def toImplicativeOrtholattice {X : Type*} (L : _root_.Ortholattice X) :
    ImplicativeOrtholattice X where
  one := ⊤
  zero := ⊥
  le x y := (x ⊓ yᶜ)ᶜ = ⊤
  imp x y := (x ⊓ yᶜ)ᶜ
  imp_self x := by
    change (x ⊓ xᶜ)ᶜ = ⊤
    rw [_root_.Ortholattice.inf_compl_eq_bot, _root_.Ortholattice.compl_bot]
  imp_one x := by
    change (x ⊓ ⊤ᶜ)ᶜ = ⊤
    rw [_root_.Ortholattice.compl_top, inf_bot_eq, _root_.Ortholattice.compl_bot]
  one_imp x := by
    change (⊤ ⊓ xᶜ)ᶜ = x
    rw [top_inf_eq, _root_.Ortholattice.compl_compl]
  imp_left_comm x y z := by
    rw [_root_.Ortholattice.compl_compl, _root_.Ortholattice.compl_compl, inf_left_comm]
  le_iff_imp_eq_one _ _ := Iff.rfl
  zero_le x := by
    change (⊥ ⊓ xᶜ)ᶜ = ⊤
    rw [bot_inf_eq, _root_.Ortholattice.compl_bot]
  bCompl_bCompl x := by
    simp only [bCompl_def]
    change ((x ⊓ ⊥ᶜ)ᶜ ⊓ ⊥ᶜ)ᶜ = x
    rw [_root_.Ortholattice.compl_bot, inf_top_eq, inf_top_eq, _root_.Ortholattice.compl_compl]
  imp_imp_self_left x y := by
    have hle : xᶜ ≤ (x ⊓ yᶜ)ᶜ := _root_.Ortholattice.compl_anti inf_le_left
    rw [inf_eq_right.mpr hle, _root_.Ortholattice.compl_compl]

/-- The implication of `toImplicativeOrtholattice L` is $(x \sqcap y^\perp)^\perp$. -/
@[simp] lemma toImplicativeOrtholattice_imp {X : Type*} (L : _root_.Ortholattice X) (x y : X) :
    @imp X (toImplicativeOrtholattice L).toBEAlgebra x y = (x ⊓ yᶜ)ᶜ := by rfl

/-- The implication of `toImplicativeOrtholattice L` equals $x^\perp \sqcup y$. -/
lemma toImplicativeOrtholattice_imp_eq_compl_sup {X : Type*} (L : _root_.Ortholattice X)
    (x y : X) : @imp X (toImplicativeOrtholattice L).toBEAlgebra x y = xᶜ ⊔ y := by
  rw [toImplicativeOrtholattice_imp, _root_.Ortholattice.compl_inf,
    _root_.Ortholattice.compl_compl]

/-- The bottom element of `toImplicativeOrtholattice L` is $\bot$. -/
@[simp] lemma toImplicativeOrtholattice_zero {X : Type*} (L : _root_.Ortholattice X) :
    @Zero.zero X (toImplicativeOrtholattice L).toZero = ⊥ := by rfl

/-- The top element of `toImplicativeOrtholattice L` is $\top$. -/
@[simp] lemma toImplicativeOrtholattice_one {X : Type*} (L : _root_.Ortholattice X) :
    @One.one X (toImplicativeOrtholattice L).toOne = ⊤ := by rfl

/-- The complementation `bCompl` of `toImplicativeOrtholattice L` is orthocomplementation `ᶜ`. -/
@[simp] lemma toImplicativeOrtholattice_bCompl {X : Type*} (L : _root_.Ortholattice X) (x : X) :
    @bCompl X (toImplicativeOrtholattice L).toBoundedBEAlgebra x = xᶜ := by
  rw [@bCompl_def X (toImplicativeOrtholattice L).toBoundedBEAlgebra]
  change (x ⊓ ⊥ᶜ)ᶜ = xᶜ
  rw [_root_.Ortholattice.compl_bot, inf_top_eq]

/-- The product `odot` of `toImplicativeOrtholattice L` is lattice meet `⊓`. -/
@[simp] lemma toImplicativeOrtholattice_odot {X : Type*} (L : _root_.Ortholattice X) (x y : X) :
    @odot X (toImplicativeOrtholattice L).toInvolutiveBEAlgebra x y = x ⊓ y := by
  rw [@odot_def X (toImplicativeOrtholattice L).toInvolutiveBEAlgebra,
    toImplicativeOrtholattice_bCompl, toImplicativeOrtholattice_bCompl,
    toImplicativeOrtholattice_imp, _root_.Ortholattice.compl_compl,
    _root_.Ortholattice.compl_compl]

/-- The disjunction `oplus` of `toImplicativeOrtholattice L` is lattice join `⊔`. -/
@[simp] lemma toImplicativeOrtholattice_oplus {X : Type*} (L : _root_.Ortholattice X) (x y : X) :
    @oplus X (toImplicativeOrtholattice L).toInvolutiveBEAlgebra x y = x ⊔ y := by
  rw [@oplus_def X (toImplicativeOrtholattice L).toInvolutiveBEAlgebra,
    toImplicativeOrtholattice_bCompl, toImplicativeOrtholattice_imp,
    _root_.Ortholattice.compl_inf, _root_.Ortholattice.compl_compl,
    _root_.Ortholattice.compl_compl]

/-- The lattice order `leL` of `toImplicativeOrtholattice L` agrees with `≤`. -/
@[simp] lemma toImplicativeOrtholattice_leL {X : Type*} (L : _root_.Ortholattice X) (x y : X) :
    @leL X (toImplicativeOrtholattice L).toInvolutiveBEAlgebra x y ↔ x ≤ y := by
  rw [@leL_iff_odot X (toImplicativeOrtholattice L).toInvolutiveBEAlgebra,
    toImplicativeOrtholattice_odot, eq_comm, inf_eq_left]

/-- The derived meet `cap` of `toImplicativeOrtholattice L` is the Sasaki projection
`sasakiProj y x = y ⊓ (yᶜ ⊔ x)`. -/
@[simp] lemma toImplicativeOrtholattice_cap {X : Type*} (L : _root_.Ortholattice X) (x y : X) :
    @cap X (toImplicativeOrtholattice L).toInvolutiveBEAlgebra x y =
      _root_.Ortholattice.sasakiProj y x := by
  rw [@cap_eq_bCompl_imp_imp X (toImplicativeOrtholattice L).toInvolutiveBEAlgebra,
    toImplicativeOrtholattice_bCompl, toImplicativeOrtholattice_bCompl,
    toImplicativeOrtholattice_imp, toImplicativeOrtholattice_imp_eq_compl_sup,
    _root_.Ortholattice.compl_compl, _root_.Ortholattice.compl_compl, inf_comm,
    _root_.Ortholattice.sasakiProj_def]

end Ortholattice

private lemma ortholattice_ext {X : Type*} {L₁ L₂ : _root_.Ortholattice X}
    (hle : ∀ x y : X, @LE.le X L₁.toLE x y ↔ @LE.le X L₂.toLE x y)
    (hcompl : ∀ x : X, @Compl.compl X L₁.toCompl x = @Compl.compl X L₂.toCompl x) : L₁ = L₂ := by
  have hLat : L₁.toLattice = L₂.toLattice := Lattice.ext hle
  cases L₁; cases L₂; rename_i lat1 bo1 c1 _ _ _ _ lat2 bo2 c2 _ _ _ _
  have hLat' : lat1 = lat2 := hLat; subst hLat'
  have hbo : bo1 = bo2 := by
    let _ : PartialOrder X := lat1.toPartialOrder
    exact Subsingleton.elim bo1 bo2
  subst hbo
  have hc : c1 = c2 := by cases c1; cases c2; congr 1; funext x; exact hcompl x
  subst hc; rfl

namespace ImplicativeOrtholattice

/-- Round-trip: converting an implicative ortholattice to an ortholattice and back yields the
original implicative ortholattice. -/
lemma toOrtholattice_toImplicativeOrtholattice {X : Type*} (A : ImplicativeOrtholattice X) :
    Ortholattice.toImplicativeOrtholattice A.toOrtholattice = A := by
  refine ImplicativeOrtholattice.ext rfl rfl (fun x y ↦ ?_)
  exact (@imp_eq_bCompl_odot_bCompl X A.toInvolutiveBEAlgebra x y).symm

/-- Round-trip: converting an ortholattice to an implicative ortholattice and back yields the
original ortholattice. -/
lemma toImplicativeOrtholattice_toOrtholattice {X : Type*} (L : _root_.Ortholattice X) :
    (Ortholattice.toImplicativeOrtholattice L).toOrtholattice = L :=
  ortholattice_ext (Ortholattice.toImplicativeOrtholattice_leL L)
    (Ortholattice.toImplicativeOrtholattice_bCompl L)

/-- Term-equivalence between implicative ortholattices and ortholattices on a carrier `X`. -/
def equivOrtholattice (X : Type*) : ImplicativeOrtholattice X ≃ _root_.Ortholattice X where
  toFun := toOrtholattice
  invFun := Ortholattice.toImplicativeOrtholattice
  left_inv := toOrtholattice_toImplicativeOrtholattice
  right_inv := toImplicativeOrtholattice_toOrtholattice

/-- Forward application of `equivOrtholattice`. -/
@[simp] lemma equivOrtholattice_apply {X : Type*} (A : ImplicativeOrtholattice X) :
    equivOrtholattice X A = A.toOrtholattice := by rfl

/-- Inverse application of `equivOrtholattice`. -/
@[simp] lemma equivOrtholattice_symm_apply {X : Type*} (L : _root_.Ortholattice X) :
    (equivOrtholattice X).symm L = Ortholattice.toImplicativeOrtholattice L := by rfl

end ImplicativeOrtholattice

/-! ### Implicative orthomodular lattices -/

/-- An *implicative orthomodular lattice* is an implicative ortholattice satisfying
$x \Cap (y \to x) = x$. -/
class ImplicativeOrthomodularLattice (X : Type*) extends ImplicativeOrtholattice X where
  /-- Implicative orthomodular axiom: $x \Cap (y \to x) = x$. -/
  cap_imp_self (x y : X) : cap x (imp y x) = x

attribute [simp, grind =] ImplicativeOrthomodularLattice.cap_imp_self

namespace ImplicativeOrthomodularLattice

/-- Extensionality for `ImplicativeOrthomodularLattice` instances on the same carrier `X`. -/
@[ext] theorem ext {X : Type*} {A B : ImplicativeOrthomodularLattice X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A; cases B; congr; exact ImplicativeOrtholattice.ext h1 h0 himp

/-- The `ComplOrthomodularLattice` induced by an `ImplicativeOrthomodularLattice`. -/
@[instance_reducible]
def toComplOrthomodularLattice {X : Type*} (A : ImplicativeOrthomodularLattice X) :
    _root_.ComplOrthomodularLattice X := by
  let L := A.toImplicativeOrtholattice.toOrtholattice
  have hdual : ∀ ⦃x y : X⦄, @LE.le X L.toLE x y →
      x = @Min.min X L.toMin y (@Max.max X L.toMax x (@Compl.compl X L.toCompl y)) := by
    intro x y hxy
    have hL : Ortholattice.toImplicativeOrtholattice L = A.toImplicativeOrtholattice :=
      ImplicativeOrtholattice.toOrtholattice_toImplicativeOrtholattice A.toImplicativeOrtholattice
    have hcap : @cap X A.toInvolutiveBEAlgebra x y =
        @Min.min X L.toMin y (@Max.max X L.toMax (@Compl.compl X L.toCompl y) x) := by
      have h := Ortholattice.toImplicativeOrtholattice_cap L x y
      rw [hL, _root_.Ortholattice.sasakiProj_def] at h; exact h
    have hy : @imp X A.toBEAlgebra (@bCompl X A.toBoundedBEAlgebra y) x = y := by
      rw [← @oplus_def X A.toInvolutiveBEAlgebra, @oplus_comm X A.toInvolutiveBEAlgebra]
      exact (@ImplicativeOrtholattice.leL_iff_oplus_eq_right X A.toImplicativeOrtholattice _ _).mp
        hxy
    have hcapx : @cap X A.toInvolutiveBEAlgebra x y = x := by
      conv_lhs => rw [← hy]
      exact A.cap_imp_self x (@bCompl X A.toBoundedBEAlgebra y)
    have hcomm : @Max.max X L.toMax (@Compl.compl X L.toCompl y) x =
        @Max.max X L.toMax x (@Compl.compl X L.toCompl y) := @sup_comm X L.toSemilatticeSup _ _
    rw [← hcomm, ← hcap, hcapx]
  exact { L with orthomodular := fun {x y} hxy ↦
    (@_root_.Ortholattice.orthomodular_iff_dual X L).mpr hdual hxy }

/-- The underlying `Ortholattice` of `A.toComplOrthomodularLattice` is
`A.toImplicativeOrtholattice.toOrtholattice`. -/
@[simp] lemma toComplOrthomodularLattice_toOrtholattice {X : Type*}
    (A : ImplicativeOrthomodularLattice X) :
    A.toComplOrthomodularLattice.toOrtholattice =
      A.toImplicativeOrtholattice.toOrtholattice := by rfl

end ImplicativeOrthomodularLattice

namespace ComplOrthomodularLattice

/-- The `ImplicativeOrthomodularLattice` induced by a `ComplOrthomodularLattice`. -/
@[instance_reducible]
def toImplicativeOrthomodularLattice {X : Type*} (L : _root_.ComplOrthomodularLattice X) :
    ImplicativeOrthomodularLattice X :=
  { Ortholattice.toImplicativeOrtholattice L.toOrtholattice with
    cap_imp_self := fun x y ↦ by
      rw [Ortholattice.toImplicativeOrtholattice_cap,
        Ortholattice.toImplicativeOrtholattice_imp_eq_compl_sup,
        _root_.Ortholattice.sasakiProj_def, sup_comm (yᶜ ⊔ x)ᶜ x]
      exact (_root_.ComplOrthomodularLattice.orthomodular_dual
        (le_sup_right : x ≤ yᶜ ⊔ x)).symm }

/-- The underlying `ImplicativeOrtholattice` of `toImplicativeOrthomodularLattice L` is
`Ortholattice.toImplicativeOrtholattice L.toOrtholattice`. -/
@[simp] lemma toImplicativeOrthomodularLattice_toImplicativeOrtholattice {X : Type*}
    (L : _root_.ComplOrthomodularLattice X) :
    (toImplicativeOrthomodularLattice L).toImplicativeOrtholattice =
      Ortholattice.toImplicativeOrtholattice L.toOrtholattice := by rfl

end ComplOrthomodularLattice

private lemma complOrthomodularLattice_ext {X : Type*}
    {L₁ L₂ : _root_.ComplOrthomodularLattice X} (h : L₁.toOrtholattice = L₂.toOrtholattice) :
    L₁ = L₂ := by cases L₁; cases L₂; congr

private lemma implicativeOrthomodularLattice_ext {X : Type*}
    {A B : ImplicativeOrthomodularLattice X}
    (h : A.toImplicativeOrtholattice = B.toImplicativeOrtholattice) : A = B := by
  cases A; cases B; congr

namespace ImplicativeOrthomodularLattice

/-- Term-equivalence between implicative orthomodular lattices and complementation-based
orthomodular lattices on a carrier `X`. -/
def equivComplOrthomodularLattice (X : Type*) :
    ImplicativeOrthomodularLattice X ≃ _root_.ComplOrthomodularLattice X where
  toFun := toComplOrthomodularLattice
  invFun := ComplOrthomodularLattice.toImplicativeOrthomodularLattice
  left_inv A := implicativeOrthomodularLattice_ext
    (ImplicativeOrtholattice.toOrtholattice_toImplicativeOrtholattice A.toImplicativeOrtholattice)
  right_inv L := complOrthomodularLattice_ext
    (ImplicativeOrtholattice.toImplicativeOrtholattice_toOrtholattice L.toOrtholattice)

/-- Forward application of `equivComplOrthomodularLattice`. -/
@[simp] lemma equivComplOrthomodularLattice_apply {X : Type*}
    (A : ImplicativeOrthomodularLattice X) :
    equivComplOrthomodularLattice X A = A.toComplOrthomodularLattice := by rfl

/-- Inverse application of `equivComplOrthomodularLattice`. -/
@[simp] lemma equivComplOrthomodularLattice_symm_apply {X : Type*}
    (L : _root_.ComplOrthomodularLattice X) :
    (equivComplOrthomodularLattice X).symm L =
      ComplOrthomodularLattice.toImplicativeOrthomodularLattice L := by rfl

end ImplicativeOrthomodularLattice

/-! ### Implicative Boolean algebras -/

/-- An *implicative Boolean algebra* is an implicative ortholattice satisfying
$(y^* \to x) \to y = x \to y$. -/
class ImplicativeBooleanAlgebra (X : Type*) extends ImplicativeOrtholattice X where
  /-- Implicative Boolean axiom: $(y^* \to x) \to y = x \to y$. -/
  imp_bCompl_imp_eq (x y : X) : imp (imp (bCompl y) x) y = imp x y

namespace ImplicativeBooleanAlgebra

/-- Extensionality for `ImplicativeBooleanAlgebra` instances on the same carrier `X`. -/
@[ext] theorem ext {X : Type*} {A B : ImplicativeBooleanAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A; cases B; congr; exact ImplicativeOrtholattice.ext h1 h0 himp

/-- Divisibility law in an implicative Boolean algebra: $x \to (x \to y)^* = x \to y^*$. -/
theorem imp_bCompl_imp_self_eq {X : Type*} [ImplicativeBooleanAlgebra X] (x y : X) :
    imp x (bCompl (imp x y)) = imp x (bCompl y) := by
  calc imp x (bCompl (imp x y))
      = imp (imp x y) (bCompl x) := imp_bCompl_comm x (imp x y)
    _ = imp (imp (bCompl (bCompl x)) y) (bCompl x) := by rw [bCompl_bCompl]
    _ = imp y (bCompl x) := imp_bCompl_imp_eq y (bCompl x)
    _ = imp x (bCompl y) := imp_bCompl_comm y x

/-- The `BooleanAlgebra` induced by an `ImplicativeBooleanAlgebra`. -/
@[instance_reducible]
def toBooleanAlgebra {X : Type*} (A : ImplicativeBooleanAlgebra X) : _root_.BooleanAlgebra X := by
  let L : _root_.Ortholattice X := A.toImplicativeOrtholattice.toOrtholattice
  have hsasaki : ∀ x y : X,
      @_root_.Ortholattice.sasakiProj X L x y = @Min.min X L.toMin x y := by
    intro x y
    have hidiv := congrArg (@bCompl X A.toBoundedBEAlgebra) (A.imp_bCompl_imp_self_eq x y)
    rw [← @odot_def X A.toInvolutiveBEAlgebra, ← @odot_def X A.toInvolutiveBEAlgebra] at hidiv
    have hL : Ortholattice.toImplicativeOrtholattice L = A.toImplicativeOrtholattice :=
      ImplicativeOrtholattice.toOrtholattice_toImplicativeOrtholattice A.toImplicativeOrtholattice
    have himp : @imp X A.toBEAlgebra x y = @Max.max X L.toMax (@Compl.compl X L.toCompl x) y := by
      rw [← hL, Ortholattice.toImplicativeOrtholattice_imp_eq_compl_sup]
    rw [himp] at hidiv; exact hidiv
  let M : _root_.ComplOrthomodularLattice X :=
    { L with
      orthomodular := fun {x y} hxy ↦
        (@_root_.Ortholattice.orthomodular_iff_dual X L).mpr (fun a b hab ↦ by
          have hs := hsasaki b a
          rw [_root_.Ortholattice.sasakiProj_def, @sup_comm X L.toSemilatticeSup bᶜ a,
            @inf_comm X L.toSemilatticeInf b a, (@inf_eq_left X L.toSemilatticeInf).mpr hab] at hs
          exact hs.symm) hxy }
  have hcomm : ∀ x y : X, @_root_.Ortholattice.Commutes X L x y := fun x y ↦
    (@_root_.Ortholattice.commutes_iff_sasakiProj_eq_inf X M x y).mpr (hsasaki x y)
  have hdist : ∀ x y z : X,
      @Min.min X L.toMin x (@Max.max X L.toMax y z) =
        @Max.max X L.toMax (@Min.min X L.toMin x y) (@Min.min X L.toMin x z) :=
    fun x y z ↦ @_root_.Ortholattice.inf_sup_eq_of_commutes X M x y z (hcomm x y) (hcomm x z)
  exact @_root_.Ortholattice.toBooleanAlgebraOfDistrib X L hdist

/-- The underlying `Ortholattice` of `A.toBooleanAlgebra` agrees with
`A.toImplicativeOrtholattice.toOrtholattice`. -/
@[simp] lemma toBooleanAlgebra_toOrtholattice {X : Type*} (A : ImplicativeBooleanAlgebra X) :
    @_root_.BooleanAlgebra.toOrtholattice X A.toBooleanAlgebra =
      A.toImplicativeOrtholattice.toOrtholattice :=
  ortholattice_ext (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl)

/-- The order of `A.toBooleanAlgebra` is `leL`. -/
lemma toBooleanAlgebra_le {X : Type*} (A : ImplicativeBooleanAlgebra X) (x y : X) :
    @LE.le X A.toBooleanAlgebra.toLE x y ↔ @leL X A.toInvolutiveBEAlgebra x y := by rfl

/-- The meet of `A.toBooleanAlgebra` is `odot`. -/
lemma toBooleanAlgebra_inf {X : Type*} (A : ImplicativeBooleanAlgebra X) (x y : X) :
    @Min.min X A.toBooleanAlgebra.toMin x y = @odot X A.toInvolutiveBEAlgebra x y := by rfl

/-- The join of `A.toBooleanAlgebra` is `oplus`. -/
lemma toBooleanAlgebra_sup {X : Type*} (A : ImplicativeBooleanAlgebra X) (x y : X) :
    @Max.max X A.toBooleanAlgebra.toMax x y = @oplus X A.toInvolutiveBEAlgebra x y := by rfl

/-- The complement of `A.toBooleanAlgebra` is `bCompl`. -/
lemma toBooleanAlgebra_compl {X : Type*} (A : ImplicativeBooleanAlgebra X) (x : X) :
    @Compl.compl X A.toBooleanAlgebra.toCompl x = @bCompl X A.toBoundedBEAlgebra x := by rfl

/-- The bottom element of `A.toBooleanAlgebra` is `0`. -/
lemma toBooleanAlgebra_bot {X : Type*} (A : ImplicativeBooleanAlgebra X) :
    @Bot.bot X A.toBooleanAlgebra.toBot = @Zero.zero X A.toZero := by rfl

/-- The top element of `A.toBooleanAlgebra` is `1`. -/
lemma toBooleanAlgebra_top {X : Type*} (A : ImplicativeBooleanAlgebra X) :
    @Top.top X A.toBooleanAlgebra.toTop = @One.one X A.toOne := by rfl

end ImplicativeBooleanAlgebra

namespace BooleanAlgebra

/-- The `ImplicativeBooleanAlgebra` induced by a `BooleanAlgebra`. -/
@[instance_reducible]
def toImplicativeBooleanAlgebra {X : Type*} (B : _root_.BooleanAlgebra X) :
    ImplicativeBooleanAlgebra X :=
  let L : _root_.Ortholattice X := @_root_.BooleanAlgebra.toOrtholattice X B
  { Ortholattice.toImplicativeOrtholattice L with
    imp_bCompl_imp_eq := fun x y ↦ by
      rw [Ortholattice.toImplicativeOrtholattice_imp_eq_compl_sup,
        Ortholattice.toImplicativeOrtholattice_imp_eq_compl_sup,
        Ortholattice.toImplicativeOrtholattice_imp_eq_compl_sup,
        Ortholattice.toImplicativeOrtholattice_bCompl,
        _root_.compl_compl, _root_.compl_sup, sup_inf_right,
        _root_.compl_sup_eq_top, top_inf_eq] }

/-- The underlying `ImplicativeOrtholattice` of `toImplicativeBooleanAlgebra B` is
`Ortholattice.toImplicativeOrtholattice B.toOrtholattice`. -/
@[simp] lemma toImplicativeBooleanAlgebra_toImplicativeOrtholattice {X : Type*}
    (B : _root_.BooleanAlgebra X) :
    (toImplicativeBooleanAlgebra B).toImplicativeOrtholattice =
      Ortholattice.toImplicativeOrtholattice (@_root_.BooleanAlgebra.toOrtholattice X B) := by rfl

/-- The implication of `toImplicativeBooleanAlgebra B` is $x^c \sqcup y$. -/
lemma toImplicativeBooleanAlgebra_imp {X : Type*} (B : _root_.BooleanAlgebra X) (x y : X) :
    @imp X (toImplicativeBooleanAlgebra B).toBEAlgebra x y = xᶜ ⊔ y :=
  Ortholattice.toImplicativeOrtholattice_imp_eq_compl_sup
    (@_root_.BooleanAlgebra.toOrtholattice X B) x y

/-- The complementation of `toImplicativeBooleanAlgebra B` is `ᶜ`. -/
lemma toImplicativeBooleanAlgebra_bCompl {X : Type*} (B : _root_.BooleanAlgebra X)
    (x : X) : @bCompl X (toImplicativeBooleanAlgebra B).toBoundedBEAlgebra x = xᶜ :=
  Ortholattice.toImplicativeOrtholattice_bCompl (@_root_.BooleanAlgebra.toOrtholattice X B) x

/-- The product `odot` of `toImplicativeBooleanAlgebra B` is `⊓`. -/
lemma toImplicativeBooleanAlgebra_odot {X : Type*} (B : _root_.BooleanAlgebra X)
    (x y : X) : @odot X (toImplicativeBooleanAlgebra B).toInvolutiveBEAlgebra x y = x ⊓ y :=
  Ortholattice.toImplicativeOrtholattice_odot (@_root_.BooleanAlgebra.toOrtholattice X B) x y

/-- The disjunction `oplus` of `toImplicativeBooleanAlgebra B` is `⊔`. -/
lemma toImplicativeBooleanAlgebra_oplus {X : Type*} (B : _root_.BooleanAlgebra X)
    (x y : X) : @oplus X (toImplicativeBooleanAlgebra B).toInvolutiveBEAlgebra x y = x ⊔ y :=
  Ortholattice.toImplicativeOrtholattice_oplus (@_root_.BooleanAlgebra.toOrtholattice X B) x y

/-- The lattice order `leL` of `toImplicativeBooleanAlgebra B` agrees with `≤`. -/
lemma toImplicativeBooleanAlgebra_leL {X : Type*} (B : _root_.BooleanAlgebra X)
    (x y : X) : @leL X (toImplicativeBooleanAlgebra B).toInvolutiveBEAlgebra x y ↔ x ≤ y :=
  Ortholattice.toImplicativeOrtholattice_leL (@_root_.BooleanAlgebra.toOrtholattice X B) x y

end BooleanAlgebra

private lemma booleanAlgebra_ext {X : Type*} {B₁ B₂ : _root_.BooleanAlgebra X}
    (hle : ∀ x y : X, @LE.le X B₁.toLE x y ↔ @LE.le X B₂.toLE x y)
    (hcompl : ∀ x : X, @Compl.compl X B₁.toCompl x = @Compl.compl X B₂.toCompl x) : B₁ = B₂ := by
  have hLat : B₁.toLattice = B₂.toLattice := Lattice.ext hle
  cases B₁; cases B₂
  rename_i d1 c1 sd1 hi1 t1 b1 _ _ lt1 lb1 sde1 hie1 d2 c2 sd2 hi2 t2 b2 _ _ lt2 lb2 sde2 hie2
  have hd : d1 = d2 := by cases d1; cases d2; congr
  subst hd
  have ht : t1 = t2 := by
    cases t1 with | mk x1 => cases t2 with | mk x2 =>
      congr 1; exact d1.toPartialOrder.le_antisymm x1 x2 (lt2 x1) (lt1 x2)
  subst ht
  have hb : b1 = b2 := by
    cases b1 with | mk y1 => cases b2 with | mk y2 =>
      congr 1; exact d1.toPartialOrder.le_antisymm y1 y2 (lb1 y2) (lb2 y1)
  subst hb
  have hc : c1 = c2 := by cases c1; cases c2; congr 1; funext x; exact hcompl x
  subst hc
  have hsd : sd1 = sd2 := by
    cases sd1; cases sd2; congr 1; funext x y; exact (sde1 x y).trans (sde2 x y).symm
  subst hsd
  have hhi : hi1 = hi2 := by
    cases hi1; cases hi2; congr 1; funext x y; exact (hie1 x y).trans (hie2 x y).symm
  subst hhi; rfl

private lemma implicativeBooleanAlgebra_ext {X : Type*} {A B : ImplicativeBooleanAlgebra X}
    (h : A.toImplicativeOrtholattice = B.toImplicativeOrtholattice) : A = B := by
  cases A; cases B; congr

namespace ImplicativeBooleanAlgebra

/-- Term-equivalence between implicative Boolean algebras and Boolean algebras on a carrier `X`. -/
def equivBooleanAlgebra (X : Type*) : ImplicativeBooleanAlgebra X ≃ _root_.BooleanAlgebra X where
  toFun := toBooleanAlgebra
  invFun := BooleanAlgebra.toImplicativeBooleanAlgebra
  left_inv A := implicativeBooleanAlgebra_ext <| by
    rw [BooleanAlgebra.toImplicativeBooleanAlgebra_toImplicativeOrtholattice,
      toBooleanAlgebra_toOrtholattice,
      ImplicativeOrtholattice.toOrtholattice_toImplicativeOrtholattice]
  right_inv B := booleanAlgebra_ext (BooleanAlgebra.toImplicativeBooleanAlgebra_leL B)
    (BooleanAlgebra.toImplicativeBooleanAlgebra_bCompl B)

/-- Forward application of `equivBooleanAlgebra`. -/
@[simp] lemma equivBooleanAlgebra_apply {X : Type*} (A : ImplicativeBooleanAlgebra X) :
    equivBooleanAlgebra X A = A.toBooleanAlgebra := by rfl

/-- Inverse application of `equivBooleanAlgebra`. -/
@[simp] lemma equivBooleanAlgebra_symm_apply {X : Type*} (B : _root_.BooleanAlgebra X) :
    (equivBooleanAlgebra X).symm B = BooleanAlgebra.toImplicativeBooleanAlgebra B := by rfl

end ImplicativeBooleanAlgebra

/-! ### Complete implicative ortholattices and orthomodular lattices -/

/-- A *complete implicative ortholattice* is an implicative ortholattice admitting arbitrary
infima with respect to the lattice order `leL`. -/
class CompleteImplicativeOrtholattice (X : Type*) extends ImplicativeOrtholattice X where
  /-- Infimum of an arbitrary subset with respect to `leL`. -/
  sInfL : Set X → X
  /-- `sInfL S` is a lower bound of `S` under `leL`. -/
  sInfL_leL {S : Set X} {x : X} (hx : x ∈ S) : leL (sInfL S) x
  /-- `sInfL S` is the greatest lower bound of `S` under `leL`. -/
  leL_sInfL {S : Set X} {b : X} (hb : ∀ x ∈ S, leL b x) : leL b (sInfL S)

namespace CompleteImplicativeOrtholattice

section Basic

variable {X : Type*} [CompleteImplicativeOrtholattice X]

/-- Derived supremum of an arbitrary subset with respect to `leL`, defined by De Morgan duality
as $\bigvee S := (\bigwedge S^*)^*$. -/
def sSupL (S : Set X) : X := bCompl (sInfL (bCompl '' S))

/-- Definitional unfolding of `sSupL`. -/
lemma sSupL_def (S : Set X) : sSupL S = bCompl (sInfL (bCompl '' S)) := by rfl

/-- `sSupL S` is an upper bound of `S` under `leL`. -/
theorem leL_sSupL {S : Set X} {x : X} (hx : x ∈ S) : leL x (sSupL S) := by
  rw [← ImplicativeOrtholattice.bCompl_leL_bCompl_iff, sSupL_def, bCompl_bCompl]
  exact sInfL_leL ⟨x, hx, rfl⟩

/-- `sSupL S` is the least upper bound of `S` under `leL`. -/
theorem sSupL_leL {S : Set X} {b : X} (hb : ∀ x ∈ S, leL x b) : leL (sSupL S) b := by
  rw [← ImplicativeOrtholattice.bCompl_leL_bCompl_iff, sSupL_def, bCompl_bCompl]
  refine leL_sInfL ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ImplicativeOrtholattice.bCompl_leL_bCompl_iff.mpr (hb x hx)

end Basic

/-- The `CompleteOrtholattice` induced by a `CompleteImplicativeOrtholattice`. -/
@[instance_reducible]
def toCompleteOrtholattice {X : Type*} (A : CompleteImplicativeOrtholattice X) :
    _root_.CompleteOrtholattice X :=
  let O := A.toImplicativeOrtholattice.toOrtholattice
  { O with
    sInf := A.sInfL
    sSup := @sSupL X A
    isGLB_sInf := fun _ ↦ ⟨fun _ hx ↦ A.sInfL_leL hx, fun _ hb ↦ A.leL_sInfL hb⟩
    isLUB_sSup := fun _ ↦ ⟨fun _ hx ↦ @leL_sSupL X A _ _ hx, fun _ hb ↦ @sSupL_leL X A _ _ hb⟩ }

/-- The infimum operation of `A.toCompleteOrtholattice` is `sInfL`. -/
@[simp] lemma toCompleteOrtholattice_sInf {X : Type*} (A : CompleteImplicativeOrtholattice X)
    (S : Set X) : @InfSet.sInf X A.toCompleteOrtholattice.toInfSet S = A.sInfL S := by rfl

/-- The supremum operation of `A.toCompleteOrtholattice` is `sSupL`. -/
@[simp] lemma toCompleteOrtholattice_sSup {X : Type*} (A : CompleteImplicativeOrtholattice X)
    (S : Set X) : @SupSet.sSup X A.toCompleteOrtholattice.toSupSet S = @sSupL X A S := by rfl

/-- The underlying `Ortholattice` of `A.toCompleteOrtholattice` is
`A.toImplicativeOrtholattice.toOrtholattice`. -/
@[simp] lemma toCompleteOrtholattice_toOrtholattice {X : Type*}
    (A : CompleteImplicativeOrtholattice X) :
    A.toCompleteOrtholattice.toOrtholattice = A.toImplicativeOrtholattice.toOrtholattice := by rfl

end CompleteImplicativeOrtholattice

namespace CompleteOrtholattice

/-- The `CompleteImplicativeOrtholattice` induced by a `CompleteOrtholattice`. -/
@[instance_reducible]
def toCompleteImplicativeOrtholattice {X : Type*} (L : _root_.CompleteOrtholattice X) :
    CompleteImplicativeOrtholattice X :=
  { Ortholattice.toImplicativeOrtholattice L.toOrtholattice with
    sInfL := @InfSet.sInf X L.toInfSet
    sInfL_leL := fun hx ↦
      (Ortholattice.toImplicativeOrtholattice_leL L.toOrtholattice _ _).mpr (sInf_le hx)
    leL_sInfL := fun hb ↦
      (Ortholattice.toImplicativeOrtholattice_leL L.toOrtholattice _ _).mpr
        (le_sInf fun x hx ↦
          (Ortholattice.toImplicativeOrtholattice_leL L.toOrtholattice _ _).mp (hb x hx)) }

/-- The infimum operation `sInfL` of `toCompleteImplicativeOrtholattice L` is `sInf`. -/
@[simp] lemma toCompleteImplicativeOrtholattice_sInfL {X : Type*}
    (L : _root_.CompleteOrtholattice X) (S : Set X) :
    @CompleteImplicativeOrtholattice.sInfL X (toCompleteImplicativeOrtholattice L) S =
      sInf S := by rfl

/-- The underlying `ImplicativeOrtholattice` of `toCompleteImplicativeOrtholattice L` is
`Ortholattice.toImplicativeOrtholattice L.toOrtholattice`. -/
@[simp] lemma toCompleteImplicativeOrtholattice_toImplicativeOrtholattice {X : Type*}
    (L : _root_.CompleteOrtholattice X) :
    (toCompleteImplicativeOrtholattice L).toImplicativeOrtholattice =
      Ortholattice.toImplicativeOrtholattice L.toOrtholattice := by rfl

end CompleteOrtholattice

/-- A *complete implicative orthomodular lattice* is a complete implicative ortholattice that is
also an implicative orthomodular lattice. -/
class CompleteImplicativeOrthomodularLattice (X : Type*) extends
    CompleteImplicativeOrtholattice X, ImplicativeOrthomodularLattice X

/-! ### Subalgebras and isomorphisms of implicative ortholattices -/

/-- A subalgebra of an implicative ortholattice `X`: a subset containing `0` and `1` and closed
under implication `imp`. -/
structure ImplicativeSubalgebra (X : Type*) [ImplicativeOrtholattice X] where
  /-- Underlying subset of the subalgebra. -/
  carrier : Set X
  /-- Closure under `0`. -/
  zero_mem' : (0 : X) ∈ carrier
  /-- Closure under `1`. -/
  one_mem' : (1 : X) ∈ carrier
  /-- Closure under implication `imp`. -/
  imp_mem' : ∀ ⦃x y : X⦄, x ∈ carrier → y ∈ carrier → imp x y ∈ carrier

namespace ImplicativeSubalgebra

section Basic

variable {X : Type*} [ImplicativeOrtholattice X]

/-- `SetLike` instance for `ImplicativeSubalgebra X`. -/
instance instSetLike : SetLike (ImplicativeSubalgebra X) X where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr

/-- Inclusion partial order on `ImplicativeSubalgebra X`. -/
instance instPartialOrder : PartialOrder (ImplicativeSubalgebra X) :=
  .ofSetLike (ImplicativeSubalgebra X)

/-- Extensionality for subalgebras of an implicative ortholattice. -/
@[ext] theorem ext {S T : ImplicativeSubalgebra X} (h : ∀ x : X, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h

/-- A subalgebra contains `0`. -/
theorem zero_mem (S : ImplicativeSubalgebra X) : (0 : X) ∈ S := S.zero_mem'

/-- A subalgebra contains `1`. -/
theorem one_mem (S : ImplicativeSubalgebra X) : (1 : X) ∈ S := S.one_mem'

/-- A subalgebra is closed under `imp`. -/
theorem imp_mem (S : ImplicativeSubalgebra X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    imp x y ∈ S := S.imp_mem' hx hy

/-- A subalgebra is closed under complementation `bCompl`. -/
theorem bCompl_mem (S : ImplicativeSubalgebra X) {x : X} (hx : x ∈ S) : bCompl x ∈ S := by
  rw [bCompl_def]; exact S.imp_mem hx S.zero_mem

/-- A subalgebra is closed under `odot`. -/
theorem odot_mem (S : ImplicativeSubalgebra X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    odot x y ∈ S := by
  rw [odot_def]; exact S.bCompl_mem (S.imp_mem hx (S.bCompl_mem hy))

/-- A subalgebra is closed under `oplus`. -/
theorem oplus_mem (S : ImplicativeSubalgebra X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    oplus x y ∈ S := by
  rw [oplus_def]; exact S.imp_mem (S.bCompl_mem hx) hy

/-- A subalgebra is closed under `cup`. -/
theorem cup_mem (S : ImplicativeSubalgebra X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    cup x y ∈ S := by
  rw [cup_def]; exact S.imp_mem (S.imp_mem hx hy) hy

/-- A subalgebra is closed under `cap`. -/
theorem cap_mem (S : ImplicativeSubalgebra X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    cap x y ∈ S := by
  rw [cap_eq_bCompl_cup_bCompl]
  exact S.bCompl_mem (S.cup_mem (S.bCompl_mem hx) (S.bCompl_mem hy))

/-- Every `ImplicativeSubalgebra` inherits an `ImplicativeOrtholattice` structure. -/
instance instImplicativeOrtholattice (S : ImplicativeSubalgebra X) :
    ImplicativeOrtholattice S where
  toLE := inferInstance
  one := ⟨1, S.one_mem⟩
  zero := ⟨0, S.zero_mem⟩
  imp x y := ⟨imp (x : X) (y : X), S.imp_mem x.property y.property⟩
  imp_self x := Subtype.ext (BEAlgebra.imp_self (x : X))
  imp_one x := Subtype.ext (BEAlgebra.imp_one (x : X))
  one_imp x := Subtype.ext (BEAlgebra.one_imp (x : X))
  imp_left_comm x y z := Subtype.ext (BEAlgebra.imp_left_comm (x : X) (y : X) (z : X))
  le_iff_imp_eq_one x y := by
    change (x : X) ≤ (y : X) ↔
      (⟨imp (x : X) (y : X), S.imp_mem x.property y.property⟩ : S) = ⟨1, S.one_mem⟩
    rw [Subtype.mk.injEq, BEAlgebra.le_iff_imp_eq_one]
  zero_le x := BoundedBEAlgebra.zero_le (x : X)
  bCompl_bCompl x := by
    apply Subtype.ext
    simp only [bCompl_def]
    change imp (imp (x : X) 0) 0 = (x : X)
    rw [← bCompl_def, ← bCompl_def]
    exact InvolutiveBEAlgebra.bCompl_bCompl (x : X)
  imp_imp_self_left x y := Subtype.ext (ImplicativeBEAlgebra.imp_imp_self_left (x : X) (y : X))

/-- Coercion of `0` in a subalgebra is `0`. -/
@[simp] lemma coe_zero (S : ImplicativeSubalgebra X) : ((0 : S) : X) = 0 := by rfl

/-- Coercion of `1` in a subalgebra is `1`. -/
@[simp] lemma coe_one (S : ImplicativeSubalgebra X) : ((1 : S) : X) = 1 := by rfl

/-- Coercion of `imp` in a subalgebra is `imp` of the coercions. -/
@[simp] lemma coe_imp {S : ImplicativeSubalgebra X} (x y : S) :
    ((imp x y : S) : X) = imp (x : X) (y : X) := by rfl

/-- Coercion of `bCompl` in a subalgebra is `bCompl` of the coercion. -/
@[simp] lemma coe_bCompl {S : ImplicativeSubalgebra X} (x : S) :
    ((bCompl x : S) : X) = bCompl (x : X) := by
  rw [bCompl_def, bCompl_def, coe_imp, coe_zero]

/-- Coercion of `odot` in a subalgebra is `odot` of the coercions. -/
@[simp] lemma coe_odot {S : ImplicativeSubalgebra X} (x y : S) :
    ((odot x y : S) : X) = odot (x : X) (y : X) := by
  rw [odot_def, odot_def, coe_bCompl, coe_imp, coe_bCompl]

/-- Coercion of `oplus` in a subalgebra is `oplus` of the coercions. -/
@[simp] lemma coe_oplus {S : ImplicativeSubalgebra X} (x y : S) :
    ((oplus x y : S) : X) = oplus (x : X) (y : X) := by
  rw [oplus_def, oplus_def, coe_imp, coe_bCompl]

/-- Coercion of `cup` in a subalgebra is `cup` of the coercions. -/
@[simp] lemma coe_cup {S : ImplicativeSubalgebra X} (x y : S) :
    ((cup x y : S) : X) = cup (x : X) (y : X) := by
  rw [cup_def, cup_def, coe_imp, coe_imp]

/-- Coercion of `cap` in a subalgebra is `cap` of the coercions. -/
@[simp] lemma coe_cap {S : ImplicativeSubalgebra X} (x y : S) :
    ((cap x y : S) : X) = cap (x : X) (y : X) := by
  rw [cap_eq_bCompl_cup_bCompl, cap_eq_bCompl_cup_bCompl, coe_bCompl, coe_cup,
    coe_bCompl, coe_bCompl]

/-- The BE preorder on a subalgebra agrees with the ambient BE preorder. -/
lemma coe_le_iff {S : ImplicativeSubalgebra X} (x y : S) :
    x ≤ y ↔ (x : X) ≤ (y : X) := by rfl

/-- The lattice order `leL` on a subalgebra agrees with the ambient `leL`. -/
@[simp] lemma coe_leL_iff {S : ImplicativeSubalgebra X} (x y : S) :
    leL x y ↔ leL (x : X) (y : X) := by
  simp only [leL_iff_odot, Subtype.ext_iff, coe_odot]

/-- The quantum order `leQ` on a subalgebra agrees with the ambient `leQ`. -/
@[simp] lemma coe_leQ_iff {S : ImplicativeSubalgebra X} (x y : S) :
    leQ x y ↔ leQ (x : X) (y : X) := by
  simp only [leQ_iff, Subtype.ext_iff, coe_cap]

/-- Predicate asserting that a subalgebra satisfies the implicative Boolean law
$(y^* \to x) \to y = x \to y$. -/
def IsImplicativeBoolean (S : ImplicativeSubalgebra X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, imp (imp (bCompl y) x) y = imp x y

/-- Characterization of `IsImplicativeBoolean`. -/
lemma isImplicativeBoolean_iff (S : ImplicativeSubalgebra X) :
    S.IsImplicativeBoolean ↔ ∀ x ∈ S, ∀ y ∈ S, imp (imp (bCompl y) x) y = imp x y := by rfl

/-- A Boolean subalgebra of an implicative ortholattice carries an `ImplicativeBooleanAlgebra`
structure. -/
@[instance_reducible]
def toImplicativeBooleanAlgebra (S : ImplicativeSubalgebra X) (hS : S.IsImplicativeBoolean) :
    ImplicativeBooleanAlgebra S where
  imp_bCompl_imp_eq x y := by
    apply Subtype.ext
    rw [coe_imp, coe_imp, coe_bCompl, coe_imp]
    exact hS x.val x.property y.val y.property

end Basic

end ImplicativeSubalgebra

/-- A bundled isomorphism between implicative ortholattices: a bijection preserving `imp`
and `0`. -/
structure ImplicativeOrtholatticeEquiv (X Y : Type*)
    [ImplicativeOrtholattice X] [ImplicativeOrtholattice Y] extends X ≃ Y where
  /-- Preservation of implication `imp`. -/
  map_imp' : ∀ x y : X, toFun (imp x y) = imp (toFun x) (toFun y)
  /-- Preservation of `0`. -/
  map_zero' : toFun 0 = 0

namespace ImplicativeOrtholatticeEquiv

section Basic

variable {X Y Z : Type*} [ImplicativeOrtholattice X] [ImplicativeOrtholattice Y]
  [ImplicativeOrtholattice Z]

/-- `EquivLike` instance for `ImplicativeOrtholatticeEquiv`. -/
instance instEquivLike : EquivLike (ImplicativeOrtholatticeEquiv X Y) X Y where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.ext (congrFun h₁)

/-- Pointwise extensionality for implicative ortholattice isomorphisms. -/
@[ext] theorem ext {e₁ e₂ : ImplicativeOrtholatticeEquiv X Y} (h : ∀ x : X, e₁ x = e₂ x) :
    e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Coercion of `e.toEquiv` agrees with `e`. -/
@[simp] lemma toEquiv_apply (e : ImplicativeOrtholatticeEquiv X Y) (x : X) :
    e.toEquiv x = e x := by rfl

/-- An implicative ortholattice isomorphism preserves `imp`. -/
@[simp] theorem map_imp (e : ImplicativeOrtholatticeEquiv X Y) (x y : X) :
    e (imp x y) = imp (e x) (e y) := e.map_imp' x y

/-- An implicative ortholattice isomorphism preserves `0`. -/
@[simp] theorem map_zero (e : ImplicativeOrtholatticeEquiv X Y) : e 0 = 0 := e.map_zero'

/-- An implicative ortholattice isomorphism preserves `1`. -/
@[simp] theorem map_one (e : ImplicativeOrtholatticeEquiv X Y) : e 1 = 1 := by
  rw [← BEAlgebra.imp_self (0 : X), e.map_imp, BEAlgebra.imp_self]

/-- An implicative ortholattice isomorphism preserves `bCompl`. -/
@[simp] theorem map_bCompl (e : ImplicativeOrtholatticeEquiv X Y) (x : X) :
    e (bCompl x) = bCompl (e x) := by rw [bCompl_def, bCompl_def, e.map_imp, e.map_zero]

/-- An implicative ortholattice isomorphism preserves `odot`. -/
@[simp] theorem map_odot (e : ImplicativeOrtholatticeEquiv X Y) (x y : X) :
    e (odot x y) = odot (e x) (e y) := by
  rw [odot_def, odot_def, e.map_bCompl, e.map_imp, e.map_bCompl]

/-- An implicative ortholattice isomorphism preserves `oplus`. -/
@[simp] theorem map_oplus (e : ImplicativeOrtholatticeEquiv X Y) (x y : X) :
    e (oplus x y) = oplus (e x) (e y) := by rw [oplus_def, oplus_def, e.map_imp, e.map_bCompl]

/-- An implicative ortholattice isomorphism preserves `cup`. -/
@[simp] theorem map_cup (e : ImplicativeOrtholatticeEquiv X Y) (x y : X) :
    e (cup x y) = cup (e x) (e y) := by rw [cup_def, cup_def, e.map_imp, e.map_imp]

/-- An implicative ortholattice isomorphism preserves `cap`. -/
@[simp] theorem map_cap (e : ImplicativeOrtholatticeEquiv X Y) (x y : X) :
    e (cap x y) = cap (e x) (e y) := by
  rw [cap_eq_bCompl_cup_bCompl, cap_eq_bCompl_cup_bCompl, e.map_bCompl, e.map_cup,
    e.map_bCompl, e.map_bCompl]

/-- An implicative ortholattice isomorphism preserves and reflects `leL`. -/
@[simp] theorem map_leL_iff (e : ImplicativeOrtholatticeEquiv X Y) {x y : X} :
    leL (e x) (e y) ↔ leL x y := by
  rw [leL_iff_odot, leL_iff_odot, ← e.map_odot, (EquivLike.injective e).eq_iff]

/-- An implicative ortholattice isomorphism preserves and reflects the BE preorder `≤`. -/
@[simp] theorem map_le_iff (e : ImplicativeOrtholatticeEquiv X Y) {x y : X} :
    e x ≤ e y ↔ x ≤ y := by
  rw [le_iff_imp_eq_one, le_iff_imp_eq_one, ← e.map_imp, ← e.map_one,
    (EquivLike.injective e).eq_iff]

variable (X) in
/-- Identity implicative ortholattice isomorphism on `X`. -/
def refl : ImplicativeOrtholatticeEquiv X X where
  toEquiv := Equiv.refl X
  map_imp' _ _ := rfl
  map_zero' := rfl

/-- Evaluation of `ImplicativeOrtholatticeEquiv.refl`. -/
@[simp] lemma refl_apply (x : X) : refl X x = x := by rfl

/-- Inverse of an implicative ortholattice isomorphism. -/
def symm (e : ImplicativeOrtholatticeEquiv X Y) : ImplicativeOrtholatticeEquiv Y X where
  toEquiv := e.toEquiv.symm
  map_imp' x y := EquivLike.injective e <| by
    have hxy : e (e.toEquiv.symm (imp x y)) = imp x y := e.toEquiv.apply_symm_apply (imp x y)
    have hx : e (e.toEquiv.symm x) = x := e.toEquiv.apply_symm_apply x
    have hy : e (e.toEquiv.symm y) = y := e.toEquiv.apply_symm_apply y
    change e (e.toEquiv.symm (imp x y)) = e (imp (e.toEquiv.symm x) (e.toEquiv.symm y))
    rw [e.map_imp, hxy, hx, hy]
  map_zero' := EquivLike.injective e <| by
    have h0 : e (e.toEquiv.symm 0) = 0 := e.toEquiv.apply_symm_apply 0
    change e (e.toEquiv.symm 0) = e 0
    rw [h0, e.map_zero]

/-- Left cancellation `e.symm (e x) = x`. -/
@[simp] lemma symm_apply_apply (e : ImplicativeOrtholatticeEquiv X Y) (x : X) :
    e.symm (e x) = x := e.left_inv x

/-- Right cancellation `e (e.symm y) = y`. -/
@[simp] lemma apply_symm_apply (e : ImplicativeOrtholatticeEquiv X Y) (y : Y) :
    e (e.symm y) = y := e.right_inv y

/-- Double symmetry `e.symm.symm = e`. -/
@[simp] lemma symm_symm (e : ImplicativeOrtholatticeEquiv X Y) : e.symm.symm = e := by rfl

/-- Composition of implicative ortholattice isomorphisms. -/
def trans (e₁ : ImplicativeOrtholatticeEquiv X Y) (e₂ : ImplicativeOrtholatticeEquiv Y Z) :
    ImplicativeOrtholatticeEquiv X Z where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_imp' x y := by
    change e₂ (e₁ (imp x y)) = imp (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₁.map_imp, e₂.map_imp]
  map_zero' := by
    change e₂ (e₁ 0) = 0
    rw [e₁.map_zero, e₂.map_zero]

/-- Evaluation of `ImplicativeOrtholatticeEquiv.trans`. -/
@[simp] lemma trans_apply (e₁ : ImplicativeOrtholatticeEquiv X Y)
    (e₂ : ImplicativeOrtholatticeEquiv Y Z) (x : X) : (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

end Basic

end ImplicativeOrtholatticeEquiv

/-! ### Concrete witnesses -/

namespace Bool

/-- Canonical `ImplicativeBEAlgebra` structure on `Bool`. -/
instance instImplicativeBEAlgebra : ImplicativeBEAlgebra Bool where
  imp_imp_self_left x y := by cases x <;> cases y <;> rfl

/-- Canonical `ImplicativeOrtholattice` structure on `Bool`. -/
instance instImplicativeOrtholattice : ImplicativeOrtholattice Bool where

/-- Canonical `ImplicativeOrthomodularLattice` structure on `Bool`. -/
instance instImplicativeOrthomodularLattice : ImplicativeOrthomodularLattice Bool where
  cap_imp_self x y := by cases x <;> cases y <;> simp

/-- Canonical `ImplicativeBooleanAlgebra` structure on `Bool`. -/
instance instImplicativeBooleanAlgebra : ImplicativeBooleanAlgebra Bool where
  imp_bCompl_imp_eq x y := by cases x <;> cases y <;> simp

/-- Characterization of `leL` on `Bool` as the standard order `≤`. -/
@[simp] lemma leL_iff_le (a b : Bool) : leL a b ↔ a ≤ b := by
  cases a <;> cases b <;> simp [leL_iff_odot]

/-- Canonical `CompleteImplicativeOrtholattice` structure on `Bool`. -/
noncomputable instance instCompleteImplicativeOrtholattice :
    CompleteImplicativeOrtholattice Bool where
  sInfL S := sInf S
  sInfL_leL hx := (leL_iff_le _ _).mpr (sInf_le hx)
  leL_sInfL hb := (leL_iff_le _ _).mpr (le_sInf fun x hx ↦ (leL_iff_le _ _).mp (hb x hx))

/-- Canonical `CompleteImplicativeOrthomodularLattice` structure on `Bool`. -/
noncomputable instance instCompleteImplicativeOrthomodularLattice :
    CompleteImplicativeOrthomodularLattice Bool where

end Bool

/-- The six-element benzene ortholattice `BenzeneO6` viewed as an `ImplicativeOrtholattice`. -/
@[instance_reducible]
def benzeneO6ImplicativeOrtholattice : ImplicativeOrtholattice BenzeneO6 :=
  Ortholattice.toImplicativeOrtholattice inferInstance

/-- Sharpness witness: the implicative ortholattice on `BenzeneO6` fails the implicative
orthomodular law $x \Cap (y \to x) = x$. -/
theorem not_cap_imp_self_benzeneO6 :
    ¬ ∀ x y : BenzeneO6,
      @cap BenzeneO6 benzeneO6ImplicativeOrtholattice.toInvolutiveBEAlgebra x
        (@imp BenzeneO6 benzeneO6ImplicativeOrtholattice.toBEAlgebra y x) = x := by
  intro h
  have hab := h BenzeneO6.a BenzeneO6.b
  rw [benzeneO6ImplicativeOrtholattice, Ortholattice.toImplicativeOrtholattice_cap,
    Ortholattice.toImplicativeOrtholattice_imp_eq_compl_sup,
    _root_.Ortholattice.sasakiProj_def] at hab
  have hcalc : (BenzeneO6.bᶜ ⊔ BenzeneO6.a) ⊓ ((BenzeneO6.bᶜ ⊔ BenzeneO6.a)ᶜ ⊔ BenzeneO6.a) =
      BenzeneO6.bCompl := by decide
  rw [hcalc] at hab
  nomatch hab

end QuantumAlgebra

end
