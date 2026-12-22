module

public import PaperLib.Computability.TypeTheory.CombinatoryAlgebra
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Part
public import Mathlib.Order.CompleteLattice.Basic

import Mathlib.Data.Set.Lattice.Indexed

/-!
# Partial Combinatory Algebras, Elementary Subalgebras, and Combinatory Completeness

This module develops partial combinatory algebras (`PartialCombinatoryAlgebra`), the complete
lattice of elementary subalgebras (`ElementarySubPCA`), multivariable partial applicative terms
(`PCATerm`) with bracket abstraction and combinatory completeness, two-argument $\eta$-totality,
derived combinators, Booleans, pairing and projections, Curry numerals with injectivity on
nontrivial carriers, strict fixed-point recursion, and total, graph-model, and strictly partial
witnesses.

## Main declarations

- `Realizability.PartialCombinatoryAlgebra`, `Realizability.PartialCombinatoryAlgebra.kApp`,
  `Realizability.PartialCombinatoryAlgebra.sApp₁`, `Realizability.PartialCombinatoryAlgebra.sApp₂`,
  `Realizability.PartialCombinatoryAlgebra.pappPart`,
  `Realizability.PartialCombinatoryAlgebra.papp₂`,
  `Realizability.PartialCombinatoryAlgebra.papp₃`: PCA typeclass and helpers.
- `Realizability.ElementarySubPCA`, `Realizability.ElementarySubPCA.instSetLike`,
  `Realizability.ElementarySubPCA.instCompleteLattice`: elementary sub-PCAs closed under `kComb`,
  `sComb`, and `papp`, forming a complete lattice.
- `Realizability.PCATerm`, `Realizability.PCATerm.ConstsIn`, `Realizability.PCATerm.eval`,
  `Realizability.PCATerm.abstractLast`, `Realizability.PCATerm.compile`,
  `Realizability.PartialCombinatoryAlgebra.abst₁`,
  `Realizability.PartialCombinatoryAlgebra.abst₂`,
  `Realizability.PartialCombinatoryAlgebra.abst₃`,
  `Realizability.PartialCombinatoryAlgebra.etaExpand₂`: applicative terms, bracket abstraction,
  combinatory completeness, and two-argument $\eta$-totality.
- `Realizability.PartialCombinatoryAlgebra.iComb`,
  `Realizability.PartialCombinatoryAlgebra.bComb`,
  `Realizability.PartialCombinatoryAlgebra.trueComb`,
  `Realizability.PartialCombinatoryAlgebra.falseComb`,
  `Realizability.PartialCombinatoryAlgebra.pairComb`,
  `Realizability.PartialCombinatoryAlgebra.pair`,
  `Realizability.PartialCombinatoryAlgebra.fstComb`,
  `Realizability.PartialCombinatoryAlgebra.sndComb`,
  `Realizability.PartialCombinatoryAlgebra.numeral`,
  `Realizability.PartialCombinatoryAlgebra.isZeroComb`,
  `Realizability.PartialCombinatoryAlgebra.branchZeroComb`,
  `Realizability.PartialCombinatoryAlgebra.succComb`,
  `Realizability.PartialCombinatoryAlgebra.predComb`,
  `Realizability.PartialCombinatoryAlgebra.numeral_injective`,
  `Realizability.PartialCombinatoryAlgebra.fixComb`,
  `Realizability.PartialCombinatoryAlgebra.fixElem`: combinators, pairing, Curry numerals, thunked
  zero-branching, numeral injectivity, and strict recursion.
- `Realizability.PartialCombinatoryAlgebra.instPartialCombinatoryAlgebraPUnit`,
  `CombinatoryAlgebra.toPartialCombinatoryAlgebra`, `EngelerBasis.instPartialCombinatoryAlgebraSet`,
  `Realizability.PartialCombinatoryAlgebra.exists_nontrivial_strict_papp`: PCA witnesses.

## References

* Andrej Bauer, *Instance reducibility and Weihrauch degrees*, arXiv:2106.01734 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Realizability

/-- A partial combinatory algebra (PCA) equips `A` with partial binary application `papp` and
combinators `kComb` ($\mathsf{k}$) and `sComb` ($\mathsf{s}$) satisfying
$(\mathsf{k} \cdot x){\downarrow}$, $(\mathsf{k} \cdot x) \cdot y = x$,
$((\mathsf{s} \cdot x) \cdot y){\downarrow}$, and
$(((\mathsf{s} \cdot x) \cdot y) \cdot z) \succeq (x \cdot z) \cdot (y \cdot z)$. -/
class PartialCombinatoryAlgebra (A : Type*) where
  /-- Partial binary application $(a, b) \mapsto a \cdot b$ valued in `Part A`. -/
  papp : A → A → Part A
  /-- The constant combinator $\mathsf{k} \in A$. -/
  kComb : A
  /-- The substitution combinator $\mathsf{s} \in A$. -/
  sComb : A
  /-- Definedness $(\mathsf{k} \cdot x){\downarrow}$ for every $x \in A$. -/
  dom_papp_kComb : ∀ x : A, (papp kComb x).Dom
  /-- Reduction identity $(\mathsf{k} \cdot x) \cdot y = x$ for all $x, y \in A$. -/
  papp_kComb_papp : ∀ x y : A, (papp kComb x).bind (fun u ↦ papp u y) = Part.some x
  /-- Intermediate definedness $((\mathsf{s} \cdot x) \cdot y){\downarrow}$ for all $x, y \in A$. -/
  dom_papp_sComb : ∀ x y : A, ((papp sComb x).bind (fun u ↦ papp u y)).Dom
  /-- Kleene directedness $(((\mathsf{s} \cdot x) \cdot y) \cdot z) \succeq
  (x \cdot z) \cdot (y \cdot z)$. -/
  mem_papp_sComb :
    ∀ {x y z w : A},
      w ∈ ((papp x z).bind fun u ↦ (papp y z).bind fun v ↦ papp u v) →
      w ∈ ((papp sComb x).bind fun u ↦ (papp u y).bind fun v ↦ papp v z)

namespace PartialCombinatoryAlgebra

variable {A : Type*} [PartialCombinatoryAlgebra A]

/-- Every partial combinatory algebra is nonempty, witnessed by `kComb`. -/
instance instNonempty : Nonempty A := ⟨kComb⟩

/-- Default element `kComb` (scoped to `PartialCombinatoryAlgebra` to avoid diamonds). -/
scoped instance instInhabited : Inhabited A := ⟨kComb⟩

/-- Totalized unary partial application $x \mapsto \mathsf{k} \cdot x$ of `kComb`. -/
def kApp (x : A) : A := (papp kComb x).get (dom_papp_kComb x)

lemma kApp_def (x : A) : kApp x = (papp kComb x).get (dom_papp_kComb x) := rfl

@[simp, grind =] theorem papp_kComb (x : A) : papp kComb x = Part.some (kApp x) :=
  Part.eq_some_iff.mpr (Part.get_mem (dom_papp_kComb x))

@[simp, grind =] theorem papp_kApp (x y : A) : papp (kApp x) y = Part.some x := by
  have h := papp_kComb_papp x y; rwa [papp_kComb, Part.bind_some] at h

/-- Definedness $(\mathsf{s} \cdot x){\downarrow}$ of the first partial application of `sComb`. -/
theorem dom_papp_sComb_one (x : A) : (papp sComb x).Dom :=
  (Part.dom_iff_mem.mp (dom_papp_sComb x kComb)).elim fun _ hw ↦
    let ⟨a, ha, _⟩ := Part.mem_bind_iff.mp hw; Part.dom_iff_mem.mpr ⟨a, ha⟩

/-- Totalized first partial application $x \mapsto \mathsf{s} \cdot x$ of `sComb`. -/
def sApp₁ (x : A) : A := (papp sComb x).get (dom_papp_sComb_one x)

lemma sApp₁_def (x : A) : sApp₁ x = (papp sComb x).get (dom_papp_sComb_one x) := rfl

@[simp, grind =] theorem papp_sComb (x : A) : papp sComb x = Part.some (sApp₁ x) :=
  Part.eq_some_iff.mpr (Part.get_mem (dom_papp_sComb_one x))

/-- Definedness $((\mathsf{s} \cdot x) \cdot y){\downarrow}$ of `papp (sApp₁ x) y`. -/
theorem dom_papp_sApp₁ (x y : A) : (papp (sApp₁ x) y).Dom := by
  have h := dom_papp_sComb x y; rwa [papp_sComb, Part.bind_some] at h

/-- Totalized binary partial application $(x, y) \mapsto (\mathsf{s} \cdot x) \cdot y$. -/
def sApp₂ (x y : A) : A := (papp (sApp₁ x) y).get (dom_papp_sApp₁ x y)

lemma sApp₂_def (x y : A) : sApp₂ x y = (papp (sApp₁ x) y).get (dom_papp_sApp₁ x y) := rfl

@[simp, grind =] theorem papp_sApp₁ (x y : A) : papp (sApp₁ x) y = Part.some (sApp₂ x y) :=
  Part.eq_some_iff.mpr (Part.get_mem (dom_papp_sApp₁ x y))

/-- Kleene directedness of `sApp₂`: if $w \in (x \cdot z) \cdot (y \cdot z)$, then
$w \in \mathrm{sApp}_2(x, y) \cdot z$. -/
theorem mem_papp_sApp₂ {x y z w : A}
    (h : w ∈ ((papp x z).bind fun u ↦ (papp y z).bind fun v ↦ papp u v)) :
    w ∈ papp (sApp₂ x y) z := by
  have hs := mem_papp_sComb h; rwa [papp_sComb, Part.bind_some, papp_sApp₁, Part.bind_some] at hs

/-- Strict partial application lifted to `Part A` operands. -/
def pappPart (u v : Part A) : Part A := u.bind fun f ↦ v.bind fun x ↦ papp f x

lemma pappPart_def (u v : Part A) :
    pappPart u v = u.bind fun f ↦ v.bind fun x ↦ papp f x := rfl

@[simp, grind =] lemma mem_pappPart_iff {u v : Part A} {w : A} :
    w ∈ pappPart u v ↔ ∃ a ∈ u, ∃ b ∈ v, w ∈ papp a b := by
  simp only [pappPart_def, Part.mem_bind_iff]

@[simp, grind =] lemma pappPart_some_some (f x : A) :
    pappPart (Part.some f) (Part.some x) = papp f x := by simp only [pappPart_def, Part.bind_some]

/-- Left-associated two-argument partial application $(f \cdot x) \cdot y$. -/
def papp₂ (f x y : A) : Part A := (papp f x).bind fun u ↦ papp u y

lemma papp₂_def (f x y : A) : papp₂ f x y = (papp f x).bind fun u ↦ papp u y := rfl

@[simp, grind =] lemma mem_papp₂_iff {f x y w : A} :
    w ∈ papp₂ f x y ↔ ∃ u ∈ papp f x, w ∈ papp u y := Part.mem_bind_iff

@[simp, grind =] theorem papp₂_kComb (x y : A) : papp₂ kComb x y = Part.some x :=
  papp_kComb_papp x y

@[simp, grind =] theorem papp₂_sComb (x y : A) : papp₂ sComb x y = Part.some (sApp₂ x y) := by
  rw [papp₂_def, papp_sComb, Part.bind_some, papp_sApp₁]

/-- Left-associated three-argument partial application $((f \cdot x) \cdot y) \cdot z$. -/
def papp₃ (f x y z : A) : Part A := (papp₂ f x y).bind fun u ↦ papp u z

lemma papp₃_def (f x y z : A) : papp₃ f x y z = (papp₂ f x y).bind fun u ↦ papp u z := rfl

@[simp, grind =] lemma mem_papp₃_iff {f x y z w : A} :
    w ∈ papp₃ f x y z ↔ ∃ u ∈ papp₂ f x y, w ∈ papp u z := Part.mem_bind_iff

@[simp, grind =] theorem papp₃_sComb (x y z : A) : papp₃ sComb x y z = papp (sApp₂ x y) z := by
  rw [papp₃_def, papp₂_sComb, Part.bind_some]

/-- Sequential left-associated partial application of $f \in A$ to an $m$-tuple. -/
def pappTuple : {m : ℕ} → A → (Fin m → A) → Part A
  | 0, f, _ => Part.some f
  | _ + 1, f, env => (pappTuple f (Fin.init env)).bind fun u ↦ papp u (env (Fin.last _))

lemma pappTuple_zero (f : A) (env : Fin 0 → A) : pappTuple f env = Part.some f := rfl

lemma pappTuple_succ {m : ℕ} (f : A) (env : Fin (m + 1) → A) :
    pappTuple f env = (pappTuple f (Fin.init env)).bind fun u ↦ papp u (env (Fin.last m)) := rfl

@[simp, grind =] lemma pappTuple_one (f x : A) : pappTuple f ![x] = papp f x := by
  rw [pappTuple_succ, pappTuple_zero, Part.bind_some]; rfl

@[simp, grind =] lemma pappTuple_two (f x y : A) : pappTuple f ![x, y] = papp₂ f x y := by
  have hinit : Fin.init ![x, y] = ![x] := by ext i; rw [Subsingleton.elim i 0]; rfl
  rw [pappTuple_succ, hinit, pappTuple_one]; rfl

@[simp, grind =] lemma pappTuple_three (f x y z : A) :
    pappTuple f ![x, y, z] = papp₃ f x y z := by
  have hinit : Fin.init ![x, y, z] = ![x, y] := by
    ext ⟨k, hk⟩; match k with | 0 => rfl | 1 => rfl
  rw [pappTuple_succ, hinit, pappTuple_two]; rfl

end PartialCombinatoryAlgebra

open PartialCombinatoryAlgebra in
/-- An elementary sub-PCA of a partial combinatory algebra `A` is a subset `carrier : Set A`
containing `kComb` and `sComb` and closed under defined partial application `papp`. -/
structure ElementarySubPCA (A : Type*) [PartialCombinatoryAlgebra A] where
  /-- Underlying subset of the elementary sub-PCA. -/
  carrier : Set A
  /-- Closure under defined partial application. -/
  papp_mem' : ∀ {x y w : A}, x ∈ carrier → y ∈ carrier → w ∈ papp x y → w ∈ carrier
  /-- Membership of the constant combinator `kComb`. -/
  kComb_mem' : kComb ∈ carrier
  /-- Membership of the substitution combinator `sComb`. -/
  sComb_mem' : sComb ∈ carrier

namespace ElementarySubPCA

open PartialCombinatoryAlgebra

variable {A : Type*} [PartialCombinatoryAlgebra A]

/-- Coercion and membership from `ElementarySubPCA A` to `Set A`. -/
instance instSetLike : SetLike (ElementarySubPCA A) A where
  coe A' := A'.carrier
  coe_injective A₁ A₂ h := by cases A₁; cases A₂; congr

@[simp] lemma mem_carrier {A' : ElementarySubPCA A} {x : A} : x ∈ A'.carrier ↔ x ∈ A' := Iff.rfl

/-- Extensionality for elementary sub-PCAs. -/
@[ext] theorem ext {A₁ A₂ : ElementarySubPCA A} (h : ∀ x, x ∈ A₁ ↔ x ∈ A₂) : A₁ = A₂ :=
  SetLike.ext h

@[simp] theorem kComb_mem (A' : ElementarySubPCA A) : (kComb : A) ∈ A' := A'.kComb_mem'

@[simp] theorem sComb_mem (A' : ElementarySubPCA A) : (sComb : A) ∈ A' := A'.sComb_mem'

/-- Closure of an elementary sub-PCA under defined binary partial application `papp`. -/
theorem papp_mem {A' : ElementarySubPCA A} {x y w : A}
    (hx : x ∈ A') (hy : y ∈ A') (hw : w ∈ papp x y) : w ∈ A' := A'.papp_mem' hx hy hw

@[simp] theorem kApp_mem {A' : ElementarySubPCA A} {x : A} (hx : x ∈ A') : kApp x ∈ A' :=
  A'.papp_mem A'.kComb_mem hx (by simp)

@[simp] theorem sApp₁_mem {A' : ElementarySubPCA A} {x : A} (hx : x ∈ A') : sApp₁ x ∈ A' :=
  A'.papp_mem A'.sComb_mem hx (by simp)

@[simp] theorem sApp₂_mem {A' : ElementarySubPCA A} {x y : A} (hx : x ∈ A') (hy : y ∈ A') :
    sApp₂ x y ∈ A' := A'.papp_mem (sApp₁_mem hx) hy (by simp)

/-- Closure of an elementary sub-PCA under `papp₂`. -/
theorem papp₂_mem {A' : ElementarySubPCA A} {f x y w : A}
    (hf : f ∈ A') (hx : x ∈ A') (hy : y ∈ A') (hw : w ∈ papp₂ f x y) : w ∈ A' := by
  rcases mem_papp₂_iff.mp hw with ⟨u, hu, hw'⟩
  exact A'.papp_mem (A'.papp_mem hf hx hu) hy hw'

/-- Closure of an elementary sub-PCA under `papp₃`. -/
theorem papp₃_mem {A' : ElementarySubPCA A} {f x y z w : A}
    (hf : f ∈ A') (hx : x ∈ A') (hy : y ∈ A') (hz : z ∈ A') (hw : w ∈ papp₃ f x y z) :
    w ∈ A' := by
  rcases mem_papp₃_iff.mp hw with ⟨u, hu, hw'⟩
  exact A'.papp_mem (A'.papp₂_mem hf hx hy hu) hz hw'

/-- Set-theoretic intersection of a family of elementary sub-PCAs. -/
instance instInfSet : InfSet (ElementarySubPCA A) where
  sInf S :=
    { carrier := ⋂ A' ∈ S, (A' : Set A)
      papp_mem' hx hy hw := by
        simp only [Set.mem_iInter] at hx hy ⊢
        exact fun A' hA' ↦ A'.papp_mem (hx A' hA') (hy A' hA') hw
      kComb_mem' := by simp only [Set.mem_iInter]; exact fun A' _ ↦ A'.kComb_mem
      sComb_mem' := by simp only [Set.mem_iInter]; exact fun A' _ ↦ A'.sComb_mem }

/-- Complete lattice structure on `ElementarySubPCA A` ordered by inclusion, with top `Set.univ`
and infima given by set-theoretic intersections. -/
instance instCompleteLattice : CompleteLattice (ElementarySubPCA A) :=
  let po : PartialOrder (ElementarySubPCA A) := .ofSetLike (ElementarySubPCA A)
  { completeLatticeOfInf (ElementarySubPCA A) (H1 := po) fun _ ↦
      ⟨fun A' hA' _ hx ↦ by
         simp only [sInf, ← mem_carrier, Set.mem_iInter] at hx; exact hx A' hA',
       fun _ hB _ hx ↦ by
         simp only [sInf, ← mem_carrier, Set.mem_iInter]; exact fun A' hA' ↦ hB hA' hx⟩ with
    top := { carrier := Set.univ, papp_mem' := fun _ _ _ ↦ trivial,
             kComb_mem' := trivial, sComb_mem' := trivial }
    le_top := fun _ _ _ ↦ trivial
    inf := fun A₁ A₂ ↦
      { carrier := (A₁ : Set A) ∩ (A₂ : Set A)
        papp_mem' := fun hx hy hw ↦ ⟨A₁.papp_mem hx.1 hy.1 hw, A₂.papp_mem hx.2 hy.2 hw⟩
        kComb_mem' := ⟨A₁.kComb_mem, A₂.kComb_mem⟩
        sComb_mem' := ⟨A₁.sComb_mem, A₂.sComb_mem⟩ }
    inf_le_left := fun _ _ _ hx ↦ hx.1
    inf_le_right := fun _ _ _ hx ↦ hx.2
    le_inf := fun _ _ _ h₁ h₂ _ hx ↦ ⟨h₁ hx, h₂ hx⟩ }

@[simp, grind =] lemma coe_top : ((⊤ : ElementarySubPCA A) : Set A) = Set.univ := rfl

@[simp] lemma mem_top (x : A) : x ∈ (⊤ : ElementarySubPCA A) := trivial

@[simp, grind =] lemma coe_inf (A₁ A₂ : ElementarySubPCA A) :
    ((A₁ ⊓ A₂ : ElementarySubPCA A) : Set A) = (A₁ : Set A) ∩ (A₂ : Set A) := rfl

@[simp, grind =] lemma mem_inf {A₁ A₂ : ElementarySubPCA A} {x : A} :
    x ∈ A₁ ⊓ A₂ ↔ x ∈ A₁ ∧ x ∈ A₂ := Iff.rfl

@[simp, grind =] lemma coe_sInf (S : Set (ElementarySubPCA A)) :
    ((sInf S : ElementarySubPCA A) : Set A) = ⋂ A' ∈ S, (A' : Set A) := rfl

@[simp, grind =] lemma mem_sInf {S : Set (ElementarySubPCA A)} {x : A} :
    x ∈ sInf S ↔ ∀ A' ∈ S, x ∈ A' := by
  rw [← SetLike.mem_coe, coe_sInf]; simp only [Set.mem_iInter, SetLike.mem_coe]

end ElementarySubPCA

namespace PartialCombinatoryAlgebra

variable {A : Type*} [PartialCombinatoryAlgebra A]

/-- Derived identity combinator $\mathsf{i} = (\mathsf{s} \cdot \mathsf{k}) \cdot \mathsf{k}$. -/
def iComb : A := sApp₂ kComb kComb

lemma iComb_def : (iComb : A) = sApp₂ kComb kComb := rfl

@[simp] theorem iComb_mem (A' : ElementarySubPCA A) : (iComb : A) ∈ A' :=
  A'.sApp₂_mem A'.kComb_mem A'.kComb_mem

/-- Reduction law $\mathsf{i} \cdot x = x$ for the identity combinator in a PCA. -/
@[simp, grind =] theorem papp_iComb (x : A) : papp iComb x = Part.some x := by
  apply Part.eq_some_iff.mpr; rw [iComb_def]; apply mem_papp_sApp₂
  simp only [papp_kComb, Part.bind_some, papp_kApp, Part.mem_some_iff]

/-- Boolean combinator $\mathsf{true} = \mathsf{k}$ in a partial combinatory algebra `A`. -/
def trueComb : A := kComb

lemma trueComb_def : (trueComb : A) = kComb := rfl

@[simp] theorem trueComb_mem (A' : ElementarySubPCA A) : (trueComb : A) ∈ A' := A'.kComb_mem

@[simp, grind =] theorem papp_trueComb (x : A) : papp trueComb x = Part.some (kApp x) :=
  papp_kComb x

@[simp, grind =] theorem papp₂_trueComb (x y : A) : papp₂ trueComb x y = Part.some x :=
  papp₂_kComb x y

/-- Boolean combinator $\mathsf{false} = \mathsf{k} \cdot \mathsf{i}$ in a PCA `A`. -/
def falseComb : A := kApp iComb

lemma falseComb_def : (falseComb : A) = kApp iComb := rfl

@[simp] theorem falseComb_mem (A' : ElementarySubPCA A) : (falseComb : A) ∈ A' :=
  A'.kApp_mem (iComb_mem A')

@[simp, grind =] theorem papp_falseComb (x : A) : papp falseComb x = Part.some iComb :=
  papp_kApp iComb x

@[simp, grind =] theorem papp₂_falseComb (x y : A) : papp₂ falseComb x y = Part.some y := by
  rw [papp₂_def, papp_falseComb, Part.bind_some, papp_iComb]

/-- A partial combinatory algebra `A` is a subsingleton if and only if `trueComb = falseComb`. -/
theorem subsingleton_iff_trueComb_eq_falseComb : Subsingleton A ↔ (trueComb : A) = falseComb := by
  refine ⟨fun h ↦ h.elim trueComb falseComb, fun htf ↦ ⟨fun x y ↦ ?_⟩⟩
  simpa using congrArg (fun c : A ↦ papp₂ c x y) htf

/-- A partial combinatory algebra `A` is a subsingleton if and only if `kComb = sComb`. -/
theorem subsingleton_iff_kComb_eq_sComb : Subsingleton A ↔ (kComb : A) = sComb := by
  refine ⟨fun h ↦ h.elim kComb sComb, fun hKS ↦ ?_⟩
  rw [subsingleton_iff_trueComb_eq_falseComb]
  have hs₁ : sApp₁ (kComb : A) = kApp kComb := by
    simpa using congrArg (fun c : A ↦ papp c kComb) hKS.symm
  have hi : (iComb : A) = kComb := by
    simpa [← iComb_def] using congrArg (fun c : A ↦ papp c kComb) hs₁
  have hf : (falseComb : A) = iComb := by
    have h : papp (kComb : A) iComb = papp iComb iComb := by rw [hi]
    simpa [← falseComb_def] using h
  rw [trueComb_def, hf, hi]

/-- In any nontrivial partial combinatory algebra, `trueComb` and `falseComb` are distinct. -/
theorem trueComb_ne_falseComb [Nontrivial A] : (trueComb : A) ≠ falseComb := fun h ↦
  @false_of_nontrivial_of_subsingleton A _ (subsingleton_iff_trueComb_eq_falseComb.mpr h)

/-- In any nontrivial partial combinatory algebra, `kComb` and `sComb` are distinct. -/
theorem kComb_ne_sComb [Nontrivial A] : (kComb : A) ≠ sComb := fun h ↦
  @false_of_nontrivial_of_subsingleton A _ (subsingleton_iff_kComb_eq_sComb.mpr h)

end PartialCombinatoryAlgebra

/-- Syntax of $n$-variable partial applicative terms over `A`. -/
inductive PCATerm (A : Type*) : ℕ → Type _
  /-- Bound variable $x_i$ indexed by $i \in \mathrm{Fin}\, n$. -/
  | var {n : ℕ} (i : Fin n) : PCATerm A n
  /-- Constant term $c_a$ for $a \in A$. -/
  | const {n : ℕ} (a : A) : PCATerm A n
  /-- Formal binary application $t_1 \cdot t_2$. -/
  | app {n : ℕ} (t₁ t₂ : PCATerm A n) : PCATerm A n
  deriving Repr

namespace PCATerm

open PartialCombinatoryAlgebra

section SyntaxAndEval

variable {A : Type*}

/-- Predicate asserting that every constant occurring in a `PCATerm` belongs to `S : Set A`. -/
def ConstsIn (S : Set A) {n : ℕ} : PCATerm A n → Prop
  | .var _ => True
  | .const a => a ∈ S
  | .app t₁ t₂ => ConstsIn S t₁ ∧ ConstsIn S t₂

@[simp, grind =] lemma constsIn_var (S : Set A) {n : ℕ} (i : Fin n) :
    (PCATerm.var i).ConstsIn S ↔ True := Iff.rfl

@[simp, grind =] lemma constsIn_const (S : Set A) {n : ℕ} (a : A) :
    (PCATerm.const a : PCATerm A n).ConstsIn S ↔ a ∈ S := Iff.rfl

@[simp, grind =] lemma constsIn_app (S : Set A) {n : ℕ} (t₁ t₂ : PCATerm A n) :
    (PCATerm.app t₁ t₂).ConstsIn S ↔ t₁.ConstsIn S ∧ t₂.ConstsIn S := Iff.rfl

end SyntaxAndEval

section BracketAbstraction

variable {A : Type*} [PartialCombinatoryAlgebra A]

/-- Strict partial evaluation of `t : PCATerm A n` at `env : Fin n → A`. -/
def eval {n : ℕ} : PCATerm A n → (Fin n → A) → Part A
  | .var i, env => Part.some (env i)
  | .const a, _ => Part.some a
  | .app t₁ t₂, env => pappPart (eval t₁ env) (eval t₂ env)

@[simp, grind =] lemma eval_var {n : ℕ} (i : Fin n) (env : Fin n → A) :
    (PCATerm.var i).eval env = Part.some (env i) := rfl

@[simp, grind =] lemma eval_const {n : ℕ} (a : A) (env : Fin n → A) :
    (PCATerm.const a : PCATerm A n).eval env = Part.some a := rfl

@[simp, grind =] lemma eval_app {n : ℕ} (t₁ t₂ : PCATerm A n) (env : Fin n → A) :
    (PCATerm.app t₁ t₂).eval env = pappPart (t₁.eval env) (t₂.eval env) := rfl

/-- Evaluating a `PCATerm` with constants and environment in `A'` stays in `A'` when defined. -/
theorem eval_mem {n : ℕ} {A' : ElementarySubPCA A} {t : PCATerm A n} {env : Fin n → A} {w : A}
    (ht : t.ConstsIn A') (henv : ∀ i, env i ∈ A') (hw : w ∈ t.eval env) : w ∈ A' := by
  induction t generalizing w with
  | var i => rw [eval_var, Part.mem_some_iff] at hw; exact hw ▸ henv i
  | const _ => rw [eval_const, Part.mem_some_iff] at hw; exact hw ▸ SetLike.mem_coe.mp ht
  | app _ _ ih₁ ih₂ =>
    rcases mem_pappPart_iff.mp hw with ⟨u, hu, v, hv, hw'⟩
    exact A'.papp_mem (ih₁ ht.1 hu) (ih₂ ht.2 hv) hw'

/-- Single-step bracket abstraction $[x_n]\, t$ eliminating `Fin.last n` from
`PCATerm A (n + 1)`. -/
def abstractLast {n : ℕ} : PCATerm A (n + 1) → PCATerm A n
  | .var j =>
    if h : j = Fin.last n then .const iComb else .app (.const kComb) (.var (j.castPred h))
  | .const a => .app (.const kComb) (.const a)
  | .app t₁ t₂ => .app (.app (.const sComb) t₁.abstractLast) t₂.abstractLast

@[simp, grind =] lemma abstractLast_var_last {n : ℕ} :
    (PCATerm.var (Fin.last n) : PCATerm A (n + 1)).abstractLast = .const iComb := by
  simp only [abstractLast, ↓reduceDIte]

@[simp, grind =] lemma abstractLast_var_castSucc {n : ℕ} (i : Fin n) :
    (PCATerm.var i.castSucc : PCATerm A (n + 1)).abstractLast = .app (.const kComb) (.var i) := by
  simp only [abstractLast, Fin.castSucc_ne_last, ↓reduceDIte, Fin.castPred_castSucc]

@[simp, grind =] lemma abstractLast_const {n : ℕ} (a : A) :
    (PCATerm.const a : PCATerm A (n + 1)).abstractLast = .app (.const kComb) (.const a) := rfl

@[simp, grind =] lemma abstractLast_app {n : ℕ} (t₁ t₂ : PCATerm A (n + 1)) :
    (PCATerm.app t₁ t₂).abstractLast =
      .app (.app (.const sComb) t₁.abstractLast) t₂.abstractLast := rfl

/-- Unconditional definedness: `(t.abstractLast.eval init).Dom` holds for every `init`. -/
theorem dom_eval_abstractLast {n : ℕ} (t : PCATerm A (n + 1)) (init : Fin n → A) :
    (t.abstractLast.eval init).Dom := by
  induction t with
  | var j =>
    by_cases h : j = Fin.last n
    · subst h; simp only [abstractLast_var_last, eval_const, Part.some_dom]
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr h
      simp only [abstractLast_var_castSucc, eval_app, eval_const, eval_var, pappPart_some_some,
        papp_kComb, Part.some_dom]
  | const _ =>
    simp only [abstractLast_const, eval_app, eval_const, pappPart_some_some, papp_kComb,
      Part.some_dom]
  | app _ _ ih₁ ih₂ =>
    obtain ⟨u₁, hu₁⟩ := Part.dom_iff_mem.mp ih₁; obtain ⟨u₂, hu₂⟩ := Part.dom_iff_mem.mp ih₂
    simp only [abstractLast_app, eval_app, eval_const, Part.eq_some_iff.mpr hu₁,
      Part.eq_some_iff.mpr hu₂, pappPart_some_some, papp_sComb, papp_sApp₁, Part.some_dom]

/-- Single-step bracket abstraction preserves constants in any elementary sub-PCA `A'`. -/
theorem constsIn_abstractLast {n : ℕ} {A' : ElementarySubPCA A} {t : PCATerm A (n + 1)}
    (ht : t.ConstsIn A') : t.abstractLast.ConstsIn A' := by
  induction t with
  | var j =>
    by_cases h : j = Fin.last n
    · subst h; rw [abstractLast_var_last]; exact iComb_mem A'
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr h
      rw [abstractLast_var_castSucc]; exact ⟨A'.kComb_mem, trivial⟩
  | const _ => exact ⟨A'.kComb_mem, ht⟩
  | app _ _ ih₁ ih₂ => exact ⟨⟨A'.sComb_mem, ih₁ ht.1⟩, ih₂ ht.2⟩

/-- Single-step combinatory completeness: if $w \in \llbracket t \rrbracket(\mathrm{init}, x)$,
then $w \in \llbracket [x_n] t \rrbracket(\mathrm{init}) \cdot x$. -/
theorem mem_eval_abstractLast_papp {n : ℕ} {t : PCATerm A (n + 1)} {init : Fin n → A} {x w : A}
    (hw : w ∈ t.eval (Fin.snoc init x)) :
    w ∈ (t.abstractLast.eval init).bind (fun f ↦ papp f x) := by
  induction t generalizing w with
  | var j =>
    by_cases h : j = Fin.last n
    · subst h; simp only [eval_var, Fin.snoc_last, Part.mem_some_iff] at hw; subst hw
      simp only [abstractLast_var_last, eval_const, Part.bind_some, papp_iComb, Part.mem_some_iff]
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr h
      simp only [eval_var, Fin.snoc_castSucc, Part.mem_some_iff] at hw; subst hw
      simp only [abstractLast_var_castSucc, eval_app, eval_const, eval_var, pappPart_some_some,
        papp_kComb, Part.bind_some, papp_kApp, Part.mem_some_iff]
  | const _ =>
    simp only [eval_const, Part.mem_some_iff] at hw; subst hw
    simp only [abstractLast_const, eval_app, eval_const, pappPart_some_some, papp_kComb,
      Part.bind_some, papp_kApp, Part.mem_some_iff]
  | app t₁ t₂ ih₁ ih₂ =>
    rcases mem_pappPart_iff.mp hw with ⟨v₁, hv₁, v₂, hv₂, hw'⟩
    obtain ⟨u₁, hu₁⟩ := Part.dom_iff_mem.mp (dom_eval_abstractLast t₁ init)
    obtain ⟨u₂, hu₂⟩ := Part.dom_iff_mem.mp (dom_eval_abstractLast t₂ init)
    have hv₁' : v₁ ∈ papp u₁ x := by
      have h₁ := ih₁ hv₁; rwa [Part.eq_some_iff.mpr hu₁, Part.bind_some] at h₁
    have hv₂' : v₂ ∈ papp u₂ x := by
      have h₂ := ih₂ hv₂; rwa [Part.eq_some_iff.mpr hu₂, Part.bind_some] at h₂
    simp only [abstractLast_app, eval_app, eval_const, Part.eq_some_iff.mpr hu₁,
      Part.eq_some_iff.mpr hu₂, pappPart_some_some, papp_sComb, papp_sApp₁, Part.bind_some]
    exact mem_papp_sApp₂ (Part.mem_bind_iff.mpr ⟨v₁, hv₁', Part.mem_bind_iff.mpr ⟨v₂, hv₂', hw'⟩⟩)

/-- Iterated $(n + 1)$-variable bracket abstraction compiling `PCATerm A (n + 1)` to `A`. -/
def compile : {n : ℕ} → PCATerm A (n + 1) → A
  | 0, t => (t.abstractLast.eval Fin.elim0).get (dom_eval_abstractLast t Fin.elim0)
  | _ + 1, t => t.abstractLast.compile

@[simp, grind =] lemma compile_zero (t : PCATerm A 1) :
    t.compile = (t.abstractLast.eval Fin.elim0).get (dom_eval_abstractLast t Fin.elim0) := rfl

@[simp, grind =] lemma compile_succ {n : ℕ} (t : PCATerm A (n + 2)) :
    t.compile = t.abstractLast.compile := rfl

/-- Compiling a `PCATerm` with constants in `A'` produces a combinator in `A'`. -/
theorem compile_mem {n : ℕ} {A' : ElementarySubPCA A} {t : PCATerm A (n + 1)}
    (ht : t.ConstsIn A') : t.compile ∈ A' := by
  induction n with
  | zero =>
    exact eval_mem (constsIn_abstractLast ht) (fun i ↦ Fin.elim0 i)
      (Part.get_mem (dom_eval_abstractLast t Fin.elim0))
  | succ _ ih => exact ih (constsIn_abstractLast ht)

private theorem compile_sound_aux :
    ∀ {n : ℕ} (t : PCATerm A (n + 1)),
      (∀ init : Fin n → A, pappTuple t.compile init = t.abstractLast.eval init) ∧
      (∀ (env : Fin (n + 1) → A) {w : A}, w ∈ t.eval env → w ∈ pappTuple t.compile env)
  | 0, t => by
    refine ⟨fun init ↦ ?_, fun env w hw ↦ ?_⟩
    · rw [pappTuple_zero, Subsingleton.elim init Fin.elim0, compile_zero]
      exact (Part.eq_some_iff.mpr (Part.get_mem (dom_eval_abstractLast t Fin.elim0))).symm
    · rw [← Fin.snoc_init_self env, Subsingleton.elim (Fin.init env) Fin.elim0] at hw
      have hm := mem_eval_abstractLast_papp hw
      rwa [Part.eq_some_iff.mpr (Part.get_mem (dom_eval_abstractLast t Fin.elim0)),
        Part.bind_some, ← Part.bind_some (f := fun u ↦ papp u _), ← pappTuple_zero _ (Fin.init env),
        ← pappTuple_succ] at hm
  | n + 1, t => by
    obtain ⟨_, ihMem⟩ := compile_sound_aux t.abstractLast
    have hInit : ∀ init : Fin (n + 1) → A,
        pappTuple t.compile init = t.abstractLast.eval init := fun init ↦ by
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp (dom_eval_abstractLast t init)
      rw [compile_succ, Part.eq_some_iff.mpr (ihMem init hv), Part.eq_some_iff.mpr hv]
    refine ⟨hInit, fun env w hw ↦ ?_⟩
    rw [← Fin.snoc_init_self env] at hw
    have hm := mem_eval_abstractLast_papp hw
    rwa [← hInit (Fin.init env), ← pappTuple_succ] at hm

/-- Applying `t.compile` to `init : Fin n → A` equals evaluating `t.abstractLast` at `init`. -/
theorem pappTuple_compile_eq_eval_abstractLast {n : ℕ} (t : PCATerm A (n + 1))
    (init : Fin n → A) : pappTuple t.compile init = t.abstractLast.eval init :=
  (compile_sound_aux t).1 init

/-- Unconditional intermediate definedness up to $n$ arguments for `t : PCATerm A (n + 1)`. -/
theorem dom_pappTuple_compile {n : ℕ} (t : PCATerm A (n + 1)) (init : Fin n → A) :
    (pappTuple t.compile init).Dom := by
  rw [pappTuple_compile_eq_eval_abstractLast]; exact dom_eval_abstractLast t init

/-- Multivariable combinatory completeness on the $(n + 1)$-st argument. -/
theorem mem_pappTuple_compile {n : ℕ} {t : PCATerm A (n + 1)} {env : Fin (n + 1) → A} {w : A}
    (hw : w ∈ t.eval env) : w ∈ pappTuple t.compile env := (compile_sound_aux t).2 env hw

/-- When `(t.eval env).Dom` holds, `pappTuple t.compile env = t.eval env`. -/
theorem pappTuple_compile_eq_of_dom {n : ℕ} {t : PCATerm A (n + 1)} {env : Fin (n + 1) → A}
    (h : (t.eval env).Dom) : pappTuple t.compile env = t.eval env := by
  obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp h
  rw [Part.eq_some_iff.mpr hw, Part.eq_some_iff.mpr (mem_pappTuple_compile hw)]

end BracketAbstraction

end PCATerm

namespace PartialCombinatoryAlgebra

variable {A : Type*} [PartialCombinatoryAlgebra A]

/-- Compiles a $1$-variable partial applicative term `t : PCATerm A 1` to $[x_0]\, t \in A$. -/
def abst₁ (t : PCATerm A 1) : A := t.compile

lemma abst₁_def (t : PCATerm A 1) : abst₁ t = t.compile := rfl

/-- Membership of `abst₁ t` in an elementary sub-PCA containing the constants of `t`. -/
theorem abst₁_mem {A' : ElementarySubPCA A} {t : PCATerm A 1} (ht : t.ConstsIn A') :
    abst₁ t ∈ A' := t.compile_mem ht

/-- Single-variable combinatory completeness for `abst₁`. -/
theorem mem_papp_abst₁ {t : PCATerm A 1} {x w : A} (hw : w ∈ t.eval ![x]) :
    w ∈ papp (abst₁ t) x := by
  simpa only [abst₁_def, pappTuple_one] using t.mem_pappTuple_compile hw

/-- Equality form of `abst₁` evaluation when `(t.eval ![x]).Dom` holds. -/
theorem papp_abst₁_eq_of_dom {t : PCATerm A 1} {x : A} (h : (t.eval ![x]).Dom) :
    papp (abst₁ t) x = t.eval ![x] := by
  simpa only [abst₁_def, pappTuple_one] using t.pappTuple_compile_eq_of_dom h

/-- Compiles a $2$-variable term `t : PCATerm A 2` to $[x_0, x_1]\, t \in A$. -/
def abst₂ (t : PCATerm A 2) : A := t.compile

lemma abst₂_def (t : PCATerm A 2) : abst₂ t = t.compile := rfl

/-- Applying `abst₂ t` to its first argument is unconditionally defined. -/
theorem dom_papp_abst₂ (t : PCATerm A 2) (x : A) : (papp (abst₂ t) x).Dom := by
  simpa only [abst₂_def, pappTuple_one] using t.dom_pappTuple_compile ![x]

/-- Totalized intermediate application $(\mathrm{abst}_2(t)) \cdot x \in A$. -/
def abst₂App₁ (t : PCATerm A 2) (x : A) : A := (papp (abst₂ t) x).get (dom_papp_abst₂ t x)

lemma abst₂App₁_def (t : PCATerm A 2) (x : A) :
    abst₂App₁ t x = (papp (abst₂ t) x).get (dom_papp_abst₂ t x) := rfl

@[simp, grind =] theorem papp_abst₂ (t : PCATerm A 2) (x : A) :
    papp (abst₂ t) x = Part.some (abst₂App₁ t x) :=
  Part.eq_some_iff.mpr (Part.get_mem (dom_papp_abst₂ t x))

/-- Membership of `abst₂ t` in an elementary sub-PCA containing the constants of `t`. -/
theorem abst₂_mem {A' : ElementarySubPCA A} {t : PCATerm A 2} (ht : t.ConstsIn A') :
    abst₂ t ∈ A' := t.compile_mem ht

/-- Membership of `abst₂App₁ t x` in an elementary sub-PCA. -/
theorem abst₂App₁_mem {A' : ElementarySubPCA A} {t : PCATerm A 2} {x : A}
    (ht : t.ConstsIn A') (hx : x ∈ A') : abst₂App₁ t x ∈ A' :=
  A'.papp_mem (abst₂_mem ht) hx (by simp)

/-- Two-variable combinatory completeness for `abst₂` via `papp₂`. -/
theorem mem_papp₂_abst₂ {t : PCATerm A 2} {x y w : A} (hw : w ∈ t.eval ![x, y]) :
    w ∈ papp₂ (abst₂ t) x y := by
  simpa only [abst₂_def, pappTuple_two] using t.mem_pappTuple_compile hw

/-- Two-variable combinatory completeness for `abst₂App₁`. -/
theorem mem_papp_abst₂App₁ {t : PCATerm A 2} {x y w : A} (hw : w ∈ t.eval ![x, y]) :
    w ∈ papp (abst₂App₁ t x) y := by
  have hm := mem_papp₂_abst₂ hw; rwa [papp₂_def, papp_abst₂, Part.bind_some] at hm

/-- Equality form of `abst₂` evaluation when `(t.eval ![x, y]).Dom` holds. -/
theorem papp₂_abst₂_eq_of_dom {t : PCATerm A 2} {x y : A} (h : (t.eval ![x, y]).Dom) :
    papp₂ (abst₂ t) x y = t.eval ![x, y] := by
  simpa only [abst₂_def, pappTuple_two] using t.pappTuple_compile_eq_of_dom h

/-- Compiles a $3$-variable term `t : PCATerm A 3` to $[x_0, x_1, x_2]\, t \in A$. -/
def abst₃ (t : PCATerm A 3) : A := t.compile

lemma abst₃_def (t : PCATerm A 3) : abst₃ t = t.compile := rfl

/-- Applying `abst₃ t` to its first argument is unconditionally defined. -/
theorem dom_papp_abst₃ (t : PCATerm A 3) (x : A) : (papp (abst₃ t) x).Dom := by
  have hdom := t.dom_pappTuple_compile ![x, kComb]; rw [pappTuple_two, papp₂_def] at hdom
  obtain ⟨_, hw⟩ := Part.dom_iff_mem.mp hdom; obtain ⟨u, hu, _⟩ := Part.mem_bind_iff.mp hw
  exact Part.dom_iff_mem.mpr ⟨u, hu⟩

/-- Totalized first intermediate application $(\mathrm{abst}_3(t)) \cdot x \in A$. -/
def abst₃App₁ (t : PCATerm A 3) (x : A) : A := (papp (abst₃ t) x).get (dom_papp_abst₃ t x)

lemma abst₃App₁_def (t : PCATerm A 3) (x : A) :
    abst₃App₁ t x = (papp (abst₃ t) x).get (dom_papp_abst₃ t x) := rfl

@[simp, grind =] theorem papp_abst₃ (t : PCATerm A 3) (x : A) :
    papp (abst₃ t) x = Part.some (abst₃App₁ t x) :=
  Part.eq_some_iff.mpr (Part.get_mem (dom_papp_abst₃ t x))

/-- Applying `abst₃App₁ t x` to a second argument `y` is unconditionally defined. -/
theorem dom_papp_abst₃App₁ (t : PCATerm A 3) (x y : A) : (papp (abst₃App₁ t x) y).Dom := by
  have hdom := t.dom_pappTuple_compile ![x, y]
  rwa [pappTuple_two, papp₂_def, ← abst₃_def, papp_abst₃, Part.bind_some] at hdom

/-- Totalized second intermediate application $((\mathrm{abst}_3(t)) \cdot x) \cdot y \in A$. -/
def abst₃App₂ (t : PCATerm A 3) (x y : A) : A :=
  (papp (abst₃App₁ t x) y).get (dom_papp_abst₃App₁ t x y)

lemma abst₃App₂_def (t : PCATerm A 3) (x y : A) :
    abst₃App₂ t x y = (papp (abst₃App₁ t x) y).get (dom_papp_abst₃App₁ t x y) := rfl

@[simp, grind =] theorem papp_abst₃App₁ (t : PCATerm A 3) (x y : A) :
    papp (abst₃App₁ t x) y = Part.some (abst₃App₂ t x y) :=
  Part.eq_some_iff.mpr (Part.get_mem (dom_papp_abst₃App₁ t x y))

@[simp, grind =] theorem papp₂_abst₃ (t : PCATerm A 3) (x y : A) :
    papp₂ (abst₃ t) x y = Part.some (abst₃App₂ t x y) := by
  rw [papp₂_def, papp_abst₃, Part.bind_some, papp_abst₃App₁]

/-- Membership of `abst₃ t` in an elementary sub-PCA containing the constants of `t`. -/
theorem abst₃_mem {A' : ElementarySubPCA A} {t : PCATerm A 3} (ht : t.ConstsIn A') :
    abst₃ t ∈ A' := t.compile_mem ht

/-- Membership of `abst₃App₁ t x` in an elementary sub-PCA. -/
theorem abst₃App₁_mem {A' : ElementarySubPCA A} {t : PCATerm A 3} {x : A}
    (ht : t.ConstsIn A') (hx : x ∈ A') : abst₃App₁ t x ∈ A' :=
  A'.papp_mem (abst₃_mem ht) hx (by simp)

/-- Membership of `abst₃App₂ t x y` in an elementary sub-PCA. -/
theorem abst₃App₂_mem {A' : ElementarySubPCA A} {t : PCATerm A 3} {x y : A}
    (ht : t.ConstsIn A') (hx : x ∈ A') (hy : y ∈ A') : abst₃App₂ t x y ∈ A' :=
  A'.papp_mem (abst₃App₁_mem ht hx) hy (by simp)

/-- Three-variable combinatory completeness for `abst₃` via `papp₃`. -/
theorem mem_papp₃_abst₃ {t : PCATerm A 3} {x y z w : A} (hw : w ∈ t.eval ![x, y, z]) :
    w ∈ papp₃ (abst₃ t) x y z := by
  simpa only [abst₃_def, pappTuple_three] using t.mem_pappTuple_compile hw

/-- Three-variable combinatory completeness for `abst₃App₂`. -/
theorem mem_papp_abst₃App₂ {t : PCATerm A 3} {x y z w : A} (hw : w ∈ t.eval ![x, y, z]) :
    w ∈ papp (abst₃App₂ t x y) z := by
  have hm := mem_papp₃_abst₃ hw; rwa [papp₃_def, papp₂_abst₃, Part.bind_some] at hm

/-- Equality form of `abst₃` evaluation when `(t.eval ![x, y, z]).Dom` holds. -/
theorem papp₃_abst₃_eq_of_dom {t : PCATerm A 3} {x y z : A} (h : (t.eval ![x, y, z]).Dom) :
    papp₃ (abst₃ t) x y z = t.eval ![x, y, z] := by
  simpa only [abst₃_def, pappTuple_three] using t.pappTuple_compile_eq_of_dom h

/-- Two-argument $\eta$-expansion $\ell_{\eta} = [x, y]\, (\ell \cdot x) \cdot y$. -/
def etaExpand₂ (ℓ : A) : A := abst₂ (.app (.app (.const ℓ) (.var 0)) (.var 1))

lemma etaExpand₂_def (ℓ : A) :
    etaExpand₂ ℓ = abst₂ (.app (.app (.const ℓ) (.var 0)) (.var 1)) := rfl

/-- Membership of `etaExpand₂ ℓ` in any elementary sub-PCA containing `ℓ`. -/
theorem etaExpand₂_mem {A' : ElementarySubPCA A} {ℓ : A} (hℓ : ℓ ∈ A') : etaExpand₂ ℓ ∈ A' :=
  abst₂_mem (by simp [hℓ])

/-- Unconditional first-argument totality of `etaExpand₂ ℓ`. -/
theorem dom_papp_etaExpand₂ (ℓ a : A) : (papp (etaExpand₂ ℓ) a).Dom := dom_papp_abst₂ _ a

/-- Directedness of two-argument $\eta$-expansion: $w \in (\ell \cdot a) \cdot b$ implies
$w \in (\ell_{\eta} \cdot a) \cdot b$. -/
theorem mem_papp₂_etaExpand₂ {ℓ a b w : A} (hw : w ∈ papp₂ ℓ a b) :
    w ∈ papp₂ (etaExpand₂ ℓ) a b := by
  rcases mem_papp₂_iff.mp hw with ⟨u, hu, hw'⟩; apply mem_papp₂_abst₂
  simp only [PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, pappPart_some_some]
  exact mem_pappPart_iff.mpr ⟨u, hu, b, Part.mem_some b, hw'⟩

/-- The composition combinator $\mathsf{b} = [f, g, x]\, f \cdot (g \cdot x) \in A$. -/
def bComb : A := abst₃ (.app (.var 0) (.app (.var 1) (.var 2)))

lemma bComb_def : (bComb : A) = abst₃ (.app (.var 0) (.app (.var 1) (.var 2))) := rfl

/-- Total binary composition operator $(f, g) \mapsto (\mathsf{b} \cdot f) \cdot g \in A$. -/
def bCombApp₂ (f g : A) : A := abst₃App₂ (.app (.var 0) (.app (.var 1) (.var 2))) f g

lemma bCombApp₂_def (f g : A) :
    bCombApp₂ f g = abst₃App₂ (.app (.var 0) (.app (.var 1) (.var 2))) f g := rfl

@[simp] theorem bComb_mem (A' : ElementarySubPCA A) : (bComb : A) ∈ A' := abst₃_mem (by simp)

@[simp] theorem bCombApp₂_mem {A' : ElementarySubPCA A} {f g : A} (hf : f ∈ A') (hg : g ∈ A') :
    bCombApp₂ f g ∈ A' := abst₃App₂_mem (by simp) hf hg

@[simp, grind =] theorem papp₂_bComb (f g : A) :
    papp₂ bComb f g = Part.some (bCombApp₂ f g) := papp₂_abst₃ _ f g

/-- Composition law: $u \in g \cdot x$ and $w \in f \cdot u$ imply
$w \in \mathrm{bCombApp}_2(f, g) \cdot x$. -/
theorem mem_papp_bCombApp₂ {f g x u w : A} (hu : u ∈ papp g x) (hw : w ∈ papp f u) :
    w ∈ papp (bCombApp₂ f g) x := by
  apply mem_papp_abst₃App₂
  simp only [PCATerm.eval_app, PCATerm.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, pappPart_some_some]
  exact mem_pappPart_iff.mpr ⟨f, Part.mem_some f, u, hu, hw⟩

/-- The pairing combinator $\mathsf{pair} = [x, y, z]\, (z \cdot x) \cdot y \in A$. -/
def pairComb : A := abst₃ (.app (.app (.var 2) (.var 0)) (.var 1))

lemma pairComb_def : (pairComb : A) = abst₃ (.app (.app (.var 2) (.var 0)) (.var 1)) := rfl

/-- Total binary pairing $\langle x, y \rangle = (\mathsf{pair} \cdot x) \cdot y \in A$. -/
def pair (x y : A) : A := abst₃App₂ (.app (.app (.var 2) (.var 0)) (.var 1)) x y

lemma pair_def (x y : A) : pair x y = abst₃App₂ (.app (.app (.var 2) (.var 0)) (.var 1)) x y := rfl

@[simp] theorem pairComb_mem (A' : ElementarySubPCA A) : (pairComb : A) ∈ A' :=
  abst₃_mem (by simp)

@[simp] theorem pair_mem {A' : ElementarySubPCA A} {x y : A} (hx : x ∈ A') (hy : y ∈ A') :
    pair x y ∈ A' := abst₃App₂_mem (by simp) hx hy

@[simp, grind =] theorem papp₂_pairComb (x y : A) : papp₂ pairComb x y = Part.some (pair x y) :=
  papp₂_abst₃ _ x y

/-- Applying $\langle x, y \rangle$ to a selector $z$ dominates $(z \cdot x) \cdot y$. -/
theorem mem_papp_pair {x y z w : A} (hw : w ∈ papp₂ z x y) : w ∈ papp (pair x y) z := by
  rcases mem_papp₂_iff.mp hw with ⟨u, hu, hw'⟩; apply mem_papp_abst₃App₂
  simp only [PCATerm.eval_app, PCATerm.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, pappPart_some_some]
  exact mem_pappPart_iff.mpr ⟨u, hu, y, Part.mem_some y, hw'⟩

/-- First projection combinator $\mathsf{fst} = [p]\, p \cdot c_{\mathsf{true}} \in A$. -/
def fstComb : A := abst₁ (.app (.var 0) (.const trueComb))

lemma fstComb_def : (fstComb : A) = abst₁ (.app (.var 0) (.const trueComb)) := rfl

/-- Second projection combinator $\mathsf{snd} = [p]\, p \cdot c_{\mathsf{false}} \in A$. -/
def sndComb : A := abst₁ (.app (.var 0) (.const falseComb))

lemma sndComb_def : (sndComb : A) = abst₁ (.app (.var 0) (.const falseComb)) := rfl

@[simp] theorem fstComb_mem (A' : ElementarySubPCA A) : (fstComb : A) ∈ A' := abst₁_mem (by simp)

@[simp] theorem sndComb_mem (A' : ElementarySubPCA A) : (sndComb : A) ∈ A' := abst₁_mem (by simp)

/-- First projection identity $\mathsf{fst} \cdot \langle x, y \rangle = x$. -/
@[simp, grind =] theorem papp_fstComb_pair (x y : A) : papp fstComb (pair x y) = Part.some x := by
  apply Part.eq_some_iff.mpr; apply mem_papp_abst₁
  simp only [PCATerm.eval_app, PCATerm.eval_var, PCATerm.eval_const, Matrix.cons_val_zero,
    pappPart_some_some]; exact mem_papp_pair (by simp)

/-- Second projection identity $\mathsf{snd} \cdot \langle x, y \rangle = y$. -/
@[simp, grind =] theorem papp_sndComb_pair (x y : A) : papp sndComb (pair x y) = Part.some y := by
  apply Part.eq_some_iff.mpr; apply mem_papp_abst₁
  simp only [PCATerm.eval_app, PCATerm.eval_var, PCATerm.eval_const, Matrix.cons_val_zero,
    pappPart_some_some]; exact mem_papp_pair (by simp)

/-- Injectivity of total pairing $(x, y) \mapsto \langle x, y \rangle$ on $A \times A$. -/
theorem pair_injective : Function.Injective2 (pair : A → A → A) := fun _ _ _ _ h ↦
  ⟨by simpa using congrArg (papp fstComb) h, by simpa using congrArg (papp sndComb) h⟩

@[simp, grind =] theorem pair_eq_pair_iff {x₁ y₁ x₂ y₂ : A} :
    pair x₁ y₁ = pair x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := pair_injective.eq_iff

/-- Curry numerals $\overline{n} \in A$: $\overline{0} = \mathsf{i}$ and
$\overline{n + 1} = \langle \mathsf{false}, \overline{n} \rangle$. -/
def numeral : ℕ → A
  | 0 => iComb
  | n + 1 => pair falseComb (numeral n)

lemma numeral_zero : (numeral 0 : A) = iComb := rfl

lemma numeral_succ (n : ℕ) : (numeral (n + 1) : A) = pair falseComb (numeral n) := rfl

@[simp] theorem numeral_mem (A' : ElementarySubPCA A) (n : ℕ) : (numeral n : A) ∈ A' := by
  induction n with | zero => exact iComb_mem A' | succ _ ih => exact pair_mem (falseComb_mem A') ih

/-- Zero-test combinator $\mathsf{zero} = [m]\, m \cdot c_{\mathsf{true}} \in A$. -/
def isZeroComb : A := abst₁ (.app (.var 0) (.const trueComb))

lemma isZeroComb_def : (isZeroComb : A) = abst₁ (.app (.var 0) (.const trueComb)) := rfl

@[simp] theorem isZeroComb_mem (A' : ElementarySubPCA A) : (isZeroComb : A) ∈ A' :=
  abst₁_mem (by simp)

/-- Zero-test evaluation on $\overline{0}$: $\mathsf{zero} \cdot \overline{0} = \mathsf{true}$. -/
@[simp, grind =] theorem papp_isZeroComb_zero :
    papp isZeroComb (numeral 0 : A) = Part.some trueComb := by
  apply Part.eq_some_iff.mpr; apply mem_papp_abst₁
  simp only [numeral_zero, PCATerm.eval_app, PCATerm.eval_var, PCATerm.eval_const,
    Matrix.cons_val_zero, pappPart_some_some, papp_iComb, Part.mem_some_iff]

/-- Zero-test evaluation on $\overline{n + 1}$:
$\mathsf{zero} \cdot \overline{n + 1} = \mathsf{false}$. -/
@[simp, grind =] theorem papp_isZeroComb_succ (n : ℕ) :
    papp isZeroComb (numeral (n + 1) : A) = Part.some falseComb := by
  rw [isZeroComb_def, ← fstComb_def, numeral_succ, papp_fstComb_pair]

/-- Thunked zero-branching combinator $\mathsf{branch}_0 \in A$. -/
def branchZeroComb : A :=
  abst₃ (.app (.app (.app (.app (.const isZeroComb) (.var 0)) (.var 1)) (.var 2)) (.const iComb))

lemma branchZeroComb_def :
    (branchZeroComb : A) =
      abst₃ (.app (.app (.app (.app (.const isZeroComb) (.var 0)) (.var 1)) (.var 2))
        (.const iComb)) := rfl

@[simp] theorem branchZeroComb_mem (A' : ElementarySubPCA A) : (branchZeroComb : A) ∈ A' :=
  abst₃_mem (by simp)

/-- Unconditional first-argument definedness of `branchZeroComb`. -/
theorem dom_papp_branchZeroComb (m : A) : (papp branchZeroComb m).Dom := dom_papp_abst₃ _ m

/-- Unconditional two-argument definedness of `branchZeroComb`. -/
theorem dom_papp₂_branchZeroComb (m f : A) : (papp₂ branchZeroComb m f).Dom := by
  rw [branchZeroComb_def, papp₂_abst₃]; exact Part.some_dom _

/-- Zero-branch directedness: $w \in f \cdot \mathsf{i} \implies
w \in ((\mathsf{branch}_0 \cdot \overline{0}) \cdot f) \cdot g$. -/
theorem mem_papp₃_branchZeroComb_zero {f g w : A} (hw : w ∈ papp f iComb) :
    w ∈ papp₃ branchZeroComb (numeral 0) f g := by
  apply mem_papp₃_abst₃
  simp only [PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, pappPart_some_some, papp_isZeroComb_zero,
    papp_trueComb, papp_kApp]; exact hw

/-- Successor-branch directedness: $w \in g \cdot \mathsf{i} \implies
w \in ((\mathsf{branch}_0 \cdot \overline{n + 1}) \cdot f) \cdot g$. -/
theorem mem_papp₃_branchZeroComb_succ {n : ℕ} {f g w : A} (hw : w ∈ papp g iComb) :
    w ∈ papp₃ branchZeroComb (numeral (n + 1)) f g := by
  apply mem_papp₃_abst₃
  simp only [PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, pappPart_some_some, papp_isZeroComb_succ,
    papp_falseComb, papp_iComb]; exact hw

/-- Exact zero-branch evaluation of `branchZeroComb` when `(papp f iComb).Dom` holds. -/
theorem papp₃_branchZeroComb_zero_of_dom {f : A} (g : A) (hf : (papp f iComb).Dom) :
    papp₃ branchZeroComb (numeral 0) f g = papp f iComb := by
  obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp hf
  rw [Part.eq_some_iff.mpr hw, Part.eq_some_iff.mpr (mem_papp₃_branchZeroComb_zero hw)]

/-- Exact successor-branch evaluation of `branchZeroComb` when `(papp g iComb).Dom` holds. -/
theorem papp₃_branchZeroComb_succ_of_dom (n : ℕ) (f : A) {g : A} (hg : (papp g iComb).Dom) :
    papp₃ branchZeroComb (numeral (n + 1)) f g = papp g iComb := by
  obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp hg
  rw [Part.eq_some_iff.mpr hw, Part.eq_some_iff.mpr (mem_papp₃_branchZeroComb_succ hw)]

/-- The successor combinator $\mathsf{succ} = \mathsf{pair} \cdot \mathsf{false} \in A$. -/
def succComb : A := abst₃App₁ (.app (.app (.var 2) (.var 0)) (.var 1)) falseComb

lemma succComb_def :
    (succComb : A) = abst₃App₁ (.app (.app (.var 2) (.var 0)) (.var 1)) falseComb := rfl

@[simp] theorem succComb_mem (A' : ElementarySubPCA A) : (succComb : A) ∈ A' :=
  abst₃App₁_mem (by simp) (falseComb_mem A')

@[simp, grind =] theorem papp_succComb (x : A) :
    papp succComb x = Part.some (pair falseComb x) := by
  rw [succComb_def, papp_abst₃App₁, pair_def]

/-- Successor evaluation on Curry numerals: $\mathsf{succ} \cdot \overline{n} =
\overline{n + 1}$. -/
theorem papp_succComb_numeral (n : ℕ) :
    papp succComb (numeral n : A) = Part.some (numeral (n + 1)) := by
  rw [papp_succComb, numeral_succ]

/-- Totalized predecessor combinator $\mathsf{pred} \in A$. -/
def predComb : A :=
  abst₁ (.app (.app (.app (.const isZeroComb) (.var 0)) (.const iComb))
    (.app (.const sndComb) (.var 0)))

lemma predComb_def :
    (predComb : A) =
      abst₁ (.app (.app (.app (.const isZeroComb) (.var 0)) (.const iComb))
        (.app (.const sndComb) (.var 0))) := rfl

@[simp] theorem predComb_mem (A' : ElementarySubPCA A) : (predComb : A) ∈ A' := abst₁_mem (by simp)

/-- Predecessor evaluation at $\overline{0}$: $\mathsf{pred} \cdot \overline{0} = \overline{0}$. -/
@[simp, grind =] theorem papp_predComb_zero :
    papp predComb (numeral 0 : A) = Part.some (numeral 0) := by
  have hsnd : papp sndComb (iComb : A) = Part.some falseComb := by
    apply Part.eq_some_iff.mpr; apply mem_papp_abst₁
    simp only [PCATerm.eval_app, PCATerm.eval_var, PCATerm.eval_const, Matrix.cons_val_zero,
      pappPart_some_some, papp_iComb, Part.mem_some_iff]
  apply Part.eq_some_iff.mpr; apply mem_papp_abst₁
  simp only [PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var, Matrix.cons_val_zero,
    pappPart_some_some, papp_isZeroComb_zero, papp_trueComb]
  rw [numeral_zero, hsnd, pappPart_some_some, papp_kApp]; exact Part.mem_some iComb

/-- Predecessor evaluation at $\overline{n + 1}$:
$\mathsf{pred} \cdot \overline{n + 1} = \overline{n}$. -/
@[simp, grind =] theorem papp_predComb_succ (n : ℕ) :
    papp predComb (numeral (n + 1) : A) = Part.some (numeral n) := by
  apply Part.eq_some_iff.mpr; apply mem_papp_abst₁
  simp only [PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var, Matrix.cons_val_zero,
    pappPart_some_some, papp_isZeroComb_succ, papp_falseComb]
  rw [numeral_succ, papp_sndComb_pair, pappPart_some_some, papp_iComb]
  exact Part.mem_some (numeral n)

/-- Injectivity of Curry numerals $\mathbb{N} \to A$ in any nontrivial PCA. -/
theorem numeral_injective [Nontrivial A] : Function.Injective (numeral : ℕ → A) := by
  have h0 : ∀ k, (numeral 0 : A) ≠ numeral (k + 1) := fun k h ↦
    trueComb_ne_falseComb (by simpa using congrArg (papp isZeroComb) h)
  intro m; induction m with
  | zero => intro n h; cases n with | zero => rfl | succ k => exact (h0 k h).elim
  | succ j ih =>
    intro n h; cases n with
    | zero => exact (h0 j h.symm).elim
    | succ k => rw [numeral_succ, numeral_succ, pair_eq_pair_iff] at h; exact congrArg _ (ih h.2)

@[simp, grind =] theorem numeral_eq_numeral_iff [Nontrivial A] {m n : ℕ} :
    (numeral m : A) = numeral n ↔ m = n := numeral_injective.eq_iff

/-- Strict (call-by-value) fixed-point combinator $\mathsf{Z} \in A$. -/
def fixComb : A :=
  let w := abst₃ (.app (.app (.var 0) (.app (.var 1) (.var 1))) (.var 2))
  abst₁ (.app (.app (.const w) (.var 0)) (.app (.const w) (.var 0)))

lemma fixComb_def :
    (fixComb : A) =
      let w := abst₃ (.app (.app (.var 0) (.app (.var 1) (.var 1))) (.var 2))
      abst₁ (.app (.app (.const w) (.var 0)) (.app (.const w) (.var 0))) := rfl

/-- Totalized strict fixed-point element $e_f = \mathsf{Z} \cdot f \in A$. -/
def fixElem (f : A) : A :=
  let tW : PCATerm A 3 := .app (.app (.var 0) (.app (.var 1) (.var 1))) (.var 2)
  abst₃App₂ tW f (abst₃App₁ tW f)

lemma fixElem_def (f : A) :
    fixElem f =
      let tW : PCATerm A 3 := .app (.app (.var 0) (.app (.var 1) (.var 1))) (.var 2)
      abst₃App₂ tW f (abst₃App₁ tW f) := rfl

/-- Membership of `fixComb` in any elementary sub-PCA `A'`. -/
@[simp] theorem fixComb_mem (A' : ElementarySubPCA A) : (fixComb : A) ∈ A' := by
  have hW : (abst₃ (.app (.app (.var 0) (.app (.var 1) (.var 1))) (.var 2)) : A) ∈ A' :=
    abst₃_mem (by simp)
  exact abst₁_mem (by simp [hW])

@[simp, grind =] theorem papp_fixComb (f : A) : papp fixComb f = Part.some (fixElem f) := by
  rw [fixComb_def, fixElem_def]; apply Part.eq_some_iff.mpr; apply mem_papp_abst₁
  simp only [PCATerm.eval_app, PCATerm.eval_const, PCATerm.eval_var, Matrix.cons_val_zero,
    pappPart_some_some, papp_abst₃, papp_abst₃App₁, Part.mem_some_iff]

/-- Closure of an elementary sub-PCA under `fixElem`. -/
@[simp] theorem fixElem_mem {A' : ElementarySubPCA A} {f : A} (hf : f ∈ A') : fixElem f ∈ A' :=
  A'.papp_mem (fixComb_mem A') hf (by simp)

/-- Strict fixed-point recursion law: $w \in (f \cdot \mathrm{fixElem}(f)) \cdot v$ implies
$w \in \mathrm{fixElem}(f) \cdot v$. -/
theorem mem_papp_fixElem {f v w : A} (hw : w ∈ papp₂ f (fixElem f) v) :
    w ∈ papp (fixElem f) v := by
  rcases mem_papp₂_iff.mp hw with ⟨u, hu, hw'⟩; rw [fixElem_def]; apply mem_papp_abst₃App₂
  simp only [PCATerm.eval_app, PCATerm.eval_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, pappPart_some_some, papp_abst₃App₁]
  exact mem_pappPart_iff.mpr ⟨u, hu, v, Part.mem_some v, hw'⟩

/-- The trivial one-element partial combinatory algebra structure on `PUnit`. -/
instance instPartialCombinatoryAlgebraPUnit : PartialCombinatoryAlgebra PUnit where
  papp _ _ := Part.some PUnit.unit
  kComb := PUnit.unit
  sComb := PUnit.unit
  dom_papp_kComb _ := Part.some_dom _
  papp_kComb_papp _ _ := Part.bind_some _ _
  dom_papp_sComb _ _ := by simp only [Part.bind_some, Part.some_dom]
  mem_papp_sComb h := by simpa only [Part.bind_some] using h

end PartialCombinatoryAlgebra

end Realizability

/-- Promotes any total `CombinatoryAlgebra A` to a `Realizability.PartialCombinatoryAlgebra A`
(explicit `def` to prevent typeclass diamonds). -/
@[instance_reducible]
def CombinatoryAlgebra.toPartialCombinatoryAlgebra (A : Type*) [CombinatoryAlgebra A] :
    Realizability.PartialCombinatoryAlgebra A where
  papp x y := Part.some (x * y)
  kComb := CombinatoryAlgebra.kComb
  sComb := CombinatoryAlgebra.sComb
  dom_papp_kComb _ := Part.some_dom _
  papp_kComb_papp x y := by simp only [Part.bind_some, CombinatoryAlgebra.kComb_mul_mul]
  dom_papp_sComb _ _ := by simp only [Part.bind_some, Part.some_dom]
  mem_papp_sComb h := by simpa only [Part.bind_some, CombinatoryAlgebra.sComb_mul_mul_mul] using h

namespace EngelerBasis

/-- Engeler's power-set graph model `Set (EngelerBasis α)` carries a canonical
`Realizability.PartialCombinatoryAlgebra` structure (nontrivial whenever `α` is nonempty). -/
instance instPartialCombinatoryAlgebraSet {α : Type*} :
    Realizability.PartialCombinatoryAlgebra (Set (EngelerBasis α)) where
  papp X Y := Part.some (appSet X Y)
  kComb := kSet
  sComb := sSet
  dom_papp_kComb _ := Part.some_dom _
  papp_kComb_papp X Y := by simp only [Part.bind_some, appSet_kSet]
  dom_papp_sComb _ _ := by simp only [Part.bind_some, Part.some_dom]
  mem_papp_sComb h := by simpa only [Part.bind_some, appSet_sSet] using h

@[simp, grind =] lemma papp_set {α : Type*} (X Y : Set (EngelerBasis α)) :
    Realizability.PartialCombinatoryAlgebra.papp X Y = Part.some (appSet X Y) := rfl

end EngelerBasis

namespace Realizability.PartialCombinatoryAlgebra

private def arrowDepth {α : Type*} : EngelerBasis α → ℕ
  | .atom _ => 0
  | .arrow _ b => arrowDepth b + 1

private lemma arrowDepth_appSet {α : Type*} {k : ℕ} {F X : Set (EngelerBasis α)}
    (hF : ∀ z ∈ F, k + 1 ≤ arrowDepth z) : ∀ b ∈ EngelerBasis.appSet F X, k ≤ arrowDepth b := by
  rintro b ⟨u, _, hu⟩; exact Nat.le_of_succ_le_succ (hF (.arrow u b) hu)

private lemma ne_atom_of_depth.{u} {k : ℕ} (hk : 1 ≤ k) {S : Set (EngelerBasis PUnit.{u + 1})}
    (hS : ∀ z ∈ S, k ≤ arrowDepth z) : S ≠ {.atom PUnit.unit} := fun h ↦
  Nat.not_succ_le_zero 0 (Nat.le_trans hk (hS (.atom PUnit.unit) (h ▸ rfl)))

private lemma mem_ite_none_some {α : Type*} {P : Prop} [Decidable P] {a w : α}
    (hw : w ∈ (if P then (Part.none : Part α) else Part.some a)) : w = a := by
  by_cases hP : P <;> simp only [hP, ↓reduceIte, Part.mem_some_iff] at hw
  · exact False.elim hw.1
  · exact hw

/-- Non-vacuity and strict-partiality benchmark: in every universe `u`, there exists a nontrivial
`PartialCombinatoryAlgebra` whose application `papp` is not everywhere defined. -/
theorem exists_nontrivial_strict_papp.{u} :
    ∃ (A : Type u) (inst : PartialCombinatoryAlgebra A),
      Nontrivial A ∧ ∃ x y : A, ¬ (@papp A inst x y).Dom := by
  classical
  let papp' (X Y : Set (EngelerBasis PUnit.{u + 1})) :
      Part (Set (EngelerBasis PUnit.{u + 1})) :=
    if X = {.atom PUnit.unit} then Part.none else Part.some (EngelerBasis.appSet X Y)
  have hkD : ∀ z ∈ (EngelerBasis.kSet : Set (EngelerBasis PUnit.{u + 1})), 2 ≤ arrowDepth z := by
    rintro _ ⟨a, rfl⟩; exact Nat.le_add_left 2 _
  have hsD : ∀ z ∈ (EngelerBasis.sSet : Set (EngelerBasis PUnit.{u + 1})), 3 ≤ arrowDepth z := by
    rintro _ ⟨_, _, _, rfl⟩; exact Nat.le_add_left 3 _
  have hk := ne_atom_of_depth.{u} (by decide) hkD
  have hk₁ (X) := ne_atom_of_depth.{u} (by decide) (arrowDepth_appSet (X := X) hkD)
  have hs := ne_atom_of_depth.{u} (by decide) hsD
  have hs₁ (X) := ne_atom_of_depth.{u} (by decide) (arrowDepth_appSet (X := X) hsD)
  have hs₂ (X Y) :=
    ne_atom_of_depth.{u} (by decide) (arrowDepth_appSet (X := Y) (arrowDepth_appSet (X := X) hsD))
  let inst : PartialCombinatoryAlgebra (Set (EngelerBasis PUnit.{u + 1})) :=
    { papp := papp', kComb := EngelerBasis.kSet, sComb := EngelerBasis.sSet
      dom_papp_kComb := fun _ ↦ by simp only [papp', hk, ↓reduceIte, Part.some_dom]
      papp_kComb_papp := fun X Y ↦ by
        simp only [papp', hk, ↓reduceIte, Part.bind_some, hk₁, EngelerBasis.appSet_kSet]
      dom_papp_sComb := fun _ _ ↦ by
        simp only [papp', hs, ↓reduceIte, Part.bind_some, hs₁, Part.some_dom]
      mem_papp_sComb := fun hW ↦ by
        rcases Part.mem_bind_iff.mp hW with ⟨U, hU, hV⟩
        rcases Part.mem_bind_iff.mp hV with ⟨V, hV', hUV⟩
        simp only [papp', hs, ↓reduceIte, Part.bind_some, hs₁, hs₂, Part.mem_some_iff]
        rw [mem_ite_none_some hUV, mem_ite_none_some hU, mem_ite_none_some hV',
          EngelerBasis.appSet_sSet] }
  refine ⟨Set (EngelerBasis PUnit.{u + 1}), inst, ⟨⟨∅, Set.univ, Set.empty_ne_univ⟩⟩,
    {.atom PUnit.unit}, ∅, fun hdom ↦ ?_⟩
  change (papp' {.atom PUnit.unit} ∅).Dom at hdom
  simp only [papp', ↓reduceIte] at hdom; exact hdom

end Realizability.PartialCombinatoryAlgebra

end
