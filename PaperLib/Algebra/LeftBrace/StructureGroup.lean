module

public import PaperLib.Algebra.Divisibility.Defs
public import PaperLib.Algebra.LeftBrace.CycleSetBridge
public import PaperLib.Algebra.YangBaxter.SetTheoretic
public import PaperLib.GroupTheory.Semigroup.EnvelopingGroup
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.Abel

/-!
# Structure Monoids, Structure Groups, and the Left Brace Cycle-Set Double

This module develops the monoid and group presentations attached to a set-theoretic map
$r : X \times X \to X \times X$ (in particular, a set-theoretic solution of the Yang--Baxter
equation) together with the Etingof--Schedler--Soloviev / Ced\'o--Jespers--Okni\'nski
cycle-set double construction realizing any left brace $G$ as both the retraction and the
permutation group of a non-degenerate cycle set on $G \times G$.

## Main declarations

- `YangBaxter.IsSquareFree`, `YangBaxter.IsTrivialSolution`,
  `YangBaxter.isTrivialSolution_iff_eq_swap`: square-freeness and triviality predicates for
  maps $r : X \times X \to X \times X$.
- `YangBaxter.InvolutiveNondegenerateYBESolution.rightPerm_eq_leftPerm_symm_leftPerm`,
  `YangBaxter.InvolutiveNondegenerateYBESolution.leftPerm_mul_leftPerm`,
  `YangBaxter.InvolutiveNondegenerateYBESolution.rightPerm_mul_rightPerm`:
  permutation-product identities for involutive non-degenerate solutions.
- `YangBaxter.CycleSetEquiv.toSolEquiv`: induced Yang--Baxter solution isomorphism from a cycle
  set equivalence.
- `YangBaxter.ybeMonoidRel`, `YangBaxter.StructureMonoid`,
  `YangBaxter.StructureMonoid.equivPresentedMonoid`, `YangBaxter.StructureMonoid.of`,
  `YangBaxter.StructureMonoid.lift`, `YangBaxter.StructureMonoid.ext`,
  `YangBaxter.StructureMonoid.of_mul_of_eq`, `YangBaxter.StructureMonoid.inductionOn`,
  `YangBaxter.StructureMonoid.length`, `YangBaxter.StructureMonoid.hasNoNontrivialUnit`,
  `YangBaxter.StructureMonoid.of_injective`, `YangBaxter.StructureMonoid.isGeneratingFamily_of`:
  the structure monoid $M(X, r)$, its length grading, absence of nontrivial units, and injective
  generating family.
- `YangBaxter.ybeGroupRel`, `YangBaxter.StructureGroup`,
  `YangBaxter.StructureGroup.equivPresentedGroup`, `YangBaxter.StructureGroup.of`,
  `YangBaxter.StructureGroup.toGroup`, `YangBaxter.StructureGroup.ext`,
  `YangBaxter.StructureGroup.of_mul_of_eq`, `YangBaxter.StructureGroup.ofMonoidHom`,
  `YangBaxter.StructureGroup.envelopingGroupEquiv`: the structure group $G(X, r)$ and its
  canonical isomorphism with the universal enveloping group of $M(X, r)$.
- `LeftBrace.mul_sub`, `LeftBrace.structureGroupEval`, `LeftBrace.structureGroup_of_injective`:
  brace subtraction distributivity and the canonical evaluation homomorphism out of the
  structure group of a left brace.
- `LeftBrace.sqDoubleSigma`, `LeftBrace.sqDoubleCycleSet`,
  `LeftBrace.isNondegenerate_sqDoubleCycleSet`, `LeftBrace.sqDoubleNondegenerateCycleSet`,
  `LeftBrace.sqDoubleYBESolution`, `LeftBrace.sqDoubleRetEquiv`,
  `LeftBrace.sqDoubleRetSolEquiv`, `LeftBrace.sqDoublePermGroupMulEquiv`: the non-degenerate
  cycle set on $G \times G$ whose retraction is isomorphic to $G$ (both as a cycle set and as a
  Yang--Baxter solution) and whose permutation group is isomorphic to $(G, \cdot)$.
- `ZMod4LeftBrace.sqDoubleYBESolution_not_isSquareFree`,
  `ZMod4LeftBrace.sqDoubleYBESolution_not_isTrivialSolution`,
  `ZMod4LeftBrace.structureMonoid_of_mk1_mul_self`,
  `ZMod4LeftBrace.structureGroup_of_mk1_ne_mk3`: concrete examples on `ZMod4LeftBrace`.

## References

* Fabienne Chouraqui, *A note on Garside monoids and Braces*, arXiv:2106.11674 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace YangBaxter

section PredicatesAndIdentities

variable {X : Type*}

/-- A map $r : X \times X \to X \times X$ is *square-free* if $r(x, x) = (x, x)$ for all
$x \in X$. -/
def IsSquareFree (r : X × X → X × X) : Prop :=
  ∀ x : X, r (x, x) = (x, x)

/-- Definitional expansion of `YangBaxter.IsSquareFree`. -/
lemma isSquareFree_def (r : X × X → X × X) :
    IsSquareFree r = (∀ x : X, r (x, x) = (x, x)) := by rfl

/-- Pointwise characterization of `YangBaxter.IsSquareFree`. -/
lemma isSquareFree_iff (r : X × X → X × X) :
    IsSquareFree r ↔ ∀ x : X, r (x, x) = (x, x) := by exact Iff.rfl

/-- The coordinate swap `Prod.swap` is square-free. -/
theorem isSquareFree_swap : IsSquareFree (Prod.swap : X × X → X × X) :=
  fun _ ↦ rfl

/-- A map $r : X \times X \to X \times X$ is the *trivial solution* if $r(x, y) = (y, x)$ for all
$x, y \in X$. -/
def IsTrivialSolution (r : X × X → X × X) : Prop :=
  ∀ x y : X, r (x, y) = (y, x)

/-- Definitional expansion of `YangBaxter.IsTrivialSolution`. -/
lemma isTrivialSolution_def (r : X × X → X × X) :
    IsTrivialSolution r = (∀ x y : X, r (x, y) = (y, x)) := by rfl

/-- Pointwise characterization of `YangBaxter.IsTrivialSolution`. -/
lemma isTrivialSolution_iff (r : X × X → X × X) :
    IsTrivialSolution r ↔ ∀ x y : X, r (x, y) = (y, x) := by exact Iff.rfl

/-- A map $r : X \times X \to X \times X$ is the trivial solution if and only if $r = \tau$,
the coordinate swap `Prod.swap`. -/
theorem isTrivialSolution_iff_eq_swap (r : X × X → X × X) :
    IsTrivialSolution r ↔ r = Prod.swap := by
  constructor
  · intro h
    funext p
    exact h p.1 p.2
  · rintro rfl x y
    rfl

/-- Every trivial solution is square-free. -/
theorem IsTrivialSolution.isSquareFree {r : X × X → X × X} (h : IsTrivialSolution r) :
    IsSquareFree r :=
  fun x ↦ h x x

namespace InvolutiveNondegenerateYBESolution

variable (r : InvolutiveNondegenerateYBESolution X)

/-- For an involutive non-degenerate Yang--Baxter solution $r$, the right permutation satisfies
$\rho_y(x) = \lambda_{\lambda_x(y)}^{-1}(x)$. -/
theorem rightPerm_eq_leftPerm_symm_leftPerm (x y : X) :
    r.rightPerm y x = (r.leftPerm (r.leftPerm x y)).symm x := by
  rw [r.rightPerm_eq_sigmaPerm_leftPerm, r.sigmaPerm_def]

/-- First-coordinate Yang--Baxter permutation identity:
$\lambda_x \circ \lambda_y = \lambda_{\lambda_x(y)} \circ \lambda_{\rho_y(x)}$. -/
theorem leftPerm_mul_leftPerm (x y : X) :
    r.leftPerm x * r.leftPerm y =
      r.leftPerm (r.leftPerm x y) * r.leftPerm (r.rightPerm y x) := by
  ext z
  have hybe := (isYBESolution_iff_forall (r : X × X → X × X)).mp r.isYBESolution x y z
  have h1 := congr_arg Prod.fst hybe
  simp only [map12_apply, map23_apply] at h1
  simpa only [Equiv.Perm.coe_mul, Function.comp_apply, leftPerm_apply, rightPerm_apply] using
    h1.symm

/-- Third-coordinate Yang--Baxter permutation identity:
$\rho_y \circ \rho_x = \rho_{\rho_y(x)} \circ \rho_{\lambda_x(y)}$. -/
theorem rightPerm_mul_rightPerm (x y : X) :
    r.rightPerm y * r.rightPerm x =
      r.rightPerm (r.rightPerm y x) * r.rightPerm (r.leftPerm x y) := by
  ext z
  have hybe := (isYBESolution_iff_forall (r : X × X → X × X)).mp r.isYBESolution z x y
  have h3 := congr_arg (fun t : X × X × X ↦ t.2.2) hybe
  simp only [map12_apply, map23_apply] at h3
  simpa only [Equiv.Perm.coe_mul, Function.comp_apply, leftPerm_apply, rightPerm_apply] using h3

end InvolutiveNondegenerateYBESolution

namespace CycleSetEquiv

variable {Y : Type*} [CycleSet X] [CycleSet Y]

/-- Every cycle set equivalence $e : X \simeq Y$ induces a Yang--Baxter solution isomorphism
between `CycleSet.toYBE X` and `CycleSet.toYBE Y`. -/
def toSolEquiv (e : CycleSetEquiv X Y) :
    SolEquiv (CycleSet.toYBE X) (CycleSet.toYBE Y) where
  toEquiv := e.toEquiv
  map_sol x y := by
    change CycleSet.toYBE Y (e x, e y) =
      (e (CycleSet.toYBE X (x, y)).1, e (CycleSet.toYBE X (x, y)).2)
    rw [CycleSet.toYBE_apply, CycleSet.toYBE_apply]
    have hsymm : e ((CycleSet.sigma x).symm y) = (CycleSet.sigma (e x)).symm (e y) :=
      e.toCycleSetHom.map_sigma_symm x y
    have hsig : e (CycleSet.sigma ((CycleSet.sigma x).symm y) x) =
        CycleSet.sigma ((CycleSet.sigma (e x)).symm (e y)) (e x) := by
      rw [e.map_sigma, hsymm]
    exact Prod.ext hsymm.symm hsig.symm

/-- Underlying equivalence of `YangBaxter.CycleSetEquiv.toSolEquiv`. -/
lemma toSolEquiv_def (e : CycleSetEquiv X Y) :
    e.toSolEquiv.toEquiv = e.toEquiv := by rfl

/-- Forward evaluation of `YangBaxter.CycleSetEquiv.toSolEquiv`. -/
@[simp, grind =]
lemma toSolEquiv_apply (e : CycleSetEquiv X Y) (x : X) :
    e.toSolEquiv x = e x := by rfl

/-- Inverse evaluation of `YangBaxter.CycleSetEquiv.toSolEquiv`. -/
@[simp, grind =]
lemma toSolEquiv_symm_apply (e : CycleSetEquiv X Y) (y : Y) :
    e.toSolEquiv.symm y = e.symm y := by rfl

end CycleSetEquiv

end PredicatesAndIdentities

section StructureMonoidSection

variable {X : Type*}

/-- The quadratic defining relation $x y = r_1(x, y) r_2(x, y)$ in `FreeMonoid X` associated to
a map $r : X \times X \to X \times X$. -/
def ybeMonoidRel (r : X × X → X × X) (u v : FreeMonoid X) : Prop :=
  ∃ x y : X, u = FreeMonoid.of x * FreeMonoid.of y ∧
    v = FreeMonoid.of (r (x, y)).1 * FreeMonoid.of (r (x, y)).2

/-- Definitional expansion of `YangBaxter.ybeMonoidRel`. -/
lemma ybeMonoidRel_def (r : X × X → X × X) :
    ybeMonoidRel r = fun u v ↦
      ∃ x y : X, u = FreeMonoid.of x * FreeMonoid.of y ∧
        v = FreeMonoid.of (r (x, y)).1 * FreeMonoid.of (r (x, y)).2 := by rfl

/-- Pointwise characterization of `YangBaxter.ybeMonoidRel`. -/
lemma ybeMonoidRel_iff (r : X × X → X × X) (u v : FreeMonoid X) :
    ybeMonoidRel r u v ↔
      ∃ x y : X, u = FreeMonoid.of x * FreeMonoid.of y ∧
        v = FreeMonoid.of (r (x, y)).1 * FreeMonoid.of (r (x, y)).2 := by exact Iff.rfl

/-- The structure monoid $M(X, r) = \langle X \mid x y = r_1(x, y) r_2(x, y) \rangle^+$ of a map
$r : X \times X \to X \times X$. -/
def StructureMonoid (r : X × X → X × X) : Type _ :=
  PresentedMonoid (ybeMonoidRel r)

/-- Monoid structure on `YangBaxter.StructureMonoid r`. -/
instance instMonoidStructureMonoid (r : X × X → X × X) : Monoid (StructureMonoid r) :=
  inferInstanceAs (Monoid (PresentedMonoid (ybeMonoidRel r)))

/-- `YangBaxter.StructureMonoid r` is inhabited by its identity element $1$. -/
instance instInhabitedStructureMonoid (r : X × X → X × X) : Inhabited (StructureMonoid r) := ⟨1⟩

namespace StructureMonoid

/-- Definitional identity between `StructureMonoid r` and `PresentedMonoid (ybeMonoidRel r)`. -/
lemma def_eq (r : X × X → X × X) :
    StructureMonoid r = PresentedMonoid (ybeMonoidRel r) := by rfl

/-- Canonical monoid isomorphism identifying `StructureMonoid r` with
`PresentedMonoid (ybeMonoidRel r)`. -/
def equivPresentedMonoid (r : X × X → X × X) :
    StructureMonoid r ≃* PresentedMonoid (ybeMonoidRel r) :=
  MulEquiv.refl _

/-- The canonical quotient monoid homomorphism `FreeMonoid X →* StructureMonoid r`. -/
def mk (r : X × X → X × X) : FreeMonoid X →* StructureMonoid r :=
  (equivPresentedMonoid r).symm.toMonoidHom.comp (PresentedMonoid.mk (ybeMonoidRel r))

/-- Transporting `StructureMonoid.mk` through `equivPresentedMonoid` recovers
`PresentedMonoid.mk`. -/
@[simp, grind =]
lemma equivPresentedMonoid_mk (r : X × X → X × X) (w : FreeMonoid X) :
    equivPresentedMonoid r (mk r w) = PresentedMonoid.mk (ybeMonoidRel r) w := by rfl

/-- The quotient homomorphism `StructureMonoid.mk r` is surjective. -/
theorem surjective_mk (r : X × X → X × X) : Function.Surjective (mk r) :=
  (equivPresentedMonoid r).symm.surjective.comp PresentedMonoid.surjective_mk

/-- The canonical generator map $X \to M(X, r)$. -/
def of (r : X × X → X × X) (x : X) : StructureMonoid r :=
  PresentedMonoid.of (ybeMonoidRel r) x

/-- Definitional expression for `StructureMonoid.of` via `equivPresentedMonoid`. -/
lemma of_def (r : X × X → X × X) (x : X) :
    of r x = (equivPresentedMonoid r).symm (PresentedMonoid.of (ybeMonoidRel r) x) := by rfl

/-- Transporting `StructureMonoid.of` through `equivPresentedMonoid` recovers
`PresentedMonoid.of`. -/
@[simp, grind =]
lemma equivPresentedMonoid_of (r : X × X → X × X) (x : X) :
    equivPresentedMonoid r (of r x) = PresentedMonoid.of (ybeMonoidRel r) x := by rfl

/-- Transporting `PresentedMonoid.of` backwards through `equivPresentedMonoid` gives
`StructureMonoid.of`. -/
@[simp, grind =]
lemma equivPresentedMonoid_symm_of (r : X × X → X × X) (x : X) :
    (equivPresentedMonoid r).symm (PresentedMonoid.of (ybeMonoidRel r) x) = of r x := by rfl

/-- Evaluating `StructureMonoid.mk` on a single letter gives `StructureMonoid.of`. -/
@[simp, grind =]
lemma mk_of (r : X × X → X × X) (x : X) :
    mk r (FreeMonoid.of x) = of r x := by rfl

private lemma lift_rels {M : Type*} [Monoid M] {r : X × X → X × X} (f : X → M)
    (hf : ∀ x y : X, f x * f y = f (r (x, y)).1 * f (r (x, y)).2) :
    ∀ u v : FreeMonoid X, ybeMonoidRel r u v → FreeMonoid.lift f u = FreeMonoid.lift f v := by
  rintro u v ⟨x, y, rfl, rfl⟩
  simp only [map_mul, FreeMonoid.lift_eval_of]
  exact hf x y

/-- Universal property of the structure monoid $M(X, r)$: any map $f : X \to M$ into a monoid
respecting the quadratic relations $f(x) f(y) = f(r_1(x, y)) f(r_2(x, y))$ lifts uniquely to a
monoid homomorphism $M(X, r) \to^* M$. -/
def lift {M : Type*} [Monoid M] {r : X × X → X × X} (f : X → M)
    (hf : ∀ x y : X, f x * f y = f (r (x, y)).1 * f (r (x, y)).2) :
    StructureMonoid r →* M :=
  PresentedMonoid.lift f (lift_rels f hf)

/-- Evaluating `StructureMonoid.lift f hf` on a generator `of r x` recovers `f x`. -/
@[simp, grind =]
theorem lift_of {M : Type*} [Monoid M] {r : X × X → X × X} (f : X → M)
    (hf : ∀ x y : X, f x * f y = f (r (x, y)).1 * f (r (x, y)).2) (x : X) :
    lift f hf (of r x) = f x := by
  exact PresentedMonoid.lift_of f (lift_rels f hf)

/-- Two monoid homomorphisms out of `StructureMonoid r` agree if they agree on all generators. -/
@[ext]
theorem ext {M : Type*} [Monoid M] {r : X × X → X × X} {φ ψ : StructureMonoid r →* M}
    (h : ∀ x : X, φ (of r x) = ψ (of r x)) : φ = ψ := by
  exact PresentedMonoid.ext (ybeMonoidRel r) h

/-- The defining quadratic relation in `StructureMonoid r`:
$\mathrm{of}(x)\,\mathrm{of}(y) = \mathrm{of}(r_1(x, y))\,\mathrm{of}(r_2(x, y))$. -/
theorem of_mul_of_eq (r : X × X → X × X) (x y : X) :
    of r x * of r y = of r (r (x, y)).1 * of r (r (x, y)).2 := by
  apply (equivPresentedMonoid r).injective
  have hrel : PresentedMonoid.mk (ybeMonoidRel r) (FreeMonoid.of x * FreeMonoid.of y) =
      PresentedMonoid.mk (ybeMonoidRel r)
        (FreeMonoid.of (r (x, y)).1 * FreeMonoid.of (r (x, y)).2) :=
    PresentedMonoid.mk_eq_mk_of_rel ⟨x, y, rfl, rfl⟩
  rw [map_mul, map_mul] at hrel
  exact hrel

/-- Induction principle for `StructureMonoid r` along the quotient map `mk r`. -/
theorem inductionOn {r : X × X → X × X} {P : StructureMonoid r → Prop} (q : StructureMonoid r)
    (h : ∀ w : FreeMonoid X, P (mk r w)) : P q := by
  exact PresentedMonoid.inductionOn q h

/-- The image of `StructureMonoid.of r` generates `StructureMonoid r` as a monoid. -/
@[simp]
theorem closure_range_of (r : X × X → X × X) :
    Submonoid.closure (Set.range (of r)) = ⊤ := by
  exact PresentedMonoid.closure_range_of (ybeMonoidRel r)

private def lengthHom (r : X × X → X × X) : StructureMonoid r →* Multiplicative ℕ :=
  lift (fun _ : X ↦ Multiplicative.ofAdd (1 : ℕ)) (fun _ _ ↦ rfl)

/-- The canonical word-length grading $\ell : M(X, r) \to \mathbb{N}$, well-defined because all
defining relations are homogeneous of degree $2$. -/
def length {r : X × X → X × X} (m : StructureMonoid r) : ℕ :=
  Multiplicative.toAdd (lengthHom r m)

/-- The identity element of `StructureMonoid r` has length $0$. -/
@[simp, grind =]
lemma length_one {r : X × X → X × X} : length (1 : StructureMonoid r) = 0 := by
  change Multiplicative.toAdd (lengthHom r 1) = 0
  rw [map_one]
  rfl

/-- Word length in `StructureMonoid r` is additive under multiplication. -/
@[simp, grind =]
lemma length_mul {r : X × X → X × X} (a b : StructureMonoid r) :
    length (a * b) = length a + length b := by
  change Multiplicative.toAdd (lengthHom r (a * b)) =
    Multiplicative.toAdd (lengthHom r a) + Multiplicative.toAdd (lengthHom r b)
  rw [map_mul, toAdd_mul]

/-- Every generator `of r x` in `StructureMonoid r` has length $1$. -/
@[simp, grind =]
lemma length_of (r : X × X → X × X) (x : X) : length (of r x) = 1 := by
  change Multiplicative.toAdd (lengthHom r (of r x)) = 1
  unfold lengthHom
  rw [lift_of]
  rfl

/-- The length of `mk r w` equals the list length of the underlying word
$w \in \mathrm{FreeMonoid}(X)$. -/
@[simp, grind =]
lemma length_mk (r : X × X → X × X) (w : FreeMonoid X) :
    length (mk r w) = (FreeMonoid.toList w).length := by
  induction h : FreeMonoid.toList w generalizing w with
  | nil =>
    have hw : w = 1 := by
      rw [← FreeMonoid.ofList_toList w, h]
      rfl
    subst hw
    simp
  | cons x xs ih =>
    have hw : w = FreeMonoid.of x * FreeMonoid.ofList xs := by
      rw [← FreeMonoid.ofList_toList w, h]
      rfl
    rw [hw, map_mul, mk_of, length_mul, length_of, ih (FreeMonoid.ofList xs) (by simp),
      List.length_cons]
    omega

/-- An element of `StructureMonoid r` has length $0$ if and only if it is the identity $1$. -/
@[simp, grind =]
lemma length_eq_zero_iff {r : X × X → X × X} (m : StructureMonoid r) :
    length m = 0 ↔ m = 1 := by
  constructor
  · refine inductionOn (P := fun m ↦ length m = 0 → m = 1) m fun w hw ↦ ?_
    rw [length_mk, List.length_eq_zero_iff] at hw
    have hw1 : w = 1 := by
      rw [← FreeMonoid.ofList_toList w, hw]
      rfl
    rw [hw1, map_one]
  · rintro rfl
    exact length_one

/-- `StructureMonoid r` has no nontrivial units: $a b = 1$ implies $a = 1$ and $b = 1$. -/
theorem hasNoNontrivialUnit (r : X × X → X × X) :
    Monoid.HasNoNontrivialUnit (StructureMonoid r) :=
  Monoid.hasNoNontrivialUnit_of_length (length (r := r)) length_mul length_eq_zero_iff

private def lengthGeTwoCon (X : Type*) : Con (FreeMonoid X) where
  r u v := ((FreeMonoid.toList u).length ≤ 1 ∧ u = v) ∨
    (2 ≤ (FreeMonoid.toList u).length ∧ 2 ≤ (FreeMonoid.toList v).length)
  iseqv :=
    { refl := fun u ↦ by
        by_cases h : (FreeMonoid.toList u).length ≤ 1
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr ⟨by omega, by omega⟩
      symm := fun {u v} h ↦ by
        rcases h with ⟨hu, rfl⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨hu, rfl⟩
        · exact Or.inr ⟨hv, hu⟩
      trans := fun {u v w} huv hvw ↦ by
        rcases huv with ⟨hu, rfl⟩ | ⟨hu, hv⟩
        · exact hvw
        · rcases hvw with ⟨hv1, rfl⟩ | ⟨_, hw⟩
          · omega
          · exact Or.inr ⟨hu, hw⟩ }
  mul' := fun {u₁ v₁ u₂ v₂} h₁ h₂ ↦ by
    rcases h₁ with ⟨_, rfl⟩ | ⟨hu₁, hv₁⟩
    · rcases h₂ with ⟨_, rfl⟩ | ⟨hu₂, hv₂⟩
      · by_cases h : (FreeMonoid.toList (u₁ * u₂)).length ≤ 1
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · refine Or.inr ⟨?_, ?_⟩
        · rw [FreeMonoid.toList_mul, List.length_append]
          omega
        · rw [FreeMonoid.toList_mul, List.length_append]
          omega
    · refine Or.inr ⟨?_, ?_⟩
      · rw [FreeMonoid.toList_mul, List.length_append]
        omega
      · rw [FreeMonoid.toList_mul, List.length_append]
        omega

/-- The generator map `StructureMonoid.of r : X → StructureMonoid r` is injective for every
map $r : X \times X \to X \times X$, because all defining relations have word length $2$. -/
theorem of_injective (r : X × X → X × X) : Function.Injective (of r) := by
  intro x y hxy
  have hmk : PresentedMonoid.mk (ybeMonoidRel r) (FreeMonoid.of x) =
      PresentedMonoid.mk (ybeMonoidRel r) (FreeMonoid.of y) :=
    congr_arg (equivPresentedMonoid r) hxy
  have hcon : conGen (ybeMonoidRel r) (FreeMonoid.of x) (FreeMonoid.of y) :=
    PresentedMonoid.mk_eq_mk_iff.mp hmk
  have hle : conGen (ybeMonoidRel r) ≤ lengthGeTwoCon X := by
    refine Con.conGen_le.mpr fun u v huv ↦ ?_
    rcases huv with ⟨a, b, rfl, rfl⟩
    refine Or.inr ⟨?_, ?_⟩ <;> simp
  have hrel := hle hcon
  rcases hrel with ⟨_, heq⟩ | ⟨hx2, _⟩
  · exact FreeMonoid.of_injective heq
  · simp at hx2

/-- The generators `StructureMonoid.of r` form a generating family (injective and generating)
for `StructureMonoid r`. -/
theorem isGeneratingFamily_of (r : X × X → X × X) :
    Monoid.IsGeneratingFamily (of r) :=
  (Monoid.isGeneratingFamily_iff (of r)).mpr ⟨of_injective r, closure_range_of r⟩

end StructureMonoid

end StructureMonoidSection

section StructureGroupSection

variable {X : Type*}

/-- The quadratic group relators $\widetilde{x}\,\widetilde{y}\,(\widetilde{r_1(x, y)}\,
\widetilde{r_2(x, y)})^{-1}$ in `FreeGroup X` defining the structure group $G(X, r)$. -/
def ybeGroupRel (r : X × X → X × X) : Set (FreeGroup X) :=
  {w : FreeGroup X | ∃ x y : X,
    w = FreeGroup.of x * FreeGroup.of y *
      (FreeGroup.of (r (x, y)).1 * FreeGroup.of (r (x, y)).2)⁻¹}

/-- Definitional expansion of `YangBaxter.ybeGroupRel`. -/
lemma ybeGroupRel_def (r : X × X → X × X) :
    ybeGroupRel r = {w : FreeGroup X | ∃ x y : X,
      w = FreeGroup.of x * FreeGroup.of y *
        (FreeGroup.of (r (x, y)).1 * FreeGroup.of (r (x, y)).2)⁻¹} := by rfl

/-- Membership criterion for `YangBaxter.ybeGroupRel`. -/
lemma mem_ybeGroupRel_iff (r : X × X → X × X) (w : FreeGroup X) :
    w ∈ ybeGroupRel r ↔ ∃ x y : X,
      w = FreeGroup.of x * FreeGroup.of y *
        (FreeGroup.of (r (x, y)).1 * FreeGroup.of (r (x, y)).2)⁻¹ := by exact Iff.rfl

/-- The structure group $G(X, r) = \langle X \mid x y = r_1(x, y) r_2(x, y) \rangle$ of a map
$r : X \times X \to X \times X$. -/
def StructureGroup (r : X × X → X × X) : Type _ :=
  PresentedGroup (ybeGroupRel r)

/-- Group structure on `YangBaxter.StructureGroup r`. -/
instance instGroupStructureGroup (r : X × X → X × X) : Group (StructureGroup r) :=
  inferInstanceAs (Group (PresentedGroup (ybeGroupRel r)))

/-- `YangBaxter.StructureGroup r` is inhabited by its identity element $1$. -/
instance instInhabitedStructureGroup (r : X × X → X × X) : Inhabited (StructureGroup r) := ⟨1⟩

namespace StructureGroup

/-- Definitional identity between `StructureGroup r` and `PresentedGroup (ybeGroupRel r)`. -/
lemma def_eq (r : X × X → X × X) :
    StructureGroup r = PresentedGroup (ybeGroupRel r) := by rfl

/-- Canonical group isomorphism identifying `StructureGroup r` with
`PresentedGroup (ybeGroupRel r)`. -/
def equivPresentedGroup (r : X × X → X × X) :
    StructureGroup r ≃* PresentedGroup (ybeGroupRel r) :=
  MulEquiv.refl _

/-- The canonical generator map $X \to G(X, r)$. -/
def of (r : X × X → X × X) (x : X) : StructureGroup r :=
  PresentedGroup.of (rels := ybeGroupRel r) x

/-- Definitional expression for `StructureGroup.of` via `equivPresentedGroup`. -/
lemma of_def (r : X × X → X × X) (x : X) :
    of r x = (equivPresentedGroup r).symm (PresentedGroup.of (rels := ybeGroupRel r) x) := by rfl

/-- Transporting `StructureGroup.of` through `equivPresentedGroup` recovers
`PresentedGroup.of`. -/
@[simp, grind =]
lemma equivPresentedGroup_of (r : X × X → X × X) (x : X) :
    equivPresentedGroup r (of r x) = PresentedGroup.of (rels := ybeGroupRel r) x := by rfl

/-- Transporting `PresentedGroup.of` backwards through `equivPresentedGroup` gives
`StructureGroup.of`. -/
@[simp, grind =]
lemma equivPresentedGroup_symm_of (r : X × X → X × X) (x : X) :
    (equivPresentedGroup r).symm (PresentedGroup.of (rels := ybeGroupRel r) x) = of r x := by rfl

private lemma toGroup_rels {G : Type*} [Group G] {r : X × X → X × X} (f : X → G)
    (hf : ∀ x y : X, f x * f y = f (r (x, y)).1 * f (r (x, y)).2) :
    ∀ w ∈ ybeGroupRel r, FreeGroup.lift f w = 1 := by
  rintro w ⟨x, y, rfl⟩
  rw [map_mul, map_mul, map_inv, map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, hf x y, mul_inv_cancel]

/-- Universal property of the structure group $G(X, r)$: any map $f : X \to G$ into a group
respecting the quadratic relations $f(x) f(y) = f(r_1(x, y)) f(r_2(x, y))$ extends uniquely to
a group homomorphism $G(X, r) \to^* G$. -/
def toGroup {G : Type*} [Group G] {r : X × X → X × X} (f : X → G)
    (hf : ∀ x y : X, f x * f y = f (r (x, y)).1 * f (r (x, y)).2) :
    StructureGroup r →* G :=
  PresentedGroup.toGroup (f := f) (rels := ybeGroupRel r) (toGroup_rels f hf)

/-- Evaluating `StructureGroup.toGroup f hf` on a generator `of r x` recovers `f x`. -/
@[simp, grind =]
theorem toGroup_of {G : Type*} [Group G] {r : X × X → X × X} (f : X → G)
    (hf : ∀ x y : X, f x * f y = f (r (x, y)).1 * f (r (x, y)).2) (x : X) :
    toGroup f hf (of r x) = f x := by
  exact PresentedGroup.toGroup.of (toGroup_rels f hf)

/-- Two group homomorphisms out of `StructureGroup r` agree if they agree on all generators. -/
@[ext]
theorem ext {G : Type*} [Group G] {r : X × X → X × X} {φ ψ : StructureGroup r →* G}
    (h : ∀ x : X, φ (of r x) = ψ (of r x)) : φ = ψ := by
  exact PresentedGroup.ext h

/-- The defining quadratic relation in `StructureGroup r`:
$\mathrm{of}(x)\,\mathrm{of}(y) = \mathrm{of}(r_1(x, y))\,\mathrm{of}(r_2(x, y))$. -/
theorem of_mul_of_eq (r : X × X → X × X) (x y : X) :
    of r x * of r y = of r (r (x, y)).1 * of r (r (x, y)).2 := by
  apply (equivPresentedGroup r).injective
  have hrel : PresentedGroup.mk (ybeGroupRel r) (FreeGroup.of x * FreeGroup.of y) =
      PresentedGroup.mk (ybeGroupRel r)
        (FreeGroup.of (r (x, y)).1 * FreeGroup.of (r (x, y)).2) :=
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := ybeGroupRel r) ⟨x, y, rfl⟩
  rw [map_mul, map_mul] at hrel
  exact hrel

/-- The image of `StructureGroup.of r` generates `StructureGroup r` as a group. -/
@[simp]
theorem closure_range_of (r : X × X → X × X) :
    Subgroup.closure (Set.range (of r)) = ⊤ := by
  exact PresentedGroup.closure_range_of (ybeGroupRel r)

/-- Canonical monoid homomorphism $M(X, r) \to^* G(X, r)$ sending each generator to itself. -/
def ofMonoidHom (r : X × X → X × X) : StructureMonoid r →* StructureGroup r :=
  StructureMonoid.lift (of r) (of_mul_of_eq r)

/-- Evaluating `ofMonoidHom r` on a generator `StructureMonoid.of r x` gives `of r x`. -/
@[simp, grind =]
lemma ofMonoidHom_of (r : X × X → X × X) (x : X) :
    ofMonoidHom r (StructureMonoid.of r x) = of r x := by
  exact StructureMonoid.lift_of (of r) (of_mul_of_eq r) x

private def toEnvelopingGroupHom (r : X × X → X × X) :
    StructureGroup r →* Semigroup.EnvelopingGroup (StructureMonoid r) :=
  toGroup (fun x : X ↦ Semigroup.EnvelopingGroup.of (StructureMonoid.of r x))
    (fun x y ↦ by rw [← map_mul, StructureMonoid.of_mul_of_eq, map_mul])

/-- Canonical group isomorphism $\mathcal{G}(M(X, r)) \simeq^* G(X, r)$ identifying the universal
enveloping group of the structure monoid with the structure group. -/
def envelopingGroupEquiv (r : X × X → X × X) :
    Semigroup.EnvelopingGroup (StructureMonoid r) ≃* StructureGroup r where
  toFun := Semigroup.EnvelopingGroup.lift (ofMonoidHom r).toMulHom
  invFun := toEnvelopingGroupHom r
  left_inv := by
    have hcomp :
        (toEnvelopingGroupHom r).comp
          (Semigroup.EnvelopingGroup.lift (ofMonoidHom r).toMulHom) =
        MonoidHom.id (Semigroup.EnvelopingGroup (StructureMonoid r)) := by
      apply Semigroup.EnvelopingGroup.hom_ext
      intro m
      have hm :
          ((toEnvelopingGroupHom r).comp
            ((Semigroup.EnvelopingGroup.lift (ofMonoidHom r).toMulHom).comp
              Semigroup.EnvelopingGroup.ofMonoidHom)) =
          Semigroup.EnvelopingGroup.ofMonoidHom := by
        apply StructureMonoid.ext
        intro x
        simp only [MonoidHom.comp_apply, Semigroup.EnvelopingGroup.ofMonoidHom_apply,
          Semigroup.EnvelopingGroup.lift_of]
        change toEnvelopingGroupHom r (ofMonoidHom r (StructureMonoid.of r x)) =
          Semigroup.EnvelopingGroup.of (StructureMonoid.of r x)
        rw [ofMonoidHom_of]
        exact toGroup_of _ _ x
      simpa only [MonoidHom.comp_apply, Semigroup.EnvelopingGroup.ofMonoidHom_apply,
        MonoidHom.id_apply] using DFunLike.congr_fun hm m
    exact DFunLike.congr_fun hcomp
  right_inv := by
    have hcomp :
        (Semigroup.EnvelopingGroup.lift (ofMonoidHom r).toMulHom).comp
          (toEnvelopingGroupHom r) =
        MonoidHom.id (StructureGroup r) := by
      apply StructureGroup.ext
      intro x
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      have h1 : toEnvelopingGroupHom r (of r x) =
          Semigroup.EnvelopingGroup.of (StructureMonoid.of r x) := toGroup_of _ _ x
      rw [h1, Semigroup.EnvelopingGroup.lift_of]
      exact ofMonoidHom_of r x
    exact DFunLike.congr_fun hcomp
  map_mul' := (Semigroup.EnvelopingGroup.lift (ofMonoidHom r).toMulHom).map_mul

/-- Evaluating `envelopingGroupEquiv r` on `EnvelopingGroup.of m` gives `ofMonoidHom r m`. -/
@[simp, grind =]
lemma envelopingGroupEquiv_of (r : X × X → X × X) (m : StructureMonoid r) :
    envelopingGroupEquiv r (Semigroup.EnvelopingGroup.of m) = ofMonoidHom r m := by
  exact Semigroup.EnvelopingGroup.lift_of (ofMonoidHom r).toMulHom m

/-- Evaluating `envelopingGroupEquiv r` on the image of a generator $x \in X$ gives `of r x`. -/
@[grind =]
lemma envelopingGroupEquiv_of_of (r : X × X → X × X) (x : X) :
    envelopingGroupEquiv r (Semigroup.EnvelopingGroup.of (StructureMonoid.of r x)) = of r x := by
  rw [envelopingGroupEquiv_of, ofMonoidHom_of]

/-- Evaluating the inverse of `envelopingGroupEquiv r` on a generator `of r x` gives
`EnvelopingGroup.of (StructureMonoid.of r x)`. -/
@[simp, grind =]
lemma envelopingGroupEquiv_symm_of (r : X × X → X × X) (x : X) :
    (envelopingGroupEquiv r).symm (of r x) =
      Semigroup.EnvelopingGroup.of (StructureMonoid.of r x) := by
  change toEnvelopingGroupHom r (of r x) = _
  exact toGroup_of _ _ x

end StructureGroup

end StructureGroupSection

end YangBaxter

namespace LeftBrace

section BraceStructureGroup

/-- Subtraction distributivity in a left brace: $a * (b - c) = a * b - a * c + a$. -/
theorem mul_sub {G : Type*} [LeftBrace G] (a b c : G) : a * (b - c) = a * b - a * c + a := by
  have h := LeftBrace.mul_add a (b - c) c
  rw [sub_add_cancel] at h
  have h1 : a * (b - c) = a * b - a * c + a := by
    rw [h]
    abel
  exact h1

/-- Canonical evaluation homomorphism from the structure group of a left brace's Yang--Baxter
solution onto its multiplicative group $(G, \cdot)$, induced by the factorization
$a \cdot b = \lambda_a(b) \cdot \rho_b(a)$. -/
def structureGroupEval (G : Type*) [LeftBrace G] :
    YangBaxter.StructureGroup (LeftBrace.toInvolutiveNondegenerateYBESolution G) →* G :=
  YangBaxter.StructureGroup.toGroup (fun a : G ↦ a) fun a b ↦ by
    have h := LeftBrace.mul_eq_lambda_mul_ybeRight a b
    simpa only [toInvolutiveNondegenerateYBESolution_apply, YangBaxter.ybeRight_apply,
      toYBE_eq] using h

/-- Evaluating `LeftBrace.structureGroupEval G` on a generator `of r a` returns $a$. -/
@[simp, grind =]
lemma structureGroupEval_of {G : Type*} [LeftBrace G] (a : G) :
    structureGroupEval G
      (YangBaxter.StructureGroup.of (LeftBrace.toInvolutiveNondegenerateYBESolution G) a) = a := by
  exact YangBaxter.StructureGroup.toGroup_of _ _ a

/-- For every left brace $G$, the generator map $G \to G(G, r_G)$ into the structure group of
its canonical Yang--Baxter solution is injective. -/
theorem structureGroup_of_injective (G : Type*) [LeftBrace G] :
    Function.Injective
      (YangBaxter.StructureGroup.of (LeftBrace.toInvolutiveNondegenerateYBESolution G)) := by
  intro a b hab
  have h := congr_arg (structureGroupEval G) hab
  simpa only [structureGroupEval_of] using h

end BraceStructureGroup

section SqDoubleCycleSet

/-- The cycle-set double permutation $\sigma_{(a, u)}(b, v) = (\lambda_{a^{-1}}(b), a^{-1} v)$ on
$G \times G$ attached to a left brace $G$. -/
def sqDoubleSigma {G : Type*} [LeftBrace G] (p : G × G) : Equiv.Perm (G × G) where
  toFun q := (LeftBrace.lambda p.1⁻¹ q.1, p.1⁻¹ * q.2)
  invFun q := (LeftBrace.lambda p.1 q.1, p.1 * q.2)
  left_inv q := by
    ext
    · exact LeftBrace.apply_lambda_inv_self p.1 q.1
    · exact mul_inv_cancel_left p.1 q.2
  right_inv q := by
    ext
    · exact LeftBrace.lambda_inv_self_apply p.1 q.1
    · exact inv_mul_cancel_left p.1 q.2

/-- Forward action of `LeftBrace.sqDoubleSigma`. -/
@[simp, grind =]
lemma sqDoubleSigma_apply {G : Type*} [LeftBrace G] (a u b v : G) :
    sqDoubleSigma (a, u) (b, v) = (LeftBrace.lambda a⁻¹ b, a⁻¹ * v) := by rfl

/-- Inverse action of `LeftBrace.sqDoubleSigma`. -/
@[simp, grind =]
lemma sqDoubleSigma_symm_apply {G : Type*} [LeftBrace G] (a u b v : G) :
    (sqDoubleSigma (a, u)).symm (b, v) = (LeftBrace.lambda a b, a * v) := by rfl

/-- The Etingof--Schedler--Soloviev / Ced\'o--Jespers--Okni\'nski cycle set structure on
$G \times G$ for any left brace $G$, defined by
$\sigma_{(a, u)}(b, v) = (\lambda_{a^{-1}}(b), a^{-1} v)$. -/
@[instance_reducible]
def sqDoubleCycleSet (G : Type*) [LeftBrace G] : YangBaxter.CycleSet (G × G) where
  sigma := sqDoubleSigma
  cycle_eq x y z := by
    rcases x with ⟨a, u⟩
    rcases y with ⟨b, v⟩
    rcases z with ⟨c, w⟩
    ext
    · change LeftBrace.sigmaPerm (LeftBrace.sigmaPerm a b) (LeftBrace.sigmaPerm a c) =
        LeftBrace.sigmaPerm (LeftBrace.sigmaPerm b a) (LeftBrace.sigmaPerm b c)
      exact LeftBrace.cycle_eq_sigmaPerm a b c
    · change (LeftBrace.sigmaPerm a b)⁻¹ * (a⁻¹ * w) =
        (LeftBrace.sigmaPerm b a)⁻¹ * (b⁻¹ * w)
      rw [← mul_assoc, ← mul_assoc, LeftBrace.sigmaPerm_inv_mul_inv a b]

/-- The permutation $\sigma_p$ of `LeftBrace.sqDoubleCycleSet G` is `sqDoubleSigma p`. -/
@[simp, grind =]
lemma sqDoubleCycleSet_sigma_eq {G : Type*} [LeftBrace G] (p : G × G) :
    @YangBaxter.CycleSet.sigma (G × G) (sqDoubleCycleSet G) p = sqDoubleSigma p := by rfl

/-- Explicit forward formula for the cycle set action of `LeftBrace.sqDoubleCycleSet G`. -/
@[grind =]
lemma sqDoubleCycleSet_sigma_apply {G : Type*} [LeftBrace G] (a u b v : G) :
    @YangBaxter.CycleSet.sigma (G × G) (sqDoubleCycleSet G) (a, u) (b, v) =
      (LeftBrace.lambda a⁻¹ b, a⁻¹ * v) := by rfl

/-- Explicit inverse formula for the cycle set action of `LeftBrace.sqDoubleCycleSet G`. -/
@[grind =]
lemma sqDoubleCycleSet_sigma_symm_apply {G : Type*} [LeftBrace G] (a u b v : G) :
    (@YangBaxter.CycleSet.sigma (G × G) (sqDoubleCycleSet G) (a, u)).symm (b, v) =
      (LeftBrace.lambda a b, a * v) := by rfl

/-- Explicit squaring permutation $(a, u) \mapsto (-a^{-1}, a^{-1} u)$ of `sqDoubleCycleSet G`,
with inverse $(b, v) \mapsto ((-b)^{-1}, (-b)^{-1} v)$. -/
def sqDoubleSqMapPerm (G : Type*) [LeftBrace G] : Equiv.Perm (G × G) where
  toFun p := (-p.1⁻¹, p.1⁻¹ * p.2)
  invFun q := ((-q.1)⁻¹, (-q.1)⁻¹ * q.2)
  left_inv p := by
    ext
    · dsimp only
      rw [neg_neg, inv_inv]
    · dsimp only
      rw [neg_neg, inv_inv, mul_inv_cancel_left]
  right_inv q := by
    ext
    · dsimp only
      rw [inv_inv, neg_neg]
    · dsimp only
      rw [inv_inv, mul_inv_cancel_left]

/-- Forward formula for `LeftBrace.sqDoubleSqMapPerm`. -/
@[simp, grind =]
lemma sqDoubleSqMapPerm_apply {G : Type*} [LeftBrace G] (a u : G) :
    sqDoubleSqMapPerm G (a, u) = (-a⁻¹, a⁻¹ * u) := by rfl

/-- Inverse formula for `LeftBrace.sqDoubleSqMapPerm`. -/
@[simp, grind =]
lemma sqDoubleSqMapPerm_symm_apply {G : Type*} [LeftBrace G] (b v : G) :
    (sqDoubleSqMapPerm G).symm (b, v) = ((-b)⁻¹, (-b)⁻¹ * v) := by rfl

/-- The cycle-set double `LeftBrace.sqDoubleCycleSet G` is non-degenerate for every left brace
$G$ (with no finiteness hypothesis). -/
theorem isNondegenerate_sqDoubleCycleSet (G : Type*) [LeftBrace G] :
    @YangBaxter.CycleSet.IsNondegenerate (G × G) (sqDoubleCycleSet G) := by
  let _ : YangBaxter.CycleSet (G × G) := sqDoubleCycleSet G
  refine YangBaxter.CycleSet.isNondegenerate_iff.mpr ?_
  have hsq : @YangBaxter.CycleSet.sqMap (G × G) (sqDoubleCycleSet G) = sqDoubleSqMapPerm G := by
    funext ⟨a, u⟩
    change (LeftBrace.lambda a⁻¹ a, a⁻¹ * u) = (-a⁻¹, a⁻¹ * u)
    have hneg : LeftBrace.lambda a⁻¹ a = -a⁻¹ := by
      simpa only [YangBaxter.CycleSet.sqMap_apply, LeftBrace.sigma_apply] using
        LeftBrace.sqMap_eq_neg_inv a
    rw [hneg]
  rw [hsq]
  exact (sqDoubleSqMapPerm G).bijective

/-- Bundled non-degenerate cycle set structure on $G \times G$ attached to a left brace $G$. -/
def sqDoubleNondegenerateCycleSet (G : Type*) [LeftBrace G] :
    YangBaxter.NondegenerateCycleSet (G × G) where
  toCycleSet := sqDoubleCycleSet G
  bijective_sqMap :=
    (@YangBaxter.CycleSet.isNondegenerate_iff (G × G) (sqDoubleCycleSet G)).mp
      (isNondegenerate_sqDoubleCycleSet G)

/-- The underlying `CycleSet` of `sqDoubleNondegenerateCycleSet G` is `sqDoubleCycleSet G`. -/
@[simp, grind =]
lemma sqDoubleNondegenerateCycleSet_toCycleSet (G : Type*) [LeftBrace G] :
    (sqDoubleNondegenerateCycleSet G).toCycleSet = sqDoubleCycleSet G := by rfl

/-- Explicit action of `sqDoubleNondegenerateCycleSet G`. -/
@[simp, grind =]
lemma sqDoubleNondegenerateCycleSet_sigma_apply {G : Type*} [LeftBrace G] (a u b v : G) :
    (sqDoubleNondegenerateCycleSet G).sigma (a, u) (b, v) =
      (LeftBrace.lambda a⁻¹ b, a⁻¹ * v) := by rfl

/-- The involutive non-degenerate set-theoretic Yang--Baxter solution on $G \times G$ associated
to `LeftBrace.sqDoubleNondegenerateCycleSet G`. -/
def sqDoubleYBESolution (G : Type*) [LeftBrace G] :
    YangBaxter.InvolutiveNondegenerateYBESolution (G × G) :=
  (sqDoubleNondegenerateCycleSet G).toInvolutiveNondegenerateYBESolution

/-- Definitional formula for `LeftBrace.sqDoubleYBESolution`. -/
lemma sqDoubleYBESolution_def (G : Type*) [LeftBrace G] :
    sqDoubleYBESolution G =
      (sqDoubleNondegenerateCycleSet G).toInvolutiveNondegenerateYBESolution := by rfl

/-- Explicit coordinate evaluation of `LeftBrace.sqDoubleYBESolution G`:
$r((a, u), (b, v)) = ((\lambda_a(b), a v), (\lambda_{\lambda_a(b)^{-1}}(a),
\lambda_a(b)^{-1} u))$. -/
@[simp, grind =]
lemma sqDoubleYBESolution_apply {G : Type*} [LeftBrace G] (a u b v : G) :
    sqDoubleYBESolution G ((a, u), (b, v)) =
      ((LeftBrace.lambda a b, a * v),
        (LeftBrace.lambda (LeftBrace.lambda a b)⁻¹ a, (LeftBrace.lambda a b)⁻¹ * u)) := by rfl

/-- Two pairs $(a, u), (a', u') \in G \times G$ are equivalent under the retraction relation of
`sqDoubleCycleSet G` if and only if $a = a'$. -/
theorem sqDoubleRetractSetoid_rel_iff {G : Type*} [LeftBrace G] (a u a' u' : G) :
    @YangBaxter.CycleSet.retractSetoid (G × G) (sqDoubleCycleSet G) (a, u) (a', u') ↔ a = a' := by
  let _ : YangBaxter.CycleSet (G × G) := sqDoubleCycleSet G
  rw [YangBaxter.CycleSet.retractSetoid_rel]
  constructor
  · intro h
    have h01 := congr_arg (fun p : Equiv.Perm (G × G) ↦ (p (0, 1)).2) h
    simp only [sqDoubleCycleSet_sigma_apply, mul_one] at h01
    exact inv_injective h01
  · rintro rfl
    ext ⟨b, v⟩ <;> rfl

/-- Equality criterion for retraction classes in `sqDoubleCycleSet G`. -/
@[grind =]
theorem sqDoubleRetMk_eq_iff {G : Type*} [LeftBrace G] (a u a' u' : G) :
    @YangBaxter.CycleSet.retMk (G × G) (sqDoubleCycleSet G) (a, u) =
      @YangBaxter.CycleSet.retMk (G × G) (sqDoubleCycleSet G) (a', u') ↔ a = a' := by
  let _ : YangBaxter.CycleSet (G × G) := sqDoubleCycleSet G
  rw [YangBaxter.CycleSet.retMk_eq_iff, ← YangBaxter.CycleSet.retractSetoid_rel]
  exact sqDoubleRetractSetoid_rel_iff a u a' u'

/-- Explicit cycle set isomorphism $\mathrm{Ret}(G \times G) \simeq G$ sending $[(a, u)] \mapsto a$
for every left brace $G$ (without finiteness). -/
def sqDoubleRetEquiv (G : Type*) [LeftBrace G] :
    @YangBaxter.CycleSetEquiv (@YangBaxter.CycleSet.Ret (G × G) (sqDoubleCycleSet G)) G
      (@YangBaxter.CycleSet.instCycleSetRet (G × G) (sqDoubleCycleSet G)
        (@YangBaxter.CycleSet.instIsCongruenceRetractOfNondegenerate (G × G)
          (sqDoubleCycleSet G) (isNondegenerate_sqDoubleCycleSet G)))
      LeftBrace.instCycleSet := by
  let instCS : YangBaxter.CycleSet (G × G) := sqDoubleCycleSet G
  let instND : YangBaxter.CycleSet.IsNondegenerate (G × G) := isNondegenerate_sqDoubleCycleSet G
  let instCong : YangBaxter.CycleSet.IsCongruence (G × G)
      (YangBaxter.CycleSet.retractSetoid (G × G)) :=
    YangBaxter.CycleSet.instIsCongruenceRetractOfNondegenerate
  exact
    { toFun := Quotient.lift Prod.fst fun p q hpq ↦
        (sqDoubleRetractSetoid_rel_iff p.1 p.2 q.1 q.2).mp hpq
      invFun := fun a ↦ YangBaxter.CycleSet.retMk (a, (1 : G))
      left_inv := fun q ↦ Quotient.inductionOn q fun ⟨a, u⟩ ↦
        (sqDoubleRetMk_eq_iff a 1 a u).mpr rfl
      right_inv := fun _ ↦ rfl
      map_sigma' := fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun ⟨a, u⟩ ⟨b, v⟩ ↦ rfl }

/-- Forward evaluation of `LeftBrace.sqDoubleRetEquiv G` on a retraction class. -/
@[simp, grind =]
lemma sqDoubleRetEquiv_apply {G : Type*} [LeftBrace G] (a u : G) :
    sqDoubleRetEquiv G (@YangBaxter.CycleSet.retMk (G × G) (sqDoubleCycleSet G) (a, u)) = a := by
  rfl

/-- Inverse evaluation of `LeftBrace.sqDoubleRetEquiv G`. -/
@[simp, grind =]
lemma sqDoubleRetEquiv_symm_apply {G : Type*} [LeftBrace G] (a : G) :
    (@YangBaxter.CycleSetEquiv.symm
      (@YangBaxter.CycleSet.Ret (G × G) (sqDoubleCycleSet G)) G
      (@YangBaxter.CycleSet.instCycleSetRet (G × G) (sqDoubleCycleSet G)
        (@YangBaxter.CycleSet.instIsCongruenceRetractOfNondegenerate (G × G)
          (sqDoubleCycleSet G) (isNondegenerate_sqDoubleCycleSet G)))
      LeftBrace.instCycleSet (sqDoubleRetEquiv G)) a =
      @YangBaxter.CycleSet.retMk (G × G) (sqDoubleCycleSet G) (a, (1 : G)) := by rfl

/-- Induced Yang--Baxter solution isomorphism between the retraction of `sqDoubleCycleSet G` and
the canonical Yang--Baxter solution `CycleSet.toYBE G` of the left brace $G$. -/
def sqDoubleRetSolEquiv (G : Type*) [LeftBrace G] :
    YangBaxter.SolEquiv
      (@YangBaxter.CycleSet.toYBE (@YangBaxter.CycleSet.Ret (G × G) (sqDoubleCycleSet G))
        (@YangBaxter.CycleSet.instCycleSetRet (G × G) (sqDoubleCycleSet G)
          (@YangBaxter.CycleSet.instIsCongruenceRetractOfNondegenerate (G × G)
            (sqDoubleCycleSet G) (isNondegenerate_sqDoubleCycleSet G))))
      (YangBaxter.CycleSet.toYBE G) :=
  @YangBaxter.CycleSetEquiv.toSolEquiv _ _
    (@YangBaxter.CycleSet.instCycleSetRet (G × G) (sqDoubleCycleSet G)
      (@YangBaxter.CycleSet.instIsCongruenceRetractOfNondegenerate (G × G)
        (sqDoubleCycleSet G) (isNondegenerate_sqDoubleCycleSet G)))
    LeftBrace.instCycleSet (sqDoubleRetEquiv G)

/-- Forward evaluation of `LeftBrace.sqDoubleRetSolEquiv G`. -/
@[simp, grind =]
lemma sqDoubleRetSolEquiv_apply {G : Type*} [LeftBrace G] (a u : G) :
    sqDoubleRetSolEquiv G (@YangBaxter.CycleSet.retMk (G × G) (sqDoubleCycleSet G) (a, u)) = a := by
  rfl

/-- Inverse evaluation of `LeftBrace.sqDoubleRetSolEquiv G`. -/
@[simp, grind =]
lemma sqDoubleRetSolEquiv_symm_apply {G : Type*} [LeftBrace G] (a : G) :
    (sqDoubleRetSolEquiv G).symm a =
      @YangBaxter.CycleSet.retMk (G × G) (sqDoubleCycleSet G) (a, (1 : G)) := by rfl

private def sqDoubleLeftAction (G : Type*) [LeftBrace G] : G →* Equiv.Perm (G × G) where
  toFun a := (sqDoubleSigma (a, (1 : G)))⁻¹
  map_one' := by
    ext ⟨b, v⟩
    · change LeftBrace.lambda (1 : G) b = b
      exact LeftBrace.lambda_one_apply b
    · change (1 : G) * v = v
      exact one_mul v
  map_mul' a₁ a₂ := by
    ext ⟨b, v⟩
    · change LeftBrace.lambda (a₁ * a₂) b = LeftBrace.lambda a₁ (LeftBrace.lambda a₂ b)
      exact LeftBrace.lambda_mul_apply a₁ a₂ b
    · change a₁ * a₂ * v = a₁ * (a₂ * v)
      exact mul_assoc a₁ a₂ v

private lemma sqDoubleLeftAction_apply {G : Type*} [LeftBrace G] (a b v : G) :
    sqDoubleLeftAction G a (b, v) = (LeftBrace.lambda a b, a * v) := by rfl

private lemma sqDoubleLeftAction_range_eq_permGroup (G : Type*) [LeftBrace G] :
    (sqDoubleLeftAction G).range =
      @YangBaxter.CycleSet.permGroup (G × G) (sqDoubleCycleSet G) := by
  let _ : YangBaxter.CycleSet (G × G) := sqDoubleCycleSet G
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    exact Subgroup.inv_mem _ (YangBaxter.CycleSet.sigma_mem_permGroup (a, (1 : G)))
  · rw [YangBaxter.CycleSet.permGroup_def, Subgroup.closure_le]
    rintro _ ⟨⟨a, u⟩, rfl⟩
    refine ⟨a⁻¹, ?_⟩
    ext ⟨b, v⟩ <;> rfl

/-- Explicit group isomorphism $\mathcal{G}(G \times G, \sigma) \simeq^* (G, \cdot)$ identifying
the permutation group of `LeftBrace.sqDoubleCycleSet G` with the multiplicative group of the
left brace $G$. -/
def sqDoublePermGroupMulEquiv (G : Type*) [LeftBrace G] :
    @YangBaxter.CycleSet.permGroup (G × G) (sqDoubleCycleSet G) ≃* G where
  toFun p := (p.val (0, 1)).2
  invFun a := ⟨sqDoubleLeftAction G a, by
    rw [← sqDoubleLeftAction_range_eq_permGroup G]
    exact ⟨a, rfl⟩⟩
  left_inv p := by
    have hp : p.val ∈ (sqDoubleLeftAction G).range := by
      rw [sqDoubleLeftAction_range_eq_permGroup G]
      exact p.property
    rcases hp with ⟨a, ha⟩
    ext1
    dsimp only
    have hval : (p.val (0, 1)).2 = a := by
      rw [← ha, sqDoubleLeftAction_apply, mul_one]
    rw [hval, ha]
  right_inv a := by
    change (sqDoubleLeftAction G a (0, 1)).2 = a
    rw [sqDoubleLeftAction_apply, mul_one]
  map_mul' p q := by
    have hp : p.val ∈ (sqDoubleLeftAction G).range := by
      rw [sqDoubleLeftAction_range_eq_permGroup G]
      exact p.property
    have hq : q.val ∈ (sqDoubleLeftAction G).range := by
      rw [sqDoubleLeftAction_range_eq_permGroup G]
      exact q.property
    rcases hp with ⟨a, ha⟩
    rcases hq with ⟨b, hb⟩
    change ((p.val * q.val) (0, 1)).2 = (p.val (0, 1)).2 * (q.val (0, 1)).2
    rw [← ha, ← hb, ← map_mul, sqDoubleLeftAction_apply, sqDoubleLeftAction_apply,
      sqDoubleLeftAction_apply, mul_one, mul_one, mul_one]

/-- Forward evaluation of `LeftBrace.sqDoublePermGroupMulEquiv G`. -/
@[simp, grind =]
lemma sqDoublePermGroupMulEquiv_apply {G : Type*} [LeftBrace G]
    (p : @YangBaxter.CycleSet.permGroup (G × G) (sqDoubleCycleSet G)) :
    sqDoublePermGroupMulEquiv G p = (p.val (0, 1)).2 := by rfl

/-- Evaluating `sqDoublePermGroupMulEquiv G` on a generator $\sigma_{(a, u)}$ returns $a^{-1}$. -/
@[grind =]
lemma sqDoublePermGroupMulEquiv_sigma {G : Type*} [LeftBrace G] (a u : G) :
    sqDoublePermGroupMulEquiv G
      ⟨@YangBaxter.CycleSet.sigma (G × G) (sqDoubleCycleSet G) (a, u),
        @YangBaxter.CycleSet.sigma_mem_permGroup (G × G) (sqDoubleCycleSet G) (a, u)⟩ = a⁻¹ := by
  change (sqDoubleSigma (a, u) (0, 1)).2 = a⁻¹
  rw [sqDoubleSigma_apply, mul_one]

/-- Action of the inverse `(sqDoublePermGroupMulEquiv G).symm a` on $(b, v) \in G \times G$. -/
@[simp, grind =]
lemma sqDoublePermGroupMulEquiv_symm_coe_apply {G : Type*} [LeftBrace G] (a b v : G) :
    (((sqDoublePermGroupMulEquiv G).symm a :
      @YangBaxter.CycleSet.permGroup (G × G) (sqDoubleCycleSet G)) :
      Equiv.Perm (G × G)) (b, v) = (LeftBrace.lambda a b, a * v) := by rfl

end SqDoubleCycleSet

end LeftBrace

section ConcreteExamples

namespace ZMod4LeftBrace

/-- The Yang--Baxter solution `LeftBrace.sqDoubleYBESolution ZMod4LeftBrace` is not square-free. -/
theorem sqDoubleYBESolution_not_isSquareFree :
    ¬ YangBaxter.IsSquareFree (LeftBrace.sqDoubleYBESolution ZMod4LeftBrace) := by
  intro hsf
  have h1 := congr_arg (fun p ↦ p.1.1) (hsf (mk 1, mk 0))
  simp only [LeftBrace.sqDoubleYBESolution_apply, ZMod4LeftBrace.lambda_mk1_mk1] at h1
  exact absurd (congr_arg ZMod4LeftBrace.val h1) (by decide)

/-- The Yang--Baxter solution `LeftBrace.sqDoubleYBESolution ZMod4LeftBrace` is not the trivial
solution. -/
theorem sqDoubleYBESolution_not_isTrivialSolution :
    ¬ YangBaxter.IsTrivialSolution (LeftBrace.sqDoubleYBESolution ZMod4LeftBrace) :=
  fun htriv ↦ sqDoubleYBESolution_not_isSquareFree htriv.isSquareFree

/-- Explicit nontrivial quadratic relation $\mathrm{of}(1) \cdot \mathrm{of}(1) =
\mathrm{of}(3) \cdot \mathrm{of}(3)$ in the structure monoid of `ZMod4LeftBrace`. -/
theorem structureMonoid_of_mk1_mul_self :
    YangBaxter.StructureMonoid.of
        (LeftBrace.toInvolutiveNondegenerateYBESolution ZMod4LeftBrace) (mk 1) *
      YangBaxter.StructureMonoid.of
        (LeftBrace.toInvolutiveNondegenerateYBESolution ZMod4LeftBrace) (mk 1) =
    YangBaxter.StructureMonoid.of
        (LeftBrace.toInvolutiveNondegenerateYBESolution ZMod4LeftBrace) (mk 3) *
      YangBaxter.StructureMonoid.of
        (LeftBrace.toInvolutiveNondegenerateYBESolution ZMod4LeftBrace) (mk 3) := by
  have hrel := YangBaxter.StructureMonoid.of_mul_of_eq
    (LeftBrace.toInvolutiveNondegenerateYBESolution ZMod4LeftBrace) (mk 1) (mk 1)
  have hpair : LeftBrace.toInvolutiveNondegenerateYBESolution ZMod4LeftBrace (mk 1, mk 1) =
      (mk 3, mk 3) := by
    rw [LeftBrace.toInvolutiveNondegenerateYBESolution_def,
      YangBaxter.NondegenerateCycleSet.toInvolutiveNondegenerateYBESolution_def,
      LeftBrace.toNondegenerateCycleSet_toCycleSet]
    exact ZMod4LeftBrace.toYBE_mk1_mk1
  simpa only [hpair] using hrel

/-- In the structure group of `ZMod4LeftBrace`, the generators `mk 1` and `mk 3` are distinct. -/
theorem structureGroup_of_mk1_ne_mk3 :
    YangBaxter.StructureGroup.of
        (LeftBrace.toInvolutiveNondegenerateYBESolution ZMod4LeftBrace) (mk 1) ≠
      YangBaxter.StructureGroup.of
        (LeftBrace.toInvolutiveNondegenerateYBESolution ZMod4LeftBrace) (mk 3) := by
  intro heq
  have h13 := LeftBrace.structureGroup_of_injective ZMod4LeftBrace heq
  exact absurd (congr_arg ZMod4LeftBrace.val h13) (by decide)

end ZMod4LeftBrace

end ConcreteExamples
