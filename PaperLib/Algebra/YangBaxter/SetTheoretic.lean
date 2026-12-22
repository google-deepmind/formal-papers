module

public import PaperLib.Algebra.LeftBrace.YangBaxter
public import PaperLib.CategoryTheory.RegularCategory.SemiAbelian
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Set-Theoretic Solutions of the Quantum Yang--Baxter Equation and Their Categories

This module extends `PaperLib.Algebra.LeftBrace.YangBaxter` with the set-theoretic quantum
Yang--Baxter equation (QYBE), its bi-magma characterization and equivalence with the braid equation
via coordinate twist, unitarity, diagonal type, the left-right / right-left non-degeneracy
dictionary, Baaj--Long--Skandalis (BLS), Lyubashenko-type, and Frobenius--Separability (FS)
solutions, morphisms and automorphism groups, the categories `YangBaxter.QSolCat`,
`YangBaxter.BraidSolCat`, and `YangBaxter.LyubashenkoCat`, binary products, and categorical
invariance of Barr-exactness and binary products across equivalences of categories.

## Main declarations

- `YangBaxter.map13`, `YangBaxter.IsQYBESolution`, `YangBaxter.isQYBESolution_iff_bimag`,
  `YangBaxter.isYBESolution_iff_isQYBESolution_swap_comp`,
  `YangBaxter.isQYBESolution_iff_isYBESolution_swap_comp`: QYBE, bi-magma axioms, braid dictionary.
- `YangBaxter.IsUnitary`, `YangBaxter.IsDiagonal`, `YangBaxter.IsLeftRightNondegenerate`,
  `YangBaxter.IsRightLeftNondegenerate`,
  `YangBaxter.isLeftRightNondegenerate_iff_swap_comp_rightLeft`: unitarity, diagonal type, and
  non-degeneracy dictionary.
- `YangBaxter.IsCommutative`, `YangBaxter.IsCocommutative`, `YangBaxter.IsLongSolution`,
  `YangBaxter.IsBLS`, `YangBaxter.IsLyubashenkoType`,
  `YangBaxter.isLyubashenkoType_iff_exists_partition`, `YangBaxter.IsFSSolution`:
  BLS, Lyubashenko-type, and FS solutions.
- `YangBaxter.IsSolHom`, `YangBaxter.SolEquiv`, `YangBaxter.SolAut`,
  `YangBaxter.solAutSwapCompMulEquiv`: homomorphisms, equivalences, automorphism groups, and
  isomorphism invariants.
- `YangBaxter.QSolCat`, `YangBaxter.BraidSolCat`, `YangBaxter.braidEquivQSol`,
  `YangBaxter.prodSol`, `YangBaxter.LyubashenkoCat`, `YangBaxter.lyubashenkoToQSol`:
  bundled categories, binary products, and sub-solution closure.
- `YangBaxter.exists_isKernelPair_of_equivalence_isBarrExact`,
  `YangBaxter.isEmpty_equivalence_of_not_effective_of_isBarrExact`,
  `YangBaxter.isEmpty_equivalence_of_not_hasBinaryProducts`: categorical equivalence obstructions.
- Positive and negative nontrivial separation witnesses for all main solution classes.

## References

* V. Bardakov, B. Chuzinov, I. Emel'yanenkov, M. Ivanov, T. Kozlovskaya, et al.,
  *Set-theoretical solutions of simplex equations*, arXiv:2206.08906 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace YangBaxter
open CategoryTheory CategoryTheory.Limits

/-! ### Section 1: QYBE, Bi-Magma Equations, and Braid-to-QYBE Equivalence -/

section QYBE
variable {X : Type*}

/-- For $r : X \times X \to X \times X$, `YangBaxter.map13` is
$(\mathrm{id}_X \times \tau_X) \circ r_{12} \circ (\mathrm{id}_X \times \tau_X)$, acting on the
first and third coordinates of $X \times X \times X$ by $r$ and fixing the middle coordinate. -/
def map13 (r : X × X → X × X) (t : X × X × X) : X × X × X :=
  ((r (t.1, t.2.2)).1, t.2.1, (r (t.1, t.2.2)).2)

lemma map13_def (r : X × X → X × X) (t : X × X × X) :
    map13 r t = ((r (t.1, t.2.2)).1, t.2.1, (r (t.1, t.2.2)).2) := rfl

@[simp, grind =] lemma map13_apply (r : X × X → X × X) (x y z : X) :
    map13 r (x, y, z) = ((r (x, z)).1, y, (r (x, z)).2) := rfl

/-- Conjugation formula expressing `YangBaxter.map13` via `YangBaxter.map12` and coordinate
swap in the last two entries. -/
theorem map13_eq_swap_comp (r : X × X → X × X) :
    map13 r = (Prod.map id Prod.swap) ∘ map12 r ∘ (Prod.map id Prod.swap) :=
  funext fun ⟨_, _, _⟩ ↦ rfl

/-- A map $r : X \times X \to X \times X$ is a set-theoretic solution of the quantum Yang--Baxter
equation (QYBE) if $r^{12} \circ r^{13} \circ r^{23} = r^{23} \circ r^{13} \circ r^{12}$. -/
def IsQYBESolution (r : X × X → X × X) : Prop :=
  map12 r ∘ map13 r ∘ map23 r = map23 r ∘ map13 r ∘ map12 r

lemma isQYBESolution_def (r : X × X → X × X) :
    IsQYBESolution r = (map12 r ∘ map13 r ∘ map23 r = map23 r ∘ map13 r ∘ map12 r) := rfl

@[simp, grind =] lemma isQYBESolution_iff (r : X × X → X × X) :
    IsQYBESolution r ↔
      map12 r ∘ map13 r ∘ map23 r = map23 r ∘ map13 r ∘ map12 r := Iff.rfl

/-- Pointwise characterization of `YangBaxter.IsQYBESolution` on triples in
$X \times X \times X$. -/
theorem isQYBESolution_iff_forall (r : X × X → X × X) :
    IsQYBESolution r ↔ ∀ x y z : X,
      map12 r (map13 r (map23 r (x, y, z))) = map23 r (map13 r (map12 r (x, y, z))) :=
  ⟨fun h x y z ↦ congr_fun h (x, y, z), fun h ↦ funext fun ⟨x, y, z⟩ ↦ h x y z⟩

/-- The identity map on $X \times X$ is a set-theoretic solution of the QYBE. -/
theorem isQYBESolution_id : IsQYBESolution (id : X × X → X × X) :=
  (isQYBESolution_iff_forall _).mpr fun _ _ _ ↦ rfl

/-- Bi-magma three-equation characterization of `YangBaxter.IsQYBESolution`: writing
$x \cdot y = (r(x, y))_1$ and $x \ast y = (r(x, y))_2$, $r$ satisfies the QYBE iff the three
Yang--Baxter bi-magma identities hold for all $x, y, z \in X$. -/
theorem isQYBESolution_iff_bimag (r : X × X → X × X) :
    IsQYBESolution r ↔
      ∀ x y z : X,
        (r ((r (x, y)).1, z)).1 = (r ((r (x, (r (y, z)).2)).1, (r (y, z)).1)).1 ∧
        (r ((r (x, (r (y, z)).2)).1, (r (y, z)).1)).2 =
          (r ((r (x, y)).2, (r ((r (x, y)).1, z)).2)).1 ∧
        (r (x, (r (y, z)).2)).2 =
          (r ((r (x, y)).2, (r ((r (x, y)).1, z)).2)).2 := by
  rw [isQYBESolution_iff_forall]
  refine forall₃_congr fun x y z ↦ ?_
  simp only [map12_apply, map13_apply, map23_apply, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h2, h3⟩⟩

/-- A map $R : X \times X \to X \times X$ satisfies the braid equation iff $\tau_X \circ R$
satisfies the quantum Yang--Baxter equation. -/
theorem isYBESolution_iff_isQYBESolution_swap_comp (R : X × X → X × X) :
    IsYBESolution R ↔ IsQYBESolution (Prod.swap ∘ R) := by
  rw [isYBESolution_iff_forall, isQYBESolution_iff_forall]
  refine forall₃_congr fun x y z ↦ ?_
  simp only [map12_apply, map13_apply, map23_apply, Function.comp_apply, Prod.fst_swap,
    Prod.snd_swap, Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h3.symm, h2.symm, h1.symm⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h3.symm, h2.symm, h1.symm⟩⟩

/-- A map $r : X \times X \to X \times X$ satisfies the quantum Yang--Baxter equation iff
$\tau_X \circ r$ satisfies the braid equation. -/
theorem isQYBESolution_iff_isYBESolution_swap_comp (r : X × X → X × X) :
    IsQYBESolution r ↔ IsYBESolution (Prod.swap ∘ r) := by
  rw [isYBESolution_iff_isQYBESolution_swap_comp]
  have h : Prod.swap ∘ (Prod.swap ∘ r) = r := funext fun p ↦ Prod.swap_swap (r p)
  rw [h]

/-- A map $r : X \times X \to X \times X$ is unitary if $r^{21} \circ r = \mathrm{id}_{X \times X}$,
where $r^{21} = \tau_X \circ r \circ \tau_X$. -/
def IsUnitary (r : X × X → X × X) : Prop := (Prod.swap ∘ r ∘ Prod.swap) ∘ r = id

lemma isUnitary_def (r : X × X → X × X) :
    IsUnitary r = ((Prod.swap ∘ r ∘ Prod.swap) ∘ r = id) := rfl

@[simp, grind =] lemma isUnitary_iff (r : X × X → X × X) :
    IsUnitary r ↔ (Prod.swap ∘ r ∘ Prod.swap) ∘ r = id := Iff.rfl

/-- Pointwise characterization of `YangBaxter.IsUnitary`. -/
theorem isUnitary_iff_forall (r : X × X → X × X) :
    IsUnitary r ↔ ∀ x y : X, Prod.swap (r (Prod.swap (r (x, y)))) = (x, y) :=
  ⟨fun h x y ↦ congr_fun h (x, y), fun h ↦ funext fun ⟨x, y⟩ ↦ h x y⟩

/-- For any $R : X \times X \to X \times X$, $\tau_X \circ R$ is unitary iff $R$ is involutive. -/
theorem isUnitary_swap_comp_iff_involutive (R : X × X → X × X) :
    IsUnitary (Prod.swap ∘ R) ↔ Function.Involutive R := by
  rw [isUnitary_iff_forall]
  exact ⟨fun h ⟨x, y⟩ ↦ by simpa only [Function.comp_apply, Prod.swap_swap] using h x y,
    fun h x y ↦ by simpa only [Function.comp_apply, Prod.swap_swap] using h (x, y)⟩

/-- Every unitary map $r : X \times X \to X \times X$ is bijective. -/
theorem IsUnitary.bijective {r : X × X → X × X} (h : IsUnitary r) : Function.Bijective r := by
  have hs : Prod.swap ∘ (Prod.swap ∘ r) = r := funext fun p ↦ Prod.swap_swap (r p)
  have hinv := (isUnitary_swap_comp_iff_involutive (Prod.swap ∘ r)).mp (by rwa [hs])
  simpa only [hs] using Prod.swap_bijective.comp hinv.bijective

/-- A map $r : X \times X \to X \times X$ is of diagonal type if $r(x, x) = (x, x)$ for all
$x \in X$. -/
def IsDiagonal (r : X × X → X × X) : Prop := ∀ x : X, r (x, x) = (x, x)

lemma isDiagonal_def (r : X × X → X × X) : IsDiagonal r = (∀ x : X, r (x, x) = (x, x)) := rfl

@[simp, grind =] lemma isDiagonal_iff (r : X × X → X × X) :
    IsDiagonal r ↔ ∀ x : X, r (x, x) = (x, x) := Iff.rfl

/-- Diagonal type is preserved under post-composition with `Prod.swap`. -/
theorem isDiagonal_swap_comp_iff (R : X × X → X × X) :
    IsDiagonal (Prod.swap ∘ R) ↔ IsDiagonal R := by
  refine forall_congr' fun x ↦ ⟨fun h ↦ ?_, fun h ↦ by
    simp only [Function.comp_apply, h]; rfl⟩
  simpa only [Function.comp_apply, Prod.swap_swap, Prod.swap_prod_mk] using congr_arg Prod.swap h

/-- A map $r : X \times X \to X \times X$ is left-right non-degenerate if every left translation
$y \mapsto (r(x, y))_1$ and every right translation $x \mapsto (r(x, y))_2$ is bijective. -/
def IsLeftRightNondegenerate (r : X × X → X × X) : Prop :=
  (∀ x : X, Function.Bijective (ybeLeft r x)) ∧ (∀ y : X, Function.Bijective (ybeRight r y))

lemma isLeftRightNondegenerate_def (r : X × X → X × X) :
    IsLeftRightNondegenerate r = ((∀ x : X, Function.Bijective (ybeLeft r x)) ∧
      (∀ y : X, Function.Bijective (ybeRight r y))) := rfl

@[simp, grind =] lemma isLeftRightNondegenerate_iff (r : X × X → X × X) :
    IsLeftRightNondegenerate r ↔ (∀ x : X, Function.Bijective (ybeLeft r x)) ∧
      (∀ y : X, Function.Bijective (ybeRight r y)) := Iff.rfl

/-- Decomposition of `YangBaxter.IsNondegenerateYBESolution` into `YangBaxter.IsYBESolution`
and `YangBaxter.IsLeftRightNondegenerate`. -/
theorem isNondegenerateYBESolution_iff_and (r : X × X → X × X) :
    IsNondegenerateYBESolution r ↔ IsYBESolution r ∧ IsLeftRightNondegenerate r := Iff.rfl

/-- A map $r : X \times X \to X \times X$ is right-left non-degenerate if every right translation
$x \mapsto (r(x, a))_1$ of the first operation and every left translation $x \mapsto (r(a, x))_2$
of the second operation is bijective. -/
def IsRightLeftNondegenerate (r : X × X → X × X) : Prop :=
  (∀ a : X, Function.Bijective (fun x ↦ (r (x, a)).1)) ∧
    (∀ a : X, Function.Bijective (fun x ↦ (r (a, x)).2))

lemma isRightLeftNondegenerate_def (r : X × X → X × X) :
    IsRightLeftNondegenerate r = ((∀ a : X, Function.Bijective (fun x ↦ (r (x, a)).1)) ∧
      (∀ a : X, Function.Bijective (fun x ↦ (r (a, x)).2))) := rfl

@[simp, grind =] lemma isRightLeftNondegenerate_iff (r : X × X → X × X) :
    IsRightLeftNondegenerate r ↔ (∀ a : X, Function.Bijective (fun x ↦ (r (x, a)).1)) ∧
      (∀ a : X, Function.Bijective (fun x ↦ (r (a, x)).2)) := Iff.rfl

/-- Non-degeneracy dictionary between the braid and QYBE conventions: $R$ is left-right
non-degenerate iff $\tau_X \circ R$ is right-left non-degenerate. -/
theorem isLeftRightNondegenerate_iff_swap_comp_rightLeft (R : X × X → X × X) :
    IsLeftRightNondegenerate R ↔ IsRightLeftNondegenerate (Prod.swap ∘ R) := by
  simp only [isLeftRightNondegenerate_iff, isRightLeftNondegenerate_iff, Function.comp_apply,
    Prod.fst_swap, Prod.snd_swap, ybeLeft_def, ybeRight_def]
  exact and_comm

end QYBE

/-! ### Section 2: BLS, Lyubashenko-Type, and FS Solutions -/

section SpecialFamilies
variable {X : Type*}

/-- A map $r : X \times X \to X \times X$ is commutative if $r^{12} r^{13} = r^{13} r^{12}$. -/
def IsCommutative (r : X × X → X × X) : Prop := map12 r ∘ map13 r = map13 r ∘ map12 r

lemma isCommutative_def (r : X × X → X × X) :
    IsCommutative r = (map12 r ∘ map13 r = map13 r ∘ map12 r) := rfl

@[simp, grind =] lemma isCommutative_iff (r : X × X → X × X) :
    IsCommutative r ↔ map12 r ∘ map13 r = map13 r ∘ map12 r := Iff.rfl

/-- A map $r : X \times X \to X \times X$ is cocommutative if $r^{13} r^{23} = r^{23} r^{13}$. -/
def IsCocommutative (r : X × X → X × X) : Prop := map13 r ∘ map23 r = map23 r ∘ map13 r

lemma isCocommutative_def (r : X × X → X × X) :
    IsCocommutative r = (map13 r ∘ map23 r = map23 r ∘ map13 r) := rfl

@[simp, grind =] lemma isCocommutative_iff (r : X × X → X × X) :
    IsCocommutative r ↔ map13 r ∘ map23 r = map23 r ∘ map13 r := Iff.rfl

/-- A map $r : X \times X \to X \times X$ satisfies the set-theoretic Long equation if
$r^{12} \circ r^{23} = r^{23} \circ r^{12}$. -/
def IsLongSolution (r : X × X → X × X) : Prop := map12 r ∘ map23 r = map23 r ∘ map12 r

lemma isLongSolution_def (r : X × X → X × X) :
    IsLongSolution r = (map12 r ∘ map23 r = map23 r ∘ map12 r) := rfl

@[simp, grind =] lemma isLongSolution_iff (r : X × X → X × X) :
    IsLongSolution r ↔ map12 r ∘ map23 r = map23 r ∘ map12 r := Iff.rfl

/-- A map $r : X \times X \to X \times X$ is a Baaj--Long--Skandalis (BLS) solution if it is
commutative, cocommutative, and a solution of the Long equation. -/
def IsBLS (r : X × X → X × X) : Prop :=
  IsCommutative r ∧ IsCocommutative r ∧ IsLongSolution r

lemma isBLS_def (r : X × X → X × X) :
    IsBLS r = (IsCommutative r ∧ IsCocommutative r ∧ IsLongSolution r) := rfl

@[simp, grind =] lemma isBLS_iff (r : X × X → X × X) :
    IsBLS r ↔ IsCommutative r ∧ IsCocommutative r ∧ IsLongSolution r := Iff.rfl

/-- Every BLS solution is a set-theoretic solution of the QYBE. -/
theorem IsBLS.isQYBESolution {r : X × X → X × X} (h : IsBLS r) : IsQYBESolution r := by
  rcases h with ⟨hcomm, hcocomm, hlong⟩
  rw [isQYBESolution_iff]
  calc map12 r ∘ map13 r ∘ map23 r = (map12 r ∘ map23 r) ∘ map13 r := by rw [hcocomm]; rfl
    _ = map23 r ∘ (map12 r ∘ map13 r) := by rw [hlong]; rfl
    _ = map23 r ∘ map13 r ∘ map12 r := by rw [hcomm]

/-- A map $r : X \times X \to X \times X$ is a QYBE solution of Lyubashenko type if it satisfies
the QYBE and there exist an equivalence relation $s$ on $X$ and commuting maps $f, g : X \to X$
preserving every $s$-class such that $r(x, y) = (f(x), g(y))$ whenever $s(x, y)$. -/
def IsLyubashenkoType (r : X × X → X × X) : Prop :=
  IsQYBESolution r ∧ ∃ (s : Setoid X) (f g : X → X),
    (∀ x, s.r (f x) x) ∧ (∀ x, s.r (g x) x) ∧ (∀ x, g (f x) = f (g x)) ∧
      (∀ x y, s.r x y → r (x, y) = (f x, g y))

lemma isLyubashenkoType_def (r : X × X → X × X) :
    IsLyubashenkoType r = (IsQYBESolution r ∧ ∃ (s : Setoid X) (f g : X → X),
      (∀ x, s.r (f x) x) ∧ (∀ x, s.r (g x) x) ∧ (∀ x, g (f x) = f (g x)) ∧
        (∀ x y, s.r x y → r (x, y) = (f x, g y))) := rfl

@[simp, grind =] lemma isLyubashenkoType_iff (r : X × X → X × X) :
    IsLyubashenkoType r ↔ IsQYBESolution r ∧ ∃ (s : Setoid X) (f g : X → X),
      (∀ x, s.r (f x) x) ∧ (∀ x, s.r (g x) x) ∧ (∀ x, g (f x) = f (g x)) ∧
        (∀ x y, s.r x y → r (x, y) = (f x, g y)) := Iff.rfl

/-- Equivalence between `YangBaxter.IsLyubashenkoType` and the explicit indexed-partition
formulation $X = \coprod_{i \in I} X_i$ with commuting block endomorphisms $f_i, g_i : X_i \to X_i$
such that $r(x, y) = (f_i(x), g_i(y))$ for all $x, y \in X_i$. -/
theorem isLyubashenkoType_iff_exists_partition.{u} {X : Type u} (r : X × X → X × X) :
    IsLyubashenkoType r ↔
      IsQYBESolution r ∧
        ∃ (I : Type u) (π : X → I)
          (f g : ∀ i : I, {x : X // π x = i} → {x : X // π x = i}),
          (∀ i x, g i (f i x) = f i (g i x)) ∧
            ∀ i (x y : {x : X // π x = i}), r (x.val, y.val) = ((f i x).val, (g i y).val) := by
  constructor
  · rintro ⟨hq, s, f, g, hfs, hgs, hfg, hr⟩
    exact ⟨hq, Quotient s, Quotient.mk s,
      fun _ x ↦ ⟨f x.val, (Quotient.sound (hfs x.val)).trans x.property⟩,
      fun _ x ↦ ⟨g x.val, (Quotient.sound (hgs x.val)).trans x.property⟩,
      fun _ x ↦ Subtype.ext (hfg x.val),
      fun _ x y ↦ hr x.val y.val (Quotient.exact (x.property.trans y.property.symm))⟩
  · rintro ⟨hq, I, π, f, g, hfg, hr⟩
    have hfib : ∀ (h : ∀ i : I, {x : X // π x = i} → {x : X // π x = i}) (i j : I)
        (x : X) (hi : π x = i) (hj : π x = j), (h i ⟨x, hi⟩).val = (h j ⟨x, hj⟩).val := by
      intro _ _ _ _ hi hj; subst hi hj; rfl
    refine ⟨hq, Setoid.ker π,
      fun x ↦ (f (π x) ⟨x, rfl⟩).val, fun x ↦ (g (π x) ⟨x, rfl⟩).val,
      fun x ↦ (f (π x) ⟨x, rfl⟩).property, fun x ↦ (g (π x) ⟨x, rfl⟩).property,
      fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · dsimp only
      rw [hfib g _ (π x) _ rfl (f (π x) ⟨x, rfl⟩).property,
        hfib f _ (π x) _ rfl (g (π x) ⟨x, rfl⟩).property]
      exact congr_arg Subtype.val (hfg (π x) ⟨x, rfl⟩)
    · dsimp only
      rw [hfib g (π y) (π x) y rfl hxy.symm]
      exact hr (π x) ⟨x, rfl⟩ ⟨y, hxy.symm⟩

/-- Every QYBE solution of diagonal type is of Lyubashenko type (via the singleton partition). -/
theorem IsDiagonal.isLyubashenkoType {r : X × X → X × X} (hq : IsQYBESolution r)
    (hd : IsDiagonal r) : IsLyubashenkoType r :=
  ⟨hq, ⊥, id, id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    fun x _ hxy ↦ by cases hxy; exact hd x⟩

/-- Classical Lyubashenko construction: for any commuting maps $f, g : X \to X$, the map
$(x, y) \mapsto (f(x), g(y))$ is a QYBE solution of Lyubashenko type. -/
theorem IsLyubashenkoType.of_comm {f g : X → X} (hfg : ∀ x, g (f x) = f (g x)) :
    IsLyubashenkoType (fun p : X × X ↦ (f p.1, g p.2)) :=
  ⟨(isQYBESolution_iff_forall _).mpr fun _ _ _ ↦ by
      simp only [map12_apply, map13_apply, map23_apply, hfg],
    ⊤, f, g, fun _ ↦ trivial, fun _ ↦ trivial, hfg, fun _ _ _ ↦ rfl⟩

/-- A map $R : X \times X \to X \times X$ is a set-theoretic solution of the
Frobenius--Separability (FS) equation if $R^{12} R^{23} = R^{23} R^{13} = R^{13} R^{12}$. -/
def IsFSSolution (R : X × X → X × X) : Prop :=
  map12 R ∘ map23 R = map23 R ∘ map13 R ∧ map23 R ∘ map13 R = map13 R ∘ map12 R

lemma isFSSolution_def (R : X × X → X × X) :
    IsFSSolution R =
      (map12 R ∘ map23 R = map23 R ∘ map13 R ∧
        map23 R ∘ map13 R = map13 R ∘ map12 R) := rfl

@[simp, grind =] lemma isFSSolution_iff (R : X × X → X × X) :
    IsFSSolution R ↔
      map12 R ∘ map23 R = map23 R ∘ map13 R ∧
        map23 R ∘ map13 R = map13 R ∘ map12 R := Iff.rfl

/-- Every FS solution is a solution of the braid equation. -/
theorem IsFSSolution.isYBESolution {R : X × X → X × X} (h : IsFSSolution R) :
    IsYBESolution R := by
  rcases h with ⟨h1, h2⟩
  rw [isYBESolution_iff]
  calc map12 R ∘ map23 R ∘ map12 R = map23 R ∘ (map13 R ∘ map12 R) := by
          change (map12 R ∘ map23 R) ∘ map12 R = _; rw [h1]; rfl
    _ = map23 R ∘ (map12 R ∘ map23 R) := by rw [← h2, ← h1]

end SpecialFamilies

/-! ### Section 3: Morphisms, Equivalences, Automorphisms, and Invariants -/

section MorphismsAndEquivs
variable {X X' X'' : Type*}

/-- A map $\sigma : X \to X'$ is a homomorphism of set-theoretic solutions from $(X, r)$ to
$(X', r')$ if $(\sigma \times \sigma) \circ r = r' \circ (\sigma \times \sigma)$. -/
def IsSolHom (r : X × X → X × X) (r' : X' × X' → X' × X') (σ : X → X') : Prop :=
  ∀ x y : X, r' (σ x, σ y) = (σ (r (x, y)).1, σ (r (x, y)).2)

lemma isSolHom_def (r : X × X → X × X) (r' : X' × X' → X' × X') (σ : X → X') :
    IsSolHom r r' σ = ∀ x y : X, r' (σ x, σ y) = (σ (r (x, y)).1, σ (r (x, y)).2) := rfl

@[simp, grind =] lemma isSolHom_iff (r : X × X → X × X) (r' : X' × X' → X' × X')
    (σ : X → X') :
    IsSolHom r r' σ ↔
      ∀ x y : X, r' (σ x, σ y) = (σ (r (x, y)).1, σ (r (x, y)).2) := Iff.rfl

/-- Solution homomorphisms are invariant under post-composing both solutions with `Prod.swap`. -/
theorem isSolHom_swap_comp_iff (r : X × X → X × X) (r' : X' × X' → X' × X')
    (σ : X → X') :
    IsSolHom (Prod.swap ∘ r) (Prod.swap ∘ r') σ ↔ IsSolHom r r' σ := by
  simp only [isSolHom_iff, Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  refine forall₂_congr fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h]; rfl⟩
  simpa only [Prod.swap_swap, Prod.swap_prod_mk] using congr_arg Prod.swap h

/-- The identity map is a solution homomorphism. -/
theorem isSolHom_id (r : X × X → X × X) : IsSolHom r r id := fun _ _ ↦ rfl

/-- Composition of solution homomorphisms is a solution homomorphism. -/
theorem isSolHom_comp {r : X × X → X × X} {r' : X' × X' → X' × X'}
    {r'' : X'' × X'' → X'' × X''} {σ : X → X'} {τ : X' → X''}
    (hτ : IsSolHom r' r'' τ) (hσ : IsSolHom r r' σ) :
    IsSolHom r r'' (τ ∘ σ) := fun x y ↦ by
  simp only [Function.comp_apply]; rw [hτ (σ x) (σ y), hσ x y]

/-- An isomorphism (equivalence) between two set-theoretic maps $(X, r)$ and $(X', r')$ is a
bijection $\sigma : X \simeq X'$ satisfying $r'(\sigma(x), \sigma(y)) =
(\sigma((r(x, y))_1), \sigma((r(x, y))_2))$. -/
structure SolEquiv (r : X × X → X × X) (r' : X' × X' → X' × X') extends X ≃ X' where
  /-- Preservation of the map $r$ under the equivalence. -/
  map_sol : ∀ x y : X, r' (toFun x, toFun y) = (toFun (r (x, y)).1, toFun (r (x, y)).2)

namespace SolEquiv
variable {r : X × X → X × X} {r' : X' × X' → X' × X'} {r'' : X'' × X'' → X'' × X''}

/-- `EquivLike` instance for `YangBaxter.SolEquiv`. -/
instance instEquivLike : EquivLike (SolEquiv r r') X X' where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk f₁ _ =>
      cases e₂ with | mk f₂ _ => congr; exact Equiv.ext (congr_fun h₁)

@[ext] lemma ext {e₁ e₂ : SolEquiv r r'} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] lemma coe_toEquiv (e : SolEquiv r r') (x : X) : e.toEquiv x = e x := rfl

lemma map_pair (e : SolEquiv r r') (x y : X) :
    r' (e x, e y) = (e (r (x, y)).1, e (r (x, y)).2) := e.map_sol x y

/-- Every `SolEquiv` is a `SolHom`. -/
theorem isSolHom (e : SolEquiv r r') : IsSolHom r r' e := e.map_sol

/-- Reflexivity of `YangBaxter.SolEquiv`. -/
def refl (r : X × X → X × X) : SolEquiv r r := ⟨Equiv.refl X, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma refl_apply (r : X × X → X × X) (x : X) : refl r x = x := rfl

/-- Symmetry (inverse) of `YangBaxter.SolEquiv`. -/
def symm (e : SolEquiv r r') : SolEquiv r' r where
  toEquiv := e.toEquiv.symm
  map_sol x' y' := by
    have h := e.map_pair (e.toEquiv.symm x') (e.toEquiv.symm y')
    have h1 : e (e.toEquiv.symm x') = x' := e.toEquiv.apply_symm_apply x'
    have h2 : e (e.toEquiv.symm y') = y' := e.toEquiv.apply_symm_apply y'
    rw [h1, h2] at h
    exact Prod.ext
      (e.toEquiv.injective ((congr_arg Prod.fst h).symm.trans (e.toEquiv.apply_symm_apply _).symm))
      (e.toEquiv.injective ((congr_arg Prod.snd h).symm.trans (e.toEquiv.apply_symm_apply _).symm))

@[simp, grind =] lemma symm_toEquiv (e : SolEquiv r r') :
    (SolEquiv.symm e).toEquiv = e.toEquiv.symm := rfl

@[simp, grind =] lemma apply_symm_apply (e : SolEquiv r r') (x' : X') :
    e (SolEquiv.symm e x') = x' := e.toEquiv.apply_symm_apply x'

@[simp, grind =] lemma symm_apply_apply (e : SolEquiv r r') (x : X) :
    SolEquiv.symm e (e x) = x := e.toEquiv.symm_apply_apply x

@[simp, grind =] lemma symm_symm (e : SolEquiv r r') :
    SolEquiv.symm (SolEquiv.symm e) = e := ext fun _ ↦ rfl

/-- Transitivity (composition) of `YangBaxter.SolEquiv`. -/
def trans (e₁ : SolEquiv r r') (e₂ : SolEquiv r' r'') : SolEquiv r r'' where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_sol x y := isSolHom_comp e₂.isSolHom e₁.isSolHom x y

@[simp, grind =] lemma trans_apply (e₁ : SolEquiv r r') (e₂ : SolEquiv r' r'') (x : X) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Equivalence between `SolEquiv r r'` and `SolEquiv (Prod.swap ∘ r) (Prod.swap ∘ r')`. -/
def toSwapComp : SolEquiv r r' ≃ SolEquiv (Prod.swap ∘ r) (Prod.swap ∘ r') where
  toFun e := ⟨e.toEquiv, (isSolHom_swap_comp_iff r r' e).mpr e.isSolHom⟩
  invFun e := ⟨e.toEquiv, (isSolHom_swap_comp_iff r r' e).mp e.isSolHom⟩
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := ext fun _ ↦ rfl

@[simp, grind =] lemma toSwapComp_apply (e : SolEquiv r r') (x : X) : toSwapComp e x = e x := rfl

@[simp, grind =] lemma toSwapComp_symm_apply (e : SolEquiv (Prod.swap ∘ r) (Prod.swap ∘ r'))
    (x : X) : toSwapComp.symm e x = e x := rfl

/-- Compatibility of `Prod.map e e` with $r$ and $r'$. -/
theorem map_prod (e : SolEquiv r r') (p : X × X) :
    r' (Prod.map e e p) = Prod.map e e (r p) := e.map_pair p.1 p.2

private theorem map_map12 (e : SolEquiv r r') (t : X × X × X) :
    map12 r' (Prod.map e (Prod.map e e) t) = Prod.map e (Prod.map e e) (map12 r t) := by
  rcases t with ⟨x, y, z⟩; simp only [map12_apply, Prod.map_apply, e.map_pair]

private theorem map_map23 (e : SolEquiv r r') (t : X × X × X) :
    map23 r' (Prod.map e (Prod.map e e) t) = Prod.map e (Prod.map e e) (map23 r t) := by
  rcases t with ⟨x, y, z⟩; simp only [map23_apply, Prod.map_apply, e.map_pair]

private theorem isLeftRightNondegenerate_mp (e : SolEquiv r r') (h : IsLeftRightNondegenerate r) :
    IsLeftRightNondegenerate r' := by
  refine ⟨fun a' ↦ ?_, fun b' ↦ ?_⟩
  · have hc : ybeLeft r' a' = e ∘ ybeLeft r (SolEquiv.symm e a') ∘ SolEquiv.symm e :=
      funext fun y' ↦ by
        simpa only [ybeLeft_apply, Function.comp_apply, apply_symm_apply] using
          congr_arg Prod.fst (e.map_pair (SolEquiv.symm e a') (SolEquiv.symm e y'))
    rw [hc]; exact e.bijective.comp ((h.1 _).comp (SolEquiv.symm e).bijective)
  · have hc : ybeRight r' b' = e ∘ ybeRight r (SolEquiv.symm e b') ∘ SolEquiv.symm e :=
      funext fun x' ↦ by
        simpa only [ybeRight_apply, Function.comp_apply, apply_symm_apply] using
          congr_arg Prod.snd (e.map_pair (SolEquiv.symm e x') (SolEquiv.symm e b'))
    rw [hc]; exact e.bijective.comp ((h.2 _).comp (SolEquiv.symm e).bijective)

/-- Invariance of left-right non-degeneracy under `SolEquiv`. -/
theorem isLeftRightNondegenerate_iff (e : SolEquiv r r') :
    IsLeftRightNondegenerate r ↔ IsLeftRightNondegenerate r' :=
  ⟨e.isLeftRightNondegenerate_mp, (SolEquiv.symm e).isLeftRightNondegenerate_mp⟩

/-- Invariance of right-left non-degeneracy under `SolEquiv`. -/
theorem isRightLeftNondegenerate_iff (e : SolEquiv r r') :
    IsRightLeftNondegenerate r ↔ IsRightLeftNondegenerate r' := by
  have h1 := isLeftRightNondegenerate_iff_swap_comp_rightLeft (Prod.swap ∘ r)
  have h2 := isLeftRightNondegenerate_iff_swap_comp_rightLeft (Prod.swap ∘ r')
  have hs1 : Prod.swap ∘ (Prod.swap ∘ r) = r := funext fun p ↦ Prod.swap_swap (r p)
  have hs2 : Prod.swap ∘ (Prod.swap ∘ r') = r' := funext fun p ↦ Prod.swap_swap (r' p)
  rw [hs1] at h1; rw [hs2] at h2
  exact h1.symm.trans ((toSwapComp e).isLeftRightNondegenerate_iff.trans h2)

private theorem bijective_mp (e : SolEquiv r r') (hr : Function.Bijective r) :
    Function.Bijective r' := by
  have hc : r' = Prod.map e e ∘ r ∘ Prod.map (SolEquiv.symm e) (SolEquiv.symm e) :=
    funext fun ⟨x', y'⟩ ↦ by
      simpa only [Function.comp_apply, Prod.map_apply, apply_symm_apply] using
        e.map_prod (SolEquiv.symm e x', SolEquiv.symm e y')
  rw [hc]
  exact (e.bijective.prodMap e.bijective).comp
    (hr.comp ((SolEquiv.symm e).bijective.prodMap (SolEquiv.symm e).bijective))

/-- Invariance of bijectivity under `SolEquiv`. -/
theorem bijective_iff (e : SolEquiv r r') : Function.Bijective r ↔ Function.Bijective r' :=
  ⟨e.bijective_mp, (SolEquiv.symm e).bijective_mp⟩

private theorem involutive_mp (e : SolEquiv r r') (hr : Function.Involutive r) :
    Function.Involutive r' := fun ⟨x', y'⟩ ↦ by
  have h1 : r' (x', y') = Prod.map e e (r (SolEquiv.symm e x', SolEquiv.symm e y')) := by
    simpa only [Prod.map_apply, apply_symm_apply] using
      e.map_prod (SolEquiv.symm e x', SolEquiv.symm e y')
  rw [h1, e.map_prod, hr]; simp only [Prod.map_apply, apply_symm_apply]

/-- Invariance of involutivity under `SolEquiv`. -/
theorem involutive_iff (e : SolEquiv r r') : Function.Involutive r ↔ Function.Involutive r' :=
  ⟨e.involutive_mp, (SolEquiv.symm e).involutive_mp⟩

private theorem isDiagonal_mp (e : SolEquiv r r') (hr : IsDiagonal r) :
    IsDiagonal r' := fun x' ↦ by
  have h := e.map_pair (SolEquiv.symm e x') (SolEquiv.symm e x')
  rw [hr (SolEquiv.symm e x')] at h; simpa only [apply_symm_apply] using h

/-- Invariance of diagonal type under `SolEquiv`. -/
theorem isDiagonal_iff (e : SolEquiv r r') : IsDiagonal r ↔ IsDiagonal r' :=
  ⟨e.isDiagonal_mp, (SolEquiv.symm e).isDiagonal_mp⟩

/-- Invariance of unitarity under `SolEquiv`. -/
theorem isUnitary_iff (e : SolEquiv r r') : IsUnitary r ↔ IsUnitary r' := by
  have h1 := isUnitary_swap_comp_iff_involutive (Prod.swap ∘ r)
  have h2 := isUnitary_swap_comp_iff_involutive (Prod.swap ∘ r')
  have hs1 : Prod.swap ∘ (Prod.swap ∘ r) = r := funext fun p ↦ Prod.swap_swap (r p)
  have hs2 : Prod.swap ∘ (Prod.swap ∘ r') = r' := funext fun p ↦ Prod.swap_swap (r' p)
  rw [hs1] at h1; rw [hs2] at h2
  exact h1.trans ((toSwapComp e).involutive_iff.trans h2.symm)

private theorem isYBESolution_mp (e : SolEquiv r r') (hr : IsYBESolution r) :
    IsYBESolution r' := (isYBESolution_iff_forall r').mpr fun x' y' z' ↦ by
  have hpre : (x', y', z') =
      Prod.map e (Prod.map e e) (SolEquiv.symm e x', SolEquiv.symm e y', SolEquiv.symm e z') := by
    simp only [Prod.map_apply, apply_symm_apply]
  rw [hpre, e.map_map12, e.map_map23, e.map_map12, e.map_map23, e.map_map12, e.map_map23,
    (isYBESolution_iff_forall r).mp hr]

/-- Invariance of `YangBaxter.IsYBESolution` under `SolEquiv`. -/
theorem isYBESolution_iff (e : SolEquiv r r') : IsYBESolution r ↔ IsYBESolution r' :=
  ⟨e.isYBESolution_mp, (SolEquiv.symm e).isYBESolution_mp⟩

/-- Invariance of `YangBaxter.IsQYBESolution` under `SolEquiv`. -/
theorem isQYBESolution_iff (e : SolEquiv r r') : IsQYBESolution r ↔ IsQYBESolution r' := by
  rw [isQYBESolution_iff_isYBESolution_swap_comp, isQYBESolution_iff_isYBESolution_swap_comp]
  exact (toSwapComp e).isYBESolution_iff

private theorem isLyubashenkoType_mp (e : SolEquiv r r') (hr : IsLyubashenkoType r) :
    IsLyubashenkoType r' := by
  rcases hr with ⟨hq, rel, f, g, hfr, hgr, hfg, hsr⟩
  refine ⟨e.isQYBESolution_iff.mp hq, Setoid.comap (SolEquiv.symm e) rel,
    fun b ↦ e (f (SolEquiv.symm e b)), fun b ↦ e (g (SolEquiv.symm e b)),
    fun b ↦ ?_, fun b ↦ ?_, fun b ↦ by simp only [symm_apply_apply, hfg],
    fun x' y' hxy ↦ ?_⟩
  · change rel.r (SolEquiv.symm e (e (f (SolEquiv.symm e b)))) (SolEquiv.symm e b)
    rw [symm_apply_apply]; exact hfr _
  · change rel.r (SolEquiv.symm e (e (g (SolEquiv.symm e b)))) (SolEquiv.symm e b)
    rw [symm_apply_apply]; exact hgr _
  · have h := e.map_pair (SolEquiv.symm e x') (SolEquiv.symm e y')
    rw [hsr _ _ hxy] at h; simpa only [apply_symm_apply] using h

/-- Invariance of `YangBaxter.IsLyubashenkoType` under `SolEquiv`. -/
theorem isLyubashenkoType_iff (e : SolEquiv r r') :
    IsLyubashenkoType r ↔ IsLyubashenkoType r' :=
  ⟨e.isLyubashenkoType_mp, (SolEquiv.symm e).isLyubashenkoType_mp⟩

end SolEquiv

/-- The automorphism group of a set-theoretic map $r : X \times X \to X \times X$. -/
abbrev SolAut (r : X × X → X × X) := SolEquiv r r

namespace SolAut
variable {r : X × X → X × X}

/-- Group structure on `YangBaxter.SolAut r` with multiplication $(f * g)(x) = f(g(x))$, matching
`Equiv.Perm X`. -/
instance instGroup : Group (SolAut r) where
  mul f g := g.trans f
  one := SolEquiv.refl r
  inv f := SolEquiv.symm f
  mul_assoc _ _ _ := SolEquiv.ext fun _ ↦ rfl
  one_mul _ := SolEquiv.ext fun _ ↦ rfl
  mul_one _ := SolEquiv.ext fun _ ↦ rfl
  inv_mul_cancel f := SolEquiv.ext fun x ↦ f.symm_apply_apply x

@[simp, grind =] lemma one_apply (x : X) : (1 : SolAut r) x = x := rfl

@[simp, grind =] lemma mul_apply (f g : SolAut r) (x : X) : (f * g) x = f (g x) := rfl

@[simp, grind =] lemma inv_apply (f : SolAut r) (x : X) : f⁻¹ x = SolEquiv.symm f x := rfl

/-- The canonical injective group homomorphism `SolAut r →* Equiv.Perm X`. -/
def toPermHom (r : X × X → X × X) : SolAut r →* Equiv.Perm X where
  toFun f := f.toEquiv
  map_one' := Equiv.ext fun _ ↦ rfl
  map_mul' _ _ := Equiv.ext fun _ ↦ rfl

@[simp, grind =] lemma toPermHom_apply (f : SolAut r) (x : X) : toPermHom r f x = f x := rfl

/-- `YangBaxter.SolAut.toPermHom` is injective. -/
theorem toPermHom_injective (r : X × X → X × X) : Function.Injective (toPermHom r) :=
  fun _ _ h ↦ SolEquiv.ext fun x ↦ Equiv.congr_fun h x

end SolAut

/-- Canonical group isomorphism $\mathrm{Aut}(X, R) \simeq \mathrm{Aut}(X, \tau_X \circ R)$. -/
def solAutSwapCompMulEquiv (R : X × X → X × X) : SolAut R ≃* SolAut (Prod.swap ∘ R) where
  toEquiv := SolEquiv.toSwapComp
  map_mul' _ _ := SolEquiv.ext fun _ ↦ rfl

@[simp, grind =] lemma solAutSwapCompMulEquiv_apply (R : X × X → X × X) (f : SolAut R) (x : X) :
    solAutSwapCompMulEquiv R f x = f x := rfl

@[simp, grind =] lemma solAutSwapCompMulEquiv_symm_apply (R : X × X → X × X)
    (f : SolAut (Prod.swap ∘ R)) (x : X) : (solAutSwapCompMulEquiv R).symm f x = f x := rfl

end MorphismsAndEquivs

/-! ### Section 4: Categories `QSolCat`, `BraidSolCat`, `LyubashenkoCat`, and Products -/

section Categories
universe u

/-- Bundled category object for a set-theoretic solution of the quantum Yang--Baxter equation. -/
structure QSolCat : Type (u + 1) where
  /-- The underlying set of the QYBE solution. -/
  carrier : Type u
  /-- The QYBE map on `carrier × carrier`. -/
  sol : carrier × carrier → carrier × carrier
  /-- Proof that `sol` satisfies `YangBaxter.IsQYBESolution`. -/
  isQYBE : IsQYBESolution sol

namespace QSolCat

/-- Morphisms in `YangBaxter.QSolCat` are solution homomorphisms between the underlying sets. -/
@[ext] structure Hom (A B : QSolCat.{u}) : Type u where
  /-- Underlying map of a morphism of QYBE solutions. -/
  toFun : A.carrier → B.carrier
  /-- Proof that `toFun` commutes with the solutions. -/
  isSolHom' : IsSolHom A.sol B.sol toFun

instance : Category.{u} QSolCat.{u} where
  Hom A B := Hom A B
  id A := ⟨id, isSolHom_id A.sol⟩
  comp f g := ⟨g.toFun ∘ f.toFun, isSolHom_comp g.isSolHom' f.isSolHom'⟩
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

@[simp, grind =] lemma id_toFun (A : QSolCat.{u}) : (𝟙 A : A ⟶ A).toFun = id := rfl

@[simp, grind =] lemma comp_toFun {A B C : QSolCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

/-- Construct a `QSolCat` isomorphism from a `SolEquiv`. -/
def isoOfSolEquiv {A B : QSolCat.{u}} (e : SolEquiv A.sol B.sol) : A ≅ B :=
  ⟨⟨e, e.isSolHom⟩, ⟨SolEquiv.symm e, (SolEquiv.symm e).isSolHom⟩,
    Hom.ext (funext e.symm_apply_apply), Hom.ext (funext e.apply_symm_apply)⟩

/-- Extract a `SolEquiv` from a `QSolCat` isomorphism. -/
def solEquivOfIso {A B : QSolCat.{u}} (e : A ≅ B) : SolEquiv A.sol B.sol :=
  ⟨⟨e.hom.toFun, e.inv.toFun, fun x ↦ congr_fun (congr_arg Hom.toFun e.hom_inv_id) x,
    fun x ↦ congr_fun (congr_arg Hom.toFun e.inv_hom_id) x⟩, e.hom.isSolHom'⟩

/-- Canonical group isomorphism between categorical automorphisms in `QSolCat` and
`YangBaxter.SolAut`. -/
def autMulEquivSolAut (A : QSolCat.{u}) : Aut A ≃* SolAut A.sol where
  toFun f := solEquivOfIso f.asIso
  invFun e := Aut.of (isoOfSolEquiv e)
  left_inv _ := Aut.ext (Iso.ext (Hom.ext rfl))
  right_inv _ := SolEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := SolEquiv.ext fun _ ↦ rfl

@[simp, grind =] lemma autMulEquivSolAut_apply (A : QSolCat.{u}) (f : Aut A) (x : A.carrier) :
    autMulEquivSolAut A f x = f.asIso.hom.toFun x := rfl

end QSolCat

/-- Bundled category object for a set-theoretic solution of the braid equation. -/
structure BraidSolCat : Type (u + 1) where
  /-- The underlying set of the braid solution. -/
  carrier : Type u
  /-- The braid map on `carrier × carrier`. -/
  sol : carrier × carrier → carrier × carrier
  /-- Proof that `sol` satisfies `YangBaxter.IsYBESolution`. -/
  isBraid : IsYBESolution sol

namespace BraidSolCat

/-- Morphisms in `YangBaxter.BraidSolCat` are solution homomorphisms between the underlying
sets. -/
@[ext] structure Hom (A B : BraidSolCat.{u}) : Type u where
  /-- Underlying map of a morphism of braid solutions. -/
  toFun : A.carrier → B.carrier
  /-- Proof that `toFun` commutes with the braid solutions. -/
  isSolHom' : IsSolHom A.sol B.sol toFun

instance : Category.{u} BraidSolCat.{u} where
  Hom A B := Hom A B
  id A := ⟨id, isSolHom_id A.sol⟩
  comp f g := ⟨g.toFun ∘ f.toFun, isSolHom_comp g.isSolHom' f.isSolHom'⟩
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

@[simp, grind =] lemma id_toFun (A : BraidSolCat.{u}) : (𝟙 A : A ⟶ A).toFun = id := rfl

@[simp, grind =] lemma comp_toFun {A B C : BraidSolCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

/-- Construct a `BraidSolCat` isomorphism from a `SolEquiv`. -/
def isoOfSolEquiv {A B : BraidSolCat.{u}} (e : SolEquiv A.sol B.sol) : A ≅ B :=
  ⟨⟨e, e.isSolHom⟩, ⟨SolEquiv.symm e, (SolEquiv.symm e).isSolHom⟩,
    Hom.ext (funext e.symm_apply_apply), Hom.ext (funext e.apply_symm_apply)⟩

/-- Extract a `SolEquiv` from a `BraidSolCat` isomorphism. -/
def solEquivOfIso {A B : BraidSolCat.{u}} (e : A ≅ B) : SolEquiv A.sol B.sol :=
  ⟨⟨e.hom.toFun, e.inv.toFun, fun x ↦ congr_fun (congr_arg Hom.toFun e.hom_inv_id) x,
    fun x ↦ congr_fun (congr_arg Hom.toFun e.inv_hom_id) x⟩, e.hom.isSolHom'⟩

/-- Canonical group isomorphism between categorical automorphisms in `BraidSolCat` and
`YangBaxter.SolAut`. -/
def autMulEquivSolAut (A : BraidSolCat.{u}) : Aut A ≃* SolAut A.sol where
  toFun f := solEquivOfIso f.asIso
  invFun e := Aut.of (isoOfSolEquiv e)
  left_inv _ := Aut.ext (Iso.ext (Hom.ext rfl))
  right_inv _ := SolEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := SolEquiv.ext fun _ ↦ rfl

@[simp, grind =] lemma autMulEquivSolAut_apply (A : BraidSolCat.{u}) (f : Aut A) (x : A.carrier) :
    autMulEquivSolAut A f x = f.asIso.hom.toFun x := rfl

end BraidSolCat

/-- Functor `BraidSolCat ⥤ QSolCat` sending $(X, R)$ to $(X, \tau_X \circ R)$. -/
def braidToQSol : BraidSolCat.{u} ⥤ QSolCat.{u} where
  obj A := ⟨A.carrier, Prod.swap ∘ A.sol,
    (isYBESolution_iff_isQYBESolution_swap_comp A.sol).mp A.isBraid⟩
  map f := ⟨f.toFun, (isSolHom_swap_comp_iff _ _ _).mpr f.isSolHom'⟩
  map_id _ := QSolCat.Hom.ext rfl
  map_comp _ _ := QSolCat.Hom.ext rfl

/-- Functor `QSolCat ⥤ BraidSolCat` sending $(X, r)$ to $(X, \tau_X \circ r)$. -/
def qSolToBraid : QSolCat.{u} ⥤ BraidSolCat.{u} where
  obj A := ⟨A.carrier, Prod.swap ∘ A.sol,
    (isQYBESolution_iff_isYBESolution_swap_comp A.sol).mp A.isQYBE⟩
  map f := ⟨f.toFun, (isSolHom_swap_comp_iff _ _ _).mpr f.isSolHom'⟩
  map_id _ := BraidSolCat.Hom.ext rfl
  map_comp _ _ := BraidSolCat.Hom.ext rfl

/-- Equivalence of categories `BraidSolCat ≌ QSolCat` induced by post-composition with
`Prod.swap`. -/
def braidEquivQSol : BraidSolCat.{u} ≌ QSolCat.{u} where
  functor := braidToQSol
  inverse := qSolToBraid
  unitIso := NatIso.ofComponents
    (fun A ↦ ⟨⟨id, fun x y ↦ by
        change Prod.swap (Prod.swap (A.sol (x, y))) = ((A.sol (x, y)).1, (A.sol (x, y)).2)
        rw [Prod.swap_swap]⟩,
      ⟨id, fun x y ↦ by
        change A.sol (x, y) =
          ((Prod.swap (Prod.swap (A.sol (x, y)))).1, (Prod.swap (Prod.swap (A.sol (x, y)))).2)
        rw [Prod.swap_swap]⟩,
      BraidSolCat.Hom.ext rfl, BraidSolCat.Hom.ext rfl⟩)
    (fun _ ↦ BraidSolCat.Hom.ext rfl)
  counitIso := NatIso.ofComponents
    (fun A ↦ ⟨⟨id, fun x y ↦ by
        change A.sol (x, y) =
          ((Prod.swap (Prod.swap (A.sol (x, y)))).1, (Prod.swap (Prod.swap (A.sol (x, y)))).2)
        rw [Prod.swap_swap]⟩,
      ⟨id, fun x y ↦ by
        change Prod.swap (Prod.swap (A.sol (x, y))) = ((A.sol (x, y)).1, (A.sol (x, y)).2)
        rw [Prod.swap_swap]⟩,
      QSolCat.Hom.ext rfl, QSolCat.Hom.ext rfl⟩)
    (fun _ ↦ QSolCat.Hom.ext rfl)
  functor_unitIso_comp _ := QSolCat.Hom.ext rfl

/-- Direct product map $r \times r'$ on $(X \times X') \times (X \times X')$, acting
componentwise on the two factors. -/
def prodSol {X X' : Type*} (r : X × X → X × X) (r' : X' × X' → X' × X') :
    (X × X') × (X × X') → (X × X') × (X × X') :=
  fun p ↦ (((r (p.1.1, p.2.1)).1, (r' (p.1.2, p.2.2)).1),
    ((r (p.1.1, p.2.1)).2, (r' (p.1.2, p.2.2)).2))

lemma prodSol_def {X X' : Type*} (r : X × X → X × X) (r' : X' × X' → X' × X') :
    prodSol r r' = fun p ↦ (((r (p.1.1, p.2.1)).1, (r' (p.1.2, p.2.2)).1),
      ((r (p.1.1, p.2.1)).2, (r' (p.1.2, p.2.2)).2)) := rfl

@[simp, grind =] lemma prodSol_apply {X X' : Type*} (r : X × X → X × X)
    (r' : X' × X' → X' × X') (x y : X) (x' y' : X') :
    prodSol r r' ((x, x'), (y, y')) =
      (((r (x, y)).1, (r' (x', y')).1), ((r (x, y)).2, (r' (x', y')).2)) := rfl

/-- The direct product of two QYBE solutions is a QYBE solution. -/
theorem IsQYBESolution.prod {X X' : Type*} {r : X × X → X × X} {r' : X' × X' → X' × X'}
    (hr : IsQYBESolution r) (hr' : IsQYBESolution r') : IsQYBESolution (prodSol r r') := by
  refine (isQYBESolution_iff_forall _).mpr fun ⟨x, x'⟩ ⟨y, y'⟩ ⟨z, z'⟩ ↦ ?_
  have h1 := (isQYBESolution_iff_forall r).mp hr x y z
  have h2 := (isQYBESolution_iff_forall r').mp hr' x' y' z'
  simp only [map12_apply, map13_apply, map23_apply, prodSol_apply, Prod.mk.injEq] at h1 h2 ⊢
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2.1, h2.2.1⟩, ⟨h1.2.2, h2.2.2⟩⟩

/-- The direct product of two Lyubashenko-type solutions is of Lyubashenko type. -/
theorem IsLyubashenkoType.prod {X X' : Type*} {r : X × X → X × X} {r' : X' × X' → X' × X'}
    (hr : IsLyubashenkoType r) (hr' : IsLyubashenkoType r') :
    IsLyubashenkoType (prodSol r r') := by
  rcases hr with ⟨hq, s, f, g, hfs, hgs, hfg, hsr⟩
  rcases hr' with ⟨hq', s', f', g', hfs', hgs', hfg', hsr'⟩
  refine ⟨hq.prod hq', Setoid.prod s s', Prod.map f f', Prod.map g g',
    fun ⟨x, x'⟩ ↦ ⟨hfs x, hfs' x'⟩, fun ⟨x, x'⟩ ↦ ⟨hgs x, hgs' x'⟩,
    fun ⟨x, x'⟩ ↦ Prod.ext (hfg x) (hfg' x'),
    fun ⟨x, x'⟩ ⟨y, y'⟩ ⟨hxy, hxy'⟩ ↦ ?_⟩
  simp only [prodSol_apply, hsr x y hxy, hsr' x' y' hxy', Prod.map_apply]

/-- Closure of Lyubashenko-type solutions under $r$-invariant sub-solutions. -/
theorem IsLyubashenkoType.sub {X : Type*} {r : X × X → X × X} (hr : IsLyubashenkoType r)
    (S : Set X) (hS : ∀ x ∈ S, ∀ y ∈ S, (r (x, y)).1 ∈ S ∧ (r (x, y)).2 ∈ S) :
    IsLyubashenkoType (fun p : S × S ↦
      (⟨(r (p.1.val, p.2.val)).1, (hS p.1.val p.1.property p.2.val p.2.property).1⟩,
        ⟨(r (p.1.val, p.2.val)).2, (hS p.1.val p.1.property p.2.val p.2.property).2⟩)) := by
  rcases hr with ⟨hq, s, f, g, hfs, hgs, hfg, hsr⟩
  have hfS : ∀ x : S, f x.val ∈ S := fun x ↦ by
    have hm := (hS x.val x.property x.val x.property).1; rw [hsr x.val x.val
        (s.refl x.val)] at hm; exact hm
  have hgS : ∀ x : S, g x.val ∈ S := fun x ↦ by
    have hm := (hS x.val x.property x.val x.property).2; rw [hsr x.val x.val
        (s.refl x.val)] at hm; exact hm
  refine ⟨(isQYBESolution_iff_forall _).mpr fun x y z ↦ ?_,
    Setoid.comap Subtype.val s, fun x ↦ ⟨f x.val, hfS x⟩, fun x ↦ ⟨g x.val, hgS x⟩,
    fun x ↦ hfs x.val, fun x ↦ hgs x.val, fun x ↦ Subtype.ext (hfg x.val), fun x y hxy ↦ ?_⟩
  · have hq' := (isQYBESolution_iff_forall r).mp hq x.val y.val z.val
    simpa only [map12_apply, map13_apply, map23_apply, Prod.mk.injEq, Subtype.mk.injEq] using hq'
  · have h := hsr x.val y.val hxy
    exact Prod.ext (Subtype.ext (congr_arg Prod.fst h)) (Subtype.ext (congr_arg Prod.snd h))

/-- Explicit binary product object of two QYBE solutions in `YangBaxter.QSolCat`. -/
def QSolCat.prodObj (A B : QSolCat.{u}) : QSolCat.{u} :=
  ⟨A.carrier × B.carrier, prodSol A.sol B.sol, A.isQYBE.prod B.isQYBE⟩

/-- First projection from `QSolCat.prodObj A B` to `A`. -/
def QSolCat.prodFst (A B : QSolCat.{u}) : QSolCat.prodObj A B ⟶ A :=
  ⟨Prod.fst, fun _ _ ↦ rfl⟩

/-- Second projection from `QSolCat.prodObj A B` to `B`. -/
def QSolCat.prodSnd (A B : QSolCat.{u}) : QSolCat.prodObj A B ⟶ B :=
  ⟨Prod.snd, fun _ _ ↦ rfl⟩

/-- Limit witness showing that `QSolCat.prodObj A B` with its projections is a binary product
in `YangBaxter.QSolCat`. -/
def QSolCat.prodIsLimit (A B : QSolCat.{u}) :
    IsLimit (BinaryFan.mk (QSolCat.prodFst A B) (QSolCat.prodSnd A B)) :=
  BinaryFan.IsLimit.mk _
    (fun f g ↦ ⟨fun w ↦ (f.toFun w, g.toFun w), fun x y ↦ by
      change prodSol A.sol B.sol ((f.toFun x, g.toFun x), (f.toFun y, g.toFun y)) = _
      rw [prodSol_apply, f.isSolHom' x y, g.isSolHom' x y]; rfl⟩)
    (fun _ _ ↦ QSolCat.Hom.ext rfl) (fun _ _ ↦ QSolCat.Hom.ext rfl)
    (fun _ _ _ h₁ h₂ ↦ QSolCat.Hom.ext <| funext fun w ↦ Prod.ext
      (congr_fun (congr_arg QSolCat.Hom.toFun h₁) w)
      (congr_fun (congr_arg QSolCat.Hom.toFun h₂) w))

/-- `YangBaxter.QSolCat` has all binary products. -/
instance QSolCat.instHasBinaryProducts : HasBinaryProducts QSolCat.{u} := by
  have : ∀ {A B : QSolCat.{u}}, HasLimit (pair A B) :=
    fun {A B} ↦ ⟨⟨⟨BinaryFan.mk (QSolCat.prodFst A B) (QSolCat.prodSnd A B),
      QSolCat.prodIsLimit A B⟩⟩⟩
  exact hasBinaryProducts_of_hasLimit_pair QSolCat.{u}

/-- Bundled category object for a Lyubashenko-type QYBE solution. -/
structure LyubashenkoCat : Type (u + 1) where
  /-- The underlying set of the Lyubashenko-type solution. -/
  carrier : Type u
  /-- The QYBE map on `carrier × carrier`. -/
  sol : carrier × carrier → carrier × carrier
  /-- Proof that `sol` satisfies `YangBaxter.IsLyubashenkoType`. -/
  isLyubashenko : IsLyubashenkoType sol

namespace LyubashenkoCat

/-- Morphisms in `YangBaxter.LyubashenkoCat` are solution homomorphisms between the underlying
sets. -/
@[ext] structure Hom (A B : LyubashenkoCat.{u}) : Type u where
  /-- Underlying map of a morphism of Lyubashenko-type solutions. -/
  toFun : A.carrier → B.carrier
  /-- Proof that `toFun` commutes with the solutions. -/
  isSolHom' : IsSolHom A.sol B.sol toFun

instance : Category.{u} LyubashenkoCat.{u} where
  Hom A B := Hom A B
  id A := ⟨id, isSolHom_id A.sol⟩
  comp f g := ⟨g.toFun ∘ f.toFun, isSolHom_comp g.isSolHom' f.isSolHom'⟩
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

@[simp, grind =] lemma id_toFun (A : LyubashenkoCat.{u}) : (𝟙 A : A ⟶ A).toFun = id := rfl

@[simp, grind =] lemma comp_toFun {A B C : LyubashenkoCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

/-- Explicit binary product object in `YangBaxter.LyubashenkoCat`. -/
def prodObj (A B : LyubashenkoCat.{u}) : LyubashenkoCat.{u} :=
  ⟨A.carrier × B.carrier, prodSol A.sol B.sol, A.isLyubashenko.prod B.isLyubashenko⟩

/-- First projection from `LyubashenkoCat.prodObj A B` to `A`. -/
def prodFst (A B : LyubashenkoCat.{u}) : prodObj A B ⟶ A := ⟨Prod.fst, fun _ _ ↦ rfl⟩

/-- Second projection from `LyubashenkoCat.prodObj A B` to `B`. -/
def prodSnd (A B : LyubashenkoCat.{u}) : prodObj A B ⟶ B := ⟨Prod.snd, fun _ _ ↦ rfl⟩

/-- Limit witness showing that `LyubashenkoCat.prodObj A B` is a binary product in
`YangBaxter.LyubashenkoCat`. -/
def prodIsLimit (A B : LyubashenkoCat.{u}) :
    IsLimit (BinaryFan.mk (prodFst A B) (prodSnd A B)) :=
  BinaryFan.IsLimit.mk _
    (fun f g ↦ ⟨fun w ↦ (f.toFun w, g.toFun w), fun x y ↦ by
      change prodSol A.sol B.sol ((f.toFun x, g.toFun x), (f.toFun y, g.toFun y)) = _
      rw [prodSol_apply, f.isSolHom' x y, g.isSolHom' x y]; rfl⟩)
    (fun _ _ ↦ Hom.ext rfl) (fun _ _ ↦ Hom.ext rfl)
    (fun _ _ _ h₁ h₂ ↦ Hom.ext <| funext fun w ↦ Prod.ext
      (congr_fun (congr_arg Hom.toFun h₁) w) (congr_fun (congr_arg Hom.toFun h₂) w))

/-- `YangBaxter.LyubashenkoCat` has all binary products. -/
instance instHasBinaryProducts : HasBinaryProducts LyubashenkoCat.{u} := by
  have : ∀ {A B : LyubashenkoCat.{u}}, HasLimit (pair A B) :=
    fun {A B} ↦ ⟨⟨⟨BinaryFan.mk (prodFst A B) (prodSnd A B), prodIsLimit A B⟩⟩⟩
  exact hasBinaryProducts_of_hasLimit_pair LyubashenkoCat.{u}

end LyubashenkoCat

/-- Full and faithful inclusion functor `LyubashenkoCat ⥤ QSolCat`. -/
def lyubashenkoToQSol : LyubashenkoCat.{u} ⥤ QSolCat.{u} where
  obj A := ⟨A.carrier, A.sol, A.isLyubashenko.1⟩
  map f := ⟨f.toFun, f.isSolHom'⟩
  map_id _ := QSolCat.Hom.ext rfl
  map_comp _ _ := QSolCat.Hom.ext rfl

/-- `YangBaxter.lyubashenkoToQSol` is fully faithful. -/
def lyubashenkoToQSolFullyFaithful : lyubashenkoToQSol.{u}.FullyFaithful where
  preimage f := ⟨f.toFun, f.isSolHom'⟩
  map_preimage _ := QSolCat.Hom.ext rfl
  preimage_map _ := LyubashenkoCat.Hom.ext rfl

instance instFullLyubashenkoToQSol : lyubashenkoToQSol.{u}.Full :=
  lyubashenkoToQSolFullyFaithful.full

instance instFaithfulLyubashenkoToQSol : lyubashenkoToQSol.{u}.Faithful :=
  lyubashenkoToQSolFullyFaithful.faithful

end Categories

/-! ### Section 5: Categorical Invariance of Barr-Exactness and Binary Products -/

section CategoricalTransfer
universe v₁ v₂ u₁ u₂

private theorem comp_map_eq_of_unitInv {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (e : C ≌ D) {W : D} {R X : C}
    {c' : e.inverse.obj W ⟶ R} {a : W ⟶ e.functor.obj R} {r : R ⟶ X}
    (hc : c' ≫ r = (e.inverse.map a ≫ e.unitInv.app R) ≫ r) :
    (e.counitInv.app W ≫ e.functor.map c') ≫ e.functor.map r = a ≫ e.functor.map r := by
  have h1 : e.counitInv.app W ≫ e.functor.map (e.inverse.map a) =
      a ≫ e.counitInv.app (e.functor.obj R) := (e.counitInv.naturality a).symm
  have h2 : e.counitInv.app (e.functor.obj R) ≫ e.functor.map (e.unitInv.app R) =
      𝟙 (e.functor.obj R) := by
    apply (cancel_epi (e.counit.app (e.functor.obj R))).mp
    apply (cancel_epi (e.functor.map (e.unit.app R))).mp
    simp only [← Category.assoc, e.counitIso.hom_inv_id_app, Category.id_comp,
      ← e.functor.map_comp, e.unitIso.hom_inv_id_app, e.functor.map_id,
      e.functor_unitIso_comp R, Functor.id_obj]
  calc (e.counitInv.app W ≫ e.functor.map c') ≫ e.functor.map r
      = e.counitInv.app W ≫ e.functor.map (c' ≫ r) := by rw [Category.assoc, e.functor.map_comp]
    _ = (e.counitInv.app W ≫ e.functor.map (e.inverse.map a)) ≫
          e.functor.map (e.unitInv.app R) ≫ e.functor.map r := by
          rw [hc, e.functor.map_comp, e.functor.map_comp, Category.assoc, Category.assoc]
    _ = a ≫ (e.counitInv.app (e.functor.obj R) ≫ e.functor.map (e.unitInv.app R)) ≫
          e.functor.map r := by rw [h1, Category.assoc, Category.assoc]
    _ = a ≫ e.functor.map r := by rw [h2, Category.id_comp]

/-- Equivalences of categories preserve internal equivalence relations. -/
theorem isInternalEqRel_map_of_equivalence {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (e : C ≌ D) {R X : C} {r₁ r₂ : R ⟶ X}
    (hr : IsInternalEqRel r₁ r₂) :
    IsInternalEqRel (e.functor.map r₁) (e.functor.map r₂) := by
  have hnat1 : e.unitInv.app R ≫ r₁ = e.inverse.map (e.functor.map r₁) ≫ e.unitInv.app X :=
    (e.unitInv.naturality r₁).symm
  have hnat2 : e.unitInv.app R ≫ r₂ = e.inverse.map (e.functor.map r₂) ≫ e.unitInv.app X :=
    (e.unitInv.naturality r₂).symm
  refine ⟨fun {W} u v h₁ h₂ ↦ ?_, ?_, ?_, fun {W} a b hab ↦ ?_⟩
  · have hu₁ : (e.inverse.map u ≫ e.unitInv.app R) ≫ r₁ =
        (e.inverse.map v ≫ e.unitInv.app R) ≫ r₁ := by
      rw [Category.assoc, hnat1, ← Category.assoc, ← e.inverse.map_comp, h₁,
        e.inverse.map_comp, Category.assoc, ← hnat1, ← Category.assoc]
    have hu₂ : (e.inverse.map u ≫ e.unitInv.app R) ≫ r₂ =
        (e.inverse.map v ≫ e.unitInv.app R) ≫ r₂ := by
      rw [Category.assoc, hnat2, ← Category.assoc, ← e.inverse.map_comp, h₂,
        e.inverse.map_comp, Category.assoc, ← hnat2, ← Category.assoc]
    exact e.inverse.map_injective ((cancel_mono (e.unitInv.app R)).mp (hr.hom_ext hu₁ hu₂))
  · obtain ⟨δ, h₁, h₂⟩ := hr.refl
    exact ⟨e.functor.map δ, by rw [← e.functor.map_comp, h₁, e.functor.map_id],
      by rw [← e.functor.map_comp, h₂, e.functor.map_id]⟩
  · obtain ⟨σ, h₁, h₂⟩ := hr.symm
    exact ⟨e.functor.map σ,
      by rw [← e.functor.map_comp, h₁], by rw [← e.functor.map_comp, h₂]⟩
  · have hab' : (e.inverse.map a ≫ e.unitInv.app R) ≫ r₂ =
        (e.inverse.map b ≫ e.unitInv.app R) ≫ r₁ := by
      rw [Category.assoc, hnat2, ← Category.assoc, ← e.inverse.map_comp, hab,
        e.inverse.map_comp, Category.assoc, ← hnat1, ← Category.assoc]
    obtain ⟨c', hc₁', hc₂'⟩ := hr.trans _ _ hab'
    exact ⟨e.counitInv.app W ≫ e.functor.map c',
      comp_map_eq_of_unitInv e hc₁', comp_map_eq_of_unitInv e hc₂'⟩

/-- If `C ≌ D` and `D` is Barr-exact, then every internal equivalence relation in `C` is a kernel
pair (effective). -/
theorem exists_isKernelPair_of_equivalence_isBarrExact {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (e : C ≌ D) (hD : IsBarrExact D)
    {R X : C} {r₁ r₂ : R ⟶ X} (hr : IsInternalEqRel r₁ r₂) :
    ∃ (Y : C) (f : X ⟶ Y), IsKernelPair f r₁ r₂ := by
  obtain ⟨Y', f', hkp'⟩ := hD.exists_isKernelPair (isInternalEqRel_map_of_equivalence e hr)
  refine ⟨e.inverse.obj Y', e.unit.app X ≫ e.inverse.map f', ?_⟩
  exact IsPullback.of_iso (hkp'.map e.inverse) (e.unitIso.app R).symm (e.unitIso.app X).symm
    (e.unitIso.app X).symm (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

/-- If `C` admits an internal equivalence relation that is not a kernel pair, then `C` cannot be
equivalent to any Barr-exact category `D`. -/
theorem isEmpty_equivalence_of_not_effective_of_isBarrExact {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (hD : IsBarrExact D)
    {R X : C} {r₁ r₂ : R ⟶ X} (hr : IsInternalEqRel r₁ r₂)
    (hne : ∀ (Y : C) (f : X ⟶ Y), ¬ IsKernelPair f r₁ r₂) : IsEmpty (C ≌ D) :=
  ⟨fun e ↦
    let ⟨Y, f, hkp⟩ := exists_isKernelPair_of_equivalence_isBarrExact e hD hr
    hne Y f hkp⟩

/-- If `D` has binary products and `C` does not, then `C` cannot be equivalent to `D`. -/
theorem isEmpty_equivalence_of_not_hasBinaryProducts {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] [HasBinaryProducts D] (hC : ¬ HasBinaryProducts C) :
    IsEmpty (C ≌ D) :=
  ⟨fun e ↦ hC (Adjunction.hasLimitsOfShape_of_equivalence e.functor)⟩

end CategoricalTransfer

/-! ### Section 6: Nontrivial Positive and Negative Separation Witnesses -/

section Witnesses

/-- Positive witness for `YangBaxter.IsQYBESolution` on a nontrivial carrier. -/
theorem exists_nontrivial_isQYBESolution :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ IsQYBESolution r :=
  ⟨ℕ, id, inferInstance, isQYBESolution_id⟩

/-- Negative witness for `YangBaxter.IsQYBESolution` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isQYBESolution :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ ¬ IsQYBESolution r := by
  obtain ⟨r, hr⟩ := @exists_not_isYBESolution ℕ inferInstance
  exact ⟨ℕ, Prod.swap ∘ r, inferInstance,
    fun h ↦ hr ((isYBESolution_iff_isQYBESolution_swap_comp r).mpr h)⟩

/-- Positive witness for `YangBaxter.IsUnitary` on a nontrivial carrier. -/
theorem exists_nontrivial_isUnitary :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ IsUnitary r :=
  ⟨ℕ, id, inferInstance, (isUnitary_iff_forall id).mpr fun _ _ ↦ rfl⟩

/-- Negative witness for `YangBaxter.IsUnitary` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isUnitary :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ ¬ IsUnitary r :=
  ⟨Bool, fun _ ↦ (false, false), inferInstance, fun h ↦
    Bool.noConfusion (congr_arg Prod.fst ((isUnitary_iff_forall _).mp h true true))⟩

/-- Positive witness for `YangBaxter.IsDiagonal` on a nontrivial carrier. -/
theorem exists_nontrivial_isDiagonal :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ IsDiagonal r :=
  ⟨ℕ, id, inferInstance, fun _ ↦ rfl⟩

/-- Negative witness for `YangBaxter.IsDiagonal` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isDiagonal :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ ¬ IsDiagonal r :=
  ⟨Bool, fun p ↦ (!p.1, p.2), inferInstance,
    fun h ↦ Bool.noConfusion (congr_arg Prod.fst (h false))⟩

/-- Positive witness for `YangBaxter.IsRightLeftNondegenerate` on a nontrivial carrier. -/
theorem exists_nontrivial_isRightLeftNondegenerate :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ IsRightLeftNondegenerate r :=
  ⟨ℕ, id, inferInstance,
    ⟨fun _ ↦ Function.bijective_id, fun _ ↦ Function.bijective_id⟩⟩

/-- Negative witness for `YangBaxter.IsRightLeftNondegenerate` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isRightLeftNondegenerate :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ ¬ IsRightLeftNondegenerate r :=
  ⟨Bool, Prod.swap, inferInstance, fun h ↦ Bool.noConfusion (@(h.1 false).1 false true rfl)⟩

/-- Positive witness for `YangBaxter.IsBLS` on a nontrivial carrier. -/
theorem exists_nontrivial_isBLS :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ IsBLS r :=
  ⟨ℕ, id, inferInstance, ⟨rfl, rfl, rfl⟩⟩

/-- Negative witness for `YangBaxter.IsBLS` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isBLS :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ ¬ IsBLS r :=
  ⟨Fin 3, fun p ↦ (p.1, -(p.1 + p.2)), inferInstance, fun h ↦ by
    have h1 := congr_fun h.2.2 ((0 : Fin 3), (1 : Fin 3), (0 : Fin 3)); revert h1; decide⟩

/-- Positive witness for `YangBaxter.IsLyubashenkoType` on a nontrivial carrier. -/
theorem exists_nontrivial_isLyubashenkoType :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ IsLyubashenkoType r :=
  ⟨ℕ, id, inferInstance, IsDiagonal.isLyubashenkoType isQYBESolution_id (fun _ ↦ rfl)⟩

/-- Negative witness for `YangBaxter.IsLyubashenkoType` on a nontrivial carrier (a genuine QYBE
solution on `Fin 3` that is not of Lyubashenko type). -/
theorem exists_nontrivial_not_isLyubashenkoType :
    ∃ (Y : Type) (r : Y × Y → Y × Y),
      Nontrivial Y ∧ IsQYBESolution r ∧ ¬ IsLyubashenkoType r := by
  let r : Fin 3 × Fin 3 → Fin 3 × Fin 3 := fun p ↦ match p.1, p.2 with
    | 0, _ => (0, 1) | 1, _ => (1, 1) | 2, 0 => (1, 2) | 2, _ => (1, 1)
  refine ⟨Fin 3, r, inferInstance, (isQYBESolution_iff_forall r).mpr (by decide),
    fun ⟨_, s, f, g, hfs, hgs, _, hsr⟩ ↦ ?_⟩
  have hg0 : g 0 = 1 := (congr_arg Prod.snd (hsr 0 0 (s.refl 0))).symm
  have hf2 : f 2 = 1 := (congr_arg Prod.fst (hsr 2 2 (s.refl 2))).symm
  have h1 : (2 : Fin 3) = g 0 :=
    congr_arg Prod.snd (hsr 2 0 (s.trans (s.symm (hf2 ▸ hfs 2)) (hg0 ▸ hgs 0)))
  rw [hg0] at h1; exact absurd h1 (by decide)

/-- Positive witness for `YangBaxter.IsFSSolution` on a nontrivial carrier. -/
theorem exists_nontrivial_isFSSolution :
    ∃ (Y : Type) (R : Y × Y → Y × Y), Nontrivial Y ∧ IsFSSolution R :=
  ⟨ℕ, Prod.swap, inferInstance,
    ⟨funext fun ⟨_, _, _⟩ ↦ rfl, funext fun ⟨_, _, _⟩ ↦ rfl⟩⟩

/-- Negative witness for `YangBaxter.IsFSSolution` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isFSSolution :
    ∃ (Y : Type) (R : Y × Y → Y × Y), Nontrivial Y ∧ ¬ IsFSSolution R :=
  ⟨Bool, fun p ↦ (p.1 && p.2, !p.2), inferInstance, fun h ↦ by
    have h1 := congr_fun h.1 (true, false, true); revert h1; decide⟩

end Witnesses

end YangBaxter
