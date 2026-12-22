module

public import Mathlib.Order.Setoid.Basic

/-!
# Set-Theoretic Solutions of the Yang--Baxter Equation

This module formalizes set-theoretic solutions of the quantum Yang--Baxter equation on Cartesian
squares $X \times X$, including the triple-action maps $r_{12} = r \times \mathrm{id}_X$ and
$r_{23} = \mathrm{id}_X \times r$, the left and right component maps $\lambda_x$ and $\rho_y$,
non-degenerate and involutive set-theoretic solutions, the Etingof--Schedler--Soloviev Yang--Baxter
retraction equivalence relation $\sim_r$, the coordinate twist solution $\mathrm{swap}$, and
explicit non-tautology and nontrivial separation witnesses.

## Main declarations

- `YangBaxter.map12`, `YangBaxter.map23`, `YangBaxter.ybeLeft`, `YangBaxter.ybeRight`: triple
  action maps on $X \times X \times X$ and left and right component maps of
  $r : X \times X \to X \times X$.
- `YangBaxter.IsYBESolution`, `YangBaxter.IsNondegenerateYBESolution`,
  `YangBaxter.IsInvolutiveYBESolution`: set-theoretic, non-degenerate, and involutive Yang--Baxter
  solution predicates.
- `YangBaxter.ybeRetractSetoid`: the Etingof--Schedler--Soloviev retract equivalence relation
  $x \sim_r y \iff \lambda_x = \lambda_y$.
- `YangBaxter.isYBESolution_swap`, `YangBaxter.isInvolutiveYBESolution_swap`,
  `YangBaxter.isNondegenerateYBESolution_swap`: the coordinate twist solution `Prod.swap`.
- `YangBaxter.exists_nontrivial_isYBESolution`, `YangBaxter.exists_nontrivial_not_isYBESolution`,
  `YangBaxter.exists_nontrivial_isInvolutiveYBESolution`,
  `YangBaxter.exists_nontrivial_not_isInvolutiveYBESolution`,
  `YangBaxter.exists_nontrivial_isNondegenerateYBESolution`,
  `YangBaxter.exists_nontrivial_not_isNondegenerateYBESolution`: positive and negative witnesses on
  nontrivial carriers.

## Source correspondence

- `sec:left-braces`, `subsec:leftbrace-ybe-cycleset`: set-theoretic solutions of the Yang--Baxter
  equation.
- `def:ybe-set-theoretic`: `YangBaxter.map12`, `YangBaxter.map12_def`, `YangBaxter.map12_apply`,
  `YangBaxter.map23`, `YangBaxter.map23_def`, `YangBaxter.map23_apply`,
  `YangBaxter.IsYBESolution`, `YangBaxter.isYBESolution_def`, `YangBaxter.isYBESolution_iff`,
  `YangBaxter.isYBESolution_iff_forall`, `YangBaxter.ybeLeft`, `YangBaxter.ybeLeft_def`,
  `YangBaxter.ybeLeft_apply`, `YangBaxter.ybeRight`, `YangBaxter.ybeRight_def`,
  `YangBaxter.ybeRight_apply`, `YangBaxter.ybe_pair_eq`, `YangBaxter.IsNondegenerateYBESolution`,
  `YangBaxter.isNondegenerateYBESolution_def`, `YangBaxter.isNondegenerateYBESolution_iff`,
  `YangBaxter.IsInvolutiveYBESolution`, `YangBaxter.isInvolutiveYBESolution_def`,
  `YangBaxter.isInvolutiveYBESolution_iff`, `YangBaxter.IsInvolutiveYBESolution.bijective`.
- `lem:ybe-swap-solution`: `YangBaxter.ybeLeft_swap`, `YangBaxter.ybeRight_swap`,
  `YangBaxter.isYBESolution_swap`, `YangBaxter.isInvolutiveYBESolution_swap`,
  `YangBaxter.isNondegenerateYBESolution_swap`, `YangBaxter.exists_not_isYBESolution`,
  `YangBaxter.exists_not_isNondegenerateYBESolution`,
  `YangBaxter.exists_not_isInvolutiveYBESolution`, `YangBaxter.exists_nontrivial_isYBESolution`,
  `YangBaxter.exists_nontrivial_not_isYBESolution`,
  `YangBaxter.exists_nontrivial_isInvolutiveYBESolution`,
  `YangBaxter.exists_nontrivial_not_isInvolutiveYBESolution`,
  `YangBaxter.exists_nontrivial_isNondegenerateYBESolution`,
  `YangBaxter.exists_nontrivial_not_isNondegenerateYBESolution`.
- `def:ybe-retraction-congruence`: `YangBaxter.ybeRetractSetoid`,
  `YangBaxter.ybeRetractSetoid_def`, `YangBaxter.ybeRetractSetoid_rel`.

## References

* V. Bardakov, B. Chuzinov, I. Emel'yanenkov, M. Ivanov, T. Kozlovskaya, et al.,
  *Set-theoretical solutions of simplex equations*, arXiv:2206.08906 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

section SetTheoreticYBE

namespace YangBaxter

variable {X : Type*}

/-- For a map $r : X \times X \to X \times X$, `YangBaxter.map12` is the map
$r \times \mathrm{id}_X : X \times X \times X \to X \times X \times X$ acting on the first two
components by $r$ and fixing the third component. -/
def map12 (r : X × X → X × X) (t : X × X × X) : X × X × X :=
  ((r (t.1, t.2.1)).1, (r (t.1, t.2.1)).2, t.2.2)

/-- Definitional equality for `YangBaxter.map12`. -/
lemma map12_def (r : X × X → X × X) (t : X × X × X) :
    map12 r t = ((r (t.1, t.2.1)).1, (r (t.1, t.2.1)).2, t.2.2) :=
  rfl

/-- Evaluation of `YangBaxter.map12` on a triple $(x, y, z) \in X \times X \times X$. -/
@[simp, grind =]
lemma map12_apply (r : X × X → X × X) (x y z : X) :
    map12 r (x, y, z) = ((r (x, y)).1, (r (x, y)).2, z) :=
  rfl

/-- For a map $r : X \times X \to X \times X$, `YangBaxter.map23` is the map
$\mathrm{id}_X \times r : X \times X \times X \to X \times X \times X$ fixing the first component
and acting on the last two components by $r$. -/
def map23 (r : X × X → X × X) (t : X × X × X) : X × X × X :=
  (t.1, r t.2)

/-- Definitional equality for `YangBaxter.map23`. -/
lemma map23_def (r : X × X → X × X) (t : X × X × X) :
    map23 r t = (t.1, r t.2) :=
  rfl

/-- Evaluation of `YangBaxter.map23` on a triple $(x, y, z) \in X \times X \times X$. -/
@[simp, grind =]
lemma map23_apply (r : X × X → X × X) (x y z : X) :
    map23 r (x, y, z) = (x, (r (y, z)).1, (r (y, z)).2) :=
  rfl

/-- A map $r : X \times X \to X \times X$ is a set-theoretic solution of the Yang--Baxter equation
if $(r \times \mathrm{id}_X) \circ (\mathrm{id}_X \times r) \circ (r \times \mathrm{id}_X) =
(\mathrm{id}_X \times r) \circ (r \times \mathrm{id}_X) \circ (\mathrm{id}_X \times r)$. -/
def IsYBESolution (r : X × X → X × X) : Prop :=
  map12 r ∘ map23 r ∘ map12 r = map23 r ∘ map12 r ∘ map23 r

/-- Definitional equality for `YangBaxter.IsYBESolution`. -/
lemma isYBESolution_def (r : X × X → X × X) :
    IsYBESolution r = (map12 r ∘ map23 r ∘ map12 r = map23 r ∘ map12 r ∘ map23 r) :=
  rfl

/-- Unfolding equivalence for `YangBaxter.IsYBESolution`. -/
@[simp, grind =]
lemma isYBESolution_iff (r : X × X → X × X) :
    IsYBESolution r ↔ map12 r ∘ map23 r ∘ map12 r = map23 r ∘ map12 r ∘ map23 r :=
  Iff.rfl

/-- Pointwise characterization of `YangBaxter.IsYBESolution` on triples in $X \times X \times X$. -/
theorem isYBESolution_iff_forall (r : X × X → X × X) :
    IsYBESolution r ↔ ∀ x y z : X,
      map12 r (map23 r (map12 r (x, y, z))) = map23 r (map12 r (map23 r (x, y, z))) :=
  ⟨fun h x y z ↦ congr_fun h (x, y, z), fun h ↦ funext fun ⟨x, y, z⟩ ↦ h x y z⟩

/-- The left component map $\lambda_x(y) = (r(x, y))_1$ of $r : X \times X \to X \times X$. -/
def ybeLeft (r : X × X → X × X) (x y : X) : X :=
  (r (x, y)).1

/-- Definitional equality for `YangBaxter.ybeLeft`. -/
lemma ybeLeft_def (r : X × X → X × X) (x : X) :
    ybeLeft r x = fun y ↦ (r (x, y)).1 :=
  rfl

/-- Evaluation of the left component map `YangBaxter.ybeLeft`. -/
@[simp, grind =]
lemma ybeLeft_apply (r : X × X → X × X) (x y : X) :
    ybeLeft r x y = (r (x, y)).1 :=
  rfl

/-- The right component map $\rho_y(x) = (r(x, y))_2$ of $r : X \times X \to X \times X$. -/
def ybeRight (r : X × X → X × X) (y x : X) : X :=
  (r (x, y)).2

/-- Definitional equality for `YangBaxter.ybeRight`. -/
lemma ybeRight_def (r : X × X → X × X) (y : X) :
    ybeRight r y = fun x ↦ (r (x, y)).2 :=
  rfl

/-- Evaluation of the right component map `YangBaxter.ybeRight`. -/
@[simp, grind =]
lemma ybeRight_apply (r : X × X → X × X) (y x : X) :
    ybeRight r y x = (r (x, y)).2 :=
  rfl

/-- Decomposition of $r(x, y)$ into $(\lambda_x(y), \rho_y(x))$. -/
theorem ybe_pair_eq (r : X × X → X × X) (x y : X) :
    r (x, y) = (ybeLeft r x y, ybeRight r y x) :=
  rfl

/-- A set-theoretic Yang--Baxter solution $r$ is non-degenerate if every $\lambda_x$ and every
$\rho_y$ is bijective. -/
def IsNondegenerateYBESolution (r : X × X → X × X) : Prop :=
  IsYBESolution r ∧ (∀ x : X, Function.Bijective (ybeLeft r x)) ∧
    (∀ y : X, Function.Bijective (ybeRight r y))

/-- Definitional equality for `YangBaxter.IsNondegenerateYBESolution`. -/
lemma isNondegenerateYBESolution_def (r : X × X → X × X) :
    IsNondegenerateYBESolution r =
      (IsYBESolution r ∧ (∀ x : X, Function.Bijective (ybeLeft r x)) ∧
        (∀ y : X, Function.Bijective (ybeRight r y))) :=
  rfl

/-- Unfolding equivalence for `YangBaxter.IsNondegenerateYBESolution`. -/
@[simp, grind =]
lemma isNondegenerateYBESolution_iff (r : X × X → X × X) :
    IsNondegenerateYBESolution r ↔ IsYBESolution r ∧
      (∀ x : X, Function.Bijective (ybeLeft r x)) ∧
      (∀ y : X, Function.Bijective (ybeRight r y)) :=
  Iff.rfl

/-- A set-theoretic Yang--Baxter solution $r$ is involutive if $r(r(p)) = p$ for all
$p \in X \times X$. -/
def IsInvolutiveYBESolution (r : X × X → X × X) : Prop :=
  IsYBESolution r ∧ ∀ p : X × X, r (r p) = p

/-- Definitional equality for `YangBaxter.IsInvolutiveYBESolution`. -/
lemma isInvolutiveYBESolution_def (r : X × X → X × X) :
    IsInvolutiveYBESolution r = (IsYBESolution r ∧ ∀ p : X × X, r (r p) = p) :=
  rfl

/-- Unfolding equivalence for `YangBaxter.IsInvolutiveYBESolution`. -/
@[simp, grind =]
lemma isInvolutiveYBESolution_iff (r : X × X → X × X) :
    IsInvolutiveYBESolution r ↔ IsYBESolution r ∧ ∀ p : X × X, r (r p) = p :=
  Iff.rfl

/-- Every involutive solution of the Yang--Baxter equation is bijective on $X \times X$. -/
theorem IsInvolutiveYBESolution.bijective {r : X × X → X × X}
    (h : IsInvolutiveYBESolution r) : Function.Bijective r :=
  Function.Involutive.bijective h.2

/-- The retract equivalence relation $\sim_r$ of $r : X \times X \to X \times X$, defined by
$x \sim_r y \iff \lambda_x = \lambda_y$. -/
def ybeRetractSetoid (r : X × X → X × X) : Setoid X :=
  Setoid.ker (ybeLeft r)

/-- Definitional equality for `YangBaxter.ybeRetractSetoid`. -/
lemma ybeRetractSetoid_def (r : X × X → X × X) :
    ybeRetractSetoid r = Setoid.ker (ybeLeft r) :=
  rfl

/-- Two elements are related by `YangBaxter.ybeRetractSetoid r` iff their left component maps
coincide. -/
@[simp]
lemma ybeRetractSetoid_rel (r : X × X → X × X) (x y : X) :
    ybeRetractSetoid r x y ↔ ybeLeft r x = ybeLeft r y :=
  Iff.rfl

/-- Left component maps $\lambda_x = \mathrm{id}_X$ of `Prod.swap`. -/
theorem ybeLeft_swap (x : X) :
    ybeLeft (Prod.swap : X × X → X × X) x = id :=
  rfl

/-- Right component maps $\rho_y = \mathrm{id}_X$ of `Prod.swap`. -/
theorem ybeRight_swap (y : X) :
    ybeRight (Prod.swap : X × X → X × X) y = id :=
  rfl

/-- The coordinate twist map $\mathrm{swap}(x, y) = (y, x)$ is a Yang--Baxter solution. -/
theorem isYBESolution_swap :
    IsYBESolution (Prod.swap : X × X → X × X) :=
  (isYBESolution_iff_forall _).mpr fun _ _ _ ↦ rfl

/-- The coordinate twist map $\mathrm{swap}(x, y) = (y, x)$ is an involutive Yang--Baxter
solution. -/
theorem isInvolutiveYBESolution_swap :
    IsInvolutiveYBESolution (Prod.swap : X × X → X × X) :=
  ⟨isYBESolution_swap, Prod.swap_swap⟩

/-- The coordinate twist map $\mathrm{swap}(x, y) = (y, x)$ is a non-degenerate Yang--Baxter
solution. -/
theorem isNondegenerateYBESolution_swap :
    IsNondegenerateYBESolution (Prod.swap : X × X → X × X) :=
  ⟨isYBESolution_swap, fun _ ↦ Function.bijective_id, fun _ ↦ Function.bijective_id⟩

/-- On any nontrivial type $Y$, there exists a map $Y \times Y \to Y \times Y$ failing
`YangBaxter.IsYBESolution`. -/
theorem exists_not_isYBESolution {Y : Type*} [Nontrivial Y] :
    ∃ r : Y × Y → Y × Y, ¬ IsYBESolution r := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y
  refine ⟨fun p ↦ (if p.1 = a then b else a, p.1), fun h ↦ ?_⟩
  have ha := congr_arg Prod.fst ((isYBESolution_iff_forall _).mp h a a a)
  simp only [map12_apply, map23_apply, ↓reduceIte, hab.symm] at ha
  exact hab ha

/-- On any nontrivial type $Y$, there exists a map $Y \times Y \to Y \times Y$ failing
`YangBaxter.IsNondegenerateYBESolution`. -/
theorem exists_not_isNondegenerateYBESolution {Y : Type*} [Nontrivial Y] :
    ∃ r : Y × Y → Y × Y, ¬ IsNondegenerateYBESolution r := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y
  exact ⟨fun _ ↦ (a, a), fun h ↦ hab (@(h.2.1 a).1 a b rfl)⟩

/-- On any nontrivial type $Y$, there exists a map $Y \times Y \to Y \times Y$ failing
`YangBaxter.IsInvolutiveYBESolution`. -/
theorem exists_not_isInvolutiveYBESolution {Y : Type*} [Nontrivial Y] :
    ∃ r : Y × Y → Y × Y, ¬ IsInvolutiveYBESolution r := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y
  exact ⟨fun _ ↦ (a, a), fun h ↦ hab (congr_arg Prod.fst (h.2 (b, b)))⟩

end YangBaxter

end SetTheoreticYBE

section YangBaxterWitnesses

namespace YangBaxter

/-- Positive witness for `YangBaxter.IsYBESolution` on a nontrivial carrier. -/
theorem exists_nontrivial_isYBESolution :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ IsYBESolution r :=
  ⟨ℕ, Prod.swap, inferInstance, isYBESolution_swap⟩

/-- Negative witness for `YangBaxter.IsYBESolution` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isYBESolution :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ ¬ IsYBESolution r := by
  obtain ⟨r, hr⟩ := @exists_not_isYBESolution ℕ inferInstance
  exact ⟨ℕ, r, inferInstance, hr⟩

/-- Positive witness for `YangBaxter.IsInvolutiveYBESolution` on a nontrivial carrier. -/
theorem exists_nontrivial_isInvolutiveYBESolution :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ IsInvolutiveYBESolution r :=
  ⟨ℕ, Prod.swap, inferInstance, isInvolutiveYBESolution_swap⟩

/-- Negative witness for `YangBaxter.IsInvolutiveYBESolution` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isInvolutiveYBESolution :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ ¬ IsInvolutiveYBESolution r := by
  obtain ⟨r, hr⟩ := @exists_not_isInvolutiveYBESolution ℕ inferInstance
  exact ⟨ℕ, r, inferInstance, hr⟩

/-- Positive witness for `YangBaxter.IsNondegenerateYBESolution` on a nontrivial carrier. -/
theorem exists_nontrivial_isNondegenerateYBESolution :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ IsNondegenerateYBESolution r :=
  ⟨ℕ, Prod.swap, inferInstance, isNondegenerateYBESolution_swap⟩

/-- Negative witness for `YangBaxter.IsNondegenerateYBESolution` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isNondegenerateYBESolution :
    ∃ (Y : Type) (r : Y × Y → Y × Y), Nontrivial Y ∧ ¬ IsNondegenerateYBESolution r := by
  obtain ⟨r, hr⟩ := @exists_not_isNondegenerateYBESolution ℕ inferInstance
  exact ⟨ℕ, r, inferInstance, hr⟩

end YangBaxter

end YangBaxterWitnesses
