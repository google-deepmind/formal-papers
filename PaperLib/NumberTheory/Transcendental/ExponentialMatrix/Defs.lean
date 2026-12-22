module

public import PaperLib.ModelTheory.Geometric.Predimension.OrderedExp
public import PaperLib.ModelTheory.Geometric.Predimension.SelfSufficient
public import PaperLib.ModelTheory.Geometric.Predimension.Zilber
public import TauCeti.NumberTheory.Transcendental.AlgebraicLogs

/-!
# Linear Forms in Logarithms, Exponential Matrices, and Schanuel's Conjecture: Definitions

This module defines the $\mathbb{Q}$-subspace $\mathcal{L}_E$ of $E$-logarithms of algebraic
elements, Baker's homogeneous and inhomogeneous linear-logarithm properties, rectangular
$(r \times c)$-exponential matrix principles (including the six and four exponentials properties),
and their specializations to the complex exponential character $(\mathbb{C}, \exp)$, together with
`_def`/`_iff` unfolding APIs.

## Main declarations

- `AddChar.algebraicLogs`, `AddChar.algebraicLogs_def`, `AddChar.mem_algebraicLogs`,
  `AddChar.coe_algebraicLogs`: the $\mathbb{Q}$-subspace
  $\mathcal{L}_E = \{l \in F \mid E(l)\text{ is algebraic over }\mathbb{Q}\}$.
- `AddChar.IsHomogeneousBaker`, `AddChar.isHomogeneousBaker_def`, `AddChar.isHomogeneousBaker_iff`,
  `AddChar.IsInhomogeneousBaker`, `AddChar.isInhomogeneousBaker_def`,
  `AddChar.isInhomogeneousBaker_iff`, `AddChar.isInhomogeneousBaker_iff_finCons`: Baker's
  homogeneous and inhomogeneous linear-logarithm predicates.
- `AddChar.HasMatrixExponentials`, `AddChar.hasMatrixExponentials_def`,
  `AddChar.hasMatrixExponentials_iff`,
  `AddChar.hasMatrixExponentials_iff_not_forall_mem_algebraicLogs`, `AddChar.HasSixExponentials`,
  `AddChar.hasSixExponentials_def`, `AddChar.hasSixExponentials_iff`,
  `AddChar.HasFourExponentials`, `AddChar.hasFourExponentials_def`,
  `AddChar.hasFourExponentials_iff`: rectangular $(r \times c)$, six, and four exponentials
  properties.
- `Complex.expAddChar`, `Complex.expAddChar_def`, `Complex.expAddChar_apply`,
  `Complex.algebraicLogs_expAddChar`, `Complex.SixExponentialsProperty`,
  `Complex.sixExponentialsProperty_def`, `Complex.sixExponentialsProperty_iff`,
  `Complex.FourExponentialsConjecture`, `Complex.fourExponentialsConjecture_def`,
  `Complex.fourExponentialsConjecture_iff`, `Complex.SchanuelConjecture`,
  `Complex.schanuelConjecture_def`, `Complex.schanuelConjecture_iff`: complex exponential character,
  subspace identification with `TauCeti.algebraicLogs`, and complex specializations.

## References

* Ralph L. Childress, *Recursive Prime Factorizations: Dyck Words as Numbers*, arXiv:2102.02777
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Logarithmic Subspace, Baker Principles, and Exponential Matrix Properties -/

namespace AddChar

section Definitions

variable {F : Type*} [Field F] [CharZero F]

/-- The $\mathbb{Q}$-subspace $\mathcal{L}_E = \{l \in F \mid E(l) \text{ is algebraic over }
\mathbb{Q}\}$ of $E$-logarithms of algebraic elements for an additive character $E : F \to F$. -/
def algebraicLogs (E : AddChar F F) : Submodule ℚ F where
  carrier := {l : F | IsAlgebraic ℚ (E l)}
  add_mem' {l μ} hl hμ := by
    simpa only [Set.mem_ofPred_eq, E.map_add_eq_mul] using hl.mul hμ
  zero_mem' := by
    simpa only [Set.mem_ofPred_eq, E.map_zero_eq_one] using isAlgebraic_one
  smul_mem' q l hl := by
    change IsAlgebraic ℚ (E (q • l))
    refine IsAlgebraic.of_pow q.den_pos ?_
    have hq : q.den • (q • l) = q.num • l := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm, Rat.mul_den_eq_num,
        Int.cast_smul_eq_zsmul]
    rw [← E.map_nsmul_eq_pow, hq, E.map_zsmul_eq_zpow]
    rcases Int.eq_nat_or_neg q.num with ⟨m, hm | hm⟩ <;> rw [hm]
    · simpa only [zpow_natCast] using hl.pow m
    · simpa only [zpow_neg, zpow_natCast] using (hl.pow m).inv

/-- Definitional carrier formula for `AddChar.algebraicLogs`. -/
lemma algebraicLogs_def (E : AddChar F F) :
    (E.algebraicLogs : Set F) = {l : F | IsAlgebraic ℚ (E l)} :=
  rfl

/-- Membership criterion for `AddChar.algebraicLogs`: $l \in \mathcal{L}_E$ if and only if
$E(l)$ is algebraic over $\mathbb{Q}$. -/
@[simp, grind =]
theorem mem_algebraicLogs {E : AddChar F F} {l : F} :
    l ∈ E.algebraicLogs ↔ IsAlgebraic ℚ (E l) :=
  Iff.rfl

/-- The underlying carrier set of `AddChar.algebraicLogs` is `{l : F | IsAlgebraic ℚ (E l)}`. -/
theorem coe_algebraicLogs (E : AddChar F F) :
    (E.algebraicLogs : Set F) = {l : F | IsAlgebraic ℚ (E l)} :=
  rfl

/-- Baker's homogeneous linear-logarithm property for an additive character $E : F \to F$: every
$\mathbb{Q}$-linearly independent finite tuple in $\mathcal{L}_E$ remains linearly independent over
the integral closure of $\mathbb{Q}$ in $F$. -/
def IsHomogeneousBaker (E : AddChar F F) : Prop :=
  ∀ (n : ℕ) (l : Fin n → F),
    (∀ i, l i ∈ E.algebraicLogs) → LinearIndependent ℚ l →
      LinearIndependent (integralClosure ℚ F) l

/-- Definitional equality for `AddChar.IsHomogeneousBaker`. -/
lemma isHomogeneousBaker_def (E : AddChar F F) :
    E.IsHomogeneousBaker =
      ∀ (n : ℕ) (l : Fin n → F),
        (∀ i, l i ∈ E.algebraicLogs) → LinearIndependent ℚ l →
          LinearIndependent (integralClosure ℚ F) l :=
  rfl

/-- Unfolding equivalence for `AddChar.IsHomogeneousBaker`. -/
@[simp, grind =]
lemma isHomogeneousBaker_iff {E : AddChar F F} :
    E.IsHomogeneousBaker ↔
      ∀ (n : ℕ) (l : Fin n → F),
        (∀ i, l i ∈ E.algebraicLogs) → LinearIndependent ℚ l →
          LinearIndependent (integralClosure ℚ F) l :=
  Iff.rfl

/-- Baker's inhomogeneous linear-logarithm property for an additive character $E : F \to F$: for
every $\mathbb{Q}$-linearly independent finite tuple $l$ in $\mathcal{L}_E$, the augmented family
`Option.elim · (1 : F) l` sending `none` to $1$ and `some i` to $l_i$ is linearly independent over
the integral closure of $\mathbb{Q}$ in $F$. -/
def IsInhomogeneousBaker (E : AddChar F F) : Prop :=
  ∀ (n : ℕ) (l : Fin n → F),
    (∀ i, l i ∈ E.algebraicLogs) → LinearIndependent ℚ l →
      LinearIndependent (integralClosure ℚ F) (Option.elim · (1 : F) l)

/-- Definitional equality for `AddChar.IsInhomogeneousBaker`. -/
lemma isInhomogeneousBaker_def (E : AddChar F F) :
    E.IsInhomogeneousBaker =
      ∀ (n : ℕ) (l : Fin n → F),
        (∀ i, l i ∈ E.algebraicLogs) → LinearIndependent ℚ l →
          LinearIndependent (integralClosure ℚ F) (Option.elim · (1 : F) l) :=
  rfl

/-- Unfolding equivalence for `AddChar.IsInhomogeneousBaker`. -/
@[simp, grind =]
lemma isInhomogeneousBaker_iff {E : AddChar F F} :
    E.IsInhomogeneousBaker ↔
      ∀ (n : ℕ) (l : Fin n → F),
        (∀ i, l i ∈ E.algebraicLogs) → LinearIndependent ℚ l →
          LinearIndependent (integralClosure ℚ F) (Option.elim · (1 : F) l) :=
  Iff.rfl

/-- Equivalence of `AddChar.IsInhomogeneousBaker` with linear independence of `Fin.cons 1 l` over
`integralClosure ℚ F`. -/
theorem isInhomogeneousBaker_iff_finCons {E : AddChar F F} :
    E.IsInhomogeneousBaker ↔
      ∀ (n : ℕ) (l : Fin n → F),
        (∀ i, l i ∈ E.algebraicLogs) → LinearIndependent ℚ l →
          LinearIndependent (integralClosure ℚ F) (Fin.cons (1 : F) l) := by
  rw [isInhomogeneousBaker_iff]
  refine forall_congr' fun n ↦ forall_congr' fun l ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  have hcomp : ((Option.elim · (1 : F) l) ∘ (finSuccEquiv n)) = Fin.cons (1 : F) l := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  rw [← hcomp, linearIndependent_equiv (finSuccEquiv n)]

/-- Rectangular $(r \times c)$-exponentials property for an additive character $E : F \to F$: for
every $\mathbb{Q}$-linearly independent $r$-tuple $x$ and $\mathbb{Q}$-linearly independent
$c$-tuple $y$ in $F$, at least one entry $E(x_j y_k)$ is transcendental over $\mathbb{Q}$. -/
def HasMatrixExponentials (E : AddChar F F) (r c : ℕ) : Prop :=
  ∀ (x : Fin r → F) (y : Fin c → F),
    LinearIndependent ℚ x → LinearIndependent ℚ y →
      ∃ (j : Fin r) (k : Fin c), Transcendental ℚ (E (x j * y k))

/-- Definitional equality for `AddChar.HasMatrixExponentials`. -/
lemma hasMatrixExponentials_def (E : AddChar F F) (r c : ℕ) :
    E.HasMatrixExponentials r c =
      ∀ (x : Fin r → F) (y : Fin c → F),
        LinearIndependent ℚ x → LinearIndependent ℚ y →
          ∃ (j : Fin r) (k : Fin c), Transcendental ℚ (E (x j * y k)) :=
  rfl

/-- Unfolding equivalence for `AddChar.HasMatrixExponentials`. -/
@[simp, grind =]
lemma hasMatrixExponentials_iff {E : AddChar F F} {r c : ℕ} :
    E.HasMatrixExponentials r c ↔
      ∀ (x : Fin r → F) (y : Fin c → F),
        LinearIndependent ℚ x → LinearIndependent ℚ y →
          ∃ (j : Fin r) (k : Fin c), Transcendental ℚ (E (x j * y k)) :=
  Iff.rfl

/-- Equivalence of `AddChar.HasMatrixExponentials` with the impossibility of all $rc$ products
$x_j y_k$ belonging to `E.algebraicLogs`. -/
theorem hasMatrixExponentials_iff_not_forall_mem_algebraicLogs {E : AddChar F F} {r c : ℕ} :
    E.HasMatrixExponentials r c ↔
      ∀ (x : Fin r → F) (y : Fin c → F),
        LinearIndependent ℚ x → LinearIndependent ℚ y →
          ¬ ∀ (j : Fin r) (k : Fin c), x j * y k ∈ E.algebraicLogs := by
  rw [hasMatrixExponentials_iff]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  simp only [mem_algebraicLogs, Transcendental, not_forall]

/-- The six exponentials property for an additive character $E : F \to F$, i.e., the $(2 \times 3)$
rectangular matrix exponentials property. -/
def HasSixExponentials (E : AddChar F F) : Prop :=
  E.HasMatrixExponentials 2 3

/-- Definitional equality for `AddChar.HasSixExponentials`. -/
lemma hasSixExponentials_def (E : AddChar F F) :
    E.HasSixExponentials = E.HasMatrixExponentials 2 3 :=
  rfl

/-- Unfolding equivalence for `AddChar.HasSixExponentials`. -/
@[simp, grind =]
lemma hasSixExponentials_iff {E : AddChar F F} :
    E.HasSixExponentials ↔ E.HasMatrixExponentials 2 3 :=
  Iff.rfl

/-- The four exponentials property for an additive character $E : F \to F$, i.e., the $(2 \times 2)$
rectangular matrix exponentials property. -/
def HasFourExponentials (E : AddChar F F) : Prop :=
  E.HasMatrixExponentials 2 2

/-- Definitional equality for `AddChar.HasFourExponentials`. -/
lemma hasFourExponentials_def (E : AddChar F F) :
    E.HasFourExponentials = E.HasMatrixExponentials 2 2 :=
  rfl

/-- Unfolding equivalence for `AddChar.HasFourExponentials`. -/
@[simp, grind =]
lemma hasFourExponentials_iff {E : AddChar F F} :
    E.HasFourExponentials ↔ E.HasMatrixExponentials 2 2 :=
  Iff.rfl

end Definitions

end AddChar

namespace Complex

/-- The complex exponential function packaged as an additive character
$(\mathbb{C}, +) \to (\mathbb{C}, \cdot)$. -/
noncomputable def expAddChar : AddChar ℂ ℂ where
  toFun := Complex.exp
  map_zero_eq_one' := Complex.exp_zero
  map_add_eq_mul' := Complex.exp_add

/-- Definitional equality for the underlying map of `Complex.expAddChar`. -/
lemma expAddChar_def : (expAddChar : ℂ → ℂ) = Complex.exp :=
  rfl

/-- Pointwise evaluation of `Complex.expAddChar` as `Complex.exp`. -/
@[simp, grind =]
lemma expAddChar_apply (z : ℂ) : expAddChar z = Complex.exp z :=
  rfl

/-- For the complex exponential character `Complex.expAddChar`, the $\mathbb{Q}$-subspace
`AddChar.algebraicLogs` coincides identically with `TauCeti.algebraicLogs`. -/
@[simp]
theorem algebraicLogs_expAddChar : expAddChar.algebraicLogs = TauCeti.algebraicLogs := by
  ext z
  simp only [AddChar.mem_algebraicLogs, expAddChar_apply, TauCeti.mem_algebraicLogs]

/-- Lang's six exponentials property for the complex exponential character `Complex.expAddChar`. -/
def SixExponentialsProperty : Prop :=
  expAddChar.HasSixExponentials

/-- Definitional equality for `Complex.SixExponentialsProperty`. -/
lemma sixExponentialsProperty_def :
    SixExponentialsProperty = expAddChar.HasSixExponentials :=
  rfl

/-- Unfolding equivalence for `Complex.SixExponentialsProperty`. -/
@[simp, grind =]
lemma sixExponentialsProperty_iff :
    SixExponentialsProperty ↔ expAddChar.HasSixExponentials :=
  Iff.rfl

/-- The four exponentials conjecture for the complex exponential character `Complex.expAddChar`. -/
def FourExponentialsConjecture : Prop :=
  expAddChar.HasFourExponentials

/-- Definitional equality for `Complex.FourExponentialsConjecture`. -/
lemma fourExponentialsConjecture_def :
    FourExponentialsConjecture = expAddChar.HasFourExponentials :=
  rfl

/-- Unfolding equivalence for `Complex.FourExponentialsConjecture`. -/
@[simp, grind =]
lemma fourExponentialsConjecture_iff :
    FourExponentialsConjecture ↔ expAddChar.HasFourExponentials :=
  Iff.rfl

/-- Schanuel's conjecture on $\mathbb{C}$: the complex exponential character `Complex.expAddChar`
satisfies Zilber's Schanuel predimension inequality `AddChar.IsSchanuelExp`. -/
def SchanuelConjecture : Prop :=
  expAddChar.IsSchanuelExp

/-- Definitional equality for `Complex.SchanuelConjecture`. -/
lemma schanuelConjecture_def :
    SchanuelConjecture = expAddChar.IsSchanuelExp :=
  rfl

/-- Unfolding equivalence for `Complex.SchanuelConjecture`. -/
@[simp, grind =]
lemma schanuelConjecture_iff :
    SchanuelConjecture ↔ expAddChar.IsSchanuelExp :=
  Iff.rfl

end Complex
