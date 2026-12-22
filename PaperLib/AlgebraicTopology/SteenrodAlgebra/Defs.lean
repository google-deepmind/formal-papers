module

public import PaperLib.AlgebraicTopology.CharacteristicClass.SteenrodSquare
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovTower.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Steenrod Algebras, Cartan–Serre Admissible Multi-Indices, and Reduced Power Operations

This module develops the foundational definitions, exactness duality, combinatorial multi-index
invariants, and graded algebraic interfaces for Steenrod square algebras and general-prime Steenrod
reduced power algebras, extending
`PaperLib.AlgebraicTopology.CharacteristicClass.SteenrodSquare`:
1. Short exact sequences of linear maps (`AlgebraicTopology.IsShortExactLinear`), their bridge to
   `PaperLib.AlgebraicTopology.IsShortExactAddHom`, and contravariant exactness of
   `LinearMap.dualMap` over fields (`AlgebraicTopology.IsShortExactLinear.dual_transpose`).
2. Mod-$2$ Adem binomial coefficients (`AlgebraicTopology.ademCoeff`), graded Steenrod square
   operations (`AlgebraicTopology.SteenrodSquares`), Steenrod square algebras
   (`AlgebraicTopology.IsSteenrodAlgebra`), and univariate homogeneous polynomial models
   (`Polynomial.monomialSubmodule`, `Polynomial.monomialLinearEquiv`) re-exported from
   `CharacteristicClass.SteenrodSquare`, complemented by `AlgebraicTopology.ademCoeff_one_one_zero`
   and the zero-operation non-tautology witness (`AlgebraicTopology.zeroSteenrodSquares`,
   `AlgebraicTopology.not_isSteenrodAlgebra_zero`).
3. Cartan–Serre $p$-admissible multi-indices (`AlgebraicTopology.IsAdmissibleMultiIndex`), integer
   and natural excess invariants (`AlgebraicTopology.multiIndexExcess`,
   `AlgebraicTopology.natExcess`), Euclidean reduced power indices and Bockstein remainders, and
   unstable/stable Eilenberg–Mac Lane cohomology generator predicates with high-degree
   stabilization and suspension monotonicity.
4. General-parameter Steenrod reduced power and Bockstein operation families
   (`AlgebraicTopology.ReducedPowerOps`), iterated graded cup powers (`AlgebraicTopology.gCupPow`),
   guarded Cartan terms (`AlgebraicTopology.gCartanTerm`), and Steenrod reduced power algebras
   (`AlgebraicTopology.IsReducedPowerAlgebra`) on graded non-unital semirings.

## Main declarations

- `AlgebraicTopology.IsShortExactLinear`, `AlgebraicTopology.IsShortExactLinear.dual_transpose`:
  short exact sequences of module homomorphisms and dualization over fields.
- `AlgebraicTopology.ademCoeff_one_one_zero`, `AlgebraicTopology.zeroSteenrodSquares`,
  `AlgebraicTopology.not_isSteenrodAlgebra_zero` (together with `AlgebraicTopology.ademCoeff`,
  `AlgebraicTopology.SteenrodSquares`, `AlgebraicTopology.IsSteenrodAlgebra`,
  `Polynomial.monomialSubmodule`, `Polynomial.monomialLinearEquiv`,
  `Polynomial.instSteenrodSquaresMonomialSubmodule`, and
  `Polynomial.instIsSteenrodAlgebraMonomialSubmodule` re-exported from
  `PaperLib.AlgebraicTopology.CharacteristicClass.SteenrodSquare`): mod-$2$ Adem coefficients,
  Steenrod square algebras, homogeneous polynomial models, and zero-operation witnesses.
- `AlgebraicTopology.IsAdmissibleMultiIndex`, `AlgebraicTopology.multiIndexExcess`,
  `AlgebraicTopology.natExcess`, `AlgebraicTopology.bocksteinEpsilon`,
  `AlgebraicTopology.reducedPowerIndex`, `AlgebraicTopology.reducedPowerMultiIndex`: Cartan–Serre
  $p$-admissibility, excess invariants, and Euclidean degree decomposition.
- `AlgebraicTopology.IsCartanSerreIntegralGenerator`,
  `AlgebraicTopology.IsCartanSerreModGenerator`,
  `AlgebraicTopology.IsStableCartanSerreIntegralGenerator`,
  `AlgebraicTopology.IsStableCartanSerreModGenerator`,
  `AlgebraicTopology.eventually_isCartanSerreIntegralGenerator_iff`,
  `AlgebraicTopology.eventually_isCartanSerreModGenerator_iff`: unstable and stable Cartan–Serre
  cohomology generators, suspension monotonicity, and high-degree stabilization.
- `AlgebraicTopology.ReducedPowerOps`, `AlgebraicTopology.gCupPow`,
  `AlgebraicTopology.gCartanTerm`, `AlgebraicTopology.gCartanSummand`,
  `AlgebraicTopology.IsReducedPowerAlgebra`: Steenrod reduced power and Bockstein operations and
  the `Prop`-valued mixin characterizing Steenrod reduced power algebras.
-/

@[expose] public section

/-! ### Part 1: Short Exact Linear Sequences -/

namespace AlgebraicTopology

open PaperLib.AlgebraicTopology

section ShortExactLinear

variable {R S A Q : Type*} [Semiring R] [AddCommGroup S] [Module R S]
  [AddCommGroup A] [Module R A] [AddCommGroup Q] [Module R Q]

/-- A composable pair of $R$-linear maps $f : S \to_R A$ and $g : A \to_R Q$ forms a short exact
sequence if $f$ is injective, $g$ is surjective, and $(f, g)$ is exact at $A$ in the sense of
`Function.Exact`. -/
def IsShortExactLinear (f : S →ₗ[R] A) (g : A →ₗ[R] Q) : Prop :=
  Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g

/-- Definitional unfolding of `AlgebraicTopology.IsShortExactLinear`. -/
@[grind =]
lemma isShortExactLinear_iff (f : S →ₗ[R] A) (g : A →ₗ[R] Q) :
    IsShortExactLinear f g ↔
      Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g :=
  Iff.rfl

/-- Two $R$-linear maps $f : S \to_R A$ and $g : A \to_R Q$ satisfy
`AlgebraicTopology.IsShortExactLinear` if and only if their underlying additive homomorphisms
satisfy `PaperLib.AlgebraicTopology.IsShortExactAddHom`. -/
theorem isShortExactLinear_iff_isShortExactAddHom (f : S →ₗ[R] A) (g : A →ₗ[R] Q) :
    IsShortExactLinear f g ↔ IsShortExactAddHom f.toAddMonoidHom g.toAddMonoidHom :=
  Iff.rfl

namespace IsShortExactLinear

/-- In a short exact linear sequence $(f, g)$, the left map $f$ is injective. -/
theorem injective {f : S →ₗ[R] A} {g : A →ₗ[R] Q} (h : IsShortExactLinear f g) :
    Function.Injective f :=
  h.1

/-- In a short exact linear sequence $(f, g)$, the right map $g$ is surjective. -/
theorem surjective {f : S →ₗ[R] A} {g : A →ₗ[R] Q} (h : IsShortExactLinear f g) :
    Function.Surjective g :=
  h.2.1

/-- In a short exact linear sequence $(f, g)$, the pair $(f, g)$ satisfies `Function.Exact`. -/
theorem exact {f : S →ₗ[R] A} {g : A →ₗ[R] Q} (h : IsShortExactLinear f g) :
    Function.Exact f g :=
  h.2.2

/-- In a short exact linear sequence $(f, g)$, the composite linear map $g \circ_R f$ vanishes. -/
theorem comp_eq_zero {f : S →ₗ[R] A} {g : A →ₗ[R] Q} (h : IsShortExactLinear f g) :
    g.comp f = 0 :=
  LinearMap.ext fun s ↦ h.exact.apply_apply_eq_zero s

/-- In a short exact linear sequence $(f, g)$, the image submodule `LinearMap.range f` equals the
kernel submodule `LinearMap.ker g`. -/
theorem range_eq_ker {f : S →ₗ[R] A} {g : A →ₗ[R] Q} (h : IsShortExactLinear f g) :
    LinearMap.range f = LinearMap.ker g :=
  (LinearMap.exact_iff.mp h.exact).symm

/-- Range-kernel characterization of `AlgebraicTopology.IsShortExactLinear`: $(f, g)$ is short exact
if and only if $f$ is injective, $g$ is surjective, and $\mathrm{range}(f) = \ker(g)$. -/
theorem iff_range_eq_ker (f : S →ₗ[R] A) (g : A →ₗ[R] Q) :
    IsShortExactLinear f g ↔
      Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g := by
  rw [isShortExactLinear_iff, LinearMap.exact_iff, eq_comm]

end IsShortExactLinear

end ShortExactLinear

section ShortExactLinearDual

variable {K S A Q : Type*} [Field K] [AddCommGroup S] [Module K S]
  [AddCommGroup A] [Module K A] [AddCommGroup Q] [Module K Q]

/-- Over any field $K$, linear duality reverses and preserves short exact sequences: if
$0 \to S \xrightarrow{\iota} A \xrightarrow{\pi} Q \to 0$ satisfies `IsShortExactLinear`, then
$0 \to Q^* \xrightarrow{\pi^*} A^* \xrightarrow{\iota^*} S^* \to 0$ also satisfies
`IsShortExactLinear`. -/
theorem IsShortExactLinear.dual_transpose {ι : S →ₗ[K] A} {π : A →ₗ[K] Q}
    (h : IsShortExactLinear ι π) :
    IsShortExactLinear π.dualMap ι.dualMap :=
  (IsShortExactLinear.iff_range_eq_ker _ _).mpr
    ⟨LinearMap.dualMap_injective_of_surjective h.surjective,
      LinearMap.dualMap_surjective_of_injective h.injective, by
        rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
          LinearMap.ker_dualMap_eq_dualAnnihilator_range, h.range_eq_ker]⟩

/-- Non-vacuity witness for `AlgebraicTopology.IsShortExactLinear` realized by `LinearMap.inl` and
`LinearMap.snd` over `ZMod 2`. -/
theorem exists_isShortExactLinear :
    ∃ (ι : ZMod 2 →ₗ[ZMod 2] ZMod 2 × ZMod 2) (π : ZMod 2 × ZMod 2 →ₗ[ZMod 2] ZMod 2),
      IsShortExactLinear ι π :=
  ⟨LinearMap.inl (ZMod 2) (ZMod 2) (ZMod 2), LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2),
    (IsShortExactLinear.iff_range_eq_ker _ _).mpr
      ⟨fun _ _ h ↦ congrArg Prod.fst h, Prod.snd_surjective,
        LinearMap.range_inl (ZMod 2) (ZMod 2) (ZMod 2)⟩⟩

/-- Non-tautology witness for `AlgebraicTopology.IsShortExactLinear` realized by the zero maps on
`ZMod 2`. -/
theorem exists_not_isShortExactLinear :
    ∃ (ι : ZMod 2 →ₗ[ZMod 2] ZMod 2 × ZMod 2) (π : ZMod 2 × ZMod 2 →ₗ[ZMod 2] ZMod 2),
      ¬ IsShortExactLinear ι π :=
  ⟨0, 0, fun h ↦ zero_ne_one (h.injective (by simp) : (0 : ZMod 2) = 1)⟩

end ShortExactLinearDual

/-! ### Part 2: Mod-2 Adem Evaluation and Zero Steenrod Square Witness -/

section SteenrodSquareAlgebra

universe u

/-- At $(a, b, j) = (1, 1, 0)$, the mod-$2$ Adem coefficient `AlgebraicTopology.ademCoeff`
vanishes. -/
@[simp]
theorem ademCoeff_one_one_zero : ademCoeff 1 1 0 = 0 := by
  decide

/-- Identically zero `SteenrodSquares` family on $A$, serving as a non-tautology witness for
`AlgebraicTopology.IsSteenrodAlgebra`. -/
@[instance_reducible]
def zeroSteenrodSquares (A : ℕ → Type u) [∀ n, AddCommMonoid (A n)] :
    SteenrodSquares A where
  sq _ _ := 0

attribute [local instance] zeroSteenrodSquares in
/-- Evaluation of the zero Steenrod square operations `AlgebraicTopology.zeroSteenrodSquares`. -/
@[simp, grind =]
lemma zeroSteenrodSquares_sq {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)] (i n : ℕ) :
    SteenrodSquares.sq (A := A) i n = 0 :=
  rfl

attribute [local instance] zeroSteenrodSquares in
/-- Non-tautology witness: on any graded multiplicative family $A$ with nontrivial degree-$0$
component, `AlgebraicTopology.zeroSteenrodSquares` violates
`AlgebraicTopology.IsSteenrodAlgebra`. -/
theorem not_isSteenrodAlgebra_zero (A : ℕ → Type u) [∀ n, AddCommMonoid (A n)]
    [GradedMonoid.GMul A] [Nontrivial (A 0)] :
    ¬ IsSteenrodAlgebra A := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : A 0)
  have h0 := h.sq_zero 0 x
  rw [zeroSteenrodSquares_sq, AddMonoidHom.zero_apply] at h0
  exact hx h0.symm

end SteenrodSquareAlgebra

/-! ### Part 3: Cartan–Serre Admissible Multi-Indices, Excess, and Stabilization -/

section AdmissibleMultiIndices

/-- The total degree $|I| = \sum_{j=1}^r i_j$ of a multi-index $I \in \mathrm{List}\,\mathbb{N}$. -/
def multiIndexDegree (I : List ℕ) : ℕ :=
  I.sum

/-- Definitional unfolding of `AlgebraicTopology.multiIndexDegree`. -/
lemma multiIndexDegree_def (I : List ℕ) : multiIndexDegree I = I.sum :=
  rfl

/-- The total degree of the empty multi-index `[]` is $0$. -/
@[simp, grind =]
lemma multiIndexDegree_nil : multiIndexDegree [] = 0 :=
  rfl

/-- Cons recursion for `AlgebraicTopology.multiIndexDegree`: $|i :: I| = i + |I|$. -/
@[simp, grind =]
lemma multiIndexDegree_cons (i : ℕ) (I : List ℕ) :
    multiIndexDegree (i :: I) = i + multiIndexDegree I :=
  List.sum_cons

/-- Additivity of `AlgebraicTopology.multiIndexDegree` under list concatenation. -/
@[simp, grind =]
theorem multiIndexDegree_append (I J : List ℕ) :
    multiIndexDegree (I ++ J) = multiIndexDegree I + multiIndexDegree J := by
  simp only [multiIndexDegree_def, List.sum_append]

/-- Adjacent entries $(a, b) \in \mathbb{N}^2$ form a $p$-admissible step if $p \cdot b \le a$. -/
def IsAdmissibleStep (p a b : ℕ) : Prop :=
  p * b ≤ a

/-- Definitional unfolding of `AlgebraicTopology.IsAdmissibleStep`. -/
@[simp, grind =]
lemma isAdmissibleStep_iff (p a b : ℕ) : IsAdmissibleStep p a b ↔ p * b ≤ a :=
  Iff.rfl

/-- `AlgebraicTopology.IsAdmissibleStep` is decidable for all $p, a, b \in \mathbb{N}$. -/
instance instDecidableIsAdmissibleStep (p a b : ℕ) : Decidable (IsAdmissibleStep p a b) :=
  inferInstanceAs (Decidable (p * b ≤ a))

/-- For every $p \in \mathbb{N}$, the pair $(p, 1)$ is a $p$-admissible step. -/
theorem exists_isAdmissibleStep (p : ℕ) : ∃ a b : ℕ, IsAdmissibleStep p a b :=
  ⟨p, 1, (Nat.mul_one p).le⟩

/-- For every $p \ge 1$, the pair $(0, 1)$ is not a $p$-admissible step. -/
theorem exists_not_isAdmissibleStep {p : ℕ} (hp : 1 ≤ p) :
    ∃ a b : ℕ, ¬ IsAdmissibleStep p a b :=
  ⟨0, 1, by rw [isAdmissibleStep_iff]; omega⟩

/-- An entry $a \in \mathbb{N}$ satisfies the mod-$2(p - 1)$ parity condition at parameter $p$ if
$a \bmod 2(p - 1) \in \{0, 1\}$. -/
def IsAdmissibleMod (p a : ℕ) : Prop :=
  a % (2 * (p - 1)) = 0 ∨ a % (2 * (p - 1)) = 1

/-- Definitional unfolding of `AlgebraicTopology.IsAdmissibleMod`. -/
@[grind =]
lemma isAdmissibleMod_iff (p a : ℕ) :
    IsAdmissibleMod p a ↔ a % (2 * (p - 1)) = 0 ∨ a % (2 * (p - 1)) = 1 :=
  Iff.rfl

/-- `AlgebraicTopology.IsAdmissibleMod` is decidable for all $p, a \in \mathbb{N}$. -/
instance instDecidableIsAdmissibleMod (p a : ℕ) : Decidable (IsAdmissibleMod p a) :=
  inferInstanceAs (Decidable (a % (2 * (p - 1)) = 0 ∨ a % (2 * (p - 1)) = 1))

/-- At $p = 2$, $2(p - 1) = 2$, so every $a \in \mathbb{N}$ satisfies `IsAdmissibleMod 2 a`. -/
theorem isAdmissibleMod_two (a : ℕ) : IsAdmissibleMod 2 a := by
  rw [isAdmissibleMod_iff]
  omega

/-- For every $p \in \mathbb{N}$, the entry $1$ satisfies `IsAdmissibleMod p 1`. -/
theorem isAdmissibleMod_one (p : ℕ) : IsAdmissibleMod p 1 := by
  rw [isAdmissibleMod_iff]
  rcases le_or_gt (2 * (p - 1)) 1 with hle | hlt
  · simp [(by omega : 2 * (p - 1) = 0)]
  · exact Or.inr (Nat.mod_eq_of_lt hlt)

/-- Non-vacuity witness for `AlgebraicTopology.IsAdmissibleMod`. -/
theorem exists_isAdmissibleMod (p : ℕ) : ∃ a : ℕ, IsAdmissibleMod p a :=
  ⟨1, isAdmissibleMod_one p⟩

/-- For every $p \ge 3$, there exists $a \in \mathbb{N}$ violating `IsAdmissibleMod p`. -/
theorem exists_not_isAdmissibleMod {p : ℕ} (hp : 3 ≤ p) : ∃ a : ℕ, ¬ IsAdmissibleMod p a :=
  ⟨2, by rw [isAdmissibleMod_iff, Nat.mod_eq_of_lt (by omega : 2 < 2 * (p - 1))]; omega⟩

/-- A multi-index $I \in \mathrm{List}\,\mathbb{N}$ is Cartan–Serre $p$-admissible if all entries
are strictly positive, adjacent entries satisfy `IsAdmissibleStep p`, and all entries satisfy
`IsAdmissibleMod p`. -/
def IsAdmissibleMultiIndex (p : ℕ) (I : List ℕ) : Prop :=
  (∀ i ∈ I, 0 < i) ∧ I.IsChain (IsAdmissibleStep p) ∧ ∀ i ∈ I, IsAdmissibleMod p i

/-- Definitional unfolding of `AlgebraicTopology.IsAdmissibleMultiIndex`. -/
@[grind =]
lemma isAdmissibleMultiIndex_iff (p : ℕ) (I : List ℕ) :
    IsAdmissibleMultiIndex p I ↔
      (∀ i ∈ I, 0 < i) ∧ I.IsChain (IsAdmissibleStep p) ∧
        ∀ i ∈ I, IsAdmissibleMod p i :=
  Iff.rfl

/-- `AlgebraicTopology.IsAdmissibleMultiIndex` is decidable for all $p$ and $I$. -/
instance instDecidableIsAdmissibleMultiIndex (p : ℕ) (I : List ℕ) :
    Decidable (IsAdmissibleMultiIndex p I) :=
  inferInstanceAs
    (Decidable ((∀ i ∈ I, 0 < i) ∧ I.IsChain (IsAdmissibleStep p) ∧
      ∀ i ∈ I, IsAdmissibleMod p i))

/-- The empty multi-index `[]` is $p$-admissible for every $p \in \mathbb{N}$. -/
theorem isAdmissibleMultiIndex_nil (p : ℕ) : IsAdmissibleMultiIndex p [] := by
  simp [isAdmissibleMultiIndex_iff]

/-- A singleton multi-index `[i]` is $p$-admissible if and only if $0 < i$ and `IsAdmissibleMod p i`
holds. -/
@[grind =]
theorem isAdmissibleMultiIndex_singleton_iff (p i : ℕ) :
    IsAdmissibleMultiIndex p [i] ↔ 0 < i ∧ IsAdmissibleMod p i := by
  simp [isAdmissibleMultiIndex_iff]

/-- The singleton `[1]` is $p$-admissible for every $p \in \mathbb{N}$. -/
theorem isAdmissibleMultiIndex_singleton_one (p : ℕ) : IsAdmissibleMultiIndex p [1] :=
  (isAdmissibleMultiIndex_singleton_iff p 1).mpr ⟨Nat.one_pos, isAdmissibleMod_one p⟩

/-- A multi-index `i₁ :: i₂ :: I` of length at least $2$ is $p$-admissible if and only if
$0 < i_1$, `IsAdmissibleMod p i₁`, `IsAdmissibleStep p i₁ i₂`, and `i₂ :: I` is
$p$-admissible. -/
@[grind =]
theorem isAdmissibleMultiIndex_cons_cons_iff (p i₁ i₂ : ℕ) (I : List ℕ) :
    IsAdmissibleMultiIndex p (i₁ :: i₂ :: I) ↔
      0 < i₁ ∧ IsAdmissibleMod p i₁ ∧ IsAdmissibleStep p i₁ i₂ ∧
        IsAdmissibleMultiIndex p (i₂ :: I) := by
  simp only [isAdmissibleMultiIndex_iff, List.mem_cons, forall_eq_or_imp, List.isChain_cons_cons]
  tauto

/-- Non-vacuity witness for `AlgebraicTopology.IsAdmissibleMultiIndex`. -/
theorem exists_isAdmissibleMultiIndex (p : ℕ) : ∃ I : List ℕ, IsAdmissibleMultiIndex p I :=
  ⟨[1], isAdmissibleMultiIndex_singleton_one p⟩

/-- Non-tautology witness for `AlgebraicTopology.IsAdmissibleMultiIndex`. -/
theorem exists_not_isAdmissibleMultiIndex (p : ℕ) :
    ∃ I : List ℕ, ¬ IsAdmissibleMultiIndex p I :=
  ⟨[0], by simp [isAdmissibleMultiIndex_iff]⟩

/-- Integer excess $e_p(I) \in \mathbb{Z}$, defined by $e_p([]) = 0$ and
$e_p(i_1 :: I') = p i_1 - (p - 1)|i_1 :: I'|$. -/
def multiIndexExcess (p : ℕ) : List ℕ → ℤ
  | [] => 0
  | i₁ :: I' =>
    (p : ℤ) * (i₁ : ℤ) - ((p - 1 : ℕ) : ℤ) * (multiIndexDegree (i₁ :: I') : ℤ)

/-- The integer excess of the empty multi-index `[]` is $0$. -/
@[simp, grind =]
lemma multiIndexExcess_nil (p : ℕ) : multiIndexExcess p [] = 0 :=
  rfl

/-- Cons evaluation of `AlgebraicTopology.multiIndexExcess`. -/
@[simp, grind =]
lemma multiIndexExcess_cons (p i₁ : ℕ) (I' : List ℕ) :
    multiIndexExcess p (i₁ :: I') =
      (p : ℤ) * (i₁ : ℤ) - ((p - 1 : ℕ) : ℤ) * (multiIndexDegree (i₁ :: I') : ℤ) :=
  rfl

/-- Natural excess $e_p^{\mathbb{N}}(I) \in \mathbb{N}$ of a multi-index $I$. -/
def natExcess (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | i₁ :: I' => p * i₁ - (p - 1) * multiIndexDegree (i₁ :: I')

/-- The natural excess of the empty multi-index `[]` is $0$. -/
@[simp, grind =]
lemma natExcess_nil (p : ℕ) : natExcess p [] = 0 :=
  rfl

/-- Cons evaluation of `AlgebraicTopology.natExcess`. -/
@[simp, grind =]
lemma natExcess_cons (p i₁ : ℕ) (I' : List ℕ) :
    natExcess p (i₁ :: I') = p * i₁ - (p - 1) * multiIndexDegree (i₁ :: I') :=
  rfl

/-- Tail excess identity $e_p(i_1 :: I') = i_1 - (p - 1)|I'|$ for $p \ge 1$. -/
theorem multiIndexExcess_cons_of_one_le {p : ℕ} (hp : 1 ≤ p) (i₁ : ℕ) (I' : List ℕ) :
    multiIndexExcess p (i₁ :: I') =
      (i₁ : ℤ) - ((p - 1 : ℕ) : ℤ) * (multiIndexDegree I' : ℤ) := by
  rw [multiIndexExcess_cons, multiIndexDegree_cons, Int.ofNat_sub hp]
  push_cast
  ring

/-- Singleton excess identity $e_p([i_1]) = i_1$ for $p \ge 1$. -/
theorem multiIndexExcess_singleton_of_one_le {p : ℕ} (hp : 1 ≤ p) (i₁ : ℕ) :
    multiIndexExcess p [i₁] = i₁ := by
  rw [multiIndexExcess_cons_of_one_le hp]
  simp

/-- Step recursion $e_p(i_1 :: i_2 :: I') = (i_1 - p i_2) + e_p(i_2 :: I')$ for $p \ge 1$. -/
theorem multiIndexExcess_cons_cons {p : ℕ} (hp : 1 ≤ p) (i₁ i₂ : ℕ) (I' : List ℕ) :
    multiIndexExcess p (i₁ :: i₂ :: I') =
      ((i₁ : ℤ) - (p : ℤ) * (i₂ : ℤ)) + multiIndexExcess p (i₂ :: I') := by
  rw [multiIndexExcess_cons_of_one_le hp i₁ (i₂ :: I'),
    multiIndexExcess_cons_of_one_le hp i₂ I', multiIndexDegree_cons, Int.ofNat_sub hp]
  push_cast
  ring

/-- Any multi-index $I$ whose adjacent entries form a chain under `IsAdmissibleStep p` has
non-negative integer excess $e_p(I) \ge 0$. -/
theorem multiIndexExcess_nonneg_of_isChain (p : ℕ) {I : List ℕ}
    (hchain : I.IsChain (IsAdmissibleStep p)) : 0 ≤ multiIndexExcess p I := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · cases I <;> simp
  · induction I with
    | nil => simp
    | cons i₁ I' ih =>
      rcases I' with _ | ⟨i₂, I''⟩
      · rw [multiIndexExcess_singleton_of_one_le hp]
        exact Int.natCast_nonneg i₁
      · rw [multiIndexExcess_cons_cons hp]
        have hstep : (p : ℤ) * (i₂ : ℤ) ≤ (i₁ : ℤ) := by
          exact_mod_cast (List.isChain_cons_cons.mp hchain).1
        have htail := ih (List.IsChain.tail hchain)
        omega

/-- Every $p$-admissible multi-index $I$ has non-negative integer excess $e_p(I) \ge 0$. -/
theorem IsAdmissibleMultiIndex.multiIndexExcess_nonneg {p : ℕ} {I : List ℕ}
    (hI : IsAdmissibleMultiIndex p I) : 0 ≤ multiIndexExcess p I :=
  multiIndexExcess_nonneg_of_isChain p hI.2.1

/-- Whenever `I.IsChain (IsAdmissibleStep p)` holds, casting `natExcess p I` to $\mathbb{Z}$
recovers `multiIndexExcess p I`. -/
theorem coe_natExcess_of_isChain (p : ℕ) {I : List ℕ}
    (hchain : I.IsChain (IsAdmissibleStep p)) :
    (natExcess p I : ℤ) = multiIndexExcess p I := by
  have hnonneg : 0 ≤ multiIndexExcess p I := multiIndexExcess_nonneg_of_isChain p hchain
  rcases I with _ | ⟨i₁, I'⟩
  · rfl
  · simp only [natExcess_cons, multiIndexExcess_cons] at hnonneg ⊢
    omega

/-- For any $p$-admissible multi-index $I$, `(natExcess p I : ℤ) = multiIndexExcess p I`. -/
theorem IsAdmissibleMultiIndex.coe_natExcess {p : ℕ} {I : List ℕ}
    (hI : IsAdmissibleMultiIndex p I) : (natExcess p I : ℤ) = multiIndexExcess p I :=
  coe_natExcess_of_isChain p hI.2.1

/-- At $p = 2$, the integer excess of `[i₁]` is $i_1$. -/
theorem multiIndexExcess_two_singleton (i₁ : ℕ) : multiIndexExcess 2 [i₁] = (i₁ : ℤ) :=
  multiIndexExcess_singleton_of_one_le (by decide) i₁

/-- At $p = 2$, the integer excess of `[i₁, i₂]` is $i_1 - i_2$. -/
theorem multiIndexExcess_two_pair (i₁ i₂ : ℕ) :
    multiIndexExcess 2 [i₁, i₂] = (i₁ : ℤ) - (i₂ : ℤ) := by
  rw [multiIndexExcess_cons_of_one_le (by decide)]
  simp

/-- At $p = 2$, the integer excess of `[i₁, i₂, i₃]` is $i_1 - i_2 - i_3$. -/
theorem multiIndexExcess_two_triple (i₁ i₂ i₃ : ℕ) :
    multiIndexExcess 2 [i₁, i₂, i₃] = (i₁ : ℤ) - (i₂ : ℤ) - (i₃ : ℤ) := by
  rw [multiIndexExcess_cons_of_one_le (by decide)]
  simp only [multiIndexDegree_cons, multiIndexDegree_nil, add_zero, Nat.reduceSub, Nat.cast_one,
    one_mul, Nat.cast_add]
  ring

/-- At $p = 2$, $e_2([i_1, i_2, i_3]) = (i_1 - 2 i_2) + (i_2 - 2 i_3) + i_3$. -/
theorem multiIndexExcess_two_triple_eq_sum_steps (i₁ i₂ i₃ : ℕ) :
    multiIndexExcess 2 [i₁, i₂, i₃] =
      ((i₁ : ℤ) - 2 * (i₂ : ℤ)) + ((i₂ : ℤ) - 2 * (i₃ : ℤ)) + (i₃ : ℤ) := by
  rw [multiIndexExcess_two_triple]
  ring

/-- The Bockstein remainder $\varepsilon_p(i) = i \bmod 2(p - 1)$ at parameter
$p \in \mathbb{N}$. -/
def bocksteinEpsilon (p i : ℕ) : ℕ :=
  i % (2 * (p - 1))

/-- Evaluation of `AlgebraicTopology.bocksteinEpsilon`. -/
@[simp, grind =]
lemma bocksteinEpsilon_apply (p i : ℕ) : bocksteinEpsilon p i = i % (2 * (p - 1)) :=
  rfl

/-- The reduced power index $s_p(i) = (i - \varepsilon_p(i)) / (2(p - 1))$ at parameter
$p \in \mathbb{N}$. -/
def reducedPowerIndex (p i : ℕ) : ℕ :=
  (i - bocksteinEpsilon p i) / (2 * (p - 1))

/-- Evaluation of `AlgebraicTopology.reducedPowerIndex`. -/
@[simp, grind =]
lemma reducedPowerIndex_apply (p i : ℕ) :
    reducedPowerIndex p i = (i - bocksteinEpsilon p i) / (2 * (p - 1)) :=
  rfl

/-- The reduced power index `(i - bocksteinEpsilon p i) / (2 * (p - 1))` coincides with Euclidean
division `i / (2 * (p - 1))`. -/
theorem reducedPowerIndex_eq_div (p i : ℕ) :
    reducedPowerIndex p i = i / (2 * (p - 1)) := by
  rw [reducedPowerIndex_apply, bocksteinEpsilon_apply]
  rcases Nat.eq_zero_or_pos (2 * (p - 1)) with hm | hm
  · simp [hm]
  · have hdiv : i - i % (2 * (p - 1)) = 2 * (p - 1) * (i / (2 * (p - 1))) := by
      have h := Nat.div_add_mod i (2 * (p - 1))
      omega
    rw [hdiv, Nat.mul_div_right _ hm]

/-- Whenever $i$ satisfies `IsAdmissibleMod p i`, its Bockstein remainder is at most $1$. -/
theorem bocksteinEpsilon_le_one_of_isAdmissibleMod {p i : ℕ} (h : IsAdmissibleMod p i) :
    bocksteinEpsilon p i ≤ 1 := by
  rw [isAdmissibleMod_iff] at h
  rw [bocksteinEpsilon_apply]
  rcases h with h0 | h1 <;> omega

/-- Exact single-entry Euclidean decomposition $2(p - 1) s_p(i) + \varepsilon_p(i) = i$. -/
theorem two_mul_pred_mul_reducedPowerIndex_add_bocksteinEpsilon (p i : ℕ) :
    2 * (p - 1) * reducedPowerIndex p i + bocksteinEpsilon p i = i := by
  rw [reducedPowerIndex_eq_div, bocksteinEpsilon_apply, Nat.div_add_mod]

/-- Entrywise reduced power multi-index $[s_p(i_1), \dots, s_p(i_r)]$ associated to $I$. -/
def reducedPowerMultiIndex (p : ℕ) (I : List ℕ) : List ℕ :=
  I.map (reducedPowerIndex p)

/-- The reduced power multi-index of `[]` is `[]`. -/
@[simp, grind =]
lemma reducedPowerMultiIndex_nil (p : ℕ) : reducedPowerMultiIndex p [] = [] :=
  rfl

/-- Cons recursion for `AlgebraicTopology.reducedPowerMultiIndex`. -/
@[simp, grind =]
lemma reducedPowerMultiIndex_cons (p i : ℕ) (I : List ℕ) :
    reducedPowerMultiIndex p (i :: I) = reducedPowerIndex p i :: reducedPowerMultiIndex p I :=
  rfl

/-- Exact multi-index Euclidean degree decomposition:
$2(p - 1)|\bar{I}| + \sum_{i \in I} \varepsilon_p(i) = |I|$ for all $p \in \mathbb{N}$ and
$I \in \mathrm{List}\,\mathbb{N}$. -/
theorem two_mul_pred_mul_degree_reducedPowerMultiIndex_add_sum_bocksteinEpsilon
    (p : ℕ) (I : List ℕ) :
    2 * (p - 1) * multiIndexDegree (reducedPowerMultiIndex p I) +
      (I.map (bocksteinEpsilon p)).sum = multiIndexDegree I := by
  induction I with
  | nil => simp
  | cons i I' ih =>
    rw [reducedPowerMultiIndex_cons, multiIndexDegree_cons, List.map_cons, List.sum_cons,
      multiIndexDegree_cons]
    have hi := two_mul_pred_mul_reducedPowerIndex_add_bocksteinEpsilon p i
    calc
      2 * (p - 1) * (reducedPowerIndex p i + multiIndexDegree (reducedPowerMultiIndex p I')) +
          (bocksteinEpsilon p i + (I'.map (bocksteinEpsilon p)).sum) =
        (2 * (p - 1) * reducedPowerIndex p i + bocksteinEpsilon p i) +
          (2 * (p - 1) * multiIndexDegree (reducedPowerMultiIndex p I') +
            (I'.map (bocksteinEpsilon p)).sum) := by ring
      _ = i + multiIndexDegree I' := by rw [hi, ih]

/-- Concrete $p = 3$ witness: `[12, 4]` is $3$-admissible. -/
theorem isAdmissibleMultiIndex_three_twelve_four : IsAdmissibleMultiIndex 3 [12, 4] := by
  decide

/-- Concrete $p = 3$ negative witness: `[2]` fails $3$-admissibility because $2 \bmod 4 = 2$. -/
theorem not_isAdmissibleMultiIndex_three_two : ¬ IsAdmissibleMultiIndex 3 [2] := by
  decide

/-- Unstable integral Cartan–Serre cohomology generator predicate for $K(\mathbb{Z}, q)$ at
parameter $p$: $I$ is $p$-admissible, $e_p(I) < (p - 1) q$, and `I.getLast? ≠ some 1`. -/
def IsCartanSerreIntegralGenerator (p q : ℕ) (I : List ℕ) : Prop :=
  IsAdmissibleMultiIndex p I ∧
    multiIndexExcess p I < ((p - 1 : ℕ) : ℤ) * (q : ℤ) ∧ I.getLast? ≠ some 1

/-- Definitional unfolding of `AlgebraicTopology.IsCartanSerreIntegralGenerator`. -/
@[grind =]
lemma isCartanSerreIntegralGenerator_iff (p q : ℕ) (I : List ℕ) :
    IsCartanSerreIntegralGenerator p q I ↔
      IsAdmissibleMultiIndex p I ∧
        multiIndexExcess p I < ((p - 1 : ℕ) : ℤ) * (q : ℤ) ∧ I.getLast? ≠ some 1 :=
  Iff.rfl

/-- `AlgebraicTopology.IsCartanSerreIntegralGenerator` is decidable. -/
instance instDecidableIsCartanSerreIntegralGenerator (p q : ℕ) (I : List ℕ) :
    Decidable (IsCartanSerreIntegralGenerator p q I) :=
  inferInstanceAs (Decidable (IsAdmissibleMultiIndex p I ∧
    multiIndexExcess p I < ((p - 1 : ℕ) : ℤ) * (q : ℤ) ∧ I.getLast? ≠ some 1))

/-- Unstable mod-$p^m$ Cartan–Serre cohomology generator predicate for
$K(\mathbb{Z}/p^m\mathbb{Z}, q)$ at parameter $p$: $I$ is $p$-admissible and
$e_p(I) < (p - 1) q$. -/
def IsCartanSerreModGenerator (p q : ℕ) (I : List ℕ) : Prop :=
  IsAdmissibleMultiIndex p I ∧ multiIndexExcess p I < ((p - 1 : ℕ) : ℤ) * (q : ℤ)

/-- Definitional unfolding of `AlgebraicTopology.IsCartanSerreModGenerator`. -/
@[grind =]
lemma isCartanSerreModGenerator_iff (p q : ℕ) (I : List ℕ) :
    IsCartanSerreModGenerator p q I ↔
      IsAdmissibleMultiIndex p I ∧ multiIndexExcess p I < ((p - 1 : ℕ) : ℤ) * (q : ℤ) :=
  Iff.rfl

/-- `AlgebraicTopology.IsCartanSerreModGenerator` is decidable. -/
instance instDecidableIsCartanSerreModGenerator (p q : ℕ) (I : List ℕ) :
    Decidable (IsCartanSerreModGenerator p q I) :=
  inferInstanceAs
    (Decidable
      (IsAdmissibleMultiIndex p I ∧ multiIndexExcess p I < ((p - 1 : ℕ) : ℤ) * (q : ℤ)))

/-- Stable integral Cartan–Serre generator predicate at parameter $p$: $I$ is $p$-admissible and
`I.getLast? ≠ some 1`. -/
def IsStableCartanSerreIntegralGenerator (p : ℕ) (I : List ℕ) : Prop :=
  IsAdmissibleMultiIndex p I ∧ I.getLast? ≠ some 1

/-- Definitional unfolding of `AlgebraicTopology.IsStableCartanSerreIntegralGenerator`. -/
@[grind =]
lemma isStableCartanSerreIntegralGenerator_iff (p : ℕ) (I : List ℕ) :
    IsStableCartanSerreIntegralGenerator p I ↔
      IsAdmissibleMultiIndex p I ∧ I.getLast? ≠ some 1 :=
  Iff.rfl

/-- `AlgebraicTopology.IsStableCartanSerreIntegralGenerator` is decidable. -/
instance instDecidableIsStableCartanSerreIntegralGenerator (p : ℕ) (I : List ℕ) :
    Decidable (IsStableCartanSerreIntegralGenerator p I) :=
  inferInstanceAs (Decidable (IsAdmissibleMultiIndex p I ∧ I.getLast? ≠ some 1))

/-- Stable mod-$p^m$ Cartan–Serre generator predicate at parameter $p$: $I$ is $p$-admissible. -/
def IsStableCartanSerreModGenerator (p : ℕ) (I : List ℕ) : Prop :=
  IsAdmissibleMultiIndex p I

/-- Definitional unfolding of `AlgebraicTopology.IsStableCartanSerreModGenerator`. -/
@[grind =]
lemma isStableCartanSerreModGenerator_iff (p : ℕ) (I : List ℕ) :
    IsStableCartanSerreModGenerator p I ↔ IsAdmissibleMultiIndex p I :=
  Iff.rfl

/-- `AlgebraicTopology.IsStableCartanSerreModGenerator` is decidable. -/
instance instDecidableIsStableCartanSerreModGenerator (p : ℕ) (I : List ℕ) :
    Decidable (IsStableCartanSerreModGenerator p I) :=
  inferInstanceAs (Decidable (IsAdmissibleMultiIndex p I))

/-- For $p \ge 2$, every stable mod-$p^m$ Cartan–Serre generator $I$ becomes an unstable generator
in every degree $q > e_p^{\mathbb{N}}(I)$. -/
theorem isCartanSerreModGenerator_of_isStable {p q : ℕ} {I : List ℕ} (hp : 2 ≤ p)
    (hI : IsStableCartanSerreModGenerator p I) (hq : natExcess p I < q) :
    IsCartanSerreModGenerator p q I := by
  refine ⟨hI, ?_⟩
  rw [← hI.coe_natExcess]
  have hlt := Int.ofNat_lt.mpr hq
  have hmul :=
    Int.mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (p - 1 : ℕ)) (Int.natCast_nonneg q)
  omega

/-- For $p \ge 2$, every stable integral Cartan–Serre generator $I$ becomes an unstable integral
generator in every degree $q > e_p^{\mathbb{N}}(I)$. -/
theorem isCartanSerreIntegralGenerator_of_isStable {p q : ℕ} {I : List ℕ} (hp : 2 ≤ p)
    (hI : IsStableCartanSerreIntegralGenerator p I) (hq : natExcess p I < q) :
    IsCartanSerreIntegralGenerator p q I :=
  ⟨hI.1, (isCartanSerreModGenerator_of_isStable hp hI.1 hq).2, hI.2⟩

/-- High-degree stabilization for integral Cartan–Serre generators ($p \ge 2$): $I$ is eventually
an unstable integral generator in degree $q$ if and only if $I$ is a stable integral generator. -/
theorem eventually_isCartanSerreIntegralGenerator_iff {p : ℕ} (hp : 2 ≤ p) (I : List ℕ) :
    (∃ Q : ℕ, ∀ q ≥ Q, IsCartanSerreIntegralGenerator p q I) ↔
      IsStableCartanSerreIntegralGenerator p I :=
  ⟨fun ⟨Q, hQ⟩ ↦ ⟨(hQ Q (le_refl Q)).1, (hQ Q (le_refl Q)).2.2⟩,
   fun hI ↦ ⟨natExcess p I + 1, fun _ hq ↦
     isCartanSerreIntegralGenerator_of_isStable hp hI (by omega)⟩⟩

/-- High-degree stabilization for mod-$p^m$ Cartan–Serre generators ($p \ge 2$): $I$ is eventually
an unstable mod-$p^m$ generator in degree $q$ if and only if $I$ is a stable mod-$p^m$ generator. -/
theorem eventually_isCartanSerreModGenerator_iff {p : ℕ} (hp : 2 ≤ p) (I : List ℕ) :
    (∃ Q : ℕ, ∀ q ≥ Q, IsCartanSerreModGenerator p q I) ↔
      IsStableCartanSerreModGenerator p I :=
  ⟨fun ⟨Q, hQ⟩ ↦ (hQ Q (le_refl Q)).1,
   fun hI ↦ ⟨natExcess p I + 1, fun _ hq ↦
     isCartanSerreModGenerator_of_isStable hp hI (by omega)⟩⟩

/-- Suspension monotonicity for mod-$p^m$ Cartan–Serre generators: if $q_1 \le q_2$, every
unstable mod-$p^m$ generator in degree $q_1$ remains an unstable generator in degree $q_2$. -/
theorem isCartanSerreModGenerator_mono {p q₁ q₂ : ℕ} {I : List ℕ} (hq : q₁ ≤ q₂)
    (h : IsCartanSerreModGenerator p q₁ I) : IsCartanSerreModGenerator p q₂ I :=
  ⟨h.1, lt_of_lt_of_le h.2
    (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hq) (Int.natCast_nonneg (p - 1)))⟩

/-- Suspension monotonicity for integral Cartan–Serre generators: if $q_1 \le q_2$, every unstable
integral generator in degree $q_1$ remains an unstable generator in degree $q_2$. -/
theorem isCartanSerreIntegralGenerator_mono {p q₁ q₂ : ℕ} {I : List ℕ} (hq : q₁ ≤ q₂)
    (h : IsCartanSerreIntegralGenerator p q₁ I) : IsCartanSerreIntegralGenerator p q₂ I :=
  ⟨h.1, (isCartanSerreModGenerator_mono hq ⟨h.1, h.2.1⟩).2, h.2.2⟩

/-- Degree-zero vanishing: no multi-index $I$ is an unstable mod-$p^m$ Cartan–Serre generator in
degree $q = 0$. -/
theorem not_isCartanSerreModGenerator_zero (p : ℕ) (I : List ℕ) :
    ¬ IsCartanSerreModGenerator p 0 I := by
  rintro ⟨hI, hlt⟩
  have hnonneg := hI.multiIndexExcess_nonneg
  omega

/-- Degree-zero vanishing: no multi-index $I$ is an unstable integral Cartan–Serre generator in
degree $q = 0$. -/
theorem not_isCartanSerreIntegralGenerator_zero (p : ℕ) (I : List ℕ) :
    ¬ IsCartanSerreIntegralGenerator p 0 I :=
  fun h ↦ not_isCartanSerreModGenerator_zero p I ⟨h.1, h.2.1⟩

/-- Concrete $p = 3$ positive witness: `[4]` is an unstable integral Cartan–Serre generator at
$q = 3$. -/
theorem isCartanSerreIntegralGenerator_three_three_four :
    IsCartanSerreIntegralGenerator 3 3 [4] := by
  decide

/-- Concrete $p = 3$ negative witness: `[1]` is not an unstable integral Cartan–Serre generator at
$q = 2$. -/
theorem not_isCartanSerreIntegralGenerator_three_two_one :
    ¬ IsCartanSerreIntegralGenerator 3 2 [1] := by
  decide

/-- Concrete $p = 3$ positive witness: `[1]` is an unstable mod-$3^m$ Cartan–Serre generator at
$q = 2$. -/
theorem isCartanSerreModGenerator_three_two_one :
    IsCartanSerreModGenerator 3 2 [1] := by
  decide

/-- Concrete $p = 3$ negative witness: `[4]` is not an unstable mod-$3^m$ Cartan–Serre generator
at $q = 1$. -/
theorem not_isCartanSerreModGenerator_three_one_four :
    ¬ IsCartanSerreModGenerator 3 1 [4] := by
  decide

/-- Concrete $p = 3$ positive witness: `[4]` is a stable integral Cartan–Serre generator. -/
theorem isStableCartanSerreIntegralGenerator_three_four :
    IsStableCartanSerreIntegralGenerator 3 [4] := by
  decide

/-- Concrete $p = 3$ negative witness: `[1]` is not a stable integral Cartan–Serre generator. -/
theorem not_isStableCartanSerreIntegralGenerator_three_one :
    ¬ IsStableCartanSerreIntegralGenerator 3 [1] := by
  decide

/-- Concrete $p = 3$ positive witness: `[1]` is a stable mod-$3^m$ Cartan–Serre generator. -/
theorem isStableCartanSerreModGenerator_three_one :
    IsStableCartanSerreModGenerator 3 [1] := by
  decide

/-- Concrete $p = 3$ negative witness: `[2]` is not a stable mod-$3^m$ Cartan–Serre generator. -/
theorem not_isStableCartanSerreModGenerator_three_two :
    ¬ IsStableCartanSerreModGenerator 3 [2] := by
  decide

end AdmissibleMultiIndices

/-! ### Part 4: Steenrod Reduced Power Operations and Algebras -/

section ReducedPowerAlgebras

universe u

/-- Steenrod reduced power operations $\mathcal{P}^k_n : A_n \to+ A_{n + 2k(p-1)}$ and Bockstein
homomorphisms $d_{1,n} : A_n \to+ A_{n+1}$ at parameter $p \in \mathbb{N}$ on an
$\mathbb{N}$-graded family of additive commutative monoids $A = (A_n)_{n \in \mathbb{N}}$. -/
class ReducedPowerOps (p : ℕ) (A : ℕ → Type u) [∀ n, AddCommMonoid (A n)] where
  /-- The $k$-th Steenrod reduced power $\mathcal{P}^k_n : A_n \to+ A_{n + 2k(p-1)}$ in degree
  $n$. -/
  reducedPower (k n : ℕ) : A n →+ A (n + 2 * k * (p - 1))
  /-- The Bockstein homomorphism $d_{1,n} : A_n \to+ A_{n+1}$ in degree $n$. -/
  bockstein (n : ℕ) : A n →+ A (n + 1)

export ReducedPowerOps (reducedPower bockstein)

/-- Degree identity $(n + n r) + n = n + n(r + 1)$ for iterated graded cup powers. -/
theorem cupPowDegree_eq (n r : ℕ) : (n + n * r) + n = n + n * (r + 1) := by
  ring

/-- Iterated graded cup power $x^{[r+1]} \in A_{n + n r}$ of $x \in A_n$ with respect to
`DirectSum.gMulHom` on a graded non-unital semiring $A$. -/
def gCupPow {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [DirectSum.GNonUnitalNonAssocSemiring A] (n : ℕ) (x : A n) : (r : ℕ) → A (n + n * r)
  | 0 => x
  | r + 1 => cupPowDegree_eq n r ▸ DirectSum.gMulHom A (gCupPow n x r) x

/-- Definitional unfolding of `AlgebraicTopology.gCupPow`. -/
lemma gCupPow_def {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [DirectSum.GNonUnitalNonAssocSemiring A] (n : ℕ) (x : A n) (r : ℕ) :
    gCupPow n x r = match r with
      | 0 => x
      | r' + 1 => cupPowDegree_eq n r' ▸ DirectSum.gMulHom A (gCupPow n x r') x := by
  cases r <;> rfl

/-- Base evaluation of `AlgebraicTopology.gCupPow` at $r = 0$. -/
@[simp, grind =]
theorem gCupPow_zero {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [DirectSum.GNonUnitalNonAssocSemiring A] (n : ℕ) (x : A n) :
    gCupPow n x 0 = x :=
  rfl

/-- Successor recursion for `AlgebraicTopology.gCupPow`. -/
@[simp, grind =]
theorem gCupPow_succ {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [DirectSum.GNonUnitalNonAssocSemiring A] (n : ℕ) (x : A n) (r : ℕ) :
    gCupPow n x (r + 1) =
      cupPowDegree_eq n r ▸ DirectSum.gMulHom A (gCupPow n x r) x :=
  rfl

/-- Degree identity $(m + 2i(p - 1)) + (n + 2(k - i)(p - 1)) = (m + n) + 2k(p - 1)$ for
$i \le k$. -/
theorem cartanDegree_eq (p m n k i : ℕ) (hi : i ≤ k) :
    (m + 2 * i * (p - 1)) + (n + 2 * (k - i) * (p - 1)) = (m + n) + 2 * k * (p - 1) := by
  have hik : 2 * i + 2 * (k - i) = 2 * k := by omega
  calc (m + 2 * i * (p - 1)) + (n + 2 * (k - i) * (p - 1))
      = (m + n) + (2 * i + 2 * (k - i)) * (p - 1) := by ring
    _ = (m + n) + 2 * k * (p - 1) := by rw [hik]

/-- Guarded Cartan term $\mu(\mathcal{P}^i_m(x), \mathcal{P}^{k-i}_n(y)) \in A_{(m+n)+2k(p-1)}$ on
a graded non-unital semiring $A$ equipped with `ReducedPowerOps p A`, returning $0$ whenever $i > k$
so that clamped natural subtraction $k - i$ is never evaluated out of range. -/
def gCartanTerm (p : ℕ) {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [DirectSum.GNonUnitalNonAssocSemiring A] [ReducedPowerOps p A]
    (m n k i : ℕ) (x : A m) (y : A n) : A ((m + n) + 2 * k * (p - 1)) :=
  if hi : i ≤ k then
    cartanDegree_eq p m n k i hi ▸
      DirectSum.gMulHom A (reducedPower (p := p) i m x) (reducedPower (p := p) (k - i) n y)
  else 0

/-- Definitional unfolding of `AlgebraicTopology.gCartanTerm`. -/
lemma gCartanTerm_def (p : ℕ) {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [DirectSum.GNonUnitalNonAssocSemiring A] [ReducedPowerOps p A]
    (m n k i : ℕ) (x : A m) (y : A n) :
    gCartanTerm p m n k i x y =
      if hi : i ≤ k then
        cartanDegree_eq p m n k i hi ▸
          DirectSum.gMulHom A (reducedPower (p := p) i m x) (reducedPower (p := p) (k - i) n y)
      else 0 :=
  rfl

/-- Evaluation of `AlgebraicTopology.gCartanTerm` in range $i \le k$. -/
@[simp, grind =]
theorem gCartanTerm_of_le (p : ℕ) {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [DirectSum.GNonUnitalNonAssocSemiring A] [ReducedPowerOps p A]
    (m n k i : ℕ) (x : A m) (y : A n) (hi : i ≤ k) :
    gCartanTerm p m n k i x y =
      cartanDegree_eq p m n k i hi ▸
        DirectSum.gMulHom A (reducedPower (p := p) i m x) (reducedPower (p := p) (k - i) n y) := by
  simp [gCartanTerm, hi]

/-- Out-of-range vanishing of `AlgebraicTopology.gCartanTerm` when $k < i$. -/
@[simp, grind =]
theorem gCartanTerm_of_gt (p : ℕ) {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [DirectSum.GNonUnitalNonAssocSemiring A] [ReducedPowerOps p A]
    (m n k i : ℕ) (x : A m) (y : A n) (hi : k < i) :
    gCartanTerm p m n k i x y = 0 := by
  have hnot : ¬ i ≤ k := Nat.not_le.mpr hi
  simp [gCartanTerm, hnot]

/-- Indexed Cartan summand $\mu(\mathcal{P}^i_m(x), \mathcal{P}^{k-i}_n(y))$ for
`i : Fin (k + 1)`. -/
def gCartanSummand (p : ℕ) {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [DirectSum.GNonUnitalNonAssocSemiring A] [ReducedPowerOps p A]
    (m n k : ℕ) (x : A m) (y : A n) (i : Fin (k + 1)) : A ((m + n) + 2 * k * (p - 1)) :=
  gCartanTerm p m n k i.val x y

/-- Definitional unfolding of `AlgebraicTopology.gCartanSummand`. -/
lemma gCartanSummand_def (p : ℕ) {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [DirectSum.GNonUnitalNonAssocSemiring A] [ReducedPowerOps p A]
    (m n k : ℕ) (x : A m) (y : A n) (i : Fin (k + 1)) :
    gCartanSummand p m n k x y i = gCartanTerm p m n k i.val x y :=
  rfl

/-- Evaluation of `AlgebraicTopology.gCartanSummand` at `i : Fin (k + 1)`. -/
@[simp, grind =]
theorem gCartanSummand_apply (p : ℕ) {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [DirectSum.GNonUnitalNonAssocSemiring A] [ReducedPowerOps p A]
    (m n k : ℕ) (x : A m) (y : A n) (i : Fin (k + 1)) :
    gCartanSummand p m n k x y i =
      cartanDegree_eq p m n k i.val (Nat.lt_succ_iff.mp i.isLt) ▸
        DirectSum.gMulHom A
          (reducedPower (p := p) i.val m x)
          (reducedPower (p := p) (k - i.val) n y) :=
  gCartanTerm_of_le p m n k i.val x y (Nat.lt_succ_iff.mp i.isLt)

/-- Summing `AlgebraicTopology.gCartanTerm` over `Finset.range (k + 1)` coincides with summing
`AlgebraicTopology.gCartanSummand` over `Fin (k + 1)`. -/
theorem sum_gCartanTerm_eq_sum_gCartanSummand (p : ℕ) {A : ℕ → Type u}
    [∀ n, AddCommMonoid (A n)] [DirectSum.GNonUnitalNonAssocSemiring A] [ReducedPowerOps p A]
    (m n k : ℕ) (x : A m) (y : A n) :
    ∑ i ∈ Finset.range (k + 1), gCartanTerm p m n k i x y =
      ∑ i : Fin (k + 1), gCartanSummand p m n k x y i := by
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

/-- Degree identity $n + 2 \cdot 0 \cdot (p - 1) = n$ for the zeroth Steenrod reduced power. -/
theorem zeroReducedPowerDegree_eq (p n : ℕ) : n + 2 * 0 * (p - 1) = n := by
  omega

/-- Mixin predicate characterizing a Steenrod reduced power algebra at parameter $p \in \mathbb{N}$
on an $\mathbb{N}$-graded non-unital semiring $A$: degree-$0$ identity, top reduced power equals
$p$-th cup power, unstability, Cartan formula, and $d_1^2 = 0$. -/
class IsReducedPowerAlgebra (p : ℕ) (A : ℕ → Type u) [∀ n, AddCommMonoid (A n)]
    [DirectSum.GNonUnitalNonAssocSemiring A] [ReducedPowerOps p A] : Prop where
  /-- Degree-$0$ normalization: $\mathcal{P}^0_n(x) = x$. -/
  reducedPower_zero : ∀ (n : ℕ) (x : A n),
    zeroReducedPowerDegree_eq p n ▸ reducedPower (p := p) 0 n x = x
  /-- Top reduced power law: $\mathcal{P}^k_{2k}(x) = x^{[p]}$. -/
  reducedPower_two_mul : ∀ (k : ℕ) (x : A (2 * k)),
    reducedPower (p := p) k (2 * k) x = gCupPow (2 * k) x (p - 1)
  /-- Unstability: $\mathcal{P}^k_n(x) = 0$ whenever $n < 2k$. -/
  reducedPower_eq_zero_of_lt : ∀ (n k : ℕ) (x : A n),
    n < 2 * k → reducedPower (p := p) k n x = 0
  /-- Cartan formula for the graded product `DirectSum.gMulHom`. -/
  reducedPower_mul : ∀ (m n k : ℕ) (x : A m) (y : A n),
    reducedPower (p := p) k (m + n) (DirectSum.gMulHom A x y) =
      ∑ i ∈ Finset.range (k + 1), gCartanTerm p m n k i x y
  /-- Differential property $d_1^2 = 0$ of the Bockstein homomorphism. -/
  bockstein_bockstein : ∀ (n : ℕ) (x : A n),
    bockstein (p := p) (n + 1) (bockstein (p := p) n x) = 0

/-- Axiomatic characterization of `AlgebraicTopology.IsReducedPowerAlgebra`. -/
@[grind =]
theorem isReducedPowerAlgebra_iff (p : ℕ) (A : ℕ → Type u) [∀ n, AddCommMonoid (A n)]
    [DirectSum.GNonUnitalNonAssocSemiring A] [ReducedPowerOps p A] :
    IsReducedPowerAlgebra p A ↔
      (∀ (n : ℕ) (x : A n),
        zeroReducedPowerDegree_eq p n ▸ reducedPower (p := p) 0 n x = x) ∧
      (∀ (k : ℕ) (x : A (2 * k)),
        reducedPower (p := p) k (2 * k) x = gCupPow (2 * k) x (p - 1)) ∧
      (∀ (n k : ℕ) (x : A n), n < 2 * k → reducedPower (p := p) k n x = 0) ∧
      (∀ (m n k : ℕ) (x : A m) (y : A n),
        reducedPower (p := p) k (m + n) (DirectSum.gMulHom A x y) =
          ∑ i ∈ Finset.range (k + 1), gCartanTerm p m n k i x y) ∧
      (∀ (n : ℕ) (x : A n), bockstein (p := p) (n + 1) (bockstein (p := p) n x) = 0) :=
  ⟨fun h ↦ ⟨h.reducedPower_zero, h.reducedPower_two_mul, h.reducedPower_eq_zero_of_lt,
      h.reducedPower_mul, h.bockstein_bockstein⟩,
   fun ⟨h0, h2, hlt, hmul, hb⟩ ↦ ⟨h0, h2, hlt, hmul, hb⟩⟩

/-- In any Steenrod reduced power algebra, the Cartan formula holds summed over `Fin (k + 1)`. -/
theorem reducedPower_mul_fin (p : ℕ) {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [DirectSum.GNonUnitalNonAssocSemiring A] [ReducedPowerOps p A] [IsReducedPowerAlgebra p A]
    (m n k : ℕ) (x : A m) (y : A n) :
    reducedPower (p := p) k (m + n) (DirectSum.gMulHom A x y) =
      ∑ i : Fin (k + 1), gCartanSummand p m n k x y i := by
  rw [IsReducedPowerAlgebra.reducedPower_mul, sum_gCartanTerm_eq_sum_gCartanSummand]

/-- In any Steenrod reduced power algebra, every positive reduced power $\mathcal{P}^k$ ($k \ge 1$)
vanishes in cohomological degree $0$. -/
theorem reducedPower_deg_zero_of_pos (p : ℕ) {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [DirectSum.GNonUnitalNonAssocSemiring A] [ReducedPowerOps p A] [IsReducedPowerAlgebra p A]
    {k : ℕ} (hk : 1 ≤ k) (u : A 0) :
    reducedPower (p := p) k 0 u = 0 :=
  IsReducedPowerAlgebra.reducedPower_eq_zero_of_lt 0 k u (by omega)

/-- In any Steenrod reduced power algebra, every positive reduced power $\mathcal{P}^k$ ($k \ge 1$)
vanishes in cohomological degree $1$. -/
theorem reducedPower_deg_one_of_pos (p : ℕ) {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    [DirectSum.GNonUnitalNonAssocSemiring A] [ReducedPowerOps p A] [IsReducedPowerAlgebra p A]
    {k : ℕ} (hk : 1 ≤ k) (v : A 1) :
    reducedPower (p := p) k 1 v = 0 :=
  IsReducedPowerAlgebra.reducedPower_eq_zero_of_lt 1 k v (by omega)

/-- Identically zero `ReducedPowerOps` family on $A$, serving as a non-tautology witness for
`AlgebraicTopology.IsReducedPowerAlgebra`. -/
@[instance_reducible]
def zeroReducedPowerOps (p : ℕ) (A : ℕ → Type u) [∀ n, AddCommMonoid (A n)] :
    ReducedPowerOps p A where
  reducedPower _ _ := 0
  bockstein _ := 0

attribute [local instance] zeroReducedPowerOps in
/-- Evaluation of `reducedPower` for `AlgebraicTopology.zeroReducedPowerOps`. -/
@[simp, grind =]
lemma zeroReducedPowerOps_reducedPower (p : ℕ) {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    (k n : ℕ) :
    reducedPower (p := p) (A := A) k n = 0 :=
  rfl

attribute [local instance] zeroReducedPowerOps in
/-- Evaluation of `bockstein` for `AlgebraicTopology.zeroReducedPowerOps`. -/
@[simp, grind =]
lemma zeroReducedPowerOps_bockstein (p : ℕ) {A : ℕ → Type u} [∀ n, AddCommMonoid (A n)]
    (n : ℕ) :
    bockstein (p := p) (A := A) n = 0 :=
  rfl

attribute [local instance] zeroReducedPowerOps in
/-- Non-tautology witness: on any graded non-unital semiring $A$ with nontrivial degree-$0$
component, `AlgebraicTopology.zeroReducedPowerOps` violates
`AlgebraicTopology.IsReducedPowerAlgebra`. -/
theorem not_isReducedPowerAlgebra_zero (p : ℕ) (A : ℕ → Type u) [∀ n, AddCommMonoid (A n)]
    [DirectSum.GNonUnitalNonAssocSemiring A] [Nontrivial (A 0)] :
    ¬ IsReducedPowerAlgebra p A := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : A 0)
  have h0 := h.reducedPower_zero 0 x
  rw [zeroReducedPowerOps_reducedPower, AddMonoidHom.zero_apply,
    (zeroReducedPowerDegree_eq p 0).rec
      (motive := fun v e ↦ (e ▸ (0 : A _) : A v) = 0) rfl] at h0
  exact hx h0.symm

end ReducedPowerAlgebras

end AlgebraicTopology
