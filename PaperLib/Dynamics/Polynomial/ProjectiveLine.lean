module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Projective Line and Homogeneous Bivariate Polynomial Iterates

This module formalizes the projective line $\mathbb{P}^1(K) = K \sqcup \{\infty\}$ and its
canonical equivalence with the projectivization $\mathbb{P}(K^2)$, the geometric scaling exponent
$\sum_{i=0}^{n-1} d^i$, homogeneous bivariate polynomial composition and iteration $(P_n, Q_n)$ of
degree-$d$ homogeneous pairs $(P, Q)$, preservation of homogeneity, absence of common projective
roots, and total degree $d^n$ under iteration, compatibility of the induced self-maps on
$\mathbb{P}^1(L)$ and $\mathbb{P}(L^2)$ with composition, iteration, and
`P1.equivProjectivization`, and surjectivity over algebraically closed fields.

## Main declarations
- `P1`, `P1.IsFinite`, `P1.map`, `P1.toVec`, `P1.mkHom`, `P1.equivProjectivization`: the
  projective line $\mathbb{P}^1(K) = K \sqcup \{\infty\}$, homogeneous coordinate vectors and
  constructors, and the canonical equivalence $\mathbb{P}^1(K) \simeq \mathbb{P}(K^2)$.
- `Nat.geomSumExp`: the geometric scaling exponent $\sum_{i=0}^{n-1} d^i$.
- `MvPolynomial.mvComp`, `MvPolynomial.homIteratePair`, `MvPolynomial.homIterateP`,
  `MvPolynomial.homIterateQ`: bivariate polynomial substitution $P(A, B)$ and homogeneous iterate
  pairs $(P_n, Q_n)$.
- `MvPolynomial.HasNoCommonProjRoot`, `MvPolynomial.homEvalP1`,
  `MvPolynomial.homEvalProjectivization`, `MvPolynomial.equivProjectivization_homEvalP1`: absence
  of common projective roots, induced self-maps on $\mathbb{P}^1(L)$ and $\mathbb{P}(L^2)$, and
  conjugacy across `P1.equivProjectivization`.
- `MvPolynomial.HasNoCommonProjRoot.homIterate`, `MvPolynomial.homEvalP1_homIterate`,
  `MvPolynomial.surjective_homEvalP1`: preservation of root-disjointness under iteration,
  functoriality of projective evaluation, and surjectivity over algebraically closed fields.

## Source correspondence
- Section
- Definition: `P1`, `P1.instCoeTC`, `P1.instInhabited`,
  `P1.instNontrivial`, `P1.finite_injective`, `P1.finite_inj`, `P1.finite_ne_infty`,
  `P1.infty_ne_finite`, `P1.IsFinite`, `P1.isFinite_finite`, `P1.not_isFinite_infty`,
  `P1.isFinite_iff`, `P1.exists_isFinite`, `P1.exists_not_isFinite`, `P1.map`, `P1.map_finite`,
  `P1.map_infty`, `P1.map_id`, `P1.map_comp`, `P1.map_injective`, `P1.toVec`, `P1.toVec_finite`,
  `P1.toVec_infty`, `P1.toVec_ne_zero`, `P1.mkHom`, `P1.mkHom_def`, `P1.mkHom_of_ne_zero`,
  `P1.mkHom_zero_right`, `P1.mkHom_one`, `P1.mkHom_mul_left`, `P1.mkHom_mul_right`,
  `P1.mkHom_toVec`, `P1.exists_smul_toVec_mkHom`, `P1.equivProjectivization`,
  `P1.equivProjectivization_apply`, `P1.equivProjectivization_symm_apply`,
  `P1.equivProjectivization_symm_mk`
- Definition: `Nat.geomSumExp`, `Nat.geomSumExp_def`,
  `Nat.geomSumExp_zero`, `Nat.geomSumExp_one`, `Nat.geomSumExp_succ`, `Nat.geomSumExp_succ'`,
  `MvPolynomial.mvComp`, `MvPolynomial.mvComp_def`, `MvPolynomial.aeval_mvComp`,
  `MvPolynomial.mvComp_assoc`, `MvPolynomial.map_mvComp`, `MvPolynomial.homIteratePair`,
  `MvPolynomial.homIterateP`, `MvPolynomial.homIterateP_def`, `MvPolynomial.homIterateQ`,
  `MvPolynomial.homIterateQ_def`, `MvPolynomial.homIterateP_one`, `MvPolynomial.homIterateQ_one`,
  `MvPolynomial.homIterateP_succ`, `MvPolynomial.homIterateQ_succ`,
  `MvPolynomial.homIterateP_succ'`, `MvPolynomial.homIterateQ_succ'`,
  `MvPolynomial.HasNoCommonProjRoot`, `MvPolynomial.hasNoCommonProjRoot_def`,
  `MvPolynomial.hasNoCommonProjRoot_iff`, `MvPolynomial.HasNoCommonProjRoot.symm`,
  `MvPolynomial.HasNoCommonProjRoot.aeval_vec_ne_zero`,
  `MvPolynomial.HasNoCommonProjRoot.aeval_toVec_ne_zero`,
  `MvPolynomial.hasNoCommonProjRoot_X_zero_sq_add_X_one_sq`,
  `MvPolynomial.exists_hasNoCommonProjRoot`,
  `MvPolynomial.not_hasNoCommonProjRoot_X_zero_sq_X_zero_mul_X_one`,
  `MvPolynomial.exists_not_hasNoCommonProjRoot`,
  `MvPolynomial.hasNoCommonProjRoot_iff_forall_p1`, `MvPolynomial.homEvalP1`,
  `MvPolynomial.homEvalP1_def`, `MvPolynomial.homEvalProjectivization`,
  `MvPolynomial.homEvalProjectivization_def`, `MvPolynomial.homEvalProjectivization_mk`
- Proposition:
  `MvPolynomial.IsHomogeneous.mvComp`, `MvPolynomial.aeval_scale_of_isHomogeneous`,
  `MvPolynomial.mvComp_C_mul_right`, `MvPolynomial.map_homIterateP`,
  `MvPolynomial.map_homIterateQ`, `MvPolynomial.isHomogeneous_homIterateP`,
  `MvPolynomial.isHomogeneous_homIterateQ`, `MvPolynomial.homIterateP_add`,
  `MvPolynomial.homIterateQ_add`, `MvPolynomial.homIterateP_C_mul`,
  `MvPolynomial.homIterateQ_C_mul`, `MvPolynomial.HasNoCommonProjRoot.homIterate`,
  `MvPolynomial.homIterateP_ne_zero`, `MvPolynomial.homIterateQ_ne_zero`,
  `MvPolynomial.totalDegree_homIterateP`, `MvPolynomial.totalDegree_homIterateQ`,
  `MvPolynomial.homEvalP1_C_mul`, `MvPolynomial.homEvalP1_mvComp`,
  `MvPolynomial.homEvalP1_homIterate`, `MvPolynomial.equivProjectivization_homEvalP1`,
  `MvPolynomial.equivProjectivization_symm_homEvalProjectivization`,
  `MvPolynomial.equivProjectivization_homEvalP1_iterate`,
  `MvPolynomial.surjective_homEvalP1`
-/

@[expose] public section

section ProjectiveLine

open Function

/-- The projective line $\mathbb{P}^1(K)$ over a type $K$, represented as affine points
`P1.finite` of $x \in K$ together with the distinguished point at infinity `P1.infty`. -/
inductive P1 (K : Type*)
  /-- The affine point $\iota(x) \in \mathbb{P}^1(K)$ associated with $x \in K$. -/
  | finite (val : K) : P1 K
  /-- The distinguished point at infinity $\infty \in \mathbb{P}^1(K)$. -/
  | infty : P1 K

namespace P1

variable {K L M : Type*}

/-- Canonical coercion from $K$ into $\mathbb{P}^1(K)$ sending $x \in K$ to `P1.finite x`. -/
instance instCoeTC : CoeTC K (P1 K) := ⟨P1.finite⟩

/-- The default element of $\mathbb{P}^1(K)$ is the point at infinity `P1.infty`. -/
instance instInhabited : Inhabited (P1 K) := ⟨P1.infty⟩

/-- When $K$ is nonempty, $\mathbb{P}^1(K)$ is nontrivial since any affine point differs from
$\infty$. -/
instance instNontrivial [Nonempty K] : Nontrivial (P1 K) :=
  ⟨⟨P1.finite (Classical.arbitrary K), P1.infty, fun h ↦ by cases h⟩⟩

/-- The affine inclusion `P1.finite` into $\mathbb{P}^1(K)$ is injective. -/
lemma finite_injective : Injective (P1.finite : K → P1 K) := fun _ _ h ↦ P1.finite.inj h

/-- Two affine points `P1.finite x` and `P1.finite y` are equal if and only if $x = y$. -/
lemma finite_inj {x y : K} : P1.finite x = P1.finite y ↔ x = y := finite_injective.eq_iff

/-- Every affine point `P1.finite x` in $\mathbb{P}^1(K)$ is distinct from `P1.infty`. -/
@[simp] lemma finite_ne_infty (x : K) : P1.finite x ≠ P1.infty := fun h ↦ by cases h

/-- The point at infinity `P1.infty` in $\mathbb{P}^1(K)$ is distinct from every affine point
`P1.finite x`. -/
@[simp] lemma infty_ne_finite (x : K) : P1.infty ≠ P1.finite x := fun h ↦ by cases h

/-- Decidable equality on $\mathbb{P}^1(K)$ induced by decidable equality on $K$. -/
@[instance_reducible] def instDecidableEqP1 [DecidableEq K] : DecidableEq (P1 K)
  | P1.finite x, P1.finite y => decidable_of_iff (x = y) P1.finite_inj.symm
  | P1.finite x, P1.infty => isFalse (P1.finite_ne_infty x)
  | P1.infty, P1.finite y => isFalse (P1.infty_ne_finite y)
  | P1.infty, P1.infty => isTrue rfl

attribute [instance] instDecidableEqP1

/-- Predicate testing whether a point of $\mathbb{P}^1(K)$ is an affine (finite) point rather than
$\infty$. -/
def IsFinite : P1 K → Prop
  | finite _ => True
  | infty => False

/-- Every affine point `P1.finite x` of $\mathbb{P}^1(K)$ satisfies `P1.IsFinite`. -/
lemma isFinite_finite (x : K) : (P1.finite x).IsFinite := trivial

/-- The point at infinity `P1.infty` in $\mathbb{P}^1(K)$ does not satisfy `P1.IsFinite`. -/
lemma not_isFinite_infty : ¬ (P1.infty : P1 K).IsFinite := not_false

/-- A point of $\mathbb{P}^1(K)$ satisfies `P1.IsFinite` if and only if it is not $\infty$. -/
@[simp, grind =] lemma isFinite_iff {z : P1 K} : z.IsFinite ↔ z ≠ P1.infty := by
  cases z <;> simp [IsFinite]

/-- Concrete witness that `P1.IsFinite` is satisfiable on $\mathbb{P}^1(\mathbb{Q})$. -/
lemma exists_isFinite : ∃ z : P1 ℚ, z.IsFinite := ⟨P1.finite 0, by simp⟩

/-- Concrete witness that `P1.IsFinite` is non-tautological on $\mathbb{P}^1(\mathbb{Q})$. -/
lemma exists_not_isFinite : ∃ z : P1 ℚ, ¬ z.IsFinite := ⟨P1.infty, by simp⟩

/-- Functorial pushforward $\mathbb{P}^1(K) \to \mathbb{P}^1(L)$ induced by $f : K \to L$, sending
$\infty$ to $\infty$. -/
def map (f : K → L) : P1 K → P1 L
  | finite x => finite (f x)
  | infty => infty

/-- Evaluating `P1.map` on an affine point `P1.finite x` yields `P1.finite (f x)`. -/
@[simp, grind =] lemma map_finite (f : K → L) (x : K) :
    P1.map f (P1.finite x) = P1.finite (f x) := rfl

/-- Evaluating `P1.map` at `P1.infty` fixes `P1.infty`. -/
@[simp, grind =] lemma map_infty (f : K → L) : P1.map f P1.infty = P1.infty := rfl

/-- Pushforward of `P1.map` along the identity function is the identity on $\mathbb{P}^1(K)$. -/
@[simp] lemma map_id (z : P1 K) : P1.map id z = z := by cases z <;> rfl

/-- Functoriality of `P1.map` under function composition. -/
lemma map_comp (g : L → M) (f : K → L) (z : P1 K) :
    P1.map (g ∘ f) z = P1.map g (P1.map f z) := by cases z <;> rfl

/-- Injectivity of `P1.map` when the underlying map $f : K \to L$ is injective. -/
lemma map_injective {f : K → L} (hf : Injective f) : Injective (P1.map f) := by
  intro z₁ z₂ h; cases z₁ <;> cases z₂ <;> simp_all [hf.eq_iff]

/-- Canonical coordinate vector in $K^2$ for a point of $\mathbb{P}^1(K)$, sending `P1.finite x` to
$(x, 1)$ and `P1.infty` to $(1, 0)$. -/
def toVec [Zero K] [One K] : P1 K → Fin 2 → K
  | finite x => ![x, 1]
  | infty => ![1, 0]

/-- The canonical coordinate vector `P1.toVec` of an affine point `P1.finite x` is $(x, 1)$. -/
@[simp, grind =] lemma toVec_finite [Zero K] [One K] (x : K) :
    (P1.finite x).toVec = ![x, 1] := rfl

/-- The canonical coordinate vector `P1.toVec` of `P1.infty` is $(1, 0)$. -/
@[simp, grind =] lemma toVec_infty [Zero K] [One K] :
    (P1.infty : P1 K).toVec = ![1, 0] := rfl

/-- Over a type with $1 \neq 0$, `P1.toVec` at $z$ is never the zero vector in $K^2$. -/
lemma toVec_ne_zero [Zero K] [One K] [NeZero (1 : K)] (z : P1 K) : z.toVec ≠ 0 := by
  cases z with
  | finite x => exact fun h ↦ one_ne_zero (congrFun h (1 : Fin 2) : (![x, (1 : K)] : _) 1 = 0)
  | infty => exact fun h ↦ one_ne_zero (congrFun h (0 : Fin 2) : (![(1 : K), 0] : _) 0 = 0)

/-- Homogeneous coordinate constructor $[x : y] \in \mathbb{P}^1(K)$ for $x, y$ in a field $K$:
returns `P1.finite (x / y)` when $y \neq 0$ and `P1.infty` when $y = 0$. -/
noncomputable def mkHom [Field K] (x y : K) : P1 K := by
  classical exact if y = 0 then P1.infty else P1.finite (x / y)

/-- Explicit piecewise unfolding of `P1.mkHom`. -/
lemma mkHom_def [Field K] [DecidableEq K] (x y : K) :
    P1.mkHom x y = if y = 0 then P1.infty else P1.finite (x / y) := by
  rw [mkHom]; congr

/-- When $y \neq 0$ in a field $K$, the homogeneous point $[x : y]$ equals `P1.finite (x / y)`. -/
@[simp] lemma mkHom_of_ne_zero [Field K] (x : K) {y : K} (hy : y ≠ 0) :
    P1.mkHom x y = P1.finite (x / y) := by classical simp [mkHom, hy]

/-- When $y = 0$ in a field $K$, `P1.mkHom x 0` equals `P1.infty`. -/
@[simp] lemma mkHom_zero_right [Field K] (x : K) : P1.mkHom x 0 = P1.infty := by
  classical simp [mkHom]

/-- For any $x$ in a field $K$, the homogeneous point $[x : 1]$ equals `P1.finite x`. -/
lemma mkHom_one [Field K] (x : K) : P1.mkHom x 1 = P1.finite x := by
  rw [mkHom_of_ne_zero x one_ne_zero, div_one]

/-- `P1.mkHom` is invariant under left multiplication by a nonzero scalar $c \in K^\times$. -/
lemma mkHom_mul_left [Field K] (x y : K) {c : K} (hc : c ≠ 0) :
    P1.mkHom (c * x) (c * y) = P1.mkHom x y := by
  by_cases hy : y = 0 <;> simp [hy, hc, mul_div_mul_left x y hc]

/-- `P1.mkHom` is invariant under right multiplication by a nonzero scalar $c \in K^\times$. -/
lemma mkHom_mul_right [Field K] (x y : K) {c : K} (hc : c ≠ 0) :
    P1.mkHom (x * c) (y * c) = P1.mkHom x y := by
  by_cases hy : y = 0 <;> simp [hy, hc, mul_div_mul_right x y hc]

/-- Reconstructing a point of $\mathbb{P}^1(K)$ from its `P1.toVec` coordinates yields the original
point. -/
@[simp] lemma mkHom_toVec [Field K] (z : P1 K) : P1.mkHom (z.toVec 0) (z.toVec 1) = z := by
  cases z <;> simp

/-- For any nonzero pair $(x, y) \in K^2$, the `P1.toVec` representative of $[x : y]$ scales to
$(x, y)$ by a unit $c \in K^\times$. -/
lemma exists_smul_toVec_mkHom [Field K] {x y : K} (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : Kˣ, ∀ i : Fin 2, (c : K) * (P1.mkHom x y).toVec i = ![x, y] i := by
  by_cases hy : y = 0
  · refine ⟨Units.mk0 x (hxy.resolve_right (not_not.mpr hy)), fun i ↦ ?_⟩
    fin_cases i <;> simp [hy]
  · refine ⟨Units.mk0 y hy, fun i ↦ ?_⟩
    fin_cases i <;> simp [hy, mul_div_cancel₀ _ hy]

variable (K) in
/-- Canonical bijection between $\mathbb{P}^1(K)$ and the projectivization $\mathbb{P}(K^2)$. -/
noncomputable def equivProjectivization [Field K] :
    P1 K ≃ Projectivization K (Fin 2 → K) where
  toFun z := Projectivization.mk K z.toVec z.toVec_ne_zero
  invFun p := P1.mkHom (p.rep 0) (p.rep 1)
  left_inv z := by
    dsimp only
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K z.toVec z.toVec_ne_zero
    have h0 : (Projectivization.mk K z.toVec z.toVec_ne_zero).rep 0 = (u : K) * z.toVec 0 :=
      congrFun hu.symm 0
    have h1 : (Projectivization.mk K z.toVec z.toVec_ne_zero).rep 1 = (u : K) * z.toVec 1 :=
      congrFun hu.symm 1
    rw [h0, h1, mkHom_mul_left _ _ u.ne_zero, mkHom_toVec]
  right_inv p := by
    dsimp only
    have hrep : p.rep 0 ≠ 0 ∨ p.rep 1 ≠ 0 := by
      by_contra! h
      exact p.rep_ne_zero (by ext i; fin_cases i <;> simp [h])
    obtain ⟨c, hc⟩ := exists_smul_toVec_mkHom hrep
    conv_rhs => rw [← p.mk_rep]
    refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨c⁻¹, ?_⟩
    ext i
    rw [Pi.smul_apply, Units.smul_def, Units.val_inv_eq_inv_val, smul_eq_mul,
      inv_mul_eq_iff_eq_mul₀ c.ne_zero, hc i]
    fin_cases i <;> rfl

/-- Forward direction of `P1.equivProjectivization`. -/
@[simp] lemma equivProjectivization_apply [Field K] (z : P1 K) :
    equivProjectivization K z = Projectivization.mk K z.toVec z.toVec_ne_zero := rfl

/-- Inverse direction of `P1.equivProjectivization` via `Projectivization.rep`. -/
lemma equivProjectivization_symm_apply [Field K] (p : Projectivization K (Fin 2 → K)) :
    (equivProjectivization K).symm p = P1.mkHom (p.rep 0) (p.rep 1) := rfl

/-- Inverse direction of `P1.equivProjectivization` on `Projectivization.mk`. -/
@[simp] lemma equivProjectivization_symm_mk [Field K] (v : Fin 2 → K) (hv : v ≠ 0) :
    (equivProjectivization K).symm (Projectivization.mk K v hv) = P1.mkHom (v 0) (v 1) := by
  dsimp only [equivProjectivization, Equiv.coe_fn_symm_mk]
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  have h0 : (Projectivization.mk K v hv).rep 0 = (u : K) * v 0 := congrFun hu.symm 0
  have h1 : (Projectivization.mk K v hv).rep 1 = (u : K) * v 1 := congrFun hu.symm 1
  rw [h0, h1, mkHom_mul_left _ _ u.ne_zero]

end P1

end ProjectiveLine

section GeometricScalingExponent

namespace Nat

/-- Geometric scaling exponent $\sum_{i=0}^{n-1} d^i$ governing how scalar multiplication
$(c P, c Q)$ scales the $n$-th homogeneous iterate pair. -/
def geomSumExp (d n : ℕ) : ℕ := ∑ i ∈ Finset.range n, d ^ i

/-- Definitional unfolding of `Nat.geomSumExp` as $\sum_{i=0}^{n-1} d^i$. -/
lemma geomSumExp_def (d n : ℕ) : geomSumExp d n = ∑ i ∈ Finset.range n, d ^ i := rfl

/-- At $n = 0$, the geometric scaling exponent `Nat.geomSumExp` vanishes. -/
@[simp, grind =] lemma geomSumExp_zero (d : ℕ) : geomSumExp d 0 = 0 := rfl

/-- At $n = 1$, the geometric scaling exponent `Nat.geomSumExp` equals $1$. -/
@[simp] lemma geomSumExp_one (d : ℕ) : geomSumExp d 1 = 1 := by simp [geomSumExp]

/-- Forward step recurrence $s_{n+1}(d) = s_n(d) + d^n$ for `Nat.geomSumExp`. -/
lemma geomSumExp_succ (d n : ℕ) : geomSumExp d (n + 1) = geomSumExp d n + d ^ n :=
  Finset.sum_range_succ _ _

/-- Multiplicative step recurrence $d \cdot s_n(d) + 1 = s_{n+1}(d)$ for `Nat.geomSumExp`. -/
lemma geomSumExp_succ' (d n : ℕ) : d * geomSumExp d n + 1 = geomSumExp d (n + 1) := by
  induction n with
  | zero => simp [geomSumExp]
  | succ n ih =>
    simp only [geomSumExp, Finset.sum_range_succ, left_distrib, ← _root_.pow_succ'] at ih ⊢
    omega

end Nat

end GeometricScalingExponent

section HomogeneousIterates

open scoped Polynomial

namespace MvPolynomial

section CommSemiring

variable {R S L : Type*} [CommSemiring R]

/-- Bivariate polynomial composition $P(A(Z, W), B(Z, W))$ over a commutative semiring $R$. -/
noncomputable def mvComp (P A B : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval ![A, B] P

/-- Definitional unfolding of `MvPolynomial.mvComp`. -/
lemma mvComp_def (P A B : MvPolynomial (Fin 2) R) :
    mvComp P A B = MvPolynomial.aeval ![A, B] P := rfl

/-- Substituting $(A, B)$ into the first variable $Z$ via `MvPolynomial.mvComp` yields $A$. -/
@[simp] lemma mvComp_X_zero (A B : MvPolynomial (Fin 2) R) : mvComp (.X 0) A B = A := by
  simp [mvComp]

/-- Substituting $(A, B)$ into the second variable $W$ via `MvPolynomial.mvComp` yields $B$. -/
@[simp] lemma mvComp_X_one (A B : MvPolynomial (Fin 2) R) : mvComp (.X 1) A B = B := by
  simp [mvComp]

/-- Substituting $(A, B)$ into a constant bivariate polynomial $C(c)$ leaves $C(c)$ unchanged. -/
@[simp] lemma mvComp_C (c : R) (A B : MvPolynomial (Fin 2) R) : mvComp (.C c) A B = .C c := by
  simp [mvComp]

/-- Substituting $(A, B)$ into the zero bivariate polynomial yields $0$. -/
@[simp] lemma mvComp_zero (A B : MvPolynomial (Fin 2) R) : mvComp 0 A B = 0 := by simp [mvComp]

/-- Substituting $(A, B)$ into the constant bivariate polynomial $1$ yields $1$. -/
@[simp] lemma mvComp_one (A B : MvPolynomial (Fin 2) R) : mvComp 1 A B = 1 := by simp [mvComp]

/-- Additivity of bivariate polynomial substitution `MvPolynomial.mvComp` in its first
argument. -/
@[simp] lemma mvComp_add (P Q A B : MvPolynomial (Fin 2) R) :
    mvComp (P + Q) A B = mvComp P A B + mvComp Q A B :=
  map_add (MvPolynomial.aeval ![A, B]) P Q

/-- Multiplicativity of bivariate polynomial substitution `MvPolynomial.mvComp` in its first
argument. -/
@[simp] lemma mvComp_mul (P Q A B : MvPolynomial (Fin 2) R) :
    mvComp (P * Q) A B = mvComp P A B * mvComp Q A B :=
  map_mul (MvPolynomial.aeval ![A, B]) P Q

/-- Power compatibility of bivariate polynomial substitution `MvPolynomial.mvComp` in its first
argument. -/
@[simp] lemma mvComp_pow (P A B : MvPolynomial (Fin 2) R) (n : ℕ) :
    mvComp (P ^ n) A B = (mvComp P A B) ^ n :=
  map_pow (MvPolynomial.aeval ![A, B]) P n

/-- Scalar-multiple compatibility for `MvPolynomial.mvComp` in its first argument. -/
lemma mvComp_C_mul (c : R) (P A B : MvPolynomial (Fin 2) R) :
    mvComp (.C c * P) A B = .C c * mvComp P A B := by rw [mvComp_mul, mvComp_C]

/-- Substituting the coordinate variables $(Z, W)$ into $P$ via `MvPolynomial.mvComp` recovers
$P$. -/
@[simp] lemma mvComp_X_zero_X_one (P : MvPolynomial (Fin 2) R) : mvComp P (.X 0) (.X 1) = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

/-- Evaluating `MvPolynomial.mvComp P A B` at $v \in S^2$ evaluates $P$ at $(A(v), B(v))$. -/
lemma aeval_mvComp [CommSemiring S] [Algebra R S] (P A B : MvPolynomial (Fin 2) R)
    (v : Fin 2 → S) :
    MvPolynomial.aeval v (mvComp P A B) =
      MvPolynomial.aeval ![MvPolynomial.aeval v A, MvPolynomial.aeval v B] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

/-- Associativity of bivariate polynomial composition `MvPolynomial.mvComp`. -/
lemma mvComp_assoc (P A B C D : MvPolynomial (Fin 2) R) :
    mvComp (mvComp P A B) C D = mvComp P (mvComp A C D) (mvComp B C D) := by
  simpa [mvComp] using aeval_mvComp P A B ![C, D]

/-- Compatibility of `MvPolynomial.mvComp` with base change along a ring homomorphism $R \to S$. -/
lemma map_mvComp [CommSemiring S] (f : R →+* S) (P A B : MvPolynomial (Fin 2) R) :
    MvPolynomial.map f (mvComp P A B) =
      mvComp (MvPolynomial.map f P) (MvPolynomial.map f A) (MvPolynomial.map f B) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

/-- If $P$ is homogeneous of degree $d$ and $A, B$ are homogeneous of degree $m$, then
`MvPolynomial.mvComp P A B` is homogeneous of degree $d m$. -/
lemma IsHomogeneous.mvComp {P A B : MvPolynomial (Fin 2) R} {d m : ℕ}
    (hP : P.IsHomogeneous d) (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) :
    (mvComp P A B).IsHomogeneous (d * m) := by
  rw [P.as_sum, mvComp_def, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hs_deg : s 0 + s 1 = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hP (MvPolynomial.mem_support_iff.mp hs)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_mul, map_pow, map_pow,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, mul_comm d m, ← hs_deg, left_distrib]
  exact MvPolynomial.IsHomogeneous.C_mul ((hA.pow (s 0)).mul (hB.pow (s 1))) _

/-- Scaling both coordinates by $c \in S$ scales the evaluation of a degree-$d$ homogeneous
bivariate polynomial $P$ by $c^d$. -/
lemma aeval_scale_of_isHomogeneous [CommSemiring S] [Algebra R S]
    {P : MvPolynomial (Fin 2) R} {d : ℕ} (hP : P.IsHomogeneous d) (c z w : S) :
    MvPolynomial.aeval ![c * z, c * w] P = c ^ d * MvPolynomial.aeval ![z, w] P := by
  simpa using hP.aeval_smul_of_algebra ![z, w] c

/-- Rescaling the inner pair $(A, B)$ by a constant $c \in R$ scales `MvPolynomial.mvComp P A B`
by $c^d$ when $P$ is homogeneous of degree $d$. -/
lemma mvComp_C_mul_right {P A B : MvPolynomial (Fin 2) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (c : R) :
    mvComp P (.C c * A) (.C c * B) = .C (c ^ d) * mvComp P A B := by
  rw [mvComp_def, mvComp_def, aeval_scale_of_isHomogeneous hP (.C c) A B, ← MvPolynomial.C_pow]

/-- Iterated bivariate polynomial pairs $(P_n, Q_n)$ defined by $(P_0, Q_0) = (Z, W)$ and
$(P_{n+1}, Q_{n+1}) = (P(P_n, Q_n), Q(P_n, Q_n))$. -/
noncomputable def homIteratePair (P Q : MvPolynomial (Fin 2) R) :
    ℕ → MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R
  | 0 => (.X 0, .X 1)
  | n + 1 =>
    (mvComp P (homIteratePair P Q n).1 (homIteratePair P Q n).2,
    mvComp Q (homIteratePair P Q n).1 (homIteratePair P Q n).2)

/-- Base case of `MvPolynomial.homIteratePair`: the $0$-th homogeneous iterate pair is
$(Z, W)$. -/
@[simp, grind =] lemma homIteratePair_zero (P Q : MvPolynomial (Fin 2) R) :
    homIteratePair P Q 0 = (.X 0, .X 1) := rfl

/-- Recursive step of `MvPolynomial.homIteratePair` composing $(P, Q)$ with the $n$-th iterate
pair. -/
@[simp, grind =] lemma homIteratePair_succ (P Q : MvPolynomial (Fin 2) R) (n : ℕ) :
    homIteratePair P Q (n + 1) =
      (mvComp P (homIteratePair P Q n).1 (homIteratePair P Q n).2,
        mvComp Q (homIteratePair P Q n).1 (homIteratePair P Q n).2) := rfl

/-- First component $P_n(Z, W)$ of the $n$-th homogeneous iterate pair $(P_n, Q_n)$. -/
noncomputable def homIterateP (P Q : MvPolynomial (Fin 2) R) (n : ℕ) : MvPolynomial (Fin 2) R :=
  (homIteratePair P Q n).1

/-- Definitional projection of `MvPolynomial.homIterateP` from `MvPolynomial.homIteratePair`. -/
lemma homIterateP_def (P Q : MvPolynomial (Fin 2) R) (n : ℕ) :
    homIterateP P Q n = (homIteratePair P Q n).1 := rfl

/-- Second component $Q_n(Z, W)$ of the $n$-th homogeneous iterate pair $(P_n, Q_n)$. -/
noncomputable def homIterateQ (P Q : MvPolynomial (Fin 2) R) (n : ℕ) : MvPolynomial (Fin 2) R :=
  (homIteratePair P Q n).2

/-- Definitional projection of `MvPolynomial.homIterateQ` from `MvPolynomial.homIteratePair`. -/
lemma homIterateQ_def (P Q : MvPolynomial (Fin 2) R) (n : ℕ) :
    homIterateQ P Q n = (homIteratePair P Q n).2 := rfl

/-- The $0$-th first homogeneous iterate $P_0(Z, W)$ equals $Z$. -/
@[simp, grind =] lemma homIterateP_zero (P Q : MvPolynomial (Fin 2) R) :
    homIterateP P Q 0 = .X 0 := rfl

/-- The $0$-th second homogeneous iterate $Q_0(Z, W)$ equals $W$. -/
@[simp, grind =] lemma homIterateQ_zero (P Q : MvPolynomial (Fin 2) R) :
    homIterateQ P Q 0 = .X 1 := rfl

/-- Left-hand recursion $P_{n+1}(Z, W) = P(P_n(Z, W), Q_n(Z, W))$. -/
@[simp, grind =] lemma homIterateP_succ (P Q : MvPolynomial (Fin 2) R) (n : ℕ) :
    homIterateP P Q (n + 1) = mvComp P (homIterateP P Q n) (homIterateQ P Q n) := rfl

/-- Left-hand recursion $Q_{n+1}(Z, W) = Q(P_n(Z, W), Q_n(Z, W))$. -/
@[simp, grind =] lemma homIterateQ_succ (P Q : MvPolynomial (Fin 2) R) (n : ℕ) :
    homIterateQ P Q (n + 1) = mvComp Q (homIterateP P Q n) (homIterateQ P Q n) := rfl

/-- First iterate $P_1(Z, W)$ equals $P(Z, W)$. -/
lemma homIterateP_one (P Q : MvPolynomial (Fin 2) R) : homIterateP P Q 1 = P :=
  mvComp_X_zero_X_one P

/-- First iterate $Q_1(Z, W)$ equals $Q(Z, W)$. -/
lemma homIterateQ_one (P Q : MvPolynomial (Fin 2) R) : homIterateQ P Q 1 = Q :=
  mvComp_X_zero_X_one Q

private lemma homIteratePair_add (P Q : MvPolynomial (Fin 2) R) (m n : ℕ) :
    homIterateP P Q (m + n) =
        mvComp (homIterateP P Q m) (homIterateP P Q n) (homIterateQ P Q n) ∧
      homIterateQ P Q (m + n) =
        mvComp (homIterateQ P Q m) (homIterateP P Q n) (homIterateQ P Q n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, homIterateP_succ, homIterateQ_succ, ih.1, ih.2,
      ← mvComp_assoc, ← mvComp_assoc, ← homIterateP_succ, ← homIterateQ_succ]
    exact ⟨rfl, rfl⟩

/-- Addition law $P_{m+n}(Z, W) = P_m(P_n(Z, W), Q_n(Z, W))$. -/
lemma homIterateP_add (P Q : MvPolynomial (Fin 2) R) (m n : ℕ) :
    homIterateP P Q (m + n) =
      mvComp (homIterateP P Q m) (homIterateP P Q n) (homIterateQ P Q n) :=
  (homIteratePair_add P Q m n).1

/-- Addition law $Q_{m+n}(Z, W) = Q_m(P_n(Z, W), Q_n(Z, W))$. -/
lemma homIterateQ_add (P Q : MvPolynomial (Fin 2) R) (m n : ℕ) :
    homIterateQ P Q (m + n) =
      mvComp (homIterateQ P Q m) (homIterateP P Q n) (homIterateQ P Q n) :=
  (homIteratePair_add P Q m n).2

/-- Right-hand recursion $P_{n+1}(Z, W) = P_n(P(Z, W), Q(Z, W))$. -/
lemma homIterateP_succ' (P Q : MvPolynomial (Fin 2) R) (n : ℕ) :
    homIterateP P Q (n + 1) = mvComp (homIterateP P Q n) P Q := by
  rw [homIterateP_add P Q n 1, homIterateP_one, homIterateQ_one]

/-- Right-hand recursion $Q_{n+1}(Z, W) = Q_n(P(Z, W), Q(Z, W))$. -/
lemma homIterateQ_succ' (P Q : MvPolynomial (Fin 2) R) (n : ℕ) :
    homIterateQ P Q (n + 1) = mvComp (homIterateQ P Q n) P Q := by
  rw [homIterateQ_add P Q n 1, homIterateP_one, homIterateQ_one]

private lemma map_homIteratePair [CommSemiring S] (f : R →+* S) (P Q : MvPolynomial (Fin 2) R)
    (n : ℕ) :
    MvPolynomial.map f (homIterateP P Q n) =
        homIterateP (MvPolynomial.map f P) (MvPolynomial.map f Q) n ∧
      MvPolynomial.map f (homIterateQ P Q n) =
        homIterateQ (MvPolynomial.map f P) (MvPolynomial.map f Q) n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [homIterateP_succ, homIterateQ_succ, map_mvComp, ih.1, ih.2, and_self]

/-- Compatibility of `MvPolynomial.homIterateP` with `MvPolynomial.map` along a ring homomorphism
$f : R \to S$. -/
lemma map_homIterateP [CommSemiring S] (f : R →+* S) (P Q : MvPolynomial (Fin 2) R) (n : ℕ) :
    MvPolynomial.map f (homIterateP P Q n) =
      homIterateP (MvPolynomial.map f P) (MvPolynomial.map f Q) n :=
  (map_homIteratePair f P Q n).1

/-- Compatibility of `MvPolynomial.homIterateQ` with `MvPolynomial.map` along a ring homomorphism
$f : R \to S$. -/
lemma map_homIterateQ [CommSemiring S] (f : R →+* S) (P Q : MvPolynomial (Fin 2) R) (n : ℕ) :
    MvPolynomial.map f (homIterateQ P Q n) =
      homIterateQ (MvPolynomial.map f P) (MvPolynomial.map f Q) n :=
  (map_homIteratePair f P Q n).2

private lemma isHomogeneous_homIteratePair {P Q : MvPolynomial (Fin 2) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (n : ℕ) :
    (homIterateP P Q n).IsHomogeneous (d ^ n) ∧ (homIterateQ P Q n).IsHomogeneous (d ^ n) := by
  induction n with
  | zero => simp [MvPolynomial.isHomogeneous_X]
  | succ n ih =>
    rw [pow_succ', homIterateP_succ, homIterateQ_succ]
    exact ⟨hP.mvComp ih.1 ih.2, hQ.mvComp ih.1 ih.2⟩

/-- If $P$ and $Q$ are homogeneous of degree $d$, then $P_n$ is homogeneous of degree $d^n$. -/
lemma isHomogeneous_homIterateP {P Q : MvPolynomial (Fin 2) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (n : ℕ) :
    (homIterateP P Q n).IsHomogeneous (d ^ n) :=
  (isHomogeneous_homIteratePair hP hQ n).1

/-- If $P$ and $Q$ are homogeneous of degree $d$, then $Q_n$ is homogeneous of degree $d^n$. -/
lemma isHomogeneous_homIterateQ {P Q : MvPolynomial (Fin 2) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (n : ℕ) :
    (homIterateQ P Q n).IsHomogeneous (d ^ n) :=
  (isHomogeneous_homIteratePair hP hQ n).2

private lemma homIteratePair_C_mul {P Q : MvPolynomial (Fin 2) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (c : R) (n : ℕ) :
    homIterateP (.C c * P) (.C c * Q) n = .C (c ^ Nat.geomSumExp d n) * homIterateP P Q n ∧
      homIterateQ (.C c * P) (.C c * Q) n = .C (c ^ Nat.geomSumExp d n) * homIterateQ P Q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [homIterateP_succ, homIterateQ_succ, ih.1, ih.2, mvComp_C_mul,
      mvComp_C_mul_right hP, mvComp_C_mul_right hQ, ← mul_assoc, ← MvPolynomial.C_mul,
      ← pow_mul, ← pow_succ', mul_comm (Nat.geomSumExp d n) d, Nat.geomSumExp_succ', and_self]

/-- If $P, Q \in R[Z, W]$ are homogeneous of degree $d$, replacing $(P, Q)$ by $(c P, c Q)$ scales
$P_n$ by $c^{\sum_{i < n} d^i}$. -/
lemma homIterateP_C_mul {P Q : MvPolynomial (Fin 2) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (c : R) (n : ℕ) :
    homIterateP (.C c * P) (.C c * Q) n = .C (c ^ Nat.geomSumExp d n) * homIterateP P Q n :=
  (homIteratePair_C_mul hP hQ c n).1

/-- If $P, Q \in R[Z, W]$ are homogeneous of degree $d$, replacing $(P, Q)$ by $(c P, c Q)$ scales
$Q_n$ by $c^{\sum_{i < n} d^i}$. -/
lemma homIterateQ_C_mul {P Q : MvPolynomial (Fin 2) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (c : R) (n : ℕ) :
    homIterateQ (.C c * P) (.C c * Q) n = .C (c ^ Nat.geomSumExp d n) * homIterateQ P Q n :=
  (homIteratePair_C_mul hP hQ c n).2

variable (L) in
/-- A pair of bivariate polynomials $(P, Q)$ over $R$ has no common projective root over an
$R$-algebra $L$ if the only common root $(z, w) \in L^2$ of $P(z, w) = 0$ and $Q(z, w) = 0$ is
$(0, 0)$. -/
def HasNoCommonProjRoot [CommSemiring L] [Algebra R L] (P Q : MvPolynomial (Fin 2) R) : Prop :=
  ∀ z w : L, MvPolynomial.aeval ![z, w] P = 0 → MvPolynomial.aeval ![z, w] Q = 0 → z = 0 ∧ w = 0

variable (L) in
/-- Definitional equality for `MvPolynomial.HasNoCommonProjRoot`. -/
lemma hasNoCommonProjRoot_def [CommSemiring L] [Algebra R L] (P Q : MvPolynomial (Fin 2) R) :
    HasNoCommonProjRoot L P Q =
      (∀ z w : L, MvPolynomial.aeval ![z, w] P = 0 →
        MvPolynomial.aeval ![z, w] Q = 0 → z = 0 ∧ w = 0) := rfl

variable (L) in
/-- Equivalence characterization of `MvPolynomial.HasNoCommonProjRoot`. -/
@[simp, grind =] lemma hasNoCommonProjRoot_iff [CommSemiring L] [Algebra R L]
    (P Q : MvPolynomial (Fin 2) R) :
    HasNoCommonProjRoot L P Q ↔
      ∀ z w : L, MvPolynomial.aeval ![z, w] P = 0 →
        MvPolynomial.aeval ![z, w] Q = 0 → z = 0 ∧ w = 0 := Iff.rfl

/-- Symmetry of `MvPolynomial.HasNoCommonProjRoot` under swapping $P$ and $Q$. -/
lemma HasNoCommonProjRoot.symm [CommSemiring L] [Algebra R L] {P Q : MvPolynomial (Fin 2) R}
    (h : HasNoCommonProjRoot L P Q) : HasNoCommonProjRoot L Q P :=
  fun z w hQ hP ↦ h z w hP hQ

/-- Evaluating a polynomial pair with no common projective root over $L$ at any nonzero vector
$v \in L^2$ yields a nonzero vector. -/
lemma HasNoCommonProjRoot.aeval_vec_ne_zero [CommSemiring L] [Algebra R L]
    {P Q : MvPolynomial (Fin 2) R} (h : HasNoCommonProjRoot L P Q) {v : Fin 2 → L} (hv : v ≠ 0) :
    (![MvPolynomial.aeval v P, MvPolynomial.aeval v Q] : Fin 2 → L) ≠ 0 := by
  intro h0
  have hv_eq : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  have hP0 : MvPolynomial.aeval ![v 0, v 1] P = 0 := by rw [← hv_eq]; exact congrFun h0 0
  have hQ0 : MvPolynomial.aeval ![v 0, v 1] Q = 0 := by rw [← hv_eq]; exact congrFun h0 1
  obtain ⟨hv0, hv1⟩ := h (v 0) (v 1) hP0 hQ0
  exact hv (by ext i; fin_cases i <;> [exact hv0; exact hv1])

/-- If $(P, Q)$ has no common projective root over $L$, then $(P_n, Q_n)$ has no common projective
root over $L$ for every $n \in \mathbb{N}$. -/
theorem HasNoCommonProjRoot.homIterate [CommSemiring L] [Algebra R L]
    {P Q : MvPolynomial (Fin 2) R} (h : HasNoCommonProjRoot L P Q) (n : ℕ) :
    HasNoCommonProjRoot L (homIterateP P Q n) (homIterateQ P Q n) := by
  induction n with
  | zero => intro z w hz hw; exact ⟨by simpa using hz, by simpa using hw⟩
  | succ n ih =>
    intro z w hz hw
    rw [homIterateP_succ, aeval_mvComp] at hz
    rw [homIterateQ_succ, aeval_mvComp] at hw
    have hPQ := h _ _ hz hw
    exact ih z w hPQ.1 hPQ.2

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Compatibility of bivariate polynomial substitution `MvPolynomial.mvComp` with subtraction in its
first argument. -/
@[simp] lemma mvComp_sub (P Q A B : MvPolynomial (Fin 2) R) :
    mvComp (P - Q) A B = mvComp P A B - mvComp Q A B :=
  map_sub (MvPolynomial.aeval ![A, B]) P Q

end CommRing

section Witnesses

/-- The degree-$2$ homogeneous pair $(Z^2 + W^2, Z^2)$ over $\mathbb{Q}$ has no common projective
root. -/
lemma hasNoCommonProjRoot_X_zero_sq_add_X_one_sq :
    HasNoCommonProjRoot ℚ (.X 0 ^ 2 + .X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) (.X 0 ^ 2) := by
  intro z w hz hw
  simp only [map_add, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    sq_eq_zero_iff] at hz hw
  subst hw
  exact ⟨rfl, sq_eq_zero_iff.mp (by simpa using hz)⟩

/-- Concrete degree-$2$ witness that `MvPolynomial.HasNoCommonProjRoot` is satisfiable over
$\mathbb{Q}$. -/
lemma exists_hasNoCommonProjRoot : ∃ P Q : MvPolynomial (Fin 2) ℚ, HasNoCommonProjRoot ℚ P Q :=
  ⟨.X 0 ^ 2 + .X 1 ^ 2, .X 0 ^ 2, hasNoCommonProjRoot_X_zero_sq_add_X_one_sq⟩

/-- The degree-$2$ homogeneous pair $(Z^2, Z W)$ over $\mathbb{Q}$ fails
`MvPolynomial.HasNoCommonProjRoot` at $(0, 1) \neq (0, 0)$. -/
lemma not_hasNoCommonProjRoot_X_zero_sq_X_zero_mul_X_one :
    ¬ HasNoCommonProjRoot ℚ (.X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) (.X 0 * .X 1) :=
  fun h ↦ one_ne_zero (h 0 1 (by simp) (by simp)).2

/-- Concrete degree-$2$ witness that `MvPolynomial.HasNoCommonProjRoot` is non-tautological over
$\mathbb{Q}$. -/
lemma exists_not_hasNoCommonProjRoot :
    ∃ P Q : MvPolynomial (Fin 2) ℚ, ¬ HasNoCommonProjRoot ℚ P Q :=
  ⟨.X 0 ^ 2, .X 0 * .X 1, not_hasNoCommonProjRoot_X_zero_sq_X_zero_mul_X_one⟩

end Witnesses

section ProjectiveEval

variable {R L : Type*} [CommSemiring R] [Field L] [Algebra R L]

private lemma exists_unit_smul_toVec_mkHom {z w : L} (hzw : z ≠ 0 ∨ w ≠ 0) :
    ∃ c : Lˣ, (c : L) • (P1.mkHom z w).toVec = ![z, w] := by
  obtain ⟨c, hc⟩ := P1.exists_smul_toVec_mkHom hzw
  exact ⟨c, funext fun i ↦ hc i⟩

/-- If $(P, Q)$ has no common projective root over a field $L$, then at least one of $P$ and $Q$ is
nonzero on `P1.toVec x` for every $x \in \mathbb{P}^1(L)$. -/
lemma HasNoCommonProjRoot.aeval_toVec_ne_zero
    {P Q : MvPolynomial (Fin 2) R} (h : HasNoCommonProjRoot L P Q) (x : P1 L) :
    MvPolynomial.aeval x.toVec P ≠ 0 ∨ MvPolynomial.aeval x.toVec Q ≠ 0 := by
  by_contra! hc
  exact h.aeval_vec_ne_zero x.toVec_ne_zero (by ext i; fin_cases i <;> simp [hc])

/-- Over a field $L$ that is an $R$-algebra, a degree-$d$ homogeneous pair $(P, Q) \in R[Z, W]^2$
has no common projective root over $L$ if and only if for every $x \in \mathbb{P}^1(L)$, evaluating
$(P, Q)$ at `P1.toVec x` is not $(0, 0)$. -/
lemma hasNoCommonProjRoot_iff_forall_p1 {P Q : MvPolynomial (Fin 2) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) :
    HasNoCommonProjRoot L P Q ↔
      ∀ x : P1 L, MvPolynomial.aeval x.toVec P ≠ 0 ∨ MvPolynomial.aeval x.toVec Q ≠ 0 := by
  refine ⟨fun h x ↦ h.aeval_toVec_ne_zero x, fun h z w hz hw ↦ ?_⟩
  by_contra! hne
  obtain ⟨c, hc⟩ := exists_unit_smul_toVec_mkHom (by tauto : z ≠ 0 ∨ w ≠ 0)
  rw [← hc, hP.aeval_smul_of_algebra, smul_eq_mul, mul_eq_zero,
    or_iff_right (pow_ne_zero d c.ne_zero)] at hz
  rw [← hc, hQ.aeval_smul_of_algebra, smul_eq_mul, mul_eq_zero,
    or_iff_right (pow_ne_zero d c.ne_zero)] at hw
  exact (h (P1.mkHom z w)).elim (fun hPx ↦ hPx hz) (fun hQx ↦ hQx hw)

variable (L) in
/-- Projective evaluation of a bivariate polynomial pair $(P, Q)$ as a self-map of
$\mathbb{P}^1(L)$. -/
noncomputable def homEvalP1 (P Q : MvPolynomial (Fin 2) R) (z : P1 L) : P1 L :=
  P1.mkHom (MvPolynomial.aeval z.toVec P) (MvPolynomial.aeval z.toVec Q)

variable (L) in
/-- Definitional unfolding of `MvPolynomial.homEvalP1`. -/
lemma homEvalP1_def (P Q : MvPolynomial (Fin 2) R) (z : P1 L) :
    homEvalP1 L P Q z =
      P1.mkHom (MvPolynomial.aeval z.toVec P) (MvPolynomial.aeval z.toVec Q) := rfl

/-- Evaluating `MvPolynomial.homEvalP1` at an affine point `P1.finite x` gives
$[P(x, 1) : Q(x, 1)]$. -/
@[simp] lemma homEvalP1_finite (P Q : MvPolynomial (Fin 2) R) (x : L) :
    homEvalP1 L P Q (P1.finite x) =
      P1.mkHom (MvPolynomial.aeval ![x, 1] P) (MvPolynomial.aeval ![x, 1] Q) := rfl

/-- Evaluating `MvPolynomial.homEvalP1` at `P1.infty` gives $[P(1, 0) : Q(1, 0)]$. -/
@[simp] lemma homEvalP1_infty (P Q : MvPolynomial (Fin 2) R) :
    homEvalP1 L P Q P1.infty =
      P1.mkHom (MvPolynomial.aeval ![1, 0] P) (MvPolynomial.aeval ![1, 0] Q) := rfl

/-- Over a field $L$ that is an $R$-algebra, if $P, Q \in R[Z, W]$ are homogeneous of degree $d$
and $(A, B) \in R[Z, W]^2$ has no common projective root over $L$, then evaluating the composed pair
$(P(A, B), Q(A, B))$ on $\mathbb{P}^1(L)$ agrees with composing the maps induced by $(P, Q)$ and
$(A, B)$. -/
lemma homEvalP1_mvComp {P Q A B : MvPolynomial (Fin 2) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d)
    (hAB : HasNoCommonProjRoot L A B) (z : P1 L) :
    homEvalP1 L (mvComp P A B) (mvComp Q A B) z =
      homEvalP1 L P Q (homEvalP1 L A B z) := by
  simp only [homEvalP1, aeval_mvComp]
  obtain ⟨c, hc⟩ := exists_unit_smul_toVec_mkHom (hAB.aeval_toVec_ne_zero z)
  rw [← hc, hP.aeval_smul_of_algebra, hQ.aeval_smul_of_algebra, smul_eq_mul, smul_eq_mul,
    P1.mkHom_mul_left _ _ (pow_ne_zero d c.ne_zero)]

/-- Over a field $L$ that is an $R$-algebra, if $P, Q \in R[Z, W]$ are homogeneous of degree $d$
and have no common projective root over $L$, then evaluating $(P_n, Q_n)$ on $\mathbb{P}^1(L)$
equals the $n$-fold iterate of the map induced by $(P, Q)$. -/
theorem homEvalP1_homIterate {P Q : MvPolynomial (Fin 2) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d)
    (hPQ : HasNoCommonProjRoot L P Q) (n : ℕ) (z : P1 L) :
    homEvalP1 L (homIterateP P Q n) (homIterateQ P Q n) z = (homEvalP1 L P Q)^[n] z := by
  induction n generalizing z with
  | zero => simp [homEvalP1]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, homIterateP_succ, homIterateQ_succ,
      homEvalP1_mvComp hP hQ (hPQ.homIterate n)]

/-- Self-map of $\mathbb{P}(L^2)$ induced by a degree-$d$ homogeneous polynomial pair $(P, Q)$
with no common projective root over $L$. -/
noncomputable def homEvalProjectivization {P Q : MvPolynomial (Fin 2) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (hPQ : HasNoCommonProjRoot L P Q) :
    Projectivization L (Fin 2 → L) → Projectivization L (Fin 2 → L) :=
  Projectivization.lift
    (fun v ↦ Projectivization.mk L ![MvPolynomial.aeval v.val P, MvPolynomial.aeval v.val Q]
      (hPQ.aeval_vec_ne_zero v.property))
    (fun a b t hab ↦ by
      have ht : t ≠ 0 := fun ht0 ↦ a.property (by simp [hab, ht0])
      refine (Projectivization.mk_eq_mk_iff L _ _ _ _).mpr
        ⟨Units.mk0 (t ^ d) (pow_ne_zero d ht), ?_⟩
      ext i; fin_cases i <;>
        simp [hab, hP.aeval_smul_of_algebra, hQ.aeval_smul_of_algebra, Units.smul_def])

/-- Action of `MvPolynomial.homEvalProjectivization` on `Projectivization.mk`. -/
@[simp] lemma homEvalProjectivization_mk {P Q : MvPolynomial (Fin 2) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (hPQ : HasNoCommonProjRoot L P Q)
    (v : Fin 2 → L) (hv : v ≠ 0) :
    homEvalProjectivization hP hQ hPQ (Projectivization.mk L v hv) =
      Projectivization.mk L ![MvPolynomial.aeval v P, MvPolynomial.aeval v Q]
        (hPQ.aeval_vec_ne_zero hv) := rfl

/-- Explicit point-level formula for `MvPolynomial.homEvalProjectivization` in terms of
`Projectivization.rep`. -/
lemma homEvalProjectivization_def {P Q : MvPolynomial (Fin 2) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (hPQ : HasNoCommonProjRoot L P Q)
    (p : Projectivization L (Fin 2 → L)) :
    homEvalProjectivization hP hQ hPQ p =
      Projectivization.mk L ![MvPolynomial.aeval p.rep P, MvPolynomial.aeval p.rep Q]
        (hPQ.aeval_vec_ne_zero p.rep_ne_zero) := by
  conv_lhs => rw [← p.mk_rep]
  rfl

/-- `P1.equivProjectivization` conjugates `MvPolynomial.homEvalP1` to
`MvPolynomial.homEvalProjectivization`. -/
lemma equivProjectivization_homEvalP1 {P Q : MvPolynomial (Fin 2) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d)
    (hPQ : HasNoCommonProjRoot L P Q) (z : P1 L) :
    P1.equivProjectivization L (homEvalP1 L P Q z) =
      homEvalProjectivization hP hQ hPQ (P1.equivProjectivization L z) := by
  rw [P1.equivProjectivization_apply, P1.equivProjectivization_apply, homEvalP1_def,
    homEvalProjectivization_mk]
  obtain ⟨c, hc⟩ := P1.exists_smul_toVec_mkHom (hPQ.aeval_toVec_ne_zero z)
  refine (Projectivization.mk_eq_mk_iff L _ _ _ _).mpr ⟨c⁻¹, ?_⟩
  ext i
  rw [Pi.smul_apply, Units.smul_def, Units.val_inv_eq_inv_val, smul_eq_mul,
    inv_mul_eq_iff_eq_mul₀ c.ne_zero, hc i]

/-- The inverse of `P1.equivProjectivization` intertwines `MvPolynomial.homEvalProjectivization`
with `MvPolynomial.homEvalP1`. -/
lemma equivProjectivization_symm_homEvalProjectivization {P Q : MvPolynomial (Fin 2) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d)
    (hPQ : HasNoCommonProjRoot L P Q) (p : Projectivization L (Fin 2 → L)) :
    (P1.equivProjectivization L).symm (homEvalProjectivization hP hQ hPQ p) =
      homEvalP1 L P Q ((P1.equivProjectivization L).symm p) :=
  (P1.equivProjectivization L).injective (by simp [equivProjectivization_homEvalP1 hP hQ hPQ])

/-- `P1.equivProjectivization` conjugates the $n$-fold iterate of `MvPolynomial.homEvalP1` to the
$n$-fold iterate of `MvPolynomial.homEvalProjectivization`. -/
lemma equivProjectivization_homEvalP1_iterate {P Q : MvPolynomial (Fin 2) R} {d : ℕ}
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d)
    (hPQ : HasNoCommonProjRoot L P Q) (n : ℕ) (z : P1 L) :
    P1.equivProjectivization L ((homEvalP1 L P Q)^[n] z) =
      (homEvalProjectivization hP hQ hPQ)^[n] (P1.equivProjectivization L z) :=
  Function.Semiconj.iterate_right (equivProjectivization_homEvalP1 hP hQ hPQ) n z

end ProjectiveEval

section FieldBase

private lemma eval_aeval_X_one {K L : Type*} [CommSemiring K] [CommSemiring L] [Algebra K L]
    (r : L) (G : MvPolynomial (Fin 2) K) :
    Polynomial.eval r (MvPolynomial.aeval ![Polynomial.X, (1 : L[X])] G) =
      MvPolynomial.aeval ![r, 1] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Scaling a bivariate polynomial pair $(P, Q)$ over a field $K$ by a nonzero scalar
$c \in K^\times$ leaves the induced map `MvPolynomial.homEvalP1` on $\mathbb{P}^1(L)$ unchanged. -/
@[simp] lemma homEvalP1_C_mul (P Q : MvPolynomial (Fin 2) K) {c : K} (hc : c ≠ 0) (z : P1 L) :
    homEvalP1 L (.C c * P) (.C c * Q) z = homEvalP1 L P Q z := by
  have hc' : algebraMap K L c ≠ 0 := (map_ne_zero_iff _ (RingHom.injective _)).mpr hc
  simp [homEvalP1, P1.mkHom_mul_left _ _ hc']

section IsAlgClosed

variable [IsAlgClosed L]

private lemma exists_nontrivial_root_of_isHomogeneous {F : MvPolynomial (Fin 2) K} {d : ℕ}
    (hd : 1 ≤ d) (hF : F.IsHomogeneous d) :
    ∃ z w : L, (z ≠ 0 ∨ w ≠ 0) ∧ MvPolynomial.aeval ![z, w] F = 0 := by
  let f : L[X] := MvPolynomial.aeval ![Polynomial.X, 1] F
  by_cases hf_deg : 1 ≤ f.natDegree
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f
      (Polynomial.degree_ne_of_natDegree_ne (Nat.ne_of_gt hf_deg))
    exact ⟨r, 1, Or.inr one_ne_zero, (eval_aeval_X_one r F).symm.trans hr⟩
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    have hF_sum := F.as_sum
    rw [hF_sum, map_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs_deg : s 0 + s 1 = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
        hF (MvPolynomial.mem_support_iff.mp hs)
    by_cases hs1 : s 1 = 0
    · have hs0 : s 0 = d := by omega
      have hfc : f.coeff d = (algebraMap K L) (F.coeff s) := by
        have hf_eq : f = ∑ m ∈ F.support, MvPolynomial.aeval ![Polynomial.X, (1 : L[X])]
            ((MvPolynomial.monomial m) (F.coeff m)) := by simp [f, ← map_sum, ← hF_sum]
        rw [hf_eq, Polynomial.finsetSum_coeff, Finset.sum_eq_single s]
        · simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype, Fin.prod_univ_two, hs0]
        · intro m hm hms
          have hm_deg : m 0 + m 1 = d := by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
              hF (MvPolynomial.mem_support_iff.mp hm)
          have hm0 : d ≠ m 0 := fun hm0_eq ↦ hms <| Finsupp.ext fun i ↦ by
            have hm1 : m 1 = s 1 := by omega
            fin_cases i <;> [exact hm0_eq.symm.trans hs0.symm; exact hm1]
          simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype, Fin.prod_univ_two, hm0]
        · exact fun hs_not ↦ absurd hs hs_not
      have hfd0 : f.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hcoeff : F.coeff s = 0 :=
        (map_eq_zero_iff _ (RingHom.injective (algebraMap K L))).mp (hfc.symm.trans hfd0)
      simp [MvPolynomial.monomial_eq, hcoeff]
    · simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype, Fin.prod_univ_two, zero_pow hs1]

private lemma left_ne_zero_of_hasNoCommonProjRoot {P Q : MvPolynomial (Fin 2) K} {d : ℕ}
    (hd : 1 ≤ d) (hQ : Q.IsHomogeneous d) (h : HasNoCommonProjRoot L P Q) : P ≠ 0 := by
  intro hP0
  obtain ⟨z, w, hzw, hQz⟩ := exists_nontrivial_root_of_isHomogeneous (L := L) hd hQ
  have h0 := h z w (by simp [hP0]) hQz
  exact hzw.elim (fun hz ↦ hz h0.1) (fun hw ↦ hw h0.2)

private lemma right_ne_zero_of_hasNoCommonProjRoot {P Q : MvPolynomial (Fin 2) K} {d : ℕ}
    (hd : 1 ≤ d) (hP : P.IsHomogeneous d) (h : HasNoCommonProjRoot L P Q) : Q ≠ 0 :=
  left_ne_zero_of_hasNoCommonProjRoot hd hP h.symm

/-- Over a field $K$ with algebraically closed extension $L/K$, if $d \ge 1$ and
$P, Q \in K[Z, W]$ are homogeneous of degree $d$ with no common projective root over $L$, then
$P_n \neq 0$ for every $n \in \mathbb{N}$. -/
lemma homIterateP_ne_zero {P Q : MvPolynomial (Fin 2) K} {d : ℕ} (hd : 1 ≤ d)
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (h : HasNoCommonProjRoot L P Q) (n : ℕ) :
    homIterateP P Q n ≠ 0 :=
  left_ne_zero_of_hasNoCommonProjRoot (Nat.one_le_pow n d hd)
    (isHomogeneous_homIterateQ hP hQ n) (h.homIterate n)

/-- Over a field $K$ with algebraically closed extension $L/K$, if $d \ge 1$ and
$P, Q \in K[Z, W]$ are homogeneous of degree $d$ with no common projective root over $L$, then
$Q_n \neq 0$ for every $n \in \mathbb{N}$. -/
lemma homIterateQ_ne_zero {P Q : MvPolynomial (Fin 2) K} {d : ℕ} (hd : 1 ≤ d)
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (h : HasNoCommonProjRoot L P Q) (n : ℕ) :
    homIterateQ P Q n ≠ 0 :=
  right_ne_zero_of_hasNoCommonProjRoot (Nat.one_le_pow n d hd)
    (isHomogeneous_homIterateP hP hQ n) (h.homIterate n)

/-- Over a field $K$ with algebraically closed extension $L/K$, if $d \ge 1$ and
$P, Q \in K[Z, W]$ are homogeneous of degree $d$ with no common projective root over $L$, then
$P_n$ has total degree $d^n$. -/
lemma totalDegree_homIterateP {P Q : MvPolynomial (Fin 2) K} {d : ℕ} (hd : 1 ≤ d)
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (h : HasNoCommonProjRoot L P Q) (n : ℕ) :
    (homIterateP P Q n).totalDegree = d ^ n :=
  (isHomogeneous_homIterateP hP hQ n).totalDegree (homIterateP_ne_zero hd hP hQ h n)

/-- Over a field $K$ with algebraically closed extension $L/K$, if $d \ge 1$ and
$P, Q \in K[Z, W]$ are homogeneous of degree $d$ with no common projective root over $L$, then
$Q_n$ has total degree $d^n$. -/
lemma totalDegree_homIterateQ {P Q : MvPolynomial (Fin 2) K} {d : ℕ} (hd : 1 ≤ d)
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (h : HasNoCommonProjRoot L P Q) (n : ℕ) :
    (homIterateQ P Q n).totalDegree = d ^ n :=
  (isHomogeneous_homIterateQ hP hQ n).totalDegree (homIterateQ_ne_zero hd hP hQ h n)

private lemma exists_p1_aeval_toVec_eq_zero_of_isHomogeneous
    {F : MvPolynomial (Fin 2) L} {d : ℕ} (hd : 1 ≤ d) (hF : F.IsHomogeneous d) :
    ∃ x : P1 L, MvPolynomial.aeval x.toVec F = 0 := by
  obtain ⟨z, w, hzw, h0⟩ := exists_nontrivial_root_of_isHomogeneous (K := L) (L := L) hd hF
  obtain ⟨c, hc⟩ := exists_unit_smul_toVec_mkHom hzw
  rw [← hc, hF.aeval_smul_of_algebra, smul_eq_mul, mul_eq_zero,
    or_iff_right (pow_ne_zero d c.ne_zero)] at h0
  exact ⟨P1.mkHom z w, h0⟩

/-- Over an algebraically closed extension $L/K$, if $d \ge 1$ and $P, Q \in K[Z, W]$ are
homogeneous of degree $d$ with no common projective root over $L$, then the induced map
`MvPolynomial.homEvalP1 L P Q` on $\mathbb{P}^1(L)$ is surjective. -/
theorem surjective_homEvalP1 {P Q : MvPolynomial (Fin 2) K} {d : ℕ} (hd : 1 ≤ d)
    (hP : P.IsHomogeneous d) (hQ : Q.IsHomogeneous d) (h : HasNoCommonProjRoot L P Q) :
    Function.Surjective (homEvalP1 L P Q) := by
  intro w
  cases w with
  | finite a =>
    have hF :
        (MvPolynomial.map (algebraMap K L) P -
          .C a * MvPolynomial.map (algebraMap K L) Q).IsHomogeneous d :=
      (hP.map (algebraMap K L)).sub ((hQ.map (algebraMap K L)).C_mul a)
    obtain ⟨z, hz⟩ := exists_p1_aeval_toVec_eq_zero_of_isHomogeneous hd hF
    rw [map_sub, map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      aeval_map_algebraMap, aeval_map_algebraMap, sub_eq_zero] at hz
    have hQz : MvPolynomial.aeval z.toVec Q ≠ 0 := fun hQ0 ↦
      (h.aeval_toVec_ne_zero z).elim
        (fun hPz ↦ hPz (by rw [hz, hQ0, mul_zero])) (fun hQz ↦ hQz hQ0)
    exact ⟨z, by rw [homEvalP1_def, hz, P1.mkHom_of_ne_zero _ hQz, mul_div_cancel_right₀ a hQz]⟩
  | infty =>
    obtain ⟨z, hz⟩ := exists_p1_aeval_toVec_eq_zero_of_isHomogeneous hd (hQ.map (algebraMap K L))
    rw [aeval_map_algebraMap] at hz
    exact ⟨z, by rw [homEvalP1_def, hz, P1.mkHom_zero_right]⟩

end IsAlgClosed

end FieldBase

end MvPolynomial

end HomogeneousIterates
