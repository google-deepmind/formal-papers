module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.NormalBasis
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AdjoinRoot

/-!
# Gabidulin Rank-Metric Codes and Trace-Orthogonal Duality

This module develops Gabidulin linear rank-metric codes over finite fields, the rank-metric
Singleton bound, maximum rank distance (MRD) optimality of Gabidulin codes, and trace-orthogonal
normal basis duality:

1. **Basis-column matrices and rank weight (`Gabidulin.basisColMatrix`, `Gabidulin.basisRank`)**:
   fixing an $F$-basis $b = (b_0, \dots, b_{n-1})$ of $E$ identifies each vector $v \in E^n$ with
   the $n \times n$ matrix $M_b(v)_{i, j} = b^\vee_i(v_j)$ over $F$, whose rank equals
   $\dim_F \mathrm{span}_F\{v_0, \dots, v_{n-1}\}$ and defines a rank weight on $E^n$.
2. **Minimum rank distance and Singleton bound (`Gabidulin.minRankDist`,
   `Gabidulin.finrank_add_minRankDist_le_add_one`)**: for every nonzero $E$-linear subspace
   $C \le E^n$, $\dim_E C + d_b(C) \le n + 1$.
3. **Gabidulin codes (`Gabidulin.qPolyEval`, `Gabidulin.qPolyEvalLinearMap`,
   `Gabidulin.gabidulinCode`, `Gabidulin.minRankDist_gabidulinCode`)**: over a finite field $F$ of
   cardinality $q = |F|$, evaluating Ore's $q$-linearized polynomials of degree $< k$ along $b$
   produces a $k$-dimensional $E$-linear code $\mathcal{G}_k(b) \le E^n$ with minimum rank
   distance $n - k + 1$ for every $1 \le k \le n$.
4. **Trace-orthogonal normal bases, coprime composita, and dual Gabidulin codes
   (`Gabidulin.IsTraceOrthogonalNormalBasis`, `Gabidulin.traceInner`, `Gabidulin.traceDual`,
   `Gabidulin.gabidulinCode_traceDual`,
   `Gabidulin.IsTraceOrthogonalNormalBasis.mul_of_coprime_finrank`)**: when $\alpha \in E$
   generates a trace-orthogonal normal basis $b = (\alpha^{q^i})_{0 \le i < n}$ of $E / F$ with
   $n \ne 0$ in $F$, the trace-dual of $\mathcal{G}_r(b)$ equals $\mathcal{G}_{n - r}(b^{(r)})$
   for every $0 \le r \le n$; products of trace-orthogonal normal generators across coprime-degree
   subextensions remain trace-orthogonal normal; and explicit witnesses are constructed over
   $\mathbb{F}_2$ in degrees $3$, $7$, and $21$.

## Main declarations

* `Gabidulin.basisColMatrix`, `Gabidulin.basisRank`, `Gabidulin.basisRank_eq_finrank_span`,
  `Gabidulin.basisRank_mul_left_of_isUnit_det`: basis-column representation and rank weight.
* `Gabidulin.minRankDist`, `Gabidulin.finrank_add_minRankDist_le_add_one`: minimum rank distance
  and rank-metric Singleton bound.
* `Gabidulin.qPolyEval`, `Gabidulin.qPolyEvalLinearMap`, `Gabidulin.gabidulinCode`,
  `Gabidulin.le_basisRank_of_mem_gabidulinCode`, `Gabidulin.finrank_gabidulinCode`,
  `Gabidulin.minRankDist_gabidulinCode`: Gabidulin codes and MRD parameters.
* `Gabidulin.IsTraceOrthogonalNormalBasis`,
  `Gabidulin.IsTraceOrthogonalNormalBasis.mul_of_coprime_finrank`, `Gabidulin.traceInner`,
  `Gabidulin.traceDual`, `Gabidulin.gabidulinCode_traceDual`,
  `Gabidulin.exists_isTraceOrthogonalNormalBasis_zmod_two_fin_three`,
  `Gabidulin.exists_isTraceOrthogonalNormalBasis_zmod_two_fin_seven`,
  `Gabidulin.exists_isTraceOrthogonalNormalBasis_zmod_two_fin_twentyOne`: trace-orthogonal normal
  bases, coprime compositum closure, trace-duality of Gabidulin codes, and witnesses over
  $\mathbb{F}_2$ in degrees $3$, $7$, and $21$.

## References

* Nicolas Delfosse, Gilles Zémor, *Correction of circuit faults in a stacked quantum memory
  using rank-metric codes*, arXiv:2411.09173 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped Matrix

namespace Gabidulin

/-! ### 1. Basis-Column Matrices and Rank Weight -/

section BasisRank

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] {n : ℕ}

/-- The $n \times n$ matrix over $F$ whose $j$-th column records the coordinates of $v_j$ with
respect to an $F$-basis $b : \mathrm{Fin}\,n \to E$. -/
noncomputable def basisColMatrix (b : Module.Basis (Fin n) F E) (v : Fin n → E) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦ b.repr (v j) i

/-- Explicit unfolding of `Gabidulin.basisColMatrix`. -/
theorem basisColMatrix_def (b : Module.Basis (Fin n) F E) (v : Fin n → E) :
    basisColMatrix b v = Matrix.of fun i j ↦ b.repr (v j) i := rfl

/-- The $(i, j)$-entry of `Gabidulin.basisColMatrix b v` is the $i$-th $b$-coordinate of $v_j$. -/
@[simp, grind =]
theorem basisColMatrix_apply (b : Module.Basis (Fin n) F E) (v : Fin n → E) (i j : Fin n) :
    basisColMatrix b v i j = b.repr (v j) i := rfl

/-- The basis-column matrix of the zero vector is the zero matrix. -/
@[simp]
theorem basisColMatrix_zero (b : Module.Basis (Fin n) F E) :
    basisColMatrix b (0 : Fin n → E) = 0 := by ext i j; simp

/-- `Gabidulin.basisColMatrix b` preserves addition. -/
theorem basisColMatrix_add (b : Module.Basis (Fin n) F E) (u v : Fin n → E) :
    basisColMatrix b (u + v) = basisColMatrix b u + basisColMatrix b v := by ext i j; simp

/-- `Gabidulin.basisColMatrix b` preserves subtraction. -/
theorem basisColMatrix_sub (b : Module.Basis (Fin n) F E) (u v : Fin n → E) :
    basisColMatrix b (u - v) = basisColMatrix b u - basisColMatrix b v := by ext i j; simp

/-- `Gabidulin.basisColMatrix b` commutes with $F$-scalar multiplication. -/
theorem basisColMatrix_smul (b : Module.Basis (Fin n) F E) (c : F) (v : Fin n → E) :
    basisColMatrix b (c • v) = c • basisColMatrix b v := by ext i j; simp

/-- `Gabidulin.basisColMatrix b` is injective. -/
theorem basisColMatrix_injective (b : Module.Basis (Fin n) F E) :
    Function.Injective (basisColMatrix b) := by
  intro u v huv; ext j; apply b.repr.injective; ext i; exact congrFun (congrFun huv i) j

/-- The rank weight of $v \in E^n$ with respect to an $F$-basis $b$ of $E$, defined as the rank of
`Gabidulin.basisColMatrix b v`. -/
noncomputable def basisRank (b : Module.Basis (Fin n) F E) (v : Fin n → E) : ℕ :=
  (basisColMatrix b v).rank

/-- Explicit unfolding of `Gabidulin.basisRank`. -/
theorem basisRank_def (b : Module.Basis (Fin n) F E) (v : Fin n → E) :
    basisRank b v = (basisColMatrix b v).rank := rfl

/-- The rank weight of $v \in E^n$ with respect to $b$ equals the $F$-dimension of the $F$-span of
the entries of $v$. -/
theorem basisRank_eq_finrank_span (b : Module.Basis (Fin n) F E) (v : Fin n → E) :
    basisRank b v = Module.finrank F (Submodule.span F (Set.range v)) := by
  let e : E ≃ₗ[F] (Fin n → F) := b.repr.trans (Finsupp.linearEquivFunOnFinite F F (Fin n))
  have hmap : (Submodule.span F (Set.range v)).map e.toLinearMap =
      Submodule.span F (Set.range (basisColMatrix b v).col) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [basisRank_def, ← Matrix.finrank_span_range_col, ← hmap]
  exact LinearEquiv.finrank_map_eq e (Submodule.span F (Set.range v))

/-- The zero vector has rank weight `0`. -/
@[simp]
theorem basisRank_zero (b : Module.Basis (Fin n) F E) :
    basisRank b (0 : Fin n → E) = 0 := by
  rw [basisRank_def, basisColMatrix_zero, Matrix.rank_zero]

/-- A vector $v \in E^n$ has rank weight `0` if and only if $v = 0$. -/
@[simp]
theorem basisRank_eq_zero_iff (b : Module.Basis (Fin n) F E) {v : Fin n → E} :
    basisRank b v = 0 ↔ v = 0 := by
  rw [basisRank_def, ← Matrix.finrank_range_mulVecLin, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot]
  refine ⟨fun h ↦ (basisColMatrix_injective b) ?_, fun h ↦ by simp [h]⟩
  rw [basisColMatrix_zero]; ext i j
  simpa using congrFun (LinearMap.congr_fun h (Pi.single j 1)) i

/-- The rank weight of any $v \in E^n$ is at most $n$. -/
theorem basisRank_le (b : Module.Basis (Fin n) F E) (v : Fin n → E) :
    basisRank b v ≤ n := by
  rw [basisRank_def]
  exact Matrix.rank_le_width (basisColMatrix b v)

/-- Triangle inequality for rank weight. -/
theorem basisRank_add_le (b : Module.Basis (Fin n) F E) (u v : Fin n → E) :
    basisRank b (u + v) ≤ basisRank b u + basisRank b v := by
  rw [basisRank_def, basisRank_def, basisRank_def, basisColMatrix_add,
    ← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin]
  have hle : LinearMap.range (basisColMatrix b u + basisColMatrix b v).mulVecLin ≤
      LinearMap.range (basisColMatrix b u).mulVecLin ⊔
        LinearMap.range (basisColMatrix b v).mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (basisColMatrix b u).mulVecLin)
    (LinearMap.range (basisColMatrix b v).mulVecLin)
  have hle' := Submodule.finrank_mono hle
  omega

/-- Negation preserves rank weight. -/
@[simp]
theorem basisRank_neg (b : Module.Basis (Fin n) F E) (v : Fin n → E) :
    basisRank b (-v) = basisRank b v := by
  have hneg : -v = (-1 : F) • v := by simp
  rw [hneg, basisRank_def, basisColMatrix_smul]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors (basisColMatrix b v)
    (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr one_ne_zero))

/-- Subtraction triangle inequality for rank weight. -/
theorem basisRank_sub_le (b : Module.Basis (Fin n) F E) (u v : Fin n → E) :
    basisRank b (u - v) ≤ basisRank b u + basisRank b v := by
  rw [sub_eq_add_neg]; exact (basisRank_add_le b u (-v)).trans_eq (by rw [basisRank_neg])

/-- Nonzero $F$-scalar multiplication preserves rank weight. -/
theorem basisRank_smul_of_ne_zero (b : Module.Basis (Fin n) F E) {c : F} (hc : c ≠ 0)
    (v : Fin n → E) :
    basisRank b (c • v) = basisRank b v := by
  rw [basisRank_def, basisColMatrix_smul]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors (basisColMatrix b v)
    (mem_nonZeroDivisors_of_ne_zero hc)

/-- Left multiplication of `Gabidulin.basisColMatrix b v` by a matrix $A \in M_n(F)$ with unit
determinant preserves rank weight. -/
theorem basisRank_mul_left_of_isUnit_det (b : Module.Basis (Fin n) F E)
    {A : Matrix (Fin n) (Fin n) F} (hA : IsUnit A.det) (v : Fin n → E) :
    (A * basisColMatrix b v).rank = basisRank b v :=
  Matrix.rank_mul_eq_right_of_isUnit_det A (basisColMatrix b v) hA

end BasisRank

/-! ### 2. Minimum Rank Distance and the Rank-Metric Singleton Bound -/

section SingletonBound

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}

/-- The minimum rank distance $d_b(C) = \inf \{\mathrm{wt}_b(c) : c \in C,\; c \ne 0\}$ of an
$E$-linear code $C \le E^n$ with respect to an $F$-basis $b$ of $E$. -/
noncomputable def minRankDist (b : Module.Basis (Fin n) F E) (C : Submodule E (Fin n → E)) : ℕ :=
  sInf {d : ℕ | ∃ c ∈ C, c ≠ 0 ∧ basisRank b c = d}

/-- Explicit unfolding of `Gabidulin.minRankDist`. -/
theorem minRankDist_def (b : Module.Basis (Fin n) F E) (C : Submodule E (Fin n → E)) :
    minRankDist b C = sInf {d : ℕ | ∃ c ∈ C, c ≠ 0 ∧ basisRank b c = d} := rfl

/-- The minimum rank distance of the zero code is `0`. -/
theorem minRankDist_eq_zero_of_eq_bot (b : Module.Basis (Fin n) F E)
    {C : Submodule E (Fin n → E)} (hC : C = ⊥) :
    minRankDist b C = 0 := by
  subst hC
  have hemp : {d : ℕ | ∃ c ∈ (⊥ : Submodule E (Fin n → E)), c ≠ 0 ∧ basisRank b c = d} = ∅ := by
    ext d; simp
  rw [minRankDist_def, hemp, Nat.sInf_empty]

/-- Every nonzero codeword $c \in C$ upper-bounds `Gabidulin.minRankDist b C`. -/
theorem minRankDist_le_of_mem (b : Module.Basis (Fin n) F E) {C : Submodule E (Fin n → E)}
    {c : Fin n → E} (hc : c ∈ C) (hne : c ≠ 0) :
    minRankDist b C ≤ basisRank b c :=
  Nat.sInf_le ⟨c, hc, hne, rfl⟩

/-- For a nonzero $E$-linear code $C \ne \bot$, $d \le d_b(C)$ holds if and only if every nonzero
codeword $c \in C$ has rank weight at least $d$. -/
theorem le_minRankDist_iff (b : Module.Basis (Fin n) F E) {C : Submodule E (Fin n → E)}
    (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ minRankDist b C ↔ ∀ c ∈ C, c ≠ 0 → d ≤ basisRank b c := by
  obtain ⟨c₀, hc₀, hne₀⟩ := Submodule.ne_bot_iff C |>.mp hC
  have hne : {d' : ℕ | ∃ c ∈ C, c ≠ 0 ∧ basisRank b c = d'}.Nonempty :=
    ⟨basisRank b c₀, c₀, hc₀, hne₀, rfl⟩
  rw [minRankDist_def, le_csInf_iff (OrderBot.bddBelow _) hne]
  exact ⟨fun h c hc hcz ↦ h (basisRank b c) ⟨c, hc, hcz, rfl⟩,
    by rintro h d' ⟨c, hc, hcz, rfl⟩; exact h c hc hcz⟩

/-- Every nonzero $E$-linear code $C \ne \bot$ contains a nonzero codeword achieving
`Gabidulin.minRankDist b C`. -/
theorem exists_mem_ne_zero_basisRank_eq_minRankDist (b : Module.Basis (Fin n) F E)
    {C : Submodule E (Fin n → E)} (hC : C ≠ ⊥) :
    ∃ c ∈ C, c ≠ 0 ∧ basisRank b c = minRankDist b C := by
  obtain ⟨c₀, hc₀, hne₀⟩ := Submodule.ne_bot_iff C |>.mp hC
  have hne : {d' : ℕ | ∃ c ∈ C, c ≠ 0 ∧ basisRank b c = d'}.Nonempty :=
    ⟨basisRank b c₀, c₀, hc₀, hne₀, rfl⟩
  exact Nat.sInf_mem hne

/-- **Rank-metric Singleton bound**: every nonzero $E$-linear code $C \le E^n$ satisfies
$\dim_E C + d_b(C) \le n + 1$. -/
theorem finrank_add_minRankDist_le_add_one (b : Module.Basis (Fin n) F E)
    {C : Submodule E (Fin n → E)} (hC : C ≠ ⊥) :
    Module.finrank E C + minRankDist b C ≤ n + 1 := by
  obtain ⟨c₀, hc₀, hne₀⟩ := Submodule.ne_bot_iff C |>.mp hC
  have hd_pos : 1 ≤ minRankDist b C :=
    (le_minRankDist_iff b hC).mpr fun c _ hne ↦
      Nat.pos_of_ne_zero (mt (basisRank_eq_zero_iff b).mp hne)
  have hd_le : minRankDist b C ≤ n :=
    (minRankDist_le_of_mem b hc₀ hne₀).trans (basisRank_le b c₀)
  let d := minRankDist b C
  let m := n - (d - 1)
  let proj : (Fin n → E) →ₗ[E] (Fin m → E) :=
    { toFun := fun v i ↦ v ⟨i.val, by omega⟩, map_add' := fun _ _ ↦ rfl, map_smul' :=
        fun _ _ ↦ rfl }
  have hinj : Function.Injective (proj.comp C.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨c, hc⟩ hker
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply] at hker
    by_contra hne
    have hc_ne : c ≠ 0 := fun h ↦ hne (Subtype.ext h)
    have hvan : ∀ j : Fin n, j.val < m → c j = 0 := fun j hj ↦ congrFun hker ⟨j.val, hj⟩
    let tail : Fin (d - 1) → E := fun r ↦ c ⟨m + r.val, by dsimp only [m]; omega⟩
    let evalTail : (Fin (d - 1) → F) →ₗ[F] E :=
      { toFun := fun f ↦ ∑ r : Fin (d - 1), f r • tail r
        map_add' := fun f₁ f₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a f ↦ by simp [Finset.smul_sum, smul_smul] }
    have hspan_le : Submodule.span F (Set.range c) ≤ LinearMap.range evalTail := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
      by_cases hj : j.val < m
      · rw [hvan j hj]; exact Submodule.zero_mem _
      · have hj2 := j.isLt
        have hidx : (⟨m + (j.val - m), by dsimp only [m]; omega⟩ : Fin n) = j := by
          ext; dsimp only [m]; omega
        refine ⟨Pi.single ⟨j.val - m, by dsimp only [m]; omega⟩ 1, ?_⟩
        simp [evalTail, tail, hidx]
    have hrank_le : basisRank b c ≤ d - 1 := by
      rw [basisRank_eq_finrank_span]
      exact (Submodule.finrank_mono hspan_le).trans
        ((LinearMap.finrank_range_le evalTail).trans_eq (Module.finrank_fin_fun F))
    have hge : d ≤ basisRank b c := (le_minRankDist_iff b hC).mp le_rfl c hc hc_ne
    omega
  have hfin : Module.finrank E C ≤ m := by
    simpa [m] using LinearMap.finrank_le_finrank_of_injective hinj
  change Module.finrank E C + d ≤ n + 1
  omega

end SingletonBound

/-! ### 3. Gabidulin Codes and Maximum Rank Distance Optimality -/

section GabidulinCode

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] {n : ℕ}

/-- Evaluation of Ore's $|F|$-linearized lift $\mathcal{L}_{|F|}(g) \in E[X]$ along an $F$-basis
$b : \mathrm{Fin}\,n \to E$. -/
noncomputable def qPolyEval (b : Module.Basis (Fin n) F E) (g : E[X]) : Fin n → E :=
  fun j ↦ (Polynomial.qLinearizedMap E (Fintype.card F) g).eval (b j)

/-- Explicit unfolding of `Gabidulin.qPolyEval`. -/
theorem qPolyEval_def (b : Module.Basis (Fin n) F E) (g : E[X]) :
    qPolyEval b g = fun j ↦ (Polynomial.qLinearizedMap E (Fintype.card F) g).eval (b j) := rfl

/-- Pointwise evaluation of `Gabidulin.qPolyEval b g` at coordinate $j \in \mathrm{Fin}\,n$. -/
@[simp, grind =]
theorem qPolyEval_apply (b : Module.Basis (Fin n) F E) (g : E[X]) (j : Fin n) :
    qPolyEval b g j = (Polynomial.qLinearizedMap E (Fintype.card F) g).eval (b j) := rfl

/-- Bundled $E$-linear evaluation map $g \mapsto \mathrm{qPolyEval}\ b\ g$ from $E[X]$ to $E^n$. -/
noncomputable def qPolyEvalLinearMap (b : Module.Basis (Fin n) F E) : E[X] →ₗ[E] (Fin n → E) where
  toFun := qPolyEval b
  map_add' g₁ g₂ := by ext j; simp [qPolyEval]
  map_smul' a g := by ext j; simp [qPolyEval]

/-- Explicit unfolding of `Gabidulin.qPolyEvalLinearMap`. -/
theorem qPolyEvalLinearMap_def (b : Module.Basis (Fin n) F E) :
    qPolyEvalLinearMap b =
      { toFun := qPolyEval b
        map_add' := fun g₁ g₂ ↦ by ext j; simp [qPolyEval]
        map_smul' := fun a g ↦ by ext j; simp [qPolyEval] } := rfl

/-- Applying `Gabidulin.qPolyEvalLinearMap b` evaluates `Gabidulin.qPolyEval b`. -/
@[simp, grind =]
theorem qPolyEvalLinearMap_apply (b : Module.Basis (Fin n) F E) (g : E[X]) :
    qPolyEvalLinearMap b g = qPolyEval b g := rfl

/-- The $k$-dimensional Gabidulin code $\mathcal{G}_k(b) \le E^n$ generated by evaluating
$|F|$-linearized polynomials $\mathcal{L}_{|F|}(g)$ with $\deg(g) < k$ along $b$. -/
noncomputable def gabidulinCode (b : Module.Basis (Fin n) F E) (k : ℕ) :
    Submodule E (Fin n → E) :=
  (Polynomial.degreeLT E k).map (qPolyEvalLinearMap b)

/-- Explicit unfolding of `Gabidulin.gabidulinCode`. -/
theorem gabidulinCode_def (b : Module.Basis (Fin n) F E) (k : ℕ) :
    gabidulinCode b k = (Polynomial.degreeLT E k).map (qPolyEvalLinearMap b) := rfl

/-- Membership in `Gabidulin.gabidulinCode b k` holds if and only if $v = \mathrm{qPolyEval}\ b\ g$
for some polynomial $g \in E[X]$ of degree strictly less than $k$. -/
@[simp, grind =]
theorem mem_gabidulinCode_iff (b : Module.Basis (Fin n) F E) {k : ℕ} {v : Fin n → E} :
    v ∈ gabidulinCode b k ↔ ∃ g : E[X], g.degree < k ∧ qPolyEval b g = v := by
  simp [gabidulinCode_def, Polynomial.mem_degreeLT]

/-- For $k = 0$, the Gabidulin code `Gabidulin.gabidulinCode b 0` is trivial (`⊥`). -/
@[simp]
theorem gabidulinCode_zero (b : Module.Basis (Fin n) F E) :
    gabidulinCode b 0 = ⊥ := by
  ext v
  simp only [mem_gabidulinCode_iff, Nat.cast_zero, Submodule.mem_bot]
  refine ⟨?_, fun hv ↦ ⟨0, by simp, by ext j; simp [hv, qPolyEval]⟩⟩
  rintro ⟨g, hg, rfl⟩
  have hg0 : g = 0 := by simpa using hg
  ext j; simp [hg0, qPolyEval]

/-- Gabidulin codes are monotone in the dimension parameter $k$. -/
theorem gabidulinCode_mono (b : Module.Basis (Fin n) F E) :
    Monotone (gabidulinCode b) := fun _ _ hk ↦
  Submodule.map_mono (Polynomial.degreeLT_mono hk)

private lemma finrank_rootSubmodule_le_of_natDegree_le {k : ℕ} (b : Module.Basis (Fin n) F E)
    {P : E[X]} (hP : P.IsQLinearized (Nat.card F)) (hP_ne : P ≠ 0)
    (hP_deg : P.natDegree ≤ Fintype.card F ^ (k - 1)) :
    Module.finrank F hP.rootSubmodule ≤ k - 1 := by
  classical
  have _ : Finite F := Finite.of_fintype F
  have _ : Module.Finite F E := Module.Finite.of_basis b
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let W := hP.rootSubmodule
  have _ : Finite W := Module.finite_of_finite F
  let _ : Fintype W := Fintype.ofFinite W
  let emb : W ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : Finset.univ.map emb ⊆ P.roots.toFinset := by
    intro x hx; obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    exact (hP.mem_rootSubmodule).mp w.property
  have hcard : q ^ Module.finrank F W ≤ q ^ (k - 1) := by
    calc q ^ Module.finrank F W = Fintype.card W :=
          (Module.card_eq_pow_finrank (K := F) (V := W)).symm
      _ = (Finset.univ.map emb).card := by simp
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ q ^ (k - 1) := hP_deg
  exact (Nat.pow_le_pow_iff_right hq).mp hcard

/-- Every nonzero codeword $v \in \mathcal{G}_k(b)$ (with $k \le n$) has rank weight at least
$n - k + 1$. -/
theorem le_basisRank_of_mem_gabidulinCode (b : Module.Basis (Fin n) F E) {k : ℕ} (hk : k ≤ n)
    {v : Fin n → E} (hv : v ∈ gabidulinCode b k) (hne : v ≠ 0) :
    n - k + 1 ≤ basisRank b v := by
  obtain ⟨g, hdeg, rfl⟩ := (mem_gabidulinCode_iff b).mp hv
  have hg : g ≠ 0 := by rintro rfl; apply hne; ext j; simp [qPolyEval]
  have hk1 : 1 ≤ k := by
    rcases eq_or_ne k 0 with rfl | hk0
    · cases hd : g.degree with
      | bot => exact (hg (Polynomial.degree_eq_bot.mp hd)).elim
      | coe d => rw [hd] at hdeg; exact absurd (WithBot.coe_lt_coe.mp hdeg) (Nat.not_lt_zero d)
    · omega
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let P := Polynomial.qLinearizedMap E q g
  have hP_ne : P ≠ 0 := (Polynomial.qLinearizedMap_eq_zero_iff hq).not.mpr hg
  have hgnat : g.natDegree < k := (Polynomial.natDegree_lt_iff_degree_lt hg).mpr hdeg
  have hP_deg : P.natDegree ≤ q ^ (k - 1) := by
    rw [Polynomial.natDegree_qLinearizedMap hq hg]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  let hP : P.IsQLinearized (Nat.card F) := by
    rw [Nat.card_eq_fintype_card]; exact Polynomial.isQLinearized_qLinearizedMap q g
  let W := hP.rootSubmodule
  have hW_dim : Module.finrank F W ≤ k - 1 :=
    finrank_rootSubmodule_le_of_natDegree_le b hP hP_ne hP_deg
  let Φ : (Fin n → F) →ₗ[F] E :=
    { toFun := fun c ↦ ∑ j : Fin n, c j • qPolyEval b g j
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by simp [Finset.smul_sum, smul_smul] }
  have hrange : LinearMap.range Φ = Submodule.span F (Set.range (qPolyEval b g)) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      change ∑ j : Fin n, c j • qPolyEval b g j ∈ _
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ (c j) (Submodule.subset_span (Set.mem_range_self j))
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; refine ⟨Pi.single j 1, ?_⟩; simp [Φ]
  have hker : LinearMap.ker Φ = W.comap b.equivFun.symm.toLinearMap := by
    ext c
    simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
    have hΦc : Φ c = hP.evalLinearMap (b.equivFun.symm c) := by
      change (∑ j : Fin n, c j • qPolyEval b g j) = _
      conv_rhs => rw [b.equivFun_symm_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hP.evalLinearMap_apply, qPolyEval_apply]
    rw [hΦc, hP.evalLinearMap_apply]
    exact hP.mem_rootSubmodule.symm
  have hker_dim : Module.finrank F (LinearMap.ker Φ) ≤ k - 1 := by
    rw [hker]
    have heq : W.comap b.equivFun.symm.toLinearMap = W.map b.equivFun.toLinearMap := by
      ext c; simp [Submodule.mem_comap]
    rw [heq, LinearEquiv.finrank_map_eq]; exact hW_dim
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange, ← basisRank_eq_finrank_span b, Module.finrank_fin_fun] at hrn
  omega

/-- For $k \le n$, the Gabidulin code `Gabidulin.gabidulinCode b k` has $E$-dimension $k$. -/
theorem finrank_gabidulinCode (b : Module.Basis (Fin n) F E) {k : ℕ} (hk : k ≤ n) :
    Module.finrank E (gabidulinCode b k) = k := by
  have _ : Module.Finite F E := Module.Finite.of_basis b
  let f : Polynomial.degreeLT E k →ₗ[E] (Fin n → E) :=
    (qPolyEvalLinearMap b).domRestrict (Polynomial.degreeLT E k)
  have hker_bot : LinearMap.ker f = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro ⟨g, hg_deg⟩ hg_ker; rw [Submodule.mk_eq_zero]; by_contra hg_ne
    have hdeg := Polynomial.mem_degreeLT.mp hg_deg
    have hk1 : 1 ≤ k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · have hg0 : g = 0 := by simpa using hdeg
        exact (hg_ne hg0).elim
      · omega
    let q := Fintype.card F
    have hq : 1 < q := Fintype.one_lt_card
    let P := Polynomial.qLinearizedMap E q g
    have hP_ne : P ≠ 0 := (Polynomial.qLinearizedMap_eq_zero_iff hq).not.mpr hg_ne
    have hgnat : g.natDegree < k := (Polynomial.natDegree_lt_iff_degree_lt hg_ne).mpr hdeg
    have hP_deg : P.natDegree ≤ q ^ (k - 1) := by
      rw [Polynomial.natDegree_qLinearizedMap hq hg_ne]
      exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
    let hP : P.IsQLinearized (Nat.card F) := by
      rw [Nat.card_eq_fintype_card]; exact Polynomial.isQLinearized_qLinearizedMap q g
    let W := hP.rootSubmodule
    have hW_top : W = ⊤ := by
      rw [eq_top_iff, ← b.span_eq, Submodule.span_le]; rintro _ ⟨j, rfl⟩
      change b j ∈ W; rw [hP.mem_rootSubmodule]; exact congrFun (LinearMap.mem_ker.mp hg_ker) j
    have hW_dim : Module.finrank F W ≤ k - 1 :=
      finrank_rootSubmodule_le_of_natDegree_le b hP hP_ne hP_deg
    rw [hW_top, finrank_top, Module.finrank_eq_card_basis b, Fintype.card_fin] at hW_dim; omega
  have _ : Module.Finite E (Polynomial.degreeLT E k) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv E k).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = gabidulinCode b k := by ext v; simp [f, gabidulinCode_def]
  rw [hrange, hker_bot, finrank_bot, add_zero] at hrn
  exact hrn.trans ((Polynomial.degreeLTEquiv E k).finrank_eq.trans (Module.finrank_fin_fun E))

/-- **MRD property of Gabidulin codes**: for $1 \le k \le n$, `Gabidulin.gabidulinCode b k` has
minimum rank distance $n - k + 1$. -/
theorem minRankDist_gabidulinCode (b : Module.Basis (Fin n) F E) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) :
    minRankDist b (gabidulinCode b k) = n - k + 1 := by
  have hne : gabidulinCode b k ≠ ⊥ := by
    intro hbot; have hdim := finrank_gabidulinCode b hkn; rw [hbot, finrank_bot] at hdim; omega
  apply le_antisymm
  · have hsing := finrank_add_minRankDist_le_add_one b hne
    rw [finrank_gabidulinCode b hkn] at hsing; omega
  · exact (le_minRankDist_iff b hne).mpr fun v hv hv0 ↦
      le_basisRank_of_mem_gabidulinCode b hkn hv hv0

end GabidulinCode

/-! ### 4. Trace-Orthogonal Normal Bases and Dual Gabidulin Codes -/

section TraceOrthogonalDuality

/-- An element $\alpha \in E$ generates a *trace-orthogonal normal basis* of $E / F$ if its
Frobenius orbit $(\alpha^{|F|^i})_{0 \le i < [E : F]}$ satisfies
$\mathrm{Tr}_{E / F}(\alpha^{|F|^i} \alpha^{|F|^j}) = \delta_{i, j}$. -/
def IsTraceOrthogonalNormalBasis (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (α : E) : Prop :=
  ∀ i j : Fin (Module.finrank F E),
    Algebra.trace F E
      (FiniteField.frobeniusOrbitTuple F E (Module.finrank F E) α i *
        FiniteField.frobeniusOrbitTuple F E (Module.finrank F E) α j) =
      if i = j then 1 else 0

/-- Explicit definitional unfolding of `Gabidulin.IsTraceOrthogonalNormalBasis`. -/
theorem isTraceOrthogonalNormalBasis_def (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (α : E) :
    IsTraceOrthogonalNormalBasis F α =
      (∀ i j : Fin (Module.finrank F E),
        Algebra.trace F E
          (FiniteField.frobeniusOrbitTuple F E (Module.finrank F E) α i *
            FiniteField.frobeniusOrbitTuple F E (Module.finrank F E) α j) =
          if i = j then 1 else 0) := rfl

/-- Equivalence characterization of `Gabidulin.IsTraceOrthogonalNormalBasis`. -/
@[simp, grind =]
theorem isTraceOrthogonalNormalBasis_iff {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {α : E} :
    IsTraceOrthogonalNormalBasis F α ↔
      ∀ i j : Fin (Module.finrank F E),
        Algebra.trace F E
          (FiniteField.frobeniusOrbitTuple F E (Module.finrank F E) α i *
            FiniteField.frobeniusOrbitTuple F E (Module.finrank F E) α j) =
          if i = j then 1 else 0 := Iff.rfl

/-- Every element generating a trace-orthogonal normal basis is a normal element. -/
theorem IsTraceOrthogonalNormalBasis.isNormalElement {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {α : E} (hα : IsTraceOrthogonalNormalBasis F α) :
    FiniteField.IsNormalElement F α := by
  rw [FiniteField.isNormalElement_def, Fintype.linearIndependent_iff]
  intro c hc i
  have htr := congrArg (fun x ↦ Algebra.trace F E
    (FiniteField.frobeniusOrbitTuple F E (Module.finrank F E) α i * x)) hc
  simp only [Finset.mul_sum, map_sum] at htr
  have hterm : ∀ j : Fin (Module.finrank F E),
      Algebra.trace F E
        (FiniteField.frobeniusOrbitTuple F E (Module.finrank F E) α i *
          c j • FiniteField.frobeniusOrbitTuple F E (Module.finrank F E) α j) =
      if i = j then c j else 0 := fun j ↦ by
    rw [Algebra.mul_smul_comm, map_smul, hα i j, smul_eq_mul]; split_ifs <;> simp
  simp_rw [hterm] at htr; simpa using htr

/-- The normal basis $(\alpha^{|F|^i})_{0 \le i < [E : F]}$ of $E / F$ generated by a
trace-orthogonal normal element $\alpha \in E$. -/
noncomputable def IsTraceOrthogonalNormalBasis.basis {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {α : E} (hα : IsTraceOrthogonalNormalBasis F α) :
    Module.Basis (Fin (Module.finrank F E)) F E :=
  hα.isNormalElement.basis F

/-- Explicit unfolding of `Gabidulin.IsTraceOrthogonalNormalBasis.basis`. -/
theorem IsTraceOrthogonalNormalBasis.basis_def {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {α : E} (hα : IsTraceOrthogonalNormalBasis F α) :
    hα.basis = hα.isNormalElement.basis F := rfl

/-- Pointwise value of `Gabidulin.IsTraceOrthogonalNormalBasis.basis` at index `i`. -/
@[simp, grind =]
theorem IsTraceOrthogonalNormalBasis.basis_apply {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] {α : E} (hα : IsTraceOrthogonalNormalBasis F α)
    (i : Fin (Module.finrank F E)) :
    hα.basis i = α ^ Fintype.card F ^ (i : ℕ) := by
  rw [hα.basis_def, FiniteField.IsNormalElement.basis_apply]

/-- Any Frobenius power $\alpha^{|F|^r}$ of a trace-orthogonal normal element $\alpha \in E$ again
generates a trace-orthogonal normal basis of $E / F$. -/
theorem IsTraceOrthogonalNormalBasis.frobeniusPow_isTraceOrthogonalNormalBasis {F E : Type*}
    [Field F] [Fintype F] [Field E] [Algebra F E] {α : E}
    (hα : IsTraceOrthogonalNormalBasis F α) (r : ℕ) :
    IsTraceOrthogonalNormalBasis F (α ^ Fintype.card F ^ r) := by
  rcases eq_or_ne (Module.finrank F E) 0 with h0 | hpos
  · intro i; exact Fin.elim0 (h0 ▸ i)
  · have _ : Module.Finite F E := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hpos)
    have _ : Finite E := Module.finite_of_finite F
    let _ : Fintype E := Fintype.ofFinite E
    let n := Module.finrank F E
    let q := Fintype.card F
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hpos
    have hqE : Fintype.card E = q ^ n := Module.card_eq_pow_finrank (K := F) (V := E)
    have hfix : α ^ q ^ n = α := by rw [← hqE]; exact FiniteField.pow_card α
    have hiter : ∀ k : ℕ, α ^ (q ^ n) ^ k = α := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, hfix]
    have hpow_mod : ∀ m : ℕ, α ^ q ^ m = α ^ q ^ (m % n) := fun m ↦ by
      have hdiv : q ^ m = q ^ (m % n) * (q ^ n) ^ (m / n) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      calc α ^ q ^ m = α ^ (q ^ (m % n) * (q ^ n) ^ (m / n)) := by rw [hdiv]
        _ = (α ^ (q ^ n) ^ (m / n)) ^ q ^ (m % n) := by rw [mul_comm, pow_mul]
        _ = α ^ q ^ (m % n) := by rw [hiter]
    intro i j
    let i' : Fin n := ⟨(r + i.val) % n, Nat.mod_lt _ hn_pos⟩
    let j' : Fin n := ⟨(r + j.val) % n, Nat.mod_lt _ hn_pos⟩
    have hi : FiniteField.frobeniusOrbitTuple F E n (α ^ q ^ r) i =
        FiniteField.frobeniusOrbitTuple F E n α i' := by
      simp only [FiniteField.frobeniusOrbitTuple_apply]; rw [← pow_mul, ← pow_add, hpow_mod]
    have hj : FiniteField.frobeniusOrbitTuple F E n (α ^ q ^ r) j =
        FiniteField.frobeniusOrbitTuple F E n α j' := by
      simp only [FiniteField.frobeniusOrbitTuple_apply]; rw [← pow_mul, ← pow_add, hpow_mod]
    have hij_iff : i' = j' ↔ i = j := by
      refine ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩
      have hmod : (r + i.val) % n = (r + j.val) % n := congrArg Fin.val heq
      let r' := r % n
      have hr' : r' < n := Nat.mod_lt r hn_pos
      have hred : ∀ x < n, (r' + x) % n = if r' + x < n then r' + x else r' + x - n := fun x hx ↦ by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hmod' : (r' + i.val) % n = (r' + j.val) % n := by simpa [r', Nat.add_mod_left] using hmod
      rw [hred i.val i.isLt, hred j.val j.isLt] at hmod'; split_ifs at hmod' <;> exact Fin.ext
          (by omega)
    change Algebra.trace F E
      (FiniteField.frobeniusOrbitTuple F E n (α ^ q ^ r) i *
        FiniteField.frobeniusOrbitTuple F E n (α ^ q ^ r) j) = if i = j then 1 else 0
    rw [hi, hj, hα i' j']
    by_cases hij : i = j
    · subst hij; simp [i', j']
    · have hij' : i' ≠ j' := mt hij_iff.mp hij; simp [hij, hij']

/-- The $F$-valued trace inner product $\langle u, v \rangle_{\mathrm{Tr}} =
\sum_{i = 0}^{n - 1} \mathrm{Tr}_{E / F}(u_i v_i)$ on $E^n$. -/
noncomputable def traceInner (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (u v : Fin n → E) : F :=
  ∑ i : Fin n, Algebra.trace F E (u i * v i)

/-- Explicit unfolding of `Gabidulin.traceInner`. -/
theorem traceInner_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (u v : Fin n → E) :
    traceInner F u v = ∑ i : Fin n, Algebra.trace F E (u i * v i) := rfl

/-- The trace-dual $C^{\perp_{\mathrm{Tr}}} = \{v \in E^n : \forall u \in C,\;
\langle u, v \rangle_{\mathrm{Tr}} = 0\}$ of an $E$-linear code $C \le E^n$. -/
noncomputable def traceDual (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : Submodule E (Fin n → E)) : Submodule E (Fin n → E) where
  carrier := {v : Fin n → E | ∀ u ∈ C, traceInner F u v = 0}
  zero_mem' _ _ := by simp [traceInner]
  add_mem' {v₁ v₂} hv₁ hv₂ u hu := by
    simp only [Set.mem_ofPred_eq, traceInner, Pi.add_apply, mul_add, map_add,
      Finset.sum_add_distrib] at hv₁ hv₂ ⊢
    rw [hv₁ u hu, hv₂ u hu, add_zero]
  smul_mem' a {v} hv u hu := by
    have h := hv (a • u) (C.smul_mem a hu)
    simp only [traceInner, Pi.smul_apply, smul_eq_mul] at h ⊢
    convert h using 3 with i; ring

/-- Explicit unfolding of `Gabidulin.traceDual`. -/
theorem traceDual_def (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : Submodule E (Fin n → E)) :
    traceDual F C =
      { carrier := {v : Fin n → E | ∀ u ∈ C, traceInner F u v = 0}
        zero_mem' := fun _ _ ↦ by simp [traceInner]
        add_mem' := fun {v₁ v₂} hv₁ hv₂ u hu ↦ by
          simp only [Set.mem_ofPred_eq, traceInner, Pi.add_apply, mul_add, map_add,
            Finset.sum_add_distrib] at hv₁ hv₂ ⊢
          rw [hv₁ u hu, hv₂ u hu, add_zero]
        smul_mem' := fun a {v} hv u hu ↦ by
          have h := hv (a • u) (C.smul_mem a hu)
          simp only [traceInner, Pi.smul_apply, smul_eq_mul] at h ⊢
          convert h using 3 with i; ring } := rfl

/-- Membership in `Gabidulin.traceDual F C` holds if and only if $v$ is trace-orthogonal to every
codeword $u \in C$. -/
@[simp, grind =]
theorem mem_traceDual_iff {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {C : Submodule E (Fin n → E)} {v : Fin n → E} :
    v ∈ traceDual F C ↔ ∀ u ∈ C, traceInner F u v = 0 := Iff.rfl

private lemma finrank_traceDual_eq (F : Type*) {E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {n : ℕ} (C : Submodule E (Fin n → E)) :
    Module.finrank F (traceDual F C) = n * Module.finrank F E - Module.finrank F C := by
  let bE : Module.Basis (Fin (Module.finrank F E)) F E := Module.finBasis F E
  have _ : Module.Finite F E := Module.Finite.of_basis bE
  let Ψ : (Fin n → E) →ₗ[F] Module.Dual F (Fin n → E) :=
    { toFun := fun v ↦
        { toFun := fun u ↦ traceInner F u v
          map_add' := fun _ _ ↦ by simp [traceInner, add_mul, map_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by
            simp [traceInner, Algebra.smul_mul_assoc, map_smul, Finset.mul_sum] }
      map_add' := fun _ _ ↦ by ext u; simp [traceInner, mul_add, map_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext u; simp [traceInner, Algebra.mul_smul_comm, map_smul, Finset.mul_sum] }
  have hΨ_inj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; ext i; by_contra hvi
    have hnot : ¬ ∀ x : E, Algebra.traceForm F E (v i) x = 0 :=
      mt (fun h0 ↦ (traceForm_nondegenerate F E).1 (v i) h0) hvi
    push Not at hnot; obtain ⟨x, hx⟩ := hnot; apply hx
    have h0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hv) (Pi.single i x)
    change traceInner F (Pi.single i x) v = 0 at h0
    rw [traceInner_def, Finset.sum_eq_single i] at h0
    · simpa [Pi.single_eq_same, Algebra.traceForm_apply, mul_comm] using h0
    · intro j _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro hi_mem
      exact absurd (Finset.mem_univ i) hi_mem
  let e : (Fin n → E) ≃ₗ[F] Module.Dual F (Fin n → E) := LinearEquiv.ofBijective Ψ
    ⟨hΨ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).mp hΨ_inj⟩
  have hmap : ((traceDual F C).restrictScalars F).map e.toLinearMap =
      (C.restrictScalars F).dualAnnihilator := by
    ext φ; simp only [Submodule.mem_map, Submodule.restrictScalars_mem, mem_traceDual_iff,
      LinearEquiv.coe_toLinearMap, Submodule.mem_dualAnnihilator]
    refine ⟨by rintro ⟨v, hv, rfl⟩ u hu; exact hv u hu, fun hφ ↦ ⟨e.symm φ, fun u hu ↦ ?_,
      e.apply_symm_apply φ⟩⟩
    have hval : e (e.symm φ) u = φ u := DFunLike.congr_fun (e.apply_symm_apply φ) u
    dsimp [e, Ψ] at hval; exact hval.trans (hφ u hu)
  have hfin_dual : Module.finrank F (traceDual F C) =
      Module.finrank F (C.restrictScalars F).dualAnnihilator := by
    rw [← hmap, LinearEquiv.finrank_map_eq]; rfl
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (C.restrictScalars F)
  have hdom : Module.finrank F (Fin n → E) = n * Module.finrank F E := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [hdom, ← hfin_dual] at hsum
  have hC_eq : Module.finrank F (C.restrictScalars F) = Module.finrank F C := rfl
  omega

/-- **Trace-orthogonality duality of Gabidulin codes**: if $\alpha \in E$ generates a
trace-orthogonal normal basis $b = (\alpha^{|F|^i})_{0 \le i < n}$ of $E / F$ with $n = [E : F]$
nonzero in $F$, then for every $0 \le r \le n$ the trace-dual of $\mathcal{G}_r(b)$ equals
$\mathcal{G}_{n - r}(b^{(r)})$ where $b^{(r)}$ is generated by $\alpha^{|F|^r}$. -/
theorem gabidulinCode_traceDual {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] {α : E} (hα : IsTraceOrthogonalNormalBasis F α)
    (hn : ((Module.finrank F E : ℕ) : F) ≠ 0) {r : ℕ} (hr : r ≤ Module.finrank F E) :
    traceDual F (gabidulinCode hα.basis r) =
      gabidulinCode (hα.frobeniusPow_isTraceOrthogonalNormalBasis r).basis
        (Module.finrank F E - r) := by
  have hn_ne : Module.finrank F E ≠ 0 := fun h0 ↦ hn (by simp [h0])
  have _ : Finite F := Finite.of_fintype F
  have _ : Module.Finite F E := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hn_ne)
  let _ : Fintype E := Fintype.ofFinite E
  let n := Module.finrank F E
  let q := Fintype.card F
  let b := hα.basis
  let b' := (hα.frobeniusPow_isTraceOrthogonalNormalBasis r).basis
  have hpow_n : ∀ x : E, x ^ q ^ n = x := fun x ↦ by
    have hqE : Fintype.card E = q ^ n := Module.card_eq_pow_finrank (K := F) (V := E)
    rw [← hqE]; exact FiniteField.pow_card x
  have htrace_pow : ∀ m : ℕ, ∀ x : E, Algebra.trace F E (x ^ q ^ m) = Algebra.trace F E x := by
    have hstep : ∀ x : E, Algebra.trace F E (x ^ q) = Algebra.trace F E x := fun x ↦ by
      apply (algebraMap F E).injective
      rw [FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow,
        Nat.card_eq_fintype_card]
      change ∑ i ∈ Finset.range n, (x ^ q) ^ q ^ i = ∑ i ∈ Finset.range n, x ^ q ^ i
      have h1 : ∑ i ∈ Finset.range n, (x ^ q) ^ q ^ i =
          ∑ i ∈ Finset.range n, x ^ q ^ (i + 1) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, ← pow_succ']
      rw [h1]
      have hn_sub : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn_sub]
      conv_rhs => rw [hn_sub]
      rw [Finset.sum_range_succ, Finset.sum_range_succ', pow_zero, pow_one, ← hn_sub, hpow_n]
    intro m x; induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_mul, ← ih]; exact hstep (x ^ q ^ m)
  have horth : gabidulinCode b' (n - r) ≤ traceDual F (gabidulinCode b r) := by
    intro v hv; rw [mem_traceDual_iff]; intro u hu
    obtain ⟨g, hg_deg, rfl⟩ := (mem_gabidulinCode_iff b).mp hu
    obtain ⟨h, hh_deg, rfl⟩ := (mem_gabidulinCode_iff b').mp hv
    have hg_sum : g = ∑ s : Fin r, C (g.coeff s) * X ^ (s : ℕ) := by
      simpa [Polynomial.degreeLTEquiv, Polynomial.C_mul_X_pow_eq_monomial] using
        ((Polynomial.degreeLTEquiv E r).symm_apply_apply
          ⟨g, Polynomial.mem_degreeLT.mpr hg_deg⟩).symm
    have hh_sum : h = ∑ t : Fin (n - r), C (h.coeff t) * X ^ (t : ℕ) := by
      simpa [Polynomial.degreeLTEquiv, Polynomial.C_mul_X_pow_eq_monomial] using
        ((Polynomial.degreeLTEquiv E (n - r)).symm_apply_apply
          ⟨h, Polynomial.mem_degreeLT.mpr hh_deg⟩).symm
    have hu_eval : ∀ j : Fin n, qPolyEval b g j =
        ∑ s : Fin r, g.coeff s * α ^ q ^ ((j : ℕ) + (s : ℕ)) := fun j ↦ by
      rw [qPolyEval_apply]; conv_lhs => rw [hg_sum]
      rw [map_sum, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Polynomial.qLinearizedMap_C_mul_X_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, b,
        IsTraceOrthogonalNormalBasis.basis, FiniteField.IsNormalElement.basis_apply]
      rw [← pow_mul, ← pow_add, add_comm (j : ℕ) (s : ℕ)]
    have hv_eval : ∀ j : Fin n, qPolyEval b' h j =
        ∑ t : Fin (n - r), h.coeff t * α ^ q ^ (r + (j : ℕ) + (t : ℕ)) := fun j ↦ by
      rw [qPolyEval_apply]; conv_lhs => rw [hh_sum]
      rw [map_sum, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [Polynomial.qLinearizedMap_C_mul_X_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, b',
        IsTraceOrthogonalNormalBasis.basis, FiniteField.IsNormalElement.basis_apply]
      rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]; congr 2; ring
    rw [traceInner_def]
    simp_rw [hu_eval, hv_eval, Finset.sum_mul, Finset.mul_sum, map_sum]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun t _ ↦ ?_
    let c := g.coeff s * h.coeff t
    let sFin : Fin n := ⟨s.val, by omega⟩
    let rtFin : Fin n := ⟨r + t.val, by omega⟩
    have hne_idx : sFin ≠ rtFin := fun heq ↦ by
      have := congrArg Fin.val heq; dsimp [sFin, rtFin] at this; omega
    have htr_zero : Algebra.trace F E
        (FiniteField.frobeniusOrbitTuple F E n α sFin *
          FiniteField.frobeniusOrbitTuple F E n α rtFin) = 0 := by
      rw [hα sFin rtFin, ite_eq_right hne_idx]
    have hshift : ∀ j : Fin n,
        Algebra.trace F E
          ((g.coeff s * α ^ q ^ ((j : ℕ) + (s : ℕ))) *
            (h.coeff t * α ^ q ^ (r + (j : ℕ) + (t : ℕ)))) =
        Algebra.trace F E
          (c ^ q ^ (n - (j : ℕ)) *
            (FiniteField.frobeniusOrbitTuple F E n α sFin *
              FiniteField.frobeniusOrbitTuple F E n α rtFin)) := fun j ↦ by
      have hterm_eq : (g.coeff s * α ^ q ^ ((j : ℕ) + (s : ℕ))) *
          (h.coeff t * α ^ q ^ (r + (j : ℕ) + (t : ℕ))) =
          c * (α ^ q ^ (s : ℕ) * α ^ q ^ (r + (t : ℕ))) ^ q ^ (j : ℕ) := by
        dsimp [c]; rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        have he1 : (j : ℕ) + (s : ℕ) = (s : ℕ) + (j : ℕ) := by omega
        have he2 : r + (j : ℕ) + (t : ℕ) = r + (t : ℕ) + (j : ℕ) := by omega
        rw [he1, he2]; ring
      have hpow_apply : (c ^ q ^ (n - (j : ℕ)) *
          (FiniteField.frobeniusOrbitTuple F E n α sFin *
            FiniteField.frobeniusOrbitTuple F E n α rtFin)) ^ q ^ (j : ℕ) =
          c * (α ^ q ^ (s : ℕ) * α ^ q ^ (r + (t : ℕ))) ^ q ^ (j : ℕ) := by
        rw [mul_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel j.isLt.le, hpow_n]
        simp only [FiniteField.frobeniusOrbitTuple_apply, sFin, rtFin, q]
      rw [hterm_eq, ← htrace_pow (j : ℕ) (c ^ q ^ (n - (j : ℕ)) *
        (FiniteField.frobeniusOrbitTuple F E n α sFin *
          FiniteField.frobeniusOrbitTuple F E n α rtFin)), hpow_apply]
    simp_rw [hshift]
    rw [← map_sum, ← Finset.sum_mul]
    have hsum_in_F : ∑ j : Fin n, c ^ q ^ (n - (j : ℕ)) =
        algebraMap F E (Algebra.trace F E c) := by
      rw [FiniteField.algebraMap_trace_eq_sum_pow]
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_ne
      let e : Fin n ≃ Fin n :=
        { toFun := fun j ↦ ⟨(n - j.val) % n, Nat.mod_lt _ hn_pos⟩
          invFun := fun j ↦ ⟨(n - j.val) % n, Nat.mod_lt _ hn_pos⟩
          left_inv := fun j ↦ by
            ext; dsimp only; rcases eq_or_ne j.val 0 with hj0 | hj_ne
            · simp [hj0]
            · have h1 : (n - j.val) % n = n - j.val := Nat.mod_eq_of_lt (by omega)
              rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
          right_inv := fun j ↦ by
            ext; dsimp only; rcases eq_or_ne j.val 0 with hj0 | hj_ne
            · simp [hj0]
            · have h1 : (n - j.val) % n = n - j.val := Nat.mod_eq_of_lt (by omega)
              rw [h1, Nat.mod_eq_of_lt (by omega)]; omega }
      have hterm_eq : ∀ j : Fin n, c ^ q ^ (n - (j : ℕ)) = c ^ q ^ (e j : ℕ) := fun j ↦ by
        dsimp [e]; rcases eq_or_ne j.val 0 with hj0 | hj_ne
        · simp [hj0, hpow_n]
        · rw [Nat.mod_eq_of_lt (by omega)]
      simp_rw [hterm_eq]
      rw [Equiv.sum_comp e (fun m : Fin n ↦ c ^ q ^ (m : ℕ)),
        Fin.sum_univ_eq_sum_range (fun i ↦ c ^ q ^ i), Nat.card_eq_fintype_card]
    rw [hsum_in_F, ← Algebra.smul_def, map_smul, htr_zero, smul_zero]
  have hfin_lhs : Module.finrank F (traceDual F (gabidulinCode b r)) = n * (n - r) := by
    rw [finrank_traceDual_eq]
    have hmul : Module.finrank F E * Module.finrank E (gabidulinCode b r) =
        Module.finrank F (gabidulinCode b r) := Module.finrank_mul_finrank F E (gabidulinCode b r)
    rw [finrank_gabidulinCode b hr] at hmul
    change n * n - Module.finrank F (gabidulinCode b r) = n * (n - r)
    rw [← hmul, Nat.mul_sub_left_distrib]
  have hfin_rhs : Module.finrank F (gabidulinCode b' (n - r)) = n * (n - r) := by
    have hmul : Module.finrank F E * Module.finrank E (gabidulinCode b' (n - r)) =
        Module.finrank F (gabidulinCode b' (n - r)) :=
      Module.finrank_mul_finrank F E (gabidulinCode b' (n - r))
    rw [finrank_gabidulinCode b' (Nat.sub_le n r)] at hmul; exact hmul.symm
  have heq_F := Submodule.eq_of_le_of_finrank_eq
    (show (gabidulinCode b' (n - r)).restrictScalars F ≤
      (traceDual F (gabidulinCode b r)).restrictScalars F from horth)
    (hfin_rhs.trans hfin_lhs.symm)
  ext v; exact (SetLike.ext_iff.mp heq_F v).symm

end TraceOrthogonalDuality

/-! ### 5. Concrete Non-Vacuity Witness -/

section ConcreteWitnesses

/-- Over $\mathbb{F}_2$, the cubic extension $\mathbb{F}_8 / \mathbb{F}_2$ admits a
trace-orthogonal normal basis (generated by any root of $X^3 + X^2 + 1$). -/
theorem exists_isTraceOrthogonalNormalBasis_zmod_two_fin_three :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E),
      Module.finrank (ZMod 2) E = 3 ∧ ∃ α : E, IsTraceOrthogonalNormalBasis (ZMod 2) α := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
    GaloisField.finrank 2 (by decide : 3 ≠ 0)
  refine ⟨GaloisField 2 3, inferInstance, inferInstance, inferInstance, hfin, ?_⟩
  let p : (ZMod 2)[X] := X ^ 3 + X ^ 2 + 1
  have h2_poly : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  have hdvd : p ∣ X ^ 2 ^ 3 - X := by
    refine ⟨(X ^ 3 + X + 1) * (X + 1) * X, ?_⟩
    have hdiff : X ^ 2 ^ 3 - X - p * ((X ^ 3 + X + 1) * (X + 1) * X) =
        -(2 * (X ^ 7 + X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + X ^ 2 + X)) := by dsimp [p]; ring
    rw [h2_poly, zero_mul, neg_zero, sub_eq_zero] at hdiff; exact hdiff
  have hsplits_big :
      ((X ^ 2 ^ 3 - X : (ZMod 2)[X]).map (algebraMap (ZMod 2) (GaloisField 2 3))).Splits :=
    Polynomial.SplittingField.splits (X ^ 2 ^ 3 - X : (ZMod 2)[X])
  have hsplits_p : (p.map (algebraMap (ZMod 2) (GaloisField 2 3))).Splits :=
    hsplits_big.of_dvd
      (by
        rw [Polynomial.map_ne_zero_iff (algebraMap (ZMod 2) (GaloisField 2 3)).injective]
        exact Polynomial.X_pow_sub_X_ne_zero (by decide : 1 < 2 ^ 3))
      (Polynomial.map_dvd (algebraMap (ZMod 2) (GaloisField 2 3)) hdvd)
  have hp_deg : (p.map (algebraMap (ZMod 2) (GaloisField 2 3))).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    have hdeg3 : p.natDegree = 3 := by dsimp [p]; compute_degree!
    have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hdeg3
    rw [Polynomial.degree_eq_natDegree hp_ne, hdeg3]; decide
  obtain ⟨α, hα_root⟩ := Polynomial.Splits.exists_eval_eq_zero hsplits_p hp_deg
  rw [Polynomial.eval_map, ← Polynomial.aeval_def] at hα_root
  have hα_poly : α ^ 3 + α ^ 2 + 1 = 0 := by simpa [p] using hα_root
  have h2E : (2 : GaloisField 2 3) = 0 := CharTwo.two_eq_zero
  have hα3 : α ^ 3 = α ^ 2 + 1 := by linear_combination hα_poly - (α ^ 2 + 1) * h2E
  have hα4 : α ^ 4 = α ^ 2 + α + 1 := by
    calc α ^ 4 = (α ^ 2 + 1) * α := by rw [← hα3]; ring
      _ = (α ^ 2 + 1) + α := by ring_nf; rw [hα3]; ring
      _ = α ^ 2 + α + 1 := by ring
  have hα5 : α ^ 5 = α + 1 := by
    calc α ^ 5 = (α ^ 2 + α + 1) * α := by rw [← hα4]; ring
      _ = (α ^ 2 + 1) + α ^ 2 + α := by ring_nf; rw [hα3]; ring
      _ = α + 1 + 2 * α ^ 2 := by ring
      _ = α + 1 := by rw [h2E]; ring
  have hα6 : α ^ 6 = α ^ 2 + α := by
    calc α ^ 6 = (α + 1) * α := by rw [← hα5]; ring
      _ = α ^ 2 + α := by ring
  have hα8 : α ^ 8 = α := by
    calc α ^ 8 = (α ^ 2 + α) * α ^ 2 := by rw [← hα6]; ring
      _ = (α ^ 2 + α + 1) + (α ^ 2 + 1) := by ring_nf; rw [hα4, hα3]; ring
      _ = α + 2 * (α ^ 2 + 1) := by ring
      _ = α := by rw [h2E]; ring
  have htr_formula : ∀ x : GaloisField 2 3,
      algebraMap (ZMod 2) (GaloisField 2 3) (Algebra.trace (ZMod 2) (GaloisField 2 3) x) =
        x + x ^ 2 + x ^ 4 := fun x ↦ by
    rw [FiniteField.algebraMap_trace_eq_sum_pow, hfin, Nat.card_eq_fintype_card, ZMod.card]
    simp [Finset.sum_range_succ, add_assoc]
  have htr_one : Algebra.trace (ZMod 2) (GaloisField 2 3) 1 = 1 := by
    apply (algebraMap (ZMod 2) (GaloisField 2 3)).injective; rw [htr_formula, map_one]
    calc (1 : GaloisField 2 3) + 1 ^ 2 + 1 ^ 4 = 1 + 2 := by ring
      _ = 1 := by rw [h2E]; ring
  have htr_α : Algebra.trace (ZMod 2) (GaloisField 2 3) α = 1 := by
    apply (algebraMap (ZMod 2) (GaloisField 2 3)).injective; rw [htr_formula, map_one]
    calc α + α ^ 2 + α ^ 4 = 1 + 2 * (α ^ 2 + α) := by rw [hα4]; ring
      _ = 1 := by rw [h2E]; ring
  have htr_α2 : Algebra.trace (ZMod 2) (GaloisField 2 3) (α ^ 2) = 1 := by
    apply (algebraMap (ZMod 2) (GaloisField 2 3)).injective; rw [htr_formula, map_one]
    have h4 : (α ^ 2) ^ 2 = α ^ 4 := by ring
    have h8 : (α ^ 2) ^ 4 = α ^ 8 := by ring
    rw [h4, h8, hα4, hα8]
    calc α ^ 2 + (α ^ 2 + α + 1) + α = 1 + 2 * (α ^ 2 + α) := by ring
      _ = 1 := by rw [h2E]; ring
  have htr_α3 : Algebra.trace (ZMod 2) (GaloisField 2 3) (α ^ 3) = 0 := by
    rw [hα3, map_add, htr_α2, htr_one]; rfl
  have htr_α4 : Algebra.trace (ZMod 2) (GaloisField 2 3) (α ^ 4) = 1 := by
    rw [hα4, map_add, map_add, htr_α2, htr_α, htr_one]; rfl
  have htr_α5 : Algebra.trace (ZMod 2) (GaloisField 2 3) (α ^ 5) = 0 := by
    rw [hα5, map_add, htr_α, htr_one]; rfl
  have htr_α6 : Algebra.trace (ZMod 2) (GaloisField 2 3) (α ^ 6) = 0 := by
    rw [hα6, map_add, htr_α2, htr_α]; rfl
  have hstep : ∀ a b : Fin 3,
      Algebra.trace (ZMod 2) (GaloisField 2 3) (α ^ 2 ^ (a : ℕ) * α ^ 2 ^ (b : ℕ)) =
        if a = b then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.reduceEq, ↓reduceIte, Fin.zero_eta, Fin.isValue, pow_zero,
        pow_one, Fin.mk_one, Nat.reducePow, Fin.reduceFinMk]
    · rw [show α * α = α ^ 2 by ring]; exact htr_α2
    · rw [show α * α ^ 2 = α ^ 3 by ring]; exact htr_α3
    · rw [show α * α ^ 4 = α ^ 5 by ring]; exact htr_α5
    · rw [show α ^ 2 * α = α ^ 3 by ring]; exact htr_α3
    · rw [show α ^ 2 * α ^ 2 = α ^ 4 by ring]; exact htr_α4
    · rw [show α ^ 2 * α ^ 4 = α ^ 6 by ring]; exact htr_α6
    · rw [show α ^ 4 * α = α ^ 5 by ring]; exact htr_α5
    · rw [show α ^ 4 * α ^ 2 = α ^ 6 by ring]; exact htr_α6
    · rw [show α ^ 4 * α ^ 4 = α ^ 8 by ring, hα8]; exact htr_α
  refine ⟨α, fun i j ↦ ?_⟩
  simp only [FiniteField.frobeniusOrbitTuple_apply, ZMod.card]
  have hi : Fin.cast hfin i = Fin.cast hfin j ↔ i = j :=
    ⟨fun h ↦ Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) h), fun h ↦ by subst h; rfl⟩
  simpa [hi] using hstep (Fin.cast hfin i) (Fin.cast hfin j)

private lemma trace_mul_of_sup_eq_top {F L : Type*} [Field F] [Field L] [Finite L]
    [Algebra F L] {E₁ E₂ : IntermediateField F L}
    (hcop : Nat.Coprime (Module.finrank F E₁) (Module.finrank F E₂))
    (hsup : E₁ ⊔ E₂ = ⊤) (x : E₁) (y : E₂) :
    Algebra.trace F L ((x : L) * (y : L)) = Algebra.trace F E₁ x * Algebra.trace F E₂ y := by
  let _ : FiniteDimensional F L := Module.finite_of_finrank_pos Module.finrank_pos
  let _ : FiniteDimensional F E₁ := Module.finite_of_finrank_pos Module.finrank_pos
  let _ : FiniteDimensional F E₂ := Module.finite_of_finrank_pos Module.finrank_pos
  let _ : FiniteDimensional E₁ L := Module.finite_of_finrank_pos Module.finrank_pos
  have hdisj : E₁.LinearDisjoint E₂ := (IntermediateField.linearDisjoint_iff_coprime E₁ E₂).mpr hcop
  have hsub : E₁.toSubalgebra.LinearDisjoint E₂.toSubalgebra :=
    (IntermediateField.linearDisjoint_iff' (A := E₁) (B := E₂)).mp hdisj
  have hsup_alg : E₁.toSubalgebra ⊔ E₂.toSubalgebra = ⊤ := by
    have h1 := congrArg IntermediateField.toSubalgebra hsup
    rwa [IntermediateField.sup_toSubalgebra_of_left] at h1
  let b₂ : Module.Basis (Fin (Module.finrank F E₂)) F E₂.toSubalgebra :=
    Module.finBasis F E₂.toSubalgebra
  let bL : Module.Basis (Fin (Module.finrank F E₂)) E₁.toSubalgebra L :=
    hsub.basisOfBasisRight hsup_alg b₂
  have htr_y : Algebra.trace E₁ L (y : L) = algebraMap F E₁ (Algebra.trace F E₂ y) := by
    change Algebra.trace E₁.toSubalgebra L (algebraMap E₂.toSubalgebra L y) =
      algebraMap F E₁.toSubalgebra (Algebra.trace F E₂.toSubalgebra y)
    rw [Algebra.trace_eq_matrix_trace bL,
      hsub.leftMulMatrix_basisOfBasisRight_algebraMap hsup_alg b₂ y,
      Algebra.trace_eq_matrix_trace b₂, Matrix.trace, Matrix.trace, map_sum]
    rfl
  calc Algebra.trace F L ((x : L) * (y : L))
      = Algebra.trace F E₁ (Algebra.trace E₁ L (x • (y : L))) :=
        (Algebra.trace_trace (R := F) (S := E₁) (T := L) ((x : L) * (y : L))).symm
    _ = Algebra.trace F E₁ (x * Algebra.trace E₁ L (y : L)) := by rw [map_smul, smul_eq_mul]
    _ = Algebra.trace F E₁ (Algebra.trace F E₂ y • x) := by
        rw [htr_y, mul_comm, Algebra.smul_def]
    _ = Algebra.trace F E₁ x * Algebra.trace F E₂ y := by
        rw [map_smul, smul_eq_mul, mul_comm]

/-- **Coprime compositum of trace-orthogonal normal bases**: if $E_1, E_2$ are intermediate fields
of a finite extension $L / F$ with coprime degrees $[E_1 : F]$ and $[E_2 : F]$ whose compositum is
$E_1 \sqcup E_2 = L$, and $\alpha_1 \in E_1$, $\alpha_2 \in E_2$ generate trace-orthogonal normal
bases of $E_1 / F$ and $E_2 / F$, then $\alpha_1 \alpha_2 \in L$ generates a trace-orthogonal
normal basis of $L / F$. -/
theorem IsTraceOrthogonalNormalBasis.mul_of_coprime_finrank {F L : Type*} [Field F] [Fintype F]
    [Field L] [Finite L] [Algebra F L] {E₁ E₂ : IntermediateField F L}
    (hcop : Nat.Coprime (Module.finrank F E₁) (Module.finrank F E₂))
    (hsup : E₁ ⊔ E₂ = ⊤) {α₁ : E₁} {α₂ : E₂}
    (hα₁ : IsTraceOrthogonalNormalBasis F α₁) (hα₂ : IsTraceOrthogonalNormalBasis F α₂) :
    IsTraceOrthogonalNormalBasis F ((α₁ : L) * (α₂ : L)) := by
  let _ : Fintype E₁ := Fintype.ofFinite E₁
  let _ : Fintype E₂ := Fintype.ofFinite E₂
  let n₁ := Module.finrank F E₁
  let n₂ := Module.finrank F E₂
  let n := Module.finrank F L
  let q := Fintype.card F
  have hn₁_pos : 0 < n₁ := Module.finrank_pos
  have hn₂_pos : 0 < n₂ := Module.finrank_pos
  have hn_eq : n = n₁ * n₂ := by
    have htop : Module.finrank F ↥(⊤ : IntermediateField F L) = n :=
      LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    rw [← htop, ← hsup, IntermediateField.finrank_sup_eq_lcm, hcop.lcm_eq_mul]
  have hpow₁ : ∀ m : ℕ, α₁ ^ q ^ m = α₁ ^ q ^ (m % n₁) := fun m ↦ by
    have hqE : Fintype.card E₁ = q ^ n₁ := Module.card_eq_pow_finrank (K := F) (V := E₁)
    have hfix : α₁ ^ q ^ n₁ = α₁ := by rw [← hqE]; exact FiniteField.pow_card α₁
    have hiter : ∀ k : ℕ, α₁ ^ (q ^ n₁) ^ k = α₁ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, hfix]
    have hdiv : q ^ m = q ^ (m % n₁) * (q ^ n₁) ^ (m / n₁) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [hdiv, mul_comm (q ^ (m % n₁)), pow_mul, hiter]
  have hpow₂ : ∀ m : ℕ, α₂ ^ q ^ m = α₂ ^ q ^ (m % n₂) := fun m ↦ by
    have hqE : Fintype.card E₂ = q ^ n₂ := Module.card_eq_pow_finrank (K := F) (V := E₂)
    have hfix : α₂ ^ q ^ n₂ = α₂ := by rw [← hqE]; exact FiniteField.pow_card α₂
    have hiter : ∀ k : ℕ, α₂ ^ (q ^ n₂) ^ k = α₂ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, hfix]
    have hdiv : q ^ m = q ^ (m % n₂) * (q ^ n₂) ^ (m / n₂) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [hdiv, mul_comm (q ^ (m % n₂)), pow_mul, hiter]
  intro i j
  let i₁ : Fin n₁ := ⟨i.val % n₁, Nat.mod_lt _ hn₁_pos⟩
  let j₁ : Fin n₁ := ⟨j.val % n₁, Nat.mod_lt _ hn₁_pos⟩
  let i₂ : Fin n₂ := ⟨i.val % n₂, Nat.mod_lt _ hn₂_pos⟩
  let j₂ : Fin n₂ := ⟨j.val % n₂, Nat.mod_lt _ hn₂_pos⟩
  have horb : ∀ k : Fin n,
      FiniteField.frobeniusOrbitTuple F L n ((α₁ : L) * (α₂ : L)) k =
        ((FiniteField.frobeniusOrbitTuple F E₁ n₁ α₁ ⟨k.val % n₁, Nat.mod_lt _ hn₁_pos⟩ : E₁) : L) *
          ((FiniteField.frobeniusOrbitTuple F E₂ n₂ α₂
            ⟨k.val % n₂, Nat.mod_lt _ hn₂_pos⟩ : E₂) : L) := fun k ↦ by
    simp only [FiniteField.frobeniusOrbitTuple_apply, mul_pow]
    rw [← IntermediateField.coe_pow, ← IntermediateField.coe_pow]
    change (↑(α₁ ^ q ^ k.val) : L) * ↑(α₂ ^ q ^ k.val) =
      ↑(α₁ ^ q ^ (k.val % n₁)) * ↑(α₂ ^ q ^ (k.val % n₂))
    rw [hpow₁ k.val, hpow₂ k.val]
  change Algebra.trace F L
    (FiniteField.frobeniusOrbitTuple F L n ((α₁ : L) * (α₂ : L)) i *
      FiniteField.frobeniusOrbitTuple F L n ((α₁ : L) * (α₂ : L)) j) = if i = j then 1 else 0
  rw [horb i, horb j]
  have hrearrange :
      (((FiniteField.frobeniusOrbitTuple F E₁ n₁ α₁ i₁ : E₁) : L) *
          ((FiniteField.frobeniusOrbitTuple F E₂ n₂ α₂ i₂ : E₂) : L)) *
        (((FiniteField.frobeniusOrbitTuple F E₁ n₁ α₁ j₁ : E₁) : L) *
          ((FiniteField.frobeniusOrbitTuple F E₂ n₂ α₂ j₂ : E₂) : L)) =
      (((FiniteField.frobeniusOrbitTuple F E₁ n₁ α₁ i₁ *
          FiniteField.frobeniusOrbitTuple F E₁ n₁ α₁ j₁ : E₁) : L) *
        ((FiniteField.frobeniusOrbitTuple F E₂ n₂ α₂ i₂ *
          FiniteField.frobeniusOrbitTuple F E₂ n₂ α₂ j₂ : E₂) : L)) := by
    push_cast; ring
  rw [hrearrange, trace_mul_of_sup_eq_top hcop hsup, hα₁ i₁ j₁, hα₂ i₂ j₂]
  have hcrt : i₁ = j₁ ∧ i₂ = j₂ ↔ i = j := by
    refine ⟨fun ⟨h1, h2⟩ ↦ Fin.ext ?_, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
    have hm1 : i.val ≡ j.val [MOD n₁] := congrArg Fin.val h1
    have hm2 : i.val ≡ j.val [MOD n₂] := congrArg Fin.val h2
    have hmul_mod : i.val ≡ j.val [MOD n₁ * n₂] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
    have hi_lt : i.val < n₁ * n₂ := hn_eq ▸ i.isLt
    have hj_lt : j.val < n₁ * n₂ := hn_eq ▸ j.isLt
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] using hmul_mod
  by_cases hij : i = j
  · obtain ⟨h1, h2⟩ := hcrt.mpr hij
    simp [hij, h1, h2]
  · have hnot : ¬ (i₁ = j₁ ∧ i₂ = j₂) := mt hcrt.mp hij
    by_cases h1 : i₁ = j₁
    · have h2 : i₂ ≠ j₂ := fun h2 ↦ hnot ⟨h1, h2⟩
      simp [hij, h1, h2]
    · simp [hij, h1]

/-- Over $\mathbb{F}_2$, the degree-$7$ extension $\mathbb{F}_{128} / \mathbb{F}_2$ admits a
trace-orthogonal normal basis (generated by any root of $X^7 + X^6 + X^4 + X + 1$). -/
theorem exists_isTraceOrthogonalNormalBasis_zmod_two_fin_seven :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E),
      Module.finrank (ZMod 2) E = 7 ∧ ∃ α : E, IsTraceOrthogonalNormalBasis (ZMod 2) α := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 7) := Fintype.ofFinite (GaloisField 2 7)
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 7) = 7 :=
    GaloisField.finrank 2 (by decide : 7 ≠ 0)
  refine ⟨GaloisField 2 7, inferInstance, inferInstance, inferInstance, hfin, ?_⟩
  let p : (ZMod 2)[X] := X ^ 7 + X ^ 6 + X ^ 4 + X + 1
  have hdvd : p ∣ X ^ 2 ^ 7 - X := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X]
    let β : AdjoinRoot p := AdjoinRoot.root p
    change β ^ 2 ^ 7 - β = 0
    have hβ_poly : β ^ 7 + β ^ 6 + β ^ 4 + β + 1 = 0 := by
      have hm : AdjoinRoot.mk p (X ^ 7 + X ^ 6 + X ^ 4 + X + 1) = 0 := AdjoinRoot.mk_self
      simpa [β, AdjoinRoot.mk_X] using hm
    have h2R : (2 : AdjoinRoot p) = 0 := by
      have h2z : (2 : ZMod 2) = 0 := by decide
      simpa [map_ofNat] using congrArg (AdjoinRoot.of p) h2z
    have hb7 : β ^ 7 = β ^ 6 + β ^ 4 + β + 1 := by
      linear_combination hβ_poly - (β ^ 6 + β ^ 4 + β + 1) * h2R
    have hb8 : β ^ 8 = β ^ 6 + β ^ 5 + β ^ 4 + β ^ 2 + 1 := by
      calc β ^ 8 = β ^ 7 * β := by ring
        _ = β ^ 6 + β ^ 5 + β ^ 4 + β ^ 2 + 1 + 2 * β := by rw [hb7]; ring_nf; rw [hb7]; ring
        _ = β ^ 6 + β ^ 5 + β ^ 4 + β ^ 2 + 1 := by rw [h2R]; ring
    have hb9 : β ^ 9 = β ^ 5 + β ^ 4 + β ^ 3 + 1 := by
      calc β ^ 9 = β ^ 8 * β := by ring
        _ = β ^ 5 + β ^ 4 + β ^ 3 + 1 + 2 * (β ^ 6 + β) := by rw [hb8]; ring_nf; rw [hb7]; ring
        _ = β ^ 5 + β ^ 4 + β ^ 3 + 1 := by rw [h2R]; ring
    have hb10 : β ^ 10 = β ^ 6 + β ^ 5 + β ^ 4 + β := by
      calc β ^ 10 = β ^ 9 * β := by ring
        _ = β ^ 6 + β ^ 5 + β ^ 4 + β := by rw [hb9]; ring
    have hb12 : β ^ 12 = β ^ 6 + β ^ 5 + β ^ 3 + β ^ 2 + β := by
      calc β ^ 12 = β ^ 8 + β ^ 7 + β ^ 6 + β ^ 3 := by
            rw [show β ^ 12 = β ^ 10 * β ^ 2 by ring, hb10]; ring
        _ = β ^ 6 + β ^ 5 + β ^ 3 + β ^ 2 + β + 2 * (β ^ 6 + β ^ 4 + 1) := by rw [hb8, hb7]; ring
        _ = β ^ 6 + β ^ 5 + β ^ 3 + β ^ 2 + β := by rw [h2R]; ring
    have hbsq : ∀ a b : AdjoinRoot p, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
      calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
        _ = a ^ 2 + b ^ 2 := by rw [h2R]; ring
    have hb16 : β ^ 16 = β ^ 6 + β ^ 5 + β ^ 4 + β ^ 3 := by
      calc β ^ 16 = β ^ 12 + β ^ 10 + β ^ 8 + β ^ 4 + 1 := by
            conv_lhs => rw [show β ^ 16 = (β ^ 8) ^ 2 by ring, hb8, hbsq, hbsq, hbsq, hbsq]
            ring
        _ = β ^ 6 + β ^ 5 + β ^ 4 + β ^ 3 + 2 * (β ^ 6 + β ^ 5 + β ^ 4 + β ^ 2 + β + 1) := by
            rw [hb12, hb10, hb8]; ring
        _ = β ^ 6 + β ^ 5 + β ^ 4 + β ^ 3 := by rw [h2R]; ring
    have hb32 : β ^ 32 = β ^ 5 + β ^ 3 + 1 := by
      calc β ^ 32 = β ^ 12 + β ^ 10 + β ^ 8 + β ^ 6 := by
            conv_lhs => rw [show β ^ 32 = (β ^ 16) ^ 2 by ring, hb16, hbsq, hbsq, hbsq]
            ring
        _ = β ^ 5 + β ^ 3 + 1 + 2 * (2 * β ^ 6 + β ^ 5 + β ^ 4 + β ^ 2 + β) := by
            rw [hb12, hb10, hb8]; ring
        _ = β ^ 5 + β ^ 3 + 1 := by rw [h2R]; ring
    have hb64 : β ^ 64 = β ^ 5 + β ^ 4 + β + 1 := by
      calc β ^ 64 = β ^ 10 + β ^ 6 + 1 := by
            conv_lhs => rw [show β ^ 64 = (β ^ 32) ^ 2 by ring, hb32, hbsq, hbsq]
            ring
        _ = β ^ 5 + β ^ 4 + β + 1 + 2 * β ^ 6 := by rw [hb10]; ring
        _ = β ^ 5 + β ^ 4 + β + 1 := by rw [h2R]; ring
    have hb128 : β ^ 2 ^ 7 = β := by
      calc β ^ 2 ^ 7 = β ^ 10 + β ^ 8 + β ^ 2 + 1 := by
            conv_lhs => rw [show β ^ 2 ^ 7 = (β ^ 64) ^ 2 by ring, hb64, hbsq, hbsq, hbsq]
            ring
        _ = β + 2 * (β ^ 6 + β ^ 5 + β ^ 4 + β ^ 2 + 1) := by rw [hb10, hb8]; ring
        _ = β := by rw [h2R]; ring
    rw [hb128, sub_self]
  have hsplits_big :
      ((X ^ 2 ^ 7 - X : (ZMod 2)[X]).map (algebraMap (ZMod 2) (GaloisField 2 7))).Splits :=
    Polynomial.SplittingField.splits (X ^ 2 ^ 7 - X : (ZMod 2)[X])
  have hsplits_p : (p.map (algebraMap (ZMod 2) (GaloisField 2 7))).Splits :=
    hsplits_big.of_dvd
      (by
        rw [Polynomial.map_ne_zero_iff (algebraMap (ZMod 2) (GaloisField 2 7)).injective]
        exact Polynomial.X_pow_sub_X_ne_zero (by decide : 1 < 2 ^ 7))
      (Polynomial.map_dvd (algebraMap (ZMod 2) (GaloisField 2 7)) hdvd)
  have hp_deg_ne : (p.map (algebraMap (ZMod 2) (GaloisField 2 7))).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    have hdeg7 : p.natDegree = 7 := by dsimp [p]; compute_degree!
    have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hdeg7
    rw [Polynomial.degree_eq_natDegree hp_ne, hdeg7]; decide
  obtain ⟨α, hα_root⟩ := Polynomial.Splits.exists_eval_eq_zero hsplits_p hp_deg_ne
  rw [Polynomial.eval_map, ← Polynomial.aeval_def] at hα_root
  have hα_poly : α ^ 7 + α ^ 6 + α ^ 4 + α + 1 = 0 := by simpa [p] using hα_root
  have h2E : (2 : GaloisField 2 7) = 0 := CharTwo.two_eq_zero
  have hα7 : α ^ 7 = α ^ 6 + α ^ 4 + α + 1 := by
    linear_combination hα_poly - (α ^ 6 + α ^ 4 + α + 1) * h2E
  have hα8 : α ^ 8 = α ^ 6 + α ^ 5 + α ^ 4 + α ^ 2 + 1 := by
    calc α ^ 8 = α ^ 7 * α := by ring
      _ = α ^ 6 + α ^ 5 + α ^ 4 + α ^ 2 + 1 + 2 * α := by rw [hα7]; ring_nf; rw [hα7]; ring
      _ = α ^ 6 + α ^ 5 + α ^ 4 + α ^ 2 + 1 := by rw [h2E]; ring
  have hα9 : α ^ 9 = α ^ 5 + α ^ 4 + α ^ 3 + 1 := by
    calc α ^ 9 = α ^ 8 * α := by ring
      _ = α ^ 5 + α ^ 4 + α ^ 3 + 1 + 2 * (α ^ 6 + α) := by rw [hα8]; ring_nf; rw [hα7]; ring
      _ = α ^ 5 + α ^ 4 + α ^ 3 + 1 := by rw [h2E]; ring
  have hα10 : α ^ 10 = α ^ 6 + α ^ 5 + α ^ 4 + α := by
    calc α ^ 10 = α ^ 9 * α := by ring
      _ = α ^ 6 + α ^ 5 + α ^ 4 + α := by rw [hα9]; ring
  have hα12 : α ^ 12 = α ^ 6 + α ^ 5 + α ^ 3 + α ^ 2 + α := by
    calc α ^ 12 = α ^ 8 + α ^ 7 + α ^ 6 + α ^ 3 := by
          rw [show α ^ 12 = α ^ 10 * α ^ 2 by ring, hα10]; ring
      _ = α ^ 6 + α ^ 5 + α ^ 3 + α ^ 2 + α + 2 * (α ^ 6 + α ^ 4 + 1) := by rw [hα8, hα7]; ring
      _ = α ^ 6 + α ^ 5 + α ^ 3 + α ^ 2 + α := by rw [h2E]; ring
  have hsq : ∀ a b : GaloisField 2 7, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h2E]; ring
  have hα16 : α ^ 16 = α ^ 6 + α ^ 5 + α ^ 4 + α ^ 3 := by
    have hexp : α ^ 16 = α ^ 12 + α ^ 10 + α ^ 8 + α ^ 4 + 1 := by
      conv_lhs => rw [show α ^ 16 = (α ^ 8) ^ 2 by ring, hα8, hsq, hsq, hsq, hsq]
      ring
    calc α ^ 16 = α ^ 12 + α ^ 10 + α ^ 8 + α ^ 4 + 1 := hexp
      _ = α ^ 6 + α ^ 5 + α ^ 4 + α ^ 3 + 2 * (α ^ 6 + α ^ 5 + α ^ 4 + α ^ 2 + α + 1) := by
          rw [hα12, hα10, hα8]; ring
      _ = α ^ 6 + α ^ 5 + α ^ 4 + α ^ 3 := by rw [h2E]; ring
  have hα32 : α ^ 32 = α ^ 5 + α ^ 3 + 1 := by
    have hexp : α ^ 32 = α ^ 12 + α ^ 10 + α ^ 8 + α ^ 6 := by
      rw [show α ^ 32 = (α ^ 16) ^ 2 by ring, hα16, hsq, hsq, hsq]
      ring
    calc α ^ 32 = α ^ 12 + α ^ 10 + α ^ 8 + α ^ 6 := hexp
      _ = α ^ 5 + α ^ 3 + 1 + 2 * (2 * α ^ 6 + α ^ 5 + α ^ 4 + α ^ 2 + α) := by
          rw [hα12, hα10, hα8]; ring
      _ = α ^ 5 + α ^ 3 + 1 := by rw [h2E]; ring
  have hα64 : α ^ 64 = α ^ 5 + α ^ 4 + α + 1 := by
    have hexp : α ^ 64 = α ^ 10 + α ^ 6 + 1 := by
      rw [show α ^ 64 = (α ^ 32) ^ 2 by ring, hα32, hsq, hsq]
      ring
    calc α ^ 64 = α ^ 10 + α ^ 6 + 1 := hexp
      _ = α ^ 5 + α ^ 4 + α + 1 + 2 * α ^ 6 := by rw [hα10]; ring
      _ = α ^ 5 + α ^ 4 + α + 1 := by rw [h2E]; ring
  have htr_formula : ∀ x : GaloisField 2 7,
      algebraMap (ZMod 2) (GaloisField 2 7) (Algebra.trace (ZMod 2) (GaloisField 2 7) x) =
        x + x ^ 2 + x ^ 4 + x ^ 8 + x ^ 16 + x ^ 32 + x ^ 64 := fun x ↦ by
    rw [FiniteField.algebraMap_trace_eq_sum_pow, hfin, Nat.card_eq_fintype_card, ZMod.card]
    simp [Finset.sum_range_succ, add_assoc]
  have htr_sq : ∀ x : GaloisField 2 7,
      Algebra.trace (ZMod 2) (GaloisField 2 7) (x ^ 2) =
        Algebra.trace (ZMod 2) (GaloisField 2 7) x := fun x ↦ by
    apply (algebraMap (ZMod 2) (GaloisField 2 7)).injective
    rw [htr_formula, htr_formula]
    have hpow128 : x ^ 128 = x := by
      have hcard : Fintype.card (GaloisField 2 7) = 128 := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 7), hfin, ZMod.card]
        norm_num
      rw [← hcard]; exact FiniteField.pow_card x
    calc x ^ 2 + (x ^ 2) ^ 2 + (x ^ 2) ^ 4 + (x ^ 2) ^ 8 + (x ^ 2) ^ 16 + (x ^ 2) ^ 32 +
            (x ^ 2) ^ 64
        = x ^ 2 + x ^ 4 + x ^ 8 + x ^ 16 + x ^ 32 + x ^ 64 + x ^ 128 := by ring
      _ = x + x ^ 2 + x ^ 4 + x ^ 8 + x ^ 16 + x ^ 32 + x ^ 64 := by rw [hpow128]; ring
  have htr_pow_shift : ∀ m : ℕ, ∀ x : GaloisField 2 7,
      Algebra.trace (ZMod 2) (GaloisField 2 7) (x ^ 2 ^ m) =
        Algebra.trace (ZMod 2) (GaloisField 2 7) x := fun m x ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_mul, htr_sq, ih]
  have htr_one : Algebra.trace (ZMod 2) (GaloisField 2 7) 1 = 1 := by
    apply (algebraMap (ZMod 2) (GaloisField 2 7)).injective; rw [htr_formula, map_one]
    calc (1 : GaloisField 2 7) + 1 ^ 2 + 1 ^ 4 + 1 ^ 8 + 1 ^ 16 + 1 ^ 32 + 1 ^ 64 = 1 + 2 * 3 := by
          ring
      _ = 1 := by rw [h2E]; ring
  have htr_α : Algebra.trace (ZMod 2) (GaloisField 2 7) α = 1 := by
    apply (algebraMap (ZMod 2) (GaloisField 2 7)).injective; rw [htr_formula, map_one]
    calc α + α ^ 2 + α ^ 4 + α ^ 8 + α ^ 16 + α ^ 32 + α ^ 64
        = 1 + 2 * (α ^ 6 + 2 * α ^ 5 + 2 * α ^ 4 + α ^ 3 + α ^ 2 + α + 1) := by
          rw [hα8, hα16, hα32, hα64]; ring
      _ = 1 := by rw [h2E]; ring
  have htr_α2 : Algebra.trace (ZMod 2) (GaloisField 2 7) (α ^ 2) = 1 := (htr_sq α).trans htr_α
  have htr_α4 : Algebra.trace (ZMod 2) (GaloisField 2 7) (α ^ 4) = 1 := by
    simpa using (htr_pow_shift 2 α).trans htr_α
  have htr_α5 : Algebra.trace (ZMod 2) (GaloisField 2 7) (α ^ 5) = 0 := by
    have h64_tr : Algebra.trace (ZMod 2) (GaloisField 2 7) (α ^ 64) = 1 := by
      simpa using (htr_pow_shift 6 α).trans htr_α
    rw [hα64, map_add, map_add, map_add, htr_α4, htr_α, htr_one] at h64_tr
    have h5 := h64_tr
    generalize Algebra.trace (ZMod 2) (GaloisField 2 7) (α ^ 5) = t5 at h5 ⊢
    fin_cases t5
    · rfl
    · exact absurd h5 (by decide)
  have htr_α6 : Algebra.trace (ZMod 2) (GaloisField 2 7) (α ^ 6) = 0 := by
    have h8_tr : Algebra.trace (ZMod 2) (GaloisField 2 7) (α ^ 8) = 1 := by
      simpa using (htr_pow_shift 3 α).trans htr_α
    rw [hα8, map_add, map_add, map_add, map_add, htr_α5, htr_α4, htr_α2, htr_one] at h8_tr
    have h6 := h8_tr
    generalize Algebra.trace (ZMod 2) (GaloisField 2 7) (α ^ 6) = t6 at h6 ⊢
    fin_cases t6
    · rfl
    · exact absurd h6 (by decide)
  have htr_α3 : Algebra.trace (ZMod 2) (GaloisField 2 7) (α ^ 3) = 0 :=
    (htr_sq (α ^ 3)).symm.trans (by rw [show (α ^ 3) ^ 2 = α ^ 6 by ring]; exact htr_α6)
  have hrow0 : ∀ b : Fin 7,
      Algebra.trace (ZMod 2) (GaloisField 2 7) (α * α ^ 2 ^ (b : ℕ)) =
        if (0 : Fin 7) = b then 1 else 0 := by
    intro b
    fin_cases b <;>
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, pow_zero, pow_one, Fin.reduceEq,
        Fin.mk_one, Nat.reducePow, Fin.reduceFinMk]
    · rw [show α * α = α ^ 2 by ring]; exact htr_α2
    · rw [show α * α ^ 2 = α ^ 3 by ring]; exact htr_α3
    · rw [show α * α ^ 4 = α ^ 5 by ring]; exact htr_α5
    · rw [show α * α ^ 8 = α ^ 9 by ring, hα9, map_add, map_add, map_add, htr_α5, htr_α4, htr_α3,
        htr_one]; decide
    · have h17 : α * α ^ 16 = α ^ 5 + α + 1 := by
        calc α * α ^ 16 = α ^ 5 + α + 1 + 2 * (α ^ 6 + α ^ 4) := by
              rw [hα16]; ring_nf; rw [hα7]; ring
          _ = α ^ 5 + α + 1 := by rw [h2E]; ring
      rw [h17, map_add, map_add, htr_α5, htr_α, htr_one]; decide
    · have h33 : α * α ^ 32 = α ^ 6 + α ^ 4 + α := by rw [hα32]; ring
      rw [h33, map_add, map_add, htr_α6, htr_α4, htr_α]; decide
    · have h65 : α * α ^ 64 = α ^ 6 + α ^ 5 + α ^ 2 + α := by rw [hα64]; ring
      rw [h65, map_add, map_add, map_add, htr_α6, htr_α5, htr_α2, htr_α]; decide
  have hstep : ∀ a b : Fin 7,
      Algebra.trace (ZMod 2) (GaloisField 2 7) (α ^ 2 ^ (a : ℕ) * α ^ 2 ^ (b : ℕ)) =
        if a = b then 1 else 0 := by
    intro a b
    wlog hab : a ≤ b generalizing a b
    · rw [mul_comm, this b a (le_of_not_ge hab)]
      by_cases heq : a = b <;> simp [heq, eq_comm]
    let d : Fin 7 := ⟨b.val - a.val, by omega⟩
    have hb_eq : (b : ℕ) = (d : ℕ) + (a : ℕ) := by dsimp [d]; omega
    have hprod : α ^ 2 ^ (a : ℕ) * α ^ 2 ^ (b : ℕ) = (α * α ^ 2 ^ (d : ℕ)) ^ 2 ^ (a : ℕ) := by
      rw [hb_eq, pow_add, pow_mul, mul_pow]
    rw [hprod, htr_pow_shift, hrow0 d]
    have hd0 : ((0 : Fin 7) = d) ↔ a = b := by
      simp only [Fin.ext_iff, Fin.val_zero, d]; omega
    by_cases heq : a = b <;> simp [heq, hd0.mpr, mt hd0.mp]
  refine ⟨α, fun i j ↦ ?_⟩
  simp only [FiniteField.frobeniusOrbitTuple_apply, ZMod.card]
  have hi : Fin.cast hfin i = Fin.cast hfin j ↔ i = j :=
    ⟨fun h ↦ Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h), fun h ↦ by subst h; rfl⟩
  simpa [hi] using hstep (Fin.cast hfin i) (Fin.cast hfin j)

/-- Over $\mathbb{F}_2$, the degree-$21$ extension $\mathbb{F}_{2^{21}} / \mathbb{F}_2$ admits a
trace-orthogonal normal basis (constructed as the product of trace-orthogonal normal generators of
its cubic and degree-$7$ subfields). -/
theorem exists_isTraceOrthogonalNormalBasis_zmod_two_fin_twentyOne :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E),
      Module.finrank (ZMod 2) E = 21 ∧ ∃ α : E, IsTraceOrthogonalNormalBasis (ZMod 2) α := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L : Type := GaloisField 2 21
  let _ : Fintype L := Fintype.ofFinite L
  have hfinL : Module.finrank (ZMod 2) L = 21 := GaloisField.finrank 2 (by decide : 21 ≠ 0)
  refine ⟨L, inferInstance, inferInstance, inferInstance, hfinL, ?_⟩
  let E₁ : IntermediateField (ZMod 2) L := IntermediateField.frobeniusPow (ZMod 2) L 3
  let E₂ : IntermediateField (ZMod 2) L := IntermediateField.frobeniusPow (ZMod 2) L 7
  have hdvd3 : 3 ∣ Module.finrank (ZMod 2) L := by rw [hfinL]; decide
  have hdvd7 : 7 ∣ Module.finrank (ZMod 2) L := by rw [hfinL]; decide
  have hfin1 : Module.finrank (ZMod 2) E₁ = 3 :=
    IntermediateField.finrank_frobeniusPow_of_dvd hdvd3
  have hfin2 : Module.finrank (ZMod 2) E₂ = 7 :=
    IntermediateField.finrank_frobeniusPow_of_dvd hdvd7
  have hcop : Nat.Coprime (Module.finrank (ZMod 2) E₁) (Module.finrank (ZMod 2) E₂) := by
    rw [hfin1, hfin2]; decide
  have hsup : E₁ ⊔ E₂ = ⊤ := by
    rw [IntermediateField.eq_iff_finrank_eq, IntermediateField.finrank_sup_eq_lcm, hfin1, hfin2]
    have htop : Module.finrank (ZMod 2) ↥(⊤ : IntermediateField (ZMod 2) L) = 21 :=
      (LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv).trans hfinL
    rw [htop]; decide
  obtain ⟨K₁, _, _, _, hK₁, β₁, hβ₁⟩ := exists_isTraceOrthogonalNormalBasis_zmod_two_fin_three
  obtain ⟨K₂, _, _, _, hK₂, β₂, hβ₂⟩ := exists_isTraceOrthogonalNormalBasis_zmod_two_fin_seven
  let _ : Fintype E₁ := Fintype.ofFinite E₁
  let _ : Fintype E₂ := Fintype.ofFinite E₂
  have hcardK₁ : Fintype.card K₁ = 2 ^ 3 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := K₁), hK₁, ZMod.card]
  have hcardE₁ : Fintype.card E₁ = 2 ^ 3 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := E₁), hfin1, ZMod.card]
  have hcardK₂ : Fintype.card K₂ = 2 ^ 7 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := K₂), hK₂, ZMod.card]
  have hcardE₂ : Fintype.card E₂ = 2 ^ 7 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := E₂), hfin2, ZMod.card]
  let φ₁ : K₁ ≃ₐ[ZMod 2] E₁ :=
    (GaloisField.algEquivGaloisFieldOfFintype 2 3 hcardK₁).trans
      (GaloisField.algEquivGaloisFieldOfFintype 2 3 hcardE₁).symm
  let φ₂ : K₂ ≃ₐ[ZMod 2] E₂ :=
    (GaloisField.algEquivGaloisFieldOfFintype 2 7 hcardK₂).trans
      (GaloisField.algEquivGaloisFieldOfFintype 2 7 hcardE₂).symm
  have htr_equiv : ∀ (A B : Type) [Field A] [Fintype A] [Field B] [Fintype B]
      [Algebra (ZMod 2) A] [Algebra (ZMod 2) B] (ψ : A ≃ₐ[ZMod 2] B) {x : A},
      IsTraceOrthogonalNormalBasis (ZMod 2) x → IsTraceOrthogonalNormalBasis (ZMod 2) (ψ x) := by
    intro A B _ _ _ _ _ _ ψ x hx i j
    have hdeg_eq : Module.finrank (ZMod 2) A = Module.finrank (ZMod 2) B :=
      ψ.toLinearEquiv.finrank_eq
    let i' : Fin (Module.finrank (ZMod 2) A) := Fin.cast hdeg_eq.symm i
    let j' : Fin (Module.finrank (ZMod 2) A) := Fin.cast hdeg_eq.symm j
    have horb_ψ : ∀ k : Fin (Module.finrank (ZMod 2) B),
        FiniteField.frobeniusOrbitTuple (ZMod 2) B (Module.finrank (ZMod 2) B) (ψ x) k =
          ψ (FiniteField.frobeniusOrbitTuple (ZMod 2) A (Module.finrank (ZMod 2) A) x
            (Fin.cast hdeg_eq.symm k)) := fun k ↦ by
      simp [FiniteField.frobeniusOrbitTuple_apply, map_pow]
    change Algebra.trace (ZMod 2) B _ = _
    rw [horb_ψ i, horb_ψ j, ← map_mul, Algebra.trace_eq_of_algEquiv ψ, hx i' j']
    have hij : (i' = j') ↔ (i = j) :=
      ⟨fun h ↦ Fin.ext (congrArg (Fin.val : Fin (Module.finrank (ZMod 2) A) → ℕ) h),
       fun h ↦ by subst h; rfl⟩
    by_cases h : i = j <;> simp [h, hij.mpr, mt hij.mp]
  exact ⟨(φ₁ β₁ : L) * (φ₂ β₂ : L),
    IsTraceOrthogonalNormalBasis.mul_of_coprime_finrank hcop hsup
      (htr_equiv K₁ E₁ φ₁ hβ₁) (htr_equiv K₂ E₂ φ₂ hβ₂)⟩

end ConcreteWitnesses

end Gabidulin
