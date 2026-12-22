module

public import PaperLib.Algebra.Jordan.FormallyReal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Data.Fintype.Order
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Euclidean Jordan Algebras, Peirce Subalgebras, and the Spectral Theorem

Foundational theory of finite-dimensional Euclidean Jordan algebras over `ℝ` (Faraut–Korányi,
*Analysis on Symmetric Cones*, Chapters III–IV):

1. **Euclidean Jordan algebras**: `CommJordan.EuclideanJordanAlgebra J` equips a unital
   commutative Jordan algebra over `ℝ` with a compatible real inner product satisfying
   `⟪x * y, z⟫_ℝ = ⟪x, y * z⟫_ℝ`. We bridge to `CommJordan.IsEuclideanTraceForm` via
   `innerTrace`, deduce `IsFormallyReal J`, and prove symmetry of `LinearMap.mulLeft ℝ x`
   and `quadOp ℝ x`.
2. **Peirce decomposition and Peirce subalgebras**: for any idempotent `c : J`, the Peirce spaces
   `peirceOne ℝ c`, `peirceHalf ℝ c`, `peirceZero ℝ c` are pairwise orthogonal submodules summing
   to `⊤`, with orthogonal projections `quadOp ℝ c` (`peirceProjOne ℝ c`) and `quadOp ℝ (1 - c)`
   (`peirceProjZero ℝ c`). The Peirce 1-subalgebra `PeirceOne hc` (with identity `c`) is
   canonically a `EuclideanJordanAlgebra`.
3. **Primitive idempotents and Jordan frames**: `IsPrimitiveIdempotent c`, equivalence with
   `peirceOne ℝ c = Submodule.span ℝ {c}`, and bundled `JordanFrame J r` with orthogonality,
   linear independence, and permutation reindexing.
4. **Spectral theorem and unique idempotent sums**: every element `x : J` admits a spectral
   decomposition into pairwise orthogonal primitive idempotents summing to `1`, and for every
   `α : ℝ` the sum of idempotents with eigenvalue `α` is independent of the decomposition.

## Main declarations

- `CommJordan.EuclideanJordanAlgebra`, `CommJordan.innerTrace`,
  `CommJordan.isEuclideanTraceForm_innerTrace`, `CommJordan.EuclideanJordanAlgebra.isFormallyReal`
- `CommJordan.EuclideanJordanAlgebra.isSymmetric_mulLeft`,
  `CommJordan.EuclideanJordanAlgebra.isSymmetric_quadOp`,
  `CommJordan.quadOp_eq_starProjection_peirceOne`,
  `CommJordan.quadOp_one_sub_eq_starProjection_peirceZero`,
  `CommJordan.PeirceOne`
- `CommJordan.IsPrimitiveIdempotent`, `CommJordan.isPrimitiveIdempotent_iff_peirceOne_eq_span`,
  `CommJordan.JordanFrame`
- `CommJordan.exists_spectral_decomp_distinct`, `CommJordan.exists_jordanFrame_spectral_decomp`,
  `CommJordan.spectral_idempotent_sum_eq`, `CommJordan.exists_jordanFrame`
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace CommJordan

/-! ### 1. Euclidean Jordan algebras and bridge to Euclidean trace forms -/

/-- A unital commutative Jordan algebra `J` over `ℝ` endowed with a compatible real inner product
satisfying associativity `⟪x * y, z⟫_ℝ = ⟪x, y * z⟫_ℝ` for all `x y z : J`. -/
class EuclideanJordanAlgebra (J : Type*) extends
    NonAssocCommRing J, NormedAddCommGroup J, InnerProductSpace ℝ J,
    SMulCommClass ℝ J J, IsScalarTower ℝ J J, IsCommJordan J where
  /-- Associativity of the inner product with respect to Jordan multiplication. -/
  inner_mul_left : ∀ x y z : J, ⟪x * y, z⟫_ℝ = ⟪x, y * z⟫_ℝ

section EuclideanBasic

variable {J : Type*} [EuclideanJordanAlgebra J]

/-- Inner-product associativity `⟪x * y, z⟫_ℝ = ⟪x, y * z⟫_ℝ` in a Euclidean Jordan algebra. -/
theorem EuclideanJordanAlgebra.inner_mul_assoc (x y z : J) : ⟪x * y, z⟫_ℝ = ⟪x, y * z⟫_ℝ :=
  EuclideanJordanAlgebra.inner_mul_left x y z

/-- Inner-product right-to-left shift `⟪x, y * z⟫_ℝ = ⟪y * x, z⟫_ℝ`. -/
theorem EuclideanJordanAlgebra.inner_mul_right (x y z : J) : ⟪x, y * z⟫_ℝ = ⟪y * x, z⟫_ℝ := by
  rw [mul_comm y x, EuclideanJordanAlgebra.inner_mul_left]

variable (J) in
/-- The linear trace functional `x ↦ ⟪1, x⟫_ℝ` induced by the inner product of a Euclidean
Jordan algebra `J`. -/
noncomputable def innerTrace : J →ₗ[ℝ] ℝ :=
  innerSL ℝ (1 : J)

/-- Definitional unfolding of `CommJordan.innerTrace`. -/
theorem innerTrace_def : innerTrace J = (innerSL ℝ (1 : J) : J →ₗ[ℝ] ℝ) := by rfl

/-- Pointwise evaluation of `CommJordan.innerTrace`: `innerTrace J x = ⟪1, x⟫_ℝ`. -/
@[simp, grind =]
theorem innerTrace_apply (x : J) : innerTrace J x = ⟪(1 : J), x⟫_ℝ := by rfl

/-- The inner product coincides with `innerTrace J (x * y)`. -/
theorem inner_eq_innerTrace_mul (x y : J) : ⟪x, y⟫_ℝ = innerTrace J (x * y) := by
  rw [innerTrace_apply, ← EuclideanJordanAlgebra.inner_mul_left, one_mul]

/-- The induced trace functional `innerTrace J` is a Euclidean trace form. -/
theorem isEuclideanTraceForm_innerTrace : IsEuclideanTraceForm (innerTrace J) := by
  rw [isEuclideanTraceForm_iff, isAssocTraceForm_iff]
  refine ⟨fun x y z ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [innerTrace_apply, innerTrace_apply, ← EuclideanJordanAlgebra.inner_mul_left 1 (x * y) z,
      one_mul, EuclideanJordanAlgebra.inner_mul_left,
      ← EuclideanJordanAlgebra.inner_mul_left 1 x (y * z), one_mul]
  · rw [← inner_eq_innerTrace_mul]; exact real_inner_self_nonneg
  · rw [← inner_eq_innerTrace_mul] at hx; exact inner_self_eq_zero.mp hx

/-- Every Euclidean Jordan algebra is formally real. -/
theorem EuclideanJordanAlgebra.isFormallyReal : IsFormallyReal J :=
  (isEuclideanTraceForm_innerTrace (J := J)).isFormallyReal

/-- Left multiplication `LinearMap.mulLeft ℝ x` is symmetric on a Euclidean Jordan algebra. -/
theorem EuclideanJordanAlgebra.isSymmetric_mulLeft (x : J) :
    (LinearMap.mulLeft ℝ x).IsSymmetric := fun y z ↦ by
  simp only [LinearMap.mulLeft_apply, mul_comm x y, EuclideanJordanAlgebra.inner_mul_left]

/-- McCrimmon's quadratic operator `quadOp ℝ x` is symmetric on a Euclidean Jordan algebra. -/
theorem EuclideanJordanAlgebra.isSymmetric_quadOp (x : J) :
    (quadOp ℝ x).IsSymmetric := fun y z ↦ by
  have h := (isEuclideanTraceForm_innerTrace (J := J)).isAssocTraceForm.traceBilinForm_quadOp_left
    x y z
  simpa only [traceBilinForm_apply, ← inner_eq_innerTrace_mul] using h

/-- In a Euclidean Jordan algebra, orthogonal elements with product zero satisfy `⟪x, y⟫_ℝ = 0`
whenever `x` is idempotent and `x * y = 0`. -/
theorem inner_eq_zero_of_isIdempotentElem_mul_eq_zero {e y : J}
    (he : IsIdempotentElem e) (h : e * y = 0) : ⟪e, y⟫_ℝ = 0 := by
  rw [← he.eq, EuclideanJordanAlgebra.inner_mul_left, h, inner_zero_right]

/-- The squared norm of an idempotent equals its inner trace: `‖e‖ ^ 2 = ⟪1, e⟫_ℝ`. -/
theorem norm_sq_of_isIdempotentElem {e : J} (he : IsIdempotentElem e) :
    ‖e‖ ^ 2 = ⟪(1 : J), e⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_innerTrace_mul, he.eq, innerTrace_apply]

end EuclideanBasic

/-! ### 2. Peirce orthogonality, projections, and the Peirce 1-subalgebra -/

section PeirceEuclidean

variable {J : Type*} [EuclideanJordanAlgebra J]

/-- The Peirce `1`- and `1/2`-subspaces are mutually orthogonal. -/
theorem isOrtho_peirceOne_peirceHalf (c : J) : peirceOne ℝ c ⟂ peirceHalf ℝ c := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  have h := (isEuclideanTraceForm_innerTrace (J := J)).isAssocTraceForm
    |>.traceBilinForm_eq_zero_of_mem_peirceOne_of_mem_peirceHalf hx hy
  simpa only [traceBilinForm_apply, ← inner_eq_innerTrace_mul] using h

/-- The Peirce `1`- and `0`-subspaces are mutually orthogonal. -/
theorem isOrtho_peirceOne_peirceZero (c : J) : peirceOne ℝ c ⟂ peirceZero ℝ c := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  have h := (isEuclideanTraceForm_innerTrace (J := J)).isAssocTraceForm
    |>.traceBilinForm_eq_zero_of_mem_peirceOne_of_mem_peirceZero hx hy
  simpa only [traceBilinForm_apply, ← inner_eq_innerTrace_mul] using h

/-- The Peirce `0`- and `1/2`-subspaces are mutually orthogonal. -/
theorem isOrtho_peirceZero_peirceHalf (c : J) : peirceZero ℝ c ⟂ peirceHalf ℝ c := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro x hx y hy
  have h := (isEuclideanTraceForm_innerTrace (J := J)).isAssocTraceForm
    |>.traceBilinForm_eq_zero_of_mem_peirceZero_of_mem_peirceHalf hx hy
  simpa only [traceBilinForm_apply, ← inner_eq_innerTrace_mul] using h

/-- In a finite-dimensional Euclidean Jordan algebra, `quadOp ℝ c` agrees with the orthogonal
projection `starProjection` onto `peirceOne ℝ c` for every idempotent `c`. -/
theorem quadOp_eq_starProjection_peirceOne [FiniteDimensional ℝ J] {c : J}
    (hc : IsIdempotentElem c) (x : J) :
    quadOp ℝ c x = (peirceOne ℝ c).starProjection x := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (by rw [← peirceProjOne_eq_quadOp ℝ hc]; exact peirceProjOne_mem_peirceOne ℝ hc x) ?_
  intro w hw
  have hsub : x - quadOp ℝ c x = peirceProjHalf ℝ c x + peirceProjZero ℝ c x := by
    have hd := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ c x
    rw [peirceProjOne_eq_quadOp ℝ hc] at hd
    linear_combination (norm := abel) hd
  rw [hsub, inner_add_left,
    real_inner_comm w (peirceProjHalf ℝ c x),
    (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_peirceOne_peirceHalf c)) w hw _
      (peirceProjHalf_mem_peirceHalf ℝ hc x),
    real_inner_comm w (peirceProjZero ℝ c x),
    (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_peirceOne_peirceZero c)) w hw _
      (peirceProjZero_mem_peirceZero ℝ hc x),
    add_zero]

/-- In a finite-dimensional Euclidean Jordan algebra, `quadOp ℝ (1 - c)` agrees with the
orthogonal projection `starProjection` onto `peirceZero ℝ c` for every idempotent `c`. -/
theorem quadOp_one_sub_eq_starProjection_peirceZero [FiniteDimensional ℝ J] {c : J}
    (hc : IsIdempotentElem c) (x : J) :
    quadOp ℝ (1 - c) x = (peirceZero ℝ c).starProjection x := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (by rw [← peirceProjZero_eq_quadOp_one_sub ℝ hc]; exact peirceProjZero_mem_peirceZero ℝ hc x) ?_
  intro w hw
  have hsub : x - quadOp ℝ (1 - c) x = peirceProjOne ℝ c x + peirceProjHalf ℝ c x := by
    have hd := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ c x
    rw [peirceProjZero_eq_quadOp_one_sub ℝ hc] at hd
    linear_combination (norm := abel) hd
  rw [hsub, inner_add_left,
    (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_peirceOne_peirceZero c)) _
      (peirceProjOne_mem_peirceOne ℝ hc x) w hw,
    real_inner_comm w (peirceProjHalf ℝ c x),
    (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_peirceZero_peirceHalf c)) w hw _
      (peirceProjHalf_mem_peirceHalf ℝ hc x),
    add_zero]

/-- If `c` is an idempotent, then `1 - c` is also an idempotent. -/
theorem isIdempotentElem_one_sub {c : J} (hc : IsIdempotentElem c) :
    IsIdempotentElem (1 - c) := by
  rw [IsIdempotentElem, sub_mul, one_mul, mul_sub, mul_one, hc.eq, sub_self, sub_zero]

/-- For any element `c : J`, `peirceZero ℝ c = peirceOne ℝ (1 - c)`. -/
theorem peirceZero_eq_peirceOne_one_sub (c : J) :
    peirceZero ℝ c = peirceOne ℝ (1 - c) := by
  ext x
  rw [mem_peirceZero_iff, mem_peirceOne_iff, sub_mul, one_mul, sub_eq_self]

end PeirceEuclidean

/-- The Peirce `1`-subalgebra `V(c, 1) = {x ∈ J | c * x = x}` attached to an idempotent `c : J`,
carrying the induced Euclidean Jordan algebra structure with multiplicative identity `c`. -/
@[ext]
structure PeirceOne {J : Type*} [EuclideanJordanAlgebra J] {c : J} (hc : IsIdempotentElem c) where
  /-- Underlying element of `J`. -/
  val : J
  /-- Membership witness in `peirceOne ℝ c`. -/
  mem : val ∈ peirceOne ℝ c

namespace PeirceOne

variable {J : Type*} [EuclideanJordanAlgebra J] {c : J} {hc : IsIdempotentElem c}

/-- Canonical bijection `PeirceOne hc ≃ ↥(peirceOne ℝ c)`. -/
def toSubmoduleEquiv : PeirceOne hc ≃ ↥(peirceOne ℝ c) where
  toFun x := ⟨x.val, x.mem⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Zero element of `PeirceOne hc`. -/
instance instZero : Zero (PeirceOne hc) := ⟨⟨0, Submodule.zero_mem _⟩⟩

/-- Multiplicative identity `c` of `PeirceOne hc`. -/
instance instOne : One (PeirceOne hc) := ⟨⟨c, (mem_peirceOne_iff ℝ).mpr hc.eq⟩⟩

/-- Addition on `PeirceOne hc` inherited from `J`. -/
instance instAdd : Add (PeirceOne hc) :=
  ⟨fun x y ↦ ⟨x.val + y.val, Submodule.add_mem _ x.mem y.mem⟩⟩

/-- Negation on `PeirceOne hc` inherited from `J`. -/
instance instNeg : Neg (PeirceOne hc) := ⟨fun x ↦ ⟨-x.val, Submodule.neg_mem _ x.mem⟩⟩

/-- Subtraction on `PeirceOne hc` inherited from `J`. -/
instance instSub : Sub (PeirceOne hc) :=
  ⟨fun x y ↦ ⟨x.val - y.val, Submodule.sub_mem _ x.mem y.mem⟩⟩

/-- Jordan multiplication on `PeirceOne hc` inherited from `J`. -/
instance instMul : Mul (PeirceOne hc) :=
  ⟨fun x y ↦ ⟨x.val * y.val, mul_mem_peirceOne ℝ hc x.mem y.mem⟩⟩

/-- Natural scalar multiplication on `PeirceOne hc`. -/
instance instSMulNat : SMul ℕ (PeirceOne hc) :=
  ⟨fun n x ↦ ⟨n • x.val, Submodule.smul_of_tower_mem _ n x.mem⟩⟩

/-- Integer scalar multiplication on `PeirceOne hc`. -/
instance instSMulInt : SMul ℤ (PeirceOne hc) :=
  ⟨fun n x ↦ ⟨n • x.val, Submodule.smul_of_tower_mem _ n x.mem⟩⟩

/-- Real scalar multiplication on `PeirceOne hc`. -/
instance instSMulReal : SMul ℝ (PeirceOne hc) :=
  ⟨fun r x ↦ ⟨r • x.val, Submodule.smul_mem _ r x.mem⟩⟩

/-- Norm on `PeirceOne hc` restricted from `J`. -/
instance instNorm : Norm (PeirceOne hc) := ⟨fun x ↦ ‖x.val‖⟩

/-- Distance on `PeirceOne hc` restricted from `J`. -/
instance instDist : Dist (PeirceOne hc) := ⟨fun x y ↦ dist x.val y.val⟩

/-- Inner product on `PeirceOne hc` restricted from `J`. -/
instance instInner : Inner ℝ (PeirceOne hc) := ⟨fun x y ↦ ⟪x.val, y.val⟫_ℝ⟩

@[simp, grind =] theorem zero_val : (0 : PeirceOne hc).val = 0 := rfl

@[simp, grind =] theorem one_val : (1 : PeirceOne hc).val = c := rfl

@[simp, grind =] theorem add_val (x y : PeirceOne hc) : (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem neg_val (x : PeirceOne hc) : (-x).val = -x.val := rfl

@[simp, grind =] theorem sub_val (x y : PeirceOne hc) : (x - y).val = x.val - y.val := rfl

@[simp, grind =] theorem mul_val (x y : PeirceOne hc) : (x * y).val = x.val * y.val := rfl

@[simp, grind =] theorem smul_val (r : ℝ) (x : PeirceOne hc) : (r • x).val = r • x.val := rfl

@[simp, grind =] theorem norm_eq (x : PeirceOne hc) : ‖x‖ = ‖x.val‖ := rfl

@[simp, grind =] theorem inner_eq (x y : PeirceOne hc) : ⟪x, y⟫_ℝ = ⟪x.val, y.val⟫_ℝ := rfl

/-- `PeirceOne hc` is a Euclidean Jordan algebra with identity `c`. -/
noncomputable instance instEuclideanJordanAlgebra : EuclideanJordanAlgebra (PeirceOne hc) where
  add_assoc _ _ _ := PeirceOne.ext (_root_.add_assoc _ _ _)
  zero_add _ := PeirceOne.ext (_root_.zero_add _)
  add_zero _ := PeirceOne.ext (_root_.add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := PeirceOne.ext (_root_.zero_nsmul _)
  nsmul_succ _ _ := PeirceOne.ext (_root_.succ_nsmul _ _)
  zsmul := (· • ·)
  zsmul_zero' _ := PeirceOne.ext (_root_.zero_zsmul _)
  zsmul_succ' n x := PeirceOne.ext (by
    change ((n.succ : ℤ) • x.val) = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := PeirceOne.ext (by
    change (Int.negSucc n • x.val) = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel _ := PeirceOne.ext (_root_.neg_add_cancel _)
  sub_eq_add_neg _ _ := PeirceOne.ext (_root_.sub_eq_add_neg _ _)
  add_comm _ _ := PeirceOne.ext (_root_.add_comm _ _)
  left_distrib _ _ _ := PeirceOne.ext (_root_.mul_add _ _ _)
  right_distrib _ _ _ := PeirceOne.ext (_root_.add_mul _ _ _)
  zero_mul x := PeirceOne.ext (zero_mul x.val)
  mul_zero x := PeirceOne.ext (mul_zero x.val)
  one_mul x := PeirceOne.ext ((mem_peirceOne_iff ℝ).mp x.mem)
  mul_one x := PeirceOne.ext (by rw [mul_val, one_val, mul_comm, (mem_peirceOne_iff ℝ).mp x.mem])
  mul_comm _ _ := PeirceOne.ext (_root_.mul_comm _ _)
  natCast n := ⟨n • c, Submodule.smul_of_tower_mem _ n ((mem_peirceOne_iff ℝ).mpr hc.eq)⟩
  natCast_zero := PeirceOne.ext (_root_.zero_nsmul c)
  natCast_succ n := PeirceOne.ext (_root_.succ_nsmul c n)
  intCast n := ⟨n • c, Submodule.smul_of_tower_mem _ n ((mem_peirceOne_iff ℝ).mpr hc.eq)⟩
  intCast_ofNat n := PeirceOne.ext (natCast_zsmul c n)
  intCast_negSucc n := PeirceOne.ext (by
    change (Int.negSucc n) • c = -((n + 1) • c)
    rw [negSucc_zsmul])
  dist_self x := dist_self x.val
  dist_comm x y := dist_comm x.val y.val
  dist_triangle x y z := dist_triangle x.val y.val z.val
  eq_of_dist_eq_zero h := PeirceOne.ext (eq_of_dist_eq_zero h)
  dist_eq x y := NormedAddCommGroup.dist_eq x.val y.val
  one_smul _ := PeirceOne.ext (_root_.one_smul _ _)
  mul_smul r s x := PeirceOne.ext (mul_smul r s x.val)
  smul_zero _ := PeirceOne.ext (_root_.smul_zero _)
  smul_add _ _ _ := PeirceOne.ext (_root_.smul_add _ _ _)
  add_smul _ _ _ := PeirceOne.ext (_root_.add_smul _ _ _)
  zero_smul _ := PeirceOne.ext (_root_.zero_smul _ _)
  norm_smul_le r x := norm_smul_le r x.val
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.val
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.val y.val
  add_left x y z := InnerProductSpace.add_left x.val y.val z.val
  smul_left x y r := InnerProductSpace.smul_left x.val y.val r
  smul_comm r x y := PeirceOne.ext (mul_smul_comm r x.val y.val).symm
  smul_assoc r x y := PeirceOne.ext (smul_mul_assoc r x.val y.val)
  lmul_comm_rmul_rmul x y := PeirceOne.ext (IsCommJordan.lmul_comm_rmul_rmul x.val y.val)
  inner_mul_left x y z := EuclideanJordanAlgebra.inner_mul_left x.val y.val z.val

/-- Canonical linear isometry equivalence `PeirceOne hc ≃ₗᵢ[ℝ] ↥(peirceOne ℝ c)`. -/
def toSubmoduleLinearIsometryEquiv : PeirceOne hc ≃ₗᵢ[ℝ] ↥(peirceOne ℝ c) where
  toFun x := ⟨x.val, x.mem⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- `PeirceOne hc` is finite-dimensional whenever `J` is finite-dimensional. -/
instance instFiniteDimensional [FiniteDimensional ℝ J] : FiniteDimensional ℝ (PeirceOne hc) :=
  (toSubmoduleLinearIsometryEquiv (hc := hc)).symm.toLinearEquiv.finiteDimensional

/-- The dimension of `PeirceOne hc` equals `Module.finrank ℝ (peirceOne ℝ c)`. -/
theorem finrank_eq :
    Module.finrank ℝ (PeirceOne hc) = Module.finrank ℝ (peirceOne ℝ c) :=
  (toSubmoduleLinearIsometryEquiv (hc := hc)).toLinearEquiv.finrank_eq

end PeirceOne

/-! ### 3. Primitive idempotents, power-associativity, and spectral decomposition -/

/-- An element `c : J` is a *primitive idempotent* if it is a nonzero idempotent that cannot be
written as the sum of two nonzero orthogonal idempotents. -/
def IsPrimitiveIdempotent {J : Type*} [EuclideanJordanAlgebra J] (c : J) : Prop :=
  IsIdempotentElem c ∧ c ≠ 0 ∧
    ∀ a b : J, IsIdempotentElem a → IsIdempotentElem b → a * b = 0 → a + b = c → a = 0 ∨ b = 0

/-- An ordered *Jordan frame* of length `r` in a Euclidean Jordan algebra `J` is an `r`-tuple of
pairwise orthogonal primitive idempotents summing to `1`. -/
@[ext]
structure JordanFrame (J : Type*) [EuclideanJordanAlgebra J] (r : ℕ) where
  /-- The ordered tuple of primitive idempotents. -/
  idem : Fin r → J
  /-- Every frame element is a primitive idempotent. -/
  isPrimitive : ∀ i, IsPrimitiveIdempotent (idem i)
  /-- Distinct frame elements have zero Jordan product. -/
  orthogonal : Pairwise fun i j ↦ idem i * idem j = 0
  /-- The frame elements sum to the multiplicative identity `1`. -/
  sum_eq_one : ∑ i, idem i = 1

section PrimitiveAndSpectral

variable {J : Type*} [EuclideanJordanAlgebra J]

/-- Characterization of `IsPrimitiveIdempotent`. -/
@[grind =]
theorem isPrimitiveIdempotent_iff (c : J) :
    IsPrimitiveIdempotent c ↔
      IsIdempotentElem c ∧ c ≠ 0 ∧
        ∀ a b : J, IsIdempotentElem a → IsIdempotentElem b → a * b = 0 → a + b = c →
          a = 0 ∨ b = 0 := Iff.rfl

/-- A primitive idempotent is idempotent. -/
theorem IsPrimitiveIdempotent.isIdempotentElem {c : J} (hc : IsPrimitiveIdempotent c) :
    IsIdempotentElem c := hc.1

/-- A primitive idempotent is nonzero. -/
theorem IsPrimitiveIdempotent.ne_zero {c : J} (hc : IsPrimitiveIdempotent c) : c ≠ 0 := hc.2.1

namespace JordanFrame

variable {r : ℕ}

/-- Every element of a Jordan frame is idempotent. -/
theorem idem_isIdempotent (F : JordanFrame J r) (i : Fin r) : IsIdempotentElem (F.idem i) :=
  (F.isPrimitive i).isIdempotentElem

/-- Every element of a Jordan frame is nonzero. -/
theorem idem_ne_zero (F : JordanFrame J r) (i : Fin r) : F.idem i ≠ 0 :=
  (F.isPrimitive i).ne_zero

/-- Distinct elements of a Jordan frame are orthogonal with respect to the inner product. -/
theorem inner_idem_eq_zero_of_ne (F : JordanFrame J r) {i j : Fin r} (hij : i ≠ j) :
    ⟪F.idem i, F.idem j⟫_ℝ = 0 :=
  inner_eq_zero_of_isIdempotentElem_mul_eq_zero (F.idem_isIdempotent i) (F.orthogonal hij)

/-- The elements of a Jordan frame are linearly independent over `ℝ`. -/
theorem linearIndependent_idem (F : JordanFrame J r) : LinearIndependent ℝ F.idem :=
  (isEuclideanTraceForm_innerTrace (J := J)).linearIndependent_of_pairwise_orthogonal_idempotents
    F.idem_isIdempotent F.idem_ne_zero F.orthogonal

/-- Reindex a Jordan frame by a permutation `σ : Equiv.Perm (Fin r)`. -/
def reindex (F : JordanFrame J r) (σ : Equiv.Perm (Fin r)) : JordanFrame J r where
  idem i := F.idem (σ i)
  isPrimitive i := F.isPrimitive (σ i)
  orthogonal _ _ hij := F.orthogonal (σ.injective.ne hij)
  sum_eq_one := by
    rw [Equiv.sum_comp σ F.idem, F.sum_eq_one]

/-- Evaluation of `F.reindex σ` at `i`. -/
@[simp, grind =]
theorem reindex_idem (F : JordanFrame J r) (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    (F.reindex σ).idem i = F.idem (σ i) := rfl

end JordanFrame

/-! #### Power-associativity of a single element `x : J` -/

/-- The `n`-th Jordan power of an element `x : J`: `x^{[0]} = 1`, `x^{[n+1]} = x * x^{[n]}`. -/
def jordanPow (x : J) : ℕ → J
  | 0 => 1
  | n + 1 => x * jordanPow x n

@[simp, grind =] theorem jordanPow_zero (x : J) : jordanPow x 0 = 1 := rfl

theorem jordanPow_one (x : J) : jordanPow x 1 = x := mul_one x

@[simp, grind =] theorem jordanPow_succ (x : J) (n : ℕ) :
    jordanPow x (n + 1) = x * jordanPow x n := rfl

/-- Power-associativity and operator commutation for Jordan powers of a single element `x`:
`L_{x^{[n]}}` commutes with both `L_x` and `L_{x*x}`, and `x^{[m]} * x^{[n]} = x^{[m + n]}`. -/
private lemma jordanPow_comm_aux (x : J) :
    ∀ n : ℕ,
      (∀ a b : ℕ, a + b = n → jordanPow x a * jordanPow x b = jordanPow x n) ∧
      Commute (LinearMap.mulLeft ℝ x) (LinearMap.mulLeft ℝ (jordanPow x n)) ∧
      Commute (LinearMap.mulLeft ℝ (x * x)) (LinearMap.mulLeft ℝ (jordanPow x n)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hmul_eq : ∀ a b : ℕ, a + b = n → jordanPow x a * jordanPow x b = jordanPow x n := by
      intro a b hab
      match a with
      | 0 => simp [← hab]
      | 1 => simp [← hab, Nat.add_comm]
      | a' + 2 =>
        match b with
        | 0 => simp [← hab]
        | b' + 1 =>
          have h1 : jordanPow x (a' + 1) * jordanPow x (b' + 1) = jordanPow x (a' + b' + 2) :=
            (ih (a' + b' + 2) (by omega)).1 (a' + 1) (b' + 1) (by omega)
          have hc' := DFunLike.congr_fun (ih (b' + 1) (by omega)).2.1.eq (jordanPow x (a' + 1))
          simp only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply] at hc'
          have hgoal : jordanPow x (a' + 2) * jordanPow x (b' + 1) =
              x * (jordanPow x (a' + 1) * jordanPow x (b' + 1)) := by
            calc jordanPow x (a' + 2) * jordanPow x (b' + 1)
                = jordanPow x (b' + 1) * (x * jordanPow x (a' + 1)) := by
                  rw [jordanPow_succ, mul_comm]
              _ = x * (jordanPow x (b' + 1) * jordanPow x (a' + 1)) := hc'.symm
              _ = x * (jordanPow x (a' + 1) * jordanPow x (b' + 1)) := by
                  rw [mul_comm (jordanPow x (b' + 1)) (jordanPow x (a' + 1))]
          rw [hgoal, h1, ← jordanPow_succ, show a' + b' + 2 + 1 = n by omega]
    have hcomm : Commute (LinearMap.mulLeft ℝ x) (LinearMap.mulLeft ℝ (jordanPow x n)) ∧
        Commute (LinearMap.mulLeft ℝ (x * x)) (LinearMap.mulLeft ℝ (jordanPow x n)) := by
      match n with
      | 0 =>
        have h1 : (LinearMap.mulLeft ℝ (1 : J) : Module.End ℝ J) = 1 := by ext y; simp
        rw [jordanPow_zero, h1]
        exact ⟨Commute.one_right _, Commute.one_right _⟩
      | 1 =>
        rw [jordanPow_one]
        refine ⟨Commute.refl _, ?_⟩
        ext y; exact IsJordan.lmul_lmul_comm_lmul x y
      | 2 =>
        have h2 : jordanPow x 2 = x * x := by simp [jordanPow]
        rw [h2]
        refine ⟨?_, Commute.refl _⟩
        ext y; exact (IsJordan.lmul_lmul_comm_lmul x y).symm
      | k + 3 =>
        have h5 := mulLeft_mul_mul ℝ x x (jordanPow x (k + 1))
        have hxx : x * x * jordanPow x (k + 1) = jordanPow x (k + 3) := by
          have h2 : x * x = jordanPow x 2 := by simp [jordanPow]
          rw [h2]
          exact hmul_eq 2 (k + 1) (by omega)
        rw [hxx, ← jordanPow_succ] at h5
        have h1 := (ih (k + 1) (by omega)).2
        have h2 := (ih (k + 2) (by omega)).2
        have hx1 : Commute (LinearMap.mulLeft ℝ x) (LinearMap.mulLeft ℝ (x * x)) := by
          ext y; exact (IsJordan.lmul_lmul_comm_lmul x y).symm
        have hxx1 : Commute (LinearMap.mulLeft ℝ (x * x)) (LinearMap.mulLeft ℝ x) := hx1.symm
        rw [h5]
        refine ⟨?_, ?_⟩
        · exact (((hx1.mul_right h1.1).add_right (h2.1.mul_right (Commute.refl _))).add_right
            (h2.1.mul_right (Commute.refl _))).sub_right
            (((Commute.refl _).mul_right h1.1).mul_right (Commute.refl _)) |>.sub_right
            (((Commute.refl _).mul_right h1.1).mul_right (Commute.refl _))
        · exact ((((Commute.refl _).mul_right h1.2).add_right (h2.2.mul_right hxx1)).add_right
            (h2.2.mul_right hxx1)).sub_right
            ((hxx1.mul_right h1.2).mul_right hxx1) |>.sub_right
            ((hxx1.mul_right h1.2).mul_right hxx1)
    exact ⟨hmul_eq, hcomm⟩

/-- Power-associativity `x^{[m]} * x^{[n]} = x^{[m + n]}` for Jordan powers. -/
theorem jordanPow_add (x : J) (m n : ℕ) :
    jordanPow x m * jordanPow x n = jordanPow x (m + n) :=
  (jordanPow_comm_aux x (m + n)).1 m n rfl

/-- Left multiplication by `x` commutes with left multiplication by any Jordan power `x^{[n]}`. -/
theorem commute_mulLeft_jordanPow (x : J) (n : ℕ) :
    Commute (LinearMap.mulLeft ℝ x) (LinearMap.mulLeft ℝ (jordanPow x n)) :=
  (jordanPow_comm_aux x n).2.1

/-- Left multiplication operators of any two Jordan powers of `x` commute. -/
theorem commute_mulLeft_jordanPow_jordanPow (x : J) (m n : ℕ) :
    Commute (LinearMap.mulLeft ℝ (jordanPow x m)) (LinearMap.mulLeft ℝ (jordanPow x n)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      have h1 : (LinearMap.mulLeft ℝ (1 : J) : Module.End ℝ J) = 1 := by ext y; simp
      rw [jordanPow_zero, h1]; exact Commute.one_left _
    | 1 => rw [jordanPow_one]; exact commute_mulLeft_jordanPow x n
    | 2 =>
      have h2 : jordanPow x 2 = x * x := by simp [jordanPow]
      rw [h2]; exact (jordanPow_comm_aux x n).2.2
    | k + 3 =>
      have h5 := mulLeft_mul_mul ℝ x x (jordanPow x (k + 1))
      have hxx : x * x * jordanPow x (k + 1) = jordanPow x (k + 3) := by
        have h2 : x * x = jordanPow x 2 := by simp [jordanPow]
        rw [h2, jordanPow_add, show 2 + (k + 1) = k + 3 by omega]
      rw [hxx, ← jordanPow_succ] at h5
      have h1 := ih (k + 1) (by omega)
      have h2 := ih (k + 2) (by omega)
      have hx := commute_mulLeft_jordanPow x n
      have hxx_c := (jordanPow_comm_aux x n).2.2
      rw [h5]
      exact ((((hxx_c.mul_left h1).add_left (h2.mul_left hx)).add_left
        (h2.mul_left hx)).sub_left ((hx.mul_left h1).mul_left hx)).sub_left
        ((hx.mul_left h1).mul_left hx)

/-- Evaluating a real polynomial `p : Polynomial ℝ` at `x : J` via Jordan powers:
`jordanEval x p = ∑ k ∈ p.support, p.coeff k • x^{[k]}`. -/
def jordanEval (x : J) (p : Polynomial ℝ) : J :=
  p.sum fun k r ↦ r • jordanPow x k

@[simp, grind =] theorem jordanEval_zero (x : J) : jordanEval x 0 = 0 := by
  simp [jordanEval]

@[simp, grind =] theorem jordanEval_one (x : J) : jordanEval x 1 = 1 := by
  rw [jordanEval, ← Polynomial.C_1, Polynomial.sum_C_index (zero_smul ℝ _)]
  simp

@[simp, grind =] theorem jordanEval_X (x : J) : jordanEval x Polynomial.X = x := by
  simp [jordanEval, Polynomial.sum_X_index]

@[simp, grind =] theorem jordanEval_C (x : J) (r : ℝ) :
    jordanEval x (Polynomial.C r) = r • (1 : J) := by
  simp [jordanEval, Polynomial.sum_C_index]

/-- `jordanEval x` is additive in the polynomial argument. -/
theorem jordanEval_add (x : J) (p q : Polynomial ℝ) :
    jordanEval x (p + q) = jordanEval x p + jordanEval x q := by
  simp only [jordanEval]
  exact Polynomial.sum_add_index p q _ (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

/-- `jordanEval x` is homogeneous in the polynomial argument. -/
theorem jordanEval_smul (x : J) (r : ℝ) (p : Polynomial ℝ) :
    jordanEval x (r • p) = r • jordanEval x p := by
  simp only [jordanEval, Polynomial.sum_def, Finset.smul_sum]
  rw [Finset.sum_subset (Polynomial.support_smul r p)]
  · refine Finset.sum_congr rfl fun k _ ↦ by
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_smul]
  · intro k _ hk; simp only [Polynomial.mem_support_iff, not_not] at hk; rw [hk, zero_smul]

/-- Evaluation of a monomial `r * X^n` at `x` equals `r • jordanPow x n`. -/
theorem jordanEval_monomial (x : J) (n : ℕ) (r : ℝ) :
    jordanEval x (Polynomial.monomial n r) = r • jordanPow x n := by
  simp [jordanEval, Polynomial.sum_monomial_index]

/-- `jordanEval x` is multiplicative on `Polynomial ℝ`: `p(x) * q(x) = (p * q)(x)`. -/
theorem jordanEval_mul (x : J) (p q : Polynomial ℝ) :
    jordanEval x (p * q) = jordanEval x p * jordanEval x q := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_mul, jordanEval_add, jordanEval_add, add_mul, ih₁, ih₂]
  | monomial n r =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [mul_add, jordanEval_add, jordanEval_add, mul_add, ih₁, ih₂]
    | monomial m s =>
      rw [Polynomial.monomial_mul_monomial, jordanEval_monomial, jordanEval_monomial,
        jordanEval_monomial, smul_mul_smul_comm, jordanPow_add]

/-- Evaluating a polynomial at a linear combination of pairwise orthogonal idempotents summing
to `1` acts coordinatewise on the eigenvalues. -/
theorem jordanEval_sum_orthogonal_idempotents {ι : Type*} [Fintype ι] {c : ι → J} {α : ι → ℝ}
    (hc : ∀ i, IsIdempotentElem (c i)) (horth : Pairwise fun i j ↦ c i * c j = 0)
    (hsum : ∑ i, c i = 1) (p : Polynomial ℝ) :
    jordanEval (∑ i, α i • c i) p = ∑ i, p.eval (α i) • c i := by
  classical
  have hpow : ∀ n : ℕ, jordanPow (∑ i, α i • c i) n = ∑ i, (α i) ^ n • c i := by
    intro n
    induction n with
    | zero => simp [hsum]
    | succ k ih =>
      rw [jordanPow_succ, ih, Finset.sum_mul]
      simp_rw [Finset.mul_sum, smul_mul_smul_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [(hc i).eq, pow_succ']
      · intro j _ hji; rw [horth hji.symm, smul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp only [jordanEval, Polynomial.sum_def]
  simp_rw [hpow, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul]

/-- Every element in the polynomial subalgebra `ℝ[x]` commutes (as a left multiplication operator)
with every other element of `ℝ[x]`. -/
theorem commute_mulLeft_jordanEval (x : J) (p q : Polynomial ℝ) :
    Commute (LinearMap.mulLeft ℝ (jordanEval x p)) (LinearMap.mulLeft ℝ (jordanEval x q)) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [jordanEval_add]
    have hadd : LinearMap.mulLeft ℝ (jordanEval x p₁ + jordanEval x p₂) =
        LinearMap.mulLeft ℝ (jordanEval x p₁) + LinearMap.mulLeft ℝ (jordanEval x p₂) := by
      ext y; exact add_mul _ _ y
    rw [hadd]; exact ih₁.add_left ih₂
  | monomial n r =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [jordanEval_add]
      have hadd : LinearMap.mulLeft ℝ (jordanEval x q₁ + jordanEval x q₂) =
          LinearMap.mulLeft ℝ (jordanEval x q₁) + LinearMap.mulLeft ℝ (jordanEval x q₂) := by
        ext y; exact add_mul _ _ y
      rw [hadd]; exact ih₁.add_right ih₂
    | monomial m s =>
      rw [jordanEval_monomial, jordanEval_monomial]
      have hsmul : ∀ (a : ℝ) (u : J), LinearMap.mulLeft ℝ (a • u) = a • LinearMap.mulLeft ℝ u := by
        intro a u; ext y; exact smul_mul_assoc a u y
      rw [hsmul, hsmul]
      exact ((commute_mulLeft_jordanPow_jordanPow x n m).smul_left r).smul_right s

/-! #### Spectral theorem (distinct eigenvalues), unique idempotent sum, and primitive frames -/

/-- For any element `x : J` in a finite-dimensional Euclidean Jordan algebra, `x` admits a
spectral decomposition into pairwise orthogonal nonzero idempotents summing to `1` with pairwise
distinct real eigenvalues, each lying in the polynomial subalgebra `ℝ[x]`. -/
theorem exists_spectral_decomp_distinct [FiniteDimensional ℝ J] (x : J) :
    ∃ (k : ℕ) (α : Fin k → ℝ) (e : Fin k → J),
      Function.Injective α ∧
      (∀ i, IsIdempotentElem (e i)) ∧
      (∀ i, e i ≠ 0) ∧
      (Pairwise fun i j ↦ e i * e j = 0) ∧
      (∑ i, e i = 1) ∧
      (∑ i, α i • e i = x) ∧
      (∀ i, ∃ p : Polynomial ℝ, jordanEval x p = e i) := by
  classical
  let ev : Polynomial ℝ →ₗ[ℝ] J :=
    { toFun := jordanEval x
      map_add' := jordanEval_add x
      map_smul' := fun r p ↦ by simpa using jordanEval_smul x r p }
  let A : Submodule ℝ J := LinearMap.range ev
  have h1A : (1 : J) ∈ A := ⟨1, jordanEval_one x⟩
  have hinvA : ∀ a ∈ A, LinearMap.mulLeft ℝ x a ∈ A := by
    rintro a ⟨p, rfl⟩
    exact ⟨Polynomial.X * p, by
      change jordanEval x (Polynomial.X * p) = x * jordanEval x p
      rw [jordanEval_mul, jordanEval_X]⟩
  let T : Module.End ℝ A := (LinearMap.mulLeft ℝ x).restrict hinvA
  have hTsym : T.IsSymmetric := fun u v ↦
    EuclideanJordanAlgebra.isSymmetric_mulLeft x u.val v.val
  let n := Module.finrank ℝ A
  let b := hTsym.eigenvectorBasis (rfl : Module.finrank ℝ A = n)
  let μ := hTsym.eigenvalues (rfl : Module.finrank ℝ A = n)
  let S : Finset ℝ := Finset.univ.image μ
  let m := S.card
  let eEquiv : Fin m ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let β : Fin m → ℝ := fun i ↦ (eEquiv i).val
  have hβ_inj : Function.Injective β := fun i j hij ↦
    eEquiv.injective (Subtype.ext hij)
  let oneA : A := ⟨1, h1A⟩
  let raw : Fin m → A := fun i ↦
    ∑ j ∈ Finset.univ.filter (fun j ↦ μ j = β i), ⟪b j, oneA⟫_ℝ • b j
  have hraw_eig : ∀ i, x * (raw i).val = β i • (raw i).val := by
    intro i
    change (T (raw i)).val = (β i • raw i).val
    congr 1
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    rw [map_smul, hTsym.apply_eigenvectorBasis (rfl : Module.finrank ℝ A = n) j]
    change ⟪b j, oneA⟫_ℝ • (μ j • b j) = β i • ⟪b j, oneA⟫_ℝ • b j
    rw [hj.2, smul_comm]
  have hraw_sum : ∑ i : Fin m, (raw i).val = 1 := by
    have hsum_coe : (∑ i : Fin m, raw i).val = ∑ i : Fin m, (raw i).val :=
      map_sum A.subtype raw Finset.univ
    rw [← hsum_coe]
    change (∑ i : Fin m, raw i).val = oneA.val
    congr 1
    have hsum1 : ∑ j : Fin n, ⟪b j, oneA⟫_ℝ • b j = oneA := by
      simpa only [real_inner_comm] using b.sum_repr' oneA
    rw [← hsum1]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun j ↦ eEquiv.symm ⟨μ j, Finset.mem_image_of_mem μ (Finset.mem_univ j)⟩)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; apply eEquiv.injective; exact Subtype.ext (by simp [β, h])
    · intro h; rw [← h]; simp [β]
  have hraw_poly : ∀ i, ∀ p : Polynomial ℝ,
      jordanEval x p * (raw i).val = p.eval (β i) • (raw i).val := by
    intro i p
    obtain ⟨q, hq⟩ := (raw i).property
    have hq' : jordanEval x q = (raw i).val := hq
    have hpow : ∀ d : ℕ, jordanPow x d * (raw i).val = (β i) ^ d • (raw i).val := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hd_eq : jordanPow x d = jordanEval x (Polynomial.monomial d 1) := by
          simp [jordanEval_monomial]
        have h1 : jordanPow x (d + 1) * (raw i).val = x * (jordanPow x d * (raw i).val) := by
          calc jordanPow x (d + 1) * (raw i).val
              = (jordanEval x Polynomial.X * jordanEval x (Polynomial.monomial d 1)) *
                  jordanEval x q := by rw [jordanPow_succ, jordanEval_X, ← hd_eq, ← hq']
            _ = jordanEval x (Polynomial.X * Polynomial.monomial d 1 * q) := by
                rw [← jordanEval_mul, ← jordanEval_mul]
            _ = jordanEval x (Polynomial.X * (Polynomial.monomial d 1 * q)) := by rw [mul_assoc]
            _ = x * (jordanPow x d * (raw i).val) := by
                rw [jordanEval_mul, jordanEval_mul, jordanEval_X, ← hd_eq, hq']
        rw [h1, ih, mul_smul_comm, hraw_eig i, smul_smul, pow_succ]
    simp only [jordanEval, Polynomial.sum_def, Finset.sum_mul, smul_mul_assoc]
    simp_rw [hpow, smul_smul]
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_smul]
  have hraw_eq_lagrange : ∀ i : Fin m,
      (raw i).val = jordanEval x (Lagrange.basis Finset.univ β i) := by
    intro i
    have hinj : Set.InjOn β (Finset.univ : Finset (Fin m)) := hβ_inj.injOn
    calc (raw i).val
        = (1 : ℝ) • (raw i).val := (one_smul ℝ _).symm
      _ = (Lagrange.basis Finset.univ β i).eval (β i) • (raw i).val := by
          rw [Lagrange.eval_basis_self hinj (Finset.mem_univ i)]
      _ = ∑ j : Fin m, (Lagrange.basis Finset.univ β i).eval (β j) • (raw j).val := by
          rw [Finset.sum_eq_single i]
          · intro j _ hji
            rw [Lagrange.eval_basis_of_ne hji.symm (Finset.mem_univ j), zero_smul]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
      _ = ∑ j : Fin m, jordanEval x (Lagrange.basis Finset.univ β i) * (raw j).val := by
          refine Finset.sum_congr rfl fun j _ ↦ (hraw_poly j _).symm
      _ = jordanEval x (Lagrange.basis Finset.univ β i) * ∑ j : Fin m, (raw j).val := by
          rw [Finset.mul_sum]
      _ = jordanEval x (Lagrange.basis Finset.univ β i) := by rw [hraw_sum, mul_one]
  have hraw_idem : ∀ i, IsIdempotentElem (raw i).val := by
    intro i
    rw [IsIdempotentElem]
    conv_lhs => arg 1; rw [hraw_eq_lagrange i]
    rw [hraw_poly i, Lagrange.eval_basis_self hβ_inj.injOn (Finset.mem_univ i), one_smul]
  have hraw_orth : Pairwise fun i j ↦ (raw i).val * (raw j).val = 0 := by
    intro i j hij
    conv_lhs => arg 1; rw [hraw_eq_lagrange i]
    rw [hraw_poly j, Lagrange.eval_basis_of_ne hij (Finset.mem_univ j), zero_smul]
  have hraw_x : ∑ i : Fin m, β i • (raw i).val = x := by
    calc ∑ i : Fin m, β i • (raw i).val
        = ∑ i : Fin m, x * (raw i).val := Finset.sum_congr rfl fun i _ ↦ (hraw_eig i).symm
      _ = x * ∑ i : Fin m, (raw i).val := (Finset.mul_sum _ _ _).symm
      _ = x := by rw [hraw_sum, mul_one]
  -- Filter out zero idempotents to obtain strictly nonzero idempotents.
  let nz : Finset (Fin m) := Finset.univ.filter fun i ↦ (raw i).val ≠ 0
  let k := nz.card
  let nzEquiv : Fin k ≃ nz := (Fintype.equivFinOfCardEq (Fintype.card_coe nz)).symm
  let α : Fin k → ℝ := fun i ↦ β (nzEquiv i).val
  let e : Fin k → J := fun i ↦ (raw (nzEquiv i).val).val
  refine ⟨k, α, e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact nzEquiv.injective (Subtype.ext (hβ_inj hij))
  · intro i; exact hraw_idem (nzEquiv i).val
  · intro i; exact (Finset.mem_filter.mp (nzEquiv i).property).2
  · intro i j hij
    exact hraw_orth (fun h ↦ hij (nzEquiv.injective (Subtype.ext h)))
  · calc ∑ i : Fin k, e i
        = ∑ i ∈ nz, (raw i).val := by
          rw [← Finset.sum_coe_sort nz (fun i ↦ (raw i).val)]
          exact Equiv.sum_comp nzEquiv (fun s : nz ↦ (raw s.val).val)
      _ = ∑ i : Fin m, (raw i).val := by
          refine Finset.sum_subset (Finset.subset_univ nz) fun i _ hi ↦ ?_
          simpa only [nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hi
      _ = 1 := hraw_sum
  · calc ∑ i : Fin k, α i • e i
        = ∑ i ∈ nz, β i • (raw i).val := by
          rw [← Finset.sum_coe_sort nz (fun i ↦ β i • (raw i).val)]
          exact Equiv.sum_comp nzEquiv (fun s : nz ↦ β s.val • (raw s.val).val)
      _ = ∑ i : Fin m, β i • (raw i).val := by
          refine Finset.sum_subset (Finset.subset_univ nz) fun i _ hi ↦ ?_
          have h0 : (raw i).val = 0 := by
            simpa only [nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hi
          rw [h0, smul_zero]
      _ = x := hraw_x
  · intro i
    exact ⟨Lagrange.basis Finset.univ β (nzEquiv i).val, (hraw_eq_lagrange (nzEquiv i).val).symm⟩

/-- **Unique sum of idempotents** (Faraut–Korányi Thm. III.1.1 / Paper Prop. 3):
given any two decompositions of `x : J` into pairwise orthogonal idempotents summing to `1`,
for every real scalar `α`, the sum of idempotents attached to eigenvalue `α` is identical. -/
theorem spectral_idempotent_sum_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {x : J} {α₁ : ι₁ → ℝ} {c₁ : ι₁ → J} {α₂ : ι₂ → ℝ} {c₂ : ι₂ → J}
    (hc₁ : ∀ i, IsIdempotentElem (c₁ i)) (horth₁ : Pairwise fun i j ↦ c₁ i * c₁ j = 0)
    (hsum₁ : ∑ i, c₁ i = 1) (hx₁ : ∑ i, α₁ i • c₁ i = x)
    (hc₂ : ∀ i, IsIdempotentElem (c₂ i)) (horth₂ : Pairwise fun i j ↦ c₂ i * c₂ j = 0)
    (hsum₂ : ∑ i, c₂ i = 1) (hx₂ : ∑ i, α₂ i • c₂ i = x)
    (α : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ α₁ i = α), c₁ i =
      ∑ i ∈ Finset.univ.filter (fun i ↦ α₂ i = α), c₂ i := by
  classical
  let S : Finset ℝ := insert α (Finset.univ.image α₁ ∪ Finset.univ.image α₂)
  have hαS : α ∈ S := Finset.mem_insert_self α _
  let p : Polynomial ℝ := Lagrange.basis S id α
  have hp_self : p.eval α = 1 := Lagrange.eval_basis_self (Function.injective_id.injOn) hαS
  have hp_ne : ∀ r ∈ S, r ≠ α → p.eval r = 0 := fun r hr hne ↦
    Lagrange.eval_basis_of_ne (v := id) hne.symm hr
  have h1 : jordanEval x p = ∑ i ∈ Finset.univ.filter (fun i ↦ α₁ i = α), c₁ i := by
    rw [← hx₁, jordanEval_sum_orthogonal_idempotents hc₁ horth₁ hsum₁ p,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ α₁ i = α)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ α₁ i = α), p.eval (α₁ i) • c₁ i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      have hmem : α₁ i ∈ S := Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem α₁ (Finset.mem_univ i)))
      rw [hp_ne (α₁ i) hmem hi.2, zero_smul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi; rw [hi.2, hp_self, one_smul]
  have h2 : jordanEval x p = ∑ i ∈ Finset.univ.filter (fun i ↦ α₂ i = α), c₂ i := by
    rw [← hx₂, jordanEval_sum_orthogonal_idempotents hc₂ horth₂ hsum₂ p,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ α₂ i = α)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ α₂ i = α), p.eval (α₂ i) • c₂ i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      have hmem : α₂ i ∈ S := Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem α₂ (Finset.mem_univ i)))
      rw [hp_ne (α₂ i) hmem hi.2, zero_smul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi; rw [hi.2, hp_self, one_smul]
  exact h1.symm.trans h2

/-- An element `c : J` is a primitive idempotent if and only if `c` is a nonzero idempotent and
its Peirce `1`-subspace is one-dimensional, spanned by `c`. -/
theorem isPrimitiveIdempotent_iff_peirceOne_eq_span [FiniteDimensional ℝ J] {c : J}
    (hc : IsIdempotentElem c) (hne : c ≠ 0) :
    IsPrimitiveIdempotent c ↔ peirceOne ℝ c = Submodule.span ℝ {c} := by
  constructor
  · intro hprim
    apply le_antisymm
    · intro x hx
      let x' : PeirceOne hc := ⟨x, hx⟩
      obtain ⟨k, α, e, _, he_idem, he_ne, _, _, hx_eq, _⟩ :=
        exists_spectral_decomp_distinct x'
      have he_eq_c : ∀ i : Fin k, (e i).val = c := by
        intro i
        have hi_idem : IsIdempotentElem (e i).val := by
          rw [IsIdempotentElem, ← PeirceOne.mul_val, (he_idem i).eq]
        have hci : c * (e i).val = (e i).val := (mem_peirceOne_iff ℝ).mp (e i).mem
        have hrem_idem : IsIdempotentElem (c - (e i).val) := by
          rw [IsIdempotentElem, sub_mul, mul_sub, mul_sub, hc.eq, hci, mul_comm (e i).val c, hci,
            hi_idem.eq]
          abel
        have horth : (e i).val * (c - (e i).val) = 0 := by
          rw [mul_sub, mul_comm (e i).val c, hci, hi_idem.eq, sub_self]
        have hadd : (e i).val + (c - (e i).val) = c := add_sub_cancel _ _
        rcases hprim.2.2 _ _ hi_idem hrem_idem horth hadd with h0 | h0
        · exact absurd (PeirceOne.ext h0) (he_ne i)
        · exact (sub_eq_zero.mp h0).symm
      have hsum_val : ∀ (s : Finset (Fin k)) (f : Fin k → PeirceOne hc),
          (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      have hx_val : x = ∑ i : Fin k, α i • (e i).val := by
        have h := congrArg PeirceOne.val hx_eq.symm
        change x = (∑ i : Fin k, α i • e i).val at h
        rw [hsum_val] at h
        simpa only [PeirceOne.smul_val] using h
      rw [hx_val]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [he_eq_c i]
      exact Submodule.smul_mem _ (α i) (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem, mem_peirceOne_iff]
      exact hc.eq
  · intro hspan
    refine ⟨hc, hne, fun a b ha hb hab hadd ↦ ?_⟩
    have ha_mem : a ∈ peirceOne ℝ c := by
      rw [mem_peirceOne_iff, ← hadd, add_mul, ha.eq, mul_comm b a, hab, add_zero]
    rw [hspan, Submodule.mem_span_singleton] at ha_mem
    obtain ⟨r, hr⟩ := ha_mem
    have hsq : (r * r) • c = r • c := by
      calc (r * r) • c = (r • c) * (r • c) := by rw [smul_mul_smul_comm, hc.eq]
        _ = a * a := by rw [hr]
        _ = a := ha.eq
        _ = r • c := hr.symm
    have hr_sq : r * r = r := by
      have h0 : (r * r - r) • c = 0 := by rw [sub_smul, hsq, sub_self]
      rcases smul_eq_zero.mp h0 with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hne
    have hcases : r = 0 ∨ r = 1 := by
      have hfact : r * (r - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfact with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases hcases with rfl | rfl
    · left; rw [← hr, zero_smul]
    · right
      have hac : a = c := by rw [← hr, one_smul]
      rw [hac] at hadd
      linear_combination (norm := abel) hadd

/-- Every idempotent `e : J` in a finite-dimensional Euclidean Jordan algebra decomposes as a sum
of pairwise orthogonal primitive idempotents. -/
theorem exists_primitive_decomp_of_isIdempotentElem [FiniteDimensional ℝ J] {e : J}
    (he : IsIdempotentElem e) :
    ∃ (k : ℕ) (c : Fin k → J),
      (∀ i, IsPrimitiveIdempotent (c i)) ∧
      (Pairwise fun i j ↦ c i * c j = 0) ∧
      (∑ i, c i = e) := by
  classical
  suffices ∀ d : ℕ, ∀ e : J, IsIdempotentElem e → Module.finrank ℝ (peirceOne ℝ e) ≤ d →
      ∃ (k : ℕ) (c : Fin k → J),
        (∀ i, IsPrimitiveIdempotent (c i)) ∧
        (Pairwise fun i j ↦ c i * c j = 0) ∧
        (∑ i, c i = e) by
    exact this (Module.finrank ℝ (peirceOne ℝ e)) e he le_rfl
  intro d
  induction d with
  | zero =>
    intro e he hd
    have hbot : peirceOne ℝ e = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    have he0 : e = 0 := by
      have hmem : e ∈ (⊥ : Submodule ℝ J) := hbot ▸ (mem_peirceOne_iff ℝ).mpr he.eq
      exact (Submodule.mem_bot ℝ).mp hmem
    exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp [he0]⟩
  | succ d ih =>
    intro e he hd
    by_cases he0 : e = 0
    · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp [he0]⟩
    · by_cases hprim : IsPrimitiveIdempotent e
      · exact ⟨1, fun _ ↦ e, fun _ ↦ hprim, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
          by simp⟩
      · simp only [isPrimitiveIdempotent_iff, he, he0, ne_eq, not_false_eq_true, true_and,
          not_forall, not_or] at hprim
        obtain ⟨a, b, ha, hb, hab, hadd, ha0, hb0⟩ := hprim
        have hle_a : peirceOne ℝ a ≤ peirceOne ℝ e := by
          intro x hx
          have hax_eq : a * x = x := (mem_peirceOne_iff ℝ).mp hx
          rw [mem_peirceOne_iff]
          have hax : e * x = a * x + b * x := by rw [← hadd, add_mul]
          have hbx : b * x = 0 := by
            have hb0' : b ∈ peirceZero ℝ a := (mem_peirceZero_iff ℝ).mpr hab
            exact mul_comm x b ▸ mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ ha hx hb0'
          rw [hax, hax_eq, hbx, add_zero]
        have hle_b : peirceOne ℝ b ≤ peirceOne ℝ e := by
          intro x hx
          have hbx_eq : b * x = x := (mem_peirceOne_iff ℝ).mp hx
          rw [mem_peirceOne_iff]
          have hbx : e * x = a * x + b * x := by rw [← hadd, add_mul]
          have hax : a * x = 0 := by
            have ha0' : a ∈ peirceZero ℝ b := (mem_peirceZero_iff ℝ).mpr (by rw [mul_comm, hab])
            exact mul_comm x a ▸ mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hb hx ha0'
          rw [hbx, hbx_eq, hax, zero_add]
        have hlt_a : peirceOne ℝ a < peirceOne ℝ e := by
          refine lt_of_le_of_ne hle_a fun heq ↦ hb0 ?_
          have hb_mem : b ∈ peirceOne ℝ a := heq ▸ hle_b ((mem_peirceOne_iff ℝ).mpr hb.eq)
          rw [← (mem_peirceOne_iff ℝ).mp hb_mem, hab]
        have hlt_b : peirceOne ℝ b < peirceOne ℝ e := by
          refine lt_of_le_of_ne hle_b fun heq ↦ ha0 ?_
          have ha_mem : a ∈ peirceOne ℝ b := heq ▸ hle_a ((mem_peirceOne_iff ℝ).mpr ha.eq)
          rw [← (mem_peirceOne_iff ℝ).mp ha_mem, mul_comm, hab]
        have hfa : Module.finrank ℝ (peirceOne ℝ a) ≤ d :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hlt_a) hd)
        have hfb : Module.finrank ℝ (peirceOne ℝ b) ≤ d :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hlt_b) hd)
        obtain ⟨ka, ca, hca_p, hca_o, hca_s⟩ := ih a ha hfa
        obtain ⟨kb, cb, hcb_p, hcb_o, hcb_s⟩ := ih b hb hfb
        have hca_mem : ∀ i, ca i ∈ peirceOne ℝ a := fun i ↦ by
          rw [mem_peirceOne_iff, ← hca_s, Finset.sum_mul, Finset.sum_eq_single i]
          · exact (hca_p i).isIdempotentElem.eq
          · intro j _ hji; exact hca_o hji
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        have hcb_mem : ∀ j, cb j ∈ peirceZero ℝ a := fun j ↦ by
          have hmem_b : cb j ∈ peirceOne ℝ b := by
            rw [mem_peirceOne_iff, ← hcb_s, Finset.sum_mul, Finset.sum_eq_single j]
            · exact (hcb_p j).isIdempotentElem.eq
            · intro l _ hlj; exact hcb_o hlj
            · intro hj; exact (hj (Finset.mem_univ j)).elim
          have ha_zero_b : a ∈ peirceZero ℝ b := (mem_peirceZero_iff ℝ).mpr (by rw [mul_comm, hab])
          rw [mem_peirceZero_iff, mul_comm]
          exact mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hb hmem_b ha_zero_b
        refine ⟨ka + kb, Fin.append ca cb, ?_, ?_, ?_⟩
        · intro i
          refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
          · simpa only [Fin.append_left] using hca_p i₁
          · simpa only [Fin.append_right] using hcb_p i₂
        · intro i j hij
          revert hij
          refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
            refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;>
            intro hij
          · simp only [Fin.append_left]
            exact hca_o (fun h ↦ hij (by subst h; rfl))
          · simp only [Fin.append_left, Fin.append_right]
            exact mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ ha (hca_mem i₁) (hcb_mem j₂)
          · simp only [Fin.append_left, Fin.append_right, mul_comm (cb i₂)]
            exact mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ ha (hca_mem j₁) (hcb_mem i₂)
          · simp only [Fin.append_right]
            exact hcb_o (fun h ↦ hij (by subst h; rfl))
        · rw [Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right, hca_s, hcb_s, hadd]

/-- Every finite-dimensional Euclidean Jordan algebra admits a Jordan frame. -/
theorem exists_jordanFrame [FiniteDimensional ℝ J] : ∃ (r : ℕ), Nonempty (JordanFrame J r) := by
  obtain ⟨r, c, hp, ho, hs⟩ :=
    exists_primitive_decomp_of_isIdempotentElem (J := J) IsIdempotentElem.one
  exact ⟨r, ⟨⟨c, hp, ho, hs⟩⟩⟩

/-- **Spectral Theorem (Second Form)** (Faraut–Korányi Thm. III.1.2 / Paper Thm. 2):
every element `x : J` of a finite-dimensional Euclidean Jordan algebra admits a Jordan frame
`F : JordanFrame J r` and real eigenvalues `α : Fin r → ℝ` such that `x = ∑ i, α i • F.idem i`. -/
theorem exists_jordanFrame_spectral_decomp [FiniteDimensional ℝ J] (x : J) :
    ∃ (r : ℕ) (F : JordanFrame J r) (α : Fin r → ℝ), ∑ i, α i • F.idem i = x := by
  classical
  obtain ⟨k, β, e, _, he_idem, _, he_orth, he_sum, hx_eq, _⟩ :=
    exists_spectral_decomp_distinct x
  choose m c hc_prim hc_orth hc_sum using
    fun i : Fin k ↦ exists_primitive_decomp_of_isIdempotentElem (he_idem i)
  let σ := Σ i : Fin k, Fin (m i)
  let r := Fintype.card σ
  let eqv : Fin r ≃ σ := (Fintype.equivFin σ).symm
  let idem : Fin r → J := fun idx ↦ c (eqv idx).1 (eqv idx).2
  let α : Fin r → ℝ := fun idx ↦ β (eqv idx).1
  have hc_mem : ∀ i j, c i j ∈ peirceOne ℝ (e i) := fun i j ↦ by
    rw [mem_peirceOne_iff, ← hc_sum i, Finset.sum_mul, Finset.sum_eq_single j]
    · exact (hc_prim i j).isIdempotentElem.eq
    · intro l _ hlj; exact hc_orth i hlj
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have horth_cross : ∀ {i₁ i₂ : Fin k}, i₁ ≠ i₂ → ∀ j₁ j₂, c i₁ j₁ * c i₂ j₂ = 0 := by
    intro i₁ i₂ hne j₁ j₂
    have hmem0 : c i₂ j₂ ∈ peirceZero ℝ (e i₁) := by
      have he1_zero : e i₁ ∈ peirceZero ℝ (e i₂) :=
        (mem_peirceZero_iff ℝ).mpr (he_orth hne.symm)
      rw [mem_peirceZero_iff, mul_comm]
      exact mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ (he_idem i₂) (hc_mem i₂ j₂) he1_zero
    exact mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ (he_idem i₁) (hc_mem i₁ j₁) hmem0
  let F : JordanFrame J r :=
    { idem := idem
      isPrimitive := fun idx ↦ hc_prim (eqv idx).1 (eqv idx).2
      orthogonal := fun idx₁ idx₂ hne ↦ by
        have hne' : eqv idx₁ ≠ eqv idx₂ := fun h ↦ hne (eqv.injective h)
        change c (eqv idx₁).1 (eqv idx₁).2 * c (eqv idx₂).1 (eqv idx₂).2 = 0
        generalize h1 : eqv idx₁ = s₁ at hne' ⊢
        generalize h2 : eqv idx₂ = s₂ at hne' ⊢
        rcases s₁ with ⟨i₁, j₁⟩
        rcases s₂ with ⟨i₂, j₂⟩
        by_cases hi : i₁ = i₂
        · subst hi
          exact hc_orth i₁ (fun h ↦ hne' (by subst h; rfl))
        · exact horth_cross hi j₁ j₂
      sum_eq_one := by
        calc ∑ idx : Fin r, idem idx
            = ∑ s : σ, c s.1 s.2 := Equiv.sum_comp eqv (fun s : σ ↦ c s.1 s.2)
          _ = ∑ i : Fin k, ∑ j : Fin (m i), c i j := Fintype.sum_sigma _
          _ = ∑ i : Fin k, e i := Finset.sum_congr rfl fun i _ ↦ hc_sum i
          _ = 1 := he_sum }
  refine ⟨r, F, α, ?_⟩
  calc ∑ idx : Fin r, α idx • F.idem idx
      = ∑ s : σ, β s.1 • c s.1 s.2 := Equiv.sum_comp eqv (fun s : σ ↦ β s.1 • c s.1 s.2)
    _ = ∑ i : Fin k, ∑ j : Fin (m i), β i • c i j := Fintype.sum_sigma _
    _ = ∑ i : Fin k, β i • ∑ j : Fin (m i), c i j :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.smul_sum).symm
    _ = ∑ i : Fin k, β i • e i := Finset.sum_congr rfl fun i _ ↦ by rw [hc_sum i]
    _ = x := hx_eq

end PrimitiveAndSpectral

end CommJordan
