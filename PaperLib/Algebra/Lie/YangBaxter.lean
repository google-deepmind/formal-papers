module

public import PaperLib.Algebra.Lie.InvertibleDerivation
public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Geometry.Lie.ComplexProduct
public import PaperLib.Geometry.Lie.SymmetricPair
public import Mathlib.Algebra.Lie.Derivation.Basic
public import TauCeti.Algebra.Lie.InvariantForm.Basic

/-!
# Classical and Modified Yang–Baxter Equations, $\mathcal{O}$-Operators, Lie Triple Systems,
# and Current Algebras

Formalization over commutative rings of five connected constructions:
1. Operator Yang–Baxter tensor `LinearMap.yangBaxterOp`, CYBE/MYBE (`LinearMap.IsCYBE`,
   `LinearMap.IsMYBE`), invertible derivation criteria, and the skew-symmetric $r$-matrix `[bm]`
   theorem (`LieAlgebra.cybeDualMul`, `LieAlgebra.cybeSchouten`, `LieAlgebra.dualMetric`).
2. LSA coboundary `LinearMap.lsaCoboundary` and $\mathcal{O}$-operators `LinearMap.oOperator`,
   with their Nijenhuis decomposition (using `LinearMap.nijenhuisTorsion` from
   `PaperLib.Geometry.Lie.ComplexProduct`) and inversion theorem.
3. General Lie triple systems `LinearMap.IsLieTripleSystem`, bridge to `IsSymmetricDecomposition`,
   and the general $\mathbb{Z}_2$-graded bracket theorem (`LinearMap.z2GradedOddTriple`).
4. Non-unital truncated polynomial algebra `TruncatedNilpPoly`, current Lie algebra
   `TruncatedCurrentLie`, current left-symmetric product `LinearMap.truncatedCurrentMul`, and
   bijective scaling derivations.
5. Non-vacuity and sharpness `[Nontrivial]` witnesses for all five structures.

## Main declarations

* `LinearMap.yangBaxterOp`, `LinearMap.IsCYBE`, `LinearMap.IsMYBE`,
  `LinearMap.isCYBE_iff_symm_derivation`, `LieAlgebra.isCYBE_lieBracket_iff_exists_lieDerivation`.
* `LieAlgebra.cybeDualMul`, `LieAlgebra.cybeSchouten`, `LieAlgebra.isLeftSymmetric_cybeDualMul`,
  `LieAlgebra.dualMetric`, `LieAlgebra.isSymm_dualMetric`, `LieAlgebra.nondegenerate_dualMetric`,
  `LieAlgebra.dualMetric_cybeDualMul_skew`, `LieAlgebra.two_nsmul_dualMetric_cybeDualMul_eq_koszul`.
* `LinearMap.lsaCoboundary`, `LinearMap.oOperator`,
  `LinearMap.oOperator_eq_nijenhuis_add_comp_lsaCoboundary`,
  `LinearMap.oOperator_eq_zero_iff_lsaCoboundary_symm_eq_zero`.
* `LinearMap.IsLieTripleSystem`, `LieAlgebra.IsSymmetricDecomposition.isLieTripleSystem_lieTriple`,
  `LinearMap.z2GradedOddTriple`, `LinearMap.isLieTripleSystem_z2GradedOddTriple`.
* `TruncatedNilpPoly`, `TruncatedNilpPoly.scaleDeriv`, `TruncatedNilpPoly.bijective_scaleDeriv`,
  `TruncatedCurrentLie`, `TruncatedCurrentLie.scaleLieDeriv`,
  `TruncatedCurrentLie.bijective_scaleLieDeriv`, `LinearMap.truncatedCurrentMul`,
  `LinearMap.isLeftSymmetric_truncatedCurrentMul`, `LinearMap.truncatedCurrentScale`,
  `LinearMap.truncatedCurrentScale_derivation`, `LinearMap.bijective_truncatedCurrentScale`.
* `LinearMap.exists_isCYBE_and_not_isCYBE`, `LinearMap.exists_isMYBE_and_not_isMYBE`,
  `LinearMap.exists_isLieTripleSystem_and_not_isLieTripleSystem`.
-/

public section

/-! ### Part 1: Operator Yang–Baxter Tensor, CYBE, MYBE, and Skew-Symmetric $r$-Matrices -/

namespace LinearMap

section YangBaxterOp

variable {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G] (bracket : G →ₗ[R] G →ₗ[R] G)

/-- The operator Yang–Baxter tensor `YB(A)(x, y) = A [A x, y] + A [x, A y] - [A x, A y]`. -/
@[expose] def yangBaxterOp (A : Module.End R G) : G →ₗ[R] G →ₗ[R] G :=
  LinearMap.mk₂ R (fun x y ↦ A (bracket (A x) y) + A (bracket x (A y)) - bracket (A x) (A y))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, smul_add, smul_sub])

/-- Definitional expansion of `LinearMap.yangBaxterOp`. -/
theorem yangBaxterOp_def (A : Module.End R G) (x y : G) :
    yangBaxterOp bracket A x y =
      A (bracket (A x) y) + A (bracket x (A y)) - bracket (A x) (A y) := rfl

@[simp, grind =] theorem yangBaxterOp_apply (A : Module.End R G) (x y : G) :
    yangBaxterOp bracket A x y =
      A (bracket (A x) y) + A (bracket x (A y)) - bracket (A x) (A y) := rfl

/-- When `bracket` is alternating (`bracket x x = 0`), `yangBaxterOp bracket A` is alternating. -/
theorem yangBaxterOp_self (hself : ∀ x : G, bracket x x = 0) (A : Module.End R G) (x : G) :
    yangBaxterOp bracket A x x = 0 := by
  rw [yangBaxterOp_apply, hself (A x), sub_zero, ← map_add,
    bracket_skew_of_self hself (A x) x, add_neg_cancel, map_zero]

/-- When `bracket` is alternating, `yangBaxterOp bracket A` is skew-symmetric. -/
theorem yangBaxterOp_swap (hself : ∀ x : G, bracket x x = 0) (A : Module.End R G) (x y : G) :
    yangBaxterOp bracket A y x = -yangBaxterOp bracket A x y :=
  bracket_skew_of_self (yangBaxterOp_self bracket hself A) x y

/-- The operator *classical Yang–Baxter equation* (CYBE): `yangBaxterOp bracket A = 0`. -/
@[expose] def IsCYBE (A : Module.End R G) : Prop := yangBaxterOp bracket A = 0

/-- Definitional unfolding of `LinearMap.IsCYBE`. -/
theorem isCYBE_def (A : Module.End R G) : IsCYBE bracket A ↔ yangBaxterOp bracket A = 0 := Iff.rfl

@[simp, grind =] theorem isCYBE_iff (A : Module.End R G) :
    IsCYBE bracket A ↔
      ∀ x y : G, A (bracket (A x) y) + A (bracket x (A y)) = bracket (A x) (A y) := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · simpa only [yangBaxterOp_apply, LinearMap.zero_apply, sub_eq_zero] using
      congrArg (fun f : G →ₗ[R] G →ₗ[R] G ↦ f x y) h
  · ext x y; simpa only [yangBaxterOp_apply, LinearMap.zero_apply, sub_eq_zero] using h x y

/-- The zero endomorphism always solves the classical Yang–Baxter equation. -/
theorem isCYBE_zero : IsCYBE bracket 0 := by rw [isCYBE_iff]; intro _ _; simp

/-- The operator *modified Yang–Baxter equation* (MYBE) with parameter `t : R`:
`yangBaxterOp bracket A x y = t • bracket x y` for all `x, y`. -/
@[expose] def IsMYBE (t : R) (A : Module.End R G) : Prop :=
  ∀ x y : G, yangBaxterOp bracket A x y = t • bracket x y

/-- Definitional unfolding of `LinearMap.IsMYBE`. -/
theorem isMYBE_def (t : R) (A : Module.End R G) :
    IsMYBE bracket t A ↔ ∀ x y : G, yangBaxterOp bracket A x y = t • bracket x y := Iff.rfl

@[simp, grind =] theorem isMYBE_iff (t : R) (A : Module.End R G) :
    IsMYBE bracket t A ↔
      ∀ x y : G,
        A (bracket (A x) y) + A (bracket x (A y)) - bracket (A x) (A y) = t • bracket x y :=
  Iff.rfl

/-- Parameter `t = 0` in the modified Yang–Baxter equation recovers the CYBE. -/
theorem isMYBE_zero_iff_isCYBE (A : Module.End R G) :
    IsMYBE bracket 0 A ↔ IsCYBE bracket A := by simp [sub_eq_zero]

/-- The identity endomorphism solves the modified Yang–Baxter equation with parameter `t = 1`. -/
theorem isMYBE_one_id : IsMYBE bracket 1 LinearMap.id := fun _ _ ↦ by simp

/-- **Invertible CYBE criterion**: a linear automorphism `A : G ≃ₗ[R] G` satisfies the operator
CYBE if and only if its inverse `A.symm` is a derivation of `bracket`. -/
theorem isCYBE_iff_symm_derivation (A : G ≃ₗ[R] G) :
    IsCYBE bracket A.toLinearMap ↔
      ∀ x y : G, A.symm (bracket x y) = bracket (A.symm x) y + bracket x (A.symm y) := by
  rw [isCYBE_iff]; constructor
  · intro h x y
    have hxy := h (A.symm x) (A.symm y)
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at hxy
    rw [← map_add, add_comm] at hxy; exact A.symm_apply_eq.mpr hxy.symm
  · intro h x y
    have hxy := h (A x) (A y); simp only [LinearEquiv.symm_apply_apply] at hxy
    have hA : bracket (A x) (A y) = A (bracket x (A y) + bracket (A x) y) :=
      A.symm_apply_eq.mp hxy
    rw [map_add, add_comm] at hA; simpa only [LinearEquiv.coe_toLinearMap] using hA.symm

end YangBaxterOp

end LinearMap

namespace LieAlgebra

section InvertibleCYBE

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- For a Lie algebra `L` and linear automorphism `A : L ≃ₗ[R] L`, `A` solves the operator CYBE
for `LieAlgebra.lieBracket R L` iff `A.symm` is the linear map of a `LieDerivation R L L`. -/
theorem isCYBE_lieBracket_iff_exists_lieDerivation (A : L ≃ₗ[R] L) :
    LinearMap.IsCYBE (LieAlgebra.lieBracket R L) A.toLinearMap ↔
      ∃ D : LieDerivation R L L, D.toLinearMap = A.symm.toLinearMap := by
  rw [LinearMap.isCYBE_iff_symm_derivation]; constructor
  · intro h
    refine ⟨{ toLinearMap := A.symm.toLinearMap, leibniz' := fun x y ↦ ?_ }, rfl⟩
    have hxy := h x y
    simp only [LieAlgebra.lieBracket_apply] at hxy; simp only [LinearEquiv.coe_toLinearMap]
    rw [hxy, ← lie_skew y (A.symm x), sub_neg_eq_add, add_comm]
  · rintro ⟨D, hD⟩ x y
    have happly : ∀ z : L, A.symm z = D z := fun z ↦ (DFunLike.congr_fun hD z).symm
    simp only [LieAlgebra.lieBracket_apply, happly]; rw [D.apply_lie_eq_add, add_comm]

/-- Dual bilinear product `cybeDualMul rSharp α β = ad*_{r♯ α} β` on `Module.Dual R L`, given
pointwise by `(cybeDualMul rSharp α β) x = -β ⁅rSharp α, x⁆`. -/
@[expose] def cybeDualMul (rSharp : Module.Dual R L →ₗ[R] L) :
    Module.Dual R L →ₗ[R] Module.Dual R L →ₗ[R] Module.Dual R L :=
  LinearMap.mk₂ R
    (fun α β ↦
      { toFun := fun x ↦ -β ⁅rSharp α, x⁆
        map_add' := fun _ _ ↦ by rw [lie_add, map_add, neg_add]
        map_smul' := fun _ _ ↦ by rw [lie_smul, map_smul, RingHom.id_apply, smul_neg] })
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, map_add, add_lie, neg_add])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul, smul_lie, mul_neg])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, neg_add])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_neg])

/-- Definitional expansion of `LieAlgebra.cybeDualMul`. -/
theorem cybeDualMul_def (rSharp : Module.Dual R L →ₗ[R] L) (α β : Module.Dual R L) (x : L) :
    cybeDualMul rSharp α β x = -β ⁅rSharp α, x⁆ := rfl

@[simp, grind =] theorem cybeDualMul_apply (rSharp : Module.Dual R L →ₗ[R] L)
    (α β : Module.Dual R L) (x : L) : cybeDualMul rSharp α β x = -β ⁅rSharp α, x⁆ := rfl

/-- Evaluation of the commutator bracket of `cybeDualMul rSharp`. -/
theorem commBracket_cybeDualMul_apply (rSharp : Module.Dual R L →ₗ[R] L)
    (α β : Module.Dual R L) (x : L) :
    LinearMap.commBracket (cybeDualMul rSharp) α β x = α ⁅rSharp β, x⁆ - β ⁅rSharp α, x⁆ := by
  simp only [LinearMap.commBracket_apply, LinearMap.sub_apply, cybeDualMul_apply]; abel

/-- The Schouten–Yang–Baxter obstruction `rSharp ([α, β]_r) - ⁅rSharp α, rSharp β⁆`. -/
@[expose] def cybeSchouten (rSharp : Module.Dual R L →ₗ[R] L) :
    Module.Dual R L →ₗ[R] Module.Dual R L →ₗ[R] L :=
  LinearMap.mk₂ R
    (fun α β ↦ rSharp (LinearMap.commBracket (cybeDualMul rSharp) α β) - ⁅rSharp α, rSharp β⁆)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, add_lie]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_lie, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, lie_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, lie_smul, smul_sub])

/-- Definitional expansion of `LieAlgebra.cybeSchouten`. -/
theorem cybeSchouten_def (rSharp : Module.Dual R L →ₗ[R] L) (α β : Module.Dual R L) :
    cybeSchouten rSharp α β =
      rSharp (LinearMap.commBracket (cybeDualMul rSharp) α β) - ⁅rSharp α, rSharp β⁆ := rfl

@[simp, grind =] theorem cybeSchouten_apply (rSharp : Module.Dual R L →ₗ[R] L)
    (α β : Module.Dual R L) :
    cybeSchouten rSharp α β =
      rSharp (LinearMap.commBracket (cybeDualMul rSharp) α β) - ⁅rSharp α, rSharp β⁆ := rfl

/-- If `cybeSchouten rSharp` vanishes identically, then `cybeDualMul rSharp` is left-symmetric. -/
theorem isLeftSymmetric_cybeDualMul (rSharp : Module.Dual R L →ₗ[R] L)
    (hcybe : ∀ α β : Module.Dual R L, cybeSchouten rSharp α β = 0) :
    LinearMap.IsLeftSymmetric (cybeDualMul rSharp) := by
  rw [LinearMap.isLeftSymmetric_iff_algCurvature_eq_zero]; intro α β; ext γ x
  have hhom : rSharp (cybeDualMul rSharp α β - cybeDualMul rSharp β α) = ⁅rSharp α, rSharp β⁆ :=
    sub_eq_zero.mp (hcybe α β)
  simp only [LinearMap.algCurvature_apply, LinearMap.zero_apply, LinearMap.sub_apply,
    cybeDualMul_apply]
  rw [hhom, lie_lie, map_sub]; abel

/-- The dual bilinear form `B*(α, β) = B (flat.symm α) (flat.symm β)` induced via `flat`. -/
@[expose] def dualMetric (B : LinearMap.BilinForm R L) (flat : L ≃ₗ[R] Module.Dual R L) :
    LinearMap.BilinForm R (Module.Dual R L) :=
  B.compl₁₂ flat.symm.toLinearMap flat.symm.toLinearMap

/-- Definitional expansion of `LieAlgebra.dualMetric`. -/
theorem dualMetric_def (B : LinearMap.BilinForm R L) (flat : L ≃ₗ[R] Module.Dual R L) :
    dualMetric B flat = B.compl₁₂ flat.symm.toLinearMap flat.symm.toLinearMap := rfl

@[simp, grind =] theorem dualMetric_apply (B : LinearMap.BilinForm R L)
    (flat : L ≃ₗ[R] Module.Dual R L) (α β : Module.Dual R L) :
    dualMetric B flat α β = B (flat.symm α) (flat.symm β) := rfl

/-- If `B` is symmetric, then `dualMetric B flat` is symmetric. -/
theorem isSymm_dualMetric {B : LinearMap.BilinForm R L} (hBs : B.IsSymm)
    (flat : L ≃ₗ[R] Module.Dual R L) : (dualMetric B flat).IsSymm :=
  ⟨fun α β ↦ hBs.eq (flat.symm α) (flat.symm β)⟩

/-- If `flat x y = B x y` and `B` is symmetric, then `dualMetric B flat` is nondegenerate. -/
theorem nondegenerate_dualMetric {B : LinearMap.BilinForm R L} (hBs : B.IsSymm)
    (flat : L ≃ₗ[R] Module.Dual R L) (hflat : ∀ x y : L, flat x y = B x y) :
    (dualMetric B flat).Nondegenerate := by
  refine ⟨fun α hα ↦ flat.symm.injective ?_, fun β hβ ↦ flat.symm.injective ?_⟩
  · rw [map_zero]; apply flat.injective; ext y
    rw [map_zero, LinearMap.zero_apply, hflat, ← flat.symm_apply_apply y]; exact hα (flat y)
  · rw [map_zero]; apply flat.injective; ext x
    rw [map_zero, LinearMap.zero_apply, hflat, hBs.eq, ← flat.symm_apply_apply x]; exact hβ (flat x)

/-- **`[bm]` left-multiplication skewness**: for a symmetric Lie-invariant bilinear form `B` with
musical isomorphism `flat` (`flat x y = B x y`), left multiplication by `cybeDualMul rSharp α` is
skew-symmetric for `dualMetric B flat`. -/
theorem dualMetric_cybeDualMul_skew {B : LinearMap.BilinForm R L} (hBs : B.IsSymm)
    (hBinv : B.lieInvariant L) (flat : L ≃ₗ[R] Module.Dual R L)
    (hflat : ∀ x y : L, flat x y = B x y) (rSharp : Module.Dual R L →ₗ[R] L)
    (α β γ : Module.Dual R L) :
    dualMetric B flat (cybeDualMul rSharp α β) γ +
      dualMetric B flat β (cybeDualMul rSharp α γ) = 0 := by
  have hpair : ∀ δ : Module.Dual R L, ∀ x : L, B (flat.symm δ) x = δ x := fun δ x ↦ by
    rw [← hflat (flat.symm δ) x, flat.apply_symm_apply]
  have h1 : dualMetric B flat (cybeDualMul rSharp α β) γ =
      -B (flat.symm β) ⁅rSharp α, flat.symm γ⁆ := by
    rw [dualMetric_apply, hpair, cybeDualMul_apply, ← hpair]
  have h2 : dualMetric B flat β (cybeDualMul rSharp α γ) =
      -B (flat.symm γ) ⁅rSharp α, flat.symm β⁆ := by
    rw [dualMetric_apply, hBs.eq, hpair, cybeDualMul_apply, ← hpair]
  rw [h1, h2, hBs.eq (flat.symm γ) ⁅rSharp α, flat.symm β⁆, hBinv (rSharp α) (flat.symm β)
    (flat.symm γ)]; abel

/-- **`[bm]` Koszul formula**: for a symmetric Lie-invariant bilinear form `B` with musical
isomorphism `flat` (`flat x y = B x y`), `cybeDualMul rSharp` satisfies Koszul's formula with
respect to `dualMetric B flat` and its commutator bracket. -/
theorem two_nsmul_dualMetric_cybeDualMul_eq_koszul {B : LinearMap.BilinForm R L} (hBs : B.IsSymm)
    (hBinv : B.lieInvariant L) (flat : L ≃ₗ[R] Module.Dual R L)
    (hflat : ∀ x y : L, flat x y = B x y) (rSharp : Module.Dual R L →ₗ[R] L)
    (α β γ : Module.Dual R L) :
    let g := dualMetric B flat
    let br := LinearMap.commBracket (cybeDualMul rSharp)
    2 • g (cybeDualMul rSharp α β) γ = g (br α β) γ + g (br γ α) β + g (br γ β) α := by
  intro g br
  have hg := isSymm_dualMetric hBs flat
  have hskew := dualMetric_cybeDualMul_skew hBs hBinv flat hflat rSharp
  have hbr : ∀ a b, br a b = cybeDualMul rSharp a b - cybeDualMul rSharp b a := fun _ _ ↦ rfl
  rw [hbr α β, hbr γ α, hbr γ β]; simp only [map_sub, LinearMap.sub_apply]
  have h1 : g (cybeDualMul rSharp β α) γ + g (cybeDualMul rSharp β γ) α = 0 := by
    rw [hg.eq (cybeDualMul rSharp β γ) α]; exact hskew β α γ
  have h2 : g (cybeDualMul rSharp γ α) β + g (cybeDualMul rSharp γ β) α = 0 := by
    rw [hg.eq (cybeDualMul rSharp γ β) α]; exact hskew γ α β
  have h3 : g (cybeDualMul rSharp α γ) β = -g (cybeDualMul rSharp α β) γ := by
    rw [hg.eq (cybeDualMul rSharp α γ) β]; exact eq_neg_of_add_eq_zero_right (hskew α β γ)
  rw [two_nsmul]
  have hrel :
      g (cybeDualMul rSharp α β) γ - g (cybeDualMul rSharp β α) γ +
          (g (cybeDualMul rSharp γ α) β - g (cybeDualMul rSharp α γ) β) +
          (g (cybeDualMul rSharp γ β) α - g (cybeDualMul rSharp β γ) α) =
        g (cybeDualMul rSharp α β) γ - g (cybeDualMul rSharp α γ) β +
          (g (cybeDualMul rSharp γ α) β + g (cybeDualMul rSharp γ β) α) -
          (g (cybeDualMul rSharp β α) γ + g (cybeDualMul rSharp β γ) α) := by abel
  rw [hrel, h3, h2, h1]; abel

end InvertibleCYBE

end LieAlgebra

/-! ### Part 2: $\mathcal{O}$-Operators, Nijenhuis Torsion, and LSA Coboundary $\delta(A)$ -/

namespace LinearMap

section OOperator

variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]

/-- Left-symmetric coboundary tensor `δ(A)(x, y) = x · A y - y · A x - A [x, y]`. -/
@[expose]
def lsaCoboundary (mul : U →ₗ[R] U →ₗ[R] U) (A : Module.End R U) : U →ₗ[R] U →ₗ[R] U :=
  LinearMap.mk₂ R (fun x y ↦ mul x (A y) - mul y (A x) - A (commBracket mul x y))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])

/-- Definitional expansion of `LinearMap.lsaCoboundary`. -/
theorem lsaCoboundary_def (mul : U →ₗ[R] U →ₗ[R] U) (A : Module.End R U) (x y : U) :
    lsaCoboundary mul A x y = mul x (A y) - mul y (A x) - A (commBracket mul x y) := rfl

@[simp, grind =] theorem lsaCoboundary_apply (mul : U →ₗ[R] U →ₗ[R] U) (A : Module.End R U)
    (x y : U) :
    lsaCoboundary mul A x y = mul x (A y) - mul y (A x) - A (commBracket mul x y) := rfl

/-- The $\mathcal{O}$-operator tensor `[A x, A y] - (A ((A x) · y) - A ((A y) · x))`. -/
@[expose] def oOperator (mul : U →ₗ[R] U →ₗ[R] U) (A : Module.End R U) : U →ₗ[R] U →ₗ[R] U :=
  LinearMap.mk₂ R (fun x y ↦ commBracket mul (A x) (A y) - (A (mul (A x) y) - A (mul (A y) x)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])

/-- Definitional expansion of `LinearMap.oOperator`. -/
theorem oOperator_def (mul : U →ₗ[R] U →ₗ[R] U) (A : Module.End R U) (x y : U) :
    oOperator mul A x y = commBracket mul (A x) (A y) - (A (mul (A x) y) - A (mul (A y) x)) := rfl

@[simp, grind =] theorem oOperator_apply (mul : U →ₗ[R] U →ₗ[R] U) (A : Module.End R U)
    (x y : U) :
    oOperator mul A x y = commBracket mul (A x) (A y) - (A (mul (A x) y) - A (mul (A y) x)) := rfl

/-- Decomposition `O(A)(x, y) = N_A(x, y) + A (δ(A)(x, y))`. -/
theorem oOperator_eq_nijenhuis_add_comp_lsaCoboundary (mul : U →ₗ[R] U →ₗ[R] U)
    (A : Module.End R U) (x y : U) :
    oOperator mul A x y =
      nijenhuisTorsion (commBracket mul) A x y + A (lsaCoboundary mul A x y) := by
  simp only [oOperator_apply, nijenhuisTorsion_apply, lsaCoboundary_apply, commBracket_apply,
    map_sub]; abel

/-- For an invertible endomorphism `A : U ≃ₗ[R] U`, `O(A) = 0` iff `δ(A.symm) = 0`. -/
theorem oOperator_eq_zero_iff_lsaCoboundary_symm_eq_zero (mul : U →ₗ[R] U →ₗ[R] U)
    (A : U ≃ₗ[R] U) :
    oOperator mul A.toLinearMap = 0 ↔ lsaCoboundary mul A.symm.toLinearMap = 0 := by
  constructor
  · intro h; ext x y
    have hxy := congrArg (fun f : U →ₗ[R] U →ₗ[R] U ↦ f (A.symm x) (A.symm y)) h
    simp only [oOperator_apply, LinearMap.zero_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, sub_eq_zero] at hxy
    simp only [lsaCoboundary_apply, LinearMap.zero_apply, LinearEquiv.coe_toLinearMap, sub_eq_zero]
    rw [← map_sub] at hxy; exact (A.symm_apply_eq.mpr hxy).symm
  · intro h; ext x y
    have hxy := congrArg (fun f : U →ₗ[R] U →ₗ[R] U ↦ f (A x) (A y)) h
    simp only [lsaCoboundary_apply, LinearMap.zero_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, sub_eq_zero] at hxy
    simp only [oOperator_apply, LinearMap.zero_apply, LinearEquiv.coe_toLinearMap, sub_eq_zero]
    have hf : A (mul (A x) y - mul (A y) x) = commBracket mul (A x) (A y) :=
      (A.symm_apply_eq.mp hxy.symm).symm
    rw [map_sub] at hf; exact hf.symm

end OOperator

/-! ### Part 3: General Lie Triple Systems and $\mathbb{Z}_2$-Graded Lie Algebra Bridge -/

section LieTripleSystem

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- An `R`-trilinear map `T` defines a *Lie triple system* if it is alternating in the first two
arguments, satisfies the cyclic Jacobi sum identity, and obeys the left derivation law. -/
@[expose] def IsLieTripleSystem (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) : Prop :=
  (∀ x z : V, T x x z = 0) ∧
  (∀ x y z : V, T x y z + T y z x + T z x y = 0) ∧
  (∀ u v x y z : V, T u v (T x y z) = T (T u v x) y z + T x (T u v y) z + T x y (T u v z))

/-- Definitional unfolding of `LinearMap.IsLieTripleSystem`. -/
theorem isLieTripleSystem_def (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) :
    IsLieTripleSystem T ↔
      (∀ x z : V, T x x z = 0) ∧
      (∀ x y z : V, T x y z + T y z x + T z x y = 0) ∧
      (∀ u v x y z : V, T u v (T x y z) = T (T u v x) y z + T x (T u v y) z + T x y (T u v z)) :=
  Iff.rfl

@[simp, grind =] theorem isLieTripleSystem_iff (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) :
    IsLieTripleSystem T ↔
      (∀ x z : V, T x x z = 0) ∧
      (∀ x y z : V, T x y z + T y z x + T z x y = 0) ∧
      (∀ u v x y z : V, T u v (T x y z) = T (T u v x) y z + T x (T u v y) z + T x y (T u v z)) :=
  Iff.rfl

/-- Skew-symmetry in the first two arguments of a Lie triple system. -/
theorem IsLieTripleSystem.swap_left {T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V}
    (hT : IsLieTripleSystem T) (x y z : V) : T y x z = -T x y z := by
  have h := hT.1 (x + y) z
  simp only [map_add, LinearMap.add_apply, hT.1 x z, hT.1 y z, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The zero trilinear map defines a Lie triple system on any `R`-module. -/
theorem isLieTripleSystem_zero : IsLieTripleSystem (0 : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp⟩

end LieTripleSystem

section Z2Graded

variable {R V₀ V₁ : Type*} [CommRing R] [AddCommGroup V₀] [Module R V₀]
variable [AddCommGroup V₁] [Module R V₁]

/-- Odd-part ternary bracket `(bracket (bracket (0, u) (0, v)) (0, w)).2` on `V₁`. -/
@[expose] def z2GradedOddTriple (bracket : (V₀ × V₁) →ₗ[R] (V₀ × V₁) →ₗ[R] (V₀ × V₁)) :
    V₁ →ₗ[R] V₁ →ₗ[R] V₁ →ₗ[R] V₁ :=
  LinearMap.mk₂ R
    (fun u v ↦
      (LinearMap.snd R V₀ V₁).comp ((bracket (bracket (0, u) (0, v))).comp (LinearMap.inr R V₀ V₁)))
    (fun u₁ u₂ v ↦ LinearMap.ext fun w ↦ by
      have h0 : ((0 : V₀), u₁ + u₂) = (0, u₁) + (0, u₂) := Prod.ext (add_zero 0).symm rfl
      change (bracket (bracket (0, u₁ + u₂) (0, v)) (0, w)).2 = _
      rw [h0, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, Prod.snd_add]; rfl)
    (fun r u v ↦ LinearMap.ext fun w ↦ by
      have h0 : ((0 : V₀), r • u) = r • (0, u) := Prod.ext (smul_zero r).symm rfl
      change (bracket (bracket (0, r • u) (0, v)) (0, w)).2 = _
      rw [h0, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply]; rfl)
    (fun u v₁ v₂ ↦ LinearMap.ext fun w ↦ by
      have h0 : ((0 : V₀), v₁ + v₂) = (0, v₁) + (0, v₂) := Prod.ext (add_zero 0).symm rfl
      change (bracket (bracket (0, u) (0, v₁ + v₂)) (0, w)).2 = _
      rw [h0, map_add, map_add, LinearMap.add_apply, Prod.snd_add]; rfl)
    (fun r u v ↦ LinearMap.ext fun w ↦ by
      have h0 : ((0 : V₀), r • v) = r • (0, v) := Prod.ext (smul_zero r).symm rfl
      change (bracket (bracket (0, u) (0, r • v)) (0, w)).2 = _
      rw [h0, map_smul, map_smul, LinearMap.smul_apply]; rfl)

/-- Definitional expansion of `LinearMap.z2GradedOddTriple`. -/
theorem z2GradedOddTriple_def (bracket : (V₀ × V₁) →ₗ[R] (V₀ × V₁) →ₗ[R] (V₀ × V₁))
    (u v w : V₁) : z2GradedOddTriple bracket u v w = (bracket (bracket (0, u) (0, v)) (0, w)).2 :=
  rfl

@[simp, grind =] theorem z2GradedOddTriple_apply
    (bracket : (V₀ × V₁) →ₗ[R] (V₀ × V₁) →ₗ[R] (V₀ × V₁)) (u v w : V₁) :
    z2GradedOddTriple bracket u v w = (bracket (bracket (0, u) (0, v)) (0, w)).2 := rfl

/-- **$\mathbb{Z}_2$-graded Lie algebra bridge**: for any alternating Jacobi `R`-bilinear bracket
on `V₀ × V₁` satisfying `[V₀, V₁] ⊆ V₁` and `[V₁, V₁] ⊆ V₀` (the even closure `[V₀, V₀] ⊆ V₀` is
not required), the odd ternary bracket `z2GradedOddTriple bracket` satisfies `IsLieTripleSystem`. -/
theorem isLieTripleSystem_z2GradedOddTriple (bracket : (V₀ × V₁) →ₗ[R] (V₀ × V₁) →ₗ[R] (V₀ × V₁))
    (hself : ∀ z : V₀ × V₁, bracket z z = 0)
    (hjac : ∀ a b c : V₀ × V₁,
      bracket a (bracket b c) + bracket b (bracket c a) + bracket c (bracket a b) = 0)
    (h01 : ∀ (x : V₀) (v : V₁), (bracket (x, 0) (0, v)).1 = 0)
    (h11 : ∀ u v : V₁, (bracket (0, u) (0, v)).2 = 0) :
    IsLieTripleSystem (z2GradedOddTriple bracket) := by
  have hodd : ∀ u v w : V₁,
      bracket (bracket (0, u) (0, v)) (0, w) = (0, z2GradedOddTriple bracket u v w) := fun u v w ↦
    Prod.ext (by
      have hev : bracket (0, u) (0, v) = ((bracket (0, u) (0, v)).1, 0) := Prod.ext rfl (h11 u v)
      rw [hev, h01]) rfl
  have hleib := bracket_leibniz_of_jacobi hself hjac
  refine ⟨fun x z ↦ by simp [z2GradedOddTriple_apply, hself (0, x)], fun x y z ↦ ?_,
    fun u v x y z ↦ ?_⟩
  · simp only [z2GradedOddTriple_apply]
    have hskew := bracket_skew_of_self hself
    have hsum :
        bracket (bracket (0, x) (0, y)) (0, z) + bracket (bracket (0, y) (0, z)) (0, x) +
          bracket (bracket (0, z) (0, x)) (0, y) = 0 := by
      rw [hskew (0, z) (bracket (0, x) (0, y)), hskew (0, x) (bracket (0, y) (0, z)),
        hskew (0, y) (bracket (0, z) (0, x))]
      have hj := congrArg Neg.neg (hjac (0, x) (0, y) (0, z))
      rw [neg_zero] at hj; rw [← hj]; abel
    simpa only [Prod.snd_add, Prod.snd_zero] using congrArg Prod.snd hsum
  · change (bracket (bracket (0, u) (0, v)) (0, z2GradedOddTriple bracket x y z)).2 =
      (bracket (bracket (0, z2GradedOddTriple bracket u v x) (0, y)) (0, z)).2 +
      (bracket (bracket (0, x) (0, z2GradedOddTriple bracket u v y)) (0, z)).2 +
      (bracket (bracket (0, x) (0, y)) (0, z2GradedOddTriple bracket u v z)).2
    rw [← hodd x y z, ← hodd u v x, ← hodd u v y, ← hodd u v z]
    have hstep := hleib (bracket (0, u) (0, v)) (bracket (0, x) (0, y)) (0, z)
    rw [hleib (bracket (0, u) (0, v)) (0, x) (0, y), map_add, LinearMap.add_apply] at hstep
    simpa only [Prod.snd_add] using congrArg Prod.snd hstep

end Z2Graded

end LinearMap

namespace LieAlgebra.IsSymmetricDecomposition

/-- Every symmetric decomposition `(K, P)` equips `P` with a `LinearMap.IsLieTripleSystem` via
`h.lieTriple`. -/
theorem isLieTripleSystem_lieTriple {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {K : LieSubalgebra R L} {P : Submodule R L} (h : IsSymmetricDecomposition K P) :
    LinearMap.IsLieTripleSystem h.lieTriple :=
  ⟨h.lieTriple_self, h.lieTriple_jacobi, h.lieTriple_lieTriple⟩

end LieAlgebra.IsSymmetricDecomposition

/-! ### Part 4: Non-Unital Truncated Polynomial Algebra and Current Algebras -/

section TruncatedSumHelpers

private lemma truncated_triple_sum_right {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin n → Fin n → Fin n → M) (k : Fin n) :
    (∑ a : Fin n, ∑ m : Fin n, if a.val + m.val + 1 = k.val then
      ∑ b : Fin n, ∑ c : Fin n, if b.val + c.val + 1 = m.val then f a b c else 0 else 0) =
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, if a.val + b.val + c.val + 2 =
        k.val then f a b c else 0 := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let g : Fin n → Fin n → Fin n → M := fun m b c ↦
    if a.val + m.val + 1 = k.val ∧ b.val + c.val + 1 = m.val then f a b c else 0
  have h1 : (∑ m : Fin n, if a.val + m.val + 1 = k.val then
      ∑ b : Fin n, ∑ c : Fin n, if b.val + c.val + 1 = m.val then f a b c else 0 else 0) =
      ∑ m : Fin n, ∑ b : Fin n, ∑ c : Fin n, g m b c :=
    Finset.sum_congr rfl fun m _ ↦ by
      by_cases ham : a.val + m.val + 1 = k.val
      · simp only [g, ham, true_and, ite_true]
      · simp [g, ham]
  rw [h1, (Finset.sum_comm).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases habc : a.val + b.val + c.val + 2 = k.val
  · simp only [habc, ite_true]
    let m₀ : Fin n := ⟨b.val + c.val + 1, by omega⟩
    rw [Finset.sum_eq_single m₀]
    · have hc : a.val + m₀.val + 1 = k.val ∧ b.val + c.val + 1 = m₀.val :=
        ⟨by dsimp [m₀]; omega, rfl⟩
      simp only [g, hc, and_self, ite_true]
    · intro m _ hm
      have hne : ¬ (a.val + m.val + 1 = k.val ∧ b.val + c.val + 1 = m.val) :=
          fun ⟨_, h2⟩ ↦ hm (Fin.ext h2.symm)
      simp only [g, hne, ite_false]
    · intro hmem; exact (hmem (Finset.mem_univ m₀)).elim
  · simp only [habc, ite_false]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hne : ¬ (a.val + m.val + 1 = k.val ∧ b.val + c.val + 1 = m.val) :=
        fun ⟨h1, h2⟩ ↦ habc (by omega)
    simp only [g, hne, ite_false]

private lemma truncated_triple_sum_left {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin n → Fin n → Fin n → M) (k : Fin n) :
    (∑ m : Fin n, ∑ c : Fin n, if m.val + c.val + 1 = k.val then
      ∑ a : Fin n, ∑ b : Fin n, if a.val + b.val + 1 = m.val then f a b c else 0 else 0) =
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, if a.val + b.val + c.val + 2 =
        k.val then f a b c else 0 := by
  have h1 : (∑ m : Fin n, ∑ c : Fin n, if m.val + c.val + 1 = k.val then
      ∑ a : Fin n, ∑ b : Fin n, if a.val + b.val + 1 = m.val then f a b c else 0 else 0) =
    ∑ c : Fin n, ∑ m : Fin n, if c.val + m.val + 1 = k.val then
      ∑ a : Fin n, ∑ b : Fin n, if a.val + b.val + 1 = m.val then f a b c else 0 else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases h : c.val + m.val + 1 = k.val
    · have h' : m.val + c.val + 1 = k.val := by omega
      simp only [h, h', ite_true]
    · have h' : m.val + c.val + 1 ≠ k.val := fun heq ↦ h (by omega)
      simp only [h, h', ite_false]
  rw [h1, truncated_triple_sum_right (fun c a b ↦ f a b c) k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ (Finset.sum_comm).trans <|
    Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases h : a.val + b.val + c.val + 2 = k.val
  · have h' : c.val + a.val + b.val + 2 = k.val := by omega
    simp only [h, h', ite_true]
  · have h' : c.val + a.val + b.val + 2 ≠ k.val := fun heq ↦ h (by omega)
    simp only [h, h', ite_false]

private lemma truncated_conv_left {M : Type*} [AddCommMonoid M] {n : ℕ}
    (op : M → M → M) (h0 : ∀ y, op 0 y = 0) (hsum : ∀ s (f : Fin n → M) y,
      op (∑ i ∈ s, f i) y = ∑ i ∈ s, op (f i) y) (x y z : Fin n → M) (k : Fin n) :
    (∑ m : Fin n, ∑ c : Fin n, if m.val + c.val + 1 = k.val then
      op (∑ a : Fin n, ∑ b : Fin n, if a.val + b.val + 1 = m.val then op (x a) (y b) else 0) (z c)
      else 0) =
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      if a.val + b.val + c.val + 2 = k.val then op (op (x a) (y b)) (z c) else 0 := by
  rw [← truncated_triple_sum_left]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    split_ifs
    · simp only [hsum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [h0]
    · rfl

private lemma truncated_conv_right {M : Type*} [AddCommMonoid M] {n : ℕ}
    (op : M → M → M) (h0 : ∀ x, op x 0 = 0) (hsum : ∀ s (f : Fin n → M) x,
      op x (∑ i ∈ s, f i) = ∑ i ∈ s, op x (f i)) (x y z : Fin n → M) (k : Fin n) :
    (∑ a : Fin n, ∑ m : Fin n, if a.val + m.val + 1 = k.val then
      op (x a) (∑ b : Fin n, ∑ c : Fin n, if b.val + c.val + 1 = m.val then op (y b) (z c) else 0)
      else 0) =
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      if a.val + b.val + c.val + 2 = k.val then op (x a) (op (y b) (z c)) else 0 := by
  rw [← truncated_triple_sum_right]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    split_ifs
    · simp only [hsum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [h0]
    · rfl

private lemma truncated_double_swap {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin n → Fin n → M) (k : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, if i.val + j.val + 1 = k.val then f i j else 0) =
    ∑ i : Fin n, ∑ j : Fin n, if i.val + j.val + 1 = k.val then f j i else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : i.val + j.val + 1 = k.val
  · have h' : j.val + i.val + 1 = k.val := by omega
    simp only [h, h', ite_true]
  · have h' : j.val + i.val + 1 ≠ k.val := fun heq ↦ h (by omega)
    simp only [h, h', ite_false]

private lemma truncated_triple_swap {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin n → Fin n → Fin n → M) (k : Fin n) :
    (∑ b : Fin n, ∑ a : Fin n, ∑ c : Fin n, if b.val + a.val + c.val + 2 =
        k.val then f a b c else 0) =
    ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, if a.val + b.val + c.val + 2 =
        k.val then f a b c else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases h : a.val + b.val + c.val + 2 = k.val
  · have h' : b.val + a.val + c.val + 2 = k.val := by omega
    simp only [h, h', ite_true]
  · have h' : b.val + a.val + c.val + 2 ≠ k.val := fun heq ↦ h (by omega)
    simp only [h, h', ite_false]

private lemma natCast_succ_add_succ {R : Type*} [CommRing R] {a b c : ℕ} (h : a + b + 1 = c) :
    ((c + 1 : ℕ) : R) = ((a + 1 : ℕ) : R) + ((b + 1 : ℕ) : R) := by
  rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)

private lemma truncated_bijective_scale {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (hu : ∀ k : Fin n, IsUnit ((k.val + 1 : ℕ) : R)) :
    Function.Bijective (fun (x : Fin n → M) (k : Fin n) ↦ ((k.val + 1 : ℕ) : R) • x k) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun x k ↦ (↑(hu k).unit⁻¹ : R) • x k, fun x ↦ funext fun k ↦ ?_, fun x ↦ funext fun k ↦ ?_⟩
  · set u := (hu k).unit; have hu' : ((k.val + 1 : ℕ) : R) = (u : R) := (hu k).unit_spec.symm
    change (↑u⁻¹ : R) • (((k.val + 1 : ℕ) : R) • x k) = x k
    rw [hu', smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  · set u := (hu k).unit; have hu' : ((k.val + 1 : ℕ) : R) = (u : R) := (hu k).unit_spec.symm
    change ((k.val + 1 : ℕ) : R) • ((↑u⁻¹ : R) • x k) = x k
    rw [hu', smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

end TruncatedSumHelpers

/-- The non-unital truncated polynomial algebra $\mathcal{A}_n = \bigoplus_{i=1}^n R e_i$ with
basis indexed by `Fin n` (`k : Fin n` represents degree `k.1 + 1`) and multiplication
`e_{i+1} * e_{j+1} = e_{i+j+2}` when `i + j + 1 < n`, else `0`. -/
@[ext] structure TruncatedNilpPoly (R : Type*) (n : ℕ) where
  /-- Coordinate tuple in `Fin n → R`, where `coeff k` is the coefficient of `e_{k+1}`. -/
  coeff : Fin n → R

namespace TruncatedNilpPoly

section Basic

variable {R : Type*} {n : ℕ}

instance [Zero R] : Zero (TruncatedNilpPoly R n) := ⟨⟨0⟩⟩

instance [Zero R] : Inhabited (TruncatedNilpPoly R n) := ⟨0⟩

instance [Add R] : Add (TruncatedNilpPoly R n) := ⟨fun x y ↦ ⟨x.coeff + y.coeff⟩⟩

instance [Neg R] : Neg (TruncatedNilpPoly R n) := ⟨fun x ↦ ⟨-x.coeff⟩⟩

instance [Sub R] : Sub (TruncatedNilpPoly R n) := ⟨fun x y ↦ ⟨x.coeff - y.coeff⟩⟩

instance [SMul ℕ R] : SMul ℕ (TruncatedNilpPoly R n) := ⟨fun m x ↦ ⟨m • x.coeff⟩⟩

instance [SMul ℤ R] : SMul ℤ (TruncatedNilpPoly R n) := ⟨fun z x ↦ ⟨z • x.coeff⟩⟩

instance [SMul R R] : SMul R (TruncatedNilpPoly R n) := ⟨fun r x ↦ ⟨r • x.coeff⟩⟩

@[simp, grind =] theorem zero_coeff [Zero R] (k : Fin n) :
    (0 : TruncatedNilpPoly R n).coeff k = 0 := rfl

@[simp, grind =] theorem add_coeff [Add R] (x y : TruncatedNilpPoly R n) (k : Fin n) :
    (x + y).coeff k = x.coeff k + y.coeff k := rfl

@[simp, grind =] theorem neg_coeff [Neg R] (x : TruncatedNilpPoly R n) (k : Fin n) :
    (-x).coeff k = -x.coeff k := rfl

@[simp, grind =] theorem sub_coeff [Sub R] (x y : TruncatedNilpPoly R n) (k : Fin n) :
    (x - y).coeff k = x.coeff k - y.coeff k := rfl

@[simp] theorem nsmul_coeff [SMul ℕ R] (m : ℕ) (x : TruncatedNilpPoly R n) (k : Fin n) :
    (m • x).coeff k = m • x.coeff k := rfl

@[simp] theorem zsmul_coeff [SMul ℤ R] (z : ℤ) (x : TruncatedNilpPoly R n) (k : Fin n) :
    (z • x).coeff k = z • x.coeff k := rfl

@[simp, grind =] theorem smul_coeff [SMul R R] (r : R) (x : TruncatedNilpPoly R n) (k : Fin n) :
    (r • x).coeff k = r • x.coeff k := rfl

/-- Convolution multiplication on `TruncatedNilpPoly R n`. -/
instance instMul [CommRing R] : Mul (TruncatedNilpPoly R n) where
  mul x y :=
    ⟨fun k ↦ ∑ i : Fin n, ∑ j : Fin n, if i.val + j.val + 1 =
        k.val then x.coeff i * y.coeff j else 0⟩

@[simp, grind =] theorem mul_coeff [CommRing R] (x y : TruncatedNilpPoly R n) (k : Fin n) :
    (x * y).coeff k =
      ∑ i : Fin n, ∑ j : Fin n, if i.val + j.val + 1 =
          k.val then x.coeff i * y.coeff j else 0 := rfl

instance instAddCommGroup [CommRing R] : AddCommGroup (TruncatedNilpPoly R n) :=
  Function.Injective.addCommGroup TruncatedNilpPoly.coeff (fun _ _ h ↦ TruncatedNilpPoly.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule [CommRing R] : Module R (TruncatedNilpPoly R n) :=
  Function.Injective.module R
    { toFun := TruncatedNilpPoly.coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ TruncatedNilpPoly.ext h) (fun _ _ ↦ rfl)

/-- Commutative associative non-unital ring structure on `TruncatedNilpPoly R n`. -/
instance instNonUnitalCommRing [CommRing R] : NonUnitalCommRing (TruncatedNilpPoly R n) where
  left_distrib _ _ _ := by
    ext k; simp only [mul_coeff, add_coeff, mul_add, ite_add_zero, Finset.sum_add_distrib]
  right_distrib _ _ _ := by
    ext k; simp only [mul_coeff, add_coeff, add_mul, ite_add_zero, Finset.sum_add_distrib]
  zero_mul _ := by ext k; simp
  mul_zero _ := by ext k; simp
  mul_comm x y := by
    ext k; simp only [mul_coeff]
    rw [truncated_double_swap (fun i j ↦ x.coeff i * y.coeff j) k]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      split_ifs <;> simp [mul_comm]
  mul_assoc x y z := by
    ext k; simp only [mul_coeff]
    rw [truncated_conv_left (· * ·) zero_mul (fun s f c ↦ Finset.sum_mul s f c)
        x.coeff y.coeff z.coeff k,
      truncated_conv_right (· * ·) mul_zero (fun s f c ↦ Finset.mul_sum s f c)
        x.coeff y.coeff z.coeff k]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_assoc]

instance instIsScalarTower [CommRing R] :
    IsScalarTower R (TruncatedNilpPoly R n) (TruncatedNilpPoly R n) where
  smul_assoc _ _ _ := by
    ext k; simp only [mul_coeff, smul_coeff, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      split_ifs <;> simp [mul_assoc]

instance instSMulCommClass [CommRing R] :
    SMulCommClass R (TruncatedNilpPoly R n) (TruncatedNilpPoly R n) where
  smul_comm _ _ _ := by
    ext k; simp only [mul_coeff, smul_coeff, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      split_ifs <;> simp [mul_left_comm]

/-- Standard basis element `e_{i+1}` of `TruncatedNilpPoly R n`, with `1` in slot `i : Fin n`. -/
@[expose]
def basisElem [CommRing R] (i : Fin n) : TruncatedNilpPoly R n := ⟨fun k ↦ if k = i then 1 else 0⟩

@[simp, grind =] theorem basisElem_coeff [CommRing R] (i k : Fin n) :
    (basisElem (R := R) i).coeff k = if k = i then 1 else 0 := rfl

/-- Product of standard basis elements: `e_{i+1} * e_{j+1} = e_{i+j+2}` if `i + j + 1 < n`. -/
theorem basisElem_mul_basisElem [CommRing R] (i j : Fin n) :
    basisElem (R := R) i * basisElem (R := R) j =
      if h : i.val + j.val + 1 < n then basisElem ⟨i.val + j.val + 1, h⟩ else 0 := by
  ext k; rw [mul_coeff]
  have hsum : (∑ a : Fin n, ∑ b : Fin n, if a.val + b.val + 1 = k.val then
        (basisElem (R := R) i).coeff a * (basisElem (R := R) j).coeff b else 0) =
      if i.val + j.val + 1 = k.val then (1 : R) else 0 := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  rw [hsum]
  by_cases hlt : i.val + j.val + 1 < n
  · simp only [hlt, dite_true, basisElem_coeff]
    by_cases h : i.val + j.val + 1 = k.val
    · have hk : k = ⟨i.val + j.val + 1, hlt⟩ := Fin.ext h.symm
      rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true hk)]
    · have hk : k ≠ ⟨i.val + j.val + 1, hlt⟩ := fun heq ↦ h (congrArg Fin.val heq).symm
      simp only [h, hk, ite_false]
  · simp only [hlt, dite_false, zero_coeff]
    have hne : i.val + j.val + 1 ≠ k.val := fun heq ↦ hlt (heq ▸ k.isLt)
    simp only [hne, ite_false]

/-- The degree scaling derivation `scaleDeriv` on `TruncatedNilpPoly R n`. -/
@[expose]
def scaleDeriv (R : Type*) [CommRing R] (n : ℕ) : Module.End R (TruncatedNilpPoly R n) where
  toFun x := ⟨fun k ↦ ((k.val + 1 : ℕ) : R) * x.coeff k⟩
  map_add' _ _ := by ext k; simp [mul_add]
  map_smul' _ _ := by ext k; simp [mul_left_comm]

/-- Definitional expansion of `TruncatedNilpPoly.scaleDeriv`. -/
theorem scaleDeriv_def (R : Type*) [CommRing R] (n : ℕ) (x : TruncatedNilpPoly R n) (k : Fin n) :
    (scaleDeriv R n x).coeff k = ((k.val + 1 : ℕ) : R) * x.coeff k := rfl

@[simp, grind =] theorem scaleDeriv_coeff (R : Type*) [CommRing R] (n : ℕ)
    (x : TruncatedNilpPoly R n) (k : Fin n) :
    (scaleDeriv R n x).coeff k = ((k.val + 1 : ℕ) : R) * x.coeff k := rfl

/-- `scaleDeriv R n` is a derivation of the non-unital algebra `TruncatedNilpPoly R n`. -/
theorem scaleDeriv_mul (R : Type*) [CommRing R] (n : ℕ) (x y : TruncatedNilpPoly R n) :
    scaleDeriv R n (x * y) = scaleDeriv R n x * y + x * scaleDeriv R n y := by
  ext k
  simp only [scaleDeriv_coeff, mul_coeff, add_coeff, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : i.val + j.val + 1 = k.val
  · simp only [h, ite_true, natCast_succ_add_succ (R := R) h]; ring
  · simp [h]

/-- `scaleDeriv R n` is bijective whenever every degree `k.1 + 1` (`k : Fin n`) is a unit in `R`. -/
theorem bijective_scaleDeriv {R : Type*} [CommRing R] {n : ℕ}
    (hu : ∀ k : Fin n, IsUnit ((k.val + 1 : ℕ) : R)) : Function.Bijective (scaleDeriv R n) :=
  ⟨fun _ _ h ↦ TruncatedNilpPoly.ext ((truncated_bijective_scale (M := R) hu).1
      (congrArg TruncatedNilpPoly.coeff h)),
    fun y ↦ let ⟨x, hx⟩ := (truncated_bijective_scale (M := R) hu).2 y.coeff
      ⟨⟨x⟩, TruncatedNilpPoly.ext hx⟩⟩

end Basic
end TruncatedNilpPoly

/-- Truncated current Lie algebra `L ⊗_R \mathcal{A}_n` realized on `Fin n → L` with bracket
`[x, y]_k = ∑_{i + j + 1 = k} ⁅x i, y j⁆`. -/
@[ext] structure TruncatedCurrentLie (R L : Type*) (n : ℕ) where
  /-- Coordinate tuple in `Fin n → L`, where `coeff k` is the coefficient of `e_{k+1}`. -/
  coeff : Fin n → L

namespace TruncatedCurrentLie

section Basic
variable {R L : Type*} {n : ℕ}

instance [Zero L] : Zero (TruncatedCurrentLie R L n) := ⟨⟨0⟩⟩

instance [Zero L] : Inhabited (TruncatedCurrentLie R L n) := ⟨0⟩

instance [Add L] : Add (TruncatedCurrentLie R L n) := ⟨fun x y ↦ ⟨x.coeff + y.coeff⟩⟩

instance [Neg L] : Neg (TruncatedCurrentLie R L n) := ⟨fun x ↦ ⟨-x.coeff⟩⟩

instance [Sub L] : Sub (TruncatedCurrentLie R L n) := ⟨fun x y ↦ ⟨x.coeff - y.coeff⟩⟩

instance [SMul ℕ L] : SMul ℕ (TruncatedCurrentLie R L n) := ⟨fun m x ↦ ⟨m • x.coeff⟩⟩

instance [SMul ℤ L] : SMul ℤ (TruncatedCurrentLie R L n) := ⟨fun z x ↦ ⟨z • x.coeff⟩⟩

instance [SMul R L] : SMul R (TruncatedCurrentLie R L n) := ⟨fun r x ↦ ⟨r • x.coeff⟩⟩

@[simp, grind =] theorem zero_coeff [Zero L] (k : Fin n) :
    (0 : TruncatedCurrentLie R L n).coeff k = 0 := rfl

@[simp, grind =] theorem add_coeff [Add L] (x y : TruncatedCurrentLie R L n) (k : Fin n) :
    (x + y).coeff k = x.coeff k + y.coeff k := rfl

@[simp, grind =] theorem neg_coeff [Neg L] (x : TruncatedCurrentLie R L n) (k : Fin n) :
    (-x).coeff k = -x.coeff k := rfl

@[simp, grind =] theorem sub_coeff [Sub L] (x y : TruncatedCurrentLie R L n) (k : Fin n) :
    (x - y).coeff k = x.coeff k - y.coeff k := rfl

@[simp] theorem nsmul_coeff [SMul ℕ L] (m : ℕ) (x : TruncatedCurrentLie R L n) (k : Fin n) :
    (m • x).coeff k = m • x.coeff k := rfl

@[simp] theorem zsmul_coeff [SMul ℤ L] (z : ℤ) (x : TruncatedCurrentLie R L n) (k : Fin n) :
    (z • x).coeff k = z • x.coeff k := rfl

@[simp, grind =] theorem smul_coeff [SMul R L] (r : R) (x : TruncatedCurrentLie R L n)
    (k : Fin n) : (r • x).coeff k = r • x.coeff k := rfl

instance instAddCommGroup [AddCommGroup L] : AddCommGroup (TruncatedCurrentLie R L n) :=
  Function.Injective.addCommGroup TruncatedCurrentLie.coeff
    (fun _ _ h ↦ TruncatedCurrentLie.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Current Lie bracket on `TruncatedCurrentLie R L n`. -/
instance instBracket [LieRing L] : Bracket (TruncatedCurrentLie R L n) (TruncatedCurrentLie R L n)
    where
  bracket x y :=
    ⟨fun k ↦ ∑ i : Fin n, ∑ j : Fin n, if i.val + j.val + 1 =
        k.val then ⁅x.coeff i, y.coeff j⁆ else 0⟩

@[simp, grind =] theorem lie_coeff [LieRing L] (x y : TruncatedCurrentLie R L n) (k : Fin n) :
    ⁅x, y⁆.coeff k =
      ∑ i : Fin n, ∑ j : Fin n, if i.val + j.val + 1 =
          k.val then ⁅x.coeff i, y.coeff j⁆ else 0 := rfl

/-- Lie ring structure on `TruncatedCurrentLie R L n`. -/
instance instLieRing [LieRing L] : LieRing (TruncatedCurrentLie R L n) where
  add_lie _ _ _ := by
    ext k; simp only [lie_coeff, add_coeff, add_lie, ite_add_zero, Finset.sum_add_distrib]
  lie_add _ _ _ := by
    ext k; simp only [lie_coeff, add_coeff, lie_add, ite_add_zero, Finset.sum_add_distrib]
  lie_self x := by
    ext k; simp only [lie_coeff, zero_coeff]
    have hsplit : (∑ i, ∑ j, if i.val + j.val + 1 = k.val then ⁅x.coeff i, x.coeff j⁆ else 0) =
        (∑ i, ∑ j, if i.val + j.val + 1 = k.val ∧
            i.val < j.val then ⁅x.coeff i, x.coeff j⁆ else 0) +
        (∑ i, ∑ j, if i.val + j.val + 1 = k.val ∧
            j.val < i.val then ⁅x.coeff i, x.coeff j⁆ else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : i.val + j.val + 1 = k.val
      · rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · simp [h, hlt, not_lt_of_gt hlt]
        · have hij : i = j := Fin.ext heq; subst hij; simp [h, lie_self]
        · simp [h, hgt, not_lt_of_gt hgt]
      · simp [h]
    rw [hsplit]
    have hswap : (∑ i, ∑ j, if i.val + j.val + 1 = k.val ∧
        j.val < i.val then ⁅x.coeff i, x.coeff j⁆ else 0) =
        ∑ i, ∑ j, if i.val + j.val + 1 = k.val ∧
            i.val < j.val then ⁅x.coeff j, x.coeff i⁆ else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : i.val + j.val + 1 = k.val ∧ i.val < j.val
      · have h' : j.val + i.val + 1 = k.val ∧ i.val < j.val := ⟨by omega, h.2⟩
        simp only [h, h', and_self, ite_true]
      · have h' : ¬ (j.val + i.val + 1 = k.val ∧ i.val < j.val) := fun ⟨h1, h2⟩ ↦ h ⟨by omega, h2⟩
        simp only [h, h', ite_false]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h : i.val + j.val + 1 = k.val ∧ i.val < j.val
    · simp only [h.1, h.2, and_self, ite_true]
      rw [← lie_skew (x.coeff j) (x.coeff i), add_neg_cancel]
    · simp only [h, ite_false, add_zero]
  leibniz_lie x y z := by
    ext k; simp only [lie_coeff, add_coeff]
    rw [truncated_conv_right (⁅·, ·⁆) lie_zero (fun s f c ↦ lie_sum s f c)
        x.coeff y.coeff z.coeff k,
      truncated_conv_left (⁅·, ·⁆) zero_lie (fun s f c ↦ sum_lie s f c)
        x.coeff y.coeff z.coeff k,
      truncated_conv_right (⁅·, ·⁆) lie_zero (fun s f c ↦ lie_sum s f c)
        y.coeff x.coeff z.coeff k,
      truncated_triple_swap (fun a b c ↦ ⁅y.coeff b, ⁅x.coeff a, z.coeff c⁆⁆) k]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases h : a.val + b.val + c.val + 2 = k.val
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h),
        ite_eq_left_of_eq_true _ _ (eq_true h)]
      exact leibniz_lie _ _ _
    · simp only [h, ite_false, add_zero]

end Basic

section LieAlgebraStructure
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}

instance instModule : Module R (TruncatedCurrentLie R L n) :=
  Function.Injective.module R
    { toFun := TruncatedCurrentLie.coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ TruncatedCurrentLie.ext h) (fun _ _ ↦ rfl)

/-- `R`-Lie algebra structure on `TruncatedCurrentLie R L n`. -/
instance instLieAlgebra : LieAlgebra R (TruncatedCurrentLie R L n) where
  lie_smul _ _ _ := by
    ext k; simp only [lie_coeff, smul_coeff, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      split_ifs <;> simp [lie_smul]

end LieAlgebraStructure

section ScaleDeriv

/-- The degree scaling Lie derivation on `TruncatedCurrentLie R L n`, multiplying slot `k` by
`((k.1 + 1 : ℕ) : R)`. -/
@[expose] def scaleLieDeriv (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] (n : ℕ) :
    LieDerivation R (TruncatedCurrentLie R L n) (TruncatedCurrentLie R L n) where
  toFun x := ⟨fun k ↦ ((k.val + 1 : ℕ) : R) • x.coeff k⟩
  map_add' _ _ := by ext k; exact smul_add _ _ _
  map_smul' _ _ := by ext k; exact smul_comm _ _ _
  leibniz' x y := by
    ext k
    change ((k.val + 1 : ℕ) : R) •
        (∑ i, ∑ j, if i.val + j.val + 1 = k.val then ⁅x.coeff i, y.coeff j⁆ else 0) =
      (∑ i, ∑ j, if i.val + j.val + 1 =
          k.val then ⁅x.coeff i, ((j.val + 1 : ℕ) : R) • y.coeff j⁆ else 0) -
      (∑ i, ∑ j, if i.val + j.val + 1 =
          k.val then ⁅y.coeff i, ((j.val + 1 : ℕ) : R) • x.coeff j⁆ else 0)
    rw [truncated_double_swap (fun j i ↦ ⁅y.coeff j, ((i.val + 1 : ℕ) : R) • x.coeff i⁆) k,
      Finset.smul_sum]
    simp_rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i.val + j.val + 1 = k.val
    · simp only [h, ite_true, lie_smul]
      rw [← lie_skew (y.coeff j) (x.coeff i), smul_neg, sub_neg_eq_add, ← add_smul,
        ← natCast_succ_add_succ (R := R) (show j.val + i.val + 1 = k.val by omega)]
    · simp [h]

/-- Definitional expansion of `TruncatedCurrentLie.scaleLieDeriv`. -/
theorem scaleLieDeriv_def (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] (n : ℕ)
    (x : TruncatedCurrentLie R L n) (k : Fin n) :
    (scaleLieDeriv R L n x).coeff k = ((k.val + 1 : ℕ) : R) • x.coeff k := rfl

@[simp, grind =] theorem scaleLieDeriv_coeff (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] (n : ℕ) (x : TruncatedCurrentLie R L n) (k : Fin n) :
    (scaleLieDeriv R L n x).coeff k = ((k.val + 1 : ℕ) : R) • x.coeff k := rfl

/-- `scaleLieDeriv R L n` is bijective whenever every degree `k.1 + 1` (`k : Fin n`) is a unit in
`R`. -/
theorem bijective_scaleLieDeriv {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {n : ℕ}
    (hu : ∀ k : Fin n, IsUnit ((k.val + 1 : ℕ) : R)) : Function.Bijective (scaleLieDeriv R L n) :=
  ⟨fun _ _ h ↦ TruncatedCurrentLie.ext ((truncated_bijective_scale (M := L) hu).1
      (congrArg TruncatedCurrentLie.coeff h)),
    fun y ↦ let ⟨x, hx⟩ := (truncated_bijective_scale (M := L) hu).2 y.coeff
      ⟨⟨x⟩, TruncatedCurrentLie.ext hx⟩⟩

end ScaleDeriv
end TruncatedCurrentLie

namespace LinearMap

section TruncatedCurrentMul
variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]

/-- Truncated current bilinear multiplication on `Fin n → U` associated to `mul`. -/
@[expose] def truncatedCurrentMul (mul : U →ₗ[R] U →ₗ[R] U) (n : ℕ) :
    (Fin n → U) →ₗ[R] (Fin n → U) →ₗ[R] (Fin n → U) :=
  LinearMap.mk₂ R
    (fun x y k ↦ ∑ i : Fin n, ∑ j : Fin n, if i.val + j.val + 1 = k.val then mul (x i) (y j) else 0)
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.add_apply, map_add, LinearMap.add_apply, ite_add_zero, Finset.sum_add_distrib])
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp)
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.add_apply, map_add, ite_add_zero, Finset.sum_add_distrib])
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, map_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp)

/-- Definitional expansion of `LinearMap.truncatedCurrentMul`. -/
theorem truncatedCurrentMul_def (mul : U →ₗ[R] U →ₗ[R] U) (n : ℕ) (x y : Fin n → U) (k : Fin n) :
    truncatedCurrentMul mul n x y k =
      ∑ i : Fin n, ∑ j : Fin n, if i.val + j.val + 1 = k.val then mul (x i) (y j) else 0 := rfl

@[simp, grind =] theorem truncatedCurrentMul_apply (mul : U →ₗ[R] U →ₗ[R] U) (n : ℕ)
    (x y : Fin n → U) (k : Fin n) :
    truncatedCurrentMul mul n x y k =
      ∑ i : Fin n, ∑ j : Fin n, if i.val + j.val + 1 = k.val then mul (x i) (y j) else 0 := rfl

/-- Tensoring a left-symmetric product `mul` with `TruncatedNilpPoly R n` preserves
left-symmetry. -/
theorem isLeftSymmetric_truncatedCurrentMul {mul : U →ₗ[R] U →ₗ[R] U}
    (h : IsLeftSymmetric mul) (n : ℕ) : IsLeftSymmetric (truncatedCurrentMul mul n) := by
  intro x y z; funext k
  have hL : ∀ u v : Fin n → U,
      truncatedCurrentMul mul n (truncatedCurrentMul mul n u v) z k =
        ∑ a, ∑ b, ∑ c, if a.val + b.val + c.val + 2 =
            k.val then mul (mul (u a) (v b)) (z c) else 0 :=
    fun u v ↦ truncated_conv_left (fun a b ↦ mul a b) (fun _ ↦ by simp)
      (fun _ _ _ ↦ by simp [map_sum, LinearMap.sum_apply]) u v z k
  have hR : ∀ u v : Fin n → U,
      truncatedCurrentMul mul n u (truncatedCurrentMul mul n v z) k =
        ∑ a, ∑ b, ∑ c, if a.val + b.val + c.val + 2 =
            k.val then mul (u a) (mul (v b) (z c)) else 0 :=
    fun u v ↦ truncated_conv_right (fun a b ↦ mul a b) (fun _ ↦ by simp)
      (fun _ _ _ ↦ by simp [map_sum]) u v z k
  simp only [mulAssociator_apply, Pi.sub_apply, hL, hR]
  have hsub : ∀ f g : Fin n → Fin n → Fin n → U,
      (∑ a, ∑ b, ∑ c, f a b c) - (∑ a, ∑ b, ∑ c, g a b c) =
      ∑ a, ∑ b, ∑ c, (f a b c - g a b c) := fun _ _ ↦ by simp_rw [Finset.sum_sub_distrib]
  rw [hsub, hsub]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases habc : a.val + b.val + c.val + 2 = k.val
  · have h' : b.val + a.val + c.val + 2 = k.val := by omega
    simp only [habc, h', ite_true]; exact h (x a) (y b) (z c)
  · have h' : b.val + a.val + c.val + 2 ≠ k.val := fun heq ↦ habc (by omega)
    simp only [habc, h', ite_false]

end TruncatedCurrentMul

section TruncatedCurrentScale

/-- Degree scaling endomorphism `x ↦ (k ↦ (k.1 + 1 : R) • x k)` on `Fin n → U`. -/
@[expose]
def truncatedCurrentScale (R U : Type*) [CommRing R] [AddCommGroup U] [Module R U] (n : ℕ) :
    Module.End R (Fin n → U) where
  toFun x k := ((k.val + 1 : ℕ) : R) • x k
  map_add' _ _ := funext fun _ ↦ smul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ smul_comm _ _ _

/-- Definitional expansion of `LinearMap.truncatedCurrentScale`. -/
theorem truncatedCurrentScale_def (R U : Type*) [CommRing R] [AddCommGroup U] [Module R U]
    (n : ℕ) (x : Fin n → U) (k : Fin n) :
    truncatedCurrentScale R U n x k = ((k.val + 1 : ℕ) : R) • x k := rfl

@[simp, grind =] theorem truncatedCurrentScale_apply (R U : Type*) [CommRing R] [AddCommGroup U]
    [Module R U] (n : ℕ) (x : Fin n → U) (k : Fin n) :
    truncatedCurrentScale R U n x k = ((k.val + 1 : ℕ) : R) • x k := rfl

/-- `truncatedCurrentScale R U n` is a derivation of `truncatedCurrentMul mul n`. -/
theorem truncatedCurrentScale_derivation {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]
    (mul : U →ₗ[R] U →ₗ[R] U) (n : ℕ) (x y : Fin n → U) :
    truncatedCurrentScale R U n (truncatedCurrentMul mul n x y) =
      truncatedCurrentMul mul n (truncatedCurrentScale R U n x) y +
      truncatedCurrentMul mul n x (truncatedCurrentScale R U n y) := by
  funext k
  simp only [truncatedCurrentScale_apply, truncatedCurrentMul_apply, Pi.add_apply,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : i.val + j.val + 1 = k.val
  · simp only [h, ite_true, map_smul, LinearMap.smul_apply, ← add_smul,
      natCast_succ_add_succ (R := R) h]
  · simp [h]

/-- `truncatedCurrentScale R U n` is bijective when every degree `k.1 + 1` is a unit in `R`. -/
theorem bijective_truncatedCurrentScale {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]
    {n : ℕ} (hu : ∀ k : Fin n, IsUnit ((k.val + 1 : ℕ) : R)) :
    Function.Bijective (truncatedCurrentScale R U n) :=
  truncated_bijective_scale (M := U) hu

end TruncatedCurrentScale

/-! ### Part 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses
variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Positive and negative witness for `LinearMap.IsCYBE` on `R × R`. -/
theorem exists_isCYBE_and_not_isCYBE :
    let br := commBracket (nonAssocLeftSymmMul R)
    (∃ A : Module.End R (R × R), IsCYBE br A) ∧
      (∃ A : Module.End R (R × R), ¬ IsCYBE br A) := by
  intro br; refine ⟨⟨0, isCYBE_zero br⟩, ⟨LinearMap.id, fun h ↦ ?_⟩⟩
  have hsnd := congrArg Prod.snd ((isCYBE_iff br LinearMap.id).mp h (1, 0) (0, 1))
  simp only [br, commBracket_apply, nonAssocLeftSymmMul_apply, LinearMap.id_apply, Prod.snd_add,
    Prod.snd_sub, one_mul, mul_zero, sub_zero] at hsnd
  exact one_ne_zero (show (1 : R) = 0 by simpa [add_sub_cancel_right] using sub_eq_zero.mpr hsnd)

/-- Positive and negative witness for `LinearMap.IsMYBE` (with `t = 1`) on `R × R`. -/
theorem exists_isMYBE_and_not_isMYBE :
    let br := commBracket (nonAssocLeftSymmMul R)
    (∃ A : Module.End R (R × R), IsMYBE br 1 A) ∧
      (∃ A : Module.End R (R × R), ¬ IsMYBE br 1 A) := by
  intro br; refine ⟨⟨LinearMap.id, isMYBE_one_id br⟩, ⟨0, fun h ↦ ?_⟩⟩
  have hsnd := congrArg Prod.snd (h (1, 0) (0, 1))
  simp only [br, yangBaxterOp_apply, LinearMap.zero_apply, map_zero, add_zero, sub_self, one_smul,
    commBracket_apply, nonAssocLeftSymmMul_apply, Prod.snd_zero, Prod.snd_sub, one_mul, mul_zero,
    sub_zero] at hsnd
  exact zero_ne_one hsnd

/-- Positive and negative witness for `LinearMap.IsLieTripleSystem` on `R`. -/
theorem exists_isLieTripleSystem_and_not_isLieTripleSystem :
    (∃ T : R →ₗ[R] R →ₗ[R] R →ₗ[R] R, IsLieTripleSystem T) ∧
      (∃ T : R →ₗ[R] R →ₗ[R] R →ₗ[R] R, ¬ IsLieTripleSystem T) := by
  let Tbad : R →ₗ[R] R →ₗ[R] R →ₗ[R] R :=
    LinearMap.mk₂ R (fun x y ↦ LinearMap.mulLeft R (x * y))
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul, mul_assoc])
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_add, add_mul, mul_assoc])
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_left_comm])
  refine ⟨⟨0, isLieTripleSystem_zero⟩, ⟨Tbad, fun h ↦ ?_⟩⟩
  have h1 := h.1 1 1; simp [Tbad] at h1

end Witnesses
end LinearMap

namespace TruncatedNilpPoly
/-- Non-vacuity witness for `TruncatedNilpPoly R 2` over any nontrivial commutative ring `R`. -/
private theorem nontrivial_witness (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (TruncatedNilpPoly R 2) ∧
      basisElem (R := R) (n := 2) 0 * basisElem (R := R) (n := 2) 0 =
        basisElem (R := R) (n := 2) 1 ∧
      basisElem (R := R) (n := 2) 0 * basisElem (R := R) (n := 2) 0 ≠ 0 ∧
      basisElem (R := R) (n := 2) 0 * basisElem (R := R) (n := 2) 1 = 0 := by
  have hmul : basisElem (R := R) (n := 2) 0 * basisElem (R := R) (n := 2) 0 =
      basisElem (R := R) (n := 2) 1 := by rw [basisElem_mul_basisElem]; simp
  have hne : basisElem (R := R) (n := 2) 1 ≠ 0 := fun h ↦
    one_ne_zero (show (1 : R) = 0 by
      simpa using congrArg (fun x : TruncatedNilpPoly R 2 ↦ x.coeff 1) h)
  have hzero : basisElem (R := R) (n := 2) 0 * basisElem (R := R) (n := 2) 1 = 0 := by
    rw [basisElem_mul_basisElem]; simp
  exact ⟨⟨⟨basisElem 1, 0, hne⟩⟩, hmul, hmul ▸ hne, hzero⟩
end TruncatedNilpPoly

namespace TruncatedCurrentLie
open scoped TrivialLieModule
/-- Non-vacuity witness for `TruncatedCurrentLie.scaleLieDeriv` over `ℚ`. -/
private theorem scaleLieDeriv_witness :
    let L := TrivialLieModule ℚ PUnit.{1} ℚ
    Nontrivial (TruncatedCurrentLie ℚ L 2) ∧ Function.Bijective (scaleLieDeriv ℚ L 2) := by
  intro L
  have hne : (⟨fun _ ↦ (TrivialLieModule.equiv ℚ PUnit.{1} ℚ).symm 1⟩ :
      TruncatedCurrentLie ℚ L 2) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : TruncatedCurrentLie ℚ L 2 ↦
      (TrivialLieModule.equiv ℚ PUnit.{1} ℚ) (x.coeff 0)) h
    simp at h0
  refine ⟨⟨⟨_, 0, hne⟩⟩, bijective_scaleLieDeriv fun k ↦ ?_⟩
  exact IsUnit.mk0 ((k.val + 1 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k.val))
end TruncatedCurrentLie
