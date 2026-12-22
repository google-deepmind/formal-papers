module

public import PaperLib.Algebra.Universal.Barycentric.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Canonical Geometric and Order-Theoretic Models of Barycentric Algebras

Concrete realizations of `Barycentric.Algebra` across affine geometry, convex analysis, and order
theory (Stone 1949; Kneser 1952; Romanowska--Smith 1985/1990/2002):

* **Real affine torsors and vector spaces**: `AddTorsor.toBarycentricAlgebra`,
  `Module.toBarycentricAlgebra`, `AddTorsor.barycentricIsCancellative`,
  `Real.instBarycentricAlgebra`, and `Real.instBarycentricIsCancellative`.
* **Convex subsets and generated hulls**: `Convex.toBarycentricSubalgebra`,
  `Convex.toBarycentricAlgebra`, `unitInterval.barycentricSubalgebra`,
  `unitInterval.instBarycentricAlgebra`, and `Barycentric.Subalgebra.coe_span_eq_convexHull`
  identifying the generated barycentric subalgebra $\langle S \rangle$ with `convexHull ℝ S`.
* **Semilattices**: `SemilatticeInf.toBarycentricAlgebra`, `Barycentric.Semilattice`, and
  `Barycentric.Semilattice.not_isCancellative_of_nontrivial` separating general barycentric
  algebras from cancellative convex models.

## Main declarations

* `AddTorsor.toBarycentricAlgebra`, `Module.toBarycentricAlgebra`,
  `AddTorsor.barycentricIsCancellative`, `Real.instBarycentricAlgebra`.
* `Convex.toBarycentricSubalgebra`, `Convex.toBarycentricAlgebra`,
  `unitInterval.barycentricSubalgebra`, `unitInterval.instBarycentricAlgebra`,
  `Barycentric.Subalgebra.coe_span_eq_convexHull`.
* `SemilatticeInf.toBarycentricAlgebra`, `Barycentric.Semilattice`,
  `Barycentric.Semilattice.instAlgebra`,
  `Barycentric.Semilattice.not_isCancellative_of_nontrivial`.

## References

* Anna B. Romanowska, Jonathan D. H. Smith, Anna Zamojska-Dzienio, *On the intrinsic geometry of
  polyhedra: Convex polygon coordinates*, arXiv:2603.08757 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Set

/-! ### Real Affine Spaces, Vector Spaces, Convex Subsets, and Closed Unit Interval -/

/-- Real affine torsors form barycentric algebras with `op p x y = AffineMap.lineMap x y p.1`. -/
@[implicit_reducible]
def AddTorsor.toBarycentricAlgebra (V P : Type*) [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] : Barycentric.Algebra P where
  op p x y := AffineMap.lineMap x y p.val
  idem p x := AffineMap.lineMap_same_apply x p.val
  skew_comm p x y := by
    rw [Barycentric.comp_coe, AffineMap.lineMap_apply, AffineMap.lineMap_apply,
      ← vsub_eq_zero_iff_eq]
    have hyx : x -ᵥ y = -(y -ᵥ x) := (neg_vsub_eq_vsub_rev y x).symm
    rw [vadd_vsub_assoc, vsub_vadd_eq_vsub_sub, hyx]
    module
  skew_assoc p q x y z := by
    have hpq : p.val + q.val - p.val * q.val ≠ 0 := by
        nlinarith [p.property.1, p.property.2, q.property.1, q.property.2]
    change AffineMap.lineMap (AffineMap.lineMap x y p.val) z q.val =
      AffineMap.lineMap x (AffineMap.lineMap y z (Barycentric.skewDiv p q).val)
        (Barycentric.dualMul p q).val
    rw [Barycentric.skewDiv_coe, Barycentric.dualMul_coe, ← vsub_eq_zero_iff_eq]
    simp only [AffineMap.lineMap_apply]
    have hzx : z -ᵥ (p.val • (y -ᵥ x) +ᵥ x) = (z -ᵥ x) - p.val • (y -ᵥ x) :=
      vsub_vadd_eq_vsub_sub z x (p.val • (y -ᵥ x))
    have hzy : z -ᵥ y = (z -ᵥ x) - (y -ᵥ x) := (vsub_sub_vsub_cancel_right z y x).symm
    rw [vadd_vsub_assoc, hzx, vadd_vsub_vadd_cancel_right]
    have hrhs_vec :
        (p.val + q.val - p.val * q.val) •
            (((q.val / (p.val + q.val - p.val * q.val)) • (z -ᵥ y) +ᵥ y) -ᵥ x) =
          (p.val * (1 - q.val)) • (y -ᵥ x) + q.val • (z -ᵥ x) := by
      rw [vadd_vsub_assoc, hzy, smul_add, smul_smul, mul_div_cancel₀ q.val hpq]
      have hsc : (p.val + q.val - p.val * q.val) • (y -ᵥ x) =
          (p.val * (1 - q.val) + q.val) • (y -ᵥ x) := by congr 1; ring
      rw [hsc]; module
    rw [hrhs_vec]; module

theorem AddTorsor.toBarycentricAlgebra_op (V P : Type*)
    [AddCommGroup V] [Module ℝ V] [AddTorsor V P] (p : Set.Ioo (0 : ℝ) 1) (x y : P) :
    @Barycentric.Algebra.op P (AddTorsor.toBarycentricAlgebra V P) p x y =
      AffineMap.lineMap x y p.val := by rfl

/-- Real vector spaces form barycentric algebras with
`op p x y = (1 - p) • x + p • y = AffineMap.lineMap x y p.1`. -/
@[implicit_reducible]
def Module.toBarycentricAlgebra (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Barycentric.Algebra V :=
  AddTorsor.toBarycentricAlgebra V V

@[simp, grind =] theorem Module.toBarycentricAlgebra_op {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : Set.Ioo (0 : ℝ) 1) (x y : V) :
    @Barycentric.Algebra.op V (Module.toBarycentricAlgebra V) p x y =
      (1 - p.val) • x + p.val • y := by
  change AffineMap.lineMap x y p.val = (1 - p.val) • x + p.val • y
  exact AffineMap.lineMap_apply_module x y p.val

/-- Every real affine map between real affine torsors is a barycentric algebra homomorphism. -/
def AffineMap.toBarycentricHom {V P V' P' : Type*}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    [AddCommGroup V'] [Module ℝ V'] [AddTorsor V' P']
    (f : P →ᵃ[ℝ] P') :
    @Barycentric.Hom P P' (AddTorsor.toBarycentricAlgebra V P)
      (AddTorsor.toBarycentricAlgebra V' P') :=
  @Barycentric.Hom.mk P P' (AddTorsor.toBarycentricAlgebra V P)
    (AddTorsor.toBarycentricAlgebra V' P') f fun p x y ↦ by
      rw [AddTorsor.toBarycentricAlgebra_op, AddTorsor.toBarycentricAlgebra_op]
      exact f.apply_lineMap x y p.val

@[simp] theorem AffineMap.toBarycentricHom_toFun {V P V' P' : Type*}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    [AddCommGroup V'] [Module ℝ V'] [AddTorsor V' P']
    (f : P →ᵃ[ℝ] P') :
    @Barycentric.Hom.toFun P P' (AddTorsor.toBarycentricAlgebra V P)
      (AddTorsor.toBarycentricAlgebra V' P')
      (AffineMap.toBarycentricHom (V := V) (V' := V') f) = f := by rfl

/-- Cancellativity of the barycentric algebra structure on real affine torsors. -/
theorem AddTorsor.barycentricIsCancellative (V P : Type*) [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] :
    @Barycentric.IsCancellative P (AddTorsor.toBarycentricAlgebra V P) := by
  let _ : Barycentric.Algebra P := AddTorsor.toBarycentricAlgebra V P
  refine ⟨fun p {x y z} h ↦ ?_⟩
  change AffineMap.lineMap x y p.val = AffineMap.lineMap x z p.val at h
  have hsub : p.val • (y -ᵥ x) = p.val • (z -ᵥ x) := by
    simpa [AffineMap.lineMap_apply] using congrArg (· -ᵥ x) h
  exact vsub_left_cancel (smul_right_injective V p.property.1.ne' hsub)

/-- Canonical barycentric algebra instance on `ℝ`, given by `(1 - p) * x + p * y`. -/
instance Real.instBarycentricAlgebra : Barycentric.Algebra ℝ where
  op p x y := (1 - p.val) * x + p.val * y
  idem p x := by ring
  skew_comm p x y := by rw [Barycentric.comp_coe]; ring
  skew_assoc p q x y z := by
    simpa only [Module.toBarycentricAlgebra_op, smul_eq_mul] using
      (Module.toBarycentricAlgebra ℝ).skew_assoc p q x y z

@[simp, grind =] theorem Real.barycentricAlgebra_op (p : Set.Ioo (0 : ℝ) 1) (x y : ℝ) :
    Barycentric.Algebra.op p x y = (1 - p.val) * x + p.val * y := by rfl

/-- Cancellativity of `ℝ` as a barycentric algebra. -/
instance Real.instBarycentricIsCancellative : Barycentric.IsCancellative ℝ where
  cancel_left p {_ _ _} h := by
    rw [Real.barycentricAlgebra_op, Real.barycentricAlgebra_op] at h
    exact mul_left_cancel₀ p.property.1.ne' (by linarith)

/-- Subalgebra of a real vector space corresponding to a convex subset `s : Set V`. -/
def Convex.toBarycentricSubalgebra {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : Set V} (hs : Convex ℝ s) :
    @Barycentric.Subalgebra V (Module.toBarycentricAlgebra V) :=
  @Barycentric.Subalgebra.mk V (Module.toBarycentricAlgebra V) s fun p _ _ hx hy ↦ by
    rw [Module.toBarycentricAlgebra_op]
    exact hs hx hy (sub_nonneg.mpr p.property.2.le) p.property.1.le (sub_add_cancel 1 p.val)

/-- Every convex subset `s` of a real vector space forms a barycentric algebra. -/
@[implicit_reducible]
def Convex.toBarycentricAlgebra {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : Set V} (hs : Convex ℝ s) : Barycentric.Algebra s :=
  @Barycentric.Subalgebra.instAlgebra V (Module.toBarycentricAlgebra V)
    (Convex.toBarycentricSubalgebra hs)

@[simp, grind =] theorem Convex.toBarycentricAlgebra_op_coe {V : Type*}
    [AddCommGroup V] [Module ℝ V] {s : Set V} (hs : Convex ℝ s)
    (p : Set.Ioo (0 : ℝ) 1) (x y : s) :
    ((@Barycentric.Algebra.op s (Convex.toBarycentricAlgebra hs) p x y : s) : V) =
      (1 - p.val) • x.val + p.val • y.val := by
  change @Barycentric.Algebra.op V (Module.toBarycentricAlgebra V) p x.val y.val = _
  exact Module.toBarycentricAlgebra_op p x.val y.val

/-- Closed unit interval `unitInterval` as a barycentric subalgebra of `ℝ`. -/
def unitInterval.barycentricSubalgebra : Barycentric.Subalgebra ℝ where
  carrier := unitInterval
  op_mem' p _ _ hx hy := by
    rw [Real.barycentricAlgebra_op]
    exact ⟨by nlinarith [p.property.1, p.property.2, hx.1, hy.1], by nlinarith [p.property.1,
        p.property.2, hx.2, hy.2]⟩

/-- Closed unit interval `unitInterval` as a cancellative barycentric algebra. -/
instance unitInterval.instBarycentricAlgebra : Barycentric.Algebra unitInterval where
  op p x y := ⟨Barycentric.Algebra.op p x.val y.val, by
    rw [Real.barycentricAlgebra_op]
    exact ⟨by nlinarith [p.property.1, p.property.2, x.property.1, y.property.1],
      by nlinarith [p.property.1, p.property.2, x.property.2, y.property.2]⟩⟩
  idem p x := Subtype.ext (Barycentric.Algebra.idem p x.val)
  skew_comm p x y := Subtype.ext (Barycentric.Algebra.skew_comm p x.val y.val)
  skew_assoc p q x y z := Subtype.ext (Barycentric.Algebra.skew_assoc p q x.val y.val z.val)

@[simp, grind =] theorem unitInterval.barycentricAlgebra_op_coe
    (p : Set.Ioo (0 : ℝ) 1) (x y : unitInterval) :
    ((Barycentric.Algebra.op p x y : unitInterval) : ℝ) = (1 - p.val) * x.val + p.val * y.val := by
  exact Real.barycentricAlgebra_op p x.val y.val

/-- Cancellativity of `unitInterval` as a barycentric algebra. -/
instance unitInterval.instBarycentricIsCancellative : Barycentric.IsCancellative unitInterval where
  cancel_left p {x y z} h := Subtype.ext <| by
    have hval : ((Barycentric.Algebra.op p x y : unitInterval) : ℝ) =
        ((Barycentric.Algebra.op p x z : unitInterval) : ℝ) := congrArg Subtype.val h
    rw [unitInterval.barycentricAlgebra_op_coe, unitInterval.barycentricAlgebra_op_coe,
      ← Real.barycentricAlgebra_op, ← Real.barycentricAlgebra_op] at hval
    exact Barycentric.IsCancellative.cancel_left p hval

/-- In a real vector space equipped with `Module.toBarycentricAlgebra`, the barycentric
subalgebra generated by a subset `S` has underlying set equal to `convexHull ℝ S`. -/
theorem Barycentric.Subalgebra.coe_span_eq_convexHull {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Set V) :
    (@Barycentric.Subalgebra.span V (Module.toBarycentricAlgebra V) S : Set V) =
      convexHull ℝ S := by
  let instB : Barycentric.Algebra V := Module.toBarycentricAlgebra V
  refine Subset.antisymm ?_ ?_
  · exact (@Barycentric.Subalgebra.span_le V instB S
      (convex_convexHull ℝ S).toBarycentricSubalgebra).mpr (subset_convexHull ℝ S)
  · refine convexHull_min (@Barycentric.Subalgebra.subset_span V instB S) ?_
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have : a = 1 := by linarith
      subst this; simpa using hx
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have : b = 1 := by linarith
        subst this; simpa using hy
      · let p : Set.Ioo (0 : ℝ) 1 := ⟨b, hb_pos, by linarith⟩
        have hop : @Barycentric.Algebra.op V instB p x y ∈
            (@Barycentric.Subalgebra.span V instB S : Set V) :=
          @Barycentric.Subalgebra.op_mem V instB _ p _ _ hx hy
        rw [Module.toBarycentricAlgebra_op] at hop
        have h1b : (1 : ℝ) - p.val = a := by change 1 - b = a; linarith
        rwa [h1b] at hop

/-! ### Semilattice Models -/

/-- A semilattice `(S, ⊓)` becomes a barycentric algebra by interpreting every `op p` as `x ⊓ y`. -/
@[implicit_reducible]
def SemilatticeInf.toBarycentricAlgebra (S : Type*) [SemilatticeInf S] :
    Barycentric.Algebra S where
  op _ x y := x ⊓ y
  idem _ x := inf_idem x
  skew_comm _ x y := inf_comm x y
  skew_assoc _ _ x y z := inf_assoc x y z

namespace Barycentric

/-- Wrapper equipping any `SemilatticeInf S` with the constant-meet barycentric algebra instance
`Barycentric.Algebra.op _ x y = x ⊓ y`. -/
@[ext]
structure Semilattice (S : Type*) where
  /-- The underlying element of the semilattice. -/
  val : S
  deriving DecidableEq

/-- Canonical barycentric algebra instance on `Barycentric.Semilattice S`. -/
instance Semilattice.instAlgebra {S : Type*} [SemilatticeInf S] :
    Algebra (Semilattice S) where
  op _ x y := ⟨x.val ⊓ y.val⟩
  idem _ x := Semilattice.ext (inf_idem x.val)
  skew_comm _ x y := Semilattice.ext (inf_comm x.val y.val)
  skew_assoc _ _ x y z := Semilattice.ext (inf_assoc x.val y.val z.val)

@[simp, grind =] theorem Semilattice.op_val {S : Type*} [SemilatticeInf S]
    (p : Set.Ioo (0 : ℝ) 1) (x y : Semilattice S) :
    (Algebra.op p x y).val = x.val ⊓ y.val := by rfl

/-- Nontrivial semilattice barycentric algebras are never cancellative, separating general
barycentric algebras from convex-set models. -/
theorem Semilattice.not_isCancellative_of_nontrivial {S : Type*} [SemilatticeInf S] [Nontrivial S] :
    ¬ IsCancellative (Semilattice S) := by
  intro hc
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let p : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have h1 : Algebra.op p (⟨a ⊓ b⟩ : Semilattice S) ⟨a⟩ = ⟨a ⊓ b⟩ := by
    ext; rw [Semilattice.op_val, inf_comm a b, inf_assoc, inf_idem, inf_comm]
  have h2 : Algebra.op p (⟨a ⊓ b⟩ : Semilattice S) ⟨b⟩ = ⟨a ⊓ b⟩ := by
    ext; rw [Semilattice.op_val, inf_assoc, inf_idem]
  have heq := IsCancellative.cancel_left p (h1.trans h2.symm)
  exact hab (congrArg Semilattice.val heq)

end Barycentric

end
