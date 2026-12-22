module

public import PaperLib.Topology.MetricSpace.LipschitzSeminorm
public import Mathlib.Analysis.Normed.Operator.NNNorm

import PaperLib.Topology.MetricSpace.LipschitzDistortion

/-!
# Seminormed and Pointed Banach Spaces of Lipschitz Mappings

This module constructs the bundled Lipschitz mapping spaces $\mathrm{Lip}(M, E)$
(`PaperLib.LipschitzMap`) and pointed Lipschitz mapping spaces $\mathrm{Lip}_0(M, E)$
(`PaperLib.PointedLipschitzMap`), together with bi-Lipschitz equivalences
(`PaperLib.LipschitzEquiv`) and pointed bi-Lipschitz equivalences
(`PaperLib.PointedLipschitzEquiv`), building directly on `Metric.IsLipschitz` and
`Metric.lipschitzSeminorm`.

When $E$ is a seminormed additive group, `PaperLib.LipschitzMap M E` and
`PaperLib.PointedLipschitzMap M E` carry canonical seminormed group structures with
`‖f‖ = Metric.lipschitzSeminorm f` (and normed module structures over any normed field `𝕜`).
When $M$ is a pointed metric space and $E$ is a normed additive group, basepoint preservation
`f 0 = 0` upgrades `PaperLib.PointedLipschitzMap M E` to a separated `NormedAddCommGroup` (and a
Banach space whenever `[CompleteSpace E]`), into which continuous linear operators `E →L[𝕜] F`
embed linearly and isometrically via `PaperLib.ContinuousLinearMap.toPointedLipschitzMap`.

## Main definitions

* `PaperLib.LipschitzMap`, `PaperLib.LipschitzMap.const`, `PaperLib.LipschitzMap.id`,
  `PaperLib.LipschitzMap.comp`, `PaperLib.LipschitzMap.ofLipschitzWith`: bundled globally Lipschitz
  mappings between pseudometric spaces.
* `PaperLib.ContinuousLinearMap.toLipschitzMap`,
  `PaperLib.ContinuousLinearMap.toPointedLipschitzMap`: norm-preserving linear inclusions of
  continuous linear operators `E →L[𝕜] F` into `PaperLib.LipschitzMap E F` and
  `PaperLib.PointedLipschitzMap E F`.
* `PaperLib.PointedLipschitzMap`, `PaperLib.PointedLipschitzMap.id`,
  `PaperLib.PointedLipschitzMap.comp`, `PaperLib.PointedLipschitzMap.toLipschitzMap`,
  `PaperLib.PointedLipschitzMap.toLipschitzMapLI`: bundled basepoint-preserving Lipschitz mappings
  and their linear isometric inclusion into `PaperLib.LipschitzMap`.
* `PaperLib.LipschitzEquiv`, `PaperLib.LipschitzEquiv.refl`, `PaperLib.LipschitzEquiv.symm`,
  `PaperLib.LipschitzEquiv.trans`, `PaperLib.LipschitzEquiv.toLipschitzMap`,
  `PaperLib.LipschitzEquiv.ofContinuousLinearEquiv`: bundled bi-Lipschitz equivalences.
* `PaperLib.PointedLipschitzEquiv`, `PaperLib.PointedLipschitzEquiv.refl`,
  `PaperLib.PointedLipschitzEquiv.symm`, `PaperLib.PointedLipschitzEquiv.trans`,
  `PaperLib.PointedLipschitzEquiv.toPointedLipschitzMap`,
  `PaperLib.PointedLipschitzEquiv.ofContinuousLinearEquiv`: bundled pointed bi-Lipschitz
  equivalences.

## Main results

* `PaperLib.LipschitzMap.instSeminormedAddCommGroup`, `PaperLib.LipschitzMap.instNormedSpace`,
  `PaperLib.LipschitzMap.dist_apply_le`, `PaperLib.LipschitzMap.norm_sub_apply_le`,
  `PaperLib.LipschitzMap.norm_le_iff`, `PaperLib.LipschitzMap.norm_eq_sSup_quotient`: seminormed
  group/space structure on $\mathrm{Lip}(M, E)$ and difference-quotient supremum formula on
  nontrivial metric spaces.
* `PaperLib.ContinuousLinearMap.lipschitzSeminorm_eq_norm`,
  `PaperLib.ContinuousLinearMap.norm_toLipschitzMap`: equality of the optimal Lipschitz seminorm
  and operator norm for continuous linear maps.
* `PaperLib.PointedLipschitzMap.instNormedAddCommGroup`,
  `PaperLib.PointedLipschitzMap.instNormedSpace`,
  `PaperLib.PointedLipschitzMap.instCompleteSpace`,
  `PaperLib.PointedLipschitzMap.norm_apply_le_dist_zero`,
  `PaperLib.PointedLipschitzMap.norm_apply_le`,
  `PaperLib.PointedLipschitzMap.norm_eq_sSup_quotient`: pointed Lipschitz Banach space structure
  on $\mathrm{Lip}_0(M, E)$.
* `PaperLib.LipschitzEquiv.lipschitzSeminorm_pos`,
  `PaperLib.LipschitzEquiv.inv_lipschitzSeminorm_mul_dist_le`: positivity and inverse expansion
  bounds for bi-Lipschitz equivalences.

## References

* J. A. Johnson, *Banach spaces of Lipschitz functions and vector-valued Lipschitz functions*,
  Transactions of the American Mathematical Society 148 (1970), no. 1, 147,
  doi:10.1090/s0002-9947-1970-0415289-8.
* W. G. Bade, P. C. Curtis, and H. G. Dales, *Amenability and Weak Amenability for Beurling and
  Lipschitz Algebras*, Proceedings of the London Mathematical Society s3-55 (1987), no. 2,
  359–377, doi:10.1093/plms/s3-55_2.359.
* J. Heinonen, *Lectures on Analysis on Metric Spaces*, Springer New York, 2001,
  doi:10.1007/978-1-4613-0131-8.
* A. Godard, *Tree metrics and their Lipschitz-free spaces*, Proceedings of the American
  Mathematical Society 138 (2010), no. 12, 4311–4320, doi:10.1090/s0002-9939-2010-10421-5.
* N. Weaver, *Lipschitz Algebras*, 2nd ed., World Scientific, 2018.
* Ş. Cobzaş, R. Miculescu, and A. Nicolae, *Lipschitz Functions*, Springer International
  Publishing, 2019, doi:10.1007/978-3-030-16489-8.
* K. Mahesh Krishna, *Improving Casazza-Kalton-Christensen-van Eijndhoven Perturbation with
  Applications*, arXiv:2109.02127 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace PaperLib

/-! ### Unpointed Lipschitz Mapping Spaces `LipschitzMap` -/

/-- Bundled globally Lipschitz mappings between pseudometric spaces. -/
structure LipschitzMap (M E : Type*) [PseudoMetricSpace M] [PseudoMetricSpace E] where
  /-- The underlying function of a bundled Lipschitz mapping. -/
  toFun : M → E
  /-- Proof that `toFun` is globally Lipschitz (`Metric.IsLipschitz`). -/
  isLipschitz' : Metric.IsLipschitz toFun

namespace LipschitzMap

section PseudoMetric

variable {M N P E : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N] [PseudoMetricSpace P]
  [PseudoMetricSpace E]

/-- Coercion of a bundled Lipschitz mapping to its underlying function. -/
instance instFunLike : FunLike (LipschitzMap M E) M E where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every bundled Lipschitz mapping is continuous. -/
instance instContinuousMapClass : ContinuousMapClass (LipschitzMap M E) M E where
  map_continuous f := f.isLipschitz'.continuous

@[simp] theorem toFun_eq_coe (f : LipschitzMap M E) : f.toFun = f := rfl

theorem coe_mk (f : M → E) (hf : Metric.IsLipschitz f) : ⇑(mk f hf) = f := rfl

@[simp, grind =] theorem mk_apply (f : M → E) (hf : Metric.IsLipschitz f) (x : M) :
    mk f hf x = f x := rfl

@[ext]
theorem ext {f g : LipschitzMap M E} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- The underlying function of a `LipschitzMap` satisfies `Metric.IsLipschitz`. -/
theorem isLipschitz (f : LipschitzMap M E) : Metric.IsLipschitz (f : M → E) := f.isLipschitz'

/-- Constant Lipschitz mapping `x ↦ c`. -/
@[expose] def const (c : E) : LipschitzMap M E := ⟨fun _ ↦ c, Metric.isLipschitz_const c⟩

theorem const_def (c : E) : const (M := M) c = ⟨fun _ ↦ c, Metric.isLipschitz_const c⟩ := rfl

@[simp, grind =] theorem const_apply (c : E) (x : M) : const (M := M) c x = c := rfl

/-- Identity Lipschitz mapping on `M`. -/
@[expose] protected def id : LipschitzMap M M := ⟨_root_.id, Metric.isLipschitz_id⟩

theorem id_def : LipschitzMap.id (M := M) = ⟨_root_.id, Metric.isLipschitz_id⟩ := rfl

@[simp, grind =] theorem id_apply (x : M) : LipschitzMap.id (M := M) x = x := rfl

/-- Composition of bundled Lipschitz mappings. -/
@[expose] def comp (g : LipschitzMap N P) (f : LipschitzMap M N) : LipschitzMap M P :=
  ⟨g ∘ f, g.isLipschitz.comp f.isLipschitz⟩

theorem comp_def (g : LipschitzMap N P) (f : LipschitzMap M N) :
    g.comp f = ⟨g ∘ f, g.isLipschitz.comp f.isLipschitz⟩ := rfl

@[simp, grind =] theorem comp_apply (g : LipschitzMap N P) (f : LipschitzMap M N) (x : M) :
    g.comp f x = g (f x) := rfl

@[simp] theorem id_comp (f : LipschitzMap M N) : (LipschitzMap.id (M := N)).comp f = f := by
  ext x; rfl

@[simp] theorem comp_id (f : LipschitzMap M N) : f.comp (LipschitzMap.id (M := M)) = f := by
  ext x; rfl

theorem comp_assoc {Q : Type*} [PseudoMetricSpace Q] (h : LipschitzMap P Q)
    (g : LipschitzMap N P) (f : LipschitzMap M N) : (h.comp g).comp f = h.comp (g.comp f) := by
  ext x; rfl

/-- Construct a `LipschitzMap` from a function satisfying `LipschitzWith K f`. -/
@[expose] def ofLipschitzWith {K : ℝ≥0} (f : M → E) (hf : LipschitzWith K f) : LipschitzMap M E :=
  ⟨f, hf.isLipschitz⟩

theorem ofLipschitzWith_def {K : ℝ≥0} (f : M → E) (hf : LipschitzWith K f) :
    ofLipschitzWith f hf = ⟨f, hf.isLipschitz⟩ := rfl

@[simp, grind =] theorem ofLipschitzWith_apply {K : ℝ≥0} (f : M → E) (hf : LipschitzWith K f)
    (x : M) : ofLipschitzWith f hf x = f x := rfl

end PseudoMetric

section SeminormedAddCommGroup

variable {M E : Type*} [PseudoMetricSpace M] [SeminormedAddCommGroup E]

/-- Zero Lipschitz mapping `x ↦ 0`. -/
instance instZero : Zero (LipschitzMap M E) where
  zero := const 0

/-- Default inhabitant of `LipschitzMap M E` given by `0`. -/
instance instInhabited : Inhabited (LipschitzMap M E) where
  default := 0

/-- Pointwise addition of Lipschitz mappings into a seminormed group. -/
instance instAdd : Add (LipschitzMap M E) where
  add f g := ⟨f + g, f.isLipschitz.add g.isLipschitz⟩

/-- Pointwise negation of a Lipschitz mapping into a seminormed group. -/
instance instNeg : Neg (LipschitzMap M E) where
  neg f := ⟨-f, f.isLipschitz.neg⟩

/-- Pointwise subtraction of Lipschitz mappings into a seminormed group. -/
instance instSub : Sub (LipschitzMap M E) where
  sub f g := ⟨f - g, f.isLipschitz.sub g.isLipschitz⟩

/-- Pointwise natural-number scalar multiplication on `LipschitzMap M E`. -/
instance instSMulNat : SMul ℕ (LipschitzMap M E) where
  smul n f := ⟨fun x ↦ n • f x, by
    induction n with
    | zero =>
      simpa only [zero_nsmul] using Metric.isLipschitz_const (X := M) (0 : E)
    | succ k ih =>
      have heq : (fun x ↦ (k + 1) • f x) = (fun x ↦ k • f x) + ⇑f :=
        funext fun x ↦ succ_nsmul (f x) k
      exact heq ▸ ih.add f.isLipschitz⟩

/-- Pointwise integer scalar multiplication on `LipschitzMap M E`. -/
instance instSMulInt : SMul ℤ (LipschitzMap M E) where
  smul n f := ⟨fun x ↦ n • f x, by
    cases n with
    | ofNat k =>
      have heq : (fun x ↦ (Int.ofNat k) • f x) = ⇑(k • f) :=
        funext fun x ↦ natCast_zsmul (f x) k
      exact heq ▸ (k • f).isLipschitz
    | negSucc k =>
      have heq : (fun x ↦ (Int.negSucc k) • f x) = -⇑((k + 1) • f) :=
        funext fun x ↦ negSucc_zsmul (f x) k
      exact heq ▸ ((k + 1) • f).isLipschitz.neg⟩

theorem coe_zero : ⇑(0 : LipschitzMap M E) = 0 := rfl

@[simp, grind =] theorem zero_apply (x : M) : (0 : LipschitzMap M E) x = 0 := rfl

theorem coe_add (f g : LipschitzMap M E) : ⇑(f + g) = ⇑f + ⇑g := rfl

@[simp, grind =] theorem add_apply (f g : LipschitzMap M E) (x : M) : (f + g) x = f x + g x := rfl

theorem coe_neg (f : LipschitzMap M E) : ⇑(-f) = -⇑f := rfl

@[simp, grind =] theorem neg_apply (f : LipschitzMap M E) (x : M) : (-f) x = -f x := rfl

theorem coe_sub (f g : LipschitzMap M E) : ⇑(f - g) = ⇑f - ⇑g := rfl

@[simp, grind =] theorem sub_apply (f g : LipschitzMap M E) (x : M) : (f - g) x = f x - g x := rfl

theorem coe_nsmul (n : ℕ) (f : LipschitzMap M E) : ⇑(n • f) = n • ⇑f := rfl

@[simp, grind =] theorem nsmul_apply (n : ℕ) (f : LipschitzMap M E) (x : M) : (n • f) x = n • f x :=
  rfl

theorem coe_zsmul (n : ℤ) (f : LipschitzMap M E) : ⇑(n • f) = n • ⇑f := rfl

@[simp, grind =] theorem zsmul_apply (n : ℤ) (f : LipschitzMap M E) (x : M) : (n • f) x = n • f x :=
  rfl

/-- Additive commutative group structure on `LipschitzMap M E`. -/
instance instAddCommGroup : AddCommGroup (LipschitzMap M E) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun f n ↦ coe_nsmul n f) (fun f n ↦ coe_zsmul n f)

/-- Optimal Lipschitz seminorm `‖f‖ = Metric.lipschitzSeminorm f` on `LipschitzMap M E`. -/
noncomputable instance instNorm : Norm (LipschitzMap M E) where
  norm f := Metric.lipschitzSeminorm f

/-- Definitional unfolding of the seminorm on `LipschitzMap M E`. -/
theorem norm_def (f : LipschitzMap M E) : ‖f‖ = Metric.lipschitzSeminorm f := rfl

/-- The norm on `LipschitzMap M E` equals `Metric.lipschitzSeminorm`. -/
theorem norm_eq_lipschitzSeminorm (f : LipschitzMap M E) :
    ‖f‖ = Metric.lipschitzSeminorm f := rfl

/-- Seminormed additive commutative group structure on `LipschitzMap M E` with
`dist f g = Metric.lipschitzSeminorm (f - g)`. -/
noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (LipschitzMap M E) where
  dist f g := Metric.lipschitzSeminorm (f - g)
  dist_self f := by
    rw [sub_self, coe_zero, Metric.lipschitzSeminorm_zero]
  dist_comm f g := by
    rw [show (⇑(f - g) : M → E) = -⇑(g - f) by ext x; simp, Metric.lipschitzSeminorm_neg]
  dist_triangle f g h := by
    calc Metric.lipschitzSeminorm (⇑(f - h))
      _ = Metric.lipschitzSeminorm (⇑(f - g) + ⇑(g - h)) := by
          congr 1; ext x; simp
      _ ≤ Metric.lipschitzSeminorm (⇑(f - g)) + Metric.lipschitzSeminorm (⇑(g - h)) :=
          Metric.lipschitzSeminorm_add_le (f - g).isLipschitz (g - h).isLipschitz
  dist_eq f g := by
    change Metric.lipschitzSeminorm (⇑(f - g)) = Metric.lipschitzSeminorm (⇑(-f + g))
    rw [show (⇑(f - g) : M → E) = -⇑(-f + g) by ext x; simp; abel, Metric.lipschitzSeminorm_neg]

/-- Distance in `LipschitzMap M E` equals `Metric.lipschitzSeminorm (f - g)`. -/
theorem dist_eq_lipschitzSeminorm_sub (f g : LipschitzMap M E) :
    dist f g = Metric.lipschitzSeminorm (f - g) := rfl

@[simp]
theorem norm_const (c : E) : ‖const (M := M) c‖ = 0 :=
  Metric.lipschitzSeminorm_const c

theorem norm_ofLipschitzWith_le {K : ℝ≥0} (f : M → E) (hf : LipschitzWith K f) :
    ‖ofLipschitzWith f hf‖ ≤ K :=
  Metric.lipschitzSeminorm_le_coe hf

/-- Optimal Lipschitz distance bound `dist (f x) (f y) ≤ ‖f‖ * dist x y`. -/
theorem dist_apply_le (f : LipschitzMap M E) (x y : M) :
    dist (f x) (f y) ≤ ‖f‖ * dist x y :=
  Metric.dist_le_lipschitzSeminorm_mul_dist f.isLipschitz x y

/-- Optimal Lipschitz norm-difference bound `‖f x - f y‖ ≤ ‖f‖ * dist x y`. -/
theorem norm_sub_apply_le (f : LipschitzMap M E) (x y : M) :
    ‖f x - f y‖ ≤ ‖f‖ * dist x y := by
  rw [← dist_eq_norm]
  exact f.dist_apply_le x y

/-- Difference Lipschitz bound in terms of `dist f g`. -/
theorem dist_sub_apply_le (f g : LipschitzMap M E) (x y : M) :
    dist (f x - g x) (f y - g y) ≤ dist f g * dist x y := by
  simpa [dist_eq_norm] using (f - g).dist_apply_le x y

/-- Characterization of `‖f‖ ≤ C` for `0 ≤ C` by the global Lipschitz inequality. -/
theorem norm_le_iff {f : LipschitzMap M E} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x y : M, dist (f x) (f y) ≤ C * dist x y :=
  Metric.lipschitzSeminorm_le_iff f.isLipschitz hC

end SeminormedAddCommGroup

/-- Difference-quotient supremum formula for the seminorm on `LipschitzMap M E` when `M` is a
nontrivial metric space. -/
theorem norm_eq_sSup_quotient {M E : Type*} [MetricSpace M] [Nontrivial M]
    [SeminormedAddCommGroup E] (f : LipschitzMap M E) :
    ‖f‖ = sSup {r : ℝ | ∃ x y : M, x ≠ y ∧ r = dist (f x) (f y) / dist x y} :=
  Metric.lipschitzSeminorm_eq_sSup_quotient f.isLipschitz

section NormedSpace

variable {𝕜 M E : Type*} [NormedField 𝕜] [PseudoMetricSpace M] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- Pointwise scalar multiplication by `𝕜` on `LipschitzMap M E`. -/
instance instSMul : SMul 𝕜 (LipschitzMap M E) where
  smul c f := ⟨fun x ↦ c • f x, Metric.isLipschitz_iff_exists_real.mpr
    ⟨‖c‖ * ‖f‖, mul_nonneg (norm_nonneg c) (norm_nonneg f), fun x y ↦ by
      calc dist (c • f x) (c • f y)
        _ = ‖c • (f x - f y)‖ := by rw [dist_eq_norm, smul_sub]
        _ = ‖c‖ * ‖f x - f y‖ := norm_smul c (f x - f y)
        _ ≤ ‖c‖ * (‖f‖ * dist x y) :=
            mul_le_mul_of_nonneg_left (f.norm_sub_apply_le x y) (norm_nonneg c)
        _ = (‖c‖ * ‖f‖) * dist x y := (mul_assoc _ _ _).symm⟩⟩

theorem coe_smul (c : 𝕜) (f : LipschitzMap M E) : ⇑(c • f) = c • ⇑f := rfl

@[simp, grind =] theorem smul_apply (c : 𝕜) (f : LipschitzMap M E) (x : M) : (c • f) x = c • f x :=
  rfl

/-- Module structure over `𝕜` on `LipschitzMap M E`. -/
instance instModule : Module 𝕜 (LipschitzMap M E) :=
  DFunLike.coe_injective.module 𝕜 ⟨⟨toFun, coe_zero⟩, coe_add⟩ coe_smul

/-- Normed space structure over `𝕜` on `LipschitzMap M E`. -/
instance instNormedSpace : NormedSpace 𝕜 (LipschitzMap M E) where
  norm_smul_le c f := by
    refine (norm_le_iff (mul_nonneg (norm_nonneg c) (norm_nonneg f))).mpr fun x y ↦ ?_
    calc dist ((c • f) x) ((c • f) y)
      _ = ‖c • (f x - f y)‖ := by simp [dist_eq_norm, smul_sub]
      _ = ‖c‖ * ‖f x - f y‖ := norm_smul c (f x - f y)
      _ ≤ ‖c‖ * (‖f‖ * dist x y) :=
          mul_le_mul_of_nonneg_left (f.norm_sub_apply_le x y) (norm_nonneg c)
      _ = (‖c‖ * ‖f‖) * dist x y := (mul_assoc _ _ _).symm

end NormedSpace

end LipschitzMap

/-! ### Embedding Continuous Linear Maps into `LipschitzMap` -/

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

/-- The optimal Lipschitz seminorm of a continuous linear map equals its operator norm. -/
@[simp]
theorem lipschitzSeminorm_eq_norm (L : E →L[𝕜] F) :
    Metric.lipschitzSeminorm (L : E → F) = ‖L‖ := by
  refine le_antisymm ?_ ?_
  · exact (Metric.lipschitzSeminorm_le_coe L.lipschitzWith).trans_eq (coe_nnNorm L)
  · exact L.opNorm_le_of_lipschitzWith L.lipschitzWith.isLipschitz.lipschitzWith_lipschitzSeminorm

/-- Linear map embedding continuous linear operators `E →L[𝕜] F` into `LipschitzMap E F`. -/
@[expose] noncomputable def toLipschitzMap : (E →L[𝕜] F) →ₗ[𝕜] LipschitzMap E F where
  toFun L := LipschitzMap.ofLipschitzWith L L.lipschitzWith
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

theorem toLipschitzMap_def (L : E →L[𝕜] F) :
    toLipschitzMap L = LipschitzMap.ofLipschitzWith L L.lipschitzWith := rfl

@[simp, grind =]
theorem toLipschitzMap_apply (L : E →L[𝕜] F) (x : E) :
    toLipschitzMap L x = L x := rfl

/-- The linear inclusion `ContinuousLinearMap.toLipschitzMap` preserves the seminorm. -/
@[simp]
theorem norm_toLipschitzMap (L : E →L[𝕜] F) :
    ‖toLipschitzMap L‖ = ‖L‖ :=
  lipschitzSeminorm_eq_norm L

end ContinuousLinearMap

/-! ### Pointed Lipschitz Mapping Spaces `PointedLipschitzMap` -/

/-- Bundled globally Lipschitz mappings `f : M → E` from a pointed pseudometric space `M` into a
seminormed additive group `E` satisfying `f 0 = 0`. -/
structure PointedLipschitzMap (M E : Type*) [PseudoMetricSpace M] [Zero M]
    [SeminormedAddCommGroup E] where
  /-- The underlying function of a pointed Lipschitz mapping. -/
  toFun : M → E
  /-- Proof that `toFun` is globally Lipschitz (`Metric.IsLipschitz`). -/
  isLipschitz' : Metric.IsLipschitz toFun
  /-- Preservation of the basepoint `0`. -/
  map_zero' : toFun 0 = 0

namespace PointedLipschitzMap

section SeminormedAddCommGroup

variable {M E : Type*} [PseudoMetricSpace M] [Zero M] [SeminormedAddCommGroup E]

/-- Coercion of a pointed Lipschitz mapping to its underlying function. -/
instance instFunLike : FunLike (PointedLipschitzMap M E) M E where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every pointed Lipschitz mapping is continuous. -/
instance instContinuousMapClass : ContinuousMapClass (PointedLipschitzMap M E) M E where
  map_continuous f := f.isLipschitz'.continuous

/-- Every pointed Lipschitz mapping preserves `0`. -/
instance instZeroHomClass : ZeroHomClass (PointedLipschitzMap M E) M E where
  map_zero f := f.map_zero'

@[simp] theorem toFun_eq_coe (f : PointedLipschitzMap M E) : f.toFun = f := rfl

theorem coe_mk (f : M → E) (hf : Metric.IsLipschitz f) (h0 : f 0 = 0) : ⇑(mk f hf h0) = f := rfl

@[simp, grind =] theorem mk_apply (f : M → E) (hf : Metric.IsLipschitz f) (h0 : f 0 = 0) (x : M) :
    mk f hf h0 x = f x := rfl

@[ext]
theorem ext {f g : PointedLipschitzMap M E} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Basepoint preservation `f 0 = 0` for `PointedLipschitzMap`. -/
@[simp, grind =]
protected theorem map_zero (f : PointedLipschitzMap M E) : f 0 = 0 := f.map_zero'

/-- The underlying function of a `PointedLipschitzMap` satisfies `Metric.IsLipschitz`. -/
theorem isLipschitz (f : PointedLipschitzMap M E) : Metric.IsLipschitz (f : M → E) :=
  f.isLipschitz'

/-- Identity pointed Lipschitz mapping on a seminormed group `E`. -/
@[expose] protected def id : PointedLipschitzMap E E := ⟨_root_.id, Metric.isLipschitz_id, rfl⟩

theorem id_def : PointedLipschitzMap.id (E := E) = ⟨_root_.id, Metric.isLipschitz_id, rfl⟩ := rfl

@[simp, grind =] theorem id_apply (x : E) : PointedLipschitzMap.id (E := E) x = x := rfl

/-- Composition of pointed Lipschitz mappings. -/
@[expose] def comp {F : Type*} [SeminormedAddCommGroup F] (g : PointedLipschitzMap F E)
    (f : PointedLipschitzMap M F) : PointedLipschitzMap M E :=
  ⟨g ∘ f, g.isLipschitz.comp f.isLipschitz, by simp⟩

theorem comp_def {F : Type*} [SeminormedAddCommGroup F] (g : PointedLipschitzMap F E)
    (f : PointedLipschitzMap M F) :
    g.comp f = ⟨g ∘ f, g.isLipschitz.comp f.isLipschitz, by simp⟩ := rfl

@[simp, grind =] theorem comp_apply {F : Type*} [SeminormedAddCommGroup F]
    (g : PointedLipschitzMap F E) (f : PointedLipschitzMap M F) (x : M) :
    g.comp f x = g (f x) := rfl

@[simp] theorem id_comp (f : PointedLipschitzMap M E) :
    (PointedLipschitzMap.id (E := E)).comp f = f := by ext x; rfl

@[simp] theorem comp_id {F : Type*} [SeminormedAddCommGroup F] (f : PointedLipschitzMap E F) :
    f.comp (PointedLipschitzMap.id (E := E)) = f := by ext x; rfl

/-- Forgetful coercion from `PointedLipschitzMap M E` to `LipschitzMap M E`. -/
@[expose] def toLipschitzMap (f : PointedLipschitzMap M E) : LipschitzMap M E := ⟨f, f.isLipschitz⟩

theorem toLipschitzMap_def (f : PointedLipschitzMap M E) : f.toLipschitzMap = ⟨f, f.isLipschitz⟩ :=
  rfl

@[simp, grind =] theorem toLipschitzMap_apply (f : PointedLipschitzMap M E) (x : M) :
    f.toLipschitzMap x = f x := rfl

theorem toLipschitzMap_injective : Injective (toLipschitzMap (M := M) (E := E)) := fun _ _ h ↦
  ext fun x ↦ DFunLike.congr_fun h x

/-- Zero pointed Lipschitz mapping `x ↦ 0`. -/
instance instZero : Zero (PointedLipschitzMap M E) where
  zero := ⟨0, Metric.isLipschitz_zero, rfl⟩

/-- Default inhabitant of `PointedLipschitzMap M E` given by `0`. -/
instance instInhabited : Inhabited (PointedLipschitzMap M E) where
  default := 0

/-- Pointwise addition on `PointedLipschitzMap M E`. -/
instance instAdd : Add (PointedLipschitzMap M E) where
  add f g := ⟨f + g, f.isLipschitz.add g.isLipschitz, by simp⟩

/-- Pointwise negation on `PointedLipschitzMap M E`. -/
instance instNeg : Neg (PointedLipschitzMap M E) where
  neg f := ⟨-f, f.isLipschitz.neg, by simp⟩

/-- Pointwise subtraction on `PointedLipschitzMap M E`. -/
instance instSub : Sub (PointedLipschitzMap M E) where
  sub f g := ⟨f - g, f.isLipschitz.sub g.isLipschitz, by simp⟩

/-- Pointwise natural-number scalar multiplication on `PointedLipschitzMap M E`. -/
instance instSMulNat : SMul ℕ (PointedLipschitzMap M E) where
  smul n f := ⟨fun x ↦ n • f x, (n • f.toLipschitzMap).isLipschitz, by simp⟩

/-- Pointwise integer scalar multiplication on `PointedLipschitzMap M E`. -/
instance instSMulInt : SMul ℤ (PointedLipschitzMap M E) where
  smul n f := ⟨fun x ↦ n • f x, (n • f.toLipschitzMap).isLipschitz, by simp⟩

theorem coe_zero : ⇑(0 : PointedLipschitzMap M E) = 0 := rfl

@[simp, grind =] theorem zero_apply (x : M) : (0 : PointedLipschitzMap M E) x = 0 := rfl

theorem coe_add (f g : PointedLipschitzMap M E) : ⇑(f + g) = ⇑f + ⇑g := rfl

@[simp, grind =] theorem add_apply (f g : PointedLipschitzMap M E) (x : M) :
    (f + g) x = f x + g x := rfl

theorem coe_neg (f : PointedLipschitzMap M E) : ⇑(-f) = -⇑f := rfl

@[simp, grind =] theorem neg_apply (f : PointedLipschitzMap M E) (x : M) : (-f) x = -f x := rfl

theorem coe_sub (f g : PointedLipschitzMap M E) : ⇑(f - g) = ⇑f - ⇑g := rfl

@[simp, grind =] theorem sub_apply (f g : PointedLipschitzMap M E) (x : M) :
    (f - g) x = f x - g x := rfl

theorem coe_nsmul (n : ℕ) (f : PointedLipschitzMap M E) : ⇑(n • f) = n • ⇑f := rfl

@[simp, grind =] theorem nsmul_apply (n : ℕ) (f : PointedLipschitzMap M E) (x : M) :
    (n • f) x = n • f x := rfl

theorem coe_zsmul (n : ℤ) (f : PointedLipschitzMap M E) : ⇑(n • f) = n • ⇑f := rfl

@[simp, grind =] theorem zsmul_apply (n : ℤ) (f : PointedLipschitzMap M E) (x : M) :
    (n • f) x = n • f x := rfl

/-- Additive commutative group structure on `PointedLipschitzMap M E`. -/
instance instAddCommGroup : AddCommGroup (PointedLipschitzMap M E) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun f n ↦ coe_nsmul n f) (fun f n ↦ coe_zsmul n f)

/-- Optimal Lipschitz seminorm `‖f‖ = Metric.lipschitzSeminorm f` on `PointedLipschitzMap M E`. -/
noncomputable instance instNorm : Norm (PointedLipschitzMap M E) where
  norm f := Metric.lipschitzSeminorm f

/-- Definitional unfolding of the norm on `PointedLipschitzMap M E`. -/
theorem norm_def (f : PointedLipschitzMap M E) : ‖f‖ = Metric.lipschitzSeminorm f := rfl

/-- The norm on `PointedLipschitzMap M E` equals `Metric.lipschitzSeminorm`. -/
theorem norm_eq_lipschitzSeminorm (f : PointedLipschitzMap M E) :
    ‖f‖ = Metric.lipschitzSeminorm f := rfl

@[simp]
theorem norm_toLipschitzMap (f : PointedLipschitzMap M E) : ‖f.toLipschitzMap‖ = ‖f‖ := rfl

/-- Seminormed additive commutative group structure on `PointedLipschitzMap M E`. -/
noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (PointedLipschitzMap M E) where
  dist f g := Metric.lipschitzSeminorm (f - g)
  dist_self f := by
    rw [sub_self, coe_zero, Metric.lipschitzSeminorm_zero]
  dist_comm f g := by
    rw [show (⇑(f - g) : M → E) = -⇑(g - f) by ext x; simp, Metric.lipschitzSeminorm_neg]
  dist_triangle f g h := by
    calc Metric.lipschitzSeminorm (⇑(f - h))
      _ = Metric.lipschitzSeminorm (⇑(f - g) + ⇑(g - h)) := by
          congr 1; ext x; simp
      _ ≤ Metric.lipschitzSeminorm (⇑(f - g)) + Metric.lipschitzSeminorm (⇑(g - h)) :=
          Metric.lipschitzSeminorm_add_le (f - g).isLipschitz (g - h).isLipschitz
  dist_eq f g := by
    change Metric.lipschitzSeminorm (⇑(f - g)) = Metric.lipschitzSeminorm (⇑(-f + g))
    rw [show (⇑(f - g) : M → E) = -⇑(-f + g) by ext x; simp; abel, Metric.lipschitzSeminorm_neg]

/-- Distance in `PointedLipschitzMap M E` equals `Metric.lipschitzSeminorm (f - g)`. -/
theorem dist_eq_lipschitzSeminorm_sub (f g : PointedLipschitzMap M E) :
    dist f g = Metric.lipschitzSeminorm (f - g) := rfl

/-- Optimal Lipschitz distance bound `dist (f x) (f y) ≤ ‖f‖ * dist x y`. -/
theorem dist_apply_le (f : PointedLipschitzMap M E) (x y : M) :
    dist (f x) (f y) ≤ ‖f‖ * dist x y :=
  Metric.dist_le_lipschitzSeminorm_mul_dist f.isLipschitz x y

/-- Optimal Lipschitz norm-difference bound `‖f x - f y‖ ≤ ‖f‖ * dist x y`. -/
theorem norm_sub_apply_le (f : PointedLipschitzMap M E) (x y : M) :
    ‖f x - f y‖ ≤ ‖f‖ * dist x y := by
  rw [← dist_eq_norm]
  exact f.dist_apply_le x y

/-- Basepoint growth bound `‖f x‖ ≤ ‖f‖ * dist x 0` for `f : PointedLipschitzMap M E`. -/
theorem norm_apply_le_dist_zero (f : PointedLipschitzMap M E) (x : M) :
    ‖f x‖ ≤ ‖f‖ * dist x 0 := by
  simpa [f.map_zero] using f.norm_sub_apply_le x 0

/-- Norm growth bound `‖f x‖ ≤ ‖f‖ * ‖x‖` when the domain is a seminormed additive group. -/
theorem norm_apply_le {F : Type*} [SeminormedAddCommGroup F] (f : PointedLipschitzMap F E)
    (x : F) : ‖f x‖ ≤ ‖f‖ * ‖x‖ := by
  simpa [dist_zero_right] using f.norm_apply_le_dist_zero x

/-- Characterization of `‖f‖ ≤ C` for `0 ≤ C` on `PointedLipschitzMap M E`. -/
theorem norm_le_iff {f : PointedLipschitzMap M E} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x y : M, dist (f x) (f y) ≤ C * dist x y :=
  Metric.lipschitzSeminorm_le_iff f.isLipschitz hC

end SeminormedAddCommGroup

/-- Difference-quotient supremum formula for `‖f‖` on `PointedLipschitzMap M E` when `M` is a
nontrivial metric space. -/
theorem norm_eq_sSup_quotient {M E : Type*} [MetricSpace M] [Zero M] [Nontrivial M]
    [SeminormedAddCommGroup E] (f : PointedLipschitzMap M E) :
    ‖f‖ = sSup {r : ℝ | ∃ x y : M, x ≠ y ∧ r = dist (f x) (f y) / dist x y} :=
  Metric.lipschitzSeminorm_eq_sSup_quotient f.isLipschitz

section NormedSpace

variable {𝕜 M E : Type*} [NormedField 𝕜] [PseudoMetricSpace M] [Zero M]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Pointwise scalar multiplication by `𝕜` on `PointedLipschitzMap M E`. -/
instance instSMul : SMul 𝕜 (PointedLipschitzMap M E) where
  smul c f := ⟨fun x ↦ c • f x, (c • f.toLipschitzMap).isLipschitz, by simp⟩

theorem coe_smul (c : 𝕜) (f : PointedLipschitzMap M E) : ⇑(c • f) = c • ⇑f := rfl

@[simp, grind =]
theorem smul_apply (c : 𝕜) (f : PointedLipschitzMap M E) (x : M) : (c • f) x = c • f x := rfl

/-- Module structure over `𝕜` on `PointedLipschitzMap M E`. -/
instance instModule : Module 𝕜 (PointedLipschitzMap M E) :=
  DFunLike.coe_injective.module 𝕜 ⟨⟨toFun, coe_zero⟩, coe_add⟩ coe_smul

/-- Normed space structure over `𝕜` on `PointedLipschitzMap M E`. -/
instance instNormedSpace : NormedSpace 𝕜 (PointedLipschitzMap M E) where
  norm_smul_le c f := norm_smul_le c f.toLipschitzMap

variable (𝕜) in
/-- Norm-preserving linear isometric inclusion `PointedLipschitzMap M E →ₗᵢ[𝕜] LipschitzMap M E`. -/
@[expose] def toLipschitzMapLI : PointedLipschitzMap M E →ₗᵢ[𝕜] LipschitzMap M E where
  toFun := toLipschitzMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp, grind =]
theorem toLipschitzMapLI_apply (f : PointedLipschitzMap M E) :
    toLipschitzMapLI 𝕜 f = f.toLipschitzMap := rfl

end NormedSpace

section NormedAndBanach

/-- Separated normed additive commutative group structure on `PointedLipschitzMap M E` when `M` is
a pointed metric space and `E` is a normed additive group. -/
noncomputable instance instNormedAddCommGroup {M E : Type*} [MetricSpace M] [Zero M]
    [NormedAddCommGroup E] : NormedAddCommGroup (PointedLipschitzMap M E) where
  dist_eq := instSeminormedAddCommGroup.dist_eq
  eq_of_dist_eq_zero {f g} hfg := by
    ext x
    have hx := (f - g).norm_apply_le_dist_zero x
    change ‖f - g‖ = 0 at hfg
    rw [hfg, zero_mul, sub_apply] at hx
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hx)

/-- Completeness of `PointedLipschitzMap M E` whenever `E` is a complete normed additive group
(in particular, `PointedLipschitzMap M E` is a Banach space when `E` is a Banach space). -/
instance instCompleteSpace {M E : Type*} [PseudoMetricSpace M] [Zero M]
    [NormedAddCommGroup E] [CompleteSpace E] : CompleteSpace (PointedLipschitzMap M E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨b, hb₀, hub, hb_lim⟩ := cauchySeq_iff_le_tendsto_0.mp hu
  have hpt_cauchy : ∀ x : M, CauchySeq (fun n ↦ u n x) := fun x ↦ by
    refine cauchySeq_iff_le_tendsto_0.mpr
      ⟨fun N ↦ b N * dist x 0, fun N ↦ mul_nonneg (hb₀ N) dist_nonneg,
        fun n m N hn hm ↦ ?_, by simpa using hb_lim.mul_const (dist x 0)⟩
    calc dist (u n x) (u m x)
      _ = ‖(u n - u m) x‖ := by rw [dist_eq_norm, sub_apply]
      _ ≤ ‖u n - u m‖ * dist x 0 := (u n - u m).norm_apply_le_dist_zero x
      _ = dist (u n) (u m) * dist x 0 := by rw [dist_eq_norm]
      _ ≤ b N * dist x 0 := mul_le_mul_of_nonneg_right (hub n m N hn hm) dist_nonneg
  choose gFun hg_tendsto using fun x ↦ cauchySeq_tendsto_of_complete (hpt_cauchy x)
  have hg_zero : gFun 0 = 0 :=
    tendsto_nhds_unique (hg_tendsto 0) (by simp)
  have htail : ∀ (n : ℕ) (x y : M),
      dist (u n x - gFun x) (u n y - gFun y) ≤ b n * dist x y := fun n x y ↦ by
    have htend : Tendsto (fun m ↦ dist (u n x - u m x) (u n y - u m y)) atTop
        (𝓝 (dist (u n x - gFun x) (u n y - gFun y))) :=
      (tendsto_const_nhds.sub (hg_tendsto x)).dist (tendsto_const_nhds.sub (hg_tendsto y))
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩)
    calc dist (u n x - u m x) (u n y - u m y)
      _ = dist ((u n - u m) x) ((u n - u m) y) := rfl
      _ ≤ ‖u n - u m‖ * dist x y := (u n - u m).dist_apply_le x y
      _ = dist (u n) (u m) * dist x y := by rw [dist_eq_norm]
      _ ≤ b n * dist x y := mul_le_mul_of_nonneg_right (hub n m n le_rfl hm) dist_nonneg
  have hh₀_lip : Metric.IsLipschitz (fun x ↦ u 0 x - gFun x) :=
    Metric.isLipschitz_iff_exists_real.mpr ⟨b 0, hb₀ 0, htail 0⟩
  have hg_lip : Metric.IsLipschitz gFun := by
    have heq : gFun = ⇑(u 0) - fun x ↦ u 0 x - gFun x := by ext x; simp
    rw [heq]
    exact (u 0).isLipschitz.sub hh₀_lip
  let g : PointedLipschitzMap M E := ⟨gFun, hg_lip, hg_zero⟩
  refine ⟨g, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hb_lim
  exact ((u n - g).norm_le_iff (hb₀ n)).mpr (htail n)

end NormedAndBanach

end PointedLipschitzMap

/-! ### Isometric Embedding of Continuous Linear Maps into `PointedLipschitzMap` -/

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

/-- Linear isometric embedding `(E →L[𝕜] F) →ₗᵢ[𝕜] PointedLipschitzMap E F`. -/
@[expose] noncomputable def toPointedLipschitzMap : (E →L[𝕜] F) →ₗᵢ[𝕜] PointedLipschitzMap E F where
  toFun L := ⟨L, L.lipschitzWith.isLipschitz, L.map_zero⟩
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  norm_map' L := lipschitzSeminorm_eq_norm L

theorem toPointedLipschitzMap_def (L : E →L[𝕜] F) :
    toPointedLipschitzMap L = ⟨L, L.lipschitzWith.isLipschitz, L.map_zero⟩ := rfl

@[simp, grind =]
theorem toPointedLipschitzMap_apply (L : E →L[𝕜] F) (x : E) :
    toPointedLipschitzMap L x = L x := rfl

@[simp]
theorem toLipschitzMap_toPointedLipschitzMap (L : E →L[𝕜] F) :
    (toPointedLipschitzMap L).toLipschitzMap = toLipschitzMap L := rfl

end ContinuousLinearMap

/-! ### Bi-Lipschitz Equivalences `LipschitzEquiv` -/

/-- A bundled bi-Lipschitz equivalence between pseudometric spaces: an equivalence `M ≃ N` whose
forward and inverse maps are both globally Lipschitz. -/
structure LipschitzEquiv (M N : Type*) [PseudoMetricSpace M] [PseudoMetricSpace N]
    extends M ≃ N where
  /-- The forward map is globally Lipschitz. -/
  isLipschitz_toFun : Metric.IsLipschitz toFun
  /-- The inverse map is globally Lipschitz. -/
  isLipschitz_invFun : Metric.IsLipschitz invFun

namespace LipschitzEquiv

section PseudoMetric

variable {M N P : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N] [PseudoMetricSpace P]

theorem toEquiv_injective : Injective (toEquiv : LipschitzEquiv M N → (M ≃ N))
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

/-- `EquivLike` instance on `LipschitzEquiv M N`. -/
instance instEquivLike : EquivLike (LipschitzEquiv M N) M N where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := toEquiv_injective (DFunLike.ext' h)

/-- Every bi-Lipschitz equivalence is continuous. -/
instance instContinuousMapClass : ContinuousMapClass (LipschitzEquiv M N) M N where
  map_continuous e := e.isLipschitz_toFun.continuous

@[simp] theorem coe_toEquiv (e : LipschitzEquiv M N) : ⇑e.toEquiv = e := rfl

@[simp, grind =] theorem mk_apply (e : M ≃ N) (h₁ : Metric.IsLipschitz e)
    (h₂ : Metric.IsLipschitz e.symm) (x : M) : (⟨e, h₁, h₂⟩ : LipschitzEquiv M N) x = e x := rfl

@[ext]
theorem ext {e₁ e₂ : LipschitzEquiv M N} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- The forward map of a `LipschitzEquiv` satisfies `Metric.IsLipschitz`. -/
theorem isLipschitz (e : LipschitzEquiv M N) : Metric.IsLipschitz (e : M → N) :=
  e.isLipschitz_toFun

protected theorem bijective (e : LipschitzEquiv M N) : Bijective e := EquivLike.bijective e

protected theorem injective (e : LipschitzEquiv M N) : Injective e := EquivLike.injective e

protected theorem surjective (e : LipschitzEquiv M N) : Surjective e := EquivLike.surjective e

variable (M) in
/-- Identity bi-Lipschitz equivalence on `M`. -/
@[expose] def refl : LipschitzEquiv M M :=
  ⟨Equiv.refl M, Metric.isLipschitz_id, Metric.isLipschitz_id⟩

theorem refl_def : refl M = ⟨Equiv.refl M, Metric.isLipschitz_id, Metric.isLipschitz_id⟩ := rfl

@[simp, grind =] theorem refl_apply (x : M) : refl M x = x := rfl

/-- Inverse of a bi-Lipschitz equivalence. -/
@[expose] def symm (e : LipschitzEquiv M N) : LipschitzEquiv N M :=
  ⟨e.toEquiv.symm, e.isLipschitz_invFun, e.isLipschitz_toFun⟩

theorem symm_def (e : LipschitzEquiv M N) :
    e.symm = ⟨e.toEquiv.symm, e.isLipschitz_invFun, e.isLipschitz_toFun⟩ := rfl

@[simp] theorem symm_symm (e : LipschitzEquiv M N) : e.symm.symm = e := rfl

@[simp] theorem symm_refl : (refl M).symm = refl M := rfl

@[simp, grind =] theorem symm_apply_apply (e : LipschitzEquiv M N) (x : M) : e.symm (e x) = x :=
  e.left_inv x

@[simp, grind =] theorem apply_symm_apply (e : LipschitzEquiv M N) (y : N) : e (e.symm y) = y :=
  e.right_inv y

@[simp, grind =] theorem symm_mk_apply (e : M ≃ N) (h₁ : Metric.IsLipschitz e)
    (h₂ : Metric.IsLipschitz e.symm) (y : N) :
    (⟨e, h₁, h₂⟩ : LipschitzEquiv M N).symm y = e.symm y := rfl

/-- Composition of bi-Lipschitz equivalences. -/
@[expose] def trans (e₁ : LipschitzEquiv M N) (e₂ : LipschitzEquiv N P) : LipschitzEquiv M P :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, e₂.isLipschitz_toFun.comp e₁.isLipschitz_toFun,
    e₁.isLipschitz_invFun.comp e₂.isLipschitz_invFun⟩

theorem trans_def (e₁ : LipschitzEquiv M N) (e₂ : LipschitzEquiv N P) :
    e₁.trans e₂ = ⟨e₁.toEquiv.trans e₂.toEquiv,
      e₂.isLipschitz_toFun.comp e₁.isLipschitz_toFun,
      e₁.isLipschitz_invFun.comp e₂.isLipschitz_invFun⟩ := rfl

@[simp, grind =] theorem trans_apply (e₁ : LipschitzEquiv M N) (e₂ : LipschitzEquiv N P) (x : M) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

@[simp] theorem symm_trans (e₁ : LipschitzEquiv M N) (e₂ : LipschitzEquiv N P) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := rfl

/-- Underlying forward `LipschitzMap` of a `LipschitzEquiv`. -/
@[expose] def toLipschitzMap (e : LipschitzEquiv M N) : LipschitzMap M N := ⟨e, e.isLipschitz_toFun⟩

theorem toLipschitzMap_def (e : LipschitzEquiv M N) :
    e.toLipschitzMap = ⟨e, e.isLipschitz_toFun⟩ := rfl

@[simp, grind =] theorem toLipschitzMap_apply (e : LipschitzEquiv M N) (x : M) :
    e.toLipschitzMap x = e x := rfl

end PseudoMetric

section ContinuousLinearEquiv

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

/-- Every continuous linear equivalence `E ≃L[𝕜] F` defines a `LipschitzEquiv E F`. -/
@[expose] def ofContinuousLinearEquiv (e : E ≃L[𝕜] F) : LipschitzEquiv E F where
  toEquiv := e.toEquiv
  isLipschitz_toFun := (e : E →L[𝕜] F).lipschitzWith.isLipschitz
  isLipschitz_invFun := (e.symm : F →L[𝕜] E).lipschitzWith.isLipschitz

theorem ofContinuousLinearEquiv_def (e : E ≃L[𝕜] F) :
    ofContinuousLinearEquiv e = ⟨e.toEquiv, (e : E →L[𝕜] F).lipschitzWith.isLipschitz,
      (e.symm : F →L[𝕜] E).lipschitzWith.isLipschitz⟩ := rfl

@[simp, grind =]
theorem ofContinuousLinearEquiv_apply (e : E ≃L[𝕜] F) (x : E) :
    ofContinuousLinearEquiv e x = e x := rfl

@[simp]
theorem symm_ofContinuousLinearEquiv (e : E ≃L[𝕜] F) :
    (ofContinuousLinearEquiv e).symm = ofContinuousLinearEquiv e.symm := rfl

end ContinuousLinearEquiv

section MetricSpace

variable {M N : Type*} [MetricSpace M] [MetricSpace N]

/-- Positivity of `Metric.lipschitzSeminorm` for any bi-Lipschitz equivalence out of a nontrivial
metric space. -/
theorem lipschitzSeminorm_pos [Nontrivial M] (S : LipschitzEquiv M N) :
    0 < Metric.lipschitzSeminorm S := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  have hSxy : S x ≠ S y := S.injective.ne hxy
  have hpos : 0 < dist (S x) (S y) := dist_pos.mpr hSxy
  have hle := Metric.dist_le_lipschitzSeminorm_mul_dist S.isLipschitz x y
  exact lt_of_le_of_ne (Metric.lipschitzSeminorm_nonneg S) fun h0 ↦
    (hpos.trans_le (hle.trans_eq (by rw [← h0, zero_mul]))).false

/-- Inverse expansion bound `(Metric.lipschitzSeminorm S)⁻¹ * dist u v ≤ dist (S.symm u) (S.symm v)`
for `S : LipschitzEquiv M N` between metric spaces. -/
theorem inv_lipschitzSeminorm_mul_dist_le (S : LipschitzEquiv M N) (u v : N) :
    (Metric.lipschitzSeminorm S)⁻¹ * dist u v ≤ dist (S.symm u) (S.symm v) := by
  by_cases huv : u = v
  · subst huv; simp
  · have hpos_uv : 0 < dist u v := dist_pos.mpr huv
    have hbound : dist u v ≤ Metric.lipschitzSeminorm S * dist (S.symm u) (S.symm v) := by
      simpa using Metric.dist_le_lipschitzSeminorm_mul_dist S.isLipschitz (S.symm u) (S.symm v)
    have hpos_lip : 0 < Metric.lipschitzSeminorm S :=
      lt_of_le_of_ne (Metric.lipschitzSeminorm_nonneg S) fun h0 ↦
        (hpos_uv.trans_le (hbound.trans_eq (by rw [← h0, zero_mul]))).false
    exact (inv_mul_le_iff₀ hpos_lip).mpr hbound

end MetricSpace

end LipschitzEquiv

/-! ### Pointed Bi-Lipschitz Equivalences `PointedLipschitzEquiv` -/

/-- A bundled pointed bi-Lipschitz equivalence between pointed pseudometric spaces: a bi-Lipschitz
equivalence `M ≃ N` preserving the distinguished basepoint `0`. -/
structure PointedLipschitzEquiv (M N : Type*) [PseudoMetricSpace M] [Zero M]
    [PseudoMetricSpace N] [Zero N] extends LipschitzEquiv M N where
  /-- Preservation of the basepoint `0`. -/
  map_zero' : toFun 0 = 0

namespace PointedLipschitzEquiv

section PseudoMetric

variable {M N P : Type*} [PseudoMetricSpace M] [Zero M] [PseudoMetricSpace N] [Zero N]
  [PseudoMetricSpace P] [Zero P]

theorem toLipschitzEquiv_injective :
    Injective (toLipschitzEquiv : PointedLipschitzEquiv M N → LipschitzEquiv M N)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `EquivLike` instance on `PointedLipschitzEquiv M N`. -/
instance instEquivLike : EquivLike (PointedLipschitzEquiv M N) M N where
  coe e := e.toLipschitzEquiv
  inv e := e.toLipschitzEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := toLipschitzEquiv_injective (DFunLike.ext' h)

/-- Every pointed bi-Lipschitz equivalence is continuous. -/
instance instContinuousMapClass : ContinuousMapClass (PointedLipschitzEquiv M N) M N where
  map_continuous e := e.isLipschitz_toFun.continuous

/-- Every pointed bi-Lipschitz equivalence preserves `0`. -/
instance instZeroHomClass : ZeroHomClass (PointedLipschitzEquiv M N) M N where
  map_zero e := e.map_zero'

@[simp]
theorem coe_toLipschitzEquiv (e : PointedLipschitzEquiv M N) :
    ⇑e.toLipschitzEquiv = e := rfl

@[simp, grind =]
theorem mk_apply (e : LipschitzEquiv M N) (h0 : e 0 = 0) (x : M) :
    (⟨e, h0⟩ : PointedLipschitzEquiv M N) x = e x := rfl

@[ext]
theorem ext {e₁ e₂ : PointedLipschitzEquiv M N} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Basepoint preservation `e 0 = 0` for `PointedLipschitzEquiv`. -/
@[simp, grind =]
protected theorem map_zero (e : PointedLipschitzEquiv M N) : e 0 = 0 :=
  e.map_zero'

/-- The forward map of a `PointedLipschitzEquiv` satisfies `Metric.IsLipschitz`. -/
theorem isLipschitz (e : PointedLipschitzEquiv M N) : Metric.IsLipschitz (e : M → N) :=
  e.isLipschitz_toFun

variable (M) in
/-- Identity pointed bi-Lipschitz equivalence on `M`. -/
@[expose] def refl : PointedLipschitzEquiv M M where
  toLipschitzEquiv := LipschitzEquiv.refl M
  map_zero' := rfl

theorem refl_def : refl M = ⟨LipschitzEquiv.refl M, rfl⟩ := rfl

@[simp, grind =]
theorem refl_apply (x : M) : refl M x = x := rfl

/-- Inverse of a pointed bi-Lipschitz equivalence (whose inverse automatically fixes `0`). -/
@[expose] def symm (e : PointedLipschitzEquiv M N) : PointedLipschitzEquiv N M where
  toLipschitzEquiv := e.toLipschitzEquiv.symm
  map_zero' := by
    change e.toLipschitzEquiv.symm 0 = 0
    rw [← e.map_zero]
    exact e.left_inv 0

theorem symm_def (e : PointedLipschitzEquiv M N) :
    e.symm =
      { toLipschitzEquiv := e.toLipschitzEquiv.symm
        map_zero' := by
          change e.toLipschitzEquiv.symm 0 = 0
          rw [← e.map_zero]
          exact e.left_inv 0 } := rfl

@[simp, grind =] theorem toLipschitzEquiv_symm (e : PointedLipschitzEquiv M N) :
    e.symm.toLipschitzEquiv = e.toLipschitzEquiv.symm := rfl

@[simp] theorem symm_symm (e : PointedLipschitzEquiv M N) : e.symm.symm = e := rfl

@[simp] theorem symm_refl : (refl M).symm = refl M := rfl

@[simp, grind =] theorem symm_apply_apply (e : PointedLipschitzEquiv M N) (x : M) :
    e.symm (e x) = x := e.left_inv x

@[simp, grind =] theorem apply_symm_apply (e : PointedLipschitzEquiv M N) (y : N) :
    e (e.symm y) = y := e.right_inv y

/-- Composition of pointed bi-Lipschitz equivalences. -/
@[expose] def trans (e₁ : PointedLipschitzEquiv M N) (e₂ : PointedLipschitzEquiv N P) :
    PointedLipschitzEquiv M P :=
  ⟨e₁.toLipschitzEquiv.trans e₂.toLipschitzEquiv, by simp⟩

theorem trans_def (e₁ : PointedLipschitzEquiv M N) (e₂ : PointedLipschitzEquiv N P) :
    e₁.trans e₂ = ⟨e₁.toLipschitzEquiv.trans e₂.toLipschitzEquiv, by simp⟩ := rfl

@[simp, grind =] theorem trans_apply (e₁ : PointedLipschitzEquiv M N)
    (e₂ : PointedLipschitzEquiv N P) (x : M) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

@[simp] theorem symm_trans (e₁ : PointedLipschitzEquiv M N) (e₂ : PointedLipschitzEquiv N P) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := rfl

end PseudoMetric

section ToPointedLipschitzMap

variable {M E : Type*} [PseudoMetricSpace M] [Zero M] [SeminormedAddCommGroup E]

/-- Underlying forward `PointedLipschitzMap` of a `PointedLipschitzEquiv`. -/
@[expose] def toPointedLipschitzMap (e : PointedLipschitzEquiv M E) : PointedLipschitzMap M E where
  toFun := e
  isLipschitz' := e.isLipschitz
  map_zero' := e.map_zero

theorem toPointedLipschitzMap_def (e : PointedLipschitzEquiv M E) :
    e.toPointedLipschitzMap = ⟨e, e.isLipschitz, e.map_zero⟩ := rfl

@[simp, grind =]
theorem toPointedLipschitzMap_apply (e : PointedLipschitzEquiv M E) (x : M) :
    e.toPointedLipschitzMap x = e x := rfl

@[simp]
theorem toPointedLipschitzMap_refl :
    (refl E).toPointedLipschitzMap = PointedLipschitzMap.id := rfl

@[simp]
theorem toPointedLipschitzMap_trans {F : Type*} [SeminormedAddCommGroup F]
    (e₁ : PointedLipschitzEquiv M E) (e₂ : PointedLipschitzEquiv E F) :
    (e₁.trans e₂).toPointedLipschitzMap =
      e₂.toPointedLipschitzMap.comp e₁.toPointedLipschitzMap := rfl

end ToPointedLipschitzMap

section ContinuousLinearEquiv

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

/-- Every continuous linear equivalence `E ≃L[𝕜] F` defines a `PointedLipschitzEquiv E F`. -/
@[expose] def ofContinuousLinearEquiv (e : E ≃L[𝕜] F) : PointedLipschitzEquiv E F where
  toLipschitzEquiv := LipschitzEquiv.ofContinuousLinearEquiv e
  map_zero' := e.map_zero

theorem ofContinuousLinearEquiv_def (e : E ≃L[𝕜] F) :
    ofContinuousLinearEquiv e = ⟨LipschitzEquiv.ofContinuousLinearEquiv e, e.map_zero⟩ := rfl

@[simp, grind =]
theorem ofContinuousLinearEquiv_apply (e : E ≃L[𝕜] F) (x : E) :
    ofContinuousLinearEquiv e x = e x := rfl

@[simp]
theorem symm_ofContinuousLinearEquiv (e : E ≃L[𝕜] F) :
    (ofContinuousLinearEquiv e).symm = ofContinuousLinearEquiv e.symm := rfl

end ContinuousLinearEquiv

end PointedLipschitzEquiv

end PaperLib
