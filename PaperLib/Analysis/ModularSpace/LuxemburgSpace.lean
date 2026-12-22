module

public import PaperLib.Analysis.ModularSpace.FNorm
public import PaperLib.Analysis.ModularSpace.LuxemburgNorm

/-!
# Luxemburg Normed and Homogeneous F-Spaces on Modular Vector Spaces

This module constructs the Luxemburg space carrier `FunctionModular.LuxemburgSpace ρ k` equipping
the modular vector space `ρ.space` of an extended-real Nakano–Musielak function modular
`ρ : FunctionModular 𝕜 Y` with the `k`-homogeneous Luxemburg `F`-gauge
`‖x‖ = ρ.luxemburgFGauge k x.val`.

For any `FunctionModular 𝕜 Y` and real parameter `k`, `ρ.LuxemburgSpace k` carries canonical
`AddCommGroup` and `Module 𝕜` structures linearly equivalent to `ρ.space` (and linearly equivalent
to the ambient space `Y` whenever `ρ` is convex and everywhere finite). When `[ρ.IsConvex]` and
`0 < k ≤ 1` (`[ModularSpace.IsConcaveExponent k]`), `ρ.LuxemburgSpace k` is a `NormedAddCommGroup`
whose norm is a `k`-homogeneous `F`-norm over `𝕜`, specializes at `k = 1` to a `NormedSpace 𝕜`, and
admits no compatible `NormedSpace 𝕜` structure whenever `0 < k < 1` and `Nontrivial ρ.space`.

Metric convergence and Cauchy sequences in `ρ.LuxemburgSpace k` are characterized by modular
convergence and modular Cauchyness along all positive ray scalings `r > 0` (collapsing to plain
modular convergence and Cauchyness under `HasDelta2`), and sequential modular completeness
`ρ.IsCompleteSpace` implies metric completeness `CompleteSpace (ρ.LuxemburgSpace k)` without
assuming `HasDelta2`, `HasFatouProperty`, or finite-valuedness. Concrete witnesses on
`expOrliczSeqModular` and `nakanoVarSeqModular` illustrate completeness and non-normability at
`k = 1 / 2` alongside separation of modular convergence from Luxemburg-norm convergence.

## Main declarations

* `FunctionModular.LuxemburgSpace`: bundled carrier on `ρ.space` with `val`, `mem_space`, `ofMem`,
  `subEquiv`, `subAddEquiv`, `subLinearEquiv`, `topLinearEquiv`, `AddCommGroup`, `Module 𝕜`, and
  `Norm` (`‖x‖ = ρ.luxemburgFGauge k x.val`).
* `FunctionModular.LuxemburgSpace.instNormedAddCommGroup`,
  `FunctionModular.LuxemburgSpace.instNormedSpaceOne`: `NormedAddCommGroup` structure for convex
  `ρ` and `0 < k ≤ 1`, and `NormedSpace 𝕜` structure at `k = 1`.
* `FunctionModular.isBetaHomogeneousFNorm_luxemburgSpace`,
  `FunctionModular.isFNorm_luxemburgSpace`, `FunctionModular.not_normedSpace_luxemburgSpace`:
  `k`-homogeneous `F`-norm structure for `0 < k ≤ 1` and non-normability for `0 < k < 1`.
* `FunctionModular.tendsto_luxemburgSpace_iff`, `FunctionModular.cauchySeq_luxemburgSpace_iff`,
  `FunctionModular.HasDelta2.tendsto_luxemburgSpace_iff`,
  `FunctionModular.HasDelta2.cauchySeq_luxemburgSpace_iff`,
  `FunctionModular.completeSpace_luxemburgSpace`: ray-scaling characterizations, `Δ_2`
  equivalence, and unconditional metric completeness from `ρ.IsCompleteSpace`.
* `FunctionModular.completeSpace_luxemburgSpace_expOrlicz`,
  `FunctionModular.completeSpace_luxemburgSpace_nakanoVar`,
  `FunctionModular.nontrivial_luxemburgSpace_expOrlicz`,
  `FunctionModular.nontrivial_luxemburgSpace_nakanoVar`,
  `FunctionModular.not_normedSpace_luxemburgSpace_expOrlicz_half`,
  `FunctionModular.not_normedSpace_luxemburgSpace_nakanoVar_half`,
  `FunctionModular.not_tendsto_luxemburgSpace_single_three_fourths_nakanoVar`.

## References

* Abderrahman Baza, Mohamed Rossafi, Arul Joseph Gnanaprakasam, *Stability of quadratic
  functional equation in modular spaces*, arXiv:2505.07822 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set Topology ModularSpace
open scoped ENNReal NNReal

namespace FunctionModular

/-! ### Section 1: The Bundled Carrier `LuxemburgSpace` and Linear Equivalences -/

/-- Carrier equipping the modular vector space `ρ.space` of a function modular
`ρ : FunctionModular 𝕜 Y` with the `k`-homogeneous Luxemburg `F`-gauge
`‖x‖ = ρ.luxemburgFGauge k x.val`. -/
@[ext]
structure LuxemburgSpace {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
    (ρ : FunctionModular 𝕜 Y) (k : ℝ) where
  /-- Construct an element of `ρ.LuxemburgSpace k` from an element of `ρ.space`. -/
  ofSub ::
  /-- Underlying element of `ρ.space`. -/
  toSub : ρ.space

namespace LuxemburgSpace

section EquivAndAlgebra

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
  {ρ : FunctionModular 𝕜 Y} {k : ℝ}

/-- Underlying ambient vector in `Y` of an element of `ρ.LuxemburgSpace k`. -/
def val (x : LuxemburgSpace ρ k) : Y := x.toSub.val

/-- Definitional unfolding of `LuxemburgSpace.val`. -/
theorem val_def (x : LuxemburgSpace ρ k) : x.val = x.toSub.val := by rfl

/-- Every element of `ρ.LuxemburgSpace k` has underlying vector in `ρ.space`. -/
theorem mem_space (x : LuxemburgSpace ρ k) : x.val ∈ ρ.space := x.toSub.property

/-- Construct an element of `ρ.LuxemburgSpace k` from `u : Y` and a proof `hu : u ∈ ρ.space`. -/
def ofMem (u : Y) (hu : u ∈ ρ.space) : LuxemburgSpace ρ k := ⟨⟨u, hu⟩⟩

/-- Definitional unfolding of `LuxemburgSpace.ofMem`. -/
theorem ofMem_def (u : Y) (hu : u ∈ ρ.space) :
    (ofMem u hu : LuxemburgSpace ρ k) = ofSub ⟨u, hu⟩ := by rfl

@[simp, grind =]
theorem toSub_ofMem (u : Y) (hu : u ∈ ρ.space) :
    (ofMem u hu : LuxemburgSpace ρ k).toSub = ⟨u, hu⟩ := by rfl

@[simp, grind =]
theorem val_ofSub (u : ρ.space) : (ofSub u : LuxemburgSpace ρ k).val = u.val := by rfl

@[simp, grind =]
theorem val_ofMem (u : Y) (hu : u ∈ ρ.space) :
    (ofMem u hu : LuxemburgSpace ρ k).val = u := by rfl

@[simp]
theorem ofSub_toSub (x : LuxemburgSpace ρ k) : ofSub x.toSub = x := by rfl

@[simp]
theorem ofMem_val (x : LuxemburgSpace ρ k) :
    (ofMem x.val x.mem_space : LuxemburgSpace ρ k) = x := by rfl

/-- Extensionality of `LuxemburgSpace` via the ambient vector `val : LuxemburgSpace ρ k → Y`. -/
theorem ext_val {x y : LuxemburgSpace ρ k} (h : x.val = y.val) : x = y :=
  LuxemburgSpace.ext (Subtype.ext h)

/-- Canonical bijection `LuxemburgSpace ρ k ≃ ρ.space` forgetting the Luxemburg metric tag. -/
def subEquiv (ρ : FunctionModular 𝕜 Y) (k : ℝ) : LuxemburgSpace ρ k ≃ ρ.space where
  toFun := toSub
  invFun := ofSub
  left_inv _ := by rfl
  right_inv _ := by rfl

/-- Definitional unfolding of `LuxemburgSpace.subEquiv`. -/
theorem subEquiv_def (ρ : FunctionModular 𝕜 Y) (k : ℝ) :
    subEquiv ρ k = ⟨toSub, ofSub, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

@[simp, grind =]
theorem subEquiv_apply (ρ : FunctionModular 𝕜 Y) (k : ℝ) (x : LuxemburgSpace ρ k) :
    subEquiv ρ k x = x.toSub := by rfl

@[simp, grind =]
theorem subEquiv_symm_apply (ρ : FunctionModular 𝕜 Y) (k : ℝ) (u : ρ.space) :
    (subEquiv ρ k).symm u = ofSub u := by rfl

/-- `LuxemburgSpace.toSub` is injective. -/
theorem toSub_injective : Function.Injective (toSub : LuxemburgSpace ρ k → ρ.space) :=
  (subEquiv ρ k).injective

/-- `LuxemburgSpace.ofSub` is injective. -/
theorem ofSub_injective : Function.Injective (ofSub : ρ.space → LuxemburgSpace ρ k) :=
  (subEquiv ρ k).symm.injective

/-- `LuxemburgSpace.val` is injective. -/
theorem val_injective : Function.Injective (val : LuxemburgSpace ρ k → Y) :=
  fun _ _ h ↦ ext_val h

@[simp, grind =]
theorem val_inj {x y : LuxemburgSpace ρ k} : x.val = y.val ↔ x = y :=
  val_injective.eq_iff

/-- `LuxemburgSpace.ofSub` is injective as an equivalence. -/
@[grind =]
theorem ofSub_inj {u v : ρ.space} : (ofSub u : LuxemburgSpace ρ k) = ofSub v ↔ u = v :=
  ofSub_injective.eq_iff

/-- `LuxemburgSpace ρ k` inherits `Nontrivial` from `ρ.space`. -/
instance instNontrivial [Nontrivial ρ.space] : Nontrivial (LuxemburgSpace ρ k) :=
  (subEquiv ρ k).nontrivial

/-- `LuxemburgSpace ρ k` inherits `Subsingleton` from `ρ.space`. -/
instance instSubsingleton [Subsingleton ρ.space] : Subsingleton (LuxemburgSpace ρ k) :=
  (subEquiv ρ k).subsingleton

/-- `LuxemburgSpace ρ k` inherits `DecidableEq` from `Y`. -/
instance instDecidableEq [DecidableEq Y] : DecidableEq (LuxemburgSpace ρ k) :=
  (subEquiv ρ k).decidableEq

/-- Zero element of `LuxemburgSpace ρ k`. -/
instance instZero : Zero (LuxemburgSpace ρ k) := ⟨⟨0⟩⟩

/-- Default element `0` of `LuxemburgSpace ρ k`. -/
instance instInhabited : Inhabited (LuxemburgSpace ρ k) := ⟨0⟩

/-- `LuxemburgSpace ρ k` is `Unique` whenever `ρ.space` is a subsingleton. -/
instance instUnique [Subsingleton ρ.space] : Unique (LuxemburgSpace ρ k) where
  default := 0
  uniq x := Subsingleton.elim x 0

/-- Addition on `LuxemburgSpace ρ k`. -/
instance instAdd : Add (LuxemburgSpace ρ k) := ⟨fun x y ↦ ⟨x.toSub + y.toSub⟩⟩

/-- Negation on `LuxemburgSpace ρ k`. -/
instance instNeg : Neg (LuxemburgSpace ρ k) := ⟨fun x ↦ ⟨-x.toSub⟩⟩

/-- Subtraction on `LuxemburgSpace ρ k`. -/
instance instSub : Sub (LuxemburgSpace ρ k) := ⟨fun x y ↦ ⟨x.toSub - y.toSub⟩⟩

/-- Scalar multiplication by `𝕜` on `LuxemburgSpace ρ k`. -/
instance instSMul : SMul 𝕜 (LuxemburgSpace ρ k) := ⟨fun c x ↦ ⟨c • x.toSub⟩⟩

/-- Additive commutative group structure on `LuxemburgSpace ρ k`. -/
instance instAddCommGroup : AddCommGroup (LuxemburgSpace ρ k) where
  nsmul n x := ⟨n • x.toSub⟩
  nsmul_zero x := by apply LuxemburgSpace.ext; exact AddMonoid.nsmul_zero x.toSub
  nsmul_succ n x := by apply LuxemburgSpace.ext; exact AddMonoid.nsmul_succ n x.toSub
  zsmul n x := ⟨n • x.toSub⟩
  zsmul_zero' x := by apply LuxemburgSpace.ext; exact SubNegMonoid.zsmul_zero' x.toSub
  zsmul_succ' n x := by apply LuxemburgSpace.ext; exact SubNegMonoid.zsmul_succ' n x.toSub
  zsmul_neg' n x := by apply LuxemburgSpace.ext; exact SubNegMonoid.zsmul_neg' n x.toSub
  add_assoc _ _ _ := by apply LuxemburgSpace.ext; exact add_assoc _ _ _
  zero_add _ := by apply LuxemburgSpace.ext; exact zero_add _
  add_zero _ := by apply LuxemburgSpace.ext; exact add_zero _
  add_comm _ _ := by apply LuxemburgSpace.ext; exact add_comm _ _
  neg_add_cancel _ := by apply LuxemburgSpace.ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by apply LuxemburgSpace.ext; exact sub_eq_add_neg _ _

/-- `𝕜`-module structure on `LuxemburgSpace ρ k`. -/
instance instModule : Module 𝕜 (LuxemburgSpace ρ k) where
  one_smul _ := by apply LuxemburgSpace.ext; exact one_smul _ _
  mul_smul _ _ _ := by apply LuxemburgSpace.ext; exact mul_smul _ _ _
  smul_zero _ := by apply LuxemburgSpace.ext; exact smul_zero _
  smul_add _ _ _ := by apply LuxemburgSpace.ext; exact smul_add _ _ _
  add_smul _ _ _ := by apply LuxemburgSpace.ext; exact add_smul _ _ _
  zero_smul _ := by apply LuxemburgSpace.ext; exact zero_smul _ _

@[simp, grind =] theorem zero_toSub : (0 : LuxemburgSpace ρ k).toSub = 0 := by rfl

@[simp, grind =] theorem add_toSub (x y : LuxemburgSpace ρ k) :
    (x + y).toSub = x.toSub + y.toSub := by rfl

@[simp, grind =] theorem neg_toSub (x : LuxemburgSpace ρ k) : (-x).toSub = -x.toSub := by rfl

@[simp, grind =] theorem sub_toSub (x y : LuxemburgSpace ρ k) :
    (x - y).toSub = x.toSub - y.toSub := by rfl

@[simp, grind =] theorem nsmul_toSub (n : ℕ) (x : LuxemburgSpace ρ k) :
    (n • x).toSub = n • x.toSub := by rfl

@[simp, grind =] theorem zsmul_toSub (n : ℤ) (x : LuxemburgSpace ρ k) :
    (n • x).toSub = n • x.toSub := by rfl

@[simp, grind =] theorem smul_toSub (c : 𝕜) (x : LuxemburgSpace ρ k) :
    (c • x).toSub = c • x.toSub := by rfl

@[simp, grind =] theorem zero_val : (0 : LuxemburgSpace ρ k).val = 0 := by rfl

@[simp, grind =] theorem add_val (x y : LuxemburgSpace ρ k) :
    (x + y).val = x.val + y.val := by rfl

@[simp, grind =] theorem neg_val (x : LuxemburgSpace ρ k) : (-x).val = -x.val := by rfl

@[simp, grind =] theorem sub_val (x y : LuxemburgSpace ρ k) :
    (x - y).val = x.val - y.val := by rfl

@[simp, grind =] theorem nsmul_val (n : ℕ) (x : LuxemburgSpace ρ k) :
    (n • x).val = n • x.val := by rfl

@[simp, grind =] theorem zsmul_val (n : ℤ) (x : LuxemburgSpace ρ k) :
    (n • x).val = n • x.val := by rfl

@[simp, grind =] theorem smul_val (c : 𝕜) (x : LuxemburgSpace ρ k) :
    (c • x).val = c • x.val := by rfl

@[simp, grind =] theorem ofSub_zero : (ofSub 0 : LuxemburgSpace ρ k) = 0 := by rfl

@[simp, grind =] theorem ofMem_zero (h0 : (0 : Y) ∈ ρ.space) :
    (ofMem 0 h0 : LuxemburgSpace ρ k) = 0 := by rfl

/-- Additive equivalence `LuxemburgSpace ρ k ≃+ ρ.space`. -/
def subAddEquiv (ρ : FunctionModular 𝕜 Y) (k : ℝ) : LuxemburgSpace ρ k ≃+ ρ.space where
  toFun := toSub
  invFun := ofSub
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl

/-- Definitional unfolding of `LuxemburgSpace.subAddEquiv`. -/
theorem subAddEquiv_def (ρ : FunctionModular 𝕜 Y) (k : ℝ) :
    (subAddEquiv ρ k).toEquiv = subEquiv ρ k := by rfl

@[simp, grind =]
theorem subAddEquiv_apply (ρ : FunctionModular 𝕜 Y) (k : ℝ) (x : LuxemburgSpace ρ k) :
    subAddEquiv ρ k x = x.toSub := by rfl

@[simp, grind =]
theorem subAddEquiv_symm_apply (ρ : FunctionModular 𝕜 Y) (k : ℝ) (u : ρ.space) :
    (subAddEquiv ρ k).symm u = ofSub u := by rfl

/-- `𝕜`-linear equivalence `LuxemburgSpace ρ k ≃ₗ[𝕜] ρ.space`. -/
def subLinearEquiv (ρ : FunctionModular 𝕜 Y) (k : ℝ) : LuxemburgSpace ρ k ≃ₗ[𝕜] ρ.space where
  toFun := toSub
  invFun := ofSub
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- Definitional unfolding of `LuxemburgSpace.subLinearEquiv`. -/
theorem subLinearEquiv_def (ρ : FunctionModular 𝕜 Y) (k : ℝ) :
    (subLinearEquiv ρ k).toAddEquiv = subAddEquiv ρ k := by rfl

@[simp, grind =]
theorem subLinearEquiv_apply (ρ : FunctionModular 𝕜 Y) (k : ℝ) (x : LuxemburgSpace ρ k) :
    subLinearEquiv ρ k x = x.toSub := by rfl

@[simp, grind =]
theorem subLinearEquiv_symm_apply (ρ : FunctionModular 𝕜 Y) (k : ℝ) (u : ρ.space) :
    (subLinearEquiv ρ k).symm u = ofSub u := by rfl

/-- `𝕜`-linear equivalence `LuxemburgSpace ρ k ≃ₗ[𝕜] Y` when `ρ` is convex and everywhere finite
(`ρ.space = ⊤`). -/
def topLinearEquiv (ρ : FunctionModular 𝕜 Y) (k : ℝ) [ρ.IsConvex] (hfin : ∀ u, ρ u ≠ ⊤) :
    LuxemburgSpace ρ k ≃ₗ[𝕜] Y where
  toFun := val
  invFun u := ofMem u (ρ.mem_space_of_ne_top (hfin u))
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- Definitional unfolding of `LuxemburgSpace.topLinearEquiv`. -/
theorem topLinearEquiv_def (ρ : FunctionModular 𝕜 Y) (k : ℝ) [ρ.IsConvex]
    (hfin : ∀ u, ρ u ≠ ⊤) :
    (topLinearEquiv ρ k hfin).toEquiv =
      ⟨val, fun u ↦ ofMem u (ρ.mem_space_of_ne_top (hfin u)),
        fun _ ↦ by rfl, fun _ ↦ by rfl⟩ := by
  rfl

@[simp, grind =]
theorem topLinearEquiv_apply (ρ : FunctionModular 𝕜 Y) (k : ℝ) [ρ.IsConvex]
    (hfin : ∀ u, ρ u ≠ ⊤) (x : LuxemburgSpace ρ k) :
    topLinearEquiv ρ k hfin x = x.val := by rfl

@[simp, grind =]
theorem topLinearEquiv_symm_apply (ρ : FunctionModular 𝕜 Y) (k : ℝ) [ρ.IsConvex]
    (hfin : ∀ u, ρ u ≠ ⊤) (u : Y) :
    (topLinearEquiv ρ k hfin).symm u = ofMem u (ρ.mem_space_of_ne_top (hfin u)) := by rfl

end EquivAndAlgebra

/-! ### Section 2: Luxemburg Norm, `NormedAddCommGroup`, and `NormedSpace` at `k = 1` -/

section NormedStructure

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
  {ρ : FunctionModular 𝕜 Y} {k : ℝ}

/-- The `k`-homogeneous Luxemburg `F`-gauge norm `‖x‖ = ρ.luxemburgFGauge k x.val` on
`LuxemburgSpace ρ k`. -/
noncomputable instance instNorm : Norm (LuxemburgSpace ρ k) where
  norm x := ρ.luxemburgFGauge k x.val

/-- Definitional unfolding of the norm on `LuxemburgSpace ρ k`. -/
theorem norm_def (x : LuxemburgSpace ρ k) : ‖x‖ = ρ.luxemburgFGauge k x.val := by rfl

@[simp, grind =]
theorem norm_eq_luxemburgFGauge (x : LuxemburgSpace ρ k) :
    ‖x‖ = ρ.luxemburgFGauge k x.val := by rfl

/-- Norm of `LuxemburgSpace.ofSub u` equals `ρ.luxemburgFGauge k u.1`. -/
theorem norm_ofSub (u : ρ.space) :
    ‖(ofSub u : LuxemburgSpace ρ k)‖ = ρ.luxemburgFGauge k u.val := by rfl

/-- Norm of `LuxemburgSpace.ofMem u hu` equals `ρ.luxemburgFGauge k u`. -/
theorem norm_ofMem (u : Y) (hu : u ∈ ρ.space) :
    ‖(ofMem u hu : LuxemburgSpace ρ k)‖ = ρ.luxemburgFGauge k u := by rfl

/-- Power formula `‖x‖ = (ρ.luxemburgNorm x.val) ^ k` for `0 < k`. -/
theorem norm_eq_luxemburgNorm_rpow (hk : 0 < k) (x : LuxemburgSpace ρ k) :
    ‖x‖ = (ρ.luxemburgNorm x.val) ^ k :=
  ρ.luxemburgFGauge_eq_luxemburgNorm_rpow hk x.val

/-- At `k = 1`, `‖x‖ = ρ.luxemburgNorm x.val`. -/
theorem norm_one_eq_luxemburgNorm (x : LuxemburgSpace ρ 1) :
    ‖x‖ = ρ.luxemburgNorm x.val :=
  ρ.luxemburgFGauge_one x.val

/-- `NormedAddCommGroup` structure on `LuxemburgSpace ρ k` for a convex modular `ρ` and exponent
`0 < k ≤ 1`, with `‖x‖ = ρ.luxemburgFGauge k x.val` and
`dist x y = ρ.luxemburgFGauge k (x.val - y.val)`. -/
noncomputable instance instNormedAddCommGroup [ρ.IsConvex] [IsConcaveExponent k] :
    NormedAddCommGroup (LuxemburgSpace ρ k) where
  toAddCommGroup := inferInstance
  toNorm := inferInstance
  dist x y := ρ.luxemburgFGauge k (x.val - y.val)
  dist_self x := by
    rw [sub_self, ρ.luxemburgFGauge_zero IsConcaveExponent.pos]
  dist_comm x y := by
    rw [← neg_sub y.val x.val, ρ.luxemburgFGauge_neg IsConcaveExponent.pos]
  dist_triangle x y z := by
    rw [show x.val - z.val = (x.val - y.val) + (y.val - z.val) by abel]
    exact ρ.luxemburgFGauge_add_le IsConcaveExponent.pos IsConcaveExponent.le_one
      (ρ.space.sub_mem x.mem_space y.mem_space) (ρ.space.sub_mem y.mem_space z.mem_space)
  eq_of_dist_eq_zero {x y} h := by
    exact ext_val (sub_eq_zero.1 ((ρ.luxemburgFGauge_eq_zero_iff IsConcaveExponent.pos
      (ρ.space.sub_mem x.mem_space y.mem_space)).1 h))
  dist_eq x y := by
    rw [norm_def, add_val, neg_val, neg_add_eq_sub, ← neg_sub x.val y.val,
      ρ.luxemburgFGauge_neg IsConcaveExponent.pos]

/-- Definitional unfolding of the distance on `LuxemburgSpace ρ k`. -/
theorem dist_def [ρ.IsConvex] [IsConcaveExponent k] (x y : LuxemburgSpace ρ k) :
    dist x y = ρ.luxemburgFGauge k (x.val - y.val) := by rfl

@[simp, grind =]
theorem dist_eq_luxemburgFGauge [ρ.IsConvex] [IsConcaveExponent k]
    (x y : LuxemburgSpace ρ k) :
    dist x y = ρ.luxemburgFGauge k (x.val - y.val) := by rfl

/-- For `k = 1` and a convex modular `ρ`, `LuxemburgSpace ρ 1` is a Mathlib `NormedSpace`
over `𝕜`. -/
noncomputable instance instNormedSpaceOne [ρ.IsConvex] :
    NormedSpace 𝕜 (LuxemburgSpace ρ 1) where
  toModule := inferInstance
  norm_smul_le c x := by
    rw [norm_def, norm_def, smul_val, ρ.luxemburgFGauge_one, ρ.luxemburgFGauge_one,
      ρ.luxemburgNorm_smul]

end NormedStructure

end LuxemburgSpace

/-! ### Section 3: Homogeneous `F`-Norm, Non-Normability, Convergence, and Completeness -/

section FNormAndCompleteness

variable {𝕜 Y : Type*} [RCLike 𝕜] [AddCommGroup Y] [Module 𝕜 Y]
  {ρ : FunctionModular 𝕜 Y} {k : ℝ}

/-- For `0 < k ≤ 1` and a convex modular `ρ`, `LuxemburgSpace ρ k` carries a `k`-homogeneous
`F`-norm over `𝕜`. -/
theorem isBetaHomogeneousFNorm_luxemburgSpace [ρ.IsConvex] [IsConcaveExponent k] :
    ModularSpace.IsBetaHomogeneousFNorm 𝕜 (LuxemburgSpace ρ k) k := by
  have hk0 : 0 < k := IsConcaveExponent.pos
  rw [ModularSpace.isBetaHomogeneousFNorm_iff]
  refine ⟨hk0, fun α x ↦ ?_⟩
  rw [LuxemburgSpace.norm_def, LuxemburgSpace.norm_def, LuxemburgSpace.smul_val,
    ρ.luxemburgFGauge_smul hk0]

/-- For `0 < k ≤ 1` and a convex modular `ρ`, `LuxemburgSpace ρ k` satisfies
`ModularSpace.IsFNorm` over `𝕜`. -/
theorem isFNorm_luxemburgSpace [ρ.IsConvex] [IsConcaveExponent k] :
    ModularSpace.IsFNorm 𝕜 (LuxemburgSpace ρ k) :=
  isBetaHomogeneousFNorm_luxemburgSpace.isFNorm

/-- Negative witness: for `0 < k < 1` and a convex modular `ρ` with nontrivial `ρ.space`,
`LuxemburgSpace ρ k` admits no `NormedSpace 𝕜` structure compatible with its
`NormedAddCommGroup` metric. -/
theorem not_normedSpace_luxemburgSpace [ρ.IsConvex] [Nontrivial ρ.space]
    [IsConcaveExponent k] (hk : k < 1) :
    ¬ ∃ (_ : NormedSpace 𝕜 (LuxemburgSpace ρ k)), True := by
  rintro ⟨hns, _⟩
  have hk0 : 0 < k := IsConcaveExponent.pos
  obtain ⟨u, hu⟩ := exists_ne (0 : ρ.space)
  have hu_pos : 0 < ρ.luxemburgNorm u.val :=
    (ρ.luxemburgNorm_pos_iff u.property).2 (Submodule.coe_eq_zero.not.2 hu)
  let x : LuxemburgSpace ρ k := LuxemburgSpace.ofSub u
  set y : LuxemburgSpace ρ k := @HSMul.hSMul 𝕜 (LuxemburgSpace ρ k) (LuxemburgSpace ρ k)
    (@instHSMul _ _ hns.toModule.toSMul) (1 / 2 : 𝕜) x with hy_def
  have hsum : y + y = x := by
    have hadd := hns.toModule.add_smul (1 / 2 : 𝕜) (1 / 2 : 𝕜) x
    rw [add_halves, hns.toModule.one_smul] at hadd; exact hadd.symm
  have hval_sum : (2 : 𝕜) • y.val = u.val := by
    rw [show (2 : 𝕜) • y.val = y.val + y.val by rw [← one_add_one_eq_two, add_smul, one_smul],
      ← LuxemburgSpace.add_val, hsum, LuxemburgSpace.val_ofSub]
  have hnorm_y_val : ρ.luxemburgNorm y.val = ρ.luxemburgNorm u.val / 2 := by
    have hnorm := congrArg ρ.luxemburgNorm hval_sum
    rw [ρ.luxemburgNorm_smul, show ‖(2 : 𝕜)‖ = (2 : ℝ) by norm_num] at hnorm; linarith
  have hle : ‖y‖ ≤ ‖(1 / 2 : 𝕜)‖ * ‖x‖ := by
    rw [hy_def]
    exact @NormedSpace.norm_smul_le 𝕜 (LuxemburgSpace ρ k) _ _ hns (1 / 2 : 𝕜) x
  clear_value y
  rw [LuxemburgSpace.norm_def, LuxemburgSpace.norm_def,
    ρ.luxemburgFGauge_eq_luxemburgNorm_rpow hk0, ρ.luxemburgFGauge_eq_luxemburgNorm_rpow hk0,
    hnorm_y_val, LuxemburgSpace.val_ofSub, div_eq_mul_inv, mul_comm (ρ.luxemburgNorm u.val),
    Real.mul_rpow (by norm_num) hu_pos.le, show ‖(1 / 2 : 𝕜)‖ = (2 : ℝ)⁻¹ by norm_num] at hle
  have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hu_pos k)).1 hle
  have h2 : (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (-1 : ℝ) := by
    simpa only [← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      neg_one_mul] using hpow
  exact not_le_of_gt hk (by linarith [(Real.rpow_le_rpow_left_iff one_lt_two).1 h2])

private lemma exists_pos_lt_one_ofReal_lt {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ENNReal.ofReal η < ε := by
  rcases eq_or_ne ε ⊤ with rfl | htop
  · exact ⟨1 / 2, by norm_num, by norm_num, ENNReal.ofReal_lt_top⟩
  · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    refine ⟨min (1 / 2) (ε.toReal / 2), lt_min (by norm_num) (half_pos hpos),
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    have hlt : min (1 / 2) (ε.toReal / 2) < ε.toReal :=
      (min_le_right _ _).trans_lt (half_lt_self hpos)
    simpa only [ENNReal.ofReal_toReal htop] using (ENNReal.ofReal_lt_ofReal_iff hpos).2 hlt

/-- Metric convergence in `LuxemburgSpace ρ k` (`0 < k ≤ 1`) holds if and only if every
positively scaled family `r • (x i).val` (`r > 0`) `ρ`-converges to `r • a.val`. -/
theorem tendsto_luxemburgSpace_iff [ρ.IsConvex] [IsConcaveExponent k]
    {ι : Type*} {x : ι → LuxemburgSpace ρ k} {l : Filter ι} {a : LuxemburgSpace ρ k} :
    Filter.Tendsto x l (𝓝 a) ↔
      ∀ r : ℝ, 0 < r → ρ.Tendsto (fun i ↦ (RCLike.ofReal r : 𝕜) • (x i).val) l
        ((RCLike.ofReal r : 𝕜) • a.val) := by
  have hk0 : 0 < k := IsConcaveExponent.pos
  rw [tendsto_iff_dist_tendsto_zero]
  refine ⟨fun hx r hr ↦ ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_,
    fun hr ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  · obtain ⟨η, hη0, hη1, hηε⟩ := exists_pos_lt_one_ofReal_lt hε
    have hδ : 0 < (η / r) ^ k := Real.rpow_pos_of_pos (div_pos hη0 hr) k
    filter_upwards [hx.eventually (gt_mem_nhds hδ)] with i hi
    rw [LuxemburgSpace.dist_def, ρ.luxemburgFGauge_eq_luxemburgNorm_rpow hk0] at hi
    have hlt_div : ρ.luxemburgNorm ((x i).val - a.val) < η / r :=
      (Real.rpow_lt_rpow_iff (ρ.luxemburgNorm_nonneg _) (div_pos hη0 hr).le hk0).1 hi
    have hlt_scaled : ρ.luxemburgNorm ((RCLike.ofReal r : 𝕜) • ((x i).val - a.val)) < η := by
      rw [ρ.luxemburgNorm_smul, RCLike.norm_ofReal, abs_of_pos hr]
      exact (lt_div_iff₀' hr).1 hlt_div
    have hmem : (RCLike.ofReal r : 𝕜) • ((x i).val - a.val) ∈ ρ.space :=
      ρ.space.smul_mem _ (ρ.space.sub_mem (x i).mem_space a.mem_space)
    rw [← smul_sub]
    exact (ρ.modular_le_luxemburgNorm_of_lt_one hmem (hlt_scaled.trans hη1)).trans
      ((ENNReal.ofReal_le_ofReal hlt_scaled.le).trans hηε.le)
  · set κ : ℝ := (ε / 2) ^ k⁻¹
    have hκ0 : 0 < κ := Real.rpow_pos_of_pos (half_pos hε) k⁻¹
    have hκ_pow : κ ^ k = ε / 2 := by
      rw [← Real.rpow_mul (half_pos hε).le, inv_mul_cancel₀ hk0.ne', Real.rpow_one]
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 (hr κ⁻¹ (inv_pos.2 hκ0))) 1 one_pos] with i hi
    rw [← smul_sub] at hi
    have hnorm_le : ρ.luxemburgNorm ((x i).val - a.val) ≤ κ :=
      ρ.luxemburgNorm_le_of_le_one hκ0 hi
    have hdist_le : dist (x i) a ≤ ε / 2 := by
      rw [LuxemburgSpace.dist_def, ρ.luxemburgFGauge_eq_luxemburgNorm_rpow hk0, ← hκ_pow]
      exact Real.rpow_le_rpow (ρ.luxemburgNorm_nonneg _) hnorm_le hk0.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact hdist_le.trans_lt (half_lt_self hε)

/-- Metric convergence in `LuxemburgSpace ρ k` (`0 < k ≤ 1`) implies modular `ρ`-convergence of
the underlying vectors. -/
theorem tendsto_modular_of_tendsto_luxemburgSpace [ρ.IsConvex] [IsConcaveExponent k]
    {ι : Type*} {x : ι → LuxemburgSpace ρ k} {l : Filter ι} {a : LuxemburgSpace ρ k}
    (hx : Filter.Tendsto x l (𝓝 a)) :
    ρ.Tendsto (fun i ↦ (x i).val) l a.val := by
  simpa using tendsto_luxemburgSpace_iff.1 hx 1 one_pos

/-- A sequence `x : ℕ → LuxemburgSpace ρ k` (`0 < k ≤ 1`) is metric-Cauchy if and only if every
positively scaled sequence `r • (x n).val` (`r > 0`) is `ρ`-Cauchy. -/
theorem cauchySeq_luxemburgSpace_iff [ρ.IsConvex] [IsConcaveExponent k]
    {x : ℕ → LuxemburgSpace ρ k} :
    CauchySeq x ↔
      ∀ r : ℝ, 0 < r → ρ.IsCauchySeq (fun n ↦ (RCLike.ofReal r : 𝕜) • (x n).val) := by
  have hdist : CauchySeq x ↔
      Filter.Tendsto (fun p : ℕ × ℕ ↦ x p.1 - x p.2) Filter.atTop (𝓝 0) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0,
      tendsto_zero_iff_norm_tendsto_zero (f := fun p : ℕ × ℕ ↦ x p.1 - x p.2)]
    exact Filter.tendsto_congr fun p ↦ dist_eq_norm (x p.1) (x p.2)
  rw [hdist, tendsto_luxemburgSpace_iff]
  exact forall₂_congr fun r _ ↦ by
    simp only [ρ.tendsto_iff, ρ.isCauchySeq_def, LuxemburgSpace.sub_val,
      LuxemburgSpace.zero_val, smul_sub, smul_zero, sub_zero]

/-- Every metric-Cauchy sequence in `LuxemburgSpace ρ k` (`0 < k ≤ 1`) is `ρ`-Cauchy in
`ρ.space`. -/
theorem isCauchySeq_modular_of_cauchySeq_luxemburgSpace [ρ.IsConvex] [IsConcaveExponent k]
    {x : ℕ → LuxemburgSpace ρ k} (hx : CauchySeq x) :
    ρ.IsCauchySeq (fun n ↦ (x n).val) := by
  simpa using cauchySeq_luxemburgSpace_iff.1 hx 1 one_pos

/-- Under `ρ.HasDelta2 τ`, metric convergence in `LuxemburgSpace ρ k` (`0 < k ≤ 1`) is equivalent
to modular `ρ`-convergence. -/
theorem HasDelta2.tendsto_luxemburgSpace_iff {τ : ℝ} [ρ.IsConvex] [IsConcaveExponent k]
    (hΔ : ρ.HasDelta2 τ) {ι : Type*} {x : ι → LuxemburgSpace ρ k} {l : Filter ι}
    {a : LuxemburgSpace ρ k} :
    Filter.Tendsto x l (𝓝 a) ↔ ρ.Tendsto (fun i ↦ (x i).val) l a.val := by
  refine ⟨tendsto_modular_of_tendsto_luxemburgSpace, fun h ↦
    FunctionModular.tendsto_luxemburgSpace_iff.2 fun r hr ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hr2n : r ≤ (2 : ℝ) ^ n :=
    hn.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
  have hmul :
      Filter.Tendsto (fun i ↦ (ENNReal.ofReal τ) ^ n * ρ ((x i).val - a.val)) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h
      (Or.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  rw [ρ.tendsto_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ bot_le)
    fun i ↦ ?_
  rw [← smul_sub]
  calc
    ρ ((RCLike.ofReal r : 𝕜) • ((x i).val - a.val))
        ≤ ρ ((RCLike.ofReal ((2 : ℝ) ^ n) : 𝕜) • ((x i).val - a.val)) :=
      ρ.mono_smul hr.le hr2n _
    _ = ρ (((2 : 𝕜) ^ n) • ((x i).val - a.val)) := by simp [map_pow, map_ofNat]
    _ ≤ (ENNReal.ofReal τ) ^ n * ρ ((x i).val - a.val) :=
      hasDelta2_pow_two_smul_le hΔ n (ρ.space.sub_mem (x i).mem_space a.mem_space)

/-- Under `ρ.HasDelta2 τ`, metric Cauchy sequences in `LuxemburgSpace ρ k` (`0 < k ≤ 1`) coincide
with modular `ρ`-Cauchy sequences. -/
theorem HasDelta2.cauchySeq_luxemburgSpace_iff {τ : ℝ} [ρ.IsConvex] [IsConcaveExponent k]
    (hΔ : ρ.HasDelta2 τ) {x : ℕ → LuxemburgSpace ρ k} :
    CauchySeq x ↔ ρ.IsCauchySeq (fun n ↦ (x n).val) := by
  have hdist : CauchySeq x ↔
      Filter.Tendsto (fun p : ℕ × ℕ ↦ x p.1 - x p.2) Filter.atTop (𝓝 0) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0,
      tendsto_zero_iff_norm_tendsto_zero (f := fun p : ℕ × ℕ ↦ x p.1 - x p.2)]
    exact Filter.tendsto_congr fun p ↦ dist_eq_norm (x p.1) (x p.2)
  rw [hdist, hΔ.tendsto_luxemburgSpace_iff]
  simp only [ρ.tendsto_iff, ρ.isCauchySeq_def, LuxemburgSpace.sub_val, LuxemburgSpace.zero_val,
    sub_zero]

/-- Completeness of `LuxemburgSpace ρ k` (`0 < k ≤ 1`) whenever the convex modular `ρ` is a
complete modular space (`ρ.IsCompleteSpace`), without assuming `HasDelta2` or
`HasFatouProperty`. -/
theorem completeSpace_luxemburgSpace [ρ.IsConvex] [IsConcaveExponent k]
    (hcomp : ρ.IsCompleteSpace) : CompleteSpace (LuxemburgSpace ρ k) := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  have hcauchy := cauchySeq_luxemburgSpace_iff.1 hx
  obtain ⟨l, hl_mem, hl⟩ := hcomp (fun n ↦ (x n).val) (fun n ↦ (x n).mem_space)
    (isCauchySeq_modular_of_cauchySeq_luxemburgSpace hx)
  refine ⟨LuxemburgSpace.ofMem l hl_mem, tendsto_luxemburgSpace_iff.2 fun r hr ↦ ?_⟩
  rw [LuxemburgSpace.val_ofMem]
  rcases le_or_gt r 1 with hr1 | hr1
  · have hnorm : ‖(RCLike.ofReal r : 𝕜)‖ ≤ 1 := by
      rw [RCLike.norm_ofReal, abs_of_pos hr]; exact hr1
    exact ρ.tendsto_smul_of_norm_le_one hnorm hl
  · obtain ⟨w, _, hw⟩ := hcomp (fun n ↦ (RCLike.ofReal r : 𝕜) • (x n).val)
      (fun n ↦ ρ.space.smul_mem _ (x n).mem_space) (hcauchy r hr)
    have hrinv : ‖(RCLike.ofReal r⁻¹ : 𝕜)‖ ≤ 1 := by
      rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hr)]
      exact inv_le_one_of_one_le₀ hr1.le
    have hscaled : ρ.Tendsto (fun n ↦ (x n).val) Filter.atTop ((RCLike.ofReal r⁻¹ : 𝕜) • w) := by
      simpa only [smul_smul, ← map_mul, inv_mul_cancel₀ hr.ne', map_one, one_smul] using
        ρ.tendsto_smul_of_norm_le_one hrinv hw
    have hlw : l = (RCLike.ofReal r⁻¹ : 𝕜) • w := ρ.tendsto_unique hl hscaled
    have hrl : (RCLike.ofReal r : 𝕜) • l = w := by
      rw [hlw, smul_smul, ← map_mul, mul_inv_cancel₀ hr.ne', map_one, one_smul]
    rwa [hrl]

end FNormAndCompleteness

/-! ### Section 4: Concrete Sequence-Space Witnesses Without `Δ_2` -/

section ConcreteWitnesses

/-- Scoped nontriviality instance for `expOrliczSeqModular.space`. -/
scoped instance instNontrivialSpaceExpOrlicz : Nontrivial expOrliczSeqModular.space := by
  refine ⟨0, ⟨Pi.single 0 (1 : ℝ), expOrliczSeqModular.mem_space_of_ne_top ?_⟩, ?_⟩
  · rw [expOrliczSeqModular_apply, tsum_eq_single 0]
    · exact ENNReal.ofReal_ne_top
    · intro n hn
      simp [Pi.single_eq_of_ne hn]
  · intro h
    have h0 := congr_fun (congrArg Subtype.val h.symm) 0
    simp at h0

/-- Scoped nontriviality instance for `nakanoVarSeqModular.space`. -/
scoped instance instNontrivialSpaceNakanoVar : Nontrivial nakanoVarSeqModular.space := by
  refine ⟨0, ⟨fun _ : ℕ ↦ (1 : ℝ), const_one_mem_space_nakanoVarSeqModular⟩, ?_⟩
  intro h
  have h0 := congr_fun (congrArg Subtype.val h.symm) 0
  simp at h0

/-- `expOrliczSeqModular.LuxemburgSpace k` (`0 < k ≤ 1`) is a complete metric space, even though
`expOrliczSeqModular` fails `HasDelta2`. -/
theorem completeSpace_luxemburgSpace_expOrlicz (k : ℝ) [IsConcaveExponent k] :
    CompleteSpace (expOrliczSeqModular.LuxemburgSpace k) :=
  completeSpace_luxemburgSpace isCompleteSpace_expOrliczSeqModular

/-- `nakanoVarSeqModular.LuxemburgSpace k` (`0 < k ≤ 1`) is a complete metric space, even though
`nakanoVarSeqModular` takes value `⊤` and fails `HasDeltaK` for every `k > 1`. -/
theorem completeSpace_luxemburgSpace_nakanoVar (k : ℝ) [IsConcaveExponent k] :
    CompleteSpace (nakanoVarSeqModular.LuxemburgSpace k) :=
  completeSpace_luxemburgSpace isCompleteSpace_nakanoVarSeqModular

/-- `expOrliczSeqModular.LuxemburgSpace k` is nontrivial for every `k : ℝ`. -/
theorem nontrivial_luxemburgSpace_expOrlicz (k : ℝ) :
    Nontrivial (expOrliczSeqModular.LuxemburgSpace k) :=
  inferInstance

/-- `nakanoVarSeqModular.LuxemburgSpace k` is nontrivial for every `k : ℝ`. -/
theorem nontrivial_luxemburgSpace_nakanoVar (k : ℝ) :
    Nontrivial (nakanoVarSeqModular.LuxemburgSpace k) :=
  inferInstance

/-- At `k = 1 / 2`, `nakanoVarSeqModular.LuxemburgSpace (1 / 2)` carries a `(1 / 2)`-homogeneous
`F`-norm over `ℝ`. -/
theorem isBetaHomogeneousFNorm_luxemburgSpace_nakanoVar_half :
    ModularSpace.IsBetaHomogeneousFNorm ℝ (nakanoVarSeqModular.LuxemburgSpace (1 / 2)) (1 / 2) :=
  isBetaHomogeneousFNorm_luxemburgSpace

/-- At `k = 1 / 2`, `expOrliczSeqModular.LuxemburgSpace (1 / 2)` admits no compatible
`NormedSpace ℝ` structure. -/
theorem not_normedSpace_luxemburgSpace_expOrlicz_half :
    ¬ ∃ (_ : NormedSpace ℝ (expOrliczSeqModular.LuxemburgSpace (1 / 2))), True :=
  not_normedSpace_luxemburgSpace (by norm_num)

/-- At `k = 1 / 2`, `nakanoVarSeqModular.LuxemburgSpace (1 / 2)` admits no compatible
`NormedSpace ℝ` structure. -/
theorem not_normedSpace_luxemburgSpace_nakanoVar_half :
    ¬ ∃ (_ : NormedSpace ℝ (nakanoVarSeqModular.LuxemburgSpace (1 / 2))), True :=
  not_normedSpace_luxemburgSpace (by norm_num)

/-- Separation of modular convergence from Luxemburg-norm convergence without `Δ_2`: the sequence
`Pi.single n (3 / 4 : ℝ)` `nakanoVarSeqModular`-converges to `0` yet fails to converge to `0` in
`nakanoVarSeqModular.LuxemburgSpace k` for every `0 < k ≤ 1`. -/
theorem not_tendsto_luxemburgSpace_single_three_fourths_nakanoVar (k : ℝ)
    [IsConcaveExponent k] :
    ¬ Filter.Tendsto (fun n : ℕ ↦
        (LuxemburgSpace.ofMem (Pi.single n (3 / 4 : ℝ))
          (single_three_fourths_mem_space_nakanoVarSeqModular n) :
          nakanoVarSeqModular.LuxemburgSpace k))
      Filter.atTop (𝓝 0) := by
  intro h
  have h2 := tendsto_luxemburgSpace_iff.1 h 2 two_pos
  simp only [LuxemburgSpace.val_ofMem, LuxemburgSpace.zero_val, RCLike.ofReal_real_eq_id, id_eq,
    smul_zero] at h2
  exact not_tendsto_two_smul_single_three_fourths_nakanoVarSeqModular h2

end ConcreteWitnesses

end FunctionModular
