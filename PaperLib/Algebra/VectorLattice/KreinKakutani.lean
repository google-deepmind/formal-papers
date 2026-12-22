module

public import PaperLib.Algebra.VectorLattice.RieszDecomposition
public import PaperLib.Algebra.VectorLattice.Archimedean
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice

import PaperLib.Topology.Compactification.GleasonCover.RieszSpectrum
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# The Krein–Kakutani Representation Theorem and Riesz Homomorphisms on `C(X, ℝ)`

This module proves the classical **Krein–Kakutani Representation Theorem** for Archimedean real
vector lattices with a strong order unit, together with the characterization of real-valued and
unital continuous-function-valued Riesz homomorphisms out of `C(X, ℝ)`:

1. **Order-unit norm**: `VectorLattice.orderUnitNorm hu : E → ℝ` defined as
   $\|x\|_u = \inf \{r \ge 0 \mid |x| \le r \cdot u\}$, with attainment of the bound
   $|x| \le \|x\|_u \cdot u$ in Archimedean spaces, definiteness, homogeneity, subadditivity,
   lattice-norm monotonicity, and $\|u\|_u = 1$ for $u \ne 0$.
2. **Normalized real Riesz spectrum**: `VectorLattice.OrderUnitSpectrum hu`, the space of real
   Riesz homomorphisms $\varphi : E \to \mathbb{R}$ normalized by $\varphi(u) = 1$, equipped with
   the weak$^*$ topology of pointwise convergence, shown to be compact Hausdorff.
3. **Norm attainment and point separation**: `VectorLattice.exists_orderUnitSpectrum_ge_of_lt`
   constructs normalized real Riesz characters separating elements from $0$ and attaining the
   order-unit norm via maximal $\ell$-ideals and real characters from
   `PaperLib.Algebra.Order.ArchimedeanLatticeGroup`.
4. **Krein–Kakutani Representation Theorem**: `VectorLattice.kreinKakutaniMap hu` is a unital,
   norm-preserving, injective, order-embedding `RieszHom ℝ E C(OrderUnitSpectrum hu, ℝ)` with
   uniformly dense range (`VectorLattice.denseRange_kreinKakutaniMap`).
5. **Riesz homomorphisms out of `C(X, ℝ)`**: characterization of every `RieszHom ℝ C(X, ℝ) ℝ`
   as either `0` or a positive scalar multiple of point evaluation, automatic uniform continuity
   and norm bound `‖T f‖ ≤ ‖T 1‖ * ‖f‖` for arbitrary `RieszHom ℝ C(X, ℝ) C(Z, ℝ)`, and unique
   continuous pullback factorization for unital `RieszHom ℝ C(X, ℝ) C(Z, ℝ)`.
6. **Nontrivial witnesses**: concrete realization on `ℝ × ℝ` with strong order unit `(1, 1)`,
   computing the order-unit norm as `max |p.1| |p.2|` and classifying the two-point spectrum.

## Main declarations

- `RieszHom.instZero`, `RieszHom.zero_apply`, `RieszHom.toLinearMap_zero`
- `VectorLattice.orderUnitNorm`, `VectorLattice.orderUnitNorm_nonneg`,
  `VectorLattice.abs_le_orderUnitNorm_smul`, `VectorLattice.orderUnitNorm_le_iff`,
  `VectorLattice.orderUnitNorm_eq_zero_iff`, `VectorLattice.orderUnitNorm_abs`,
  `VectorLattice.orderUnitNorm_smul`, `VectorLattice.orderUnitNorm_add_le`,
  `VectorLattice.orderUnitNorm_mono_of_abs_le`, `VectorLattice.orderUnitNorm_unit_of_ne_zero`
- `VectorLattice.OrderUnitSpectrum`, `VectorLattice.OrderUnitSpectrum.instTopologicalSpace`,
  `VectorLattice.OrderUnitSpectrum.instT2Space`,
  `VectorLattice.OrderUnitSpectrum.instCompactSpace`,
  `VectorLattice.OrderUnitSpectrum.abs_apply_le_orderUnitNorm`
- `VectorLattice.exists_orderUnitSpectrum_ge_of_lt`,
  `VectorLattice.nonempty_orderUnitSpectrum`,
  `VectorLattice.exists_orderUnitSpectrum_eq_orderUnitNorm`
- `VectorLattice.kreinKakutaniMap`, `VectorLattice.kreinKakutaniMap_unit`,
  `VectorLattice.norm_kreinKakutaniMap`, `VectorLattice.kreinKakutaniMap_injective`,
  `VectorLattice.kreinKakutaniMap_le_iff`, `VectorLattice.denseRange_kreinKakutaniMap`
- `VectorLattice.rieszHom_continuousMap_real_eq_zero_or_exists_smul_eval`,
  `VectorLattice.exists_smul_eval_of_rieszHom_continuousMap_real`,
  `VectorLattice.norm_rieszHom_continuousMap_le`,
  `VectorLattice.continuous_of_rieszHom_continuousMap`,
  `VectorLattice.existsUnique_continuous_comp_of_unital_rieszHom`
- `VectorLattice.isStrongOrderUnit_one_one_realProd`,
  `VectorLattice.orderUnitNorm_one_one_realProd`,
  `VectorLattice.fstOrderUnitSpectrum`, `VectorLattice.sndOrderUnitSpectrum`,
  `VectorLattice.fstOrderUnitSpectrum_ne_sndOrderUnitSpectrum`,
  `VectorLattice.orderUnitSpectrum_realProd_eq_fst_or_snd`

## References

* Anthony W. Wickstead, *Tensor Products of Archimedean Riesz Spaces: a Representational
  Approach*, arXiv:2402.04934 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace RieszHom

section Zero

variable {R E F : Type*} [Semiring R] [AddCommMonoid E] [Lattice E] [Module R E]
  [AddCommMonoid F] [Lattice F] [Module R F]

/-- Zero bundled Riesz homomorphism `x ↦ 0`. -/
instance instZero : Zero (PaperLib.RieszHom R E F) where
  zero := ⟨0, PaperLib.LinearMap.isRieszHom_zero⟩

/-- Evaluating `(0 : PaperLib.RieszHom R E F)` at `x` gives `0`. -/
@[simp, grind =] lemma zero_apply (x : E) : (0 : PaperLib.RieszHom R E F) x = 0 := rfl

/-- The underlying linear map of `(0 : PaperLib.RieszHom R E F)` is `0`. -/
@[simp, grind =] lemma toLinearMap_zero :
    (0 : PaperLib.RieszHom R E F).toLinearMap = 0 := rfl

end Zero

end RieszHom

namespace VectorLattice

/-! ### Section 1: The Order-Unit Norm -/

section OrderUnitNorm

section Basic

variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- The **order-unit norm** associated to a strong order unit `u` of a real vector lattice `E`,
defined by $\|x\|_u = \inf \{r \ge 0 \mid |x| \le r \cdot u\}$. -/
noncomputable def orderUnitNorm {u : E} (_hu : Order.IsStrongOrderUnit u) (x : E) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ |x| ≤ r • u}

/-- Definitional unfolding of `VectorLattice.orderUnitNorm`. -/
lemma orderUnitNorm_def {u : E} (hu : Order.IsStrongOrderUnit u) (x : E) :
    orderUnitNorm hu x = sInf {r : ℝ | 0 ≤ r ∧ |x| ≤ r • u} := rfl

private lemma orderUnitNormSet_nonempty {u : E} (hu : Order.IsStrongOrderUnit u) (x : E) :
    {r : ℝ | 0 ≤ r ∧ |x| ≤ r • u}.Nonempty := by
  obtain ⟨n, hn⟩ := hu.2 x
  refine ⟨(n : ℝ), Nat.cast_nonneg n, ?_⟩
  rwa [Nat.cast_smul_eq_nsmul]

private lemma orderUnitNormSet_bddBelow {u : E} (x : E) :
    BddBelow {r : ℝ | 0 ≤ r ∧ |x| ≤ r • u} :=
  ⟨0, fun _ hr ↦ hr.1⟩

/-- The order-unit norm is always nonnegative. -/
theorem orderUnitNorm_nonneg {u : E} (hu : Order.IsStrongOrderUnit u) (x : E) :
    0 ≤ orderUnitNorm hu x :=
  Real.sInf_nonneg fun _ hr ↦ hr.1

/-- If `0 ≤ r` and `|x| ≤ r • u`, then `orderUnitNorm hu x ≤ r`. -/
theorem orderUnitNorm_le_of_abs_le {u : E} (hu : Order.IsStrongOrderUnit u) {x : E} {r : ℝ}
    (hr : 0 ≤ r) (hx : |x| ≤ r • u) : orderUnitNorm hu x ≤ r :=
  csInf_le (orderUnitNormSet_bddBelow (u := u) x) ⟨hr, hx⟩

/-- The order-unit norm is even: `orderUnitNorm hu (-x) = orderUnitNorm hu x`. -/
@[simp, grind =]
theorem orderUnitNorm_neg {u : E} (hu : Order.IsStrongOrderUnit u) (x : E) :
    orderUnitNorm hu (-x) = orderUnitNorm hu x := by
  simp only [orderUnitNorm_def, abs_neg]

/-- Monotonicity of the order-unit norm under `|x| ≤ |y|`. -/
theorem orderUnitNorm_mono_of_abs_le {u : E} (hu : Order.IsStrongOrderUnit u) {x y : E}
    (hxy : |x| ≤ |y|) : orderUnitNorm hu x ≤ orderUnitNorm hu y :=
  csInf_le_csInf (orderUnitNormSet_bddBelow (u := u) x) (orderUnitNormSet_nonempty hu y)
    fun _ hr ↦ ⟨hr.1, hxy.trans hr.2⟩

end Basic

section Ordered

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]

/-- The order-unit norm of `|x|` equals that of `x`. -/
@[simp, grind =]
theorem orderUnitNorm_abs {u : E} (hu : Order.IsStrongOrderUnit u) (x : E) :
    orderUnitNorm hu |x| = orderUnitNorm hu x := by
  rw [orderUnitNorm_def, orderUnitNorm_def]
  congr 1; ext r; rw [abs_abs]

end Ordered

section Archimedean

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

private lemma smul_le_smul_of_nonneg_right' {r s : ℝ} {x : E} (hrs : r ≤ s) (hx : 0 ≤ x) :
    r • x ≤ s • x := by
  have hsub : 0 ≤ (s - r) • x := smul_nonneg (sub_nonneg.mpr hrs) hx
  rw [sub_smul, sub_nonneg] at hsub
  exact hsub

variable [IsArchimedeanLatticeGroup E]

/-- In an Archimedean real vector lattice with strong order unit `u`, every element satisfies
`|x| ≤ orderUnitNorm hu x • u`. -/
theorem abs_le_orderUnitNorm_smul {u : E} (hu : Order.IsStrongOrderUnit u) (x : E) :
    |x| ≤ orderUnitNorm hu x • u := by
  refine IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul hu.nonneg fun ε hε ↦ ?_
  have hlt : orderUnitNorm hu x < orderUnitNorm hu x + ε := lt_add_of_pos_right _ hε
  obtain ⟨r, ⟨_, hxr⟩, hrlt⟩ := exists_lt_of_csInf_lt (orderUnitNormSet_nonempty hu x) hlt
  calc |x| ≤ r • u := hxr
    _ ≤ (orderUnitNorm hu x + ε) • u := smul_le_smul_of_nonneg_right' hrlt.le hu.nonneg
    _ = orderUnitNorm hu x • u + ε • u := add_smul _ _ _

/-- For `0 ≤ r`, `orderUnitNorm hu x ≤ r ↔ |x| ≤ r • u`. -/
theorem orderUnitNorm_le_iff {u : E} (hu : Order.IsStrongOrderUnit u) {x : E} {r : ℝ}
    (hr : 0 ≤ r) : orderUnitNorm hu x ≤ r ↔ |x| ≤ r • u :=
  ⟨fun h ↦ (abs_le_orderUnitNorm_smul hu x).trans (smul_le_smul_of_nonneg_right' h hu.nonneg),
   orderUnitNorm_le_of_abs_le hu hr⟩

/-- The order-unit norm vanishes if and only if `x = 0`. -/
@[simp, grind =]
theorem orderUnitNorm_eq_zero_iff {u : E} (hu : Order.IsStrongOrderUnit u) {x : E} :
    orderUnitNorm hu x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have habs : |x| ≤ 0 := by
      simpa [h] using abs_le_orderUnitNorm_smul hu x
    exact le_antisymm ((le_abs_self x).trans habs)
      (neg_nonpos.mp ((neg_le_abs x).trans habs))
  · rintro rfl
    exact le_antisymm
      (orderUnitNorm_le_of_abs_le hu le_rfl (by simp))
      (orderUnitNorm_nonneg hu 0)

/-- The order-unit norm of `0` is `0`. -/
@[simp, grind =]
theorem orderUnitNorm_zero {u : E} (hu : Order.IsStrongOrderUnit u) :
    orderUnitNorm hu 0 = 0 :=
  (orderUnitNorm_eq_zero_iff hu).mpr rfl

/-- Absolute homogeneity of the order-unit norm:
`orderUnitNorm hu (c • x) = |c| * orderUnitNorm hu x`. -/
theorem orderUnitNorm_smul {u : E} (hu : Order.IsStrongOrderUnit u) (c : ℝ) (x : E) :
    orderUnitNorm hu (c • x) = |c| * orderUnitNorm hu x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    refine le_antisymm ?_ ?_
    · rw [orderUnitNorm_le_iff hu (mul_nonneg hcpos.le (orderUnitNorm_nonneg hu x)),
        VectorLattice.abs_smul, mul_smul]
      exact smul_le_smul_of_nonneg_left (abs_le_orderUnitNorm_smul hu x) hcpos.le
    · rw [← le_div_iff₀' hcpos, div_eq_inv_mul,
        orderUnitNorm_le_iff hu (mul_nonneg (inv_nonneg.mpr hcpos.le) (orderUnitNorm_nonneg hu _)),
        mul_smul]
      have h1 : |c|⁻¹ • |c • x| = |x| := by
        rw [VectorLattice.abs_smul, ← mul_smul, inv_mul_cancel₀ hcpos.ne', one_smul]
      rw [← h1]
      exact smul_le_smul_of_nonneg_left (abs_le_orderUnitNorm_smul hu (c • x))
        (inv_nonneg.mpr hcpos.le)

/-- Triangle inequality for the order-unit norm. -/
theorem orderUnitNorm_add_le {u : E} (hu : Order.IsStrongOrderUnit u) (x y : E) :
    orderUnitNorm hu (x + y) ≤ orderUnitNorm hu x + orderUnitNorm hu y := by
  rw [orderUnitNorm_le_iff hu (add_nonneg (orderUnitNorm_nonneg hu x) (orderUnitNorm_nonneg hu y)),
    add_smul]
  exact (abs_add_le x y).trans
    (add_le_add (abs_le_orderUnitNorm_smul hu x) (abs_le_orderUnitNorm_smul hu y))

/-- For a nonzero strong order unit `u`, `orderUnitNorm hu u = 1`. -/
theorem orderUnitNorm_unit_of_ne_zero {u : E} (hu : Order.IsStrongOrderUnit u) (hu0 : u ≠ 0) :
    orderUnitNorm hu u = 1 := by
  refine le_antisymm ?_ ?_
  · exact orderUnitNorm_le_of_abs_le hu zero_le_one (by rw [abs_of_nonneg hu.nonneg, one_smul])
  · by_contra! hlt
    have h1 : u ≤ orderUnitNorm hu u • u := by
      simpa [abs_of_nonneg hu.nonneg] using abs_le_orderUnitNorm_smul hu u
    have h2 : (1 - orderUnitNorm hu u) • u ≤ 0 := by
      rw [sub_smul, one_smul, sub_nonpos]
      exact h1
    have hpos : 0 < 1 - orderUnitNorm hu u := sub_pos.mpr hlt
    have hu_le : u ≤ 0 := by
      have h3 := smul_le_smul_of_nonneg_left h2 (inv_nonneg.mpr hpos.le)
      rwa [← mul_smul, inv_mul_cancel₀ hpos.ne', one_smul, smul_zero] at h3
    exact hu0 (le_antisymm hu_le hu.nonneg)

end Archimedean

end OrderUnitNorm

/-! ### Section 2: Normalized Real Riesz Characters (`OrderUnitSpectrum`) -/

/-- The **order-unit spectrum** of a real vector lattice `E` with strong order unit `u`: the type
of bundled real Riesz homomorphisms `φ : RieszHom ℝ E ℝ` normalized by `φ u = 1`, equipped with
the weak$^*$ topology of pointwise convergence on `E`. -/
structure OrderUnitSpectrum {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    {u : E} (_hu : Order.IsStrongOrderUnit u) extends PaperLib.RieszHom ℝ E ℝ where
  /-- Normalization at the strong order unit `u`. -/
  map_unit' : toFun u = 1

/-- The underlying `PaperLib.RieszHom ℝ E ℝ` of an element of `OrderUnitSpectrum hu`. -/
add_decl_doc OrderUnitSpectrum.toRieszHom

namespace OrderUnitSpectrum

section Basic

variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
  {u : E} {hu : Order.IsStrongOrderUnit u}

/-- Function-like coercion for elements of `OrderUnitSpectrum hu`. -/
instance instFunLike : FunLike (OrderUnitSpectrum hu) E ℝ where
  coe φ := φ.toFun
  coe_injective f g h := by
    cases f; cases g; congr
    exact DFunLike.coe_injective h

/-- Extensionality for `OrderUnitSpectrum hu` by pointwise evaluation. -/
@[ext] theorem ext {φ ψ : OrderUnitSpectrum hu} (h : ∀ x : E, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- The underlying `PaperLib.RieszHom` coerces to the same function as `φ`. -/
@[simp, grind =] lemma coe_toRieszHom (φ : OrderUnitSpectrum hu) : ⇑φ.toRieszHom = φ := rfl

/-- Function coercion of `OrderUnitSpectrum.mk f hf` agrees with `f`. -/
@[simp, grind =] lemma coe_mk (f : PaperLib.RieszHom ℝ E ℝ) (hf : f u = 1) :
    ⇑(mk f hf : OrderUnitSpectrum hu) = f := rfl

/-- Every character in `OrderUnitSpectrum hu` preserves addition. -/
@[simp] lemma map_add (φ : OrderUnitSpectrum hu) (x y : E) : φ (x + y) = φ x + φ y :=
  φ.toRieszHom.toLinearMap.map_add' x y

/-- Every character in `OrderUnitSpectrum hu` preserves real scalar multiplication. -/
@[simp] lemma map_smul (φ : OrderUnitSpectrum hu) (c : ℝ) (x : E) : φ (c • x) = c * φ x :=
  φ.toRieszHom.toLinearMap.map_smul' c x

/-- Every character in `OrderUnitSpectrum hu` preserves binary suprema. -/
@[simp] lemma map_sup (φ : OrderUnitSpectrum hu) (x y : E) : φ (x ⊔ y) = φ x ⊔ φ y :=
  φ.toRieszHom.map_sup' x y

/-- Every character in `OrderUnitSpectrum hu` maps `u` to `1`. -/
@[simp] lemma map_unit (φ : OrderUnitSpectrum hu) : φ u = 1 :=
  φ.map_unit'

/-- Every character in `OrderUnitSpectrum hu` maps `0` to `0`. -/
@[simp] lemma map_zero (φ : OrderUnitSpectrum hu) : φ 0 = 0 :=
  _root_.map_zero φ.toRieszHom

/-- Every character in `OrderUnitSpectrum hu` preserves negation. -/
@[simp] lemma map_neg (φ : OrderUnitSpectrum hu) (x : E) : φ (-x) = -φ x :=
  _root_.map_neg φ.toRieszHom x

/-- Every character in `OrderUnitSpectrum hu` preserves subtraction. -/
@[simp] lemma map_sub (φ : OrderUnitSpectrum hu) (x y : E) : φ (x - y) = φ x - φ y :=
  _root_.map_sub φ.toRieszHom x y

/-- Every character in `OrderUnitSpectrum hu` is monotone. -/
theorem monotone (φ : OrderUnitSpectrum hu) : Monotone φ :=
  φ.toRieszHom.isRieszHom_toLinearMap.monotone

end Basic

section LatticeGroup

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  {u : E} {hu : Order.IsStrongOrderUnit u}

/-- Every character in `OrderUnitSpectrum hu` preserves binary infima. -/
@[simp] lemma map_inf (φ : OrderUnitSpectrum hu) (x y : E) : φ (x ⊓ y) = φ x ⊓ φ y :=
  φ.toRieszHom.isRieszHom_toLinearMap.map_inf x y

/-- Every character in `OrderUnitSpectrum hu` preserves lattice absolute values. -/
@[simp] lemma map_abs (φ : OrderUnitSpectrum hu) (x : E) : φ |x| = |φ x| :=
  φ.toRieszHom.map_abs x

/-- Every character in `OrderUnitSpectrum hu` is bounded in modulus by `orderUnitNorm hu`. -/
theorem abs_apply_le_orderUnitNorm (φ : OrderUnitSpectrum hu) (x : E) :
    |φ x| ≤ orderUnitNorm hu x := by
  refine le_csInf (orderUnitNormSet_nonempty hu x) ?_
  rintro r ⟨_, hxr⟩
  calc |φ x| = φ |x| := (φ.map_abs x).symm
    _ ≤ φ (r • u) := φ.monotone hxr
    _ = r := by rw [φ.map_smul, φ.map_unit, mul_one]

end LatticeGroup

section Topology

variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
  {u : E} {hu : Order.IsStrongOrderUnit u}

/-- Weak$^*$ topology on `OrderUnitSpectrum hu`, induced from the product space `E → ℝ`. -/
instance instTopologicalSpace : TopologicalSpace (OrderUnitSpectrum hu) :=
  TopologicalSpace.induced (DFunLike.coe : OrderUnitSpectrum hu → (E → ℝ)) inferInstance

/-- The coercion `OrderUnitSpectrum hu → (E → ℝ)` is topologically inducing. -/
lemma isInducing_coe :
    Topology.IsInducing (DFunLike.coe : OrderUnitSpectrum hu → (E → ℝ)) := ⟨rfl⟩

/-- Continuity into `OrderUnitSpectrum hu` is pointwise continuity of all evaluations. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {g : X → OrderUnitSpectrum hu} :
    Continuous g ↔ ∀ x : E, Continuous fun a ↦ g a x := by
  rw [isInducing_coe.continuous_iff, continuous_pi_iff]; rfl

/-- Evaluation at a fixed `x : E` is continuous on `OrderUnitSpectrum hu`. -/
@[continuity, fun_prop]
theorem continuous_eval (x : E) : Continuous fun φ : OrderUnitSpectrum hu ↦ φ x :=
  (continuous_apply x).comp isInducing_coe.continuous

/-- The weak$^*$ topology on `OrderUnitSpectrum hu` is Hausdorff. -/
instance instT2Space : T2Space (OrderUnitSpectrum hu) :=
  Topology.IsEmbedding.t2Space ⟨isInducing_coe, DFunLike.coe_injective⟩

/-- The weak$^*$ topology on `OrderUnitSpectrum hu` is compact (closed subset of a Tychonoff
product of compact intervals). -/
instance instCompactSpace [IsOrderedAddMonoid E] : CompactSpace (OrderUnitSpectrum hu) := by
  constructor
  rw [isInducing_coe.isCompact_iff, Set.image_univ]
  let box : Set (E → ℝ) :=
    Set.pi Set.univ fun x : E ↦ Set.Icc (-orderUnitNorm hu x) (orderUnitNorm hu x)
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : Set.range (DFunLike.coe : OrderUnitSpectrum hu → (E → ℝ)) ⊆ box := by
    rintro _ ⟨φ, rfl⟩ x -
    exact abs_le.mp (φ.abs_apply_le_orderUnitNorm x)
  let S_unit : Set (E → ℝ) := {Φ | Φ u = 1}
  let S_add : Set (E → ℝ) := ⋂ (x : E) (y : E), {Φ | Φ (x + y) = Φ x + Φ y}
  let S_smul : Set (E → ℝ) := ⋂ (c : ℝ) (x : E), {Φ | Φ (c • x) = c * Φ x}
  let S_sup : Set (E → ℝ) := ⋂ (x : E) (y : E), {Φ | Φ (x ⊔ y) = Φ x ⊔ Φ y}
  have hrange : Set.range (DFunLike.coe : OrderUnitSpectrum hu → (E → ℝ)) =
      S_unit ∩ S_add ∩ S_smul ∩ S_sup := by
    ext Φ
    simp only [Set.mem_range, S_unit, S_add, S_smul, S_sup, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨?_, ?_⟩
    · rintro ⟨φ, rfl⟩
      exact ⟨⟨⟨φ.map_unit, φ.map_add⟩, φ.map_smul⟩, φ.map_sup⟩
    · rintro ⟨⟨⟨hunit, hadd⟩, hsmul⟩, hsup⟩
      refine ⟨⟨⟨{ toFun := Φ, map_add' := hadd, map_smul' := hsmul }, hsup⟩, hunit⟩, rfl⟩
  have hclosed : IsClosed (Set.range (DFunLike.coe : OrderUnitSpectrum hu → (E → ℝ))) := by
    rw [hrange]
    refine (((isClosed_eq (continuous_apply u) continuous_const).inter ?_).inter ?_).inter ?_
    · exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))
    · exact isClosed_iInter fun c ↦ isClosed_iInter fun x ↦
        isClosed_eq (continuous_apply (c • x)) (continuous_const.mul (continuous_apply x))
    · exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq (continuous_apply (x ⊔ y)) ((continuous_apply x).max (continuous_apply y))
  exact hbox.of_isClosed_subset hclosed hsub

end Topology

end OrderUnitSpectrum

/-! ### Section 3: Norm Attainment and Point Separation -/

section Separation

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

omit [IsOrderedAddMonoid E] [PosSMulMono ℝ E] in
private lemma map_rat_smul_of_latticeAddMonoidHom (f : LatticeAddMonoidHom E ℝ) (q : ℚ) (x : E) :
    f ((q : ℝ) • x) = (q : ℝ) * f x := by
  have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hmul : (q.den : ℝ) * f ((q : ℝ) • x) = (q.num : ℝ) * f x := by
    calc (q.den : ℝ) * f ((q : ℝ) • x)
        = q.den • f ((q : ℝ) • x) := (nsmul_eq_mul q.den _).symm
      _ = f (q.den • ((q : ℝ) • x)) := (map_nsmul f _ _).symm
      _ = f (((q.den : ℝ) * (q : ℝ)) • x) := by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      _ = f ((q.num : ℝ) • x) := by rw [q.cast_def, mul_div_cancel₀ _ hden_ne]
      _ = f (q.num • x) := by rw [Int.cast_smul_eq_zsmul ℝ]
      _ = q.num • f x := map_zsmul f _ _
      _ = (q.num : ℝ) * f x := zsmul_eq_mul _ _
  calc f ((q : ℝ) • x) = ((q.num : ℝ) * f x) / (q.den : ℝ) := (eq_div_iff hden_ne).mpr (by linarith)
    _ = (q : ℝ) * f x := by rw [q.cast_def, div_mul_eq_mul_div]

private lemma map_smul_nonneg_of_latticeAddMonoidHom (f : LatticeAddMonoidHom E ℝ)
    (c : ℝ) {x : E} (hx : 0 ≤ x) : f (c • x) = c * f x := by
  have hfx : 0 ≤ f x := by simpa using OrderHomClass.mono f hx
  have hle_of_rat : ∀ q : ℚ, (q : ℝ) ≤ c → (q : ℝ) * f x ≤ f (c • x) := fun q hqc ↦ by
    rw [← map_rat_smul_of_latticeAddMonoidHom f q x]
    exact OrderHomClass.mono f (smul_le_smul_of_nonneg_right' hqc hx)
  have hge_of_rat : ∀ q : ℚ, c ≤ (q : ℝ) → f (c • x) ≤ (q : ℝ) * f x := fun q hcq ↦ by
    rw [← map_rat_smul_of_latticeAddMonoidHom f q x]
    exact OrderHomClass.mono f (smul_le_smul_of_nonneg_right' hcq hx)
  rcases hfx.eq_or_lt with hfx0 | hfxpos
  · obtain ⟨q₁, hq₁⟩ := exists_rat_lt c
    obtain ⟨q₂, hq₂⟩ := exists_rat_gt c
    have h1 : (0 : ℝ) ≤ f (c • x) := by simpa [← hfx0] using hle_of_rat q₁ hq₁.le
    have h2 : f (c • x) ≤ 0 := by simpa [← hfx0] using hge_of_rat q₂ hq₂.le
    rw [← hfx0, mul_zero]
    exact le_antisymm h2 h1
  · refine le_antisymm ?_ ?_
    · by_contra! hlt
      obtain ⟨q, hcq, hqlt⟩ := exists_rat_btwn ((lt_div_iff₀ hfxpos).mpr hlt)
      have h1 : f (c • x) ≤ (q : ℝ) * f x := hge_of_rat q hcq.le
      have h2 : (q : ℝ) * f x < f (c • x) := (lt_div_iff₀ hfxpos).mp hqlt
      linarith
    · by_contra! hlt
      obtain ⟨q, hqgt, hqc⟩ := exists_rat_btwn ((div_lt_iff₀ hfxpos).mpr hlt)
      have h1 : (q : ℝ) * f x ≤ f (c • x) := hle_of_rat q hqc.le
      have h2 : f (c • x) < (q : ℝ) * f x := (div_lt_iff₀ hfxpos).mp hqgt
      linarith

private def latticeAddMonoidHomToOrderUnitSpectrum {u : E} (hu : Order.IsStrongOrderUnit u)
    (f : LatticeAddMonoidHom E ℝ) (hfu : f u = 1) : OrderUnitSpectrum hu where
  toLinearMap :=
    { toFun := f
      map_add' := fun x y ↦ map_add f x y
      map_smul' := fun c x ↦ by
        change f (c • x) = c * f x
        calc f (c • x) = f (c • (x⁺ - x⁻)) := by rw [posPart_sub_negPart]
          _ = f (c • x⁺) - f (c • x⁻) := by rw [smul_sub, map_sub]
          _ = c * f x⁺ - c * f x⁻ := by
              rw [map_smul_nonneg_of_latticeAddMonoidHom f c (posPart_nonneg x),
                map_smul_nonneg_of_latticeAddMonoidHom f c (negPart_nonneg x)]
          _ = c * (f x⁺ - f x⁻) := by ring
          _ = c * f x := by rw [← map_sub, posPart_sub_negPart] }
  map_sup' := fun x y ↦ map_sup f x y
  map_unit' := hfu

/-- **Norm-Attainment and Separation Lemma**: for any `x : E` and `0 < t < orderUnitNorm hu x`,
there exists a normalized real Riesz character `φ : OrderUnitSpectrum hu` with `t ≤ |φ x|`. -/
theorem exists_orderUnitSpectrum_ge_of_lt {u : E} (hu : Order.IsStrongOrderUnit u) {x : E} {t : ℝ}
    (ht0 : 0 < t) (ht : t < orderUnitNorm hu x) :
    ∃ φ : OrderUnitSpectrum hu, t ≤ |φ x| := by
  let y : E := (|x| - t • u)⁺
  let z : E := (|x| - t • u)⁻
  have hy0 : 0 ≤ y := posPart_nonneg _
  have hz0 : 0 ≤ z := negPart_nonneg _
  have hyz : y ⊓ z = 0 := posPart_inf_negPart_eq_zero _
  have hy_ne : y ≠ 0 := by
    intro h0
    have hle : |x| ≤ t • u := sub_nonpos.mp (posPart_eq_zero.mp h0)
    exact ht.not_ge (orderUnitNorm_le_of_abs_le hu ht0.le hle)
  let I : AddSubgroup E := AddSubgroup.principalLatticeIdeal z
  have huI : u ∉ I := by
    intro hmem
    obtain ⟨n, hn⟩ := AddSubgroup.mem_principalLatticeIdeal_iff.mp hmem
    rw [abs_of_nonneg hu.nonneg, abs_of_nonneg hz0] at hn
    have hy_inf_nz : y ⊓ (n • z) = 0 := by
      simpa using nsmul_inf_nsmul_eq_zero hyz 1 n
    have hyu : y ⊓ u = 0 :=
      le_antisymm ((inf_le_inf_left y hn).trans_eq hy_inf_nz) (le_inf hy0 hu.nonneg)
    obtain ⟨m, hm⟩ := hu.2 y
    rw [abs_of_nonneg hy0] at hm
    have hy_inf_mu : y ⊓ (m • u) = 0 := by
      simpa using nsmul_inf_nsmul_eq_zero hyu 1 m
    exact hy_ne ((inf_eq_left.mpr hm).symm.trans hy_inf_mu)
  obtain ⟨M, hM, hIM, _⟩ :=
    AddSubgroup.exists_isMaximalLatticeIdeal_notMem_of_isStrongOrderUnit hu (I := I) huI
  obtain ⟨f, ⟨hf_ker, hfu⟩, _⟩ :=
    AddSubgroup.IsMaximalLatticeIdeal.existsUnique_latticeAddMonoidHom_real_of_isStrongOrderUnit
      hu M
  let φ : OrderUnitSpectrum hu := latticeAddMonoidHomToOrderUnitSpectrum hu f hfu
  have hfz : f z = 0 := by
    have hzM : z ∈ (f : E →+ ℝ).ker :=
      hf_ker.symm ▸ hIM (AddSubgroup.mem_principalLatticeIdeal_self z)
    exact AddMonoidHom.mem_ker.mp hzM
  refine ⟨φ, ?_⟩
  have hneg : (|φ x| - t)⁻ = 0 := by
    calc (|φ x| - t)⁻ = (φ |x| - t * φ u)⁻ := by rw [φ.map_abs, φ.map_unit, mul_one]
      _ = (f (|x| - t • u))⁻ := by
          change (φ |x| - t * φ u)⁻ = (φ (|x| - t • u))⁻
          rw [φ.map_sub, φ.map_smul]
      _ = f z := (LatticeHomClass.map_negPart f (|x| - t • u)).symm
      _ = 0 := hfz
  have hsub : -(|φ x| - t) ≤ 0 := (le_sup_left : -(|φ x| - t) ≤ (|φ x| - t)⁻).trans_eq hneg
  linarith

/-- In a nontrivial Archimedean real vector lattice with strong order unit `u`, the order-unit
spectrum `OrderUnitSpectrum hu` is nonempty. -/
theorem nonempty_orderUnitSpectrum [IsArchimedeanLatticeGroup E] [Nontrivial E]
    {u : E} (hu : Order.IsStrongOrderUnit u) :
    Nonempty (OrderUnitSpectrum hu) := by
  have hu1 : orderUnitNorm hu u = 1 := orderUnitNorm_unit_of_ne_zero hu hu.pos.ne'
  obtain ⟨φ, _⟩ := exists_orderUnitSpectrum_ge_of_lt hu (x := u) (t := 1 / 2)
    (by norm_num) (by linarith)
  exact ⟨φ⟩

end Separation

/-! ### Section 4: The Krein–Kakutani Representation Theorem -/

section KreinKakutani

section BasicKreinKakutani

variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- The **Krein–Kakutani evaluation map** `E → C(OrderUnitSpectrum hu, ℝ)` sending `x : E` to
the continuous function `φ ↦ φ x`, bundled as a `RieszHom ℝ E C(OrderUnitSpectrum hu, ℝ)`. -/
def kreinKakutaniMap {u : E} (hu : Order.IsStrongOrderUnit u) :
    PaperLib.RieszHom ℝ E C(OrderUnitSpectrum hu, ℝ) where
  toLinearMap :=
    { toFun := fun x ↦ ⟨fun φ ↦ φ x, OrderUnitSpectrum.continuous_eval x⟩
      map_add' := fun x y ↦ ContinuousMap.ext fun φ ↦ φ.map_add x y
      map_smul' := fun c x ↦ ContinuousMap.ext fun φ ↦ φ.map_smul c x }
  map_sup' := fun x y ↦ ContinuousMap.ext fun φ ↦ φ.map_sup x y

/-- Definitional unfolding of `VectorLattice.kreinKakutaniMap`. -/
lemma kreinKakutaniMap_def {u : E} (hu : Order.IsStrongOrderUnit u) (x : E) :
    kreinKakutaniMap hu x = ⟨fun φ ↦ φ x, OrderUnitSpectrum.continuous_eval x⟩ := rfl

/-- Pointwise evaluation of `kreinKakutaniMap hu x` at `φ` is `φ x`. -/
@[simp, grind =]
lemma kreinKakutaniMap_apply {u : E} (hu : Order.IsStrongOrderUnit u) (x : E)
    (φ : OrderUnitSpectrum hu) : kreinKakutaniMap hu x φ = φ x := rfl

/-- `kreinKakutaniMap hu` sends the strong order unit `u` to the constant function `1`. -/
@[simp, grind =]
theorem kreinKakutaniMap_unit {u : E} (hu : Order.IsStrongOrderUnit u) :
    kreinKakutaniMap hu u = 1 :=
  ContinuousMap.ext fun φ ↦ φ.map_unit

end BasicKreinKakutani

section OrderedKreinKakutani

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- The Krein–Kakutani map is isometric with respect to `orderUnitNorm hu` and the uniform norm
on `C(OrderUnitSpectrum hu, ℝ)`. -/
theorem norm_kreinKakutaniMap {u : E} (hu : Order.IsStrongOrderUnit u) (x : E) :
    ‖kreinKakutaniMap hu x‖ = orderUnitNorm hu x := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (orderUnitNorm_nonneg hu x)).mpr fun φ ↦ ?_
    simpa [Real.norm_eq_abs] using φ.abs_apply_le_orderUnitNorm x
  · by_contra! hlt
    let t : ℝ := (‖kreinKakutaniMap hu x‖ + orderUnitNorm hu x) / 2
    have hnorm0 : 0 ≤ ‖kreinKakutaniMap hu x‖ := norm_nonneg _
    have ht0 : 0 < t := by dsimp [t]; linarith
    have htnorm : ‖kreinKakutaniMap hu x‖ < t := by dsimp [t]; linarith
    have htlt : t < orderUnitNorm hu x := by dsimp [t]; linarith
    obtain ⟨φ, hφ⟩ := exists_orderUnitSpectrum_ge_of_lt hu ht0 htlt
    have hle : |φ x| ≤ ‖kreinKakutaniMap hu x‖ := by
      simpa [Real.norm_eq_abs] using (kreinKakutaniMap hu x).norm_coe_le_norm φ
    linarith

/-- In a nontrivial Archimedean real vector lattice with strong order unit `u`, every element
attains its order-unit norm at some character `φ : OrderUnitSpectrum hu`. -/
theorem exists_orderUnitSpectrum_eq_orderUnitNorm [IsArchimedeanLatticeGroup E] [Nontrivial E]
    {u : E} (hu : Order.IsStrongOrderUnit u) (x : E) :
    ∃ φ : OrderUnitSpectrum hu, |φ x| = orderUnitNorm hu x := by
  obtain ⟨φ₀⟩ := nonempty_orderUnitSpectrum hu
  have hne : (Set.univ : Set (OrderUnitSpectrum hu)).Nonempty := ⟨φ₀, Set.mem_univ φ₀⟩
  obtain ⟨φ, -, hφ⟩ := isCompact_univ.exists_isMaxOn hne
    ((OrderUnitSpectrum.continuous_eval x).abs).continuousOn
  refine ⟨φ, le_antisymm (φ.abs_apply_le_orderUnitNorm x) ?_⟩
  have hle : ‖kreinKakutaniMap hu x‖ ≤ |φ x| :=
    (ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun ψ ↦ by
      simpa [Real.norm_eq_abs] using hφ (Set.mem_univ ψ)
  rwa [norm_kreinKakutaniMap hu x] at hle

/-- In an Archimedean real vector lattice with strong order unit `u`, `kreinKakutaniMap hu` is
injective. -/
theorem kreinKakutaniMap_injective [IsArchimedeanLatticeGroup E]
    {u : E} (hu : Order.IsStrongOrderUnit u) :
    Function.Injective (kreinKakutaniMap hu) := by
  intro x y hxy
  have hsub : kreinKakutaniMap hu (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hnorm : orderUnitNorm hu (x - y) = 0 := by
    rw [← norm_kreinKakutaniMap hu (x - y), hsub, norm_zero]
  exact sub_eq_zero.mp ((orderUnitNorm_eq_zero_iff hu).mp hnorm)

/-- In an Archimedean real vector lattice with strong order unit `u`, `kreinKakutaniMap hu` is an
order embedding: `kreinKakutaniMap hu x ≤ kreinKakutaniMap hu y ↔ x ≤ y`. -/
theorem kreinKakutaniMap_le_iff [IsArchimedeanLatticeGroup E]
    {u : E} (hu : Order.IsStrongOrderUnit u) {x y : E} :
    kreinKakutaniMap hu x ≤ kreinKakutaniMap hu y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ (kreinKakutaniMap hu).isRieszHom_toLinearMap.monotone h⟩
  have hsup : kreinKakutaniMap hu (x ⊔ y) = kreinKakutaniMap hu y := by
    rw [map_sup, sup_eq_right.mpr h]
  exact sup_eq_right.mp (kreinKakutaniMap_injective hu hsup)

omit [PosSMulMono ℝ E] in
/-- **Krein–Kakutani Density Theorem**: the range of `kreinKakutaniMap hu` is uniformly dense in
`C(OrderUnitSpectrum hu, ℝ)`. -/
theorem denseRange_kreinKakutaniMap {u : E} (hu : Order.IsStrongOrderUnit u) :
    DenseRange (kreinKakutaniMap hu) := by
  let S : Set C(OrderUnitSpectrum hu, ℝ) := Set.range (kreinKakutaniMap hu)
  have hne : S.Nonempty := ⟨1, u, kreinKakutaniMap_unit hu⟩
  have hinf : ∀ f ∈ S, ∀ g ∈ S, f ⊓ g ∈ S := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x ⊓ y, map_inf (kreinKakutaniMap hu) x y⟩
  have hsup : ∀ f ∈ S, ∀ g ∈ S, f ⊔ g ∈ S := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x ⊔ y, map_sup (kreinKakutaniMap hu) x y⟩
  have hsep : S.SeparatesPointsStrongly := by
    intro v φ ψ
    by_cases hφψ : φ = ψ
    · subst hφψ
      refine ⟨kreinKakutaniMap hu (v φ • u), ⟨v φ • u, rfl⟩, ?_, ?_⟩ <;> simp
    · have hex : ∃ x : E, φ x ≠ ψ x := not_forall.mp (mt OrderUnitSpectrum.ext hφψ)
      obtain ⟨x, hx⟩ := hex
      have hsub_ne : φ x - ψ x ≠ 0 := sub_ne_zero.mpr hx
      let c : ℝ := (v φ - v ψ) / (φ x - ψ x)
      let y : E := c • (x - ψ x • u) + v ψ • u
      refine ⟨kreinKakutaniMap hu y, ⟨y, rfl⟩, ?_, ?_⟩
      · simp [y, c, div_mul_cancel₀ _ hsub_ne]
      · simp [y]
  have htop := ContinuousMap.sublattice_closure_eq_top S hne hinf hsup hsep
  intro f
  change f ∈ closure S
  rw [htop]
  trivial

end OrderedKreinKakutani

end KreinKakutani

/-! ### Section 5: Riesz Homomorphisms out of `C(X, ℝ)` -/

section ContinuousMapRieszHom

/-- Every real-valued Riesz homomorphism `φ : PaperLib.RieszHom ℝ C(X, ℝ) ℝ` on a compact space
`X` is either `0` or a positive scalar multiple of point evaluation at some `x : X`. -/
theorem rieszHom_continuousMap_real_eq_zero_or_exists_smul_eval {X : Type*}
    [TopologicalSpace X] [CompactSpace X] (φ : PaperLib.RieszHom ℝ C(X, ℝ) ℝ) :
    φ = 0 ∨ ∃ lam > 0, ∃ x : X, ∀ f : C(X, ℝ), φ f = lam * f x := by
  have h1_nonneg : 0 ≤ φ 1 := φ.isRieszHom_toLinearMap.nonneg_of_nonneg (fun _ ↦ zero_le_one)
  have habs_le : ∀ f : C(X, ℝ), |φ f| ≤ ‖f‖ * φ 1 := fun f ↦ by
    have hf_le : |f| ≤ ‖f‖ • (1 : C(X, ℝ)) := fun x ↦ by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
    calc |φ f| = φ |f| := (φ.map_abs f).symm
      _ ≤ φ (‖f‖ • (1 : C(X, ℝ))) := φ.isRieszHom_toLinearMap.monotone hf_le
      _ = ‖f‖ * φ 1 := by simp
  rcases h1_nonneg.eq_or_lt with h10 | h1pos
  · left
    ext f
    have hle0 : |φ f| ≤ 0 := by simpa [← h10] using habs_le f
    exact abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
  · right
    let lam : ℝ := φ 1
    let ψ : ContinuousMap.RieszSpectrum (⊤ : ContinuousMap.ClosedUnitalSublattice X) :=
      ⟨{ toFun := fun f ↦ lam⁻¹ * φ f.val
         map_add' := fun f g ↦ by
           change lam⁻¹ * φ (f.val + g.val) = lam⁻¹ * φ f.val + lam⁻¹ * φ g.val
           rw [map_add, mul_add]
         map_smul' := fun c f ↦ by
           change lam⁻¹ * φ (c • f.val) = c * (lam⁻¹ * φ f.val)
           rw [map_smul, smul_eq_mul]; ring
         map_sup' := fun f g ↦ by
           change lam⁻¹ * φ (f.val ⊔ g.val) = max (lam⁻¹ * φ f.val) (lam⁻¹ * φ g.val)
           rw [map_sup]
           exact mul_max_of_nonneg (φ f.val) (φ g.val) (inv_nonneg.mpr h1pos.le)
         map_one' := inv_mul_cancel₀ h1pos.ne' }⟩
    obtain ⟨x, hx⟩ := ContinuousMap.RieszSpectrum.evalSpectrum_surjective
      (⊤ : ContinuousMap.ClosedUnitalSublattice X) ψ
    refine ⟨lam, h1pos, x, fun f ↦ ?_⟩
    have hfx : f x = lam⁻¹ * φ f := by
      have h := congrArg (fun χ ↦ χ ⟨f, trivial⟩) hx
      exact h
    calc φ f = lam * (lam⁻¹ * φ f) := by rw [← mul_assoc, mul_inv_cancel₀ h1pos.ne', one_mul]
      _ = lam * f x := by rw [hfx]

/-- On a nonempty compact space `X`, every `φ : PaperLib.RieszHom ℝ C(X, ℝ) ℝ` is a nonnegative
scalar multiple of point evaluation at some `x : X`. -/
theorem exists_smul_eval_of_rieszHom_continuousMap_real {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] (φ : PaperLib.RieszHom ℝ C(X, ℝ) ℝ) :
    ∃ (lam : ℝ) (x : X), 0 ≤ lam ∧ ∀ f : C(X, ℝ), φ f = lam * f x := by
  rcases rieszHom_continuousMap_real_eq_zero_or_exists_smul_eval φ with rfl | ⟨lam, hlam, x, hx⟩
  · exact ⟨0, Classical.arbitrary X, le_rfl, fun f ↦ by simp⟩
  · exact ⟨lam, x, hlam.le, hx⟩

/-- Every Riesz homomorphism `T : PaperLib.RieszHom ℝ C(X, ℝ) C(Z, ℝ)` between continuous-function
spaces on compact spaces satisfies the operator norm bound `‖T f‖ ≤ ‖T 1‖ * ‖f‖`. -/
theorem norm_rieszHom_continuousMap_le {X Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Z] [CompactSpace Z] (T : PaperLib.RieszHom ℝ C(X, ℝ) C(Z, ℝ))
    (f : C(X, ℝ)) :
    ‖T f‖ ≤ ‖T 1‖ * ‖f‖ := by
  have hf_le : |f| ≤ ‖f‖ • (1 : C(X, ℝ)) := fun x ↦ by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
  have hTf_le : |T f| ≤ ‖f‖ • T 1 := by
    calc |T f| = T |f| := (T.map_abs f).symm
      _ ≤ T (‖f‖ • (1 : C(X, ℝ))) := T.isRieszHom_toLinearMap.monotone hf_le
      _ = ‖f‖ • T 1 := map_smul T ‖f‖ 1
  refine (ContinuousMap.norm_le (T f) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun z ↦ ?_
  have hz1 : |(T f) z| ≤ ‖f‖ * (T 1) z := by
    simpa using hTf_le z
  have hz2 : (T 1) z ≤ ‖T 1‖ :=
    (le_abs_self ((T 1) z)).trans (by simpa [Real.norm_eq_abs] using (T 1).norm_coe_le_norm z)
  calc ‖(T f) z‖ = |(T f) z| := Real.norm_eq_abs _
    _ ≤ ‖f‖ * (T 1) z := hz1
    _ ≤ ‖f‖ * ‖T 1‖ := mul_le_mul_of_nonneg_left hz2 (norm_nonneg f)
    _ = ‖T 1‖ * ‖f‖ := mul_comm _ _

/-- Every Riesz homomorphism `T : PaperLib.RieszHom ℝ C(X, ℝ) C(Z, ℝ)` between continuous-function
spaces on compact spaces is automatically continuous for the uniform norm topologies. -/
theorem continuous_of_rieszHom_continuousMap {X Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Z] [CompactSpace Z] (T : PaperLib.RieszHom ℝ C(X, ℝ) C(Z, ℝ)) :
    Continuous T :=
  (T.toLinearMap.mkContinuous ‖T 1‖ (norm_rieszHom_continuousMap_le T)).continuous

/-- **Banach–Stone / Kakutani Pullback Theorem for Unital Riesz Homomorphisms**: for compact
Hausdorff `X`, any topological space `Z`, and any unital Riesz homomorphism
`T : PaperLib.RieszHom ℝ C(X, ℝ) C(Z, ℝ)` (`T 1 = 1`), there exists a unique continuous map
`π : Z → X` such that `T f z = f (π z)` for all `f : C(X, ℝ)` and `z : Z`. -/
theorem existsUnique_continuous_comp_of_unital_rieszHom {X Z : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Z]
    (T : PaperLib.RieszHom ℝ C(X, ℝ) C(Z, ℝ)) (hT1 : T 1 = 1) :
    ∃! π : Z → X, Continuous π ∧ ∀ (f : C(X, ℝ)) (z : Z), T f z = f (π z) := by
  let ψ : Z → ContinuousMap.RieszSpectrum (⊤ : ContinuousMap.ClosedUnitalSublattice X) :=
    fun z ↦
      ⟨{ toFun := fun f ↦ T f.val z
         map_add' := fun f g ↦ by
           change T (f.val + g.val) z = T f.val z + T g.val z
           rw [map_add]; rfl
         map_smul' := fun c f ↦ by
           change T (c • f.val) z = c * T f.val z
           rw [map_smul]; rfl
         map_sup' := fun f g ↦ by
           change T (f.val ⊔ g.val) z = max (T f.val z) (T g.val z)
           rw [map_sup]; rfl
         map_one' := by
           change T 1 z = 1
           rw [hT1]; rfl }⟩
  have hψ_cont : Continuous ψ :=
    ContinuousMap.RieszSpectrum.continuous_iff.mpr fun f ↦ (T f.val).continuous
  let e : X ≃ₜ ContinuousMap.RieszSpectrum (⊤ : ContinuousMap.ClosedUnitalSublattice X) :=
    ContinuousMap.RieszSpectrum.evalHomeomorph X
  let π : Z → X := e.symm ∘ ψ
  have hπ_cont : Continuous π := e.symm.continuous.comp hψ_cont
  have hπ_eq : ∀ (f : C(X, ℝ)) (z : Z), T f z = f (π z) := fun f z ↦ by
    have h := congrArg (fun χ ↦ χ ⟨f, trivial⟩) (e.apply_symm_apply (ψ z))
    exact h.symm
  refine ⟨π, ⟨hπ_cont, hπ_eq⟩, fun π' ⟨_, hπ'⟩ ↦ ?_⟩
  funext z
  apply e.injective
  ext f
  exact (hπ' f.val z).symm.trans (hπ_eq f.val z)

end ContinuousMapRieszHom

/-! ### Section 6: Nontrivial Concrete Witnesses on `ℝ × ℝ` -/

section Witnesses

/-- In the Archimedean real vector lattice `ℝ × ℝ`, the pair `(1, 1)` is a strong order unit. -/
theorem isStrongOrderUnit_one_one_realProd :
    Order.IsStrongOrderUnit ((1 : ℝ), (1 : ℝ)) := by
  refine ⟨⟨zero_le_one, zero_le_one⟩, fun p ↦ ⟨⌈max |p.1| |p.2|⌉₊, ?_⟩⟩
  refine ⟨?_, ?_⟩
  · change |p.1| ≤ ⌈max |p.1| |p.2|⌉₊ • (1 : ℝ)
    rw [nsmul_eq_mul, mul_one]
    exact (le_max_left |p.1| |p.2|).trans (Nat.le_ceil _)
  · change |p.2| ≤ ⌈max |p.1| |p.2|⌉₊ • (1 : ℝ)
    rw [nsmul_eq_mul, mul_one]
    exact (le_max_right |p.1| |p.2|).trans (Nat.le_ceil _)

/-- On `ℝ × ℝ` with strong order unit `(1, 1)`, the order-unit norm is the $\ell^\infty$ norm
`max |p.1| |p.2|`. -/
theorem orderUnitNorm_one_one_realProd (p : ℝ × ℝ) :
    orderUnitNorm isStrongOrderUnit_one_one_realProd p = max |p.1| |p.2| := by
  refine le_antisymm ?_ ?_
  · refine orderUnitNorm_le_of_abs_le isStrongOrderUnit_one_one_realProd
      (le_max_of_le_left (abs_nonneg p.1)) ⟨?_, ?_⟩
    · change |p.1| ≤ max |p.1| |p.2| * 1
      rw [mul_one]; exact le_max_left _ _
    · change |p.2| ≤ max |p.1| |p.2| * 1
      rw [mul_one]; exact le_max_right _ _
  · have hle := abs_le_orderUnitNorm_smul isStrongOrderUnit_one_one_realProd p
    have h1 : |p.1| ≤ orderUnitNorm isStrongOrderUnit_one_one_realProd p := by
      have hp1 := hle.1
      change |p.1| ≤ orderUnitNorm isStrongOrderUnit_one_one_realProd p * 1 at hp1
      rwa [mul_one] at hp1
    have h2 : |p.2| ≤ orderUnitNorm isStrongOrderUnit_one_one_realProd p := by
      have hp2 := hle.2
      change |p.2| ≤ orderUnitNorm isStrongOrderUnit_one_one_realProd p * 1 at hp2
      rwa [mul_one] at hp2
    exact max_le h1 h2

/-- First coordinate projection as an element of `OrderUnitSpectrum` on `ℝ × ℝ`. -/
def fstOrderUnitSpectrum : OrderUnitSpectrum isStrongOrderUnit_one_one_realProd where
  toLinearMap := LinearMap.fst ℝ ℝ ℝ
  map_sup' _ _ := rfl
  map_unit' := rfl

/-- Second coordinate projection as an element of `OrderUnitSpectrum` on `ℝ × ℝ`. -/
def sndOrderUnitSpectrum : OrderUnitSpectrum isStrongOrderUnit_one_one_realProd where
  toLinearMap := LinearMap.snd ℝ ℝ ℝ
  map_sup' _ _ := rfl
  map_unit' := rfl

/-- Evaluation of `fstOrderUnitSpectrum` returns the first coordinate. -/
@[simp, grind =] lemma fstOrderUnitSpectrum_apply (p : ℝ × ℝ) :
    fstOrderUnitSpectrum p = p.1 := rfl

/-- Evaluation of `sndOrderUnitSpectrum` returns the second coordinate. -/
@[simp, grind =] lemma sndOrderUnitSpectrum_apply (p : ℝ × ℝ) :
    sndOrderUnitSpectrum p = p.2 := rfl

/-- The two coordinate characters on `ℝ × ℝ` are distinct. -/
theorem fstOrderUnitSpectrum_ne_sndOrderUnitSpectrum :
    fstOrderUnitSpectrum ≠ sndOrderUnitSpectrum := by
  intro h
  have h1 := DFunLike.congr_fun h ((1 : ℝ), (0 : ℝ))
  simp only [fstOrderUnitSpectrum_apply, sndOrderUnitSpectrum_apply] at h1
  exact one_ne_zero h1

/-- Complete classification of the Krein–Kakutani spectrum of `(ℝ × ℝ, (1, 1))`: every normalized
real Riesz character is either the first or the second coordinate projection. -/
theorem orderUnitSpectrum_realProd_eq_fst_or_snd
    (φ : OrderUnitSpectrum isStrongOrderUnit_one_one_realProd) :
    φ = fstOrderUnitSpectrum ∨ φ = sndOrderUnitSpectrum := by
  have hinf : ((1 : ℝ), (0 : ℝ)) ⊓ ((0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  have hmin : φ (1, 0) ⊓ φ (0, 1) = 0 := by
    rw [← φ.map_inf, hinf, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, φ.map_zero]
  have hsum : φ (1, 0) + φ (0, 1) = 1 := by
    rw [← φ.map_add, show ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) = ((1 : ℝ), (1 : ℝ)) by
      ext <;> simp, φ.map_unit]
  have hdecomp : ∀ p : ℝ × ℝ, p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) :=
    fun p ↦ by ext <;> simp
  rcases le_total (φ (1, 0)) (φ (0, 1)) with hle | hle
  · right
    have h10 : φ (1, 0) = 0 := (inf_eq_left.mpr hle).symm.trans hmin
    have h01 : φ (0, 1) = 1 := by linarith
    ext p
    conv_lhs => rw [hdecomp p]
    rw [φ.map_add, φ.map_smul, φ.map_smul, h10, h01, mul_zero, mul_one, zero_add]
    rfl
  · left
    have h01 : φ (0, 1) = 0 := (inf_eq_right.mpr hle).symm.trans hmin
    have h10 : φ (1, 0) = 1 := by linarith
    ext p
    conv_lhs => rw [hdecomp p]
    rw [φ.map_add, φ.map_smul, φ.map_smul, h10, h01, mul_one, mul_zero, add_zero]
    rfl

end Witnesses

end VectorLattice
