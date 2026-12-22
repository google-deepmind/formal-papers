module

public import Mathlib.Analysis.Convex.Uniform.Function
public import Mathlib.Analysis.Convex.Uniform.Space
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Moduli of Asymptotic Uniform and Midpoint Uniform Convexity

This module defines the moduli of asymptotic uniform convexity
(`PaperLib.NormedSpace.AsymptoticConvexity.aucModulus`, $\overline{\delta}_X$) and asymptotic
midpoint uniform convexity (`PaperLib.NormedSpace.AsymptoticConvexity.amucModulus`,
$\tilde{\delta}_X$) on a normed space $X$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$,
together with the corresponding geometric classes
`PaperLib.NormedSpace.AsymptoticConvexity.IsAsymptoticallyUniformlyConvex` (`AUC`) and
`PaperLib.NormedSpace.AsymptoticConvexity.IsAsymptoticallyMidpointUniformlyConvex` (`AMUC`).

## Main definitions

* `PaperLib.NormedSpace.AsymptoticConvexity.IsClosedFiniteCodim`: predicate asserting that a
  submodule $Y \le X$ is topologically closed and has finite-dimensional quotient $X / Y$.
* `PaperLib.NormedSpace.AsymptoticConvexity.aucModulus`,
  `PaperLib.NormedSpace.AsymptoticConvexity.amucModulus`: the moduli $\overline{\delta}_X(t)$ and
  $\tilde{\delta}_X(t)$ for $t \ge 0$, capped at $t$ on empty unit spheres so they agree with the
  classical infimum--supremum--infimum formulas on every infinite-dimensional space and equal $t$
  on every finite-dimensional space.
* `PaperLib.NormedSpace.AsymptoticConvexity.IsAsymptoticallyUniformlyConvex`,
  `PaperLib.NormedSpace.AsymptoticConvexity.IsAsymptoticallyMidpointUniformlyConvex`: typeclasses
  asserting positivity of $\overline{\delta}_X(t)$ and $\tilde{\delta}_X(t)$ for all $t > 0$.

## Main results

* `PaperLib.NormedSpace.AsymptoticConvexity.aucModulus_le_amucModulus` and
  `IsAsymptoticallyUniformlyConvex.toIsAsymptoticallyMidpointUniformlyConvex`:
  monotonicity $\overline{\delta}_X \le \tilde{\delta}_X$ and the implication `AUC → AMUC`.
* `PaperLib.NormedSpace.AsymptoticConvexity.FiniteDimensional.toIsAsymptoticallyUniformlyConvex`,
  `UniformConvexSpace.toIsAsymptoticallyUniformlyConvex`,
  `PaperLib.NormedSpace.AsymptoticConvexity.LinearIsometryEquiv.aucModulus_eq`,
  `PaperLib.NormedSpace.AsymptoticConvexity.LinearIsometryEquiv.amucModulus_eq`:
  finite-dimensional and uniformly convex spaces are `AUC`, and both moduli are invariant under
  linear isometric equivalences.

## References

* E. Odell and Th. Schlumprecht, *Asymptotic properties of Banach spaces under renormings*,
  J. Amer. Math. Soc. **11** (1998), no. 1, 175–188, `doi:10.1090/s0894-0347-98-00251-3`.
* W. B. Johnson, J. Lindenstrauss, D. Preiss, and G. Schechtman, *Almost Fréchet differentiability
  of Lipschitz mappings between infinite-dimensional Banach spaces*, Proc. London Math. Soc. (3)
  **84** (2002), no. 3, 711–746, `doi:10.1112/s0024611502013400`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Graduate Texts in
  Mathematics **233**, Springer, 2016, `doi:10.1007/978-3-319-31557-7`.
* Florent P. Baudier, *The Kadets--Werner modification of Bourgain--Rosenthal space is
  asymptotically midpoint uniformly convex*, arXiv:2609.21283 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Metric Set Submodule Topology

namespace PaperLib.NormedSpace.AsymptoticConvexity

section Defs

variable (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- A submodule `Y : Submodule 𝕜 E` has closed finite codimension (`Y ∈ cof(E)`) if `Y` is
closed in `E` and the quotient `E ⧸ Y` is finite-dimensional over `𝕜`. -/
@[expose] def IsClosedFiniteCodim (Y : Submodule 𝕜 E) : Prop :=
  IsClosed (Y : Set E) ∧ FiniteDimensional 𝕜 (E ⧸ Y)

/-- Defining formula for `PaperLib.NormedSpace.AsymptoticConvexity.IsClosedFiniteCodim`. -/
theorem isClosedFiniteCodim_def (Y : Submodule 𝕜 E) :
    IsClosedFiniteCodim 𝕜 Y = (IsClosed (Y : Set E) ∧ FiniteDimensional 𝕜 (E ⧸ Y)) :=
  rfl

/-- Characterization of `PaperLib.NormedSpace.AsymptoticConvexity.IsClosedFiniteCodim`. -/
@[simp, grind =]
theorem isClosedFiniteCodim_iff (Y : Submodule 𝕜 E) :
    IsClosedFiniteCodim 𝕜 Y ↔ IsClosed (Y : Set E) ∧ FiniteDimensional 𝕜 (E ⧸ Y) :=
  Iff.rfl

end Defs

section ClosedFiniteCodimAPI

variable {𝕜 E : Type*}

/-- The top submodule `⊤` is always closed and has finite (zero) codimension. -/
theorem isClosedFiniteCodim_top [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : IsClosedFiniteCodim 𝕜 (⊤ : Submodule 𝕜 E) :=
  ⟨isClosed_univ, inferInstance⟩

/-- The bottom submodule `⊥` in a finite-dimensional T1 space has closed finite codimension. -/
theorem isClosedFiniteCodim_bot [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [T1Space E] [FiniteDimensional 𝕜 E] :
    IsClosedFiniteCodim 𝕜 (⊥ : Submodule 𝕜 E) :=
  ⟨isClosed_singleton, (Submodule.quotEquivOfEqBot ⊥ rfl).finiteDimensional⟩

/-- An intersection of two submodules with closed finite codimension has closed finite
codimension. -/
theorem IsClosedFiniteCodim.inf [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {Y Z : Submodule 𝕜 E}
    (hY : IsClosedFiniteCodim 𝕜 Y) (hZ : IsClosedFiniteCodim 𝕜 Z) :
    IsClosedFiniteCodim 𝕜 (Y ⊓ Z) := by
  refine ⟨hY.1.inter hZ.1, ?_⟩
  let φ : (E ⧸ (Y ⊓ Z)) →ₗ[𝕜] (E ⧸ Y) × (E ⧸ Z) :=
    Submodule.liftQ (Y ⊓ Z) ((Y.mkQ).prod (Z.mkQ)) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero]
      exact ⟨(Submodule.Quotient.mk_eq_zero Y).2 hx.1, (Submodule.Quotient.mk_eq_zero Z).2 hx.2⟩
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker] at hq
    simp only [φ, Submodule.liftQ_apply, LinearMap.prod_apply, Function.prod_apply] at hq
    rw [Prod.mk_eq_zero, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero] at hq
    exact (Submodule.Quotient.mk_eq_zero (Y ⊓ Z)).2 hq
  have : FiniteDimensional 𝕜 (E ⧸ Y) := hY.2
  have : FiniteDimensional 𝕜 (E ⧸ Z) := hZ.2
  exact FiniteDimensional.of_injective φ hinj

/-- A finite indexed infimum of submodules with closed finite codimension has closed finite
codimension. -/
theorem isClosedFiniteCodim_iInf {ι : Type*} [Finite ι] [DivisionRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] {Y : ι → Submodule 𝕜 E}
    (hY : ∀ i, IsClosedFiniteCodim 𝕜 (Y i)) :
    IsClosedFiniteCodim 𝕜 (⨅ i, Y i) := by
  classical
  cases nonempty_fintype ι
  refine ⟨?_, ?_⟩
  · have heq : ((⨅ i, Y i : Submodule 𝕜 E) : Set E) = ⋂ i, (Y i : Set E) := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ (hY i).1
  · let φ : (E ⧸ ⨅ i, Y i) →ₗ[𝕜] (∀ i, E ⧸ Y i) :=
      Submodule.liftQ (⨅ i, Y i) (LinearMap.pi fun i ↦ (Y i).mkQ) fun x hx ↦ by
        ext i
        rw [Submodule.mem_iInf] at hx
        exact (Submodule.Quotient.mk_eq_zero (Y i)).2 (hx i)
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro q hq
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [LinearMap.mem_ker] at hq
      refine (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.mem_iInf Y).2 fun i ↦ ?_)
      exact (Submodule.Quotient.mk_eq_zero (Y i)).1 (congr_fun hq i)
    have : ∀ i, FiniteDimensional 𝕜 (E ⧸ Y i) := fun i ↦ (hY i).2
    exact FiniteDimensional.of_injective φ hinj

/-- The kernel of a continuous linear functional has closed finite codimension. -/
theorem isClosedFiniteCodim_ker [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (f : StrongDual 𝕜 E) :
    IsClosedFiniteCodim 𝕜 (LinearMap.ker (f : E →ₗ[𝕜] 𝕜)) := by
  refine ⟨f.isClosed_ker, ?_⟩
  let φ : (E ⧸ LinearMap.ker (f : E →ₗ[𝕜] 𝕜)) →ₗ[𝕜] 𝕜 :=
    Submodule.liftQ _ (f : E →ₗ[𝕜] 𝕜) fun _ hx ↦ hx
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, Submodule.mkQ_map_self]
  exact FiniteDimensional.of_injective φ hinj

/-- Every submodule of closed finite codimension in an infinite-dimensional space is itself
infinite-dimensional. -/
theorem IsClosedFiniteCodim.not_finiteDimensional [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (hinf : ¬ FiniteDimensional 𝕜 E) {Y : Submodule 𝕜 E}
    (hY : IsClosedFiniteCodim 𝕜 Y) : ¬ FiniteDimensional 𝕜 Y := by
  intro hfinY
  have : FiniteDimensional 𝕜 (E ⧸ Y) := hY.2
  exact hinf (Module.Finite.of_submodule_quotient Y)

/-- Every submodule of closed finite codimension in an infinite-dimensional normed space has a
nonempty unit sphere. -/
theorem IsClosedFiniteCodim.sphere_nonempty [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E)
    {Y : Submodule 𝕜 E} (hY : IsClosedFiniteCodim 𝕜 Y) :
    (Metric.sphere (0 : Y) 1).Nonempty := by
  have hnotfin : ¬ FiniteDimensional 𝕜 Y := hY.not_finiteDimensional hinf
  have hnontriv : Nontrivial Y := by
    by_contra! hsub
    exact hnotfin inferInstance
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  have hy_norm : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  refine ⟨((‖y‖⁻¹ : ℝ) : 𝕜) • y, mem_sphere_zero_iff_norm.2 ?_⟩
  rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ hy_norm]

end ClosedFiniteCodimAPI

section Moduli

variable (𝕜 E : Type*) [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The modulus of asymptotic uniform convexity $\overline{\delta}_X(t)$ of a normed space
`E` over `𝕜`. -/
@[expose] noncomputable def aucModulus (t : ℝ) : ℝ :=
  sInf (insert t (Set.range fun x : Metric.sphere (0 : E) 1 ↦
    sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
      sInf (insert t (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
        ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1)))))

/-- Definitional formula for `PaperLib.NormedSpace.AsymptoticConvexity.aucModulus`. -/
theorem aucModulus_def (t : ℝ) :
    aucModulus 𝕜 E t =
      sInf (insert t (Set.range fun x : Metric.sphere (0 : E) 1 ↦
        sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
          sInf (insert t (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
            ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1))))) :=
  rfl

/-- The modulus of asymptotic midpoint uniform convexity $\tilde{\delta}_X(t)$ of a normed
space `E` over `𝕜`. -/
@[expose] noncomputable def amucModulus (t : ℝ) : ℝ :=
  sInf (insert t (Set.range fun x : Metric.sphere (0 : E) 1 ↦
    sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
      sInf (insert t (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
        max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1)))))

/-- Definitional formula for `PaperLib.NormedSpace.AsymptoticConvexity.amucModulus`. -/
theorem amucModulus_def (t : ℝ) :
    amucModulus 𝕜 E t =
      sInf (insert t (Set.range fun x : Metric.sphere (0 : E) 1 ↦
        sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
          sInf (insert t (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
            max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1))))) :=
  rfl

/-- A normed space `E` over `𝕜` is *asymptotically uniformly convex* (`AUC`) if
`0 < aucModulus 𝕜 E t` for all `t > 0`. -/
class IsAsymptoticallyUniformlyConvex : Prop where
  /-- Positivity of the modulus of asymptotic uniform convexity for every `t > 0`. -/
  aucModulus_pos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < aucModulus 𝕜 E t

/-- A normed space `E` over `𝕜` is *asymptotically midpoint uniformly convex* (`AMUC`) if
`0 < amucModulus 𝕜 E t` for all `t > 0`. -/
class IsAsymptoticallyMidpointUniformlyConvex : Prop where
  /-- Positivity of the modulus of asymptotic midpoint uniform convexity for every `t > 0`. -/
  amucModulus_pos : ∀ ⦃t : ℝ⦄, 0 < t → 0 < amucModulus 𝕜 E t

/-- Characterization of
`PaperLib.NormedSpace.AsymptoticConvexity.IsAsymptoticallyUniformlyConvex`. -/
@[grind =]
theorem isAsymptoticallyUniformlyConvex_iff :
    IsAsymptoticallyUniformlyConvex 𝕜 E ↔ ∀ ⦃t : ℝ⦄, 0 < t → 0 < aucModulus 𝕜 E t :=
  ⟨fun h ↦ h.aucModulus_pos, fun h ↦ ⟨h⟩⟩

/-- Characterization of
`PaperLib.NormedSpace.AsymptoticConvexity.IsAsymptoticallyMidpointUniformlyConvex`. -/
@[grind =]
theorem isAsymptoticallyMidpointUniformlyConvex_iff :
    IsAsymptoticallyMidpointUniformlyConvex 𝕜 E ↔ ∀ ⦃t : ℝ⦄, 0 < t → 0 < amucModulus 𝕜 E t :=
  ⟨fun h ↦ h.amucModulus_pos, fun h ↦ ⟨h⟩⟩

end Moduli

section ModulusProperties

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma norm_add_smul_sub_one_mem_Icc {t : ℝ} (ht : 0 ≤ t)
    (x : Metric.sphere (0 : E) 1) {Y : Submodule 𝕜 E} (y : Metric.sphere (0 : Y) 1) :
    ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1 ∈ Set.Icc (-1 : ℝ) t := by
  have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
  have hy : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.1 y.property
  refine ⟨by linarith [norm_nonneg ((x : E) + (t : 𝕜) • (y : E))], ?_⟩
  have htri : ‖(x : E) + (t : 𝕜) • (y : E)‖ ≤ ‖(x : E)‖ + ‖(t : 𝕜) • (y : E)‖ := norm_add_le _ _
  rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht, hx, hy, mul_one] at htri
  linarith

private lemma max_norm_add_sub_one_mem_Icc {t : ℝ} (ht : 0 ≤ t)
    (x : Metric.sphere (0 : E) 1) {Y : Submodule 𝕜 E} (y : Metric.sphere (0 : Y) 1) :
    max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1 ∈ Set.Icc (-1 : ℝ) t := by
  have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
  have hy : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.1 y.property
  have hnn : 0 ≤ max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ :=
    le_max_of_le_left (norm_nonneg _)
  refine ⟨by linarith, ?_⟩
  have h1 : ‖(x : E) + (t : 𝕜) • (y : E)‖ ≤ 1 + t := by
    calc ‖(x : E) + (t : 𝕜) • (y : E)‖ ≤ ‖(x : E)‖ + ‖(t : 𝕜) • (y : E)‖ := norm_add_le _ _
      _ = 1 + t := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht, hx, hy, mul_one]
  have h2 : ‖(x : E) - (t : 𝕜) • (y : E)‖ ≤ 1 + t := by
    calc ‖(x : E) - (t : 𝕜) • (y : E)‖ ≤ ‖(x : E)‖ + ‖(t : 𝕜) • (y : E)‖ := norm_sub_le _ _
      _ = 1 + t := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht, hx, hy, mul_one]
  linarith [max_le h1 h2]

private lemma bddBelow_inner_auc {t : ℝ} (ht : 0 ≤ t) (x : Metric.sphere (0 : E) 1)
    (Y : Submodule 𝕜 E) :
    BddBelow (insert t (Set.range fun y : Metric.sphere (0 : Y) 1 ↦
      ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1)) := by
  refine ⟨-1, ?_⟩
  rintro r (rfl | ⟨y, rfl⟩)
  · linarith
  · exact (norm_add_smul_sub_one_mem_Icc ht x y).1

private lemma bddBelow_inner_amuc {t : ℝ} (ht : 0 ≤ t) (x : Metric.sphere (0 : E) 1)
    (Y : Submodule 𝕜 E) :
    BddBelow (insert t (Set.range fun y : Metric.sphere (0 : Y) 1 ↦
      max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1)) := by
  refine ⟨-1, ?_⟩
  rintro r (rfl | ⟨y, rfl⟩)
  · linarith
  · exact (max_norm_add_sub_one_mem_Icc ht x y).1

private lemma inner_auc_mem_Icc {t : ℝ} (ht : 0 ≤ t) (x : Metric.sphere (0 : E) 1)
    (Y : Submodule 𝕜 E) :
    sInf (insert t (Set.range fun y : Metric.sphere (0 : Y) 1 ↦
      ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1)) ∈ Set.Icc (-1 : ℝ) t := by
  refine ⟨le_csInf (Set.insert_nonempty _ _) ?_, csInf_le (bddBelow_inner_auc ht x Y) (Or.inl rfl)⟩
  rintro r (rfl | ⟨y, rfl⟩)
  · linarith
  · exact (norm_add_smul_sub_one_mem_Icc ht x y).1

private lemma inner_amuc_mem_Icc {t : ℝ} (ht : 0 ≤ t) (x : Metric.sphere (0 : E) 1)
    (Y : Submodule 𝕜 E) :
    sInf (insert t (Set.range fun y : Metric.sphere (0 : Y) 1 ↦
      max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1)) ∈
      Set.Icc (-1 : ℝ) t := by
  refine ⟨le_csInf (Set.insert_nonempty _ _) ?_,
    csInf_le (bddBelow_inner_amuc ht x Y) (Or.inl rfl)⟩
  rintro r (rfl | ⟨y, rfl⟩)
  · linarith
  · exact (max_norm_add_sub_one_mem_Icc ht x y).1

private lemma middle_auc_mem_Icc {t : ℝ} (ht : 0 ≤ t) (x : Metric.sphere (0 : E) 1) :
    sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
      sInf (insert t (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
        ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1))) ∈ Set.Icc (-1 : ℝ) t := by
  let Y₀ : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} := ⟨⊤, isClosedFiniteCodim_top⟩
  refine ⟨?_, csSup_le ⟨_, ⟨Y₀, rfl⟩⟩ ?_⟩
  · exact le_csSup_of_le ⟨t, by rintro _ ⟨Y, rfl⟩; exact (inner_auc_mem_Icc ht x Y.val).2⟩
      (Set.mem_range_self Y₀) (inner_auc_mem_Icc ht x Y₀.val).1
  · rintro _ ⟨Y, rfl⟩
    exact (inner_auc_mem_Icc ht x Y.val).2

private lemma middle_amuc_mem_Icc {t : ℝ} (ht : 0 ≤ t) (x : Metric.sphere (0 : E) 1) :
    sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
      sInf (insert t (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
        max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1))) ∈
      Set.Icc (-1 : ℝ) t := by
  let Y₀ : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} := ⟨⊤, isClosedFiniteCodim_top⟩
  refine ⟨?_, csSup_le ⟨_, ⟨Y₀, rfl⟩⟩ ?_⟩
  · exact le_csSup_of_le ⟨t, by rintro _ ⟨Y, rfl⟩; exact (inner_amuc_mem_Icc ht x Y.val).2⟩
      (Set.mem_range_self Y₀) (inner_amuc_mem_Icc ht x Y₀.val).1
  · rintro _ ⟨Y, rfl⟩
    exact (inner_amuc_mem_Icc ht x Y.val).2

/-- At `t = 0`, the modulus of asymptotic uniform convexity vanishes. -/
@[simp]
theorem aucModulus_zero : aucModulus 𝕜 E 0 = 0 := by
  rw [aucModulus_def]
  have hinner (x : Metric.sphere (0 : E) 1) (Y : Submodule 𝕜 E) :
      sInf (insert (0 : ℝ) (Set.range fun y : Metric.sphere (0 : Y) 1 ↦
        ‖(x : E) + ((0 : ℝ) : 𝕜) • (y : E)‖ - 1)) = 0 := by
    refine le_antisymm (csInf_le (bddBelow_inner_auc le_rfl x Y) (Or.inl rfl))
      (le_csInf (Set.insert_nonempty _ _) ?_)
    rintro r (rfl | ⟨y, rfl⟩)
    · rfl
    · simp [mem_sphere_zero_iff_norm.1 x.property]
  simp_rw [hinner]
  have hmid :
      sSup (Set.range fun _ : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦ (0 : ℝ)) = 0 := by
    let Y₀ : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} := ⟨⊤, isClosedFiniteCodim_top⟩
    refine le_antisymm (csSup_le ⟨_, ⟨Y₀, rfl⟩⟩ ?_)
      (le_csSup ⟨0, by rintro _ ⟨_, rfl⟩; rfl⟩ ⟨Y₀, rfl⟩)
    rintro _ ⟨_, rfl⟩; rfl
  simp_rw [hmid]
  refine le_antisymm (csInf_le ⟨0, by rintro _ (rfl | ⟨_, rfl⟩) <;> rfl⟩ (Or.inl rfl))
    (le_csInf (Set.insert_nonempty _ _) ?_)
  rintro _ (rfl | ⟨_, rfl⟩) <;> rfl

/-- At `t = 0`, the modulus of asymptotic midpoint uniform convexity vanishes. -/
@[simp]
theorem amucModulus_zero : amucModulus 𝕜 E 0 = 0 := by
  rw [amucModulus_def]
  have hinner (x : Metric.sphere (0 : E) 1) (Y : Submodule 𝕜 E) :
      sInf (insert (0 : ℝ) (Set.range fun y : Metric.sphere (0 : Y) 1 ↦
        max ‖(x : E) + ((0 : ℝ) : 𝕜) • (y : E)‖
          ‖(x : E) - ((0 : ℝ) : 𝕜) • (y : E)‖ - 1)) = 0 := by
    refine le_antisymm (csInf_le (bddBelow_inner_amuc le_rfl x Y) (Or.inl rfl))
      (le_csInf (Set.insert_nonempty _ _) ?_)
    rintro r (rfl | ⟨y, rfl⟩)
    · rfl
    · simp [mem_sphere_zero_iff_norm.1 x.property]
  simp_rw [hinner]
  have hmid :
      sSup (Set.range fun _ : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦ (0 : ℝ)) = 0 := by
    let Y₀ : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} := ⟨⊤, isClosedFiniteCodim_top⟩
    refine le_antisymm (csSup_le ⟨_, ⟨Y₀, rfl⟩⟩ ?_)
      (le_csSup ⟨0, by rintro _ ⟨_, rfl⟩; rfl⟩ ⟨Y₀, rfl⟩)
    rintro _ ⟨_, rfl⟩; rfl
  simp_rw [hmid]
  refine le_antisymm (csInf_le ⟨0, by rintro _ (rfl | ⟨_, rfl⟩) <;> rfl⟩ (Or.inl rfl))
    (le_csInf (Set.insert_nonempty _ _) ?_)
  rintro _ (rfl | ⟨_, rfl⟩) <;> rfl

/-- Upper bound `aucModulus 𝕜 E t ≤ t` for all `t : ℝ`. -/
theorem aucModulus_le_self {t : ℝ} : aucModulus 𝕜 E t ≤ t := by
  rw [aucModulus_def]
  have hbdd (x : Metric.sphere (0 : E) 1) (Y : Submodule 𝕜 E) :
      BddBelow (insert t (Set.range fun y : Metric.sphere (0 : Y) 1 ↦
        ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1)) := by
    refine ⟨min (-1) t, ?_⟩
    rintro s (rfl | ⟨y, rfl⟩)
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (by linarith [norm_nonneg ((x : E) + (t : 𝕜) • (y : E))])
  refine csInf_le ⟨min (-1) t, ?_⟩ (Or.inl rfl)
  rintro r (rfl | ⟨x, rfl⟩)
  · exact min_le_right _ _
  · let Y₀ : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} := ⟨⊤, isClosedFiniteCodim_top⟩
    refine le_csSup_of_le ⟨t, ?_⟩ (Set.mem_range_self Y₀)
      (le_csInf (Set.insert_nonempty _ _) fun s hs ↦ ?_)
    · rintro _ ⟨Y, rfl⟩
      exact csInf_le (hbdd x Y.val) (Or.inl rfl)
    · rcases hs with (rfl | ⟨y, rfl⟩)
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (by linarith [norm_nonneg ((x : E) + (t : 𝕜) • (y : E))])

/-- Upper bound `amucModulus 𝕜 E t ≤ t` for all `t : ℝ`. -/
theorem amucModulus_le_self {t : ℝ} : amucModulus 𝕜 E t ≤ t := by
  rw [amucModulus_def]
  have hbdd (x : Metric.sphere (0 : E) 1) (Y : Submodule 𝕜 E) :
      BddBelow (insert t (Set.range fun y : Metric.sphere (0 : Y) 1 ↦
        max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1)) := by
    refine ⟨min (-1) t, ?_⟩
    rintro s (rfl | ⟨y, rfl⟩)
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (by
        linarith [le_max_left ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖,
          norm_nonneg ((x : E) + (t : 𝕜) • (y : E))])
  refine csInf_le ⟨min (-1) t, ?_⟩ (Or.inl rfl)
  rintro r (rfl | ⟨x, rfl⟩)
  · exact min_le_right _ _
  · let Y₀ : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} := ⟨⊤, isClosedFiniteCodim_top⟩
    refine le_csSup_of_le ⟨t, ?_⟩ (Set.mem_range_self Y₀)
      (le_csInf (Set.insert_nonempty _ _) fun s hs ↦ ?_)
    · rintro _ ⟨Y, rfl⟩
      exact csInf_le (hbdd x Y.val) (Or.inl rfl)
    · rcases hs with (rfl | ⟨y, rfl⟩)
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (by
          linarith [le_max_left ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖,
            norm_nonneg ((x : E) + (t : 𝕜) • (y : E))])

/-- Pointwise domination between the two asymptotic moduli: `aucModulus 𝕜 E t ≤ amucModulus 𝕜 E t`
for every `t ≥ 0`. -/
theorem aucModulus_le_amucModulus {t : ℝ} (ht : 0 ≤ t) :
    aucModulus 𝕜 E t ≤ amucModulus 𝕜 E t := by
  rw [aucModulus_def, amucModulus_def]
  have houter_bdd : BddBelow (insert t (Set.range fun x : Metric.sphere (0 : E) 1 ↦
      sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
        sInf (insert t (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
          ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1))))) := by
    refine ⟨-1, ?_⟩
    rintro r (rfl | ⟨x, rfl⟩)
    · linarith
    · exact (middle_auc_mem_Icc ht x).1
  refine le_csInf (Set.insert_nonempty _ _) ?_
  rintro r (rfl | ⟨x, rfl⟩)
  · exact csInf_le houter_bdd (Or.inl rfl)
  · refine (csInf_le houter_bdd (Or.inr ⟨x, rfl⟩)).trans ?_
    let Y₀ : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} := ⟨⊤, isClosedFiniteCodim_top⟩
    refine csSup_le ⟨_, ⟨Y₀, rfl⟩⟩ ?_
    rintro _ ⟨Y, rfl⟩
    refine le_csSup_of_le ⟨t, by rintro _ ⟨Y', rfl⟩; exact (inner_amuc_mem_Icc ht x Y'.val).2⟩
      (Set.mem_range_self Y) ?_
    refine le_csInf (Set.insert_nonempty _ _) ?_
    rintro s (rfl | ⟨y, rfl⟩)
    · exact csInf_le (bddBelow_inner_auc ht x Y.val) (Or.inl rfl)
    · refine (csInf_le (bddBelow_inner_auc ht x Y.val) (Or.inr ⟨y, rfl⟩)).trans ?_
      linarith [le_max_left ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖]

/-- Every asymptotically uniformly convex space is asymptotically midpoint uniformly convex. -/
instance (priority := 100) IsAsymptoticallyUniformlyConvex.toIsAsymptoticallyMidpointUniformlyConvex
    [IsAsymptoticallyUniformlyConvex 𝕜 E] :
    IsAsymptoticallyMidpointUniformlyConvex 𝕜 E where
  amucModulus_pos _ ht :=
    (IsAsymptoticallyUniformlyConvex.aucModulus_pos (𝕜 := 𝕜) (E := E) ht).trans_le
      (aucModulus_le_amucModulus ht.le)

/-- Helper criterion giving a lower bound `r ≤ aucModulus 𝕜 E t` whenever `r ≤ t` and every unit
vector admits a closed finite-codimensional subspace on whose unit sphere
`‖x + (t : 𝕜) • y‖ - 1 ≥ r`. -/
theorem le_aucModulus_of_forall {t r : ℝ} (ht : 0 ≤ t) (hrt : r ≤ t)
    (h : ∀ x : Metric.sphere (0 : E) 1,
      ∃ Y : Submodule 𝕜 E, IsClosedFiniteCodim 𝕜 Y ∧
        ∀ y : Metric.sphere (0 : Y) 1, r ≤ ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1) :
    r ≤ aucModulus 𝕜 E t := by
  rw [aucModulus_def]
  refine le_csInf (Set.insert_nonempty _ _) ?_
  rintro s (rfl | ⟨x, rfl⟩)
  · exact hrt
  · obtain ⟨Y, hY, hy⟩ := h x
    refine le_csSup_of_le ⟨t, by rintro _ ⟨Y', rfl⟩; exact (inner_auc_mem_Icc ht x Y'.val).2⟩
      (Set.mem_range_self ⟨Y, hY⟩) ?_
    refine le_csInf (Set.insert_nonempty _ _) ?_
    rintro u (rfl | ⟨y, rfl⟩)
    · exact hrt
    · exact hy y

/-- Helper criterion giving a lower bound `r ≤ amucModulus 𝕜 E t` whenever `r ≤ t` and every unit
vector admits a closed finite-codimensional subspace on whose unit sphere
`max ‖x + (t : 𝕜) • y‖ ‖x - (t : 𝕜) • y‖ - 1 ≥ r`. -/
theorem le_amucModulus_of_forall {t r : ℝ} (ht : 0 ≤ t) (hrt : r ≤ t)
    (h : ∀ x : Metric.sphere (0 : E) 1,
      ∃ Y : Submodule 𝕜 E, IsClosedFiniteCodim 𝕜 Y ∧
        ∀ y : Metric.sphere (0 : Y) 1,
          r ≤ max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1) :
    r ≤ amucModulus 𝕜 E t := by
  rw [amucModulus_def]
  refine le_csInf (Set.insert_nonempty _ _) ?_
  rintro s (rfl | ⟨x, rfl⟩)
  · exact hrt
  · obtain ⟨Y, hY, hy⟩ := h x
    refine le_csSup_of_le ⟨t, by rintro _ ⟨Y', rfl⟩; exact (inner_amuc_mem_Icc ht x Y'.val).2⟩
      (Set.mem_range_self ⟨Y, hY⟩) ?_
    refine le_csInf (Set.insert_nonempty _ _) ?_
    rintro u (rfl | ⟨y, rfl⟩)
    · exact hrt
    · exact hy y

/-- Strict lower-bound extraction from `r < aucModulus 𝕜 E t`: given any `x ∈ sphere 0 1`,
produces `Y ∈ cof(E)` such that `r < ‖x + (t : 𝕜) • y‖ - 1` for all `y ∈ sphere 0 Y 1`. -/
theorem exists_isClosedFiniteCodim_lt_of_lt_aucModulus {t r : ℝ} (ht : 0 ≤ t)
    (hlt : r < aucModulus 𝕜 E t) (x : Metric.sphere (0 : E) 1) :
    ∃ Y : Submodule 𝕜 E, IsClosedFiniteCodim 𝕜 Y ∧
      ∀ y : Metric.sphere (0 : Y) 1, r < ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1 := by
  rw [aucModulus_def] at hlt
  have houter_bdd : BddBelow (insert t (Set.range fun x' : Metric.sphere (0 : E) 1 ↦
      sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
        sInf (insert t (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
          ‖(x' : E) + (t : 𝕜) • (y : E)‖ - 1))))) := by
    refine ⟨-1, ?_⟩
    rintro s (rfl | ⟨x', rfl⟩)
    · linarith
    · exact (middle_auc_mem_Icc ht x').1
  have hsup : r < sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
      sInf (insert t (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
        ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1))) :=
    lt_of_lt_of_le hlt (csInf_le houter_bdd (Or.inr ⟨x, rfl⟩))
  have hmem : ∃ s ∈ Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
      sInf (insert t (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
        ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1)), r < s := by
    refine (lt_csSup_iff ?_ ?_).1 hsup
    · exact ⟨t, by rintro _ ⟨Y', rfl⟩; exact (inner_auc_mem_Icc ht x Y'.val).2⟩
    · exact ⟨_, ⟨⟨⊤, isClosedFiniteCodim_top⟩, rfl⟩⟩
  obtain ⟨_, ⟨Y, rfl⟩, hinf_gt⟩ := hmem
  refine ⟨Y.val, Y.property, fun y ↦ ?_⟩
  exact lt_of_lt_of_le hinf_gt (csInf_le (bddBelow_inner_auc ht x Y.val) (Or.inr ⟨y, rfl⟩))

/-- Strict lower-bound extraction from `r < amucModulus 𝕜 E t`: given any `x ∈ sphere 0 1`,
produces `Y ∈ cof(E)` such that `r < max ‖x + (t : 𝕜) • y‖ ‖x - (t : 𝕜) • y‖ - 1` for all
`y ∈ sphere 0 Y 1`. -/
theorem exists_isClosedFiniteCodim_lt_of_lt_amucModulus {t r : ℝ} (ht : 0 ≤ t)
    (hlt : r < amucModulus 𝕜 E t) (x : Metric.sphere (0 : E) 1) :
    ∃ Y : Submodule 𝕜 E, IsClosedFiniteCodim 𝕜 Y ∧
      ∀ y : Metric.sphere (0 : Y) 1,
        r < max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1 := by
  rw [amucModulus_def] at hlt
  have houter_bdd : BddBelow (insert t (Set.range fun x' : Metric.sphere (0 : E) 1 ↦
      sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
        sInf (insert t (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
          max ‖(x' : E) + (t : 𝕜) • (y : E)‖ ‖(x' : E) - (t : 𝕜) • (y : E)‖ - 1))))) := by
    refine ⟨-1, ?_⟩
    rintro s (rfl | ⟨x', rfl⟩)
    · linarith
    · exact (middle_amuc_mem_Icc ht x').1
  have hsup : r < sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
      sInf (insert t (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
        max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1))) :=
    lt_of_lt_of_le hlt (csInf_le houter_bdd (Or.inr ⟨x, rfl⟩))
  have hmem : ∃ s ∈ Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
      sInf (insert t (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
        max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1)), r < s := by
    refine (lt_csSup_iff ?_ ?_).1 hsup
    · exact ⟨t, by rintro _ ⟨Y', rfl⟩; exact (inner_amuc_mem_Icc ht x Y'.val).2⟩
    · exact ⟨_, ⟨⟨⊤, isClosedFiniteCodim_top⟩, rfl⟩⟩
  obtain ⟨_, ⟨Y, rfl⟩, hinf_gt⟩ := hmem
  refine ⟨Y.val, Y.property, fun y ↦ ?_⟩
  exact lt_of_lt_of_le hinf_gt (csInf_le (bddBelow_inner_amuc ht x Y.val) (Or.inr ⟨y, rfl⟩))

private lemma sInf_insert_eq_of_forall_le {t : ℝ} {S : Set ℝ} (hne : S.Nonempty)
    (hle : ∀ s ∈ S, s ≤ t) : sInf (insert t S) = sInf S := by
  rcases hne with ⟨s₀, hs₀⟩
  by_cases hbdd : BddBelow S
  · rw [csInf_insert hbdd ⟨s₀, hs₀⟩]
    exact min_eq_right ((csInf_le hbdd hs₀).trans (hle s₀ hs₀))
  · have hbdd' : ¬ BddBelow (insert t S) := fun h ↦ hbdd (h.mono (Set.subset_insert t S))
    rw [Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow hbdd']

end ModulusProperties

section NormedModulusProperties

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On any infinite-dimensional normed space, `aucModulus 𝕜 E t` equals the un-inserted
infimum--supremum--infimum formula for every `t ≥ 0`. -/
theorem aucModulus_eq_of_not_finiteDimensional (hinf : ¬ FiniteDimensional 𝕜 E)
    {t : ℝ} (ht : 0 ≤ t) :
    aucModulus 𝕜 E t =
      sInf (Set.range fun x : Metric.sphere (0 : E) 1 ↦
        sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
          sInf (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
            ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1))) := by
  rw [aucModulus_def]
  have hinner (x : Metric.sphere (0 : E) 1)
      (Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y}) :
      sInf (insert t (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
        ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1)) =
      sInf (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
        ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1) := by
    obtain ⟨y₀, hy₀⟩ := Y.property.sphere_nonempty hinf
    exact sInf_insert_eq_of_forall_le ⟨_, ⟨⟨y₀, hy₀⟩, rfl⟩⟩
      (by rintro _ ⟨y, rfl⟩; exact (norm_add_smul_sub_one_mem_Icc ht x y).2)
  simp_rw [hinner]
  obtain ⟨x₀, hx₀⟩ := (isClosedFiniteCodim_top (𝕜 := 𝕜) (E := E)).sphere_nonempty hinf
  have hx₀' : (x₀ : E) ∈ Metric.sphere (0 : E) 1 := by
    simpa [mem_sphere_zero_iff_norm] using hx₀
  refine sInf_insert_eq_of_forall_le ⟨_, ⟨⟨(x₀ : E), hx₀'⟩, rfl⟩⟩ ?_
  rintro _ ⟨x, rfl⟩
  let Y₀ : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} := ⟨⊤, isClosedFiniteCodim_top⟩
  refine csSup_le ⟨_, ⟨Y₀, rfl⟩⟩ ?_
  rintro _ ⟨Y, rfl⟩
  obtain ⟨y₀, hy₀⟩ := Y.property.sphere_nonempty hinf
  exact csInf_le_of_le
    ⟨-1, by rintro _ ⟨y, rfl⟩; exact (norm_add_smul_sub_one_mem_Icc ht x y).1⟩
    (Set.mem_range_self ⟨y₀, hy₀⟩) (norm_add_smul_sub_one_mem_Icc ht x ⟨y₀, hy₀⟩).2

/-- On any infinite-dimensional normed space, `amucModulus 𝕜 E t` equals the un-inserted
infimum--supremum--infimum formula for every `t ≥ 0`. -/
theorem amucModulus_eq_of_not_finiteDimensional (hinf : ¬ FiniteDimensional 𝕜 E)
    {t : ℝ} (ht : 0 ≤ t) :
    amucModulus 𝕜 E t =
      sInf (Set.range fun x : Metric.sphere (0 : E) 1 ↦
        sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
          sInf (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
            max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1))) := by
  rw [amucModulus_def]
  have hinner (x : Metric.sphere (0 : E) 1)
      (Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y}) :
      sInf (insert t (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
        max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1)) =
      sInf (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
        max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1) := by
    obtain ⟨y₀, hy₀⟩ := Y.property.sphere_nonempty hinf
    exact sInf_insert_eq_of_forall_le ⟨_, ⟨⟨y₀, hy₀⟩, rfl⟩⟩
      (by rintro _ ⟨y, rfl⟩; exact (max_norm_add_sub_one_mem_Icc ht x y).2)
  simp_rw [hinner]
  obtain ⟨x₀, hx₀⟩ := (isClosedFiniteCodim_top (𝕜 := 𝕜) (E := E)).sphere_nonempty hinf
  have hx₀' : (x₀ : E) ∈ Metric.sphere (0 : E) 1 := by
    simpa [mem_sphere_zero_iff_norm] using hx₀
  refine sInf_insert_eq_of_forall_le ⟨_, ⟨⟨(x₀ : E), hx₀'⟩, rfl⟩⟩ ?_
  rintro _ ⟨x, rfl⟩
  let Y₀ : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} := ⟨⊤, isClosedFiniteCodim_top⟩
  refine csSup_le ⟨_, ⟨Y₀, rfl⟩⟩ ?_
  rintro _ ⟨Y, rfl⟩
  obtain ⟨y₀, hy₀⟩ := Y.property.sphere_nonempty hinf
  exact csInf_le_of_le
    ⟨-1, by rintro _ ⟨y, rfl⟩; exact (max_norm_add_sub_one_mem_Icc ht x y).1⟩
    (Set.mem_range_self ⟨y₀, hy₀⟩) (max_norm_add_sub_one_mem_Icc ht x ⟨y₀, hy₀⟩).2

/-- Strict upper-bound extraction from `aucModulus 𝕜 E t < r` on an infinite-dimensional normed
space: produces `x ∈ sphere 0 1` such that every `Y ∈ cof(E)` contains `y ∈ sphere 0 Y 1` with
`‖x + (t : 𝕜) • y‖ - 1 < r`. -/
theorem exists_forall_exists_lt_of_aucModulus_lt (hinf : ¬ FiniteDimensional 𝕜 E)
    {t r : ℝ} (ht : 0 ≤ t) (hlt : aucModulus 𝕜 E t < r) :
    ∃ x : Metric.sphere (0 : E) 1,
      ∀ Y : Submodule 𝕜 E, IsClosedFiniteCodim 𝕜 Y →
        ∃ y : Metric.sphere (0 : Y) 1, ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1 < r := by
  rw [aucModulus_eq_of_not_finiteDimensional hinf ht] at hlt
  obtain ⟨x₀, hx₀⟩ := (isClosedFiniteCodim_top (𝕜 := 𝕜) (E := E)).sphere_nonempty hinf
  have hx₀' : (x₀ : E) ∈ Metric.sphere (0 : E) 1 := by
    simpa [mem_sphere_zero_iff_norm] using hx₀
  have houter_ne : (Set.range fun x : Metric.sphere (0 : E) 1 ↦
      sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
        sInf (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
          ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1))).Nonempty :=
    ⟨_, ⟨⟨(x₀ : E), hx₀'⟩, rfl⟩⟩
  have houter_bdd : BddBelow (Set.range fun x : Metric.sphere (0 : E) 1 ↦
      sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
        sInf (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
          ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1))) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨x, rfl⟩
    let Y₀ : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} := ⟨⊤, isClosedFiniteCodim_top⟩
    obtain ⟨z₀, hz₀⟩ := (isClosedFiniteCodim_top (𝕜 := 𝕜) (E := E)).sphere_nonempty hinf
    let g : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} → ℝ := fun Y ↦
      sInf (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
        ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1)
    change -1 ≤ sSup (Set.range g)
    have hg_bdd : BddAbove (Set.range g) := by
      refine ⟨t, ?_⟩
      rintro _ ⟨Y', rfl⟩
      obtain ⟨w₀, hw₀⟩ := Y'.property.sphere_nonempty hinf
      exact csInf_le_of_le
        ⟨-1, by rintro _ ⟨y, rfl⟩; exact (norm_add_smul_sub_one_mem_Icc ht x y).1⟩
        ⟨⟨w₀, hw₀⟩, rfl⟩ (norm_add_smul_sub_one_mem_Icc ht x ⟨w₀, hw₀⟩).2
    have hY₀ : -1 ≤ g Y₀ :=
      le_csInf ⟨_, ⟨(⟨z₀, hz₀⟩ : Metric.sphere (0 : Y₀.val) 1), rfl⟩⟩
        (by rintro _ ⟨y, rfl⟩; exact (norm_add_smul_sub_one_mem_Icc ht x y).1)
    exact le_csSup_of_le hg_bdd ⟨Y₀, rfl⟩ hY₀
  obtain ⟨_, ⟨x, rfl⟩, hx_lt⟩ := (csInf_lt_iff houter_bdd houter_ne).1 hlt
  refine ⟨x, fun Y hY ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := hY.sphere_nonempty hinf
  have hinner_ne : (Set.range fun y : Metric.sphere (0 : Y) 1 ↦
      ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1).Nonempty := ⟨_, ⟨⟨y₀, hy₀⟩, rfl⟩⟩
  have hinner_bdd : BddBelow (Set.range fun y : Metric.sphere (0 : Y) 1 ↦
      ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1) :=
    ⟨-1, by rintro _ ⟨y, rfl⟩; exact (norm_add_smul_sub_one_mem_Icc ht x y).1⟩
  have hmid_bdd : BddAbove (Set.range fun Y' : {Y' : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y'} ↦
      sInf (Set.range fun y : Metric.sphere (0 : Y'.val) 1 ↦
        ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1)) := by
    refine ⟨t, ?_⟩
    rintro _ ⟨Y', rfl⟩
    obtain ⟨z₀, hz₀⟩ := Y'.property.sphere_nonempty hinf
    exact csInf_le_of_le
      ⟨-1, by rintro _ ⟨y, rfl⟩; exact (norm_add_smul_sub_one_mem_Icc ht x y).1⟩
      ⟨⟨z₀, hz₀⟩, rfl⟩ (norm_add_smul_sub_one_mem_Icc ht x ⟨z₀, hz₀⟩).2
  have hinf_lt : sInf (Set.range fun y : Metric.sphere (0 : Y) 1 ↦
      ‖(x : E) + (t : 𝕜) • (y : E)‖ - 1) < r :=
    (le_csSup hmid_bdd ⟨⟨Y, hY⟩, rfl⟩).trans_lt hx_lt
  obtain ⟨_, ⟨y, rfl⟩, hy_lt⟩ := (csInf_lt_iff hinner_bdd hinner_ne).1 hinf_lt
  exact ⟨y, hy_lt⟩

/-- Strict upper-bound extraction from `amucModulus 𝕜 E t < r` on an infinite-dimensional normed
space: produces `x ∈ sphere 0 1` such that every `Y ∈ cof(E)` contains `y ∈ sphere 0 Y 1` with
`max ‖x + (t : 𝕜) • y‖ ‖x - (t : 𝕜) • y‖ - 1 < r`. -/
theorem exists_forall_exists_lt_of_amucModulus_lt (hinf : ¬ FiniteDimensional 𝕜 E)
    {t r : ℝ} (ht : 0 ≤ t) (hlt : amucModulus 𝕜 E t < r) :
    ∃ x : Metric.sphere (0 : E) 1,
      ∀ Y : Submodule 𝕜 E, IsClosedFiniteCodim 𝕜 Y →
        ∃ y : Metric.sphere (0 : Y) 1,
          max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1 < r := by
  rw [amucModulus_eq_of_not_finiteDimensional hinf ht] at hlt
  obtain ⟨x₀, hx₀⟩ := (isClosedFiniteCodim_top (𝕜 := 𝕜) (E := E)).sphere_nonempty hinf
  have hx₀' : (x₀ : E) ∈ Metric.sphere (0 : E) 1 := by
    simpa [mem_sphere_zero_iff_norm] using hx₀
  have houter_ne : (Set.range fun x : Metric.sphere (0 : E) 1 ↦
      sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
        sInf (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
          max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1))).Nonempty :=
    ⟨_, ⟨⟨(x₀ : E), hx₀'⟩, rfl⟩⟩
  have houter_bdd : BddBelow (Set.range fun x : Metric.sphere (0 : E) 1 ↦
      sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
        sInf (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
          max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1))) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨x, rfl⟩
    let Y₀ : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} := ⟨⊤, isClosedFiniteCodim_top⟩
    obtain ⟨z₀, hz₀⟩ := (isClosedFiniteCodim_top (𝕜 := 𝕜) (E := E)).sphere_nonempty hinf
    let g : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} → ℝ := fun Y ↦
      sInf (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
        max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1)
    change -1 ≤ sSup (Set.range g)
    have hg_bdd : BddAbove (Set.range g) := by
      refine ⟨t, ?_⟩
      rintro _ ⟨Y', rfl⟩
      obtain ⟨w₀, hw₀⟩ := Y'.property.sphere_nonempty hinf
      exact csInf_le_of_le
        ⟨-1, by rintro _ ⟨y, rfl⟩; exact (max_norm_add_sub_one_mem_Icc ht x y).1⟩
        ⟨⟨w₀, hw₀⟩, rfl⟩ (max_norm_add_sub_one_mem_Icc ht x ⟨w₀, hw₀⟩).2
    have hY₀ : -1 ≤ g Y₀ :=
      le_csInf ⟨_, ⟨(⟨z₀, hz₀⟩ : Metric.sphere (0 : Y₀.val) 1), rfl⟩⟩
        (by rintro _ ⟨y, rfl⟩; exact (max_norm_add_sub_one_mem_Icc ht x y).1)
    exact le_csSup_of_le hg_bdd ⟨Y₀, rfl⟩ hY₀
  obtain ⟨_, ⟨x, rfl⟩, hx_lt⟩ := (csInf_lt_iff houter_bdd houter_ne).1 hlt
  refine ⟨x, fun Y hY ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := hY.sphere_nonempty hinf
  have hinner_ne : (Set.range fun y : Metric.sphere (0 : Y) 1 ↦
      max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1).Nonempty :=
    ⟨_, ⟨⟨y₀, hy₀⟩, rfl⟩⟩
  have hinner_bdd : BddBelow (Set.range fun y : Metric.sphere (0 : Y) 1 ↦
      max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1) :=
    ⟨-1, by rintro _ ⟨y, rfl⟩; exact (max_norm_add_sub_one_mem_Icc ht x y).1⟩
  have hmid_bdd : BddAbove (Set.range fun Y' : {Y' : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y'} ↦
      sInf (Set.range fun y : Metric.sphere (0 : Y'.val) 1 ↦
        max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1)) := by
    refine ⟨t, ?_⟩
    rintro _ ⟨Y', rfl⟩
    obtain ⟨z₀, hz₀⟩ := Y'.property.sphere_nonempty hinf
    exact csInf_le_of_le
      ⟨-1, by rintro _ ⟨y, rfl⟩; exact (max_norm_add_sub_one_mem_Icc ht x y).1⟩
      ⟨⟨z₀, hz₀⟩, rfl⟩ (max_norm_add_sub_one_mem_Icc ht x ⟨z₀, hz₀⟩).2
  have hinf_lt : sInf (Set.range fun y : Metric.sphere (0 : Y) 1 ↦
      max ‖(x : E) + (t : 𝕜) • (y : E)‖ ‖(x : E) - (t : 𝕜) • (y : E)‖ - 1) < r :=
    (le_csSup hmid_bdd ⟨⟨Y, hY⟩, rfl⟩).trans_lt hx_lt
  obtain ⟨_, ⟨y, rfl⟩, hy_lt⟩ := (csInf_lt_iff hinner_bdd hinner_ne).1 hinf_lt
  exact ⟨y, hy_lt⟩

end NormedModulusProperties

section FiniteDimModuli

/-- On a finite-dimensional normed space, `aucModulus 𝕜 E t = t` for all `t ≥ 0`. -/
theorem aucModulus_of_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] {t : ℝ} (ht : 0 ≤ t) :
    aucModulus 𝕜 E t = t := by
  refine le_antisymm aucModulus_le_self ?_
  refine le_aucModulus_of_forall ht le_rfl fun _ ↦ ⟨⊥, isClosedFiniteCodim_bot, fun y ↦ ?_⟩
  have hy0 : (y : E) = 0 := (Submodule.mem_bot 𝕜).1 y.val.property
  have hy1 : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.1 y.property
  rw [hy0, norm_zero] at hy1
  exact absurd hy1 zero_ne_one

/-- On a finite-dimensional normed space, `amucModulus 𝕜 E t = t` for all `t ≥ 0`. -/
theorem amucModulus_of_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] {t : ℝ} (ht : 0 ≤ t) :
    amucModulus 𝕜 E t = t := by
  refine le_antisymm amucModulus_le_self ?_
  refine le_amucModulus_of_forall ht le_rfl fun _ ↦ ⟨⊥, isClosedFiniteCodim_bot, fun y ↦ ?_⟩
  have hy0 : (y : E) = 0 := (Submodule.mem_bot 𝕜).1 y.val.property
  have hy1 : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.1 y.property
  rw [hy0, norm_zero] at hy1
  exact absurd hy1 zero_ne_one

end FiniteDimModuli

section FiniteDimAndUniformConvex

/-- Every finite-dimensional normed space is asymptotically uniformly convex. -/
instance (priority := 90) FiniteDimensional.toIsAsymptoticallyUniformlyConvex
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] : IsAsymptoticallyUniformlyConvex 𝕜 E where
  aucModulus_pos t ht := by rwa [aucModulus_of_finiteDimensional ht.le]

/-- Every uniformly convex normed space over `ℝ` or `ℂ` is asymptotically uniformly convex. -/
instance (priority := 90) UniformConvexSpace.toIsAsymptoticallyUniformlyConvex
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [UniformConvexSpace E] :
    IsAsymptoticallyUniformlyConvex 𝕜 E where
  aucModulus_pos t ht := by
    let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    let : IsScalarTower ℝ 𝕜 E := RestrictScalars.isScalarTower ℝ 𝕜 E
    obtain ⟨δ, hδ, huc⟩ := exists_forall_sphere_dist_add_le_two_sub E (half_pos ht)
    have hδ_pos : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
    set η : ℝ := min (t / 2) (min δ (1 / 2) / 2)
    have hη_pos : 0 < η := lt_min (half_pos ht) (half_pos hδ_pos)
    refine hη_pos.trans_le
      (le_aucModulus_of_forall ht.le ((min_le_left (t / 2) _).trans (half_le_self ht.le))
        fun x ↦ ?_)
    have hx_norm : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
    obtain ⟨f, hf_norm, hfx⟩ :=
      exists_dual_vector 𝕜 (x : E) (norm_ne_zero_iff.1 (by simp [hx_norm]))
    refine ⟨LinearMap.ker (f : E →ₗ[𝕜] 𝕜), isClosedFiniteCodim_ker f, fun y ↦ ?_⟩
    have hy_norm : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.1 y.property
    have hfy : f (y : E) = 0 := LinearMap.mem_ker.1 y.val.property
    set z : E := (x : E) + (t : 𝕜) • (y : E)
    have hz_ge : 1 ≤ ‖z‖ := by
      have hf1 : f z = (1 : 𝕜) := by simp [z, hfx, hx_norm, hfy]
      have hle : ‖f z‖ ≤ ‖f‖ * ‖z‖ := f.le_opNorm z
      rw [hf1, norm_one, hf_norm, one_mul] at hle
      exact hle
    by_contra! hlt
    have hz_lt : ‖z‖ < 1 + η := by linarith
    set w : E := ((‖z‖⁻¹ : ℝ) : 𝕜) • z
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_of_nonneg (by linarith),
        inv_mul_cancel₀ (by linarith)]
    have hnorm_sub_ge : t / 2 ≤ ‖(x : E) - w‖ := by
      have hsub : (x : E) - w = -((t : 𝕜) • (y : E)) + (z - w) := by
        simp only [z]
        abel
      have hzw : ‖z - w‖ = ‖z‖ - 1 := by
        have h1 : z - w = ((‖z‖ - 1 : ℝ) : 𝕜) • w := by
          have hcoeff : (1 - ‖z‖⁻¹ : ℝ) = (‖z‖ - 1) * ‖z‖⁻¹ := by
            have hne : ‖z‖ ≠ 0 := by linarith
            field_simp
          dsimp only [w]
          rw [smul_smul, ← RCLike.ofReal_mul, ← hcoeff]
          nth_rw 1 [← one_smul 𝕜 z]
          rw [← sub_smul, RCLike.ofReal_sub, RCLike.ofReal_one]
        rw [h1, norm_smul, hw_norm, mul_one, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
      have htri : ‖-((t : 𝕜) • (y : E))‖ ≤ ‖(x : E) - w‖ + ‖z - w‖ := by
        calc ‖-((t : 𝕜) • (y : E))‖ = ‖((x : E) - w) - (z - w)‖ := by rw [hsub]; abel_nf
          _ ≤ ‖(x : E) - w‖ + ‖z - w‖ := norm_sub_le _ _
      rw [norm_neg, norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht.le, hy_norm, mul_one,
        hzw] at htri
      linarith [min_le_left (t / 2) (min δ (1 / 2) / 2)]
    have huc_le := huc hx_norm hw_norm hnorm_sub_ge
    have hfw : f w = ((‖z‖⁻¹ : ℝ) : 𝕜) := by
      have hf1 : f z = (1 : 𝕜) := by simp [z, hfx, hx_norm, hfy]
      dsimp only [w]
      rw [map_smul, hf1, smul_eq_mul, mul_one]
    have hfx_eq : f (x : E) = (1 : 𝕜) := by simpa [hx_norm] using hfx
    have hnorm_ge : 1 + ‖z‖⁻¹ ≤ ‖(x : E) + w‖ := by
      have hle : ‖f ((x : E) + w)‖ ≤ ‖f‖ * ‖(x : E) + w‖ := f.le_opNorm _
      rw [map_add, hfx_eq, hfw, hf_norm, one_mul, ← RCLike.ofReal_one,
        ← RCLike.ofReal_add, RCLike.norm_ofReal, abs_of_nonneg (by positivity)] at hle
      exact hle
    have hη_delta : η ≤ δ / 2 := by
      linarith [min_le_right (t / 2) (min δ (1 / 2) / 2), min_le_left δ (1 / 2)]
    have hη_half : η ≤ 1 / 4 := by
      linarith [min_le_right (t / 2) (min δ (1 / 2) / 2), min_le_right δ (1 / 2)]
    have hinv_gt : 1 - η ≤ ‖z‖⁻¹ := by
      have hpos : 0 < ‖z‖ := by linarith
      rw [le_inv_comm₀ (by linarith) hpos, inv_eq_one_div, le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg η]
    linarith

end FiniteDimAndUniformConvex

namespace LinearIsometryEquiv

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma isClosedFiniteCodim_map (e : E ≃ₗᵢ[𝕜] F) {Y : Submodule 𝕜 E}
    (hY : IsClosedFiniteCodim 𝕜 Y) : IsClosedFiniteCodim 𝕜 (Y.map e.toLinearMap) := by
  refine ⟨?_, ?_⟩
  · have himg : ((Y.map e.toLinearMap : Submodule 𝕜 F) : Set F) = e.symm ⁻¹' (Y : Set E) := by
      ext y
      simp only [Submodule.map_coe, LinearIsometryEquiv.coe_toLinearEquiv,
        LinearEquiv.coe_toLinearMap, Set.mem_image, SetLike.mem_coe, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx, fun hy ↦ ⟨e.symm y, hy, by simp⟩⟩
    rw [himg]
    exact hY.1.preimage e.symm.continuous
  · let qEquiv : (E ⧸ Y) ≃ₗ[𝕜] (F ⧸ Y.map e.toLinearMap) :=
      Submodule.Quotient.equiv Y (Y.map e.toLinearMap) e.toLinearEquiv rfl
    have : FiniteDimensional 𝕜 (E ⧸ Y) := hY.2
    exact qEquiv.finiteDimensional

private lemma aucModulus_le_of_linearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) {t : ℝ} (ht : 0 ≤ t) :
    aucModulus 𝕜 E t ≤ aucModulus 𝕜 F t := by
  rw [aucModulus_def, aucModulus_def]
  have houter_bdd : BddBelow (insert t (Set.range fun x₀ : Metric.sphere (0 : E) 1 ↦
      sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
        sInf (insert t (Set.range fun y₀ : Metric.sphere (0 : Y.val) 1 ↦
          ‖(x₀ : E) + (t : 𝕜) • (y₀ : E)‖ - 1))))) := by
    refine ⟨-1, ?_⟩
    rintro s (rfl | ⟨x₀, rfl⟩)
    · linarith
    · exact (middle_auc_mem_Icc ht x₀).1
  refine le_csInf (Set.insert_nonempty _ _) ?_
  rintro r (rfl | ⟨x, rfl⟩)
  · exact csInf_le houter_bdd (Or.inl rfl)
  · have hx1 : ‖(x : F)‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
    let x₀ : Metric.sphere (0 : E) 1 := ⟨e.symm x, mem_sphere_zero_iff_norm.2 (by simp [hx1])⟩
    refine (csInf_le houter_bdd (Or.inr ⟨x₀, rfl⟩)).trans ?_
    let Y₀ : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} := ⟨⊤, isClosedFiniteCodim_top⟩
    refine csSup_le ⟨_, ⟨Y₀, rfl⟩⟩ ?_
    rintro _ ⟨Y, rfl⟩
    let Y' : {Y' : Submodule 𝕜 F // IsClosedFiniteCodim 𝕜 Y'} :=
      ⟨Y.val.map e.toLinearMap, isClosedFiniteCodim_map e Y.property⟩
    refine le_csSup_of_le ⟨t, by rintro _ ⟨Z, rfl⟩; exact (inner_auc_mem_Icc ht x Z.val).2⟩
      (Set.mem_range_self Y') ?_
    refine le_csInf (Set.insert_nonempty _ _) ?_
    rintro s (rfl | ⟨y, rfl⟩)
    · exact csInf_le (bddBelow_inner_auc ht x₀ Y.val) (Or.inl rfl)
    · have hy_mem : e.symm (y : F) ∈ Y.val := by
        rcases Submodule.mem_map.1 y.val.property with ⟨z, hz, hzy⟩
        simpa [← hzy] using hz
      have hy1 : ‖(y : F)‖ = 1 := mem_sphere_zero_iff_norm.1 y.property
      let y₀ : Metric.sphere (0 : Y.val) 1 :=
        ⟨⟨e.symm (y : F), hy_mem⟩, mem_sphere_zero_iff_norm.2 (by simp [hy1])⟩
      refine (csInf_le (bddBelow_inner_auc ht x₀ Y.val) (Or.inr ⟨y₀, rfl⟩)).trans_eq ?_
      have hnorm : ‖(x₀ : E) + (t : 𝕜) • (y₀ : E)‖ = ‖(x : F) + (t : 𝕜) • (y : F)‖ := by
        calc ‖(x₀ : E) + (t : 𝕜) • (y₀ : E)‖
            = ‖e ((x₀ : E) + (t : 𝕜) • (y₀ : E))‖ := (e.norm_map _).symm
          _ = ‖(x : F) + (t : 𝕜) • (y : F)‖ := by simp [x₀, y₀, map_add]
      dsimp only
      rw [hnorm]

private lemma amucModulus_le_of_linearIsometryEquiv (e : E ≃ₗᵢ[𝕜] F) {t : ℝ} (ht : 0 ≤ t) :
    amucModulus 𝕜 E t ≤ amucModulus 𝕜 F t := by
  rw [amucModulus_def, amucModulus_def]
  have houter_bdd : BddBelow (insert t (Set.range fun x₀ : Metric.sphere (0 : E) 1 ↦
      sSup (Set.range fun Y : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} ↦
        sInf (insert t (Set.range fun y₀ : Metric.sphere (0 : Y.val) 1 ↦
          max ‖(x₀ : E) + (t : 𝕜) • (y₀ : E)‖ ‖(x₀ : E) - (t : 𝕜) • (y₀ : E)‖ - 1))))) := by
    refine ⟨-1, ?_⟩
    rintro s (rfl | ⟨x₀, rfl⟩)
    · linarith
    · exact (middle_amuc_mem_Icc ht x₀).1
  refine le_csInf (Set.insert_nonempty _ _) ?_
  rintro r (rfl | ⟨x, rfl⟩)
  · exact csInf_le houter_bdd (Or.inl rfl)
  · have hx1 : ‖(x : F)‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
    let x₀ : Metric.sphere (0 : E) 1 := ⟨e.symm x, mem_sphere_zero_iff_norm.2 (by simp [hx1])⟩
    refine (csInf_le houter_bdd (Or.inr ⟨x₀, rfl⟩)).trans ?_
    let Y₀ : {Y : Submodule 𝕜 E // IsClosedFiniteCodim 𝕜 Y} := ⟨⊤, isClosedFiniteCodim_top⟩
    refine csSup_le ⟨_, ⟨Y₀, rfl⟩⟩ ?_
    rintro _ ⟨Y, rfl⟩
    let Y' : {Y' : Submodule 𝕜 F // IsClosedFiniteCodim 𝕜 Y'} :=
      ⟨Y.val.map e.toLinearMap, isClosedFiniteCodim_map e Y.property⟩
    refine le_csSup_of_le ⟨t, by rintro _ ⟨Z, rfl⟩; exact (inner_amuc_mem_Icc ht x Z.val).2⟩
      (Set.mem_range_self Y') ?_
    refine le_csInf (Set.insert_nonempty _ _) ?_
    rintro s (rfl | ⟨y, rfl⟩)
    · exact csInf_le (bddBelow_inner_amuc ht x₀ Y.val) (Or.inl rfl)
    · have hy_mem : e.symm (y : F) ∈ Y.val := by
        rcases Submodule.mem_map.1 y.val.property with ⟨z, hz, hzy⟩
        simpa [← hzy] using hz
      have hy1 : ‖(y : F)‖ = 1 := mem_sphere_zero_iff_norm.1 y.property
      let y₀ : Metric.sphere (0 : Y.val) 1 :=
        ⟨⟨e.symm (y : F), hy_mem⟩, mem_sphere_zero_iff_norm.2 (by simp [hy1])⟩
      refine (csInf_le (bddBelow_inner_amuc ht x₀ Y.val) (Or.inr ⟨y₀, rfl⟩)).trans_eq ?_
      have hnorm1 : ‖(x₀ : E) + (t : 𝕜) • (y₀ : E)‖ = ‖(x : F) + (t : 𝕜) • (y : F)‖ := by
        calc ‖(x₀ : E) + (t : 𝕜) • (y₀ : E)‖
            = ‖e ((x₀ : E) + (t : 𝕜) • (y₀ : E))‖ := (e.norm_map _).symm
          _ = ‖(x : F) + (t : 𝕜) • (y : F)‖ := by simp [x₀, y₀, map_add]
      have hnorm2 : ‖(x₀ : E) - (t : 𝕜) • (y₀ : E)‖ = ‖(x : F) - (t : 𝕜) • (y : F)‖ := by
        calc ‖(x₀ : E) - (t : 𝕜) • (y₀ : E)‖
            = ‖e ((x₀ : E) - (t : 𝕜) • (y₀ : E))‖ := (e.norm_map _).symm
          _ = ‖(x : F) - (t : 𝕜) • (y : F)‖ := by simp [x₀, y₀, map_sub]
      dsimp only
      rw [hnorm1, hnorm2]

/-- Linear isometric equivalences preserve `aucModulus` for all `t ≥ 0`. -/
theorem aucModulus_eq (e : E ≃ₗᵢ[𝕜] F) {t : ℝ} (ht : 0 ≤ t) :
    aucModulus 𝕜 E t = aucModulus 𝕜 F t :=
  le_antisymm (aucModulus_le_of_linearIsometryEquiv e ht)
    (aucModulus_le_of_linearIsometryEquiv e.symm ht)

/-- Linear isometric equivalences preserve `amucModulus` for all `t ≥ 0`. -/
theorem amucModulus_eq (e : E ≃ₗᵢ[𝕜] F) {t : ℝ} (ht : 0 ≤ t) :
    amucModulus 𝕜 E t = amucModulus 𝕜 F t :=
  le_antisymm (amucModulus_le_of_linearIsometryEquiv e ht)
    (amucModulus_le_of_linearIsometryEquiv e.symm ht)

/-- Linear isometric equivalences preserve asymptotic uniform convexity. -/
theorem isAsymptoticallyUniformlyConvex_iff (e : E ≃ₗᵢ[𝕜] F) :
    IsAsymptoticallyUniformlyConvex 𝕜 E ↔ IsAsymptoticallyUniformlyConvex 𝕜 F := by
  simp only [AsymptoticConvexity.isAsymptoticallyUniformlyConvex_iff]
  exact ⟨fun h t ht ↦ aucModulus_eq e ht.le ▸ h ht,
    fun h t ht ↦ aucModulus_eq e ht.le ▸ h ht⟩

/-- Linear isometric equivalences preserve asymptotic midpoint uniform convexity. -/
theorem isAsymptoticallyMidpointUniformlyConvex_iff (e : E ≃ₗᵢ[𝕜] F) :
    IsAsymptoticallyMidpointUniformlyConvex 𝕜 E ↔
      IsAsymptoticallyMidpointUniformlyConvex 𝕜 F := by
  simp only [AsymptoticConvexity.isAsymptoticallyMidpointUniformlyConvex_iff]
  exact ⟨fun h t ht ↦ amucModulus_eq e ht.le ▸ h ht,
    fun h t ht ↦ amucModulus_eq e ht.le ▸ h ht⟩

end LinearIsometryEquiv

end PaperLib.NormedSpace.AsymptoticConvexity
