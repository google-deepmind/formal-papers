module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.Sobolev.HilbertSpace.TensorHS
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
import PaperLib.Analysis.Sobolev.WkpReflexive
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Integer-Order Hilbert--Sobolev Spaces `SobolevHk` and `SobolevHk0`
Constructs the canonical integer-order real Hilbert--Sobolev space $H^k(\Omega)$
(`Sobolev.SobolevHk`) and its zero-trace subspace $H^k_0(\Omega)$ (`Sobolev.SobolevHk0`) on an open
subset $\Omega$ of a finite-dimensional real inner product space $E$:

* `Sobolev.Wkp.iteratedGradientHSL`: weak `(j+1)`-st iterated gradient valued in `L²(Ω; HS)`.
* `Sobolev.SobolevHk` and `Sobolev.SobolevHk0`: Hilbert--Sobolev spaces with
  `InnerProductSpace ℝ`, completeness, second-countability, separability, and continuous linear
  equivalence `toWkpCLE`/`ofWkpCLE` to `Wkp volume Ω 2 k`, exact isometry at orders `0` and `1`,
  explicit norm comparison bounds, infinite-dimensionality, and countable Hilbert bases
  `SobolevHk.exists_hilbertBasis_nat`.
* Canonical operators: `valueL`, `castLEL`, `lineDerivL`, `partialDerivL`, `laplacianL`,
  `ofContDiffOn`, `ofTestFunctionL`.
* Smooth density up to the boundary on bounded Lipschitz domains
  (`denseRange_ofTestFunctionL`, `denseRange_ofTestFunctionL_of_isBoundedLipschitzDomain`),
  weak lower semicontinuity of the norm (`norm_le_liminf_of_tendsto_toWeakSpace`), and weak
  sequential compactness on closed balls (`exists_subseq_tendsto_toWeakSpace`).
* Finite-rank orthogonal projection identities and compact uniform convergence for
  `HilbertBasis.projection` (`norm_projection_finset_sq`, `norm_sq_sub_projection_finset`,
  `tendstoUniformlyOn_projection_of_isCompact`).

## References
* Huynh P.N. Le, Thuy T. Le, Loc H. Nguyen, *The Carleman convexification method for
  Hamilton-Jacobi equations on the whole space*, arXiv:2206.09824 (2022) (source licensed under
  CC0 1.0). -/

public section
noncomputable section

namespace Sobolev
open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace LineDeriv NNReal Topology

universe u

section WkpIteratedGradientHS

variable {E : Type u} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Ω : Opens E}

/-- Continuous linear projection sending `u ∈ W^{k,2}(Ω)` (`j + 1 ≤ k`) to its `(j + 1)`-st weak
iterated gradient in `Lp (IteratedGradientHS E j) 2 (volume.restrict Ω)`. -/
def Wkp.iteratedGradientHSL {j k : ℕ} (hjk : j + 1 ≤ k) :
    Wkp (volume : Measure E) Ω 2 k →L[ℝ]
      Lp (IteratedGradientHS E j) 2 (volume.restrict (Ω : Set E)) :=
  (((IteratedGradientHS.toHSCLE E j).toContinuousLinearMap).compLpL 2
    (volume.restrict (Ω : Set E))).comp
    ((Wkp.iteratedGradientL j).comp (Wkp.toOrderL hjk))

/-- Definitional unfolding of `Wkp.iteratedGradientHSL`. -/
theorem Wkp.iteratedGradientHSL_def {j k : ℕ} (hjk : j + 1 ≤ k) :
    Wkp.iteratedGradientHSL (Ω := Ω) hjk =
      (((IteratedGradientHS.toHSCLE E j).toContinuousLinearMap).compLpL 2
        (volume.restrict (Ω : Set E))).comp
        ((Wkp.iteratedGradientL j).comp (Wkp.toOrderL hjk)) := by rfl

private lemma wkp_iteratedGradientHSL_succ {j k : ℕ} (hjk : j + 1 ≤ k)
    (u : Wkp (volume : Measure E) Ω 2 (k + 1)) :
    Wkp.iteratedGradientHSL (Nat.le_succ_of_le hjk) u =
      Wkp.iteratedGradientHSL hjk (Wkp.lowerOrder k u) := by
  rw [Wkp.iteratedGradientHSL_def, Wkp.iteratedGradientHSL_def,
    Wkp.toOrderL_succ hjk (Nat.le_succ_of_le hjk),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply]

private lemma norm_iteratedGradient_le_iteratedGradientHSL (k : ℕ)
    (u : Wkp (volume : Measure E) Ω 2 (k + 1)) :
    ‖Wkp.iteratedGradient k u‖ ≤ ‖Wkp.iteratedGradientHSL (le_refl (k + 1)) u‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  have hae := ((IteratedGradientHS.toHSCLE E k).toContinuousLinearMap).coeFn_compLpL
    (p := 2) (μ := volume.restrict (Ω : Set E)) (Wkp.iteratedGradient k u)
  filter_upwards [hae] with x hx
  rw [Wkp.iteratedGradientHSL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Wkp.toOrderL_self, ContinuousLinearMap.id_apply, Wkp.iteratedGradientL_apply, hx,
    ContinuousLinearEquiv.coe_coe, IteratedGradientHS.toHSCLE_apply]
  exact IteratedGradientHS.norm_le_norm_toHS (Wkp.iteratedGradient k u x)

private lemma norm_iteratedGradientHSL_le_iteratedGradient (k : ℕ)
    (u : Wkp (volume : Measure E) Ω 2 (k + 1)) :
    ‖Wkp.iteratedGradientHSL (le_refl (k + 1)) u‖ ≤
      Real.sqrt ((finrank ℝ E : ℝ) ^ k) * ‖Wkp.iteratedGradient k u‖ := by
  let L := (IteratedGradientHS.toHSCLE E k).toContinuousLinearMap
  have hLop : ‖L‖ ≤ Real.sqrt ((finrank ℝ E : ℝ) ^ k) :=
    L.opNorm_le_bound (Real.sqrt_nonneg _) fun A ↦ by
      simpa only [L, ContinuousLinearEquiv.coe_coe, IteratedGradientHS.toHSCLE_apply] using
        IteratedGradientHS.norm_toHS_le A
  have hcomp : ‖L.compLpL 2 (volume.restrict (Ω : Set E)) (Wkp.iteratedGradient k u)‖ ≤
      ‖L‖ * ‖Wkp.iteratedGradient k u‖ :=
    L.norm_compLp_le (Wkp.iteratedGradient k u)
  rw [Wkp.iteratedGradientHSL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Wkp.toOrderL_self, ContinuousLinearMap.id_apply, Wkp.iteratedGradientL_apply]
  exact hcomp.trans (mul_le_mul_of_nonneg_right hLop (norm_nonneg _))

private lemma norm_iteratedGradientHSL_zero_eq (u : Wkp (volume : Measure E) Ω 2 1) :
    ‖Wkp.iteratedGradientHSL (le_refl 1) u‖ = ‖Wkp.iteratedGradient 0 u‖ :=
  le_antisymm (by simpa using norm_iteratedGradientHSL_le_iteratedGradient 0 u)
    (norm_iteratedGradient_le_iteratedGradientHSL 0 u)

end WkpIteratedGradientHS

/-! ### The Integer-Order Hilbert--Sobolev Space `SobolevHk Ω k` -/

section SobolevHkCore

variable {E : Type u} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- The canonical integer-order real Hilbert--Sobolev space $H^k(\Omega)$, wrapping
`TauCeti.Wkp (volume : Measure E) Ω 2 k` and equipping all weak derivative tensors through order
`k` with their Hilbert--Schmidt $L^2(\Omega)$ inner products. -/
@[ext]
structure SobolevHk (Ω : Opens E) (k : ℕ) : Type u where
  /-- Wrap a `W^{k,2}(Ω)` Sobolev class as an element of `SobolevHk Ω k`. -/
  ofWkp ::
  /-- The underlying `W^{k,2}(Ω)` Sobolev class. -/
  toWkp : Wkp (volume : Measure E) Ω 2 k

variable {Ω : Opens E} {k : ℕ}

@[simp] theorem SobolevHk.toWkp_ofWkp (w : Wkp (volume : Measure E) Ω 2 k) :
    (SobolevHk.ofWkp w).toWkp = w := by rfl

theorem SobolevHk.ofWkp_toWkp (u : SobolevHk Ω k) :
    SobolevHk.ofWkp u.toWkp = u := by rfl

theorem SobolevHk.toWkp_injective : Function.Injective (SobolevHk.toWkp (Ω := Ω) (k := k)) :=
  fun _ _ ↦ SobolevHk.ext

instance (Ω : Opens E) (k : ℕ) : Zero (SobolevHk Ω k) := ⟨⟨0⟩⟩

instance (Ω : Opens E) (k : ℕ) : Add (SobolevHk Ω k) := ⟨fun u v ↦ ⟨u.toWkp + v.toWkp⟩⟩

instance (Ω : Opens E) (k : ℕ) : Neg (SobolevHk Ω k) := ⟨fun u ↦ ⟨-u.toWkp⟩⟩

instance (Ω : Opens E) (k : ℕ) : Sub (SobolevHk Ω k) := ⟨fun u v ↦ ⟨u.toWkp - v.toWkp⟩⟩

instance {M : Type*} (Ω : Opens E) (k : ℕ) [SMul M (Wkp (volume : Measure E) Ω 2 k)] :
    SMul M (SobolevHk Ω k) := ⟨fun c u ↦ ⟨c • u.toWkp⟩⟩

/-- Additive group structure on `SobolevHk Ω k` induced from `Wkp volume Ω 2 k`. -/
instance (Ω : Opens E) (k : ℕ) : AddCommGroup (SobolevHk Ω k) :=
  SobolevHk.toWkp_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `SobolevHk Ω k` induced from `Wkp volume Ω 2 k`. -/
instance (Ω : Opens E) (k : ℕ) : Module ℝ (SobolevHk Ω k) :=
  SobolevHk.toWkp_injective.module ℝ ⟨⟨SobolevHk.toWkp, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

@[simp] theorem SobolevHk.toWkp_zero : (0 : SobolevHk Ω k).toWkp = 0 := by rfl

@[simp] theorem SobolevHk.toWkp_add (u v : SobolevHk Ω k) :
    (u + v).toWkp = u.toWkp + v.toWkp := by rfl

@[simp] theorem SobolevHk.toWkp_neg (u : SobolevHk Ω k) : (-u).toWkp = -u.toWkp := by rfl

@[simp] theorem SobolevHk.toWkp_sub (u v : SobolevHk Ω k) :
    (u - v).toWkp = u.toWkp - v.toWkp := by rfl

@[simp] theorem SobolevHk.toWkp_smul (c : ℝ) (u : SobolevHk Ω k) :
    (c • u).toWkp = c • u.toWkp := by rfl

@[simp] theorem SobolevHk.ofWkp_zero :
    SobolevHk.ofWkp (0 : Wkp (volume : Measure E) Ω 2 k) = 0 := by rfl

@[simp] theorem SobolevHk.ofWkp_add (u v : Wkp (volume : Measure E) Ω 2 k) :
    SobolevHk.ofWkp (u + v) = SobolevHk.ofWkp u + SobolevHk.ofWkp v := by rfl

@[simp] theorem SobolevHk.ofWkp_neg (u : Wkp (volume : Measure E) Ω 2 k) :
    SobolevHk.ofWkp (-u) = -SobolevHk.ofWkp u := by rfl

@[simp] theorem SobolevHk.ofWkp_sub (u v : Wkp (volume : Measure E) Ω 2 k) :
    SobolevHk.ofWkp (u - v) = SobolevHk.ofWkp u - SobolevHk.ofWkp v := by rfl

@[simp] theorem SobolevHk.ofWkp_smul (c : ℝ) (u : Wkp (volume : Measure E) Ω 2 k) :
    SobolevHk.ofWkp (c • u) = c • SobolevHk.ofWkp u := by apply SobolevHk.ext; rfl

/-- Hilbert--Sobolev inner product on `SobolevHk Ω k`, summing the `L²(Ω)` inner product of
`Wkp.value k` and, for `j ∈ Finset.range k`, the `L²(Ω; IteratedGradientHS E j)` inner product of
`Wkp.iteratedGradientHSL`. -/
instance (Ω : Opens E) (k : ℕ) : Inner ℝ (SobolevHk Ω k) where
  inner u v :=
    ⟪Wkp.value k u.toWkp, Wkp.value k v.toWkp⟫_ℝ +
      ∑ j ∈ (Finset.range k).attach,
        ⟪Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp j.property)) u.toWkp,
          Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp j.property)) v.toWkp⟫_ℝ

/-- `InnerProductSpace.Core` witnessing the Hilbert--Sobolev inner product on `SobolevHk Ω k`. -/
@[instance_reducible, expose]
def SobolevHk.innerProductCore (Ω : Opens E) (k : ℕ) :
    InnerProductSpace.Core ℝ (SobolevHk Ω k) where
  inner u v :=
    ⟪Wkp.value k u.toWkp, Wkp.value k v.toWkp⟫_ℝ +
      ∑ j ∈ (Finset.range k).attach,
        ⟪Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp j.property)) u.toWkp,
          Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp j.property)) v.toWkp⟫_ℝ
  conj_inner_symm u v := by
    simp only [RCLike.conj_to_real]
    exact congrArg₂ (· + ·) (real_inner_comm _ _)
      (Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _)
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg)
  add_left u v w := by
    simp only [SobolevHk.toWkp_add, Wkp.value_add, map_add, inner_add_left, Finset.sum_add_distrib]
    abel
  smul_left u v c := by
    simp only [RCLike.conj_to_real, SobolevHk.toWkp_smul, Wkp.value_smul, map_smul,
      real_inner_smul_left, Finset.mul_sum, mul_add]
  definite u hu := by
    have hsum : 0 ≤ ∑ j ∈ (Finset.range k).attach,
        ⟪Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp j.property)) u.toWkp,
          Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp j.property)) u.toWkp⟫_ℝ :=
      Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg
    have hval0 : Wkp.value k u.toWkp = 0 :=
      inner_self_eq_zero.mp (le_antisymm (by linarith) real_inner_self_nonneg)
    refine SobolevHk.ext (Wkp.ext k ?_)
    rw [hval0, SobolevHk.toWkp_zero, ← Wkp.valueL_apply, map_zero]

/-- Hilbert--Sobolev normed group structure on `SobolevHk Ω k`. -/
instance (Ω : Opens E) (k : ℕ) : NormedAddCommGroup (SobolevHk Ω k) :=
  (SobolevHk.innerProductCore Ω k).toNormedAddCommGroup

/-- Hilbert--Sobolev real inner product space structure on `SobolevHk Ω k`. -/
instance (Ω : Opens E) (k : ℕ) : InnerProductSpace ℝ (SobolevHk Ω k) := .ofCore _

/-- Definitional expansion of the inner product on `SobolevHk Ω k`. -/
theorem SobolevHk.inner_def (u v : SobolevHk Ω k) :
    ⟪u, v⟫_ℝ =
      ⟪Wkp.value k u.toWkp, Wkp.value k v.toWkp⟫_ℝ +
        ∑ j ∈ (Finset.range k).attach,
          ⟪Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp j.property)) u.toWkp,
            Wkp.iteratedGradientHSL (Nat.succ_le_of_lt
                (Finset.mem_range.mp j.property)) v.toWkp⟫_ℝ := by
  rfl

/-- Expansion of `‖u‖ ^ 2` on `SobolevHk Ω k` as a sum of squared `L²(Ω)` norms. -/
theorem SobolevHk.norm_sq_eq (u : SobolevHk Ω k) :
    ‖u‖ ^ 2 = ‖Wkp.value k u.toWkp‖ ^ 2 +
      ∑ j ∈ (Finset.range k).attach,
        ‖Wkp.iteratedGradientHSL (Nat.succ_le_of_lt
            (Finset.mem_range.mp j.property)) u.toWkp‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, SobolevHk.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

private lemma sum_attach_range_succ {α : Type*} [AddCommMonoid α] (k : ℕ)
    (f : ∀ j, j < k + 1 → α) :
    ∑ x ∈ (Finset.range (k + 1)).attach, f x.val (Finset.mem_range.mp x.property) =
      (∑ x ∈ (Finset.range k).attach, f x.val (Nat.lt_succ_of_lt
          (Finset.mem_range.mp x.property))) +
        f k (Nat.lt_succ_self k) := by
  have h1 : ∑ x ∈ (Finset.range (k + 1)).attach, f x.val (Finset.mem_range.mp x.property) =
      ∑ i : Fin (k + 1), f i.val i.isLt :=
    Finset.sum_bij (fun x _ ↦ ⟨x.val, Finset.mem_range.mp x.property⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
      (fun i _ ↦ ⟨⟨i.val, Finset.mem_range.mpr i.isLt⟩, Finset.mem_attach _ _, rfl⟩) (fun _ _ ↦ rfl)
  have h2 : ∑ x ∈ (Finset.range k).attach, f x.val (Nat.lt_succ_of_lt
      (Finset.mem_range.mp x.property)) =
      ∑ i : Fin k, f i.val (Nat.lt_succ_of_lt i.isLt) :=
    Finset.sum_bij (fun x _ ↦ ⟨x.val, Finset.mem_range.mp x.property⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
      (fun i _ ↦ ⟨⟨i.val, Finset.mem_range.mpr i.isLt⟩, Finset.mem_attach _ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [h1, h2, Fin.sum_univ_castSucc]; rfl

/-- Recursive decomposition of the `SobolevHk` inner product across order `k + 1`. -/
theorem SobolevHk.inner_succ (u v : SobolevHk Ω (k + 1)) :
    ⟪u, v⟫_ℝ =
      ⟪SobolevHk.ofWkp (Wkp.lowerOrder k u.toWkp),
        SobolevHk.ofWkp (Wkp.lowerOrder k v.toWkp)⟫_ℝ +
        ⟪Wkp.iteratedGradientHSL (le_refl (k + 1)) u.toWkp,
          Wkp.iteratedGradientHSL (le_refl (k + 1)) v.toWkp⟫_ℝ := by
  rw [SobolevHk.inner_def,
    sum_attach_range_succ k (fun j hj ↦
      ⟪Wkp.iteratedGradientHSL (Nat.succ_le_of_lt hj) u.toWkp,
        Wkp.iteratedGradientHSL (Nat.succ_le_of_lt hj) v.toWkp⟫_ℝ),
    ← add_assoc]
  congr 1
  rw [SobolevHk.inner_def, Wkp.value_succ, Wkp.value_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjk : j.val + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp j.property)
  rw [wkp_iteratedGradientHSL_succ hjk u.toWkp, wkp_iteratedGradientHSL_succ hjk v.toWkp]

/-- Recursive decomposition of `‖u‖ ^ 2` across order `k + 1`. -/
theorem SobolevHk.norm_sq_succ (u : SobolevHk Ω (k + 1)) :
    ‖u‖ ^ 2 = ‖SobolevHk.ofWkp (Wkp.lowerOrder k u.toWkp)‖ ^ 2 +
      ‖Wkp.iteratedGradientHSL (le_refl (k + 1)) u.toWkp‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, SobolevHk.inner_succ u u,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- At order `0`, `SobolevHk Ω 0` is isometric to `Wkp volume Ω 2 0 = L²(Ω)`. -/
theorem SobolevHk.norm_toWkp_zero (u : SobolevHk Ω 0) :
    ‖u.toWkp‖ = ‖u‖ := by
  have hsq : ‖u‖ ^ 2 = ‖u.toWkp‖ ^ 2 := by simp [SobolevHk.norm_sq_eq]
  exact le_antisymm (le_of_sq_le_sq hsq.ge (norm_nonneg u))
    (le_of_sq_le_sq hsq.le (norm_nonneg u.toWkp))

/-- At order `1`, `SobolevHk Ω 1` is isometric to `Wkp volume Ω 2 1 = W^{1,2}(Ω)`. -/
theorem SobolevHk.norm_toWkp_one (u : SobolevHk Ω 1) :
    ‖u.toWkp‖ = ‖u‖ := by
  have hsq : ‖u.toWkp‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [SobolevHk.norm_sq_succ, ← SobolevHk.norm_toWkp_zero,
      norm_iteratedGradientHSL_zero_eq u.toWkp,
      Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 u.toWkp]
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg u))
    (le_of_sq_le_sq hsq.ge (norm_nonneg u.toWkp))

/-- **Lower norm bound**: `‖u.toWkp‖ ≤ ‖u‖` for all `u : SobolevHk Ω k`. -/
theorem SobolevHk.norm_toWkp_le : ∀ {k : ℕ} (u : SobolevHk Ω k), ‖u.toWkp‖ ≤ ‖u‖
  | 0, u => (SobolevHk.norm_toWkp_zero u).le
  | k + 1, u => le_of_sq_le_sq (by
      rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u.toWkp,
        SobolevHk.norm_sq_succ]
      exact add_le_add
        (pow_le_pow_left₀ (norm_nonneg _)
          (SobolevHk.norm_toWkp_le (SobolevHk.ofWkp (Wkp.lowerOrder k u.toWkp))) 2)
        (pow_le_pow_left₀ (norm_nonneg _)
          (norm_iteratedGradient_le_iteratedGradientHSL k u.toWkp) 2)) (norm_nonneg u)

private lemma norm_sq_le_max_dim_pow_mul_norm_toWkp_sq :
    ∀ {k : ℕ} (u : SobolevHk Ω k),
      ‖u‖ ^ 2 ≤ ((max 1 (finrank ℝ E) : ℕ) : ℝ) ^ (k - 1) * ‖u.toWkp‖ ^ 2
  | 0, u => by simp [SobolevHk.norm_sq_eq]
  | k + 1, u => by
      have hd1 : (1 : ℝ) ≤ ((max 1 (finrank ℝ E) : ℕ) : ℝ) :=
        Nat.one_le_cast.mpr (le_max_left 1 (finrank ℝ E))
      have hdd : (finrank ℝ E : ℝ) ≤ ((max 1 (finrank ℝ E) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_max_right 1 (finrank ℝ E))
      have hlow : ‖SobolevHk.ofWkp (Wkp.lowerOrder k u.toWkp)‖ ^ 2 ≤
          ((max 1 (finrank ℝ E) : ℕ) : ℝ) ^ k * ‖Wkp.lowerOrder k u.toWkp‖ ^ 2 :=
        (norm_sq_le_max_dim_pow_mul_norm_toWkp_sq
          (SobolevHk.ofWkp (Wkp.lowerOrder k u.toWkp))).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd1 (Nat.sub_le k 1)) (sq_nonneg _))
      have hhigh : ‖Wkp.iteratedGradientHSL (le_refl (k + 1)) u.toWkp‖ ^ 2 ≤
          ((max 1 (finrank ℝ E) : ℕ) : ℝ) ^ k * ‖Wkp.iteratedGradient k u.toWkp‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_iteratedGradientHSL_le_iteratedGradient k u.toWkp) 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hdd k) (sq_nonneg _))
      rw [SobolevHk.norm_sq_succ, Nat.add_sub_cancel,
        Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u.toWkp, mul_add]
      exact add_le_add hlow hhigh

/-- **Upper norm bound**: `‖u‖ ≤ √((max 1 (finrank ℝ E)) ^ (k - 1)) * ‖u.toWkp‖`. -/
theorem SobolevHk.norm_le_mul_norm_toWkp (u : SobolevHk Ω k) :
    ‖u‖ ≤ Real.sqrt (((max 1 (finrank ℝ E) : ℕ) : ℝ) ^ (k - 1)) * ‖u.toWkp‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u.toWkp))
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact norm_sq_le_max_dim_pow_mul_norm_toWkp_sq u

/-- Explicit two-sided norm equivalence constants between `SobolevHk Ω k` and `Wkp volume Ω 2 k`. -/
theorem SobolevHk.exists_pos_norm_bounds (Ω : Opens E) (k : ℕ) :
    ∃ c₁ C₂ : ℝ, 0 < c₁ ∧ 0 < C₂ ∧
      ∀ u : SobolevHk Ω k, c₁ * ‖u.toWkp‖ ≤ ‖u‖ ∧ ‖u‖ ≤ C₂ * ‖u.toWkp‖ := by
  refine ⟨1, Real.sqrt (((max 1 (finrank ℝ E) : ℕ) : ℝ) ^ (k - 1)), zero_lt_one, ?_, fun u ↦ ?_⟩
  · exact Real.sqrt_pos.mpr (pow_pos (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one
      (le_max_left 1 (finrank ℝ E)))) _)
  · exact ⟨by simpa only [one_mul] using SobolevHk.norm_toWkp_le u,
      SobolevHk.norm_le_mul_norm_toWkp u⟩

/-- Continuous linear equivalence `SobolevHk Ω k ≃L[ℝ] Wkp (volume : Measure E) Ω 2 k`. -/
def SobolevHk.toWkpCLE (Ω : Opens E) (k : ℕ) :
    SobolevHk Ω k ≃L[ℝ] Wkp (volume : Measure E) Ω 2 k :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (LinearMap.mkContinuous
      { toFun := SobolevHk.toWkp, map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun u ↦ by rw [one_mul]; exact SobolevHk.norm_toWkp_le u)
    (LinearMap.mkContinuous
      { toFun := SobolevHk.ofWkp, map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ by apply SobolevHk.ext; rfl }
      (Real.sqrt (((max 1 (finrank ℝ E) : ℕ) : ℝ) ^ (k - 1)))
      fun w ↦ SobolevHk.norm_le_mul_norm_toWkp (SobolevHk.ofWkp w))
    (ContinuousLinearMap.ext fun _ ↦ rfl) (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- Inverse continuous linear equivalence `Wkp (volume : Measure E) Ω 2 k ≃L[ℝ] SobolevHk Ω k`. -/
def SobolevHk.ofWkpCLE (Ω : Opens E) (k : ℕ) :
    Wkp (volume : Measure E) Ω 2 k ≃L[ℝ] SobolevHk Ω k :=
  (SobolevHk.toWkpCLE Ω k).symm

@[simp] theorem SobolevHk.toWkpCLE_apply (u : SobolevHk Ω k) :
    SobolevHk.toWkpCLE Ω k u = u.toWkp := by
  change (SobolevHk.toWkpCLE Ω k).toLinearEquiv u = u.toWkp; rfl

@[simp] theorem SobolevHk.toWkpCLE_symm_apply (w : Wkp (volume : Measure E) Ω 2 k) :
    (SobolevHk.toWkpCLE Ω k).symm w = SobolevHk.ofWkp w := by apply SobolevHk.ext; rfl

@[simp] theorem SobolevHk.ofWkpCLE_apply (w : Wkp (volume : Measure E) Ω 2 k) :
    SobolevHk.ofWkpCLE Ω k w = SobolevHk.ofWkp w := by apply SobolevHk.ext; rfl

@[simp] theorem SobolevHk.ofWkpCLE_symm_apply (u : SobolevHk Ω k) :
    (SobolevHk.ofWkpCLE Ω k).symm u = u.toWkp := by rfl

/-- `SobolevHk Ω k` is a complete Hilbert space for every open set `Ω` and order `k : ℕ`. -/
instance (Ω : Opens E) (k : ℕ) : CompleteSpace (SobolevHk Ω k) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
    ((SobolevHk.toWkpCLE Ω k).toContinuousLinearMap.lipschitzWith.cauchySeq_comp hu)
  exact ⟨SobolevHk.ofWkp w,
    (((SobolevHk.ofWkpCLE Ω k).continuous.tendsto w).comp hw).congr fun n ↦ by
      simp [Function.comp_apply]⟩

/-- `SobolevHk Ω k` has a second-countable topology for every open set `Ω` and order `k : ℕ`. -/
instance (Ω : Opens E) (k : ℕ) : SecondCountableTopology (SobolevHk Ω k) := by
  have : SecondCountableTopology (Wkp (volume : Measure E) Ω 2 k) :=
    Wkp.secondCountableTopology (by simp) k
  exact (SobolevHk.toWkpCLE Ω k).toHomeomorph.secondCountableTopology

/-- `SobolevHk Ω k` is separable for every open set `Ω` and order `k : ℕ`. -/
instance (Ω : Opens E) (k : ℕ) : SeparableSpace (SobolevHk Ω k) := inferInstance

end SobolevHkCore

section SobolevHkOperators

variable {E : Type u} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Ω : Opens E} {m k : ℕ}

/-- Continuous linear `L²(Ω)` value projection `SobolevHk Ω k →L[ℝ] Lp ℝ 2 (volume.restrict Ω)`. -/
def SobolevHk.valueL : SobolevHk Ω k →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  (Wkp.valueL k).comp (SobolevHk.toWkpCLE Ω k).toContinuousLinearMap

/-- Definitional unfolding of `SobolevHk.valueL`. -/
theorem SobolevHk.valueL_def :
    SobolevHk.valueL (Ω := Ω) (k := k) =
      (Wkp.valueL k).comp (SobolevHk.toWkpCLE Ω k).toContinuousLinearMap := by rfl

@[simp] theorem SobolevHk.valueL_apply (u : SobolevHk Ω k) :
    SobolevHk.valueL u = Wkp.value k u.toWkp := by
  rw [SobolevHk.valueL_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    SobolevHk.toWkpCLE_apply, Wkp.valueL_apply]

/-- Two elements of `SobolevHk Ω k` are equal whenever their `L²(Ω)` value classes coincide. -/
theorem SobolevHk.ext_value {u v : SobolevHk Ω k} (h : SobolevHk.valueL u = SobolevHk.valueL v) :
    u = v := by
  rw [SobolevHk.valueL_apply, SobolevHk.valueL_apply] at h
  exact SobolevHk.ext (Wkp.ext k h)

/-- `SobolevHk.valueL` is norm-nonincreasing (`‖valueL u‖ ≤ ‖u‖`). -/
theorem SobolevHk.norm_valueL_le (u : SobolevHk Ω k) :
    ‖SobolevHk.valueL u‖ ≤ ‖u‖ := by
  rw [SobolevHk.valueL_apply]
  exact (Wkp.norm_value_le k u.toWkp).trans (SobolevHk.norm_toWkp_le u)

/-- Continuous linear order-lowering contraction `SobolevHk Ω k →L[ℝ] SobolevHk Ω m` (`m ≤ k`). -/
def SobolevHk.castLEL (h : m ≤ k) : SobolevHk Ω k →L[ℝ] SobolevHk Ω m :=
  (SobolevHk.ofWkpCLE Ω m).toContinuousLinearMap.comp
    ((Wkp.toOrderL h).comp (SobolevHk.toWkpCLE Ω k).toContinuousLinearMap)

/-- Definitional unfolding of `SobolevHk.castLEL`. -/
theorem SobolevHk.castLEL_def (h : m ≤ k) :
    SobolevHk.castLEL (Ω := Ω) h =
      (SobolevHk.ofWkpCLE Ω m).toContinuousLinearMap.comp
        ((Wkp.toOrderL h).comp (SobolevHk.toWkpCLE Ω k).toContinuousLinearMap) := by rfl

@[simp] theorem SobolevHk.toWkp_castLEL (h : m ≤ k) (u : SobolevHk Ω k) :
    (SobolevHk.castLEL h u).toWkp = Wkp.toOrderL h u.toWkp := by
  rw [SobolevHk.castLEL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, SobolevHk.toWkpCLE_apply,
    SobolevHk.ofWkpCLE_apply, SobolevHk.toWkp_ofWkp]

@[simp] theorem SobolevHk.castLEL_refl (k : ℕ) :
    SobolevHk.castLEL (Ω := Ω) (le_refl k) = ContinuousLinearMap.id ℝ (SobolevHk Ω k) := by
  ext u : 1; apply SobolevHk.ext; simp [Wkp.toOrderL_self]

/-- Functorial composition of `SobolevHk.castLEL` across `l ≤ m ≤ k`. -/
theorem SobolevHk.castLEL_comp {l : ℕ} (hlm : l ≤ m) (hmk : m ≤ k) :
    (SobolevHk.castLEL (Ω := Ω) hlm).comp (SobolevHk.castLEL hmk) =
      SobolevHk.castLEL (hlm.trans hmk) := by
  ext u : 1; apply SobolevHk.ext
  simpa only [ContinuousLinearMap.comp_apply, SobolevHk.toWkp_castLEL] using
    Wkp.toOrderL_toOrderL hlm hmk u.toWkp

theorem SobolevHk.valueL_castLEL (h : m ≤ k) (u : SobolevHk Ω k) :
    SobolevHk.valueL (SobolevHk.castLEL h u) = SobolevHk.valueL u := by
  rw [SobolevHk.valueL_apply, SobolevHk.valueL_apply, SobolevHk.toWkp_castLEL, Wkp.value_toOrderL]

private lemma norm_iteratedGradientHSL_toOrderL_sq {j m k : ℕ} (hjm : j + 1 ≤ m) (hmk : m ≤ k)
    (u : Wkp (volume : Measure E) Ω 2 k) :
    ‖Wkp.iteratedGradientHSL hjm (Wkp.toOrderL hmk u)‖ ^ 2 =
      ‖Wkp.iteratedGradientHSL (hjm.trans hmk) u‖ ^ 2 := by
  congr 2
  rw [Wkp.iteratedGradientHSL_def, Wkp.iteratedGradientHSL_def]
  simp only [ContinuousLinearMap.comp_apply]
  rw [Wkp.toOrderL_toOrderL hjm hmk u]

/-- Lowering the order in `SobolevHk` is a Hilbert-norm contraction (`‖castLEL h u‖ ≤ ‖u‖`). -/
theorem SobolevHk.norm_castLEL_le (h : m ≤ k) (u : SobolevHk Ω k) :
    ‖SobolevHk.castLEL h u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [SobolevHk.norm_sq_eq, SobolevHk.norm_sq_eq, SobolevHk.toWkp_castLEL, Wkp.value_toOrderL]
  refine add_le_add le_rfl ?_
  let F : {j // j ∈ Finset.range k} → ℝ := fun y ↦
    ‖Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp y.property)) u.toWkp‖ ^ 2
  let emb : {j // j ∈ Finset.range m} ↪ {j // j ∈ Finset.range k} :=
    ⟨fun x ↦ ⟨x.val, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp x.property) h)⟩,
      fun _ _ hx ↦ Subtype.ext (Subtype.mk.inj hx)⟩
  calc ∑ x ∈ (Finset.range m).attach,
          ‖Wkp.iteratedGradientHSL (Nat.succ_le_of_lt (Finset.mem_range.mp x.property))
            (Wkp.toOrderL h u.toWkp)‖ ^ 2
      = ∑ x ∈ (Finset.range m).attach, F (emb x) :=
        Finset.sum_congr rfl fun x _ ↦
          norm_iteratedGradientHSL_toOrderL_sq
            (Nat.succ_le_of_lt (Finset.mem_range.mp x.property)) h u.toWkp
    _ = ∑ y ∈ (Finset.range m).attach.map emb, F y :=
        (Finset.sum_map (Finset.range m).attach emb F).symm
    _ ≤ ∑ y ∈ (Finset.range k).attach, F y :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun y _ ↦ Finset.mem_attach _ y)
          fun _ _ _ ↦ sq_nonneg _

/-- Continuous linear weak directional derivative `∂_v : SobolevHk Ω (k + 1) →L[ℝ] SobolevHk Ω k`.
-/
def SobolevHk.lineDerivL (v : E) : SobolevHk Ω (k + 1) →L[ℝ] SobolevHk Ω k :=
  (SobolevHk.ofWkpCLE Ω k).toContinuousLinearMap.comp
    ((Wkp.lineDerivL v k).comp (SobolevHk.toWkpCLE Ω (k + 1)).toContinuousLinearMap)

/-- Definitional unfolding of `SobolevHk.lineDerivL`. -/
theorem SobolevHk.lineDerivL_def (v : E) :
    SobolevHk.lineDerivL (Ω := Ω) (k := k) v =
      (SobolevHk.ofWkpCLE Ω k).toContinuousLinearMap.comp
        ((Wkp.lineDerivL v k).comp (SobolevHk.toWkpCLE Ω (k + 1)).toContinuousLinearMap) := by rfl

@[simp] theorem SobolevHk.toWkp_lineDerivL (v : E) (u : SobolevHk Ω (k + 1)) :
    (SobolevHk.lineDerivL v u).toWkp = Wkp.lineDerivL v k u.toWkp := by
  rw [SobolevHk.lineDerivL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, SobolevHk.toWkpCLE_apply,
    SobolevHk.ofWkpCLE_apply, SobolevHk.toWkp_ofWkp]

/-- `SobolevHk.lineDerivL v u` represents the weak `v`-directional derivative of `u` on `Ω`. -/
theorem SobolevHk.hasWeakLineDerivOn_lineDerivL (v : E) (u : SobolevHk Ω (k + 1)) :
    HasWeakLineDerivOn volume Ω (SobolevHk.valueL u)
      (SobolevHk.valueL (SobolevHk.lineDerivL v u)) v := by
  rw [SobolevHk.valueL_apply, SobolevHk.valueL_apply, SobolevHk.toWkp_lineDerivL]
  exact Wkp.hasWeakLineDerivOn_lineDerivL v k u.toWkp

/-- Weak directional derivatives commute with order lowering `SobolevHk.castLEL`. -/
theorem SobolevHk.castLEL_lineDerivL (h : m ≤ k) (v : E) (u : SobolevHk Ω (k + 1)) :
    SobolevHk.castLEL h (SobolevHk.lineDerivL v u) =
      SobolevHk.lineDerivL v (SobolevHk.castLEL (Nat.add_le_add_right h 1) u) := by
  apply SobolevHk.ext
  rw [SobolevHk.toWkp_castLEL, SobolevHk.toWkp_lineDerivL, SobolevHk.toWkp_lineDerivL,
    SobolevHk.toWkp_castLEL, Wkp.toOrderL_lineDerivL]

/-- Weak directional derivatives commute in `SobolevHk`. -/
theorem SobolevHk.lineDerivL_comm (v w : E) (u : SobolevHk Ω (k + 2)) :
    SobolevHk.lineDerivL v (SobolevHk.lineDerivL w u) =
      SobolevHk.lineDerivL w (SobolevHk.lineDerivL v u) := by
  apply SobolevHk.ext
  rw [SobolevHk.toWkp_lineDerivL, SobolevHk.toWkp_lineDerivL, SobolevHk.toWkp_lineDerivL,
    SobolevHk.toWkp_lineDerivL, Wkp.lineDerivL_comm]

/-- On Euclidean space `ℝ^d`, the `i`-th weak partial derivative
`∂_i : SobolevHk Ω (k + 1) →L[ℝ] SobolevHk Ω k`. -/
def SobolevHk.partialDerivL {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : Fin d) :
    SobolevHk Ω (k + 1) →L[ℝ] SobolevHk Ω k :=
  SobolevHk.lineDerivL (EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding of `SobolevHk.partialDerivL`. -/
theorem SobolevHk.partialDerivL_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (i : Fin d) :
    SobolevHk.partialDerivL (Ω := Ω) (k := k) i =
      SobolevHk.lineDerivL (EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- On Euclidean space `ℝ^d`, the weak Laplacian
`Δ : SobolevHk Ω (k + 2) →L[ℝ] SobolevHk Ω k`, defined as `∑ i, ∂_i ∘ ∂_i`. -/
def SobolevHk.laplacianL {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    SobolevHk Ω (k + 2) →L[ℝ] SobolevHk Ω k :=
  ∑ i : Fin d, (SobolevHk.partialDerivL i).comp (SobolevHk.partialDerivL i)

/-- Definitional unfolding of `SobolevHk.laplacianL`. -/
theorem SobolevHk.laplacianL_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    SobolevHk.laplacianL (Ω := Ω) (k := k) =
      ∑ i : Fin d, (SobolevHk.partialDerivL i).comp (SobolevHk.partialDerivL i) := by rfl

@[simp] theorem SobolevHk.laplacianL_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevHk Ω (k + 2)) :
    SobolevHk.laplacianL u =
      ∑ i : Fin d, SobolevHk.partialDerivL i (SobolevHk.partialDerivL i u) := by
  simp [SobolevHk.laplacianL_def]

/-- Embed a function `f` that is `C^k` on an open neighborhood `U_open` of `closure Ω` (when
`closure Ω` is compact) into `SobolevHk Ω k`. -/
def SobolevHk.ofContDiffOn {U_open : Set E} (hU : IsOpen U_open)
    (hK : IsCompact (closure (Ω : Set E))) (hcl : closure (Ω : Set E) ⊆ U_open)
    {f : E → ℝ} (hf : ContDiffOn ℝ k f U_open) : SobolevHk Ω k :=
  SobolevHk.ofWkp
    (Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := 2) k hU hf hK subset_closure hcl).choose

/-- Almost everywhere on `Ω`, `valueL (ofContDiffOn ... hf)` equals `f`. -/
theorem SobolevHk.valueL_ofContDiffOn_ae {U_open : Set E} (hU : IsOpen U_open)
    (hK : IsCompact (closure (Ω : Set E))) (hcl : closure (Ω : Set E) ⊆ U_open)
    {f : E → ℝ} (hf : ContDiffOn ℝ k f U_open) :
    (SobolevHk.valueL (SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl hf) : E → ℝ) =ᵐ[
      volume.restrict (Ω : Set E)] f := by
  rw [SobolevHk.valueL_apply]
  exact (Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) k hU hf hK subset_closure hcl).choose_spec

/-- Uniqueness characterization of `SobolevHk.ofContDiffOn` by a.e. value agreement on `Ω`. -/
theorem SobolevHk.eq_ofContDiffOn_iff {U_open : Set E} (hU : IsOpen U_open)
    (hK : IsCompact (closure (Ω : Set E))) (hcl : closure (Ω : Set E) ⊆ U_open)
    {f : E → ℝ} (hf : ContDiffOn ℝ k f U_open) (u : SobolevHk Ω k) :
    u = SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl hf ↔
      (SobolevHk.valueL u : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] f := by
  refine ⟨fun h ↦ h ▸ SobolevHk.valueL_ofContDiffOn_ae hU hK hcl hf, fun h ↦ ?_⟩
  exact SobolevHk.ext_value
    (Lp.ext (h.trans (SobolevHk.valueL_ofContDiffOn_ae hU hK hcl hf).symm))

/-- `SobolevHk.castLEL` commutes with `SobolevHk.ofContDiffOn`. -/
theorem SobolevHk.castLEL_ofContDiffOn (hmk : m ≤ k) {U_open : Set E} (hU : IsOpen U_open)
    (hK : IsCompact (closure (Ω : Set E))) (hcl : closure (Ω : Set E) ⊆ U_open)
    {f : E → ℝ} (hf : ContDiffOn ℝ k f U_open) :
    SobolevHk.castLEL hmk (SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl hf) =
      SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl (hf.of_le (by exact_mod_cast hmk)) := by
  rw [SobolevHk.eq_ofContDiffOn_iff, SobolevHk.valueL_castLEL]
  exact SobolevHk.valueL_ofContDiffOn_ae hU hK hcl hf

/-- `SobolevHk.lineDerivL v` on `SobolevHk.ofContDiffOn` agrees with `x ↦ fderiv ℝ f x v`. -/
theorem SobolevHk.lineDerivL_ofContDiffOn (v : E) {U_open : Set E} (hU : IsOpen U_open)
    (hK : IsCompact (closure (Ω : Set E))) (hcl : closure (Ω : Set E) ⊆ U_open)
    {f : E → ℝ} (hf : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f U_open) :
    SobolevHk.lineDerivL v (SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl hf) =
      SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl (f := fun x ↦ fderiv ℝ f x v)
        (((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn
          (hf.fderiv_of_isOpen hU (by exact_mod_cast le_rfl)))) := by
  let g : E → ℝ := fun x ↦ fderiv ℝ f x v
  have hg : ContDiffOn ℝ k g U_open :=
    ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen hU (by exact_mod_cast le_rfl)))
  refine (SobolevHk.eq_ofContDiffOn_iff hU hK hcl hg
    (SobolevHk.lineDerivL v (SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl hf))).mpr ?_
  have hu_ae := SobolevHk.valueL_ofContDiffOn_ae (Ω := Ω) hU hK hcl hf
  have hweak_u := (SobolevHk.hasWeakLineDerivOn_lineDerivL v
    (SobolevHk.ofContDiffOn (Ω := Ω) hU hK hcl hf)).congr_ae hu_ae
  have hfΩ : ContDiffOn ℝ 1 f (Ω : Set E) :=
    (hf.of_le (by exact_mod_cast Nat.le_add_left 1 k)).mono (subset_closure.trans hcl)
  have hdf_cont : ContinuousOn (fderiv ℝ f) (Ω : Set E) :=
    hfΩ.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  have hweak_cl : HasWeakLineDerivOn volume Ω f g v :=
    (hasWeakFDerivOn_of_differentiableOn (hdf_cont.locallyIntegrableOn Ω.isOpen.measurableSet)
      fun x hx ↦
        (hfΩ.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero).hasWeakLineDerivOn
      v
  exact hweak_u.ae_eq hweak_cl

private def insertOuterCLM (e : E) (j : ℕ) :
    IteratedGradient E j →L[ℝ] IteratedGradient E (j + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y : IteratedGradient E j ↦ (innerSL ℝ e).smulRight y
      map_add' := fun y₁ y₂ ↦ by ext x; simp [smul_add]
      map_smul' := fun (c : ℝ) y ↦ by
        ext x
        change ⟪e, x⟫_ℝ • (c • y) = c • (⟪e, x⟫_ℝ • y)
        exact smul_comm ⟪e, x⟫_ℝ c y }

private def testFunIteratedGradientCLM :
    (j : ℕ) → 𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓓((⊤ : Opens E), IteratedGradient E j)
  | 0 =>
      let b := stdOrthonormalBasis ℝ E
      ∑ i : Fin (finrank ℝ E),
        (TestFunction.postcompCLM (𝕜 := ℝ) (Ω := (⊤ : Opens E)) (n := ⊤)
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i))).comp
          (TestFunction.lineDerivCLM ℝ (b i))
  | j + 1 =>
      let b := stdOrthonormalBasis ℝ E
      ∑ i : Fin (finrank ℝ E),
        ((TestFunction.postcompCLM (𝕜 := ℝ) (Ω := (⊤ : Opens E)) (n := ⊤)
          (insertOuterCLM (b i) j)).comp
          (TestFunction.lineDerivCLM ℝ (b i))).comp (testFunIteratedGradientCLM j)

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma testFunction_sum_apply {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (Ψ : ι → 𝓓((⊤ : Opens E), F)) (x : E) :
    (∑ i ∈ s, Ψ i) x = ∑ i ∈ s, Ψ i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma testFunIteratedGradientCLM_apply :
    ∀ (j : ℕ) (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E),
      testFunIteratedGradientCLM j φ x = iteratedGradientTestFunction φ j x
  | 0, φ, x => by
      let b := stdOrthonormalBasis ℝ E
      dsimp only [testFunIteratedGradientCLM]
      rw [FunLike.coe_sum, Finset.sum_apply, testFunction_sum_apply,
        iteratedGradientTestFunction_zero]
      change _ = gradient (φ : E → ℝ) x
      conv_rhs => rw [← b.sum_repr' (gradient (φ : E → ℝ) x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : (((TestFunction.postcompCLM (𝕜 := ℝ) (Ω := (⊤ : Opens E)) (n := ⊤)
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i))).comp
            (TestFunction.lineDerivCLM ℝ (b i))) φ) x =
          ((TestFunction.lineDerivCLM ℝ (b i) φ : 𝓓((⊤ : Opens E), ℝ)) x) • b i := by
        simp [ContinuousLinearMap.comp_apply, TestFunction.postcompCLM_apply]
      have hl : (TestFunction.lineDerivCLM ℝ (b i) φ : 𝓓((⊤ : Opens E), ℝ)) x =
          ⟪b i, gradient (φ : E → ℝ) x⟫_ℝ := by
        change ∂_{b i} φ x = _
        rw [TestFunction.lineDerivOp_apply_eq_fderiv, gradient, real_inner_comm,
          InnerProductSpace.toDual_symm_apply]
      rw [hterm, hl]
  | j + 1, φ, x => by
      let b := stdOrthonormalBasis ℝ E
      have hfun : (testFunIteratedGradientCLM j φ : E → IteratedGradient E j) =
          iteratedGradientTestFunction φ j :=
        funext (testFunIteratedGradientCLM_apply j φ)
      rw [iteratedGradientTestFunction_succ, ← hfun]
      dsimp only [testFunIteratedGradientCLM]
      rw [FunLike.coe_sum, Finset.sum_apply, testFunction_sum_apply]
      ext v
      have hv : fderiv ℝ (testFunIteratedGradientCLM j φ : E → IteratedGradient E j) x v =
          ∑ i : Fin (finrank ℝ E),
            ⟪b i, v⟫_ℝ •
              fderiv ℝ (testFunIteratedGradientCLM j φ : E → IteratedGradient E j) x (b i) := by
        conv_lhs => rw [← b.sum_repr' v]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
      rw [hv, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : ((((TestFunction.postcompCLM (𝕜 := ℝ) (Ω := (⊤ : Opens E)) (n := ⊤)
            (insertOuterCLM (b i) j)).comp
            (TestFunction.lineDerivCLM ℝ (b i))).comp (testFunIteratedGradientCLM j)) φ) x v =
          ⟪b i, v⟫_ℝ •
            ((TestFunction.lineDerivCLM ℝ (b i) (testFunIteratedGradientCLM j φ) :
              𝓓((⊤ : Opens E), IteratedGradient E j)) x) := by
        simp only [ContinuousLinearMap.comp_apply, TestFunction.postcompCLM_apply,
          Function.comp_apply]
        rfl
      have hl : (TestFunction.lineDerivCLM ℝ (b i) (testFunIteratedGradientCLM j φ) :
            𝓓((⊤ : Opens E), IteratedGradient E j)) x =
          fderiv ℝ (testFunIteratedGradientCLM j φ : E → IteratedGradient E j) x (b i) := by
        change ∂_{b i} (testFunIteratedGradientCLM j φ) x = _
        exact TestFunction.lineDerivOp_apply_eq_fderiv (testFunIteratedGradientCLM j φ) (b i) x
      rw [hterm, hl]

private lemma continuous_wkp_ofTestFunction_top :
    ∀ k : ℕ, Continuous (Wkp.ofTestFunctionₗ (mu := (volume : Measure E))
      (Omega := (⊤ : Opens E)) (p := 2) k)
  | 0 => by
      let A : 𝓓((⊤ : Opens E), ℝ) →L[ℝ]
          Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
        TestFunction.ambientToLp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))
      have heq : (Wkp.ofTestFunctionₗ (mu := (volume : Measure E)) (Omega := (⊤ : Opens E))
          (p := 2) 0 : 𝓓((⊤ : Opens E), ℝ) →
            Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) = A := by
        funext φ; apply Lp.ext
        have h1 : (Wkp.ofTestFunctionₗ (mu := (volume : Measure E))
            (Omega := (⊤ : Opens E)) (p := 2) 0 φ :
            Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) =
            testFunctionLp (mu := (volume : Measure E)) (Omega := (⊤ : Opens E)) 2 φ :=
          (Wkp.value_zero _).symm.trans (Wkp.value_ofTestFunctionₗ 0 φ)
        have h2 : (testFunctionLp (mu := (volume : Measure E)) (Omega := (⊤ : Opens E)) 2 φ :
            E → ℝ) =ᵐ[(volume : Measure E).restrict ((⊤ : Opens E) : Set E)] (φ : E → ℝ) :=
          testFunctionLp_apply_ae (mu := (volume : Measure E)) (Omega := (⊤ : Opens E)) 2 φ
        have h3 : (A φ : E → ℝ) =ᵐ[(volume : Measure E).restrict ((⊤ : Opens E) : Set E)]
            (φ : E → ℝ) :=
          TestFunction.coeFn_ambientToLp (Ω := (⊤ : Opens E)) (F := ℝ) (n := ⊤)
            (𝕜 := ℝ) (p := 2) (ν := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)) φ
        exact h1.symm ▸ (h2.trans h3.symm)
      exact heq ▸ A.continuous
  | k + 1 => by
      rw [Wkp.continuous_iff_lowerOrder_iteratedGradient k]
      refine ⟨?_, ?_⟩
      · have hlow : (fun φ : 𝓓((⊤ : Opens E), ℝ) ↦
            Wkp.lowerOrder k (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + 1) φ)) =
            Wkp.ofTestFunctionₗ (mu := volume) (Omega := (⊤ : Opens E)) (p := 2) k :=
          funext (Wkp.lowerOrder_ofTestFunctionₗ k)
        exact hlow ▸ continuous_wkp_ofTestFunction_top k
      · let A : 𝓓((⊤ : Opens E), IteratedGradient E k) →L[ℝ]
            Lp (IteratedGradient E k) 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
          TestFunction.ambientToLp ℝ 2 ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))
        have hhigh : (fun φ : 𝓓((⊤ : Opens E), ℝ) ↦
            Wkp.iteratedGradient k (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + 1) φ)) =
            A.comp (testFunIteratedGradientCLM k) := by
          funext φ; apply Lp.ext
          rw [Wkp.iteratedGradient_ofTestFunctionₗ, ContinuousLinearMap.comp_apply]
          filter_upwards [iteratedGradientTestFunctionLp_apply_ae (mu := volume) 2 k φ,
            TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (n := ⊤) (p := 2)
              (ν := (volume : Measure E).restrict ((⊤ : Opens E) : Set E))
              (testFunIteratedGradientCLM k φ)] with x hx1 hx2
          exact hx1.trans ((testFunIteratedGradientCLM_apply k φ x).symm.trans hx2.symm)
        exact hhigh ▸ (A.comp (testFunIteratedGradientCLM k)).continuous

/-- Continuous linear map restricting whole-space smooth test functions `𝓓(⊤, ℝ)` to
`SobolevHk Ω k`. -/
def SobolevHk.ofTestFunctionL : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] SobolevHk Ω k :=
  (SobolevHk.ofWkpCLE Ω k).toContinuousLinearMap.comp
    ((Wkp.restrictL (le_top : Ω ≤ ⊤) k).comp
      ⟨Wkp.ofTestFunctionₗ (mu := volume) (Omega := (⊤ : Opens E)) (p := 2) k,
        continuous_wkp_ofTestFunction_top k⟩)

/-- Definitional unfolding of `SobolevHk.ofTestFunctionL`. -/
theorem SobolevHk.ofTestFunctionL_def (φ : 𝓓((⊤ : Opens E), ℝ)) :
    SobolevHk.ofTestFunctionL (Ω := Ω) (k := k) φ =
      SobolevHk.ofWkp (Wkp.restrictL (le_top : Ω ≤ ⊤) k
        (Wkp.ofTestFunctionₗ (mu := volume) (Omega := (⊤ : Opens E)) (p := 2) k φ)) := by
  rw [SobolevHk.ofTestFunctionL]
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, SobolevHk.ofWkpCLE_apply]

@[simp] theorem SobolevHk.toWkp_ofTestFunctionL (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (SobolevHk.ofTestFunctionL (Ω := Ω) (k := k) φ).toWkp =
      Wkp.restrictL (le_top : Ω ≤ ⊤) k
        (Wkp.ofTestFunctionₗ (mu := volume) (Omega := (⊤ : Opens E)) (p := 2) k φ) := by
  rw [SobolevHk.ofTestFunctionL_def, SobolevHk.toWkp_ofWkp]

/-- Almost everywhere on `Ω`, `valueL (ofTestFunctionL φ)` equals `φ`. -/
theorem SobolevHk.valueL_ofTestFunctionL_ae (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (SobolevHk.valueL (SobolevHk.ofTestFunctionL (Ω := Ω) (k := k) φ) : E → ℝ) =ᵐ[
      volume.restrict (Ω : Set E)] (φ : E → ℝ) := by
  have h1 := Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) k
    (Wkp.ofTestFunctionₗ (mu := volume) (Omega := (⊤ : Opens E)) (p := 2) k φ)
  have h2 := ae_restrict_of_ae_restrict_of_subset (le_top : Ω ≤ ⊤)
    (testFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens E)) 2 φ)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [SobolevHk.valueL_apply, SobolevHk.toWkp_ofTestFunctionL, hx1, Wkp.value_ofTestFunctionₗ]
  exact hx2

/-- When `closure Ω` is compact, `ofTestFunctionL φ` coincides with `ofContDiffOn` on `U = univ`. -/
theorem SobolevHk.ofTestFunctionL_eq_ofContDiffOn (hK : IsCompact (closure (Ω : Set E)))
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    SobolevHk.ofTestFunctionL (Ω := Ω) (k := k) φ =
      SobolevHk.ofContDiffOn (Ω := Ω) isOpen_univ hK (subset_univ _)
        (φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn := by
  rw [SobolevHk.eq_ofContDiffOn_iff]
  exact SobolevHk.valueL_ofTestFunctionL_ae φ

/-- **Density of whole-space smooth test functions in `SobolevHk Ω k`** on bounded Lipschitz
domains `Ω ⊆ ℝ × F`. -/
theorem SobolevHk.denseRange_ofTestFunctionL {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {Ω : Opens (WithLp 2 (ℝ × F))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × F))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × F)))) (k : ℕ) :
    DenseRange (SobolevHk.ofTestFunctionL (Ω := Ω) (k := k)) := by
  have hdense := Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomainWith
    (mu := volume) (Ω := Ω) (p := 2) (by simp) hΩ hb k
  have heq : (SobolevHk.ofTestFunctionL (Ω := Ω) (k := k) : 𝓓((⊤ : Opens _), ℝ) → _) =
      (SobolevHk.ofWkpCLE Ω k) ∘ fun psi ↦ Wkp.restrictL (le_top : Ω ≤ ⊤) k
        (Wkp.ofTestFunctionₗ (mu := volume) (Omega := (⊤ : Opens _)) (p := 2) k psi) := by
    funext psi; apply SobolevHk.ext; simp
  rw [heq]
  exact (SobolevHk.ofWkpCLE Ω k).surjective.denseRange.comp hdense
    (SobolevHk.ofWkpCLE Ω k).continuous

/-- **Density of whole-space smooth test functions in `SobolevHk Ω k`** on bounded Lipschitz
domains `Ω ⊆ ℝ^d` (`MeasureTheory.IsBoundedLipschitzDomain`). -/
theorem SobolevHk.denseRange_ofTestFunctionL_of_isBoundedLipschitzDomain {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    DenseRange (SobolevHk.ofTestFunctionL (Ω := Ω) (k := k)) := by
  have hd : 0 < d := by
    rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, _, _, hL⟩
    exact (hasLipschitzBoundary_iff.mp hL).1
  let e := PDE.euclideanSplitEquiv hd
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨e '' (Ω : Set (EuclideanSpace ℝ (Fin d))), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  obtain ⟨L, hΩ', hb'⟩ := PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  have hΩΩ' : (Ω : Set (EuclideanSpace ℝ (Fin d))) = e ⁻¹' (Ω' : Set _) :=
    (preimage_image_eq _ e.injective).symm
  let Φ : Wkp volume Ω' 2 k ≃ₗᵢ[ℝ] Wkp volume Ω 2 k := PDE.wkpCompLIE e hΩΩ' k
  have hmp := PDE.measurePreserving_restrict_of_lie e hΩΩ'
  have hdense' := Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomainWith
    (mu := volume) (Ω := Ω') (p := 2) (by simp) hΩ' hb' k
  rw [Metric.denseRange_iff]
  intro u ε hε
  let Cinv := ‖(SobolevHk.ofWkpCLE Ω k).toContinuousLinearMap‖
  obtain ⟨ψ, hψ⟩ := Metric.denseRange_iff.mp hdense' (Φ.symm u.toWkp) (ε / (Cinv + 1))
    (div_pos hε (by positivity))
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
    ⟨ψ ∘ e, ψ.contDiff.comp e.contDiff, ψ.hasCompactSupport.comp_homeomorph e.toHomeomorph,
      subset_univ _⟩
  have hΦ_eq : Φ (Wkp.restrictL (le_top : Ω' ≤ ⊤) k
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k ψ)) =
      (SobolevHk.ofTestFunctionL (Ω := Ω) (k := k) φ).toWkp := by
    apply Wkp.ext k; apply Lp.ext
    have hψ_ae : (Wkp.value k (Wkp.restrictL (le_top : Ω' ≤ ⊤) k
        (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k ψ)) : _ → ℝ) =ᵐ[
          volume.restrict (Ω' : Set _)] (ψ : _ → ℝ) := by
      filter_upwards [Wkp.value_restrictL_ae (le_top : Ω' ≤ ⊤) k
          (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k ψ),
        ae_restrict_of_ae_restrict_of_subset (le_top : Ω' ≤ ⊤)
          (testFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens _)) 2 ψ)] with y hy1 hy2
      rw [hy1, Wkp.value_ofTestFunctionₗ]; exact hy2
    exact ((PDE.value_wkpCompLIE_ae e hΩΩ' k _).trans
      (hmp.quasiMeasurePreserving.ae_eq_comp hψ_ae)).trans
      (SobolevHk.valueL_apply (SobolevHk.ofTestFunctionL (Ω := Ω) (k := k) φ) ▸
        SobolevHk.valueL_ofTestFunctionL_ae (Ω := Ω) (k := k) φ).symm
  refine ⟨φ, ?_⟩
  have hsub_eq : u - SobolevHk.ofTestFunctionL (Ω := Ω) (k := k) φ =
      SobolevHk.ofWkpCLE Ω k (u.toWkp - (SobolevHk.ofTestFunctionL (Ω := Ω) (k := k) φ).toWkp) := by
    apply SobolevHk.ext; simp
  rw [dist_eq_norm, hsub_eq]
  have hwkp_dist : ‖u.toWkp - (SobolevHk.ofTestFunctionL φ).toWkp‖ < ε / (Cinv + 1) := by
    rw [← hΦ_eq, ← Φ.apply_symm_apply u.toWkp, ← map_sub, Φ.norm_map, ← dist_eq_norm]
    exact hψ
  calc ‖SobolevHk.ofWkpCLE Ω k (u.toWkp - (SobolevHk.ofTestFunctionL φ).toWkp)‖
      ≤ Cinv * ‖u.toWkp - (SobolevHk.ofTestFunctionL φ).toWkp‖ :=
        (SobolevHk.ofWkpCLE Ω k).toContinuousLinearMap.le_opNorm _
    _ ≤ (Cinv + 1) * ‖u.toWkp - (SobolevHk.ofTestFunctionL φ).toWkp‖ := by
        nlinarith [norm_nonneg (u.toWkp - (SobolevHk.ofTestFunctionL φ).toWkp)]
    _ < (Cinv + 1) * (ε / (Cinv + 1)) := mul_lt_mul_of_pos_left hwkp_dist (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- **Weak lower semicontinuity of the Hilbert--Sobolev norm**: if `(v n)` is norm-bounded and
converges weakly in `SobolevHk Ω k` to `u`, then `‖u‖ ≤ Filter.liminf (fun n ↦ ‖v n‖) atTop`. -/
theorem SobolevHk.norm_le_liminf_of_tendsto_toWeakSpace {v : ℕ → SobolevHk Ω k}
    {u : SobolevHk Ω k} {M : ℝ} (hv_bdd : ∀ n, ‖v n‖ ≤ M)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (SobolevHk Ω k) (v n))
      atTop (𝓝 (toWeakSpace ℝ (SobolevHk Ω k) u))) :
    ‖u‖ ≤ Filter.liminf (fun n ↦ ‖v n‖) atTop := by
  have hcobdd' : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖v n‖) :=
    (Filter.isBoundedUnder_of (f := atTop) ⟨M, hv_bdd⟩).isCoboundedUnder_ge
  by_cases hu0 : u = 0
  · subst hu0; rw [norm_zero]
    exact le_liminf_of_le hcobdd' (.of_forall fun n ↦ norm_nonneg (v n))
  · have hunorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let w : SobolevHk Ω k := ‖u‖⁻¹ • u
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hunorm_pos.le),
        inv_mul_cancel₀ hunorm_pos.ne']
    have hw_u : ⟪w, u⟫_ℝ = ‖u‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hunorm_pos.ne', one_mul]
    have hpair : Tendsto (fun n ↦ ⟪w, v n⟫_ℝ) atTop (𝓝 ‖u‖) := by
      have hlin : Tendsto (fun n ↦ (innerSL ℝ w) (v n)) atTop (𝓝 ((innerSL ℝ w) u)) :=
        (LinearMap.IsWeak.continuous_eval (hB := WeakSpace.isWeak)
          (WeakSpace.pairing ℝ (SobolevHk Ω k)) (innerSL ℝ w)).tendsto
            (toWeakSpace ℝ (SobolevHk Ω k) u) |>.comp hweak
      simpa only [innerSL_apply_apply, hw_u] using hlin
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ n in atTop, ‖u‖ - ε ≤ ‖v n‖ := by
      filter_upwards [(tendsto_order.mp hpair).1 (‖u‖ - ε) (by linarith)] with n hn
      exact hn.le.trans ((real_inner_le_norm w (v n)).trans_eq (by rw [hw_norm, one_mul]))
    linarith [le_liminf_of_le hcobdd' hev]

/-- **Hilbert weak sequential compactness on closed balls of `SobolevHk Ω k`**: every sequence
`(u n)` in `closedBall 0 M` admits a subsequence `u ∘ φ` (`StrictMono φ`) converging weakly in
`SobolevHk Ω k` (and against all Hilbert inner products) to some `u_* ∈ closedBall 0 M` satisfying
`‖u_*‖ ≤ liminf ‖u (φ n)‖`. -/
theorem SobolevHk.exists_subseq_tendsto_toWeakSpace {M : ℝ} {u : ℕ → SobolevHk Ω k}
    (hu : ∀ n, u n ∈ closedBall (0 : SobolevHk Ω k) M) :
    ∃ u_star ∈ closedBall (0 : SobolevHk Ω k) M, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (SobolevHk Ω k) (u (φ n)))
        atTop (𝓝 (toWeakSpace ℝ (SobolevHk Ω k) u_star)) ∧
      (∀ w : SobolevHk Ω k, Tendsto (fun n ↦ ⟪w, u (φ n)⟫_ℝ) atTop (𝓝 ⟪w, u_star⟫_ℝ)) ∧
      ‖u_star‖ ≤ Filter.liminf (fun n ↦ ‖u (φ n)‖) atTop := by
  have hu_norm : ∀ n, ‖u n‖ ≤ M := fun n ↦ mem_closedBall_zero_iff.mp (hu n)
  have hbdd : IsBounded (range fun n ↦ (u n).toWkp) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by
      rintro _ ⟨n, rfl⟩; exact (SobolevHk.norm_toWkp_le (u n)).trans (hu_norm n)⟩
  obtain ⟨w_star, φ, hφ, hweak_wkp⟩ :=
    Wkp.exists_subseq_tendsto_toWeakSpace (mu := volume) (Omega := Ω) (p := 2)
      (by norm_num) (by simp) k hbdd
  let u_star : SobolevHk Ω k := SobolevHk.ofWkp w_star
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ (SobolevHk Ω k) (u (φ n)))
      atTop (𝓝 (toWeakSpace ℝ (SobolevHk Ω k) u_star)) :=
    ((WeakSpace.map (SobolevHk.ofWkpCLE Ω k).toContinuousLinearMap).continuous.tendsto
      (toWeakSpace ℝ _ w_star)).comp hweak_wkp
  have hliminf : ‖u_star‖ ≤ Filter.liminf (fun n ↦ ‖u (φ n)‖) atTop :=
    SobolevHk.norm_le_liminf_of_tendsto_toWeakSpace (fun n ↦ hu_norm (φ n)) hweak
  have hcobdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u (φ n)‖) :=
    Filter.isBoundedUnder_of ⟨(0 : ℝ), fun n ↦ norm_nonneg (u (φ n))⟩
  have hliminf_le : Filter.liminf (fun n ↦ ‖u (φ n)‖) atTop ≤ M :=
    liminf_le_of_frequently_le (Frequently.of_forall fun n ↦ hu_norm (φ n)) hcobdd
  have hinner : ∀ w : SobolevHk Ω k,
      Tendsto (fun n ↦ ⟪w, u (φ n)⟫_ℝ) atTop (𝓝 ⟪w, u_star⟫_ℝ) := fun w ↦ by
    have hlin : Tendsto (fun n ↦ (innerSL ℝ w) (u (φ n))) atTop (𝓝 ((innerSL ℝ w) u_star)) :=
      (LinearMap.IsWeak.continuous_eval (hB := WeakSpace.isWeak)
        (WeakSpace.pairing ℝ (SobolevHk Ω k)) (innerSL ℝ w)).tendsto
          (toWeakSpace ℝ (SobolevHk Ω k) u_star) |>.comp hweak
    simpa only [innerSL_apply_apply] using hlin
  exact ⟨u_star, by rw [mem_closedBall_zero_iff]; exact hliminf.trans hliminf_le, φ, hφ, hweak,
    hinner, hliminf⟩

end SobolevHkOperators

/-! ### Zero-Trace Subspace `SobolevHk0` and Countable Hilbert Bases -/

section SobolevHk0AndBasis

variable {E : Type u} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Zero-trace Hilbert--Sobolev closed subspace $H^k_0(\Omega)$, defined as the preimage of
`TauCeti.wkp0Submodule volume Ω 2 k` under `SobolevHk.toWkpCLE`. -/
def SobolevHk0 (Ω : Opens E) (k : ℕ) : ClosedSubmodule ℝ (SobolevHk Ω k) where
  toSubmodule := (TauCeti.wkp0Submodule volume Ω 2 k).toSubmodule.comap
    (SobolevHk.toWkpCLE Ω k).toLinearMap
  isClosed' := (TauCeti.wkp0Submodule volume Ω 2 k).isClosed.preimage
    (SobolevHk.toWkpCLE Ω k).continuous

@[simp] theorem mem_SobolevHk0_iff {Ω : Opens E} {k : ℕ} {u : SobolevHk Ω k} :
    u ∈ SobolevHk0 Ω k ↔ u.toWkp ∈ TauCeti.wkp0Submodule volume Ω 2 k := Iff.rfl

/-- On any nonempty open set `Ω` in a nontrivial finite-dimensional real inner product space `E`,
`Wkp mu Omega 2 k` is infinite-dimensional over `ℝ`. -/
theorem Wkp.not_finiteDimensional_of_nonempty [Nontrivial E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} (hOmega : (Omega : Set E).Nonempty) (k : ℕ) :
    ¬ FiniteDimensional ℝ (Wkp mu Omega 2 k) := by
  intro hfin
  obtain ⟨x₀, hx₀⟩ := hOmega; obtain ⟨R, hRpos, hRsub⟩ := Metric.isOpen_iff.mp Omega.isOpen x₀ hx₀
  obtain ⟨v, hv⟩ := exists_norm_eq (E := E) zero_le_one
  let n : ℕ := finrank ℝ (Wkp mu Omega 2 k) + 1
  let d : ℝ := R / (2 * (n : ℝ) + 2); have hd_pos : 0 < d := by positivity
  let r : ℝ := d / 4; have hr_pos : 0 < r := by positivity
  let c : Fin n → E := fun i ↦ x₀ + ((i : ℝ) * d) • v
  let φ : ∀ i : Fin n, ContDiffBump (c i) := fun i ↦ ⟨r, 2 * r, hr_pos, by linarith⟩
  have hball_sub (i : Fin n) : ball (c i) r ⊆ (Omega : Set E) := fun y hy ↦ hRsub <| by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have h1 : ‖y - x₀‖ ≤ ‖y - c i‖ + ‖((i : ℝ) * d) • v‖ := by
      simpa [c, sub_add_eq_sub_sub] using norm_sub_le (y - c i) (-(((i : ℝ) * d) • v))
    have h2 : ‖((i : ℝ) * d) • v‖ = (i : ℝ) * d := by
      rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by positivity)]
    have hid : (i : ℝ) * d ≤ (n : ℝ) * d :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt i.isLt)) hd_pos.le
    have hdR : (2 * (n : ℝ) + 2) * d = R := by dsimp [d]; field_simp
    have h3 : r + (n : ℝ) * d < (2 * (n : ℝ) + 2) * d := by dsimp [r]; linarith
    linarith
  have hdisj {i j : Fin n} (hij : i ≠ j) : Disjoint (ball (c i) (2 * r)) (ball (c j) (2 * r)) := by
    refine Metric.ball_disjoint_ball ?_
    have hdiff : 1 ≤ |(i : ℝ) - (j : ℝ)| := by
      have hij' : (i : ℤ) ≠ (j : ℤ) := fun h ↦ hij (Fin.ext (Int.ofNat.inj h))
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij')
    have hcdist : d ≤ dist (c i) (c j) := by
      rw [dist_eq_norm, show c i - c j = (((i : ℝ) - (j : ℝ)) * d) • v by
          simp [c, sub_mul, sub_smul], norm_smul, hv, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos hd_pos]
      nlinarith
    dsimp [r]; linarith
  have hex (i : Fin n) : ∃ w : Wkp mu Omega 2 k,
      (Wkp.value k w : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)] (φ i : E → ℝ) :=
    Wkp.exists_value_ae_eq_of_contDiffOn (mu := mu) (Omega := Omega) (p := 2) k
      ((φ i).contDiff (n := k)).contDiffOn fun m _ ↦
      ((φ i).contDiff.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
        ).memLp_of_hasCompactSupport ((φ i).hasCompactSupport.iteratedFDeriv m)
  choose w hw using hex
  have hlin : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]; intro a ha j
    have horth {i : Fin n} (hij : i ≠ j) : ⟪Wkp.value k (w j), Wkp.value k (w i)⟫_ℝ = 0 := by
      rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
      filter_upwards [hw j, hw i] with x hxj hxi
      change RCLike.re (Wkp.value k (w i) x * starRingEnd ℝ (Wkp.value k (w j) x)) = 0
      rw [starRingEnd_apply, star_trivial, RCLike.re_to_real, hxj, hxi]
      by_cases hx : x ∈ ball (c j) (2 * r)
      · have hnot : x ∉ Function.support (φ i) := by
          rw [(φ i).support_eq]; exact Disjoint.notMem_of_mem_left (hdisj hij.symm) hx
        rw [Function.notMem_support.mp hnot, zero_mul]
      · have hnot : x ∉ Function.support (φ j) := by rwa [(φ j).support_eq]
        rw [Function.notMem_support.mp hnot, mul_zero]
    have hne0 : Wkp.value k (w j) ≠ 0 := fun h0 ↦ by
      have hae0 : ∀ᵐ x ∂mu.restrict (Omega : Set E), (φ j : E → ℝ) x = 0 :=
        (hw j).symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 (mu.restrict (Omega : Set E)))
      have hpos : 0 < (mu.restrict (Omega : Set E)) (ball (c j) r) := by
        rw [Measure.restrict_apply isOpen_ball.measurableSet, Set.inter_eq_left.mpr (hball_sub j)]
        exact isOpen_ball.measure_pos mu (nonempty_ball.mpr hr_pos)
      refine hpos.ne' (measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae0))
      change φ j x ≠ 0; rw [(φ j).one_of_mem_closedBall (ball_subset_closedBall hx)]
      exact one_ne_zero
    let valLM : Wkp mu Omega 2 k →ₗ[ℝ] Lp ℝ 2 (mu.restrict (Omega : Set E)) :=
      { toFun := Wkp.value k, map_add' := Wkp.value_add k, map_smul' := Wkp.value_smul k }
    have hsum : ∑ i, a i • Wkp.value k (w i) = 0 := by
      have h0 : valLM (∑ i, a i • w i) = 0 := by rw [ha, map_zero]
      simpa only [valLM, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul] using h0
    have hpair : ⟪Wkp.value k (w j), ∑ i, a i • Wkp.value k (w i)⟫_ℝ = 0 := by
      rw [hsum, inner_zero_right]
    rw [inner_sum, Finset.sum_eq_single j
      (fun i _ hij ↦ by rw [real_inner_smul_right, horth hij, mul_zero])
      (fun hj ↦ absurd (Finset.mem_univ j) hj), real_inner_smul_right] at hpair
    exact (mul_eq_zero.mp hpair).resolve_right (inner_self_ne_zero.mpr hne0)
  have hle := hlin.fintype_card_le_finrank; simp [n] at hle

/-- On any nonempty open set `Ω` in a nontrivial finite-dimensional real inner product space `E`,
`SobolevHk Ω k` is infinite-dimensional over `ℝ`. -/
theorem SobolevHk.not_finiteDimensional_of_nonempty [Nontrivial E] {Ω : Opens E}
    (hΩ : (Ω : Set E).Nonempty) (k : ℕ) : ¬ FiniteDimensional ℝ (SobolevHk Ω k) :=
  fun _ ↦ Wkp.not_finiteDimensional_of_nonempty (mu := volume) hΩ k
    (LinearEquiv.finiteDimensional (SobolevHk.toWkpCLE Ω k).toLinearEquiv)

/-- On any nonempty open set `Ω` in a nontrivial finite-dimensional real inner product space `E`,
`SobolevHk Ω k` admits an $\mathbb{N}$-indexed Hilbert basis. -/
theorem SobolevHk.exists_hilbertBasis_nat [Nontrivial E] {Ω : Opens E}
    (hΩ : (Ω : Set E).Nonempty) (k : ℕ) : Nonempty (HilbertBasis ℕ ℝ (SobolevHk Ω k)) :=
  (TauCeti.nonempty_hilbertBasis_nat_iff (𝕜 := ℝ) (E := SobolevHk Ω k)).mpr
    ⟨inferInstance, SobolevHk.not_finiteDimensional_of_nonempty hΩ k⟩

end SobolevHk0AndBasis

/-! ### Finite-Rank Orthogonal Projections along a Hilbert Basis -/

section HilbertBasisProjection

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Squared norm of a finite-subset orthogonal projection equals the finite Parseval sum. -/
theorem norm_projection_finset_sq (b : HilbertBasis ι 𝕜 H) (s : Finset ι) (v : H) :
    ‖b.projection (s : Set ι) v‖ ^ 2 = ∑ k ∈ s, ‖⟪b k, v⟫_𝕜‖ ^ 2 := by
  have h1 := b.hasSum_norm_projection_sq (s : Set ι) v
  have hsum : ∑ i ∈ s, (s : Set ι).indicator (fun i ↦ ‖⟪b i, v⟫_𝕜‖ ^ 2) i =
      ∑ k ∈ s, ‖⟪b k, v⟫_𝕜‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ Set.indicator_of_mem hi _
  have h2 : HasSum (fun i ↦ (s : Set ι).indicator (fun i ↦ ‖⟪b i, v⟫_𝕜‖ ^ 2) i)
      (∑ k ∈ s, ‖⟪b k, v⟫_𝕜‖ ^ 2) :=
    hsum ▸ hasSum_sum_of_ne_finset_zero fun i hi ↦ Set.indicator_of_notMem hi _
  exact h1.unique h2

/-- Pythagorean identity `‖v - b.projection s v‖ ^ 2 + ‖b.projection s v‖ ^ 2 = ‖v‖ ^ 2`. -/
theorem norm_sq_sub_projection_add_norm_projection_sq (b : HilbertBasis ι 𝕜 H) (s : Set ι)
    (v : H) : ‖v - b.projection s v‖ ^ 2 + ‖b.projection s v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hcompl : b.projection sᶜ v = v - b.projection s v := by
    simp [b.projection_compl]
  have hsum := (b.hasSum_norm_projection_sq sᶜ v).add (b.hasSum_norm_projection_sq s v)
  have hfun : (fun i ↦ sᶜ.indicator (fun i ↦ ‖⟪b i, v⟫_𝕜‖ ^ 2) i +
      s.indicator (fun i ↦ ‖⟪b i, v⟫_𝕜‖ ^ 2) i) = fun i ↦ ‖⟪b i, v⟫_𝕜‖ ^ 2 := by
    funext i; by_cases hi : i ∈ s <;> simp [hi]
  rw [hfun, hcompl] at hsum
  exact hsum.unique (b.hasSum_norm_inner_sq v)

/-- Pythagorean residual identity for a finite-subset projection `b.projection (s : Set ι)`. -/
theorem norm_sq_sub_projection_finset (b : HilbertBasis ι 𝕜 H) (s : Finset ι) (v : H) :
    ‖v - b.projection (s : Set ι) v‖ ^ 2 + ∑ k ∈ s, ‖⟪b k, v⟫_𝕜‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← norm_projection_finset_sq b s v, norm_sq_sub_projection_add_norm_projection_sq]

/-- Uniform convergence of finite-rank orthogonal projections `b.projection (K a)` on compact
sets along any filter `K → atTop`. -/
theorem tendstoUniformlyOn_projection_of_isCompact {α : Type*} {l : Filter α}
    (b : HilbertBasis ι 𝕜 H) {K : α → Finset ι} (hK : Filter.Tendsto K l Filter.atTop)
    {W : Set H} (hW : IsCompact W) :
    TendstoUniformlyOn (fun a x ↦ b.projection (K a : Set ι) x) id l W := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hδ3 : 0 < δ / 3 := by linarith
  obtain ⟨t, -, ht_sub⟩ := hW.elim_nhds_subcover (fun g ↦ ball g (δ / 3))
    (fun g _ ↦ ball_mem_nhds g hδ3)
  have hev : ∀ᶠ a in l, ∀ g ∈ t, ‖b.projection (K a : Set ι) g - g‖ < δ / 3 :=
    (Filter.eventually_all_finset t).mpr fun g _ ↦ by
      simpa only [dist_eq_norm] using
        Metric.tendsto_nhds.mp (b.tendsto_projection_apply hK g) (δ / 3) hδ3
  filter_upwards [hev] with a ha f hf
  obtain ⟨g, hgt, hfg_mem⟩ := Set.mem_iUnion₂.mp (ht_sub hf)
  have hfg : ‖f - g‖ < δ / 3 := by simpa only [mem_ball, dist_eq_norm] using hfg_mem
  set P := b.projection (K a : Set ι)
  have hproj_fg : ‖P (f - g)‖ ≤ ‖f - g‖ :=
    (P.le_opNorm (f - g)).trans (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (b.norm_projection_le (K a : Set ι)) (norm_nonneg (f - g)))
  have hsplit : P f - f = (P (f - g) + (P g - g)) - (f - g) := by rw [map_sub]; abel
  rw [id_eq, dist_comm, dist_eq_norm]
  calc
    ‖P f - f‖
      ≤ ‖P (f - g) + (P g - g)‖ + ‖f - g‖ := by rw [hsplit]; exact norm_sub_le _ _
    _ ≤ ‖P (f - g)‖ + ‖P g - g‖ + ‖f - g‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖f - g‖ + ‖P g - g‖ + ‖f - g‖ := by gcongr
    _ < δ / 3 + δ / 3 + δ / 3 := add_lt_add (add_lt_add hfg (ha g hgt)) hfg
    _ = δ := by ring

end HilbertBasisProjection

end Sobolev
