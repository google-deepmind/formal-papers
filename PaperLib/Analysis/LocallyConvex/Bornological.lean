module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.LocallyConvex.Polar
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.LocallyConvex.Bipolar
import TauCeti.Analysis.LocallyConvex.IsWeak
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Barrels, Bornological Spaces, and Mackey Dual Boundedness

This module formalizes Bourbaki's geometric theory of barrels, dual equicontinuity, Mackey's
theorem on the duality invariance of von Neumann bounded sets, bornivorous sets and seminorms, and
the characterization, metrizability, permanence, and separation theory of bornological locally
convex spaces.

## Main declarations

- `IsBarrel`, `IsBarrel.setOfPred_gauge_le_one`, `IsBarrel.lowerSemicontinuous_gaugeSeminorm`,
  `Seminorm.isBarrel_closedBall`, `barrelledSpace_iff_forall_isBarrel_mem_nhds`: barrels, Minkowski
  gauge duality with lower semicontinuous seminorms, and Bourbaki's barrel criterion.
- `barrelledSpace_iff_polar_of_pointwise_bddAbove`,
  `barrelledSpace_iff_polar_of_weakDual_isVonNBounded`,
  `barrelledSpace_iff_equicontinuous_of_pointwise_bddAbove`,
  `BarrelledSpace.of_isOpenMap_surjective`:
  weak-$*$ polar/equicontinuity characterizations and quotient permanence.
- `Bornology.isVonNBounded_mackey_tfae`, `Bornology.isVonNBounded_iff_isVonNBounded_toWeakSpace`,
  `Bornology.isVonNBounded_iff_forall_strongDual_isBounded`: Mackey's dual boundedness theorem.
- `Bornology.IsBornivorous`, `Seminorm.IsBornivorous`, `BornologicalSpace`,
  `bornologicalSpace_tfae`, `BornologicalSpace.continuous_of_isVonNBounded_image`,
  `FirstCountableTopology.instBornologicalSpace`,
  `TauCeti.FinalLocallyConvexTopology.bornologicalSpace`,
  `BornologicalSpace.of_isOpenMap_surjective`: bornivorous sets/seminorms and bornological spaces.
- `separation_euclideanSpace_fin_two`, `not_barrelledSpace_weakSpace_lp_two`,
  `not_bornologicalSpace_weakSpace_lp_two`: nontrivial separation witnesses on $\mathbb{R}^2$ and
  $\sigma(\ell^2, (\ell^2)')$.

## References

* Thomas E. Gilsdorf, *Valdivia's lifting theorem for non-metrizable spaces. Preprint*,
  arXiv:2205.15497 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function Set Topology
open scoped ComplexOrder Pointwise

universe u

section InternalHelpers

private structure SeminormCopy {𝕜 : Type*} (E : Type*) [SeminormedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (p : Seminorm 𝕜 E) where
  val : E

private lemma seminormCopy_val_injective {𝕜 E : Type*} [SeminormedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {p : Seminorm 𝕜 E} :
    Injective (SeminormCopy.val : SeminormCopy E p → E) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congr_arg SeminormCopy.mk h

private instance {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) : AddCommGroup (SeminormCopy E p) :=
  let _ : Zero (SeminormCopy E p) := ⟨⟨0⟩⟩
  let _ : Add (SeminormCopy E p) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
  let _ : Neg (SeminormCopy E p) := ⟨fun a ↦ ⟨-a.val⟩⟩
  let _ : Sub (SeminormCopy E p) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
  let _ : SMul ℕ (SeminormCopy E p) := ⟨fun n a ↦ ⟨n • a.val⟩⟩
  let _ : SMul ℤ (SeminormCopy E p) := ⟨fun n a ↦ ⟨n • a.val⟩⟩
  seminormCopy_val_injective.addCommGroup SeminormCopy.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) : Norm (SeminormCopy E p) where norm a := p a.val

private instance {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) : Module 𝕜 (SeminormCopy E p) :=
  let _ : SMul 𝕜 (SeminormCopy E p) := ⟨fun c a ↦ ⟨c • a.val⟩⟩
  seminormCopy_val_injective.module 𝕜
    { toFun := SeminormCopy.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

private noncomputable instance {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) : SeminormedAddCommGroup (SeminormCopy E p) :=
  .ofCore { norm_nonneg a := apply_nonneg p a.val, norm_smul c a := map_smul_eq_mul p c a.val,
            norm_triangle a b := map_add_le_add p a.val b.val }

private instance {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) : NormedSpace 𝕜 (SeminormCopy E p) where
  norm_smul_le c a := (map_smul_eq_mul p c a.val).le

private def toSeminormCopy {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) : E →ₗ[𝕜] SeminormCopy E p :=
  { toFun x := ⟨x⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }

private lemma norm_toSeminormCopy {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) (x : E) : ‖toSeminormCopy p x‖ = p x := rfl

private lemma continuous_toSeminormCopy_comp {𝕜 G E : Type*} [NormedField 𝕜]
    [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [AddCommGroup E] [Module 𝕜 E] {p : Seminorm 𝕜 E} {g : G →ₗ[𝕜] E}
    (hpg : Continuous (p.comp g)) : Continuous (toSeminormCopy p ∘ g) := by
  change Continuous ((toSeminormCopy p).comp g)
  refine continuous_of_continuousAt_zero ((toSeminormCopy p).comp g) ?_
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Seminorm.ball_mem_nhds hpg hε] with x hx
  simpa [dist_zero_right, norm_toSeminormCopy, Seminorm.mem_ball_zero] using hx

private lemma continuous_toSeminormCopy {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {p : Seminorm 𝕜 E} (hp : Continuous p) :
    Continuous (toSeminormCopy p) :=
  continuous_toSeminormCopy_comp (g := LinearMap.id) hp

private lemma rclike_polynormableSpace {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] : PolynormableSpace 𝕜 E := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  infer_instance

private lemma continuous_toSeminormCopy_of_isBornivorous {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {p : Seminorm 𝕜 E} (hp : ∀ B : Set E, IsVonNBounded 𝕜 B → BddAbove (p '' B))
    (hmap : ∀ f : E →ₗ[𝕜] SeminormCopy E p,
      (∀ B : Set E, IsVonNBounded 𝕜 B → IsVonNBounded 𝕜 (f '' B)) → Continuous f) :
    Continuous p := by
  refine continuous_norm.comp (hmap (toSeminormCopy p) fun B hB ↦ ?_)
  rw [NormedSpace.isVonNBounded_iff 𝕜, isBounded_iff_forall_norm_le]
  obtain ⟨M, hM⟩ := hp B hB
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hM (mem_image_of_mem p hx)

private lemma image_absorbs_of_absorbs_preimage {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) {U : Set E} {B : Set F}
    (h : Absorbs ℝ U (e.symm '' B)) : Absorbs ℝ (e '' U) B :=
  h.eventually.mono fun c hc x hx ↦
    let ⟨u, hu, hcu⟩ := hc (mem_image_of_mem e.symm hx)
    ⟨e u, mem_image_of_mem e hu,
      (e.map_smul c u).symm.trans ((congr_arg e hcu).trans (e.apply_symm_apply x))⟩

end InternalHelpers

section Definitions

/-- A subset $T \subseteq E$ is a *barrel* over $\mathbb{K}$ if $T$ is closed in $E$,
$\mathbb{R}$-absorbent in $E$, and absolutely convex over $\mathbb{K}$. -/
def IsBarrel (𝕜 : Type*) {E : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [Module ℝ E] [TopologicalSpace E] (T : Set E) : Prop :=
  IsClosed T ∧ Absorbent ℝ T ∧ AbsConvex 𝕜 T

/-- Definitional unfolding of `IsBarrel`. -/
lemma isBarrel_def (𝕜 : Type*) {E : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [Module ℝ E] [TopologicalSpace E] (T : Set E) :
    IsBarrel 𝕜 T = (IsClosed T ∧ Absorbent ℝ T ∧ AbsConvex 𝕜 T) := rfl

/-- Characterization of `IsBarrel`. -/
@[simp, grind =]
theorem isBarrel_iff {𝕜 E : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [Module ℝ E] [TopologicalSpace E] {T : Set E} :
    IsBarrel 𝕜 T ↔ IsClosed T ∧ Absorbent ℝ T ∧ AbsConvex 𝕜 T := Iff.rfl

namespace IsBarrel

section BasicProjections

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
  [AddCommMonoid E] [SMul 𝕜 E] [Module ℝ E] [TopologicalSpace E] {T : Set E}

/-- Every barrel is topologically closed. -/
protected lemma isClosed (hT : IsBarrel 𝕜 T) : IsClosed T := hT.1

/-- Every barrel is $\mathbb{R}$-absorbent. -/
protected lemma absorbent (hT : IsBarrel 𝕜 T) : Absorbent ℝ T := hT.2.1

/-- Every barrel is absolutely convex over $\mathbb{K}$. -/
protected lemma absConvex (hT : IsBarrel 𝕜 T) : AbsConvex 𝕜 T := hT.2.2

/-- Every barrel is balanced over $\mathbb{K}$. -/
protected lemma balanced (hT : IsBarrel 𝕜 T) : Balanced 𝕜 T := hT.2.2.1

/-- Every barrel is convex over $\mathbb{K}$. -/
protected lemma convex (hT : IsBarrel 𝕜 T) : Convex 𝕜 T := hT.2.2.2

end BasicProjections

section ZeroMem

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
  [AddCommGroup E] [SMul 𝕜 E] [Module ℝ E] [TopologicalSpace E] {T : Set E}

/-- Every barrel contains `0`. -/
protected lemma zero_mem (hT : IsBarrel 𝕜 T) : (0 : E) ∈ T := hT.absorbent.zero_mem

/-- Every barrel is nonempty. -/
protected lemma nonempty (hT : IsBarrel 𝕜 T) : T.Nonempty := ⟨0, hT.zero_mem⟩

end ZeroMem

end IsBarrel

/-- A subset $U \subseteq E$ is *bornivorous* over $\mathbb{K}$ if $U$ absorbs every von Neumann
bounded subset $B \subseteq E$. -/
def Bornology.IsBornivorous (𝕜 : Type*) {E : Type*} [SeminormedRing 𝕜] [SMul 𝕜 E] [Zero E]
    [TopologicalSpace E] (U : Set E) : Prop :=
  ∀ B : Set E, IsVonNBounded 𝕜 B → Absorbs 𝕜 U B

/-- Definitional unfolding of `Bornology.IsBornivorous`. -/
lemma Bornology.isBornivorous_def (𝕜 : Type*) {E : Type*} [SeminormedRing 𝕜] [SMul 𝕜 E] [Zero E]
    [TopologicalSpace E] (U : Set E) :
    Bornology.IsBornivorous 𝕜 U = (∀ B : Set E, IsVonNBounded 𝕜 B → Absorbs 𝕜 U B) := rfl

/-- Characterization of `Bornology.IsBornivorous`. -/
@[simp, grind =]
theorem Bornology.isBornivorous_iff {𝕜 E : Type*} [SeminormedRing 𝕜] [SMul 𝕜 E] [Zero E]
    [TopologicalSpace E] {U : Set E} :
    Bornology.IsBornivorous 𝕜 U ↔ ∀ B : Set E, IsVonNBounded 𝕜 B → Absorbs 𝕜 U B := Iff.rfl

/-- Every $0$-neighborhood in $E$ is bornivorous. -/
lemma Bornology.isBornivorous_of_mem_nhds_zero {𝕜 E : Type*} [SeminormedRing 𝕜] [SMul 𝕜 E]
    [Zero E] [TopologicalSpace E] {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    Bornology.IsBornivorous 𝕜 U := fun _ hB ↦ hB hU

/-- Every superset of a bornivorous set is bornivorous. -/
lemma Bornology.IsBornivorous.mono {𝕜 E : Type*} [SeminormedRing 𝕜] [SMul 𝕜 E] [Zero E]
    [TopologicalSpace E] {U V : Set E} (hU : Bornology.IsBornivorous 𝕜 U) (hUV : U ⊆ V) :
    Bornology.IsBornivorous 𝕜 V := fun B hB ↦ (hU B hB).mono_left hUV

/-- Every bornivorous set in a topological vector space with continuous scalar multiplication is
absorbent. -/
lemma Bornology.IsBornivorous.absorbent {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E] {U : Set E}
    (hU : Bornology.IsBornivorous 𝕜 U) : Absorbent 𝕜 U :=
  fun x ↦ hU {x} (isVonNBounded_singleton x)

/-- A $\mathbb{K}$-seminorm $p$ on $E$ is *bornivorous* if $p(B)$ is bounded above in $\mathbb{R}$
for every von Neumann bounded subset $B \subseteq E$. -/
def Seminorm.IsBornivorous {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (p : Seminorm 𝕜 E) : Prop :=
  ∀ B : Set E, IsVonNBounded 𝕜 B → BddAbove (p '' B)

/-- Definitional unfolding of `Seminorm.IsBornivorous`. -/
lemma Seminorm.isBornivorous_def {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (p : Seminorm 𝕜 E) :
    p.IsBornivorous = (∀ B : Set E, IsVonNBounded 𝕜 B → BddAbove (p '' B)) := rfl

/-- Characterization of `Seminorm.IsBornivorous`. -/
@[simp, grind =]
theorem Seminorm.isBornivorous_iff {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {p : Seminorm 𝕜 E} :
    p.IsBornivorous ↔ ∀ B : Set E, IsVonNBounded 𝕜 B → BddAbove (p '' B) := Iff.rfl

/-- Every continuous $\mathbb{K}$-seminorm is bornivorous. -/
lemma Seminorm.isBornivorous_of_continuous {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {p : Seminorm 𝕜 E} (hp : Continuous p) :
    p.IsBornivorous := by
  intro B hB
  obtain ⟨r, hr_pos, hr⟩ := (hB (Seminorm.ball_mem_nhds hp one_pos)).exists_pos
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 r
  have hc_pos : 0 < ‖c‖ := hr_pos.trans hc
  have hsub : B ⊆ p.ball 0 ‖c‖ := by
    simpa [Seminorm.smul_ball_zero (norm_pos_iff.mp hc_pos)] using hr c hc.le
  exact ⟨‖c‖, forall_mem_image.mpr fun x hx ↦ (p.mem_ball_zero.mp (hsub hx)).le⟩

/-- A topological module $E$ over $\mathbb{K}$ is *bornological* if every bornivorous
$\mathbb{K}$-seminorm on $E$ is continuous. -/
class BornologicalSpace (𝕜 E : Type*) [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop where
  /-- Every bornivorous seminorm on a bornological space is continuous. -/
  continuous_of_isBornivorous : ∀ p : Seminorm 𝕜 E, p.IsBornivorous → Continuous p

/-- In a bornological space, every bornivorous seminorm is continuous. -/
theorem Seminorm.continuous_of_isBornivorous {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [BornologicalSpace 𝕜 E] {p : Seminorm 𝕜 E}
    (hp : p.IsBornivorous) : Continuous p :=
  BornologicalSpace.continuous_of_isBornivorous p hp

/-- Characterization of `BornologicalSpace 𝕜 E` via continuity of bornivorous seminorms. -/
theorem bornologicalSpace_iff (𝕜 E : Type*) [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] :
    BornologicalSpace 𝕜 E ↔ ∀ p : Seminorm 𝕜 E, p.IsBornivorous → Continuous p :=
  ⟨fun h ↦ h.continuous_of_isBornivorous, fun h ↦ ⟨h⟩⟩

end Definitions

section BarrelCharacterizations

section GaugeBarrel

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]

/-- The Minkowski gauge of a barrel $T \subseteq E$ bundled as a $\mathbb{K}$-seminorm. -/
noncomputable def IsBarrel.gaugeSeminorm {T : Set E} (hT : IsBarrel 𝕜 T) : Seminorm 𝕜 E :=
  _root_.gaugeSeminorm hT.balanced (hT.convex.lift ℝ) hT.absorbent

/-- Pointwise evaluation of `hT.gaugeSeminorm` agrees with `gauge T`. -/
@[simp, grind =]
lemma IsBarrel.gaugeSeminorm_apply {T : Set E} (hT : IsBarrel 𝕜 T) (x : E) :
    hT.gaugeSeminorm x = gauge T x := rfl

section ContinuousSMulReal

variable [ContinuousSMul ℝ E]

/-- For every barrel $T \subseteq E$, its Minkowski gauge satisfies
$\{x \in E \mid \mu_T(x) \le 1\} = T$. -/
theorem IsBarrel.setOfPred_gauge_le_one {T : Set E} (hT : IsBarrel 𝕜 T) :
    {x : E | gauge T x ≤ 1} = T := by
  refine Subset.antisymm (fun x hx ↦ ?_) self_subset_setOfPred_gauge_le_one
  rw [← hT.isClosed.closure_eq]
  exact mem_closure_of_gauge_le_one (hT.convex.lift ℝ) hT.zero_mem hT.absorbent hx

/-- The closed unit ball of `hT.gaugeSeminorm` coincides with the barrel $T$. -/
@[simp]
theorem IsBarrel.closedBall_gaugeSeminorm {T : Set E} (hT : IsBarrel 𝕜 T) :
    hT.gaugeSeminorm.closedBall 0 1 = T :=
  (Seminorm.closedBall_zero_eq _).trans hT.setOfPred_gauge_le_one

/-- For every barrel $T \subseteq E$, its Minkowski gauge $\mu_T \colon E \to \mathbb{R}$ is lower
semicontinuous. -/
theorem IsBarrel.lowerSemicontinuous_gauge {T : Set E} (hT : IsBarrel 𝕜 T) :
    LowerSemicontinuous (gauge T) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · convert isClosed_empty
    ext x
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
    exact fun h ↦ hr.not_ge ((gauge_nonneg x).trans h)
  · have heq : gauge T ⁻¹' Iic (0 : ℝ) = ⋂ m : ℕ, (fun x : E ↦ ((m : ℝ) + 1) • x) ⁻¹' T := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_iInter]
      refine ⟨fun hx m ↦ ?_, fun hx ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
      · have hm : 0 < (m : ℝ) + 1 := by positivity
        apply setOfPred_gauge_lt_one_subset_self (hT.convex.lift ℝ) hT.zero_mem hT.absorbent
        rw [mem_ofPred_eq, gauge_smul_of_nonneg hm.le, le_antisymm hx (gauge_nonneg x), smul_zero]
        exact one_pos
      · rw [zero_add]
        obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
        have hm_pos : 0 < (m : ℝ) + 1 := by positivity
        have hmem : x ∈ ((m : ℝ) + 1)⁻¹ • T := by
          rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hm_pos.ne'), inv_inv]; exact hx m
        exact (gauge_le_of_mem (inv_nonneg.mpr hm_pos.le) hmem).trans
          (by rw [inv_le_comm₀ hm_pos hε]; linarith)
    rw [heq]
    exact isClosed_iInter fun m ↦ hT.isClosed.preimage (continuous_const_smul _)
  · have heq : gauge T ⁻¹' Iic r = r • T := by
      ext x
      have hmem_T : r⁻¹ • x ∈ T ↔ gauge T (r⁻¹ • x) ≤ 1 :=
        Iff.symm (Set.ext_iff.mp hT.setOfPred_gauge_le_one (r⁻¹ • x))
      rw [mem_preimage, mem_Iic, mem_smul_set_iff_inv_smul_mem₀ hr.ne', hmem_T,
        gauge_smul_of_nonneg (inv_nonneg.mpr hr.le), smul_eq_mul, inv_mul_le_iff₀ hr, mul_one]
    rw [heq]
    exact (Homeomorph.smulOfNeZero r hr.ne').isClosedMap T hT.isClosed

/-- For every barrel $T \subseteq E$, its Minkowski gauge seminorm is lower semicontinuous. -/
theorem IsBarrel.lowerSemicontinuous_gaugeSeminorm {T : Set E} (hT : IsBarrel 𝕜 T) :
    LowerSemicontinuous hT.gaugeSeminorm := hT.lowerSemicontinuous_gauge

end ContinuousSMulReal

/-- For every lower semicontinuous $\mathbb{K}$-seminorm $p$ on $E$ and positive radius $r > 0$,
the closed ball $p.\mathrm{closedBall}\ 0\ r$ is a barrel in $E$. -/
theorem Seminorm.isBarrel_closedBall {p : Seminorm 𝕜 E} (hp : LowerSemicontinuous p)
    {r : ℝ} (hr : 0 < r) : IsBarrel 𝕜 (p.closedBall 0 r) :=
  ⟨p.closedBall_zero_eq.symm ▸ hp.isClosed_preimage r,
    fun x ↦ (p.absorbent_closedBall_zero hr x).restrict_scalars
      ((tendsto_algebraMap_cobounded ℝ 𝕜).congr Algebra.algebraMap_eq_smul_one),
    p.balanced_closedBall_zero r, convex_RCLike_iff_convex_real.mpr (p.convex_closedBall 0 r)⟩

/-- For every lower semicontinuous $\mathbb{K}$-seminorm $p$ on $E$, the closed unit ball
$\{x \in E \mid p(x) \le 1\}$ is a barrel in $E$. -/
theorem Seminorm.isBarrel_setOfPred_le_one {p : Seminorm 𝕜 E} (hp : LowerSemicontinuous p) :
    IsBarrel 𝕜 {x : E | p x ≤ 1} :=
  p.closedBall_zero_eq (r := 1) ▸ p.isBarrel_closedBall hp one_pos

/-- **Bourbaki Barrel Characterization of Barrelled Spaces.** A topological vector space $E$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is barrelled if and only if every barrel $T \subseteq E$
is a neighborhood of $0$ in $E$. -/
theorem barrelledSpace_iff_forall_isBarrel_mem_nhds
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] :
    BarrelledSpace 𝕜 E ↔ ∀ T : Set E, IsBarrel 𝕜 T → T ∈ 𝓝 (0 : E) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  refine ⟨fun _ T hT ↦ ?_, fun h ↦
    ⟨fun p hp ↦ Seminorm.continuous' (r := 1) (h _ (p.isBarrel_closedBall hp one_pos))⟩⟩
  have hcont := Seminorm.continuous_of_lowerSemicontinuous hT.gaugeSeminorm
    hT.lowerSemicontinuous_gaugeSeminorm
  exact mem_of_superset (Seminorm.ball_mem_nhds hcont one_pos)
    ((Seminorm.ball_subset_closedBall _ _ _).trans_eq hT.closedBall_gaugeSeminorm)

end GaugeBarrel

section DualEquicontinuity

/-- A subset $H \subseteq E'$ of the strong dual is von Neumann bounded in the weak-$*$ topology
$\sigma(E', E)$ if and only if it is pointwise bounded on every $x \in E$. -/
theorem StrongDual.isVonNBounded_toWeakDual_image_iff {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {H : Set (StrongDual 𝕜 E)} :
    IsVonNBounded 𝕜 (StrongDual.toWeakDual '' H) ↔
      ∀ x : E, BddAbove ((fun φ : StrongDual 𝕜 E ↦ ‖φ x‖) '' H) := by
  rw [LinearMap.IsWeak.isVonNBounded_iff (WeakDual.pairing 𝕜 E)]
  exact forall_congr' fun x ↦ by rw [← image_comp]; rfl

/-- A subset $H \subseteq E'$ of continuous linear functionals on a topological vector space $E$ is
equicontinuous if and only if $H$ is contained in the polar $U^\circ$ of some $0$-neighborhood
$U \subseteq E$. -/
theorem StrongDual.equicontinuous_iff_exists_mem_nhds_polar {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] {H : Set (StrongDual 𝕜 E)} :
    Equicontinuous (fun (φ : H) (x : E) ↦ (φ : StrongDual 𝕜 E) x) ↔
      ∃ U ∈ 𝓝 (0 : E), H ⊆ StrongDual.polar 𝕜 U := by
  constructor
  · intro heq
    have h0 := Metric.equicontinuousAt_iff_right.mp (heq 0) 1 one_pos
    refine ⟨{x : E | ∀ φ : H, ‖(φ : StrongDual 𝕜 E) x‖ ≤ 1}, ?_, fun φ hφ x hx ↦ hx ⟨φ, hφ⟩⟩
    filter_upwards [h0] with x hx φ
    simpa using (hx φ).le
  · rintro ⟨U, hU, hHU⟩ x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨c, hc0, hcε⟩ := NormedField.exists_norm_lt 𝕜 hε
    have hc_ne : c ≠ 0 := norm_pos_iff.mp hc0
    have hV : (fun x ↦ x₀ + x) '' (c • U) ∈ 𝓝 x₀ := by
      rw [← map_add_left_nhds_zero]
      exact image_mem_map ((set_smul_mem_nhds_zero_iff hc_ne).mpr hU)
    filter_upwards [hV] with x hx φ
    rcases hx with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [map_add, dist_eq_norm, sub_add_cancel_left, norm_neg, map_smul, norm_smul]
    exact (mul_le_of_le_one_right hc0.le (hHU φ.property u hu)).trans_lt hcε

section LocallyConvexDual

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]

/-- **Dual Polar Characterization of Barrelled Spaces.** A locally convex space $E$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is barrelled if and only if every pointwise bounded
subset $H \subseteq E'$ is contained in the polar $U^\circ$ of some $0$-neighborhood
$U \subseteq E$. -/
theorem barrelledSpace_iff_polar_of_pointwise_bddAbove :
    BarrelledSpace 𝕜 E ↔
      ∀ H : Set (StrongDual 𝕜 E),
        (∀ x : E, BddAbove ((fun φ : StrongDual 𝕜 E ↦ ‖φ x‖) '' H)) →
          ∃ U ∈ 𝓝 (0 : E), H ⊆ StrongDual.polar 𝕜 U := by
  rw [barrelledSpace_iff_forall_isBarrel_mem_nhds]
  constructor
  · intro hbar H hH
    have hT_barrel : IsBarrel 𝕜 ((topDualPairing 𝕜 E).polar H) := by
      refine ⟨?_, ?_, (topDualPairing 𝕜 E).absConvex_polar H⟩
      · rw [LinearMap.polar_eq_iInter]
        exact isClosed_biInter fun φ _ ↦ isClosed_le φ.continuous.norm continuous_const
      · intro x
        obtain ⟨M, hM⟩ := hH x
        refine Absorbs.of_norm ⟨max M 0 + 1, fun c hc y hy ↦ ?_⟩
        rw [mem_singleton_iff.mp hy]
        have hc_abs : max M 0 + 1 ≤ |c| := by rwa [Real.norm_eq_abs] at hc
        have hm_pos : 0 < max M 0 + 1 := add_pos_of_nonneg_of_pos (le_max_right M 0) one_pos
        have hc_pos : 0 < |c| := lt_of_lt_of_le hm_pos hc_abs
        rw [mem_smul_set_iff_inv_smul_mem₀ (abs_pos.mp hc_pos)]
        intro φ hφ
        have hφx : ‖φ x‖ ≤ max M 0 := (hM (mem_image_of_mem _ hφ)).trans (le_max_left M 0)
        rw [topDualPairing_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, norm_smul,
          RCLike.norm_ofReal, abs_inv, ← div_eq_inv_mul, div_le_one hc_pos]
        exact (hφx.trans (lt_add_one _).le).trans hc_abs
    exact ⟨(topDualPairing 𝕜 E).polar H, hbar _ hT_barrel, (topDualPairing 𝕜 E).subset_bipolar H⟩
  · intro hpol T hT
    have hT_polar_bdd :
        ∀ x : E, BddAbove ((fun φ : StrongDual 𝕜 E ↦ ‖φ x‖) '' StrongDual.polar 𝕜 T) := by
      intro x
      obtain ⟨r, hr_pos, hr⟩ := (hT.absorbent x).exists_pos
      refine ⟨r, forall_mem_image.mpr fun φ hφ ↦ ?_⟩
      obtain ⟨y, hy, hxy⟩ := hr r (by rw [Real.norm_of_nonneg hr_pos.le]) (mem_singleton x)
      have hx_eq : x = (r : 𝕜) • y := (RCLike.real_smul_eq_coe_smul r y).symm.trans hxy |>.symm
      rw [hx_eq, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos]
      exact mul_le_of_le_one_right hr_pos.le (hφ y hy)
    obtain ⟨U, hU, hTU⟩ := hpol (StrongDual.polar 𝕜 T) hT_polar_bdd
    refine mem_of_superset hU ?_
    calc U ⊆ (topDualPairing 𝕜 E).polar (StrongDual.polar 𝕜 U) :=
          (topDualPairing 𝕜 E).flip.subset_bipolar U
      _ ⊆ (topDualPairing 𝕜 E).polar (StrongDual.polar 𝕜 T) :=
          (topDualPairing 𝕜 E).polar_antitone hTU
      _ = closure T := hT.absConvex.bipolar_eq_closure hT.nonempty
      _ = T := hT.isClosed.closure_eq

/-- Weak-$*$ von Neumann boundedness formulation of the dual polar characterization of barrelled
locally convex spaces. -/
theorem barrelledSpace_iff_polar_of_weakDual_isVonNBounded :
    BarrelledSpace 𝕜 E ↔
      ∀ H : Set (StrongDual 𝕜 E), IsVonNBounded 𝕜 (StrongDual.toWeakDual '' H) →
        ∃ U ∈ 𝓝 (0 : E), H ⊆ StrongDual.polar 𝕜 U := by
  simp_rw [StrongDual.isVonNBounded_toWeakDual_image_iff]
  exact barrelledSpace_iff_polar_of_pointwise_bddAbove

/-- Equicontinuity formulation of the Banach--Steinhaus dual characterization of barrelled locally
convex spaces: $E$ is barrelled if and only if every pointwise bounded subset $H \subseteq E'$ is
equicontinuous on $E$. -/
theorem barrelledSpace_iff_equicontinuous_of_pointwise_bddAbove :
    BarrelledSpace 𝕜 E ↔
      ∀ H : Set (StrongDual 𝕜 E),
        (∀ x : E, BddAbove ((fun φ : StrongDual 𝕜 E ↦ ‖φ x‖) '' H)) →
          Equicontinuous (fun (φ : H) (x : E) ↦ (φ : StrongDual 𝕜 E) x) := by
  simp_rw [StrongDual.equicontinuous_iff_exists_mem_nhds_polar]
  exact barrelledSpace_iff_polar_of_pointwise_bddAbove

end LocallyConvexDual

end DualEquicontinuity

section PermanenceBarrelled

/-- If $E$ is barrelled over $\mathbb{K}$ and $q \colon E \to F$ is a continuous, open, surjective
$\mathbb{K}$-linear map, then $F$ is barrelled over $\mathbb{K}$. -/
theorem BarrelledSpace.of_isOpenMap_surjective {𝕜 E F : Type*} [SeminormedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [BarrelledSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (q : E →ₗ[𝕜] F) (hq_cont : Continuous q) (hq_open : IsOpenMap q) (hq_surj : Surjective q) :
    BarrelledSpace 𝕜 F :=
  ⟨fun p hp ↦ (hq_open.isQuotientMap hq_cont hq_surj).continuous_iff.mpr
    (Seminorm.continuous_of_lowerSemicontinuous (p.comp q) (hp.comp hq_cont))⟩

end PermanenceBarrelled

end BarrelCharacterizations

section MackeyDualBoundedness

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]

/-- **Mackey's Dual Boundedness Theorem** (scalar functional form): in a locally convex space $E$
over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, a subset $S \subseteq E$ is von Neumann bounded if
and only if $\varphi(S) \subseteq \mathbb{K}$ is metric-bounded for every continuous linear
functional $\varphi \in E'$. -/
theorem Bornology.isVonNBounded_iff_forall_strongDual_isBounded {S : Set E} :
    IsVonNBounded 𝕜 S ↔ ∀ φ : StrongDual 𝕜 E, IsBounded (φ '' S) := by
  have : PolynormableSpace 𝕜 E := rclike_polynormableSpace
  have hpoly := PolynormableSpace.withSeminorms 𝕜 E
  refine ⟨fun hS φ ↦ (NormedSpace.isVonNBounded_iff 𝕜).mp (hS.image φ), fun hS ↦ ?_⟩
  rw [hpoly.isVonNBounded_iff_seminorm_bddAbove]
  rintro ⟨p, hp⟩
  let jp : E →L[𝕜] SeminormCopy E p := ⟨toSeminormCopy p, continuous_toSeminormCopy hp⟩
  have hdd : IsBounded (jp '' S) :=
    (TauCeti.NormedSpace.isBounded_iff_forall_dual_isBounded 𝕜).mpr fun ψ ↦ by
      rw [← image_comp]; exact hS (ψ.comp jp)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hdd
  exact ⟨C, forall_mem_image.mpr fun x hx ↦ by
    simpa [jp, norm_toSeminormCopy] using hC (jp x) (mem_image_of_mem jp hx)⟩

/-- **Mackey's Dual Boundedness Theorem** (weak topology form): in a locally convex space $E$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, a subset $S \subseteq E$ is von Neumann bounded in the
original topology if and only if its image in $(E, \sigma(E, E'))$ is von Neumann bounded. -/
theorem Bornology.isVonNBounded_iff_isVonNBounded_toWeakSpace {S : Set E} :
    IsVonNBounded 𝕜 S ↔ IsVonNBounded 𝕜 (toWeakSpace 𝕜 E '' S) := by
  rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded,
    LinearMap.IsWeak.isVonNBounded_iff (WeakSpace.pairing 𝕜 E)]
  refine forall_congr' fun φ ↦ ?_
  rw [isBounded_iff_forall_norm_le, bddAbove_def]
  simp only [forall_mem_image]
  rfl

/-- **Mackey's Dual Boundedness Theorem** (`List.TFAE` form): for any subset $S \subseteq E$ of a
locally convex topological vector space $E$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the
following are equivalent:
1. $S$ is von Neumann bounded over $\mathbb{K}$ in $E$;
2. the image of $S$ in $(E, \sigma(E, E'))$ is von Neumann bounded over $\mathbb{K}$;
3. for every $\varphi \in E'$, $\varphi(S) \subseteq \mathbb{K}$ is bounded. -/
theorem Bornology.isVonNBounded_mackey_tfae (S : Set E) :
    List.TFAE
      [ IsVonNBounded 𝕜 S,
        IsVonNBounded 𝕜 (toWeakSpace 𝕜 E '' S),
        ∀ φ : StrongDual 𝕜 E, IsBounded (φ '' S) ] := by
  tfae_have 1 ↔ 2 := Bornology.isVonNBounded_iff_isVonNBounded_toWeakSpace
  tfae_have 1 ↔ 3 := Bornology.isVonNBounded_iff_forall_strongDual_isBounded
  tfae_finish

end MackeyDualBoundedness

section BornologicalCharacterizations

section UniversalProperty

/-- In a bornological topological vector space $E$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$,
every bornivorous absolutely convex subset $U \subseteq E$ is a neighborhood of $0$ in $E$. -/
theorem BornologicalSpace.mem_nhds_of_absConvex_isBornivorous {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [ContinuousSMul 𝕜 E] [BornologicalSpace 𝕜 E]
    {U : Set E} (hU_abs : AbsConvex 𝕜 U) (hU_born : Bornology.IsBornivorous 𝕜 U) :
    U ∈ 𝓝 (0 : E) := by
  have hU_absorbent : Absorbent ℝ U := fun x ↦
    (hU_born.absorbent x).restrict_scalars
      ((tendsto_algebraMap_cobounded ℝ 𝕜).congr Algebra.algebraMap_eq_smul_one)
  let p : Seminorm 𝕜 E := gaugeSeminorm hU_abs.1 (hU_abs.2.lift ℝ) hU_absorbent
  have hp_born : p.IsBornivorous := fun B hB ↦ by
    obtain ⟨r, hr_pos, hr⟩ := (hU_born B hB).exists_pos
    refine ⟨r, forall_mem_image.mpr fun x hx ↦ ?_⟩
    obtain ⟨u, hu, hxu⟩ := hr (r : 𝕜) (by simp [abs_of_pos hr_pos]) hx
    exact gauge_le_of_mem hr_pos.le ⟨u, hu, by simpa [RCLike.real_smul_eq_coe_smul] using hxu⟩
  refine mem_of_superset (Seminorm.ball_mem_nhds (p.continuous_of_isBornivorous hp_born) one_pos) ?_
  rw [Seminorm.ball_zero_eq]
  exact setOfPred_gauge_lt_one_subset_self (hU_abs.2.lift ℝ) hU_absorbent.zero_mem hU_absorbent

/-- Universe-polymorphic universal property of bornological spaces: if $E$ is a bornological
topological vector space over a nontrivially normed field $\mathbb{K}$ and $F$ is any
$\mathbb{K}$-polynormable space, every $\mathbb{K}$-linear map $T \colon E \to F$ sending von
Neumann bounded sets to von Neumann bounded sets is continuous. -/
theorem BornologicalSpace.continuous_of_isVonNBounded_image {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [BornologicalSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
    (T : E →ₗ[𝕜] F) (hT : ∀ B : Set E, IsVonNBounded 𝕜 B → IsVonNBounded 𝕜 (T '' B)) :
    Continuous T := by
  rw [(PolynormableSpace.withSeminorms 𝕜 F).continuous_iff_continuous_comp]
  rintro ⟨q, hq⟩
  refine Seminorm.continuous_of_isBornivorous fun B hB ↦ ?_
  have hqB := q.isBornivorous_of_continuous hq (T '' B) (hT B hB)
  rwa [← image_comp] at hqB

/-- Locally convex specialization of `BornologicalSpace.continuous_of_isVonNBounded_image`: bounded
linear maps from a bornological space into any locally convex space over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ are continuous. -/
theorem BornologicalSpace.continuous_of_isVonNBounded_image_locallyConvex {𝕜 E F : Type*}
    [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [BornologicalSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [LocallyConvexSpace ℝ F]
    (T : E →ₗ[𝕜] F) (hT : ∀ B : Set E, IsVonNBounded 𝕜 B → IsVonNBounded 𝕜 (T '' B)) :
    Continuous T := by
  have : PolynormableSpace 𝕜 F := rclike_polynormableSpace
  exact BornologicalSpace.continuous_of_isVonNBounded_image T hT

/-- Geometric characterization of bornological spaces over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$: $E$ is bornological if and only if every bornivorous absolutely convex subset
$U \subseteq E$ is a neighborhood of $0$ in $E$. -/
theorem bornologicalSpace_iff_forall_absConvex_isBornivorous_mem_nhds {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] :
    BornologicalSpace 𝕜 E ↔
      ∀ U : Set E, AbsConvex 𝕜 U → Bornology.IsBornivorous 𝕜 U → U ∈ 𝓝 (0 : E) := by
  refine ⟨fun _ _ ↦ BornologicalSpace.mem_nhds_of_absConvex_isBornivorous, fun h ↦
    ⟨fun p hp ↦ Seminorm.continuous' (r := 1) (h (p.closedBall 0 1)
      ⟨p.balanced_closedBall_zero 1, convex_RCLike_iff_convex_real.mpr (p.convex_closedBall 0 1)⟩
        ?_)⟩⟩
  intro B hB
  obtain ⟨M, hM⟩ := hp B hB
  refine Absorbs.of_norm ⟨max M 0 + 1, fun c hc x hx ↦ ?_⟩
  have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by positivity) hc
  rw [mem_smul_set_iff_inv_smul_mem₀ (norm_pos_iff.mp hc_pos), Seminorm.mem_closedBall_zero,
    map_smul_eq_mul, norm_inv, ← div_eq_inv_mul, div_le_one hc_pos]
  exact ((hM (mem_image_of_mem p hx)).trans (le_max_left M 0)).trans ((lt_add_one _).le.trans hc)

/-- **Characterization of Bornological Spaces** (`List.TFAE` form): for a topological vector space
$E$ in universe `u` over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the following are equivalent:
1. $E$ is bornological over $\mathbb{K}$;
2. every bornivorous absolutely convex subset $U \subseteq E$ is a $0$-neighborhood in $E$;
3. for every $\mathbb{K}$-polynormable topological vector space $F$ in `Type u`, every bounded
   $\mathbb{K}$-linear map $T \colon E \to F$ is continuous;
4. for every locally convex topological vector space $F$ over $\mathbb{K}$ in `Type u`, every
   bounded $\mathbb{K}$-linear map $T \colon E \to F$ is continuous. -/
theorem bornologicalSpace_tfae {𝕜 : Type*} [RCLike 𝕜] (E : Type u) [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] :
    List.TFAE
      [ BornologicalSpace 𝕜 E,
        ∀ U : Set E, AbsConvex 𝕜 U → Bornology.IsBornivorous 𝕜 U → U ∈ 𝓝 (0 : E),
        ∀ (F : Type u) [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
          (T : E →ₗ[𝕜] F),
          (∀ B : Set E, IsVonNBounded 𝕜 B → IsVonNBounded 𝕜 (T '' B)) → Continuous T,
        ∀ (F : Type u) [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
          [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
          [LocallyConvexSpace ℝ F] (T : E →ₗ[𝕜] F),
          (∀ B : Set E, IsVonNBounded 𝕜 B → IsVonNBounded 𝕜 (T '' B)) → Continuous T ] := by
  tfae_have 1 ↔ 2 := bornologicalSpace_iff_forall_absConvex_isBornivorous_mem_nhds
  tfae_have 1 → 3 := fun _ _ _ _ _ _ T hT ↦
    BornologicalSpace.continuous_of_isVonNBounded_image T hT
  tfae_have 3 → 4 := fun h F _ _ _ _ _ _ _ _ T hT ↦ by
    have : PolynormableSpace 𝕜 F := rclike_polynormableSpace
    exact h F T hT
  tfae_have 4 → 1 := fun h ↦
    ⟨fun p hp ↦ continuous_toSeminormCopy_of_isBornivorous hp fun f hf ↦ by
      let _ : NormedSpace ℝ (SeminormCopy E p) := NormedSpace.restrictScalars ℝ 𝕜 (SeminormCopy E p)
      have : IsScalarTower ℝ 𝕜 (SeminormCopy E p) :=
        RestrictScalars.isScalarTower ℝ 𝕜 (SeminormCopy E p)
      exact h (SeminormCopy E p) f hf⟩
  tfae_finish

end UniversalProperty

section MetrizabilityAndPermanence

/-- Every first-countable topological vector space over a nontrivially normed field is
bornological. -/
instance FirstCountableTopology.instBornologicalSpace {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [FirstCountableTopology E] : BornologicalSpace 𝕜 E where
  continuous_of_isBornivorous _ hp :=
    continuous_toSeminormCopy_of_isBornivorous hp fun f hf ↦ f.continuous_of_locally_bounded hf

/-- Every final locally convex inductive limit of bornological real topological vector spaces is
bornological. -/
theorem TauCeti.FinalLocallyConvexTopology.bornologicalSpace {ι : Type*} {E : ι → Type*}
    {F : Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, BornologicalSpace ℝ (E i)]
    [AddCommGroup F] [Module ℝ F] (f : ∀ i, E i →ₗ[ℝ] F) :
    @BornologicalSpace ℝ F _ _ _ (TauCeti.finalLocallyConvexTopology f) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology f
  refine ⟨fun p hp ↦ continuous_norm.comp (f := toSeminormCopy p) ?_⟩
  rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp f (toSeminormCopy p)]
  intro i
  refine continuous_toSeminormCopy_comp
    (BornologicalSpace.continuous_of_isBornivorous (p.comp (f i)) fun B hB ↦ ?_)
  let fi : E i →L[ℝ] F := ⟨f i, TauCeti.FinalLocallyConvexTopology.continuous f i⟩
  obtain ⟨M, hM⟩ := hp (fi '' B) (hB.image fi)
  exact ⟨M, forall_mem_image.mpr fun x hx ↦ hM (mem_image_of_mem p (mem_image_of_mem fi hx))⟩

/-- If $E$ is bornological over a normed field $\mathbb{K}$ and $q \colon E \to F$ is a continuous,
open, surjective $\mathbb{K}$-linear map, then $F$ is bornological over $\mathbb{K}$. -/
theorem BornologicalSpace.of_isOpenMap_surjective {𝕜 E F : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [BornologicalSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (q : E →ₗ[𝕜] F) (hq_cont : Continuous q) (hq_open : IsOpenMap q) (hq_surj : Surjective q) :
    BornologicalSpace 𝕜 F := by
  let qCLM : E →L[𝕜] F := ⟨q, hq_cont⟩
  refine ⟨fun p hp ↦ (hq_open.isQuotientMap hq_cont hq_surj).continuous_iff.mpr ?_⟩
  refine Seminorm.continuous_of_isBornivorous (p := p.comp q) fun B hB ↦ ?_
  obtain ⟨M, hM⟩ := hp (qCLM '' B) (hB.image qCLM)
  exact ⟨M, forall_mem_image.mpr fun x hx ↦ hM (mem_image_of_mem p (mem_image_of_mem qCLM hx))⟩

end MetrizabilityAndPermanence

section SeparationWitnesses

/-- Separation witness on $\mathbb{R}^2$: `EuclideanSpace ℝ (Fin 2)` is a nontrivial Hausdorff
locally convex space over $\mathbb{R}$ that is both barrelled and bornological. -/
theorem separation_euclideanSpace_fin_two :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ T2Space (EuclideanSpace ℝ (Fin 2)) ∧
      LocallyConvexSpace ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      BarrelledSpace ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      BornologicalSpace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Positive witness for `IsBarrel` on `EuclideanSpace ℝ (Fin 2)` (closed unit ball). -/
theorem exists_isBarrel_euclideanSpace :
    ∃ T : Set (EuclideanSpace ℝ (Fin 2)), IsBarrel ℝ T :=
  ⟨(normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))).closedBall 0 1,
    Seminorm.isBarrel_closedBall continuous_norm.lowerSemicontinuous one_pos⟩

/-- Negative witness for `IsBarrel` on `EuclideanSpace ℝ (Fin 2)` (open unit ball). -/
theorem exists_not_isBarrel_euclideanSpace :
    ∃ T : Set (EuclideanSpace ℝ (Fin 2)), ¬ IsBarrel ℝ T := by
  refine ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, fun hT ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have hmem : v ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [closure_ball 0 one_ne_zero, Metric.mem_closedBall, dist_zero_right, hv_norm]
  rw [hT.isClosed.closure_eq, Metric.mem_ball, dist_zero_right, hv_norm] at hmem
  exact lt_irrefl 1 hmem

/-- Positive witness for `Bornology.IsBornivorous` on `EuclideanSpace ℝ (Fin 2)` (closed ball). -/
theorem exists_isBornivorous_euclideanSpace :
    ∃ U : Set (EuclideanSpace ℝ (Fin 2)), Bornology.IsBornivorous ℝ U :=
  ⟨Metric.closedBall 0 1,
    Bornology.isBornivorous_of_mem_nhds_zero (Metric.closedBall_mem_nhds 0 one_pos)⟩

/-- Negative witness for `Bornology.IsBornivorous` on `EuclideanSpace ℝ (Fin 2)` (`{0}`). -/
theorem exists_not_isBornivorous_euclideanSpace :
    ∃ U : Set (EuclideanSpace ℝ (Fin 2)), ¬ Bornology.IsBornivorous ℝ U := by
  refine ⟨{0}, fun h ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  obtain ⟨r, hr_pos, hr⟩ := (h {v} (isVonNBounded_singleton v)).exists_pos
  have hmem := hr r (by rw [Real.norm_of_nonneg hr_pos.le]) (mem_singleton v)
  rw [smul_set_singleton, smul_zero, mem_singleton_iff] at hmem
  have hv0 : v 0 = 0 := by rw [hmem]; rfl
  simp [v] at hv0

/-- Positive witness for `Seminorm.IsBornivorous` on `EuclideanSpace ℝ (Fin 2)` (norm seminorm). -/
theorem exists_seminorm_isBornivorous_euclideanSpace :
    ∃ p : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)), p.IsBornivorous :=
  ⟨normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)),
    Seminorm.isBornivorous_of_continuous continuous_norm⟩

/-- Negative witness for `Seminorm.IsBornivorous` on `EuclideanSpace ℝ (Fin 2)` equipped with its
indiscrete topology `⊤`: every subset of `EuclideanSpace ℝ (Fin 2)` is von Neumann bounded for `⊤`,
whereas the Euclidean norm seminorm is unbounded on `Set.univ`. -/
theorem exists_not_seminorm_isBornivorous_euclideanSpace_top :
    ∃ p : Seminorm ℝ (EuclideanSpace ℝ (Fin 2)),
      ¬ @Seminorm.IsBornivorous ℝ (EuclideanSpace ℝ (Fin 2)) _ _ _ ⊤ p := by
  refine ⟨normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)), fun h ↦ ?_⟩
  have huniv : @IsVonNBounded ℝ (EuclideanSpace ℝ (Fin 2)) _ _ _ ⊤ univ := fun V hV ↦ by
    have hV_univ : V = univ := Filter.mem_top.mp (nhds_top ▸ hV)
    refine Absorbs.of_norm ⟨1, fun c hc ↦ ?_⟩
    have hc_ne : c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hc)
    rw [hV_univ, smul_set_univ₀ hc_ne]
  obtain ⟨M, hM⟩ := h univ huniv
  obtain ⟨n, hn⟩ := exists_nat_gt M
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (n : ℝ)
  have hv : ‖v‖ ≤ M := hM (mem_image_of_mem _ (mem_univ v))
  have hnorm : ‖v‖ = (n : ℝ) := by simp [v]
  linarith

/-- Negative witness for `Seminorm.IsBornivorous` on the nontrivial Hilbert sequence space
`lp (fun _ : ℕ ↦ ℝ) 2`: an unbounded algebraic linear extension defines a non-bornivorous
seminorm. -/
theorem exists_not_seminorm_isBornivorous_lp_two :
    ∃ p : Seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 2), ¬ p.IsBornivorous := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have hli : LinearIndependent ℝ e := lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)
  let φ₀ : Submodule.span ℝ (range e) →ₗ[ℝ] ℝ :=
    (Finsupp.linearCombination ℝ (fun n : ℕ ↦ (n : ℝ))).comp hli.repr
  obtain ⟨φ, hφ⟩ := φ₀.exists_extend
  refine ⟨φ.toSeminorm, fun h ↦ ?_⟩
  obtain ⟨M, hM⟩ := h _ (NormedSpace.isVonNBounded_closedBall ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 1)
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have mem_ball : e n ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    simp [e, Metric.mem_closedBall, dist_zero_right]
  have hle : φ.toSeminorm (e n) ≤ M := hM (mem_image_of_mem _ mem_ball)
  have he_mem : e n ∈ Submodule.span ℝ (range e) := Submodule.subset_span (mem_range_self n)
  have hval : φ (e n) = (n : ℝ) := by
    simpa [φ₀, hli.repr_eq_single n ⟨e n, he_mem⟩ rfl] using
      LinearMap.congr_fun hφ ⟨e n, he_mem⟩
  rw [LinearMap.toSeminorm_apply, hval, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hle
  linarith

/-- The weak Hilbert sequence space `WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)` is nontrivial, Hausdorff,
and locally convex over $\mathbb{R}$. -/
theorem nontrivial_t2_locallyConvexSpace_weakSpace_lp_two :
    Nontrivial (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      T2Space (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      LocallyConvexSpace ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  refine ⟨?_, inferInstance, WeakBilin.locallyConvexSpace⟩
  let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1
  refine ⟨toWeakSpace ℝ _ 0, toWeakSpace ℝ _ e0, fun h ↦ ?_⟩
  have h0 : e0 0 = (0 : lp (fun _ : ℕ ↦ ℝ) 2) 0 :=
    DFunLike.congr_fun ((toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).injective h.symm) 0
  simp [e0] at h0

private lemma weakSpace_lp_two_closedBall_not_mem_nhds :
    toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ''
      Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ∉
        𝓝 (0 : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro hmem
  let q : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →
      Seminorm ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    LinearMap.toSeminormFamily (E := WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (WeakSpace.pairing ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
  have hw : WithSeminorms q :=
    LinearMap.IsWeak.withSeminorms (WeakSpace.pairing ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
  rw [hw.mem_nhds_iff] at hmem
  obtain ⟨s, r, hr, hsub⟩ := hmem
  let f : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] (s → ℝ) :=
    { toFun x φ := φ.val x, map_add' _ _ := by ext; simp, map_smul' _ _ := by ext; simp }
  have hker : LinearMap.ker f ≠ ⊥ := fun hbot ↦ by
    have hli := (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).comp
      (Fin.val : Fin (s.card + 1) → ℕ) Fin.val_injective
    have hle := (hli.map' f hbot).fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_pi, Fintype.card_coe] at hle
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let w : lp (fun _ : ℕ ↦ ℝ) 2 := (2 / ‖v‖) • v
  have hw_ball : toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) w ∈ (s.sup q).ball 0 r := by
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hr fun φ hφ ↦ ?_
    have hφv : φ v = 0 := congr_fun (LinearMap.mem_ker.mp hv_mem) ⟨φ, hφ⟩
    have hq : q φ (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) w) = ‖φ w‖ := rfl
    rw [hq, show φ w = 0 by simp [w, map_smul, hφv], norm_zero]
    exact hr
  obtain ⟨u, hu_closed, hu_eq⟩ := hsub hw_ball
  rw [(toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).injective hu_eq, Metric.mem_closedBall,
    dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hv_norm_pos.ne'] at hu_closed
  linarith

private lemma weakSpace_lp_two_closedBall_absConvex :
    AbsConvex ℝ
      (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ''
        Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
  let e := toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  refine ⟨?_, (convex_closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1).linear_image e.toLinearMap⟩
  rintro c hc _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨c • x, ?_, e.map_smul c x⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  calc ‖c • x‖ = ‖c‖ * ‖x‖ := norm_smul c x
    _ ≤ 1 := (mul_le_mul hc hx (norm_nonneg x) zero_le_one).trans_eq (mul_one 1)

/-- Separation witness: the infinite-dimensional Hilbert space $\ell^2(\mathbb{N}; \mathbb{R})$
equipped with its weak topology $\sigma(\ell^2, (\ell^2)')$ is not barrelled over $\mathbb{R}$. -/
theorem not_barrelledSpace_weakSpace_lp_two :
    ¬ BarrelledSpace ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  let e := toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  intro hbar
  apply weakSpace_lp_two_closedBall_not_mem_nhds
  refine (barrelledSpace_iff_forall_isBarrel_mem_nhds.mp hbar) _
    ⟨?_, ?_, weakSpace_lp_two_closedBall_absConvex⟩
  · have heq := (convex_closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1).toWeakSpace_closure ℝ
    rw [Metric.isClosed_closedBall.closure_eq] at heq
    exact heq ▸ isClosed_closure
  · intro y
    have habs : Absorbent ℝ (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :=
      absorbent_nhds_zero (Metric.closedBall_mem_nhds 0 one_pos)
    have hpre : Absorbs ℝ (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) (e.symm '' {y}) := by
      rw [image_singleton]; exact habs (e.symm y)
    exact image_absorbs_of_absorbs_preimage e hpre

/-- Separation witness: the infinite-dimensional Hilbert space $\ell^2(\mathbb{N}; \mathbb{R})$
equipped with its weak topology $\sigma(\ell^2, (\ell^2)')$ is not bornological over
$\mathbb{R}$. -/
theorem not_bornologicalSpace_weakSpace_lp_two :
    ¬ BornologicalSpace ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  let e := toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  intro hborn
  apply weakSpace_lp_two_closedBall_not_mem_nhds
  refine @BornologicalSpace.mem_nhds_of_absConvex_isBornivorous ℝ _ _ _ _ _ _ _ _ hborn _
    weakSpace_lp_two_closedBall_absConvex fun B hB ↦ ?_
  have himg : e '' (e.symm '' B) = B := e.toEquiv.image_symm_image B
  have hpre : IsVonNBounded ℝ (e '' (e.symm '' B)) := by rwa [himg]
  have hvonn : IsVonNBounded ℝ (e.symm '' B) :=
    (NormedSpace.isVonNBounded_iff ℝ).mpr
      ((TauCeti.NormedSpace.isVonNBounded_toWeakSpace_iff ℝ).mp hpre)
  exact image_absorbs_of_absorbs_preimage e
    (hvonn (Metric.closedBall_mem_nhds (0 : lp (fun _ : ℕ ↦ ℝ) 2) one_pos))

end SeparationWitnesses

end BornologicalCharacterizations
