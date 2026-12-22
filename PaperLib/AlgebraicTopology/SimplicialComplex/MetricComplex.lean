module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.AlgebraicTopology.SingularHomology.Basic

import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# Metric Simplicial Complexes, Cover Nerves, and Vietoris–Rips Interleavings

Cover nerves, ambient and intrinsic Čech complexes (uniform and varying radii), and Vietoris–Rips
complexes as `AbstractSimplicialComplex` instances on arbitrary pseudometric spaces, together with
canonical simplicial inclusions, the Adams–Bush–Frick Vietoris–Rips interleaving lemmas for
correspondences and Hausdorff approximations, and singular homology invariance under contiguity.

## Main declarations

- `AbstractSimplicialComplex.nerve`, `AbstractSimplicialComplex.nerveInclusion`: cover nerve of a
  family of nonempty sets and functorial inclusion under cover refinement.
- `AbstractSimplicialComplex.cechComplex`, `AbstractSimplicialComplex.intrinsicCechComplexVar`,
  `AbstractSimplicialComplex.intrinsicCechComplex`,
  `AbstractSimplicialComplex.vietorisRipsComplex`: ambient Čech, varying- and uniform-radius
  intrinsic Čech, and Vietoris–Rips complexes, with nerve (`*_eq_nerve`) and diameter
  (`mem_vietorisRipsComplex_iff_diam_lt`) characterizations.
- `AbstractSimplicialComplex.cechComplexInclusion`,
  `AbstractSimplicialComplex.intrinsicCechComplexVarInclusion`,
  `AbstractSimplicialComplex.intrinsicCechComplexInclusion`,
  `AbstractSimplicialComplex.vietorisRipsInclusion`,
  `AbstractSimplicialComplex.vietorisRipsSubtypeInclusion`,
  `AbstractSimplicialComplex.vietorisRipsSetInclusion`,
  `AbstractSimplicialComplex.cechToVietorisRips`,
  `AbstractSimplicialComplex.intrinsicCechVarToVietorisRips`,
  `AbstractSimplicialComplex.intrinsicCechToVietorisRips`,
  `AbstractSimplicialComplex.intrinsicCechToCech`,
  `AbstractSimplicialComplex.vietorisRipsToCech`,
  `AbstractSimplicialComplex.vietorisRipsToIntrinsicCech`: canonical simplicial inclusions.
- `AbstractSimplicialComplex.exists_vietorisRips_interleaving_of_edistortion_lt`,
  `AbstractSimplicialComplex.exists_vietorisRips_interleaving_of_correspondenceEGHDist_lt`,
  `AbstractSimplicialComplex.exists_vietorisRips_interleaving_of_ghDist_lt`,
  `AbstractSimplicialComplex.exists_vietorisRips_interleaving_of_hausdorffEDist_lt`,
  `AbstractSimplicialComplex.exists_vietorisRips_interleaving_of_hausdorffEDist_subset_lt`,
  `AbstractSimplicialComplex.exists_vietorisRips_interleaving_of_hausdorffDist_lt`,
  `AbstractSimplicialComplex.exists_vietorisRips_interleaving_of_hausdorffDist_subset_lt`:
  Adams–Bush–Frick Vietoris–Rips interleaving lemmas.
- `AbstractSimplicialComplex.singularHomologyMap_realizationMap_eq_of_areContiguous`,
  `AbstractSimplicialComplex.singularHomologyMap_realizationMap_eq_of_sameContiguityClass`:
  singular homology invariance under simplicial contiguity.

## References

* Mandala von Westenholz, Martin Atzmueller, Tim Römer, *Simplicial complexes in network
  intrusion profiling*, arXiv:2408.09788 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal

namespace AbstractSimplicialComplex

open PreAbstractSimplicialComplex (SimplicialMap AreContiguous SameContiguityClass)

/-! ### 1. Cover nerves -/

section Nerve

variable {X ι : Type*}

/-- The nerve of a family `U : ι → Set X` of nonempty sets as an `AbstractSimplicialComplex` on
`ι`: `σ` is a face iff `σ` is nonempty and `⋂ i ∈ σ, U i` is nonempty. -/
def nerve (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) : AbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ.Nonempty ∧ (⋂ i ∈ σ, U i).Nonempty}
  isRelLowerSet_faces := fun {_} ⟨hσ, x, hx⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦
      ⟨hτ, x, Set.mem_iInter₂.mpr fun i hi ↦ Set.mem_iInter₂.mp hx i (hτσ hi)⟩⟩
  singleton_mem i :=
    ⟨Finset.singleton_nonempty i, by
      simpa only [Finset.mem_singleton, Set.iInter_iInter_eq_left] using hU i⟩

theorem nerve_def (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) :
    (nerve U hU).faces = {σ : Finset ι | σ.Nonempty ∧ (⋂ i ∈ σ, U i).Nonempty} := rfl

@[simp, grind =] theorem mem_nerve_iff {U : ι → Set X} {hU : ∀ i, (U i).Nonempty}
    {σ : Finset ι} : σ ∈ nerve U hU ↔ σ.Nonempty ∧ (⋂ i ∈ σ, U i).Nonempty := Iff.rfl

/-- Monotonicity of `nerve` under pointwise set inclusion `U i ⊆ V i`. -/
theorem nerve_mono {U V : ι → Set X} (hU : ∀ i, (U i).Nonempty) (hV : ∀ i, (V i).Nonempty)
    (hUV : ∀ i, U i ⊆ V i) : nerve U hU ≤ nerve V hV := fun _ ⟨hσ, x, hx⟩ ↦
  ⟨hσ, x, Set.mem_iInter₂.mpr fun i hi ↦ hUV i (Set.mem_iInter₂.mp hx i hi)⟩

/-- Canonical simplicial inclusion `nerve U hU → nerve V hV` induced by `∀ i, U i ⊆ V i`. -/
def nerveInclusion [DecidableEq ι] {U V : ι → Set X}
    (hU : ∀ i, (U i).Nonempty) (hV : ∀ i, (V i).Nonempty) (hUV : ∀ i, U i ⊆ V i) :
    SimplicialMap (nerve U hU).toPreAbstractSimplicialComplex
      (nerve V hV).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (nerve_mono hU hV hUV)

@[simp] theorem nerveInclusion_apply [DecidableEq ι] {U V : ι → Set X}
    (hU : ∀ i, (U i).Nonempty) (hV : ∀ i, (V i).Nonempty) (hUV : ∀ i, U i ⊆ V i) (i : ι) :
    nerveInclusion hU hV hUV i = i := SimplicialMap.inclusion_apply _ i

@[simp] theorem nerveInclusion_comp [DecidableEq ι] {U V W : ι → Set X}
    (hU : ∀ i, (U i).Nonempty) (hV : ∀ i, (V i).Nonempty) (hW : ∀ i, (W i).Nonempty)
    (hUV : ∀ i, U i ⊆ V i) (hVW : ∀ i, V i ⊆ W i) :
    (nerveInclusion hV hW hVW).comp (nerveInclusion hU hV hUV) =
      nerveInclusion hU hW (fun i ↦ (hUV i).trans (hVW i)) :=
  DFunLike.ext _ _ fun _ ↦ by simp

end Nerve

/-! ### 2. Ambient Čech, intrinsic Čech, and Vietoris–Rips complexes -/

section MetricComplexes

variable {Z : Type*} [PseudoMetricSpace Z]

/-- The ambient Čech complex $\check{\mathrm{C}}(A; r)$ of $A \subseteq Z$ at scale $r > 0$. -/
def cechComplex (A : Set Z) (r : ℝ) (hr : 0 < r) : AbstractSimplicialComplex A where
  faces := {σ : Finset A | σ.Nonempty ∧ ∃ z : Z, ∀ x ∈ σ, dist z (x : Z) < r}
  isRelLowerSet_faces := fun {_} ⟨hσ, z, hz⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, z, fun x hx ↦ hz x (hτσ hx)⟩⟩
  singleton_mem x :=
    ⟨Finset.singleton_nonempty x, (x : Z), fun y hy ↦ by
      rw [Finset.mem_singleton.mp hy, dist_self]; exact hr⟩

theorem cechComplex_def (A : Set Z) (r : ℝ) (hr : 0 < r) :
    (cechComplex A r hr).faces =
      {σ : Finset A | σ.Nonempty ∧ ∃ z : Z, ∀ x ∈ σ, dist z (x : Z) < r} := rfl

@[simp, grind =] theorem mem_cechComplex_iff {A : Set Z} {r : ℝ} {hr : 0 < r} {σ : Finset A} :
    σ ∈ cechComplex A r hr ↔ σ.Nonempty ∧ ∃ z : Z, ∀ x ∈ σ, dist z (x : Z) < r := Iff.rfl

/-- `cechComplex A r hr` coincides with the nerve of the ambient open balls `ball x r`. -/
theorem cechComplex_eq_nerve (A : Set Z) (r : ℝ) (hr : 0 < r) :
    cechComplex A r hr =
      nerve (fun x : A ↦ Metric.ball (x : Z) r) (fun _ ↦ Metric.nonempty_ball.mpr hr) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_cechComplex_iff, mem_nerve_iff]
  simp only [Set.Nonempty, Set.mem_iInter, Metric.mem_ball]

/-- The varying-radius intrinsic Čech complex $\check{\mathrm{C}}_M(A; \mathrm{rad})$ relative to
$M \supseteq A$. -/
def intrinsicCechComplexVar {M A : Set Z} (hAM : A ⊆ M) (rad : A → ℝ)
    (hrad : ∀ x : A, 0 < rad x) : AbstractSimplicialComplex A where
  faces := {σ : Finset A | σ.Nonempty ∧ ∃ z ∈ M, ∀ x ∈ σ, dist z (x : Z) < rad x}
  isRelLowerSet_faces := fun {_} ⟨hσ, z, hzM, hz⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, z, hzM, fun x hx ↦ hz x (hτσ hx)⟩⟩
  singleton_mem x :=
    ⟨Finset.singleton_nonempty x, (x : Z), hAM x.property, fun y hy ↦ by
      rw [Finset.mem_singleton.mp hy, dist_self]; exact hrad x⟩

theorem intrinsicCechComplexVar_def {M A : Set Z} (hAM : A ⊆ M) (rad : A → ℝ)
    (hrad : ∀ x : A, 0 < rad x) :
    (intrinsicCechComplexVar hAM rad hrad).faces =
      {σ : Finset A | σ.Nonempty ∧ ∃ z ∈ M, ∀ x ∈ σ, dist z (x : Z) < rad x} := rfl

@[simp, grind =] theorem mem_intrinsicCechComplexVar_iff {M A : Set Z} {hAM : A ⊆ M}
    {rad : A → ℝ} {hrad : ∀ x : A, 0 < rad x} {σ : Finset A} :
    σ ∈ intrinsicCechComplexVar hAM rad hrad ↔
      σ.Nonempty ∧ ∃ z ∈ M, ∀ x ∈ σ, dist z (x : Z) < rad x := Iff.rfl

/-- `intrinsicCechComplexVar` coincides with the nerve of the intrinsic open balls
`Metric.ball (x : Z) (rad x) ∩ M`. -/
theorem intrinsicCechComplexVar_eq_nerve {M A : Set Z} (hAM : A ⊆ M) (rad : A → ℝ)
    (hrad : ∀ x : A, 0 < rad x) :
    intrinsicCechComplexVar hAM rad hrad =
      nerve (fun x : A ↦ Metric.ball (x : Z) (rad x) ∩ M)
        (fun x ↦ Set.nonempty_of_mem ⟨Metric.mem_ball_self (hrad x), hAM x.property⟩) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_intrinsicCechComplexVar_iff, mem_nerve_iff]
  simp only [Set.Nonempty, Set.mem_iInter, Set.mem_inter_iff, Metric.mem_ball]
  exact ⟨fun ⟨hσ, z, hzM, hz⟩ ↦ ⟨hσ, z, fun x hx ↦ ⟨hz x hx, hzM⟩⟩,
    fun ⟨⟨x₀, hx₀⟩, z, hz⟩ ↦ ⟨⟨x₀, hx₀⟩, z, (hz x₀ hx₀).2, fun x hx ↦ (hz x hx).1⟩⟩

/-- The uniform-radius intrinsic Čech complex $\check{\mathrm{C}}_M(A; r)$ of $A \subseteq M$. -/
def intrinsicCechComplex {M A : Set Z} (hAM : A ⊆ M) (r : ℝ) (hr : 0 < r) :
    AbstractSimplicialComplex A :=
  intrinsicCechComplexVar hAM (fun _ ↦ r) (fun _ ↦ hr)

theorem intrinsicCechComplex_def {M A : Set Z} (hAM : A ⊆ M) (r : ℝ) (hr : 0 < r) :
    intrinsicCechComplex hAM r hr = intrinsicCechComplexVar hAM (fun _ ↦ r) (fun _ ↦ hr) := rfl

@[simp, grind =] theorem mem_intrinsicCechComplex_iff {M A : Set Z} {hAM : A ⊆ M} {r : ℝ}
    {hr : 0 < r} {σ : Finset A} :
    σ ∈ intrinsicCechComplex hAM r hr ↔
      σ.Nonempty ∧ ∃ z ∈ M, ∀ x ∈ σ, dist z (x : Z) < r := Iff.rfl

/-- `intrinsicCechComplex` coincides with the nerve of the intrinsic open balls
`Metric.ball (x : Z) r ∩ M`. -/
theorem intrinsicCechComplex_eq_nerve {M A : Set Z} (hAM : A ⊆ M) (r : ℝ) (hr : 0 < r) :
    intrinsicCechComplex hAM r hr =
      nerve (fun x : A ↦ Metric.ball (x : Z) r ∩ M)
        (fun x ↦ Set.nonempty_of_mem ⟨Metric.mem_ball_self hr, hAM x.property⟩) :=
  intrinsicCechComplexVar_eq_nerve hAM (fun _ ↦ r) (fun _ ↦ hr)

/-- The Vietoris–Rips complex $\mathrm{VR}(X; r)$ of a pseudometric space $X$ at scale $r > 0$. -/
def vietorisRipsComplex (X : Type*) [PseudoMetricSpace X] (r : ℝ) (hr : 0 < r) :
    AbstractSimplicialComplex X where
  faces := {σ : Finset X | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y < r}
  isRelLowerSet_faces := fun {_} ⟨hσ, hdist⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, fun x hx y hy ↦ hdist x (hτσ hx) y (hτσ hy)⟩⟩
  singleton_mem x :=
    ⟨Finset.singleton_nonempty x, fun a ha b hb ↦ by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, dist_self]; exact hr⟩

theorem vietorisRipsComplex_def (X : Type*) [PseudoMetricSpace X] (r : ℝ) (hr : 0 < r) :
    (vietorisRipsComplex X r hr).faces =
      {σ : Finset X | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y < r} := rfl

@[simp, grind =] theorem mem_vietorisRipsComplex_iff {X : Type*} [PseudoMetricSpace X] {r : ℝ}
    {hr : 0 < r} {σ : Finset X} :
    σ ∈ vietorisRipsComplex X r hr ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y < r := Iff.rfl

/-- Diameter characterization: `σ ∈ VR(X; r)` iff `σ` is nonempty and
`Metric.diam (σ : Set X) < r`. -/
theorem mem_vietorisRipsComplex_iff_diam_lt {X : Type*} [PseudoMetricSpace X] {r : ℝ} {hr : 0 < r}
    {σ : Finset X} :
    σ ∈ vietorisRipsComplex X r hr ↔ σ.Nonempty ∧ Metric.diam (σ : Set X) < r := by
  rw [mem_vietorisRipsComplex_iff]
  refine ⟨fun ⟨hσ, hdist⟩ ↦ ⟨hσ, ?_⟩, fun ⟨hσ, hdiam⟩ ↦ ⟨hσ, fun x hx y hy ↦
    lt_of_le_of_lt (Metric.dist_le_diam_of_mem σ.finite_toSet.isBounded hx hy) hdiam⟩⟩
  obtain ⟨p, hp, hmax⟩ :=
    Finset.exists_max_image (σ ×ˢ σ) (fun p : X × X ↦ dist p.1 p.2) (hσ.product hσ)
  have hp' := Finset.mem_product.mp hp
  have hle : Metric.diam (σ : Set X) ≤ dist p.1 p.2 :=
    Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦
      hmax (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  exact lt_of_le_of_lt hle (hdist p.1 hp'.1 p.2 hp'.2)

end MetricComplexes

/-! ### 3. Monotonicity and canonical simplicial inclusions -/

section CanonicalInclusions

variable {Z : Type*} [PseudoMetricSpace Z]

/-- Monotonicity of `cechComplex` in the radius parameter. -/
theorem cechComplex_mono (A : Set Z) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h : r₁ ≤ r₂) :
    cechComplex A r₁ hr₁ ≤ cechComplex A r₂ hr₂ :=
  fun _ ⟨hσ, z, hz⟩ ↦ ⟨hσ, z, fun x hx ↦ lt_of_lt_of_le (hz x hx) h⟩

/-- Monotonicity of `intrinsicCechComplexVar` under pointwise radius increase. -/
theorem intrinsicCechComplexVar_mono {M A : Set Z} (hAM : A ⊆ M) {rad₁ rad₂ : A → ℝ}
    (hrad₁ : ∀ x, 0 < rad₁ x) (hrad₂ : ∀ x, 0 < rad₂ x) (h : ∀ x, rad₁ x ≤ rad₂ x) :
    intrinsicCechComplexVar hAM rad₁ hrad₁ ≤ intrinsicCechComplexVar hAM rad₂ hrad₂ :=
  fun _ ⟨hσ, z, hzM, hz⟩ ↦ ⟨hσ, z, hzM, fun x hx ↦ lt_of_lt_of_le (hz x hx) (h x)⟩

/-- Monotonicity of `intrinsicCechComplex` in the radius parameter. -/
theorem intrinsicCechComplex_mono {M A : Set Z} (hAM : A ⊆ M) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h : r₁ ≤ r₂) :
    intrinsicCechComplex hAM r₁ hr₁ ≤ intrinsicCechComplex hAM r₂ hr₂ :=
  intrinsicCechComplexVar_mono hAM _ _ fun _ ↦ h

/-- Monotonicity of `vietorisRipsComplex` in the radius parameter. -/
theorem vietorisRipsComplex_mono (X : Type*) [PseudoMetricSpace X] {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h : r₁ ≤ r₂) :
    vietorisRipsComplex X r₁ hr₁ ≤ vietorisRipsComplex X r₂ hr₂ :=
  fun _ ⟨hσ, hd⟩ ↦ ⟨hσ, fun x hx y hy ↦ lt_of_lt_of_le (hd x hx y hy) h⟩

/-- Subcomplex inclusion $\check{\mathrm{C}}(A; r) \le \mathrm{VR}(A; 2r)$. -/
theorem cechComplex_le_vietorisRipsComplex (A : Set Z) (r : ℝ) (hr : 0 < r) :
    cechComplex A r hr ≤ vietorisRipsComplex A (2 * r) (mul_pos zero_lt_two hr) := by
  rintro σ ⟨hσ, z, hz⟩
  refine ⟨hσ, fun x hx y hy ↦ ?_⟩
  rw [Subtype.dist_eq]
  linarith [hz x hx, hz y hy, dist_triangle (x : Z) z (y : Z), dist_comm z (x : Z)]

/-- Subcomplex inclusion $\check{\mathrm{C}}_M(A; \mathrm{rad}) \le \mathrm{VR}(A; 2R)$
when $\mathrm{rad}(x) \le R$ for all $x \in A$. -/
theorem intrinsicCechComplexVar_le_vietorisRipsComplex {M A : Set Z} (hAM : A ⊆ M)
    (rad : A → ℝ) (hrad : ∀ x, 0 < rad x) {R : ℝ} (hR : 0 < R) (h : ∀ x, rad x ≤ R) :
    intrinsicCechComplexVar hAM rad hrad ≤
      vietorisRipsComplex A (2 * R) (mul_pos zero_lt_two hR) := by
  rintro σ ⟨hσ, z, _, hz⟩
  refine ⟨hσ, fun x hx y hy ↦ ?_⟩
  rw [Subtype.dist_eq]
  linarith [lt_of_lt_of_le (hz x hx) (h x), lt_of_lt_of_le (hz y hy) (h y),
    dist_triangle (x : Z) z (y : Z), dist_comm z (x : Z)]

/-- Subcomplex inclusion $\check{\mathrm{C}}_M(A; r) \le \mathrm{VR}(A; 2r)$. -/
theorem intrinsicCechComplex_le_vietorisRipsComplex {M A : Set Z} (hAM : A ⊆ M)
    (r : ℝ) (hr : 0 < r) :
    intrinsicCechComplex hAM r hr ≤ vietorisRipsComplex A (2 * r) (mul_pos zero_lt_two hr) :=
  intrinsicCechComplexVar_le_vietorisRipsComplex hAM _ _ hr fun _ ↦ le_rfl

/-- Subcomplex inclusion $\check{\mathrm{C}}_M(A; r) \le \check{\mathrm{C}}(A; r)$. -/
theorem intrinsicCechComplex_le_cechComplex {M A : Set Z} (hAM : A ⊆ M) (r : ℝ) (hr : 0 < r) :
    intrinsicCechComplex hAM r hr ≤ cechComplex A r hr := fun _ ⟨hσ, z, _, hz⟩ ↦ ⟨hσ, z, hz⟩

/-- Subcomplex inclusion $\mathrm{VR}(A; r) \le \check{\mathrm{C}}(A; r)$. -/
theorem vietorisRipsComplex_le_cechComplex (A : Set Z) (r : ℝ) (hr : 0 < r) :
    vietorisRipsComplex A r hr ≤ cechComplex A r hr := fun _ ⟨⟨x₀, hx₀⟩, hd⟩ ↦
  ⟨⟨x₀, hx₀⟩, (x₀ : Z), fun x hx ↦ by simpa only [Subtype.dist_eq] using hd x₀ hx₀ x hx⟩

/-- Subcomplex inclusion $\mathrm{VR}(A; r) \le \check{\mathrm{C}}_M(A; r)$. -/
theorem vietorisRipsComplex_le_intrinsicCechComplex {M A : Set Z} (hAM : A ⊆ M)
    (r : ℝ) (hr : 0 < r) :
    vietorisRipsComplex A r hr ≤ intrinsicCechComplex hAM r hr := fun _ ⟨⟨x₀, hx₀⟩, hd⟩ ↦
  ⟨⟨x₀, hx₀⟩, (x₀ : Z), hAM x₀.property, fun x hx ↦ by
    simpa only [Subtype.dist_eq] using hd x₀ hx₀ x hx⟩

/-- Canonical simplicial inclusion $\check{\mathrm{C}}(A; r_1) \to \check{\mathrm{C}}(A; r_2)$. -/
def cechComplexInclusion (A : Set Z) [DecidableEq A] {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h : r₁ ≤ r₂) :
    SimplicialMap (cechComplex A r₁ hr₁).toPreAbstractSimplicialComplex
      (cechComplex A r₂ hr₂).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (cechComplex_mono A hr₁ hr₂ h)

/-- Canonical simplicial inclusion
$\check{\mathrm{C}}_M(A; \mathrm{rad}_1) \to \check{\mathrm{C}}_M(A; \mathrm{rad}_2)$. -/
def intrinsicCechComplexVarInclusion {M A : Set Z} [DecidableEq A] (hAM : A ⊆ M)
    {rad₁ rad₂ : A → ℝ} (hrad₁ : ∀ x, 0 < rad₁ x) (hrad₂ : ∀ x, 0 < rad₂ x)
    (h : ∀ x, rad₁ x ≤ rad₂ x) :
    SimplicialMap (intrinsicCechComplexVar hAM rad₁ hrad₁).toPreAbstractSimplicialComplex
      (intrinsicCechComplexVar hAM rad₂ hrad₂).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (intrinsicCechComplexVar_mono hAM hrad₁ hrad₂ h)

/-- Canonical simplicial inclusion
$\check{\mathrm{C}}_M(A; r_1) \to \check{\mathrm{C}}_M(A; r_2)$. -/
def intrinsicCechComplexInclusion {M A : Set Z} [DecidableEq A] (hAM : A ⊆ M) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h : r₁ ≤ r₂) :
    SimplicialMap (intrinsicCechComplex hAM r₁ hr₁).toPreAbstractSimplicialComplex
      (intrinsicCechComplex hAM r₂ hr₂).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (intrinsicCechComplex_mono hAM hr₁ hr₂ h)

/-- Canonical simplicial inclusion $\mathrm{VR}(X; r_1) \to \mathrm{VR}(X; r_2)$. -/
def vietorisRipsInclusion (X : Type*) [PseudoMetricSpace X] [DecidableEq X] {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h : r₁ ≤ r₂) :
    SimplicialMap (vietorisRipsComplex X r₁ hr₁).toPreAbstractSimplicialComplex
      (vietorisRipsComplex X r₂ hr₂).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (vietorisRipsComplex_mono X hr₁ hr₂ h)

/-- Canonical simplicial map $\mathrm{VR}(B; r) \to \mathrm{VR}(Z; r)$ from $B \subseteq Z$. -/
def vietorisRipsSubtypeInclusion [DecidableEq Z] (B : Set Z) (r : ℝ) (hr : 0 < r) :
    SimplicialMap (vietorisRipsComplex B r hr).toPreAbstractSimplicialComplex
      (vietorisRipsComplex Z r hr).toPreAbstractSimplicialComplex where
  toFun := Subtype.val
  map_face' σ hσ := ⟨hσ.1.image _, fun _ hx _ hy ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    simpa only [Subtype.dist_eq] using hσ.2 a ha b hb⟩

/-- Canonical simplicial map $\mathrm{VR}(B; r) \to \mathrm{VR}(M; r)$ from $B \subseteq M$. -/
def vietorisRipsSetInclusion {B M : Set Z} [DecidableEq M] (hBM : B ⊆ M) (r : ℝ) (hr : 0 < r) :
    SimplicialMap (vietorisRipsComplex B r hr).toPreAbstractSimplicialComplex
      (vietorisRipsComplex M r hr).toPreAbstractSimplicialComplex where
  toFun := Set.inclusion hBM
  map_face' σ hσ := ⟨hσ.1.image _, fun _ hx _ hy ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    simpa only [Subtype.dist_eq] using hσ.2 a ha b hb⟩

/-- Canonical simplicial inclusion $\check{\mathrm{C}}(A; r) \to \mathrm{VR}(A; 2r)$. -/
def cechToVietorisRips (A : Set Z) [DecidableEq A] (r : ℝ) (hr : 0 < r) :
    SimplicialMap (cechComplex A r hr).toPreAbstractSimplicialComplex
      (vietorisRipsComplex A (2 * r) (mul_pos zero_lt_two hr)).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (cechComplex_le_vietorisRipsComplex A r hr)

/-- Canonical simplicial inclusion $\check{\mathrm{C}}_M(A; \mathrm{rad}) \to \mathrm{VR}(A; 2R)$
when $\mathrm{rad}(x) \le R$ for all $x \in A$. -/
def intrinsicCechVarToVietorisRips {M A : Set Z} [DecidableEq A] (hAM : A ⊆ M)
    (rad : A → ℝ) (hrad : ∀ x, 0 < rad x) {R : ℝ} (hR : 0 < R) (h : ∀ x, rad x ≤ R) :
    SimplicialMap (intrinsicCechComplexVar hAM rad hrad).toPreAbstractSimplicialComplex
      (vietorisRipsComplex A (2 * R) (mul_pos zero_lt_two hR)).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (intrinsicCechComplexVar_le_vietorisRipsComplex hAM rad hrad hR h)

/-- Canonical simplicial inclusion $\check{\mathrm{C}}_M(A; r) \to \mathrm{VR}(A; 2r)$. -/
def intrinsicCechToVietorisRips {M A : Set Z} [DecidableEq A] (hAM : A ⊆ M) (r : ℝ) (hr : 0 < r) :
    SimplicialMap (intrinsicCechComplex hAM r hr).toPreAbstractSimplicialComplex
      (vietorisRipsComplex A (2 * r) (mul_pos zero_lt_two hr)).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (intrinsicCechComplex_le_vietorisRipsComplex hAM r hr)

/-- Canonical simplicial inclusion $\check{\mathrm{C}}_M(A; r) \to \check{\mathrm{C}}(A; r)$. -/
def intrinsicCechToCech {M A : Set Z} [DecidableEq A] (hAM : A ⊆ M) (r : ℝ) (hr : 0 < r) :
    SimplicialMap (intrinsicCechComplex hAM r hr).toPreAbstractSimplicialComplex
      (cechComplex A r hr).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (intrinsicCechComplex_le_cechComplex hAM r hr)

/-- Canonical simplicial inclusion $\mathrm{VR}(A; r) \to \check{\mathrm{C}}(A; r)$. -/
def vietorisRipsToCech (A : Set Z) [DecidableEq A] (r : ℝ) (hr : 0 < r) :
    SimplicialMap (vietorisRipsComplex A r hr).toPreAbstractSimplicialComplex
      (cechComplex A r hr).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (vietorisRipsComplex_le_cechComplex A r hr)

/-- Canonical simplicial inclusion $\mathrm{VR}(A; r) \to \check{\mathrm{C}}_M(A; r)$. -/
def vietorisRipsToIntrinsicCech {M A : Set Z} [DecidableEq A] (hAM : A ⊆ M) (r : ℝ) (hr : 0 < r) :
    SimplicialMap (vietorisRipsComplex A r hr).toPreAbstractSimplicialComplex
      (intrinsicCechComplex hAM r hr).toPreAbstractSimplicialComplex :=
  SimplicialMap.inclusion (vietorisRipsComplex_le_intrinsicCechComplex hAM r hr)

section InclusionSimp

variable {M A : Set Z} [DecidableEq A]

@[simp] theorem cechComplexInclusion_apply {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h : r₁ ≤ r₂) (x : A) : cechComplexInclusion A hr₁ hr₂ h x = x :=
  SimplicialMap.inclusion_apply _ x

@[simp] theorem intrinsicCechComplexVarInclusion_apply (hAM : A ⊆ M) {rad₁ rad₂ : A → ℝ}
    (hrad₁ : ∀ x, 0 < rad₁ x) (hrad₂ : ∀ x, 0 < rad₂ x)
    (h : ∀ x, rad₁ x ≤ rad₂ x) (x : A) :
    intrinsicCechComplexVarInclusion hAM hrad₁ hrad₂ h x = x := SimplicialMap.inclusion_apply _ x

@[simp] theorem intrinsicCechComplexInclusion_apply (hAM : A ⊆ M) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h : r₁ ≤ r₂) (x : A) :
    intrinsicCechComplexInclusion hAM hr₁ hr₂ h x = x := SimplicialMap.inclusion_apply _ x

@[simp] theorem cechToVietorisRips_apply (r : ℝ) (hr : 0 < r) (x : A) :
    cechToVietorisRips A r hr x = x := SimplicialMap.inclusion_apply _ x

@[simp] theorem intrinsicCechVarToVietorisRips_apply (hAM : A ⊆ M) (rad : A → ℝ)
    (hrad : ∀ x, 0 < rad x) {R : ℝ} (hR : 0 < R) (h : ∀ x, rad x ≤ R) (x : A) :
    intrinsicCechVarToVietorisRips hAM rad hrad hR h x = x := SimplicialMap.inclusion_apply _ x

@[simp] theorem intrinsicCechToVietorisRips_apply (hAM : A ⊆ M) (r : ℝ) (hr : 0 < r) (x : A) :
    intrinsicCechToVietorisRips hAM r hr x = x := SimplicialMap.inclusion_apply _ x

@[simp] theorem intrinsicCechToCech_apply (hAM : A ⊆ M) (r : ℝ) (hr : 0 < r) (x : A) :
    intrinsicCechToCech hAM r hr x = x := SimplicialMap.inclusion_apply _ x

@[simp] theorem vietorisRipsToCech_apply (r : ℝ) (hr : 0 < r) (x : A) :
    vietorisRipsToCech A r hr x = x := SimplicialMap.inclusion_apply _ x

@[simp] theorem vietorisRipsToIntrinsicCech_apply (hAM : A ⊆ M) (r : ℝ) (hr : 0 < r) (x : A) :
    vietorisRipsToIntrinsicCech hAM r hr x = x := SimplicialMap.inclusion_apply _ x

@[simp] theorem cechComplexInclusion_comp {r₁ r₂ r₃ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hr₃ : 0 < r₃) (h₁₂ : r₁ ≤ r₂) (h₂₃ : r₂ ≤ r₃) :
    (cechComplexInclusion A hr₂ hr₃ h₂₃).comp (cechComplexInclusion A hr₁ hr₂ h₁₂) =
      cechComplexInclusion A hr₁ hr₃ (h₁₂.trans h₂₃) := DFunLike.ext _ _ fun _ ↦ by simp

@[simp] theorem intrinsicCechComplexVarInclusion_comp (hAM : A ⊆ M) {rad₁ rad₂ rad₃ : A → ℝ}
    (hrad₁ : ∀ x, 0 < rad₁ x) (hrad₂ : ∀ x, 0 < rad₂ x) (hrad₃ : ∀ x, 0 < rad₃ x)
    (h₁₂ : ∀ x, rad₁ x ≤ rad₂ x) (h₂₃ : ∀ x, rad₂ x ≤ rad₃ x) :
    (intrinsicCechComplexVarInclusion hAM hrad₂ hrad₃ h₂₃).comp
        (intrinsicCechComplexVarInclusion hAM hrad₁ hrad₂ h₁₂) =
      intrinsicCechComplexVarInclusion hAM hrad₁ hrad₃ (fun x ↦ (h₁₂ x).trans (h₂₃ x)) :=
  DFunLike.ext _ _ fun _ ↦ by simp

@[simp] theorem intrinsicCechComplexInclusion_comp (hAM : A ⊆ M) {r₁ r₂ r₃ : ℝ} (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (h₁₂ : r₁ ≤ r₂) (h₂₃ : r₂ ≤ r₃) :
    (intrinsicCechComplexInclusion hAM hr₂ hr₃ h₂₃).comp
        (intrinsicCechComplexInclusion hAM hr₁ hr₂ h₁₂) =
      intrinsicCechComplexInclusion hAM hr₁ hr₃ (h₁₂.trans h₂₃) := DFunLike.ext _ _ fun _ ↦ by simp

@[simp] theorem cechToVietorisRips_comp_vietorisRipsToCech (r : ℝ) (hr : 0 < r) :
    (cechToVietorisRips A r hr).comp (vietorisRipsToCech A r hr) =
      vietorisRipsInclusion A hr (mul_pos zero_lt_two hr) (by linarith) :=
  DFunLike.ext _ _ fun _ ↦ by simp [vietorisRipsInclusion]

@[simp] theorem intrinsicCechToVietorisRips_comp_vietorisRipsToIntrinsicCech (hAM : A ⊆ M)
    (r : ℝ) (hr : 0 < r) :
    (intrinsicCechToVietorisRips hAM r hr).comp (vietorisRipsToIntrinsicCech hAM r hr) =
      vietorisRipsInclusion A hr (mul_pos zero_lt_two hr) (by linarith) :=
  DFunLike.ext _ _ fun _ ↦ by simp [vietorisRipsInclusion]

@[simp] theorem cechToVietorisRips_comp_intrinsicCechToCech (hAM : A ⊆ M) (r : ℝ) (hr : 0 < r) :
    (cechToVietorisRips A r hr).comp (intrinsicCechToCech hAM r hr) =
      intrinsicCechToVietorisRips hAM r hr := DFunLike.ext _ _ fun _ ↦ by simp

@[simp] theorem intrinsicCechToCech_comp_vietorisRipsToIntrinsicCech (hAM : A ⊆ M) (r : ℝ)
    (hr : 0 < r) :
    (intrinsicCechToCech hAM r hr).comp (vietorisRipsToIntrinsicCech hAM r hr) =
      vietorisRipsToCech A r hr := DFunLike.ext _ _ fun _ ↦ by simp

end InclusionSimp

@[simp] theorem vietorisRipsInclusion_apply (X : Type*) [PseudoMetricSpace X] [DecidableEq X]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h : r₁ ≤ r₂) (x : X) :
    vietorisRipsInclusion X hr₁ hr₂ h x = x := SimplicialMap.inclusion_apply _ x

@[simp] theorem vietorisRipsInclusion_comp (X : Type*) [PseudoMetricSpace X] [DecidableEq X]
    {r₁ r₂ r₃ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (h₁₂ : r₁ ≤ r₂) (h₂₃ : r₂ ≤ r₃) :
    (vietorisRipsInclusion X hr₂ hr₃ h₂₃).comp (vietorisRipsInclusion X hr₁ hr₂ h₁₂) =
      vietorisRipsInclusion X hr₁ hr₃ (h₁₂.trans h₂₃) := DFunLike.ext _ _ fun _ ↦ by simp

@[simp] theorem vietorisRipsSubtypeInclusion_apply [DecidableEq Z] (B : Set Z) (r : ℝ)
    (hr : 0 < r) (x : B) : vietorisRipsSubtypeInclusion B r hr x = (x : Z) := rfl

@[simp] theorem vietorisRipsSetInclusion_apply {B M : Set Z} [DecidableEq M] (hBM : B ⊆ M)
    (r : ℝ) (hr : 0 < r) (x : B) :
    vietorisRipsSetInclusion hBM r hr x = Set.inclusion hBM x := rfl

@[simp] theorem vietorisRipsSubtypeInclusion_comp_inclusion [DecidableEq Z] (B : Set Z)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h : r₁ ≤ r₂) :
    (vietorisRipsSubtypeInclusion B r₂ hr₂).comp (vietorisRipsInclusion B hr₁ hr₂ h) =
      (vietorisRipsInclusion Z hr₁ hr₂ h).comp (vietorisRipsSubtypeInclusion B r₁ hr₁) :=
  DFunLike.ext _ _ fun _ ↦ by simp

@[simp] theorem vietorisRipsSetInclusion_comp_inclusion {B M : Set Z} [DecidableEq B]
    [DecidableEq M] (hBM : B ⊆ M) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h : r₁ ≤ r₂) :
    (vietorisRipsSetInclusion hBM r₂ hr₂).comp (vietorisRipsInclusion B hr₁ hr₂ h) =
      (vietorisRipsInclusion M hr₁ hr₂ h).comp (vietorisRipsSetInclusion hBM r₁ hr₁) :=
  DFunLike.ext _ _ fun _ ↦ by simp

end CanonicalInclusions

/-! ### 4. Adams–Bush–Frick Vietoris–Rips interleaving lemmas -/

section VietorisRipsInterleaving

/-- **Adams–Bush–Frick correspondence interleaving**: from a correspondence $C \subseteq A \times B$
with $\mathrm{edis}(C) < r$, and $\varepsilon > 0$, $\eta \ge 0$, produces simplicial maps
$\bar{h} : \mathrm{VR}(B; \varepsilon) \to \mathrm{VR}(A; r + \varepsilon)$ and
$\bar{g} : \mathrm{VR}(A; \eta + r + \varepsilon) \to \mathrm{VR}(B; 2r + \eta + \varepsilon)$
whose composite across $\iota_\eta$ is contiguous to the inclusion. -/
theorem exists_vietorisRips_interleaving_of_edistortion_lt
    {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] [DecidableEq A] [DecidableEq B]
    {C : Set (A × B)} (hC : Metric.IsCorrespondence C)
    {r ε η : ℝ} (hr : Metric.edistortion C < ENNReal.ofReal r) (hε : 0 < ε) (hη : 0 ≤ η) :
    ∃ (hBar : SimplicialMap (vietorisRipsComplex B ε hε).toPreAbstractSimplicialComplex
        (vietorisRipsComplex A (r + ε) (by
          linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])).toPreAbstractSimplicialComplex)
      (gBar : SimplicialMap
        (vietorisRipsComplex A (η + r + ε) (by
          linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])).toPreAbstractSimplicialComplex
        (vietorisRipsComplex B (2 * r + η + ε) (by
          linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])).toPreAbstractSimplicialComplex),
      AreContiguous
        (gBar.comp ((vietorisRipsInclusion A (r₁ := r + ε) (r₂ := η + r + ε)
          (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])
          (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)]) (by linarith)).comp hBar))
        (vietorisRipsInclusion B (r₁ := ε) (r₂ := 2 * r + η + ε) hε
          (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])
          (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])) := by
  have hr_pos : 0 < r := ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)
  have hdist_lt : ∀ {a₁ a₂ : A} {b₁ b₂ : B}, (a₁, b₁) ∈ C → (a₂, b₂) ∈ C →
      |dist a₁ a₂ - dist b₁ b₂| < r := fun {a₁ a₂ b₁ b₂} hp hq ↦
    (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (calc
      ENNReal.ofReal |dist a₁ a₂ - dist b₁ b₂|
        = edist (dist a₁ a₂) (dist b₁ b₂) := by rw [edist_dist, Real.dist_eq]
      _ ≤ Metric.edistortion C := Metric.edist_dist_le_edistortion hp hq
      _ < ENNReal.ofReal r := hr)
  let h : B → A := fun b ↦ (hC.exists_left b).choose
  let g : A → B := fun a ↦ (hC.exists_right a).choose
  have hh : ∀ b : B, (h b, b) ∈ C := fun b ↦ (hC.exists_left b).choose_spec
  have hg : ∀ a : A, (a, g a) ∈ C := fun a ↦ (hC.exists_right a).choose_spec
  let hBar : SimplicialMap (vietorisRipsComplex B ε hε).toPreAbstractSimplicialComplex
      (vietorisRipsComplex A (r + ε) (by linarith)).toPreAbstractSimplicialComplex :=
    ⟨h, fun σ hσ ↦ ⟨hσ.1.image h, fun _ hx _ hy ↦ by
      obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp hy
      linarith [(abs_lt.mp (hdist_lt (hh b₁) (hh b₂))).2, hσ.2 b₁ hb₁ b₂ hb₂]⟩⟩
  let gBar : SimplicialMap
      (vietorisRipsComplex A (η + r + ε) (by linarith)).toPreAbstractSimplicialComplex
      (vietorisRipsComplex B (2 * r + η + ε) (by linarith)).toPreAbstractSimplicialComplex :=
    ⟨g, fun τ hτ ↦ ⟨hτ.1.image g, fun _ hx _ hy ↦ by
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hy
      linarith [(abs_lt.mp (hdist_lt (hg a₁) (hg a₂))).1, hτ.2 a₁ ha₁ a₂ ha₂]⟩⟩
  let inclA := vietorisRipsInclusion A (r₁ := r + ε) (r₂ := η + r + ε)
    (by linarith) (by linarith) (by linarith)
  let inclB := vietorisRipsInclusion B (r₁ := ε) (r₂ := 2 * r + η + ε)
    hε (by linarith) (by linarith)
  refine ⟨hBar, gBar, fun σ hσ ↦ ⟨(hσ.1.image _).mono Finset.subset_union_left, ?_⟩⟩
  have hmem : ∀ {u : B}, u ∈ σ.image (gBar.comp (inclA.comp hBar)) ∪ σ.image inclB →
      (∃ b ∈ σ, u = g (h b)) ∨ u ∈ σ := fun {u} hu ↦ by
    rcases Finset.mem_union.mp hu with huL | huR
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp huL
      refine Or.inl ⟨b, hb, ?_⟩
      simp only [SimplicialMap.comp_apply, inclA, vietorisRipsInclusion_apply]; rfl
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp huR
      exact Or.inr (by simpa [inclB] using hb)
  intro u hu v hv
  rcases hmem hu with ⟨b₁, hb₁, rfl⟩ | huσ <;> rcases hmem hv with ⟨b₂, hb₂, rfl⟩ | hvσ
  · linarith [(abs_lt.mp (hdist_lt (hh b₁) (hh b₂))).2,
      (abs_lt.mp (hdist_lt (hg (h b₁)) (hg (h b₂)))).1, hσ.2 b₁ hb₁ b₂ hb₂]
  · linarith [(abs_lt.mp (hdist_lt (hh b₁) (hh v))).2,
      (abs_lt.mp (hdist_lt (hg (h b₁)) (hh v))).1, hσ.2 b₁ hb₁ v hvσ]
  · rw [dist_comm]
    linarith [(abs_lt.mp (hdist_lt (hh b₂) (hh u))).2,
      (abs_lt.mp (hdist_lt (hg (h b₂)) (hh u))).1, hσ.2 b₂ hb₂ u huσ]
  · linarith [hσ.2 u huσ v hvσ]

/-- **Adams–Bush–Frick interleaving from extended correspondence Gromov–Hausdorff distance**:
from $2\,\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(A, B) < r$, $\varepsilon > 0$, $\eta \ge 0$,
produces Vietoris–Rips interleaving maps contiguous to the inclusion. -/
theorem exists_vietorisRips_interleaving_of_correspondenceEGHDist_lt
    {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] [DecidableEq A] [DecidableEq B]
    {r ε η : ℝ} (hr : 2 * Metric.correspondenceEGHDist A B < ENNReal.ofReal r)
    (hε : 0 < ε) (hη : 0 ≤ η) :
    ∃ (hBar : SimplicialMap (vietorisRipsComplex B ε hε).toPreAbstractSimplicialComplex
        (vietorisRipsComplex A (r + ε) (by
          linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])).toPreAbstractSimplicialComplex)
      (gBar : SimplicialMap
        (vietorisRipsComplex A (η + r + ε) (by
          linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])).toPreAbstractSimplicialComplex
        (vietorisRipsComplex B (2 * r + η + ε) (by
          linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])).toPreAbstractSimplicialComplex),
      AreContiguous
        (gBar.comp ((vietorisRipsInclusion A (r₁ := r + ε) (r₂ := η + r + ε)
          (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])
          (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)]) (by linarith)).comp hBar))
        (vietorisRipsInclusion B (r₁ := ε) (r₂ := 2 * r + η + ε) hε
          (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])
          (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hr)])) := by
  have hinf : (⨅ (C : Set (A × B)) (_ : Metric.IsCorrespondence C), Metric.edistortion C) <
      ENNReal.ofReal r := by
    rwa [Metric.correspondenceEGHDist_def, mul_comm,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at hr
  rw [iInf_lt_iff] at hinf; obtain ⟨C, hC'⟩ := hinf
  rw [iInf_lt_iff] at hC'; obtain ⟨hC, hdist⟩ := hC'
  exact exists_vietorisRips_interleaving_of_edistortion_lt hC hdist hε hη

/-- **Adams–Bush–Frick interleaving from compact Gromov–Hausdorff distance**: on nonempty compact
metric spaces with $2\,\mathrm{d}_{\mathrm{GH}}(A, B) < r$, $\varepsilon > 0$, $\eta \ge 0$,
produces Vietoris–Rips interleaving maps contiguous to the inclusion. -/
theorem exists_vietorisRips_interleaving_of_ghDist_lt
    {A B : Type*} [MetricSpace A] [CompactSpace A] [Nonempty A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [DecidableEq A] [DecidableEq B]
    {r ε η : ℝ} (hr : 2 * GromovHausdorff.ghDist A B < r) (hε : 0 < ε) (hη : 0 ≤ η) :
    ∃ (hBar : SimplicialMap (vietorisRipsComplex B ε hε).toPreAbstractSimplicialComplex
        (vietorisRipsComplex A (r + ε) (by
          have : 0 ≤ GromovHausdorff.ghDist A B := dist_nonneg
          linarith)).toPreAbstractSimplicialComplex)
      (gBar : SimplicialMap
        (vietorisRipsComplex A (η + r + ε) (by
          have : 0 ≤ GromovHausdorff.ghDist A B := dist_nonneg
          linarith)).toPreAbstractSimplicialComplex
        (vietorisRipsComplex B (2 * r + η + ε) (by
          have : 0 ≤ GromovHausdorff.ghDist A B := dist_nonneg
          linarith)).toPreAbstractSimplicialComplex),
      AreContiguous
        (gBar.comp ((vietorisRipsInclusion A (r₁ := r + ε) (r₂ := η + r + ε)
          (by have : 0 ≤ GromovHausdorff.ghDist A B := dist_nonneg; linarith)
          (by have : 0 ≤ GromovHausdorff.ghDist A B := dist_nonneg; linarith)
          (by linarith)).comp hBar))
        (vietorisRipsInclusion B (r₁ := ε) (r₂ := 2 * r + η + ε) hε
          (by have : 0 ≤ GromovHausdorff.ghDist A B := dist_nonneg; linarith)
          (by have : 0 ≤ GromovHausdorff.ghDist A B := dist_nonneg; linarith)) := by
  have hr_pos : 0 < r := by linarith [show 0 ≤ GromovHausdorff.ghDist A B from dist_nonneg]
  have hegh : 2 * Metric.correspondenceEGHDist A B < ENNReal.ofReal r := by
    rw [GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hr
  exact exists_vietorisRips_interleaving_of_correspondenceEGHDist_lt hegh hε hη

private lemma exists_vietorisRips_interleaving_of_isometry_near
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [DecidableEq X] [DecidableEq Y]
    {ι : X → Y} (hι : ∀ x₁ x₂, dist (ι x₁) (ι x₂) = dist x₁ x₂)
    {δ ε ν : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hν : 0 ≤ ν)
    (hnear : ∀ y : Y, ∃ x : X, dist y (ι x) < δ / 2)
    (ιMap : SimplicialMap
      (vietorisRipsComplex X (δ + ν + ε) (by linarith)).toPreAbstractSimplicialComplex
      (vietorisRipsComplex Y (δ + ν + ε) (by linarith)).toPreAbstractSimplicialComplex)
    (hιMap : ∀ x : X, ιMap x = ι x) :
    ∃ fBar : SimplicialMap (vietorisRipsComplex Y ε hε).toPreAbstractSimplicialComplex
      (vietorisRipsComplex X (δ + ε) (by linarith)).toPreAbstractSimplicialComplex,
      AreContiguous
        (ιMap.comp ((vietorisRipsInclusion X (r₁ := δ + ε) (r₂ := δ + ν + ε)
          (by linarith) (by linarith) (by linarith)).comp fBar))
        (vietorisRipsInclusion Y (r₁ := ε) (r₂ := δ + ν + ε) hε (by linarith) (by linarith)) := by
  let f : Y → X := fun y ↦ (hnear y).choose
  have hf : ∀ y : Y, dist y (ι (f y)) < δ / 2 := fun y ↦ (hnear y).choose_spec
  let fBar : SimplicialMap (vietorisRipsComplex Y ε hε).toPreAbstractSimplicialComplex
      (vietorisRipsComplex X (δ + ε) (by linarith)).toPreAbstractSimplicialComplex :=
    ⟨f, fun σ hσ ↦ ⟨hσ.1.image f, fun _ hx _ hy ↦ by
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hy
      rw [← hι]
      linarith [dist_triangle4 (ι (f y₁)) y₁ y₂ (ι (f y₂)), dist_comm y₁ (ι (f y₁)),
        hf y₁, hf y₂, hσ.2 y₁ hy₁ y₂ hy₂]⟩⟩
  let inclX := vietorisRipsInclusion X (r₁ := δ + ε) (r₂ := δ + ν + ε)
    (by linarith) (by linarith) (by linarith)
  let inclY := vietorisRipsInclusion Y (r₁ := ε) (r₂ := δ + ν + ε)
    hε (by linarith) (by linarith)
  refine ⟨fBar, fun σ hσ ↦ ⟨(hσ.1.image _).mono Finset.subset_union_left, ?_⟩⟩
  have hmem : ∀ {u : Y}, u ∈ σ.image (ιMap.comp (inclX.comp fBar)) ∪ σ.image inclY →
      (∃ y ∈ σ, u = ι (f y)) ∨ u ∈ σ := fun {u} hu ↦ by
    rcases Finset.mem_union.mp hu with huL | huR
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp huL
      refine Or.inl ⟨y, hy, ?_⟩
      simp only [SimplicialMap.comp_apply, inclX, vietorisRipsInclusion_apply]
      exact hιMap (f y)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp huR
      exact Or.inr (by simpa [inclY] using hy)
  intro u hu v hv
  rcases hmem hu with ⟨y₁, hy₁, rfl⟩ | huσ <;> rcases hmem hv with ⟨y₂, hy₂, rfl⟩ | hvσ
  · linarith [dist_triangle4 (ι (f y₁)) y₁ y₂ (ι (f y₂)), dist_comm y₁ (ι (f y₁)),
      hf y₁, hf y₂, hσ.2 y₁ hy₁ y₂ hy₂]
  · linarith [dist_triangle (ι (f y₁)) y₁ v, dist_comm y₁ (ι (f y₁)), hf y₁, hσ.2 y₁ hy₁ v hvσ]
  · rw [dist_comm]
    linarith [dist_triangle (ι (f y₂)) y₂ u, dist_comm y₂ (ι (f y₂)), hf y₂, hσ.2 y₂ hy₂ u huσ]
  · linarith [hσ.2 u huσ v hvσ]

private lemma hausdorffEDist_lt_half_ofReal {Z : Type*} [PseudoMetricSpace Z] {B M : Set Z}
    {δ : ℝ} (hδ : 2 * Metric.hausdorffEDist B M < ENNReal.ofReal δ) :
    0 < δ ∧ Metric.hausdorffEDist M B < ENNReal.ofReal (δ / 2) := by
  have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mp (bot_le.trans_lt hδ)
  refine ⟨hδ_pos, ?_⟩
  rw [Metric.hausdorffEDist_comm]
  have h2 : ENNReal.ofReal δ = 2 * ENNReal.ofReal (δ / 2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]; ring_nf
  rw [h2] at hδ
  by_contra h; push Not at h; exact not_le_of_gt hδ (by gcongr)

/-- **Adams–Bush–Frick Hausdorff interleaving (ambient)**: given $B \subseteq Z$ with
$2\,\mathrm{ed}_{\mathrm{H}}(B, Z) < \delta$, $\varepsilon > 0$, $\nu \ge 0$, produces
$\bar{f} : \mathrm{VR}(Z; \varepsilon) \to \mathrm{VR}(B; \delta + \varepsilon)$ whose composite
with inclusions is contiguous to the ambient inclusion. -/
theorem exists_vietorisRips_interleaving_of_hausdorffEDist_lt
    {Z : Type*} [PseudoMetricSpace Z] [DecidableEq Z] (B : Set Z)
    {δ ε ν : ℝ} (hδ : 2 * Metric.hausdorffEDist B Set.univ < ENNReal.ofReal δ)
    (hε : 0 < ε) (hν : 0 ≤ ν) :
    ∃ fBar : SimplicialMap (vietorisRipsComplex Z ε hε).toPreAbstractSimplicialComplex
      (vietorisRipsComplex B (δ + ε) (by
        linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hδ)])).toPreAbstractSimplicialComplex,
      AreContiguous
        ((vietorisRipsSubtypeInclusion B (δ + ν + ε)
          (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hδ)])).comp
          ((vietorisRipsInclusion B (r₁ := δ + ε) (r₂ := δ + ν + ε)
            (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hδ)])
            (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hδ)]) (by linarith)).comp fBar))
        (vietorisRipsInclusion Z (r₁ := ε) (r₂ := δ + ν + ε) hε
          (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hδ)])
          (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hδ)])) := by
  obtain ⟨hδ_pos, hH⟩ := hausdorffEDist_lt_half_ofReal hδ
  refine exists_vietorisRips_interleaving_of_isometry_near (ι := (Subtype.val : B → Z))
    (fun _ _ ↦ rfl) hδ_pos hε hν (fun z ↦ ?_)
    (vietorisRipsSubtypeInclusion B (δ + ν + ε) (by linarith)) (fun _ ↦ rfl)
  obtain ⟨b, hbB, hzb⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt (Set.mem_univ z) hH
  rw [edist_dist] at hzb
  exact ⟨⟨b, hbB⟩, (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hzb⟩

/-- **Adams–Bush–Frick Hausdorff interleaving (subspace)**: given $B \subseteq M \subseteq Z$
with $2\,\mathrm{ed}_{\mathrm{H}}(B, M) < \delta$, $\varepsilon > 0$, $\nu \ge 0$, produces
$\bar{f} : \mathrm{VR}(M; \varepsilon) \to \mathrm{VR}(B; \delta + \varepsilon)$ whose composite
with inclusions is contiguous to the inclusion on $M$. -/
theorem exists_vietorisRips_interleaving_of_hausdorffEDist_subset_lt
    {Z : Type*} [PseudoMetricSpace Z] [DecidableEq Z] {B M : Set Z} (hBM : B ⊆ M)
    {δ ε ν : ℝ} (hδ : 2 * Metric.hausdorffEDist B M < ENNReal.ofReal δ)
    (hε : 0 < ε) (hν : 0 ≤ ν) :
    ∃ fBar : SimplicialMap (vietorisRipsComplex M ε hε).toPreAbstractSimplicialComplex
      (vietorisRipsComplex B (δ + ε) (by
        linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hδ)])).toPreAbstractSimplicialComplex,
      AreContiguous
        ((vietorisRipsSetInclusion hBM (δ + ν + ε)
          (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hδ)])).comp
          ((vietorisRipsInclusion B (r₁ := δ + ε) (r₂ := δ + ν + ε)
            (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hδ)])
            (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hδ)]) (by linarith)).comp fBar))
        (vietorisRipsInclusion M (r₁ := ε) (r₂ := δ + ν + ε) hε
          (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hδ)])
          (by linarith [ENNReal.ofReal_pos.mp (bot_le.trans_lt hδ)])) := by
  obtain ⟨hδ_pos, hH⟩ := hausdorffEDist_lt_half_ofReal hδ
  refine exists_vietorisRips_interleaving_of_isometry_near (ι := Set.inclusion hBM)
    (fun _ _ ↦ rfl) hδ_pos hε hν (fun m ↦ ?_)
    (vietorisRipsSetInclusion hBM (δ + ν + ε) (by linarith)) (fun _ ↦ rfl)
  obtain ⟨b, hbB, hmb⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt m.property hH
  rw [edist_dist] at hmb
  exact ⟨⟨b, hbB⟩, (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hmb⟩

/-- **Adams–Bush–Frick Hausdorff interleaving (real Hausdorff distance, ambient)**: for nonempty
$B$ in a bounded space $Z$ with $2\,\mathrm{d}_{\mathrm{H}}(B, Z) < \delta$ (ensuring
`hausdorffEDist B Set.univ ≠ ⊤`), produces a Vietoris–Rips interleaving map. -/
theorem exists_vietorisRips_interleaving_of_hausdorffDist_lt
    {Z : Type*} [PseudoMetricSpace Z] [BoundedSpace Z] [DecidableEq Z] {B : Set Z}
    (hB : B.Nonempty) {δ ε ν : ℝ} (hδ : 2 * Metric.hausdorffDist B Set.univ < δ)
    (hε : 0 < ε) (hν : 0 ≤ ν) :
    ∃ fBar : SimplicialMap (vietorisRipsComplex Z ε hε).toPreAbstractSimplicialComplex
      (vietorisRipsComplex B (δ + ε) (by
        have := Metric.hausdorffDist_nonneg (s := B) (t := Set.univ)
        linarith)).toPreAbstractSimplicialComplex,
      AreContiguous
        ((vietorisRipsSubtypeInclusion B (δ + ν + ε)
          (by linarith [Metric.hausdorffDist_nonneg (s := B) (t := Set.univ)])).comp
          ((vietorisRipsInclusion B (r₁ := δ + ε) (r₂ := δ + ν + ε)
            (by linarith [Metric.hausdorffDist_nonneg (s := B) (t := Set.univ)])
            (by linarith [Metric.hausdorffDist_nonneg (s := B) (t := Set.univ)])
            (by linarith)).comp fBar))
        (vietorisRipsInclusion Z (r₁ := ε) (r₂ := δ + ν + ε) hε
          (by linarith [Metric.hausdorffDist_nonneg (s := B) (t := Set.univ)])
          (by linarith [Metric.hausdorffDist_nonneg (s := B) (t := Set.univ)])) := by
  have hfin : Metric.hausdorffEDist B Set.univ ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hB (hB.mono (Set.subset_univ _))
      (BoundedSpace.bounded_univ.subset (Set.subset_univ _)) BoundedSpace.bounded_univ
  have hδ_pos : 0 < δ := by linarith [Metric.hausdorffDist_nonneg (s := B) (t := Set.univ)]
  have hE : 2 * Metric.hausdorffEDist B Set.univ < ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr hδ
  exact exists_vietorisRips_interleaving_of_hausdorffEDist_lt B hE hε hν

/-- **Adams–Bush–Frick Hausdorff interleaving (real Hausdorff distance, subspace)**: for nonempty
$B \subseteq M$ with $M$ bounded and $2\,\mathrm{d}_{\mathrm{H}}(B, M) < \delta$ (ensuring
`hausdorffEDist B M ≠ ⊤`), produces a Vietoris–Rips interleaving map on $M$. -/
theorem exists_vietorisRips_interleaving_of_hausdorffDist_subset_lt
    {Z : Type*} [PseudoMetricSpace Z] [DecidableEq Z] {B M : Set Z} (hBM : B ⊆ M)
    (hB : B.Nonempty) (hM : Bornology.IsBounded M)
    {δ ε ν : ℝ} (hδ : 2 * Metric.hausdorffDist B M < δ) (hε : 0 < ε) (hν : 0 ≤ ν) :
    ∃ fBar : SimplicialMap (vietorisRipsComplex M ε hε).toPreAbstractSimplicialComplex
      (vietorisRipsComplex B (δ + ε) (by
        have := Metric.hausdorffDist_nonneg (s := B) (t := M)
        linarith)).toPreAbstractSimplicialComplex,
      AreContiguous
        ((vietorisRipsSetInclusion hBM (δ + ν + ε)
          (by linarith [Metric.hausdorffDist_nonneg (s := B) (t := M)])).comp
          ((vietorisRipsInclusion B (r₁ := δ + ε) (r₂ := δ + ν + ε)
            (by linarith [Metric.hausdorffDist_nonneg (s := B) (t := M)])
            (by linarith [Metric.hausdorffDist_nonneg (s := B) (t := M)])
            (by linarith)).comp fBar))
        (vietorisRipsInclusion M (r₁ := ε) (r₂ := δ + ν + ε) hε
          (by linarith [Metric.hausdorffDist_nonneg (s := B) (t := M)])
          (by linarith [Metric.hausdorffDist_nonneg (s := B) (t := M)])) := by
  have hfin : Metric.hausdorffEDist B M ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hB (hB.mono hBM) (hM.subset hBM) hM
  have hδ_pos : 0 < δ := by linarith [Metric.hausdorffDist_nonneg (s := B) (t := M)]
  have hE : 2 * Metric.hausdorffEDist B M < ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr hδ
  exact exists_vietorisRips_interleaving_of_hausdorffEDist_subset_lt hBM hE hε hν

end VietorisRipsInterleaving

/-! ### 5. Singular homology functoriality for contiguous simplicial maps -/

section SingularHomologyContiguity

open CategoryTheory Limits

universe u v w

/-- Contiguous simplicial maps induce identical morphisms on degree-`n` singular homology with
coefficients in any object `R : C`. -/
theorem singularHomologyMap_realizationMap_eq_of_areContiguous
    (C : Type u) [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [CategoryWithHomology C]
    (R : C) (n : ℕ) {α β : Type w} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {f g : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hfg : AreContiguous f g) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map (TopCat.ofHom f.realizationMap) =
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
        (TopCat.ofHom g.realizationMap) :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f.realizationMap) (g := TopCat.ofHom g.realizationMap)
    hfg.realizationHomotopy R n

/-- Simplicial maps in the same contiguity class induce identical morphisms on degree-`n`
singular homology with coefficients in any object `R : C`. -/
theorem singularHomologyMap_realizationMap_eq_of_sameContiguityClass
    (C : Type u) [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [CategoryWithHomology C]
    (R : C) (n : ℕ) {α β : Type w} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {f g : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hfg : SameContiguityClass f g) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map (TopCat.ofHom f.realizationMap) =
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
        (TopCat.ofHom g.realizationMap) := by
  obtain ⟨H⟩ := hfg.homotopic_realizationMap
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f.realizationMap) (g := TopCat.ofHom g.realizationMap) H R n

end SingularHomologyContiguity

/-! ### 6. Non-vacuity and separation witnesses on `ℝ` -/

section Witnesses

/-- Non-vacuity witness: `{0, 1}` is a simplex of `vietorisRipsComplex ℝ 2`. -/
theorem pair_zero_one_mem_vietorisRipsComplex_real :
    ({(0 : ℝ), 1} : Finset ℝ) ∈ vietorisRipsComplex ℝ 2 zero_lt_two := by
  rw [mem_vietorisRipsComplex_iff]
  refine ⟨Finset.insert_nonempty 0 {1}, fun x hx y hy ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [Real.dist_eq]

/-- Separation witness: `{0, 1}` is not a simplex of `vietorisRipsComplex ℝ 1`. -/
theorem pair_zero_one_not_mem_vietorisRipsComplex_real :
    ({(0 : ℝ), 1} : Finset ℝ) ∉ vietorisRipsComplex ℝ 1 zero_lt_one := by
  rw [mem_vietorisRipsComplex_iff]
  intro h
  have h01 := h.2 0 (Finset.mem_insert_self 0 {1}) 1
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))
  norm_num [Real.dist_eq] at h01

/-- Non-vacuity witness: `{0, 1}` lies in `cechComplex Set.univ 1`. -/
theorem pair_zero_one_mem_cechComplex_real :
    ({⟨(0 : ℝ), Set.mem_univ 0⟩, ⟨(1 : ℝ), Set.mem_univ 1⟩} :
        Finset (Set.univ : Set ℝ)) ∈ cechComplex (Set.univ : Set ℝ) 1 zero_lt_one := by
  rw [mem_cechComplex_iff]
  refine ⟨Finset.insert_nonempty _ _, (1 / 2 : ℝ), fun x hx ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> norm_num [Real.dist_eq]

/-- Separation witness: `{0, 2}` does not lie in `cechComplex Set.univ 1`. -/
theorem pair_zero_two_not_mem_cechComplex_real :
    ({⟨(0 : ℝ), Set.mem_univ 0⟩, ⟨(2 : ℝ), Set.mem_univ 2⟩} :
        Finset (Set.univ : Set ℝ)) ∉ cechComplex (Set.univ : Set ℝ) 1 zero_lt_one := by
  rw [mem_cechComplex_iff]
  rintro ⟨_, z, hz⟩
  have h0 := hz ⟨0, Set.mem_univ 0⟩ (Finset.mem_insert_self _ _)
  have h2 := hz ⟨2, Set.mem_univ 2⟩ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [Real.dist_eq] at h0 h2; dsimp only at h0 h2
  linarith [(abs_lt.mp h0).2, (abs_lt.mp h2).1]

end Witnesses

end AbstractSimplicialComplex
