module

public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Normed.Algebra.Multiplier.DoubleCentralizer
public import TauCeti.Analysis.Normed.Group.Star
public import TauCeti.RingTheory.TwoSidedIdeal.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.Cocompact.Order
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Multiplier Algebras of Continuous Functions Vanishing at Infinity

For a topological space $X$ and scalar field $\mathbb{K}$, bounded continuous functions
$m \in C_b(X, \mathbb{K})$ act on $C_0(X, \mathbb{K})$ by pointwise multiplication, yielding
double centralizers $\mu(m) = (M_m, M_m) \in \mathcal{M}(\mathbb{K}, C_0(X, \mathbb{K}))$. Over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ on locally compact Hausdorff spaces,
$C_0(X, \mathbb{K})$ is essential in $C_b(X, \mathbb{K})$, every double centralizer of
$C_0(X, \mathbb{K})$ is symmetric and uniquely represented by a bounded continuous multiplier, and
$C_b(X, \mathbb{K}) \simeq \mathcal{M}(\mathbb{K}, C_0(X, \mathbb{K})) \simeq
C(\beta X, \mathbb{K})$ isometrically as unital $^*$-algebras. Without Hausdorff separation, $\mu$
can fail to be injective or isometric, as witnessed on $\mathbb{N}$ equipped with the
initial-segment topology.

## Main declarations

- `BoundedContinuousFunction.mulZeroAtInftyCLM`,
  `BoundedContinuousFunction.toDoubleCentralizer`,
  `BoundedContinuousFunction.toDoubleCentralizerStarAlgHom`: pointwise multiplication operator and
  contractive unital $^*$-algebra homomorphism
  $C_b(X, \mathbb{K}) \to \mathcal{M}(\mathbb{K}, C_0(X, \mathbb{K}))$.
- `BoundedContinuousFunction.opNorm_mulZeroAtInftyCLM`,
  `BoundedContinuousFunction.norm_toDoubleCentralizer`,
  `BoundedContinuousFunction.mulZeroAtInftyCLM_eq_zero_iff`: isometricity and essentiality on
  locally compact Hausdorff spaces.
- `TopologicalSpace.InitialSegmentNat`: $\mathbb{N}$ equipped with the initial-segment topology,
  witnessing the failure of injectivity and isometricity of `toDoubleCentralizer` without Hausdorff
  separation.
- `DoubleCentralizer.fst_eq_snd_zeroAtInfty`,
  `DoubleCentralizer.toBoundedContinuousFunction`,
  `DoubleCentralizer.existsUnique_boundedContinuousFunction`: symmetry and unique bounded
  continuous multiplier representation of double centralizers on $C_0(X, \mathbb{K})$.
- `BoundedContinuousFunction.zeroAtInftyMultiplierStarAlgEquiv`,
  `BoundedContinuousFunction.zeroAtInftyMultiplierLinearIsometryEquiv`,
  `BoundedContinuousFunction.stoneCechStarAlgEquiv`,
  `DoubleCentralizer.zeroAtInftyStoneCechStarAlgEquiv`,
  `DoubleCentralizer.zeroAtInftyStoneCechLinearIsometryEquiv`: isometric unital $^*$-algebra and
  linear isometry equivalences identifying $C_b(X, \mathbb{K})$,
  $\mathcal{M}(\mathbb{K}, C_0(X, \mathbb{K}))$, and $C(\beta X, \mathbb{K})$.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped BoundedContinuousFunction MultiplierAlgebra ZeroAtInfty

namespace BoundedContinuousFunction

section NontriviallyNormedField

variable {X 𝕜 : Type*} [TopologicalSpace X] [NontriviallyNormedField 𝕜]

/-- Pointwise product of a bounded continuous function $m \in C_b(X, \mathbb{K})$ with a function
$f \in C_0(X, \mathbb{K})$ vanishes at infinity. -/
theorem tendsto_mul_zeroAtInfty (m : X →ᵇ 𝕜) (f : C₀(X, 𝕜)) :
    Tendsto (fun x ↦ m x * f x) (cocompact X) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  by_cases hm : ‖m‖ = 0
  · have hm0 : m = 0 := norm_eq_zero.mp hm
    filter_upwards with x
    simp [hm0, hε]
  · have hm_pos : 0 < ‖m‖ := lt_of_le_of_ne (norm_nonneg m) (Ne.symm hm)
    filter_upwards [Metric.tendsto_nhds.mp (zero_at_infty f) (ε / ‖m‖) (div_pos hε hm_pos)]
      with x hx
    rw [dist_zero_right, norm_mul]
    rw [dist_zero_right] at hx
    calc
      ‖m x‖ * ‖f x‖ ≤ ‖m‖ * ‖f x‖ :=
        mul_le_mul_of_nonneg_right (m.norm_coe_le_norm x) (norm_nonneg (f x))
      _ < ‖m‖ * (ε / ‖m‖) := mul_lt_mul_of_pos_left hx hm_pos
      _ = ε := mul_div_cancel₀ ε hm

/-- The continuous linear multiplication operator
$M_m \colon C_0(X, \mathbb{K}) \to C_0(X, \mathbb{K})$ associated to a bounded continuous function
$m \in C_b(X, \mathbb{K})$, acting pointwise by $(M_m f)(x) = m(x) f(x)$. -/
noncomputable def mulZeroAtInftyCLM (m : X →ᵇ 𝕜) : C₀(X, 𝕜) →L[𝕜] C₀(X, 𝕜) :=
  LinearMap.mkContinuous
    { toFun f :=
        ⟨⟨fun x ↦ m x * f x, m.continuous.mul f.continuous⟩, tendsto_mul_zeroAtInfty m f⟩
      map_add' f g := by ext x; exact mul_add (m x) (f x) (g x)
      map_smul' c f := by ext x; simp [mul_left_comm] }
    ‖m‖
    fun f ↦ (ZeroAtInftyContinuousMap.norm_le (mul_nonneg (norm_nonneg m) (norm_nonneg f))).mpr
      fun x ↦ by
        change ‖m x * f x‖ ≤ ‖m‖ * ‖f‖
        rw [norm_mul]
        exact mul_le_mul (m.norm_coe_le_norm x) (f.norm_coe_le_norm x) (norm_nonneg _)
          (norm_nonneg _)

/-- Definitional unfolding of `BoundedContinuousFunction.mulZeroAtInftyCLM`. -/
theorem mulZeroAtInftyCLM_def (m : X →ᵇ 𝕜) (f : C₀(X, 𝕜)) :
    (mulZeroAtInftyCLM m f : X → 𝕜) = fun x ↦ m x * f x :=
  rfl

/-- Pointwise evaluation of `mulZeroAtInftyCLM m f` equals `m x * f x`. -/
@[simp, grind =]
theorem mulZeroAtInftyCLM_apply (m : X →ᵇ 𝕜) (f : C₀(X, 𝕜)) (x : X) :
    mulZeroAtInftyCLM m f x = m x * f x :=
  rfl

/-- Pointwise multiplication by $m \in C_b(X, \mathbb{K})$ satisfies
$\|M_m f\| \le \|m\| \|f\|$ for every $f \in C_0(X, \mathbb{K})$. -/
theorem norm_mulZeroAtInftyCLM_apply_le (m : X →ᵇ 𝕜) (f : C₀(X, 𝕜)) :
    ‖mulZeroAtInftyCLM m f‖ ≤ ‖m‖ * ‖f‖ :=
  (ZeroAtInftyContinuousMap.norm_le (mul_nonneg (norm_nonneg m) (norm_nonneg f))).mpr fun x ↦ by
    rw [mulZeroAtInftyCLM_apply, norm_mul]
    exact mul_le_mul (m.norm_coe_le_norm x) (f.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _)

/-- The operator norm of $M_m \colon C_0(X, \mathbb{K}) \to C_0(X, \mathbb{K})$ is at most
$\|m\|$. -/
theorem opNorm_mulZeroAtInftyCLM_le (m : X →ᵇ 𝕜) :
    ‖mulZeroAtInftyCLM m‖ ≤ ‖m‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg m) _

/-- Multiplication operator of the zero multiplier vanishes. -/
@[simp]
theorem mulZeroAtInftyCLM_zero : mulZeroAtInftyCLM (0 : X →ᵇ 𝕜) = 0 := by
  ext f x
  simp

/-- Multiplication operator of the unit multiplier `1` is the identity operator. -/
@[simp]
theorem mulZeroAtInftyCLM_one : mulZeroAtInftyCLM (1 : X →ᵇ 𝕜) = 1 := by
  ext f x
  simp

/-- `mulZeroAtInftyCLM` preserves addition. -/
@[simp]
theorem mulZeroAtInftyCLM_add (m₁ m₂ : X →ᵇ 𝕜) :
    mulZeroAtInftyCLM (m₁ + m₂) = mulZeroAtInftyCLM m₁ + mulZeroAtInftyCLM m₂ := by
  ext f x
  simp [add_mul]

/-- `mulZeroAtInftyCLM` preserves multiplication. -/
@[simp]
theorem mulZeroAtInftyCLM_mul (m₁ m₂ : X →ᵇ 𝕜) :
    mulZeroAtInftyCLM (m₁ * m₂) = mulZeroAtInftyCLM m₁ * mulZeroAtInftyCLM m₂ := by
  ext f x
  simp [mul_assoc]

/-- `mulZeroAtInftyCLM` preserves scalar multiplication. -/
@[simp]
theorem mulZeroAtInftyCLM_smul (c : 𝕜) (m : X →ᵇ 𝕜) :
    mulZeroAtInftyCLM (c • m) = c • mulZeroAtInftyCLM m := by
  ext f x
  simp [mul_assoc]

/-- The double centralizer $\mu(m) = (M_m, M_m) \in \mathcal{M}(\mathbb{K}, C_0(X, \mathbb{K}))$
associated to a bounded continuous function $m \in C_b(X, \mathbb{K})$. -/
noncomputable def toDoubleCentralizer (m : X →ᵇ 𝕜) : 𝓜(𝕜, C₀(X, 𝕜)) where
  fst := mulZeroAtInftyCLM m
  snd := mulZeroAtInftyCLM m
  central f g := by
    ext x
    change (m x * f x) * g x = f x * (m x * g x)
    ring

/-- Definitional unfolding of `BoundedContinuousFunction.toDoubleCentralizer`. -/
theorem toDoubleCentralizer_def (m : X →ᵇ 𝕜) :
    (toDoubleCentralizer m).toProd = (mulZeroAtInftyCLM m, mulZeroAtInftyCLM m) :=
  rfl

/-- First component of `toDoubleCentralizer m` is `mulZeroAtInftyCLM m`. -/
@[simp, grind =]
theorem toDoubleCentralizer_fst (m : X →ᵇ 𝕜) :
    (toDoubleCentralizer m).fst = mulZeroAtInftyCLM m :=
  rfl

/-- Second component of `toDoubleCentralizer m` is `mulZeroAtInftyCLM m`. -/
@[simp, grind =]
theorem toDoubleCentralizer_snd (m : X →ᵇ 𝕜) :
    (toDoubleCentralizer m).snd = mulZeroAtInftyCLM m :=
  rfl

/-- The double centralizer $\mu(m) \in \mathcal{M}(\mathbb{K}, C_0(X, \mathbb{K}))$ has norm at
most $\|m\|$. -/
theorem norm_toDoubleCentralizer_le (m : X →ᵇ 𝕜) :
    ‖toDoubleCentralizer m‖ ≤ ‖m‖ := by
  rw [DoubleCentralizer.norm_def, DoubleCentralizer.toProdHom_apply, Prod.norm_def]
  exact max_le (opNorm_mulZeroAtInftyCLM_le m) (opNorm_mulZeroAtInftyCLM_le m)

/-- `toDoubleCentralizer` preserves `0`. -/
@[simp]
theorem toDoubleCentralizer_zero : toDoubleCentralizer (0 : X →ᵇ 𝕜) = 0 :=
  DoubleCentralizer.ext_fst_snd (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- `toDoubleCentralizer` preserves `1`. -/
@[simp]
theorem toDoubleCentralizer_one : toDoubleCentralizer (1 : X →ᵇ 𝕜) = 1 :=
  DoubleCentralizer.ext_fst_snd (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- `toDoubleCentralizer` preserves addition. -/
@[simp]
theorem toDoubleCentralizer_add (m₁ m₂ : X →ᵇ 𝕜) :
    toDoubleCentralizer (m₁ + m₂) = toDoubleCentralizer m₁ + toDoubleCentralizer m₂ :=
  DoubleCentralizer.ext_fst_snd (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- `toDoubleCentralizer` preserves multiplication. -/
@[simp]
theorem toDoubleCentralizer_mul (m₁ m₂ : X →ᵇ 𝕜) :
    toDoubleCentralizer (m₁ * m₂) = toDoubleCentralizer m₁ * toDoubleCentralizer m₂ :=
  DoubleCentralizer.ext_fst_snd (fun _ ↦ by simp)
    (fun f ↦ by
      ext x
      change (m₁ x * m₂ x) * f x = m₂ x * (m₁ x * f x)
      ring)

/-- `toDoubleCentralizer` preserves scalar multiplication. -/
@[simp]
theorem toDoubleCentralizer_smul (c : 𝕜) (m : X →ᵇ 𝕜) :
    toDoubleCentralizer (c • m) = c • toDoubleCentralizer m :=
  DoubleCentralizer.ext_fst_snd (fun _ ↦ by simp) (fun _ ↦ by simp)

end NontriviallyNormedField

section RCLike

variable {X 𝕜 : Type*} [TopologicalSpace X] [RCLike 𝕜]

/-- `toDoubleCentralizer` preserves the involution `star`. -/
@[simp]
theorem toDoubleCentralizer_star (m : X →ᵇ 𝕜) :
    toDoubleCentralizer (star m) = star (toDoubleCentralizer m) := by
  refine DoubleCentralizer.ext_fst_snd (fun f ↦ ?_) (fun f ↦ ?_)
  · ext x
    simp [ZeroAtInftyContinuousMap.star_apply]
  · ext x
    simp [ZeroAtInftyContinuousMap.star_apply]

variable (X 𝕜) in
/-- The unital $^*$-algebra homomorphism
$\mu \colon C_b(X, \mathbb{K}) \to \mathcal{M}(\mathbb{K}, C_0(X, \mathbb{K}))$ sending a bounded
continuous function $m$ to the double centralizer $(M_m, M_m)$. -/
noncomputable def toDoubleCentralizerStarAlgHom :
    (X →ᵇ 𝕜) →⋆ₐ[𝕜] 𝓜(𝕜, C₀(X, 𝕜)) where
  toFun := toDoubleCentralizer
  map_one' := toDoubleCentralizer_one
  map_mul' := toDoubleCentralizer_mul
  map_zero' := toDoubleCentralizer_zero
  map_add' := toDoubleCentralizer_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      toDoubleCentralizer_smul, toDoubleCentralizer_one]
  map_star' := toDoubleCentralizer_star

/-- Pointwise evaluation of `toDoubleCentralizerStarAlgHom` agrees with `toDoubleCentralizer`. -/
@[simp, grind =]
theorem toDoubleCentralizerStarAlgHom_apply (m : X →ᵇ 𝕜) :
    toDoubleCentralizerStarAlgHom X 𝕜 m = toDoubleCentralizer m :=
  rfl

/-- Contractivity of the unital $^*$-algebra homomorphism
`toDoubleCentralizerStarAlgHom` on arbitrary topological spaces. -/
theorem norm_toDoubleCentralizerStarAlgHom_le (m : X →ᵇ 𝕜) :
    ‖toDoubleCentralizerStarAlgHom X 𝕜 m‖ ≤ ‖m‖ :=
  norm_toDoubleCentralizer_le m

private noncomputable def stoneCechExtendBCF (f : X →ᵇ 𝕜) : C(StoneCech X, 𝕜) :=
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : CompactSpace (closedBall (0 : 𝕜) ‖f‖) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : 𝕜) ‖f‖)
  let hg : Continuous (fun x : X ↦
      (⟨f x, mem_closedBall_zero_iff.mpr (f.norm_coe_le_norm x)⟩ :
        closedBall (0 : 𝕜) ‖f‖)) :=
    Continuous.subtype_mk f.continuous _
  ⟨Subtype.val ∘ stoneCechExtend hg,
    continuous_subtypeVal.comp (continuous_stoneCechExtend hg)⟩

private theorem stoneCechExtendBCF_stoneCechUnit (f : X →ᵇ 𝕜) (x : X) :
    stoneCechExtendBCF f (stoneCechUnit x) = f x := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : CompactSpace (closedBall (0 : 𝕜) ‖f‖) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : 𝕜) ‖f‖)
  let hg : Continuous (fun y : X ↦
      (⟨f y, mem_closedBall_zero_iff.mpr (f.norm_coe_le_norm y)⟩ :
        closedBall (0 : 𝕜) ‖f‖)) :=
    Continuous.subtype_mk f.continuous _
  exact congrArg Subtype.val (stoneCechExtend_stoneCechUnit hg x)

private theorem stoneCech_continuousMap_ext {F₁ F₂ : C(StoneCech X, 𝕜)}
    (h : ∀ x : X, F₁ (stoneCechUnit x) = F₂ (stoneCechUnit x)) : F₁ = F₂ :=
  ContinuousMap.ext <| congrFun <|
    stoneCech_hom_ext F₁.continuous F₂.continuous (funext h)

variable (X 𝕜) in
/-- Isometric unital $^*$-algebra isomorphism
$C_b(X, \mathbb{K}) \simeq_{\star\text{-}\mathrm{alg}} C(\beta X, \mathbb{K})$ between bounded
continuous functions on a topological space $X$ and continuous functions on its Stone–Čech
compactification $\beta X$. -/
@[no_expose]
noncomputable def stoneCechStarAlgEquiv :
    (X →ᵇ 𝕜) ≃⋆ₐ[𝕜] C(StoneCech X, 𝕜) where
  toFun := stoneCechExtendBCF
  invFun F := ofNormedAddCommGroup (F ∘ stoneCechUnit)
    (F.continuous.comp continuous_stoneCechUnit) ‖F‖
    fun x ↦ F.norm_coe_le_norm (stoneCechUnit x)
  left_inv f := by
    ext x
    exact stoneCechExtendBCF_stoneCechUnit f x
  right_inv F :=
    stoneCech_continuousMap_ext fun x ↦ stoneCechExtendBCF_stoneCechUnit _ x
  map_mul' f₁ f₂ :=
    stoneCech_continuousMap_ext fun x ↦ by simp [stoneCechExtendBCF_stoneCechUnit]
  map_add' f₁ f₂ :=
    stoneCech_continuousMap_ext fun x ↦ by simp [stoneCechExtendBCF_stoneCechUnit]
  map_smul' c f :=
    stoneCech_continuousMap_ext fun x ↦ by simp [stoneCechExtendBCF_stoneCechUnit]
  map_star' f :=
    stoneCech_continuousMap_ext fun x ↦ by simp [stoneCechExtendBCF_stoneCechUnit]

/-- Evaluating the Stone–Čech extension of `f` on `stoneCechUnit x` recovers `f x`. -/
@[simp, grind =]
theorem stoneCechStarAlgEquiv_apply_stoneCechUnit (f : X →ᵇ 𝕜) (x : X) :
    stoneCechStarAlgEquiv X 𝕜 f (stoneCechUnit x) = f x :=
  stoneCechExtendBCF_stoneCechUnit f x

/-- Inverse evaluation of `stoneCechStarAlgEquiv X 𝕜` restricts along `stoneCechUnit`. -/
@[simp, grind =]
theorem stoneCechStarAlgEquiv_symm_apply (F : C(StoneCech X, 𝕜)) (x : X) :
    (stoneCechStarAlgEquiv X 𝕜).symm F x = F (stoneCechUnit x) := by
  rw [← stoneCechStarAlgEquiv_apply_stoneCechUnit ((stoneCechStarAlgEquiv X 𝕜).symm F) x,
    StarAlgEquiv.apply_symm_apply]

/-- Stone–Čech extension `stoneCechStarAlgEquiv` preserves the supremum norm. -/
@[simp, grind =]
theorem norm_stoneCechStarAlgEquiv (f : X →ᵇ 𝕜) :
    ‖stoneCechStarAlgEquiv X 𝕜 f‖ = ‖f‖ := by
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun z ↦ ?_) ?_
  · have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
    have : CompactSpace (closedBall (0 : 𝕜) ‖f‖) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : 𝕜) ‖f‖)
    let hg : Continuous (fun y : X ↦
        (⟨f y, mem_closedBall_zero_iff.mpr (f.norm_coe_le_norm y)⟩ :
          closedBall (0 : 𝕜) ‖f‖)) :=
      Continuous.subtype_mk f.continuous _
    exact mem_closedBall_zero_iff.mp (stoneCechExtend hg z).property
  · refine (BoundedContinuousFunction.norm_le
      (norm_nonneg (stoneCechStarAlgEquiv X 𝕜 f))).mpr fun x ↦ ?_
    rw [← stoneCechStarAlgEquiv_apply_stoneCechUnit f x]
    exact (stoneCechStarAlgEquiv X 𝕜 f).norm_coe_le_norm (stoneCechUnit x)

/-- The inverse Stone–Čech restriction `(stoneCechStarAlgEquiv X 𝕜).symm` preserves the supremum
norm. -/
@[simp, grind =]
theorem norm_stoneCechStarAlgEquiv_symm (F : C(StoneCech X, 𝕜)) :
    ‖(stoneCechStarAlgEquiv X 𝕜).symm F‖ = ‖F‖ := by
  rw [← norm_stoneCechStarAlgEquiv ((stoneCechStarAlgEquiv X 𝕜).symm F),
    StarAlgEquiv.apply_symm_apply]

end RCLike

section LocallyCompactT2

variable {X 𝕜 : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [RCLike 𝕜]

/-- Local Urysohn cutoff in $C_0(X, \mathbb{K})$ equal to $1$ on an open neighbourhood of $x$ and
of supremum norm at most $1$. -/
theorem exists_zeroAtInfty_eq_one_on_nhds (x : X) :
    ∃ (V : Set X) (u : C₀(X, 𝕜)),
      IsOpen V ∧ x ∈ V ∧ (∀ y ∈ V, u y = 1) ∧ ‖u‖ ≤ 1 := by
  obtain ⟨N, hN_comp, hN_mem⟩ := exists_compact_mem_nhds x
  obtain ⟨u₀, hu₀_one, -, hu₀_Icc⟩ :=
    ZeroAtInftyContinuousMap.exists_eqOn_one_of_isCompact_subset_isOpen hN_comp isOpen_univ
      (subset_univ N)
  refine ⟨interior N, ZeroAtInftyContinuousMap.ofRealLI X 𝕜 u₀, isOpen_interior,
    mem_interior_iff_mem_nhds.mpr hN_mem, fun y hy ↦ ?_, ?_⟩
  · rw [ZeroAtInftyContinuousMap.ofRealLI_apply, hu₀_one (interior_subset hy), Pi.one_apply,
      RCLike.ofReal_one]
  · rw [(ZeroAtInftyContinuousMap.ofRealLI X 𝕜).norm_map]
    refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hu₀_Icc y).1]
    exact (hu₀_Icc y).2

/-- On a locally compact Hausdorff space $X$, the multiplication operator
$M_m \colon C_0(X, \mathbb{K}) \to C_0(X, \mathbb{K})$ has operator norm $\|m\|$. -/
@[simp, grind =]
theorem opNorm_mulZeroAtInftyCLM (m : X →ᵇ 𝕜) :
    ‖mulZeroAtInftyCLM m‖ = ‖m‖ := by
  refine le_antisymm (opNorm_mulZeroAtInftyCLM_le m) ?_
  refine (BoundedContinuousFunction.norm_le (norm_nonneg (mulZeroAtInftyCLM m))).mpr fun x ↦ ?_
  obtain ⟨V, u, -, hxV, huV, hu_norm⟩ := exists_zeroAtInfty_eq_one_on_nhds (𝕜 := 𝕜) x
  calc
    ‖m x‖ = ‖m x * u x‖ := by rw [huV x hxV, mul_one]
    _ = ‖mulZeroAtInftyCLM m u x‖ := rfl
    _ ≤ ‖mulZeroAtInftyCLM m u‖ := (mulZeroAtInftyCLM m u).norm_coe_le_norm x
    _ ≤ ‖mulZeroAtInftyCLM m‖ * ‖u‖ := (mulZeroAtInftyCLM m).le_opNorm u
    _ ≤ ‖mulZeroAtInftyCLM m‖ * 1 :=
      mul_le_mul_of_nonneg_left hu_norm (norm_nonneg (mulZeroAtInftyCLM m))
    _ = ‖mulZeroAtInftyCLM m‖ := mul_one _

/-- On a locally compact Hausdorff space $X$, the double centralizer
$\mu(m) \in \mathcal{M}(\mathbb{K}, C_0(X, \mathbb{K}))$ has norm $\|m\|$. -/
@[simp, grind =]
theorem norm_toDoubleCentralizer (m : X →ᵇ 𝕜) :
    ‖toDoubleCentralizer m‖ = ‖m‖ := by
  rw [← DoubleCentralizer.norm_fst, toDoubleCentralizer_fst, opNorm_mulZeroAtInftyCLM]

/-- Essentiality of $C_0(X, \mathbb{K})$ in $C_b(X, \mathbb{K})$ on a locally compact Hausdorff
space: the multiplication operator $M_m$ vanishes if and only if $m = 0$. -/
@[simp, grind =]
theorem mulZeroAtInftyCLM_eq_zero_iff {m : X →ᵇ 𝕜} :
    mulZeroAtInftyCLM m = 0 ↔ m = 0 := by
  rw [← norm_eq_zero (a := mulZeroAtInftyCLM m), opNorm_mulZeroAtInftyCLM, norm_eq_zero]

/-- On a locally compact Hausdorff space $X$, the multiplier map
`toDoubleCentralizer : (X →ᵇ 𝕜) → 𝓜(𝕜, C₀(X, 𝕜))` is injective. -/
theorem toDoubleCentralizer_injective :
    Function.Injective (toDoubleCentralizer : (X →ᵇ 𝕜) → 𝓜(𝕜, C₀(X, 𝕜))) := by
  intro m₁ m₂ h
  have hsub : toDoubleCentralizer (m₁ - m₂) = 0 := by
    rw [sub_eq_add_neg, toDoubleCentralizer_add]
    have hneg : toDoubleCentralizer (-m₂) = -toDoubleCentralizer m₂ := by
      simpa only [neg_one_smul] using toDoubleCentralizer_smul (-1 : 𝕜) m₂
    rw [hneg, h, add_neg_cancel]
  have hm : ‖m₁ - m₂‖ = 0 := by
    rw [← norm_toDoubleCentralizer, hsub, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hm)

/-- On a locally compact Hausdorff space $X$, the multiplier map
`toDoubleCentralizer : (X →ᵇ 𝕜) → 𝓜(𝕜, C₀(X, 𝕜))` is an isometry. -/
theorem isometry_toDoubleCentralizer :
    Isometry (toDoubleCentralizer : (X →ᵇ 𝕜) → 𝓜(𝕜, C₀(X, 𝕜))) := by
  refine AddMonoidHomClass.isometry_of_norm (toDoubleCentralizerStarAlgHom X 𝕜) fun m ↦ ?_
  rw [toDoubleCentralizerStarAlgHom_apply, norm_toDoubleCentralizer]

end LocallyCompactT2

end BoundedContinuousFunction

namespace DoubleCentralizer

section LocalCutoff

variable {X 𝕜 : Type*} [TopologicalSpace X] [RCLike 𝕜]

private theorem fst_and_snd_eq_on_local_cutoff (T : 𝓜(𝕜, C₀(X, 𝕜))) {V : Set X}
    {u : C₀(X, 𝕜)} (huV : ∀ y ∈ V, u y = 1) (f : C₀(X, 𝕜)) {y : X} (hy : y ∈ V) :
    T.fst f y = T.fst u y * f y ∧ T.snd f y = T.fst u y * f y := by
  have huy : u y = 1 := huV y hy
  have hc1 : T.snd u y * f y = u y * T.fst f y := by
    simpa only [mul_apply] using congr($(T.central u f) y)
  have hc2 : T.snd f y * u y = f y * T.fst u y := by
    simpa only [mul_apply] using congr($(T.central f u) y)
  have hc_uu : T.snd u y * u y = u y * T.fst u y := by
    simpa only [mul_apply] using congr($(T.central u u) y)
  rw [huy, mul_one, one_mul] at hc_uu
  refine ⟨?_, ?_⟩
  · calc
      T.fst f y = 1 * T.fst f y := (one_mul _).symm
      _ = u y * T.fst f y := by rw [huy]
      _ = T.snd u y * f y := hc1.symm
      _ = T.fst u y * f y := by rw [hc_uu]
  · calc
      T.snd f y = T.snd f y * 1 := (mul_one _).symm
      _ = T.snd f y * u y := by rw [huy]
      _ = f y * T.fst u y := hc2
      _ = T.fst u y * f y := mul_comm _ _

end LocalCutoff

section LocallyCompactT2

variable {X 𝕜 : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [RCLike 𝕜]

/-- Every double centralizer $T = (L, R) \in \mathcal{M}(\mathbb{K}, C_0(X, \mathbb{K}))$ on a
locally compact Hausdorff space $X$ is symmetric ($L = R$). -/
theorem fst_eq_snd_zeroAtInfty (T : 𝓜(𝕜, C₀(X, 𝕜))) :
    T.fst = T.snd := by
  ext f x
  obtain ⟨V, u, -, hxV, huV, -⟩ :=
    BoundedContinuousFunction.exists_zeroAtInfty_eq_one_on_nhds (𝕜 := 𝕜) x
  obtain ⟨h1, h2⟩ := fst_and_snd_eq_on_local_cutoff T huV f hxV
  exact h1.trans h2.symm

private noncomputable def rawMultiplierFn (T : 𝓜(𝕜, C₀(X, 𝕜))) (x : X) : 𝕜 :=
  let h := BoundedContinuousFunction.exists_zeroAtInfty_eq_one_on_nhds (𝕜 := 𝕜) x
  T.fst h.choose_spec.choose x

private theorem rawMultiplierFn_eq_on_nhds (T : 𝓜(𝕜, C₀(X, 𝕜))) {V : Set X}
    {u : C₀(X, 𝕜)} (huV : ∀ y ∈ V, u y = 1) {y : X} (hy : y ∈ V) :
    rawMultiplierFn T y = T.fst u y := by
  let h := BoundedContinuousFunction.exists_zeroAtInfty_eq_one_on_nhds (𝕜 := 𝕜) y
  let u_y : C₀(X, 𝕜) := h.choose_spec.choose
  have huy_one : u_y y = 1 := h.choose_spec.choose_spec.2.2.1 y h.choose_spec.choose_spec.2.1
  have hfst := (fst_and_snd_eq_on_local_cutoff T huV u_y hy).1
  change T.fst u_y y = T.fst u y
  rw [hfst, huy_one, mul_one]

private theorem continuous_rawMultiplierFn (T : 𝓜(𝕜, C₀(X, 𝕜))) :
    Continuous (rawMultiplierFn T) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨V, u, hVo, hxV, huV, -⟩ :=
    BoundedContinuousFunction.exists_zeroAtInfty_eq_one_on_nhds (𝕜 := 𝕜) x
  have heq : rawMultiplierFn T =ᶠ[𝓝 x] (T.fst u : X → 𝕜) := by
    filter_upwards [hVo.mem_nhds hxV] with y hy
    exact rawMultiplierFn_eq_on_nhds T huV hy
  exact ((T.fst u).continuous.continuousAt).congr heq.symm

private theorem norm_rawMultiplierFn_le (T : 𝓜(𝕜, C₀(X, 𝕜))) (x : X) :
    ‖rawMultiplierFn T x‖ ≤ ‖T‖ := by
  let h := BoundedContinuousFunction.exists_zeroAtInfty_eq_one_on_nhds (𝕜 := 𝕜) x
  let u_x : C₀(X, 𝕜) := h.choose_spec.choose
  have hux_norm : ‖u_x‖ ≤ 1 := h.choose_spec.choose_spec.2.2.2
  calc
    ‖rawMultiplierFn T x‖ = ‖T.fst u_x x‖ := rfl
    _ ≤ ‖T.fst u_x‖ := (T.fst u_x).norm_coe_le_norm x
    _ ≤ ‖T.fst‖ * ‖u_x‖ := T.fst.le_opNorm u_x
    _ ≤ ‖T.fst‖ * 1 := mul_le_mul_of_nonneg_left hux_norm (norm_nonneg T.fst)
    _ = ‖T‖ := by rw [mul_one, DoubleCentralizer.norm_fst]

/-- The unique bounded continuous multiplier $m_T \in C_b(X, \mathbb{K})$ representing a double
centralizer $T \in \mathcal{M}(\mathbb{K}, C_0(X, \mathbb{K}))$ on a locally compact Hausdorff
space $X$. -/
@[no_expose]
noncomputable def toBoundedContinuousFunction (T : 𝓜(𝕜, C₀(X, 𝕜))) : X →ᵇ 𝕜 :=
  BoundedContinuousFunction.ofNormedAddCommGroup (rawMultiplierFn T)
    (continuous_rawMultiplierFn T) ‖T‖ (norm_rawMultiplierFn_le T)

/-- The left operator `T.fst` acts pointwise as multiplication by
`T.toBoundedContinuousFunction`. -/
@[simp, grind =]
theorem fst_apply_eq_toBoundedContinuousFunction_mul (T : 𝓜(𝕜, C₀(X, 𝕜)))
    (f : C₀(X, 𝕜)) (x : X) :
    T.fst f x = T.toBoundedContinuousFunction x * f x := by
  obtain ⟨V, u, -, hxV, huV, -⟩ :=
    BoundedContinuousFunction.exists_zeroAtInfty_eq_one_on_nhds (𝕜 := 𝕜) x
  have hfst := (fst_and_snd_eq_on_local_cutoff T huV f hxV).1
  have hm : T.toBoundedContinuousFunction x = T.fst u x :=
    rawMultiplierFn_eq_on_nhds T huV hxV
  rw [hfst, hm]

/-- The right operator `T.snd` acts pointwise as multiplication by
`T.toBoundedContinuousFunction`. -/
@[simp, grind =]
theorem snd_apply_eq_toBoundedContinuousFunction_mul (T : 𝓜(𝕜, C₀(X, 𝕜)))
    (f : C₀(X, 𝕜)) (x : X) :
    T.snd f x = T.toBoundedContinuousFunction x * f x := by
  rw [← fst_eq_snd_zeroAtInfty T, fst_apply_eq_toBoundedContinuousFunction_mul]

/-- Converting `T` to a bounded continuous function and back recovers `T`. -/
@[simp, grind =]
theorem toDoubleCentralizer_toBoundedContinuousFunction (T : 𝓜(𝕜, C₀(X, 𝕜))) :
    BoundedContinuousFunction.toDoubleCentralizer T.toBoundedContinuousFunction = T := by
  refine ext_fst_snd (fun f ↦ ?_) (fun f ↦ ?_)
  · ext x
    simp
  · ext x
    simp

/-- Converting a bounded continuous function `m` to a double centralizer and back recovers `m`. -/
@[simp, grind =]
theorem toBoundedContinuousFunction_toDoubleCentralizer (m : X →ᵇ 𝕜) :
    (BoundedContinuousFunction.toDoubleCentralizer m).toBoundedContinuousFunction = m :=
  BoundedContinuousFunction.toDoubleCentralizer_injective
    (toDoubleCentralizer_toBoundedContinuousFunction
      (BoundedContinuousFunction.toDoubleCentralizer m))

/-- Extracting the bounded continuous multiplier of
$T \in \mathcal{M}(\mathbb{K}, C_0(X, \mathbb{K}))$ preserves the norm. -/
@[simp, grind =]
theorem norm_toBoundedContinuousFunction (T : 𝓜(𝕜, C₀(X, 𝕜))) :
    ‖T.toBoundedContinuousFunction‖ = ‖T‖ := by
  rw [← BoundedContinuousFunction.norm_toDoubleCentralizer T.toBoundedContinuousFunction,
    toDoubleCentralizer_toBoundedContinuousFunction]

/-- Every double centralizer $T \in \mathcal{M}(\mathbb{K}, C_0(X, \mathbb{K}))$ on a locally
compact Hausdorff space $X$ is induced by a unique bounded continuous function
$m \in C_b(X, \mathbb{K})$. -/
theorem existsUnique_boundedContinuousFunction (T : 𝓜(𝕜, C₀(X, 𝕜))) :
    ∃! m : X →ᵇ 𝕜, BoundedContinuousFunction.toDoubleCentralizer m = T :=
  ⟨T.toBoundedContinuousFunction, toDoubleCentralizer_toBoundedContinuousFunction T,
    fun m hm ↦ by rw [← hm, toBoundedContinuousFunction_toDoubleCentralizer]⟩

end LocallyCompactT2

end DoubleCentralizer

namespace BoundedContinuousFunction

section Iso

variable (X 𝕜 : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [RCLike 𝕜]

/-- Isometric unital $^*$-algebra isomorphism
$C_b(X, \mathbb{K}) \simeq_{\star\text{-}\mathrm{alg}} \mathcal{M}(\mathbb{K}, C_0(X, \mathbb{K}))$
on a locally compact Hausdorff space $X$. -/
noncomputable def zeroAtInftyMultiplierStarAlgEquiv :
    (X →ᵇ 𝕜) ≃⋆ₐ[𝕜] 𝓜(𝕜, C₀(X, 𝕜)) where
  toFun := toDoubleCentralizer
  invFun := DoubleCentralizer.toBoundedContinuousFunction
  left_inv := DoubleCentralizer.toBoundedContinuousFunction_toDoubleCentralizer
  right_inv := DoubleCentralizer.toDoubleCentralizer_toBoundedContinuousFunction
  map_mul' := toDoubleCentralizer_mul
  map_add' := toDoubleCentralizer_add
  map_smul' := toDoubleCentralizer_smul
  map_star' := toDoubleCentralizer_star

variable {X 𝕜}

/-- Forward evaluation of `zeroAtInftyMultiplierStarAlgEquiv` agrees with
`toDoubleCentralizer`. -/
@[simp, grind =]
theorem zeroAtInftyMultiplierStarAlgEquiv_apply (m : X →ᵇ 𝕜) :
    zeroAtInftyMultiplierStarAlgEquiv X 𝕜 m = toDoubleCentralizer m :=
  rfl

/-- Inverse evaluation of `zeroAtInftyMultiplierStarAlgEquiv` agrees with
`DoubleCentralizer.toBoundedContinuousFunction`. -/
@[simp, grind =]
theorem zeroAtInftyMultiplierStarAlgEquiv_symm_apply (T : 𝓜(𝕜, C₀(X, 𝕜))) :
    (zeroAtInftyMultiplierStarAlgEquiv X 𝕜).symm T = T.toBoundedContinuousFunction :=
  rfl

/-- The multiplier $^*$-isomorphism `zeroAtInftyMultiplierStarAlgEquiv` is isometric. -/
@[grind =]
theorem norm_zeroAtInftyMultiplierStarAlgEquiv (m : X →ᵇ 𝕜) :
    ‖zeroAtInftyMultiplierStarAlgEquiv X 𝕜 m‖ = ‖m‖ :=
  norm_toDoubleCentralizer m

/-- The inverse multiplier $^*$-isomorphism `(zeroAtInftyMultiplierStarAlgEquiv X 𝕜).symm` is
isometric. -/
@[grind =]
theorem norm_zeroAtInftyMultiplierStarAlgEquiv_symm (T : 𝓜(𝕜, C₀(X, 𝕜))) :
    ‖(zeroAtInftyMultiplierStarAlgEquiv X 𝕜).symm T‖ = ‖T‖ :=
  T.norm_toBoundedContinuousFunction

variable (X 𝕜) in
/-- Surjective linear isometry
$C_b(X, \mathbb{K}) \simeq_{\ell i}[\mathbb{K}] \mathcal{M}(\mathbb{K}, C_0(X, \mathbb{K}))$
on a locally compact Hausdorff space $X$. -/
noncomputable def zeroAtInftyMultiplierLinearIsometryEquiv :
    (X →ᵇ 𝕜) ≃ₗᵢ[𝕜] 𝓜(𝕜, C₀(X, 𝕜)) where
  toLinearEquiv := (zeroAtInftyMultiplierStarAlgEquiv X 𝕜).toAlgEquiv.toLinearEquiv
  norm_map' := norm_zeroAtInftyMultiplierStarAlgEquiv

/-- Forward evaluation of `zeroAtInftyMultiplierLinearIsometryEquiv` agrees with
`toDoubleCentralizer`. -/
@[simp, grind =]
theorem zeroAtInftyMultiplierLinearIsometryEquiv_apply (m : X →ᵇ 𝕜) :
    zeroAtInftyMultiplierLinearIsometryEquiv X 𝕜 m = toDoubleCentralizer m :=
  rfl

/-- Inverse evaluation of `zeroAtInftyMultiplierLinearIsometryEquiv` agrees with
`DoubleCentralizer.toBoundedContinuousFunction`. -/
@[simp, grind =]
theorem zeroAtInftyMultiplierLinearIsometryEquiv_symm_apply (T : 𝓜(𝕜, C₀(X, 𝕜))) :
    (zeroAtInftyMultiplierLinearIsometryEquiv X 𝕜).symm T = T.toBoundedContinuousFunction :=
  rfl

end Iso

end BoundedContinuousFunction

namespace DoubleCentralizer

section StoneCechIso

variable (X 𝕜 : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [RCLike 𝕜]

/-- Isometric unital $^*$-algebra isomorphism
$\mathcal{M}(\mathbb{K}, C_0(X, \mathbb{K})) \simeq C(\beta X, \mathbb{K})$ between the multiplier
algebra of $C_0(X, \mathbb{K})$ on a locally compact Hausdorff space $X$ and continuous functions
on the Stone–Čech compactification $\beta X$. -/
noncomputable def zeroAtInftyStoneCechStarAlgEquiv :
    𝓜(𝕜, C₀(X, 𝕜)) ≃⋆ₐ[𝕜] C(StoneCech X, 𝕜) :=
  (BoundedContinuousFunction.zeroAtInftyMultiplierStarAlgEquiv X 𝕜).symm.trans
    (BoundedContinuousFunction.stoneCechStarAlgEquiv X 𝕜)

/-- Definitional unfolding of `DoubleCentralizer.zeroAtInftyStoneCechStarAlgEquiv`. -/
theorem zeroAtInftyStoneCechStarAlgEquiv_def (T : 𝓜(𝕜, C₀(X, 𝕜))) :
    zeroAtInftyStoneCechStarAlgEquiv X 𝕜 T =
      BoundedContinuousFunction.stoneCechStarAlgEquiv X 𝕜 T.toBoundedContinuousFunction :=
  rfl

variable {X 𝕜}

/-- Evaluating `zeroAtInftyStoneCechStarAlgEquiv X 𝕜 T` at `stoneCechUnit x` gives
`T.toBoundedContinuousFunction x`. -/
@[simp, grind =]
theorem zeroAtInftyStoneCechStarAlgEquiv_apply_stoneCechUnit (T : 𝓜(𝕜, C₀(X, 𝕜)))
    (x : X) :
    zeroAtInftyStoneCechStarAlgEquiv X 𝕜 T (stoneCechUnit x) =
      T.toBoundedContinuousFunction x := by
  simp [zeroAtInftyStoneCechStarAlgEquiv_def]

/-- Inverse evaluation of `zeroAtInftyStoneCechStarAlgEquiv X 𝕜` converts `F` to the double
centralizer of its Stone–Čech restriction. -/
@[simp, grind =]
theorem zeroAtInftyStoneCechStarAlgEquiv_symm_apply (F : C(StoneCech X, 𝕜)) :
    (zeroAtInftyStoneCechStarAlgEquiv X 𝕜).symm F =
      BoundedContinuousFunction.toDoubleCentralizer
        ((BoundedContinuousFunction.stoneCechStarAlgEquiv X 𝕜).symm F) :=
  rfl

/-- The multiplier-to-Stone–Čech $^*$-isomorphism `zeroAtInftyStoneCechStarAlgEquiv` is
norm-preserving. -/
@[simp, grind =]
theorem norm_zeroAtInftyStoneCechStarAlgEquiv (T : 𝓜(𝕜, C₀(X, 𝕜))) :
    ‖zeroAtInftyStoneCechStarAlgEquiv X 𝕜 T‖ = ‖T‖ := by
  rw [zeroAtInftyStoneCechStarAlgEquiv_def,
    BoundedContinuousFunction.norm_stoneCechStarAlgEquiv,
    norm_toBoundedContinuousFunction]

/-- The inverse Stone–Čech-to-multiplier $^*$-isomorphism
`(zeroAtInftyStoneCechStarAlgEquiv X 𝕜).symm` is norm-preserving. -/
@[grind =]
theorem norm_zeroAtInftyStoneCechStarAlgEquiv_symm (F : C(StoneCech X, 𝕜)) :
    ‖(zeroAtInftyStoneCechStarAlgEquiv X 𝕜).symm F‖ = ‖F‖ := by
  simp

variable (X 𝕜) in
/-- Surjective linear isometry
$\mathcal{M}(\mathbb{K}, C_0(X, \mathbb{K})) \simeq_{\ell i}[\mathbb{K}] C(\beta X, \mathbb{K})$
on a locally compact Hausdorff space $X$. -/
noncomputable def zeroAtInftyStoneCechLinearIsometryEquiv :
    𝓜(𝕜, C₀(X, 𝕜)) ≃ₗᵢ[𝕜] C(StoneCech X, 𝕜) where
  toLinearEquiv := (zeroAtInftyStoneCechStarAlgEquiv X 𝕜).toAlgEquiv.toLinearEquiv
  norm_map' := norm_zeroAtInftyStoneCechStarAlgEquiv

/-- Forward evaluation of `zeroAtInftyStoneCechLinearIsometryEquiv` agrees with
`zeroAtInftyStoneCechStarAlgEquiv`. -/
@[simp, grind =]
theorem zeroAtInftyStoneCechLinearIsometryEquiv_apply (T : 𝓜(𝕜, C₀(X, 𝕜))) :
    zeroAtInftyStoneCechLinearIsometryEquiv X 𝕜 T = zeroAtInftyStoneCechStarAlgEquiv X 𝕜 T :=
  rfl

/-- Inverse evaluation of `zeroAtInftyStoneCechLinearIsometryEquiv` agrees with
`(zeroAtInftyStoneCechStarAlgEquiv X 𝕜).symm`. -/
@[simp, grind =]
theorem zeroAtInftyStoneCechLinearIsometryEquiv_symm_apply (F : C(StoneCech X, 𝕜)) :
    (zeroAtInftyStoneCechLinearIsometryEquiv X 𝕜).symm F =
      (zeroAtInftyStoneCechStarAlgEquiv X 𝕜).symm F :=
  rfl

end StoneCechIso

end DoubleCentralizer

namespace TopologicalSpace

/-- The natural numbers $\mathbb{N}$ equipped with the initial-segment topology, whose open sets
are $\emptyset$, $\mathbb{N}$, and the finite initial segments $\{k \in \mathbb{N} \mid k \le n\}$
for $n \in \mathbb{N}$. -/
structure InitialSegmentNat : Type where
  /-- Underlying natural number. -/
  val : ℕ
  deriving DecidableEq

namespace InitialSegmentNat

/-- Two points of `InitialSegmentNat` are equal if their underlying natural numbers agree. -/
@[ext]
theorem ext {x y : InitialSegmentNat} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  simpa using h

/-- Equivalence between `InitialSegmentNat` and `ℕ`. -/
def equivNat : InitialSegmentNat ≃ ℕ where
  toFun := val
  invFun := mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

/-- Forward application of `InitialSegmentNat.equivNat` returns `x.val`. -/
@[simp, grind =]
theorem equivNat_apply (x : InitialSegmentNat) : equivNat x = x.val :=
  rfl

/-- Inverse application of `InitialSegmentNat.equivNat` wraps `n` as `⟨n⟩`. -/
@[simp, grind =]
theorem equivNat_symm_apply (n : ℕ) : equivNat.symm n = ⟨n⟩ :=
  rfl

/-- Default basepoint `⟨0⟩` of `InitialSegmentNat`. -/
instance instInhabited : Inhabited InitialSegmentNat :=
  ⟨⟨0⟩⟩

/-- `InitialSegmentNat` has distinct points `⟨0⟩` and `⟨1⟩`. -/
instance instNontrivial : Nontrivial InitialSegmentNat :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases h⟩⟩

/-- Initial segment $\{k \mid k \le n\}$ in `InitialSegmentNat`. -/
def initSeg (n : ℕ) : Set InitialSegmentNat :=
  {k | k.val ≤ n}

/-- Membership characterization for initial segments `initSeg n`. -/
@[simp, grind =]
theorem mem_initSeg_iff {k : InitialSegmentNat} {n : ℕ} :
    k ∈ initSeg n ↔ k.val ≤ n :=
  Iff.rfl

private theorem initSeg_inter (m n : ℕ) :
    initSeg m ∩ initSeg n = initSeg (min m n) := by
  ext k
  simp [initSeg]

/-- The initial-segment topology on `InitialSegmentNat`, whose open sets are `∅`, `Set.univ`, and
`initSeg n` for `n : ℕ`. -/
instance instTopologicalSpace : TopologicalSpace InitialSegmentNat where
  IsOpen U := U = ∅ ∨ U = univ ∨ ∃ n : ℕ, U = initSeg n
  isOpen_univ := Or.inr (Or.inl rfl)
  isOpen_inter := by
    rintro U V (rfl | rfl | ⟨m, rfl⟩) (rfl | rfl | ⟨n, rfl⟩)
    · exact Or.inl (empty_inter _)
    · exact Or.inl (empty_inter _)
    · exact Or.inl (empty_inter _)
    · exact Or.inl (inter_empty _)
    · exact Or.inr (Or.inl (univ_inter _))
    · exact Or.inr (Or.inr ⟨n, univ_inter _⟩)
    · exact Or.inl (inter_empty _)
    · exact Or.inr (Or.inr ⟨m, inter_univ _⟩)
    · exact Or.inr (Or.inr ⟨min m n, initSeg_inter m n⟩)
  isOpen_sUnion := by
    intro S hS
    by_cases h_nonempty : ∃ U ∈ S, U.Nonempty
    · by_cases h_univ : univ ∈ S
      · exact Or.inr (Or.inl (eq_univ_of_univ_subset (subset_sUnion_of_mem h_univ)))
      · have h_sub : ∀ U ∈ S, U.Nonempty → ∃ n : ℕ, U = initSeg n := by
          intro U hU hUne
          rcases hS U hU with rfl | rfl | ⟨n, rfl⟩
          · cases hUne.ne_empty rfl
          · exact False.elim (h_univ hU)
          · exact ⟨n, rfl⟩
        let P : Set ℕ := {n | initSeg n ∈ S}
        obtain ⟨U₀, hU₀S, hU₀ne⟩ := h_nonempty
        obtain ⟨n₀, rfl⟩ := h_sub U₀ hU₀S hU₀ne
        by_cases hP_bdd : BddAbove P
        · classical
          let M := Nat.findGreatest (· ∈ P) hP_bdd.choose
          have hM_bound : ∀ m ∈ P, m ≤ hP_bdd.choose := hP_bdd.choose_spec
          have hM_mem : M ∈ P :=
            Nat.findGreatest_spec (hM_bound n₀ hU₀S) hU₀S
          refine Or.inr (Or.inr ⟨M, Subset.antisymm ?_ (subset_sUnion_of_mem hM_mem)⟩)
          rintro k ⟨U, hUS, hkU⟩
          obtain ⟨m, rfl⟩ := h_sub U hUS ⟨k, hkU⟩
          exact hkU.trans (Nat.le_findGreatest (hM_bound m hUS) hUS)
        · refine Or.inr (Or.inl (eq_univ_iff_forall.mpr fun k ↦ ?_))
          rw [not_bddAbove_iff] at hP_bdd
          obtain ⟨m, hmP, hkm⟩ := hP_bdd k.val
          exact subset_sUnion_of_mem hmP hkm.le
    · refine Or.inl (eq_empty_iff_forall_notMem.mpr ?_)
      rintro k ⟨U, hUS, hkU⟩
      exact h_nonempty ⟨U, hUS, ⟨k, hkU⟩⟩

/-- Characterization of open sets in `InitialSegmentNat`. -/
theorem isOpen_iff {U : Set InitialSegmentNat} :
    IsOpen U ↔ U = ∅ ∨ U = univ ∨ ∃ n : ℕ, U = initSeg n :=
  Iff.rfl

private theorem zero_mem_of_isOpen_nonempty {U : Set InitialSegmentNat}
    (hU : IsOpen U) (hne : U.Nonempty) : ⟨0⟩ ∈ U := by
  rcases isOpen_iff.mp hU with rfl | rfl | ⟨n, rfl⟩
  · cases hne.ne_empty rfl
  · trivial
  · simp [initSeg]

private theorem finite_of_isCompact {K : Set InitialSegmentNat} (hK : IsCompact K) :
    K.Finite := by
  have hcov : K ⊆ ⋃ n : ℕ, initSeg n := by
    intro k _
    exact mem_iUnion.mpr ⟨k.val, mem_initSeg_iff.mpr le_rfl⟩
  have hopen : ∀ n : ℕ, IsOpen (initSeg n) := fun n ↦ Or.inr (Or.inr ⟨n, rfl⟩)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun n : ℕ ↦ initSeg n) hopen hcov
  refine (s.finite_toSet.biUnion fun n _ ↦ ?_).subset hs
  refine (finite_le_nat n).preimage ?_
  intro x _ y _ hxy
  exact ext hxy

private theorem continuous_eq_const (f : C(InitialSegmentNat, ℝ)) (x : InitialSegmentNat) :
    f x = f ⟨0⟩ := by
  by_contra hne
  have hopen : IsOpen ({f ⟨0⟩}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
  have hx : x ∈ f ⁻¹' ({f ⟨0⟩}ᶜ) := hne
  have h0 : ⟨0⟩ ∈ f ⁻¹' ({f ⟨0⟩}ᶜ) :=
    zero_mem_of_isOpen_nonempty (hopen.preimage f.continuous) ⟨x, hx⟩
  exact h0 rfl

end InitialSegmentNat

/-- `InitialSegmentNat` is not compact: the open cover by finite initial segments admits no finite
subcover. -/
theorem not_compactSpace_initialSegmentNat : ¬ CompactSpace InitialSegmentNat := by
  intro hcomp
  have hfin : Finite InitialSegmentNat :=
    finite_univ_iff.mp (InitialSegmentNat.finite_of_isCompact isCompact_univ)
  have hinf : Infinite InitialSegmentNat :=
    Infinite.of_surjective InitialSegmentNat.val fun n ↦ ⟨⟨n⟩, rfl⟩
  exact hinf.not_finite hfin

/-- Every continuous real-valued function vanishing at infinity on `InitialSegmentNat` is
identically zero. -/
instance subsingleton_zeroAtInfty_initialSegmentNat :
    Subsingleton C₀(InitialSegmentNat, ℝ) := by
  refine ⟨fun f g ↦ ?_⟩
  have hzero : ∀ h : C₀(InitialSegmentNat, ℝ), ∀ x, h x = 0 := by
    intro h
    have hconst : ∀ x : InitialSegmentNat, h x = h ⟨0⟩ :=
      fun x ↦ InitialSegmentNat.continuous_eq_const h.toContinuousMap x
    have h0 : h ⟨0⟩ = 0 := by
      by_contra hc
      have hpos : 0 < |h ⟨0⟩| := abs_pos.mpr hc
      obtain ⟨K, hK_comp, hK_sub⟩ :=
        mem_cocompact.mp (Metric.tendsto_nhds.mp (zero_at_infty h) |h ⟨0⟩| hpos)
      have hK_fin : (InitialSegmentNat.val '' K).Finite :=
        (InitialSegmentNat.finite_of_isCompact hK_comp).image InitialSegmentNat.val
      obtain ⟨M, hM⟩ := hK_fin.bddAbove
      have hnotMem : (⟨M + 1⟩ : InitialSegmentNat) ∉ K := by
        intro hm
        exact Nat.not_succ_le_self M (hM ⟨⟨M + 1⟩, hm, rfl⟩)
      have hlt : dist (h ⟨M + 1⟩) 0 < |h ⟨0⟩| := hK_sub hnotMem
      rw [Real.dist_0_eq_abs, hconst ⟨M + 1⟩] at hlt
      exact lt_irrefl _ hlt
    intro x
    rw [hconst x, h0]
  ext x
  rw [hzero f x, hzero g x]

/-- The multiplier algebra $\mathcal{M}(\mathbb{R}, C_0(\mathrm{InitialSegmentNat}, \mathbb{R}))$
is trivial. -/
instance subsingleton_doubleCentralizer_initialSegmentNat :
    Subsingleton 𝓜(ℝ, C₀(InitialSegmentNat, ℝ)) :=
  ⟨fun _ _ ↦ DoubleCentralizer.ext_fst_snd (fun _ ↦ Subsingleton.elim _ _)
    (fun _ ↦ Subsingleton.elim _ _)⟩

/-- The constant function $1 \in C_b(\mathrm{InitialSegmentNat}, \mathbb{R})$ is nonzero. -/
theorem one_ne_zero_boundedContinuousFunction_initialSegmentNat :
    (1 : InitialSegmentNat →ᵇ ℝ) ≠ 0 := by
  intro h
  have h0 := congr($h ⟨0⟩)
  norm_num at h0

/-- The constant function $1 \in C_b(\mathrm{InitialSegmentNat}, \mathbb{R})$ has supremum norm
$1$. -/
theorem norm_one_boundedContinuousFunction_initialSegmentNat :
    ‖(1 : InitialSegmentNat →ᵇ ℝ)‖ = 1 :=
  norm_one

/-- Without Hausdorff separation, `BoundedContinuousFunction.toDoubleCentralizer` can fail to be
injective. -/
theorem not_injective_toDoubleCentralizer_initialSegmentNat :
    ¬ Function.Injective
      (BoundedContinuousFunction.toDoubleCentralizer :
        (InitialSegmentNat →ᵇ ℝ) → 𝓜(ℝ, C₀(InitialSegmentNat, ℝ))) := by
  intro hinj
  exact one_ne_zero_boundedContinuousFunction_initialSegmentNat <|
    hinj (Subsingleton.elim _ _)

/-- Without Hausdorff separation, `BoundedContinuousFunction.toDoubleCentralizer` can fail to be
an isometry. -/
theorem not_isometry_toDoubleCentralizer_initialSegmentNat :
    ¬ Isometry
      (BoundedContinuousFunction.toDoubleCentralizer :
        (InitialSegmentNat →ᵇ ℝ) → 𝓜(ℝ, C₀(InitialSegmentNat, ℝ))) := by
  intro hiso
  exact not_injective_toDoubleCentralizer_initialSegmentNat hiso.injective

end TopologicalSpace
