module

public import PaperLib.Analysis.SectorialCalculus.Basic
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
public import TauCeti.LinearAlgebra.LinearPMap.Perturbation
public import TauCeti.LinearAlgebra.LinearPMap.Restrict

import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization
import TauCeti.Topology.Algebra.Module.LinearPMap.Restrict

/-!
# Reflexive Reductions and Antidual Adjoints for Sectorial Operators

Two general reflexive-Banach-space constructions for sectorial operators
$A : D(A) \subseteq X \to X$ of angle $\omega \in [0, \pi)$, built directly on canonical
`Mathlib`/`TauCeti`/`PaperLib` carriers (`LinearPMap`, `ContinuousLinearMap`,
`X →L⋆[ℂ] ℂ`, and `LinearPMap.IsSectorialOfAngle`):

1. **Reduction to dense range on reflexive complex Banach spaces**: given a sectorial operator $A$
   of angle $\omega$ on a reflexive complex Banach space $X$, both the part of $A$ on the closed
   subspace $\overline{\mathrm{ran}\, A}$ (`LinearPMap.rangeClosurePart`) and
   the kernel-projection perturbation $A + P$ (`LinearPMap.IsSectorialOfAngle.kerProjPerturb`,
   where $P = \mathrm{kerProj}$ is the ergodic projection onto $\ker A$ along
   $\overline{\mathrm{ran}\, A}$) are injective, dense-range sectorial operators of the same angle
   $\omega$, with explicit resolvent formulas.
2. **Antidual adjoints and duality of sectoriality**: for a bounded operator $T : X \to X$ and a
   densely defined partial operator $A : D(A) \subseteq X \to X$, the continuous antidual adjoint
   $T^* : (X \to_{L\star} \mathbb{C}) \to (X \to_{L\star} \mathbb{C})$ (`φ ↦ φ ∘ T`) and the
   unbounded antidual adjoint $A^*$ on `X →L⋆[ℂ] ℂ` are constructed without wrapper types, with
   closedness, resolvent duality $R(\bar z, A^*) = R(z, A)^*$, dense domain on reflexive Banach
   spaces, and preservation of sectoriality of angle $\omega$.

## Main declarations

- `LinearPMap.rangeClosurePart`,
  `LinearPMap.rangeClosurePart_def`,
  `LinearPMap.resolvent_rangeClosurePart_apply`,
  `LinearPMap.IsSectorialOfAngle.isSectorialOfAngle_rangeClosurePart`,
  `LinearPMap.IsSectorialOfAngle.ker_rangeClosurePart_eq_bot`,
  `LinearPMap.IsSectorialOfAngle.dense_range_rangeClosurePart`:
  the restriction (part) of a sectorial operator to $\overline{\mathrm{ran}\, A}$ on a reflexive
  complex Banach space, its resolvent, sectoriality of angle $\omega$, injectivity, and dense
  range.
- `LinearPMap.IsSectorialOfAngle.kerProjPerturb`,
  `LinearPMap.IsSectorialOfAngle.kerProjPerturb_def`,
  `LinearPMap.IsSectorialOfAngle.resolvent_kerProjPerturb_apply`,
  `LinearPMap.IsSectorialOfAngle.isSectorialOfAngle_kerProjPerturb`,
  `LinearPMap.IsSectorialOfAngle.ker_kerProjPerturb_eq_bot`,
  `LinearPMap.IsSectorialOfAngle.dense_range_kerProjPerturb`:
  the kernel-projection perturbation $A + P$ on a reflexive complex Banach space, its explicit
  resolvent $R(z, A + P) x = (z - 1)^{-1} P x + R(z, A)(x - P x)$, sectoriality of angle $\omega$,
  injectivity, and dense range.
- `ContinuousLinearMap.antidualAdjoint`,
  `ContinuousLinearMap.antidualAdjoint_def`,
  `ContinuousLinearMap.antidualAdjoint_apply`,
  `ContinuousLinearMap.norm_antidualAdjoint`:
  the continuous antidual adjoint $T^*$ on `X →L⋆[ℂ] ℂ`, its functoriality, and isometry
  $\|T^*\| = \|T\|$.
- `LinearPMap.antidualAdjoint`,
  `LinearPMap.antidualAdjoint_def`,
  `LinearPMap.mem_domain_antidualAdjoint_iff`,
  `LinearPMap.antidualAdjoint_apply_eq`,
  `LinearPMap.isClosed_antidualAdjoint`,
  `LinearPMap.dense_domain_antidualAdjoint`,
  `LinearPMap.conj_mem_resolventSet_antidualAdjoint_iff`,
  `LinearPMap.antidualAdjoint_resolvent_eq`,
  `LinearPMap.IsSectorialOfAngle.antidualAdjoint`,
  `LinearPMap.isSectorialOfAngle_antidualAdjoint_iff`:
  the unbounded antidual adjoint $A^*$ on `X →L⋆[ℂ] ℂ`, its closedness, dense domain on reflexive
  spaces, resolvent duality, and equivalence of sectoriality of angle $\omega$.
- Positive and negative witnesses on `LinearPMap.projFirstPMap`, `LinearPMap.diagOneTwoPMap`, and
  `LinearPMap.negIdPMap`.
-/

public section

open Filter Metric Set Topology

/-! ### Continuous antidual adjoint on `X →L⋆[ℂ] ℂ` -/

namespace ContinuousLinearMap

section AntidualEquiv

/-- Canonical antilinear isometric equivalence between the continuous dual `StrongDual ℂ X` and the
continuous antidual `X →L⋆[ℂ] ℂ`, given by postcomposition with complex conjugation. -/
private noncomputable def strongDualEquivAntidual (X : Type*)
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] :
    StrongDual ℂ X ≃ₗᵢ⋆[ℂ] (X →L⋆[ℂ] ℂ) where
  toFun f := ((starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ).toContinuousLinearEquiv : ℂ →L⋆[ℂ] ℂ).comp f
  invFun φ := ((starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ).toContinuousLinearEquiv : ℂ →L⋆[ℂ] ℂ).comp φ
  left_inv f := by ext x; simp
  right_inv φ := by ext x; simp
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp
  norm_map' f := by
    refine le_antisymm ?_ ?_
    · refine opNorm_le_bound _ (norm_nonneg f) fun x ↦ ?_
      simpa using f.le_opNorm x
    · refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      have hx := (((starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ).toContinuousLinearEquiv :
        ℂ →L⋆[ℂ] ℂ).comp f).le_opNorm x
      simpa using hx

end AntidualEquiv

section AntidualAdjoint

variable {X Y Z : Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℂ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℂ Y]
  [SeminormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- The continuous antidual adjoint $T^* : (Y \to_{L\star} \mathbb{C}) \to (X \to_{L\star}
\mathbb{C})$ of a bounded complex-linear operator $T : X \to_L Y$, defined by
$(T^* \varphi)(x) = \varphi(T x)$. -/
noncomputable def antidualAdjoint (T : X →L[ℂ] Y) : (Y →L⋆[ℂ] ℂ) →L[ℂ] (X →L⋆[ℂ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ φ.comp T
      map_add' := fun φ ψ ↦ by ext x; simp
      map_smul' := fun c φ ↦ by ext x; simp }
    ‖T‖
    fun φ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact (φ.opNorm_comp_le T).trans_eq (mul_comm _ _)

lemma antidualAdjoint_def (T : X →L[ℂ] Y) (φ : Y →L⋆[ℂ] ℂ) :
    T.antidualAdjoint φ = φ.comp T := by
  rfl

@[simp, grind =]
lemma antidualAdjoint_apply (T : X →L[ℂ] Y) (φ : Y →L⋆[ℂ] ℂ) (x : X) :
    T.antidualAdjoint φ x = φ (T x) := by
  rfl

@[simp]
lemma antidualAdjoint_id :
    (ContinuousLinearMap.id ℂ X).antidualAdjoint = ContinuousLinearMap.id ℂ (X →L⋆[ℂ] ℂ) := by
  ext φ x; rfl

@[simp]
lemma antidualAdjoint_zero :
    (0 : X →L[ℂ] Y).antidualAdjoint = 0 := by
  ext φ x; simp

@[simp]
lemma antidualAdjoint_add (S T : X →L[ℂ] Y) :
    (S + T).antidualAdjoint = S.antidualAdjoint + T.antidualAdjoint := by
  ext φ x; simp

@[simp]
lemma antidualAdjoint_sub (S T : X →L[ℂ] Y) :
    (S - T).antidualAdjoint = S.antidualAdjoint - T.antidualAdjoint := by
  ext φ x; simp

@[simp]
lemma antidualAdjoint_neg (T : X →L[ℂ] Y) :
    (-T).antidualAdjoint = -T.antidualAdjoint := by
  ext φ x; simp

/-- The continuous antidual adjoint is conjugate-linear in the scalar:
$(c \cdot T)^* = \bar c \cdot T^*$. -/
@[simp]
lemma antidualAdjoint_smul (c : ℂ) (T : X →L[ℂ] Y) :
    (c • T).antidualAdjoint = (starRingEnd ℂ c) • T.antidualAdjoint := by
  ext φ x; simp

/-- The continuous antidual adjoint reverses composition: $(S \circ T)^* = T^* \circ S^*$. -/
@[simp]
lemma antidualAdjoint_comp (S : Y →L[ℂ] Z) (T : X →L[ℂ] Y) :
    (S.comp T).antidualAdjoint = T.antidualAdjoint.comp S.antidualAdjoint := by
  ext φ x; rfl

/-- The continuous antidual adjoint preserves operator norms: $\|T^*\| = \|T\|$. -/
@[simp]
theorem norm_antidualAdjoint (T : X →L[ℂ] Y) : ‖T.antidualAdjoint‖ = ‖T‖ := by
  have hle : ‖T.antidualAdjoint‖ ≤ ‖T‖ :=
    LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _
  refine le_antisymm hle ?_
  rw [← ContinuousLinearMap.norm_precomp (𝕜 := ℂ) T]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  have h1 : (strongDualEquivAntidual X) (ContinuousLinearMap.precomp ℂ T f) =
      T.antidualAdjoint (strongDualEquivAntidual Y f) := by
    ext x; rfl
  calc ‖ContinuousLinearMap.precomp ℂ T f‖
      = ‖strongDualEquivAntidual X (ContinuousLinearMap.precomp ℂ T f)‖ :=
        ((strongDualEquivAntidual X).norm_map _).symm
    _ = ‖T.antidualAdjoint (strongDualEquivAntidual Y f)‖ := by rw [h1]
    _ ≤ ‖T.antidualAdjoint‖ * ‖strongDualEquivAntidual Y f‖ := T.antidualAdjoint.le_opNorm _
    _ = ‖T.antidualAdjoint‖ * ‖f‖ := by rw [(strongDualEquivAntidual Y).norm_map]

end AntidualAdjoint

end ContinuousLinearMap

/-! ### Sectorial reductions on reflexive complex Banach spaces -/

namespace LinearPMap

section ReflexiveReductions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma norm_div_sub_one_le {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    {z : ℂ} (hz : z ∉ Complex.closedSector θ) :
    ‖z / (z - 1)‖ ≤ (Real.sin θ)⁻¹ := by
  rw [Complex.mem_closedSector_iff, not_or, not_le] at hz
  obtain ⟨hz0, harg⟩ := hz
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have h1le : (1 : ℝ) ≤ (Real.sin θ)⁻¹ := (one_le_inv₀ hsin_pos).mpr (Real.sin_le_one θ)
  rcases le_or_gt z.re 0 with hre | hre
  · have hnorm_le : ‖z‖ ≤ ‖z - 1‖ := by
      have hsq : ‖z‖ ^ 2 ≤ ‖z - 1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        nlinarith
      nlinarith [norm_nonneg z, norm_nonneg (z - 1)]
    rw [norm_div]
    exact ((div_le_one (lt_of_lt_of_le (norm_pos_iff.mpr hz0) hnorm_le)).mpr hnorm_le).trans h1le
  · have harg_lt : |z.arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have hsin_abs : Real.sin |z.arg| = |Real.sin z.arg| := by
      have hpi := abs_le.mp (Complex.abs_arg_le_pi z)
      rcases le_or_gt 0 z.arg with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hpi.2)]
      · have hsn : 0 ≤ Real.sin (-z.arg) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [Real.sin_neg] at hsn
        rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos (by linarith)]
    have hsin_le : Real.sin θ ≤ |Real.sin z.arg| := by
      rw [← hsin_abs]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) harg_lt.le harg.le
    have him_eq : |z.im| = ‖z‖ * |Real.sin z.arg| := by
      simpa only [abs_mul, abs_norm] using (congrArg abs (Complex.norm_mul_sin_arg z)).symm
    have hlb : Real.sin θ * ‖z‖ ≤ ‖z - 1‖ := by
      calc Real.sin θ * ‖z‖
          ≤ |Real.sin z.arg| * ‖z‖ := mul_le_mul_of_nonneg_right hsin_le (norm_nonneg z)
        _ = |(z - 1).im| := by rw [mul_comm, ← him_eq]; simp
        _ ≤ ‖z - 1‖ := Complex.abs_im_le_norm _
    have hpos : 0 < ‖z - 1‖ :=
      lt_of_lt_of_le (mul_pos hsin_pos (norm_pos_iff.mpr hz0)) hlb
    rw [norm_div, div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ hsin_pos]; linarith

private lemma one_mem_closedSector {ω : ℝ} (hω : 0 ≤ ω) : (1 : ℂ) ∈ Complex.closedSector ω := by
  rw [Complex.mem_closedSector_iff]
  right
  simpa only [Complex.arg_one, abs_zero] using hω

/-- Every vector in `A.domain` is mapped by `A` into the closed range
$\overline{\mathrm{ran}\, A}$. -/
private lemma apply_mem_topologicalClosure_range {A : X →ₗ.[ℂ] X} (x : A.domain) :
    A x ∈ (LinearMap.range A.toFun).topologicalClosure :=
  Submodule.le_topologicalClosure _ (LinearMap.mem_range_self A.toFun x)

/-- Every resolvent $R(z, A)$ ($z \in \rho(A)$) leaves $\overline{\mathrm{ran}\, A}$ invariant. -/
theorem resolvent_mapsTo_topologicalClosure_range {A : X →ₗ.[ℂ] X} {z : ℂ}
    (hz : z ∈ A.continuousResolventSet) {x : X}
    (hx : x ∈ (LinearMap.range A.toFun).topologicalClosure) :
    A.resolvent z x ∈ (LinearMap.range A.toFun).topologicalClosure := by
  have hmem : ∀ y ∈ (LinearMap.range A.toFun : Set X),
      A.resolvent z y ∈ ((LinearMap.range A.toFun).topologicalClosure : Set X) := by
    intro y hy
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hy
    rw [toFun_eq_coe, resolvent_apply_comm hz u]
    exact Submodule.le_topologicalClosure _ (LinearMap.mem_range_self A.toFun _)
  have hcl : (LinearMap.range A.toFun : Set X) ⊆
      (A.resolvent z) ⁻¹' ((LinearMap.range A.toFun).topologicalClosure : Set X) := hmem
  have hpre : _root_.closure (LinearMap.range A.toFun : Set X) ⊆
      (A.resolvent z) ⁻¹' ((LinearMap.range A.toFun).topologicalClosure : Set X) :=
    closure_minimal hcl
      ((Submodule.isClosed_topologicalClosure _).preimage (A.resolvent z).continuous)
  exact hpre (by rwa [← Submodule.topologicalClosure_coe])

/-- The restriction (part) of a linear partial operator $A$ to the closed invariant subspace
$Y = \overline{\mathrm{ran}\, A}$. -/
def rangeClosurePart (A : X →ₗ.[ℂ] X) :
    (LinearMap.range A.toFun).topologicalClosure →ₗ.[ℂ]
      (LinearMap.range A.toFun).topologicalClosure :=
  A.restrict fun x _ ↦ Submodule.le_topologicalClosure _ (LinearMap.mem_range_self A.toFun x)

lemma rangeClosurePart_def (A : X →ₗ.[ℂ] X) :
    A.rangeClosurePart =
      A.restrict fun x _ ↦
        Submodule.le_topologicalClosure _ (LinearMap.mem_range_self A.toFun x) := by
  rfl

@[simp, grind =]
lemma mem_domain_rangeClosurePart_iff {A : X →ₗ.[ℂ] X}
    {y : (LinearMap.range A.toFun).topologicalClosure} :
    y ∈ A.rangeClosurePart.domain ↔ (y : X) ∈ A.domain :=
  mem_restrict_domain _

@[simp, grind =]
lemma coe_rangeClosurePart_apply {A : X →ₗ.[ℂ] X} (y : A.rangeClosurePart.domain) :
    ((A.rangeClosurePart y : (LinearMap.range A.toFun).topologicalClosure) : X) =
      A ⟨(y : X), mem_domain_rangeClosurePart_iff.mp y.property⟩ := by
  exact coe_restrict_apply _ y

private lemma isResolventAt_rangeClosurePart {A : X →ₗ.[ℂ] X} {z : ℂ}
    (hz : z ∈ A.continuousResolventSet) :
    IsResolventAt A.rangeClosurePart z
      ((A.resolvent z).restrict fun _ hx ↦ resolvent_mapsTo_topologicalClosure_range hz hx) := by
  refine ⟨fun y ↦ mem_domain_rangeClosurePart_iff.mpr (resolvent_mem_domain hz (y : X)),
    fun y ↦ Subtype.ext ?_, fun y ↦ Subtype.ext ?_⟩
  · simpa only [Submodule.coe_sub, SetLike.val_smul, ContinuousLinearMap.coe_restrict_apply,
      coe_rangeClosurePart_apply] using smul_sub_apply_resolvent hz (y : X)
  · simpa only [ContinuousLinearMap.coe_restrict_apply, Submodule.coe_sub, SetLike.val_smul,
      coe_rangeClosurePart_apply] using
      resolvent_smul_sub_apply hz ⟨(y : X), mem_domain_rangeClosurePart_iff.mp y.property⟩

/-- Every resolvent point $z \in \rho(A)$ lies in the resolvent set of `rangeClosurePart`, and its
resolvent commutes with the subtype inclusion $\overline{\mathrm{ran}\, A} \hookrightarrow X$. -/
theorem mem_resolventSet_rangeClosurePart {A : X →ₗ.[ℂ] X} {z : ℂ}
    (hz : z ∈ A.continuousResolventSet) :
    z ∈ A.rangeClosurePart.continuousResolventSet :=
  (isResolventAt_rangeClosurePart hz).mem_continuousResolventSet

/-- The resolvent of `rangeClosurePart` is the restriction of the resolvent of $A$ to
$\overline{\mathrm{ran}\, A}$. -/
theorem resolvent_rangeClosurePart_apply {A : X →ₗ.[ℂ] X} {z : ℂ}
    (hz : z ∈ A.continuousResolventSet) (y : (LinearMap.range A.toFun).topologicalClosure) :
    ((A.rangeClosurePart.resolvent z y : (LinearMap.range A.toFun).topologicalClosure) : X) =
      A.resolvent z (y : X) := by
  have hEq := resolvent_eq_of_isResolventAt (isResolventAt_rangeClosurePart hz)
  rw [hEq, ContinuousLinearMap.coe_restrict_apply]

namespace IsSectorialOfAngle

variable {A : X →ₗ.[ℂ] X} {ω : ℝ}

/-- The restriction `rangeClosurePart` is injective: $\ker(A|_{\overline{\mathrm{ran}\, A}}) =
\{0\}$. -/
theorem ker_rangeClosurePart_eq_bot (hA : A.IsSectorialOfAngle ω) :
    A.rangeClosurePart.ker = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  obtain ⟨u, rfl, hu⟩ := mem_ker_iff.mp hy
  have hAu : A ⟨((u : (LinearMap.range A.toFun).topologicalClosure) : X),
      mem_domain_rangeClosurePart_iff.mp u.property⟩ = 0 := by
    rw [← coe_rangeClosurePart_apply u, hu, ZeroMemClass.coe_zero]
  have hker : ((u : (LinearMap.range A.toFun).topologicalClosure) : X) ∈ A.ker :=
    mem_ker_iff.mpr ⟨⟨((u : (LinearMap.range A.toFun).topologicalClosure) : X),
      mem_domain_rangeClosurePart_iff.mp u.property⟩, rfl, hAu⟩
  exact Subtype.ext (Submodule.disjoint_def.mp hA.disjoint_ker_closure_range _ hker u.val.property)

/-- The restriction `rangeClosurePart` is a closed, densely defined sectorial operator of angle
$\omega$ on $\overline{\mathrm{ran}\, A}$. -/
theorem isSectorialOfAngle_rangeClosurePart (hA : A.IsSectorialOfAngle ω) :
    A.rangeClosurePart.IsSectorialOfAngle ω := by
  rw [isSectorialOfAngle_iff]
  refine ⟨hA.nonneg, hA.lt_pi, hA.isClosed.restrict _, ?_, ?_, ?_⟩
  · rw [dense_iff_closure_eq]
    refine Set.Subset.antisymm (Set.subset_univ _) fun y _ ↦ ?_
    have hlim : Tendsto
        (fun t : ℝ ↦ -(t : ℂ) • A.rangeClosurePart.resolvent (-(t : ℂ)) y) atTop (𝓝 y) := by
      rw [tendsto_subtype_rng]
      refine (hA.tendsto_neg_mul_resolvent_atTop (y : X)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [SetLike.val_smul,
        resolvent_rangeClosurePart_apply (hA.neg_ofReal_mem_resolventSet ht) y]
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact A.rangeClosurePart.domain.smul_mem (-(t : ℂ))
      (resolvent_mem_domain
        (mem_resolventSet_rangeClosurePart (hA.neg_ofReal_mem_resolventSet ht)) y)
  · intro z hz
    by_contra hnot
    exact (A.rangeClosurePart.mem_spectrum_iff z).mp hz
      (mem_resolventSet_rangeClosurePart (hA.mem_resolventSet hnot))
  · intro θ hωθ hθπ
    obtain ⟨K, hK, hbound⟩ := hA.exists_resolvent_bound hωθ hθπ
    refine ⟨K, hK, fun z hz ↦ ?_⟩
    have hz_res : z ∈ A.continuousResolventSet :=
      hA.mem_resolventSet fun hmem ↦ hz (Complex.closedSector_mono hωθ.le hmem)
    refine ContinuousLinearMap.opNorm_le_bound _ hK.le fun y ↦ ?_
    calc ‖(z • A.rangeClosurePart.resolvent z) y‖
        = ‖((z • A.rangeClosurePart.resolvent z) y : X)‖ := rfl
      _ = ‖(z • A.resolvent z) (y : X)‖ := by
          rw [_root_.smul_apply, SetLike.val_smul, resolvent_rangeClosurePart_apply hz_res y,
            _root_.smul_apply]
      _ ≤ ‖z • A.resolvent z‖ * ‖(y : X)‖ := (z • A.resolvent z).le_opNorm (y : X)
      _ ≤ K * ‖y‖ := mul_le_mul_of_nonneg_right (hbound z hz) (norm_nonneg y)

/-- Every vector in `kerProj`'s image lies in `A.domain`. -/
private lemma kerProj_mem_domain (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) (x : X) :
    hA.kerProj href x ∈ A.domain := by
  obtain ⟨v, hv, _⟩ := mem_ker_iff.mp (hA.kerProj_mem_ker href x)
  exact hv ▸ v.property

private lemma apply_kerProj_eq_zero (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) (x : X) :
    A ⟨hA.kerProj href x, hA.kerProj_mem_domain href x⟩ = 0 := by
  obtain ⟨v, hv, hv0⟩ := mem_ker_iff.mp (hA.kerProj_mem_ker href x)
  have hsub : (⟨hA.kerProj href x, hA.kerProj_mem_domain href x⟩ : A.domain) = v :=
    Subtype.ext hv
  rw [hsub, hv0]

/-- On a reflexive complex Banach space, the restriction `rangeClosurePart` has dense range in
$\overline{\mathrm{ran}\, A}$. -/
theorem dense_range_rangeClosurePart (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    Dense (LinearMap.range A.rangeClosurePart.toFun :
      Set (LinearMap.range A.toFun).topologicalClosure) := by
  let Y := (LinearMap.range A.toFun).topologicalClosure
  rw [dense_iff_closure_eq]
  refine Set.Subset.antisymm (Set.subset_univ _) fun y _ ↦ ?_
  have hYcl : (LinearMap.range A.toFun : Set X) ⊆
      Subtype.val '' (LinearMap.range A.rangeClosurePart.toFun : Set Y) := by
    intro w hw
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hw
    have hPu_dom : hA.kerProj href (u : X) ∈ A.domain := hA.kerProj_mem_domain href (u : X)
    let y₀ : Y := ⟨(u : X) - hA.kerProj href (u : X), hA.sub_kerProj_mem_closure_range href (u : X)⟩
    have hy₀_dom : y₀ ∈ A.rangeClosurePart.domain :=
      mem_domain_rangeClosurePart_iff.mpr (A.domain.sub_mem u.property hPu_dom)
    refine ⟨A.rangeClosurePart ⟨y₀, hy₀_dom⟩, LinearMap.mem_range_self _ _, ?_⟩
    rw [coe_rangeClosurePart_apply]
    have hsub : (⟨(y₀ : X), mem_domain_rangeClosurePart_iff.mp hy₀_dom⟩ : A.domain) =
        u - ⟨hA.kerProj href (u : X), hPu_dom⟩ := Subtype.ext rfl
    rw [hsub, A.map_sub, hA.apply_kerProj_eq_zero href (u : X), sub_zero, toFun_eq_coe]
  have hy_cl : (y : X) ∈ _root_.closure (LinearMap.range A.toFun : Set X) := by
    rw [← Submodule.topologicalClosure_coe]; exact y.property
  have hy_img : (y : X) ∈
      _root_.closure (Subtype.val '' (LinearMap.range A.rangeClosurePart.toFun : Set Y)) :=
    closure_mono hYcl hy_cl
  rw [Metric.mem_closure_iff] at hy_img ⊢
  intro ε hε
  obtain ⟨w, ⟨v, hv, rfl⟩, hdist⟩ := hy_img ε hε
  exact ⟨v, hv, hdist⟩

/-- The kernel-projection perturbation $A + P$ on a reflexive complex Banach space $X$, where
$P = \mathrm{kerProj}$ is the bounded ergodic projection onto $\ker A$ along
$\overline{\mathrm{ran}\, A}$. -/
noncomputable def kerProjPerturb (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) : X →ₗ.[ℂ] X :=
  A.perturb ((hA.kerProj href).toLinearMap.domRestrict A.domain)

lemma kerProjPerturb_def (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    hA.kerProjPerturb href = A.perturb ((hA.kerProj href).toLinearMap.domRestrict A.domain) := by
  rfl

@[simp]
lemma kerProjPerturb_domain (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    (hA.kerProjPerturb href).domain = A.domain :=
  perturb_domain _ _

@[simp, grind =]
lemma kerProjPerturb_apply (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
    (x : (hA.kerProjPerturb href).domain) :
    hA.kerProjPerturb href x =
      A ⟨(x : X), (hA.kerProjPerturb_domain href) ▸ x.property⟩ + hA.kerProj href (x : X) := by
  exact (perturb_apply A ((hA.kerProj href).toLinearMap.domRestrict A.domain) x).trans rfl

/-- For every $z \in \rho(A)$ with $z \neq 1$, the explicit bounded operator
$x \mapsto (z - 1)^{-1} P x + R(z, A)(x - P x)$ is the resolvent of $A + P$ at $z$. -/
private lemma isResolventAt_kerProjPerturb (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
    {z : ℂ} (hz : z ∈ A.continuousResolventSet) (hz1 : z ≠ 1) :
    IsResolventAt (hA.kerProjPerturb href) z
      ((z - 1)⁻¹ • hA.kerProj href +
        (A.resolvent z).comp (ContinuousLinearMap.id ℂ X - hA.kerProj href)) := by
  let P := hA.kerProj href
  let R : X →L[ℂ] X :=
    (z - 1)⁻¹ • P + (A.resolvent z).comp (ContinuousLinearMap.id ℂ X - P)
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hR_memA : ∀ y : X, R y ∈ A.domain := fun y ↦
    A.domain.add_mem (A.domain.smul_mem _ (hA.kerProj_mem_domain href y))
      (resolvent_mem_domain hz (y - P y))
  have hR_mem : ∀ y : X, R y ∈ (hA.kerProjPerturb href).domain := fun y ↦ by
    rw [hA.kerProjPerturb_domain href]; exact hR_memA y
  have hPR : ∀ y : X, P (A.resolvent z (y - P y)) = 0 := fun y ↦
    hA.kerProj_apply_of_mem_closure_range href
      (resolvent_mapsTo_topologicalClosure_range hz (hA.sub_kerProj_mem_closure_range href y))
  refine ⟨hR_mem, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [hA.kerProjPerturb_apply href]
    have hsub : (⟨R y, hR_memA y⟩ : A.domain) =
        (z - 1)⁻¹ • ⟨P y, hA.kerProj_mem_domain href y⟩ +
          ⟨A.resolvent z (y - P y), resolvent_mem_domain hz (y - P y)⟩ := Subtype.ext rfl
    have hAR : A ⟨R y, hR_memA y⟩ = z • A.resolvent z (y - P y) - (y - P y) := by
      rw [hsub, A.map_add, A.map_smul, hA.apply_kerProj_eq_zero href y, smul_zero, zero_add,
        apply_resolvent hz (y - P y)]
    have hPRy : P (R y) = (z - 1)⁻¹ • P y := by
      change P ((z - 1)⁻¹ • P y + A.resolvent z (y - P y)) = (z - 1)⁻¹ • P y
      rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, hA.kerProj_kerProj href y,
        hPR y, add_zero]
    have hcoeff : z • ((z - 1)⁻¹ • P y) - (z - 1)⁻¹ • P y = P y := by
      rw [smul_smul, ← sub_smul]
      have h1 : z * (z - 1)⁻¹ - (z - 1)⁻¹ = 1 := by
        calc z * (z - 1)⁻¹ - (z - 1)⁻¹ = (z - 1) * (z - 1)⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ hz1'
      rw [h1, one_smul]
    have hRy : R y = (z - 1)⁻¹ • P y + A.resolvent z (y - P y) := rfl
    rw [hAR]
    change z • R y - (z • A.resolvent z (y - P y) - (y - P y) + P (R y)) = y
    rw [hPRy, hRy, smul_add]
    calc z • (z - 1)⁻¹ • P y + z • A.resolvent z (y - P y) -
          (z • A.resolvent z (y - P y) - (y - P y) + (z - 1)⁻¹ • P y)
        = (z • (z - 1)⁻¹ • P y - (z - 1)⁻¹ • P y) + (y - P y) := by abel
      _ = P y + (y - P y) := by rw [hcoeff]
      _ = y := add_sub_cancel _ _
  · let xA : A.domain := ⟨(x : X), (hA.kerProjPerturb_domain href) ▸ x.property⟩
    rw [hA.kerProjPerturb_apply href]
    change (z - 1)⁻¹ • P (z • (xA : X) - (A xA + P (xA : X))) +
        A.resolvent z ((z • (xA : X) - (A xA + P (xA : X))) -
          P (z • (xA : X) - (A xA + P (xA : X)))) = (xA : X)
    have hPAx : P (A xA) = 0 :=
      hA.kerProj_apply_of_mem_closure_range href (apply_mem_topologicalClosure_range xA)
    have hPval : P (z • (xA : X) - (A xA + P (xA : X))) = (z - 1) • P (xA : X) := by
      rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_add,
        hPAx, zero_add, hA.kerProj_kerProj href (xA : X), sub_smul, one_smul]
    have hfirst : (z - 1)⁻¹ • P (z • (xA : X) - (A xA + P (xA : X))) = P (xA : X) := by
      rw [hPval, inv_smul_smul₀ hz1']
    have hdiff : (z • (xA : X) - (A xA + P (xA : X))) - P (z • (xA : X) - (A xA + P (xA : X))) =
        z • ((xA : X) - P (xA : X)) -
          A (xA - ⟨P (xA : X), hA.kerProj_mem_domain href (xA : X)⟩) := by
      rw [hPval, A.map_sub, hA.apply_kerProj_eq_zero href (xA : X), sub_zero, sub_smul, one_smul,
        smul_sub]
      abel
    have hsecond :
        A.resolvent z (z • ((xA : X) - P (xA : X)) -
          A (xA - ⟨P (xA : X), hA.kerProj_mem_domain href (xA : X)⟩)) = (xA : X) - P (xA : X) := by
      simpa using resolvent_smul_sub_apply hz
        (xA - ⟨P (xA : X), hA.kerProj_mem_domain href (xA : X)⟩)
    rw [hfirst, hdiff, hsecond, add_sub_cancel]

/-- Every resolvent point $z \in \rho(A)$ with $z \neq 1$ lies in the resolvent set of $A + P$. -/
theorem mem_resolventSet_kerProjPerturb (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
    {z : ℂ} (hz : z ∈ A.continuousResolventSet) (hz1 : z ≠ 1) :
    z ∈ (hA.kerProjPerturb href).continuousResolventSet :=
  (hA.isResolventAt_kerProjPerturb href hz hz1).mem_continuousResolventSet

/-- Explicit resolvent formula for $A + P$ at every $z \in \rho(A) \setminus \{1\}$:
$R(z, A + P) x = (z - 1)^{-1} P x + R(z, A)(x - P x)$. -/
theorem resolvent_kerProjPerturb_apply (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
    {z : ℂ} (hz : z ∈ A.continuousResolventSet) (hz1 : z ≠ 1) (x : X) :
    (hA.kerProjPerturb href).resolvent z x =
      (z - 1)⁻¹ • hA.kerProj href x + A.resolvent z (x - hA.kerProj href x) := by
  have hEq := resolvent_eq_of_isResolventAt (hA.isResolventAt_kerProjPerturb href hz hz1)
  rw [hEq]
  rfl

/-- The kernel-projection perturbation $A + P$ is injective: $\ker(A + P) = \{0\}$. -/
theorem ker_kerProjPerturb_eq_bot (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    (hA.kerProjPerturb href).ker = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  obtain ⟨u, rfl, hu⟩ := mem_ker_iff.mp hx
  let uA : A.domain := ⟨(u : X), (hA.kerProjPerturb_domain href) ▸ u.property⟩
  have hu' : A uA + hA.kerProj href (u : X) = 0 := by
    simpa only [hA.kerProjPerturb_apply href u] using hu
  have hker_mem : hA.kerProj href (u : X) ∈ A.ker := hA.kerProj_mem_ker href (u : X)
  have hran_mem : hA.kerProj href (u : X) ∈ (LinearMap.range A.toFun).topologicalClosure := by
    have heq : hA.kerProj href (u : X) = -A uA := eq_neg_of_add_eq_zero_right hu'
    rw [heq]
    exact (LinearMap.range A.toFun).topologicalClosure.neg_mem
      (apply_mem_topologicalClosure_range uA)
  have hPu0 : hA.kerProj href (u : X) = 0 :=
    Submodule.disjoint_def.mp hA.disjoint_ker_closure_range _ hker_mem hran_mem
  have hAu0 : A uA = 0 := by rwa [hPu0, add_zero] at hu'
  have hu_ker : (u : X) ∈ A.ker := mem_ker_iff.mpr ⟨uA, rfl, hAu0⟩
  have hu_eq := hA.kerProj_apply_of_mem_ker href hu_ker
  exact hu_eq.symm.trans hPu0

/-- On a reflexive complex Banach space, the kernel-projection perturbation $A + P$ is a
sectorial operator of the same angle $\omega$. -/
theorem isSectorialOfAngle_kerProjPerturb (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    (hA.kerProjPerturb href).IsSectorialOfAngle ω := by
  have hneg1_res : -(1 : ℂ) ∈ A.continuousResolventSet := by
    simpa using hA.neg_ofReal_mem_resolventSet zero_lt_one
  have hneg1_ne : (-(1 : ℂ)) ≠ 1 := by norm_num
  have hcl : (hA.kerProjPerturb href).IsClosed :=
    isClosed_of_mem_continuousResolventSet
      (hA.mem_resolventSet_kerProjPerturb href hneg1_res hneg1_ne)
  rw [isSectorialOfAngle_iff]
  refine ⟨hA.nonneg, hA.lt_pi, hcl, by rw [hA.kerProjPerturb_domain href]; exact hA.dense_domain,
    ?_, ?_⟩
  · intro z hz
    by_contra hnot
    have hz1 : z ≠ 1 := fun h ↦ hnot (h ▸ one_mem_closedSector hA.nonneg)
    exact ((hA.kerProjPerturb href).mem_spectrum_iff z).mp hz
      (hA.mem_resolventSet_kerProjPerturb href (hA.mem_resolventSet hnot) hz1)
  · intro θ hωθ hθπ
    have hθ0 : 0 < θ := lt_of_le_of_lt hA.nonneg hωθ
    obtain ⟨K, hK, hbound⟩ := hA.exists_resolvent_bound hωθ hθπ
    let P := hA.kerProj href
    let M : ℝ := (Real.sin θ)⁻¹ * ‖P‖ + K * ‖ContinuousLinearMap.id ℂ X - P‖ + 1
    have hM : 0 < M := by
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
      positivity
    refine ⟨M, hM, fun z hz ↦ ?_⟩
    have hz_not_ω : z ∉ Complex.closedSector ω :=
      fun hmem ↦ hz (Complex.closedSector_mono hωθ.le hmem)
    have hz_res : z ∈ A.continuousResolventSet := hA.mem_resolventSet hz_not_ω
    have hz1 : z ≠ 1 := fun h ↦ hz_not_ω (h ▸ one_mem_closedSector hA.nonneg)
    have hReq := resolvent_eq_of_isResolventAt (hA.isResolventAt_kerProjPerturb href hz_res hz1)
    have hdecomp : z • (hA.kerProjPerturb href).resolvent z =
        (z / (z - 1)) • P +
          (z • A.resolvent z).comp (ContinuousLinearMap.id ℂ X - P) := by
      ext x
      rw [_root_.smul_apply, hReq]
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        smul_add, smul_smul, div_eq_mul_inv]
      rfl
    rw [hdecomp]
    have h1 : ‖(z / (z - 1)) • P‖ ≤ (Real.sin θ)⁻¹ * ‖P‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_div_sub_one_le hθ0 hθπ hz) (norm_nonneg P)
    have h2 : ‖(z • A.resolvent z).comp (ContinuousLinearMap.id ℂ X - P)‖ ≤
        K * ‖ContinuousLinearMap.id ℂ X - P‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hbound z hz) (norm_nonneg _))
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (by dsimp only [M]; linarith))

/-- On a reflexive complex Banach space, the kernel-projection perturbation $A + P$ has dense
range in $X$. -/
theorem dense_range_kerProjPerturb (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    Dense (LinearMap.range (hA.kerProjPerturb href).toFun : Set X) :=
  ((hA.isSectorialOfAngle_kerProjPerturb href).ker_eq_bot_iff_dense_range href).mp
    (hA.ker_kerProjPerturb_eq_bot href)

end IsSectorialOfAngle

end ReflexiveReductions

/-! ### Unbounded antidual adjoint on `X →L⋆[ℂ] ℂ` -/

section AntidualAdjoint

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Auxiliary uniqueness of the antidual adjoint image when `A.domain` is dense. -/
private lemma antidualAdjoint_unique {A : X →ₗ.[ℂ] X} (hAd : Dense (A.domain : Set X))
    {φ ψ₁ ψ₂ : X →L⋆[ℂ] ℂ}
    (h₁ : ∀ x : A.domain, φ (A x) = ψ₁ (x : X))
    (h₂ : ∀ x : A.domain, φ (A x) = ψ₂ (x : X)) : ψ₁ = ψ₂ := by
  have hcl : (A.domain : Set X) ⊆ {x : X | ψ₁ x = ψ₂ x} := fun x hx ↦
    (h₁ ⟨x, hx⟩).symm.trans (h₂ ⟨x, hx⟩)
  have htop : Set.univ ⊆ {x : X | ψ₁ x = ψ₂ x} := by
    rw [← hAd.closure_eq]
    exact closure_minimal hcl (isClosed_eq ψ₁.continuous ψ₂.continuous)
  ext x
  exact htop (Set.mem_univ x)

/-- Domain of the antidual adjoint $A^*$ on `X →L⋆[ℂ] ℂ`: those $\varphi \in X^*$ for which
$x \mapsto \varphi(A x)$ extends from $D(A)$ to a continuous antilinear functional
$\psi \in X^*$. -/
private def antidualAdjointDomain (A : X →ₗ.[ℂ] X) : Submodule ℂ (X →L⋆[ℂ] ℂ) where
  carrier := {φ : X →L⋆[ℂ] ℂ | ∃ ψ : X →L⋆[ℂ] ℂ, ∀ x : A.domain, φ (A x) = ψ (x : X)}
  add_mem' := by
    rintro φ₁ φ₂ ⟨ψ₁, h₁⟩ ⟨ψ₂, h₂⟩
    exact ⟨ψ₁ + ψ₂, fun x ↦ by simp [h₁ x, h₂ x]⟩
  zero_mem' := ⟨0, fun _ ↦ by simp⟩
  smul_mem' := by
    rintro c φ ⟨ψ, h⟩
    exact ⟨c • ψ, fun x ↦ by simp [h x]⟩

/-- The unbounded antidual adjoint $A^*$ of a densely defined complex-linear partial operator
$A : D(A) \subseteq X \to X$, acting on the canonical Mathlib continuous antidual `X →L⋆[ℂ] ℂ`.
A functional $\varphi \in X^*$ lies in $D(A^*)$ iff there exists $\psi \in X^*$ with
$\varphi(A x) = \psi(x)$ for all $x \in D(A)$, in which case $A^* \varphi = \psi$. -/
noncomputable def antidualAdjoint (A : X →ₗ.[ℂ] X) (hAd : Dense (A.domain : Set X)) :
    (X →L⋆[ℂ] ℂ) →ₗ.[ℂ] (X →L⋆[ℂ] ℂ) where
  domain := antidualAdjointDomain A
  toFun :=
    { toFun := fun φ ↦ Classical.choose φ.property
      map_add' := fun φ₁ φ₂ ↦
        antidualAdjoint_unique hAd (Classical.choose_spec (φ₁ + φ₂).property) fun x ↦ by
          change (φ₁ : X →L⋆[ℂ] ℂ) (A x) + (φ₂ : X →L⋆[ℂ] ℂ) (A x) =
            Classical.choose φ₁.property (x : X) + Classical.choose φ₂.property (x : X)
          rw [Classical.choose_spec φ₁.property x, Classical.choose_spec φ₂.property x]
      map_smul' := fun c φ ↦
        antidualAdjoint_unique hAd (Classical.choose_spec (c • φ).property) fun x ↦ by
          change c * (φ : X →L⋆[ℂ] ℂ) (A x) = c * Classical.choose φ.property (x : X)
          rw [Classical.choose_spec φ.property x] }

/-- Membership in the domain of the antidual adjoint $A^*$: $\varphi \in D(A^*)$ iff there exists
$\psi \in X^*$ such that $\varphi(A x) = \psi(x)$ for all $x \in D(A)$. -/
@[simp, grind =]
lemma mem_domain_antidualAdjoint_iff (A : X →ₗ.[ℂ] X) (hAd : Dense (A.domain : Set X))
    (φ : X →L⋆[ℂ] ℂ) :
    φ ∈ (A.antidualAdjoint hAd).domain ↔
      ∃ ψ : X →L⋆[ℂ] ℂ, ∀ x : A.domain, φ (A x) = ψ (x : X) :=
  Iff.rfl

lemma antidualAdjoint_def (A : X →ₗ.[ℂ] X) (hAd : Dense (A.domain : Set X))
    (φ : (A.antidualAdjoint hAd).domain) :
    A.antidualAdjoint hAd φ =
      Classical.choose ((mem_domain_antidualAdjoint_iff A hAd φ).mp φ.property) := by
  rfl

/-- Defining pairing identity of the antidual adjoint: $(A^* \varphi)(x) = \varphi(A x)$ for all
$\varphi \in D(A^*)$ and $x \in D(A)$. -/
@[simp]
lemma antidualAdjoint_apply_domain (A : X →ₗ.[ℂ] X) (hAd : Dense (A.domain : Set X))
    (φ : (A.antidualAdjoint hAd).domain) (x : A.domain) :
    A.antidualAdjoint hAd φ (x : X) = (φ : X →L⋆[ℂ] ℂ) (A x) :=
  (Classical.choose_spec ((mem_domain_antidualAdjoint_iff A hAd φ).mp φ.property) x).symm

/-- Uniqueness characterization of $A^* \varphi$: if $\psi \in X^*$ satisfies
$\varphi(A x) = \psi(x)$ on $D(A)$, then $A^* \varphi = \psi$. -/
theorem antidualAdjoint_apply_eq (A : X →ₗ.[ℂ] X) (hAd : Dense (A.domain : Set X))
    {φ : (A.antidualAdjoint hAd).domain} {ψ : X →L⋆[ℂ] ℂ}
    (h : ∀ x : A.domain, (φ : X →L⋆[ℂ] ℂ) (A x) = ψ (x : X)) :
    A.antidualAdjoint hAd φ = ψ :=
  antidualAdjoint_unique hAd
    (Classical.choose_spec ((mem_domain_antidualAdjoint_iff A hAd φ).mp φ.property)) h

/-- Graph characterization of the antidual adjoint: $(\varphi, \psi) \in \mathrm{graph}(A^*)$ iff
$\varphi(A x) = \psi(x)$ for all $x \in D(A)$. -/
theorem mem_graph_antidualAdjoint_iff (A : X →ₗ.[ℂ] X) (hAd : Dense (A.domain : Set X))
    (p : (X →L⋆[ℂ] ℂ) × (X →L⋆[ℂ] ℂ)) :
    p ∈ (A.antidualAdjoint hAd).graph ↔ ∀ x : A.domain, p.1 (A x) = p.2 (x : X) := by
  rw [mem_graph_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨φ, h1, h2⟩ x
    rw [← h1, ← h2, antidualAdjoint_apply_domain]
  · refine ⟨⟨p.1, ⟨p.2, h⟩⟩, rfl, antidualAdjoint_apply_eq A hAd h⟩

private lemma continuous_eval_antidual (x : X) :
    Continuous (fun φ : X →L⋆[ℂ] ℂ ↦ φ x) := by
  refine continuous_iff_continuousAt.mpr fun φ₀ ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / (‖x‖ + 1), by positivity, fun φ hφ ↦ ?_⟩
  rw [dist_eq_norm] at hφ ⊢
  have h1 : ‖φ x - φ₀ x‖ ≤ ‖φ - φ₀‖ * ‖x‖ := by
    simpa only [_root_.sub_apply] using (φ - φ₀).le_opNorm x
  have h2 : ‖φ - φ₀‖ * ‖x‖ ≤ ‖φ - φ₀‖ * (‖x‖ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  have h3 : ‖φ - φ₀‖ * (‖x‖ + 1) < ε := by
    have hpos : (0 : ℝ) < ‖x‖ + 1 := by positivity
    exact (lt_div_iff₀ hpos).mp hφ
  exact h1.trans_lt (h2.trans_lt h3)

/-- The antidual adjoint $A^*$ of any densely defined operator $A$ is closed. -/
theorem isClosed_antidualAdjoint (A : X →ₗ.[ℂ] X) (hAd : Dense (A.domain : Set X)) :
    (A.antidualAdjoint hAd).IsClosed := by
  have hgraph : ((A.antidualAdjoint hAd).graph : Set ((X →L⋆[ℂ] ℂ) × (X →L⋆[ℂ] ℂ))) =
      ⋂ x : A.domain, {p : (X →L⋆[ℂ] ℂ) × (X →L⋆[ℂ] ℂ) | p.1 (A x) = p.2 (x : X)} := by
    ext p
    simp only [SetLike.mem_coe, mem_graph_antidualAdjoint_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [LinearPMap.IsClosed, hgraph]
  refine isClosed_iInter fun x ↦ isClosed_eq ?_ ?_
  · exact (continuous_eval_antidual (A x)).comp continuous_fst
  · exact (continuous_eval_antidual (x : X)).comp continuous_snd

/-- Forward resolvent duality for the antidual adjoint: if $R$ is the resolvent of $A$ at $z$,
then $R^*$ is the resolvent of $A^*$ at $\bar z$. -/
theorem isResolventAt_antidualAdjoint_of_isResolventAt {A : X →ₗ.[ℂ] X}
    (hAd : Dense (A.domain : Set X)) {z : ℂ} {R : X →L[ℂ] X} (hR : IsResolventAt A z R) :
    IsResolventAt (A.antidualAdjoint hAd) (starRingEnd ℂ z) R.antidualAdjoint := by
  rw [isResolventAt_iff_forall_mem_graph]
  refine ⟨fun φ ↦ ?_, fun p hp ↦ ?_⟩
  · rw [mem_graph_antidualAdjoint_iff]
    intro x
    have hleft := hR.apply_smul_sub x
    have hmap : φ (R (z • (x : X) - A x)) = φ (x : X) := congrArg φ hleft
    rw [R.map_sub, R.map_smul, φ.map_sub, φ.map_smulₛₗ] at hmap
    simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.antidualAdjoint_apply,
      smul_eq_mul]
    linear_combination -hmap
  · rw [mem_graph_antidualAdjoint_iff] at hp
    ext x
    simp only [ContinuousLinearMap.antidualAdjoint_apply, _root_.sub_apply, _root_.smul_apply,
      smul_eq_mul]
    have hright : p.1 (z • R x - A ⟨R x, hR.mem_domain x⟩) = p.1 x :=
      congrArg p.1 (hR.smul_sub_apply x)
    rw [p.1.map_sub, p.1.map_smulₛₗ] at hright
    have hpx := hp ⟨R x, hR.mem_domain x⟩
    linear_combination hright + hpx

/-- For a densely defined operator $A$ and $z \in \rho(A)$, the conjugate $\bar z$ lies in
$\rho(A^*)$. -/
theorem conj_mem_resolventSet_antidualAdjoint {A : X →ₗ.[ℂ] X} (hAd : Dense (A.domain : Set X))
    {z : ℂ} (hz : z ∈ A.continuousResolventSet) :
    starRingEnd ℂ z ∈ (A.antidualAdjoint hAd).continuousResolventSet :=
  (isResolventAt_antidualAdjoint_of_isResolventAt hAd
    (isResolventAt_resolvent hz)).mem_continuousResolventSet

/-- For a densely defined operator $A$ and $z \in \rho(A)$, the resolvent of the antidual adjoint
satisfies $R(\bar z, A^*) = R(z, A)^*$. -/
theorem antidualAdjoint_resolvent_eq {A : X →ₗ.[ℂ] X} (hAd : Dense (A.domain : Set X))
    {z : ℂ} (hz : z ∈ A.continuousResolventSet) :
    (A.antidualAdjoint hAd).resolvent (starRingEnd ℂ z) = (A.resolvent z).antidualAdjoint :=
  resolvent_eq_of_isResolventAt
    (isResolventAt_antidualAdjoint_of_isResolventAt hAd (isResolventAt_resolvent hz))

/-- Helper: every continuous linear functional on `X →L⋆[ℂ] ℂ` is represented by evaluation at a
vector $x \in X$ when $X$ is reflexive. -/
private lemma exists_eval_eq_of_reflexive
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
    (Φ : StrongDual ℂ (X →L⋆[ℂ] ℂ)) :
    ∃ x : X, ∀ φ : X →L⋆[ℂ] ℂ, Φ φ = φ x := by
  let e : StrongDual ℂ X ≃ₗᵢ⋆[ℂ] (X →L⋆[ℂ] ℂ) :=
    ContinuousLinearMap.strongDualEquivAntidual X
  let Ψ : StrongDual ℂ (StrongDual ℂ X) :=
    (((starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ).toContinuousLinearEquiv : ℂ →L⋆[ℂ] ℂ).comp Φ).comp
      (e.toContinuousLinearEquiv : StrongDual ℂ X →L⋆[ℂ] (X →L⋆[ℂ] ℂ))
  obtain ⟨x, hx⟩ := href Ψ
  refine ⟨x, fun φ ↦ ?_⟩
  have h1 := congrArg (fun F : StrongDual ℂ (StrongDual ℂ X) ↦ F (e.symm φ)) hx
  change (e.symm φ) x = starRingEnd ℂ (Φ (e (e.symm φ))) at h1
  rw [LinearIsometryEquiv.apply_symm_apply] at h1
  have h2 : (e.symm φ) x = starRingEnd ℂ (φ x) := rfl
  have h3 := congrArg (starRingEnd ℂ) h1
  rw [h2, starRingEnd_self_apply, starRingEnd_self_apply] at h3
  exact h3.symm

/-- Helper: given a functional `F : StrongDual ℂ (X × X)` vanishing on `A.graph`, its second
coordinate conjugated lies in `D(A*)` with image equal to the negative conjugated first
coordinate. -/
private lemma mem_domain_antidualAdjoint_of_vanish_graph {A : X →ₗ.[ℂ] X}
    {F : StrongDual ℂ (X × X)} (hFg : ∀ p ∈ A.graph, F p = 0) :
    let e := ContinuousLinearMap.strongDualEquivAntidual X
    let φ : X →L⋆[ℂ] ℂ := e (F.comp (ContinuousLinearMap.inr ℂ X X))
    let ψ : X →L⋆[ℂ] ℂ := -(e (F.comp (ContinuousLinearMap.inl ℂ X X)))
    ∀ u : A.domain, φ (A u) = ψ (u : X) := by
  intro e φ ψ u
  have h0 : F ((u : X), A u) = 0 := hFg _ (A.mem_graph u)
  have hsplit : F ((u : X), A u) =
      F.comp (ContinuousLinearMap.inl ℂ X X) (u : X) +
        F.comp (ContinuousLinearMap.inr ℂ X X) (A u) := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply]
    rw [← F.map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hneg : F.comp (ContinuousLinearMap.inr ℂ X X) (A u) =
      -(F.comp (ContinuousLinearMap.inl ℂ X X) (u : X)) :=
    eq_neg_of_add_eq_zero_right (hsplit.symm.trans h0)
  have hconj := congrArg (starRingEnd ℂ) hneg
  rw [_root_.map_neg] at hconj
  exact hconj

/-- **Dense domain of the antidual adjoint on reflexive spaces**: if $X$ is a reflexive complex
Banach space and $A : D(A) \subseteq X \to X$ is closed and densely defined, then $D(A^*)$ is
dense in `X →L⋆[ℂ] ℂ`. -/
theorem dense_domain_antidualAdjoint {A : X →ₗ.[ℂ] X}
    (hAd : Dense (A.domain : Set X)) (hAc : A.IsClosed)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    Dense ((A.antidualAdjoint hAd).domain : Set (X →L⋆[ℂ] ℂ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro φ₀ _
  by_contra hnot
  obtain ⟨Φ, hΦ0, hΦ1⟩ := Submodule.exists_dual_forall_mem_eq_zero_eq_one (𝕜 := ℂ)
    (Submodule.isClosed_topologicalClosure (A.antidualAdjoint hAd).domain) hnot
  obtain ⟨x, hx⟩ := exists_eval_eq_of_reflexive href Φ
  -- Show `(0, x) ∈ A.graph` by separating `(0, x)` from `A.graph` if it were outside.
  have h0x_graph : ((0 : X), x) ∈ A.graph := by
    by_contra hnot_g
    obtain ⟨F, hFg, hFx⟩ := Submodule.exists_dual_forall_mem_eq_zero_eq_one (𝕜 := ℂ) hAc hnot_g
    let e := ContinuousLinearMap.strongDualEquivAntidual X
    let φ : X →L⋆[ℂ] ℂ := e (F.comp (ContinuousLinearMap.inr ℂ X X))
    let ψ : X →L⋆[ℂ] ℂ := -(e (F.comp (ContinuousLinearMap.inl ℂ X X)))
    have hφ_mem : φ ∈ (A.antidualAdjoint hAd).domain :=
      (mem_domain_antidualAdjoint_iff A hAd φ).mpr
        ⟨ψ, mem_domain_antidualAdjoint_of_vanish_graph hFg⟩
    have hΦφ : Φ φ = 0 := hΦ0 φ (Submodule.le_topologicalClosure _ hφ_mem)
    rw [hx φ] at hΦφ
    have hφx : φ x = starRingEnd ℂ (F (0, x)) := rfl
    rw [hφx, hFx, map_one] at hΦφ
    exact one_ne_zero hΦφ
  obtain ⟨u, hu0, hu_eq⟩ := A.mem_graph_iff.mp h0x_graph
  have hu_zero : u = 0 := Subtype.ext hu0
  have hx_zero : x = 0 := by
    have h1 : A u = x := hu_eq
    rw [← h1, hu_zero, A.map_zero]
  have h01 : Φ φ₀ = 0 := by rw [hx φ₀, hx_zero, φ₀.map_zero]
  exact one_ne_zero (hΦ1.symm.trans h01)

/-- Reverse resolvent duality for the antidual adjoint on a reflexive complex Banach space:
if $A$ is closed and densely defined, then $\bar z \in \rho(A^*) \iff z \in \rho(A)$. -/
theorem conj_mem_resolventSet_antidualAdjoint_iff {A : X →ₗ.[ℂ] X}
    (hAd : Dense (A.domain : Set X)) (hAc : A.IsClosed)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) {z : ℂ} :
    starRingEnd ℂ z ∈ (A.antidualAdjoint hAd).continuousResolventSet ↔
      z ∈ A.continuousResolventSet := by
  refine ⟨fun hres ↦ ?_, conj_mem_resolventSet_antidualAdjoint hAd⟩
  let _ : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual href
  set S : (X →L⋆[ℂ] ℂ) →L[ℂ] (X →L⋆[ℂ] ℂ) := (A.antidualAdjoint hAd).resolvent (starRingEnd ℂ z)
  have hS : IsResolventAt (A.antidualAdjoint hAd) (starRingEnd ℂ z) S :=
    isResolventAt_resolvent hres
  let e : StrongDual ℂ X ≃ₗᵢ⋆[ℂ] (X →L⋆[ℂ] ℂ) :=
    ContinuousLinearMap.strongDualEquivAntidual X
  -- Transport `S` to `StrongDual ℂ X →L[ℂ] StrongDual ℂ X` and dualize back to `X` via reflexivity.
  let S' : StrongDual ℂ X →L[ℂ] StrongDual ℂ X :=
    ((e.symm.toContinuousLinearEquiv : (X →L⋆[ℂ] ℂ) →L⋆[ℂ] StrongDual ℂ X).comp S).comp
      (e.toContinuousLinearEquiv : StrongDual ℂ X →L⋆[ℂ] (X →L⋆[ℂ] ℂ))
  have hS'_apply : ∀ (f : StrongDual ℂ X) (x : X),
      S' f x = starRingEnd ℂ (S (e f) x) := fun _ _ ↦ rfl
  let J : X ≃L[ℂ] StrongDual ℂ (StrongDual ℂ X) :=
    ContinuousLinearEquiv.ofBijective (NormedSpace.inclusionInDoubleDual ℂ X)
      (LinearMap.ker_eq_bot_of_injective
        (NormedSpace.inclusionInDoubleDualLi ℂ (E := X)).injective)
      (LinearMap.range_eq_top.mpr href)
  let R : X →L[ℂ] X :=
    (J.symm : StrongDual ℂ (StrongDual ℂ X) →L[ℂ] X).comp
      ((ContinuousLinearMap.precomp ℂ S').comp (NormedSpace.inclusionInDoubleDual ℂ X))
  have hR_pair : ∀ (φ : X →L⋆[ℂ] ℂ) (x : X), φ (R x) = S φ x := fun φ x ↦ by
    have hJ : NormedSpace.inclusionInDoubleDual ℂ X (R x) =
        (NormedSpace.inclusionInDoubleDual ℂ X x).comp S' :=
      J.apply_symm_apply
        ((ContinuousLinearMap.precomp ℂ S') (NormedSpace.inclusionInDoubleDual ℂ X x))
    have heval := congrArg (fun F : StrongDual ℂ (StrongDual ℂ X) ↦ F (e.symm φ)) hJ
    change (e.symm φ) (R x) = (S' (e.symm φ)) x at heval
    have hlhs : (e.symm φ) (R x) = starRingEnd ℂ (φ (R x)) := rfl
    have hrhs : (S' (e.symm φ)) x = starRingEnd ℂ (S φ x) := by
      rw [hS'_apply, LinearIsometryEquiv.apply_symm_apply]
    have hconj := congrArg (starRingEnd ℂ) (hlhs.symm.trans (heval.trans hrhs))
    simpa only [starRingEnd_self_apply] using hconj
  -- Verify `IsResolventAt A z R` using the graph characterization.
  rw [mem_continuousResolventSet_iff]
  refine ⟨R, (isResolventAt_iff_forall_mem_graph).mpr ⟨fun y ↦ ?_, fun p hp ↦ ?_⟩⟩
  · -- Show `(R y, z • R y - y) ∈ A.graph` by Hahn–Banach separation.
    by_contra hnot
    obtain ⟨F, hFg, hFy⟩ := Submodule.exists_dual_forall_mem_eq_zero_eq_one (𝕜 := ℂ) hAc hnot
    let φ : X →L⋆[ℂ] ℂ := e (F.comp (ContinuousLinearMap.inr ℂ X X))
    let ψ : X →L⋆[ℂ] ℂ := -(e (F.comp (ContinuousLinearMap.inl ℂ X X)))
    have hpair := mem_domain_antidualAdjoint_of_vanish_graph hFg
    have hφ_mem : φ ∈ (A.antidualAdjoint hAd).domain :=
      (mem_domain_antidualAdjoint_iff A hAd φ).mpr ⟨ψ, hpair⟩
    have hAφ : A.antidualAdjoint hAd ⟨φ, hφ_mem⟩ = ψ :=
      antidualAdjoint_apply_eq A hAd hpair
    have hleft := hS.apply_smul_sub ⟨φ, hφ_mem⟩
    rw [hAφ] at hleft
    have heval := congrArg (fun ξ : X →L⋆[ℂ] ℂ ↦ ξ y) hleft
    rw [← hR_pair (starRingEnd ℂ z • φ - ψ) y] at heval
    have hFsplit : F (R y, z • R y - y) =
        F.comp (ContinuousLinearMap.inl ℂ X X) (R y) +
          F.comp (ContinuousLinearMap.inr ℂ X X) (z • R y - y) := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply]
      rw [← F.map_add, Prod.mk_add_mk, add_zero, zero_add]
    have hconjF : starRingEnd ℂ (F (R y, z • R y - y)) =
        (starRingEnd ℂ z • φ - ψ) (R y) - φ y := by
      rw [hFsplit, _root_.map_add, ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul,
        smul_eq_mul, _root_.map_sub, _root_.map_mul]
      simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul,
        show ψ (R y) = -starRingEnd ℂ (F.comp (ContinuousLinearMap.inl ℂ X X) (R y)) from rfl,
        show φ (R y) = starRingEnd ℂ (F.comp (ContinuousLinearMap.inr ℂ X X) (R y)) from rfl,
        show φ y = starRingEnd ℂ (F.comp (ContinuousLinearMap.inr ℂ X X) y) from rfl]
      ring
    rw [hFy, map_one, heval, sub_self] at hconjF
    exact one_ne_zero hconjF
  · -- Show `R (z • p.1 - p.2) = p.1` for `p ∈ A.graph` by separating dual functionals.
    obtain ⟨u, hu1, hu2⟩ := A.mem_graph_iff.mp hp
    rw [← hu1, ← hu2]
    by_contra hne
    obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℂ) hne
    let φ : X →L⋆[ℂ] ℂ := e f
    have hpair : φ (R (z • (u : X) - A u)) = φ (u : X) := by
      rw [hR_pair φ (z • (u : X) - A u), (S φ).map_sub, (S φ).map_smulₛₗ]
      have hSright := congrArg (fun ξ : X →L⋆[ℂ] ℂ ↦ ξ (u : X)) (hS.smul_sub_apply φ)
      simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul,
        antidualAdjoint_apply_domain] at hSright
      exact hSright
    have hfeq : f (R (z • (u : X) - A u)) = f (u : X) := by
      have h := congrArg (starRingEnd ℂ) hpair
      have h1 : starRingEnd ℂ (φ (R (z • (u : X) - A u))) = f (R (z • (u : X) - A u)) :=
        starRingEnd_self_apply _
      have h2 : starRingEnd ℂ (φ (u : X)) = f (u : X) :=
        starRingEnd_self_apply _
      exact h1.symm.trans (h.trans h2)
    exact hf hfeq

namespace IsSectorialOfAngle

variable {A : X →ₗ.[ℂ] X} {ω : ℝ}

/-- **Antidual sectoriality**: if $X$ is a reflexive complex Banach space and $A$ is sectorial of
angle $\omega \in [0, \pi)$, then its antidual adjoint $A^*$ on `X →L⋆[ℂ] ℂ` is also sectorial
of angle $\omega$. -/
theorem antidualAdjoint (hA : A.IsSectorialOfAngle ω)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) :
    (A.antidualAdjoint hA.dense_domain).IsSectorialOfAngle ω := by
  rw [isSectorialOfAngle_iff]
  refine ⟨hA.nonneg, hA.lt_pi, isClosed_antidualAdjoint A hA.dense_domain,
    dense_domain_antidualAdjoint hA.dense_domain hA.isClosed href, ?_, ?_⟩
  · intro z hz
    rw [mem_spectrum_iff] at hz
    have hconj : starRingEnd ℂ z ∈ A.spectrum := by
      rw [mem_spectrum_iff]
      intro hres
      have hres' := conj_mem_resolventSet_antidualAdjoint hA.dense_domain hres
      rw [starRingEnd_self_apply] at hres'
      exact hz hres'
    exact Complex.conj_mem_closedSector_iff.mp (hA.spectrum_subset hconj)
  · intro θ hωθ hθπ
    obtain ⟨K, hK, hbound⟩ := hA.exists_resolvent_bound hωθ hθπ
    refine ⟨K, hK, fun z hz ↦ ?_⟩
    set w : ℂ := starRingEnd ℂ z
    have hw_not : w ∉ Complex.closedSector θ := by
      rwa [Complex.conj_mem_closedSector_iff]
    have hw_res : w ∈ A.continuousResolventSet :=
      hA.mem_resolventSet fun hmem ↦ hw_not (Complex.closedSector_mono hωθ.le hmem)
    have hres_eq : (A.antidualAdjoint hA.dense_domain).resolvent z =
        (A.resolvent w).antidualAdjoint := by
      simpa only [w, starRingEnd_self_apply] using
        antidualAdjoint_resolvent_eq hA.dense_domain hw_res
    have hsmul : z • (A.antidualAdjoint hA.dense_domain).resolvent z =
        (w • A.resolvent w).antidualAdjoint := by
      rw [hres_eq, ContinuousLinearMap.antidualAdjoint_smul, starRingEnd_self_apply]
    rw [hsmul, ContinuousLinearMap.norm_antidualAdjoint]
    exact hbound w hw_not

end IsSectorialOfAngle

/-- **Antidual sectoriality equivalence**: on a reflexive complex Banach space $X$, a closed,
densely defined operator $A$ is sectorial of angle $\omega$ if and only if its antidual adjoint
$A^*$ on `X →L⋆[ℂ] ℂ` is sectorial of angle $\omega$. -/
theorem isSectorialOfAngle_antidualAdjoint_iff {A : X →ₗ.[ℂ] X}
    (hAd : Dense (A.domain : Set X)) (hAc : A.IsClosed)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) (ω : ℝ) :
    (A.antidualAdjoint hAd).IsSectorialOfAngle ω ↔ A.IsSectorialOfAngle ω := by
  refine ⟨fun hAdj ↦ ?_, fun hA ↦ hA.antidualAdjoint href⟩
  rw [isSectorialOfAngle_iff]
  refine ⟨hAdj.nonneg, hAdj.lt_pi, hAc, hAd, ?_, ?_⟩
  · intro z hz
    rw [mem_spectrum_iff] at hz
    have hconj : starRingEnd ℂ z ∈ (A.antidualAdjoint hAd).spectrum := by
      rw [mem_spectrum_iff]
      intro hres
      exact hz ((conj_mem_resolventSet_antidualAdjoint_iff hAd hAc href).mp hres)
    exact Complex.conj_mem_closedSector_iff.mp (hAdj.spectrum_subset hconj)
  · intro θ hωθ hθπ
    obtain ⟨K, hK, hbound⟩ := hAdj.exists_resolvent_bound hωθ hθπ
    refine ⟨K, hK, fun z hz ↦ ?_⟩
    set w : ℂ := starRingEnd ℂ z
    have hw_not : w ∉ Complex.closedSector θ := by
      rwa [Complex.conj_mem_closedSector_iff]
    have hw_res : w ∈ (A.antidualAdjoint hAd).continuousResolventSet :=
      hAdj.mem_resolventSet fun hmem ↦ hw_not (Complex.closedSector_mono hωθ.le hmem)
    have hz_res : z ∈ A.continuousResolventSet :=
      (conj_mem_resolventSet_antidualAdjoint_iff hAd hAc href).mp hw_res
    have hres_eq : (A.antidualAdjoint hAd).resolvent w = (A.resolvent z).antidualAdjoint :=
      antidualAdjoint_resolvent_eq hAd hz_res
    have hsmul : w • (A.antidualAdjoint hAd).resolvent w =
        (z • A.resolvent z).antidualAdjoint := by
      rw [hres_eq, ContinuousLinearMap.antidualAdjoint_smul]
    rw [← ContinuousLinearMap.norm_antidualAdjoint (z • A.resolvent z), ← hsmul]
    exact hbound w hw_not

end AntidualAdjoint

/-! ### Non-vacuity positive and negative witnesses -/

section Witnesses

/-- Positive witness for `rangeClosurePart` on the non-injective sectorial operator
`projFirstPMap` on $\mathbb{C}^2$: its restriction to $\overline{\mathrm{ran}\, A}$ is sectorial
of angle $0$, injective, and has dense range. -/
theorem witness_rangeClosurePart_projFirstPMap :
    projFirstPMap.ker ≠ ⊥ ∧
      projFirstPMap.rangeClosurePart.IsSectorialOfAngle 0 ∧
      projFirstPMap.rangeClosurePart.ker = ⊥ ∧
      Dense (LinearMap.range projFirstPMap.rangeClosurePart.toFun :
        Set (LinearMap.range projFirstPMap.toFun).topologicalClosure) :=
  ⟨ker_projFirstPMap_ne_bot,
    isSectorialOfAngle_projFirstPMap.isSectorialOfAngle_rangeClosurePart,
    isSectorialOfAngle_projFirstPMap.ker_rangeClosurePart_eq_bot,
    isSectorialOfAngle_projFirstPMap.dense_range_rangeClosurePart
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional⟩

/-- Positive witness for `kerProjPerturb` on the non-injective sectorial operator
`projFirstPMap` on $\mathbb{C}^2$: $A + P$ is sectorial of angle $0$, injective, and has dense
range. -/
theorem witness_kerProjPerturb_projFirstPMap :
    let hA := isSectorialOfAngle_projFirstPMap
    let href : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℂ (EuclideanSpace ℂ (Fin 2))) :=
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
    projFirstPMap.ker ≠ ⊥ ∧
      (hA.kerProjPerturb href).IsSectorialOfAngle 0 ∧
      (hA.kerProjPerturb href).ker = ⊥ ∧
      Dense (LinearMap.range (hA.kerProjPerturb href).toFun : Set (EuclideanSpace ℂ (Fin 2))) :=
  ⟨ker_projFirstPMap_ne_bot,
    isSectorialOfAngle_projFirstPMap.isSectorialOfAngle_kerProjPerturb
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional,
    isSectorialOfAngle_projFirstPMap.ker_kerProjPerturb_eq_bot
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional,
    isSectorialOfAngle_projFirstPMap.dense_range_kerProjPerturb
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional⟩

/-- Positive witness for `antidualAdjoint`: the antidual adjoint of `diagOneTwoPMap` on
$\mathbb{C}^2$ is sectorial of angle $0$. -/
theorem isSectorialOfAngle_antidualAdjoint_diagOneTwoPMap :
    (diagOneTwoPMap.antidualAdjoint
      isSectorialOfAngle_diagOneTwoPMap.dense_domain).IsSectorialOfAngle 0 :=
  isSectorialOfAngle_diagOneTwoPMap.antidualAdjoint
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional

/-- Negative non-tautology witness: on any nontrivial complex normed space `X`, the antidual
adjoint of `(-LinearMap.id : X →ₗ[ℂ] X).toPMap ⊤` is not sectorial of any angle. -/
theorem not_isSectorialOfAngle_antidualAdjoint_negId
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X] (ω : ℝ) :
    ¬ (((-LinearMap.id : X →ₗ[ℂ] X).toPMap ⊤).antidualAdjoint
      (by
        simpa only [LinearMap.toPMap_domain, Submodule.top_coe] using
          (dense_univ : Dense (Set.univ : Set X)))).IsSectorialOfAngle ω := by
  set B : X →ₗ.[ℂ] X := (-LinearMap.id : X →ₗ[ℂ] X).toPMap ⊤
  have hBd : Dense (B.domain : Set X) := by
    simpa only [B, LinearMap.toPMap_domain, Submodule.top_coe] using
      (dense_univ : Dense (Set.univ : Set X))
  intro hAdj
  have hres : -(1 : ℂ) ∈ (B.antidualAdjoint hBd).continuousResolventSet := by
    simpa using hAdj.neg_ofReal_mem_resolventSet zero_lt_one
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℂ) hx
  let φ : X →L⋆[ℂ] ℂ :=
    ((starₗᵢ ℂ : ℂ ≃ₗᵢ⋆[ℂ] ℂ).toContinuousLinearEquiv : ℂ →L⋆[ℂ] ℂ).comp f
  have hBapply : ∀ u : B.domain, φ (B u) = (-φ) (u : X) := fun u ↦ by
    change φ (-(u : X)) = -φ (u : X)
    exact φ.map_neg (u : X)
  have hφ_dom : φ ∈ (B.antidualAdjoint hBd).domain :=
    (mem_domain_antidualAdjoint_iff B hBd φ).mpr ⟨-φ, hBapply⟩
  have hφ_eig : B.antidualAdjoint hBd ⟨φ, hφ_dom⟩ = (-(1 : ℂ)) • φ := by
    rw [neg_one_smul]
    exact antidualAdjoint_apply_eq B hBd hBapply
  have hφ_zero : φ = 0 :=
    congrArg Subtype.val (eq_zero_of_apply_eq_smul hres ⟨φ, hφ_dom⟩ hφ_eig)
  have h1 : φ x = 0 := by rw [hφ_zero, _root_.zero_apply]
  have h2 : φ x = 1 := by
    change starRingEnd ℂ (f x) = 1
    rw [hf, map_one]
  exact one_ne_zero (h2.symm.trans h1)

/-- Negative witness on `negIdPMap`: on any nontrivial reflexive complex Banach space `X`,
whenever `negIdPMap X` is closed and densely defined, its antidual adjoint is not sectorial of
any angle. -/
theorem not_isSectorialOfAngle_antidualAdjoint_negIdPMap
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]
    (hAd : Dense ((negIdPMap X).domain : Set X)) (hAc : (negIdPMap X).IsClosed)
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X)) (ω : ℝ) :
    ¬ ((negIdPMap X).antidualAdjoint hAd).IsSectorialOfAngle ω := by
  rw [isSectorialOfAngle_antidualAdjoint_iff hAd hAc href]
  exact not_isSectorialOfAngle_negIdPMap X ω

end Witnesses

end LinearPMap
