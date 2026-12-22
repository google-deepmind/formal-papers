module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import TauCeti.Topology.ComplexProjectiveSpace.Charts
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous
public import TauCeti.Topology.Grassmannian.Projectivization
public import TauCeti.Topology.Grassmannian.Tautological

import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Complex.Circle.CharacterExtension
import TauCeti.Analysis.Complex.Circle.Conj
import TauCeti.Analysis.Complex.Circle.HalfAngle
import TauCeti.Analysis.Complex.Circle.Path
import TauCeti.Analysis.Complex.Circle.PolarCurve
import TauCeti.Analysis.Complex.Circle.PowerRecurrence
import TauCeti.Analysis.Complex.Circle.Rotation
import TauCeti.Analysis.Complex.Circle.Torsion
import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact

/-!
# Projectivization, Rank-One Grassmannian, and Tautological Bundles on $\mathbb{CP}^n$

Building on the unit-sphere circle-quotient model `TauCeti.ComplexProjectiveSpace n` of complex
projective $n$-space $\mathbb{CP}^n = S^{2n+1} / S^1$, its homogeneous-coordinate atlas, its
transitive $U(n + 1)$-action, and the exact homotopy sequence of the Hopf fibration, this module
establishes the radial quotient projection from $\mathbb{C}^{n+1} \setminus \{0\}$, the
equivariant and chart-preserving homeomorphisms with algebraic projectivizations and the rank-one
Grassmannian, the calculus of rank-one Hermitian orthogonal projections, and the geometry and
topological non-triviality of the tautological line bundle $\gamma_n^1$.

## Main declarations

- `TauCeti.ComplexProjectiveSpace.ofNeZero` and `TauCeti.ComplexProjectiveSpace.ofNeZeroSubtype`:
  radial quotient projection $\varpi_n : \mathbb{C}^{n+1} \setminus \{0\} \to \mathbb{CP}^n$, a
  $\mathbb{C}^\times$-invariant open quotient map computing homogeneous coordinate ratios directly
  (`TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_ofNeZeroSubtype`,
  `TauCeti.ComplexProjectiveSpace.ratio_ofNeZero`).
- `TauCeti.ComplexProjectiveSpace.projectivizationEuclideanHomeomorph`,
  `TauCeti.ComplexProjectiveSpace.projectivizationPiHomeomorph`, and
  `TauCeti.ComplexProjectiveSpace.grassmannianHomeomorph`: explicit homeomorphisms
  $\mathbb{CP}^n \simeq_t \mathbb{P}_{\mathbb{C}}(\mathbb{C}^{n+1}) \simeq_t
  \mathbb{P}_{\mathbb{C}}(\mathbb{C}^{\{0,\dots,n\}}) \simeq_t \mathrm{Gr}_1(\mathbb{C}^{n+1})$
  equivariant under $U(n + 1)$ and compatible with standard affine opens and coordinate charts.
- `TauCeti.ComplexProjectiveSpace.lineSubmodule` and
  `TauCeti.ComplexProjectiveSpace.lineProjection`: injective $U(n + 1)$-covariant assignment of
  one-dimensional Euclidean subspaces $L_p \subseteq \mathbb{C}^{n+1}$ and continuous norm-one
  self-adjoint idempotent rank-one projections $P_p : \mathbb{C}^{n+1} \toL[\mathbb{C}]
  \mathbb{C}^{n+1}$.
- `TauCeti.ComplexProjectiveSpace.TautologicalLine`,
  `TauCeti.ComplexProjectiveSpace.TautologicalOrthogonal`, and
  `TauCeti.ComplexProjectiveSpace.tautologicalProdOrthogonalHomeomorph`: tautological line bundle
  $\gamma_n^1$ (model fibre $\mathbb{C}$), orthogonal complement bundle $\gamma_n^{1,\perp}$
  (model fibre $\mathbb{C}^n$), and Whitney direct-sum splitting
  $\gamma_n^1 \oplus \gamma_n^{1,\perp} \simeq_t \mathbb{CP}^n \times \mathbb{C}^{n+1}$.
- `TauCeti.ComplexProjectiveSpace.unitTautologicalHomeomorph` and
  `TauCeti.ComplexProjectiveSpace.puncturedTautologicalHomeomorph`: homeomorphisms identifying the
  unit-sphere subbundle $S(\gamma_n^1)$ with $S^{2n+1}$ over $\mathbb{CP}^n$ and the punctured
  bundle $\gamma_n^1 \setminus 0$ with $\mathbb{C}^{n+1} \setminus \{0\}$.
- `TauCeti.ComplexProjectiveSpace.exists_continuous_section_mk_iff` and
  `TauCeti.ComplexProjectiveSpace.exists_continuous_nowhereZero_section_tautologicalLine_iff`:
  global continuous sections of $S^{2n+1} \to \mathbb{CP}^n$ (or nowhere-vanishing sections of
  $\gamma_n^1$) exist if and only if $n = 0$.
-/

public section

noncomputable section

open Bundle Matrix Metric Module Set Topology
open scoped LinearAlgebra.Projectivization Pointwise Topology.Homotopy

namespace TauCeti.ComplexProjectiveSpace

/-! ### 1. Radial quotient projection from nonzero vectors -/

section RadialProjection

variable {n : ℕ}

private lemma unitary_smul_eq_toLinearIsometryEquiv (A : unitaryGroup (Fin (n + 1)) ℂ)
    (x : EuclideanSpace ℂ (Fin (n + 1))) :
    A • x = UnitaryGroup.toLinearIsometryEquiv A x :=
  (UnitaryGroup.toLinearIsometryEquiv_apply A x).symm

/-- Radial quotient projection $\varpi_n : \mathbb{C}^{n+1} \setminus \{0\} \to \mathbb{CP}^n$,
sending a nonzero Euclidean vector $v$ to the projective class of its unit normalization
$v / \lVert v \rVert \in S^{2n+1}$. -/
def ofNeZero (v : EuclideanSpace ℂ (Fin (n + 1))) (hv : v ≠ 0) : ComplexProjectiveSpace n :=
  mk n ⟨NormedSpace.normalize v, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hv)⟩

/-- Unfolding identity for `ofNeZero` in terms of `mk` and `NormedSpace.normalize`. -/
theorem ofNeZero_def (v : EuclideanSpace ℂ (Fin (n + 1))) (hv : v ≠ 0) :
    ofNeZero v hv =
      mk n ⟨NormedSpace.normalize v,
        mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hv)⟩ := by
  rfl

variable (n) in
/-- Radial quotient projection from the punctured Euclidean space
$\{v \in \mathbb{C}^{n+1} \mid v \neq 0\}$ onto $\mathbb{CP}^n$. -/
def ofNeZeroSubtype : {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0} → ComplexProjectiveSpace n :=
  fun v ↦ ofNeZero v.val v.property

variable (n) in
/-- Unfolding identity for `ofNeZeroSubtype`. -/
theorem ofNeZeroSubtype_def : ofNeZeroSubtype n = fun v ↦ ofNeZero v.val v.property := by
  rfl

@[simp, grind =]
theorem ofNeZeroSubtype_apply (v : {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0}) :
    ofNeZeroSubtype n v = ofNeZero v.val v.property := by
  rfl

/-- Restricting `ofNeZero` to a vector on the unit sphere $S^{2n+1}$ recovers `mk n`. -/
@[simp, grind =]
theorem ofNeZero_coe_sphere (u : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ofNeZero (u : EuclideanSpace ℂ (Fin (n + 1))) (ne_zero_of_mem_unit_sphere u) = mk n u := by
  rw [ofNeZero_def]
  exact congrArg (mk n) (Subtype.ext
    (NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere u)))

/-- Full $\mathbb{C}^\times$-scale invariance: multiplying a nonzero Euclidean vector by any
nonzero complex scalar preserves its projective class in $\mathbb{CP}^n$. -/
@[simp, grind =]
theorem ofNeZero_smul {c : ℂ} (hc : c ≠ 0) {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0) :
    ofNeZero (c • v) (smul_ne_zero hc hv) = ofNeZero v hv := by
  rw [ofNeZero_def, ofNeZero_def]
  let u : sphere (0 : ℂ) 1 :=
    ⟨NormedSpace.normalize c, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hc)⟩
  have hnorm :
      (⟨NormedSpace.normalize (c • v),
          mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize (smul_ne_zero hc hv))⟩ :
        sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) =
        u • ⟨NormedSpace.normalize v,
          mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hv)⟩ := by
    ext i
    simp only [Sphere.coe_sphere_smul, u, NormedSpace.normalize, norm_smul, mul_inv,
      PiLp.smul_apply, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  rw [hnorm, mk_smul]

@[simp, grind =]
theorem ofNeZero_units_smul (c : ℂˣ) {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0) :
    ofNeZero (c • v) ((smul_ne_zero_iff_ne c).2 hv) = ofNeZero v hv := by
  simpa only [Units.smul_def] using ofNeZero_smul c.ne_zero hv

@[simp, grind =]
theorem smul_ofNeZero (A : unitaryGroup (Fin (n + 1)) ℂ)
    {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0) :
    A • ofNeZero v hv = ofNeZero (A • v) ((smul_ne_zero_iff_ne A).2 hv) := by
  rw [ofNeZero_def, smul_mk, ofNeZero_def]
  congr 1; ext1
  rw [LinearIsometryEquiv.coe_smul_unitSphere]
  change UnitaryGroup.toLinearIsometryEquiv A (NormedSpace.normalize v) =
    NormedSpace.normalize (A • v)
  rw [unitary_smul_eq_toLinearIsometryEquiv]
  simp only [NormedSpace.normalize, LinearIsometryEquiv.norm_map,
    RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]

@[simp, grind =]
theorem ofNeZero_single_one :
    ofNeZero (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ)) (by simp) = basePoint n := by
  rw [basePoint_def]
  exact ofNeZero_coe_sphere ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Collinearity fiber criterion: two nonzero vectors define the same point in $\mathbb{CP}^n$ if
and only if they differ by a nonzero complex scalar. -/
theorem ofNeZero_eq_ofNeZero_iff {v w : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0)
    (hw : w ≠ 0) :
    ofNeZero v hv = ofNeZero w hw ↔ ∃ c : ℂ, c ≠ 0 ∧ c • w = v := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, hcw⟩ ↦ hcw ▸ ofNeZero_smul hc hw⟩
  rw [ofNeZero_def, ofNeZero_def, mk_eq_mk_iff] at h
  obtain ⟨u, hu⟩ := h
  have hu' : (u : ℂ) • NormedSpace.normalize w = NormedSpace.normalize v := by
    simpa only [Sphere.coe_sphere_smul] using congrArg Subtype.val hu
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  refine ⟨(‖v‖ : ℂ) * (‖w‖ : ℂ)⁻¹ * (u : ℂ),
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hnv)
      (inv_ne_zero (Complex.ofReal_ne_zero.2 hnw))) (ne_zero_of_mem_unit_sphere u), ?_⟩
  have h1 : ((‖v‖ : ℂ) * (‖w‖ : ℂ)⁻¹ * (u : ℂ)) • w =
      (‖v‖ : ℝ) • ((u : ℂ) • NormedSpace.normalize w) := by
    ext i
    simp only [NormedSpace.normalize, PiLp.smul_apply, Complex.real_smul, Complex.ofReal_inv,
      smul_eq_mul]
    ring
  rw [h1, hu', NormedSpace.norm_smul_normalize]

/-- Unit-group collinearity criterion: two nonzero vectors define the same point in
$\mathbb{CP}^n$ if and only if they lie in the same $\mathbb{C}^\times$-orbit. -/
theorem ofNeZero_eq_ofNeZero_iff_units {v w : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0)
    (hw : w ≠ 0) :
    ofNeZero v hv = ofNeZero w hw ↔ ∃ c : ℂˣ, c • w = v := by
  rw [ofNeZero_eq_ofNeZero_iff hv hw]
  exact ⟨fun ⟨c, hc, hcw⟩ ↦ ⟨Units.mk0 c hc, by simpa [Units.smul_def] using hcw⟩,
    fun ⟨c, hcw⟩ ↦ ⟨c, c.ne_zero, by simpa [Units.smul_def] using hcw⟩⟩

/-- Unconstrained scalar collinearity criterion: for nonzero vectors $v, w$, any scalar $c$
satisfying $c w = v$ is automatically nonzero, so $\varpi_n(v) = \varpi_n(w) \iff \exists c \in
\mathbb{C},\, c w = v$. -/
theorem ofNeZero_eq_ofNeZero_iff' {v w : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0)
    (hw : w ≠ 0) :
    ofNeZero v hv = ofNeZero w hw ↔ ∃ c : ℂ, c • w = v := by
  rw [ofNeZero_eq_ofNeZero_iff hv hw]
  refine ⟨fun ⟨c, _, hcw⟩ ↦ ⟨c, hcw⟩, fun ⟨c, hcw⟩ ↦ ⟨c, ?_, hcw⟩⟩
  rintro rfl
  exact hv (by rw [← hcw, zero_smul])

/-- Radial projective projection is continuous along any continuous nowhere-vanishing family of
Euclidean vectors. -/
@[fun_prop]
theorem continuous_ofNeZero {X : Type*} [TopologicalSpace X]
    {f : X → EuclideanSpace ℂ (Fin (n + 1))} (hf : Continuous f) (hf₀ : ∀ x, f x ≠ 0) :
    Continuous fun x ↦ ofNeZero (f x) (hf₀ x) := by
  refine ((continuous_mk n).comp (normalizeToSphere f hf hf₀).continuous).congr fun x ↦ ?_
  rw [Function.comp_apply, ofNeZero_def]
  exact congrArg (mk n) (Subtype.ext (coe_normalizeToSphere_apply f hf hf₀ x))

variable (n)

/-- The radial projection $\varpi_n : \mathbb{C}^{n+1} \setminus \{0\} \to \mathbb{CP}^n$ is
continuous. -/
@[fun_prop]
theorem continuous_ofNeZeroSubtype : Continuous (ofNeZeroSubtype n) :=
  continuous_ofNeZero continuous_subtypeVal Subtype.prop

/-- The radial projection $\varpi_n : \mathbb{C}^{n+1} \setminus \{0\} \to \mathbb{CP}^n$ is
surjective. -/
theorem ofNeZeroSubtype_surjective : Function.Surjective (ofNeZeroSubtype n) := fun p ↦ by
  obtain ⟨u, rfl⟩ := mk_surjective n p
  exact ⟨⟨u.val, ne_zero_of_mem_unit_sphere u⟩, ofNeZero_coe_sphere u⟩

/-- The radial projection $\varpi_n : \mathbb{C}^{n+1} \setminus \{0\} \to \mathbb{CP}^n$ is an
open map: saturating an open subset under $\mathbb{C}^\times$ and intersecting with $S^{2n+1}$
reduces openness to that of `mk n`. -/
theorem isOpenMap_ofNeZeroSubtype : IsOpenMap (ofNeZeroSubtype n) := fun W hW ↦ by
  let sat : Set {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0} := ⋃ c : ℂˣ, (c • ·) '' W
  have hsat : IsOpen sat := isOpen_iUnion fun c ↦ isOpenMap_smul c W hW
  let ι : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
      {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0} :=
    fun u ↦ ⟨u.val, ne_zero_of_mem_unit_sphere u⟩
  have hι : Continuous ι := continuous_subtypeVal.subtype_mk _
  have himg : ofNeZeroSubtype n '' W = mk n '' (ι ⁻¹' sat) := by
    ext p
    simp only [mem_image, mem_preimage, sat, mem_iUnion]
    constructor
    · rintro ⟨v, hvW, rfl⟩
      let u : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
        ⟨NormedSpace.normalize v.val,
          mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize v.property)⟩
      let c : ℂˣ := Units.mk0 (‖v.val‖⁻¹ : ℂ)
        (inv_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 v.property)))
      refine ⟨u, ⟨c, ⟨v, hvW, Subtype.ext ?_⟩⟩, (ofNeZero_def v.val v.property).symm⟩
      simp [c, u, ι, NormedSpace.normalize, Units.smul_def, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    · rintro ⟨u, ⟨c, v, hvW, hcv⟩, rfl⟩
      refine ⟨v, hvW, ?_⟩
      have hu : c • v.val = (u : EuclideanSpace ℂ (Fin (n + 1))) := congrArg Subtype.val hcv
      calc
        ofNeZeroSubtype n v = ofNeZero v.val v.property := rfl
        _ = ofNeZero (c • v.val) ((smul_ne_zero_iff_ne c).2 v.property) :=
              (ofNeZero_units_smul c v.property).symm
        _ = ofNeZero (u : EuclideanSpace ℂ (Fin (n + 1))) (ne_zero_of_mem_unit_sphere u) := by
              congr 1
        _ = mk n u := ofNeZero_coe_sphere u
  rw [himg]
  exact (isOpenQuotientMap_mk n).isOpenMap _ (hsat.preimage hι)

/-- The radial projection $\varpi_n : \mathbb{C}^{n+1} \setminus \{0\} \to \mathbb{CP}^n$ is an
open quotient map. -/
theorem isOpenQuotientMap_ofNeZeroSubtype : IsOpenQuotientMap (ofNeZeroSubtype n) :=
  ⟨ofNeZeroSubtype_surjective n, continuous_ofNeZeroSubtype n, isOpenMap_ofNeZeroSubtype n⟩

variable {n}

/-- Homogeneous coordinate ratios evaluate directly as $v_j / v_k$ on unnormalized nonzero
representatives (vanishing outside the $k$-th affine open by totalized division by zero). -/
@[simp, grind =]
theorem ratio_ofNeZero (k j : Fin (n + 1)) {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0) :
    ratio k j (ofNeZero v hv) = v j / v k := by
  have hn : (‖v‖⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv))
  rw [ofNeZero_def, ratio_mk]
  simp only [NormedSpace.normalize, PiLp.smul_apply, Complex.real_smul, Complex.ofReal_inv]
  exact mul_div_mul_left (v j) (v k) hn

/-- The radial projective class of a nonzero vector $v$ lies in the $k$-th standard affine open
$U_k$ if and only if $v_k \neq 0$. -/
@[grind =]
theorem ofNeZero_mem_affineOpen_iff (k : Fin (n + 1)) {v : EuclideanSpace ℂ (Fin (n + 1))}
    (hv : v ≠ 0) :
    ofNeZero v hv ∈ affineOpen k ↔ v k ≠ 0 := by
  rw [mem_affineOpen_iff, ratio_ofNeZero]
  exact ⟨fun h hvk ↦ h (by simp [hvk]), fun hvk ↦ by simp [div_self hvk]⟩

end RadialProjection

/-! ### 2. Projectivization models, rank-one Grassmannian, and tautological complex lines -/

section ProjectivizationAndGrassmannian

variable {n : ℕ}

private def toProjectivizationEuclidean (n : ℕ) :
    ComplexProjectiveSpace n → ℙ ℂ (EuclideanSpace ℂ (Fin (n + 1))) :=
  ComplexProjectiveSpace.lift n
    (fun v ↦ Projectivization.mk ℂ (v : EuclideanSpace ℂ (Fin (n + 1)))
      (ne_zero_of_mem_unit_sphere v))
    fun c _ ↦ (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(c : ℂ), rfl⟩

private lemma toProjectivizationEuclidean_mk (n : ℕ)
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    toProjectivizationEuclidean n (mk n v) =
      Projectivization.mk ℂ (v : EuclideanSpace ℂ (Fin (n + 1)))
        (ne_zero_of_mem_unit_sphere v) :=
  ComplexProjectiveSpace.lift_mk n _ _ v

private def ofProjectivizationEuclidean (n : ℕ) :
    ℙ ℂ (EuclideanSpace ℂ (Fin (n + 1))) → ComplexProjectiveSpace n :=
  Projectivization.lift (ofNeZeroSubtype n) fun a b t h ↦ by
    have ht : t ≠ 0 := by rintro rfl; exact a.property (by simpa using h)
    have ha : a = ⟨t • b.val, smul_ne_zero ht b.property⟩ := Subtype.ext h
    rw [ha, ofNeZeroSubtype_apply, ofNeZeroSubtype_apply, ofNeZero_smul ht b.property]

private lemma ofProjectivizationEuclidean_mk (n : ℕ)
    (v : EuclideanSpace ℂ (Fin (n + 1))) (hv : v ≠ 0) :
    ofProjectivizationEuclidean n (Projectivization.mk ℂ v hv) = ofNeZero v hv :=
  Projectivization.lift_mk _ _ v hv

variable (n) in
/-- Explicit $U(n + 1)$-equivariant homeomorphism
$\Phi_n : \mathbb{CP}^n \simeq_t \mathbb{P}_{\mathbb{C}}(\mathbb{C}^{n+1})$ between the
unit-sphere circle quotient and the algebraic projectivization of Euclidean $(n + 1)$-space. -/
def projectivizationEuclideanHomeomorph :
    ComplexProjectiveSpace n ≃ₜ ℙ ℂ (EuclideanSpace ℂ (Fin (n + 1))) where
  toFun := toProjectivizationEuclidean n
  invFun := ofProjectivizationEuclidean n
  left_inv p := by
    induction p using ComplexProjectiveSpace.inductionOn with
    | h v =>
      rw [toProjectivizationEuclidean_mk, ofProjectivizationEuclidean_mk, ofNeZero_coe_sphere]
  right_inv q := by
    induction q using Projectivization.ind with
    | h w hw =>
      rw [ofProjectivizationEuclidean_mk, ofNeZero_def, toProjectivizationEuclidean_mk]
      refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ hw).2 ⟨(‖w‖⁻¹ : ℂ), ?_⟩
      simp [NormedSpace.normalize, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  continuous_toFun := by
    rw [(isOpenQuotientMap_mk n).isQuotientMap.continuous_iff]
    refine (Projectivization.continuous_mk (K := ℂ) continuous_subtypeVal
      (fun v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦
        ne_zero_of_mem_unit_sphere v)).congr fun v ↦ ?_
    exact (toProjectivizationEuclidean_mk n v).symm
  continuous_invFun := Projectivization.continuous_iff.2 (continuous_ofNeZeroSubtype n)

@[simp, grind =]
theorem projectivizationEuclideanHomeomorph_mk
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    projectivizationEuclideanHomeomorph n (mk n v) =
      Projectivization.mk ℂ (v : EuclideanSpace ℂ (Fin (n + 1)))
        (ne_zero_of_mem_unit_sphere v) :=
  toProjectivizationEuclidean_mk n v

@[simp, grind =]
theorem projectivizationEuclideanHomeomorph_symm_mk
    (v : EuclideanSpace ℂ (Fin (n + 1))) (hv : v ≠ 0) :
    (projectivizationEuclideanHomeomorph n).symm (Projectivization.mk ℂ v hv) = ofNeZero v hv :=
  ofProjectivizationEuclidean_mk n v hv

@[simp, grind =]
theorem projectivizationEuclideanHomeomorph_ofNeZero
    {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0) :
    projectivizationEuclideanHomeomorph n (ofNeZero v hv) = Projectivization.mk ℂ v hv := by
  rw [← projectivizationEuclideanHomeomorph_symm_mk v hv, Homeomorph.apply_symm_apply]

/-- Unitary equivariance of `projectivizationEuclideanHomeomorph` under the left action of
$U(n + 1)$. -/
@[simp, grind =]
theorem projectivizationEuclideanHomeomorph_smul
    (A : unitaryGroup (Fin (n + 1)) ℂ) (p : ComplexProjectiveSpace n) :
    projectivizationEuclideanHomeomorph n (A • p) =
      A • projectivizationEuclideanHomeomorph n p := by
  induction p using ComplexProjectiveSpace.inductionOn with
  | h v =>
    rw [smul_mk, projectivizationEuclideanHomeomorph_mk, projectivizationEuclideanHomeomorph_mk,
      Projectivization.smul_mk]
    congr 1
    rw [LinearIsometryEquiv.coe_smul_unitSphere, unitary_smul_eq_toLinearIsometryEquiv]

@[simp, grind =]
theorem projectivizationEuclideanHomeomorph_symm_smul
    (A : unitaryGroup (Fin (n + 1)) ℂ) (q : ℙ ℂ (EuclideanSpace ℂ (Fin (n + 1)))) :
    (projectivizationEuclideanHomeomorph n).symm (A • q) =
      A • (projectivizationEuclideanHomeomorph n).symm q := by
  induction q using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.smul_mk, projectivizationEuclideanHomeomorph_symm_mk,
      projectivizationEuclideanHomeomorph_symm_mk, smul_ofNeZero]

variable (n) in
@[simp, grind =]
theorem projectivizationEuclideanHomeomorph_basePoint :
    projectivizationEuclideanHomeomorph n (basePoint n) =
      Projectivization.mk ℂ (EuclideanSpace.single 0 1) (by simp) := by
  rw [basePoint_def, projectivizationEuclideanHomeomorph_mk]

private def euclideanToPiProjectivizationHomeomorph (n : ℕ) :
    ℙ ℂ (EuclideanSpace ℂ (Fin (n + 1))) ≃ₜ ℙ ℂ (Fin (n + 1) → ℂ) where
  toFun := Projectivization.map
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n + 1) ↦ ℂ)).toLinearMap
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n + 1) ↦ ℂ)).injective
  invFun := Projectivization.map
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n + 1) ↦ ℂ)).symm.toLinearMap
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n + 1) ↦ ℂ)).symm.injective
  left_inv q := by
    induction q using Projectivization.ind with
    | h v hv => rw [Projectivization.map_mk, Projectivization.map_mk]; rfl
  right_inv q := by
    induction q using Projectivization.ind with
    | h v hv => rw [Projectivization.map_mk, Projectivization.map_mk]; rfl
  continuous_toFun := Projectivization.continuous_map _
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n + 1) ↦ ℂ)).continuous
  continuous_invFun := Projectivization.continuous_map _
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n + 1) ↦ ℂ)).symm.continuous

variable (n) in
/-- Coordinate projectivization homeomorphism
$\Psi_n : \mathbb{CP}^n \simeq_t \mathbb{P}_{\mathbb{C}}(\mathbb{C}^{\{0,\dots,n\}})$ obtained by
transporting `projectivizationEuclideanHomeomorph` along `WithLp.ofLp`. -/
def projectivizationPiHomeomorph : ComplexProjectiveSpace n ≃ₜ ℙ ℂ (Fin (n + 1) → ℂ) :=
  (projectivizationEuclideanHomeomorph n).trans (euclideanToPiProjectivizationHomeomorph n)

@[simp, grind =]
theorem projectivizationPiHomeomorph_mk
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    projectivizationPiHomeomorph n (mk n v) =
      Projectivization.mk ℂ (WithLp.ofLp (v : EuclideanSpace ℂ (Fin (n + 1))))
        ((WithLp.ofLp_eq_zero 2).not.2 (ne_zero_of_mem_unit_sphere v)) := by
  change euclideanToPiProjectivizationHomeomorph n
    (projectivizationEuclideanHomeomorph n (mk n v)) = _
  rw [projectivizationEuclideanHomeomorph_mk]
  exact Projectivization.map_mk
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n + 1) ↦ ℂ)).toLinearMap
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n + 1) ↦ ℂ)).injective _ _

@[simp, grind =]
theorem projectivizationPiHomeomorph_ofNeZero
    {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0) :
    projectivizationPiHomeomorph n (ofNeZero v hv) =
      Projectivization.mk ℂ (WithLp.ofLp v) ((WithLp.ofLp_eq_zero 2).not.2 hv) := by
  change euclideanToPiProjectivizationHomeomorph n
    (projectivizationEuclideanHomeomorph n (ofNeZero v hv)) = _
  rw [projectivizationEuclideanHomeomorph_ofNeZero]
  exact Projectivization.map_mk
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n + 1) ↦ ℂ)).toLinearMap
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n + 1) ↦ ℂ)).injective _ _

@[simp, grind =]
theorem projectivizationPiHomeomorph_symm_mk (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    (projectivizationPiHomeomorph n).symm (Projectivization.mk ℂ v hv) =
      ofNeZero (WithLp.toLp 2 v) ((WithLp.toLp_eq_zero 2).not.2 hv) := by
  change (projectivizationEuclideanHomeomorph n).symm
    ((euclideanToPiProjectivizationHomeomorph n).symm (Projectivization.mk ℂ v hv)) = _
  have hmap : (euclideanToPiProjectivizationHomeomorph n).symm (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (WithLp.toLp 2 v) ((WithLp.toLp_eq_zero 2).not.2 hv) :=
    Projectivization.map_mk
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n + 1) ↦ ℂ)).symm.toLinearMap
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n + 1) ↦ ℂ)).symm.injective _ _
  rw [hmap, projectivizationEuclideanHomeomorph_symm_mk]

variable (n) in
@[simp, grind =]
theorem projectivizationPiHomeomorph_basePoint :
    projectivizationPiHomeomorph n (basePoint n) =
      Projectivization.mk ℂ (Pi.single 0 1) (by simp) := by
  rw [basePoint_def, projectivizationPiHomeomorph_mk]
  congr 1

/-- `projectivizationPiHomeomorph` preserves membership in the $k$-th standard affine open. -/
@[simp, grind =]
theorem projectivizationPiHomeomorph_mem_affineOpen_iff (k : Fin (n + 1))
    (p : ComplexProjectiveSpace n) :
    projectivizationPiHomeomorph n p ∈ Projectivization.affineOpen k ↔ p ∈ affineOpen k := by
  induction p using ComplexProjectiveSpace.inductionOn with
  | h v =>
    rw [projectivizationPiHomeomorph_mk, Projectivization.mk_mem_affineOpen_iff,
      mk_mem_affineOpen_iff]

/-- The inverse of `projectivizationPiHomeomorph` preserves membership in the $k$-th standard
affine open. -/
@[grind =]
theorem projectivizationPiHomeomorph_symm_mem_affineOpen_iff (k : Fin (n + 1))
    (q : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (projectivizationPiHomeomorph n).symm q ∈ affineOpen k ↔
      q ∈ Projectivization.affineOpen k := by
  rw [← projectivizationPiHomeomorph_mem_affineOpen_iff, Homeomorph.apply_symm_apply]

/-- `projectivizationPiHomeomorph` carries the $k$-th standard affine open of $\mathbb{CP}^n$
onto the $k$-th standard affine open of $\mathbb{P}_{\mathbb{C}}(\mathbb{C}^{\{0,\dots,n\}})$. -/
theorem image_projectivizationPiHomeomorph_affineOpen (k : Fin (n + 1)) :
    projectivizationPiHomeomorph n '' affineOpen k = Projectivization.affineOpen k := by
  ext q
  simp only [mem_image]
  exact ⟨by rintro ⟨p, hp, rfl⟩; exact (projectivizationPiHomeomorph_mem_affineOpen_iff k p).2 hp,
    fun hq ↦ ⟨(projectivizationPiHomeomorph n).symm q,
      (projectivizationPiHomeomorph_symm_mem_affineOpen_iff k q).2 hq,
      (projectivizationPiHomeomorph n).apply_symm_apply q⟩⟩

/-- The preimage of the $k$-th standard affine open of
$\mathbb{P}_{\mathbb{C}}(\mathbb{C}^{\{0,\dots,n\}})$ under `projectivizationPiHomeomorph` is
`affineOpen k`. -/
@[simp]
theorem preimage_projectivizationPiHomeomorph_affineOpen (k : Fin (n + 1)) :
    projectivizationPiHomeomorph n ⁻¹' Projectivization.affineOpen k = affineOpen k := by
  ext p
  exact projectivizationPiHomeomorph_mem_affineOpen_iff k p

/-- Standard affine coordinate charts on $\mathbb{CP}^n$ and on
$\mathbb{P}_{\mathbb{C}}(\mathbb{C}^{\{0,\dots,n\}})$ agree identically under
`projectivizationPiHomeomorph`, both on and outside `affineOpen k`. -/
@[simp, grind =]
theorem affineChart_projectivizationPiHomeomorph (k : Fin (n + 1))
    (p : ComplexProjectiveSpace n) :
    Projectivization.affineChart k (projectivizationPiHomeomorph n p) = affineChart k p := by
  induction p using ComplexProjectiveSpace.inductionOn with
  | h v =>
    ext j
    rw [projectivizationPiHomeomorph_mk, Projectivization.affineChart_mk, affineChart_apply,
      ratio_mk]

/-- Inverse affine chart compatibility: `projectivizationPiHomeomorph` intertwines `affineParam k`
with `(Projectivization.affineChart k).symm`. -/
@[simp, grind =]
theorem projectivizationPiHomeomorph_affineParam (k : Fin (n + 1)) (z : Fin n → ℂ) :
    projectivizationPiHomeomorph n (affineParam k z) =
      (Projectivization.affineChart k).symm z := by
  have hm : projectivizationPiHomeomorph n (affineParam k z) ∈
      (Projectivization.affineChart (K := ℂ) k).source := by
    rw [Projectivization.affineChart_source, projectivizationPiHomeomorph_mem_affineOpen_iff,
      affineParam_mem_affineOpen_iff]
    simp
  have hchart :
      Projectivization.affineChart k (projectivizationPiHomeomorph n (affineParam k z)) = z := by
    rw [affineChart_projectivizationPiHomeomorph]
    ext j
    rw [affineChart_apply, ratio_affineParam, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, div_one]
  exact ((Projectivization.affineChart k).left_inv hm).symm.trans
    (congrArg (Projectivization.affineChart k).symm hchart)

/-- The inverse of `projectivizationPiHomeomorph` sends `(Projectivization.affineChart k).symm z`
to `affineParam k z`. -/
@[grind =]
theorem projectivizationPiHomeomorph_symm_affineChart_symm (k : Fin (n + 1)) (z : Fin n → ℂ) :
    (projectivizationPiHomeomorph n).symm ((Projectivization.affineChart k).symm z) =
      affineParam k z :=
  (projectivizationPiHomeomorph n).symm_apply_eq.2
    (projectivizationPiHomeomorph_affineParam k z).symm

/-- Complex projective $n$-space is nontrivial if and only if $n \neq 0$. -/
@[simp]
theorem nontrivial_iff : Nontrivial (ComplexProjectiveSpace n) ↔ n ≠ 0 := by
  refine ⟨fun h hn ↦ ?_, fun hn ↦ ?_⟩
  · subst hn
    exact false_of_nontrivial_of_subsingleton (ComplexProjectiveSpace 0)
  · refine ⟨basePoint n, mk n ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩, fun h ↦ ?_⟩
    have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := by simp [Fin.ext_iff, hn.symm]
    have hr := congrArg (ratio 0 0) h
    simp [basePoint_def, ratio_mk, h0] at hr

/-- Complex projective $n$-space is nontrivial whenever `NeZero n` holds. -/
instance instNontrivialOfNeZero [NeZero n] : Nontrivial (ComplexProjectiveSpace n) :=
  nontrivial_iff.2 (NeZero.ne n)

/-- Complex projective $n$-space is a subsingleton if and only if $n = 0$. -/
@[simp]
theorem subsingleton_iff : Subsingleton (ComplexProjectiveSpace n) ↔ n = 0 := by
  rw [← not_nontrivial_iff_subsingleton, nontrivial_iff, not_not]

variable (n) in
/-- Homeomorphism $\Gamma_n : \mathbb{CP}^n \simeq_t \mathrm{Gr}_1(\mathbb{C}^{n+1})$ identifying
complex projective $n$-space with the rank-one Grassmannian of $\mathbb{C}^{n+1}$. -/
def grassmannianHomeomorph : ComplexProjectiveSpace n ≃ₜ finiteGrassmannian ℂ 1 (n + 1) :=
  (projectivizationPiHomeomorph n).trans
    (finiteGrassmannian.projectivizationHomeomorph ℂ (n + 1))

variable (n) in
/-- Unfolding identity for `grassmannianHomeomorph` as a composite homeomorphism. -/
theorem grassmannianHomeomorph_def :
    grassmannianHomeomorph n =
      (projectivizationPiHomeomorph n).trans
        (finiteGrassmannian.projectivizationHomeomorph ℂ (n + 1)) := by
  rfl

@[simp, grind =]
theorem coe_grassmannianHomeomorph (p : ComplexProjectiveSpace n) :
    (grassmannianHomeomorph n p).val = (projectivizationPiHomeomorph n p).submodule :=
  finiteGrassmannian.coe_projectivizationHomeomorph (projectivizationPiHomeomorph n p)

@[simp, grind =]
theorem submodule_projectivizationPiHomeomorph_grassmannianHomeomorph_symm
    (V : finiteGrassmannian ℂ 1 (n + 1)) :
    (projectivizationPiHomeomorph n ((grassmannianHomeomorph n).symm V)).submodule = V.val := by
  rw [← coe_grassmannianHomeomorph, Homeomorph.apply_symm_apply]

/-- The tautological one-dimensional complex linear subspace $L_p \subseteq \mathbb{C}^{n+1}$
spanned by the representatives of $p \in \mathbb{CP}^n$. -/
def lineSubmodule (p : ComplexProjectiveSpace n) :
    Submodule ℂ (EuclideanSpace ℂ (Fin (n + 1))) :=
  (projectivizationEuclideanHomeomorph n p).submodule

/-- Unfolding identity for `lineSubmodule`. -/
theorem lineSubmodule_def (p : ComplexProjectiveSpace n) :
    lineSubmodule p = (projectivizationEuclideanHomeomorph n p).submodule := by
  rfl

/-- On a unit-sphere representative $v \in S^{2n+1}$, `lineSubmodule` is $\mathbb{C} \cdot v$. -/
@[simp, grind =]
theorem lineSubmodule_mk (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    lineSubmodule (mk n v) = ℂ ∙ (v : EuclideanSpace ℂ (Fin (n + 1))) := by
  rw [lineSubmodule_def, projectivizationEuclideanHomeomorph_mk, Projectivization.submodule_mk]

/-- On any nonzero vector $v \in \mathbb{C}^{n+1} \setminus \{0\}$, `lineSubmodule` is
$\mathbb{C} \cdot v$. -/
@[simp, grind =]
theorem lineSubmodule_ofNeZero {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0) :
    lineSubmodule (ofNeZero v hv) = ℂ ∙ v := by
  rw [lineSubmodule_def, projectivizationEuclideanHomeomorph_ofNeZero,
    Projectivization.submodule_mk]

/-- Transporting `grassmannianHomeomorph n p` to Euclidean space yields `lineSubmodule p`. -/
@[simp, grind =]
theorem toEuclidean_grassmannianHomeomorph (p : ComplexProjectiveSpace n) :
    (grassmannianHomeomorph n p).toEuclidean = lineSubmodule p := by
  induction p using ComplexProjectiveSpace.inductionOn with
  | h v =>
    ext x
    rw [finiteGrassmannian.mem_toEuclidean, coe_grassmannianHomeomorph,
      projectivizationPiHomeomorph_mk, Projectivization.submodule_mk, lineSubmodule_mk,
      Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, WithLp.ofLp_injective 2 hc⟩,
      fun ⟨c, hc⟩ ↦ ⟨c, congrArg (WithLp.ofLp (p := 2)) hc⟩⟩

/-- Every tautological line $L_p \subseteq \mathbb{C}^{n+1}$ has complex dimension $1$. -/
@[simp]
theorem finrank_lineSubmodule (p : ComplexProjectiveSpace n) :
    finrank ℂ (lineSubmodule p) = 1 :=
  (projectivizationEuclideanHomeomorph n p).finrank_submodule

/-- Every tautological line $L_p \subseteq \mathbb{C}^{n+1}$ is a nonzero submodule. -/
theorem lineSubmodule_ne_bot (p : ComplexProjectiveSpace n) : lineSubmodule p ≠ ⊥ := fun h ↦
  zero_ne_one (finrank_bot ℂ (EuclideanSpace ℂ (Fin (n + 1))) ▸ h ▸ finrank_lineSubmodule p)

/-- The orthogonal complement $L_p^\perp \subseteq \mathbb{C}^{n+1}$ of every tautological line has
complex dimension $n$. -/
@[simp]
theorem finrank_orthogonal_lineSubmodule (p : ComplexProjectiveSpace n) :
    finrank ℂ (lineSubmodule p)ᗮ = n := by
  have h := (lineSubmodule p).finrank_add_finrank_orthogonal
  rw [finrank_lineSubmodule, finrank_euclideanSpace_fin] at h
  omega

variable (n) in
/-- Distinct points of $\mathbb{CP}^n$ correspond to distinct one-dimensional subspaces of
$\mathbb{C}^{n+1}$. -/
theorem lineSubmodule_injective : Function.Injective (lineSubmodule (n := n)) :=
  Projectivization.submodule_injective.comp (projectivizationEuclideanHomeomorph n).injective

@[simp, grind =]
theorem lineSubmodule_inj {p q : ComplexProjectiveSpace n} :
    lineSubmodule p = lineSubmodule q ↔ p = q :=
  (lineSubmodule_injective n).eq_iff

/-- Unitary covariance of tautological complex lines: $L_{A \cdot p} = A \cdot L_p$ for every
$A \in U(n + 1)$ and $p \in \mathbb{CP}^n$. -/
theorem lineSubmodule_smul (A : unitaryGroup (Fin (n + 1)) ℂ) (p : ComplexProjectiveSpace n) :
    lineSubmodule (A • p) = A • lineSubmodule p := by
  induction p using ComplexProjectiveSpace.inductionOn with
  | h v =>
    rw [smul_mk, lineSubmodule_mk, lineSubmodule_mk]
    change _ = (ℂ ∙ (v : EuclideanSpace ℂ (Fin (n + 1)))).map
      (DistribSMul.toLinearMap ℂ (EuclideanSpace ℂ (Fin (n + 1))) A)
    rw [Submodule.map_span, Set.image_singleton, LinearIsometryEquiv.coe_smul_unitSphere,
      ← unitary_smul_eq_toLinearIsometryEquiv]
    rfl

/-- Unitary covariance of `lineSubmodule` expressed as submodule image under the linear isometry
associated to $A \in U(n + 1)$. -/
theorem lineSubmodule_smul_eq_map (A : unitaryGroup (Fin (n + 1)) ℂ)
    (p : ComplexProjectiveSpace n) :
    lineSubmodule (A • p) =
      (lineSubmodule p).map
        (UnitaryGroup.toLinearIsometryEquiv A).toLinearIsometry.toLinearMap := by
  rw [lineSubmodule_smul]
  change (lineSubmodule p).map (DistribSMul.toLinearMap ℂ (EuclideanSpace ℂ (Fin (n + 1))) A) = _
  congr 1
  exact LinearMap.ext fun x ↦ unitary_smul_eq_toLinearIsometryEquiv A x

/-- A unit vector $w \in S^{2n+1}$ belongs to $L_p$ if and only if $\pi_n(w) = p$. -/
@[simp, grind =]
theorem unit_mem_lineSubmodule_iff (w : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (p : ComplexProjectiveSpace n) :
    (w : EuclideanSpace ℂ (Fin (n + 1))) ∈ lineSubmodule p ↔ mk n w = p := by
  induction p using ComplexProjectiveSpace.inductionOn with
  | h v =>
    rw [lineSubmodule_mk, Submodule.mem_span_singleton, mk_eq_mk_iff]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ⟨(u : ℂ), congrArg Subtype.val hu⟩⟩
    have hnorm : ‖c‖ = 1 := by
      simpa only [norm_smul, norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere w, mul_one] using
        congrArg norm hc
    exact ⟨⟨c, mem_sphere_zero_iff_norm.2 hnorm⟩, Subtype.ext hc⟩

/-- A nonzero vector $v \in \mathbb{C}^{n+1} \setminus \{0\}$ belongs to $L_p$ if and only if
$\varpi_n(v) = p$. -/
theorem ne_zero_mem_lineSubmodule_iff {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0)
    (p : ComplexProjectiveSpace n) :
    v ∈ lineSubmodule p ↔ ofNeZero v hv = p := by
  let u : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
    ⟨NormedSpace.normalize v, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hv)⟩
  rw [ofNeZero_def, ← unit_mem_lineSubmodule_iff u p]
  have hu : (u : EuclideanSpace ℂ (Fin (n + 1))) = (‖v‖⁻¹ : ℂ) • v := by
    simp [u, NormedSpace.normalize, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hn : (‖v‖⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv))
  rw [hu, Submodule.smul_mem_iff _ hn]

end ProjectivizationAndGrassmannian

/-! ### 3. Rank-one orthogonal projections, tautological bundles, and global section obstruction -/

section TautologicalBundles

variable {n : ℕ}

/-- Orthogonal Hermitian projection $P_p : \mathbb{C}^{n+1} \toL[\mathbb{C}] \mathbb{C}^{n+1}$
onto the tautological complex line $L_p \subseteq \mathbb{C}^{n+1}$. -/
def lineProjection (p : ComplexProjectiveSpace n) :
    EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
  (lineSubmodule p).starProjection

/-- Unfolding identity for `lineProjection`. -/
theorem lineProjection_def (p : ComplexProjectiveSpace n) :
    lineProjection p = (lineSubmodule p).starProjection := by
  rfl

/-- Explicit rank-one operator formula: on $p = \pi_n(v)$ ($v \in S^{2n+1}$), $P_p(x) =
\langle v, x \rangle v$. -/
@[simp, grind =]
theorem lineProjection_mk_apply (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (x : EuclideanSpace ℂ (Fin (n + 1))) :
    lineProjection (mk n v) x =
      inner ℂ (v : EuclideanSpace ℂ (Fin (n + 1))) x •
        (v : EuclideanSpace ℂ (Fin (n + 1))) := by
  rw [lineProjection_def, lineSubmodule_mk, Submodule.starProjection_singleton,
    norm_eq_of_mem_sphere v]
  simp

/-- Unnormalized rank-one projection formula on a nonzero Euclidean representative $v \neq 0$:
$P_{\varpi_n(v)}(x) = (\langle v, x \rangle / \lVert v \rVert^2) v$. -/
theorem lineProjection_ofNeZero_apply {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0)
    (x : EuclideanSpace ℂ (Fin (n + 1))) :
    lineProjection (ofNeZero v hv) x = (inner ℂ v x / (‖v‖ ^ 2 : ℂ)) • v := by
  rw [lineProjection_def, lineSubmodule_ofNeZero hv, Submodule.starProjection_singleton]
  simp

/-- The rank-one projection family $p \mapsto P_p$ is continuous from $\mathbb{CP}^n$ into the
bounded $\mathbb{C}$-linear endomorphisms of $\mathbb{C}^{n+1}$. -/
@[fun_prop]
theorem continuous_lineProjection : Continuous (lineProjection (n := n)) := by
  refine (finiteGrassmannian.continuous_starProjection_toEuclidean.comp
    (grassmannianHomeomorph n).continuous).congr fun p ↦ ?_
  rw [Function.comp_apply, toEuclidean_grassmannianHomeomorph, lineProjection_def]

/-- Every rank-one line projection $P_p$ is idempotent ($P_p^2 = P_p$). -/
theorem isIdempotentElem_lineProjection (p : ComplexProjectiveSpace n) :
    IsIdempotentElem (lineProjection p) :=
  (lineSubmodule p).isIdempotentElem_starProjection

/-- Every rank-one line projection $P_p$ is self-adjoint ($P_p^* = P_p$). -/
theorem isSelfAdjoint_lineProjection (p : ComplexProjectiveSpace n) :
    IsSelfAdjoint (lineProjection p) :=
  isSelfAdjoint_starProjection (lineSubmodule p)

/-- Every rank-one line projection $P_p$ is a star projection. -/
theorem isStarProjection_lineProjection (p : ComplexProjectiveSpace n) :
    IsStarProjection (lineProjection p) :=
  ⟨isIdempotentElem_lineProjection p, isSelfAdjoint_lineProjection p⟩

/-- The image of $P_p$ is the tautological complex line $L_p$. -/
@[simp, grind =]
theorem range_lineProjection (p : ComplexProjectiveSpace n) :
    (lineProjection p).range = lineSubmodule p :=
  Submodule.range_starProjection (lineSubmodule p)

/-- The image of the complementary projection $I - P_p$ is the orthogonal complement $L_p^\perp$. -/
@[grind =]
theorem range_one_sub_lineProjection (p : ComplexProjectiveSpace n) :
    (1 - lineProjection p).range = (lineSubmodule p)ᗮ := by
  rw [lineProjection_def, ← Submodule.starProjection_orthogonal', Submodule.range_starProjection]

@[simp, grind =]
theorem ker_lineProjection (p : ComplexProjectiveSpace n) :
    LinearMap.ker (lineProjection p).toLinearMap = (lineSubmodule p)ᗮ :=
  Submodule.ker_starProjection (lineSubmodule p)

variable (n) in
/-- Distinct projective points determine distinct rank-one Hermitian projections. -/
theorem lineProjection_injective : Function.Injective (lineProjection (n := n)) := fun p q h ↦
  lineSubmodule_injective n (by rw [← range_lineProjection, ← range_lineProjection, h])

@[simp, grind =]
theorem lineProjection_inj {p q : ComplexProjectiveSpace n} :
    lineProjection p = lineProjection q ↔ p = q :=
  (lineProjection_injective n).eq_iff

/-- Every rank-one line projection $P_p$ on $\mathbb{C}^{n+1}$ has operator norm $1$. -/
@[simp, grind =]
theorem norm_lineProjection (p : ComplexProjectiveSpace n) : ‖lineProjection p‖ = 1 :=
  Submodule.norm_starProjection _ (lineSubmodule_ne_bot p)

/-- Unitary conjugation covariance: $P_{A \cdot p}(x) = A P_p(A^{-1} x)$ for every
$A \in U(n + 1)$, $p \in \mathbb{CP}^n$, and $x \in \mathbb{C}^{n+1}$. -/
theorem lineProjection_smul_apply (A : unitaryGroup (Fin (n + 1)) ℂ)
    (p : ComplexProjectiveSpace n) (x : EuclideanSpace ℂ (Fin (n + 1))) :
    lineProjection (A • p) x = A • lineProjection p (A⁻¹ • x) := by
  induction p using ComplexProjectiveSpace.inductionOn with
  | h v =>
    rw [smul_mk, lineProjection_mk_apply, lineProjection_mk_apply]
    let e := UnitaryGroup.toLinearIsometryEquiv A
    have hev : ((e • v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
        EuclideanSpace ℂ (Fin (n + 1))) = e v.val :=
      LinearIsometryEquiv.coe_smul_unitSphere e v
    have hinv : A⁻¹ • x = e.symm x :=
      (unitary_smul_eq_toLinearIsometryEquiv A⁻¹ x).trans
        (UnitaryGroup.toLinearIsometryEquiv_inv_apply A x)
    rw [hev, hinv, unitary_smul_eq_toLinearIsometryEquiv,
      LinearIsometryEquiv.inner_map_eq_flip, map_smul]

variable (n) in
/-- The **tautological line bundle** $\gamma_n^1$ over $\mathbb{CP}^n$, whose fibre over
$p \in \mathbb{CP}^n$ is the range $\mathrm{im}(P_p) = L_p \subseteq \mathbb{C}^{n+1}$. -/
abbrev TautologicalLine (p : ComplexProjectiveSpace n) : Type :=
  (lineProjection p).range

variable (n) in
/-- The **tautological orthogonal complement bundle** $\gamma_n^{1,\perp}$ over $\mathbb{CP}^n$,
whose fibre over $p \in \mathbb{CP}^n$ is the range $\mathrm{im}(I - P_p) = L_p^\perp \subseteq
\mathbb{C}^{n+1}$. -/
abbrev TautologicalOrthogonal (p : ComplexProjectiveSpace n) : Type :=
  (1 - lineProjection p).range

/-- Every fibre of `TautologicalLine n` is continuously $\mathbb{C}$-linearly isomorphic to the
model fibre $\mathbb{C}$. -/
theorem nonempty_continuousLinearEquiv_tautologicalLine (p : ComplexProjectiveSpace n) :
    Nonempty (ℂ ≃L[ℂ] TautologicalLine n p) :=
  FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq <|
    (Module.finrank_self ℂ).trans <|
      (finrank_lineSubmodule p).symm.trans
        (LinearEquiv.ofEq _ _ (range_lineProjection p)).finrank_eq.symm

/-- Every fibre of `TautologicalOrthogonal n` is continuously $\mathbb{C}$-linearly isomorphic to
the model fibre `EuclideanSpace ℂ (Fin n)`. -/
theorem nonempty_continuousLinearEquiv_tautologicalOrthogonal (p : ComplexProjectiveSpace n) :
    Nonempty (EuclideanSpace ℂ (Fin n) ≃L[ℂ] TautologicalOrthogonal n p) :=
  FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq <|
    (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := n)).trans <|
      (finrank_orthogonal_lineSubmodule p).symm.trans
        (LinearEquiv.ofEq _ _ (range_one_sub_lineProjection p)).finrank_eq.symm

variable (n) in
/-- `TautologicalLine n` is a locally trivial topological fibre bundle over $\mathbb{CP}^n$ with
model fibre $\mathbb{C}$ and subspace topology inside $\mathbb{CP}^n \times \mathbb{C}^{n+1}$. -/
instance instFiberBundleTautologicalLine : FiberBundle ℂ (TautologicalLine n) :=
  rangeFiberBundle continuous_lineProjection isIdempotentElem_lineProjection
    nonempty_continuousLinearEquiv_tautologicalLine

variable (n) in
/-- `TautologicalLine n` is a topological $\mathbb{C}$-vector bundle of rank $1$ over
$\mathbb{CP}^n$. -/
instance instVectorBundleTautologicalLine : VectorBundle ℂ ℂ (TautologicalLine n) :=
  rangeVectorBundle continuous_lineProjection isIdempotentElem_lineProjection
    nonempty_continuousLinearEquiv_tautologicalLine

variable (n) in
/-- `TautologicalOrthogonal n` is a locally trivial topological fibre bundle over $\mathbb{CP}^n$
with model fibre `EuclideanSpace ℂ (Fin n)` and subspace topology inside
$\mathbb{CP}^n \times \mathbb{C}^{n+1}$. -/
instance instFiberBundleTautologicalOrthogonal :
    FiberBundle (EuclideanSpace ℂ (Fin n)) (TautologicalOrthogonal n) :=
  rangeFiberBundle (continuous_const.sub continuous_lineProjection)
    (fun p ↦ (isIdempotentElem_lineProjection p).one_sub)
    nonempty_continuousLinearEquiv_tautologicalOrthogonal

variable (n) in
/-- `TautologicalOrthogonal n` is a topological $\mathbb{C}$-vector bundle of rank $n$ over
$\mathbb{CP}^n$. -/
instance instVectorBundleTautologicalOrthogonal :
    VectorBundle ℂ (EuclideanSpace ℂ (Fin n)) (TautologicalOrthogonal n) :=
  rangeVectorBundle (continuous_const.sub continuous_lineProjection)
    (fun p ↦ (isIdempotentElem_lineProjection p).one_sub)
    nonempty_continuousLinearEquiv_tautologicalOrthogonal

variable (n) in
/-- Orthogonal Whitney splitting $\gamma_n^1 \oplus \gamma_n^{1,\perp} \simeq_t \mathbb{CP}^n
\times \mathbb{C}^{n+1}$ sending $(p, (x, y))$ to $(p, x + y)$ with inverse
$(p, z) \mapsto (p, (P_p z, (I - P_p) z))$. -/
def tautologicalProdOrthogonalHomeomorph :
    TotalSpace (ℂ × EuclideanSpace ℂ (Fin n))
        (TautologicalLine n ×ᵇ TautologicalOrthogonal n) ≃ₜ
      ComplexProjectiveSpace n × EuclideanSpace ℂ (Fin (n + 1)) :=
  rangeProdRangeOneSubHomeomorph ℂ (EuclideanSpace ℂ (Fin n))
    continuous_lineProjection isIdempotentElem_lineProjection

variable (n) in
/-- Unfolding identity for `tautologicalProdOrthogonalHomeomorph`. -/
theorem tautologicalProdOrthogonalHomeomorph_def :
    tautologicalProdOrthogonalHomeomorph n =
      rangeProdRangeOneSubHomeomorph ℂ (EuclideanSpace ℂ (Fin n))
        continuous_lineProjection isIdempotentElem_lineProjection := by
  rfl

/-- Forward evaluation of `tautologicalProdOrthogonalHomeomorph`: fibrewise addition in
$\mathbb{C}^{n+1}$ over $\mathrm{id}_{\mathbb{CP}^n}$. -/
theorem tautologicalProdOrthogonalHomeomorph_apply
    (v : TotalSpace (ℂ × EuclideanSpace ℂ (Fin n))
      (TautologicalLine n ×ᵇ TautologicalOrthogonal n)) :
    tautologicalProdOrthogonalHomeomorph n v =
      (v.proj, (v.snd.1 : EuclideanSpace ℂ (Fin (n + 1))) + v.snd.2) :=
  rangeProdRangeOneSubHomeomorph_apply _ _ _ _ v

/-- Inverse evaluation of `tautologicalProdOrthogonalHomeomorph`: orthogonal decomposition into
$\mathrm{im}(P_p)$ and $\mathrm{im}(I - P_p)$. -/
theorem tautologicalProdOrthogonalHomeomorph_symm_apply
    (q : ComplexProjectiveSpace n × EuclideanSpace ℂ (Fin (n + 1))) :
    (tautologicalProdOrthogonalHomeomorph n).symm q =
      ⟨q.1, ((lineProjection q.1).rangeRestrict q.2,
        (1 - lineProjection q.1).rangeRestrict q.2)⟩ :=
  rangeProdRangeOneSubHomeomorph_symm_apply _ _ _ _ q

private lemma coe_sphere_mem_range_lineProjection_mk
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (v : EuclideanSpace ℂ (Fin (n + 1))) ∈ (lineProjection (mk n v)).range := by
  rw [range_lineProjection, lineSubmodule_mk]
  exact Submodule.mem_span_singleton_self _

variable (n) in
/-- Homeomorphism $S^{2n+1} \simeq_t S(\gamma_n^1)$ sending $v \in S^{2n+1}$ to $(\pi_n(v), v)$ in
the unit-sphere subbundle of the tautological line bundle over $\mathbb{CP}^n$. -/
def unitTautologicalHomeomorph :
    sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ≃ₜ
      {x : TotalSpace ℂ (TautologicalLine n) //
        ‖(x.snd : EuclideanSpace ℂ (Fin (n + 1)))‖ = 1} where
  toFun v :=
    ⟨⟨mk n v, ⟨(v : EuclideanSpace ℂ (Fin (n + 1))), coe_sphere_mem_range_lineProjection_mk v⟩⟩,
      norm_eq_of_mem_sphere v⟩
  invFun x := ⟨(x.val.snd : EuclideanSpace ℂ (Fin (n + 1))), mem_sphere_zero_iff_norm.2 x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv x := Subtype.ext <|
    (isEmbedding_totalSpace_range ℂ (lineProjection (n := n))).injective <|
      Prod.ext ((unit_mem_lineSubmodule_iff
        ⟨(x.val.snd : EuclideanSpace ℂ (Fin (n + 1))), mem_sphere_zero_iff_norm.2 x.property⟩
        x.val.proj).1 (range_lineProjection x.val.proj ▸ x.val.snd.property)) rfl
  continuous_toFun := Continuous.subtype_mk
    ((isEmbedding_totalSpace_range ℂ (lineProjection (n := n))).continuous_iff.2
      ((continuous_mk n).prodMk continuous_subtypeVal)) _
  continuous_invFun :=
    (continuous_snd.comp ((isEmbedding_totalSpace_range ℂ
      (lineProjection (n := n))).continuous.comp continuous_subtypeVal)).subtype_mk _

/-- `unitTautologicalHomeomorph` commutes with the projections onto $\mathbb{CP}^n$. -/
@[simp, grind =]
theorem proj_coe_unitTautologicalHomeomorph
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (unitTautologicalHomeomorph n v).val.proj = mk n v := by
  rfl

@[simp, grind =]
theorem val_snd_coe_unitTautologicalHomeomorph
    (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ((unitTautologicalHomeomorph n v).val.snd : EuclideanSpace ℂ (Fin (n + 1))) = v := by
  rfl

@[simp, grind =]
theorem coe_unitTautologicalHomeomorph_symm
    (x : {x : TotalSpace ℂ (TautologicalLine n) //
      ‖(x.snd : EuclideanSpace ℂ (Fin (n + 1)))‖ = 1}) :
    ((unitTautologicalHomeomorph n).symm x : EuclideanSpace ℂ (Fin (n + 1))) = x.val.snd := by
  rfl

/-- The inverse of `unitTautologicalHomeomorph` commutes with the bundle projection onto
$\mathbb{CP}^n$. -/
@[simp, grind =]
theorem mk_unitTautologicalHomeomorph_symm
    (x : {x : TotalSpace ℂ (TautologicalLine n) //
      ‖(x.snd : EuclideanSpace ℂ (Fin (n + 1)))‖ = 1}) :
    mk n ((unitTautologicalHomeomorph n).symm x) = x.val.proj := by
  conv_rhs => rw [← (unitTautologicalHomeomorph n).right_inv x]
  rfl

private lemma mem_range_lineProjection_ofNeZero {v : EuclideanSpace ℂ (Fin (n + 1))}
    (hv : v ≠ 0) :
    v ∈ (lineProjection (ofNeZero v hv)).range := by
  rw [range_lineProjection, lineSubmodule_ofNeZero hv]
  exact Submodule.mem_span_singleton_self v

variable (n) in
/-- Punctured blow-up homeomorphism $\gamma_n^1 \setminus 0 \simeq_t \mathbb{C}^{n+1} \setminus
\{0\}$ sending $(p, x)$ ($x \neq 0$) to $x$ with inverse $v \mapsto (\varpi_n(v), v)$. -/
def puncturedTautologicalHomeomorph :
    {x : TotalSpace ℂ (TautologicalLine n) // x.snd ≠ 0} ≃ₜ
      {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0} where
  toFun x := ⟨(x.val.snd : EuclideanSpace ℂ (Fin (n + 1))), Submodule.coe_eq_zero.not.2 x.property⟩
  invFun v :=
    ⟨⟨ofNeZero v.val v.property, ⟨v.val, mem_range_lineProjection_ofNeZero v.property⟩⟩,
      fun h ↦ v.property (congrArg Subtype.val h)⟩
  left_inv x := Subtype.ext <|
    (isEmbedding_totalSpace_range ℂ (lineProjection (n := n))).injective <|
      Prod.ext ((ne_zero_mem_lineSubmodule_iff (Submodule.coe_eq_zero.not.2 x.property)
        x.val.proj).1 (range_lineProjection x.val.proj ▸ x.val.snd.property)) rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    (continuous_snd.comp ((isEmbedding_totalSpace_range ℂ
      (lineProjection (n := n))).continuous.comp continuous_subtypeVal)).subtype_mk _
  continuous_invFun := Continuous.subtype_mk
    ((isEmbedding_totalSpace_range ℂ (lineProjection (n := n))).continuous_iff.2
      ((continuous_ofNeZeroSubtype n).prodMk continuous_subtypeVal)) _

@[simp, grind =]
theorem coe_puncturedTautologicalHomeomorph_apply
    (x : {x : TotalSpace ℂ (TautologicalLine n) // x.snd ≠ 0}) :
    (puncturedTautologicalHomeomorph n x : EuclideanSpace ℂ (Fin (n + 1))) = x.val.snd := by
  rfl

@[simp, grind =]
theorem proj_coe_puncturedTautologicalHomeomorph_symm
    (v : {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0}) :
    ((puncturedTautologicalHomeomorph n).symm v).val.proj = ofNeZero v.val v.property := by
  rfl

@[simp, grind =]
theorem val_snd_coe_puncturedTautologicalHomeomorph_symm
    (v : {v : EuclideanSpace ℂ (Fin (n + 1)) // v ≠ 0}) :
    (((puncturedTautologicalHomeomorph n).symm v).val.snd : EuclideanSpace ℂ (Fin (n + 1))) =
      v.val := by
  rfl

/-- `puncturedTautologicalHomeomorph` commutes with the radial projection onto $\mathbb{CP}^n$. -/
@[grind =]
theorem ofNeZeroSubtype_puncturedTautologicalHomeomorph
    (x : {x : TotalSpace ℂ (TautologicalLine n) // x.snd ≠ 0}) :
    ofNeZeroSubtype n (puncturedTautologicalHomeomorph n x) = x.val.proj := by
  conv_rhs => rw [← (puncturedTautologicalHomeomorph n).left_inv x]
  rfl

/-- Topological obstruction to global continuous sections of the Hopf projection: for every
$n \ge 1$, `mk n` admits no continuous right inverse $\sigma : \mathbb{CP}^n \to S^{2n+1}$. -/
theorem not_exists_continuous_section_mk (hn : 0 < n) :
    ¬ ∃ σ : C(ComplexProjectiveSpace n, sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1),
      ∀ p, mk n (σ p) = p := by
  rintro ⟨σ, hσ⟩
  let v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 := σ (basePoint n)
  have hσv : σ (mk n v) = v := congrArg σ (hσ (basePoint n))
  have hbij := bijective_hopfBoundary v (N := Fin 1) (by simp; omega)
  have hconst : ∀ c : HomotopyGroup (Fin 1) (sphere (0 : ℂ) 1) 1, c = ⟦GenLoop.const⟧ := fun c ↦ by
    obtain ⟨a, rfl⟩ := hbij.2 c
    refine (mem_range_homotopyGroupMap_mk_iff v).1 ⟨HomotopyGroup.map σ hσv a, ?_⟩
    rw [HomotopyGroup.map_comp_apply]
    exact (HomotopyGroup.map_congr (ContinuousMap.ext hσ :
      (⟨mk n, continuous_mk n⟩ : C(_, _)).comp σ = ContinuousMap.id _) _ rfl a).trans
      (HomotopyGroup.map_id_apply a)
  have : Subsingleton (HomotopyGroup (Fin 1) (sphere (0 : ℂ) 1) 1) :=
    ⟨fun x y ↦ (hconst x).trans (hconst y).symm⟩
  have : Nontrivial (FundamentalGroup Circle 1) := Circle.nontrivial_fundamentalGroup 1
  have : Nontrivial (HomotopyGroup (Fin 1) Circle 1) :=
    (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).nontrivial
  have h1eq : Circle.homeomorphSphere 1 = 1 := Subtype.ext (Circle.coe_homeomorphSphere_apply 1)
  have : Nontrivial (HomotopyGroup (Fin 1) (sphere (0 : ℂ) 1) 1) :=
    (HomotopyGroup.homeomorphEquivOfEq (N := Fin 1) Circle.homeomorphSphere h1eq).symm.nontrivial
  exact false_of_nontrivial_of_subsingleton (HomotopyGroup (Fin 1) (sphere (0 : ℂ) 1) 1)

variable (n) in
/-- Sharp section dichotomy for the Hopf projection: a continuous global section
$\sigma : \mathbb{CP}^n \to S^{2n+1}$ satisfying $\pi_n \circ \sigma = \mathrm{id}_{\mathbb{CP}^n}$
exists if and only if $n = 0$. -/
theorem exists_continuous_section_mk_iff :
    (∃ σ : C(ComplexProjectiveSpace n, sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1),
      ∀ p, mk n (σ p) = p) ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · exact False.elim (not_exists_continuous_section_mk hn h)
  · subst hn
    exact ⟨ContinuousMap.const _ ⟨EuclideanSpace.single 0 1, by simp⟩,
      fun _ ↦ Subsingleton.elim _ _⟩

/-- For every $n \ge 1$, the tautological line bundle $\gamma_n^1$ admits no continuous
nowhere-vanishing global section. -/
theorem not_exists_continuous_nowhereZero_section_tautologicalLine (hn : 0 < n) :
    ¬ ∃ s : C(ComplexProjectiveSpace n, TotalSpace ℂ (TautologicalLine n)),
      (∀ p, (s p).proj = p) ∧ ∀ p, (s p).snd ≠ 0 := by
  rintro ⟨s, hproj, hne⟩
  let w : ComplexProjectiveSpace n → EuclideanSpace ℂ (Fin (n + 1)) :=
    fun p ↦ ((s p).snd : EuclideanSpace ℂ (Fin (n + 1)))
  have hs0 : ∀ p, w p ≠ 0 := fun p ↦ Submodule.coe_eq_zero.not.2 (hne p)
  have hscont : Continuous w :=
    continuous_snd.comp ((isEmbedding_totalSpace_range ℂ
      (lineProjection (n := n))).continuous.comp s.continuous)
  let σ : C(ComplexProjectiveSpace n, sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
    normalizeToSphere w hscont hs0
  refine not_exists_continuous_section_mk hn ⟨σ, fun p ↦ ?_⟩
  rw [← unit_mem_lineSubmodule_iff (σ p) p]
  have hmem : w p ∈ lineSubmodule (s p).proj := range_lineProjection (s p).proj ▸ (s p).snd.property
  rw [hproj p] at hmem
  rw [coe_normalizeToSphere_apply w hscont hs0 p, NormedSpace.normalize]
  exact (lineSubmodule p).smul_mem _ hmem

variable (n) in
/-- Sharp nowhere-vanishing global section dichotomy for the tautological line bundle:
`TautologicalLine n` admits a continuous nowhere-vanishing global section if and only if $n = 0$. -/
theorem exists_continuous_nowhereZero_section_tautologicalLine_iff :
    (∃ s : C(ComplexProjectiveSpace n, TotalSpace ℂ (TautologicalLine n)),
      (∀ p, (s p).proj = p) ∧ ∀ p, (s p).snd ≠ 0) ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · exact False.elim (not_exists_continuous_nowhereZero_section_tautologicalLine hn h)
  · subst hn
    let e₀ : sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hc : Continuous fun _ : ComplexProjectiveSpace 0 ↦
        (⟨mk 0 e₀, ⟨(e₀ : EuclideanSpace ℂ (Fin 1)),
          coe_sphere_mem_range_lineProjection_mk e₀⟩⟩ :
          TotalSpace ℂ (TautologicalLine 0)) := continuous_const
    exact ⟨⟨_, hc⟩, fun _ ↦ Subsingleton.elim _ _,
      fun _ h ↦ ne_zero_of_mem_unit_sphere e₀ (congrArg Subtype.val h)⟩

end TautologicalBundles

end TauCeti.ComplexProjectiveSpace

end
