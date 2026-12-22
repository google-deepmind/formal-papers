module

public import TauCeti.Geometry.Sphere.LinearIsometry
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Oriented Lines and the Rigid-Motion-Invariant Kinematic Measure

This module develops the space of oriented line representatives `OrientedLine E` in a real normed or
inner product space `E` together with the rigid-motion-invariant kinematic measure
`OrientedLine.kinematicMeasure` of integral geometry:

- Measurable-equivalence and spherical surface-measure invariance bridges
  `LinearIsometryEquiv.sphereMeasurableEquiv` and
  `LinearIsometryEquiv.measurePreserving_sphereMeasurableEquiv` for linear isometric equivalences on
  unit spheres.
- Canonical orthogonal basepoints `OrientedLine.orthBase` in `(ℝ ∙ u)ᗮ`, orientation reversal
  `OrientedLine.reverse`, translations `OrientedLine.translate`, arc-length parameterizations
  `OrientedLine.param`, geometric carriers `OrientedLine.carrier`, and equivariance under orthogonal
  transformations `OrientedLine.mapLinearIsometryEquiv`.
- The unit-strip fundamental domain `OrientedLine.kinematicFundDomain`, the σ-finite Borel kinematic
  measure `OrientedLine.kinematicMeasure`, its invariance under orthogonal transformations and
  orthogonal-basepoint translations (`OrientedLine.measurePreserving_equivLinearIsometryEquiv`,
  `OrientedLine.measurePreserving_translateOrthEquiv`), and change-of-variables formulas for lower
  Lebesgue and Bochner integrals of line-invariant functionals.
- Non-degeneracy witnesses (`OrientedLine.nontrivial`, `OrientedLine.kinematicMeasure_ne_zero`,
  `OrientedLine.instNeZeroKinematicMeasure`) over nontrivial spaces and explicit fundamental-domain
  membership and non-membership witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `LinearIsometryEquiv.sphereMeasurableEquiv`,
  `LinearIsometryEquiv.measurePreserving_sphereMeasurableEquiv`: Borel measurable equivalence of
  unit spheres induced by a linear isometric equivalence and preservation of
  `MeasureTheory.Measure.toSphere`.
- `OrientedLine`, `OrientedLine.dir`, `OrientedLine.base`, `OrientedLine.reverse`,
  `OrientedLine.translate`, `OrientedLine.orthBase`, `OrientedLine.orthBaseSubmodule`,
  `OrientedLine.param`, `OrientedLine.carrier`, `OrientedLine.mapLinearIsometryEquiv`: geometry and
  Euclidean-group actions on oriented line representatives.
- `OrientedLine.kinematicFundDomain`, `OrientedLine.kinematicMeasure`,
  `OrientedLine.instSigmaFiniteKinematicMeasure`: unit-strip fundamental domain and σ-finite Borel
  kinematic measure.
- `OrientedLine.homeomorphLinearIsometryEquiv`, `OrientedLine.equivLinearIsometryEquiv`,
  `OrientedLine.translateOrthHomeomorph`, `OrientedLine.translateOrthEquiv`,
  `OrientedLine.measurePreserving_equivLinearIsometryEquiv`,
  `OrientedLine.lintegral_kinematicMeasure_mapLinearIsometryEquiv`,
  `OrientedLine.integrable_kinematicMeasure_mapLinearIsometryEquiv_iff`,
  `OrientedLine.integral_kinematicMeasure_mapLinearIsometryEquiv`,
  `OrientedLine.measurePreserving_translateOrthEquiv`,
  `OrientedLine.lintegral_kinematicMeasure_translate`,
  `OrientedLine.integrable_kinematicMeasure_translate_iff`,
  `OrientedLine.integral_kinematicMeasure_translate`: rigid-motion invariance of the kinematic
  measure and associated integral identities.
- `OrientedLine.nontrivial`, `OrientedLine.kinematicMeasure_ne_zero`,
  `OrientedLine.instNeZeroKinematicMeasure`, `OrientedLine.stdUnitDir2`,
  `OrientedLine.nontrivial_euclideanSpace_fin_two`,
  `OrientedLine.half_smul_mem_kinematicFundDomain_euclideanSpace`,
  `OrientedLine.self_notMem_kinematicFundDomain_euclideanSpace`,
  `OrientedLine.kinematicMeasure_euclideanSpace_fin_two_ne_zero`: general and planar non-degeneracy
  and fundamental-domain witnesses.

## References

* Bernhard Albach, Jean-François Barraud, Misha Bialy, Johanna Bimmermann, Ana Chávez Cáliz, et
  al., *Open problems in billiards and quantitative symplectic geometry*, arXiv:2602.12896
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LinearIsometryEquiv

section SphereMeasurableEquiv

variable {R E F G : Type*} [Semiring R]
variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
variable [Module R E] [Module R F] [Module R G]
variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
variable [MeasurableSpace G] [BorelSpace G]

/-- A linear isometric equivalence restricts to a Borel measurable equivalence between unit
spheres. -/
def sphereMeasurableEquiv (U : E ≃ₗᵢ[R] F) :
    Metric.sphere (0 : E) 1 ≃ᵐ Metric.sphere (0 : F) 1 :=
  U.unitSphereIsometryEquiv.toHomeomorph.toMeasurableEquiv

/-- Explicit `Homeomorph.toMeasurableEquiv` formula for
`LinearIsometryEquiv.sphereMeasurableEquiv`. -/
theorem sphereMeasurableEquiv_def (U : E ≃ₗᵢ[R] F) :
    U.sphereMeasurableEquiv = U.unitSphereIsometryEquiv.toHomeomorph.toMeasurableEquiv := rfl

@[simp, grind =]
theorem coe_sphereMeasurableEquiv_apply (U : E ≃ₗᵢ[R] F) (x : Metric.sphere (0 : E) 1) :
    (U.sphereMeasurableEquiv x : F) = U x := by
  simp [sphereMeasurableEquiv_def]

@[simp, grind =]
theorem sphereMeasurableEquiv_symm (U : E ≃ₗᵢ[R] F) :
    U.sphereMeasurableEquiv.symm = U.symm.sphereMeasurableEquiv := by
  refine MeasurableEquiv.ext (funext fun x ↦ ?_)
  rw [MeasurableEquiv.symm_apply_eq]
  ext
  simp

@[simp, grind =]
theorem sphereMeasurableEquiv_refl :
    (_root_.LinearIsometryEquiv.refl R E).sphereMeasurableEquiv =
      MeasurableEquiv.refl (Metric.sphere (0 : E) 1) := by
  ext x
  simp

@[simp, grind =]
theorem sphereMeasurableEquiv_trans (U : E ≃ₗᵢ[R] F) (V : F ≃ₗᵢ[R] G) :
    (U.trans V).sphereMeasurableEquiv =
      U.sphereMeasurableEquiv.trans V.sphereMeasurableEquiv := by
  ext x
  simp

end SphereMeasurableEquiv

section SphereMeasurePreserving

open MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]

/-- Every real linear isometric equivalence between finite-dimensional real inner product spaces
preserves the canonical unit-sphere surface measure `(volume : Measure ·).toSphere`. -/
theorem measurePreserving_sphereMeasurableEquiv (U : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving U.sphereMeasurableEquiv
      (volume : Measure E).toSphere (volume : Measure F).toSphere := by
  refine ⟨U.sphereMeasurableEquiv.measurable, ?_⟩
  have hfun : (U.sphereMeasurableEquiv : Metric.sphere (0 : E) 1 → Metric.sphere (0 : F) 1) =
      Subtype.map U (fun x hx ↦ by simpa using hx) :=
    funext fun x ↦ Subtype.ext (U.coe_sphereMeasurableEquiv_apply x)
  rw [hfun, U.map_toSphere, U.measurePreserving.map_eq]

end SphereMeasurePreserving

end LinearIsometryEquiv

section OrientedLineGeometry

open Set Submodule
open scoped RealInnerProductSpace

/-- The space $\mathcal{L}(E) = \mathbb{S}(E) \times E$ of oriented line representatives in a
pseudometric space $E$ with a distinguished origin $0$, represented as pairs $(u, z)$ consisting of
a unit direction vector $u \in \mathbb{S}(E)$ and a basepoint representative $z \in E$. -/
abbrev OrientedLine (E : Type*) [PseudoMetricSpace E] [Zero E] : Type _ :=
  Metric.sphere (0 : E) 1 × E

namespace OrientedLine

section NormedGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- The unit direction vector $\mathrm{dir}(\ell) \in \mathbb{S}(E)$ of an oriented line $\ell$. -/
def dir (ℓ : OrientedLine E) : Metric.sphere (0 : E) 1 := ℓ.1

/-- Explicit first-projection formula for `OrientedLine.dir`. -/
lemma dir_def (ℓ : OrientedLine E) : ℓ.dir = ℓ.1 := rfl

/-- The basepoint representative $\mathrm{base}(\ell) \in E$ of an oriented line $\ell$. -/
def base (ℓ : OrientedLine E) : E := ℓ.2

/-- Explicit second-projection formula for `OrientedLine.base`. -/
lemma base_def (ℓ : OrientedLine E) : ℓ.base = ℓ.2 := rfl

/-- Evaluates `OrientedLine.dir` on a pair `(u, z)`. -/
@[simp, grind =]
lemma dir_mk (u : Metric.sphere (0 : E) 1) (z : E) : dir (u, z) = u := rfl

/-- Evaluates `OrientedLine.base` on a pair `(u, z)`. -/
@[simp, grind =]
lemma base_mk (u : Metric.sphere (0 : E) 1) (z : E) : base (u, z) = z := rfl

/-- Reconstructing an oriented line from its direction and basepoint recovers the original line. -/
@[simp, grind =]
lemma mk_dir_base (ℓ : OrientedLine E) : (ℓ.dir, ℓ.base) = ℓ := rfl

/-- The direction vector of an oriented line has unit norm $\|\mathrm{dir}(\ell)\| = 1$. -/
lemma norm_dir (ℓ : OrientedLine E) : ‖(ℓ.dir : E)‖ = 1 :=
  norm_eq_of_mem_sphere ℓ.dir

/-- The direction vector of an oriented line is nonzero: $\mathrm{dir}(\ell) \neq 0$. -/
@[simp]
lemma dir_ne_zero (ℓ : OrientedLine E) : (ℓ.dir : E) ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

/-- The orientation reversal $\iota(u, z) = (-u, z)$ of an oriented line, negating its unit
direction vector while preserving its basepoint representative. -/
def reverse (ℓ : OrientedLine E) : OrientedLine E :=
  (-ℓ.dir, ℓ.base)

/-- Explicit pair formula for `OrientedLine.reverse`. -/
lemma reverse_def (ℓ : OrientedLine E) : ℓ.reverse = (-ℓ.dir, ℓ.base) := rfl

@[simp, grind =]
lemma dir_reverse (ℓ : OrientedLine E) : ℓ.reverse.dir = -ℓ.dir := rfl

@[simp, grind =]
lemma base_reverse (ℓ : OrientedLine E) : ℓ.reverse.base = ℓ.base := rfl

/-- Orientation reversal is involutive: $\iota(\iota(\ell)) = \ell$. -/
@[simp, grind =]
lemma reverse_reverse (ℓ : OrientedLine E) : ℓ.reverse.reverse = ℓ := by
  simp [reverse_def]

/-- The translation $\tau_v(\ell) = (u, z + v)$ of an oriented line $\ell = (u, z)$ by a vector
$v \in E$. -/
def translate (v : E) (ℓ : OrientedLine E) : OrientedLine E :=
  (ℓ.dir, ℓ.base + v)

/-- Explicit pair formula for `OrientedLine.translate`. -/
lemma translate_def (v : E) (ℓ : OrientedLine E) : ℓ.translate v = (ℓ.dir, ℓ.base + v) := rfl

@[simp, grind =]
lemma dir_translate (v : E) (ℓ : OrientedLine E) : (ℓ.translate v).dir = ℓ.dir := rfl

@[simp, grind =]
lemma base_translate (v : E) (ℓ : OrientedLine E) : (ℓ.translate v).base = ℓ.base + v := rfl

/-- Translating an oriented line by $0 \in E$ leaves it unchanged. -/
@[simp, grind =]
lemma translate_zero (ℓ : OrientedLine E) : ℓ.translate 0 = ℓ := by
  simp [translate_def]

/-- Sequential translations compose additively:
$\tau_{v_2}(\tau_{v_1}(\ell)) = \tau_{v_1 + v_2}(\ell)$. -/
@[simp, grind =]
lemma translate_translate (v₁ v₂ : E) (ℓ : OrientedLine E) :
    (ℓ.translate v₁).translate v₂ = ℓ.translate (v₁ + v₂) := by
  simp [translate_def, add_assoc]

end NormedGroup

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit direction vector $u = \mathrm{dir}(\ell)$ satisfies $\langle u, u \rangle = 1$. -/
@[grind =]
lemma inner_dir_self (ℓ : OrientedLine E) : ⟪(ℓ.dir : E), (ℓ.dir : E)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_dir, one_pow]

/-- The canonical orthogonal basepoint $\pi^\perp(\ell) = z - \langle u, z \rangle u$ of an
oriented line $\ell = (u, z)$, projecting its basepoint onto $(\mathbb{R} u)^\perp$. -/
def orthBase (ℓ : OrientedLine E) : E :=
  ℓ.base - ⟪(ℓ.dir : E), ℓ.base⟫ • (ℓ.dir : E)

/-- Explicit projection formula for `OrientedLine.orthBase`. -/
lemma orthBase_def (ℓ : OrientedLine E) :
    ℓ.orthBase = ℓ.base - ⟪(ℓ.dir : E), ℓ.base⟫ • (ℓ.dir : E) := rfl

/-- Evaluates `OrientedLine.orthBase` on a pair `(u, z)`. -/
lemma orthBase_mk (u : Metric.sphere (0 : E) 1) (z : E) :
    orthBase (u, z) = z - ⟪u.val, z⟫ • u.val := rfl

/-- The orthogonal basepoint $\pi^\perp(\ell)$ is orthogonal to $\mathrm{dir}(\ell)$:
$\langle u, \pi^\perp(\ell) \rangle = 0$. -/
@[simp, grind =]
lemma inner_dir_orthBase (ℓ : OrientedLine E) : ⟪(ℓ.dir : E), ℓ.orthBase⟫ = 0 := by
  rw [orthBase_def, inner_sub_right, inner_smul_right, inner_dir_self, mul_one, sub_self]

/-- The orthogonal basepoint $\pi^\perp(\ell)$ satisfies
$\langle \pi^\perp(\ell), u \rangle = 0$. -/
@[simp, grind =]
lemma inner_orthBase_dir (ℓ : OrientedLine E) : ⟪ℓ.orthBase, (ℓ.dir : E)⟫ = 0 := by
  rw [real_inner_comm, inner_dir_orthBase]

/-- The orthogonal basepoint $\pi^\perp(\ell)$ belongs to $(\mathbb{R} \cdot u)^\perp$. -/
lemma orthBase_mem_orthogonal (ℓ : OrientedLine E) : ℓ.orthBase ∈ (ℝ ∙ (ℓ.dir : E))ᗮ :=
  mem_orthogonal_singleton_iff_inner_right.mpr ℓ.inner_dir_orthBase

/-- The orthogonal basepoint $\pi^\perp(\ell)$ bundled as an element of the orthogonal hyperplane
$(\mathbb{R} \cdot u)^\perp$. -/
def orthBaseSubmodule (ℓ : OrientedLine E) : (ℝ ∙ (ℓ.dir : E))ᗮ :=
  ⟨ℓ.orthBase, ℓ.orthBase_mem_orthogonal⟩

/-- Explicit subtype formula for `OrientedLine.orthBaseSubmodule`. -/
lemma orthBaseSubmodule_def (ℓ : OrientedLine E) :
    ℓ.orthBaseSubmodule = ⟨ℓ.orthBase, ℓ.orthBase_mem_orthogonal⟩ := rfl

@[simp, grind =]
lemma coe_orthBaseSubmodule (ℓ : OrientedLine E) : (ℓ.orthBaseSubmodule : E) = ℓ.orthBase := rfl

/-- The orthogonal basepoint `OrientedLine.orthBase` coincides with `Submodule.starProjection` of
the basepoint onto $(\mathbb{R} \cdot u)^\perp$. -/
lemma orthBase_eq_starProjection (ℓ : OrientedLine E) :
    ℓ.orthBase = (ℝ ∙ (ℓ.dir : E))ᗮ.starProjection ℓ.base := by
  rw [starProjection_orthogonal_val, starProjection_unit_singleton ℝ ℓ.norm_dir, orthBase_def]

/-- Shifting the basepoint $z$ by $t u$ along the line direction leaves $\pi^\perp(u, z)$
unchanged. -/
@[simp, grind =]
lemma orthBase_add_smul_dir (u : Metric.sphere (0 : E) 1) (z : E) (t : ℝ) :
    orthBase (u, z + t • (u : E)) = orthBase (u, z) := by
  have hu : ⟪(u : E), (u : E)⟫ = 1 := inner_dir_self (u, z)
  simp only [orthBase_mk, inner_add_right, inner_smul_right, hu, mul_one, add_smul]
  abel

/-- Projecting $\pi^\perp(\ell)$ onto $(\mathbb{R} \cdot u)^\perp$ is idempotent:
$\pi^\perp(u, \pi^\perp(\ell)) = \pi^\perp(\ell)$. -/
@[simp, grind =]
lemma orthBase_orthBase (ℓ : OrientedLine E) : orthBase (ℓ.dir, ℓ.orthBase) = ℓ.orthBase := by
  rw [orthBase_mk, inner_dir_orthBase, zero_smul, sub_zero]

/-- The arc-length parameterization $\gamma_\ell(t) = \pi^\perp(\ell) + t u$ of an oriented line
$\ell = (u, z)$. -/
def param (ℓ : OrientedLine E) (t : ℝ) : E :=
  ℓ.orthBase + t • (ℓ.dir : E)

@[simp, grind =]
lemma param_apply (ℓ : OrientedLine E) (t : ℝ) : ℓ.param t = ℓ.orthBase + t • (ℓ.dir : E) := rfl

/-- Taking the inner product of $\gamma_\ell(t)$ with $u = \mathrm{dir}(\ell)$ recovers the
parameter $t$. -/
@[grind =]
lemma inner_dir_param (ℓ : OrientedLine E) (t : ℝ) : ⟪(ℓ.dir : E), ℓ.param t⟫ = t := by
  rw [param_apply, inner_add_right, inner_dir_orthBase, inner_smul_right, inner_dir_self, mul_one,
    zero_add]

/-- The orthogonal basepoint of $(u, \gamma_\ell(t))$ agrees with $\pi^\perp(\ell)$. -/
@[grind =]
lemma orthBase_param (ℓ : OrientedLine E) (t : ℝ) :
    orthBase (ℓ.dir, ℓ.param t) = ℓ.orthBase := by
  rw [param_apply, orthBase_add_smul_dir, orthBase_orthBase]

/-- The arc-length parameterization $t \mapsto \gamma_\ell(t)$ of an oriented line is injective. -/
lemma param_injective (ℓ : OrientedLine E) : Function.Injective ℓ.param := by
  intro t₁ t₂ h
  simpa only [inner_dir_param] using congr_arg (fun x : E ↦ ⟪(ℓ.dir : E), x⟫) h

/-- Equality of arc-length parameterized points on an oriented line reduces to parameter
equality. -/
@[grind =]
lemma param_inj (ℓ : OrientedLine E) {t₁ t₂ : ℝ} : ℓ.param t₁ = ℓ.param t₂ ↔ t₁ = t₂ :=
  ℓ.param_injective.eq_iff

/-- The geometric carrier $|\ell| = \{\pi^\perp(\ell) + t u \mid t \in \mathbb{R}\}$ of an oriented
line $\ell$ in $E$. -/
def carrier (ℓ : OrientedLine E) : Set E :=
  Set.range ℓ.param

/-- Explicit range formula for `OrientedLine.carrier`. -/
lemma carrier_def (ℓ : OrientedLine E) : ℓ.carrier = Set.range ℓ.param := rfl

/-- A point $x \in E$ lies in $|\ell|$ if and only if $x = \pi^\perp(\ell) + t u$ for some
$t \in \mathbb{R}$. -/
lemma mem_carrier_iff (ℓ : OrientedLine E) {x : E} :
    x ∈ ℓ.carrier ↔ ∃ t : ℝ, x = ℓ.orthBase + t • (ℓ.dir : E) := by
  simp [carrier_def, eq_comm]

/-- A point $x \in E$ lies in $|\ell|$ if and only if $x - \pi^\perp(\ell) \in \mathbb{R} \cdot u$.
-/
lemma mem_carrier_iff_sub_orthBase_mem_span (ℓ : OrientedLine E) {x : E} :
    x ∈ ℓ.carrier ↔ x - ℓ.orthBase ∈ ℝ ∙ (ℓ.dir : E) := by
  rw [mem_carrier_iff, mem_span_singleton]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht]; abel⟩, fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht, add_sub_cancel]⟩⟩

/-- A point $x \in E$ lies in $|\ell|$ if and only if $x - z \in \mathbb{R} \cdot u$, where
$z = \mathrm{base}(\ell)$. -/
lemma mem_carrier_iff_sub_base_mem_span (ℓ : OrientedLine E) {x : E} :
    x ∈ ℓ.carrier ↔ x - ℓ.base ∈ ℝ ∙ (ℓ.dir : E) := by
  rw [mem_carrier_iff_sub_orthBase_mem_span]
  have hsub : x - ℓ.orthBase = (x - ℓ.base) + ⟪(ℓ.dir : E), ℓ.base⟫ • (ℓ.dir : E) := by
    simp only [orthBase_def]; abel
  rw [hsub]
  exact Submodule.add_mem_iff_left _
    (Submodule.smul_mem _ ⟪(ℓ.dir : E), ℓ.base⟫ (Submodule.mem_span_singleton_self _))

/-- A point $x \in E$ lies in $|\ell|$ if and only if $\pi^\perp(u, x) = \pi^\perp(\ell)$, where
$u = \mathrm{dir}(\ell)$. -/
lemma mem_carrier_iff_orthBase_mk_eq (ℓ : OrientedLine E) {x : E} :
    x ∈ ℓ.carrier ↔ orthBase (ℓ.dir, x) = ℓ.orthBase := by
  rw [mem_carrier_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h ↦ ⟨⟪(ℓ.dir : E), x⟫, ?_⟩⟩
  · rw [ht, orthBase_add_smul_dir, orthBase_orthBase]
  · rw [← h, orthBase_mk, sub_add_cancel]

@[simp]
lemma orthBase_mem_carrier (ℓ : OrientedLine E) : ℓ.orthBase ∈ ℓ.carrier :=
  ⟨0, by simp⟩

@[simp]
lemma base_mem_carrier (ℓ : OrientedLine E) : ℓ.base ∈ ℓ.carrier := by
  rw [mem_carrier_iff_sub_base_mem_span, sub_self]
  exact Submodule.zero_mem _

/-- Every parameterized point $\gamma_\ell(t)$ lies in the geometric carrier $|\ell|$. -/
lemma param_mem_carrier (ℓ : OrientedLine E) (t : ℝ) : ℓ.param t ∈ ℓ.carrier :=
  ⟨t, rfl⟩

@[simp, grind =]
lemma carrier_add_smul_dir (u : Metric.sphere (0 : E) 1) (z : E) (t : ℝ) :
    carrier (u, z + t • (u : E)) = carrier (u, z) := by
  ext x; rw [mem_carrier_iff, mem_carrier_iff, orthBase_add_smul_dir, dir_mk, dir_mk]

@[simp, grind =]
lemma carrier_orthBase (ℓ : OrientedLine E) : carrier (ℓ.dir, ℓ.orthBase) = ℓ.carrier := by
  ext x; rw [mem_carrier_iff, mem_carrier_iff, orthBase_orthBase, dir_mk]

/-- Reversing orientation leaves the orthogonal basepoint $\pi^\perp(\ell)$ unchanged. -/
@[simp, grind =]
lemma orthBase_reverse (ℓ : OrientedLine E) : ℓ.reverse.orthBase = ℓ.orthBase := by
  simp [reverse_def, orthBase_def]

/-- Reversing orientation negates the arc-length parameter: $\gamma_{\iota(\ell)}(t) =
\gamma_\ell(-t)$. -/
@[grind =]
lemma param_reverse (ℓ : OrientedLine E) (t : ℝ) : ℓ.reverse.param t = ℓ.param (-t) := by
  simp [reverse_def, orthBase_def]

/-- Reversing orientation preserves the geometric carrier $|\ell|$. -/
@[simp, grind =]
lemma carrier_reverse (ℓ : OrientedLine E) : ℓ.reverse.carrier = ℓ.carrier := by
  ext x; simp only [carrier_def, mem_range, param_reverse]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by simpa using ht⟩⟩

/-- Translating an oriented line by $v \in E$ shifts $\pi^\perp(\ell)$ by $\pi^\perp(u, v)$. -/
@[simp, grind =]
lemma orthBase_translate (v : E) (ℓ : OrientedLine E) :
    (ℓ.translate v).orthBase = ℓ.orthBase + orthBase (ℓ.dir, v) := by
  simp only [translate_def, orthBase_def, dir_mk, base_mk, inner_add_right, add_smul]; abel

/-- The carrier of a translated oriented line is the translate of its carrier by $v \in E$. -/
@[simp, grind =]
lemma carrier_translate (v : E) (ℓ : OrientedLine E) :
    (ℓ.translate v).carrier = (· + v) '' ℓ.carrier := by
  ext x
  have hmem : x ∈ (ℓ.translate v).carrier ↔ x - v ∈ ℓ.carrier := by
    rw [mem_carrier_iff_sub_base_mem_span, mem_carrier_iff_sub_base_mem_span]
    simp only [translate_def, dir_mk, base_mk, sub_add_eq_sub_sub, sub_right_comm]
  rw [hmem, mem_image]
  exact ⟨fun hx ↦ ⟨x - v, hx, sub_add_cancel x v⟩,
    fun ⟨y, hy, hxy⟩ ↦ hxy ▸ (add_sub_cancel_right y v).symm ▸ hy⟩

/-- The induced action of a linear isometric equivalence $U : E \simeq_{\mathrm{li}} E$ on an
oriented line $\ell = (u, z)$, sending it to $(U u, U z)$. -/
def mapLinearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (ℓ : OrientedLine E) : OrientedLine E :=
  (U.unitSphereIsometryEquiv ℓ.dir, U ℓ.base)

/-- Explicit pair formula for `OrientedLine.mapLinearIsometryEquiv`. -/
lemma mapLinearIsometryEquiv_def (U : E ≃ₗᵢ[ℝ] E) (ℓ : OrientedLine E) :
    ℓ.mapLinearIsometryEquiv U = (U.unitSphereIsometryEquiv ℓ.dir, U ℓ.base) := rfl

@[simp, grind =]
lemma dir_mapLinearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (ℓ : OrientedLine E) :
    (ℓ.mapLinearIsometryEquiv U).dir = U.unitSphereIsometryEquiv ℓ.dir := rfl

@[simp, grind =]
lemma base_mapLinearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (ℓ : OrientedLine E) :
    (ℓ.mapLinearIsometryEquiv U).base = U ℓ.base := rfl

@[simp, grind =]
lemma mapLinearIsometryEquiv_refl (ℓ : OrientedLine E) :
    ℓ.mapLinearIsometryEquiv (LinearIsometryEquiv.refl ℝ E) = ℓ := by
  simp [mapLinearIsometryEquiv_def]; rfl

@[simp, grind =]
lemma mapLinearIsometryEquiv_trans (U V : E ≃ₗᵢ[ℝ] E) (ℓ : OrientedLine E) :
    ℓ.mapLinearIsometryEquiv (U.trans V) =
      (ℓ.mapLinearIsometryEquiv U).mapLinearIsometryEquiv V := by
  ext <;> simp [mapLinearIsometryEquiv_def]

/-- Orthogonal basepoints are equivariant under linear isometric equivalences. -/
@[simp, grind =]
lemma orthBase_mapLinearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (ℓ : OrientedLine E) :
    (ℓ.mapLinearIsometryEquiv U).orthBase = U ℓ.orthBase := by
  simp [mapLinearIsometryEquiv_def, orthBase_def, map_sub, map_smul, U.inner_map_map]

/-- Arc-length parameterizations are equivariant under linear isometric equivalences. -/
@[grind =]
lemma param_mapLinearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (ℓ : OrientedLine E) (t : ℝ) :
    (ℓ.mapLinearIsometryEquiv U).param t = U (ℓ.param t) := by
  rw [param_apply, param_apply, orthBase_mapLinearIsometryEquiv, dir_mapLinearIsometryEquiv,
    U.coe_unitSphereIsometryEquiv_apply, map_add, map_smul]

/-- The geometric carrier of $U \cdot \ell$ is the image of $|\ell|$ under $U$. -/
@[simp, grind =]
lemma carrier_mapLinearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) (ℓ : OrientedLine E) :
    (ℓ.mapLinearIsometryEquiv U).carrier = U '' ℓ.carrier := by
  ext x; simp only [carrier_def, mem_range, param_mapLinearIsometryEquiv, mem_image]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨ℓ.param t, ⟨t, rfl⟩, ht⟩, fun ⟨_, ⟨t, rfl⟩, ht⟩ ↦ ⟨t, ht⟩⟩

end InnerProduct

end OrientedLine

end OrientedLineGeometry

section KinematicMeasure

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace OrientedLine

section TopologicalInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (E) in
/-- The fundamental domain $\mathcal{F}_E = \{\ell \in \mathcal{L}(E) \mid \langle u, z \rangle \in
[0, 1)\}$ normalizing the basepoint coordinate along the line direction to a half-open unit
interval. -/
def kinematicFundDomain : Set (OrientedLine E) :=
  {ℓ : OrientedLine E | ⟪(ℓ.dir : E), ℓ.base⟫ ∈ Set.Ico (0 : ℝ) 1}

variable (E) in
/-- Explicit set-builder formula for `OrientedLine.kinematicFundDomain`. -/
lemma kinematicFundDomain_def :
    kinematicFundDomain E = {ℓ : OrientedLine E | ⟪(ℓ.dir : E), ℓ.base⟫ ∈ Set.Ico (0 : ℝ) 1} := rfl

/-- Membership characterization for `OrientedLine.kinematicFundDomain`. -/
@[simp, grind =]
lemma mem_kinematicFundDomain_iff {ℓ : OrientedLine E} :
    ℓ ∈ kinematicFundDomain E ↔ ⟪(ℓ.dir : E), ℓ.base⟫ ∈ Set.Ico (0 : ℝ) 1 :=
  Iff.rfl

@[simp, grind =]
lemma preimage_mk_kinematicFundDomain (u : Metric.sphere (0 : E) 1) :
    Prod.mk u ⁻¹' kinematicFundDomain E = {z : E | ⟪u.val, z⟫ ∈ Set.Ico (0 : ℝ) 1} := rfl

/-- The homeomorphism of $\mathcal{L}(E)$ induced by a linear isometric equivalence
$U : E \simeq_{\mathrm{li}} E$, acting diagonally as $(u, z) \mapsto (U u, U z)$. -/
def homeomorphLinearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) : OrientedLine E ≃ₜ OrientedLine E :=
  U.unitSphereIsometryEquiv.toHomeomorph.prodCongr U.toHomeomorph

/-- Explicit product-homeomorphism formula for `OrientedLine.homeomorphLinearIsometryEquiv`. -/
lemma homeomorphLinearIsometryEquiv_def (U : E ≃ₗᵢ[ℝ] E) :
    homeomorphLinearIsometryEquiv U =
      U.unitSphereIsometryEquiv.toHomeomorph.prodCongr U.toHomeomorph := rfl

@[simp, grind =]
lemma homeomorphLinearIsometryEquiv_apply (U : E ≃ₗᵢ[ℝ] E) (ℓ : OrientedLine E) :
    homeomorphLinearIsometryEquiv U ℓ = ℓ.mapLinearIsometryEquiv U := rfl

@[simp, grind =]
lemma homeomorphLinearIsometryEquiv_symm_apply (U : E ≃ₗᵢ[ℝ] E) (ℓ : OrientedLine E) :
    (homeomorphLinearIsometryEquiv U).symm ℓ = ℓ.mapLinearIsometryEquiv U.symm := by
  ext <;> simp [homeomorphLinearIsometryEquiv_def, mapLinearIsometryEquiv_def, dir_def, base_def]

@[simp, grind =]
lemma homeomorphLinearIsometryEquiv_refl :
    homeomorphLinearIsometryEquiv (LinearIsometryEquiv.refl ℝ E) =
      Homeomorph.refl (OrientedLine E) := by
  ext ℓ <;> simp

@[simp, grind =]
lemma homeomorphLinearIsometryEquiv_trans (U V : E ≃ₗᵢ[ℝ] E) :
    homeomorphLinearIsometryEquiv (U.trans V) =
      (homeomorphLinearIsometryEquiv U).trans (homeomorphLinearIsometryEquiv V) := by
  ext ℓ <;> simp

/-- The fundamental domain $\mathcal{F}_E$ is invariant under preimage by
`OrientedLine.homeomorphLinearIsometryEquiv`. -/
@[simp, grind =]
lemma preimage_homeomorphLinearIsometryEquiv_kinematicFundDomain (U : E ≃ₗᵢ[ℝ] E) :
    homeomorphLinearIsometryEquiv U ⁻¹' kinematicFundDomain E = kinematicFundDomain E := by
  ext ℓ; simp [mapLinearIsometryEquiv_def, U.inner_map_map]

/-- For each $v \in E$, the homeomorphism of $\mathcal{L}(E)$ that translates the basepoint of
$\ell = (u, z)$ by the orthogonal projection $\pi^\perp(u, v) \in (\mathbb{R} \cdot u)^\perp$. -/
def translateOrthHomeomorph (v : E) : OrientedLine E ≃ₜ OrientedLine E where
  toFun ℓ := (ℓ.1, ℓ.2 + orthBase (ℓ.1, v))
  invFun ℓ := (ℓ.1, ℓ.2 - orthBase (ℓ.1, v))
  left_inv ℓ := by ext <;> simp
  right_inv ℓ := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (continuous_const.sub
    ((Continuous.inner (continuous_subtypeVal.comp continuous_fst) continuous_const).smul
      (continuous_subtypeVal.comp continuous_fst))))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (continuous_const.sub
    ((Continuous.inner (continuous_subtypeVal.comp continuous_fst) continuous_const).smul
      (continuous_subtypeVal.comp continuous_fst))))

@[simp, grind =]
lemma translateOrthHomeomorph_apply (v : E) (ℓ : OrientedLine E) :
    translateOrthHomeomorph v ℓ = (ℓ.dir, ℓ.base + orthBase (ℓ.dir, v)) := rfl

@[simp, grind =]
lemma translateOrthHomeomorph_symm_apply (v : E) (ℓ : OrientedLine E) :
    (translateOrthHomeomorph v).symm ℓ = (ℓ.dir, ℓ.base - orthBase (ℓ.dir, v)) := rfl

@[simp, grind =]
lemma translateOrthHomeomorph_zero :
    translateOrthHomeomorph (0 : E) = Homeomorph.refl (OrientedLine E) := by
  ext ℓ <;> simp [orthBase_mk, dir_def, base_def]

@[simp, grind =]
lemma translateOrthHomeomorph_add (v₁ v₂ : E) :
    translateOrthHomeomorph (v₁ + v₂) =
      (translateOrthHomeomorph v₁).trans (translateOrthHomeomorph v₂) := by
  ext ℓ
  · rfl
  · simp only [Homeomorph.trans_apply, translateOrthHomeomorph_apply, dir_mk, base_mk,
      orthBase_mk, inner_add_right, add_smul]
    abel

/-- The fundamental domain $\mathcal{F}_E$ is invariant under preimage by
`OrientedLine.translateOrthHomeomorph`. -/
@[simp, grind =]
lemma preimage_translateOrthHomeomorph_kinematicFundDomain (v : E) :
    translateOrthHomeomorph v ⁻¹' kinematicFundDomain E = kinematicFundDomain E := by
  ext ℓ
  have h0 : ⟪(ℓ.dir : E), orthBase (ℓ.dir, v)⟫ = 0 := inner_dir_orthBase (ℓ.dir, v)
  simp [inner_add_right, h0]

end TopologicalInvariance

section BorelIsometryEquivariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Borel measurable equivalence on $\mathcal{L}(E)$ induced by a linear isometric equivalence
$U : E \simeq_{\mathrm{li}} E$. -/
def equivLinearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) : OrientedLine E ≃ᵐ OrientedLine E :=
  U.sphereMeasurableEquiv.prodCongr U.toMeasurableEquiv

/-- Explicit product-measurable-equivalence formula for `OrientedLine.equivLinearIsometryEquiv`. -/
lemma equivLinearIsometryEquiv_def (U : E ≃ₗᵢ[ℝ] E) :
    equivLinearIsometryEquiv U = U.sphereMeasurableEquiv.prodCongr U.toMeasurableEquiv := rfl

@[simp, grind =]
lemma equivLinearIsometryEquiv_apply (U : E ≃ₗᵢ[ℝ] E) (ℓ : OrientedLine E) :
    equivLinearIsometryEquiv U ℓ = ℓ.mapLinearIsometryEquiv U := rfl

@[simp, grind =]
lemma equivLinearIsometryEquiv_symm_apply (U : E ≃ₗᵢ[ℝ] E) (ℓ : OrientedLine E) :
    (equivLinearIsometryEquiv U).symm ℓ = ℓ.mapLinearIsometryEquiv U.symm := by
  rw [MeasurableEquiv.symm_apply_eq, equivLinearIsometryEquiv_apply, ← mapLinearIsometryEquiv_trans,
    LinearIsometryEquiv.symm_trans_self, mapLinearIsometryEquiv_refl]

@[simp, grind =]
lemma equivLinearIsometryEquiv_refl :
    equivLinearIsometryEquiv (LinearIsometryEquiv.refl ℝ E) =
      MeasurableEquiv.refl (OrientedLine E) := by
  ext ℓ <;> simp

@[simp, grind =]
lemma equivLinearIsometryEquiv_trans (U V : E ≃ₗᵢ[ℝ] E) :
    equivLinearIsometryEquiv (U.trans V) =
      (equivLinearIsometryEquiv U).trans (equivLinearIsometryEquiv V) := by
  ext ℓ <;> simp

/-- The fundamental domain $\mathcal{F}_E$ is invariant under preimage by
`OrientedLine.equivLinearIsometryEquiv`. -/
@[simp, grind =]
lemma preimage_equivLinearIsometryEquiv_kinematicFundDomain (U : E ≃ₗᵢ[ℝ] E) :
    equivLinearIsometryEquiv U ⁻¹' kinematicFundDomain E = kinematicFundDomain E := by
  ext ℓ; simp [mapLinearIsometryEquiv_def, U.inner_map_map]

end BorelIsometryEquivariance

section MeasureInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- For each $v \in E$, the Borel measurable equivalence on $\mathcal{L}(E)$ induced by
`OrientedLine.translateOrthHomeomorph`. -/
def translateOrthEquiv (v : E) : OrientedLine E ≃ᵐ OrientedLine E :=
  (translateOrthHomeomorph v).toMeasurableEquiv

/-- Explicit `Homeomorph.toMeasurableEquiv` formula for `OrientedLine.translateOrthEquiv`. -/
lemma translateOrthEquiv_def (v : E) :
    translateOrthEquiv v = (translateOrthHomeomorph v).toMeasurableEquiv := rfl

@[simp, grind =]
lemma translateOrthEquiv_apply (v : E) (ℓ : OrientedLine E) :
    translateOrthEquiv v ℓ = (ℓ.dir, ℓ.base + orthBase (ℓ.dir, v)) := rfl

@[simp, grind =]
lemma translateOrthEquiv_symm_apply (v : E) (ℓ : OrientedLine E) :
    (translateOrthEquiv v).symm ℓ = (ℓ.dir, ℓ.base - orthBase (ℓ.dir, v)) := rfl

@[simp, grind =]
lemma translateOrthEquiv_zero :
    translateOrthEquiv (0 : E) = MeasurableEquiv.refl (OrientedLine E) := by
  ext ℓ <;> simp [orthBase_mk, dir_def, base_def]

@[simp, grind =]
lemma translateOrthEquiv_add (v₁ v₂ : E) :
    translateOrthEquiv (v₁ + v₂) =
      (translateOrthEquiv v₁).trans (translateOrthEquiv v₂) := by
  ext ℓ
  · rfl
  · simp only [MeasurableEquiv.trans_apply, translateOrthEquiv_apply, dir_mk, base_mk,
      orthBase_mk, inner_add_right, add_smul]
    abel

/-- Decomposes translation by $v \in E$ into `OrientedLine.translateOrthEquiv` followed by a scalar
shift $\langle u, v \rangle u$ along the line direction $u$. -/
lemma translate_eq_translateOrthEquiv_add_smul (v : E) (ℓ : OrientedLine E) :
    ℓ.translate v =
      ((translateOrthEquiv v ℓ).dir,
        (translateOrthEquiv v ℓ).base +
          ⟪((translateOrthEquiv v ℓ).dir : E), v⟫ • ((translateOrthEquiv v ℓ).dir : E)) := by
  ext
  · rfl
  · simp only [translate_def, translateOrthEquiv_apply, dir_mk, base_mk, orthBase_mk]; abel

/-- Applying `OrientedLine.translateOrthEquiv` yields the same geometric carrier as
`OrientedLine.translate`. -/
@[grind =]
lemma carrier_translateOrthEquiv (v : E) (ℓ : OrientedLine E) :
    (translateOrthEquiv v ℓ).carrier = (ℓ.translate v).carrier := by
  rw [translate_eq_translateOrthEquiv_add_smul v ℓ, carrier_add_smul_dir, mk_dir_base]

/-- The fundamental domain $\mathcal{F}_E$ is invariant under preimage by
`OrientedLine.translateOrthEquiv`. -/
@[simp, grind =]
lemma preimage_translateOrthEquiv_kinematicFundDomain (v : E) :
    translateOrthEquiv v ⁻¹' kinematicFundDomain E = kinematicFundDomain E := by
  ext ℓ
  have h0 : ⟪(ℓ.dir : E), orthBase (ℓ.dir, v)⟫ = 0 := inner_dir_orthBase (ℓ.dir, v)
  simp [inner_add_right, h0]

/-- The fundamental domain `OrientedLine.kinematicFundDomain` is a Borel measurable subset of
$\mathcal{L}(E)$. -/
lemma measurableSet_kinematicFundDomain : MeasurableSet (kinematicFundDomain E) :=
  (Continuous.inner (continuous_subtypeVal.comp continuous_fst) continuous_snd).measurable
    measurableSet_Ico

variable (E) in
/-- The kinematic measure $\mu_{\mathrm{kin}}$ on the space of oriented lines $\mathcal{L}(E)$,
defined as the restriction of the product of spherical surface measure
`MeasureTheory.Measure.toSphere` and Lebesgue volume to `OrientedLine.kinematicFundDomain`. -/
noncomputable def kinematicMeasure : Measure (OrientedLine E) :=
  ((volume : Measure E).toSphere.prod (volume : Measure E)).restrict (kinematicFundDomain E)

variable (E) in
/-- Explicit restriction formula for `OrientedLine.kinematicMeasure`. -/
lemma kinematicMeasure_def :
    kinematicMeasure E =
      ((volume : Measure E).toSphere.prod (volume : Measure E)).restrict (kinematicFundDomain E) :=
  rfl

/-- Evaluates `OrientedLine.kinematicMeasure` on a Borel measurable subset $s \subseteq
\mathcal{L}(E)$ by intersecting with `OrientedLine.kinematicFundDomain`. -/
lemma kinematicMeasure_apply {s : Set (OrientedLine E)} (hs : MeasurableSet s) :
    kinematicMeasure E s =
      ((volume : Measure E).toSphere.prod (volume : Measure E)) (s ∩ kinematicFundDomain E) :=
  Measure.restrict_apply hs

/-- The kinematic measure `OrientedLine.kinematicMeasure` on $\mathcal{L}(E)$ is $\sigma$-finite. -/
instance instSigmaFiniteKinematicMeasure : SigmaFinite (kinematicMeasure E) := by
  rw [kinematicMeasure_def]
  infer_instance

/-- Every linear isometric equivalence $U : E \simeq_{\mathrm{li}} E$ preserves
`OrientedLine.kinematicMeasure`. -/
theorem measurePreserving_equivLinearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (equivLinearIsometryEquiv U) (kinematicMeasure E) (kinematicMeasure E) := by
  have hprod : MeasurePreserving (equivLinearIsometryEquiv U)
      ((volume : Measure E).toSphere.prod (volume : Measure E))
      ((volume : Measure E).toSphere.prod (volume : Measure E)) :=
    U.measurePreserving_sphereMeasurableEquiv.prod U.measurePreserving
  have hrest := hprod.restrict_preimage_emb
    (equivLinearIsometryEquiv U).measurableEmbedding (kinematicFundDomain E)
  rwa [preimage_equivLinearIsometryEquiv_kinematicFundDomain, ← kinematicMeasure_def] at hrest

/-- For every linear isometric equivalence $U : E \simeq_{\mathrm{li}} E$ and function
$F : \mathcal{L}(E) \to [0, \infty]$, the lower Lebesgue integral with respect to
`OrientedLine.kinematicMeasure` is invariant under `OrientedLine.mapLinearIsometryEquiv`. -/
theorem lintegral_kinematicMeasure_mapLinearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E)
    (F : OrientedLine E → ℝ≥0∞) :
    ∫⁻ ℓ, F (ℓ.mapLinearIsometryEquiv U) ∂kinematicMeasure E =
      ∫⁻ ℓ, F ℓ ∂kinematicMeasure E := by
  simpa only [equivLinearIsometryEquiv_apply] using
    (measurePreserving_equivLinearIsometryEquiv U).lintegral_comp_emb
      (equivLinearIsometryEquiv U).measurableEmbedding F

/-- Precomposing with `OrientedLine.mapLinearIsometryEquiv` preserves Bochner integrability with
respect to `OrientedLine.kinematicMeasure`. -/
theorem integrable_kinematicMeasure_mapLinearIsometryEquiv_iff {G : Type*} [NormedAddCommGroup G]
    (U : E ≃ₗᵢ[ℝ] E) {F : OrientedLine E → G} :
    Integrable (fun ℓ ↦ F (ℓ.mapLinearIsometryEquiv U)) (kinematicMeasure E) ↔
      Integrable F (kinematicMeasure E) :=
  (measurePreserving_equivLinearIsometryEquiv U).integrable_comp_emb
    (equivLinearIsometryEquiv U).measurableEmbedding

/-- For every linear isometric equivalence $U : E \simeq_{\mathrm{li}} E$ and Banach-space-valued
function $F : \mathcal{L}(E) \to G$, the Bochner integral with respect to
`OrientedLine.kinematicMeasure` is invariant under `OrientedLine.mapLinearIsometryEquiv`. -/
theorem integral_kinematicMeasure_mapLinearIsometryEquiv {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (U : E ≃ₗᵢ[ℝ] E) (F : OrientedLine E → G) :
    ∫ ℓ, F (ℓ.mapLinearIsometryEquiv U) ∂kinematicMeasure E =
      ∫ ℓ, F ℓ ∂kinematicMeasure E := by
  simpa only [equivLinearIsometryEquiv_apply] using
    (measurePreserving_equivLinearIsometryEquiv U).integral_comp
      (equivLinearIsometryEquiv U).measurableEmbedding F

/-- For every vector $v \in E$, the orthogonal-basepoint translation equivalence
`OrientedLine.translateOrthEquiv` preserves `OrientedLine.kinematicMeasure`. -/
theorem measurePreserving_translateOrthEquiv (v : E) :
    MeasurePreserving (translateOrthEquiv v) (kinematicMeasure E) (kinematicMeasure E) := by
  have hprod : MeasurePreserving (translateOrthEquiv v)
      ((volume : Measure E).toSphere.prod (volume : Measure E))
      ((volume : Measure E).toSphere.prod (volume : Measure E)) :=
    MeasurePreserving.skew_product (MeasurePreserving.id _) (translateOrthEquiv v).measurable.snd
      (Filter.Eventually.of_forall fun u ↦ map_add_right_eq_self volume (orthBase (u, v)))
  have hrest := hprod.restrict_preimage_emb
    (translateOrthEquiv v).measurableEmbedding (kinematicFundDomain E)
  rwa [preimage_translateOrthEquiv_kinematicFundDomain, ← kinematicMeasure_def] at hrest

/-- For every line-invariant function $F : \mathcal{L}(E) \to [0, \infty]$ satisfying
$F(u, z + t u) = F(u, z)$ and every translation vector $v \in E$, translating oriented lines by $v$
preserves the lower Lebesgue integral with respect to `OrientedLine.kinematicMeasure`. -/
theorem lintegral_kinematicMeasure_translate (v : E) {F : OrientedLine E → ℝ≥0∞}
    (hinv : ∀ (u : Metric.sphere (0 : E) 1) (z : E) (t : ℝ), F (u, z + t • (u : E)) = F (u, z)) :
    ∫⁻ ℓ, F (ℓ.translate v) ∂kinematicMeasure E =
      ∫⁻ ℓ, F ℓ ∂kinematicMeasure E := by
  have hF : ∀ ℓ : OrientedLine E, F (ℓ.translate v) = F (translateOrthEquiv v ℓ) := fun ℓ ↦ by
    rw [translate_eq_translateOrthEquiv_add_smul v ℓ, hinv, mk_dir_base]
  simp_rw [hF]
  exact (measurePreserving_translateOrthEquiv v).lintegral_comp_emb
    (translateOrthEquiv v).measurableEmbedding F

/-- For every line-invariant function $F : \mathcal{L}(E) \to G$ satisfying
$F(u, z + t u) = F(u, z)$ and every translation vector $v \in E$, translating oriented lines by $v$
preserves Bochner integrability with respect to `OrientedLine.kinematicMeasure`. -/
theorem integrable_kinematicMeasure_translate_iff {G : Type*} [NormedAddCommGroup G] (v : E)
    {F : OrientedLine E → G}
    (hinv : ∀ (u : Metric.sphere (0 : E) 1) (z : E) (t : ℝ), F (u, z + t • (u : E)) = F (u, z)) :
    Integrable (fun ℓ ↦ F (ℓ.translate v)) (kinematicMeasure E) ↔
      Integrable F (kinematicMeasure E) := by
  have hF : (fun ℓ : OrientedLine E ↦ F (ℓ.translate v)) = F ∘ translateOrthEquiv v :=
    funext fun ℓ ↦ by simp only [Function.comp_apply, translate_eq_translateOrthEquiv_add_smul v ℓ,
      hinv, mk_dir_base]
  rw [hF]
  exact (measurePreserving_translateOrthEquiv v).integrable_comp_emb
    (translateOrthEquiv v).measurableEmbedding

/-- For every line-invariant function $F : \mathcal{L}(E) \to G$ satisfying
$F(u, z + t u) = F(u, z)$ and every translation vector $v \in E$, translating oriented lines by $v$
preserves the Bochner integral with respect to `OrientedLine.kinematicMeasure`. -/
theorem integral_kinematicMeasure_translate {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (v : E) {F : OrientedLine E → G}
    (hinv : ∀ (u : Metric.sphere (0 : E) 1) (z : E) (t : ℝ), F (u, z + t • (u : E)) = F (u, z)) :
    ∫ ℓ, F (ℓ.translate v) ∂kinematicMeasure E =
      ∫ ℓ, F ℓ ∂kinematicMeasure E := by
  have hF : ∀ ℓ : OrientedLine E, F (ℓ.translate v) = F (translateOrthEquiv v ℓ) := fun ℓ ↦ by
    rw [translate_eq_translateOrthEquiv_add_smul v ℓ, hinv, mk_dir_base]
  simp_rw [hF]
  exact (measurePreserving_translateOrthEquiv v).integral_comp
    (translateOrthEquiv v).measurableEmbedding F

end MeasureInvariance

end OrientedLine

end KinematicMeasure

section EuclideanWitnesses

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace OrientedLine

/-- Over any nontrivial real normed space $E$, the space of oriented lines $\mathcal{L}(E)$ is
nontrivial. -/
theorem nontrivial (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    Nontrivial (OrientedLine E) := by
  obtain ⟨u, hu⟩ : (Metric.sphere (0 : E) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have : Nonempty (Metric.sphere (0 : E) 1) := ⟨⟨u, hu⟩⟩
  infer_instance

/-- Over any nontrivial finite-dimensional real inner product space $E$ with Borel $\sigma$-algebra,
the kinematic measure $\mu_{\mathrm{kin}}$ on $\mathcal{L}(E)$ is nonzero. -/
theorem kinematicMeasure_ne_zero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] :
    kinematicMeasure E ≠ 0 := by
  obtain ⟨u, hu⟩ : (Metric.sphere (0 : E) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  let U : Set (OrientedLine E) :=
    {ℓ : OrientedLine E | ⟪(ℓ.dir : E), ℓ.base⟫ ∈ Set.Ioo (0 : ℝ) 1}
  have hU_open : IsOpen U :=
    isOpen_Ioo.preimage
      (Continuous.inner (continuous_subtypeVal.comp continuous_fst) continuous_snd)
  have hU_ne : U.Nonempty := by
    refine ⟨(⟨u, hu⟩, (1 / 2 : ℝ) • u), ?_⟩
    have hu1 : ⟪u, u⟫ = 1 := inner_dir_self (⟨u, hu⟩, 0)
    simp only [U, Set.mem_ofPred_eq, dir_mk, base_mk, inner_smul_right, hu1, mul_one, Set.mem_Ioo]
    norm_num
  have hU_sub : U ⊆ kinematicFundDomain E := fun _ hℓ ↦ Ioo_subset_Ico_self hℓ
  intro hzero
  have h0 : kinematicMeasure E U = 0 := by simp [hzero]
  rw [kinematicMeasure_apply hU_open.measurableSet, inter_eq_self_of_subset_left hU_sub] at h0
  exact hU_open.measure_ne_zero ((volume : Measure E).toSphere.prod (volume : Measure E)) hU_ne h0

/-- Over a nontrivial finite-dimensional real inner product space $E$, the kinematic measure
`OrientedLine.kinematicMeasure` satisfies `NeZero`. -/
instance instNeZeroKinematicMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] :
    NeZero (kinematicMeasure E) :=
  ⟨kinematicMeasure_ne_zero E⟩

/-- The $i$-th standard unit basis vector $e_i$ in the $L^2$ Euclidean plane
`EuclideanSpace ℝ (Fin 2)`, bundled as an element of the unit circle. -/
noncomputable def stdUnitDir2 (i : Fin 2) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨EuclideanSpace.single i 1, by simp⟩

/-- Explicit subtype formula for `OrientedLine.stdUnitDir2`. -/
lemma stdUnitDir2_def (i : Fin 2) :
    stdUnitDir2 i = ⟨EuclideanSpace.single i 1, by simp⟩ := rfl

@[simp, grind =]
lemma coe_stdUnitDir2 (i : Fin 2) :
    (stdUnitDir2 i : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single i 1 := rfl

/-- The space of oriented lines in the $L^2$ Euclidean plane `EuclideanSpace ℝ (Fin 2)` is
nontrivial. -/
theorem nontrivial_euclideanSpace_fin_two :
    Nontrivial (OrientedLine (EuclideanSpace ℝ (Fin 2))) :=
  nontrivial (EuclideanSpace ℝ (Fin 2))

/-- In the $L^2$ Euclidean plane `EuclideanSpace ℝ (Fin 2)`, the oriented line
$(e_0, \frac{1}{2} e_0)$ lies in `OrientedLine.kinematicFundDomain`. -/
theorem half_smul_mem_kinematicFundDomain_euclideanSpace :
    (stdUnitDir2 0, (1 / 2 : ℝ) • (stdUnitDir2 0 : EuclideanSpace ℝ (Fin 2))) ∈
      kinematicFundDomain (EuclideanSpace ℝ (Fin 2)) := by
  rw [mem_kinematicFundDomain_iff, dir_mk, base_mk, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  norm_num

/-- In the $L^2$ Euclidean plane `EuclideanSpace ℝ (Fin 2)`, the oriented line $(e_0, e_0)$ does
not lie in `OrientedLine.kinematicFundDomain`. -/
theorem self_notMem_kinematicFundDomain_euclideanSpace :
    (stdUnitDir2 0, (stdUnitDir2 0 : EuclideanSpace ℝ (Fin 2))) ∉
      kinematicFundDomain (EuclideanSpace ℝ (Fin 2)) := by
  rw [mem_kinematicFundDomain_iff, dir_mk, base_mk,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  norm_num

/-- The kinematic measure on the space of oriented lines in the $L^2$ Euclidean plane
`EuclideanSpace ℝ (Fin 2)` is nonzero. -/
theorem kinematicMeasure_euclideanSpace_fin_two_ne_zero :
    kinematicMeasure (EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
  kinematicMeasure_ne_zero (EuclideanSpace ℝ (Fin 2))

end OrientedLine

end EuclideanWitnesses
