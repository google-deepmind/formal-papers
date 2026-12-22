module

public import PaperLib.Analysis.HomogeneousGroup.PolarDecomposition

/-!
# General Homogeneous Quasi-Norms and Polar Decomposition

This module provides the bundled predicate `HomogeneousGroup.IsHomogQuasiNorm`, origin-centered
quasi-balls/spheres (`originQuasiBall`, `closedQuasiBall`, `quasiSphere`, `unitQuasiSphere`), and
`HomogeneousGroup.quasiSphereMeasure` (the pullback
`Measure.comap Subtype.val (unitSphereMeasure N)` onto `unitQuasiSphere N`), delegating all
equivalence, compactness, volume-scaling, polar integration, and uniqueness theorems to
`PaperLib.Analysis.HomogeneousGroup.PolarDecomposition`.

## References

* Michael Ruzhansky, Anjali Shriwastawa, Bankteshwar Tiwari, *Hardy inequalities on metric
  measure spaces, IV: The case $p=1$*, arXiv:2212.07236 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace HomogeneousGroup

section QuasiBalls

variable {G : Type*}

/-- The open $N$-ball $B_N(r) := \{x \in G : N(x) < r\}$. -/
@[expose] def originQuasiBall (N : G → ℝ) (r : ℝ) : Set G := {x : G | N x < r}

/-- Definitional unfolding of `HomogeneousGroup.originQuasiBall`. -/
theorem originQuasiBall_def (N : G → ℝ) (r : ℝ) : originQuasiBall N r = {x : G | N x < r} := rfl

@[simp, grind =] theorem mem_quasiBall {N : G → ℝ} {r : ℝ} {x : G} :
    x ∈ originQuasiBall N r ↔ N x < r := Iff.rfl

/-- The closed $N$-ball $\overline{B}_N(r) := \{x \in G : N(x) \le r\}$. -/
@[expose] def closedQuasiBall (N : G → ℝ) (r : ℝ) : Set G := {x : G | N x ≤ r}

/-- Definitional unfolding of `HomogeneousGroup.closedQuasiBall`. -/
theorem closedQuasiBall_def (N : G → ℝ) (r : ℝ) : closedQuasiBall N r = {x : G | N x ≤ r} := rfl

@[simp, grind =] theorem mem_closedQuasiBall {N : G → ℝ} {r : ℝ} {x : G} :
    x ∈ closedQuasiBall N r ↔ N x ≤ r := Iff.rfl

/-- The $N$-sphere $\Sigma_N(r) := \{x \in G : N(x) = r\}$. -/
@[expose] def quasiSphere (N : G → ℝ) (r : ℝ) : Set G := {x : G | N x = r}

/-- Definitional unfolding of `HomogeneousGroup.quasiSphere`. -/
theorem quasiSphere_def (N : G → ℝ) (r : ℝ) : quasiSphere N r = {x : G | N x = r} := rfl

@[simp, grind =] theorem mem_quasiSphere {N : G → ℝ} {r : ℝ} {x : G} :
    x ∈ quasiSphere N r ↔ N x = r := Iff.rfl

/-- The unit $N$-sphere $\mathfrak{S}_N := \{x \in G : N(x) = 1\}$. -/
@[expose] def unitQuasiSphere (N : G → ℝ) : Set G := unitSphere N

/-- Definitional unfolding of `HomogeneousGroup.unitQuasiSphere`. -/
theorem unitQuasiSphere_def (N : G → ℝ) : unitQuasiSphere N = {x : G | N x = 1} := rfl

@[simp, grind =] theorem mem_unitQuasiSphere {N : G → ℝ} {x : G} :
    x ∈ unitQuasiSphere N ↔ N x = 1 := Iff.rfl

/-- The unit $N$-sphere `unitQuasiSphere N` coincides with `quasiSphere N 1`. -/
theorem unitQuasiSphere_eq_quasiSphere (N : G → ℝ) : unitQuasiSphere N = quasiSphere N 1 := rfl

end QuasiBalls

section GeneralQuasiNorm

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- A general **homogeneous quasi-norm** on a homogeneous group $G$: a continuous, nonnegative,
inversion-symmetric, positively $1$-homogeneous, definite gauge $N : G \to \mathbb{R}$. -/
structure IsHomogQuasiNorm (N : G → ℝ) : Prop where
  /-- Continuity of the quasi-norm $N : G \to \mathbb{R}$. -/
  continuous : Continuous N
  /-- Nonnegativity $N(x) \ge 0$ for all $x \in G$. -/
  nonneg : ∀ x, 0 ≤ N x
  /-- Inversion symmetry $N(x^{-1}) = N(x)$ for all $x \in G$. -/
  inv : ∀ x, N x⁻¹ = N x
  /-- Positive $1$-homogeneity $N(\delta_r x) = r N(x)$ for all $r > 0$ and $x \in G$. -/
  dilation : ∀ {r : ℝ}, 0 < r → ∀ x, N (dilation r x) = r * N x
  /-- Definiteness $N(x) = 0 \iff x = 1$. -/
  eq_zero_iff : ∀ {x}, N x = 0 ↔ x = 1

private theorem IsHomogQuasiNorm.toIsQuasiNorm {N : G → ℝ} (hN : IsHomogQuasiNorm N) :
    IsQuasiNorm N where
  continuous_norm := hN.continuous
  nonneg := hN.nonneg
  norm_inv := hN.inv
  norm_dilation := hN.dilation
  eq_zero_iff := hN.eq_zero_iff

/-- Characterization of `HomogeneousGroup.IsHomogQuasiNorm` by its five defining axioms. -/
theorem isQuasiNorm_iff {N : G → ℝ} :
    IsHomogQuasiNorm N ↔
      Continuous N ∧ (∀ x, 0 ≤ N x) ∧ (∀ x, N x⁻¹ = N x) ∧
        (∀ {r : ℝ}, 0 < r → ∀ x, N (dilation r x) = r * N x) ∧
        (∀ {x}, N x = 0 ↔ x = 1) :=
  ⟨fun h ↦ ⟨h.continuous, h.nonneg, h.inv, h.dilation, h.eq_zero_iff⟩,
    fun ⟨hc, hn, hi, hd, hz⟩ ↦ ⟨hc, hn, hi, hd, hz⟩⟩

section BasicLemmas

variable {N : G → ℝ} (hN : IsHomogQuasiNorm N)

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [HomogeneousGroup G] in
private lemma originQuasiBall_eq_quasiBall (r : ℝ) :
    originQuasiBall N r = quasiBall N 1 r := by ext x; simp

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [HomogeneousGroup G] in
private lemma closedQuasiBall_eq_closedBall (r : ℝ) :
    closedQuasiBall N r = closedBall N 1 r := by ext x; simp

include hN in
/-- A homogeneous quasi-norm vanishes at the identity element $1$. -/
theorem IsHomogQuasiNorm.map_one : N 1 = 0 := hN.eq_zero_iff.mpr rfl

include hN in
/-- A homogeneous quasi-norm is strictly positive away from the identity $1$. -/
theorem IsHomogQuasiNorm.pos_iff {x : G} : 0 < N x ↔ x ≠ 1 := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  exact IsQuasiNorm.pos_iff

include hN in
/-- A homogeneous quasi-norm is nonzero away from the identity $1$. -/
theorem IsHomogQuasiNorm.ne_zero_iff {x : G} : N x ≠ 0 ↔ x ≠ 1 := hN.eq_zero_iff.not

include hN in
/-- A homogeneous quasi-norm is Borel measurable. -/
theorem IsHomogQuasiNorm.measurable : Measurable N := hN.continuous.measurable

include hN in
/-- Degree-one homogeneity holds for every nonnegative dilation parameter $r \ge 0$. -/
theorem IsHomogQuasiNorm.dilation_nonneg {r : ℝ} (hr : 0 ≤ r) (x : G) :
    N (HomogeneousGroup.dilation r x) = r * N x := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  exact IsQuasiNorm.norm_dilation_nonneg hr x

include hN in
/-- Every open $N$-ball `originQuasiBall N r` is open. -/
theorem IsHomogQuasiNorm.isOpen_quasiBall (r : ℝ) : IsOpen (originQuasiBall N r) :=
  isOpen_lt hN.continuous continuous_const

include hN in
/-- Every open $N$-ball `originQuasiBall N r` is Borel measurable. -/
theorem IsHomogQuasiNorm.measurableSet_quasiBall (r : ℝ) : MeasurableSet (originQuasiBall N r) :=
  (hN.isOpen_quasiBall r).measurableSet

include hN in
/-- Every closed $N$-ball `closedQuasiBall N r` is closed. -/
theorem IsHomogQuasiNorm.isClosed_closedQuasiBall (r : ℝ) : IsClosed (closedQuasiBall N r) :=
  isClosed_le hN.continuous continuous_const

include hN in
/-- Every closed $N$-ball `closedQuasiBall N r` is Borel measurable. -/
theorem IsHomogQuasiNorm.measurableSet_closedQuasiBall (r : ℝ) :
    MeasurableSet (closedQuasiBall N r) :=
  (hN.isClosed_closedQuasiBall r).measurableSet

include hN in
/-- Every $N$-sphere `quasiSphere N r` is closed. -/
theorem IsHomogQuasiNorm.isClosed_quasiSphere (r : ℝ) : IsClosed (quasiSphere N r) :=
  isClosed_eq hN.continuous continuous_const

include hN in
/-- Every $N$-sphere `quasiSphere N r` is Borel measurable. -/
theorem IsHomogQuasiNorm.measurableSet_quasiSphere (r : ℝ) : MeasurableSet (quasiSphere N r) :=
  (hN.isClosed_quasiSphere r).measurableSet

include hN in
/-- The unit $N$-sphere `unitQuasiSphere N` is closed. -/
theorem IsHomogQuasiNorm.isClosed_unitQuasiSphere : IsClosed (unitQuasiSphere N) :=
  hN.isClosed_quasiSphere 1

include hN in
/-- The unit $N$-sphere `unitQuasiSphere N` is Borel measurable. -/
theorem IsHomogQuasiNorm.measurableSet_unitQuasiSphere : MeasurableSet (unitQuasiSphere N) :=
  hN.isClosed_unitQuasiSphere.measurableSet

include hN in
/-- Positive dilation scales open $N$-balls: $\delta_r(B_N(s)) = B_N(r s)$. -/
theorem IsHomogQuasiNorm.dilation_image_quasiBall {r : ℝ} (hr : 0 < r) (s : ℝ) :
    HomogeneousGroup.dilation r '' originQuasiBall N s = originQuasiBall N (r * s) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; rw [mem_quasiBall, hN.dilation hr]
    exact mul_lt_mul_of_pos_left hx hr
  · intro hy; refine ⟨HomogeneousGroup.dilation r⁻¹ y, ?_, dilation_dilation_inv hr y⟩
    rw [mem_quasiBall, hN.dilation (inv_pos.mpr hr)]
    exact (inv_mul_lt_iff₀ hr).mpr hy

include hN in
/-- Positive dilation scales closed $N$-balls:
$\delta_r(\overline{B}_N(s)) = \overline{B}_N(r s)$. -/
theorem IsHomogQuasiNorm.dilation_image_closedQuasiBall {r : ℝ} (hr : 0 < r) (s : ℝ) :
    HomogeneousGroup.dilation r '' closedQuasiBall N s = closedQuasiBall N (r * s) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; rw [mem_closedQuasiBall, hN.dilation hr]
    exact mul_le_mul_of_nonneg_left hx hr.le
  · intro hy; refine ⟨HomogeneousGroup.dilation r⁻¹ y, ?_, dilation_dilation_inv hr y⟩
    rw [mem_closedQuasiBall, hN.dilation (inv_pos.mpr hr)]
    exact (inv_mul_le_iff₀ hr).mpr hy

include hN in
/-- Positive dilation scales $N$-spheres: $\delta_r(\Sigma_N(s)) = \Sigma_N(r s)$. -/
theorem IsHomogQuasiNorm.dilation_image_quasiSphere {r : ℝ} (hr : 0 < r) (s : ℝ) :
    HomogeneousGroup.dilation r '' quasiSphere N s = quasiSphere N (r * s) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; rw [mem_quasiSphere, hN.dilation hr, mem_quasiSphere.mp hx]
  · intro hy; refine ⟨HomogeneousGroup.dilation r⁻¹ y, ?_, dilation_dilation_inv hr y⟩
    rw [mem_quasiSphere, hN.dilation (inv_pos.mpr hr), mem_quasiSphere.mp hy,
      inv_mul_cancel_left₀ hr.ne']

/-! ### Equivalence with `homNorm`, Compactness, Quasi-Triangle Inequality, and Volume Scaling -/

include hN in
/-- **Two-sided equivalence of homogeneous quasi-norms**: there exist $0 < c_1 \le c_2$ with
$c_1 |x| \le N(x) \le c_2 |x|$ for all $x \in G$. -/
theorem IsHomogQuasiNorm.exists_pos_le_and_le_homNorm :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x : G, c₁ * homNorm x ≤ N x ∧ N x ≤ c₂ * homNorm x := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  exact IsQuasiNorm.equiv_homNorm

include hN in
/-- Every closed $N$-ball `closedQuasiBall N r` is compact. -/
theorem IsHomogQuasiNorm.isCompact_closedQuasiBall (r : ℝ) : IsCompact (closedQuasiBall N r) := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  exact IsQuasiNorm.isCompact_closedBall r

include hN in
/-- Every $N$-sphere `quasiSphere N r` is compact. -/
theorem IsHomogQuasiNorm.isCompact_quasiSphere (r : ℝ) : IsCompact (quasiSphere N r) := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  exact isCompact_sphere N r

include hN in
/-- The unit $N$-sphere `unitQuasiSphere N` is compact. -/
theorem IsHomogQuasiNorm.isCompact_unitQuasiSphere : IsCompact (unitQuasiSphere N) :=
  hN.isCompact_quasiSphere 1

include hN in
/-- **Automatic quasi-triangle inequality**: every continuous homogeneous quasi-norm satisfies
$N(x y) \le C (N(x) + N(y))$ for some uniform $C \ge 1$. -/
theorem IsHomogQuasiNorm.exists_quasiTriangle :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : G, N (x * y) ≤ C * (N x + N y) := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  exact IsQuasiNorm.exists_quasiTriangleConst

include hN in
/-- On a nontrivial homogeneous group, the unit $N$-sphere `unitQuasiSphere N` is nonempty. -/
theorem IsHomogQuasiNorm.unitQuasiSphere_nonempty [Nontrivial G] :
    (unitQuasiSphere N).Nonempty := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  exact unitSphere_nonempty N

include hN in
/-- Every open $N$-ball of positive radius has strictly positive Haar measure. -/
theorem IsHomogQuasiNorm.haarMeasure_quasiBall_pos {r : ℝ} (hr : 0 < r) :
    0 < haarMeasure G (originQuasiBall N r) :=
  (hN.isOpen_quasiBall r).measure_pos (haarMeasure G) ⟨1, by simpa [hN.map_one] using hr⟩

include hN in
/-- Every closed $N$-ball has finite Haar measure. -/
theorem IsHomogQuasiNorm.haarMeasure_closedQuasiBall_lt_top (r : ℝ) :
    haarMeasure G (closedQuasiBall N r) < ⊤ :=
  (hN.isCompact_closedQuasiBall r).measure_lt_top

include hN in
/-- Exact Haar volume scaling for open $N$-balls: $\mu(B_N(r)) = r^Q \mu(B_N(1))$. -/
theorem IsHomogQuasiNorm.haarMeasure_quasiBall {r : ℝ} (hr : 0 < r) :
    haarMeasure G (originQuasiBall N r) =
      ENNReal.ofReal (r ^ homDim G) * haarMeasure G (originQuasiBall N 1) := by
  rcases subsingleton_or_nontrivial G with _ | _
  · have hdim : dim G = 0 := by
      by_contra hne; exact not_nontrivial G (dim_pos_iff_nontrivial.mp (Nat.pos_of_ne_zero hne))
    have hQ : homDim G = 0 := by simp [homDim, hdim]
    rw [hQ, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    congr 1; ext x; rw [Subsingleton.elim x 1]; simp [hN.map_one, hr]
  · have : IsQuasiNorm N := hN.toIsQuasiNorm
    rw [originQuasiBall_eq_quasiBall, originQuasiBall_eq_quasiBall,
      _root_.HomogeneousGroup.haarMeasure_quasiBall N 1 hr,
      _root_.HomogeneousGroup.haarMeasure_quasiBall N 1 zero_lt_one,
      Real.one_rpow, div_eq_mul_inv, one_div,
      ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), mul_assoc]

include hN in
/-- For every $r > 0$, the open and closed $N$-balls have equal Haar measure. -/
theorem IsHomogQuasiNorm.haarMeasure_quasiBall_eq_closedQuasiBall {r : ℝ} (hr : 0 < r) :
    haarMeasure G (originQuasiBall N r) = haarMeasure G (closedQuasiBall N r) := by
  rcases subsingleton_or_nontrivial G with _ | _
  · congr 1; ext x; rw [Subsingleton.elim x 1]; simp [hN.map_one, hr, hr.le]
  · have : IsQuasiNorm N := hN.toIsQuasiNorm
    rw [originQuasiBall_eq_quasiBall, closedQuasiBall_eq_closedBall]
    exact _root_.HomogeneousGroup.haarMeasure_quasiBall_eq_closedBall N 1 hr

include hN in
/-- Exact Haar volume scaling for closed $N$-balls: $\mu(\overline{B}_N(r)) = r^Q \mu(B_N(1))$. -/
theorem IsHomogQuasiNorm.haarMeasure_closedQuasiBall {r : ℝ} (hr : 0 < r) :
    haarMeasure G (closedQuasiBall N r) =
      ENNReal.ofReal (r ^ homDim G) * haarMeasure G (originQuasiBall N 1) := by
  rw [← hN.haarMeasure_quasiBall_eq_closedQuasiBall hr, hN.haarMeasure_quasiBall hr]

end BasicLemmas

/-- On any nontrivial homogeneous group, the identity singleton $\{1\}$ has Haar measure zero. -/
theorem haarMeasure_singleton_one_eq_zero [Nontrivial G] :
    haarMeasure G ({1} : Set G) = 0 :=
  haarMeasure_singleton_one

section SphereAndHomeomorph

variable {N : G → ℝ} (hN : IsHomogQuasiNorm N)

include hN in
/-- On any nontrivial homogeneous group, every $N$-sphere $\Sigma_N(r)$ ($r \in \mathbb{R}$) has
Haar measure zero. -/
theorem IsHomogQuasiNorm.haarMeasure_quasiSphere_eq_zero [Nontrivial G] (r : ℝ) :
    haarMeasure G (quasiSphere N r) = 0 := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  rw [show quasiSphere N r = {y : G | N (1⁻¹ * y) = r} from by ext y; simp]
  exact _root_.HomogeneousGroup.haarMeasure_quasiSphere_eq_zero N 1 r

end SphereAndHomeomorph

/-- Joint continuity of the dilation action `(r, x) ↦ dilation r x` on `ℝ × G`. -/
theorem continuous_prod_dilation : Continuous (fun p : ℝ × G ↦ dilation p.1 p.2) :=
  continuous_dilation_prod

/-- **Polar homeomorphism** $(0, \infty) \times \mathfrak{S}_N \xrightarrow{\sim} G \setminus \{1\}$
sending $(r, y) \mapsto \delta_r(y)$ with inverse
$x \mapsto (N(x), \delta_{N(x)^{-1}}(x))$. -/
@[expose] noncomputable def IsHomogQuasiNorm.polarHomeomorph {N : G → ℝ}
    (hN : IsHomogQuasiNorm N) :
    (Ioi (0 : ℝ) × unitQuasiSphere N) ≃ₜ ({(1 : G)}ᶜ : Set G) where
  toFun p := ⟨HomogeneousGroup.dilation p.1.val p.2.val, fun h ↦ by
    have h0 := congrArg N h
    rw [hN.dilation p.1.property, mem_unitQuasiSphere.mp p.2.property, mul_one, hN.map_one] at h0
    exact p.1.property.ne' h0⟩
  invFun x := (⟨N x.val, hN.pos_iff.mpr x.property⟩, ⟨HomogeneousGroup.dilation
      (N x.val)⁻¹ x.val, by
    rw [mem_unitQuasiSphere, hN.dilation (inv_pos.mpr (hN.pos_iff.mpr x.property)),
      inv_mul_cancel₀ (hN.ne_zero_iff.mpr x.property)]⟩)
  left_inv p := by
    ext
    · change N (HomogeneousGroup.dilation p.1.val p.2.val) = p.1.val
      rw [hN.dilation p.1.property, mem_unitQuasiSphere.mp p.2.property, mul_one]
    · change HomogeneousGroup.dilation (N (HomogeneousGroup.dilation p.1.val p.2.val))⁻¹
        (HomogeneousGroup.dilation p.1.val p.2.val) = p.2.val
      rw [hN.dilation p.1.property, mem_unitQuasiSphere.mp p.2.property, mul_one]
      exact dilation_inv_dilation p.1.property p.2.val
  right_inv x := Subtype.ext (dilation_dilation_inv (hN.pos_iff.mpr x.property) x.val)
  continuous_toFun := by
    have : IsQuasiNorm N := hN.toIsQuasiNorm
    exact (IsQuasiNorm.polarHomeomorph N).continuous_toFun
  continuous_invFun := by
    have : IsQuasiNorm N := hN.toIsQuasiNorm
    exact (IsQuasiNorm.polarHomeomorph N).continuous_invFun

@[simp, grind =] theorem IsHomogQuasiNorm.polarHomeomorph_apply {N : G → ℝ}
    (hN : IsHomogQuasiNorm N) (p : Ioi (0 : ℝ) × unitQuasiSphere N) :
    (hN.polarHomeomorph p : G) = HomogeneousGroup.dilation p.1.val p.2.val := rfl

@[simp, grind =] theorem IsHomogQuasiNorm.polarHomeomorph_symm_apply_fst {N : G → ℝ}
    (hN : IsHomogQuasiNorm N) (x : ({(1 : G)}ᶜ : Set G)) :
    ((hN.polarHomeomorph.symm x).1 : ℝ) = N x.val := rfl

@[simp, grind =] theorem IsHomogQuasiNorm.polarHomeomorph_symm_apply_snd {N : G → ℝ}
    (hN : IsHomogQuasiNorm N) (x : ({(1 : G)}ᶜ : Set G)) :
    ((hN.polarHomeomorph.symm x).2 : G) = HomogeneousGroup.dilation (N x.val)⁻¹ x.val := rfl

/-- Explicit pair decomposition of `polarHomeomorph.symm x`. -/
theorem IsHomogQuasiNorm.polarHomeomorph_symm_apply {N : G → ℝ} (hN : IsHomogQuasiNorm N)
    (x : ({(1 : G)}ᶜ : Set G)) :
    hN.polarHomeomorph.symm x =
      (⟨N x.val, hN.pos_iff.mpr x.property⟩,
       ⟨HomogeneousGroup.dilation (N x.val)⁻¹ x.val, by
         rw [mem_unitQuasiSphere, hN.dilation (inv_pos.mpr (hN.pos_iff.mpr x.property)),
           inv_mul_cancel₀ (hN.ne_zero_iff.mpr x.property)]⟩) := rfl

end GeneralQuasiNorm

/-! ### Finite Radon Surface Measure and Polar Integration -/

section PolarMeasure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
variable {N : G → ℝ}

/-- The canonical **surface measure** $\sigma_N$ on the unit $N$-sphere $\mathfrak{S}_N$,
defined via `Measure.comap Subtype.val (unitSphereMeasure N)`. -/
@[expose] noncomputable def quasiSphereMeasure (_hN : IsHomogQuasiNorm N) :
    Measure (unitQuasiSphere N) :=
  Measure.comap (Subtype.val : unitQuasiSphere N → G) (unitSphereMeasure N)

private theorem measurable_angularProj (hN : IsHomogQuasiNorm N) :
    Measurable (fun x : ({(1 : G)}ᶜ : Set G) ↦ (hN.polarHomeomorph.symm x).2) :=
  (continuous_snd.comp hN.polarHomeomorph.symm.continuous).measurable

private theorem measurableSet_compl_one : MeasurableSet ({(1 : G)}ᶜ : Set G) := by
  have : T2Space G := t2Space G; exact isClosed_singleton.measurableSet.compl

/-- Characterization of `HomogeneousGroup.quasiSphereMeasure` via radial-cone pushforward. -/
theorem quasiSphereMeasure_def (hN : IsHomogQuasiNorm N) :
    quasiSphereMeasure hN =
      ENNReal.ofReal (homDim G) •
        Measure.map (fun x : ({(1 : G)}ᶜ : Set G) ↦ (hN.polarHomeomorph.symm x).2)
          (((haarMeasure G).restrict (closedQuasiBall N 1 \ {1})).comap Subtype.val) := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  have hemb := MeasurableEmbedding.subtypeVal (measurableSet_compl_one (G := G))
  ext E hE
  have hsub := unitSphereMeasure_comap_apply N (E := (E : Set (unitSphere N))) hE
  change (Measure.comap (Subtype.val : unitSphere N → G) (unitSphereMeasure N)) E = _
  rw [hsub, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_angularProj hN) hE, hemb.comap_apply,
    Measure.restrict_apply (hemb.measurableSet_image.mpr (hE.preimage (measurable_angularProj hN)))]
  congr 2; ext x; constructor
  · rintro ⟨hx0, hx1, ⟨y, hyE, hy_eq⟩⟩
    have hxne : x ≠ 1 := hN.pos_iff.mp hx0
    refine ⟨⟨⟨x, hxne⟩, ?_, rfl⟩, hx1, hxne⟩
    have hcoe : (hN.polarHomeomorph.symm ⟨x, hxne⟩).2 = y := Subtype.ext hy_eq.symm
    change (hN.polarHomeomorph.symm ⟨x, hxne⟩).2 ∈ E; rwa [hcoe]
  · rintro ⟨⟨⟨y, hyne⟩, hyE, rfl⟩, hy1, _⟩
    exact ⟨hN.pos_iff.mpr hyne, hy1, ⟨_, hyE, rfl⟩⟩

/-- Evaluation of `quasiSphereMeasure hN` on any Borel subset $E \subseteq \mathfrak{S}_N$ via its
unit cone $\{x \in G : 0 < N(x) \le 1,\, \delta_{N(x)^{-1}}(x) \in E\}$. -/
theorem quasiSphereMeasure_apply (hN : IsHomogQuasiNorm N) {E : Set (unitQuasiSphere N)}
    (hE : MeasurableSet E) :
    quasiSphereMeasure hN E =
      ENNReal.ofReal (homDim G) *
        haarMeasure G {x : G | 0 < N x ∧ N x ≤ 1 ∧ dilation (N x)⁻¹ x ∈ (Subtype.val '' E)} := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  exact unitSphereMeasure_comap_apply N hE

/-- `quasiSphereMeasure hN` is a finite Borel measure on `unitQuasiSphere N`. -/
theorem isFiniteMeasure_quasiSphereMeasure (hN : IsHomogQuasiNorm N) :
    IsFiniteMeasure (quasiSphereMeasure hN) := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  exact instIsFiniteMeasureUnitSphereMeasureComap N

/-- Typeclass instance registering finiteness of `quasiSphereMeasure hN`. -/
instance instIsFiniteMeasureQuasiSphereMeasure (hN : IsHomogQuasiNorm N) :
    IsFiniteMeasure (quasiSphereMeasure hN) := isFiniteMeasure_quasiSphereMeasure hN

/-- `quasiSphereMeasure hN` is a regular Borel (Radon) measure on `unitQuasiSphere N`. -/
theorem regular_quasiSphereMeasure (hN : IsHomogQuasiNorm N) :
    (quasiSphereMeasure hN).Regular := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  exact regular_unitSphereMeasure_comap N

/-- Total mass of `quasiSphereMeasure hN` on a nontrivial homogeneous group equals
$Q \cdot \mu(\overline{B}_N(1))$. -/
theorem quasiSphereMeasure_univ [Nontrivial G] (hN : IsHomogQuasiNorm N) :
    quasiSphereMeasure hN univ =
      ENNReal.ofReal (homDim G) * haarMeasure G (closedQuasiBall N 1) := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  have hu := unitSphereMeasure_comap_univ N
  change (Measure.comap (Subtype.val : unitSphere N → G) (unitSphereMeasure N)) univ = _
  rw [hu, unitSphereMeasure_univ_eq_quasiBall N,
    haarMeasure_quasiBall_eq_closedBall N 1 zero_lt_one, closedQuasiBall_eq_closedBall]

/-- Total mass of `quasiSphereMeasure hN` equals $Q \cdot \mu(B_N(1))$ when $G$ is nontrivial. -/
theorem quasiSphereMeasure_univ_eq_quasiBall [Nontrivial G] (hN : IsHomogQuasiNorm N) :
    quasiSphereMeasure hN univ =
      ENNReal.ofReal (homDim G) * haarMeasure G (originQuasiBall N 1) := by
  rw [quasiSphereMeasure_univ hN, hN.haarMeasure_quasiBall_eq_closedQuasiBall zero_lt_one]

/-- On a nontrivial homogeneous group, `quasiSphereMeasure hN` has strictly positive total mass. -/
theorem quasiSphereMeasure_univ_pos [Nontrivial G] (hN : IsHomogQuasiNorm N) :
    0 < quasiSphereMeasure hN univ := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  have hu := unitSphereMeasure_comap_univ N
  change 0 < (Measure.comap (Subtype.val : unitSphere N → G) (unitSphereMeasure N)) univ
  rw [hu]
  exact unitSphereMeasure_univ_pos N

/-- `quasiSphereMeasure hN` has finite total mass. -/
theorem quasiSphereMeasure_univ_ne_top (hN : IsHomogQuasiNorm N) :
    quasiSphereMeasure hN univ ≠ ⊤ :=
  (measure_lt_top (quasiSphereMeasure hN) univ).ne

/-- Measurability of the radial slice $r \mapsto \int_{\mathfrak{S}_N} f(\delta_r y)\,d\sigma_N(y)$
for any measurable $f : G \to [0, \infty]$. -/
theorem measurable_lintegral_dilation (hN : IsHomogQuasiNorm N) {f : G → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable
      (fun r : ℝ ↦ ∫⁻ y : unitQuasiSphere N, f (dilation r y.val) ∂quasiSphereMeasure hN) := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  exact measurable_lintegral_dilation_comap N hf

/-- A.e.-measurability on $(0, \infty)$ of the radial slice for any a.e.-measurable $f$. -/
theorem aemeasurable_lintegral_dilation [Nontrivial G] (hN : IsHomogQuasiNorm N) {f : G → ℝ≥0∞}
    (hf : AEMeasurable f (haarMeasure G)) :
    AEMeasurable (fun r : ℝ ↦ ∫⁻ y : unitQuasiSphere N, f (dilation r y.val) ∂quasiSphereMeasure hN)
      (volume.restrict (Ioi (0 : ℝ))) := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  exact aemeasurable_lintegral_dilation_comap N hf

/-- **Polar Lebesgue integration formula**: on any nontrivial homogeneous group $G$, for every
measurable $f : G \to [0, \infty]$,
$\int_G f\,d\mu =
  \int_0^\infty \bigl(\int_{\mathfrak{S}_N} f(\delta_r y)\,d\sigma_N(y)\bigr) r^{Q-1}\,dr$. -/
theorem lintegral_eq_polar_quasiSphere [Nontrivial G] (hN : IsHomogQuasiNorm N) {f : G → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂haarMeasure G =
      ∫⁻ r in Ioi (0 : ℝ),
        (∫⁻ y : unitQuasiSphere N, f (dilation r y.val) ∂quasiSphereMeasure hN) *
          ENNReal.ofReal (r ^ (homDim G - 1)) := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  exact lintegral_eq_polar_comap N hf

/-- Variant of `lintegral_eq_polar_quasiSphere` placing the radial Jacobian weight $r^{Q-1}$
inside the inner spherical integral. -/
theorem lintegral_eq_polar_quasiSphere' [Nontrivial G] (hN : IsHomogQuasiNorm N) {f : G → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂haarMeasure G =
      ∫⁻ r in Ioi (0 : ℝ),
        ∫⁻ y : unitQuasiSphere N,
          f (dilation r y.val) * ENNReal.ofReal (r ^ (homDim G - 1)) ∂quasiSphereMeasure hN := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  exact lintegral_eq_polar_comap' N hf

/-- **Polar $L^1$ integrability criterion**: for any normed space $F$, $f : G \to F$ is
Haar-integrable if and only if $(r, y) \mapsto r^{Q-1} f(\delta_r y)$ is integrable on
$(0, \infty) \times \mathfrak{S}_N$ with respect to $dr \otimes d\sigma_N$. -/
theorem integrable_iff_polar [Nontrivial G] (hN : IsHomogQuasiNorm N) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : G → F} :
    Integrable f (haarMeasure G) ↔
      Integrable (fun p : Ioi (0 : ℝ) × unitQuasiSphere N ↦
          p.1.val ^ (homDim G - 1) • f (dilation p.1.val p.2.val))
        ((volume.comap Subtype.val).prod (quasiSphereMeasure hN)) := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  exact integrable_iff_polar_comap N

/-- **Polar Bochner integration formula**: for any normed space $F$ and any integrable
$f \in L^1(G, \mu; F)$,
$\int_G f(x)\,d\mu(x) = \int_0^\infty r^{Q-1} \bullet
  \bigl(\int_{\mathfrak{S}_N} f(\delta_r y)\,d\sigma_N(y)\bigr)\,dr$. -/
theorem integral_eq_polar_quasiSphere [Nontrivial G] (hN : IsHomogQuasiNorm N) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : G → F} (hf : Integrable f (haarMeasure G)) :
    ∫ x, f x ∂haarMeasure G =
      ∫ r in Ioi (0 : ℝ), r ^ (homDim G - 1) •
        ∫ y : unitQuasiSphere N, f (dilation r y.val) ∂quasiSphereMeasure hN := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  exact integral_eq_polar_comap N hf

/-- Scalar real-valued version of `integral_eq_polar_quasiSphere`. -/
theorem integral_eq_polar_real [Nontrivial G] (hN : IsHomogQuasiNorm N) {f : G → ℝ}
    (hf : Integrable f (haarMeasure G)) :
    ∫ x, f x ∂haarMeasure G =
      ∫ r in Ioi (0 : ℝ),
        r ^ (homDim G - 1) *
          ∫ y : unitQuasiSphere N, f (dilation r y.val) ∂quasiSphereMeasure hN := by
  simpa only [smul_eq_mul] using integral_eq_polar_quasiSphere hN hf

/-- For $f \in L^1(G, \mu; F)$, the weighted radial slice
$r \mapsto r^{Q-1} \bullet \int_{\mathfrak{S}_N} f(\delta_r y)\,d\sigma_N(y)$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_integral_dilation [Nontrivial G] (hN : IsHomogQuasiNorm N) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : G → F} (hf : Integrable f (haarMeasure G)) :
    IntegrableOn
      (fun r : ℝ ↦
        r ^ (homDim G - 1) • ∫ y : unitQuasiSphere N, f (dilation r y.val) ∂quasiSphereMeasure hN)
      (Ioi (0 : ℝ)) := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  exact integrableOn_integral_dilation_comap N hf

/-! ### Radial Slice Formulas -/

/-- **Global radial slice formula**: for any measurable radial profile
$g : \mathbb{R} \to [0, \infty]$,
$\int_G g(N(x))\,d\mu(x) = \sigma_N(\mathfrak{S}_N) \int_0^\infty g(r) r^{Q-1}\,dr$. -/
theorem lintegral_comp_quasiNorm [Nontrivial G] (hN : IsHomogQuasiNorm N) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x, g (N x) ∂haarMeasure G =
      quasiSphereMeasure hN univ *
        ∫⁻ r in Ioi (0 : ℝ), g r * ENNReal.ofReal (r ^ (homDim G - 1)) := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  have hu := unitSphereMeasure_comap_univ N
  change _ = (Measure.comap (Subtype.val : unitSphere N → G) (unitSphereMeasure N)) univ * _
  rw [hu]
  exact lintegral_comp_isQuasiNorm N hg

/-- **Exterior radial slice formula**: for any measurable radial profile
$g : \mathbb{R} \to [0, \infty]$ and any $R \ge 0$,
$\int_{G \setminus \overline{B}_N(R)} g(N(x))\,d\mu(x) =
  \sigma_N(\mathfrak{S}_N) \int_R^\infty g(r) r^{Q-1}\,dr$. -/
theorem setLIntegral_compl_closedQuasiBall_comp_quasiNorm [Nontrivial G] (hN : IsHomogQuasiNorm N)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ x in (closedQuasiBall N R)ᶜ, g (N x) ∂haarMeasure G =
      quasiSphereMeasure hN univ *
        ∫⁻ r in Ioi R, g r * ENNReal.ofReal (r ^ (homDim G - 1)) := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  have hu := unitSphereMeasure_comap_univ N
  change _ = (Measure.comap (Subtype.val : unitSphere N → G) (unitSphereMeasure N)) univ * _
  rw [hu, closedQuasiBall_eq_closedBall]
  exact setLIntegral_compl_closedBall_one_comp N hg hR

/-- **Interior radial slice formula**: for any measurable radial profile
$g : \mathbb{R} \to [0, \infty]$ and any $R \in \mathbb{R}$,
$\int_{\overline{B}_N(R)} g(N(x))\,d\mu(x) =
  \sigma_N(\mathfrak{S}_N) \int_{(0, R]} g(r) r^{Q-1}\,dr$. -/
theorem setLIntegral_closedQuasiBall_comp_quasiNorm [Nontrivial G] (hN : IsHomogQuasiNorm N)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (R : ℝ) :
    ∫⁻ x in closedQuasiBall N R, g (N x) ∂haarMeasure G =
      quasiSphereMeasure hN univ *
        ∫⁻ r in Ioc (0 : ℝ) R, g r * ENNReal.ofReal (r ^ (homDim G - 1)) := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  have hu := unitSphereMeasure_comap_univ N
  change _ = (Measure.comap (Subtype.val : unitSphere N → G) (unitSphereMeasure N)) univ * _
  rw [hu, closedQuasiBall_eq_closedBall]
  exact setLIntegral_closedBall_one_comp N hg R

/-! ### Uniqueness of the Spherical Surface Measure -/

/-- **Uniqueness of `quasiSphereMeasure hN` from finite-measure indicator sets**: any Borel measure
$\nu$ on $\mathfrak{S}_N$ satisfying the polar integration formula for all measurable indicator
functions $\mathbf{1}_A$ with $\mu(A) < \infty$ coincides with `quasiSphereMeasure hN`. -/
theorem eq_quasiSphereMeasure_of_lintegral_indicator [Nontrivial G] (hN : IsHomogQuasiNorm N)
    {ν : Measure (unitQuasiSphere N)}
    (hν : ∀ A : Set G, MeasurableSet A → haarMeasure G A < ⊤ →
      ∫⁻ x, A.indicator 1 x ∂haarMeasure G =
        ∫⁻ r in Ioi (0 : ℝ),
          (∫⁻ y : unitQuasiSphere N, A.indicator 1 (dilation r y.val) ∂ν) *
            ENNReal.ofReal (r ^ (homDim G - 1))) :
    ν = quasiSphereMeasure hN := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  exact eq_unitSphereMeasure_comap_of_lintegral_indicator N hν

/-- **Uniqueness of `quasiSphereMeasure hN` from the $L^1(G; \mathbb{R})$ Bochner polar formula**:
any finite Borel measure $\nu$ on $\mathfrak{S}_N$ satisfying the real-valued Bochner polar
integration identity for all $f \in L^1(G, \mu; \mathbb{R})$ equals `quasiSphereMeasure hN`. -/
theorem eq_quasiSphereMeasure_of_integral_polar [Nontrivial G] (hN : IsHomogQuasiNorm N)
    {ν : Measure (unitQuasiSphere N)} [IsFiniteMeasure ν]
    (hν : ∀ f : G → ℝ, Integrable f (haarMeasure G) →
      ∫ x, f x ∂haarMeasure G =
        ∫ r in Ioi (0 : ℝ),
          r ^ (homDim G - 1) * ∫ y : unitQuasiSphere N, f (dilation r y.val) ∂ν) :
    ν = quasiSphereMeasure hN := by
  have : IsQuasiNorm N := hN.toIsQuasiNorm
  let ν' : Measure (unitSphere N) := ν
  have _ : IsFiniteMeasure ν' := ‹IsFiniteMeasure ν›
  exact eq_unitSphereMeasure_comap_of_integral_polar (N := N) (ν := ν') hν

end PolarMeasure

/-! ### Concrete Witnesses and Sharpness of Nonnegativity -/

section Witnesses

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

private theorem ofIsQuasiNorm' {N : G → ℝ} (h : IsQuasiNorm N) : IsHomogQuasiNorm N :=
  ⟨h.continuous_norm, h.nonneg, h.norm_inv, h.norm_dilation, h.eq_zero_iff⟩

/-- The canonical symmetric gauge `homNorm` is a homogeneous quasi-norm on any
`HomogeneousGroup`. -/
theorem isQuasiNorm_homNorm : IsHomogQuasiNorm (homNorm (G := G)) :=
  ofIsQuasiNorm' instIsQuasiNormHomNorm

/-- On Euclidean space `Multiplicative (Fin d → ℝ)`, the standard $\ell^2$ norm
$x \mapsto \|x\|_2$ is a homogeneous quasi-norm. -/
theorem isQuasiNorm_euclideanNorm (d : ℕ) :
    IsHomogQuasiNorm (G := Multiplicative (Fin d → ℝ))
      (fun x ↦ ‖WithLp.toLp 2 (Multiplicative.toAdd x)‖) :=
  ofIsQuasiNorm' (instIsQuasiNormEuclidean d)

/-- Total spherical mass of the Euclidean $\ell^2$ quasi-norm on $\mathbb{R}^d$ ($d > 0$) equals
$d \cdot \mu(B_2(0, 1))$. -/
theorem quasiSphereMeasure_euclideanNorm_univ {d : ℕ} (hd : 0 < d) :
    let _ := nontrivial_multiplicative_pi hd
    quasiSphereMeasure (isQuasiNorm_euclideanNorm d) univ =
      ENNReal.ofReal (d : ℝ) *
        haarMeasure (Multiplicative (Fin d → ℝ))
          (originQuasiBall (fun x : Multiplicative (Fin d → ℝ) ↦
            ‖WithLp.toLp 2 (Multiplicative.toAdd x)‖) 1) := by
  have _ := nontrivial_multiplicative_pi hd
  simpa [homDim_multiplicative_pi] using
    quasiSphereMeasure_univ_eq_quasiBall (isQuasiNorm_euclideanNorm d)

/-- On the real Heisenberg group `TauCeti.HeisenbergGroup ℝ`, the Korányi gauge
`TauCeti.HeisenbergGroup.koranyiNorm` is a homogeneous quasi-norm. -/
theorem isQuasiNorm_koranyiNorm :
    IsHomogQuasiNorm (G := TauCeti.HeisenbergGroup ℝ) TauCeti.HeisenbergGroup.koranyiNorm :=
  ofIsQuasiNorm' instIsQuasiNormKoranyiNorm

/-- Continuity of the negated canonical norm $x \mapsto -|x|$ (sharpness witness). -/
theorem continuous_neg_homNorm : Continuous (fun x : G ↦ -homNorm x) :=
  continuous_homNorm.neg

/-- Inversion symmetry of $x \mapsto -|x|$ (sharpness witness). -/
theorem neg_homNorm_inv (x : G) : -homNorm x⁻¹ = -homNorm x := by rw [homNorm_inv]

/-- Positive $1$-homogeneity of $x \mapsto -|x|$ (sharpness witness). -/
theorem neg_homNorm_dilation {r : ℝ} (hr : 0 < r) (x : G) :
    -homNorm (dilation r x) = r * (-homNorm x) := by rw [homNorm_dilation hr.le]; ring

/-- Definiteness $-|x| = 0 \iff x = 1$ of $x \mapsto -|x|$ (sharpness witness). -/
theorem neg_homNorm_eq_zero_iff {x : G} : -homNorm x = 0 ↔ x = 1 := by
  rw [neg_eq_zero, homNorm_eq_zero_iff]

/-- Emptiness of the unit level set $\{x \in G : -|x| = 1\} = \emptyset$ (sharpness witness). -/
theorem quasiSphere_neg_homNorm_one : {x : G | -homNorm x = 1} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have : -homNorm x ≤ 0 := neg_nonpos.mpr (homNorm_nonneg x)
    linarith [show (-homNorm x = 1) from hx]

/-- **Sharpness of nonnegativity**: on any nontrivial homogeneous group, $x \mapsto -|x|$ fails
`IsHomogQuasiNorm` despite satisfying continuity, inversion symmetry, positive $1$-homogeneity, and
definiteness. -/
theorem not_isQuasiNorm_neg_homNorm [Nontrivial G] :
    ¬ IsHomogQuasiNorm (fun x : G ↦ -homNorm x) := fun h ↦
  not_isQuasiNorm_neg_homNorm' (G := G) h.toIsQuasiNorm

end Witnesses

end HomogeneousGroup
