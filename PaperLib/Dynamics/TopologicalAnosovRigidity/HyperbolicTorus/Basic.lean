module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.AlgebraicTopology.UniversalCover.Torus.Lattice
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Euclidean Quotient Tori, Unimodular Toral Automorphisms, and Periodic Density

This module develops the $d$-dimensional Euclidean quotient torus $\mathbb{T}^d = E_d / \Lambda_d$
over the standard integer lattice $\Lambda_d \le E_d$, unimodular linear toral automorphisms $F_A$,
local isometries on open balls of radius $\tau \le 1 / 4$, the canonical homeomorphism with
$(\mathbb{R} / \mathbb{Z})^d$ together with universal-cover, deck-group, and fundamental-group
identifications, small-orbit lifting, and dense periodic points.

## Main declarations

- `Dynamics.euclideanIntCastHom`, `Dynamics.euclideanIntLattice`, `Dynamics.EuclideanTorus`,
  `Dynamics.euclideanTorusMk`: coordinatewise inclusion $\iota_d : \mathbb{Z}^d \to E_d$, the
  standard integer lattice $\Lambda_d$, the quotient normed additive group $\mathbb{T}^d$, and
  canonical projection $\pi_d : E_d \to \mathbb{T}^d$.
- `Dynamics.euclideanMatrixCLM`, `Dynamics.unimodularInvMatrix`, `Dynamics.toralEndo`,
  `Dynamics.euclideanLinearCLE`, `Dynamics.euclideanLinearHomeomorph`, `Dynamics.toralAuto`:
  linear operators $L_A$, signed adjugates $A^\sharp = (\det A)\,\mathrm{adj}(A)$, additive toral
  endomorphisms $\overline{F}_A$, Euclidean linear lifts $\widetilde{F}_A$, and unimodular toral
  automorphisms $F_A$.
- `Dynamics.dist_euclideanTorusMk_eq_of_mem_ball`, `Dynamics.lipschitzWith_one_euclideanTorusMk`,
  `Dynamics.bijOn_euclideanTorusMk_ball`, `Dynamics.instChartedSpaceEuclideanTorus`,
  `Dynamics.euclideanTorusContinuousAddEquivUnitAddTorus`,
  `Dynamics.euclideanTorusHomeomorphUnitAddTorus`, `Dynamics.isCoveringMap_euclideanTorusMk`,
  `Dynamics.euclideanTorusDeckMulEquiv`, `Dynamics.euclideanTorusFundamentalGroupMulEquiv`:
  small-ball local isometry, manifold charts, unit-torus topological additive group isomorphism,
  and universal-cover/deck/fundamental-group structure.
- `Dynamics.norm_iterate_euclideanMatrixCLM_lt_of_forall_toralEndo_mem`,
  `Dynamics.dense_periodicPts_toralAuto`, `Dynamics.closure_periodicPts_toralAuto`: small-orbit
  lifting and dense periodic points of $F_A$.
-/

public section

namespace Dynamics

open Function Matrix Metric Set Topology

/-! ### 1. Euclidean integer lattice, quotient torus, and unimodular toral automorphisms -/

section LatticeAndTorus

/-- Coordinatewise additive inclusion $\iota_d : (\mathrm{Fin}\,d \to \mathbb{Z}) \to E_d$. -/
@[expose] def euclideanIntCastHom (d : ℕ) : (Fin d → ℤ) →+ EuclideanSpace ℝ (Fin d) where
  toFun k := WithLp.toLp 2 fun i ↦ (k i : ℝ)
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp

/-- Definitional unfolding of `Dynamics.euclideanIntCastHom`. -/
lemma euclideanIntCastHom_def (d : ℕ) :
    euclideanIntCastHom d =
      { toFun := fun k ↦ WithLp.toLp 2 fun i ↦ (k i : ℝ)
        map_zero' := by ext i; simp
        map_add' := fun a b ↦ by ext i; simp } := rfl

/-- Coordinatewise evaluation of `Dynamics.euclideanIntCastHom`. -/
@[simp, grind =] lemma euclideanIntCastHom_apply (d : ℕ) (k : Fin d → ℤ) (i : Fin d) :
    (euclideanIntCastHom d k).ofLp i = (k i : ℝ) := rfl

/-- Coordinatewise injectivity of `Dynamics.euclideanIntCastHom`. -/
theorem injective_euclideanIntCastHom (d : ℕ) : Function.Injective (euclideanIntCastHom d) :=
  fun _ _ hab ↦ funext fun i ↦
    Int.cast_injective (α := ℝ) (congrArg (fun v ↦ v.ofLp i) hab)

/-- The standard integer lattice $\Lambda_d = \mathrm{range}(\iota_d)$ inside
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def euclideanIntLattice (d : ℕ) : AddSubgroup (EuclideanSpace ℝ (Fin d)) :=
  (euclideanIntCastHom d).range

/-- Definitional unfolding of `Dynamics.euclideanIntLattice`. -/
lemma euclideanIntLattice_def (d : ℕ) :
    euclideanIntLattice d = (euclideanIntCastHom d).range := rfl

/-- Membership characterization for the standard integer lattice `Dynamics.euclideanIntLattice`. -/
@[simp, grind =] lemma mem_euclideanIntLattice_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ euclideanIntLattice d ↔ ∃ k : Fin d → ℤ, euclideanIntCastHom d k = v := Iff.rfl

/-- Every image of `Dynamics.euclideanIntCastHom` belongs to `Dynamics.euclideanIntLattice`. -/
lemma euclideanIntCastHom_mem_euclideanIntLattice (d : ℕ) (k : Fin d → ℤ) :
    euclideanIntCastHom d k ∈ euclideanIntLattice d := ⟨k, rfl⟩

/-- Every nonzero vector $v \in \Lambda_d \setminus \{0\}$ satisfies $1 \le \Vert v \Vert$. -/
theorem one_le_norm_of_mem_euclideanIntLattice_ne_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ euclideanIntLattice d) (hne : v ≠ 0) : 1 ≤ ‖v‖ := by
  obtain ⟨k, rfl⟩ := hv
  by_contra! hlt
  refine hne (PiLp.ext fun i ↦ ?_)
  have hi : |(k i : ℝ)| < 1 :=
    (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (euclideanIntCastHom d k) i) |>.trans_lt
      hlt
  have hk0 : k i = 0 := Int.abs_lt_one_iff.mp <|
    (Int.cast_lt (R := ℝ)).mp ((Int.cast_abs (R := ℝ) (a := k i)).trans_lt (by simpa using hi))
  simp [hk0]

private lemma eq_zero_of_mem_euclideanIntLattice_of_norm_lt_one {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ euclideanIntLattice d) (hlt : ‖v‖ < 1) :
    v = 0 := by
  by_contra hne; linarith [one_le_norm_of_mem_euclideanIntLattice_ne_zero hv hne]

/-- The standard integer lattice $\Lambda_d$ carries the discrete subspace topology inside $E_d$. -/
instance instDiscreteTopologyEuclideanIntLattice (d : ℕ) :
    DiscreteTopology (euclideanIntLattice d) := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨w, hw⟩
  rw [isOpen_induced_iff]
  refine ⟨Metric.ball w 1, Metric.isOpen_ball, Set.ext fun ⟨u, hu⟩ ↦ ?_⟩
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, Set.mem_singleton_iff,
    Subtype.mk.injEq]
  exact ⟨fun hlt ↦ sub_eq_zero.mp (eq_zero_of_mem_euclideanIntLattice_of_norm_lt_one
    ((euclideanIntLattice d).sub_mem hu hw) hlt), fun h ↦ by subst h; simp⟩

/-- The standard integer lattice $\Lambda_d$ is a closed subset of $E_d$. -/
instance instIsClosedEuclideanIntLattice (d : ℕ) :
    IsClosed (euclideanIntLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  by_cases hball : ∃ w ∈ euclideanIntLattice d, w ∈ Metric.ball x (1 / 2)
  · obtain ⟨w, hw, hwx⟩ := hball
    refine ⟨min (dist x w) (1 / 2 - dist w x),
      lt_min (dist_pos.mpr fun h ↦ hx (h ▸ hw)) (sub_pos.mpr (Metric.mem_ball.mp hwx)),
      fun y hy hyL ↦ ?_⟩
    have hyx := Metric.mem_ball.mp hy
    have hyw_lt_one : ‖y - w‖ < 1 := by
      rw [← dist_eq_norm]
      linarith [dist_triangle y x w, lt_of_lt_of_le hyx (min_le_right _ _), dist_comm x w]
    have hyw_eq : y = w := sub_eq_zero.mp <| eq_zero_of_mem_euclideanIntLattice_of_norm_lt_one
      ((euclideanIntLattice d).sub_mem hyL hw) hyw_lt_one
    have hyx_lt : dist y x < dist x w := lt_of_lt_of_le hyx (min_le_left _ _)
    rw [hyw_eq, dist_comm w x] at hyx_lt
    exact lt_irrefl _ hyx_lt
  · push Not at hball
    exact ⟨1 / 2, by norm_num, fun y hy hyL ↦ hball y hyL hy⟩

/-- The $d$-dimensional Euclidean quotient torus $\mathbb{T}^d = E_d / \Lambda_d$. -/
abbrev EuclideanTorus (d : ℕ) : Type := EuclideanSpace ℝ (Fin d) ⧸ euclideanIntLattice d

/-- Canonical additive quotient projection $\pi_d : E_d \to+ \mathbb{T}^d$. -/
@[expose] def euclideanTorusMk (d : ℕ) : EuclideanSpace ℝ (Fin d) →+ EuclideanTorus d :=
  QuotientAddGroup.mk' (euclideanIntLattice d)

/-- Definitional unfolding of `Dynamics.euclideanTorusMk`. -/
lemma euclideanTorusMk_def (d : ℕ) :
    euclideanTorusMk d = QuotientAddGroup.mk' (euclideanIntLattice d) := rfl

/-- Evaluation of `Dynamics.euclideanTorusMk` as the quotient class in `EuclideanTorus d`. -/
lemma euclideanTorusMk_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanTorusMk d x = QuotientAddGroup.mk x := rfl

/-- Continuity of `Dynamics.euclideanTorusMk`. -/
theorem continuous_euclideanTorusMk (d : ℕ) : Continuous (euclideanTorusMk d) :=
  continuous_quotient_mk'

/-- Surjectivity of `Dynamics.euclideanTorusMk`. -/
theorem surjective_euclideanTorusMk (d : ℕ) : Function.Surjective (euclideanTorusMk d) :=
  QuotientAddGroup.mk'_surjective (euclideanIntLattice d)

/-- The canonical quotient projection $\pi_d : E_d \to \mathbb{T}^d$ is an open quotient map. -/
theorem isOpenQuotientMap_euclideanTorusMk (d : ℕ) : IsOpenQuotientMap (euclideanTorusMk d) :=
  QuotientAddGroup.isOpenQuotientMap_mk

/-- Two points of $E_d$ have the same image under `Dynamics.euclideanTorusMk` if and only if their
difference lies in `Dynamics.euclideanIntLattice d`. -/
lemma euclideanTorusMk_eq_iff {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} :
    euclideanTorusMk d x = euclideanTorusMk d y ↔ x - y ∈ euclideanIntLattice d := by
  rw [euclideanTorusMk_apply, euclideanTorusMk_apply, QuotientAddGroup.eq, ← sub_eq_neg_add]
  exact ⟨fun h ↦ by simpa using (euclideanIntLattice d).neg_mem h,
    fun h ↦ by simpa [neg_sub] using (euclideanIntLattice d).neg_mem h⟩

end LatticeAndTorus

section MatrixOperatorsAndToralMaps

variable {d : ℕ}

/-- The continuous $\mathbb{R}$-linear operator $L_A : E_d \to E_d$ with integer matrix $A$ in the
standard basis. -/
@[expose] noncomputable def euclideanMatrixCLM (A : Matrix (Fin d) (Fin d) ℤ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.map (Int.cast : ℤ → ℝ)))

/-- Definitional unfolding of `Dynamics.euclideanMatrixCLM`. -/
lemma euclideanMatrixCLM_def (A : Matrix (Fin d) (Fin d) ℤ) :
    euclideanMatrixCLM A =
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.map (Int.cast : ℤ → ℝ))) :=
  rfl

/-- Evaluation of `Dynamics.euclideanMatrixCLM` via real matrix-vector multiplication. -/
@[simp, grind =] lemma euclideanMatrixCLM_apply (A : Matrix (Fin d) (Fin d) ℤ)
    (v : EuclideanSpace ℝ (Fin d)) :
    euclideanMatrixCLM A v = WithLp.toLp 2 (Matrix.mulVec (A.map Int.cast) v.ofLp) := rfl

/-- The identity matrix induces the identity continuous linear map on $E_d$. -/
@[simp] lemma euclideanMatrixCLM_one :
    euclideanMatrixCLM (1 : Matrix (Fin d) (Fin d) ℤ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext v i; simp [euclideanMatrixCLM_apply, Matrix.map_one Int.cast Int.cast_zero Int.cast_one]

/-- Matrix multiplication corresponds to composition of `Dynamics.euclideanMatrixCLM`. -/
@[simp] lemma euclideanMatrixCLM_mul (A B : Matrix (Fin d) (Fin d) ℤ) :
    euclideanMatrixCLM (A * B) = (euclideanMatrixCLM A).comp (euclideanMatrixCLM B) := by
  have hmap : (A * B).map (Int.cast : ℤ → ℝ) = A.map Int.cast * B.map Int.cast := by
    ext r s; simp [Matrix.mul_apply]
  ext v i
  simp [euclideanMatrixCLM_apply, hmap, Matrix.mulVec_mulVec]

/-- Matrix powers correspond to operator powers of `Dynamics.euclideanMatrixCLM`. -/
@[simp] lemma euclideanMatrixCLM_pow (A : Matrix (Fin d) (Fin d) ℤ) (n : ℕ) :
    euclideanMatrixCLM (A ^ n) = (euclideanMatrixCLM A) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, euclideanMatrixCLM_one]; rfl
  | succ n ih => rw [pow_succ', pow_succ', euclideanMatrixCLM_mul, ih]; rfl

/-- Iterating `Dynamics.euclideanMatrixCLM A` $n$ times equals
`Dynamics.euclideanMatrixCLM (A ^ n)`. -/
lemma euclideanMatrixCLM_iterate_apply (A : Matrix (Fin d) (Fin d) ℤ) (n : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (⇑(euclideanMatrixCLM A))^[n] v = euclideanMatrixCLM (A ^ n) v := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← ContinuousLinearMap.comp_apply,
      ← euclideanMatrixCLM_mul, ← pow_succ']

/-- Intertwining of `Dynamics.euclideanMatrixCLM` with the integer lattice inclusion
`Dynamics.euclideanIntCastHom`. -/
lemma euclideanMatrixCLM_euclideanIntCastHom (A : Matrix (Fin d) (Fin d) ℤ) (k : Fin d → ℤ) :
    euclideanMatrixCLM A (euclideanIntCastHom d k) = euclideanIntCastHom d (A *ᵥ k) := by
  ext i; simp [euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct]

/-- Every integer matrix operator $L_A$ preserves the standard integer lattice $\Lambda_d$. -/
theorem euclideanMatrixCLM_mem_euclideanIntLattice (A : Matrix (Fin d) (Fin d) ℤ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ euclideanIntLattice d) :
    euclideanMatrixCLM A v ∈ euclideanIntLattice d := by
  obtain ⟨k, rfl⟩ := hv; exact ⟨A *ᵥ k, (euclideanMatrixCLM_euclideanIntCastHom A k).symm⟩

/-- The signed adjugate matrix $A^\sharp = (\det A)\,\mathrm{adj}(A) \in M_d(\mathbb{Z})$. -/
@[expose] def unimodularInvMatrix (A : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  A.det • A.adjugate

/-- Definitional unfolding of `Dynamics.unimodularInvMatrix`. -/
lemma unimodularInvMatrix_def (A : Matrix (Fin d) (Fin d) ℤ) :
    unimodularInvMatrix A = A.det • A.adjugate := rfl

private lemma sq_eq_one_of_abs_eq_one {z : ℤ} (hz : |z| = 1) : z * z = 1 := by
  simpa only [abs_mul_abs_self] using (by rw [hz, mul_one] : |z| * |z| = 1)

/-- Right inverse identity $A A^\sharp = I_d$ when $|\det A| = 1$. -/
theorem mul_unimodularInvMatrix_of_abs_det_eq_one {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) : A * unimodularInvMatrix A = 1 := by
  rw [unimodularInvMatrix_def, mul_smul_comm, Matrix.mul_adjugate, smul_smul,
    sq_eq_one_of_abs_eq_one hA, one_smul]

/-- Left inverse identity $A^\sharp A = I_d$ when $|\det A| = 1$. -/
theorem unimodularInvMatrix_mul_of_abs_det_eq_one {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) : unimodularInvMatrix A * A = 1 := by
  rw [unimodularInvMatrix_def, smul_mul_assoc, Matrix.adjugate_mul, smul_smul,
    sq_eq_one_of_abs_eq_one hA, one_smul]

/-- Unimodularity $|\det A^\sharp| = 1$ when $|\det A| = 1$. -/
theorem abs_det_unimodularInvMatrix {A : Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1) :
    |(unimodularInvMatrix A).det| = 1 := by
  have habs := congrArg abs (by
    rw [← Matrix.det_mul, mul_unimodularInvMatrix_of_abs_det_eq_one hA, Matrix.det_one] :
      A.det * (unimodularInvMatrix A).det = 1)
  rwa [abs_mul, hA, one_mul, abs_one] at habs

/-- Involution $(A^\sharp)^\sharp = A$ when $|\det A| = 1$. -/
theorem unimodularInvMatrix_unimodularInvMatrix_of_abs_det_eq_one {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) : unimodularInvMatrix (unimodularInvMatrix A) = A := by
  rw [← mul_one (unimodularInvMatrix (unimodularInvMatrix A)),
    ← unimodularInvMatrix_mul_of_abs_det_eq_one hA, ← mul_assoc,
    unimodularInvMatrix_mul_of_abs_det_eq_one (abs_det_unimodularInvMatrix hA), one_mul]

/-- The additive toral endomorphism $\overline{F}_A : \mathbb{T}^d \to+ \mathbb{T}^d$. -/
@[expose] noncomputable def toralEndo (A : Matrix (Fin d) (Fin d) ℤ) :
    EuclideanTorus d →+ EuclideanTorus d :=
  QuotientAddGroup.map (euclideanIntLattice d) (euclideanIntLattice d)
    (euclideanMatrixCLM A).toAddMonoidHom fun _ hv ↦
      euclideanMatrixCLM_mem_euclideanIntLattice A hv

/-- Definitional unfolding of `Dynamics.toralEndo`. -/
lemma toralEndo_def (A : Matrix (Fin d) (Fin d) ℤ) :
    toralEndo A = QuotientAddGroup.map (euclideanIntLattice d) (euclideanIntLattice d)
      (euclideanMatrixCLM A).toAddMonoidHom
      (fun _ hv ↦ euclideanMatrixCLM_mem_euclideanIntLattice A hv) := rfl

/-- Evaluation of `Dynamics.toralEndo` on quotient classes `euclideanTorusMk d v`. -/
@[simp, grind =]
lemma toralEndo_mk (A : Matrix (Fin d) (Fin d) ℤ) (v : EuclideanSpace ℝ (Fin d)) :
    toralEndo A (euclideanTorusMk d v) = euclideanTorusMk d (euclideanMatrixCLM A v) := rfl

/-- Continuity of `Dynamics.toralEndo A`. -/
theorem continuous_toralEndo (A : Matrix (Fin d) (Fin d) ℤ) : Continuous (toralEndo A) :=
  QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr <|
    (continuous_euclideanTorusMk d).comp (euclideanMatrixCLM A).continuous

/-- The identity matrix induces the identity toral endomorphism. -/
@[simp] lemma toralEndo_one : toralEndo (1 : Matrix (Fin d) (Fin d) ℤ) = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨v, rfl⟩ := surjective_euclideanTorusMk d x
  rw [toralEndo_mk, euclideanMatrixCLM_one, ContinuousLinearMap.id_apply, AddMonoidHom.id_apply]

/-- Matrix multiplication corresponds to composition of `Dynamics.toralEndo`. -/
@[simp] lemma toralEndo_mul (A B : Matrix (Fin d) (Fin d) ℤ) :
    toralEndo (A * B) = (toralEndo A).comp (toralEndo B) := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨v, rfl⟩ := surjective_euclideanTorusMk d x
  rw [toralEndo_mk, euclideanMatrixCLM_mul, ContinuousLinearMap.comp_apply,
    AddMonoidHom.comp_apply, toralEndo_mk, toralEndo_mk]

/-- Compatibility of `Dynamics.toralEndo` with matrix powers $A^n$. -/
theorem toralEndo_pow (A : Matrix (Fin d) (Fin d) ℤ) (n : ℕ) (x : EuclideanTorus d) :
    toralEndo (A ^ n) x = (⇑(toralEndo A))^[n] x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', toralEndo_mul, AddMonoidHom.comp_apply, Function.iterate_succ_apply', ih]

/-- Continuous $\mathbb{R}$-linear equivalence $E_d \simeq_L E_d$ induced by a unimodular integer
matrix $|\det A| = 1$. -/
@[expose] noncomputable def euclideanLinearCLE {A : Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (euclideanMatrixCLM A)
    (euclideanMatrixCLM (unimodularInvMatrix A))
    (by
      rw [← euclideanMatrixCLM_mul, mul_unimodularInvMatrix_of_abs_det_eq_one hA,
        euclideanMatrixCLM_one])
    (by
      rw [← euclideanMatrixCLM_mul, unimodularInvMatrix_mul_of_abs_det_eq_one hA,
        euclideanMatrixCLM_one])

/-- Forward evaluation of `Dynamics.euclideanLinearCLE`. -/
@[simp, grind =] lemma euclideanLinearCLE_apply {A : Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    euclideanLinearCLE hA v = euclideanMatrixCLM A v := rfl

/-- Inverse evaluation of `Dynamics.euclideanLinearCLE` via `Dynamics.unimodularInvMatrix`. -/
@[simp, grind =] lemma euclideanLinearCLE_symm_apply {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) (v : EuclideanSpace ℝ (Fin d)) :
    (euclideanLinearCLE hA).symm v = euclideanMatrixCLM (unimodularInvMatrix A) v := rfl

/-- The Euclidean linear lift $\widetilde{F}_A : E_d \simeq_t E_d$ for $|\det A| = 1$. -/
@[expose] noncomputable def euclideanLinearHomeomorph {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
  (euclideanLinearCLE hA).toHomeomorph

/-- Definitional unfolding of `Dynamics.euclideanLinearHomeomorph`. -/
lemma euclideanLinearHomeomorph_def {A : Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1) :
    euclideanLinearHomeomorph hA = (euclideanLinearCLE hA).toHomeomorph := rfl

/-- Forward evaluation of `Dynamics.euclideanLinearHomeomorph`. -/
@[simp, grind =] lemma euclideanLinearHomeomorph_apply {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) (v : EuclideanSpace ℝ (Fin d)) :
    euclideanLinearHomeomorph hA v = euclideanMatrixCLM A v := rfl

/-- Inverse evaluation of `Dynamics.euclideanLinearHomeomorph` via `Dynamics.unimodularInvMatrix`.
-/
@[simp, grind =] lemma euclideanLinearHomeomorph_symm_apply {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) (v : EuclideanSpace ℝ (Fin d)) :
    (euclideanLinearHomeomorph hA).symm v = euclideanMatrixCLM (unimodularInvMatrix A) v := rfl

/-- The unimodular toral automorphism $F_A : \mathbb{T}^d \simeq_t \mathbb{T}^d$ for
$|\det A| = 1$. -/
@[expose] noncomputable def toralAuto {A : Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1) :
    EuclideanTorus d ≃ₜ EuclideanTorus d where
  toFun := toralEndo A
  invFun := toralEndo (unimodularInvMatrix A)
  left_inv x := by
    rw [← AddMonoidHom.comp_apply, ← toralEndo_mul,
      unimodularInvMatrix_mul_of_abs_det_eq_one hA, toralEndo_one, AddMonoidHom.id_apply]
  right_inv x := by
    rw [← AddMonoidHom.comp_apply, ← toralEndo_mul,
      mul_unimodularInvMatrix_of_abs_det_eq_one hA, toralEndo_one, AddMonoidHom.id_apply]
  continuous_toFun := continuous_toralEndo A
  continuous_invFun := continuous_toralEndo (unimodularInvMatrix A)

/-- The underlying function of `Dynamics.toralAuto` coincides with `Dynamics.toralEndo`. -/
lemma coe_toralAuto {A : Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1) :
    ⇑(toralAuto hA) = ⇑(toralEndo A) := rfl

/-- Evaluation of `Dynamics.toralAuto` on quotient classes `euclideanTorusMk d v`. -/
@[simp, grind =] lemma toralAuto_mk {A : Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    toralAuto hA (euclideanTorusMk d v) = euclideanTorusMk d (euclideanMatrixCLM A v) := rfl

/-- Inversion formula $(F_A)^{-1} = F_{A^\sharp}$ for unimodular toral automorphisms. -/
@[simp] theorem toralAuto_symm {A : Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1) :
    (toralAuto hA).symm = toralAuto (abs_det_unimodularInvMatrix hA) :=
  Homeomorph.ext fun _ ↦ rfl

/-- Equivariance $\pi_d \circ \widetilde{F}_A = F_A \circ \pi_d$. -/
theorem semiconj_euclideanTorusMk_toralAuto {A : Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1) :
    Function.Semiconj (euclideanTorusMk d) (euclideanLinearHomeomorph hA) (toralAuto hA) :=
  fun _ ↦ rfl

end MatrixOperatorsAndToralMaps

/-! ### 2. Small-ball local isometry, torus topology, universal cover, and dense periodic points -/

section LocalIsometryAndTopology

/-- The canonical quotient projection $\pi_d : E_d \to \mathbb{T}^d$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_euclideanTorusMk (d : ℕ) : LipschitzWith 1 (euclideanTorusMk d) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
  exact QuotientAddGroup.norm_mk_le_norm

/-- For all $x, y \in E_d$, $d(\pi_d(x), \pi_d(y)) \le d(x, y)$. -/
theorem dist_euclideanTorusMk_le (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    dist (euclideanTorusMk d x) (euclideanTorusMk d y) ≤ dist x y := by
  simpa using (lipschitzWith_one_euclideanTorusMk d).dist_le_mul x y

private lemma norm_euclideanTorusMk_eq_of_norm_le_half {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ ≤ 1 / 2) : ‖euclideanTorusMk d v‖ = ‖v‖ := by
  rw [euclideanTorusMk_apply]
  refine le_antisymm QuotientAddGroup.norm_mk_le_norm (QuotientAddGroup.le_norm_iff.mpr fun m hm ↦
    ?_)
  have hsub : m - v ∈ euclideanIntLattice d := euclideanTorusMk_eq_iff.mp hm
  rcases eq_or_ne (m - v) 0 with h0 | hne
  · rw [sub_eq_zero.mp h0]
  · linarith [one_le_norm_of_mem_euclideanIntLattice_ne_zero hsub hne, norm_sub_le m v]

/-- Whenever $d(x, y) \le 1/2$ in $E_d$, $\pi_d$ preserves the exact distance between $x$ and
$y$. -/
theorem dist_euclideanTorusMk_eq_of_dist_le_half {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : dist x y ≤ 1 / 2) :
    dist (euclideanTorusMk d x) (euclideanTorusMk d y) = dist x y := by
  have hyz : ‖x - y‖ ≤ 1 / 2 := by simpa [dist_eq_norm] using hxy
  rw [dist_eq_norm, ← map_sub, norm_euclideanTorusMk_eq_of_norm_le_half hyz, ← dist_eq_norm]

/-- On any open ball $B(x, \tau) \subseteq E_d$ of radius $\tau \le 1 / 4$, the quotient projection
$\pi_d$ preserves pairwise distances: $d(\pi_d(y), \pi_d(z)) = d(y, z)$. -/
theorem dist_euclideanTorusMk_eq_of_mem_ball {d : ℕ} {x y z : EuclideanSpace ℝ (Fin d)}
    {τ : ℝ} (hτ : τ ≤ 1 / 4) (hy : y ∈ Metric.ball x τ) (hz : z ∈ Metric.ball x τ) :
    dist (euclideanTorusMk d y) (euclideanTorusMk d z) = dist y z := by
  refine dist_euclideanTorusMk_eq_of_dist_le_half ?_
  linarith [dist_triangle y x z, dist_comm x z, Metric.mem_ball.mp hy, Metric.mem_ball.mp hz]

/-- On every open ball $B(x, \tau) \subseteq E_d$ of radius $\tau \le 1 / 4$, $\pi_d$ restricts to
a bijection onto $B(\pi_d(x), \tau) \subseteq \mathbb{T}^d$. -/
theorem bijOn_euclideanTorusMk_ball {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {τ : ℝ}
    (hτ : τ ≤ 1 / 4) :
    Set.BijOn (euclideanTorusMk d) (Metric.ball x τ) (Metric.ball (euclideanTorusMk d x) τ) := by
  refine ⟨fun y hy ↦ ?_, fun y hy z hz heq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, ← map_sub, euclideanTorusMk_apply]
    exact QuotientAddGroup.norm_mk_le_norm.trans_lt (by simpa [dist_eq_norm] using hy)
  · have hdist := dist_euclideanTorusMk_eq_of_mem_ball hτ hy hz
    rw [heq, dist_self] at hdist; exact dist_eq_zero.mp hdist.symm
  · obtain ⟨m, hm_eq, hm_lt⟩ :=
      QuotientAddGroup.norm_lt_iff.mp (by simpa [dist_eq_norm] using Metric.mem_ball.mp hq)
    exact ⟨x + m, by simpa [dist_eq_norm] using hm_lt, by
      rw [map_add, euclideanTorusMk_apply d x, euclideanTorusMk_apply d m, hm_eq,
        ← euclideanTorusMk_apply d x, add_sub_cancel]⟩

/-- Restriction of $\pi_d$ to any open ball $B(x, \tau) \subseteq E_d$ with $\tau \le 1 / 4$ is an
open topological embedding. -/
theorem isOpenEmbedding_euclideanTorusMk_domRestrict_ball {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {τ : ℝ} (hτ : τ ≤ 1 / 4) :
    Topology.IsOpenEmbedding ((Metric.ball x τ).domRestrict (euclideanTorusMk d)) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((continuous_euclideanTorusMk d).comp continuous_subtypeVal)
    (bijOn_euclideanTorusMk_ball x hτ).injOn.injective fun U hU ↦ ?_
  have himg : ((Metric.ball x τ).domRestrict (euclideanTorusMk d)) '' U =
      QuotientAddGroup.mk '' (Subtype.val '' U) := Set.ext fun q ↦
    ⟨fun ⟨⟨a, ha⟩, haU, hq⟩ ↦ ⟨a, ⟨⟨a, ha⟩, haU, rfl⟩, hq⟩,
      fun ⟨_, ⟨⟨b, hb⟩, hbU, rfl⟩, hq⟩ ↦ ⟨⟨b, hb⟩, hbU, hq⟩⟩
  rw [himg]
  exact QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _
    (Metric.isOpen_ball.isOpenMap_subtypeVal U hU)

/-- Restriction of $\pi_d$ to $B(x, 1 / 4) \subseteq E_d$ is an open topological embedding. -/
theorem isOpenEmbedding_euclideanTorusMk_domRestrict_quarter_ball (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Topology.IsOpenEmbedding ((Metric.ball x (1 / 4)).domRestrict (euclideanTorusMk d)) :=
  isOpenEmbedding_euclideanTorusMk_domRestrict_ball x le_rfl

/-- Local open partial homeomorphism from $B(x, 1 / 4) \subseteq E_d$ onto
$B(\pi_d(x), 1 / 4) \subseteq \mathbb{T}^d$ induced by $\pi_d$. -/
@[expose] noncomputable def quarterBallOpenPartialHomeomorph (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin d)) (EuclideanTorus d) :=
  OpenPartialHomeomorph.ofContinuousOpen
    (bijOn_euclideanTorusMk_ball x (τ := 1 / 4) le_rfl).toPartialEquiv
    (continuous_euclideanTorusMk d).continuousOn
    QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap Metric.isOpen_ball

/-- Topological $d$-manifold structure without boundary on `EuclideanTorus d`. -/
noncomputable instance instChartedSpaceEuclideanTorus (d : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin d)) (EuclideanTorus d) where
  atlas := Set.range fun x ↦ (quarterBallOpenPartialHomeomorph d x).symm
  chartAt q := (quarterBallOpenPartialHomeomorph d (Quotient.out q)).symm
  mem_chart_source q := by
    have hq_eq : euclideanTorusMk d (Quotient.out q) = q := Quotient.out_eq q
    change q ∈ Metric.ball (euclideanTorusMk d (Quotient.out q)) (1 / 4)
    rw [hq_eq]; exact Metric.mem_ball_self (by norm_num)
  chart_mem_atlas q := ⟨Quotient.out q, rfl⟩

/-- Coordinatewise modulo-$1$ reduction $E_d \to+ (\mathbb{R} / \mathbb{Z})^d$. -/
@[expose] def euclideanToUnitAddTorusHom (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →+ UnitAddTorus (Fin d) where
  toFun v i := (v.ofLp i : UnitAddCircle)
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

/-- Continuity of `Dynamics.euclideanToUnitAddTorusHom`. -/
lemma continuous_euclideanToUnitAddTorusHom (d : ℕ) : Continuous (euclideanToUnitAddTorusHom d) :=
  continuous_pi fun i ↦
    (continuous_quotient_mk' : Continuous ((↑) : ℝ → UnitAddCircle)).comp
      (PiLp.continuous_apply 2 _ i)

/-- The kernel of `Dynamics.euclideanToUnitAddTorusHom` is `Dynamics.euclideanIntLattice d`. -/
lemma euclideanToUnitAddTorusHom_eq_zero_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    euclideanToUnitAddTorusHom d v = 0 ↔ v ∈ euclideanIntLattice d := by
  have hzero : (0 : UnitAddTorus (Fin d)) = fun _ : Fin d ↦ ((0 : ℝ) : UnitAddCircle) := by
    ext i; simp
  rw [hzero]
  change (fun i : Fin d ↦ (v.ofLp i : UnitAddCircle)) =
      (fun _ : Fin d ↦ ((0 : ℝ) : UnitAddCircle)) ↔ v ∈ euclideanIntLattice d
  rw [TauCeti.UnitAddTorus.coe_eq_coe_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · refine ⟨-m, PiLp.ext fun i ↦ ?_⟩
    have hi := congrFun hm i
    simp only [Pi.add_apply, Pi.neg_apply, euclideanIntCastHom_apply, Int.cast_neg] at hi ⊢
    linarith
  · refine ⟨-k, funext fun i ↦ ?_⟩
    have hi := congrArg (fun u ↦ u.ofLp i) hk
    simp only [euclideanIntCastHom_apply] at hi; simp [← hi]

/-- The kernel of `Dynamics.euclideanToUnitAddTorusHom` equals `Dynamics.euclideanIntLattice d`.
-/
theorem ker_euclideanToUnitAddTorusHom (d : ℕ) :
    (euclideanToUnitAddTorusHom d).ker = euclideanIntLattice d :=
  AddSubgroup.ext fun _ ↦ euclideanToUnitAddTorusHom_eq_zero_iff

/-- The coordinatewise modulo-$1$ homomorphism `Dynamics.euclideanToUnitAddTorusHom` is
surjective. -/
theorem surjective_euclideanToUnitAddTorusHom (d : ℕ) :
    Function.Surjective (euclideanToUnitAddTorusHom d) := fun y ↦ by
  obtain ⟨x, hx⟩ := TauCeti.UnitAddTorus.surjective_coe y
  exact ⟨WithLp.toLp 2 x, hx⟩

/-- The canonical additive group isomorphism between `Dynamics.EuclideanTorus d` and the product
torus `UnitAddTorus (Fin d)`. -/
@[expose] noncomputable def euclideanTorusAddEquivUnitAddTorus (d : ℕ) :
    EuclideanTorus d ≃+ UnitAddTorus (Fin d) :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_euclideanToUnitAddTorusHom d).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (euclideanToUnitAddTorusHom d)
      (surjective_euclideanToUnitAddTorusHom d))

/-- Definitional formula for `Dynamics.euclideanTorusAddEquivUnitAddTorus`. -/
theorem euclideanTorusAddEquivUnitAddTorus_def (d : ℕ) :
    euclideanTorusAddEquivUnitAddTorus d =
      (QuotientAddGroup.quotientAddEquivOfEq (ker_euclideanToUnitAddTorusHom d).symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective (euclideanToUnitAddTorusHom d)
          (surjective_euclideanToUnitAddTorusHom d)) := rfl

/-- Evaluation of `Dynamics.euclideanTorusAddEquivUnitAddTorus` on a quotient class $\pi_d(x)$.
-/
@[simp, grind =] theorem euclideanTorusAddEquivUnitAddTorus_mk (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanTorusAddEquivUnitAddTorus d (euclideanTorusMk d x) =
      euclideanToUnitAddTorusHom d x := rfl

/-- Evaluation of the inverse of `Dynamics.euclideanTorusAddEquivUnitAddTorus` on
`Dynamics.euclideanToUnitAddTorusHom d x`. -/
@[simp, grind =] theorem euclideanTorusAddEquivUnitAddTorus_symm_toUnitAddTorusHom (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (euclideanTorusAddEquivUnitAddTorus d).symm (euclideanToUnitAddTorusHom d x) =
      euclideanTorusMk d x := by
  apply (euclideanTorusAddEquivUnitAddTorus d).injective
  simp

/-- The canonical topological additive group isomorphism between `Dynamics.EuclideanTorus d` and
`UnitAddTorus (Fin d)`. -/
@[expose] noncomputable def euclideanTorusContinuousAddEquivUnitAddTorus (d : ℕ) :
    EuclideanTorus d ≃ₜ+ UnitAddTorus (Fin d) :=
  { euclideanTorusAddEquivUnitAddTorus d with
    continuous_toFun := by
      rw [(isOpenQuotientMap_euclideanTorusMk d).isQuotientMap.continuous_iff]
      exact continuous_pi fun i ↦
        continuous_quotient_mk'.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
    continuous_invFun := by
      rw [TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff]
      have heq : (euclideanTorusAddEquivUnitAddTorus d).invFun ∘
          (fun (x : Fin d → ℝ) (i : Fin d) ↦ (x i : UnitAddCircle)) =
          euclideanTorusMk d ∘
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm :=
        funext fun x ↦ euclideanTorusAddEquivUnitAddTorus_symm_toUnitAddTorusHom d
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm x)
      rw [heq]
      exact (isOpenQuotientMap_euclideanTorusMk d).continuous.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous }

/-- Underlying additive equivalence of `Dynamics.euclideanTorusContinuousAddEquivUnitAddTorus`. -/
theorem euclideanTorusContinuousAddEquivUnitAddTorus_def (d : ℕ) :
    (euclideanTorusContinuousAddEquivUnitAddTorus d).toAddEquiv =
      euclideanTorusAddEquivUnitAddTorus d := rfl

/-- Evaluation of `Dynamics.euclideanTorusContinuousAddEquivUnitAddTorus` on $\pi_d(x)$. -/
@[simp, grind =] theorem euclideanTorusContinuousAddEquivUnitAddTorus_mk (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanTorusContinuousAddEquivUnitAddTorus d (euclideanTorusMk d x) =
      euclideanToUnitAddTorusHom d x := rfl

/-- Evaluation of the inverse of `Dynamics.euclideanTorusContinuousAddEquivUnitAddTorus` on
`Dynamics.euclideanToUnitAddTorusHom d x`. -/
@[simp, grind =] theorem euclideanTorusContinuousAddEquivUnitAddTorus_symm_toUnitAddTorusHom
    (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (euclideanTorusContinuousAddEquivUnitAddTorus d).symm (euclideanToUnitAddTorusHom d x) =
      euclideanTorusMk d x :=
  euclideanTorusAddEquivUnitAddTorus_symm_toUnitAddTorusHom d x

/-- Canonical homeomorphism $\mathbb{T}^d \simeq_t (\mathbb{R} / \mathbb{Z})^d$ between
`EuclideanTorus d` and `UnitAddTorus (Fin d)`. -/
@[expose] noncomputable def euclideanTorusHomeomorphUnitAddTorus (d : ℕ) :
    EuclideanTorus d ≃ₜ UnitAddTorus (Fin d) :=
  (euclideanTorusContinuousAddEquivUnitAddTorus d).toHomeomorph

/-- Coordinatewise evaluation of `Dynamics.euclideanTorusHomeomorphUnitAddTorus` on quotient classes
`euclideanTorusMk d v`. -/
@[simp, grind =] lemma euclideanTorusHomeomorphUnitAddTorus_mk (d : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    euclideanTorusHomeomorphUnitAddTorus d (euclideanTorusMk d v) i =
      (v.ofLp i : UnitAddCircle) := rfl

/-- Evaluation of the inverse of `Dynamics.euclideanTorusHomeomorphUnitAddTorus` on coordinatewise
`UnitAddCircle` classes. -/
lemma euclideanTorusHomeomorphUnitAddTorus_symm_coe (d : ℕ) (x : Fin d → ℝ) :
    (euclideanTorusHomeomorphUnitAddTorus d).symm (fun i ↦ (x i : UnitAddCircle)) =
      euclideanTorusMk d (WithLp.toLp 2 x) :=
  (euclideanTorusHomeomorphUnitAddTorus d).injective <| by
    rw [Homeomorph.apply_symm_apply]; ext i; rfl

/-- Compactness of `EuclideanTorus d`. -/
instance instCompactSpaceEuclideanTorus (d : ℕ) : CompactSpace (EuclideanTorus d) :=
  (euclideanTorusHomeomorphUnitAddTorus d).symm.compactSpace

/-- Path-connectedness of `EuclideanTorus d`. -/
instance instPathConnectedSpaceEuclideanTorus (d : ℕ) : PathConnectedSpace (EuclideanTorus d) :=
  (euclideanTorusHomeomorphUnitAddTorus d).symm.pathConnectedSpace

/-- Connectedness of `EuclideanTorus d`. -/
instance instConnectedSpaceEuclideanTorus (d : ℕ) : ConnectedSpace (EuclideanTorus d) :=
  inferInstance

/-- Local path-connectedness of `EuclideanTorus d`. -/
instance instLocallyPathConnectedSpaceEuclideanTorus (d : ℕ) :
    LocallyPathConnectedSpace (EuclideanTorus d) :=
  QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.locallyPathConnectedSpace

/-- In dimension $0$, `EuclideanTorus 0` is a subsingleton. -/
instance instSubsingletonEuclideanTorusZero : Subsingleton (EuclideanTorus 0) where
  allEq a b := by
    obtain ⟨u, rfl⟩ := surjective_euclideanTorusMk 0 a
    obtain ⟨v, rfl⟩ := surjective_euclideanTorusMk 0 b
    exact congrArg (euclideanTorusMk 0) (Subsingleton.elim u v)

/-- In dimension $0$, `EuclideanTorus 0` has a unique element $0$. -/
noncomputable instance instUniqueEuclideanTorusZero : Unique (EuclideanTorus 0) where
  default := 0
  uniq a := Subsingleton.elim a 0

/-- For $d \neq 0$, `EuclideanTorus d` is nontrivial. -/
instance instNontrivialEuclideanTorus (d : ℕ) [NeZero d] : Nontrivial (EuclideanTorus d) := by
  let v : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i ↦ if i = ⟨0, NeZero.pos d⟩ then (1 / 2 : ℝ) else 0
  refine ⟨⟨0, euclideanTorusMk d v, fun h ↦ ?_⟩⟩
  have hv_mem : v ∈ euclideanIntLattice d := by
    simpa using euclideanTorusMk_eq_iff.mp (by simpa [v] using h.symm :
      euclideanTorusMk d v = euclideanTorusMk d 0)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hcoord := congrArg (fun u ↦ u.ofLp ⟨0, NeZero.pos d⟩) hv0; norm_num [v] at hcoord
  have hv_sq : ‖v‖ ^ 2 = (1 / 4 : ℝ) := by rw [EuclideanSpace.norm_sq_eq]; simp [v]; norm_num
  have hv_lt : ‖v‖ < 1 := by nlinarith [norm_nonneg v]
  linarith [one_le_norm_of_mem_euclideanIntLattice_ne_zero hv_mem hv_ne]

/-- The projection $\pi_d : E_d \to \mathbb{T}^d$ is an additive quotient covering map modulo
`euclideanIntLattice d`. -/
theorem isAddQuotientCoveringMap_euclideanTorusMk (d : ℕ) :
    IsAddQuotientCoveringMap (euclideanTorusMk d) (euclideanIntLattice d) :=
  AddSubgroup.isAddQuotientCoveringMap_of_comm (euclideanIntLattice d)
    (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance)

/-- The canonical projection $\pi_d : E_d \to \mathbb{T}^d$ is a covering map. -/
theorem isCoveringMap_euclideanTorusMk (d : ℕ) : IsCoveringMap (euclideanTorusMk d) :=
  (isAddQuotientCoveringMap_euclideanTorusMk d).isCoveringMap

/-- Additive isomorphism between $\mathbb{Z}^d$ (`Fin d → ℤ`) and `euclideanIntLattice d`. -/
@[expose] noncomputable def euclideanIntLatticeAddEquiv (d : ℕ) :
    (Fin d → ℤ) ≃+ euclideanIntLattice d :=
  AddEquiv.ofBijective
    ({ toFun := fun k ↦ ⟨euclideanIntCastHom d k, ⟨k, rfl⟩⟩
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun u v ↦ Subtype.ext (map_add _ u v) } :
      (Fin d → ℤ) →+ euclideanIntLattice d)
    ⟨fun _ _ hab ↦ injective_euclideanIntCastHom d (congrArg Subtype.val hab),
      fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩

/-- Coercion of `Dynamics.euclideanIntLatticeAddEquiv` to `EuclideanSpace ℝ (Fin d)` equals
`Dynamics.euclideanIntCastHom`. -/
@[simp, grind =] lemma euclideanIntLatticeAddEquiv_apply_coe (d : ℕ) (k : Fin d → ℤ) :
    (euclideanIntLatticeAddEquiv d k : EuclideanSpace ℝ (Fin d)) = euclideanIntCastHom d k := rfl

/-- Canonical group isomorphism $\mathrm{Multiplicative}(\mathrm{Fin}\,d \to \mathbb{Z}) \simeq_*
\mathrm{deck}(\pi_d)$. -/
@[expose] noncomputable def euclideanTorusDeckMulEquiv (d : ℕ) :
    Multiplicative (Fin d → ℤ) ≃* deck (euclideanTorusMk d) :=
  (AddEquiv.toMultiplicative (euclideanIntLatticeAddEquiv d)).trans
    (IsQuotientCoveringMap.deckMulEquiv
      ((isAddQuotientCoveringMap_euclideanTorusMk d).toMultiplicative _))

/-- Action of a deck transformation under `Dynamics.euclideanTorusDeckMulEquiv` by lattice
translation on `EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =]
lemma euclideanTorusDeckMulEquiv_apply (d : ℕ) (k : Multiplicative (Fin d → ℤ))
    (v : EuclideanSpace ℝ (Fin d)) :
    (euclideanTorusDeckMulEquiv d k).val v = euclideanIntCastHom d k.toAdd + v := by
  rw [euclideanTorusDeckMulEquiv, MulEquiv.trans_apply,
    IsQuotientCoveringMap.deckMulEquiv_apply]; rfl

/-- Canonical group isomorphism $\pi_1(\mathbb{T}^d, x) \simeq_*
\mathrm{Multiplicative}(\mathrm{Fin}\,d \to \mathbb{Z})$ at every basepoint $x \in \mathbb{T}^d$. -/
@[expose] noncomputable def euclideanTorusFundamentalGroupMulEquiv (d : ℕ) (x : EuclideanTorus d) :
    FundamentalGroup (EuclideanTorus d) x ≃* Multiplicative (Fin d → ℤ) :=
  (((isAddQuotientCoveringMap_euclideanTorusMk d).fundamentalGroupEquiv
      ⟨Quotient.out x, Quotient.out_eq x⟩).trans MulOpposite.opMulEquiv.symm).trans
    (AddEquiv.toMultiplicative (euclideanIntLatticeAddEquiv d)).symm

end LocalIsometryAndTopology

section SmallOrbitLiftingAndPeriodicDensity

/-- Small-orbit lifting for integer toral endomorphisms: if
$(1 + \Vert L_A \Vert)(2\varepsilon) < 1$, $\Vert v_0 \Vert < 2\varepsilon$, and every forward
iterate $\overline{F}_A^j(\pi_d(v_0))$ lies in $\pi_d(B(0, 2\varepsilon))$, then
$\Vert L_A^n(v_0) \Vert < 2\varepsilon$ for all $n \in \mathbb{N}$. -/
theorem norm_iterate_euclideanMatrixCLM_lt_of_forall_toralEndo_mem {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℤ) {ε : ℝ}
    (hscale : (1 + ‖euclideanMatrixCLM A‖) * (2 * ε) < 1) {v₀ : EuclideanSpace ℝ (Fin d)}
    (hv₀ : ‖v₀‖ < 2 * ε)
    (horb : ∀ j : ℕ, (⇑(toralEndo A))^[j] (euclideanTorusMk d v₀) ∈
      euclideanTorusMk d '' Metric.ball 0 (2 * ε)) (n : ℕ) :
    ‖(⇑(euclideanMatrixCLM A))^[n] v₀‖ < 2 * ε := by
  induction n with
  | zero => simpa using hv₀
  | succ n ih =>
    obtain ⟨m, hm_ball, hm_eq⟩ := horb (n + 1)
    have hm_norm : ‖m‖ < 2 * ε := by simpa [Metric.mem_ball, dist_zero_right] using hm_ball
    have hmem : (⇑(euclideanMatrixCLM A))^[n + 1] v₀ - m ∈ euclideanIntLattice d :=
      euclideanTorusMk_eq_iff.mp <| by
        rw [euclideanMatrixCLM_iterate_apply, ← toralEndo_mk, toralEndo_pow, hm_eq]
    have hstep_norm : ‖(⇑(euclideanMatrixCLM A))^[n + 1] v₀ - m‖ < 1 := by
      rw [Function.iterate_succ_apply']
      have hle_op : ‖euclideanMatrixCLM A ((⇑(euclideanMatrixCLM A))^[n] v₀)‖ ≤
          ‖euclideanMatrixCLM A‖ * (2 * ε) :=
        ((euclideanMatrixCLM A).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ih.le (norm_nonneg _))
      linarith [norm_sub_le (euclideanMatrixCLM A ((⇑(euclideanMatrixCLM A))^[n] v₀)) m]
    rwa [sub_eq_zero.mp (eq_zero_of_mem_euclideanIntLattice_of_norm_lt_one hmem hstep_norm)]

private lemma mem_periodicPts_toralAuto_of_q_torsion {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) {q : ℕ} (hq : 0 < q) (k : Fin d → ℤ) :
    euclideanTorusMk d ((q : ℝ)⁻¹ • euclideanIntCastHom d k) ∈
      Function.periodicPts ⇑(toralAuto hA) := by
  have : NeZero q := ⟨hq.ne'⟩
  let S : Set (EuclideanTorus d) :=
    Set.range fun r : Fin d → ZMod q ↦
      euclideanTorusMk d ((q : ℝ)⁻¹ • euclideanIntCastHom d fun i ↦ ((r i).val : ℤ))
  have : Finite S := Set.finite_range _
  have hmem_of_int : ∀ m : Fin d → ℤ,
      euclideanTorusMk d ((q : ℝ)⁻¹ • euclideanIntCastHom d m) ∈ S := fun m ↦ by
    let r : Fin d → ZMod q := fun i ↦ (m i : ZMod q)
    have hdiv : ∀ i : Fin d, ∃ t : ℤ, m i - ((r i).val : ℤ) = (q : ℤ) * t := fun i ↦
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp (by simp [r])
    choose t ht using hdiv
    refine ⟨r, (euclideanTorusMk_eq_iff.mpr ⟨t, PiLp.ext fun i ↦ ?_⟩).symm⟩
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hti : (m i : ℝ) - ((r i).val : ℝ) = (q : ℝ) * (t i : ℝ) := by exact_mod_cast ht i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, euclideanIntCastHom_apply]
    calc (t i : ℝ) = (q : ℝ)⁻¹ * ((q : ℝ) * (t i : ℝ)) := by field_simp [hq_ne]
      _ = (q : ℝ)⁻¹ * (m i : ℝ) - (q : ℝ)⁻¹ * ((r i).val : ℝ) := by rw [← hti, mul_sub]
  let p₀ : EuclideanTorus d := euclideanTorusMk d ((q : ℝ)⁻¹ • euclideanIntCastHom d k)
  let seq : ℕ → S := fun m ↦ ⟨(⇑(toralAuto hA))^[m] p₀, by
    change (⇑(toralEndo A))^[m] p₀ ∈ S
    rw [← toralEndo_pow, toralEndo_mk, map_smul, euclideanMatrixCLM_euclideanIntCastHom]
    exact hmem_of_int ((A ^ m) *ᵥ k)⟩
  obtain ⟨m₁, m₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  have heq_val : (⇑(toralAuto hA))^[m₁] p₀ = (⇑(toralAuto hA))^[m₂] p₀ :=
    congrArg Subtype.val heq
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact this m₂ m₁ hne.symm heq.symm heq_val.symm
      (Nat.lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  refine ⟨m₂ - m₁, Nat.sub_pos_of_lt hlt, (toralAuto hA).injective.iterate m₁ ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, heq_val]

/-- Periodic points $\mathrm{Per}(F_A)$ are dense in `EuclideanTorus d` when $|\det A| = 1$. -/
theorem dense_periodicPts_toralAuto {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} (hA : |A.det| = 1) :
    Dense (Function.periodicPts ⇑(toralAuto hA)) := by
  rw [Metric.dense_iff]
  intro p ε hε
  obtain ⟨x, rfl⟩ := surjective_euclideanTorusMk d p
  obtain ⟨q, hq_gt⟩ := exists_nat_gt (Real.sqrt d / ε)
  have hq_pos : 0 < q := Nat.cast_pos.mp <|
    lt_of_le_of_lt (div_nonneg (Real.sqrt_nonneg d) hε.le) hq_gt
  have hq_real_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  let k : Fin d → ℤ := fun i ↦ ⌊(q : ℝ) * x.ofLp i⌋
  let y : EuclideanSpace ℝ (Fin d) := (q : ℝ)⁻¹ • euclideanIntCastHom d k
  refine ⟨euclideanTorusMk d y, ?_, mem_periodicPts_toralAuto_of_q_torsion hA hq_pos k⟩
  have hcoord_sq : ∀ i : Fin d, ‖(x - y).ofLp i‖ ^ 2 ≤ ((q : ℝ)⁻¹) ^ 2 := fun i ↦ by
    have heq_coord : (x - y).ofLp i = (q : ℝ)⁻¹ * ((q : ℝ) * x.ofLp i - (k i : ℝ)) := by
      simp only [y, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, euclideanIntCastHom_apply]
      field_simp [hq_real_pos.ne']
    have habs_le : |(x - y).ofLp i| ≤ (q : ℝ)⁻¹ := by
      rw [heq_coord, abs_mul, abs_of_pos (inv_pos.mpr hq_real_pos),
        abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      exact (mul_le_mul_of_nonneg_left (by linarith [Int.lt_floor_add_one ((q : ℝ) * x.ofLp i)])
        (by positivity)).trans_eq (mul_one _)
    rw [Real.norm_eq_abs]
    exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_pos (inv_pos.mpr hq_real_pos)])
  have hnorm_sq : ‖x - y‖ ^ 2 ≤ (Real.sqrt d / q) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖(x - y).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin d, ((q : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord_sq i
      _ = (Real.sqrt d / q) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d), div_eq_mul_inv, inv_pow]
  have hle_sqrt : ‖x - y‖ ≤ Real.sqrt d / q := by
    have : 0 ≤ Real.sqrt d / q := div_nonneg (Real.sqrt_nonneg d) hq_real_pos.le
    nlinarith [norm_nonneg (x - y)]
  have hxy_lt : ‖x - y‖ < ε := hle_sqrt.trans_lt <|
    (div_lt_iff₀ hq_real_pos).mpr (((div_lt_iff₀ hε).mp hq_gt).trans_eq (mul_comm _ _))
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, ← map_sub, euclideanTorusMk_apply]
  exact QuotientAddGroup.norm_mk_le_norm.trans_lt hxy_lt

/-- Closure formulation $\overline{\mathrm{Per}(F_A)} = \mathbb{T}^d$ when $|\det A| = 1$. -/
theorem closure_periodicPts_toralAuto {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) :
    closure (Function.periodicPts ⇑(toralAuto hA)) = Set.univ :=
  (dense_periodicPts_toralAuto hA).closure_eq

end SmallOrbitLiftingAndPeriodicDensity

end Dynamics
