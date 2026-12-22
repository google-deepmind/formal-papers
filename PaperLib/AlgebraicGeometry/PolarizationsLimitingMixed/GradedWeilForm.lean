module

public import PaperLib.AlgebraicGeometry.PolarizationsLimitingMixed.WeightFiltration
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Monodromy-Twisted Graded Weil Forms and Opposite Graded Pairings

This module develops orthogonal direct sums of bilinear forms along internal submodule
decompositions (`LinearMap.BilinForm.ofIsInternal`), infinitesimal isometries
(`Q (N x) y + Q x (N y) = 0`), weight-orthogonal bilinear forms (`Q(W_k, W_l) = 0` for
`k + l < 2w`), opposite graded pairings `Gr^W_k × Gr^W_{2w - k} → R`, and monodromy-twisted graded
Weil forms `Q_r([x], [y]) = Q(x, N^r y)` on `Gr^W_{w + r}`, proving their `(-1)^{w + r}` symmetry,
`(-1)^j` Lefschetz power-shift identity, orthogonality of distinct Lefschetz primitive powers, and
nondegeneracy on `M_•(N, w)` over fields.

## Main declarations

* `LinearMap.BilinForm.ofIsInternal`: orthogonal direct sum of bilinear forms along an internal
  direct-sum decomposition of submodules.
* `LinearMap.BilinForm.IsInfinitesimalIsometry`, `LinearMap.BilinForm.IsWeightOrthogonal`:
  infinitesimal isometry and central-weight orthogonality predicates.
* `LinearMap.BilinForm.gradedOppositePairing`, `LinearMap.BilinForm.gradedShiftPowMap`,
  `LinearMap.BilinForm.gradedWeilForm`: opposite graded pairing `Gr^W_k × Gr^W_{2w - k} → R` and
  monodromy-twisted graded Weil form `Q_r` on `Gr^W_{w + r}`.
* `LinearMap.BilinForm.gradedWeilForm_symm_weight`, `LinearMap.BilinForm.gradedWeilForm_pow_shift`,
  `LinearMap.BilinForm.gradedWeilForm_gradedShiftPowMap_eq_zero_of_ne`: weight symmetry, power
  shift, and Lefschetz orthogonality.
* `LinearMap.BilinForm.nondegenerate_gradedWeilForm`,
  `LinearMap.BilinForm.separatingLeft_gradedOppositePairing_monodromy`,
  `LinearMap.BilinForm.separatingRight_gradedOppositePairing_monodromy`,
  `LinearMap.BilinForm.nondegenerate_gradedWeilForm_monodromy`: nondegeneracy on `Gr^W_{w + r}` and
  opposite graded pieces of `M_•(N, w)` over fields.

## References

* Mohammad Reza Rahmati, *On the mixed Hodge structure associated to hypersurface
  singularities*, arXiv:1403.1553 (2014) (source licensed under CC BY 4.0).
-/

public section

open scoped DirectSum

namespace LinearMap.BilinForm

section InternalDirectSum

variable {R V ι : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [DecidableEq ι]
variable {M : ι → Submodule R V}

/-- Orthogonal direct sum of bilinear forms `B i` along an internal direct-sum decomposition `M i`
of `V`: distinct summands are orthogonal and the restriction to `M i` recovers `B i`. -/
noncomputable def ofIsInternal (hM : DirectSum.IsInternal M)
    (B : ∀ i, LinearMap.BilinForm R (M i)) : LinearMap.BilinForm R V :=
  LinearMap.BilinForm.congr (LinearEquiv.ofBijective (DirectSum.coeLinearMap M) hM)
    (DirectSum.toModule R ι ((⨁ j, M j) →ₗ[R] R) fun i ↦
      (B i).compl₂ (DirectSum.component R ι (fun j ↦ M j) i))

private theorem ofBijective_symm_eq_lof (hM : DirectSum.IsInternal M) {i : ι} {x : V}
    (hx : x ∈ M i) :
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap M) hM).symm x =
      DirectSum.lof R ι (fun j ↦ M j) i ⟨x, hx⟩ :=
  (LinearEquiv.symm_apply_eq _).mpr (DirectSum.coeLinearMap_lof M i ⟨x, hx⟩).symm

/-- Evaluating `ofIsInternal hM B` on two vectors in the same summand `M i` recovers `B i`. -/
theorem ofIsInternal_apply_of_mem_same (hM : DirectSum.IsInternal M)
    (B : ∀ i, LinearMap.BilinForm R (M i)) {i : ι} {x y : V} (hx : x ∈ M i) (hy : y ∈ M i) :
    ofIsInternal hM B x y = B i ⟨x, hx⟩ ⟨y, hy⟩ := by
  change DirectSum.toModule R ι ((⨁ j, M j) →ₗ[R] R)
    (fun k ↦ (B k).compl₂ (DirectSum.component R ι (fun j ↦ M j) k))
    ((LinearEquiv.ofBijective (DirectSum.coeLinearMap M) hM).symm x)
    ((LinearEquiv.ofBijective (DirectSum.coeLinearMap M) hM).symm y) = _
  rw [ofBijective_symm_eq_lof hM hx, ofBijective_symm_eq_lof hM hy, DirectSum.toModule_lof,
    LinearMap.compl₂_apply, DirectSum.component.lof_self]

/-- Distinct summands `M i` and `M j` (`i ≠ j`) are orthogonal under `ofIsInternal hM B`. -/
theorem ofIsInternal_apply_of_mem_ne (hM : DirectSum.IsInternal M)
    (B : ∀ i, LinearMap.BilinForm R (M i)) {i j : ι} (hij : i ≠ j) {x y : V}
    (hx : x ∈ M i) (hy : y ∈ M j) : ofIsInternal hM B x y = 0 := by
  change DirectSum.toModule R ι ((⨁ k, M k) →ₗ[R] R)
    (fun k ↦ (B k).compl₂ (DirectSum.component R ι (fun l ↦ M l) k))
    ((LinearEquiv.ofBijective (DirectSum.coeLinearMap M) hM).symm x)
    ((LinearEquiv.ofBijective (DirectSum.coeLinearMap M) hM).symm y) = 0
  rw [ofBijective_symm_eq_lof hM hx, ofBijective_symm_eq_lof hM hy, DirectSum.toModule_lof,
    LinearMap.compl₂_apply, DirectSum.component.of]
  split_ifs with hji
  · exact absurd hji.symm hij
  · exact map_zero _

/-- Restricting `ofIsInternal hM B` to the summand `M i` recovers `B i`. -/
@[simp]
theorem ofIsInternal_restrict (hM : DirectSum.IsInternal M)
    (B : ∀ i, LinearMap.BilinForm R (M i)) (i : ι) :
    (ofIsInternal hM B).restrict (M i) = B i :=
  LinearMap.BilinForm.ext fun x y ↦ ofIsInternal_apply_of_mem_same hM B x.property y.property

end InternalDirectSum

section GradedWeilForm

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- An endomorphism `N` of an `R`-module `V` is an **infinitesimal isometry** of `Q` if
`Q (N x) y + Q x (N y) = 0` for all `x, y : V`. -/
def IsInfinitesimalIsometry (Q : LinearMap.BilinForm R V) (N : Module.End R V) : Prop :=
  ∀ x y, Q (N x) y + Q x (N y) = 0

/-- Characterization of `IsInfinitesimalIsometry`: `Q (N x) y + Q x (N y) = 0` for all `x, y`. -/
@[grind =]
theorem isInfinitesimalIsometry_iff {Q : LinearMap.BilinForm R V} {N : Module.End R V} :
    Q.IsInfinitesimalIsometry N ↔ ∀ x y, Q (N x) y + Q x (N y) = 0 := Iff.rfl

private theorem end_pow_add_apply (N : Module.End R V) (a b : ℕ) (x : V) :
    (N ^ a) ((N ^ b) x) = (N ^ (a + b)) x := by
  rw [pow_add, Module.End.mul_eq_comp, LinearMap.comp_apply]

namespace IsInfinitesimalIsometry

variable {Q : LinearMap.BilinForm R V} {N : Module.End R V}

/-- Skew-adjointness of an infinitesimal isometry: `Q (N x) y = -Q x (N y)`. -/
theorem apply_left (h : Q.IsInfinitesimalIsometry N) (x y : V) : Q (N x) y = -Q x (N y) :=
  eq_neg_of_add_eq_zero_left (h x y)

/-- Iterating skew-adjointness: `Q ((N ^ r) x) y = (-1) ^ r * Q x ((N ^ r) y)`. -/
theorem apply_pow_left (h : Q.IsInfinitesimalIsometry N) (r : ℕ) (x y : V) :
    Q ((N ^ r) x) y = (-1 : R) ^ r * Q x ((N ^ r) y) := by
  induction r generalizing x y with
  | zero => simp
  | succ r ih =>
    have h1 := end_pow_add_apply N 1 r x
    have h2 := end_pow_add_apply N r 1 y
    rw [pow_one, Nat.add_comm 1 r] at h1; rw [pow_one] at h2
    rw [← h1, h.apply_left, ih x (N y), h2, pow_succ (-1 : R) r]; ring

/-- Moving `N ^ a` from the left argument to the right multiplies `Q` by `(-1) ^ a`. -/
theorem apply_pow_shift_right (h : Q.IsInfinitesimalIsometry N) (a b : ℕ) (x y : V) :
    Q ((N ^ a) x) ((N ^ b) y) = (-1 : R) ^ a * Q x ((N ^ (a + b)) y) := by
  rw [h.apply_pow_left a, end_pow_add_apply]

/-- Moving `N ^ b` from the right argument to the left multiplies `Q` by `(-1) ^ b`. -/
theorem apply_pow_shift_left (h : Q.IsInfinitesimalIsometry N) (a b : ℕ) (x y : V) :
    Q ((N ^ a) x) ((N ^ b) y) = (-1 : R) ^ b * Q ((N ^ (a + b)) x) y := by
  rw [h.apply_pow_shift_right a b x y, h.apply_pow_left (a + b) x y, pow_add (-1 : R) a b]
  have hsq : (-1 : R) ^ b * (-1 : R) ^ b = 1 := by rw [← mul_pow]; norm_num
  calc (-1 : R) ^ a * Q x ((N ^ (a + b)) y)
      = (-1 : R) ^ a * ((-1 : R) ^ b * (-1 : R) ^ b) * Q x ((N ^ (a + b)) y) := by
          rw [hsq, mul_one]
    _ = (-1 : R) ^ b * ((-1 : R) ^ a * (-1 : R) ^ b * Q x ((N ^ (a + b)) y)) := by ring

/-- The zero endomorphism is an infinitesimal isometry of any bilinear form `Q`. -/
theorem zero (Q : LinearMap.BilinForm R V) : Q.IsInfinitesimalIsometry 0 := fun _ _ ↦ by simp

/-- Negating an infinitesimal isometry of `Q` yields an infinitesimal isometry of `Q`. -/
theorem neg (h : Q.IsInfinitesimalIsometry N) : Q.IsInfinitesimalIsometry (-N) := fun x y ↦ by
  simp only [LinearMap.neg_apply, map_neg, ← neg_add, h x y, neg_zero]

/-- Scaling an infinitesimal isometry of `Q` by `c : R` preserves `IsInfinitesimalIsometry`. -/
theorem smul (c : R) (h : Q.IsInfinitesimalIsometry N) :
    Q.IsInfinitesimalIsometry (c • N) := fun x y ↦ by
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, ← mul_add, h x y, mul_zero]

end IsInfinitesimalIsometry

/-- A bilinear form `Q` is **weight-orthogonal of central weight `w`** with respect to
`W : ℤ → Submodule R V` if `Q x y = 0` whenever `x ∈ W k`, `y ∈ W l`, and `k + l < 2 * w`. -/
def IsWeightOrthogonal (Q : LinearMap.BilinForm R V) (W : ℤ → Submodule R V) (w : ℤ) : Prop :=
  ∀ k l, k + l < 2 * w → ∀ x ∈ W k, ∀ y ∈ W l, Q x y = 0

/-- Unfolded characterization of `IsWeightOrthogonal` for a bilinear form `Q` and filtration
`W`. -/
@[grind =]
theorem isWeightOrthogonal_iff {Q : LinearMap.BilinForm R V} {W : ℤ → Submodule R V} {w : ℤ} :
    Q.IsWeightOrthogonal W w ↔ ∀ k l, k + l < 2 * w → ∀ x ∈ W k, ∀ y ∈ W l, Q x y = 0 := Iff.rfl

/-- Weight-orthogonality of weight `w` implies `W (2 * w - 1 - k) ≤ Q.orthogonal (W k)`. -/
theorem IsWeightOrthogonal.le_orthogonal {Q : LinearMap.BilinForm R V} {W : ℤ → Submodule R V}
    {w : ℤ} (h : Q.IsWeightOrthogonal W w) (k : ℤ) :
    W (2 * w - 1 - k) ≤ Q.orthogonal (W k) :=
  fun y hy x hx ↦ h k (2 * w - 1 - k) (by omega) x hx y hy

/-- Induced bilinear pairing between opposite graded pieces `Gr^W_k` and `Gr^W_l`
(`k + l = 2 * w`). -/
def gradedOppositePairing (Q : LinearMap.BilinForm R V) (W : ℤ → Submodule R V) {w k l : ℤ}
    (hOrth : Q.IsWeightOrthogonal W w) (hkl : k + l = 2 * w) :
    (W k ⧸ (W (k - 1)).submoduleOf (W k)) →ₗ[R] (W l ⧸ (W (l - 1)).submoduleOf (W l)) →ₗ[R] R :=
  LinearMap.liftQ₂ ((W (k - 1)).submoduleOf (W k)) ((W (l - 1)).submoduleOf (W l))
    (Q.compl₁₂ (W k).subtype (W l).subtype)
    (fun x hx ↦ LinearMap.ext fun y ↦ hOrth (k - 1) l (by omega) x.val hx y.val y.property)
    (fun y hy ↦ LinearMap.ext fun x ↦ hOrth k (l - 1) (by omega) x.val x.property y.val hy)

/-- Evaluation of `gradedOppositePairing` on quotient classes `Submodule.Quotient.mk x` and
`Submodule.Quotient.mk y`. -/
@[simp, grind =]
theorem gradedOppositePairing_mk_mk (Q : LinearMap.BilinForm R V) (W : ℤ → Submodule R V)
    {w k l : ℤ} (hOrth : Q.IsWeightOrthogonal W w) (hkl : k + l = 2 * w) (x : W k) (y : W l) :
    Q.gradedOppositePairing W hOrth hkl (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Q x y := by rfl

/-- Right separation of `gradedOppositePairing` when `Q.orthogonal (W k) ≤ W (l - 1)`. -/
theorem separatingRight_gradedOppositePairing (Q : LinearMap.BilinForm R V)
    (W : ℤ → Submodule R V) {w k l : ℤ} (hOrth : Q.IsWeightOrthogonal W w) (hkl : k + l = 2 * w)
    (horth_k : Q.orthogonal (W k) ≤ W (l - 1)) :
    (Q.gradedOppositePairing W hOrth hkl).SeparatingRight := fun u hu ↦ by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  rw [Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap]
  exact horth_k fun x hx ↦ hu (Submodule.Quotient.mk ⟨x, hx⟩)

/-- Left separation of `gradedOppositePairing` when `Q.flip.orthogonal (W l) ≤ W (k - 1)`. -/
theorem separatingLeft_gradedOppositePairing (Q : LinearMap.BilinForm R V)
    (W : ℤ → Submodule R V) {w k l : ℤ} (hOrth : Q.IsWeightOrthogonal W w) (hkl : k + l = 2 * w)
    (horth_l : Q.flip.orthogonal (W l) ≤ W (k - 1)) :
    (Q.gradedOppositePairing W hOrth hkl).SeparatingLeft := fun v hv ↦ by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap]
  exact horth_l fun y hy ↦ hv (Submodule.Quotient.mk ⟨y, hy⟩)

/-- Left separation of `gradedOppositePairing` for reflexive `Q` when
`Q.orthogonal (W l) ≤ W (k - 1)`. -/
theorem separatingLeft_gradedOppositePairing_of_isRefl (Q : LinearMap.BilinForm R V)
    (W : ℤ → Submodule R V) {w k l : ℤ} (hRefl : Q.IsRefl)
    (hOrth : Q.IsWeightOrthogonal W w) (hkl : k + l = 2 * w)
    (horth_l : Q.orthogonal (W l) ≤ W (k - 1)) :
    (Q.gradedOppositePairing W hOrth hkl).SeparatingLeft :=
  Q.separatingLeft_gradedOppositePairing W hOrth hkl fun x hx ↦
    horth_l fun y hy ↦ hRefl x y (hx y hy)

/-- If `N` maps each `W k` into `W (k - 2)`, then `(N ^ r) x ∈ W l` whenever `x ∈ W k` and
`l = k - 2 * r`. -/
theorem mem_filtration_pow_of_map_sub_two {N : Module.End R V} {W : ℤ → Submodule R V}
    (hN_W : ∀ k, (W k).map N ≤ W (k - 2)) (r : ℕ) {k l : ℤ} (hkl : l = k - 2 * (r : ℤ))
    {x : V} (hx : x ∈ W k) : (N ^ r) x ∈ W l := by
  induction r generalizing k l x with
  | zero =>
    have hlk : l = k := by omega
    subst hlk
    rw [pow_zero, Module.End.one_eq_id, LinearMap.id_apply]
    exact hx
  | succ r ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    exact (congrArg W (by omega : l = k - 2 * (r : ℤ) - 2)).symm ▸
      hN_W _ ⟨(N ^ r) x, ih rfl hx, rfl⟩

/-- Induced `R`-linear map `(W k / W (k - 1)) →ₗ[R] (W l / W (l - 1))` of `N ^ r` when
`l = k - 2 * r`. -/
def gradedShiftPowMap (N : Module.End R V) (W : ℤ → Submodule R V)
    (hN_W : ∀ m, (W m).map N ≤ W (m - 2)) {k l : ℤ} (r : ℕ) (hkl : l = k - 2 * (r : ℤ)) :
    (W k ⧸ (W (k - 1)).submoduleOf (W k)) →ₗ[R] (W l ⧸ (W (l - 1)).submoduleOf (W l)) :=
  Submodule.mapQ ((W (k - 1)).submoduleOf (W k)) ((W (l - 1)).submoduleOf (W l))
    ((N ^ r).restrict (p := W k) (q := W l) fun _ hx ↦
      mem_filtration_pow_of_map_sub_two hN_W r hkl hx)
    fun _ hx ↦ mem_filtration_pow_of_map_sub_two hN_W r (by omega) hx

/-- Evaluation of `gradedShiftPowMap` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp, grind =]
theorem gradedShiftPowMap_mk (N : Module.End R V) (W : ℤ → Submodule R V)
    (hN_W : ∀ m, (W m).map N ≤ W (m - 2)) {k l : ℤ} (r : ℕ) (hkl : l = k - 2 * (r : ℤ))
    (x : W k) :
    gradedShiftPowMap N W hN_W r hkl (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ⟨(N ^ r) x, mem_filtration_pow_of_map_sub_two hN_W r hkl x.property⟩ := by rfl

section WeilForm

variable (Q : LinearMap.BilinForm R V) (N : Module.End R V) (W : ℤ → Submodule R V) {w : ℤ}
variable (hN_W : ∀ k, (W k).map N ≤ W (k - 2)) (hOrth : Q.IsWeightOrthogonal W w)

/-- **Monodromy-twisted graded Weil form** `Q_r([x], [y]) = Q x ((N ^ r) y)` on `Gr^W_{w + r}`. -/
def gradedWeilForm (r : ℕ) :
    LinearMap.BilinForm R (W (w + r) ⧸ (W (w + r - 1)).submoduleOf (W (w + r))) :=
  LinearMap.liftQ₂ ((W (w + r - 1)).submoduleOf (W (w + r)))
    ((W (w + r - 1)).submoduleOf (W (w + r)))
    ((Q.compl₂ (N ^ r)).compl₁₂ (W (w + r)).subtype (W (w + r)).subtype)
    (fun x hx ↦ LinearMap.ext fun y ↦
      hOrth (w + r - 1) (w - r) (by omega) x.val hx ((N ^ r) y.val)
        (mem_filtration_pow_of_map_sub_two hN_W r (by omega) y.property))
    (fun y hy ↦ LinearMap.ext fun x ↦
      hOrth (w + r) (w - r - 1) (by omega) x.val x.property ((N ^ r) y.val)
        (mem_filtration_pow_of_map_sub_two hN_W r (by omega) hy))

/-- Evaluation of `gradedWeilForm` on quotient classes `Submodule.Quotient.mk x` and
`Submodule.Quotient.mk y`. -/
@[simp, grind =]
theorem gradedWeilForm_mk_mk (r : ℕ) (x y : W (w + r)) :
    Q.gradedWeilForm N W hN_W hOrth r (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Q x ((N ^ r) y) := by rfl

/-- Expresses `gradedWeilForm` at index `r` via `gradedOppositePairing` and
`gradedShiftPowMap`. -/
theorem gradedWeilForm_eq_gradedOppositePairing (r : ℕ)
    (u v : W (w + r) ⧸ (W (w + r - 1)).submoduleOf (W (w + r))) :
    Q.gradedWeilForm N W hN_W hOrth r u v =
      Q.gradedOppositePairing W hOrth (by ring : w + (r : ℤ) + (w - (r : ℤ)) = 2 * w) u
        (gradedShiftPowMap N W hN_W r (by ring : w - (r : ℤ) = w + (r : ℤ) - 2 * (r : ℤ)) v) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rfl

private theorem negOnePow_natCast_cast (r : ℕ) : (((r : ℤ).negOnePow : ℤ) : R) = (-1 : R) ^ r := by
  induction r with
  | zero => simp
  | succ r ih => push_cast; rw [Int.negOnePow_add, Units.val_mul, Int.cast_mul, ih]; simp [pow_succ]

/-- **Weight symmetry of the graded Weil form.** If `Q` has weight symmetry `(-1) ^ w` and `N` is
an infinitesimal isometry of `Q`, then `Q_r` has weight symmetry `(-1) ^ (w + r)`. -/
theorem gradedWeilForm_symm_weight (hQ : ∀ x y, Q y x = (w.negOnePow : R) * Q x y)
    (hN : Q.IsInfinitesimalIsometry N) (r : ℕ)
    (u v : W (w + r) ⧸ (W (w + r - 1)).submoduleOf (W (w + r))) :
    Q.gradedWeilForm N W hN_W hOrth r v u =
      ((w + r).negOnePow : R) * Q.gradedWeilForm N W hN_W hOrth r u v := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  simp only [gradedWeilForm_mk_mk]
  rw [hQ ((N ^ r) x.val) y.val, hN.apply_pow_left r x.val y.val, Int.negOnePow_add, Units.val_mul,
    Int.cast_mul, negOnePow_natCast_cast, mul_assoc]

/-- **Power-shift identity for `gradedWeilForm`.** Pulling `Q_r` back along
`N ^ j : Gr^W_{w + r + 2j} → Gr^W_{w + r}` multiplies `Q_{r + 2j}` by `(-1) ^ j`. -/
theorem gradedWeilForm_pow_shift (hN : Q.IsInfinitesimalIsometry N) (r j : ℕ)
    (u v : W (w + ↑(r + 2 * j)) ⧸
      (W (w + ↑(r + 2 * j) - 1)).submoduleOf (W (w + ↑(r + 2 * j)))) :
    Q.gradedWeilForm N W hN_W hOrth r
        (gradedShiftPowMap N W hN_W j (by push_cast; ring) u)
        (gradedShiftPowMap N W hN_W j (by push_cast; ring) v) =
      (-1 : R) ^ j * Q.gradedWeilForm N W hN_W hOrth (r + 2 * j) u v := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  simp only [gradedShiftPowMap_mk, gradedWeilForm_mk_mk]
  rw [end_pow_add_apply, hN.apply_pow_shift_right j (r + j) x.val y.val]
  rw [show j + (r + j) = r + 2 * j by omega]

include hN_W hOrth in
/-- Ambient pairing orthogonality of distinct Lefschetz powers of primitive representatives. -/
theorem pow_pairing_eq_zero_of_ne (hN : Q.IsInfinitesimalIsometry N) {r j j' : ℕ} (hjj' : j ≠ j')
    {x y : V} (hx : x ∈ W (w + r + 2 * j))
    (hx_prim : (N ^ (r + 2 * j + 1)) x ∈ W (w - r - 2 * j - 3))
    (hy : y ∈ W (w + r + 2 * j'))
    (hy_prim : (N ^ (r + 2 * j' + 1)) y ∈ W (w - r - 2 * j' - 3)) :
    Q ((N ^ j) x) ((N ^ r) ((N ^ j') y)) = 0 := by
  rw [end_pow_add_apply]
  rcases lt_or_gt_of_ne hjj' with hlt | hgt
  · rw [hN.apply_pow_shift_left j (r + j') x y,
      show j + (r + j') = (j' - j - 1) + (r + 2 * j + 1) by omega, ← end_pow_add_apply]
    have hmem := mem_filtration_pow_of_map_sub_two hN_W (j' - j - 1) rfl hx_prim
    rw [hOrth _ (w + r + 2 * j') (by omega) _ hmem y hy, mul_zero]
  · rw [hN.apply_pow_shift_right j (r + j') x y,
      show j + (r + j') = (j - j' - 1) + (r + 2 * j' + 1) by omega, ← end_pow_add_apply]
    have hmem := mem_filtration_pow_of_map_sub_two hN_W (j - j' - 1) rfl hy_prim
    rw [hOrth (w + r + 2 * j) _ (by omega) x hx _ hmem, mul_zero]

/-- **Orthogonality of distinct Lefschetz primitive powers under `gradedWeilForm`.** -/
theorem gradedWeilForm_gradedShiftPowMap_eq_zero_of_ne (hN : Q.IsInfinitesimalIsometry N)
    {r j j' : ℕ} (hjj' : j ≠ j')
    (u : W (w + ↑(r + 2 * j)) ⧸
      (W (w + ↑(r + 2 * j) - 1)).submoduleOf (W (w + ↑(r + 2 * j))))
    (hu : gradedShiftPowMap N W hN_W (r + 2 * j + 1)
      (by push_cast; ring : w - (r : ℤ) - 2 * (j : ℤ) - 2 =
        w + ↑(r + 2 * j) - 2 * ↑(r + 2 * j + 1)) u = 0)
    (v : W (w + ↑(r + 2 * j')) ⧸
      (W (w + ↑(r + 2 * j') - 1)).submoduleOf (W (w + ↑(r + 2 * j'))))
    (hv : gradedShiftPowMap N W hN_W (r + 2 * j' + 1)
      (by push_cast; ring : w - (r : ℤ) - 2 * (j' : ℤ) - 2 =
        w + ↑(r + 2 * j') - 2 * ↑(r + 2 * j' + 1)) v = 0) :
    Q.gradedWeilForm N W hN_W hOrth r
      (gradedShiftPowMap N W hN_W j (by push_cast; ring) u)
      (gradedShiftPowMap N W hN_W j' (by push_cast; ring) v) = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [gradedShiftPowMap_mk, Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf,
    Submodule.mem_comap, Submodule.coe_subtype] at hu hv
  simp only [gradedShiftPowMap_mk, gradedWeilForm_mk_mk]
  have hx' : x.val ∈ W (w + (r : ℤ) + 2 * (j : ℤ)) := by
    have heq : w + ↑(r + 2 * j) = w + (r : ℤ) + 2 * (j : ℤ) := by push_cast; ring
    exact heq ▸ x.property
  have hu' : (N ^ (r + 2 * j + 1)) x.val ∈ W (w - (r : ℤ) - 2 * (j : ℤ) - 3) := by
    have heq : w - (r : ℤ) - 2 * (j : ℤ) - 2 - 1 = w - (r : ℤ) - 2 * (j : ℤ) - 3 := by ring
    exact heq ▸ hu
  have hy' : y.val ∈ W (w + (r : ℤ) + 2 * (j' : ℤ)) := by
    have heq : w + ↑(r + 2 * j') = w + (r : ℤ) + 2 * (j' : ℤ) := by push_cast; ring
    exact heq ▸ y.property
  have hv' : (N ^ (r + 2 * j' + 1)) y.val ∈ W (w - (r : ℤ) - 2 * (j' : ℤ) - 3) := by
    have heq : w - (r : ℤ) - 2 * (j' : ℤ) - 2 - 1 = w - (r : ℤ) - 2 * (j' : ℤ) - 3 := by ring
    exact heq ▸ hv
  exact Q.pow_pairing_eq_zero_of_ne N W hN_W hOrth hN hjj' hx' hu' hy' hv'

/-- Left separation of `gradedWeilForm` from left separation of `gradedOppositePairing` and
surjectivity of `gradedShiftPowMap`. -/
theorem separatingLeft_gradedWeilForm {r : ℕ}
    (hsep : (Q.gradedOppositePairing W hOrth
      (by ring : w + (r : ℤ) + (w - (r : ℤ)) = 2 * w)).SeparatingLeft)
    (hsurj : Function.Surjective
      (gradedShiftPowMap N W hN_W r (by ring : w - (r : ℤ) = w + (r : ℤ) - 2 * (r : ℤ)))) :
    (Q.gradedWeilForm N W hN_W hOrth r).SeparatingLeft := fun u hu ↦
  hsep u fun v' ↦ by
    obtain ⟨v, rfl⟩ := hsurj v'
    rw [← Q.gradedWeilForm_eq_gradedOppositePairing N W hN_W hOrth r u v]; exact hu v

/-- Right separation of `gradedWeilForm` from right separation of `gradedOppositePairing` and
injectivity of `gradedShiftPowMap`. -/
theorem separatingRight_gradedWeilForm {r : ℕ}
    (hsep : (Q.gradedOppositePairing W hOrth
      (by ring : w + (r : ℤ) + (w - (r : ℤ)) = 2 * w)).SeparatingRight)
    (hinj : Function.Injective
      (gradedShiftPowMap N W hN_W r (by ring : w - (r : ℤ) = w + (r : ℤ) - 2 * (r : ℤ)))) :
    (Q.gradedWeilForm N W hN_W hOrth r).SeparatingRight := fun v hv ↦ by
  apply hinj
  rw [map_zero]
  exact hsep _ fun u ↦ by
    rw [← Q.gradedWeilForm_eq_gradedOppositePairing N W hN_W hOrth r u v]; exact hv u

/-- **Nondegeneracy of the monodromy-twisted graded Weil form.** When `Q` is reflexive,
`Q.orthogonal (W k) = W (2 * w - 1 - k)` for every `k`, and the graded map
`N ^ r : Gr^W_{w + r} → Gr^W_{w - r}` is bijective, `Q_r` is nondegenerate on `Gr^W_{w + r}`. -/
theorem nondegenerate_gradedWeilForm (hRefl : Q.IsRefl)
    (hselfDual : ∀ k, Q.orthogonal (W k) = W (2 * w - 1 - k)) {r : ℕ}
    (hbij : Function.Bijective
      (gradedShiftPowMap N W hN_W r (by ring : w - (r : ℤ) = w + (r : ℤ) - 2 * (r : ℤ)))) :
    (Q.gradedWeilForm N W hN_W hOrth r).Nondegenerate :=
  ⟨Q.separatingLeft_gradedWeilForm N W hN_W hOrth
      (Q.separatingLeft_gradedOppositePairing_of_isRefl W hRefl hOrth _
        ((hselfDual (w - r)).trans_le (le_of_eq (congrArg W (by ring))))) hbij.2,
    Q.separatingRight_gradedWeilForm N W hN_W hOrth
      (Q.separatingRight_gradedOppositePairing W hOrth _
        ((hselfDual (w + r)).trans_le (le_of_eq (congrArg W (by ring))))) hbij.1⟩

end WeilForm

end GradedWeilForm

end LinearMap.BilinForm

namespace LinearMap.BilinForm

section MonodromyBridge
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Every infinitesimal isometry `N` of `Q` makes `Q` weight-orthogonal of weight `w` with respect
to `N.monodromyWeightFiltration w`. -/
theorem IsInfinitesimalIsometry.isWeightOrthogonal_monodromyWeightFiltration
    {Q : LinearMap.BilinForm R V} {N : Module.End R V} (hN : Q.IsInfinitesimalIsometry N) (w : ℤ) :
    Q.IsWeightOrthogonal (N.monodromyWeightFiltration w) w :=
  fun _ _ hkl _ hx _ hy ↦ Module.End.bilinForm_eq_zero_of_mem_monodromyWeightFiltration hN hkl hx hy

/-- `gradedShiftPowMap` on `(w + r, w - r)` coincides with `Module.End.lefschetzGradedMap`. -/
theorem gradedShiftPowMap_eq_lefschetzGradedMap (N : Module.End R V) (W : ℤ → Submodule R V)
    (hN_W : ∀ k, (W k).map N ≤ W (k - 2)) (w : ℤ) (r : ℕ) :
    gradedShiftPowMap N W hN_W r (by ring : w - (r : ℤ) = w + (r : ℤ) - 2 * (r : ℤ)) =
      Module.End.lefschetzGradedMap N W hN_W w r := by
  apply LinearMap.ext; intro q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [gradedShiftPowMap_mk, Module.End.lefschetzGradedMap_mk]

end MonodromyBridge

section MonodromyField
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Over a field, for a nilpotent infinitesimal isometry `N` of a reflexive nondegenerate form `Q`,
the opposite graded pairing on `M_k(N, w) / M_{k - 1}(N, w)` is left-separating. -/
theorem separatingLeft_gradedOppositePairing_monodromy {Q : LinearMap.BilinForm K V}
    {N : Module.End K V} (hNil : IsNilpotent N) (hQ : Q.Nondegenerate) (hRefl : Q.IsRefl)
    (hBN : Q.IsInfinitesimalIsometry N) {w k l : ℤ} (hkl : k + l = 2 * w) :
    (Q.gradedOppositePairing (N.monodromyWeightFiltration w)
      (hBN.isWeightOrthogonal_monodromyWeightFiltration w) hkl).SeparatingLeft :=
  Q.separatingLeft_gradedOppositePairing_of_isRefl _ hRefl _ hkl <| by
    rw [Module.End.orthogonal_monodromyWeightFiltration_eq hNil hQ hBN w l]
    exact le_of_eq (congrArg (N.monodromyWeightFiltration w) (by omega))

/-- Over a field, for a nilpotent infinitesimal isometry `N` of a nondegenerate form `Q`,
the opposite graded pairing on `M_l(N, w) / M_{l - 1}(N, w)` is right-separating. -/
theorem separatingRight_gradedOppositePairing_monodromy {Q : LinearMap.BilinForm K V}
    {N : Module.End K V} (hNil : IsNilpotent N) (hQ : Q.Nondegenerate)
    (hBN : Q.IsInfinitesimalIsometry N) {w k l : ℤ} (hkl : k + l = 2 * w) :
    (Q.gradedOppositePairing (N.monodromyWeightFiltration w)
      (hBN.isWeightOrthogonal_monodromyWeightFiltration w) hkl).SeparatingRight :=
  Q.separatingRight_gradedOppositePairing _ _ hkl <| by
    rw [Module.End.orthogonal_monodromyWeightFiltration_eq hNil hQ hBN w k]
    exact le_of_eq (congrArg (N.monodromyWeightFiltration w) (by omega))

/-- Over a field, for a nilpotent infinitesimal isometry `N` of a reflexive nondegenerate form `Q`,
the monodromy-twisted graded Weil form `Q_r` on `Gr^{M(N,w)}_{w + r} V` is nondegenerate. -/
theorem nondegenerate_gradedWeilForm_monodromy {Q : LinearMap.BilinForm K V} {N : Module.End K V}
    (hNil : IsNilpotent N) (hQ : Q.Nondegenerate) (hRefl : Q.IsRefl)
    (hBN : Q.IsInfinitesimalIsometry N) (w : ℤ) (r : ℕ) :
    (Q.gradedWeilForm N (N.monodromyWeightFiltration w) (N.map_monodromyWeightFiltration_le w)
      (hBN.isWeightOrthogonal_monodromyWeightFiltration w) r).Nondegenerate := by
  refine Q.nondegenerate_gradedWeilForm N (N.monodromyWeightFiltration w)
    (N.map_monodromyWeightFiltration_le w) (hBN.isWeightOrthogonal_monodromyWeightFiltration w)
    hRefl (fun k ↦ Module.End.orthogonal_monodromyWeightFiltration_eq hNil hQ hBN w k) ?_
  rw [gradedShiftPowMap_eq_lefschetzGradedMap, Module.End.lefschetzGradedMap_eq_monodromyGradedMap]
  exact
    (Module.End.isMonodromyWeightFiltration_monodromyWeightFiltration hNil w).bijective_graded r

end MonodromyField

end LinearMap.BilinForm

namespace LinearMap.BilinForm

/-- Standard symplectic form `(u, v) ↦ u.1 * v.2 - u.2 * v.1` on `ℚ × ℚ`. -/
def symplecticProd : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun u v ↦ u.1 * v.2 - u.2 * v.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Evaluation of `symplecticProd` on pairs `u, v : ℚ × ℚ`. -/
@[simp]
theorem symplecticProd_apply (u v : ℚ × ℚ) : symplecticProd u v = u.1 * v.2 - u.2 * v.1 := by rfl

/-- Nilpotent Jordan shift `(u.1, u.2) ↦ (0, u.1)` on `ℚ × ℚ`. -/
def nilpotentProd : Module.End ℚ (ℚ × ℚ) := (LinearMap.inr ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)

/-- Evaluation of `nilpotentProd` on `u : ℚ × ℚ`. -/
@[simp]
theorem nilpotentProd_apply (u : ℚ × ℚ) : nilpotentProd u = (0, u.1) := by rfl

/-- Monodromy weight filtration on `ℚ × ℚ` centered at `w = 1` for `nilpotentProd`. -/
def monodromyFiltrationProd (k : ℤ) : Submodule ℚ (ℚ × ℚ) :=
  if k < 0 then ⊥ else if k < 2 then LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) else ⊤

/-- `nilpotentProd` is an infinitesimal isometry of `symplecticProd`. -/
theorem isInfinitesimalIsometry_symplecticProd :
    symplecticProd.IsInfinitesimalIsometry nilpotentProd := fun u v ↦ by
  simp only [symplecticProd_apply, nilpotentProd_apply]; ring

/-- The identity endomorphism is not an infinitesimal isometry of `symplecticProd`. -/
theorem not_isInfinitesimalIsometry_symplecticProd_id :
    ¬ symplecticProd.IsInfinitesimalIsometry LinearMap.id := fun h ↦ by
  have hval := h (1, 0) (0, 1); norm_num [symplecticProd_apply] at hval

/-- `nilpotentProd` shifts `monodromyFiltrationProd` downward by `2`. -/
theorem map_monodromyFiltrationProd_le (k : ℤ) :
    (monodromyFiltrationProd k).map nilpotentProd ≤ monodromyFiltrationProd (k - 2) := by
  rintro _ ⟨u, hu, rfl⟩
  by_cases hk0 : k < 0
  · have hu0 : u = 0 := by simpa [monodromyFiltrationProd, hk0] using hu
    rw [hu0, map_zero]; exact zero_mem _
  · by_cases hk2 : k < 2
    · have hu1 : u.1 = 0 := by simpa [monodromyFiltrationProd, hk0, hk2] using hu
      rw [show nilpotentProd u = 0 from Prod.ext rfl hu1]; exact zero_mem _
    · rw [monodromyFiltrationProd]; split_ifs <;> first | omega | simp_all

/-- `symplecticProd` is weight-orthogonal of central weight `1` for
`monodromyFiltrationProd`. -/
theorem isWeightOrthogonal_symplecticProd :
    symplecticProd.IsWeightOrthogonal monodromyFiltrationProd 1 := by
  intro k l hkl u hu v hv
  by_cases hk0 : k < 0
  · simp [show u = 0 by simpa [monodromyFiltrationProd, hk0] using hu]
  · by_cases hl0 : l < 0
    · simp [show v = 0 by simpa [monodromyFiltrationProd, hl0] using hv]
    · have hu1 : u.1 = 0 := by simpa [monodromyFiltrationProd, hk0, show k < 2 by omega] using hu
      have hv1 : v.1 = 0 := by simpa [monodromyFiltrationProd, hl0, show l < 2 by omega] using hv
      simp [symplecticProd_apply, hu1, hv1]

/-- `symplecticProd` is not weight-orthogonal of central weight `2` for
`monodromyFiltrationProd`. -/
theorem not_isWeightOrthogonal_symplecticProd_two :
    ¬ symplecticProd.IsWeightOrthogonal monodromyFiltrationProd 2 := fun h ↦ by
  have hzero := h 2 0 (by omega) (1, 0) (by simp [monodromyFiltrationProd])
    (0, 1) (by simp [monodromyFiltrationProd])
  norm_num [symplecticProd_apply] at hzero

/-- Active non-vacuity witness for `nondegenerate_gradedWeilForm` on the nontrivial graded quotient
`Gr^W_2` of `ℚ × ℚ`. -/
theorem nondegenerate_gradedWeilForm_symplecticProd :
    Nontrivial (monodromyFiltrationProd ((1 : ℤ) + (1 : ℕ)) ⧸
      (monodromyFiltrationProd ((1 : ℤ) + (1 : ℕ) - 1)).submoduleOf
        (monodromyFiltrationProd ((1 : ℤ) + (1 : ℕ)))) ∧
      (symplecticProd.gradedWeilForm nilpotentProd monodromyFiltrationProd
        map_monodromyFiltrationProd_le isWeightOrthogonal_symplecticProd 1).Nondegenerate := by
  refine ⟨⟨0, Submodule.Quotient.mk ⟨(1, 0), by simp [monodromyFiltrationProd]⟩, fun h0 ↦ ?_⟩, ?_⟩
  · have hmem := (Submodule.Quotient.mk_eq_zero _).mp h0.symm
    rw [Submodule.submoduleOf, Submodule.mem_comap] at hmem
    norm_num [monodromyFiltrationProd] at hmem
  · refine symplecticProd.nondegenerate_gradedWeilForm nilpotentProd monodromyFiltrationProd
      map_monodromyFiltrationProd_le isWeightOrthogonal_symplecticProd
      (fun u v huv ↦ by simp only [symplecticProd_apply] at huv ⊢; linarith)
      (fun k ↦ le_antisymm (fun v hv ↦ ?_) (isWeightOrthogonal_symplecticProd.le_orthogonal k))
      ⟨fun u₁ u₂ hu ↦ ?_, fun v ↦ ?_⟩
    · by_cases hk0 : k < 0
      · rw [monodromyFiltrationProd]; split_ifs <;> first | omega | simp_all
      · by_cases hk2 : k < 2
        · have hv1 := hv (0, 1) (by simp [monodromyFiltrationProd, hk0, hk2])
          simp only [symplecticProd_apply, zero_mul, one_mul, zero_sub, neg_eq_zero] at hv1
          rw [monodromyFiltrationProd]; split_ifs <;> first | omega | simp_all
        · have hv1 := hv (0, 1) (by simp [monodromyFiltrationProd, hk0, hk2])
          have hv2 := hv (1, 0) (by simp [monodromyFiltrationProd, hk0, hk2])
          simp only [symplecticProd_apply] at hv1 hv2
          rw [show v = (0, 0) from Prod.ext (by linarith) (by linarith)]; exact zero_mem _
    · obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ u₁
      obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ u₂
      rw [gradedShiftPowMap_mk, gradedShiftPowMap_mk, Submodule.Quotient.eq, Submodule.submoduleOf,
        Submodule.mem_comap, Submodule.coe_subtype, AddSubgroupClass.coe_sub] at hu
      rw [Submodule.Quotient.eq, Submodule.submoduleOf, Submodule.mem_comap,
        Submodule.coe_subtype, AddSubgroupClass.coe_sub]
      rw [show monodromyFiltrationProd (1 - (1 : ℕ) - 1) = ⊥ by simp [monodromyFiltrationProd],
        Submodule.mem_bot] at hu
      change (nilpotentProd ^ 1) x₁.val - (nilpotentProd ^ 1) x₂.val = 0 at hu
      rw [pow_one, nilpotentProd_apply, nilpotentProd_apply] at hu
      rw [show monodromyFiltrationProd (1 + (1 : ℕ) - 1) =
        LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) by simp [monodromyFiltrationProd], LinearMap.mem_ker]
      exact congrArg Prod.snd hu
    · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      have hy1 : y.val.1 = 0 := by simpa [monodromyFiltrationProd] using y.property
      refine ⟨Submodule.Quotient.mk ⟨(y.val.2, 0), by simp [monodromyFiltrationProd]⟩, ?_⟩
      rw [gradedShiftPowMap_mk, Submodule.Quotient.eq, Submodule.submoduleOf,
        Submodule.mem_comap, Submodule.coe_subtype, AddSubgroupClass.coe_sub]
      rw [show (nilpotentProd ^ 1) (y.val.2, 0) - y.val = 0 by
        rw [pow_one, nilpotentProd_apply, sub_eq_zero]; exact Prod.ext hy1.symm rfl]
      exact zero_mem _

end LinearMap.BilinForm
