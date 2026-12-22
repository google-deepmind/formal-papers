module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Basic.Real.Sign

/-!
# Rank-One Diagonal Perturbations, Stieltjes Resolvents, and Secular Inversion

For finite-dimensional real matrices indexed by `[Fintype n] [DecidableEq n]`, this module develops
the rank-one resolvent calculus, Borel-measurable Stieltjes resolvent carriers, openness of the
regular secular locus, and sharpness counterexamples for rank-one secular perturbations:

1. **Single-site diagonal perturbations and measurable resolvent carriers**:
   `Matrix.diagonal_update_zero_add_single` and `Matrix.add_diagonal_update` split a diagonal
   potential at site `x : n` into a zero-updated background plus `Matrix.single x x t`. On any
   `B : Matrix n n ℝ` and `z : ℝ`, `Matrix.diagResolventEntry`, `Matrix.secularCoupling`,
   `Matrix.resolventColVec`, and `Matrix.resolventUnitVec` form `(B - z • 1)⁻¹ x x`, its negative
   reciprocal, the `x`-th resolvent column, and its unit-sphere normalization (falling back to
   `EuclideanSpace.single x 1`), while `Matrix.secularRegSet` isolates the open regular set
   `{z | IsUnit (B - z • 1) ∧ diagResolventEntry B x z ≠ 0}`. All carriers are jointly Borel
   measurable in `(B, z)` and `(B, z, x)`.
2. **Rank-one coupling uniqueness, resolvent inversion, and converse construction**:
   `Matrix.IsSymm.eq_of_add_single_mulVec_eq_smul` proves unconditional coupling uniqueness for
   symmetric `B`, and `Matrix.IsSymm.isUnit_sub_smul_of_simple_and_ne_zero` deduces
   `IsUnit (B - z • 1)` from simple perturbed spectrum when `t ≠ 0` and `φ x ≠ 0`. Under
   `IsUnit (B - z • 1)`, any unit eigenvector `φ` of `B + single x x t` at `z` satisfies
   `z ∈ secularRegSet B x`, `t = secularCoupling B x z`, and `φ = -Real.sign (t * φ x) • ψ`, with
   the converse eigenvalue identity holding on all of `secularRegSet B x`.
3. **Hypothesis-sharpness counterexamples**: `Matrix.singularResolventWitness` (`Fin 3`) and
   `Matrix.signAmbiguityWitness` (`Fin 2`) witness sharpness of `IsUnit (B - z • 1)` and of
   `-Real.sign (t * φ x)`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Matrix.diagonal_update_zero_add_single`, `Matrix.add_diagonal_update`,
  `Matrix.isSymm_single_same`, `Matrix.IsSymm.add_single_same`, `Matrix.continuous_add_single_same`.
- `Matrix.diagResolventEntry`, `Matrix.secularCoupling`, `Matrix.resolventColVec`,
  `Matrix.resolventUnitVec`, `Matrix.secularRegSet`, `Matrix.isOpen_secularRegSet`,
  `Matrix.measurable_diagResolventEntry`, `Matrix.measurable_secularCoupling`,
  `Matrix.measurable_resolventColVec`, `Matrix.measurable_resolventUnitVec`.
- `Matrix.IsSymm.eq_of_add_single_mulVec_eq_smul`,
  `Matrix.IsSymm.isUnit_sub_smul_of_simple_and_ne_zero`,
  `Matrix.eq_secularCoupling_of_add_single_mulVec_eq_smul`,
  `Matrix.coe_eq_neg_sign_smul_resolventUnitVec_of_add_single_mulVec_eq_smul`,
  `Matrix.add_single_secularCoupling_mulVec_resolventUnitVec`.
- `Matrix.singularResolventWitness`, `Matrix.signAmbiguityWitness`.

## References

* Raphael Ducatez, *Random centers of localization for random operators*, arXiv:2406.07035
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Single-Site Diagonal Perturbations and Stieltjes Resolvent Carriers -/

section SingleSiteDiag

variable {n : Type*} [DecidableEq n]

/-- Split `diagonal v` at `x` into `diagonal (Function.update v x 0)` and `single x x (v x)`. -/
theorem diagonal_update_zero_add_single (v : n → ℝ) (x : n) :
    diagonal (Function.update v x 0) + single x x (v x) = diagonal v := by
  rw [← diagonal_single]; ext i j
  by_cases hij : i = j
  · subst hij; by_cases hx : i = x <;> simp [hx]
  · simp [hij]

/-- Adding a diagonal potential updated to `t` at site `x` splits off `single x x t`. -/
theorem add_diagonal_update (T : Matrix n n ℝ) (v : n → ℝ) (x : n) (t : ℝ) :
    T + diagonal (Function.update v x t) =
      (T + diagonal (Function.update v x 0)) + single x x t := by
  rw [add_assoc]; congr 1
  simpa only [Function.update_idem, Function.update_self] using
    (diagonal_update_zero_add_single (Function.update v x t) x).symm

/-- A diagonal matrix unit `single x x t` is symmetric. -/
theorem isSymm_single_same (x : n) (t : ℝ) : (single x x t).IsSymm := by
  rw [IsSymm, transpose_single]

/-- Adding a diagonal matrix unit `single x x t` preserves symmetry. -/
theorem IsSymm.add_single_same {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) (t : ℝ) :
    (B + single x x t).IsSymm := hB.add (isSymm_single_same x t)

/-- Joint continuity of `(B, t) ↦ B + single x x t` on `Matrix n n ℝ × ℝ`. -/
theorem continuous_add_single_same (x : n) :
    Continuous (fun p : Matrix n n ℝ × ℝ ↦ p.1 + single x x p.2) := by
  have hs : (fun p : Matrix n n ℝ × ℝ ↦ single x x p.2) = fun p ↦ p.2 • single x x (1 : ℝ) := by
    funext p; simp [smul_single]
  rw [funext fun p ↦ congrArg (p.1 + ·) (congrFun hs p)]
  exact continuous_fst.add (continuous_snd.smul continuous_const)

end SingleSiteDiag

section ResolventCarriers

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma matrix_inv_neg (A : Matrix n n ℝ) : (-A)⁻¹ = -A⁻¹ := by
  rw [nonsing_inv_eq_ringInverse, nonsing_inv_eq_ringInverse]
  by_cases h : IsUnit A
  · obtain ⟨u, rfl⟩ := h
    have hu : (-(u : Matrix n n ℝ)) = ((-u : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) := by simp
    rw [hu, Ring.inverse_unit, Ring.inverse_unit, inv_neg, Units.val_neg]
  · rw [Ring.inverse_non_unit _ (by rwa [IsUnit.neg_iff]), Ring.inverse_non_unit _ h, neg_zero]

/-- The `(x, x)` diagonal entry `(B - z • 1)⁻¹ x x` of the matrix resolvent of `B` at `z`. -/
noncomputable def diagResolventEntry (B : Matrix n n ℝ) (x : n) (z : ℝ) : ℝ := (B - z • 1)⁻¹ x x

theorem diagResolventEntry_def (B : Matrix n n ℝ) (x : n) (z : ℝ) :
    diagResolventEntry B x z = (B - z • 1)⁻¹ x x := by rfl

/-- The rank-one secular coupling function `-(diagResolventEntry B x z)⁻¹` at site `x`. -/
noncomputable def secularCoupling (B : Matrix n n ℝ) (x : n) (z : ℝ) : ℝ :=
  -(diagResolventEntry B x z)⁻¹

theorem secularCoupling_def (B : Matrix n n ℝ) (x : n) (z : ℝ) :
    secularCoupling B x z = -(diagResolventEntry B x z)⁻¹ := by rfl

/-- The reciprocal of the `(x, x)` entry of `(z • 1 - B)⁻¹` equals `secularCoupling B x z`. -/
theorem inv_sub_diag_inv_eq_secularCoupling (B : Matrix n n ℝ) (x : n) (z : ℝ) :
    ((z • (1 : Matrix n n ℝ) - B)⁻¹ x x)⁻¹ = secularCoupling B x z := by
  have hsub : z • (1 : Matrix n n ℝ) - B = -(B - z • 1) := (neg_sub _ _).symm
  rw [hsub, matrix_inv_neg, Matrix.neg_apply, inv_neg, ← diagResolventEntry_def,
    ← secularCoupling_def]

/-- The `x`-th column `(B - z • 1)⁻¹ *ᵥ Pi.single x 1` of the resolvent in `EuclideanSpace ℝ n`. -/
noncomputable def resolventColVec (B : Matrix n n ℝ) (x : n) (z : ℝ) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 ((B - z • 1)⁻¹ *ᵥ Pi.single x 1)

theorem resolventColVec_def (B : Matrix n n ℝ) (x : n) (z : ℝ) :
    resolventColVec B x z = WithLp.toLp 2 ((B - z • 1)⁻¹ *ᵥ Pi.single x 1) := by rfl

/-- Coordinate evaluation of `Matrix.resolventColVec`. -/
@[simp, grind =]
theorem resolventColVec_apply (B : Matrix n n ℝ) (x : n) (z : ℝ) (y : n) :
    resolventColVec B x z y = (B - z • 1)⁻¹ y x := by
  simp only [resolventColVec_def, PiLp.toLp_apply, mulVec_single_one, col_apply]

/-- At coordinate `x`, `resolventColVec B x z x` equals `diagResolventEntry B x z`. -/
theorem resolventColVec_apply_self (B : Matrix n n ℝ) (x : n) (z : ℝ) :
    resolventColVec B x z x = diagResolventEntry B x z := resolventColVec_apply B x z x

/-- For symmetric `B`, `resolventColVec B x z y` equals the row entry `(B - z • 1)⁻¹ x y`. -/
theorem IsSymm.resolventColVec_apply {B : Matrix n n ℝ} (hB : B.IsSymm) (x : n) (z : ℝ) (y : n) :
    resolventColVec B x z y = (B - z • 1)⁻¹ x y :=
  (Matrix.resolventColVec_apply B x z y).trans (((hB.sub (isSymm_one.smul z)).inv).apply x y)

/-- Unit-sphere normalization of `Matrix.resolventColVec B x z`, falling back measurably to
`EuclideanSpace.single x 1` when `resolventColVec B x z = 0`. -/
noncomputable def resolventUnitVec (B : Matrix n n ℝ) (x : n) (z : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ n) 1 :=
  ⟨if resolventColVec B x z = 0 then EuclideanSpace.single x (1 : ℝ)
    else ‖resolventColVec B x z‖⁻¹ • resolventColVec B x z, by
    rw [mem_sphere_zero_iff_norm]; split_ifs with h
    · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem resolventUnitVec_def (B : Matrix n n ℝ) (x : n) (z : ℝ) :
    (resolventUnitVec B x z : EuclideanSpace ℝ n) =
      if resolventColVec B x z = 0 then EuclideanSpace.single x (1 : ℝ)
      else ‖resolventColVec B x z‖⁻¹ • resolventColVec B x z := by rfl

/-- When `resolventColVec B x z ≠ 0`, `resolventUnitVec B x z` normalizes it. -/
theorem resolventUnitVec_of_ne_zero {B : Matrix n n ℝ} {x : n} {z : ℝ}
    (h : resolventColVec B x z ≠ 0) :
    (resolventUnitVec B x z : EuclideanSpace ℝ n) =
      ‖resolventColVec B x z‖⁻¹ • resolventColVec B x z := by
  rw [resolventUnitVec_def, ite_eq_right_iff.mpr fun h0 ↦ (h h0).elim]

/-- The squared coordinates of `resolventUnitVec B x z` sum to `1` over `y : n`. -/
theorem sum_sq_resolventUnitVec (B : Matrix n n ℝ) (x : n) (z : ℝ) :
    ∑ y : n, ((resolventUnitVec B x z : EuclideanSpace ℝ n) y) ^ 2 = 1 := by
  have hsq : ‖(resolventUnitVec B x z : EuclideanSpace ℝ n)‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.mp (resolventUnitVec B x z).property, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa only [Real.norm_eq_abs, sq_abs] using hsq

/-- Regular secular set `{z : ℝ | IsUnit (B - z • 1) ∧ diagResolventEntry B x z ≠ 0}`. -/
def secularRegSet (B : Matrix n n ℝ) (x : n) : Set ℝ :=
  {z : ℝ | IsUnit (B - z • 1) ∧ diagResolventEntry B x z ≠ 0}

theorem secularRegSet_def (B : Matrix n n ℝ) (x : n) :
    secularRegSet B x = {z : ℝ | IsUnit (B - z • 1) ∧ diagResolventEntry B x z ≠ 0} := by rfl

/-- Membership characterization for `Matrix.secularRegSet`. -/
@[simp, grind =]
theorem mem_secularRegSet_iff {B : Matrix n n ℝ} {x : n} {z : ℝ} :
    z ∈ secularRegSet B x ↔ IsUnit (B - z • 1) ∧ diagResolventEntry B x z ≠ 0 := by rfl

end ResolventCarriers

section OpennessAndMeasurability

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Joint Borel measurability of `(B, z) ↦ (B - z • 1)⁻¹` on `Matrix n n ℝ × ℝ`. -/
theorem measurable_inv_sub_smul_one :
    Measurable (fun p : Matrix n n ℝ × ℝ ↦ (p.1 - p.2 • (1 : Matrix n n ℝ))⁻¹) := by
  have hshift : Continuous (fun p : Matrix n n ℝ × ℝ ↦ p.1 - p.2 • (1 : Matrix n n ℝ)) :=
    continuous_fst.sub (continuous_snd.smul continuous_const)
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  have heq : (fun p : Matrix n n ℝ × ℝ ↦ (p.1 - p.2 • (1 : Matrix n n ℝ))⁻¹ i j) = fun p ↦
      ((p.1 - p.2 • (1 : Matrix n n ℝ)).det)⁻¹ * (p.1 - p.2 • (1 : Matrix n n ℝ)).adjugate i j := by
    funext p; rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
  rw [heq]
  exact hshift.matrix_det.measurable.inv.mul (hshift.matrix_adjugate.matrix_elem i j).measurable

/-- Joint Borel measurability of `(B, z) ↦ diagResolventEntry B x z` on `Matrix n n ℝ × ℝ`. -/
@[fun_prop] theorem measurable_diagResolventEntry (x : n) :
    Measurable (fun p : Matrix n n ℝ × ℝ ↦ diagResolventEntry p.1 x p.2) :=
  (Matrix.measurable_apply (i := x) (j := x)).comp measurable_inv_sub_smul_one

/-- Joint Borel measurability of `(B, z) ↦ secularCoupling B x z` on `Matrix n n ℝ × ℝ`. -/
@[fun_prop] theorem measurable_secularCoupling (x : n) :
    Measurable (fun p : Matrix n n ℝ × ℝ ↦ secularCoupling p.1 x p.2) :=
  (measurable_diagResolventEntry x).inv.neg

/-- Joint Borel measurability of `(B, z) ↦ resolventColVec B x z` into `EuclideanSpace ℝ n`. -/
@[fun_prop] theorem measurable_resolventColVec (x : n) :
    Measurable (fun p : Matrix n n ℝ × ℝ ↦ resolventColVec p.1 x p.2) := by
  have hpi : Measurable (fun p : Matrix n n ℝ × ℝ ↦
      fun y : n ↦ (p.1 - p.2 • (1 : Matrix n n ℝ))⁻¹ y x) :=
    Measurable.of_eval fun y ↦
      (Matrix.measurable_apply (i := y) (j := x)).comp measurable_inv_sub_smul_one
  have heq : (fun p : Matrix n n ℝ × ℝ ↦ resolventColVec p.1 x p.2) = (WithLp.toLp 2) ∘
      (fun p : Matrix n n ℝ × ℝ ↦ fun y : n ↦ (p.1 - p.2 • (1 : Matrix n n ℝ))⁻¹ y x) := by
    funext p; ext y; simp only [Function.comp_apply, resolventColVec_apply, PiLp.toLp_apply]
  rw [heq]; exact (PiLp.continuous_toLp 2 _).measurable.comp hpi

/-- Joint Borel measurability of `(B, z) ↦ resolventUnitVec B x z` into the unit sphere. -/
@[fun_prop] theorem measurable_resolventUnitVec (x : n) :
    Measurable (fun p : Matrix n n ℝ × ℝ ↦ resolventUnitVec p.1 x p.2) := by
  refine Measurable.subtype_mk ?_
  have hc := measurable_resolventColVec (n := n) x
  have helse : Measurable (fun p : Matrix n n ℝ × ℝ ↦
      ‖resolventColVec p.1 x p.2‖⁻¹ • resolventColVec p.1 x p.2) :=
    continuous_smul.measurable.comp (((continuous_norm.measurable.comp hc).inv).prodMk hc)
  exact Measurable.ite (hc (measurableSet_singleton 0)) measurable_const helse

/-- For every real square matrix `B`, `{z : ℝ | IsUnit (B - z • 1)}` is open in `ℝ`. -/
theorem isOpen_isUnit_sub_smul_one (B : Matrix n n ℝ) : IsOpen {z : ℝ | IsUnit (B - z • 1)} := by
  have heq : {z : ℝ | IsUnit (B - z • 1)} =
      (fun z : ℝ ↦ (B - z • (1 : Matrix n n ℝ)).det) ⁻¹' ({0}ᶜ : Set ℝ) := by
    ext z; simp [isUnit_iff_isUnit_det]
  rw [heq]; exact isOpen_compl_singleton.preimage
    (continuous_const.sub (continuous_id.smul continuous_const)).matrix_det

/-- For every real square matrix `B` and site `x : n`, `secularRegSet B x` is open in `ℝ`. -/
theorem isOpen_secularRegSet (B : Matrix n n ℝ) (x : n) : IsOpen (secularRegSet B x) := by
  have heq : secularRegSet B x = {z : ℝ | IsUnit (B - z • 1)} ∩
      ((fun z : ℝ ↦ (B - z • (1 : Matrix n n ℝ)).adjugate x x) ⁻¹' ({0}ᶜ : Set ℝ)) := by
    ext z
    simp only [mem_secularRegSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_compl_iff, Set.mem_singleton_iff, diagResolventEntry_def, Matrix.inv_def,
      Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
    refine ⟨fun ⟨hu, hmul⟩ ↦ ⟨hu, right_ne_zero_of_mul hmul⟩, fun ⟨hu, hadj⟩ ↦ ⟨hu, ?_⟩⟩
    exact mul_ne_zero (inv_ne_zero (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hu))) hadj
  rw [heq]
  exact (isOpen_isUnit_sub_smul_one B).inter (isOpen_compl_singleton.preimage
    ((continuous_const.sub (continuous_id.smul continuous_const)).matrix_adjugate.matrix_elem x x))

/-- For every real square matrix `B` and site `x : n`, `secularRegSet B x` is Borel-measurable. -/
theorem measurableSet_secularRegSet (B : Matrix n n ℝ) (x : n) :
    MeasurableSet (secularRegSet B x) := (isOpen_secularRegSet B x).measurableSet

end OpennessAndMeasurability

section DiscreteMeasurability

private lemma measurable_prod_discrete {n α : Type*} [Countable n] [MeasurableSpace n]
    [DiscreteMeasurableSpace n] [MeasurableSpace (Matrix n n ℝ)] [MeasurableSpace α]
    {g : Matrix n n ℝ → n → ℝ → α}
    (hg : ∀ x : n, Measurable (fun p : Matrix n n ℝ × ℝ ↦ g p.1 x p.2)) :
    Measurable (fun p : Matrix n n ℝ × ℝ × n ↦ g p.1 p.2.2 p.2.1) :=
  (measurable_from_prod_countable_left
    (f := fun q : (Matrix n n ℝ × ℝ) × n ↦ g q.1.1 q.2 q.1.2) hg).comp
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))

variable {n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]

/-- Joint Borel measurability of `(B, z, x) ↦ diagResolventEntry B x z`. -/
@[fun_prop] theorem measurable_diagResolventEntry_prod :
    Measurable (fun p : Matrix n n ℝ × ℝ × n ↦ diagResolventEntry p.1 p.2.2 p.2.1) :=
  measurable_prod_discrete measurable_diagResolventEntry

/-- Joint Borel measurability of `(B, z, x) ↦ secularCoupling B x z`. -/
@[fun_prop] theorem measurable_secularCoupling_prod :
    Measurable (fun p : Matrix n n ℝ × ℝ × n ↦ secularCoupling p.1 p.2.2 p.2.1) :=
  measurable_prod_discrete measurable_secularCoupling

/-- Joint Borel measurability of `(B, z, x) ↦ resolventColVec B x z`. -/
@[fun_prop] theorem measurable_resolventColVec_prod :
    Measurable (fun p : Matrix n n ℝ × ℝ × n ↦ resolventColVec p.1 p.2.2 p.2.1) :=
  measurable_prod_discrete measurable_resolventColVec

/-- Joint Borel measurability of `(B, z, x) ↦ resolventUnitVec B x z`. -/
@[fun_prop] theorem measurable_resolventUnitVec_prod :
    Measurable (fun p : Matrix n n ℝ × ℝ × n ↦ resolventUnitVec p.1 p.2.2 p.2.1) :=
  measurable_prod_discrete measurable_resolventUnitVec

end DiscreteMeasurability

/-! ### 2. Rank-One Coupling Uniqueness, Resolvent Inversion, and Converse Construction -/

section RankOneInversion

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Rewrite `(B + single x x t) *ᵥ φ = z • φ` as `(B - z • 1) *ᵥ φ = -(t * φ x) • Pi.single x 1`. -/
theorem add_single_mulVec_eq_smul_iff {B : Matrix n n ℝ} {x : n} {t z : ℝ} {φ : n → ℝ} :
    (B + single x x t) *ᵥ φ = z • φ ↔
      (B - z • 1) *ᵥ φ = -(t * φ x) • Pi.single x (1 : ℝ) := by
  rw [add_mulVec, single_mulVec_eq, sub_mulVec, smul_mulVec, one_mulVec]
  constructor <;> intro h <;> ext y <;>
    { have hy := congrFun h y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hy ⊢; linarith }

/-- **Unconditional rank-one coupling uniqueness**: if `B` is symmetric and `B + single x x t₁`
and `B + single x x t₂` both admit eigenvectors at eigenvalue `z` with nonzero `x`-coordinate,
then `t₁ = t₂` regardless of whether `B - z • 1` is invertible. -/
theorem IsSymm.eq_of_add_single_mulVec_eq_smul {B : Matrix n n ℝ} (hB : B.IsSymm) {x : n}
    {z t₁ t₂ : ℝ} {φ₁ φ₂ : n → ℝ} (h₁ : (B + single x x t₁) *ᵥ φ₁ = z • φ₁)
    (h₂ : (B + single x x t₂) *ᵥ φ₂ = z • φ₂) (hφ₁ : φ₁ x ≠ 0) (hφ₂ : φ₂ x ≠ 0) : t₁ = t₂ := by
  have hm₁ := add_single_mulVec_eq_smul_iff.mp h₁
  have hm₂ := add_single_mulVec_eq_smul_iff.mp h₂
  have hsymm : (B - z • (1 : Matrix n n ℝ)).IsSymm := hB.sub (isSymm_one.smul z)
  have hdot₁ : φ₂ ⬝ᵥ ((B - z • 1) *ᵥ φ₁) = -(t₁ * φ₁ x) * φ₂ x := by
    rw [hm₁, dotProduct_smul, dotProduct_single_one, smul_eq_mul]
  have hdot₂ : φ₂ ⬝ᵥ ((B - z • 1) *ᵥ φ₁) = -(t₂ * φ₂ x) * φ₁ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, hm₂, smul_dotProduct,
      single_one_dotProduct, smul_eq_mul]
  have heq : (t₁ - t₂) * (φ₁ x * φ₂ x) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (mul_ne_zero hφ₁ hφ₂))

private lemma eq_inner_eigenvectorBasis_smul {A : Matrix n n ℝ} (hA : A.IsSymm)
    (hsimple : Function.Injective (isHermitian_iff_isSymm.mpr hA).eigenvalues) {j₀ : n}
    {w : EuclideanSpace ℝ n}
    (hw : A *ᵥ w.ofLp = (isHermitian_iff_isSymm.mpr hA).eigenvalues j₀ • w.ofLp) :
    w = ⟪(isHermitian_iff_isSymm.mpr hA).eigenvectorBasis j₀, w⟫_ℝ •
      (isHermitian_iff_isSymm.mpr hA).eigenvectorBasis j₀ := by
  let hH := isHermitian_iff_isSymm.mpr hA; let b := hH.eigenvectorBasis
  have hsymm_op : A.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hH
  have hAw : A.toEuclideanLin w = hH.eigenvalues j₀ • w :=
    WithLp.ofLp_injective 2 (by simpa [toLpLin_apply] using hw)
  have horth : ∀ j : n, j ≠ j₀ → ⟪b j, w⟫_ℝ = 0 := fun j hj ↦ by
    have hAbj : A.toEuclideanLin (b j) = hH.eigenvalues j • b j :=
      WithLp.ofLp_injective 2 (by simpa [toLpLin_apply] using hH.mulVec_eigenvectorBasis j)
    have heq_inner : hH.eigenvalues j * ⟪b j, w⟫_ℝ = hH.eigenvalues j₀ * ⟪b j, w⟫_ℝ := by
      rw [← real_inner_smul_left, ← hAbj, hsymm_op, hAw, real_inner_smul_right]
    have hsub : (hH.eigenvalues j - hH.eigenvalues j₀) * ⟪b j, w⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun h ↦ hj (hsimple h))
  conv_lhs => rw [← b.sum_repr' w]
  exact Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [horth j hj, zero_smul])
    (fun hmem ↦ (hmem (Finset.mem_univ j₀)).elim)

/-- **Automatic resolvent invertibility under simple perturbed spectrum**: if `B` is symmetric,
`t ≠ 0`, `B + single x x t` has simple spectrum, and `(B + single x x t) *ᵥ φ = z • φ` with
`φ x ≠ 0`, then `IsUnit (B - z • 1)`. -/
theorem IsSymm.isUnit_sub_smul_of_simple_and_ne_zero {B : Matrix n n ℝ} (hB : B.IsSymm) {x : n}
    {z t : ℝ} {φ : n → ℝ} (ht : t ≠ 0)
    (hsimple :
      Function.Injective (isHermitian_iff_isSymm.mpr (hB.add (isSymm_single_same x t))).eigenvalues)
    (hφ : (B + single x x t) *ᵥ φ = z • φ) (hφx : φ x ≠ 0) : IsUnit (B - z • 1) := by
  by_contra hnotunit
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnotunit
  obtain ⟨ψ, hψ0, hψker⟩ := exists_mulVec_eq_zero_iff.mpr hnotunit
  have hsymm : (B - z • (1 : Matrix n n ℝ)).IsSymm := hB.sub (isSymm_one.smul z)
  have hmφ := add_single_mulVec_eq_smul_iff.mp hφ
  have hdot : -(t * φ x) * ψ x = 0 := by
    have hd : ψ ⬝ᵥ ((B - z • 1) *ᵥ φ) = ((B - z • 1) *ᵥ ψ) ⬝ᵥ φ := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq]
    rw [hmφ, dotProduct_smul, dotProduct_single_one, smul_eq_mul, hψker, zero_dotProduct] at hd
    exact hd
  have hψx : ψ x = 0 :=
    (mul_eq_zero.mp hdot).resolve_left (neg_ne_zero.mpr (mul_ne_zero ht hφx))
  have hψ_eig : (B + single x x t) *ᵥ ψ = z • ψ := by
    rw [add_single_mulVec_eq_smul_iff, hψker, hψx, mul_zero, neg_zero, zero_smul]
  let hA := hB.add (isSymm_single_same x t); let hH := isHermitian_iff_isSymm.mpr hA
  have hsub : (z • (1 : Matrix n n ℝ) - (B + single x x t)) *ᵥ φ = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hφ, sub_self]
  have hmem : z ∈ spectrum ℝ (B + single x x t) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
    exact exists_mulVec_eq_zero_iff.mp ⟨φ, fun h0 ↦ hφx (by simp [h0]), hsub⟩
  rw [hH.spectrum_real_eq_range_eigenvalues] at hmem; obtain ⟨j₀, hj₀⟩ := hmem
  have hc₁ := eq_inner_eigenvectorBasis_smul hA hsimple (w := WithLp.toLp 2 φ) (hj₀.symm ▸ hφ)
  have hc₂ := eq_inner_eigenvectorBasis_smul hA hsimple (w := WithLp.toLp 2 ψ) (hj₀.symm ▸ hψ_eig)
  have hcoord₁ : φ x = ⟪hH.eigenvectorBasis j₀, WithLp.toLp 2 φ⟫_ℝ * hH.eigenvectorBasis j₀ x := by
    simpa only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun w ↦ w x) hc₁
  have hcoord₂ : ψ x = ⟪hH.eigenvectorBasis j₀, WithLp.toLp 2 ψ⟫_ℝ * hH.eigenvectorBasis j₀ x := by
    simpa only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul] using congrArg (fun w ↦ w x) hc₂
  have hu_ne : hH.eigenvectorBasis j₀ x ≠ 0 :=
    fun hu0 ↦ hφx (by rw [hu0, mul_zero] at hcoord₁; exact hcoord₁)
  rw [hψx] at hcoord₂
  rw [(mul_eq_zero.mp hcoord₂.symm).resolve_right hu_ne, zero_smul, WithLp.toLp_eq_zero] at hc₂
  exact hψ0 hc₂

/-- Whenever `B - z • 1` is invertible, `resolventColVec B x z` is nonzero. -/
theorem resolventColVec_ne_zero_of_isUnit {B : Matrix n n ℝ} {x : n} {z : ℝ}
    (hu : IsUnit (B - z • 1)) : resolventColVec B x z ≠ 0 := by
  intro h0
  have hmul0 : (B - z • 1)⁻¹ *ᵥ Pi.single x (1 : ℝ) = 0 := by
    simpa only [resolventColVec_def, WithLp.toLp_eq_zero] using h0
  have h1 : (Pi.single x (1 : ℝ) : n → ℝ) = 0 := by
    rw [← one_mulVec (Pi.single x (1 : ℝ)),
      ← mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu), ← mulVec_mulVec, hmul0, mulVec_zero]
  have hx := congrFun h1 x; simp at hx

/-- Whenever `B - z • 1` is invertible, `0 < ‖resolventColVec B x z‖`. -/
theorem norm_resolventColVec_pos_of_isUnit {B : Matrix n n ℝ} {x : n} {z : ℝ}
    (hu : IsUnit (B - z • 1)) : 0 < ‖resolventColVec B x z‖ :=
  norm_pos_iff.mpr (resolventColVec_ne_zero_of_isUnit hu)

/-- When `B - z • 1` is invertible, `resolventUnitVec B x z` normalizes `resolventColVec B x z`. -/
theorem resolventUnitVec_coe_of_isUnit {B : Matrix n n ℝ} {x : n} {z : ℝ}
    (hu : IsUnit (B - z • 1)) : (resolventUnitVec B x z : EuclideanSpace ℝ n) =
      ‖resolventColVec B x z‖⁻¹ • resolventColVec B x z :=
  resolventUnitVec_of_ne_zero (resolventColVec_ne_zero_of_isUnit hu)

/-- For `IsUnit (B - z • 1)`, `resolventUnitVec B x z x = ‖resolventColVec‖⁻¹ * G(z)`. -/
theorem resolventUnitVec_coord_eq_of_isUnit {B : Matrix n n ℝ} {x : n} {z : ℝ}
    (hu : IsUnit (B - z • 1)) : (resolventUnitVec B x z : EuclideanSpace ℝ n) x =
      ‖resolventColVec B x z‖⁻¹ * diagResolventEntry B x z := by
  rw [resolventUnitVec_coe_of_isUnit hu, PiLp.smul_apply, resolventColVec_apply_self, smul_eq_mul]

/-- Under `IsUnit (B - z • 1)`, any eigenvector `φ` of `B + single x x t` at `z` satisfies
`φ = -(t * φ x) • resolventColVec B x z`. -/
theorem coe_eq_neg_mul_smul_resolventColVec_of_add_single_mulVec_eq_smul {B : Matrix n n ℝ}
    {x : n} {t z : ℝ} {φ : Metric.sphere (0 : EuclideanSpace ℝ n) 1} (hu : IsUnit (B - z • 1))
    (hφ : (B + single x x t) *ᵥ (φ : EuclideanSpace ℝ n).ofLp =
      z • (φ : EuclideanSpace ℝ n).ofLp) :
    (φ : EuclideanSpace ℝ n) = -(t * (φ : EuclideanSpace ℝ n) x) • resolventColVec B x z := by
  have hm := add_single_mulVec_eq_smul_iff.mp hφ
  have hvec : (φ : EuclideanSpace ℝ n).ofLp =
      -(t * (φ : EuclideanSpace ℝ n) x) • ((B - z • 1)⁻¹ *ᵥ Pi.single x (1 : ℝ)) := by
    conv_lhs => rw [← one_mulVec (φ : EuclideanSpace ℝ n).ofLp,
      ← nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu), ← mulVec_mulVec, hm, mulVec_smul]
  exact WithLp.ofLp_injective 2 (by simpa only [resolventColVec_def, WithLp.ofLp_smul] using hvec)

/-- Under `IsUnit (B - z • 1)`, any unit eigenvector `φ` of `B + single x x t` at `z` satisfies
`t ≠ 0` and `(φ : EuclideanSpace ℝ n) x ≠ 0`. -/
theorem ne_zero_of_add_single_mulVec_eq_smul {B : Matrix n n ℝ} {x : n} {t z : ℝ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ n) 1} (hu : IsUnit (B - z • 1))
    (hφ : (B + single x x t) *ᵥ (φ : EuclideanSpace ℝ n).ofLp =
      z • (φ : EuclideanSpace ℝ n).ofLp) : t ≠ 0 ∧ (φ : EuclideanSpace ℝ n) x ≠ 0 := by
  have hcol := coe_eq_neg_mul_smul_resolventColVec_of_add_single_mulVec_eq_smul hu hφ
  have hnorm : ‖(φ : EuclideanSpace ℝ n)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.property
  have hprod : t * (φ : EuclideanSpace ℝ n) x ≠ 0 := fun h0 ↦ by
    rw [h0, neg_zero, zero_smul] at hcol; rw [hcol, norm_zero] at hnorm; norm_num at hnorm
  exact ⟨left_ne_zero_of_mul hprod, right_ne_zero_of_mul hprod⟩

/-- **Resolvent inversion (a)**: under `IsUnit (B - z • 1)`, a unit eigenvector of
`B + single x x t` at `z` forces `z ∈ secularRegSet B x`. -/
theorem mem_secularRegSet_of_add_single_mulVec_eq_smul {B : Matrix n n ℝ} {x : n} {t z : ℝ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ n) 1} (hu : IsUnit (B - z • 1))
    (hφ : (B + single x x t) *ᵥ (φ : EuclideanSpace ℝ n).ofLp =
      z • (φ : EuclideanSpace ℝ n).ofLp) : z ∈ secularRegSet B x := by
  refine ⟨hu, fun hdiag0 ↦ (ne_zero_of_add_single_mulVec_eq_smul hu hφ).2 ?_⟩
  have hx := congrArg (fun w : EuclideanSpace ℝ n ↦ w x)
    (coe_eq_neg_mul_smul_resolventColVec_of_add_single_mulVec_eq_smul hu hφ)
  simpa only [PiLp.smul_apply, resolventColVec_apply_self, smul_eq_mul, hdiag0, mul_zero] using hx

/-- **Resolvent inversion (b)**: under `IsUnit (B - z • 1)`, a unit eigenvector of
`B + single x x t` at `z` forces `t = secularCoupling B x z`. -/
theorem eq_secularCoupling_of_add_single_mulVec_eq_smul {B : Matrix n n ℝ} {x : n} {t z : ℝ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ n) 1} (hu : IsUnit (B - z • 1))
    (hφ : (B + single x x t) *ᵥ (φ : EuclideanSpace ℝ n).ofLp =
      z • (φ : EuclideanSpace ℝ n).ofLp) : t = secularCoupling B x z := by
  have hφx := (ne_zero_of_add_single_mulVec_eq_smul hu hφ).2
  have hdiag := (mem_secularRegSet_of_add_single_mulVec_eq_smul hu hφ).2
  have hx := congrArg (fun w : EuclideanSpace ℝ n ↦ w x)
    (coe_eq_neg_mul_smul_resolventColVec_of_add_single_mulVec_eq_smul hu hφ)
  simp only [PiLp.smul_apply, resolventColVec_apply_self, smul_eq_mul] at hx
  have hmul : (t * diagResolventEntry B x z + 1) * (φ : EuclideanSpace ℝ n) x = 0 := by linarith
  have h1 : t * diagResolventEntry B x z = -1 := by
    linarith [(mul_eq_zero.mp hmul).resolve_right hφx]
  rw [secularCoupling_def]; field_simp [hdiag]; linarith

/-- **Resolvent inversion (c), column norm**: under `IsUnit (B - z • 1)`, any unit eigenvector `φ`
of `B + single x x t` at `z` satisfies `‖resolventColVec B x z‖ = |t * φ x|⁻¹`. -/
theorem norm_resolventColVec_eq_of_add_single_mulVec_eq_smul {B : Matrix n n ℝ} {x : n} {t z : ℝ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ n) 1} (hu : IsUnit (B - z • 1))
    (hφ : (B + single x x t) *ᵥ (φ : EuclideanSpace ℝ n).ofLp =
      z • (φ : EuclideanSpace ℝ n).ofLp) :
    ‖resolventColVec B x z‖ = |t * (φ : EuclideanSpace ℝ n) x|⁻¹ := by
  have hn := congrArg norm (coe_eq_neg_mul_smul_resolventColVec_of_add_single_mulVec_eq_smul hu hφ)
  rw [mem_sphere_zero_iff_norm.mp φ.property, norm_smul, Real.norm_eq_abs, abs_neg] at hn
  exact eq_inv_of_mul_eq_one_right hn.symm

/-- **Resolvent inversion (c), explicit sign**: under `IsUnit (B - z • 1)`, any unit eigenvector
`φ` of `B + single x x t` at `z` equals `(-Real.sign (t * φ x)) • resolventUnitVec B x z`. -/
theorem coe_eq_neg_sign_smul_resolventUnitVec_of_add_single_mulVec_eq_smul {B : Matrix n n ℝ}
    {x : n} {t z : ℝ} {φ : Metric.sphere (0 : EuclideanSpace ℝ n) 1} (hu : IsUnit (B - z • 1))
    (hφ : (B + single x x t) *ᵥ (φ : EuclideanSpace ℝ n).ofLp =
      z • (φ : EuclideanSpace ℝ n).ofLp) :
    (φ : EuclideanSpace ℝ n) = (-Real.sign (t * (φ : EuclideanSpace ℝ n) x)) •
      (resolventUnitVec B x z : EuclideanSpace ℝ n) := by
  have hcol := coe_eq_neg_mul_smul_resolventColVec_of_add_single_mulVec_eq_smul hu hφ
  have hne := ne_zero_of_add_single_mulVec_eq_smul hu hφ
  have habs_inv : ‖resolventColVec B x z‖⁻¹ = |t * (φ : EuclideanSpace ℝ n) x| := by
    rw [norm_resolventColVec_eq_of_add_single_mulVec_eq_smul hu hφ, inv_inv]
  have hsign_abs : -(t * (φ : EuclideanSpace ℝ n) x) =
      (-Real.sign (t * (φ : EuclideanSpace ℝ n) x)) * |t * (φ : EuclideanSpace ℝ n) x| := by
    rcases lt_or_gt_of_ne (mul_ne_zero hne.1 hne.2) with hlt | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  rw [resolventUnitVec_coe_of_isUnit hu, smul_smul, habs_inv, ← hsign_abs, ← hcol]

/-- **Resolvent inversion (c), sphere `±1` form**: under `IsUnit (B - z • 1)`, any unit eigenvector
`φ` of `B + single x x t` at eigenvalue `z` satisfies `φ = ±resolventUnitVec B x z`. -/
theorem eq_or_eq_neg_resolventUnitVec_of_add_single_mulVec_eq_smul {B : Matrix n n ℝ} {x : n}
    {t z : ℝ} {φ : Metric.sphere (0 : EuclideanSpace ℝ n) 1} (hu : IsUnit (B - z • 1))
    (hφ : (B + single x x t) *ᵥ (φ : EuclideanSpace ℝ n).ofLp =
      z • (φ : EuclideanSpace ℝ n).ofLp) :
    φ = resolventUnitVec B x z ∨ φ = -resolventUnitVec B x z := by
  have hsign := coe_eq_neg_sign_smul_resolventUnitVec_of_add_single_mulVec_eq_smul hu hφ
  have hne := ne_zero_of_add_single_mulVec_eq_smul hu hφ
  rcases Real.sign_apply_eq_of_ne_zero _ (mul_ne_zero hne.1 hne.2) with hs | hs
  · exact Or.inl (Subtype.ext (by simpa only [hs, neg_neg, one_smul] using hsign))
  · exact Or.inr (Subtype.ext (by rw [coe_neg_sphere]; simpa only [hs, neg_one_smul] using hsign))

/-- **Resolvent inversion (c), coordinate modulus**: under `IsUnit (B - z • 1)`, any unit
eigenvector `φ` of `B + single x x t` at `z` matches `|resolventUnitVec B x z y|` pointwise. -/
theorem abs_apply_eq_abs_resolventUnitVec_of_add_single_mulVec_eq_smul {B : Matrix n n ℝ} {x : n}
    {t z : ℝ} {φ : Metric.sphere (0 : EuclideanSpace ℝ n) 1} (hu : IsUnit (B - z • 1))
    (hφ : (B + single x x t) *ᵥ (φ : EuclideanSpace ℝ n).ofLp =
      z • (φ : EuclideanSpace ℝ n).ofLp) (y : n) :
    |(φ : EuclideanSpace ℝ n) y| = |(resolventUnitVec B x z : EuclideanSpace ℝ n) y| := by
  rcases eq_or_eq_neg_resolventUnitVec_of_add_single_mulVec_eq_smul hu hφ with rfl | rfl
  · rfl
  · simp only [coe_neg_sphere, PiLp.neg_apply, abs_neg]

/-- **Converse rank-one construction**: for `z ∈ secularRegSet B x`, `secularCoupling B x z ≠ 0`. -/
theorem secularCoupling_ne_zero_of_mem_secularRegSet {B : Matrix n n ℝ} {x : n} {z : ℝ}
    (hz : z ∈ secularRegSet B x) : secularCoupling B x z ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz.2)

/-- For `z ∈ secularRegSet B x`, `(resolventUnitVec B x z : EuclideanSpace ℝ n) x ≠ 0`. -/
theorem resolventUnitVec_coord_ne_zero_of_mem_secularRegSet {B : Matrix n n ℝ} {x : n} {z : ℝ}
    (hz : z ∈ secularRegSet B x) : (resolventUnitVec B x z : EuclideanSpace ℝ n) x ≠ 0 := by
  rw [resolventUnitVec_coord_eq_of_isUnit hz.1]
  exact mul_ne_zero (inv_ne_zero (norm_resolventColVec_pos_of_isUnit hz.1).ne') hz.2

/-- **Converse rank-one eigenvalue identity**: for `z ∈ secularRegSet B x`, `resolventUnitVec B x z`
is an eigenvector of `B + single x x (secularCoupling B x z)` at `z`. -/
theorem add_single_secularCoupling_mulVec_resolventUnitVec {B : Matrix n n ℝ} {x : n} {z : ℝ}
    (hz : z ∈ secularRegSet B x) :
    (B + single x x (secularCoupling B x z)) *ᵥ
        (resolventUnitVec B x z : EuclideanSpace ℝ n).ofLp =
      z • (resolventUnitVec B x z : EuclideanSpace ℝ n).ofLp := by
  rw [add_single_mulVec_eq_smul_iff]
  have hofLp : (resolventUnitVec B x z : EuclideanSpace ℝ n).ofLp =
      ‖resolventColVec B x z‖⁻¹ • ((B - z • 1)⁻¹ *ᵥ Pi.single x (1 : ℝ)) := by
    rw [resolventUnitVec_coe_of_isUnit hz.1, WithLp.ofLp_smul, resolventColVec_def,
      WithLp.ofLp_toLp]
  have hlhs : (B - z • 1) *ᵥ (resolventUnitVec B x z : EuclideanSpace ℝ n).ofLp =
      ‖resolventColVec B x z‖⁻¹ • Pi.single x (1 : ℝ) := by
    rw [hofLp, mulVec_smul, mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hz.1), one_mulVec]
  have hscalar : -(secularCoupling B x z *
      (resolventUnitVec B x z : EuclideanSpace ℝ n) x) = ‖resolventColVec B x z‖⁻¹ := by
    rw [secularCoupling_def, resolventUnitVec_coord_eq_of_isUnit hz.1]
    have hdiag := hz.2; field_simp [hdiag]
  rw [hlhs, hscalar]

end RankOneInversion

/-! ### 3. Hypothesis-Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- Symmetric `3 × 3` witness with `secularCoupling B 2 0 ≠ 1` when `B - 0 • 1` is singular. -/
noncomputable def singularResolventWitness : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(0 : ℝ), 0, 0], ![0, 1, 1], ![0, 1, 0]]

theorem singularResolventWitness_def :
    singularResolventWitness = Matrix.of ![![(0 : ℝ), 0, 0], ![0, 1, 1], ![0, 1, 0]] := by rfl

/-- Unit-sphere eigenvector `(√2)⁻¹ • ![0, 1, -1]` of `singularResolventWitness + single 2 2 1`. -/
noncomputable def singularResolventWitnessVec : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨(Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![(0 : ℝ), 1, -1], by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))]
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), 1, -1] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Real.norm_eq_abs, sq_abs]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))]⟩

theorem singularResolventWitnessVec_def :
    (singularResolventWitnessVec : EuclideanSpace ℝ (Fin 3)) =
      (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![(0 : ℝ), 1, -1] := by rfl

/-- `Matrix.singularResolventWitness` is symmetric. -/
theorem isSymm_singularResolventWitness : singularResolventWitness.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [singularResolventWitness_def]

/-- `singularResolventWitnessVec` satisfies `(B + single 2 2 1) *ᵥ φ = 0 • φ` with `t = 1 ≠ 0`. -/
theorem mulVec_singularResolventWitness :
    (singularResolventWitness + single 2 2 (1 : ℝ)) *ᵥ
        (singularResolventWitnessVec : EuclideanSpace ℝ (Fin 3)).ofLp =
      (0 : ℝ) • (singularResolventWitnessVec : EuclideanSpace ℝ (Fin 3)).ofLp := by
  ext i; fin_cases i <;> simp [singularResolventWitness_def, singularResolventWitnessVec_def,
    mulVec, dotProduct, Fin.sum_univ_three]

/-- The perturbed site coordinate `singularResolventWitnessVec 2` is nonzero. -/
theorem singularResolventWitnessVec_two_ne_zero :
    (singularResolventWitnessVec : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := by
  have hval : (singularResolventWitnessVec : EuclideanSpace ℝ (Fin 3)) 2 = -(Real.sqrt 2)⁻¹ := by
    simp [singularResolventWitnessVec_def]
  rw [hval, neg_ne_zero]; exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))

/-- `singularResolventWitness - 0 • 1` is not invertible (`¬ IsUnit`). -/
theorem not_isUnit_singularResolventWitness :
    ¬ IsUnit (singularResolventWitness - (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  simp [singularResolventWitness_def, Matrix.det_fin_three]

/-- Because `singularResolventWitness - 0 • 1` is singular, `secularCoupling` misses `t = 1`. -/
theorem secularCoupling_singularResolventWitness_ne_one :
    secularCoupling singularResolventWitness 2 0 ≠ 1 := by
  have hdet : ¬ IsUnit
      (singularResolventWitness - (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det :=
    mt (isUnit_iff_isUnit_det _).mpr not_isUnit_singularResolventWitness
  rw [secularCoupling_def, diagResolventEntry_def, nonsing_inv_apply_not_isUnit _ hdet]; norm_num

/-- Non-diagonal `2 × 2` symmetric witness for the `-1` sign branch `resolventUnitVec = -φ`. -/
noncomputable def signAmbiguityWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), 1 / 10], ![1 / 10, 1 / 2]]

theorem signAmbiguityWitness_def :
    signAmbiguityWitness = Matrix.of ![![(0 : ℝ), 1 / 10], ![1 / 10, 1 / 2]] := by rfl

/-- `Matrix.signAmbiguityWitness` is non-diagonal (`signAmbiguityWitness 0 1 ≠ 0`). -/
theorem signAmbiguityWitness_zero_one_ne_zero : signAmbiguityWitness 0 1 ≠ 0 := by
  simp [signAmbiguityWitness_def]

/-- Unit-sphere eigenvector `(√2)⁻¹ • ![1, -1]` of `signAmbiguityWitness + single 0 0 (1 / 2)`. -/
noncomputable def signAmbiguityWitnessVec : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨(Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![(1 : ℝ), -1], by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))]
    have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))]⟩

theorem signAmbiguityWitnessVec_def :
    (signAmbiguityWitnessVec : EuclideanSpace ℝ (Fin 2)) =
      (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![(1 : ℝ), -1] := by rfl

/-- `Matrix.signAmbiguityWitness` is symmetric. -/
theorem isSymm_signAmbiguityWitness : signAmbiguityWitness.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [signAmbiguityWitness_def]

/-- `signAmbiguityWitness - (2 / 5) • 1` is invertible (`det = -1 / 20 ≠ 0`). -/
theorem isUnit_signAmbiguityWitness_sub_smul :
    IsUnit (signAmbiguityWitness - (2 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simp only [signAmbiguityWitness_def, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]; norm_num

/-- `signAmbiguityWitnessVec` is an eigenvector of `signAmbiguityWitness + single 0 0 (1 / 2)`
at `2 / 5`. -/
theorem mulVec_signAmbiguityWitness :
    (signAmbiguityWitness + single 0 0 (1 / 2 : ℝ)) *ᵥ
        (signAmbiguityWitnessVec : EuclideanSpace ℝ (Fin 2)).ofLp =
      (2 / 5 : ℝ) • (signAmbiguityWitnessVec : EuclideanSpace ℝ (Fin 2)).ofLp := by
  ext i; fin_cases i <;> simp [signAmbiguityWitness_def, signAmbiguityWitnessVec_def,
    mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The perturbed site coordinate `signAmbiguityWitnessVec 0` is nonzero. -/
theorem signAmbiguityWitnessVec_zero_ne_zero :
    (signAmbiguityWitnessVec : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0 := by
  have hval : (signAmbiguityWitnessVec : EuclideanSpace ℝ (Fin 2)) 0 = (Real.sqrt 2)⁻¹ := by
    simp [signAmbiguityWitnessVec_def]
  rw [hval]; exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))

/-- On `signAmbiguityWitness` at `x = 0`, `z = 2 / 5`, `resolventUnitVec = -φ`. -/
theorem resolventUnitVec_signAmbiguityWitness_eq_neg :
    resolventUnitVec signAmbiguityWitness 0 (2 / 5 : ℝ) = -signAmbiguityWitnessVec := by
  have hsign := coe_eq_neg_sign_smul_resolventUnitVec_of_add_single_mulVec_eq_smul
    isUnit_signAmbiguityWitness_sub_smul mulVec_signAmbiguityWitness
  have hval : (signAmbiguityWitnessVec : EuclideanSpace ℝ (Fin 2)) 0 = (Real.sqrt 2)⁻¹ := by
    simp [signAmbiguityWitnessVec_def]
  have hpos : 0 < (1 / 2 : ℝ) * (signAmbiguityWitnessVec : EuclideanSpace ℝ (Fin 2)) 0 := by
    rw [hval]; positivity
  rw [Real.sign_of_pos hpos, neg_one_smul] at hsign
  exact Subtype.ext (by rw [coe_neg_sphere, hsign, neg_neg])

/-- On `signAmbiguityWitness` at `x = 0`, `z = 2 / 5`, `resolventUnitVec ≠ φ`. -/
theorem resolventUnitVec_signAmbiguityWitness_ne :
    resolventUnitVec signAmbiguityWitness 0 (2 / 5 : ℝ) ≠ signAmbiguityWitnessVec := by
  rw [resolventUnitVec_signAmbiguityWitness_eq_neg]; intro heq
  have h0 := congrArg
    (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (v : EuclideanSpace ℝ (Fin 2)) 0) heq
  simp only [coe_neg_sphere, PiLp.neg_apply] at h0
  exact signAmbiguityWitnessVec_zero_ne_zero (by linarith)

end SharpnessCounterexamples

end Matrix
