module

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Scaled Relative Graphs of Set-Valued Operators

Foundational extended-complex, spherical-angle, operator-level, and product-embedding calculus of
Scaled Relative Graphs (SRGs) for set-valued operators `A : H → Set H` on real inner product
spaces:

- Extended complex plane `OnePoint ℂ` operations (`OnePoint.extInv`, `OnePoint.extSmulReal`,
  `OnePoint.extAddComplex`, `OnePoint.invSet`, `OnePoint.smulRealSet`, `OnePoint.addComplexSet`,
  `OnePoint.finitePart`) and complex modulus/conjugate set operations (`Complex.normSet`,
  `Complex.conjSet`).
- Zeroed vector angle `MonotoneOperator.zeroedAngle`, unconditional cosine and sine norm formulas,
  spherical triangle inequalities for nonzero vectors, and explicit zero-vector sharpness
  counterexamples.
- Relational operator composition `MonotoneOperator.opComp`, SRG points
  `MonotoneOperator.srgPoint`, operator SRGs `MonotoneOperator.srg` and finite SRGs
  `MonotoneOperator.finiteSRG`, transformation laws under value shifts, nonzero real scaling,
  identity shifts, relational inversion, and set-valued resolvents.
- First-factor $L^2$ product-space embedding `MonotoneOperator.embedFstOp`, algebraic homomorphism
  identities, and SRG invariance `MonotoneOperator.srg_embedFstOp`, together with nontrivial
  operator SRG witnesses.

## Main declarations

- `OnePoint.extInv`, `OnePoint.extSmulReal`, `OnePoint.extAddComplex`, `OnePoint.invSet`,
  `OnePoint.smulRealSet`, `OnePoint.addComplexSet`, `OnePoint.finitePart`, `Complex.normSet`,
  `Complex.conjSet`
- `MonotoneOperator.zeroedAngle`, `MonotoneOperator.norm_mul_norm_mul_cos_zeroedAngle`,
  `MonotoneOperator.sq_sin_zeroedAngle`, `MonotoneOperator.zeroedAngle_le_add`,
  `MonotoneOperator.abs_zeroedAngle_sub_le`, `MonotoneOperator.exists_zeroedAngle_gt_add`,
  `MonotoneOperator.exists_abs_zeroedAngle_sub_gt`
- `MonotoneOperator.opComp`, `MonotoneOperator.srgPoint`, `MonotoneOperator.srg`,
  `MonotoneOperator.finiteSRG`, `MonotoneOperator.infty_mem_srg_iff`,
  `MonotoneOperator.coe_mem_srg_iff`, `MonotoneOperator.srg_eq_empty_iff`
- `MonotoneOperator.srg_shiftValOp`, `MonotoneOperator.srg_opSmul`,
  `MonotoneOperator.srg_id_opAdd`, `MonotoneOperator.srg_opAdd_smul_id`,
  `MonotoneOperator.srg_opInv`, `MonotoneOperator.srg_setResolvent`
- `MonotoneOperator.embedFstOp`, `MonotoneOperator.setResolvent_embedFstOp`,
  `MonotoneOperator.srg_embedFstOp`, `MonotoneOperator.srg_ofFun_id`,
  `MonotoneOperator.srg_ofFun_zero`, `MonotoneOperator.srg_opInv_ofFun_zero`

## References

* Ernest K. Ryu, Robert Hannah, Wotao Yin, *Scaled Relative Graphs: Nonexpansive operators via
  2D Euclidean Geometry*, arXiv:1902.09788 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open ComplexConjugate Set
open scoped InnerProductSpace Real

/-! ### Extended Complex Plane Operations -/

namespace OnePoint

/-- Extended complex inversion on `OnePoint ℂ`, exchanging `∞` and `0` and inverting nonzero
complex numbers. -/
noncomputable def extInv (z : OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.rec ((0 : ℂ) : OnePoint ℂ)
    (fun w : ℂ ↦ if w = 0 then OnePoint.infty else ((w⁻¹ : ℂ) : OnePoint ℂ)) z

theorem extInv_def (z : OnePoint ℂ) :
    extInv z = OnePoint.rec ((0 : ℂ) : OnePoint ℂ)
      (fun w : ℂ ↦ if w = 0 then OnePoint.infty else ((w⁻¹ : ℂ) : OnePoint ℂ)) z := rfl

@[simp, grind =] theorem extInv_infty : extInv OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) := rfl

@[simp, grind =] theorem extInv_zero : extInv ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
  change (if (0 : ℂ) = 0 then OnePoint.infty else ((0⁻¹ : ℂ) : OnePoint ℂ)) = OnePoint.infty; simp

/-- Evaluation of `OnePoint.extInv` on a nonzero finite complex number. -/
theorem extInv_coe_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    extInv (w : OnePoint ℂ) = ((w⁻¹ : ℂ) : OnePoint ℂ) := by
  change (if w = 0 then OnePoint.infty else ((w⁻¹ : ℂ) : OnePoint ℂ)) = ((w⁻¹ : ℂ) : OnePoint ℂ)
  simp [hw]

/-- Extended complex inversion is an involution on `OnePoint ℂ`. -/
@[simp, grind =] theorem extInv_extInv (z : OnePoint ℂ) : extInv (extInv z) = z := by
  induction z using OnePoint.rec with
  | infty => simp
  | coe w =>
    rcases eq_or_ne w 0 with rfl | hw <;>
      [simp; rw [extInv_coe_of_ne_zero hw, extInv_coe_of_ne_zero (inv_ne_zero hw), inv_inv]]

/-- Extended complex inversion is injective on `OnePoint ℂ`. -/
theorem extInv_injective : Function.Injective extInv := Function.Involutive.injective extInv_extInv

/-- Extended complex inversion is bijective on `OnePoint ℂ`. -/
theorem extInv_bijective : Function.Bijective extInv := Function.Involutive.bijective extInv_extInv

@[simp] theorem extInv_eq_infty_iff {z : OnePoint ℂ} :
    extInv z = OnePoint.infty ↔ z = ((0 : ℂ) : OnePoint ℂ) :=
  ⟨fun h ↦ by simpa using congrArg extInv h, fun h ↦ by simp [h]⟩

@[simp] theorem extInv_eq_zero_iff {z : OnePoint ℂ} :
    extInv z = ((0 : ℂ) : OnePoint ℂ) ↔ z = OnePoint.infty :=
  ⟨fun h ↦ by simpa using congrArg extInv h, fun h ↦ by simp [h]⟩

/-- Real scalar multiplication on `OnePoint ℂ`, fixing `∞` and scaling finite complex numbers by
`α`. -/
noncomputable def extSmulReal (α : ℝ) (z : OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.rec OnePoint.infty (fun w : ℂ ↦ ((α • w : ℂ) : OnePoint ℂ)) z

theorem extSmulReal_def (α : ℝ) (z : OnePoint ℂ) :
    extSmulReal α z = OnePoint.rec OnePoint.infty (fun w : ℂ ↦ ((α • w : ℂ) : OnePoint ℂ)) z := rfl

@[simp, grind =] theorem extSmulReal_infty (α : ℝ) :
    extSmulReal α OnePoint.infty = OnePoint.infty := rfl

@[simp, grind =] theorem extSmulReal_coe (α : ℝ) (w : ℂ) :
    extSmulReal α (w : OnePoint ℂ) = ((α • w : ℂ) : OnePoint ℂ) := rfl

@[simp] theorem extSmulReal_one (z : OnePoint ℂ) : extSmulReal 1 z = z := by
  induction z using OnePoint.rec <;> simp

/-- Multiplicativity of `OnePoint.extSmulReal`. -/
theorem extSmulReal_mul (α β : ℝ) (z : OnePoint ℂ) :
    extSmulReal (α * β) z = extSmulReal α (extSmulReal β z) := by
  induction z using OnePoint.rec <;> simp [mul_smul]

@[simp] theorem extSmulReal_eq_infty_iff {α : ℝ} {z : OnePoint ℂ} :
    extSmulReal α z = OnePoint.infty ↔ z = OnePoint.infty := by
  induction z using OnePoint.rec <;> simp

/-- For nonzero `α : ℝ`, `OnePoint.extSmulReal α` is injective. -/
theorem extSmulReal_injective {α : ℝ} (hα : α ≠ 0) : Function.Injective (extSmulReal α) := by
  intro z₁ z₂ h
  have hinv := congrArg (extSmulReal α⁻¹) h
  rwa [← extSmulReal_mul, ← extSmulReal_mul, inv_mul_cancel₀ hα, extSmulReal_one,
    extSmulReal_one] at hinv

/-- Complex translation on `OnePoint ℂ`, fixing `∞` and translating finite complex numbers by
`c`. -/
noncomputable def extAddComplex (c : ℂ) (z : OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.rec OnePoint.infty (fun w : ℂ ↦ ((c + w : ℂ) : OnePoint ℂ)) z

theorem extAddComplex_def (c : ℂ) (z : OnePoint ℂ) :
    extAddComplex c z = OnePoint.rec OnePoint.infty (fun w : ℂ ↦ ((c + w : ℂ) : OnePoint ℂ)) z :=
  rfl

@[simp, grind =] theorem extAddComplex_infty (c : ℂ) :
    extAddComplex c OnePoint.infty = OnePoint.infty := rfl

@[simp, grind =] theorem extAddComplex_coe (c w : ℂ) :
    extAddComplex c (w : OnePoint ℂ) = ((c + w : ℂ) : OnePoint ℂ) := rfl

@[simp] theorem extAddComplex_zero (z : OnePoint ℂ) : extAddComplex 0 z = z := by
  induction z using OnePoint.rec <;> simp

/-- Additivity of `OnePoint.extAddComplex`. -/
theorem extAddComplex_add (c d : ℂ) (z : OnePoint ℂ) :
    extAddComplex (c + d) z = extAddComplex c (extAddComplex d z) := by
  induction z using OnePoint.rec <;> simp [add_assoc]

@[simp] theorem extAddComplex_eq_infty_iff {c : ℂ} {z : OnePoint ℂ} :
    extAddComplex c z = OnePoint.infty ↔ z = OnePoint.infty := by
  induction z using OnePoint.rec <;> simp

/-- Complex translation `OnePoint.extAddComplex c` is injective for every `c : ℂ`. -/
theorem extAddComplex_injective (c : ℂ) : Function.Injective (extAddComplex c) := by
  intro z₁ z₂ h
  have hneg := congrArg (extAddComplex (-c)) h
  rwa [← extAddComplex_add, ← extAddComplex_add, neg_add_cancel, extAddComplex_zero,
    extAddComplex_zero] at hneg

/-- Setwise extended complex inversion `S⁻¹ = extInv '' S` on `OnePoint ℂ`. -/
noncomputable def invSet (S : Set (OnePoint ℂ)) : Set (OnePoint ℂ) := extInv '' S

theorem invSet_def (S : Set (OnePoint ℂ)) : invSet S = extInv '' S := rfl

@[simp, grind =] theorem mem_invSet_iff {S : Set (OnePoint ℂ)} {z : OnePoint ℂ} :
    z ∈ invSet S ↔ extInv z ∈ S :=
  ⟨fun ⟨w, hw, heq⟩ ↦ by simpa [← heq] using hw, fun hz ↦ ⟨extInv z, hz, extInv_extInv z⟩⟩

/-- Setwise extended complex inversion is an involution. -/
@[simp, grind =] theorem invSet_invSet (S : Set (OnePoint ℂ)) : invSet (invSet S) = S := by
  ext z; simp

theorem infty_mem_invSet_iff {S : Set (OnePoint ℂ)} :
    OnePoint.infty ∈ invSet S ↔ ((0 : ℂ) : OnePoint ℂ) ∈ S := by simp

theorem zero_mem_invSet_iff {S : Set (OnePoint ℂ)} :
    ((0 : ℂ) : OnePoint ℂ) ∈ invSet S ↔ OnePoint.infty ∈ S := by simp

/-- Setwise real scalar multiplication `α S = extSmulReal α '' S` on `OnePoint ℂ`. -/
noncomputable def smulRealSet (α : ℝ) (S : Set (OnePoint ℂ)) : Set (OnePoint ℂ) :=
  extSmulReal α '' S

theorem smulRealSet_def (α : ℝ) (S : Set (OnePoint ℂ)) :
    smulRealSet α S = extSmulReal α '' S := rfl

@[simp, grind =] theorem mem_smulRealSet_iff {α : ℝ} {S : Set (OnePoint ℂ)} {z : OnePoint ℂ} :
    z ∈ smulRealSet α S ↔ ∃ w ∈ S, extSmulReal α w = z := Iff.rfl

@[simp] theorem smulRealSet_one (S : Set (OnePoint ℂ)) : smulRealSet 1 S = S := by
  ext z; simp [smulRealSet_def]

/-- Multiplicativity of `OnePoint.smulRealSet`. -/
theorem smulRealSet_mul (α β : ℝ) (S : Set (OnePoint ℂ)) :
    smulRealSet (α * β) S = smulRealSet α (smulRealSet β S) := by
  ext z; simp only [mem_smulRealSet_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨extSmulReal β w, ⟨w, hw, rfl⟩, (extSmulReal_mul α β w).symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, extSmulReal_mul α β w⟩

theorem infty_mem_smulRealSet_iff {α : ℝ} {S : Set (OnePoint ℂ)} :
    OnePoint.infty ∈ smulRealSet α S ↔ OnePoint.infty ∈ S := by simp [mem_smulRealSet_iff]

/-- Finite-point membership in `OnePoint.smulRealSet α S` for `α ≠ 0`. -/
theorem coe_mem_smulRealSet_iff {α : ℝ} (hα : α ≠ 0) {S : Set (OnePoint ℂ)} {u : ℂ} :
    (u : OnePoint ℂ) ∈ smulRealSet α S ↔ ((α⁻¹ • u : ℂ) : OnePoint ℂ) ∈ S := by
  rw [mem_smulRealSet_iff]; refine ⟨?_, fun h ↦ ⟨((α⁻¹ • u : ℂ) : OnePoint ℂ), h, ?_⟩⟩
  · rintro ⟨z, hz, heq⟩; induction z using OnePoint.rec with
    | infty => simp at heq
    | coe w => rw [extSmulReal_coe, coe_eq_coe] at heq; rwa [← heq, inv_smul_smul₀ hα]
  · rw [extSmulReal_coe, smul_inv_smul₀ hα]

/-- Setwise complex translation `c + S = extAddComplex c '' S` on `OnePoint ℂ`. -/
noncomputable def addComplexSet (c : ℂ) (S : Set (OnePoint ℂ)) : Set (OnePoint ℂ) :=
  extAddComplex c '' S

theorem addComplexSet_def (c : ℂ) (S : Set (OnePoint ℂ)) :
    addComplexSet c S = extAddComplex c '' S := rfl

@[simp, grind =] theorem mem_addComplexSet_iff {c : ℂ} {S : Set (OnePoint ℂ)} {z : OnePoint ℂ} :
    z ∈ addComplexSet c S ↔ ∃ w ∈ S, extAddComplex c w = z := Iff.rfl

@[simp] theorem addComplexSet_zero (S : Set (OnePoint ℂ)) : addComplexSet 0 S = S := by
  ext z; simp [addComplexSet_def]

/-- Additivity of `OnePoint.addComplexSet`. -/
theorem addComplexSet_add (c d : ℂ) (S : Set (OnePoint ℂ)) :
    addComplexSet (c + d) S = addComplexSet c (addComplexSet d S) := by
  ext z; simp only [mem_addComplexSet_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨extAddComplex d w, ⟨w, hw, rfl⟩, (extAddComplex_add c d w).symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, extAddComplex_add c d w⟩

theorem infty_mem_addComplexSet_iff {c : ℂ} {S : Set (OnePoint ℂ)} :
    OnePoint.infty ∈ addComplexSet c S ↔ OnePoint.infty ∈ S := by simp [mem_addComplexSet_iff]

theorem coe_mem_addComplexSet_iff {c u : ℂ} {S : Set (OnePoint ℂ)} :
    (u : OnePoint ℂ) ∈ addComplexSet c S ↔ ((u - c : ℂ) : OnePoint ℂ) ∈ S := by
  rw [mem_addComplexSet_iff]; refine ⟨?_, fun h ↦ ⟨((u - c : ℂ) : OnePoint ℂ), h, by simp⟩⟩
  rintro ⟨z, hz, heq⟩; induction z using OnePoint.rec with
  | infty => simp at heq
  | coe w => rw [extAddComplex_coe, coe_eq_coe] at heq; rwa [← heq, add_sub_cancel_left]

/-- The finite part `{w : ℂ | (w : OnePoint ℂ) ∈ S}` of a subset `S ⊆ OnePoint ℂ`. -/
def finitePart (S : Set (OnePoint ℂ)) : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' S

theorem finitePart_def (S : Set (OnePoint ℂ)) :
    finitePart S = ((↑) : ℂ → OnePoint ℂ) ⁻¹' S := rfl

@[simp, grind =] theorem mem_finitePart_iff {S : Set (OnePoint ℂ)} {w : ℂ} :
    w ∈ finitePart S ↔ (w : OnePoint ℂ) ∈ S := Iff.rfl

/-- Finite part of a nonzero real-scaled extended complex set. -/
theorem finitePart_smulRealSet {α : ℝ} (hα : α ≠ 0) (S : Set (OnePoint ℂ)) :
    finitePart (smulRealSet α S) = (fun w : ℂ ↦ α • w) '' finitePart S := by
  ext u; rw [mem_finitePart_iff, coe_mem_smulRealSet_iff hα, Set.mem_image]
  exact ⟨fun h ↦ ⟨α⁻¹ • u, h, smul_inv_smul₀ hα u⟩,
    fun ⟨w, hw, heq⟩ ↦ by rwa [← heq, inv_smul_smul₀ hα]⟩

/-- Finite part of a complex-translated extended complex set. -/
theorem finitePart_addComplexSet (c : ℂ) (S : Set (OnePoint ℂ)) :
    finitePart (addComplexSet c S) = (fun w : ℂ ↦ c + w) '' finitePart S := by
  ext u; simp only [mem_finitePart_iff, coe_mem_addComplexSet_iff, Set.mem_image]
  exact ⟨fun h ↦ ⟨u - c, h, add_sub_cancel c u⟩,
    fun ⟨w, hw, heq⟩ ↦ by rwa [← heq, add_sub_cancel_left]⟩

end OnePoint

namespace Complex

/-- Complex modulus set `|W| = {‖z‖ | z ∈ W} ⊆ ℝ` of a subset `W ⊆ ℂ`. -/
noncomputable def normSet (W : Set ℂ) : Set ℝ := (fun z : ℂ ↦ ‖z‖) '' W

theorem normSet_def (W : Set ℂ) : normSet W = (fun z : ℂ ↦ ‖z‖) '' W := rfl

@[simp, grind =] theorem mem_normSet_iff {W : Set ℂ} {r : ℝ} :
    r ∈ normSet W ↔ ∃ z ∈ W, ‖z‖ = r := Iff.rfl

/-- Complex conjugate set `conj '' W ⊆ ℂ` of a subset `W ⊆ ℂ`. -/
def conjSet (W : Set ℂ) : Set ℂ := starRingEnd ℂ '' W

theorem conjSet_def (W : Set ℂ) : conjSet W = starRingEnd ℂ '' W := rfl

@[simp, grind =] theorem mem_conjSet_iff {W : Set ℂ} {z : ℂ} : z ∈ conjSet W ↔ conj z ∈ W :=
  ⟨fun ⟨w, hw, heq⟩ ↦ by simpa [← heq] using hw, fun hz ↦ ⟨conj z, hz, conj_conj z⟩⟩

/-- Complex set conjugation is an involution. -/
@[simp, grind =] theorem conjSet_conjSet (W : Set ℂ) : conjSet (conjSet W) = W := by ext z; simp

/-- Conjugating a complex set preserves its modulus set. -/
@[simp] theorem normSet_conjSet (W : Set ℂ) : normSet (conjSet W) = normSet W := by
  ext r; simp only [mem_normSet_iff, mem_conjSet_iff]
  exact ⟨fun ⟨z, hz, hr⟩ ↦ ⟨conj z, hz, by simpa using hr⟩,
    fun ⟨z, hz, hr⟩ ↦ ⟨conj z, by simpa using hz, by simpa using hr⟩⟩

end Complex

namespace MonotoneOperator

/-! ### Zeroed Angle and Spherical Triangle Inequality -/

section ZeroedAngle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Zeroed angle between vectors in a real inner product space, equal to `0` when either vector is
zero and `InnerProductGeometry.angle x y` otherwise. -/
noncomputable def zeroedAngle (x y : H) : ℝ := by
  classical exact if x = 0 ∨ y = 0 then 0 else InnerProductGeometry.angle x y

theorem zeroedAngle_def (x y : H) : zeroedAngle x y = by
    classical exact if x = 0 ∨ y = 0 then 0 else InnerProductGeometry.angle x y := rfl

@[simp, grind =] theorem zeroedAngle_zero_left (y : H) : zeroedAngle (0 : H) y = 0 := by
  simp [zeroedAngle_def]

@[simp, grind =] theorem zeroedAngle_zero_right (x : H) : zeroedAngle x (0 : H) = 0 := by
  simp [zeroedAngle_def]

/-- Agreement of `MonotoneOperator.zeroedAngle` with `InnerProductGeometry.angle` on nonzero
vectors. -/
theorem zeroedAngle_of_ne_zero {x y : H} (hx : x ≠ 0) (hy : y ≠ 0) :
    zeroedAngle x y = InnerProductGeometry.angle x y := by simp [zeroedAngle_def, hx, hy]

/-- Symmetry of the zeroed angle. -/
theorem zeroedAngle_comm (x y : H) : zeroedAngle x y = zeroedAngle y x := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  rw [zeroedAngle_of_ne_zero hx hy, zeroedAngle_of_ne_zero hy hx, InnerProductGeometry.angle_comm]

/-- Nonnegativity of the zeroed angle. -/
theorem zeroedAngle_nonneg (x y : H) : 0 ≤ zeroedAngle x y := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  rw [zeroedAngle_of_ne_zero hx hy]; exact InnerProductGeometry.angle_nonneg x y

/-- Upper bound `zeroedAngle x y ≤ π`. -/
theorem zeroedAngle_le_pi (x y : H) : zeroedAngle x y ≤ π := by
  rcases eq_or_ne x 0 with rfl | hx; · simp [Real.pi_nonneg]
  rcases eq_or_ne y 0 with rfl | hy; · simp [Real.pi_nonneg]
  rw [zeroedAngle_of_ne_zero hx hy]; exact InnerProductGeometry.angle_le_pi x y

@[simp] theorem zeroedAngle_self (x : H) : zeroedAngle x x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx <;>
    [simp; rw [zeroedAngle_of_ne_zero hx hx, InnerProductGeometry.angle_self hx]]

@[simp] theorem zeroedAngle_neg_neg (x y : H) : zeroedAngle (-x) (-y) = zeroedAngle x y := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  rw [zeroedAngle_of_ne_zero (neg_ne_zero.mpr hx) (neg_ne_zero.mpr hy),
    zeroedAngle_of_ne_zero hx hy, InnerProductGeometry.angle_neg_neg]

/-- Unconditional cosine identity `‖x‖ * ‖y‖ * cos (zeroedAngle x y) = ⟪x, y⟫_ℝ` for all `x, y`. -/
theorem norm_mul_norm_mul_cos_zeroedAngle (x y : H) :
    ‖x‖ * ‖y‖ * Real.cos (zeroedAngle x y) = ⟪x, y⟫_ℝ := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  rw [zeroedAngle_of_ne_zero hx hy, mul_comm, InnerProductGeometry.cos_angle_mul_norm_mul_norm]

/-- Nonnegativity of `sin (zeroedAngle x y)`. -/
theorem sin_zeroedAngle_nonneg (x y : H) : 0 ≤ Real.sin (zeroedAngle x y) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (zeroedAngle_nonneg x y) (zeroedAngle_le_pi x y)

/-- Unconditional sine-square identity `‖x‖ ^ 2 * ‖y‖ ^ 2 * sin (zeroedAngle x y) ^ 2 =
‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2` for all `x, y`. -/
theorem sq_sin_zeroedAngle (x y : H) :
    ‖x‖ ^ 2 * ‖y‖ ^ 2 * Real.sin (zeroedAngle x y) ^ 2 =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 := by
  have hcos := norm_mul_norm_mul_cos_zeroedAngle x y
  rw [Real.sin_sq]
  calc ‖x‖ ^ 2 * ‖y‖ ^ 2 * (1 - Real.cos (zeroedAngle x y) ^ 2)
      = ‖x‖ ^ 2 * ‖y‖ ^ 2 - (‖x‖ * ‖y‖ * Real.cos (zeroedAngle x y)) ^ 2 := by ring
    _ = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 := by rw [hcos]

/-- Upper spherical triangle inequality for `zeroedAngle` when the intermediate vector `y` is
nonzero. -/
theorem zeroedAngle_le_add {x y u : H} (hy : y ≠ 0) :
    zeroedAngle x u ≤ zeroedAngle x y + zeroedAngle y u := by
  rcases eq_or_ne x 0 with rfl | hx; · simp [zeroedAngle_nonneg]
  rcases eq_or_ne u 0 with rfl | hu; · simp [zeroedAngle_nonneg]
  rw [zeroedAngle_of_ne_zero hx hu, zeroedAngle_of_ne_zero hx hy, zeroedAngle_of_ne_zero hy hu]
  exact InnerProductGeometry.angle_le_angle_add_angle x y u

/-- Reverse spherical triangle inequality for `zeroedAngle` when both endpoint vectors `x` and `u`
are nonzero. -/
theorem abs_zeroedAngle_sub_le {x y u : H} (hx : x ≠ 0) (hu : u ≠ 0) :
    |zeroedAngle x y - zeroedAngle y u| ≤ zeroedAngle x u := by
  rw [abs_sub_le_iff]
  have h1 := zeroedAngle_le_add hu (x := x) (u := y)
  have h2 := zeroedAngle_le_add hx (x := y) (u := u)
  rw [zeroedAngle_comm u y] at h1; rw [zeroedAngle_comm y x] at h2
  exact ⟨by linarith, by linarith⟩

/-- Combined spherical triangle inequality for `zeroedAngle` on three nonzero vectors. -/
theorem zeroedAngle_sub_le_and_le_add {x y u : H} (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) :
    |zeroedAngle x y - zeroedAngle y u| ≤ zeroedAngle x u ∧
      zeroedAngle x u ≤ zeroedAngle x y + zeroedAngle y u :=
  ⟨abs_zeroedAngle_sub_le hx hu, zeroedAngle_le_add hy⟩

/-- Sharpness counterexample: on any nontrivial real inner product space, the upper triangle
inequality `zeroedAngle x u ≤ zeroedAngle x y + zeroedAngle y u` fails at `y = 0`. -/
theorem exists_zeroedAngle_gt_add [Nontrivial H] :
    ∃ x y u : H, zeroedAngle x y + zeroedAngle y u < zeroedAngle x u := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨v, 0, -v, ?_⟩
  rw [zeroedAngle_zero_right, zeroedAngle_zero_left, add_zero,
    zeroedAngle_of_ne_zero hv (neg_ne_zero.mpr hv),
    InnerProductGeometry.angle_self_neg_of_ne_zero hv]
  exact Real.pi_pos

/-- Sharpness counterexample: on any nontrivial real inner product space, the reverse triangle
inequality `|zeroedAngle x y - zeroedAngle y u| ≤ zeroedAngle x u` fails when an endpoint is `0`. -/
theorem exists_abs_zeroedAngle_sub_gt [Nontrivial H] :
    ∃ x y u : H, zeroedAngle x u < |zeroedAngle x y - zeroedAngle y u| := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨v, -v, 0, ?_⟩
  rw [zeroedAngle_zero_right, zeroedAngle_zero_right, sub_zero,
    zeroedAngle_of_ne_zero hv (neg_ne_zero.mpr hv),
    InnerProductGeometry.angle_self_neg_of_ne_zero hv, abs_of_pos Real.pi_pos]
  exact Real.pi_pos

end ZeroedAngle

/-! ### Relational Composition of Set-Valued Operators -/

section OpComp

/-- Relational composition `(A ∘ B)(x) = {w | ∃ u ∈ B(x), w ∈ A(u)}` of set-valued operators. -/
def opComp {α β γ : Type*} (A : β → Set γ) (B : α → Set β) (x : α) : Set γ :=
  {w | ∃ u ∈ B x, w ∈ A u}

theorem opComp_def {α β γ : Type*} (A : β → Set γ) (B : α → Set β) (x : α) :
    opComp A B x = {w | ∃ u ∈ B x, w ∈ A u} := rfl

@[simp, grind =] theorem mem_opComp_iff {α β γ : Type*} {A : β → Set γ} {B : α → Set β}
    {x : α} {w : γ} : w ∈ opComp A B x ↔ ∃ u ∈ B x, w ∈ A u := Iff.rfl

/-- Relational composition of set-valued operators is associative. -/
theorem opComp_assoc {α β γ δ : Type*} (A : γ → Set δ) (B : β → Set γ) (C : α → Set β) :
    opComp (opComp A B) C = opComp A (opComp B C) := by
  funext x; ext w; simp only [mem_opComp_iff]; constructor
  · rintro ⟨u, hu, v, hv, hw⟩; exact ⟨v, ⟨u, hu, hv⟩, hw⟩
  · rintro ⟨v, ⟨u, hu, hv⟩, hw⟩; exact ⟨u, hu, v, hv, hw⟩

@[simp] theorem opComp_ofFun {α β γ : Type*} (f : β → γ) (g : α → β) :
    opComp (ofFun f) (ofFun g) = ofFun (f ∘ g) := by funext x; ext w; simp

@[simp] theorem opComp_ofFun_id_left {α β : Type*} (A : α → Set β) :
    opComp (ofFun id) A = A := by funext x; ext w; simp

@[simp] theorem opComp_ofFun_id_right {α β : Type*} (A : α → Set β) :
    opComp A (ofFun id) = A := by funext x; ext w; simp

/-- Relational inverse of a composition reverses the order: `(A ∘ B)⁻¹ = B⁻¹ ∘ A⁻¹`. -/
theorem opInv_opComp {α β γ : Type*} (A : β → Set γ) (B : α → Set β) :
    opInv (opComp A B) = opComp (opInv B) (opInv A) := by
  funext z; ext x; simp only [mem_opInv_iff, mem_opComp_iff]
  exact ⟨fun ⟨u, hx, hz⟩ ↦ ⟨u, hz, hx⟩, fun ⟨u, hz, hx⟩ ↦ ⟨u, hx, hz⟩⟩

/-- Scalar multiplication commutes with post-composition: `c (A ∘ B) = (c A) ∘ B`. -/
theorem opSmul_opComp {α β γ : Type*} [SMul ℝ γ] (c : ℝ) (A : β → Set γ) (B : α → Set β) :
    opSmul c (opComp A B) = opComp (opSmul c A) B := by
  funext x; ext w; simp only [mem_opSmul_iff, mem_opComp_iff]; constructor
  · rintro ⟨v, ⟨u, hu, hv⟩, rfl⟩; exact ⟨u, hu, v, hv, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨v, ⟨u, hu, hv⟩, rfl⟩

/-- Relational composition preserves `IsAtMostSingleValued`. -/
theorem IsAtMostSingleValued.opComp {α β γ : Type*} {A : β → Set γ} {B : α → Set β}
    (hA : IsAtMostSingleValued A) (hB : IsAtMostSingleValued B) :
    IsAtMostSingleValued (MonotoneOperator.opComp A B) := by
  refine isAtMostSingleValued_iff.mpr fun x w₁ ⟨u₁, hu₁, hw₁⟩ w₂ ⟨u₂, hu₂, hw₂⟩ ↦ ?_
  obtain rfl : u₁ = u₂ := isAtMostSingleValued_iff.mp hB x hu₁ hu₂
  exact isAtMostSingleValued_iff.mp hA u₁ hw₁ hw₂

/-- Pointwise operator addition preserves `IsAtMostSingleValued`. -/
theorem IsAtMostSingleValued.opAdd {α β : Type*} [Add β] {A B : α → Set β}
    (hA : IsAtMostSingleValued A) (hB : IsAtMostSingleValued B) :
    IsAtMostSingleValued (MonotoneOperator.opAdd A B) := by
  refine isAtMostSingleValued_iff.mpr ?_
  rintro x _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ _ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
  rw [isAtMostSingleValued_iff.mp hA x hu₁ hu₂, isAtMostSingleValued_iff.mp hB x hv₁ hv₂]

end OpComp

/-! ### Scaled Relative Graphs and Operator Transformation Calculus -/

section SRG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Complex SRG point `(‖u - v‖ / ‖x - y‖) * exp ((±1) * zeroedAngle (u - v) (x - y) * I)`
associated with two input-output pairs `(x, u)` and `(y, v)`. -/
noncomputable def srgPoint (u v x y : H) (sgn : Bool) : ℂ :=
  ((‖u - v‖ / ‖x - y‖ : ℝ) : ℂ) *
    Complex.exp ((if sgn then 1 else -1) * (zeroedAngle (u - v) (x - y) : ℂ) * Complex.I)

theorem srgPoint_def (u v x y : H) (sgn : Bool) :
    srgPoint u v x y sgn = ((‖u - v‖ / ‖x - y‖ : ℝ) : ℂ) *
      Complex.exp ((if sgn then 1 else -1) * (zeroedAngle (u - v) (x - y) : ℂ) * Complex.I) := rfl

private lemma srgPoint_euler (u v x y : H) (sgn : Bool) :
    srgPoint u v x y sgn =
      ((‖u - v‖ / ‖x - y‖ * Real.cos (zeroedAngle (u - v) (x - y)) : ℝ) : ℂ) +
        (((if sgn then (1 : ℝ) else -1) * (‖u - v‖ / ‖x - y‖) *
          Real.sin (zeroedAngle (u - v) (x - y)) : ℝ) : ℂ) * Complex.I := by
  let s : ℝ := if sgn then 1 else -1
  have hs_coe : (if sgn then (1 : ℂ) else -1) = (s : ℂ) := by cases sgn <;> simp [s]
  have hcos : Real.cos (s * zeroedAngle (u - v) (x - y)) =
      Real.cos (zeroedAngle (u - v) (x - y)) := by cases sgn <;> simp [s]
  have hsin : Real.sin (s * zeroedAngle (u - v) (x - y)) =
      s * Real.sin (zeroedAngle (u - v) (x - y)) := by cases sgn <;> simp [s]
  rw [srgPoint_def, hs_coe, ← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, hcos, hsin]
  push_cast; ring

/-- Complex conjugation flips the sign flag of `MonotoneOperator.srgPoint`. -/
theorem conj_srgPoint (u v x y : H) (sgn : Bool) :
    conj (srgPoint u v x y sgn) = srgPoint u v x y (!sgn) := by
  rw [srgPoint_def, srgPoint_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2; cases sgn <;> simp

/-- Norm of `MonotoneOperator.srgPoint` for all `u, v, x, y` (equal to `0` when `x = y`). -/
theorem norm_srgPoint (u v x y : H) (sgn : Bool) :
    ‖srgPoint u v x y sgn‖ = ‖u - v‖ / ‖x - y‖ := by
  let s : ℝ := if sgn then 1 else -1
  have hs_coe : (if sgn then (1 : ℂ) else -1) = (s : ℂ) := by cases sgn <;> simp [s]
  rw [srgPoint_def, hs_coe, ← Complex.ofReal_mul, norm_mul, Complex.norm_of_nonneg (by positivity),
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Real part of `MonotoneOperator.srgPoint` for distinct inputs `x ≠ y`. -/
theorem srgPoint_re (u v : H) {x y : H} (hxy : x ≠ y) (sgn : Bool) :
    (srgPoint u v x y sgn).re = ⟪u - v, x - y⟫_ℝ / ‖x - y‖ ^ 2 := by
  have hnorm : ‖x - y‖ ≠ 0 := (norm_sub_pos_iff.mpr hxy).ne'
  rw [srgPoint_euler]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  calc ‖u - v‖ / ‖x - y‖ * Real.cos (zeroedAngle (u - v) (x - y))
      = ‖u - v‖ * ‖x - y‖ * Real.cos (zeroedAngle (u - v) (x - y)) / ‖x - y‖ ^ 2 := by field_simp
    _ = ⟪u - v, x - y⟫_ℝ / ‖x - y‖ ^ 2 := by rw [norm_mul_norm_mul_cos_zeroedAngle]

/-- Imaginary part of `MonotoneOperator.srgPoint`. -/
theorem srgPoint_im (u v x y : H) (sgn : Bool) :
    (srgPoint u v x y sgn).im =
      (if sgn then 1 else -1) * (‖u - v‖ / ‖x - y‖) * Real.sin (zeroedAngle (u - v) (x - y)) := by
  rw [srgPoint_euler]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
    Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add]

/-- Imaginary part of `srgPoint u v x y true`. -/
theorem srgPoint_im_true (u v x y : H) :
    (srgPoint u v x y true).im = ‖u - v‖ / ‖x - y‖ * Real.sin (zeroedAngle (u - v) (x - y)) := by
  simpa using srgPoint_im u v x y true

/-- When the two output values coincide, `srgPoint u u x y sgn = 0`. -/
@[simp] theorem srgPoint_same_val (x y u : H) (sgn : Bool) : srgPoint u u x y sgn = 0 := by
  simp [srgPoint_def]

/-- Simultaneous swap of `(u, x)` and `(v, y)` leaves `srgPoint` unchanged. -/
theorem srgPoint_symm (u v x y : H) (sgn : Bool) :
    srgPoint v u y x sgn = srgPoint u v x y sgn := by
  have huv : v - u = -(u - v) := by abel
  have hxy : y - x = -(x - y) := by abel
  rw [srgPoint_def, srgPoint_def, huv, hxy, norm_neg, norm_neg, zeroedAngle_neg_neg]

private lemma eq_or_eq_conj_of_re_eq_of_norm_sq_eq {w z : ℂ}
    (hre : w.re = z.re) (hnorm : ‖w‖ ^ 2 = ‖z‖ ^ 2) : w = z ∨ w = conj z := by
  have him_sq : w.im ^ 2 = z.im ^ 2 := by
    have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq w).symm
    have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm
    linarith [hw, hz, show w.re ^ 2 = z.re ^ 2 by rw [hre]]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
  · exact Or.inl (Complex.ext hre him)
  · exact Or.inr (Complex.ext (by simp [hre]) (by simp [him]))

/-- The Scaled Relative Graph `𝒢(A) ⊆ OnePoint ℂ` of a set-valued operator `A : H → Set H`. -/
noncomputable def srg (A : H → Set H) : Set (OnePoint ℂ) :=
  {z | (z = OnePoint.infty ∧ ¬ IsAtMostSingleValued A) ∨
    ∃ (x y u v : H) (sgn : Bool), u ∈ A x ∧ v ∈ A y ∧ x ≠ y ∧
      z = ((srgPoint u v x y sgn : ℂ) : OnePoint ℂ)}

theorem srg_def (A : H → Set H) :
    srg A = {z | (z = OnePoint.infty ∧ ¬ IsAtMostSingleValued A) ∨
      ∃ (x y u v : H) (sgn : Bool), u ∈ A x ∧ v ∈ A y ∧ x ≠ y ∧
        z = ((srgPoint u v x y sgn : ℂ) : OnePoint ℂ)} := rfl

/-- The finite Scaled Relative Graph `𝒢_fin(A) ⊆ ℂ` of `A : H → Set H`. -/
noncomputable def finiteSRG (A : H → Set H) : Set ℂ := OnePoint.finitePart (srg A)

theorem finiteSRG_def (A : H → Set H) : finiteSRG A = OnePoint.finitePart (srg A) := rfl

/-- `∞ ∈ srg A` iff `A` is not at most single-valued. -/
@[simp, grind =] theorem infty_mem_srg_iff {A : H → Set H} :
    OnePoint.infty ∈ srg A ↔ ¬ IsAtMostSingleValued A := by simp [srg_def]

/-- Characterization of finite complex points `(w : OnePoint ℂ) ∈ srg A`. -/
@[simp, grind =] theorem coe_mem_srg_iff {A : H → Set H} {w : ℂ} :
    (w : OnePoint ℂ) ∈ srg A ↔
      ∃ (x y u v : H) (sgn : Bool), u ∈ A x ∧ v ∈ A y ∧ x ≠ y ∧ w = srgPoint u v x y sgn := by
  simp [srg_def]

/-- Membership characterization for `MonotoneOperator.finiteSRG`. -/
@[simp, grind =] theorem mem_finiteSRG_iff {A : H → Set H} {w : ℂ} :
    w ∈ finiteSRG A ↔
      ∃ (x y u v : H) (sgn : Bool), u ∈ A x ∧ v ∈ A y ∧ x ≠ y ∧ w = srgPoint u v x y sgn := by
  rw [finiteSRG_def, OnePoint.mem_finitePart_iff, coe_mem_srg_iff]

/-- Conjugate symmetry of the finite Scaled Relative Graph. -/
theorem conj_mem_finiteSRG_iff {A : H → Set H} {w : ℂ} :
    conj w ∈ finiteSRG A ↔ w ∈ finiteSRG A := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, y, u, v, sgn, hu, hv, hxy, heq⟩ := mem_finiteSRG_iff.mp h
    exact mem_finiteSRG_iff.mpr ⟨x, y, u, v, !sgn, hu, hv, hxy,
      by simpa [conj_srgPoint] using congrArg conj heq⟩
  · obtain ⟨x, y, u, v, sgn, hu, hv, hxy, rfl⟩ := mem_finiteSRG_iff.mp h
    exact mem_finiteSRG_iff.mpr ⟨x, y, u, v, !sgn, hu, hv, hxy, conj_srgPoint u v x y sgn⟩

/-- Graph inclusion implies SRG inclusion. -/
theorem srg_mono {A B : H → Set H} (h : graph A ⊆ graph B) : srg A ⊆ srg B := by
  have hmem : ∀ {x u : H}, u ∈ A x → u ∈ B x := fun {x u} hu ↦
    mem_graph_iff (p := (x, u)).mp (h (mem_graph_iff (p := (x, u)).mpr hu))
  intro z hz; induction z using OnePoint.rec with
  | infty =>
    rw [infty_mem_srg_iff] at hz ⊢
    exact fun hB ↦ hz (isAtMostSingleValued_iff.mpr fun x u hu v hv ↦
      (isAtMostSingleValued_iff.mp hB x) (hmem hu) (hmem hv))
  | coe w =>
    obtain ⟨x, y, u, v, sgn, hu, hv, hxy, rfl⟩ := coe_mem_srg_iff.mp hz
    exact coe_mem_srg_iff.mpr ⟨x, y, u, v, sgn, hmem hu, hmem hv, hxy, rfl⟩

/-- `srg A = ∅` iff `A` is at most single-valued and `effectiveDomain A` has at most one point. -/
theorem srg_eq_empty_iff {A : H → Set H} :
    srg A = ∅ ↔ IsAtMostSingleValued A ∧ (effectiveDomain A).Subsingleton := by
  rw [Set.eq_empty_iff_forall_notMem, OnePoint.forall, infty_mem_srg_iff, not_not]
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy ↦ ?_, fun hsub w hw ↦ ?_⟩
  · obtain ⟨u, hu⟩ := mem_effectiveDomain_iff.mp hx
    obtain ⟨v, hv⟩ := mem_effectiveDomain_iff.mp hy
    by_contra hxy
    exact h (srgPoint u v x y true) (coe_mem_srg_iff.mpr ⟨x, y, u, v, true, hu, hv, hxy, rfl⟩)
  · obtain ⟨x, y, u, v, _, hu, hv, hxy, _⟩ := coe_mem_srg_iff.mp hw
    exact hxy (hsub (mem_effectiveDomain_iff.mpr ⟨u, hu⟩) (mem_effectiveDomain_iff.mpr ⟨v, hv⟩))

/-- The empty operator has empty Scaled Relative Graph. -/
@[simp] theorem srg_empty : srg (fun _ : H ↦ (∅ : Set H)) = ∅ :=
  srg_eq_empty_iff.mpr ⟨isAtMostSingleValued_iff.mpr fun _ ↦ Set.subsingleton_empty,
    fun _ hx ↦ False.elim (Set.not_nonempty_empty (mem_effectiveDomain_iff.mp hx))⟩

/-- Shifting all operator values by a constant vector `d` leaves the SRG invariant. -/
@[simp] theorem srg_shiftValOp (A : H → Set H) (d : H) : srg (shiftValOp A d) = srg A := by
  ext z; induction z using OnePoint.rec with
  | infty =>
    rw [infty_mem_srg_iff, infty_mem_srg_iff, not_iff_not, isAtMostSingleValued_iff,
      isAtMostSingleValued_iff]
    exact ⟨fun h x u hu v hv ↦ add_right_cancel
        (h x (mem_shiftValOp_iff.mpr ⟨u, hu, rfl⟩) (mem_shiftValOp_iff.mpr ⟨v, hv, rfl⟩)),
      fun h x _ hw₁ _ hw₂ ↦ sub_left_inj.mp
        (h x (mem_shiftValOp_iff_sub.mp hw₁) (mem_shiftValOp_iff_sub.mp hw₂))⟩
  | coe w =>
    simp only [coe_mem_srg_iff, mem_shiftValOp_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨x, y, _, _, sgn, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hxy, rfl⟩
      exact ⟨x, y, u, v, sgn, hu, hv, hxy, by simp [srgPoint_def, add_sub_add_right_eq_sub]⟩
    · rintro ⟨x, y, u, v, sgn, hu, hv, hxy, rfl⟩
      exact ⟨x, y, u + d, v + d, sgn, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hxy,
        by simp [srgPoint_def, add_sub_add_right_eq_sub]⟩

private lemma exists_srgPoint_smul (α : ℝ) {x y : H} (u v : H) (sgn : Bool) (hxy : x ≠ y) :
    ∃ b : Bool, α • srgPoint u v x y sgn = srgPoint (α • u) (α • v) x y b := by
  have hre : (α • srgPoint u v x y sgn).re = (srgPoint (α • u) (α • v) x y true).re := by
    rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, srgPoint_re u v hxy sgn, srgPoint_re (α • u) (α • v) hxy true, ← smul_sub,
      real_inner_smul_left, mul_div_assoc]
  have hnorm : ‖α • srgPoint u v x y sgn‖ ^ 2 = ‖srgPoint (α • u) (α • v) x y true‖ ^ 2 := by
    rw [norm_smul, norm_srgPoint u v x y sgn, norm_srgPoint (α • u) (α • v) x y true,
      ← smul_sub, norm_smul, mul_div_assoc]
  exact (eq_or_eq_conj_of_re_eq_of_norm_sq_eq hre hnorm).elim
    (fun heq ↦ ⟨true, heq⟩) (fun heq ↦ ⟨false, heq.trans (conj_srgPoint (α • u) (α • v) x y true)⟩)

/-- Scaling an operator by a nonzero real `α` scales its SRG by `α`. -/
theorem srg_opSmul {α : ℝ} (hα : α ≠ 0) (A : H → Set H) :
    srg (opSmul α A) = OnePoint.smulRealSet α (srg A) := by
  ext z; induction z using OnePoint.rec with
  | infty =>
    rw [infty_mem_srg_iff, OnePoint.infty_mem_smulRealSet_iff, infty_mem_srg_iff,
      isAtMostSingleValued_opSmul_iff hα]
  | coe w =>
    rw [OnePoint.coe_mem_smulRealSet_iff hα, coe_mem_srg_iff, coe_mem_srg_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨x, y, _, _, sgn, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hxy, rfl⟩
      obtain ⟨b, hb⟩ := exists_srgPoint_smul α⁻¹ (α • u) (α • v) sgn hxy
      rw [inv_smul_smul₀ hα, inv_smul_smul₀ hα] at hb
      exact ⟨x, y, u, v, b, hu, hv, hxy, hb⟩
    · rintro ⟨x, y, u, v, sgn, hu, hv, hxy, heq⟩
      obtain ⟨b, hb⟩ := exists_srgPoint_smul α u v sgn hxy
      exact ⟨x, y, α • u, α • v, b, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hxy,
        by rw [← hb, ← heq, smul_inv_smul₀ hα]⟩

private lemma exists_srgPoint_add_smul_id (c : ℝ) {x y : H} (u v : H) (sgn : Bool) (hxy : x ≠ y) :
    ∃ b : Bool, (c : ℂ) + srgPoint u v x y sgn = srgPoint (u + c • x) (v + c • y) x y b := by
  have hdx_ne : ‖x - y‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)).ne'
  have hdiff : (u + c • x) - (v + c • y) = (u - v) + c • (x - y) := by rw [smul_sub]; abel
  have hre : ((c : ℂ) + srgPoint u v x y sgn).re =
      (srgPoint (u + c • x) (v + c • y) x y true).re := by
    rw [Complex.add_re, Complex.ofReal_re, srgPoint_re u v hxy sgn,
      srgPoint_re (u + c • x) (v + c • y) hxy true, hdiff, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, add_div, mul_div_cancel_right₀ c hdx_ne,
      add_comm]
  have hnorm : ‖(c : ℂ) + srgPoint u v x y sgn‖ ^ 2 =
      ‖srgPoint (u + c • x) (v + c • y) x y true‖ ^ 2 := by
    have hlhs : ‖(c : ℂ) + srgPoint u v x y sgn‖ ^ 2 =
        c ^ 2 + 2 * c * (srgPoint u v x y sgn).re + ‖srgPoint u v x y sgn‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.add_im,
        Complex.ofReal_im, zero_add]; ring
    rw [hlhs, srgPoint_re u v hxy sgn, norm_srgPoint u v x y sgn,
      norm_srgPoint (u + c • x) (v + c • y) x y true, hdiff, div_pow, div_pow,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    calc c ^ 2 + 2 * c * (⟪u - v, x - y⟫_ℝ / ‖x - y‖ ^ 2) + ‖u - v‖ ^ 2 / ‖x - y‖ ^ 2
        = (c ^ 2 * ‖x - y‖ ^ 2 + 2 * (c * ⟪u - v, x - y⟫_ℝ) + ‖u - v‖ ^ 2) / ‖x - y‖ ^ 2 := by
          rw [add_div, add_div, mul_div_cancel_right₀ _ hdx_ne]; ring
      _ = (‖u - v‖ ^ 2 + 2 * (c * ⟪u - v, x - y⟫_ℝ) + c ^ 2 * ‖x - y‖ ^ 2) / ‖x - y‖ ^ 2 := by ring
  exact (eq_or_eq_conj_of_re_eq_of_norm_sq_eq hre hnorm).elim (fun heq ↦ ⟨true, heq⟩)
    (fun heq ↦ ⟨false, heq.trans (conj_srgPoint (u + c • x) (v + c • y) x y true)⟩)

/-- Adding a real scalar multiple of the identity translates the SRG by `c`. -/
theorem srg_opAdd_smul_id (c : ℝ) (A : H → Set H) :
    srg (opAdd A (opSmul c (ofFun id))) = OnePoint.addComplexSet c (srg A) := by
  have hmem_add : ∀ {x w : H}, w ∈ opAdd A (opSmul c (ofFun id)) x ↔ w - c • x ∈ A x := by
    intro x w; simp only [mem_opAdd_iff, mem_opSmul_iff, mem_ofFun_iff, id_eq]
    refine ⟨?_, fun h ↦ ⟨w - c • x, h, c • x, ⟨x, rfl, rfl⟩, sub_add_cancel w (c • x)⟩⟩
    rintro ⟨u, hu, _, ⟨x', rfl, rfl⟩, rfl⟩; simpa using hu
  ext z; induction z using OnePoint.rec with
  | infty =>
    rw [infty_mem_srg_iff, OnePoint.infty_mem_addComplexSet_iff, infty_mem_srg_iff, not_iff_not,
      isAtMostSingleValued_iff, isAtMostSingleValued_iff]
    exact ⟨fun h x u hu v hv ↦ add_right_cancel (b := c • x) (h x
        (hmem_add.mpr (by simpa using hu)) (hmem_add.mpr (by simpa using hv))),
      fun h x _ hw₁ _ hw₂ ↦ sub_left_inj.mp (h x (hmem_add.mp hw₁) (hmem_add.mp hw₂))⟩
  | coe w =>
    rw [OnePoint.coe_mem_addComplexSet_iff, coe_mem_srg_iff, coe_mem_srg_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨_, _, _, _, sgn, ⟨u, hu, _, ⟨x', rfl, rfl⟩, rfl⟩,
        ⟨v, hv, _, ⟨y', rfl, rfl⟩, rfl⟩, hxy, rfl⟩
      obtain ⟨b, hb⟩ := exists_srgPoint_add_smul_id (-c) (u + c • x') (v + c • y') sgn hxy
      have hux : u + c • x' + (-c) • x' = u := by rw [neg_smul]; abel
      have hvy : v + c • y' + (-c) • y' = v := by rw [neg_smul]; abel
      rw [hux, hvy, Complex.ofReal_neg] at hb
      exact ⟨x', y', u, v, b, hu, hv, hxy, by linear_combination hb⟩
    · rintro ⟨x, y, u, v, sgn, hu, hv, hxy, heq⟩
      obtain ⟨b, hb⟩ := exists_srgPoint_add_smul_id c u v sgn hxy
      exact ⟨x, y, u + c • x, v + c • y, b, ⟨u, hu, c • x, ⟨x, rfl, rfl⟩, rfl⟩,
        ⟨v, hv, c • y, ⟨y, rfl, rfl⟩, rfl⟩, hxy, by rw [← hb, ← heq, add_sub_cancel]⟩

/-- Adding the identity operator translates the SRG by `1`. -/
theorem srg_id_opAdd (A : H → Set H) :
    srg (opAdd (ofFun id) A) = OnePoint.addComplexSet 1 (srg A) := by
  have h := srg_opAdd_smul_id (1 : ℝ) A; rwa [opSmul_one, opAdd_comm, Complex.ofReal_one] at h

/-- Relational inversion inverts the SRG in `OnePoint ℂ`: `𝒢(A⁻¹) = 𝒢(A)⁻¹`. -/
theorem srg_opInv (A : H → Set H) : srg (opInv A) = OnePoint.invSet (srg A) := by
  have hinv_pt : ∀ (x y u v : H) (sgn : Bool),
      (srgPoint x y u v sgn)⁻¹ = srgPoint u v x y (!sgn) := by
    intro x y u v sgn
    rw [srgPoint_def, srgPoint_def, zeroedAngle_comm (x - y) (u - v), mul_inv_rev,
      ← Complex.exp_neg, ← Complex.ofReal_inv, inv_div]
    have hexp : -((if sgn then (1 : ℂ) else -1) * ↑(zeroedAngle (u - v) (x - y)) * Complex.I) =
        (if !sgn then (1 : ℂ) else -1) * ↑(zeroedAngle (u - v) (x - y)) * Complex.I := by
      cases sgn <;> simp
    rw [hexp, mul_comm]
  have hzero_iff : ∀ B : H → Set H,
      ((0 : ℂ) : OnePoint ℂ) ∈ srg B ↔ ¬ IsAtMostSingleValued (opInv B) := by
    intro B; rw [coe_mem_srg_iff]
    simp only [isAtMostSingleValued_iff, Set.Subsingleton, mem_opInv_iff]
    push Not; refine ⟨?_, fun ⟨u, x, hu, y, hv, hxy⟩ ↦
      ⟨x, y, u, u, true, hu, hv, hxy, (srgPoint_same_val x y u true).symm⟩⟩
    rintro ⟨x, y, u, v, sgn, hu, hv, hxy, h0⟩
    have hn0 : ‖u - v‖ / ‖x - y‖ = 0 := by
      simpa [norm_srgPoint u v x y sgn] using (congrArg norm h0).symm
    obtain rfl : u = v := sub_eq_zero.mp <| norm_eq_zero.mp <|
      (div_eq_zero_iff.mp hn0).resolve_right (norm_sub_pos_iff.mpr hxy).ne'
    exact ⟨u, x, hu, y, hv, hxy⟩
  ext z; induction z using OnePoint.rec with
  | infty => rw [infty_mem_srg_iff, OnePoint.infty_mem_invSet_iff, hzero_iff]
  | coe w =>
    rcases eq_or_ne w 0 with rfl | hw
    · rw [OnePoint.mem_invSet_iff, OnePoint.extInv_zero, infty_mem_srg_iff, hzero_iff, opInv_opInv]
    · rw [OnePoint.mem_invSet_iff, OnePoint.extInv_coe_of_ne_zero hw, coe_mem_srg_iff,
        coe_mem_srg_iff]
      simp only [mem_opInv_iff]; refine ⟨?_, ?_⟩
      · rintro ⟨u, v, x, y, sgn, hx, hy, _, rfl⟩
        have hxy : x ≠ y := fun h ↦ by subst h; simp [srgPoint_same_val] at hw
        exact ⟨x, y, u, v, !sgn, hx, hy, hxy, hinv_pt x y u v sgn⟩
      · rintro ⟨x, y, u, v, sgn, hu, hv, _, heq⟩
        have huv : u ≠ v := fun h ↦ by
          subst h; rw [srgPoint_same_val] at heq; exact inv_ne_zero hw heq
        exact ⟨u, v, x, y, !sgn, hu, hv, huv,
          inv_injective (by rw [hinv_pt x y u v (!sgn), Bool.not_not, heq])⟩

/-- Scaled Relative Graph of the set-valued resolvent `J_{α A} = (Id + α A)⁻¹` for `α ≠ 0`. -/
theorem srg_setResolvent {α : ℝ} (hα : α ≠ 0) (A : H → Set H) :
    srg (setResolvent A α) =
      OnePoint.invSet (OnePoint.addComplexSet 1 (OnePoint.smulRealSet α (srg A))) := by
  rw [setResolvent_def, srg_opInv, srg_id_opAdd, srg_opSmul hα]

end SRG

/-! ### First-Factor Product Space Embedding -/

section ProductEmbedding

/-- First-factor operator embedding `ι(A)` into `WithLp 2 (H × H)`, supported on `H × {0}` in both
domain and codomain. -/
def embedFstOp {H : Type*} [Zero H] (A : H → Set H) (p : WithLp 2 (H × H)) :
    Set (WithLp 2 (H × H)) :=
  {q | p.ofLp.2 = 0 ∧ q.ofLp.2 = 0 ∧ q.ofLp.1 ∈ A p.ofLp.1}

theorem embedFstOp_def {H : Type*} [Zero H] (A : H → Set H) (p : WithLp 2 (H × H)) :
    embedFstOp A p = {q | p.ofLp.2 = 0 ∧ q.ofLp.2 = 0 ∧ q.ofLp.1 ∈ A p.ofLp.1} := rfl

@[simp, grind =] theorem mem_embedFstOp_iff {H : Type*} [Zero H] {A : H → Set H}
    {p q : WithLp 2 (H × H)} :
    q ∈ embedFstOp A p ↔ p.ofLp.2 = 0 ∧ q.ofLp.2 = 0 ∧ q.ofLp.1 ∈ A p.ofLp.1 := Iff.rfl

/-- `embedFstOp` commutes with pointwise operator addition. -/
theorem embedFstOp_opAdd {H : Type*} [AddCommGroup H] (A B : H → Set H) :
    embedFstOp (opAdd A B) = opAdd (embedFstOp A) (embedFstOp B) := by
  funext p; ext q; simp only [mem_embedFstOp_iff, mem_opAdd_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hp2, hq2, u, hu, v, hv, huv⟩
    refine ⟨WithLp.toLp 2 (u, 0), ⟨hp2, rfl, hu⟩, WithLp.toLp 2 (v, 0), ⟨hp2, rfl, hv⟩,
      (WithLp.ofLp_injective 2) (Prod.ext huv ?_)⟩
    rw [WithLp.ofLp_add, Prod.snd_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp, add_zero, hq2]
  · rintro ⟨q₁, ⟨hp2, hq12, hu⟩, q₂, ⟨_, hq22, hv⟩, rfl⟩
    exact ⟨hp2, by rw [WithLp.ofLp_add, Prod.snd_add, hq12, hq22, add_zero],
      q₁.ofLp.1, hu, q₂.ofLp.1, hv, rfl⟩

/-- `embedFstOp` commutes with relational composition. -/
theorem embedFstOp_opComp {H : Type*} [Zero H] (A B : H → Set H) :
    embedFstOp (opComp A B) = opComp (embedFstOp A) (embedFstOp B) := by
  funext p; ext q; simp only [mem_embedFstOp_iff, mem_opComp_iff]
  exact ⟨fun ⟨hp2, hq2, u, hu, hq1⟩ ↦ ⟨WithLp.toLp 2 (u, 0), ⟨hp2, rfl, hu⟩, rfl, hq2, hq1⟩,
    fun ⟨r, ⟨hp2, _, hr1⟩, _, hq2, hq1⟩ ↦ ⟨hp2, hq2, r.ofLp.1, hr1, hq1⟩⟩

/-- `embedFstOp` commutes with real scalar multiplication. -/
theorem embedFstOp_opSmul {H : Type*} [AddCommGroup H] [Module ℝ H] (α : ℝ) (A : H → Set H) :
    embedFstOp (opSmul α A) = opSmul α (embedFstOp A) := by
  funext p; ext q; simp only [mem_embedFstOp_iff, mem_opSmul_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hp2, hq2, u, hu, huv⟩
    refine ⟨WithLp.toLp 2 (u, 0), ⟨hp2, rfl, hu⟩, (WithLp.ofLp_injective 2) (Prod.ext huv ?_)⟩
    rw [WithLp.ofLp_smul, Prod.smul_snd, WithLp.ofLp_toLp, smul_zero, hq2]
  · rintro ⟨r, ⟨hp2, hr2, hr1⟩, rfl⟩
    exact ⟨hp2, by rw [WithLp.ofLp_smul, Prod.smul_snd, hr2, smul_zero], r.ofLp.1, hr1, rfl⟩

/-- `embedFstOp` commutes with relational inversion. -/
theorem embedFstOp_opInv {H : Type*} [Zero H] (A : H → Set H) :
    embedFstOp (opInv A) = opInv (embedFstOp A) := by
  funext p; ext q; simp only [mem_embedFstOp_iff, mem_opInv_iff]; tauto

/-- Shifting `embedFstOp A` by `c • Id` on the product space coincides with `embedFstOp` of
`c • Id + A`. -/
theorem opAdd_smul_id_embedFstOp {H : Type*} [AddCommGroup H] [Module ℝ H] (c : ℝ)
    (A : H → Set H) :
    opAdd (opSmul c (ofFun id)) (embedFstOp A) =
      embedFstOp (opAdd (opSmul c (ofFun id)) A) := by
  funext p; ext q
  simp only [mem_opAdd_iff, mem_opSmul_iff, mem_ofFun_iff, id_eq, mem_embedFstOp_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p₀, rfl, rfl⟩, r, ⟨hp2, hr2, hr1⟩, rfl⟩
    refine ⟨hp2, ?_, c • p₀.ofLp.1, ⟨p₀.ofLp.1, rfl, rfl⟩, r.ofLp.1, hr1, rfl⟩
    rw [WithLp.ofLp_add, Prod.snd_add, WithLp.ofLp_smul, Prod.smul_snd, hp2, hr2, smul_zero,
      add_zero]
  · rintro ⟨hp2, hq2, _, ⟨_, rfl, rfl⟩, u, hu, huv⟩
    refine ⟨c • p, ⟨p, rfl, rfl⟩, WithLp.toLp 2 (u, 0), ⟨hp2, rfl, hu⟩,
      (WithLp.ofLp_injective 2) (Prod.ext huv ?_)⟩
    rw [WithLp.ofLp_add, Prod.snd_add, WithLp.ofLp_smul, Prod.smul_snd, hp2, hq2, smul_zero,
      WithLp.ofLp_toLp, add_zero]

/-- Shifting `embedFstOp A` by `Id` on the product space coincides with `embedFstOp (Id + A)`. -/
theorem opAdd_id_embedFstOp {H : Type*} [AddCommGroup H] [Module ℝ H] (A : H → Set H) :
    opAdd (ofFun id) (embedFstOp A) = embedFstOp (opAdd (ofFun id) A) := by
  have h := opAdd_smul_id_embedFstOp (1 : ℝ) A; rwa [opSmul_one, opSmul_one] at h

/-- `embedFstOp` commutes with `setResolvent` for every stepsize `α : ℝ`. -/
theorem setResolvent_embedFstOp {H : Type*} [AddCommGroup H] [Module ℝ H] (A : H → Set H) (α : ℝ) :
    setResolvent (embedFstOp A) α = embedFstOp (setResolvent A α) := by
  rw [setResolvent_def, setResolvent_def, ← embedFstOp_opSmul, opAdd_id_embedFstOp,
    embedFstOp_opInv]

/-- `embedFstOp A` is at most single-valued iff `A` is at most single-valued. -/
theorem isAtMostSingleValued_embedFstOp_iff {H : Type*} [Zero H] {A : H → Set H} :
    IsAtMostSingleValued (embedFstOp A) ↔ IsAtMostSingleValued A := by
  simp only [isAtMostSingleValued_iff, Set.Subsingleton, mem_embedFstOp_iff]
  refine ⟨fun h x u hu v hv ↦ ?_, fun h p q₁ ⟨_, hq12, hq1⟩ q₂ ⟨_, hq22, hq2⟩ ↦
    (WithLp.ofLp_injective 2) (Prod.ext (h p.ofLp.1 hq1 hq2) (hq12.trans hq22.symm))⟩
  have hu0 : (WithLp.toLp 2 (x, (0 : H))).ofLp.2 = 0 ∧
      (WithLp.toLp 2 (u, (0 : H))).ofLp.2 = 0 ∧
      (WithLp.toLp 2 (u, (0 : H))).ofLp.1 ∈ A (WithLp.toLp 2 (x, (0 : H))).ofLp.1 := ⟨rfl, rfl, hu⟩
  have hv0 : (WithLp.toLp 2 (x, (0 : H))).ofLp.2 = 0 ∧
      (WithLp.toLp 2 (v, (0 : H))).ofLp.2 = 0 ∧
      (WithLp.toLp 2 (v, (0 : H))).ofLp.1 ∈ A (WithLp.toLp 2 (x, (0 : H))).ofLp.1 := ⟨rfl, rfl, hv⟩
  exact congrArg (fun q : WithLp 2 (H × H) ↦ q.ofLp.1) (h (WithLp.toLp 2 (x, 0)) hu0 hv0)

/-- The first-factor product embedding preserves the Scaled Relative Graph: `𝒢(ι(A)) = 𝒢(A)`. -/
@[simp] theorem srg_embedFstOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H → Set H) : srg (embedFstOp A) = srg A := by
  let emb : H →ₗᵢ[ℝ] WithLp 2 (H × H) :=
    { toFun := fun x ↦ WithLp.toLp 2 (x, 0)
      map_add' := fun _ _ ↦ (WithLp.ofLp_injective 2) (Prod.ext rfl (by simp))
      map_smul' := fun _ _ ↦ (WithLp.ofLp_injective 2) (Prod.ext rfl (by simp))
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        simp [WithLp.fst, WithLp.snd] }
  have hsrg_emb : ∀ u v x y : H, ∀ sgn : Bool,
      srgPoint (emb u) (emb v) (emb x) (emb y) sgn = srgPoint u v x y sgn := by
    intro u v x y sgn
    have hangle : zeroedAngle (emb u - emb v) (emb x - emb y) = zeroedAngle (u - v) (x - y) := by
      rw [← map_sub, ← map_sub]
      rcases eq_or_ne (u - v) 0 with huv | huv; · simp [huv]
      rcases eq_or_ne (x - y) 0 with hxy | hxy; · simp [hxy]
      rw [zeroedAngle_of_ne_zero (map_ne_zero_iff emb emb.injective |>.mpr huv)
          (map_ne_zero_iff emb emb.injective |>.mpr hxy),
        zeroedAngle_of_ne_zero huv hxy, emb.angle_map]
    rw [srgPoint_def, srgPoint_def, hangle, ← map_sub, ← map_sub, emb.norm_map, emb.norm_map]
  ext z; induction z using OnePoint.rec with
  | infty => rw [infty_mem_srg_iff, infty_mem_srg_iff, isAtMostSingleValued_embedFstOp_iff]
  | coe w =>
    simp only [coe_mem_srg_iff, mem_embedFstOp_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨p₁, p₂, q₁, q₂, sgn, ⟨hp12, hq12, hq1⟩, ⟨hp22, hq22, hq2⟩, hpne, rfl⟩
      have hp1 : p₁ = emb p₁.ofLp.1 := (WithLp.ofLp_injective 2) (Prod.ext rfl hp12)
      have hp2 : p₂ = emb p₂.ofLp.1 := (WithLp.ofLp_injective 2) (Prod.ext rfl hp22)
      have hq1' : q₁ = emb q₁.ofLp.1 := (WithLp.ofLp_injective 2) (Prod.ext rfl hq12)
      have hq2' : q₂ = emb q₂.ofLp.1 := (WithLp.ofLp_injective 2) (Prod.ext rfl hq22)
      refine ⟨p₁.ofLp.1, p₂.ofLp.1, q₁.ofLp.1, q₂.ofLp.1, sgn, hq1, hq2,
        fun h ↦ hpne (by rw [hp1, hp2, h]), ?_⟩
      conv_lhs => rw [hp1, hp2, hq1', hq2']
      exact hsrg_emb q₁.ofLp.1 q₂.ofLp.1 p₁.ofLp.1 p₂.ofLp.1 sgn
    · rintro ⟨x, y, u, v, sgn, hu, hv, hxy, rfl⟩
      exact ⟨emb x, emb y, emb u, emb v, sgn, ⟨rfl, rfl, hu⟩, ⟨rfl, rfl, hv⟩,
        emb.injective.ne hxy, (hsrg_emb u v x y sgn).symm⟩

end ProductEmbedding

/-! ### Concrete Operator SRG Witnesses -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]

/-- On any nontrivial real inner product space, the identity operator `ofFun id` has SRG `{1}`. -/
@[simp] theorem srg_ofFun_id : srg (ofFun (id : H → H)) = {((1 : ℂ) : OnePoint ℂ)} := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  ext z; induction z using OnePoint.rec with
  | infty =>
    simp only [infty_mem_srg_iff, Set.mem_singleton_iff, OnePoint.infty_ne_coe, iff_false, not_not]
    exact isAtMostSingleValued_ofFun _
  | coe w =>
    simp only [coe_mem_srg_iff, mem_ofFun_iff, id_eq, Set.mem_singleton_iff, OnePoint.coe_eq_coe]
    refine ⟨fun ⟨_, _, u, v', _, rfl, rfl, hxy, hw⟩ ↦ ?_, fun hw ↦ ?_⟩
    · have hnx : ‖u - v'‖ ≠ 0 := (norm_sub_pos_iff.mpr hxy).ne'
      simpa [srgPoint_def, div_self hnx] using hw
    · subst hw; have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      exact ⟨v, 0, v, 0, true, rfl, rfl, hv, by simp [srgPoint_def, div_self hnv]⟩

/-- On any nontrivial real inner product space, the zero operator `ofFun 0` has SRG `{0}`. -/
@[simp] theorem srg_ofFun_zero : srg (ofFun (0 : H → H)) = {((0 : ℂ) : OnePoint ℂ)} := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  ext z; induction z using OnePoint.rec with
  | infty =>
    simp only [infty_mem_srg_iff, Set.mem_singleton_iff, OnePoint.infty_ne_coe, iff_false, not_not]
    exact isAtMostSingleValued_ofFun _
  | coe w =>
    simp only [coe_mem_srg_iff, mem_ofFun_iff, Pi.zero_apply, Set.mem_singleton_iff,
      OnePoint.coe_eq_coe]
    exact ⟨fun ⟨_, _, _, _, _, rfl, rfl, _, hw⟩ ↦ by simpa using hw,
      fun hw ↦ ⟨v, 0, 0, 0, true, rfl, rfl, hv, by simp [hw]⟩⟩

/-- On any nontrivial real inner product space, `opInv (ofFun 0)` has SRG `{∞}`. -/
@[simp] theorem srg_opInv_ofFun_zero : srg (opInv (ofFun (0 : H → H))) = {OnePoint.infty} := by
  rw [srg_opInv, srg_ofFun_zero]; ext z; simp [OnePoint.mem_invSet_iff]

end Witnesses

end MonotoneOperator
