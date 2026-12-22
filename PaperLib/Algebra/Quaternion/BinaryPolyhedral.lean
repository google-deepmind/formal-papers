module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.RepresentationTheory.SU2.BinaryDihedral

import Mathlib.NumberTheory.Real.Irrational

/-!
# Finite Binary Polyhedral Subgroups of Unit Quaternions

Constructs the four classical families of non-cyclic finite subgroups of `unitary ℍ[ℝ]` (identified
with `SU(2)` via `Quaternion.unitaryEquivSpecialUnitaryGroup`): binary dihedral `D*_{4n}`
(`binaryDihedralUnitarySubgroup n`, order `4n`), binary tetrahedral `T*`
(`binaryTetrahedralSubgroup`, 24 Hurwitz units `hurwitzUnitsFinset`), binary octahedral `O*`
(`binaryOctahedralSubgroup`, order `48`, index-2 extension of `T*`), and binary icosahedral `I*`
(`binaryIcosahedralSubgroup`, order `120`, coset product `T* · ⟨g⟩`), with central `-1` membership,
canonical quotient characters, `cos (2π/5) = (√5 - 1)/4`, and exact real-part summation formulas.

## Main declarations

* `Quaternion.unitI`, `Quaternion.unitJ`, `Quaternion.unitK`, `Quaternion.cos_two_pi_div_five`.
* `Quaternion.binaryDihedralUnitarySubgroup`, `Quaternion.binaryDihedralUnitaryRotation`,
  `Quaternion.binaryDihedralUnitaryEquiv`, `Quaternion.natCard_binaryDihedralUnitarySubgroup`,
  `Quaternion.neg_one_mem_binaryDihedralUnitarySubgroup`, `Quaternion.binaryDihedralIndexTwoHom`,
  `Quaternion.sum_binaryDihedralUnitarySubgroup_indexTwo_re`,
  `Quaternion.sum_binaryDihedralUnitarySubgroup_re`,
  `Quaternion.sum_binaryDihedralUnitarySubgroup_re_split`.
* `Quaternion.hurwitzUnitsFinset`, `Quaternion.card_hurwitzUnitsFinset`,
  `Quaternion.binaryTetrahedralSubgroup`, `Quaternion.natCard_binaryTetrahedralSubgroup`,
  `Quaternion.neg_one_mem_binaryTetrahedralSubgroup`,
  `Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup`,
  `Quaternion.binaryTetrahedralCubicHom`, `Quaternion.binaryTetrahedralCubicHom_surjective`,
  `Quaternion.ker_binaryTetrahedralCubicHom`, `Quaternion.map_ker_binaryTetrahedralCubicHom`,
  `Quaternion.sum_binaryTetrahedralSubgroup_cubic_re`,
  `Quaternion.sum_binaryTetrahedralSubgroup_re`, `Quaternion.sum_hurwitzUnitsFinset_re`,
  `Quaternion.sum_binaryTetrahedralSubgroup_re_cos`.
* `Quaternion.octahedralGen`, `Quaternion.binaryOctahedralSubgroup`,
  `Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup`,
  `Quaternion.binaryOctahedralEquiv`, `Quaternion.natCard_binaryOctahedralSubgroup`,
  `Quaternion.neg_one_mem_binaryOctahedralSubgroup`, `Quaternion.binaryOctahedralSignHom`,
  `Quaternion.binaryOctahedralSignHom_surjective`, `Quaternion.ker_binaryOctahedralSignHom`,
  `Quaternion.map_ker_binaryOctahedralSignHom`, `Quaternion.sum_binaryOctahedralSubgroup_sign_re`,
  `Quaternion.sum_binaryOctahedralSubgroup_re`, `Quaternion.sum_binaryOctahedralSubgroup_re_cos`.
* `Quaternion.icosahedralGen`, `Quaternion.icosahedralGen_pow_five`,
  `Quaternion.binaryIcosahedralSubgroup`,
  `Quaternion.binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup`,
  `Quaternion.binaryIcosahedralEquiv`, `Quaternion.natCard_binaryIcosahedralSubgroup`,
  `Quaternion.neg_one_mem_binaryIcosahedralSubgroup`,
  `Quaternion.sum_binaryIcosahedralSubgroup_re`, `Quaternion.sum_binaryIcosahedralSubgroup_re_cos`.
-/

public section
open scoped Real Quaternion
namespace Quaternion

/-- The imaginary unit `i` in `unitary ℍ[ℝ]`. -/
def unitI : unitary ℍ[ℝ] :=
  ⟨⟨0, 1, 0, 0⟩, (mem_unitary_iff_normSq_eq_one _).mpr (by simp [normSq_def'])⟩

/-- The imaginary unit `j` in `unitary ℍ[ℝ]`. -/
def unitJ : unitary ℍ[ℝ] :=
  ⟨⟨0, 0, 1, 0⟩, (mem_unitary_iff_normSq_eq_one _).mpr (by simp [normSq_def'])⟩

/-- The imaginary unit `k` in `unitary ℍ[ℝ]`. -/
def unitK : unitary ℍ[ℝ] :=
  ⟨⟨0, 0, 0, 1⟩, (mem_unitary_iff_normSq_eq_one _).mpr (by simp [normSq_def'])⟩

@[simp] theorem coe_unitI : (unitI : ℍ[ℝ]) = ⟨0, 1, 0, 0⟩ := (rfl)

@[simp] theorem coe_unitJ : (unitJ : ℍ[ℝ]) = ⟨0, 0, 1, 0⟩ := (rfl)

@[simp] theorem coe_unitK : (unitK : ℍ[ℝ]) = ⟨0, 0, 0, 1⟩ := (rfl)

/-- Exact value `cos (2π / 5) = (√5 - 1) / 4`. -/
theorem cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

private lemma sum_fin_of_equiv {m : ℕ} {M : Type*} [AddCommMonoid M] (p : Fin m → Fin m)
    (hp : ∀ i : Fin m, p (p i) = i) (h : Fin m → M) :
    ∑ i : Fin m, h i = ∑ j : Fin m, h (p j) :=
  Finset.sum_bij (fun i _ ↦ p i) (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ _ i₂ _ heq ↦ by simpa [hp] using congrArg p heq)
    (fun j _ ↦ ⟨p j, Finset.mem_univ _, hp j⟩) (fun i _ ↦ by rw [hp i])

private lemma sum_fin24_expand {M : Type*} [AddCommMonoid M] (g : Fin 24 → M) :
    ∑ i : Fin 24, g i =
      ((g 0 + g 1 + g 2) + (g 3 + g 4 + g 5)) + ((g 6 + g 7 + g 8) + (g 9 + g 10 + g 11)) +
      (((g 12 + g 13 + g 14) + (g 15 + g 16 + g 17)) +
        ((g 18 + g 19 + g 20) + (g 21 + g 22 + g 23))) := by
  rw [show (Finset.univ : Finset (Fin 24)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23} by
    decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ac_rfl

/-! ### Section 1: Binary Dihedral Subgroups `D*_{4n}` -/

/-- The rotation generator `cos (π / n) + sin (π / n) i` of `binaryDihedralUnitarySubgroup n`. -/
noncomputable def binaryDihedralUnitaryRotation (n : ℕ) : unitary ℍ[ℝ] :=
  ⟨⟨Real.cos (Real.pi / n), Real.sin (Real.pi / n), 0, 0⟩, (mem_unitary_iff_normSq_eq_one _).mpr
    (by simp only [normSq_def']; linarith [Real.cos_sq_add_sin_sq (Real.pi / n)])⟩

@[simp] theorem coe_binaryDihedralUnitaryRotation (n : ℕ) :
    (binaryDihedralUnitaryRotation n : ℍ[ℝ]) =
      ⟨Real.cos (Real.pi / n), Real.sin (Real.pi / n), 0, 0⟩ := (rfl)

section BinaryDihedral
variable (n : ℕ) [NeZero n]

/-- **Binary dihedral subgroup `D*_{4n}` of `unitary ℍ[ℝ]`** (order `4n`), pulled back from
`TauCeti.SU2.binaryDihedralSubgroup n`. -/
noncomputable def binaryDihedralUnitarySubgroup : Subgroup (unitary ℍ[ℝ]) :=
  (TauCeti.SU2.binaryDihedralSubgroup n).comap unitaryEquivSpecialUnitaryGroup.toMonoidHom

theorem binaryDihedralUnitarySubgroup_def :
    binaryDihedralUnitarySubgroup n =
      (TauCeti.SU2.binaryDihedralSubgroup n).comap unitaryEquivSpecialUnitaryGroup.toMonoidHom :=
  (rfl)

theorem mem_binaryDihedralUnitarySubgroup_iff {q : unitary ℍ[ℝ]} :
    q ∈ binaryDihedralUnitarySubgroup n ↔
      unitaryEquivSpecialUnitaryGroup q ∈ TauCeti.SU2.binaryDihedralSubgroup n := Iff.rfl

@[simp] theorem unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitaryRotation :
    unitaryEquivSpecialUnitaryGroup (binaryDihedralUnitaryRotation n) =
      TauCeti.SU2.binaryDihedralRotation n := by
  ext i j; rw [coe_unitaryEquivSpecialUnitaryGroup_apply, coe_binaryDihedralUnitaryRotation,
    ← TauCeti.SU2.coe_binaryDihedralRotation_eq_toComplexMatrix]

@[simp] theorem unitaryEquivSpecialUnitaryGroup_unitJ :
    unitaryEquivSpecialUnitaryGroup unitJ = TauCeti.SU2.weylElement⁻¹ := by
  ext i j; rw [coe_unitaryEquivSpecialUnitaryGroup_apply, coe_unitJ,
    ← TauCeti.SU2.coe_weylElement_inv_eq_toComplexMatrix]

@[simp] theorem binaryDihedralUnitaryRotation_mem :
    binaryDihedralUnitaryRotation n ∈ binaryDihedralUnitarySubgroup n := by
  rw [mem_binaryDihedralUnitarySubgroup_iff,
    unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitaryRotation]
  exact TauCeti.SU2.binaryDihedralRotation_mem_binaryDihedralSubgroup n

@[simp] theorem unitJ_mem_binaryDihedralUnitarySubgroup :
    unitJ ∈ binaryDihedralUnitarySubgroup n := by
  rw [mem_binaryDihedralUnitarySubgroup_iff, unitaryEquivSpecialUnitaryGroup_unitJ]
  exact inv_mem (TauCeti.SU2.weylElement_mem_binaryDihedralSubgroup n)

/-- **The binary dihedral subgroup is generated by `binaryDihedralUnitaryRotation n` and `unitJ`.**
-/
theorem binaryDihedralUnitarySubgroup_eq_closure :
    binaryDihedralUnitarySubgroup n =
      Subgroup.closure {binaryDihedralUnitaryRotation n, unitJ} := by
  refine le_antisymm (fun q hq ↦ ?_) (by
    rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨binaryDihedralUnitaryRotation_mem n, unitJ_mem_binaryDihedralUnitarySubgroup n⟩)
  have hq' : unitaryEquivSpecialUnitaryGroup q ∈ Subgroup.map
      unitaryEquivSpecialUnitaryGroup.toMonoidHom
      (Subgroup.closure {binaryDihedralUnitaryRotation n, unitJ}) := by
    rw [MonoidHom.map_closure, Set.image_pair]
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitaryRotation,
      unitaryEquivSpecialUnitaryGroup_unitJ, ← TauCeti.SU2.binaryDihedralSubgroup_eq_closure n]
    exact hq
  rcases hq' with ⟨r, hr, hrq⟩; exact (unitaryEquivSpecialUnitaryGroup.injective hrq) ▸ hr

/-- Canonical group isomorphism `QuaternionGroup n ≃* binaryDihedralUnitarySubgroup n`. -/
noncomputable def binaryDihedralUnitaryEquiv :
    QuaternionGroup n ≃* binaryDihedralUnitarySubgroup n :=
  (TauCeti.SU2.binaryDihedralEquiv n).trans
    { toFun := fun g ↦ ⟨unitaryEquivSpecialUnitaryGroup.symm g.val, by
        rw [mem_binaryDihedralUnitarySubgroup_iff, MulEquiv.apply_symm_apply]; exact g.property⟩
      invFun := fun q ↦ ⟨unitaryEquivSpecialUnitaryGroup q.val, q.property⟩
      left_inv := fun _ ↦ Subtype.ext (MulEquiv.apply_symm_apply _ _)
      right_inv := fun _ ↦ Subtype.ext (MulEquiv.symm_apply_apply _ _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }

@[simp] theorem coe_binaryDihedralUnitaryEquiv_apply (g : QuaternionGroup n) :
    unitaryEquivSpecialUnitaryGroup (binaryDihedralUnitaryEquiv n g : unitary ℍ[ℝ]) =
      TauCeti.SU2.binaryDihedralHom n g := by
  change unitaryEquivSpecialUnitaryGroup
      (unitaryEquivSpecialUnitaryGroup.symm (TauCeti.SU2.binaryDihedralEquiv n g : TauCeti.SU2)) = _
  rw [MulEquiv.apply_symm_apply, TauCeti.SU2.coe_binaryDihedralEquiv]

/-- Canonical `Fintype` instance on `binaryDihedralUnitarySubgroup n`. -/
noncomputable instance instFintypeBinaryDihedralUnitarySubgroup :
    Fintype (binaryDihedralUnitarySubgroup n) :=
  Fintype.ofEquiv (QuaternionGroup n) (binaryDihedralUnitaryEquiv n).toEquiv

/-- `Fintype.card` of `binaryDihedralUnitarySubgroup n` equals `4 * n`. -/
@[simp] theorem fintypeCard_binaryDihedralUnitarySubgroup :
    Fintype.card (binaryDihedralUnitarySubgroup n) = 4 * n := by
  rw [Fintype.card_congr (binaryDihedralUnitaryEquiv n).toEquiv.symm, QuaternionGroup.card]

/-- **Order of the binary dihedral subgroup**: `|D*_{4n}| = 4n`. -/
theorem natCard_binaryDihedralUnitarySubgroup :
    Nat.card (binaryDihedralUnitarySubgroup n) = 4 * n := by
  rw [Nat.card_eq_fintype_card, fintypeCard_binaryDihedralUnitarySubgroup]

/-- The central element `-1` belongs to `binaryDihedralUnitarySubgroup n`. -/
@[simp] theorem neg_one_mem_binaryDihedralUnitarySubgroup :
    (-1 : unitary ℍ[ℝ]) ∈ binaryDihedralUnitarySubgroup n :=
  (show unitJ ^ 2 = (-1 : unitary ℍ[ℝ]) by ext <;> simp [sq, Unitary.coe_neg]) ▸
    pow_mem (unitJ_mem_binaryDihedralUnitarySubgroup n) 2

/-- **Index-2 character on `binaryDihedralUnitarySubgroup n`**, sending `a i ↦ 0`, `xa i ↦ 1`. -/
noncomputable def binaryDihedralIndexTwoHom :
    binaryDihedralUnitarySubgroup n →* Multiplicative (ZMod 2) :=
  ({ toFun := fun | .a _ => Multiplicative.ofAdd 0 | .xa _ => Multiplicative.ofAdd 1
     map_one' := by rw [QuaternionGroup.one_def]; rfl
     map_mul' := fun g h ↦ by
       cases g <;> cases h <;> simp only [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_xa,
         QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa, ← ofAdd_add, add_zero, zero_add]
       congr 1 } : QuaternionGroup n →* Multiplicative (ZMod 2)).comp
    (binaryDihedralUnitaryEquiv n).symm.toMonoidHom

@[simp] theorem binaryDihedralIndexTwoHom_apply_a (i : ZMod (2 * n)) :
    binaryDihedralIndexTwoHom n (binaryDihedralUnitaryEquiv n (.a i)) = Multiplicative.ofAdd 0 := by
  simp [binaryDihedralIndexTwoHom]

@[simp] theorem binaryDihedralIndexTwoHom_apply_xa (i : ZMod (2 * n)) :
    binaryDihedralIndexTwoHom n (binaryDihedralUnitaryEquiv n (.xa i)) =
      Multiplicative.ofAdd 1 := by simp [binaryDihedralIndexTwoHom]

/-- `binaryDihedralIndexTwoHom n` is surjective onto `Multiplicative (ZMod 2)`. -/
theorem binaryDihedralIndexTwoHom_surjective :
    Function.Surjective (binaryDihedralIndexTwoHom n) := fun y ↦ by
  rcases Multiplicative.ofAdd.surjective y with ⟨z, rfl⟩; fin_cases z
  · exact ⟨binaryDihedralUnitaryEquiv n (.a 0), binaryDihedralIndexTwoHom_apply_a n 0⟩
  · exact ⟨binaryDihedralUnitaryEquiv n (.xa 0), binaryDihedralIndexTwoHom_apply_xa n 0⟩

@[simp] theorem binaryDihedralIndexTwoHom_rotation :
    binaryDihedralIndexTwoHom n
        ⟨binaryDihedralUnitaryRotation n, binaryDihedralUnitaryRotation_mem n⟩ =
      Multiplicative.ofAdd 0 := by
  rw [show (⟨binaryDihedralUnitaryRotation n, binaryDihedralUnitaryRotation_mem n⟩ :
      binaryDihedralUnitarySubgroup n) = binaryDihedralUnitaryEquiv n (.a 1) from
    Subtype.ext (unitaryEquivSpecialUnitaryGroup.injective (by
      rw [coe_binaryDihedralUnitaryEquiv_apply,
        unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitaryRotation,
        TauCeti.SU2.binaryDihedralRotation_def, TauCeti.SU2.binaryDihedralHom_a])),
    binaryDihedralIndexTwoHom_apply_a]

@[simp] theorem binaryDihedralIndexTwoHom_unitJ :
    binaryDihedralIndexTwoHom n ⟨unitJ, unitJ_mem_binaryDihedralUnitarySubgroup n⟩ =
      Multiplicative.ofAdd 1 := by
  rw [show (⟨unitJ, unitJ_mem_binaryDihedralUnitarySubgroup n⟩ :
      binaryDihedralUnitarySubgroup n) = binaryDihedralUnitaryEquiv n (.xa 0) from
    Subtype.ext (unitaryEquivSpecialUnitaryGroup.injective (by
      rw [coe_binaryDihedralUnitaryEquiv_apply, unitaryEquivSpecialUnitaryGroup_unitJ,
        TauCeti.SU2.binaryDihedralHom_xa, AddChar.map_zero_eq_one, map_one, mul_one])),
    binaryDihedralIndexTwoHom_apply_xa]

/-- **Fiber-resolved summation over `binaryDihedralUnitarySubgroup n`**. -/
theorem sum_binaryDihedralUnitarySubgroup_indexTwo_re {M : Type*} [AddCommMonoid M]
    (f : Multiplicative (ZMod 2) → ℝ → M) :
    ∑ g : binaryDihedralUnitarySubgroup n,
        f (binaryDihedralIndexTwoHom n g) ((g.val : ℍ[ℝ]).re) =
      (2 * n) • f (Multiplicative.ofAdd 1) 0 +
        ∑ k ∈ Finset.range (2 * n),
          f (Multiplicative.ofAdd 0) (Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) := by
  let qEquiv : ZMod (2 * n) ⊕ ZMod (2 * n) ≃ QuaternionGroup n :=
    { toFun := fun | .inl i => .a i | .inr i => .xa i
      invFun := fun | .a i => .inl i | .xa i => .inr i
      left_inv := fun x ↦ by cases x <;> rfl, right_inv := fun x ↦ by cases x <;> rfl }
  let e := qEquiv.trans (binaryDihedralUnitaryEquiv n).toEquiv
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, add_comm]; congr 1
  · simp_rw [show ∀ i : ZMod (2 * n),
        f (binaryDihedralIndexTwoHom n (e (.inr i))) ((e (.inr i) : unitary ℍ[ℝ]) : ℍ[ℝ]).re =
          f (Multiplicative.ofAdd 1) 0 from fun i ↦ by
      change f (binaryDihedralIndexTwoHom n (binaryDihedralUnitaryEquiv n (.xa i)))
          ((binaryDihedralUnitaryEquiv n (.xa i) : unitary ℍ[ℝ]) : ℍ[ℝ]).re = _
      have htr := congrArg Matrix.trace (show toComplexMatrix
          ((binaryDihedralUnitaryEquiv n (.xa i) : unitary ℍ[ℝ]) : ℍ[ℝ]) =
          (TauCeti.SU2.binaryDihedralHom n (.xa i) : Matrix (Fin 2) (Fin 2) ℂ) by
        rw [← coe_unitaryEquivSpecialUnitaryGroup_apply, coe_binaryDihedralUnitaryEquiv_apply])
      rw [trace_toComplexMatrix, TauCeti.SU2.binaryDihedralHom_xa, Submonoid.coe_mul,
        TauCeti.SU2.coe_weylElement_inv, TauCeti.SU2.coe_torusHom,
        show (!![(0 : ℂ), 1; -1, 0] * TauCeti.SU2.torusMatrix (ZMod.toCircle i)).trace = 0 by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
            TauCeti.SU2.torusMatrix_apply_zero_one, TauCeti.SU2.torusMatrix_apply_one_zero]] at htr
      have hre := congrArg Complex.re htr; rw [Complex.ofReal_re, Complex.zero_re] at hre
      rw [binaryDihedralIndexTwoHom_apply_xa, show ((binaryDihedralUnitaryEquiv n (.xa i) :
        unitary ℍ[ℝ]) : ℍ[ℝ]).re = 0 by linarith]]; simp [ZMod.card]
  · simp_rw [show ∀ i : ZMod (2 * n),
        f (binaryDihedralIndexTwoHom n (e (.inl i))) ((e (.inl i) : unitary ℍ[ℝ]) : ℍ[ℝ]).re =
          f (Multiplicative.ofAdd 0) (Real.cos (Real.pi * (i.val : ℝ) / (n : ℝ))) from fun i ↦ by
      change f (binaryDihedralIndexTwoHom n (binaryDihedralUnitaryEquiv n (.a i)))
          ((binaryDihedralUnitaryEquiv n (.a i) : unitary ℍ[ℝ]) : ℍ[ℝ]).re = _
      have htr := congrArg Matrix.trace (show toComplexMatrix
          ((binaryDihedralUnitaryEquiv n (.a i) : unitary ℍ[ℝ]) : ℍ[ℝ]) =
          (TauCeti.SU2.binaryDihedralHom n (.a i) : Matrix (Fin 2) (Fin 2) ℂ) by
        rw [← coe_unitaryEquivSpecialUnitaryGroup_apply, coe_binaryDihedralUnitaryEquiv_apply])
      rw [trace_toComplexMatrix, TauCeti.SU2.binaryDihedralHom_a, TauCeti.SU2.coe_torusHom] at htr
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two,
        TauCeti.SU2.torusMatrix_apply_zero_zero, TauCeti.SU2.torusMatrix_apply_one_one] at htr
      have hcirc : (ZMod.toCircle i : ℂ) =
          Complex.exp (((Real.pi * (i.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
        have hval := ZMod.toCircle_natCast (N := 2 * n) i.val
        rw [ZMod.natCast_zmod_val] at hval; rw [hval]; congr 1
        have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n); push_cast; field_simp
      have hre := congrArg Complex.re htr
      rw [Complex.ofReal_re, Complex.add_re, hcirc, ← Complex.exp_neg,
        show -(((Real.pi * (i.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
          ((-(Real.pi * (i.val : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg] at hre
      rw [binaryDihedralIndexTwoHom_apply_a, show ((binaryDihedralUnitaryEquiv n (.a i) :
        unitary ℍ[ℝ]) : ℍ[ℝ]).re = Real.cos (Real.pi * (i.val : ℝ) / (n : ℝ)) by linarith]]
    have : NeZero (2 * n) := NeZero.mul
    exact Finset.sum_bij (fun (i : ZMod (2 * n)) _ ↦ i.val)
      (fun i _ ↦ Finset.mem_range.mpr (ZMod.val_lt i))
      (fun _ _ _ _ h ↦ ZMod.val_injective (2 * n) h)
      (fun k hk ↦ ⟨(k : ZMod (2 * n)), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩) (fun _ _ ↦ rfl)

/-- **Real-part summation over `binaryDihedralUnitarySubgroup n`**. -/
theorem sum_binaryDihedralUnitarySubgroup_re {M : Type*} [AddCommMonoid M] (f : ℝ → M) :
    ∑ g : binaryDihedralUnitarySubgroup n, f ((g.val : ℍ[ℝ]).re) =
      (2 * n) • f 0 + ∑ k ∈ Finset.range (2 * n), f (Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) :=
  sum_binaryDihedralUnitarySubgroup_indexTwo_re n (fun _ r ↦ f r)

/-- **Split real-part summation over `binaryDihedralUnitarySubgroup n`**, separating `±1`, the `2n`
pure elements, and the paired rotations `1 ≤ k ≤ n - 1`. -/
theorem sum_binaryDihedralUnitarySubgroup_re_split {M : Type*} [AddCommMonoid M] (f : ℝ → M) :
    ∑ g : binaryDihedralUnitarySubgroup n, f ((g.val : ℍ[ℝ]).re) =
      f 1 + f (-1) + (2 * n) • f 0 +
        2 • ∑ k ∈ Finset.Ioo 0 n, f (Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [sum_binaryDihedralUnitarySubgroup_re, show 2 * n = n + n by omega, Finset.sum_range_add,
    show Finset.range n = insert 0 (Finset.Ioo 0 n) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hsym : ∑ k ∈ Finset.Ioo 0 n, f (Real.cos (Real.pi * ((n + k : ℕ) : ℝ) / (n : ℝ))) =
      ∑ k ∈ Finset.Ioo 0 n, f (Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) :=
    Finset.sum_bij (fun k _ ↦ n - k) (fun k hk ↦ by simp only [Finset.mem_Ioo] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Ioo] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨n - j, by simp only [Finset.mem_Ioo] at hj ⊢; omega,
        by simp only [Finset.mem_Ioo] at hj; omega⟩)
      (fun k hk ↦ by
        congr 1; rw [show Real.pi * ((n + k : ℕ) : ℝ) / (n : ℝ) =
            2 * Real.pi - Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ) by
          rw [Nat.cast_add, Nat.cast_sub (le_of_lt (Finset.mem_Ioo.mp hk).2)]
          field_simp [hn_real]; ring, Real.cos_two_pi_sub])
  rw [show Real.cos (Real.pi * ((0 : ℕ) : ℝ) / (n : ℝ)) = 1 by simp,
    show Real.cos (Real.pi * ((n + 0 : ℕ) : ℝ) / (n : ℝ)) = -1 by
      simp [mul_div_cancel_right₀ _ hn_real], hsym, two_nsmul]; ac_rfl

end BinaryDihedral

/-! ### Section 2: Binary Tetrahedral Subgroup `T*` (Order 24, Hurwitz Units) -/

private def hurwitzCodeArr : Array (ℤ × ℤ × ℤ × ℤ) :=
  #[(2, 0, 0, 0), (-2, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0), (0, 0, 2, 0), (0, 0, -2, 0),
    (0, 0, 0, 2), (0, 0, 0, -2), (1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1),
    (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1), (1, -1, -1, -1), (-1, 1, 1, 1), (-1, 1, 1, -1),
    (-1, 1, -1, 1), (-1, 1, -1, -1), (-1, -1, 1, 1), (-1, -1, 1, -1), (-1, -1, -1, 1),
    (-1, -1, -1, -1)]

private def hurwitzCodes (i : Fin 24) : ℤ × ℤ × ℤ × ℤ := hurwitzCodeArr.getD i.val (0, 0, 0, 0)

private noncomputable def codeToQuat (x : ℤ × ℤ × ℤ × ℤ) : ℍ[ℝ] :=
  ⟨(x.1 : ℝ) / 2, (x.2.1 : ℝ) / 2, (x.2.2.1 : ℝ) / 2, (x.2.2.2 : ℝ) / 2⟩

private lemma hurwitzCodes_props :
    Function.Injective hurwitzCodes ∧
    (∀ i : Fin 24, let c := hurwitzCodes i
      c.1 * c.1 + c.2.1 * c.2.1 + c.2.2.1 * c.2.2.1 + c.2.2.2 * c.2.2.2 = 4) ∧
    (∀ i : Fin 24, ∃ j : Fin 24,
      hurwitzCodes j = (let c := hurwitzCodes i; (c.1, -c.2.1, -c.2.2.1, -c.2.2.2))) ∧
    (∀ i j : Fin 24, ∃ k : Fin 24,
      let a := hurwitzCodes i; let b := hurwitzCodes j; let c := hurwitzCodes k
      2 * c.1 = a.1 * b.1 - a.2.1 * b.2.1 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.2.2 ∧
      2 * c.2.1 = a.1 * b.2.1 + a.2.1 * b.1 + a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1 ∧
      2 * c.2.2.1 = a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1 ∧
      2 * c.2.2.2 = a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1) := by decide

private noncomputable def hurwitzUnitOfFin (i : Fin 24) : unitary ℍ[ℝ] :=
  ⟨codeToQuat (hurwitzCodes i), (mem_unitary_iff_normSq_eq_one _).mpr (by
    rw [normSq_def']; have h4 : ((hurwitzCodes i).1 : ℝ) * (hurwitzCodes i).1 +
      ((hurwitzCodes i).2.1 : ℝ) * (hurwitzCodes i).2.1 +
      ((hurwitzCodes i).2.2.1 : ℝ) * (hurwitzCodes i).2.2.1 +
      ((hurwitzCodes i).2.2.2 : ℝ) * (hurwitzCodes i).2.2.2 = 4 := by
      exact_mod_cast hurwitzCodes_props.2.1 i
    dsimp only [codeToQuat]; linarith)⟩

private lemma hurwitzUnitOfFin_injective : Function.Injective hurwitzUnitOfFin := fun i j h ↦ by
  have hq := congrArg Subtype.val h
  have hc : ∀ u v : ℤ, (u : ℝ) / 2 = (v : ℝ) / 2 → u = v := fun u v huv ↦ by
    exact_mod_cast (show (u : ℝ) = v by linarith)
  exact hurwitzCodes_props.1 (Prod.ext (hc _ _ (congrArg QuaternionAlgebra.re hq))
    (Prod.ext (hc _ _ (congrArg QuaternionAlgebra.imI hq))
      (Prod.ext (hc _ _ (congrArg QuaternionAlgebra.imJ hq))
        (hc _ _ (congrArg QuaternionAlgebra.imK hq)))))

private lemma hurwitzUnitOfFin_mul_idx (i j k : Fin 24)
    (h : let a := hurwitzCodes i; let b := hurwitzCodes j; let c := hurwitzCodes k
      2 * c.1 = a.1 * b.1 - a.2.1 * b.2.1 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.2.2 ∧
      2 * c.2.1 = a.1 * b.2.1 + a.2.1 * b.1 + a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1 ∧
      2 * c.2.2.1 = a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1 ∧
      2 * c.2.2.2 = a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1) :
    hurwitzUnitOfFin i * hurwitzUnitOfFin j = hurwitzUnitOfFin k := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have h0R : 2 * ((hurwitzCodes k).1 : ℝ) = (hurwitzCodes i).1 * (hurwitzCodes j).1 -
      (hurwitzCodes i).2.1 * (hurwitzCodes j).2.1 -
      (hurwitzCodes i).2.2.1 * (hurwitzCodes j).2.2.1 -
      (hurwitzCodes i).2.2.2 * (hurwitzCodes j).2.2.2 := by exact_mod_cast h0
  have h1R : 2 * ((hurwitzCodes k).2.1 : ℝ) = (hurwitzCodes i).1 * (hurwitzCodes j).2.1 +
      (hurwitzCodes i).2.1 * (hurwitzCodes j).1 +
      (hurwitzCodes i).2.2.1 * (hurwitzCodes j).2.2.2 -
      (hurwitzCodes i).2.2.2 * (hurwitzCodes j).2.2.1 := by exact_mod_cast h1
  have h2R : 2 * ((hurwitzCodes k).2.2.1 : ℝ) = (hurwitzCodes i).1 * (hurwitzCodes j).2.2.1 -
      (hurwitzCodes i).2.1 * (hurwitzCodes j).2.2.2 +
      (hurwitzCodes i).2.2.1 * (hurwitzCodes j).1 +
      (hurwitzCodes i).2.2.2 * (hurwitzCodes j).2.1 := by exact_mod_cast h2
  have h3R : 2 * ((hurwitzCodes k).2.2.2 : ℝ) = (hurwitzCodes i).1 * (hurwitzCodes j).2.2.2 +
      (hurwitzCodes i).2.1 * (hurwitzCodes j).2.2.1 -
      (hurwitzCodes i).2.2.1 * (hurwitzCodes j).2.1 +
      (hurwitzCodes i).2.2.2 * (hurwitzCodes j).1 := by exact_mod_cast h3
  apply Subtype.ext; rw [Submonoid.coe_mul]
  ext <;> simp only [hurwitzUnitOfFin, codeToQuat, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> linarith

/-- **The 24 Hurwitz unit quaternions** `{±1, ±i, ±j, ±k, (±1 ± i ± j ± k) / 2}`. -/
noncomputable def hurwitzUnitsFinset : Finset (unitary ℍ[ℝ]) :=
  Finset.univ.map ⟨hurwitzUnitOfFin, hurwitzUnitOfFin_injective⟩

/-- There are exactly 24 Hurwitz unit quaternions. -/
@[simp] theorem card_hurwitzUnitsFinset : hurwitzUnitsFinset.card = 24 := by
  simp [hurwitzUnitsFinset]

private lemma mem_hurwitzUnitsFinset_iff {q : unitary ℍ[ℝ]} :
    q ∈ hurwitzUnitsFinset ↔ ∃ i : Fin 24, hurwitzUnitOfFin i = q := by simp [hurwitzUnitsFinset]

/-- **The binary tetrahedral subgroup `T*` of `unitary ℍ[ℝ]`** (order 24). -/
noncomputable def binaryTetrahedralSubgroup : Subgroup (unitary ℍ[ℝ]) where
  carrier := (hurwitzUnitsFinset : Set (unitary ℍ[ℝ]))
  one_mem' := mem_hurwitzUnitsFinset_iff.mpr
    ⟨0, by ext <;> simp [hurwitzUnitOfFin, hurwitzCodes, hurwitzCodeArr, codeToQuat]⟩
  mul_mem' {p q} hp hq := by
    obtain ⟨i, rfl⟩ := mem_hurwitzUnitsFinset_iff.mp hp
    obtain ⟨j, rfl⟩ := mem_hurwitzUnitsFinset_iff.mp hq
    obtain ⟨k, hk⟩ := hurwitzCodes_props.2.2.2 i j
    exact mem_hurwitzUnitsFinset_iff.mpr ⟨k, (hurwitzUnitOfFin_mul_idx i j k hk).symm⟩
  inv_mem' {q} hq := by
    obtain ⟨i, rfl⟩ := mem_hurwitzUnitsFinset_iff.mp hq
    obtain ⟨j, hj⟩ := hurwitzCodes_props.2.2.1 i
    refine mem_hurwitzUnitsFinset_iff.mpr ⟨j, Subtype.ext ?_⟩
    rw [← Unitary.star_eq_inv, Unitary.coe_star]
    change codeToQuat (hurwitzCodes j) = star (codeToQuat (hurwitzCodes i))
    rw [hj]; ext <;> simp [codeToQuat, neg_div]

theorem mem_binaryTetrahedralSubgroup_iff {q : unitary ℍ[ℝ]} :
    q ∈ binaryTetrahedralSubgroup ↔ q ∈ hurwitzUnitsFinset := Iff.rfl

/-- Canonical `Fintype` instance on `binaryTetrahedralSubgroup`. -/
noncomputable instance instFintypeBinaryTetrahedralSubgroup : Fintype binaryTetrahedralSubgroup :=
  Fintype.ofEquiv {q : unitary ℍ[ℝ] // q ∈ hurwitzUnitsFinset}
    (Equiv.subtypeEquivRight fun _ ↦ mem_binaryTetrahedralSubgroup_iff.symm)

private noncomputable def fin24EquivBinaryTetrahedral : Fin 24 ≃ binaryTetrahedralSubgroup :=
  Equiv.ofBijective (fun i ↦ ⟨hurwitzUnitOfFin i, mem_hurwitzUnitsFinset_iff.mpr ⟨i, rfl⟩⟩)
    ⟨fun _ _ h ↦ hurwitzUnitOfFin_injective (congrArg Subtype.val h), fun q ↦ by
      obtain ⟨i, hi⟩ := mem_hurwitzUnitsFinset_iff.mp q.property; exact ⟨i, Subtype.ext hi⟩⟩

/-- `Fintype.card` of `binaryTetrahedralSubgroup` equals `24`. -/
@[simp] theorem fintypeCard_binaryTetrahedralSubgroup :
    Fintype.card binaryTetrahedralSubgroup = 24 := by
  rw [← Fintype.card_congr fin24EquivBinaryTetrahedral, Fintype.card_fin]

/-- **Order of the binary tetrahedral subgroup**: `|T*| = 24`. -/
theorem natCard_binaryTetrahedralSubgroup : Nat.card binaryTetrahedralSubgroup = 24 := by
  rw [Nat.card_eq_fintype_card, fintypeCard_binaryTetrahedralSubgroup]

/-- The central element `-1` belongs to `binaryTetrahedralSubgroup`. -/
@[simp] theorem neg_one_mem_binaryTetrahedralSubgroup :
    (-1 : unitary ℍ[ℝ]) ∈ binaryTetrahedralSubgroup :=
  mem_hurwitzUnitsFinset_iff.mpr ⟨1, by
    ext <;> simp [hurwitzUnitOfFin, hurwitzCodes, hurwitzCodeArr, codeToQuat, Unitary.coe_neg]⟩

private lemma unitI_mem_binaryTetrahedralSubgroup : unitI ∈ binaryTetrahedralSubgroup :=
  mem_hurwitzUnitsFinset_iff.mpr
    ⟨2, by ext <;> simp [hurwitzUnitOfFin, hurwitzCodes, hurwitzCodeArr, codeToQuat]⟩

private lemma unitJ_mem_binaryTetrahedralSubgroup : unitJ ∈ binaryTetrahedralSubgroup :=
  mem_hurwitzUnitsFinset_iff.mpr
    ⟨4, by ext <;> simp [hurwitzUnitOfFin, hurwitzCodes, hurwitzCodeArr, codeToQuat]⟩

/-- `Q₈ = binaryDihedralUnitarySubgroup 2` is a subgroup of `binaryTetrahedralSubgroup`. -/
theorem binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup :
    binaryDihedralUnitarySubgroup 2 ≤ binaryTetrahedralSubgroup := by
  rw [binaryDihedralUnitarySubgroup_eq_closure 2, Subgroup.closure_le, Set.insert_subset_iff,
    Set.singleton_subset_iff, show binaryDihedralUnitaryRotation 2 = unitI by ext <;> simp]
  exact ⟨unitI_mem_binaryTetrahedralSubgroup, unitJ_mem_binaryTetrahedralSubgroup⟩

private def fin24CubicVal (i : Fin 24) : ZMod 3 :=
  let c := hurwitzCodes i; let p := c.1 * c.2.1 * c.2.2.1 * c.2.2.2
  if p = 0 then 0 else if p < 0 then 1 else 2

private lemma fin24CubicVal_mul : ∀ i j k : Fin 24,
    (let a := hurwitzCodes i; let b := hurwitzCodes j; let c := hurwitzCodes k
     2 * c.1 = a.1 * b.1 - a.2.1 * b.2.1 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.2.2 ∧
     2 * c.2.1 = a.1 * b.2.1 + a.2.1 * b.1 + a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1 ∧
     2 * c.2.2.1 = a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1 ∧
     2 * c.2.2.2 = a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1) →
    fin24CubicVal k = fin24CubicVal i + fin24CubicVal j := by decide

/-- **Surjective cubic character `T* →* Multiplicative (ZMod 3)`** with kernel `Q₈ = D*_8`. -/
noncomputable def binaryTetrahedralCubicHom :
    binaryTetrahedralSubgroup →* Multiplicative (ZMod 3) where
  toFun q := Multiplicative.ofAdd (fin24CubicVal (fin24EquivBinaryTetrahedral.symm q))
  map_one' := by
    rw [show fin24EquivBinaryTetrahedral.symm 1 = 0 from fin24EquivBinaryTetrahedral.injective (by
      rw [Equiv.apply_symm_apply]; ext <;> simp [fin24EquivBinaryTetrahedral, hurwitzUnitOfFin,
        hurwitzCodes, hurwitzCodeArr, codeToQuat])]; rfl
  map_mul' p q := by
    set i := fin24EquivBinaryTetrahedral.symm p; set j := fin24EquivBinaryTetrahedral.symm q
    obtain ⟨k, hk⟩ := hurwitzCodes_props.2.2.2 i j
    rw [show fin24EquivBinaryTetrahedral.symm (p * q) = k from
      fin24EquivBinaryTetrahedral.injective (by
        rw [Equiv.apply_symm_apply]; apply Subtype.ext
        change (p.val : unitary ℍ[ℝ]) * q.val = hurwitzUnitOfFin k
        have hp : p.val = hurwitzUnitOfFin i :=
          congrArg Subtype.val (fin24EquivBinaryTetrahedral.apply_symm_apply p).symm
        have hq : q.val = hurwitzUnitOfFin j :=
          congrArg Subtype.val (fin24EquivBinaryTetrahedral.apply_symm_apply q).symm
        rw [hp, hq, hurwitzUnitOfFin_mul_idx i j k hk]),
      fin24CubicVal_mul i j k hk, ofAdd_add]

private lemma binaryTetrahedralCubicHom_equiv (i : Fin 24) :
    binaryTetrahedralCubicHom (fin24EquivBinaryTetrahedral i) =
      Multiplicative.ofAdd (fin24CubicVal i) := by simp [binaryTetrahedralCubicHom]

/-- `binaryTetrahedralCubicHom` is surjective onto `Multiplicative (ZMod 3)`. -/
theorem binaryTetrahedralCubicHom_surjective : Function.Surjective binaryTetrahedralCubicHom := by
  intro y; rcases Multiplicative.ofAdd.surjective y with ⟨z, rfl⟩; fin_cases z
  · exact ⟨fin24EquivBinaryTetrahedral 0, by rw [binaryTetrahedralCubicHom_equiv]; rfl⟩
  · exact ⟨fin24EquivBinaryTetrahedral 9, by rw [binaryTetrahedralCubicHom_equiv]; rfl⟩
  · exact ⟨fin24EquivBinaryTetrahedral 8, by rw [binaryTetrahedralCubicHom_equiv]; rfl⟩

/-- The kernel of `binaryTetrahedralCubicHom` is `binaryDihedralUnitarySubgroup 2` (in `T*`). -/
theorem ker_binaryTetrahedralCubicHom : binaryTetrahedralCubicHom.ker =
    (binaryDihedralUnitarySubgroup 2).subgroupOf binaryTetrahedralSubgroup := by
  have hle : (binaryDihedralUnitarySubgroup 2).subgroupOf binaryTetrahedralSubgroup ≤
      binaryTetrahedralCubicHom.ker := fun q hq ↦ by
    rw [Subgroup.mem_subgroupOf, binaryDihedralUnitarySubgroup_eq_closure 2] at hq
    have hmap : Subgroup.closure {binaryDihedralUnitaryRotation 2, unitJ} ≤
        binaryTetrahedralCubicHom.ker.map binaryTetrahedralSubgroup.subtype := by
      rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff,
        show binaryDihedralUnitaryRotation 2 = unitI by ext <;> simp]
      refine ⟨⟨⟨unitI, unitI_mem_binaryTetrahedralSubgroup⟩, ?_, rfl⟩,
        ⟨⟨unitJ, unitJ_mem_binaryTetrahedralSubgroup⟩, ?_, rfl⟩⟩
      · change binaryTetrahedralCubicHom _ = 1
        rw [show (⟨unitI, unitI_mem_binaryTetrahedralSubgroup⟩ : binaryTetrahedralSubgroup) =
            fin24EquivBinaryTetrahedral 2 by
          ext <;> simp [fin24EquivBinaryTetrahedral, hurwitzUnitOfFin, hurwitzCodes,
            hurwitzCodeArr, codeToQuat], binaryTetrahedralCubicHom_equiv]; rfl
      · change binaryTetrahedralCubicHom _ = 1
        rw [show (⟨unitJ, unitJ_mem_binaryTetrahedralSubgroup⟩ : binaryTetrahedralSubgroup) =
            fin24EquivBinaryTetrahedral 4 by
          ext <;> simp [fin24EquivBinaryTetrahedral, hurwitzUnitOfFin, hurwitzCodes,
            hurwitzCodeArr, codeToQuat], binaryTetrahedralCubicHom_equiv]; rfl
    rcases hmap hq with ⟨r, hr, hrq⟩; exact (Subtype.ext hrq) ▸ hr
  refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup).toEquiv,
    natCard_binaryDihedralUnitarySubgroup 2]
  let e1 : binaryTetrahedralCubicHom.ker ≃ {i : Fin 24 // fin24CubicVal i = 0} :=
    { toFun := fun q ↦ ⟨fin24EquivBinaryTetrahedral.symm q.val,
        Multiplicative.ofAdd.injective (by simpa [binaryTetrahedralCubicHom] using q.property)⟩
      invFun := fun i ↦ ⟨fin24EquivBinaryTetrahedral i.val, by
        rw [MonoidHom.mem_ker, binaryTetrahedralCubicHom_equiv, i.property]; rfl⟩
      left_inv := fun q ↦ Subtype.ext (fin24EquivBinaryTetrahedral.apply_symm_apply q.val)
      right_inv := fun i ↦ Subtype.ext (fin24EquivBinaryTetrahedral.symm_apply_apply i.val) }
  rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_subtype]; decide

/-- Pushing `binaryTetrahedralCubicHom.ker` forward into `unitary ℍ[ℝ]` recovers `D*_8`. -/
theorem map_ker_binaryTetrahedralCubicHom :
    binaryTetrahedralCubicHom.ker.map binaryTetrahedralSubgroup.subtype =
      binaryDihedralUnitarySubgroup 2 := by
  rw [ker_binaryTetrahedralCubicHom,
    Subgroup.map_subgroupOf_eq_of_le binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup]

/-- **Fiber-resolved summation over `binaryTetrahedralSubgroup`**. -/
theorem sum_binaryTetrahedralSubgroup_cubic_re {M : Type*} [AddCommMonoid M]
    (f : Multiplicative (ZMod 3) → ℝ → M) :
    ∑ g : binaryTetrahedralSubgroup, f (binaryTetrahedralCubicHom g) ((g.val : ℍ[ℝ]).re) =
      f (Multiplicative.ofAdd 0) 1 + f (Multiplicative.ofAdd 0) (-1) +
        6 • f (Multiplicative.ofAdd 0) 0 +
        4 • f (Multiplicative.ofAdd 1) (1 / 2) + 4 • f (Multiplicative.ofAdd 1) (-1 / 2) +
        4 • f (Multiplicative.ofAdd 2) (1 / 2) + 4 • f (Multiplicative.ofAdd 2) (-1 / 2) := by
  rw [← Equiv.sum_comp fin24EquivBinaryTetrahedral]
  simp_rw [show ∀ i : Fin 24,
      f (binaryTetrahedralCubicHom (fin24EquivBinaryTetrahedral i))
        ((fin24EquivBinaryTetrahedral i : unitary ℍ[ℝ]) : ℍ[ℝ]).re =
      f (Multiplicative.ofAdd (fin24CubicVal i)) (((hurwitzCodes i).1 : ℝ) / 2) from
    fun i ↦ by rw [binaryTetrahedralCubicHom_equiv]; rfl]
  rw [sum_fin24_expand]
  simp only [fin24CubicVal, hurwitzCodes, hurwitzCodeArr, Array.getD]
  norm_num
  simp only [show (6 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 by rfl, show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl,
    add_nsmul, one_nsmul]; ac_rfl

/-- **Real-part summation over `binaryTetrahedralSubgroup`**. -/
theorem sum_binaryTetrahedralSubgroup_re {M : Type*} [AddCommMonoid M] (f : ℝ → M) :
    ∑ g : binaryTetrahedralSubgroup, f ((g.val : ℍ[ℝ]).re) =
      f 1 + f (-1) + 6 • f 0 + 8 • f (1 / 2) + 8 • f (-1 / 2) := by
  rw [sum_binaryTetrahedralSubgroup_cubic_re (fun _ r ↦ f r)]
  calc f 1 + f (-1) + 6 • f 0 + 4 • f (1 / 2) + 4 • f (-1 / 2) + 4 • f (1 / 2) + 4 • f (-1 / 2)
      = f 1 + f (-1) + 6 • f 0 + (4 • f (1 / 2) + 4 • f (1 / 2)) +
        (4 • f (-1 / 2) + 4 • f (-1 / 2)) := by ac_rfl
    _ = _ := by rw [← add_nsmul, ← add_nsmul]

/-- Real-part summation written directly over `hurwitzUnitsFinset`. -/
theorem sum_hurwitzUnitsFinset_re {M : Type*} [AddCommMonoid M] (f : ℝ → M) :
    ∑ q ∈ hurwitzUnitsFinset, f ((q : ℍ[ℝ]).re) =
      f 1 + f (-1) + 6 • f 0 + 8 • f (1 / 2) + 8 • f (-1 / 2) := by
  rw [← Finset.sum_coe_sort hurwitzUnitsFinset (fun q ↦ f ((q : ℍ[ℝ]).re)),
    ← Equiv.sum_comp (Equiv.subtypeEquivRight fun _ ↦ mem_binaryTetrahedralSubgroup_iff)]
  exact sum_binaryTetrahedralSubgroup_re f

/-- Trigonometric form of the real-part summation over `binaryTetrahedralSubgroup`. -/
theorem sum_binaryTetrahedralSubgroup_re_cos {M : Type*} [AddCommMonoid M] (f : ℝ → M) :
    ∑ g : binaryTetrahedralSubgroup, f ((g.val : ℍ[ℝ]).re) =
      f 1 + f (-1) + 6 • f (Real.cos (Real.pi / 2)) +
        8 • f (Real.cos (Real.pi / 3)) + 8 • f (Real.cos (2 * Real.pi / 3)) := by
  rw [Real.cos_pi_div_two, Real.cos_pi_div_three, show Real.cos (2 * Real.pi / 3) = -1 / 2 by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring]; exact sum_binaryTetrahedralSubgroup_re f

/-! ### Section 3: Binary Octahedral Subgroup `O*` (Order 48) -/

/-- The generator `(1 + i) / √2 = cos (π / 4) + sin (π / 4) i` extending `T*` to `O*`. -/
noncomputable def octahedralGen : unitary ℍ[ℝ] :=
  ⟨⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0, 0⟩, (mem_unitary_iff_normSq_eq_one _).mpr
    (by simp only [normSq_def']; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])⟩

@[simp] theorem coe_octahedralGen :
    (octahedralGen : ℍ[ℝ]) = ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0, 0⟩ := (rfl)

theorem octahedralGen_sq : octahedralGen ^ 2 = unitI := by
  ext <;> simp [sq]; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private lemma octahedralGen_conj_mem {t : unitary ℍ[ℝ]} (ht : t ∈ binaryTetrahedralSubgroup) :
    octahedralGen * t * octahedralGen⁻¹ ∈ binaryTetrahedralSubgroup := by
  obtain ⟨i, rfl⟩ := mem_hurwitzUnitsFinset_iff.mp ht
  have hmem : ∀ i : Fin 24, ∃ j : Fin 24, hurwitzCodes j =
      (let c := hurwitzCodes i; (c.1, c.2.1, -c.2.2.2, c.2.2.1)) := by decide
  obtain ⟨j, hj⟩ := hmem i
  refine mem_hurwitzUnitsFinset_iff.mpr ⟨j, Subtype.ext ?_⟩
  have hconj : (octahedralGen : ℍ[ℝ]) * (hurwitzUnitOfFin i : ℍ[ℝ]) *
      star (octahedralGen : ℍ[ℝ]) =
      ⟨(hurwitzUnitOfFin i : ℍ[ℝ]).re, (hurwitzUnitOfFin i : ℍ[ℝ]).imI,
       -(hurwitzUnitOfFin i : ℍ[ℝ]).imK, (hurwitzUnitOfFin i : ℍ[ℝ]).imJ⟩ := by
    ext <;> simp only [coe_octahedralGen, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star] <;> ring_nf <;> rw [Real.sq_sqrt (by norm_num)] <;> ring
  rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
  change codeToQuat (hurwitzCodes j) = _
  rw [hconj, hj]; ext <;> simp [hurwitzUnitOfFin, codeToQuat, neg_div]

private lemma octahedral_coset_mul_tet {p q : unitary ℍ[ℝ]}
    (hp : p * octahedralGen⁻¹ ∈ binaryTetrahedralSubgroup) (hq : q ∈ binaryTetrahedralSubgroup) :
    p * q * octahedralGen⁻¹ ∈ binaryTetrahedralSubgroup := by
  rw [show p * q * octahedralGen⁻¹ =
      (p * octahedralGen⁻¹) * (octahedralGen * q * octahedralGen⁻¹) by group]
  exact mul_mem hp (octahedralGen_conj_mem hq)

private lemma octahedral_coset_mul_coset {p q : unitary ℍ[ℝ]}
    (hp : p * octahedralGen⁻¹ ∈ binaryTetrahedralSubgroup)
    (hq : q * octahedralGen⁻¹ ∈ binaryTetrahedralSubgroup) :
    p * q ∈ binaryTetrahedralSubgroup := by
  rw [show p * q = (p * octahedralGen⁻¹) *
      (octahedralGen * (q * octahedralGen⁻¹) * octahedralGen⁻¹) *
      octahedralGen ^ 2 by rw [sq]; group]
  exact mul_mem (mul_mem hp (octahedralGen_conj_mem hq))
    (octahedralGen_sq ▸ unitI_mem_binaryTetrahedralSubgroup)

/-- `octahedralGen` does not belong to `binaryTetrahedralSubgroup`. -/
theorem octahedralGen_notMem_binaryTetrahedralSubgroup :
    octahedralGen ∉ binaryTetrahedralSubgroup := fun h ↦ by
  obtain ⟨i, hi⟩ := mem_hurwitzUnitsFinset_iff.mp h
  have hre : ((hurwitzCodes i).1 : ℝ) / 2 = Real.sqrt 2 / 2 := by
    simpa [hurwitzUnitOfFin, codeToQuat] using congrArg (fun u : unitary ℍ[ℝ] ↦ (u : ℍ[ℝ]).re) hi
  exact irrational_sqrt_two ⟨(hurwitzCodes i).1, by push_cast; linarith⟩

/-- **The binary octahedral subgroup `O*` of `unitary ℍ[ℝ]`** (order 48), `T* ⊔ T* · s`. -/
noncomputable def binaryOctahedralSubgroup : Subgroup (unitary ℍ[ℝ]) where
  carrier := {q | q ∈ binaryTetrahedralSubgroup ∨ q * octahedralGen⁻¹ ∈ binaryTetrahedralSubgroup}
  one_mem' := Or.inl (one_mem _)
  mul_mem' {p q} hp hq := by
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact Or.inl (mul_mem hp hq)
    · exact Or.inr (by rw [mul_assoc]; exact mul_mem hp hq)
    · exact Or.inr (octahedral_coset_mul_tet hp hq)
    · exact Or.inl (octahedral_coset_mul_coset hp hq)
  inv_mem' {q} hq := hq.elim (Or.inl ∘ inv_mem) fun h ↦ Or.inr (by
    rw [show q⁻¹ * octahedralGen⁻¹ =
        unitI⁻¹ * (octahedralGen * (q * octahedralGen⁻¹)⁻¹ * octahedralGen⁻¹) *
        unitI * (octahedralGen ^ 2)⁻¹ by rw [← octahedralGen_sq, sq]; group]
    exact mul_mem (mul_mem (mul_mem (inv_mem unitI_mem_binaryTetrahedralSubgroup)
      (octahedralGen_conj_mem (inv_mem h))) unitI_mem_binaryTetrahedralSubgroup)
      (octahedralGen_sq ▸ inv_mem unitI_mem_binaryTetrahedralSubgroup))

theorem mem_binaryOctahedralSubgroup_iff {q : unitary ℍ[ℝ]} :
    q ∈ binaryOctahedralSubgroup ↔
      q ∈ binaryTetrahedralSubgroup ∨ q * octahedralGen⁻¹ ∈ binaryTetrahedralSubgroup := Iff.rfl

/-- `binaryTetrahedralSubgroup` is a subgroup of `binaryOctahedralSubgroup`. -/
theorem binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup :
    binaryTetrahedralSubgroup ≤ binaryOctahedralSubgroup := fun _ h ↦ Or.inl h

@[simp] theorem octahedralGen_mem_binaryOctahedralSubgroup :
    octahedralGen ∈ binaryOctahedralSubgroup := Or.inr (by simp)

/-- The central element `-1` belongs to `binaryOctahedralSubgroup`. -/
@[simp] theorem neg_one_mem_binaryOctahedralSubgroup :
    (-1 : unitary ℍ[ℝ]) ∈ binaryOctahedralSubgroup :=
  binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup neg_one_mem_binaryTetrahedralSubgroup

/-- Coset bijection `T* × ZMod 2 ≃ O*` sending `(t, 0) ↦ t` and `(t, 1) ↦ t · octahedralGen`. -/
noncomputable def binaryOctahedralEquiv :
    binaryTetrahedralSubgroup × ZMod 2 ≃ binaryOctahedralSubgroup :=
  Equiv.ofBijective
    (fun (t, z) ↦ if z.val = 0 then ⟨t.val, Or.inl t.property⟩
      else ⟨t.val * octahedralGen, Or.inr (by simp [t.property])⟩)
    ⟨fun ⟨t₁, z₁⟩ ⟨t₂, z₂⟩ h ↦ by
      have hval := congrArg Subtype.val h; fin_cases z₁ <;> fin_cases z₂
      · change t₁.val = t₂.val at hval; exact Prod.ext (Subtype.ext hval) rfl
      · change t₁.val = t₂.val * octahedralGen at hval
        exact absurd ((show octahedralGen = t₂.val⁻¹ * t₁.val by rw [hval]; group) ▸
          mul_mem (inv_mem t₂.property) t₁.property) octahedralGen_notMem_binaryTetrahedralSubgroup
      · change t₁.val * octahedralGen = t₂.val at hval
        exact absurd ((show octahedralGen = t₁.val⁻¹ * t₂.val by rw [← hval]; group) ▸
          mul_mem (inv_mem t₁.property) t₂.property) octahedralGen_notMem_binaryTetrahedralSubgroup
      · change t₁.val * octahedralGen = t₂.val * octahedralGen at hval
        exact Prod.ext (Subtype.ext (mul_right_cancel hval)) rfl,
     fun ⟨q, hq⟩ ↦ hq.elim (fun h ↦ ⟨(⟨q, h⟩, 0), rfl⟩) fun h ↦
      ⟨(⟨q * octahedralGen⁻¹, h⟩, 1), Subtype.ext (by change q * octahedralGen⁻¹ * _ = q; group)⟩⟩

@[simp] theorem coe_binaryOctahedralEquiv_zero (t : binaryTetrahedralSubgroup) :
    (binaryOctahedralEquiv (t, 0) : unitary ℍ[ℝ]) = t.val := (rfl)

@[simp] theorem coe_binaryOctahedralEquiv_one (t : binaryTetrahedralSubgroup) :
    (binaryOctahedralEquiv (t, 1) : unitary ℍ[ℝ]) = t.val * octahedralGen := (rfl)

/-- Canonical `Fintype` instance on `binaryOctahedralSubgroup`. -/
noncomputable instance instFintypeBinaryOctahedralSubgroup : Fintype binaryOctahedralSubgroup :=
  Fintype.ofEquiv (binaryTetrahedralSubgroup × ZMod 2) binaryOctahedralEquiv

/-- `Fintype.card` of `binaryOctahedralSubgroup` equals `48`. -/
@[simp] theorem fintypeCard_binaryOctahedralSubgroup :
    Fintype.card binaryOctahedralSubgroup = 48 := by
  rw [← Fintype.card_congr binaryOctahedralEquiv, Fintype.card_prod,
    fintypeCard_binaryTetrahedralSubgroup, ZMod.card]

/-- **Order of the binary octahedral subgroup**: `|O*| = 48`. -/
theorem natCard_binaryOctahedralSubgroup : Nat.card binaryOctahedralSubgroup = 48 := by
  rw [Nat.card_eq_fintype_card, fintypeCard_binaryOctahedralSubgroup]

/-- **Surjective index-2 character `O* →* Multiplicative (ZMod 2)`** with kernel `T*`. -/
noncomputable def binaryOctahedralSignHom :
    binaryOctahedralSubgroup →* Multiplicative (ZMod 2) where
  toFun q := by
    classical
    exact if q.val ∈ binaryTetrahedralSubgroup then Multiplicative.ofAdd 0 else
      Multiplicative.ofAdd 1
  map_one' := by classical simp [one_mem]
  map_mul' p q := by
    classical
    have hdisj : ∀ r : unitary ℍ[ℝ],
        r ∈ binaryTetrahedralSubgroup → r * octahedralGen⁻¹ ∉ binaryTetrahedralSubgroup :=
      fun r hr1 hr2 ↦ octahedralGen_notMem_binaryTetrahedralSubgroup
        ((show octahedralGen = (r * octahedralGen⁻¹)⁻¹ * r by group) ▸ mul_mem (inv_mem hr2) hr1)
    by_cases hp : p.val ∈ binaryTetrahedralSubgroup <;> by_cases hq : q.val ∈
      binaryTetrahedralSubgroup
    · simp [hp, hq, mul_mem hp hq]
    · simp [hp, hq, show p.val * q.val ∉ binaryTetrahedralSubgroup from fun hmem ↦
        hdisj _ hmem (by rw [mul_assoc]; exact mul_mem hp (q.property.resolve_left hq))]
    · simp [hp, hq, show p.val * q.val ∉ binaryTetrahedralSubgroup from fun hmem ↦
        hdisj _ hmem (octahedral_coset_mul_tet (p.property.resolve_left hp) hq)]
    · simp only [Subgroup.coe_mul, octahedral_coset_mul_coset (p.property.resolve_left hp)
        (q.property.resolve_left hq), ↓reduceIte, hp, hq, ← ofAdd_add]; congr 1

@[simp] theorem binaryOctahedralSignHom_apply_of_mem {q : binaryOctahedralSubgroup}
    (hq : q.val ∈ binaryTetrahedralSubgroup) :
    binaryOctahedralSignHom q = Multiplicative.ofAdd 0 := by
  classical simp only [binaryOctahedralSignHom, MonoidHom.coe_mk, OneHom.coe_mk, hq, ↓reduceIte]

@[simp] theorem binaryOctahedralSignHom_apply_of_notMem {q : binaryOctahedralSubgroup}
    (hq : q.val ∉ binaryTetrahedralSubgroup) :
    binaryOctahedralSignHom q = Multiplicative.ofAdd 1 := by
  classical simp only [binaryOctahedralSignHom, MonoidHom.coe_mk, OneHom.coe_mk, hq, ↓reduceIte]

/-- `binaryOctahedralSignHom` is surjective onto `Multiplicative (ZMod 2)`. -/
theorem binaryOctahedralSignHom_surjective : Function.Surjective binaryOctahedralSignHom := by
  intro y; rcases Multiplicative.ofAdd.surjective y with ⟨z, rfl⟩; fin_cases z
  · exact ⟨1, by rw [map_one]; rfl⟩
  · exact ⟨⟨octahedralGen, octahedralGen_mem_binaryOctahedralSubgroup⟩,
      binaryOctahedralSignHom_apply_of_notMem octahedralGen_notMem_binaryTetrahedralSubgroup⟩

/-- The kernel of `binaryOctahedralSignHom` is `binaryTetrahedralSubgroup`. -/
theorem ker_binaryOctahedralSignHom : binaryOctahedralSignHom.ker =
    binaryTetrahedralSubgroup.subgroupOf binaryOctahedralSubgroup := by
  ext q; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  by_cases hq : q.val ∈ binaryTetrahedralSubgroup
  · simp [hq]
  · simp only [binaryOctahedralSignHom_apply_of_notMem hq, hq, iff_false]
    exact fun h ↦ (show (1 : ZMod 2) ≠ 0 by decide) (Multiplicative.ofAdd.injective h)

/-- Pushing `binaryOctahedralSignHom.ker` forward into `unitary ℍ[ℝ]` recovers `T*`. -/
theorem map_ker_binaryOctahedralSignHom :
    binaryOctahedralSignHom.ker.map binaryOctahedralSubgroup.subtype =
      binaryTetrahedralSubgroup := by
  rw [ker_binaryOctahedralSignHom,
    Subgroup.map_subgroupOf_eq_of_le binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup]

/-- **Fiber-resolved summation over `binaryOctahedralSubgroup`**. -/
theorem sum_binaryOctahedralSubgroup_sign_re {M : Type*} [AddCommMonoid M]
    (f : Multiplicative (ZMod 2) → ℝ → M) :
    ∑ g : binaryOctahedralSubgroup, f (binaryOctahedralSignHom g) ((g.val : ℍ[ℝ]).re) =
      f (Multiplicative.ofAdd 0) 1 + f (Multiplicative.ofAdd 0) (-1) +
        6 • f (Multiplicative.ofAdd 0) 0 +
        8 • f (Multiplicative.ofAdd 0) (1 / 2) + 8 • f (Multiplicative.ofAdd 0) (-1 / 2) +
        12 • f (Multiplicative.ofAdd 1) 0 +
        6 • f (Multiplicative.ofAdd 1) (Real.sqrt 2 / 2) +
        6 • f (Multiplicative.ofAdd 1) (-Real.sqrt 2 / 2) := by
  rw [← Equiv.sum_comp binaryOctahedralEquiv, Fintype.sum_prod_type_right,
    show ∀ h : ZMod 2 → M, ∑ z : ZMod 2, h z = h 0 + h 1 from fun h ↦ Fin.sum_univ_two h,
    show (∑ t : binaryTetrahedralSubgroup,
      f (binaryOctahedralSignHom (binaryOctahedralEquiv (t, 0)))
        ((binaryOctahedralEquiv (t, 0) : unitary ℍ[ℝ]) : ℍ[ℝ]).re) =
      f (Multiplicative.ofAdd 0) 1 + f (Multiplicative.ofAdd 0) (-1) +
        6 • f (Multiplicative.ofAdd 0) 0 +
        8 • f (Multiplicative.ofAdd 0) (1 / 2) + 8 • f (Multiplicative.ofAdd 0) (-1 / 2) by
      simp_rw [show ∀ t : binaryTetrahedralSubgroup,
          f (binaryOctahedralSignHom (binaryOctahedralEquiv (t, 0)))
            ((binaryOctahedralEquiv (t, 0) : unitary ℍ[ℝ]) : ℍ[ℝ]).re =
            f (Multiplicative.ofAdd 0) ((t.val : ℍ[ℝ]).re) from fun t ↦ by
        have ht : (binaryOctahedralEquiv (t, 0) : unitary ℍ[ℝ]) ∈ binaryTetrahedralSubgroup :=
          t.property
        rw [binaryOctahedralSignHom_apply_of_mem ht, coe_binaryOctahedralEquiv_zero]]
      exact sum_binaryTetrahedralSubgroup_re (f (Multiplicative.ofAdd 0)),
    ← Equiv.sum_comp fin24EquivBinaryTetrahedral]
  simp_rw [show ∀ i : Fin 24,
      f (binaryOctahedralSignHom (binaryOctahedralEquiv (fin24EquivBinaryTetrahedral i, 1)))
        ((binaryOctahedralEquiv (fin24EquivBinaryTetrahedral i, 1) : unitary ℍ[ℝ]) : ℍ[ℝ]).re =
      f (Multiplicative.ofAdd 1)
        ((((hurwitzCodes i).1 - (hurwitzCodes i).2.1 : ℤ) : ℝ) * (Real.sqrt 2 / 4)) from fun i ↦ by
    have hnm : (binaryOctahedralEquiv (fin24EquivBinaryTetrahedral i, 1) :
        unitary ℍ[ℝ]) ∉ binaryTetrahedralSubgroup := fun hmem ↦
      octahedralGen_notMem_binaryTetrahedralSubgroup (by
        rw [coe_binaryOctahedralEquiv_one] at hmem
        simpa using mul_mem (inv_mem (fin24EquivBinaryTetrahedral i).property) hmem)
    rw [binaryOctahedralSignHom_apply_of_notMem hnm, coe_binaryOctahedralEquiv_one]
    congr 1; change (codeToQuat (hurwitzCodes i) * (octahedralGen : ℍ[ℝ])).re = _
    simp only [codeToQuat, coe_octahedralGen, Quaternion.re_mul]; push_cast; ring]
  rw [sum_fin24_expand]
  simp only [hurwitzCodes, hurwitzCodeArr, Array.getD]
  norm_num
  simp only [show (2 : ℝ) * (Real.sqrt 2 / 4) = Real.sqrt 2 / 2 by ring,
    show -(Real.sqrt 2 / 2) = -Real.sqrt 2 / 2 by ring,
    show (12 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by rfl,
    show (6 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 by rfl, add_nsmul, one_nsmul]; ac_rfl

/-- **Real-part summation over `binaryOctahedralSubgroup`**. -/
theorem sum_binaryOctahedralSubgroup_re {M : Type*} [AddCommMonoid M] (f : ℝ → M) :
    ∑ g : binaryOctahedralSubgroup, f ((g.val : ℍ[ℝ]).re) =
      f 1 + f (-1) + 18 • f 0 + 8 • f (1 / 2) + 8 • f (-1 / 2) +
        6 • f (Real.sqrt 2 / 2) + 6 • f (-Real.sqrt 2 / 2) := by
  rw [sum_binaryOctahedralSubgroup_sign_re (fun _ r ↦ f r),
    show 18 • f 0 = 6 • f 0 + 12 • f 0 by rw [← add_nsmul]]; ac_rfl

/-- Trigonometric form of the real-part summation over `binaryOctahedralSubgroup`. -/
theorem sum_binaryOctahedralSubgroup_re_cos {M : Type*} [AddCommMonoid M] (f : ℝ → M) :
    ∑ g : binaryOctahedralSubgroup, f ((g.val : ℍ[ℝ]).re) =
      f 1 + f (-1) + 18 • f (Real.cos (Real.pi / 2)) +
        8 • f (Real.cos (Real.pi / 3)) + 8 • f (Real.cos (2 * Real.pi / 3)) +
        6 • f (Real.cos (Real.pi / 4)) + 6 • f (Real.cos (3 * Real.pi / 4)) := by
  rw [Real.cos_pi_div_two, Real.cos_pi_div_three, Real.cos_pi_div_four,
    show Real.cos (2 * Real.pi / 3) = -1 / 2 by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring,
    show Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]; ring]; exact sum_binaryOctahedralSubgroup_re f

/-! ### Section 4: Binary Icosahedral Subgroup `I*` (Order 120) -/

/-- Fifth-order golden generator `((√5 - 1) + (√5 + 1) i + 2 j) / 4` extending `T*` to `I*`. -/
noncomputable def icosahedralGen : unitary ℍ[ℝ] :=
  ⟨⟨(Real.sqrt 5 - 1) / 4, (Real.sqrt 5 + 1) / 4, 1 / 2, 0⟩,
    (mem_unitary_iff_normSq_eq_one _).mpr
      (by simp only [normSq_def']; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num)])⟩

@[simp] theorem coe_icosahedralGen :
    (icosahedralGen : ℍ[ℝ]) = ⟨(Real.sqrt 5 - 1) / 4, (Real.sqrt 5 + 1) / 4, 1 / 2, 0⟩ := (rfl)

private abbrev Quad5 := (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)

private noncomputable def evalQuad5 (c : Quad5) (denom : ℝ) : ℍ[ℝ] :=
  ⟨((c.1.1 : ℝ) + (c.1.2 : ℝ) * Real.sqrt 5) / denom,
   ((c.2.1.1 : ℝ) + (c.2.1.2 : ℝ) * Real.sqrt 5) / denom,
   ((c.2.2.1.1 : ℝ) + (c.2.2.1.2 : ℝ) * Real.sqrt 5) / denom,
   ((c.2.2.2.1 : ℝ) + (c.2.2.2.2 : ℝ) * Real.sqrt 5) / denom⟩

private def icosahedralPowCode : Fin 5 → Quad5
  | 0 => ((4, 0), (0, 0), (0, 0), (0, 0)) | 1 => ((-1, 1), (1, 1), (2, 0), (0, 0))
  | 2 => ((-1, -1), (2, 0), (-1, 1), (0, 0)) | 3 => ((-1, -1), (-2, 0), (1, -1), (0, 0))
  | 4 => ((-1, 1), (-1, -1), (-2, 0), (0, 0))

private lemma evalQuad5_mul_icosahedralGen (c d : Quad5)
    (h :
      ((-c.1.1 + 5 * c.1.2 - c.2.1.1 - 5 * c.2.1.2 - 2 * c.2.2.1.1,
        c.1.1 - c.1.2 - c.2.1.1 - c.2.1.2 - 2 * c.2.2.1.2),
       (c.1.1 + 5 * c.1.2 - c.2.1.1 + 5 * c.2.1.2 - 2 * c.2.2.2.1,
        c.1.1 + c.1.2 + c.2.1.1 - c.2.1.2 - 2 * c.2.2.2.2),
       (2 * c.1.1 - c.2.2.1.1 + 5 * c.2.2.1.2 + c.2.2.2.1 + 5 * c.2.2.2.2,
        2 * c.1.2 + c.2.2.1.1 - c.2.2.1.2 + c.2.2.2.1 + c.2.2.2.2),
       (2 * c.2.1.1 - c.2.2.1.1 - 5 * c.2.2.1.2 - c.2.2.2.1 + 5 * c.2.2.2.2,
        2 * c.2.1.2 - c.2.2.1.1 - c.2.2.1.2 + c.2.2.2.1 - c.2.2.2.2)) =
      ((4 * d.1.1, 4 * d.1.2), (4 * d.2.1.1, 4 * d.2.1.2),
       (4 * d.2.2.1.1, 4 * d.2.2.1.2), (4 * d.2.2.2.1, 4 * d.2.2.2.2))) :
    evalQuad5 c 4 * (icosahedralGen : ℍ[ℝ]) = evalQuad5 d 4 := by
  have heq : evalQuad5 c 4 * (icosahedralGen : ℍ[ℝ]) =
      evalQuad5 ((-c.1.1 + 5 * c.1.2 - c.2.1.1 - 5 * c.2.1.2 - 2 * c.2.2.1.1,
        c.1.1 - c.1.2 - c.2.1.1 - c.2.1.2 - 2 * c.2.2.1.2),
       (c.1.1 + 5 * c.1.2 - c.2.1.1 + 5 * c.2.1.2 - 2 * c.2.2.2.1,
        c.1.1 + c.1.2 + c.2.1.1 - c.2.1.2 - 2 * c.2.2.2.2),
       (2 * c.1.1 - c.2.2.1.1 + 5 * c.2.2.1.2 + c.2.2.2.1 + 5 * c.2.2.2.2,
        2 * c.1.2 + c.2.2.1.1 - c.2.2.1.2 + c.2.2.2.1 + c.2.2.2.2),
       (2 * c.2.1.1 - c.2.2.1.1 - 5 * c.2.2.1.2 - c.2.2.2.1 + 5 * c.2.2.2.2,
        2 * c.2.1.2 - c.2.2.1.1 - c.2.2.1.2 + c.2.2.2.1 - c.2.2.2.2)) 16 := by
    ext <;> simp only [coe_icosahedralGen, evalQuad5, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul] <;> push_cast <;> ring_nf <;>
      rw [Real.sq_sqrt (by norm_num)] <;> ring
  rw [heq, h]; ext <;> simp only [evalQuad5] <;> push_cast <;> ring

private lemma coe_icosahedralGen_pow (k : Fin 5) :
    ((icosahedralGen ^ (k : ℕ) : unitary ℍ[ℝ]) : ℍ[ℝ]) = evalQuad5 (icosahedralPowCode k) 4 := by
  have h1 : ((icosahedralGen ^ 1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = evalQuad5 (icosahedralPowCode 1) 4 := by
    ext <;> simp [icosahedralPowCode, evalQuad5]; all_goals ring
  have h2 : ((icosahedralGen ^ 2 : unitary ℍ[ℝ]) : ℍ[ℝ]) = evalQuad5 (icosahedralPowCode 2) 4 := by
    rw [pow_succ icosahedralGen 1, Submonoid.coe_mul, h1]
    exact evalQuad5_mul_icosahedralGen _ _ (by decide)
  have h3 : ((icosahedralGen ^ 3 : unitary ℍ[ℝ]) : ℍ[ℝ]) = evalQuad5 (icosahedralPowCode 3) 4 := by
    rw [pow_succ icosahedralGen 2, Submonoid.coe_mul, h2]
    exact evalQuad5_mul_icosahedralGen _ _ (by decide)
  have h4 : ((icosahedralGen ^ 4 : unitary ℍ[ℝ]) : ℍ[ℝ]) = evalQuad5 (icosahedralPowCode 4) 4 := by
    rw [pow_succ icosahedralGen 3, Submonoid.coe_mul, h3]
    exact evalQuad5_mul_icosahedralGen _ _ (by decide)
  fin_cases k
  · ext <;> simp [icosahedralPowCode, evalQuad5]
  exacts [h1, h2, h3, h4]

/-- The golden generator `icosahedralGen` satisfies `icosahedralGen ^ 5 = 1`. -/
@[simp] theorem icosahedralGen_pow_five : icosahedralGen ^ 5 = 1 := by
  apply Subtype.ext
  rw [pow_succ icosahedralGen 4, Submonoid.coe_mul,
    show ((icosahedralGen ^ 4 : unitary ℍ[ℝ]) : ℍ[ℝ]) = evalQuad5 (icosahedralPowCode 4) 4 from
      coe_icosahedralGen_pow 4, evalQuad5_mul_icosahedralGen _ (icosahedralPowCode 0) (by decide)]
  ext <;> simp [icosahedralPowCode, evalQuad5]

private lemma icosahedralGen_pow_mod_five (m : ℕ) :
    icosahedralGen ^ m = icosahedralGen ^ (m % 5) := by
  conv_lhs =>
    rw [← Nat.div_add_mod m 5, pow_add, pow_mul, icosahedralGen_pow_five, one_pow, one_mul]

private lemma icosahedralGen_pow_notMem_binaryTetrahedral {k : Fin 5} (hk : k ≠ 0) :
    icosahedralGen ^ (k : ℕ) ∉ binaryTetrahedralSubgroup := fun h ↦ by
  obtain ⟨i, hi⟩ := mem_hurwitzUnitsFinset_iff.mp h
  have hirr : Irrational (Real.sqrt 5) := by
    simpa using (show Nat.Prime 5 by decide).irrational_sqrt
  have hre := congrArg (fun u : unitary ℍ[ℝ] ↦ (u : ℍ[ℝ]).re) hi
  rw [coe_icosahedralGen_pow k] at hre
  fin_cases k
  · exact hk rfl
  all_goals
    simp only [icosahedralPowCode, evalQuad5, hurwitzUnitOfFin, codeToQuat] at hre
    first | exact hirr ⟨2 * (hurwitzCodes i).1 + 1, by push_cast; linarith⟩
          | exact hirr ⟨-(2 * (hurwitzCodes i).1 + 1), by push_cast; linarith⟩

/-- `icosahedralGen` does not belong to `binaryTetrahedralSubgroup`. -/
theorem icosahedralGen_notMem_binaryTetrahedralSubgroup :
    icosahedralGen ∉ binaryTetrahedralSubgroup := by
  simpa using icosahedralGen_pow_notMem_binaryTetrahedral (k := 1) (by decide)

private def z5Add (u v : ℤ × ℤ) : ℤ × ℤ := (u.1 + v.1, u.2 + v.2)

private def z5Sub (u v : ℤ × ℤ) : ℤ × ℤ := (u.1 - v.1, u.2 - v.2)

private def z5Scale (s : ℤ) (u : ℤ × ℤ) : ℤ × ℤ := (s * u.1, s * u.2)

private def mulCodeQuad5 (t : ℤ × ℤ × ℤ × ℤ) (c : Quad5) : Quad5 :=
  let (a0, a1, a2, a3) := t; let (b0, b1, b2, b3) := c
  (z5Sub (z5Sub (z5Sub (z5Scale a0 b0) (z5Scale a1 b1)) (z5Scale a2 b2)) (z5Scale a3 b3),
   z5Sub (z5Add (z5Add (z5Scale a0 b1) (z5Scale a1 b0)) (z5Scale a2 b3)) (z5Scale a3 b2),
   z5Add (z5Add (z5Sub (z5Scale a0 b2) (z5Scale a1 b3)) (z5Scale a2 b0)) (z5Scale a3 b1),
   z5Add (z5Sub (z5Add (z5Scale a0 b3) (z5Scale a1 b2)) (z5Scale a2 b1)) (z5Scale a3 b0))

private def mulQuad5Code (c : Quad5) (t : ℤ × ℤ × ℤ × ℤ) : Quad5 :=
  let (a0, a1, a2, a3) := c; let (b0, b1, b2, b3) := t
  (z5Sub (z5Sub (z5Sub (z5Scale b0 a0) (z5Scale b1 a1)) (z5Scale b2 a2)) (z5Scale b3 a3),
   z5Sub (z5Add (z5Add (z5Scale b1 a0) (z5Scale b0 a1)) (z5Scale b3 a2)) (z5Scale b2 a3),
   z5Add (z5Add (z5Sub (z5Scale b2 a0) (z5Scale b3 a1)) (z5Scale b0 a2)) (z5Scale b1 a3),
   z5Add (z5Sub (z5Add (z5Scale b3 a0) (z5Scale b2 a1)) (z5Scale b1 a2)) (z5Scale b0 a3))

private lemma evalQuad5_mulCodeQuad5 (t : ℤ × ℤ × ℤ × ℤ) (c : Quad5) :
    evalQuad5 (mulCodeQuad5 t c) 8 = codeToQuat t * evalQuad5 c 4 := by
  ext <;> simp only [evalQuad5, mulCodeQuad5, codeToQuat, z5Add, z5Sub, z5Scale,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    push_cast <;> ring

private lemma icosahedralGen_pow_mul_tetrahedral :
    ∀ m : ℕ, ∀ {t : unitary ℍ[ℝ]}, t ∈ binaryTetrahedralSubgroup →
      ∃ t' ∈ binaryTetrahedralSubgroup, ∃ r : Fin 5,
        icosahedralGen ^ m * t = t' * icosahedralGen ^ (r : ℕ)
  | 0, t, ht => ⟨t, ht, 0, by simp⟩
  | m + 1, _, ht => by
    obtain ⟨t₁, ht₁, r₁, h₁⟩ := icosahedralGen_pow_mul_tetrahedral m ht
    obtain ⟨i, rfl⟩ := mem_hurwitzUnitsFinset_iff.mp ht₁
    have hswap : ∀ i : Fin 24, ∃ j : Fin 24, ∃ r : Fin 5,
        mulQuad5Code (icosahedralPowCode 1) (hurwitzCodes i) =
          mulCodeQuad5 (hurwitzCodes j) (icosahedralPowCode r) := by decide
    obtain ⟨j, r₂, heq⟩ := hswap i
    refine ⟨hurwitzUnitOfFin j, mem_hurwitzUnitsFinset_iff.mpr ⟨j, rfl⟩,
      ⟨((r₂ : ℕ) + (r₁ : ℕ)) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
    have h₂ :
        icosahedralGen * hurwitzUnitOfFin i = hurwitzUnitOfFin j * icosahedralGen ^ (r₂ : ℕ) :=
      Subtype.ext (by
        rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_icosahedralGen_pow r₂,
          show (icosahedralGen : ℍ[ℝ]) = evalQuad5 (icosahedralPowCode 1) 4 by
            simpa using coe_icosahedralGen_pow 1]
        change evalQuad5 (icosahedralPowCode 1) 4 * codeToQuat (hurwitzCodes i) =
          codeToQuat (hurwitzCodes j) * evalQuad5 (icosahedralPowCode r₂) 4
        rw [← evalQuad5_mulCodeQuad5, ← heq]
        ext <;> simp only [evalQuad5, mulQuad5Code, codeToQuat, z5Add, z5Sub, z5Scale,
          Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
          push_cast <;> ring)
    rw [pow_succ', mul_assoc, h₁, ← mul_assoc, h₂, mul_assoc, ← pow_add,
      icosahedralGen_pow_mod_five]

/-- **The binary icosahedral subgroup `I*` of `unitary ℍ[ℝ]`** (order 120), `T* · ⟨g⟩`. -/
noncomputable def binaryIcosahedralSubgroup : Subgroup (unitary ℍ[ℝ]) where
  carrier := {q | ∃ t ∈ binaryTetrahedralSubgroup, ∃ k : Fin 5, q = t * icosahedralGen ^ (k : ℕ)}
  one_mem' := ⟨1, one_mem _, 0, by simp⟩
  mul_mem' {p q} hp hq := by
    rcases hp with ⟨t₁, ht₁, k₁, rfl⟩; rcases hq with ⟨t₂, ht₂, k₂, rfl⟩
    obtain ⟨t₃, ht₃, r, hr⟩ := icosahedralGen_pow_mul_tetrahedral k₁ ht₂
    refine ⟨t₁ * t₃, mul_mem ht₁ ht₃, ⟨((r : ℕ) + (k₂ : ℕ)) % 5, Nat.mod_lt _ (by decide)⟩, ?_⟩
    rw [show (t₁ * icosahedralGen ^ (k₁ : ℕ)) * (t₂ * icosahedralGen ^ (k₂ : ℕ)) =
        t₁ * (icosahedralGen ^ (k₁ : ℕ) * t₂) * icosahedralGen ^ (k₂ : ℕ) by group, hr,
      show t₁ * (t₃ * icosahedralGen ^ (r : ℕ)) * icosahedralGen ^ (k₂ : ℕ) =
        (t₁ * t₃) * (icosahedralGen ^ (r : ℕ) * icosahedralGen ^ (k₂ : ℕ)) by group,
      ← pow_add, icosahedralGen_pow_mod_five]
  inv_mem' {q} hq := by
    rcases hq with ⟨t, ht, k, rfl⟩
    obtain ⟨t', ht', r, hr⟩ := icosahedralGen_pow_mul_tetrahedral (5 - (k : ℕ)) (inv_mem ht)
    exact ⟨t', ht', r, by rw [mul_inv_rev, inv_eq_of_mul_eq_one_right
      (by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt k.isLt), icosahedralGen_pow_five]), hr]⟩

theorem mem_binaryIcosahedralSubgroup_iff {q : unitary ℍ[ℝ]} :
    q ∈ binaryIcosahedralSubgroup ↔
      ∃ t ∈ binaryTetrahedralSubgroup, ∃ k : Fin 5, q = t * icosahedralGen ^ (k : ℕ) := Iff.rfl

/-- `binaryTetrahedralSubgroup` is a subgroup of `binaryIcosahedralSubgroup`. -/
theorem binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup :
    binaryTetrahedralSubgroup ≤ binaryIcosahedralSubgroup := fun t ht ↦ ⟨t, ht, 0, by simp⟩

@[simp] theorem icosahedralGen_mem_binaryIcosahedralSubgroup :
    icosahedralGen ∈ binaryIcosahedralSubgroup := ⟨1, one_mem _, 1, by simp⟩

/-- The central element `-1` belongs to `binaryIcosahedralSubgroup`. -/
@[simp] theorem neg_one_mem_binaryIcosahedralSubgroup :
    (-1 : unitary ℍ[ℝ]) ∈ binaryIcosahedralSubgroup :=
  binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup neg_one_mem_binaryTetrahedralSubgroup

/-- Coset bijection `T* × Fin 5 ≃ I*` sending `(t, k) ↦ t · icosahedralGen ^ k`. -/
noncomputable def binaryIcosahedralEquiv :
    binaryTetrahedralSubgroup × Fin 5 ≃ binaryIcosahedralSubgroup :=
  Equiv.ofBijective (fun p ↦ ⟨p.1.val * icosahedralGen ^ (p.2 : ℕ), ⟨p.1.val, p.1.property, p.2,
    rfl⟩⟩)
    ⟨fun ⟨t₁, k₁⟩ ⟨t₂, k₂⟩ h ↦ by
      have heq : t₁.val * icosahedralGen ^ (k₁ : ℕ) = t₂.val * icosahedralGen ^ (k₂ : ℕ) :=
        congrArg Subtype.val h
      have hk : k₁ = k₂ := by
        by_contra hne
        have hinv : icosahedralGen ^ (5 - (k₂ : ℕ)) = (icosahedralGen ^ (k₂ : ℕ))⁻¹ :=
          (inv_eq_of_mul_eq_one_right (by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt k₂.isLt),
            icosahedralGen_pow_five])).symm
        have hpow : icosahedralGen ^ (((k₁ : ℕ) + (5 - (k₂ : ℕ))) % 5) ∈
            binaryTetrahedralSubgroup := by
          rw [← icosahedralGen_pow_mod_five, pow_add, hinv,
            show icosahedralGen ^ (k₁ : ℕ) * (icosahedralGen ^ (k₂ : ℕ))⁻¹ = t₁.val⁻¹ * t₂.val by
              calc _ = t₁.val⁻¹ * (t₁.val * icosahedralGen ^ (k₁ : ℕ)) *
                        (icosahedralGen ^ (k₂ : ℕ))⁻¹ := by group
                _ = t₁.val⁻¹ * t₂.val := by rw [heq]; group]
          exact mul_mem (inv_mem t₁.property) t₂.property
        exact icosahedralGen_pow_notMem_binaryTetrahedral
          (k := ⟨((k₁ : ℕ) + (5 - (k₂ : ℕ))) % 5, Nat.mod_lt _ (by decide)⟩)
          (fun hz ↦ hne (Fin.ext (by
            have h0 : ((k₁ : ℕ) + (5 - (k₂ : ℕ))) % 5 = 0 := congrArg Fin.val hz; omega))) hpow
      subst hk; exact Prod.ext (Subtype.ext (mul_right_cancel heq)) rfl,
     fun ⟨_, t, ht, k, rfl⟩ ↦ ⟨(⟨t, ht⟩, k), rfl⟩⟩

@[simp] theorem coe_binaryIcosahedralEquiv (t : binaryTetrahedralSubgroup) (k : Fin 5) :
    (binaryIcosahedralEquiv (t, k) : unitary ℍ[ℝ]) = t.val * icosahedralGen ^ (k : ℕ) := (rfl)

/-- Canonical `Fintype` instance on `binaryIcosahedralSubgroup`. -/
noncomputable instance instFintypeBinaryIcosahedralSubgroup : Fintype binaryIcosahedralSubgroup :=
  Fintype.ofEquiv (binaryTetrahedralSubgroup × Fin 5) binaryIcosahedralEquiv

/-- `Fintype.card` of `binaryIcosahedralSubgroup` equals `120`. -/
@[simp] theorem fintypeCard_binaryIcosahedralSubgroup :
    Fintype.card binaryIcosahedralSubgroup = 120 := by
  rw [← Fintype.card_congr binaryIcosahedralEquiv, Fintype.card_prod,
    fintypeCard_binaryTetrahedralSubgroup, Fintype.card_fin]

/-- **Order of the binary icosahedral subgroup**: `|I*| = 120`. -/
theorem natCard_binaryIcosahedralSubgroup : Nat.card binaryIcosahedralSubgroup = 120 := by
  rw [Nat.card_eq_fintype_card, fintypeCard_binaryIcosahedralSubgroup]

private def icosahedralCosetReCode (k : Fin 5) (i : Fin 24) : ℤ × ℤ :=
  (mulCodeQuad5 (hurwitzCodes i) (icosahedralPowCode k)).1

/-- **Real-part summation over `binaryIcosahedralSubgroup`**: exact multiplicities
`1, 1, 30, 20, 20, 12, 12, 12, 12`. -/
theorem sum_binaryIcosahedralSubgroup_re {M : Type*} [AddCommMonoid M] (f : ℝ → M) :
    ∑ g : binaryIcosahedralSubgroup, f ((g.val : ℍ[ℝ]).re) =
      f 1 + f (-1) + 30 • f 0 + 20 • f (1 / 2) + 20 • f (-1 / 2) +
        12 • f ((1 + Real.sqrt 5) / 4) + 12 • f (-((1 + Real.sqrt 5) / 4)) +
        12 • f ((Real.sqrt 5 - 1) / 4) + 12 • f (-((Real.sqrt 5 - 1) / 4)) := by
  rw [← Equiv.sum_comp binaryIcosahedralEquiv, Fintype.sum_prod_type_right, Fin.sum_univ_five]
  have hk1 : ∑ t : binaryTetrahedralSubgroup,
      f ((binaryIcosahedralEquiv (t, 1) : unitary ℍ[ℝ]) : ℍ[ℝ]).re =
      6 • f 0 + 3 • f (1 / 2) + 3 • f (-1 / 2) +
        3 • f ((1 + Real.sqrt 5) / 4) + 3 • f (-((1 + Real.sqrt 5) / 4)) +
        3 • f ((Real.sqrt 5 - 1) / 4) + 3 • f (-((Real.sqrt 5 - 1) / 4)) := by
    rw [← Equiv.sum_comp fin24EquivBinaryTetrahedral]
    simp_rw [show ∀ i : Fin 24,
        f ((binaryIcosahedralEquiv (fin24EquivBinaryTetrahedral i, 1) : unitary ℍ[ℝ]) : ℍ[ℝ]).re =
        f (((icosahedralCosetReCode 1 i).1 : ℝ) / 8 +
          ((icosahedralCosetReCode 1 i).2 : ℝ) * Real.sqrt 5 / 8) from fun i ↦ congrArg f (by
      rw [coe_binaryIcosahedralEquiv, Submonoid.coe_mul, coe_icosahedralGen_pow 1]
      have hmul := congrArg QuaternionAlgebra.re
        (evalQuad5_mulCodeQuad5 (hurwitzCodes i) (icosahedralPowCode 1))
      change (codeToQuat (hurwitzCodes i) * evalQuad5 (icosahedralPowCode 1) 4).re = _
      rw [← hmul]; simp only [evalQuad5, icosahedralCosetReCode]; ring)]
    rw [sum_fin24_expand]
    simp only [icosahedralCosetReCode, mulCodeQuad5, icosahedralPowCode, hurwitzCodes,
      hurwitzCodeArr, Array.getD, z5Add, z5Sub, z5Scale]
    norm_num
    simp only [
      show -(1 / 4 : ℝ) + -(2 * Real.sqrt 5) / 8 = -((1 + Real.sqrt 5) / 4) by ring,
      show -(1 / 4 : ℝ) + 2 * Real.sqrt 5 / 8 = (Real.sqrt 5 - 1) / 4 by ring,
      show (1 : ℝ) / 4 + -(2 * Real.sqrt 5) / 8 = -((Real.sqrt 5 - 1) / 4) by ring,
      show (1 : ℝ) / 4 + 2 * Real.sqrt 5 / 8 = (1 + Real.sqrt 5) / 4 by ring,
      show (6 : ℕ) = 1 + 1 + 1 + 1 + 1 + 1 by rfl, show (3 : ℕ) = 1 + 1 + 1 by rfl,
      add_nsmul, one_nsmul]; ac_rfl
  have hcoset (k : Fin 5) (hk : k ≠ 0) :
      ∑ t : binaryTetrahedralSubgroup,
        f ((binaryIcosahedralEquiv (t, k) : unitary ℍ[ℝ]) : ℍ[ℝ]).re =
      6 • f 0 + 3 • f (1 / 2) + 3 • f (-1 / 2) +
        3 • f ((1 + Real.sqrt 5) / 4) + 3 • f (-((1 + Real.sqrt 5) / 4)) +
        3 • f ((Real.sqrt 5 - 1) / 4) + 3 • f (-((Real.sqrt 5 - 1) / 4)) := by
    have heval : ∀ (k' : Fin 5) (i : Fin 24),
        ((binaryIcosahedralEquiv (fin24EquivBinaryTetrahedral i, k') : unitary ℍ[ℝ]) : ℍ[ℝ]).re =
          ((icosahedralCosetReCode k' i).1 : ℝ) / 8 +
            ((icosahedralCosetReCode k' i).2 : ℝ) * Real.sqrt 5 / 8 := fun k' i ↦ by
      rw [coe_binaryIcosahedralEquiv, Submonoid.coe_mul, coe_icosahedralGen_pow k']
      have hmul := congrArg QuaternionAlgebra.re
        (evalQuad5_mulCodeQuad5 (hurwitzCodes i) (icosahedralPowCode k'))
      change (codeToQuat (hurwitzCodes i) * evalQuad5 (icosahedralPowCode k') 4).re = _
      rw [← hmul]; simp only [evalQuad5, icosahedralCosetReCode]; ring
    have hcnt : ∀ c : ℤ × ℤ,
        (Finset.univ.filter (fun i : Fin 24 ↦ icosahedralCosetReCode k i = c)).card =
        (Finset.univ.filter (fun i : Fin 24 ↦ icosahedralCosetReCode 1 i = c)).card := by
      have hall : ∀ (k' : Fin 5), k' ≠ 0 →
          ∀ i : Fin 24,
            (Finset.univ.filter (fun j : Fin 24 ↦
              icosahedralCosetReCode k' j = icosahedralCosetReCode 1 i)).card =
            (Finset.univ.filter (fun j : Fin 24 ↦
              icosahedralCosetReCode 1 j = icosahedralCosetReCode 1 i)).card := by decide
      have hsub : ∀ (k' : Fin 5), k' ≠ 0 →
          ∀ j : Fin 24, icosahedralCosetReCode k' j ∈
            Finset.univ.image (icosahedralCosetReCode 1) := by decide
      intro c
      by_cases hc : c ∈ Finset.univ.image (icosahedralCosetReCode 1)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
        exact hall k hk i
      · have h1 : (Finset.univ.filter
            (fun i : Fin 24 ↦ icosahedralCosetReCode 1 i = c)).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ heq ↦
            hc (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq⟩))
        have hk0 : (Finset.univ.filter
            (fun i : Fin 24 ↦ icosahedralCosetReCode k i = c)).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ heq ↦
            hc (heq ▸ hsub k hk i))
        rw [h1, hk0]
    have hsum_eq :
        ∑ i : Fin 24, f (((icosahedralCosetReCode k i).1 : ℝ) / 8 +
          ((icosahedralCosetReCode k i).2 : ℝ) * Real.sqrt 5 / 8) =
        ∑ i : Fin 24, f (((icosahedralCosetReCode 1 i).1 : ℝ) / 8 +
          ((icosahedralCosetReCode 1 i).2 : ℝ) * Real.sqrt 5 / 8) := by
      let S : Finset (ℤ × ℤ) := Finset.univ.image (icosahedralCosetReCode 1)
      have hmemk : ∀ i : Fin 24, icosahedralCosetReCode k i ∈ S := by
        have hsub : ∀ (k' : Fin 5), k' ≠ 0 →
            ∀ j : Fin 24, icosahedralCosetReCode k' j ∈
              Finset.univ.image (icosahedralCosetReCode 1) := by decide
        exact hsub k hk
      let g : ℤ × ℤ → M := fun c ↦ f ((c.1 : ℝ) / 8 + (c.2 : ℝ) * Real.sqrt 5 / 8)
      change ∑ i : Fin 24, g (icosahedralCosetReCode k i) =
        ∑ i : Fin 24, g (icosahedralCosetReCode 1 i)
      rw [← Finset.sum_fiberwise_of_maps_to (g := icosahedralCosetReCode k) (t := S)
            (fun i _ ↦ hmemk i),
          ← Finset.sum_fiberwise_of_maps_to (g := icosahedralCosetReCode 1) (t := S)
            (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hfk : ∑ i ∈ Finset.univ.filter (fun i : Fin 24 ↦ icosahedralCosetReCode k i = c),
          g (icosahedralCosetReCode k i) =
          (Finset.univ.filter (fun i : Fin 24 ↦ icosahedralCosetReCode k i = c)).card • g c := by
        rw [Finset.sum_congr rfl (fun i hi ↦ congrArg g (Finset.mem_filter.mp hi).2),
          Finset.sum_const]
      have hf1 : ∑ i ∈ Finset.univ.filter (fun i : Fin 24 ↦ icosahedralCosetReCode 1 i = c),
          g (icosahedralCosetReCode 1 i) =
          (Finset.univ.filter (fun i : Fin 24 ↦ icosahedralCosetReCode 1 i = c)).card • g c := by
        rw [Finset.sum_congr rfl (fun i hi ↦ congrArg g (Finset.mem_filter.mp hi).2),
          Finset.sum_const]
      rw [hfk, hf1, hcnt c]
    rw [← hk1, ← Equiv.sum_comp fin24EquivBinaryTetrahedral,
      ← Equiv.sum_comp fin24EquivBinaryTetrahedral]
    simpa only [heval] using hsum_eq
  have hk0 : ∑ t : binaryTetrahedralSubgroup,
      f ((binaryIcosahedralEquiv (t, 0) : unitary ℍ[ℝ]) : ℍ[ℝ]).re =
      f 1 + f (-1) + 6 • f 0 + 8 • f (1 / 2) + 8 • f (-1 / 2) := by
    have h0 : ∀ t : binaryTetrahedralSubgroup,
        ((binaryIcosahedralEquiv (t, 0) : unitary ℍ[ℝ]) : ℍ[ℝ]).re = (t.val : ℍ[ℝ]).re := fun t ↦ by
      simp [coe_binaryIcosahedralEquiv]
    simp_rw [h0]
    exact sum_binaryTetrahedralSubgroup_re f
  rw [hk0, hk1, hcoset 2 (by decide), hcoset 3 (by decide), hcoset 4 (by decide)]
  simp only [show (30 : ℕ) = 6 + 6 + 6 + 6 + 6 by rfl,
    show (20 : ℕ) = 8 + 3 + 3 + 3 + 3 by rfl,
    show (12 : ℕ) = 3 + 3 + 3 + 3 by rfl, add_nsmul]
  ac_rfl

/-- Trigonometric form of the real-part summation over `binaryIcosahedralSubgroup`. -/
theorem sum_binaryIcosahedralSubgroup_re_cos {M : Type*} [AddCommMonoid M] (f : ℝ → M) :
    ∑ g : binaryIcosahedralSubgroup, f ((g.val : ℍ[ℝ]).re) =
      f 1 + f (-1) + 30 • f (Real.cos (Real.pi / 2)) +
        20 • f (Real.cos (Real.pi / 3)) + 20 • f (Real.cos (2 * Real.pi / 3)) +
        12 • f (Real.cos (Real.pi / 5)) + 12 • f (Real.cos (4 * Real.pi / 5)) +
        12 • f (Real.cos (2 * Real.pi / 5)) + 12 • f (Real.cos (3 * Real.pi / 5)) := by
  rw [Real.cos_pi_div_two, Real.cos_pi_div_three, Real.cos_pi_div_five, cos_two_pi_div_five,
    show Real.cos (2 * Real.pi / 3) = -1 / 2 by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring,
    show Real.cos (4 * Real.pi / 5) = -((1 + Real.sqrt 5) / 4) by
      rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_five],
    show Real.cos (3 * Real.pi / 5) = -((Real.sqrt 5 - 1) / 4) by
      rw [show 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring, Real.cos_pi_sub,
        cos_two_pi_div_five]]
  exact sum_binaryIcosahedralSubgroup_re f

end Quaternion
end
