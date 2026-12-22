module

public import PaperLib.Algebra.Lie.DiagonalWeight.Basic
public import PaperLib.Algebra.Lie.OptimalSubalgebra
public import TauCeti.Algebra.Lie.InnerAutomorphism

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Inner Adjoint Automorphisms and Optimal Systems for Diagonal-Weight Lie Algebras

This module constructs the inner adjoint automorphisms of `LieAlgebra.DiagonalWeight R w` and
classifies its one-dimensional Lie subalgebras up to inner adjoint conjugacy:

1. **Automorphism subgroup closure**: `LieSubalgebra.autSubgroupClosure S` realizes the smallest
   automorphism subgroup (`LieSubalgebra.IsAutSubgroup`) containing `S`.
2. **Shift automorphisms and nilpotent adjoint exponentials**: over `[CommRing R]`,
   `DiagonalWeight.shiftAllAut w v` sends `x ↦ ⟨fun i ↦ x.ab i + v i * w i * x.scale, x.scale⟩`
   and `DiagonalWeight.shiftAut w i s := shiftAllAut w (Pi.single i (-s))` sends `scaleGen w` to
   `scaleGen w - (s * w i) • abGen w i`. Every element with `scale = 0` has square-zero adjoint
   action (`ad_abGen_sq_eq_zero`), and over `[Algebra ℚ R]`, `shiftAut w i s` equals
   `TauCeti.expAd (-s • abGen w i)` (`shiftAut_eq_expAd`).
3. **Real scaling automorphisms and inner adjoint subgroup**: over `ℝ`,
   `DiagonalWeight.scaleAut w s` scales `ab i` by `Real.exp (w i * s)` with `s = 0` derivative
   `-⁅scaleGen w, x⁆` (`hasDerivAt_scaleAut_ab`, `hasDerivAt_scaleAut_scale`). The composite set
   `DiagonalWeight.adjointAutGroup w` is an automorphism subgroup equal to the closure of
   `{shiftAut w i s | i, s} ∪ {scaleAut w s | s}` (`adjointAutGroup_eq_autSubgroupClosure`).
4. **Stratum decomposition and `5`-dimensional optimal system**: `diagonalWeight4OptimalSet w`
   forms a five-family Ovsiannikov optimal one-dimensional system for `w : Fin 4 → ℝ` with
   `0 < w 0`, `0 < w 1`, `w 2 = w 1`, `w 3 = 0` (`isOptimalOneDimSystem_diagonalWeight4`,
   `isOptimalSubalgebraSystem_diagonalWeight4`), witnessed on `![1, 2, 2, 0]` and `![1, 1, 1, 0]`
   alongside a redundancy refutation (`not_isOptimalOneDimSystem_insert_abGen0_two`).

## Main declarations

* `LieSubalgebra.autSubgroupClosure`, `LieSubalgebra.isAutSubgroup_autSubgroupClosure`,
  `LieSubalgebra.subset_autSubgroupClosure`, `LieSubalgebra.autSubgroupClosure_minimal`.
* `LieAlgebra.DiagonalWeight.shiftAllAut`, `LieAlgebra.DiagonalWeight.shiftAut`,
  `LieAlgebra.DiagonalWeight.ad_abGen_sq_eq_zero`, `LieAlgebra.DiagonalWeight.shiftAllAut_eq_expAd`,
  `LieAlgebra.DiagonalWeight.shiftAut_eq_expAd`.
* `LieAlgebra.DiagonalWeight.scaleAut`, `LieAlgebra.DiagonalWeight.hasDerivAt_scaleAut_ab`,
  `LieAlgebra.DiagonalWeight.hasDerivAt_scaleAut_scale`,
  `LieAlgebra.DiagonalWeight.hasDerivAt_shiftAut_ab`,
  `LieAlgebra.DiagonalWeight.hasDerivAt_shiftAut_scale`,
  `LieAlgebra.DiagonalWeight.adjointAutGroup`,
  `LieAlgebra.DiagonalWeight.isAutSubgroup_adjointAutGroup`,
  `LieAlgebra.DiagonalWeight.adjointAutGroup_eq_autSubgroupClosure`.
* `LieAlgebra.DiagonalWeight.exists_mem_adjointAutGroup_scale_one`,
  `LieAlgebra.DiagonalWeight.eq_of_mem_adjointAutGroup_smul_scale_one`,
  `LieAlgebra.DiagonalWeight.exists_mem_adjointAutGroup_smul_iff_of_scale_eq_zero`,
  `LieAlgebra.DiagonalWeight.areConjugateUnder_adjointAutGroup_iff_of_scale_eq_zero`,
  `LieAlgebra.DiagonalWeight.not_areConjugateUnder_adjointAutGroup_of_scale`.
* `LieAlgebra.DiagonalWeight.diagonalWeight4OptimalSet`,
  `LieAlgebra.DiagonalWeight.isOptimalOneDimSystem_diagonalWeight4`,
  `LieAlgebra.DiagonalWeight.isOptimalSubalgebraSystem_diagonalWeight4`,
  `LieAlgebra.DiagonalWeight.isOptimalOneDimSystem_diagonalWeight4_distinct`,
  `LieAlgebra.DiagonalWeight.isOptimalOneDimSystem_diagonalWeight4_equal`,
  `LieAlgebra.DiagonalWeight.not_isOptimalOneDimSystem_insert_abGen0_two`.

## References

* Rohollah Bakhshandeh-Chamazkoti, Mohsen Alipour, *Lie symmetries reduction and spectral
  methods on the fractional two-dimensional heat equation*, arXiv:2204.08028 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The smallest automorphism subgroup (`IsAutSubgroup`) of `L ≃ₗ⁅R⁆ L` containing `S`. -/
def autSubgroupClosure (S : Set (L ≃ₗ⁅R⁆ L)) : Set (L ≃ₗ⁅R⁆ L) :=
  sInf { G : Set (L ≃ₗ⁅R⁆ L) | IsAutSubgroup G ∧ S ⊆ G }

theorem autSubgroupClosure_def (S : Set (L ≃ₗ⁅R⁆ L)) :
    autSubgroupClosure S = sInf { G : Set (L ≃ₗ⁅R⁆ L) | IsAutSubgroup G ∧ S ⊆ G } := rfl

@[simp, grind =] theorem mem_autSubgroupClosure_iff {S : Set (L ≃ₗ⁅R⁆ L)} {g : L ≃ₗ⁅R⁆ L} :
    g ∈ autSubgroupClosure S ↔ ∀ G : Set (L ≃ₗ⁅R⁆ L), IsAutSubgroup G → S ⊆ G → g ∈ G := by
  simp [autSubgroupClosure]

/-- The automorphism subgroup closure of any set `S` is an automorphism subgroup. -/
theorem isAutSubgroup_autSubgroupClosure (S : Set (L ≃ₗ⁅R⁆ L)) :
    IsAutSubgroup (autSubgroupClosure S) :=
  ⟨mem_autSubgroupClosure_iff.mpr fun _ hG _ ↦ hG.refl_mem,
    fun _ hg ↦ mem_autSubgroupClosure_iff.mpr fun G hG hSG ↦
      hG.symm_mem (mem_autSubgroupClosure_iff.mp hg G hG hSG),
    fun _ hg _ hh ↦ mem_autSubgroupClosure_iff.mpr fun G hG hSG ↦
      hG.trans_mem (mem_autSubgroupClosure_iff.mp hg G hG hSG)
        (mem_autSubgroupClosure_iff.mp hh G hG hSG)⟩

/-- Every generator set `S` is contained in `autSubgroupClosure S`. -/
theorem subset_autSubgroupClosure (S : Set (L ≃ₗ⁅R⁆ L)) : S ⊆ autSubgroupClosure S :=
  fun _ hg ↦ mem_autSubgroupClosure_iff.mpr fun _ _ hSG ↦ hSG hg

/-- `autSubgroupClosure S` is contained in every automorphism subgroup containing `S`. -/
theorem autSubgroupClosure_minimal {S G : Set (L ≃ₗ⁅R⁆ L)} (hG : IsAutSubgroup G) (hSG : S ⊆ G) :
    autSubgroupClosure S ⊆ G := fun _ hg ↦ mem_autSubgroupClosure_iff.mp hg G hG hSG

/-- An automorphism subgroup `G` equals `autSubgroupClosure S` iff `S ⊆ G` and every automorphism
subgroup containing `S` contains `G`. -/
theorem eq_autSubgroupClosure_iff {S G : Set (L ≃ₗ⁅R⁆ L)} (hG : IsAutSubgroup G) :
    G = autSubgroupClosure S ↔ S ⊆ G ∧ ∀ H : Set (L ≃ₗ⁅R⁆ L), IsAutSubgroup H → S ⊆ H → G ⊆ H :=
  ⟨by
      rintro rfl
      exact ⟨subset_autSubgroupClosure S, fun _ hH hSH ↦ autSubgroupClosure_minimal hH hSH⟩,
    fun ⟨hSG, hmin⟩ ↦ Set.Subset.antisymm
      (fun _ hx ↦ mem_autSubgroupClosure_iff.mpr fun H hH hSH ↦ hmin H hH hSH hx)
      (autSubgroupClosure_minimal hG hSG)⟩

end LieSubalgebra

namespace LieAlgebra.DiagonalWeight

/-! ### Shift automorphisms and nilpotent adjoint exponentials over commutative rings -/

section ShiftAutomorphisms

variable {R : Type*} {n : ℕ} [CommRing R]

/-- Multi-coordinate abelian shift automorphism of `DiagonalWeight R w` sending
`x ↦ ⟨fun i ↦ x.ab i + v i * w i * x.scale, x.scale⟩`. -/
def shiftAllAut (w : Fin n → R) (v : Fin n → R) : DiagonalWeight R w ≃ₗ⁅R⁆ DiagonalWeight R w where
  toFun x := ⟨fun i ↦ x.ab i + v i * w i * x.scale, x.scale⟩
  invFun x := ⟨fun i ↦ x.ab i - v i * w i * x.scale, x.scale⟩
  left_inv x := by ext i <;> simp
  right_inv x := by ext i <;> simp
  map_add' x y := by ext i <;> simp; ring
  map_smul' r x := by ext i <;> simp; ring
  map_lie' {x y} := by ext i <;> simp; ring

theorem shiftAllAut_def (w : Fin n → R) (v : Fin n → R) (x : DiagonalWeight R w) :
    shiftAllAut w v x = ⟨fun i ↦ x.ab i + v i * w i * x.scale, x.scale⟩ := rfl

@[simp, grind =] theorem shiftAllAut_ab (w : Fin n → R) (v : Fin n → R)
    (x : DiagonalWeight R w) (i : Fin n) :
    (shiftAllAut w v x).ab i = x.ab i + v i * w i * x.scale := rfl

@[simp, grind =] theorem shiftAllAut_scale (w : Fin n → R) (v : Fin n → R)
    (x : DiagonalWeight R w) : (shiftAllAut w v x).scale = x.scale := rfl

@[simp] theorem shiftAllAut_zero (w : Fin n → R) : shiftAllAut w 0 = LieEquiv.refl := by
  ext x i <;> simp

@[simp] theorem shiftAllAut_symm (w : Fin n → R) (v : Fin n → R) :
    (shiftAllAut w v).symm = shiftAllAut w (-v) := by
  ext x i
  · change x.ab i - v i * w i * x.scale = _; simp [sub_eq_add_neg]
  · rfl

/-- Addition of shift vectors corresponds to composition of `shiftAllAut`. -/
theorem shiftAllAut_add (w : Fin n → R) (u v : Fin n → R) :
    shiftAllAut w (u + v) = (shiftAllAut w u).trans (shiftAllAut w v) := by ext x i <;> simp; ring

/-- Every element with zero scaling coordinate is fixed by `shiftAllAut`. -/
theorem shiftAllAut_of_scale_eq_zero (w : Fin n → R) (v : Fin n → R) {x : DiagonalWeight R w}
    (hx : x.scale = 0) : shiftAllAut w v x = x := by ext i <;> simp [hx]

/-- Every abelian ideal generator `abGen w i` is fixed by `shiftAllAut w v`. -/
theorem shiftAllAut_abGen (w : Fin n → R) (v : Fin n → R) (i : Fin n) :
    shiftAllAut w v (abGen w i) = abGen w i := shiftAllAut_of_scale_eq_zero w v (abGen_scale w i)

/-- Action of `shiftAllAut w v` on `scaleGen w`. -/
theorem shiftAllAut_scaleGen (w : Fin n → R) (v : Fin n → R) :
    shiftAllAut w v (scaleGen w) = scaleGen w + ∑ i : Fin n, (v i * w i) • abGen w i := by
  simpa [add_comm] using eq_sum_abGen_add_scaleGen w (shiftAllAut w v (scaleGen w))

/-- Elementary coordinate shift automorphism `shiftAllAut w (Pi.single i (-s))`, sending
`scaleGen w` to `scaleGen w - (s * w i) • abGen w i`. -/
def shiftAut (w : Fin n → R) (i : Fin n) (s : R) : DiagonalWeight R w ≃ₗ⁅R⁆ DiagonalWeight R w :=
  shiftAllAut w (Pi.single i (-s))

theorem shiftAut_def (w : Fin n → R) (i : Fin n) (s : R) :
    shiftAut w i s = shiftAllAut w (Pi.single i (-s)) := rfl

@[simp, grind =] theorem shiftAut_ab_self (w : Fin n → R) (i : Fin n) (s : R)
    (x : DiagonalWeight R w) : (shiftAut w i s x).ab i = x.ab i - s * w i * x.scale := by
  simp [shiftAut_def, sub_eq_add_neg]

@[simp, grind =] theorem shiftAut_scale (w : Fin n → R) (i : Fin n) (s : R)
    (x : DiagonalWeight R w) : (shiftAut w i s x).scale = x.scale := rfl

@[simp] theorem shiftAut_zero (w : Fin n → R) (i : Fin n) : shiftAut w i 0 = LieEquiv.refl := by
  simp [shiftAut_def]

@[simp] theorem shiftAut_symm (w : Fin n → R) (i : Fin n) (s : R) :
    (shiftAut w i s).symm = shiftAut w i (-s) := by simp [shiftAut_def, ← Pi.single_neg]

/-- Off-axis coordinates `j ≠ i` are preserved by `shiftAut w i s`. -/
theorem shiftAut_ab_of_ne (w : Fin n → R) {i j : Fin n} (hij : j ≠ i) (s : R)
    (x : DiagonalWeight R w) : (shiftAut w i s x).ab j = x.ab j := by
  simp [shiftAut_def, Pi.single_eq_of_ne hij]

/-- One-parameter additivity of `shiftAut w i`. -/
theorem shiftAut_add (w : Fin n → R) (i : Fin n) (s t : R) :
    shiftAut w i (s + t) = (shiftAut w i s).trans (shiftAut w i t) := by
  rw [shiftAut_def, shiftAut_def, shiftAut_def, ← shiftAllAut_add, neg_add, Pi.single_add]

/-- Every abelian ideal generator `abGen w j` is fixed by `shiftAut w i s`. -/
theorem shiftAut_abGen (w : Fin n → R) (i j : Fin n) (s : R) :
    shiftAut w i s (abGen w j) = abGen w j := shiftAllAut_abGen w _ j

/-- Action of `shiftAut w i s` on `scaleGen w`. -/
theorem shiftAut_scaleGen (w : Fin n → R) (i : Fin n) (s : R) :
    shiftAut w i s (scaleGen w) = scaleGen w - (s * w i) • abGen w i := by
  ext j
  · by_cases hj : j = i
    · subst hj; simp
    · rw [shiftAut_ab_of_ne w hj]; simp [Pi.single_eq_of_ne hj]
  · simp

/-- Any automorphism subgroup containing all `shiftAut w i s` contains every `shiftAllAut w v`. -/
theorem shiftAllAut_mem_of_isAutSubgroup {w : Fin n → R}
    {G : Set (DiagonalWeight R w ≃ₗ⁅R⁆ DiagonalWeight R w)}
    (hG : LieSubalgebra.IsAutSubgroup G) (hshift : ∀ (i : Fin n) (s : R), shiftAut w i s ∈ G)
    (v : Fin n → R) : shiftAllAut w v ∈ G := by
  have hfin : ∀ s : Finset (Fin n), shiftAllAut w (∑ i ∈ s, Pi.single i (v i)) ∈ G := by
    intro s; classical
    refine Finset.induction_on s (by simpa using hG.refl_mem) fun i t hit ih ↦ ?_
    rw [Finset.sum_insert hit, shiftAllAut_add]
    exact hG.trans_mem (by simpa [shiftAut_def] using hshift i (-v i)) ih
  have hv : (∑ i : Fin n, Pi.single i (v i)) = v := by ext j; simp [Pi.single_apply]
  simpa [hv] using hfin Finset.univ

/-- Any element `x : DiagonalWeight R w` with `x.scale = 0` has square-zero adjoint action. -/
theorem ad_sq_eq_zero_of_scale_eq_zero {w : Fin n → R} {x : DiagonalWeight R w}
    (hx : x.scale = 0) : (LieAlgebra.ad R (DiagonalWeight R w) x) ^ 2 = 0 := by
  ext y i <;> simp [sq, hx]

/-- For every `i` and `s : R`, `ad R (DiagonalWeight R w) (-s • abGen w i)` squares to `0`. -/
theorem ad_abGen_sq_eq_zero (w : Fin n → R) (i : Fin n) (s : R) :
    (LieAlgebra.ad R (DiagonalWeight R w) (-s • abGen w i)) ^ 2 = 0 :=
  ad_sq_eq_zero_of_scale_eq_zero (by simp)

/-- Every element of `DiagonalWeight R w` with `scale = 0` is `ad`-nilpotent. -/
theorem isNilpotent_ad_of_scale_eq_zero {w : Fin n → R} {x : DiagonalWeight R w}
    (hx : x.scale = 0) : IsNilpotent (LieAlgebra.ad R (DiagonalWeight R w) x) :=
  ⟨2, ad_sq_eq_zero_of_scale_eq_zero hx⟩

/-- Nilpotency of `ad R (DiagonalWeight R w) (-s • abGen w i)`. -/
theorem isNilpotent_ad_neg_smul_abGen (w : Fin n → R) (i : Fin n) (s : R) :
    IsNilpotent (LieAlgebra.ad R (DiagonalWeight R w) (-s • abGen w i)) :=
  ⟨2, ad_abGen_sq_eq_zero w i s⟩

end ShiftAutomorphisms

section ExpAd

variable {R : Type*} {n : ℕ} [CommRing R] [Algebra ℚ R]

/-- Over any `ℚ`-algebra `R`, `shiftAllAut w v` equals `TauCeti.expAd ⟨v, 0⟩`. -/
theorem shiftAllAut_eq_expAd (w : Fin n → R) (v : Fin n → R) :
    let : LieAlgebra ℚ (DiagonalWeight R w) := TauCeti.ratLieAlgebra R (DiagonalWeight R w)
    shiftAllAut w v =
      TauCeti.expAd (K := R) (⟨v, 0⟩ : DiagonalWeight R w)
        (isNilpotent_ad_of_scale_eq_zero
          (x := (⟨v, 0⟩ : DiagonalWeight R w)) rfl).exists_pow_apply_eq_zero := by
  let : LieAlgebra ℚ (DiagonalWeight R w) := TauCeti.ratLieAlgebra R (DiagonalWeight R w)
  ext y i
  · rw [TauCeti.expAd_apply_of_lie_lie_eq_zero _ (by ext j <;> simp)]; simp; ring
  · rw [TauCeti.expAd_apply_of_lie_lie_eq_zero _ (by ext j <;> simp)]; simp

/-- Over any `ℚ`-algebra `R`, `shiftAut w i s` equals `TauCeti.expAd (-s • abGen w i)`. -/
theorem shiftAut_eq_expAd (w : Fin n → R) (i : Fin n) (s : R) :
    let : LieAlgebra ℚ (DiagonalWeight R w) := TauCeti.ratLieAlgebra R (DiagonalWeight R w)
    shiftAut w i s =
      TauCeti.expAd (K := R) (-s • abGen w i)
        (isNilpotent_ad_neg_smul_abGen w i s).exists_pow_apply_eq_zero := by
  let : LieAlgebra ℚ (DiagonalWeight R w) := TauCeti.ratLieAlgebra R (DiagonalWeight R w)
  have heq : (-s • abGen w i : DiagonalWeight R w) = ⟨Pi.single i (-s), 0⟩ := by
    ext j
    · by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    · simp
  rw [shiftAut_def, shiftAllAut_eq_expAd]; simp only [heq]

end ExpAd

/-! ### Real scaling automorphisms, derivatives, and the inner adjoint group -/

section RealAdjointGroup

variable {n : ℕ}

/-- One-parameter real diagonal scaling automorphism sending
`x ↦ ⟨fun i ↦ Real.exp (w i * s) * x.ab i, x.scale⟩`. -/
noncomputable def scaleAut (w : Fin n → ℝ) (s : ℝ) :
    DiagonalWeight ℝ w ≃ₗ⁅ℝ⁆ DiagonalWeight ℝ w where
  toFun x := ⟨fun i ↦ Real.exp (w i * s) * x.ab i, x.scale⟩
  invFun x := ⟨fun i ↦ Real.exp (-(w i * s)) * x.ab i, x.scale⟩
  left_inv x := by
    ext i
    · simp [← mul_assoc, ← Real.exp_add]
    · rfl
  right_inv x := by
    ext i
    · simp [← mul_assoc, ← Real.exp_add]
    · rfl
  map_add' x y := by ext i <;> simp [mul_add]
  map_smul' r x := by ext i <;> simp; ring
  map_lie' {x y} := by ext i <;> simp; ring

theorem scaleAut_def (w : Fin n → ℝ) (s : ℝ) (x : DiagonalWeight ℝ w) :
    scaleAut w s x = ⟨fun i ↦ Real.exp (w i * s) * x.ab i, x.scale⟩ := rfl

@[simp, grind =] theorem scaleAut_ab (w : Fin n → ℝ) (s : ℝ) (x : DiagonalWeight ℝ w) (i : Fin n) :
    (scaleAut w s x).ab i = Real.exp (w i * s) * x.ab i := rfl

@[simp, grind =] theorem scaleAut_scale (w : Fin n → ℝ) (s : ℝ) (x : DiagonalWeight ℝ w) :
    (scaleAut w s x).scale = x.scale := rfl

@[simp] theorem scaleAut_zero (w : Fin n → ℝ) : scaleAut w 0 = LieEquiv.refl := by
  ext x i <;> simp

@[simp] theorem scaleAut_symm (w : Fin n → ℝ) (s : ℝ) :
    (scaleAut w s).symm = scaleAut w (-s) := by
  ext x i
  · change Real.exp (-(w i * s)) * x.ab i = _; simp
  · rfl

/-- One-parameter group law for `scaleAut w`. -/
theorem scaleAut_add (w : Fin n → ℝ) (s t : ℝ) :
    scaleAut w (s + t) = (scaleAut w s).trans (scaleAut w t) := by
  ext x i
  · simp [mul_add, Real.exp_add]; ring
  · rfl

/-- Action of `scaleAut w s` on `abGen w i`. -/
theorem scaleAut_abGen (w : Fin n → ℝ) (s : ℝ) (i : Fin n) :
    scaleAut w s (abGen w i) = Real.exp (w i * s) • abGen w i := by
  ext j
  · by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  · simp

/-- `scaleAut w s` fixes `scaleGen w`. -/
theorem scaleAut_scaleGen (w : Fin n → ℝ) (s : ℝ) :
    scaleAut w s (scaleGen w) = scaleGen w := by ext i <;> simp

/-- Derivative at `s = 0` of `(scaleAut w s x).ab i` equals `(-⁅scaleGen w, x⁆).ab i`. -/
theorem hasDerivAt_scaleAut_ab (w : Fin n → ℝ) (x : DiagonalWeight ℝ w) (i : Fin n) :
    HasDerivAt (fun s ↦ (scaleAut w s x).ab i) ((-⁅scaleGen w, x⁆).ab i) 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (w i)).exp.mul_const (x.ab i))

/-- Derivative at `s = 0` of `(scaleAut w s x).scale` equals `(-⁅scaleGen w, x⁆).scale`. -/
theorem hasDerivAt_scaleAut_scale (w : Fin n → ℝ) (x : DiagonalWeight ℝ w) :
    HasDerivAt (fun s ↦ (scaleAut w s x).scale) ((-⁅scaleGen w, x⁆).scale) 0 := by
  simpa using hasDerivAt_const (0 : ℝ) x.scale

/-- Derivative at `s = 0` of `(shiftAut w i s x).ab j` equals `(-⁅abGen w i, x⁆).ab j`. -/
theorem hasDerivAt_shiftAut_ab (w : Fin n → ℝ) (i j : Fin n) (x : DiagonalWeight ℝ w) :
    HasDerivAt (fun s ↦ (shiftAut w i s x).ab j) ((-⁅abGen w i, x⁆).ab j) 0 := by
  by_cases hj : j = i
  · subst hj
    simpa [mul_assoc] using (hasDerivAt_const (0 : ℝ) (x.ab j)).fun_sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (w j * x.scale))
  · simp only [shiftAut_ab_of_ne w hj]
    simpa [Pi.single_eq_of_ne hj] using hasDerivAt_const (0 : ℝ) (x.ab j)

/-- Derivative at `s = 0` of `(shiftAut w i s x).scale` equals `(-⁅abGen w i, x⁆).scale`. -/
theorem hasDerivAt_shiftAut_scale (w : Fin n → ℝ) (i : Fin n) (x : DiagonalWeight ℝ w) :
    HasDerivAt (fun s ↦ (shiftAut w i s x).scale) ((-⁅abGen w i, x⁆).scale) 0 := by
  simpa using hasDerivAt_const (0 : ℝ) x.scale

/-- The inner adjoint automorphism group of `DiagonalWeight ℝ w`, consisting of all composites
`(scaleAut w s).trans (shiftAllAut w v)` for `s : ℝ` and `v : Fin n → ℝ`. -/
def adjointAutGroup (w : Fin n → ℝ) : Set (DiagonalWeight ℝ w ≃ₗ⁅ℝ⁆ DiagonalWeight ℝ w) :=
  { g | ∃ (s : ℝ) (v : Fin n → ℝ), (scaleAut w s).trans (shiftAllAut w v) = g }

theorem adjointAutGroup_def (w : Fin n → ℝ) :
    adjointAutGroup w =
      { g | ∃ (s : ℝ) (v : Fin n → ℝ), (scaleAut w s).trans (shiftAllAut w v) = g } := rfl

@[simp, grind =] theorem mem_adjointAutGroup_iff {w : Fin n → ℝ}
    {g : DiagonalWeight ℝ w ≃ₗ⁅ℝ⁆ DiagonalWeight ℝ w} :
    g ∈ adjointAutGroup w ↔
      ∃ (s : ℝ) (v : Fin n → ℝ), (scaleAut w s).trans (shiftAllAut w v) = g := Iff.rfl

/-- Every composite `(scaleAut w s).trans (shiftAllAut w v)` lies in `adjointAutGroup w`. -/
theorem scaleAut_trans_shiftAllAut_mem_adjointAutGroup (w : Fin n → ℝ) (s : ℝ) (v : Fin n → ℝ) :
    (scaleAut w s).trans (shiftAllAut w v) ∈ adjointAutGroup w := ⟨s, v, rfl⟩

/-- Every multi-coordinate shift `shiftAllAut w v` lies in `adjointAutGroup w`. -/
theorem shiftAllAut_mem_adjointAutGroup (w : Fin n → ℝ) (v : Fin n → ℝ) :
    shiftAllAut w v ∈ adjointAutGroup w := ⟨0, v, by ext x i <;> simp⟩

/-- Every elementary coordinate shift `shiftAut w i s` lies in `adjointAutGroup w`. -/
theorem shiftAut_mem_adjointAutGroup (w : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    shiftAut w i s ∈ adjointAutGroup w := shiftAllAut_mem_adjointAutGroup w (Pi.single i (-s))

/-- Every diagonal scaling automorphism `scaleAut w s` lies in `adjointAutGroup w`. -/
theorem scaleAut_mem_adjointAutGroup (w : Fin n → ℝ) (s : ℝ) :
    scaleAut w s ∈ adjointAutGroup w := ⟨s, 0, by ext x i <;> simp⟩

/-- Every automorphism in `adjointAutGroup w` preserves the scaling coordinate. -/
theorem scale_apply_of_mem_adjointAutGroup {w : Fin n → ℝ}
    {g : DiagonalWeight ℝ w ≃ₗ⁅ℝ⁆ DiagonalWeight ℝ w} (hg : g ∈ adjointAutGroup w)
    (x : DiagonalWeight ℝ w) : (g x).scale = x.scale := by obtain ⟨_, _, rfl⟩ := hg; simp

/-- Composition formula for `(scaleAut w s₁).trans (shiftAllAut w v₁)` and
`(scaleAut w s₂).trans (shiftAllAut w v₂)`. -/
theorem scaleAut_trans_shiftAllAut_trans (w : Fin n → ℝ) (s₁ s₂ : ℝ) (v₁ v₂ : Fin n → ℝ) :
    ((scaleAut w s₁).trans (shiftAllAut w v₁)).trans ((scaleAut w s₂).trans (shiftAllAut w v₂)) =
      (scaleAut w (s₁ + s₂)).trans
        (shiftAllAut w (fun i ↦ Real.exp (w i * s₂) * v₁ i + v₂ i)) := by
  ext x i
  · simp [mul_add, Real.exp_add]; ring
  · rfl

/-- `adjointAutGroup w` is an automorphism subgroup of `DiagonalWeight ℝ w`. -/
theorem isAutSubgroup_adjointAutGroup (w : Fin n → ℝ) :
    LieSubalgebra.IsAutSubgroup (adjointAutGroup w) :=
  ⟨⟨0, 0, by ext x i <;> simp⟩,
    by
      rintro _ ⟨s, v, rfl⟩
      refine ⟨-s, fun i ↦ -(Real.exp (-(w i * s)) * v i), ?_⟩
      ext x i
      · simp; ring
      · simp,
    by
      rintro _ ⟨s₁, v₁, rfl⟩ _ ⟨s₂, v₂, rfl⟩
      exact ⟨s₁ + s₂, fun i ↦ Real.exp (w i * s₂) * v₁ i + v₂ i,
        (scaleAut_trans_shiftAllAut_trans w s₁ s₂ v₁ v₂).symm⟩⟩

/-- `adjointAutGroup w` equals the closure under `LieEquiv.refl`, `.symm`, and `.trans` of
`{shiftAut w i s | i, s} ∪ {scaleAut w s | s}`. -/
theorem adjointAutGroup_eq_autSubgroupClosure (w : Fin n → ℝ) :
    adjointAutGroup w =
      LieSubalgebra.autSubgroupClosure
        ({ g | ∃ (i : Fin n) (s : ℝ), shiftAut w i s = g } ∪
          { g | ∃ s : ℝ, scaleAut w s = g }) := by
  rw [LieSubalgebra.eq_autSubgroupClosure_iff (isAutSubgroup_adjointAutGroup w)]
  refine ⟨?_, fun H hH hSH ↦ ?_⟩
  · rintro g (⟨i, s, rfl⟩ | ⟨s, rfl⟩)
    · exact shiftAut_mem_adjointAutGroup w i s
    · exact scaleAut_mem_adjointAutGroup w s
  · rintro _ ⟨s, v, rfl⟩
    exact hH.trans_mem (hSH (Or.inr ⟨s, rfl⟩))
      (shiftAllAut_mem_of_isAutSubgroup hH (fun i t ↦ hSH (Or.inl ⟨i, t, rfl⟩)) v)

end RealAdjointGroup

/-! ### General stratum decomposition of one-dimensional subalgebras over `ℝ` -/

section StratumDecomposition

variable {n : ℕ}

/-- Every `x : DiagonalWeight ℝ w` with `x.scale ≠ 0` is mapped by `adjointAutGroup w` to
`x.scale • y` where `y.scale = 1` and `y.ab i = 0` whenever `w i ≠ 0`. -/
theorem exists_mem_adjointAutGroup_scale_one (w : Fin n → ℝ) {x : DiagonalWeight ℝ w}
    (hx : x.scale ≠ 0) :
    ∃ y : DiagonalWeight ℝ w,
      (y.scale = 1 ∧ ∀ i : Fin n, w i ≠ 0 → y.ab i = 0) ∧
        ∃ g ∈ adjointAutGroup w, g x = x.scale • y := by
  classical
  let v : Fin n → ℝ := fun i ↦ if w i = 0 then 0 else -(x.ab i / (w i * x.scale))
  let y : DiagonalWeight ℝ w := ⟨fun i ↦ if w i = 0 then x.ab i / x.scale else 0, 1⟩
  refine ⟨y, ⟨rfl, fun i hi ↦ by simp [y, hi]⟩, shiftAllAut w v,
    shiftAllAut_mem_adjointAutGroup w v, ?_⟩
  ext i
  · by_cases hwi : w i = 0
    · simp [v, y, hwi, mul_div_cancel₀ _ hx]
    · simp [v, y, hwi]; field_simp [hwi, hx]; ring
  · simp [y]

/-- Uniqueness of canonical scaling-one representatives under `adjointAutGroup w`. -/
theorem eq_of_mem_adjointAutGroup_smul_scale_one {w : Fin n → ℝ} {y y' : DiagonalWeight ℝ w}
    (hy : y.scale = 1 ∧ ∀ i : Fin n, w i ≠ 0 → y.ab i = 0)
    (hy' : y'.scale = 1 ∧ ∀ i : Fin n, w i ≠ 0 → y'.ab i = 0)
    {g : DiagonalWeight ℝ w ≃ₗ⁅ℝ⁆ DiagonalWeight ℝ w} (hg : g ∈ adjointAutGroup w)
    {c : ℝ} (heq : g y = c • y') : y = y' := by
  obtain ⟨s, v, rfl⟩ := hg
  have hc1 : c = 1 := by simpa [hy.1, hy'.1] using (congrArg scale heq).symm
  subst hc1
  ext i
  · by_cases hwi : w i = 0
    · simpa [hwi, hy.1] using congrArg (fun z : DiagonalWeight ℝ w ↦ z.ab i) heq
    · rw [hy.2 i hwi, hy'.2 i hwi]
  · rw [hy.1, hy'.1]

/-- Inside the abelian ideal (`scale = 0`), conjugacy up to nonzero scaling under
`adjointAutGroup w` reduces to coordinate rescaling by `Real.exp (w i * s)`. -/
theorem exists_mem_adjointAutGroup_smul_iff_of_scale_eq_zero {w : Fin n → ℝ}
    {x y : DiagonalWeight ℝ w} (hx : x.scale = 0) (hy : y.scale = 0) :
    (∃ g ∈ adjointAutGroup w, ∃ c : ℝ, c ≠ 0 ∧ g x = c • y) ↔
      ∃ (s c : ℝ), c ≠ 0 ∧ ∀ i : Fin n, Real.exp (w i * s) * x.ab i = c * y.ab i := by
  refine ⟨?_, fun ⟨s, c, hc, hab⟩ ↦ ⟨scaleAut w s, scaleAut_mem_adjointAutGroup w s, c, hc, ?_⟩⟩
  · rintro ⟨_, ⟨s, v, rfl⟩, c, hc, hgx⟩
    exact ⟨s, c, hc, fun i ↦ by simpa [hx] using congrArg (fun z : DiagonalWeight ℝ w ↦ z.ab i) hgx⟩
  · ext i
    · exact hab i
    · simp [hx, hy]

/-- Two nonzero elements of the abelian ideal (`scale = 0`) span `adjointAutGroup w`-conjugate
lines iff `Real.exp (w i * s) * x.ab i = c * y.ab i` for some `s : ℝ` and `c ≠ 0`. -/
theorem areConjugateUnder_adjointAutGroup_iff_of_scale_eq_zero {w : Fin n → ℝ}
    {x y : DiagonalWeight ℝ w} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : x.scale = 0) (hy : y.scale = 0) :
    LieSubalgebra.AreConjugateUnder (adjointAutGroup w)
        (oneDimSubalgebra ℝ x) (oneDimSubalgebra ℝ y) ↔
      ∃ (s c : ℝ), c ≠ 0 ∧ ∀ i : Fin n, Real.exp (w i * s) * x.ab i = c * y.ab i := by
  rw [← exists_mem_adjointAutGroup_smul_iff_of_scale_eq_zero hx hy]
  constructor
  · rintro ⟨g, hg, hmap⟩; rw [map_oneDimSubalgebra] at hmap
    have hgx : g x ≠ 0 := fun h0 ↦ hx0 (g.injective (h0.trans (map_zero g).symm))
    obtain ⟨c, hc, hygx⟩ := (oneDimSubalgebra_eq_iff hgx).mp hmap
    exact ⟨g, hg, c⁻¹, inv_ne_zero hc, by rw [hygx, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
  · rintro ⟨g, hg, c, hc, hgx⟩
    refine ⟨g, hg, ?_⟩; rw [map_oneDimSubalgebra]
    exact ((oneDimSubalgebra_eq_iff hy0).mpr ⟨c, hc, hgx⟩).symm

/-- Non-conjugacy across strata: `x.scale ≠ 0` cannot map to `c • y` with `y.scale = 0`. -/
theorem not_exists_mem_adjointAutGroup_smul_of_scale {w : Fin n → ℝ}
    {x y : DiagonalWeight ℝ w} (hx : x.scale ≠ 0) (hy : y.scale = 0) :
    ¬ ∃ g ∈ adjointAutGroup w, ∃ c : ℝ, c ≠ 0 ∧ g x = c • y := by
  rintro ⟨g, hg, c, -, hgx⟩
  have hsc := congrArg scale hgx
  rw [scale_apply_of_mem_adjointAutGroup hg, smul_scale, hy, smul_zero] at hsc; exact hx hsc

/-- Non-conjugacy of one-dimensional subalgebras across strata (`x.scale ≠ 0` vs `y.scale = 0`). -/
theorem not_areConjugateUnder_adjointAutGroup_of_scale {w : Fin n → ℝ}
    {x y : DiagonalWeight ℝ w} (hx : x.scale ≠ 0) (hy : y.scale = 0) :
    ¬ LieSubalgebra.AreConjugateUnder (adjointAutGroup w)
        (oneDimSubalgebra ℝ x) (oneDimSubalgebra ℝ y) := by
  rintro ⟨g, hg, hmap⟩; rw [map_oneDimSubalgebra] at hmap
  have hgx0 : g x ≠ 0 := fun h0 ↦ hx (by
    have := scale_apply_of_mem_adjointAutGroup hg x; rwa [h0, zero_scale, eq_comm] at this)
  obtain ⟨c, hc, hygx⟩ := (oneDimSubalgebra_eq_iff hgx0).mp hmap
  exact not_exists_mem_adjointAutGroup_smul_of_scale hx hy
    ⟨g, hg, c⁻¹, inv_ne_zero hc, by rw [hygx, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

end StratumDecomposition

/-! ### Five-family optimal system for `n = 4` (`0 < w 0`, `0 < w 1`, `w 2 = w 1`, `w 3 = 0`) -/

section OptimalSystemFour

/-- Canonical five-family Ovsiannikov optimal one-dimensional vector system for `DiagonalWeight ℝ w`
(`w : Fin 4 → ℝ` with `0 < w 0`, `0 < w 1`, `w 2 = w 1`, `w 3 = 0`). -/
def diagonalWeight4OptimalSet (w : Fin 4 → ℝ) : Set (DiagonalWeight ℝ w) :=
  { x | x.scale = 1 ∧ x.ab 0 = 0 ∧ x.ab 1 = 0 ∧ x.ab 2 = 0 } ∪ {abGen w 3} ∪
  { x | x.scale = 0 ∧ x.ab 0 = 1 ∧ x.ab 1 = 0 ∧ x.ab 2 = 0 ∧
      (x.ab 3 = -1 ∨ x.ab 3 = 0 ∨ x.ab 3 = 1) } ∪
  { x | x.scale = 0 ∧ x.ab 0 = 0 ∧
      ((x.ab 1 = 1 ∧ x.ab 3 = 0) ∨ (x.ab 1 = 0 ∧ x.ab 2 = 1 ∧ x.ab 3 = 0) ∨
        (x.ab 1 ^ 2 + x.ab 2 ^ 2 = 1 ∧ x.ab 3 = 1)) } ∪
  { x | x.scale = 0 ∧ x.ab 0 = 1 ∧ (x.ab 1 ≠ 0 ∨ x.ab 2 ≠ 0) ∧
      ((w 0 = w 1 ∧ (x.ab 3 = -1 ∨ x.ab 3 = 0 ∨ x.ab 3 = 1)) ∨
        (w 0 ≠ w 1 ∧ x.ab 1 ^ 2 + x.ab 2 ^ 2 = 1)) }

theorem diagonalWeight4OptimalSet_def (w : Fin 4 → ℝ) :
    diagonalWeight4OptimalSet w =
      { x | x.scale = 1 ∧ x.ab 0 = 0 ∧ x.ab 1 = 0 ∧ x.ab 2 = 0 } ∪ {abGen w 3} ∪
      { x | x.scale = 0 ∧ x.ab 0 = 1 ∧ x.ab 1 = 0 ∧ x.ab 2 = 0 ∧
          (x.ab 3 = -1 ∨ x.ab 3 = 0 ∨ x.ab 3 = 1) } ∪
      { x | x.scale = 0 ∧ x.ab 0 = 0 ∧
          ((x.ab 1 = 1 ∧ x.ab 3 = 0) ∨ (x.ab 1 = 0 ∧ x.ab 2 = 1 ∧ x.ab 3 = 0) ∨
            (x.ab 1 ^ 2 + x.ab 2 ^ 2 = 1 ∧ x.ab 3 = 1)) } ∪
      { x | x.scale = 0 ∧ x.ab 0 = 1 ∧ (x.ab 1 ≠ 0 ∨ x.ab 2 ≠ 0) ∧
          ((w 0 = w 1 ∧ (x.ab 3 = -1 ∨ x.ab 3 = 0 ∨ x.ab 3 = 1)) ∨
            (w 0 ≠ w 1 ∧ x.ab 1 ^ 2 + x.ab 2 ^ 2 = 1)) } := rfl

@[simp, grind =] theorem mem_diagonalWeight4OptimalSet_iff (w : Fin 4 → ℝ)
    (x : DiagonalWeight ℝ w) :
    x ∈ diagonalWeight4OptimalSet w ↔
      ((((x.scale = 1 ∧ x.ab 0 = 0 ∧ x.ab 1 = 0 ∧ x.ab 2 = 0) ∨ x = abGen w 3) ∨
        (x.scale = 0 ∧ x.ab 0 = 1 ∧ x.ab 1 = 0 ∧ x.ab 2 = 0 ∧
          (x.ab 3 = -1 ∨ x.ab 3 = 0 ∨ x.ab 3 = 1))) ∨
        (x.scale = 0 ∧ x.ab 0 = 0 ∧
          ((x.ab 1 = 1 ∧ x.ab 3 = 0) ∨ (x.ab 1 = 0 ∧ x.ab 2 = 1 ∧ x.ab 3 = 0) ∨
            (x.ab 1 ^ 2 + x.ab 2 ^ 2 = 1 ∧ x.ab 3 = 1)))) ∨
      (x.scale = 0 ∧ x.ab 0 = 1 ∧ (x.ab 1 ≠ 0 ∨ x.ab 2 ≠ 0) ∧
        ((w 0 = w 1 ∧ (x.ab 3 = -1 ∨ x.ab 3 = 0 ∨ x.ab 3 = 1)) ∨
          (w 0 ≠ w 1 ∧ x.ab 1 ^ 2 + x.ab 2 ^ 2 = 1))) := Iff.rfl

private lemma ext_fin4 {w : Fin 4 → ℝ} {x y : DiagonalWeight ℝ w}
    (h0 : x.ab 0 = y.ab 0) (h1 : x.ab 1 = y.ab 1) (h2 : x.ab 2 = y.ab 2) (h3 : x.ab 3 = y.ab 3)
    (hs : x.scale = y.scale) : x = y := by
  ext i
  · fin_cases i <;> assumption
  · exact hs

/-- Every vector in `diagonalWeight4OptimalSet w` is nonzero. -/
theorem diagonalWeight4OptimalSet_ne_zero (w : Fin 4 → ℝ) :
    ∀ x ∈ diagonalWeight4OptimalSet w, x ≠ 0 := by
  rintro x ((((h1 | rfl) | h3) | h4) | h5) h0
  · exact one_ne_zero (h1.1.symm.trans (congrArg scale h0))
  · have h := congrArg (fun z : DiagonalWeight ℝ w ↦ z.ab 3) h0
    simp only [abGen_ab, Pi.single_eq_same, zero_ab, Pi.zero_apply] at h; exact one_ne_zero h
  · exact one_ne_zero (h3.2.1.symm.trans (congrArg (fun z : DiagonalWeight ℝ w ↦ z.ab 0) h0))
  · rcases h4.2.2 with ⟨hab1, -⟩ | ⟨-, hab2, -⟩ | ⟨-, hab3⟩
    · exact one_ne_zero (hab1.symm.trans (congrArg (fun z : DiagonalWeight ℝ w ↦ z.ab 1) h0))
    · exact one_ne_zero (hab2.symm.trans (congrArg (fun z : DiagonalWeight ℝ w ↦ z.ab 2) h0))
    · exact one_ne_zero (hab3.symm.trans (congrArg (fun z : DiagonalWeight ℝ w ↦ z.ab 3) h0))
  · exact one_ne_zero (h5.2.1.symm.trans (congrArg (fun z : DiagonalWeight ℝ w ↦ z.ab 0) h0))

private lemma eq_neg_one_or_one_of_abs_eq_one {u : ℝ} (hu : |u| = 1) : u = -1 ∨ u = 1 := by
  rcases abs_cases u with ⟨habs, _⟩ | ⟨habs, _⟩
  · exact Or.inr (habs.symm.trans hu)
  · exact Or.inl (by linarith)

private lemma sign_tri_eq {a b c : ℝ} (hc : 0 < c)
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1) (hab : a = c * b) : a = b := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> nlinarith

private lemma sq_add_sq_pos {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) : 0 < a ^ 2 + b ^ 2 := by
  rcases hab with h | h <;> [nlinarith [sq_pos_of_ne_zero h, sq_nonneg b];
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg a]]

private lemma family4_not_both_zero {w : Fin 4 → ℝ} {y : DiagonalWeight ℝ w}
    (hy : (y.ab 1 = 1 ∧ y.ab 3 = 0) ∨ (y.ab 1 = 0 ∧ y.ab 2 = 1 ∧ y.ab 3 = 0) ∨
      (y.ab 1 ^ 2 + y.ab 2 ^ 2 = 1 ∧ y.ab 3 = 1)) : y.ab 1 ≠ 0 ∨ y.ab 2 ≠ 0 := by
  rcases hy with ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨hsq, -⟩
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · by_contra! h0; nlinarith [h0.1, h0.2]

private lemma exists_ab0_ab3_norm {w₀ a₀ a₃ : ℝ} (hw0 : 0 < w₀) (ha0 : a₀ ≠ 0) :
    ∃ s c : ℝ, c ≠ 0 ∧ Real.exp (w₀ * s) * a₀ = c ∧
      (a₃ / c = -1 ∨ a₃ / c = 0 ∨ a₃ / c = 1) ∧ c * (a₃ / c) = a₃ := by
  by_cases ha3 : a₃ = 0
  · exact ⟨0, a₀, ha0, by simp, Or.inr (Or.inl (by simp [ha3])), by simp [ha3]⟩
  · let s : ℝ := Real.log (|a₃| / |a₀|) / w₀
    have hexp : Real.exp (w₀ * s) = |a₃| / |a₀| := by
      rw [mul_div_cancel₀ _ hw0.ne', Real.exp_log (div_pos (abs_pos.mpr ha3) (abs_pos.mpr ha0))]
    let c : ℝ := Real.exp (w₀ * s) * a₀
    have hc : c ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) ha0
    have habs : |a₃ / c| = 1 := by
      rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), hexp,
        div_mul_cancel₀ _ (abs_ne_zero.mpr ha0), div_self (abs_ne_zero.mpr ha3)]
    exact ⟨s, c, hc, rfl, (eq_neg_one_or_one_of_abs_eq_one habs).imp id Or.inr,
      mul_div_cancel₀ _ hc⟩

private lemma exists_family3 {w : Fin 4 → ℝ} (hw0 : 0 < w 0) (hw3 : w 3 = 0)
    {x : DiagonalWeight ℝ w} (hxs : x.scale = 0) (hx0 : x.ab 0 ≠ 0)
    (hx1 : x.ab 1 = 0) (hx2 : x.ab 2 = 0) :
    ∃ y ∈ diagonalWeight4OptimalSet w, ∃ g ∈ adjointAutGroup w, ∃ c : ℝ, c ≠ 0 ∧ g x = c • y := by
  obtain ⟨s, c, hc, h0, hy3, h3⟩ := exists_ab0_ab3_norm hw0 hx0 (a₃ := x.ab 3)
  refine ⟨⟨![1, 0, 0, x.ab 3 / c], 0⟩, Or.inl (Or.inl (Or.inr ⟨rfl, rfl, rfl, rfl, hy3⟩)),
    scaleAut w s, scaleAut_mem_adjointAutGroup w s, c, hc, ?_⟩
  exact ext_fin4 (by simp [h0]) (by simp [hx1]) (by simp [hx2]) (by simp [hw3, h3]) (by simp [hxs])

private lemma exists_family4 {w : Fin 4 → ℝ} (hw1 : 0 < w 1) (hw2 : w 2 = w 1) (hw3 : w 3 = 0)
    {x : DiagonalWeight ℝ w} (hxs : x.scale = 0) (hx0 : x.ab 0 = 0)
    (hx12 : x.ab 1 ≠ 0 ∨ x.ab 2 ≠ 0) :
    ∃ y ∈ diagonalWeight4OptimalSet w, ∃ g ∈ adjointAutGroup w, ∃ c : ℝ, c ≠ 0 ∧ g x = c • y := by
  by_cases hx3 : x.ab 3 = 0
  · by_cases hx1 : x.ab 1 ≠ 0
    · refine ⟨⟨![0, 1, x.ab 2 / x.ab 1, 0], 0⟩, Or.inl (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩),
        LieEquiv.refl, (isAutSubgroup_adjointAutGroup w).refl_mem, x.ab 1, hx1, ?_⟩
      exact ext_fin4 (by simp [hx0]) (by simp) (by simp [mul_div_cancel₀ _ hx1])
        (by simp [hx3]) (by simp [hxs])
    · push Not at hx1
      have hx2 : x.ab 2 ≠ 0 := hx12.resolve_left (not_not.mpr hx1)
      refine ⟨⟨![0, 0, 1, 0], 0⟩, Or.inl (Or.inr ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩),
        LieEquiv.refl, (isAutSubgroup_adjointAutGroup w).refl_mem, x.ab 2, hx2, ?_⟩
      exact ext_fin4 (by simp [hx0]) (by simp [hx1]) (by simp) (by simp [hx3]) (by simp [hxs])
  · have hsq_pos := sq_add_sq_pos hx12
    let r : ℝ := Real.sqrt (x.ab 1 ^ 2 + x.ab 2 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
    let s : ℝ := Real.log (|x.ab 3| / r) / w 1
    have hexp : Real.exp (w 1 * s) = |x.ab 3| / r := by
      rw [mul_div_cancel₀ _ hw1.ne', Real.exp_log (div_pos (abs_pos.mpr hx3) hr_pos)]
    have hunit : (Real.exp (w 1 * s) * x.ab 1 / x.ab 3) ^ 2 +
        (Real.exp (w 1 * s) * x.ab 2 / x.ab 3) ^ 2 = 1 := by
      have hr2 : r ^ 2 = x.ab 1 ^ 2 + x.ab 2 ^ 2 := Real.sq_sqrt hsq_pos.le
      have ha2 : |x.ab 3| ^ 2 = x.ab 3 ^ 2 := sq_abs (x.ab 3)
      rw [hexp]; field_simp [hr_pos.ne', hx3]; nlinarith
    refine ⟨⟨![0, Real.exp (w 1 * s) * x.ab 1 / x.ab 3,
      Real.exp (w 1 * s) * x.ab 2 / x.ab 3, 1], 0⟩,
      Or.inl (Or.inr ⟨rfl, rfl, Or.inr (Or.inr ⟨hunit, rfl⟩)⟩),
      scaleAut w s, scaleAut_mem_adjointAutGroup w s, x.ab 3, hx3, ?_⟩
    exact ext_fin4 (by simp [hx0]) (by simp [mul_div_cancel₀ _ hx3])
      (by simp [hw2, mul_div_cancel₀ _ hx3]) (by simp [hw3]) (by simp [hxs])

private lemma exists_family5 {w : Fin 4 → ℝ} (hw0 : 0 < w 0) (hw2 : w 2 = w 1) (hw3 : w 3 = 0)
    {x : DiagonalWeight ℝ w} (hxs : x.scale = 0) (hx0 : x.ab 0 ≠ 0)
    (hx12 : x.ab 1 ≠ 0 ∨ x.ab 2 ≠ 0) :
    ∃ y ∈ diagonalWeight4OptimalSet w, ∃ g ∈ adjointAutGroup w, ∃ c : ℝ, c ≠ 0 ∧ g x = c • y := by
  by_cases hw01 : w 0 = w 1
  · have hy12 : x.ab 1 / x.ab 0 ≠ 0 ∨ x.ab 2 / x.ab 0 ≠ 0 :=
      hx12.imp (fun h ↦ div_ne_zero h hx0) (fun h ↦ div_ne_zero h hx0)
    obtain ⟨s, c, hc, h0, hy3, h3⟩ := exists_ab0_ab3_norm hw0 hx0 (a₃ := x.ab 3)
    refine ⟨⟨![1, x.ab 1 / x.ab 0, x.ab 2 / x.ab 0, x.ab 3 / c], 0⟩,
      Or.inr ⟨rfl, rfl, hy12, Or.inl ⟨hw01, hy3⟩⟩,
      scaleAut w s, scaleAut_mem_adjointAutGroup w s, c, hc, ?_⟩
    exact ext_fin4 (by simp [h0]) (by simp [← h0, ← hw01, mul_assoc, mul_div_cancel₀ _ hx0])
      (by simp [← h0, hw2, ← hw01, mul_assoc, mul_div_cancel₀ _ hx0])
      (by simp [hw3, h3]) (by simp [hxs])
  · have hsq_pos := sq_add_sq_pos hx12
    let r : ℝ := Real.sqrt (x.ab 1 ^ 2 + x.ab 2 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
    have hdiff : w 1 - w 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hw01)
    let s : ℝ := Real.log (|x.ab 0| / r) / (w 1 - w 0)
    have hexp : Real.exp ((w 1 - w 0) * s) = |x.ab 0| / r := by
      rw [mul_div_cancel₀ _ hdiff, Real.exp_log (div_pos (abs_pos.mpr hx0) hr_pos)]
    let c : ℝ := Real.exp (w 0 * s) * x.ab 0
    have hc : c ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) hx0
    have hratio : Real.exp (w 1 * s) / c = Real.exp ((w 1 - w 0) * s) / x.ab 0 := by
      dsimp [c]; rw [sub_mul, Real.exp_sub, div_div]
    let y₁ : ℝ := Real.exp (w 1 * s) * x.ab 1 / c
    let y₂ : ℝ := Real.exp (w 1 * s) * x.ab 2 / c
    have hunit : y₁ ^ 2 + y₂ ^ 2 = 1 := by
      have hy1 : y₁ = (Real.exp (w 1 * s) / c) * x.ab 1 := by ring
      have hy2 : y₂ = (Real.exp (w 1 * s) / c) * x.ab 2 := by ring
      have hr2 : r ^ 2 = x.ab 1 ^ 2 + x.ab 2 ^ 2 := Real.sq_sqrt hsq_pos.le
      have ha2 : |x.ab 0| ^ 2 = x.ab 0 ^ 2 := sq_abs (x.ab 0)
      rw [hy1, hy2, hratio, hexp]; field_simp [hr_pos.ne', hx0]; nlinarith
    have hy12 : y₁ ≠ 0 ∨ y₂ ≠ 0 := by by_contra! h0; nlinarith [h0.1, h0.2]
    refine ⟨⟨![1, y₁, y₂, x.ab 3 / c], 0⟩, Or.inr ⟨rfl, rfl, hy12, Or.inr ⟨hw01, hunit⟩⟩,
      scaleAut w s, scaleAut_mem_adjointAutGroup w s, c, hc, ?_⟩
    exact ext_fin4 (by simp [c]) (by simp [y₁, mul_div_cancel₀ _ hc])
      (by simp [y₂, hw2, mul_div_cancel₀ _ hc]) (by simp [hw3, mul_div_cancel₀ _ hc])
      (by simp [hxs])

private lemma unique_family4 {w : Fin 4 → ℝ} (hw2 : w 2 = w 1) (hw3 : w 3 = 0)
    {x y : DiagonalWeight ℝ w}
    (hx : x.scale = 0 ∧ x.ab 0 = 0 ∧
      ((x.ab 1 = 1 ∧ x.ab 3 = 0) ∨ (x.ab 1 = 0 ∧ x.ab 2 = 1 ∧ x.ab 3 = 0) ∨
        (x.ab 1 ^ 2 + x.ab 2 ^ 2 = 1 ∧ x.ab 3 = 1)))
    (hy : y.scale = 0 ∧ y.ab 0 = 0 ∧
      ((y.ab 1 = 1 ∧ y.ab 3 = 0) ∨ (y.ab 1 = 0 ∧ y.ab 2 = 1 ∧ y.ab 3 = 0) ∨
        (y.ab 1 ^ 2 + y.ab 2 ^ 2 = 1 ∧ y.ab 3 = 1)))
    {s c : ℝ} (hc : c ≠ 0) (hab : ∀ i : Fin 4, Real.exp (w i * s) * x.ab i = c * y.ab i) :
    x = y := by
  have h1 := hab 1; have h2 := hab 2; rw [hw2] at h2
  have h3 := hab 3; rw [hw3, zero_mul, Real.exp_zero, one_mul] at h3
  rcases hx.2.2 with ⟨hx1, hx3⟩ | ⟨hx1, hx2, hx3⟩ | ⟨hxsq, hx3⟩ <;>
    rcases hy.2.2 with ⟨hy1, hy3⟩ | ⟨hy1, hy2, hy3⟩ | ⟨hysq, hy3⟩
  · rw [hx1, hy1, mul_one, mul_one] at h1; rw [← h1] at h2
    exact ext_fin4 (hx.2.1.trans hy.2.1.symm) (hx1.trans hy1.symm)
      (mul_left_cancel₀ (Real.exp_ne_zero _) h2) (hx3.trans hy3.symm) (hx.1.trans hy.1.symm)
  · rw [hx1, hy1, mul_one, mul_zero] at h1; linarith [Real.exp_pos (w 1 * s)]
  · rw [hx3, hy3, mul_one] at h3; exact absurd h3.symm hc
  · rw [hx1, hy1, mul_zero, mul_one] at h1; exact absurd h1.symm hc
  · exact ext_fin4 (hx.2.1.trans hy.2.1.symm) (hx1.trans hy1.symm) (hx2.trans hy2.symm)
      (hx3.trans hy3.symm) (hx.1.trans hy.1.symm)
  · rw [hx3, hy3, mul_one] at h3; exact absurd h3.symm hc
  · rw [hx3, hy3, mul_zero] at h3; norm_num at h3
  · rw [hx3, hy3, mul_zero] at h3; norm_num at h3
  · rw [hx3, hy3, mul_one] at h3; subst h3; rw [one_mul] at h1 h2
    have he2 : Real.exp (w 1 * s) ^ 2 = 1 := by
      calc Real.exp (w 1 * s) ^ 2
          = Real.exp (w 1 * s) ^ 2 * (x.ab 1 ^ 2 + x.ab 2 ^ 2) := by rw [hxsq, mul_one]
        _ = (Real.exp (w 1 * s) * x.ab 1) ^ 2 + (Real.exp (w 1 * s) * x.ab 2) ^ 2 := by ring
        _ = y.ab 1 ^ 2 + y.ab 2 ^ 2 := by rw [h1, h2]
        _ = 1 := hysq
    have he1 : Real.exp (w 1 * s) = 1 := by nlinarith [Real.exp_pos (w 1 * s)]
    rw [he1, one_mul] at h1 h2
    exact ext_fin4 (hx.2.1.trans hy.2.1.symm) h1 h2 (hx3.trans hy3.symm) (hx.1.trans hy.1.symm)

private lemma unique_family5 {w : Fin 4 → ℝ} (hw2 : w 2 = w 1) (hw3 : w 3 = 0)
    {x y : DiagonalWeight ℝ w}
    (hx : x.scale = 0 ∧ x.ab 0 = 1 ∧ (x.ab 1 ≠ 0 ∨ x.ab 2 ≠ 0) ∧
      ((w 0 = w 1 ∧ (x.ab 3 = -1 ∨ x.ab 3 = 0 ∨ x.ab 3 = 1)) ∨
        (w 0 ≠ w 1 ∧ x.ab 1 ^ 2 + x.ab 2 ^ 2 = 1)))
    (hy : y.scale = 0 ∧ y.ab 0 = 1 ∧ (y.ab 1 ≠ 0 ∨ y.ab 2 ≠ 0) ∧
      ((w 0 = w 1 ∧ (y.ab 3 = -1 ∨ y.ab 3 = 0 ∨ y.ab 3 = 1)) ∨
        (w 0 ≠ w 1 ∧ y.ab 1 ^ 2 + y.ab 2 ^ 2 = 1)))
    {s c : ℝ} (hab : ∀ i : Fin 4, Real.exp (w i * s) * x.ab i = c * y.ab i) :
    x = y := by
  have h0 := hab 0; rw [hx.2.1, hy.2.1, mul_one, mul_one] at h0
  have h1 := hab 1; have h2 := hab 2; rw [hw2] at h2
  have h3 := hab 3; rw [hw3, zero_mul, Real.exp_zero, one_mul] at h3
  by_cases hw01 : w 0 = w 1
  · have hx3 := (hx.2.2.2.resolve_right fun h ↦ h.1 hw01).2
    have hy3 := (hy.2.2.2.resolve_right fun h ↦ h.1 hw01).2
    have hab3 : x.ab 3 = y.ab 3 := sign_tri_eq (h0 ▸ Real.exp_pos _) hx3 hy3 h3
    rw [← h0, hw01] at h1 h2
    have hexp_ne : Real.exp (w 1 * s) ≠ 0 := Real.exp_ne_zero _
    exact ext_fin4 (hx.2.1.trans hy.2.1.symm) (mul_left_cancel₀ hexp_ne h1)
      (mul_left_cancel₀ hexp_ne h2) hab3 (hx.1.trans hy.1.symm)
  · have hxsq := (hx.2.2.2.resolve_left fun h ↦ hw01 h.1).2
    have hysq := (hy.2.2.2.resolve_left fun h ↦ hw01 h.1).2
    rw [← h0] at h1 h2
    have hsq_eq : Real.exp (w 1 * s) ^ 2 = Real.exp (w 0 * s) ^ 2 := by
      calc Real.exp (w 1 * s) ^ 2
          = Real.exp (w 1 * s) ^ 2 * (x.ab 1 ^ 2 + x.ab 2 ^ 2) := by rw [hxsq, mul_one]
        _ = (Real.exp (w 1 * s) * x.ab 1) ^ 2 + (Real.exp (w 1 * s) * x.ab 2) ^ 2 := by ring
        _ = (Real.exp (w 0 * s) * y.ab 1) ^ 2 + (Real.exp (w 0 * s) * y.ab 2) ^ 2 := by rw [h1, h2]
        _ = Real.exp (w 0 * s) ^ 2 * (y.ab 1 ^ 2 + y.ab 2 ^ 2) := by ring
        _ = Real.exp (w 0 * s) ^ 2 := by rw [hysq, mul_one]
    have hexp_eq : Real.exp (w 1 * s) = Real.exp (w 0 * s) := by
      nlinarith [Real.exp_pos (w 1 * s), Real.exp_pos (w 0 * s)]
    have hmul_eq : w 1 * s = w 0 * s := Real.exp_injective hexp_eq
    have hs0 : s = 0 :=
      (mul_eq_zero.mp (show (w 1 - w 0) * s = 0 by linarith)).resolve_left
        (sub_ne_zero.mpr (Ne.symm hw01))
    subst hs0; simp only [mul_zero, Real.exp_zero, one_mul] at h0 h1 h2
    subst h0; rw [one_mul] at h3
    exact ext_fin4 (hx.2.1.trans hy.2.1.symm) h1 h2 h3 (hx.1.trans hy.1.symm)

private lemma unique_scale_zero {w : Fin 4 → ℝ} (hw2 : w 2 = w 1) (hw3 : w 3 = 0)
    {x y : DiagonalWeight ℝ w} (hx : x ∈ diagonalWeight4OptimalSet w)
    (hy : y ∈ diagonalWeight4OptimalSet w) (hx0 : x.scale = 0) (hy0 : y.scale = 0)
    (hrel : ∃ g ∈ adjointAutGroup w, ∃ c : ℝ, c ≠ 0 ∧ g x = c • y) : x = y := by
  obtain ⟨s, c, hc, hab⟩ :=
    (exists_mem_adjointAutGroup_smul_iff_of_scale_eq_zero hx0 hy0).mp hrel
  have hzero_iff : ∀ i : Fin 4, x.ab i = 0 ↔ y.ab i = 0 := fun i ↦ by
    have hi := hab i
    exact ⟨fun h ↦ by rw [h, mul_zero, eq_comm, mul_eq_zero] at hi; exact hi.resolve_left hc,
      fun h ↦ by rw [h, mul_zero, mul_eq_zero] at hi; exact hi.resolve_left (Real.exp_ne_zero _)⟩
  have h0_iff := hzero_iff 0
  have h12_iff := and_congr (hzero_iff 1) (hzero_iff 2)
  have hx1_false : x.scale ≠ 1 := by simp [hx0]
  have hy1_false : y.scale ≠ 1 := by simp [hy0]
  rcases hx with (((hx1 | rfl) | hx3) | hx4) | hx5
  · exact absurd hx1.1 hx1_false
  · rcases hy with (((hy1 | rfl) | hy3) | hy4) | hy5
    · exact absurd hy1.1 hy1_false
    · rfl
    · exact absurd (h0_iff.mp (by simp)) (by simp [hy3.2.1])
    · have h0y := h12_iff.mp ⟨by simp, by simp⟩
      exact (family4_not_both_zero hy4.2.2).elim (absurd h0y.1) (absurd h0y.2)
    · exact absurd (h0_iff.mp (by simp)) (by simp [hy5.2.1])
  · rcases hy with (((hy1 | rfl) | hy3) | hy4) | hy5
    · exact absurd hy1.1 hy1_false
    · exact absurd (h0_iff.mpr (by simp)) (by simp [hx3.2.1])
    · have hc_pos : 0 < c := by
        have h0 := hab 0; rw [hx3.2.1, hy3.2.1, mul_one, mul_one] at h0; exact h0 ▸ Real.exp_pos _
      have h3 := hab 3; rw [hw3, zero_mul, Real.exp_zero, one_mul] at h3
      exact ext_fin4 (hx3.2.1.trans hy3.2.1.symm) (hx3.2.2.1.trans hy3.2.2.1.symm)
        (hx3.2.2.2.1.trans hy3.2.2.2.1.symm) (sign_tri_eq hc_pos hx3.2.2.2.2 hy3.2.2.2.2 h3)
        (hx3.1.trans hy3.1.symm)
    · exact absurd (h0_iff.mpr hy4.2.1) (by simp [hx3.2.1])
    · have h0y := h12_iff.mp ⟨hx3.2.2.1, hx3.2.2.2.1⟩
      exact hy5.2.2.1.elim (absurd h0y.1) (absurd h0y.2)
  · rcases hy with (((hy1 | rfl) | hy3) | hy4) | hy5
    · exact absurd hy1.1 hy1_false
    · have h0x := h12_iff.mpr ⟨by simp, by simp⟩
      exact (family4_not_both_zero hx4.2.2).elim (absurd h0x.1) (absurd h0x.2)
    · exact absurd (h0_iff.mp hx4.2.1) (by simp [hy3.2.1])
    · exact unique_family4 hw2 hw3 hx4 hy4 hc hab
    · exact absurd (h0_iff.mp hx4.2.1) (by simp [hy5.2.1])
  · rcases hy with (((hy1 | rfl) | hy3) | hy4) | hy5
    · exact absurd hy1.1 hy1_false
    · exact absurd (h0_iff.mpr (by simp)) (by simp [hx5.2.1])
    · have h0x := h12_iff.mpr ⟨hy3.2.2.1, hy3.2.2.2.1⟩
      exact hx5.2.2.1.elim (absurd h0x.1) (absurd h0x.2)
    · exact absurd (h0_iff.mpr hy4.2.1) (by simp [hx5.2.1])
    · exact unique_family5 hw2 hw3 hx5 hy5 hab

/-- **Optimal one-dimensional system for `5`-dimensional real diagonal-weight Lie algebras**:
for `0 < w 0`, `0 < w 1`, `w 2 = w 1`, `w 3 = 0`, `diagonalWeight4OptimalSet w` is an optimal
one-dimensional vector system of `DiagonalWeight ℝ w` under `adjointAutGroup w`. -/
theorem isOptimalOneDimSystem_diagonalWeight4 {w : Fin 4 → ℝ}
    (hw0 : 0 < w 0) (hw1 : 0 < w 1) (hw2 : w 2 = w 1) (hw3 : w 3 = 0) :
    LieAlgebra.IsOptimalOneDimSystem (adjointAutGroup w) (diagonalWeight4OptimalSet w) := by
  have hmem_scale : ∀ z ∈ diagonalWeight4OptimalSet w, z.scale = 1 ∨ z.scale = 0 := by
    rintro z ((((h1 | rfl) | h3) | h4) | h5)
    · exact Or.inl h1.1
    · exact Or.inr rfl
    · exact Or.inr h3.1
    · exact Or.inr h4.1
    · exact Or.inr h5.1
  refine ⟨diagonalWeight4OptimalSet_ne_zero w, fun x hx ↦ ?_, fun x hx y hy hrel ↦ ?_⟩
  · by_cases hxs : x.scale ≠ 0
    · obtain ⟨y, ⟨hys, hyab⟩, g, hg, hgx⟩ := exists_mem_adjointAutGroup_scale_one w hxs
      exact ⟨y, Or.inl (Or.inl (Or.inl (Or.inl
        ⟨hys, hyab 0 hw0.ne', hyab 1 hw1.ne', hyab 2 (hw2.symm ▸ hw1.ne')⟩))),
        g, hg, x.scale, hxs, hgx⟩
    · push Not at hxs
      by_cases hx0 : x.ab 0 = 0
      · by_cases hx12 : x.ab 1 = 0 ∧ x.ab 2 = 0
        · have hx3 : x.ab 3 ≠ 0 := fun h3 ↦ hx (ext_fin4 hx0 hx12.1 hx12.2 h3 hxs)
          refine ⟨abGen w 3, Or.inl (Or.inl (Or.inl (Or.inr rfl))), LieEquiv.refl,
            (isAutSubgroup_adjointAutGroup w).refl_mem, x.ab 3, hx3, ?_⟩
          exact ext_fin4 (by simp [hx0]) (by simp [hx12.1]) (by simp [hx12.2]) (by simp)
            (by simp [hxs])
        · exact exists_family4 hw1 hw2 hw3 hxs hx0 (by tauto)
      · by_cases hx12 : x.ab 1 = 0 ∧ x.ab 2 = 0
        · exact exists_family3 hw0 hw3 hxs hx0 hx12.1 hx12.2
        · exact exists_family5 hw0 hw2 hw3 hxs hx0 (by tauto)
  · rcases hmem_scale x hx with hxs | hxs <;> rcases hmem_scale y hy with hys | hys
    · obtain ⟨g, hg, c, -, hgx⟩ := hrel
      have hvan : ∀ {z : DiagonalWeight ℝ w}, z ∈ diagonalWeight4OptimalSet w → z.scale = 1 →
          z.scale = 1 ∧ ∀ i : Fin 4, w i ≠ 0 → z.ab i = 0 := by
        rintro z ((((hz1 | rfl) | hz3) | hz4) | hz5) hzs
        · refine ⟨hz1.1, fun i hi ↦ ?_⟩
          fin_cases i
          · exact hz1.2.1
          · exact hz1.2.2.1
          · exact hz1.2.2.2
          · exact absurd hw3 hi
        · exact absurd hzs (by simp)
        · exact absurd hzs (by simp [hz3.1])
        · exact absurd hzs (by simp [hz4.1])
        · exact absurd hzs (by simp [hz5.1])
      exact eq_of_mem_adjointAutGroup_smul_scale_one (hvan hx hxs) (hvan hy hys) hg hgx
    · exact absurd hrel (not_exists_mem_adjointAutGroup_smul_of_scale (by simp [hxs]) hys)
    · obtain ⟨g, hg, c, hc, hgx⟩ := hrel
      have hsc := congrArg scale hgx
      rw [scale_apply_of_mem_adjointAutGroup hg, hxs, smul_scale, hys, smul_eq_mul, mul_one] at hsc
      exact absurd hsc.symm hc
    · exact unique_scale_zero hw2 hw3 hx hy hxs hys hrel

/-- Distinct vectors in `diagonalWeight4OptimalSet w` span distinct one-dimensional subalgebras. -/
theorem injOn_oneDimSubalgebra_diagonalWeight4OptimalSet {w : Fin 4 → ℝ}
    (hw0 : 0 < w 0) (hw1 : 0 < w 1) (hw2 : w 2 = w 1) (hw3 : w 3 = 0) :
    Set.InjOn (LieAlgebra.oneDimSubalgebra ℝ) (diagonalWeight4OptimalSet w) :=
  (isOptimalOneDimSystem_diagonalWeight4 hw0 hw1 hw2 hw3).injOn_oneDimSubalgebra
    (isAutSubgroup_adjointAutGroup w).refl_mem

/-- **Optimal subalgebra system for `5`-dimensional real diagonal-weight Lie algebras**. -/
theorem isOptimalSubalgebraSystem_diagonalWeight4 {w : Fin 4 → ℝ}
    (hw0 : 0 < w 0) (hw1 : 0 < w 1) (hw2 : w 2 = w 1) (hw3 : w 3 = 0) :
    LieSubalgebra.IsOptimalSubalgebraSystem (adjointAutGroup w)
      (LieAlgebra.oneDimSubalgebras ℝ (DiagonalWeight ℝ w))
      (LieAlgebra.oneDimSubalgebra ℝ '' diagonalWeight4OptimalSet w) :=
  (isOptimalOneDimSystem_diagonalWeight4 hw0 hw1 hw2 hw3).isOptimalSubalgebraSystem
    (isAutSubgroup_adjointAutGroup w).refl_mem

/-- **Concrete distinct-weight optimal-system witness** (`w = ![1, 2, 2, 0]`). -/
theorem isOptimalOneDimSystem_diagonalWeight4_distinct :
    LieAlgebra.IsOptimalOneDimSystem
      (adjointAutGroup (![1, 2, 2, 0] : Fin 4 → ℝ))
      (diagonalWeight4OptimalSet (![1, 2, 2, 0] : Fin 4 → ℝ)) :=
  isOptimalOneDimSystem_diagonalWeight4 (by norm_num) (by norm_num) rfl rfl

/-- **Concrete distinct-weight optimal subalgebra witness** (`w = ![1, 2, 2, 0]`). -/
theorem isOptimalSubalgebraSystem_diagonalWeight4_distinct :
    LieSubalgebra.IsOptimalSubalgebraSystem
      (adjointAutGroup (![1, 2, 2, 0] : Fin 4 → ℝ))
      (LieAlgebra.oneDimSubalgebras ℝ (DiagonalWeight ℝ (![1, 2, 2, 0] : Fin 4 → ℝ)))
      (LieAlgebra.oneDimSubalgebra ℝ '' diagonalWeight4OptimalSet (![1, 2, 2, 0] : Fin 4 → ℝ)) :=
  isOptimalSubalgebraSystem_diagonalWeight4 (by norm_num) (by norm_num) rfl rfl

/-- **Concrete equal-weight optimal-system witness** (`w = ![1, 1, 1, 0]`). -/
theorem isOptimalOneDimSystem_diagonalWeight4_equal :
    LieAlgebra.IsOptimalOneDimSystem
      (adjointAutGroup (![1, 1, 1, 0] : Fin 4 → ℝ))
      (diagonalWeight4OptimalSet (![1, 1, 1, 0] : Fin 4 → ℝ)) :=
  isOptimalOneDimSystem_diagonalWeight4 (by norm_num) (by norm_num) rfl rfl

/-- **Concrete equal-weight optimal subalgebra witness** (`w = ![1, 1, 1, 0]`). -/
theorem isOptimalSubalgebraSystem_diagonalWeight4_equal :
    LieSubalgebra.IsOptimalSubalgebraSystem
      (adjointAutGroup (![1, 1, 1, 0] : Fin 4 → ℝ))
      (LieAlgebra.oneDimSubalgebras ℝ (DiagonalWeight ℝ (![1, 1, 1, 0] : Fin 4 → ℝ)))
      (LieAlgebra.oneDimSubalgebra ℝ '' diagonalWeight4OptimalSet (![1, 1, 1, 0] : Fin 4 → ℝ)) :=
  isOptimalSubalgebraSystem_diagonalWeight4 (by norm_num) (by norm_num) rfl rfl

/-- **Negative optimal-system witness (redundancy)**: whenever `w 0 ≠ 0` and `w 3 = 0`, adjoining
`abGen w 0 + (2 : ℝ) • abGen w 3` to `diagonalWeight4OptimalSet w` breaks optimality. -/
theorem not_isOptimalOneDimSystem_insert_abGen0_two {w : Fin 4 → ℝ}
    (hw0 : w 0 ≠ 0) (hw3 : w 3 = 0) :
    ¬ LieAlgebra.IsOptimalOneDimSystem (adjointAutGroup w)
        (insert (abGen w 0 + (2 : ℝ) • abGen w 3) (diagonalWeight4OptimalSet w)) := by
  intro hopt
  let x₂ : DiagonalWeight ℝ w := abGen w 0 + (2 : ℝ) • abGen w 3
  let x₁ : DiagonalWeight ℝ w := abGen w 0 + abGen w 3
  have hx₂ : x₂ ∈ insert x₂ (diagonalWeight4OptimalSet w) := Set.mem_insert _ _
  have hx₁ : x₁ ∈ insert x₂ (diagonalWeight4OptimalSet w) :=
    Set.mem_insert_of_mem _
      (Or.inl (Or.inl (Or.inr ⟨by simp [x₁], by simp [x₁], by simp [x₁], by simp [x₁],
        Or.inr (Or.inr (by simp [x₁]))⟩)))
  let s : ℝ := Real.log 2 / w 0
  have hconj : scaleAut w s x₂ = (2 : ℝ) • x₁ := by
    have hexp : Real.exp (w 0 * s) = 2 := by
      rw [mul_div_cancel₀ _ hw0, Real.exp_log (by norm_num)]
    exact ext_fin4 (by simp [x₁, x₂, hexp]) (by simp [x₁, x₂]) (by simp [x₁, x₂])
      (by simp [x₁, x₂, hw3]) (by simp [x₁, x₂])
  have heq : x₂ = x₁ :=
    hopt.2.2 x₂ hx₂ x₁ hx₁ ⟨scaleAut w s, scaleAut_mem_adjointAutGroup w s, 2, two_ne_zero, hconj⟩
  have h3 := congrArg (fun z : DiagonalWeight ℝ w ↦ z.ab 3) heq
  norm_num [x₁, x₂] at h3

end OptimalSystemFour

end LieAlgebra.DiagonalWeight
