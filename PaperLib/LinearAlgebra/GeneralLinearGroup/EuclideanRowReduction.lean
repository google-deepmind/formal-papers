module

public import PaperLib.LinearAlgebra.GeneralLinearGroup.RelativeElementary

/-!
# Head-Tail Block Stabilization and Euclidean Unimodular Row Reduction

This module develops two foundational constructions for elementary linear groups under standard Lean
axioms:

1. **Head-tail block stabilization `1 ⊥ M` (`Matrix.blockOneLeft`,
   `Matrix.GeneralLinearGroup.blockOneLeftGL`)**:
   embedding an `m × m` matrix `M` into `(m + 1) × (m + 1)` matrices with `1` at `(0, 0)` and `M`
   on `(Fin.succ, Fin.succ)`, preserving `1`, multiplication, transposition, entrywise maps, and
   determinants, and inducing the injective group homomorphism `blockOneLeftGL m` preserving
   `TauCeti.elementarySubgroup`, `elementaryIdealSubgroup`, and `relElementarySubgroup`.
2. **Euclidean unimodular row reduction**:
   over any Euclidean domain `R` and `2 ≤ n`, every unimodular row `a : Fin n → R` reduces
   elementarily to `Pi.single 0 1` (`Matrix.elementaryRowEquiv_single_of_euclideanDomain`,
   `Matrix.exists_elementary_vecMul_eq_single_of_euclideanDomain`), with positive witnesses over
   `ℤ` in ranks `2` and `3` and a rank-`1` sharpness counterexample.

## Main declarations

* `Matrix.blockOneLeft`, `Matrix.blockOneLeft_def`, `Matrix.blockOneLeft_one`,
  `Matrix.blockOneLeft_mul`, `Matrix.blockOneLeft_transpose`, `Matrix.blockOneLeft_map`,
  `Matrix.det_blockOneLeft`, `Matrix.GeneralLinearGroup.blockOneLeftGL`,
  `Matrix.GeneralLinearGroup.blockOneLeftGL_injective`,
  `Matrix.GeneralLinearGroup.blockOneLeftGL_transvectionUnit`,
  `Matrix.GeneralLinearGroup.blockOneLeftGL_mem_elementarySubgroup`,
  `Matrix.GeneralLinearGroup.blockOneLeftGL_mem_relElementarySubgroup`,
  `Matrix.GeneralLinearGroup.map_blockOneLeftGL`.
* `Matrix.elementaryRowEquiv_single_of_euclideanDomain`,
  `Matrix.exists_elementary_vecMul_eq_single_of_euclideanDomain`,
  `Matrix.elementaryRowEquiv_int_two_three_single`,
  `Matrix.elementaryRowEquiv_int_two_three_five_single`,
  `Matrix.not_elementaryRowEquiv_int_fin_one_neg_one`.

## References

* Ruddarraju Amrutha, Pratyusha Chattopadhyay, *Equality of elementary symplectic group and
  symplectic group*, arXiv:2412.10696 (2024) (source licensed under CC BY 4.0).
-/

public section

/-! ## 1. Head-tail block stabilization `1 ⊥ M` -/

namespace Matrix

section BlockOneLeftZeroOne

variable {R : Type*} [Zero R] [One R] {m : ℕ}

/-- Head-tail block stabilization `1 ⊥ M`, placing `1` at `(0, 0)`, `0` along the rest of row `0`
and column `0`, and `M` on the `(Fin.succ, Fin.succ)` submatrix. -/
def blockOneLeft (M : Matrix (Fin m) (Fin m) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 : R) (fun _ ↦ 0) j) (fun i' ↦ Fin.cases (0 : R) (M i') j) i

/-- Definitional unfolding of `Matrix.blockOneLeft`. -/
theorem blockOneLeft_def (M : Matrix (Fin m) (Fin m) R) :
    blockOneLeft M =
      Matrix.of fun i j ↦
        Fin.cases (Fin.cases (1 : R) (fun _ ↦ 0) j) (fun i' ↦ Fin.cases (0 : R) (M i') j) i := by
  rfl

/-- The `(0, 0)`-entry of `Matrix.blockOneLeft M` is `1`. -/
@[simp, grind =]
theorem blockOneLeft_zero_zero (M : Matrix (Fin m) (Fin m) R) :
    blockOneLeft M 0 0 = 1 := by
  rfl

/-- The `(0, j.succ)`-entry of `Matrix.blockOneLeft M` is `0`. -/
@[simp, grind =]
theorem blockOneLeft_zero_succ (M : Matrix (Fin m) (Fin m) R) (j : Fin m) :
    blockOneLeft M 0 j.succ = 0 := by
  simp [blockOneLeft_def]

/-- The `(i.succ, 0)`-entry of `Matrix.blockOneLeft M` is `0`. -/
@[simp, grind =]
theorem blockOneLeft_succ_zero (M : Matrix (Fin m) (Fin m) R) (i : Fin m) :
    blockOneLeft M i.succ 0 = 0 := by
  simp [blockOneLeft_def]

/-- The `(i.succ, j.succ)`-entry of `Matrix.blockOneLeft M` is `M i j`. -/
@[simp, grind =]
theorem blockOneLeft_succ_succ (M : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    blockOneLeft M i.succ j.succ = M i j := by
  simp [blockOneLeft_def]

/-- Extracting the `(Fin.succ, Fin.succ)` submatrix of `Matrix.blockOneLeft M` recovers `M`. -/
@[simp, grind =]
theorem submatrix_blockOneLeft_succ (M : Matrix (Fin m) (Fin m) R) :
    (blockOneLeft M).submatrix Fin.succ Fin.succ = M := by
  ext i j
  simp

/-- `Matrix.blockOneLeft` is injective. -/
theorem blockOneLeft_injective : Function.Injective (blockOneLeft (R := R) (m := m)) := by
  intro M N h
  ext i j
  simpa using congrArg (fun A : Matrix (Fin (m + 1)) (Fin (m + 1)) R ↦ A i.succ j.succ) h

/-- Stabilizing the `m × m` identity matrix yields the `(m + 1) × (m + 1)` identity matrix. -/
@[simp]
theorem blockOneLeft_one : blockOneLeft (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_inj, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- Stabilization commutes with matrix transposition. -/
@[simp]
theorem blockOneLeft_transpose (M : Matrix (Fin m) (Fin m) R) :
    (blockOneLeft M)ᵀ = blockOneLeft Mᵀ := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;> simp

/-- Stabilization commutes with entrywise application of any `0, 1`-preserving map. -/
@[simp]
theorem blockOneLeft_map {S : Type*} [Zero S] [One S] {F : Type*} [FunLike F R S]
    [ZeroHomClass F R S] [OneHomClass F R S] (f : F) (M : Matrix (Fin m) (Fin m) R) :
    (blockOneLeft M).map f = blockOneLeft (M.map f) := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;> simp

end BlockOneLeftZeroOne

section BlockOneLeftSemiring

variable {R : Type*} [Semiring R] {m : ℕ}

/-- Stabilization `M ↦ 1 ⊥ M` preserves matrix multiplication. -/
theorem blockOneLeft_mul (M N : Matrix (Fin m) (Fin m) R) :
    blockOneLeft (M * N) = blockOneLeft M * blockOneLeft N := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [Matrix.mul_apply]

variable (R m) in
/-- Bundled monoid homomorphism `M ↦ 1 ⊥ M` on square matrices. -/
def blockOneLeftMonoidHom :
    Matrix (Fin m) (Fin m) R →* Matrix (Fin (m + 1)) (Fin (m + 1)) R where
  toFun := blockOneLeft
  map_one' := blockOneLeft_one
  map_mul' := blockOneLeft_mul

/-- Evaluating `Matrix.blockOneLeftMonoidHom` gives `Matrix.blockOneLeft`. -/
@[simp]
theorem blockOneLeftMonoidHom_apply (M : Matrix (Fin m) (Fin m) R) :
    blockOneLeftMonoidHom R m M = blockOneLeft M := by
  rfl

/-- `Matrix.blockOneLeft M` fixes the `0`-th coordinate on column vectors and acts by `M` on the
tail. -/
@[simp]
theorem blockOneLeft_mulVec (M : Matrix (Fin m) (Fin m) R) (v : Fin (m + 1) → R) :
    blockOneLeft M *ᵥ v = Fin.cons (v 0) (M *ᵥ Fin.tail v) := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  induction i using Fin.cases with
  | zero => simp
  | succ i' => simp [Matrix.mulVec, dotProduct, Fin.tail]

/-- `Matrix.blockOneLeft M` fixes the `0`-th coordinate on row vectors and acts by `M` on the
tail. -/
@[simp]
theorem vecMul_blockOneLeft (v : Fin (m + 1) → R) (M : Matrix (Fin m) (Fin m) R) :
    vecMul v (blockOneLeft M) = Fin.cons (v 0) (vecMul (Fin.tail v) M) := by
  funext j
  rw [vecMul, dotProduct, Fin.sum_univ_succ]
  induction j using Fin.cases with
  | zero => simp
  | succ j' => simp [vecMul, dotProduct, Fin.tail]

end BlockOneLeftSemiring

section BlockOneLeftCommRing

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Over a commutative ring `R`, `Matrix.blockOneLeft M` has the same determinant as `M`. -/
@[simp]
theorem det_blockOneLeft (M : Matrix (Fin m) (Fin m) R) :
    (blockOneLeft M).det = M.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove_zero]

end BlockOneLeftCommRing

namespace GeneralLinearGroup

section BlockOneLeftGLSemiring

/-- Head-tail block stabilization `g ↦ 1 ⊥ g` as a group homomorphism
`GL (Fin m) R →* GL (Fin (m + 1)) R`. -/
def blockOneLeftGL {R : Type*} [Semiring R] (m : ℕ) :
    GL (Fin m) R →* GL (Fin (m + 1)) R :=
  Units.map (Matrix.blockOneLeftMonoidHom R m)

/-- The matrix underlying `Matrix.GeneralLinearGroup.blockOneLeftGL m g` is
`Matrix.blockOneLeft (g : Matrix (Fin m) (Fin m) R)`. -/
@[simp, grind =]
theorem coe_blockOneLeftGL {R : Type*} [Semiring R] {m : ℕ} (g : GL (Fin m) R) :
    (blockOneLeftGL m g : Matrix (Fin (m + 1)) (Fin (m + 1)) R) =
      Matrix.blockOneLeft (g : Matrix (Fin m) (Fin m) R) := by
  rfl

/-- `Matrix.GeneralLinearGroup.blockOneLeftGL m` is injective. -/
theorem blockOneLeftGL_injective {R : Type*} [Semiring R] (m : ℕ) :
    Function.Injective (blockOneLeftGL (R := R) m) := by
  intro g h hgh
  refine Units.ext (Matrix.blockOneLeft_injective ?_)
  exact congrArg (fun u : GL (Fin (m + 1)) R ↦ (u : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) hgh

/-- `Matrix.GeneralLinearGroup.blockOneLeftGL` commutes with entrywise ring homomorphisms. -/
theorem units_map_blockOneLeftGL {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {m : ℕ} (g : GL (Fin m) R) :
    Units.map (f.mapMatrix (m := Fin (m + 1))).toMonoidHom (blockOneLeftGL m g) =
      blockOneLeftGL m (Units.map (f.mapMatrix (m := Fin m)).toMonoidHom g) := by
  ext : 1
  simp [coe_blockOneLeftGL, RingHom.mapMatrix_apply]

end BlockOneLeftGLSemiring

section BlockOneLeftGLRing

variable {R : Type*} [Ring R] {m : ℕ}

/-- `Matrix.GeneralLinearGroup.blockOneLeftGL` shifts the indices of an elementary transvection by
`Fin.succ`. -/
@[simp]
theorem blockOneLeftGL_transvectionUnit {i j : Fin m} (hij : i ≠ j) (c : R) :
    blockOneLeftGL m (TauCeti.transvectionUnit hij c) =
      TauCeti.transvectionUnit ((Fin.succ_injective m).ne hij) c := by
  ext p q
  simp only [coe_blockOneLeftGL, TauCeti.coe_transvectionUnit_eq_one_add_single]
  induction p using Fin.cases <;> induction q using Fin.cases <;>
    simp [Matrix.single_apply, Matrix.one_apply, Fin.succ_inj, Fin.succ_ne_zero,
      (Fin.succ_ne_zero _).symm]

/-- `Matrix.GeneralLinearGroup.blockOneLeftGL` sends `TauCeti.elementarySubgroup (Fin m) R` into
`TauCeti.elementarySubgroup (Fin (m + 1)) R`. -/
theorem blockOneLeftGL_mem_elementarySubgroup {g : GL (Fin m) R}
    (hg : g ∈ TauCeti.elementarySubgroup (Fin m) R) :
    blockOneLeftGL m g ∈ TauCeti.elementarySubgroup (Fin (m + 1)) R := by
  have hle : TauCeti.elementarySubgroup (Fin m) R ≤
      (TauCeti.elementarySubgroup (Fin (m + 1)) R).comap (blockOneLeftGL m) := by
    rw [TauCeti.elementarySubgroup_le_iff]
    intro i j hij a
    rw [Subgroup.mem_comap, blockOneLeftGL_transvectionUnit]
    exact TauCeti.transvectionUnit_mem_elementarySubgroup _ _
  exact hle hg

/-- `Matrix.GeneralLinearGroup.blockOneLeftGL` sends
`Matrix.GeneralLinearGroup.elementaryIdealSubgroup (Fin m) I` into
`Matrix.GeneralLinearGroup.elementaryIdealSubgroup (Fin (m + 1)) I`. -/
theorem blockOneLeftGL_mem_elementaryIdealSubgroup {I : Ideal R} {g : GL (Fin m) R}
    (hg : g ∈ elementaryIdealSubgroup (Fin m) I) :
    blockOneLeftGL m g ∈ elementaryIdealSubgroup (Fin (m + 1)) I := by
  have hle : elementaryIdealSubgroup (Fin m) I ≤
      (elementaryIdealSubgroup (Fin (m + 1)) I).comap (blockOneLeftGL m) := by
    rw [elementaryIdealSubgroup_le_iff]
    intro i j hij x hx
    rw [Subgroup.mem_comap, blockOneLeftGL_transvectionUnit]
    exact transvectionUnit_mem_elementaryIdealSubgroup _ hx
  exact hle hg

/-- `Matrix.GeneralLinearGroup.blockOneLeftGL` sends
`Matrix.GeneralLinearGroup.relElementarySubgroup (Fin m) R I` into
`Matrix.GeneralLinearGroup.relElementarySubgroup (Fin (m + 1)) R I`. -/
theorem blockOneLeftGL_mem_relElementarySubgroup {I : Ideal R} {g : GL (Fin m) R}
    (hg : g ∈ relElementarySubgroup (Fin m) R I) :
    blockOneLeftGL m g ∈ relElementarySubgroup (Fin (m + 1)) R I := by
  have hmap :
      (relElementarySubgroup (Fin m) R I).map (blockOneLeftGL m) ≤
        relElementarySubgroup (Fin (m + 1)) R I := by
    rw [relElementarySubgroup_def, relElementarySubgroup_def, Subgroup.map_normalClosureIn]
    exact Subgroup.normalClosureIn_mono
      (Subgroup.map_le_iff_le_comap.mpr fun _ h ↦ blockOneLeftGL_mem_elementaryIdealSubgroup h)
      (Subgroup.map_le_iff_le_comap.mpr fun _ h ↦ blockOneLeftGL_mem_elementarySubgroup h)
  exact hmap (Subgroup.mem_map_of_mem (blockOneLeftGL m) hg)

end BlockOneLeftGLRing

section BlockOneLeftGLComm

/-- Over a commutative ring `R`, `Matrix.GeneralLinearGroup.blockOneLeftGL` preserves
determinants. -/
@[simp, grind =]
theorem det_blockOneLeftGL {R : Type*} [CommRing R] {m : ℕ} (g : GL (Fin m) R) :
    det (blockOneLeftGL m g) = det g :=
  Units.ext (by
    rw [val_det_apply, val_det_apply, coe_blockOneLeftGL, Matrix.det_blockOneLeft])

/-- Over commutative rings, `Matrix.GeneralLinearGroup.map f` commutes with
`Matrix.GeneralLinearGroup.blockOneLeftGL`. -/
@[simp]
theorem map_blockOneLeftGL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    (g : GL (Fin m) R) :
    map f (blockOneLeftGL m g) = blockOneLeftGL m (map f g) :=
  units_map_blockOneLeftGL f g

/-- Over a commutative semiring `R`, `Matrix.GeneralLinearGroup.inverseTranspose` commutes with
`Matrix.GeneralLinearGroup.blockOneLeftGL`. -/
@[simp]
theorem inverseTranspose_blockOneLeftGL {R : Type*} [CommSemiring R] {m : ℕ}
    (g : GL (Fin m) R) :
    inverseTranspose (blockOneLeftGL m g) = blockOneLeftGL m (inverseTranspose g) := by
  apply Units.ext
  simp [coe_inverseTranspose, ← map_inv]

end BlockOneLeftGLComm

end GeneralLinearGroup

/-! ## 2. Euclidean unimodular row reduction and `ℤ` witnesses -/

section EuclideanRowReduction

private lemma elementaryRowEquiv_single_of_euclidean_aux {R : Type*} [EuclideanDomain R]
    {n : ℕ} [NeZero n] [Nontrivial (Fin n)] (x : R) :
    ∀ {i j : Fin n}, i ≠ j → ∀ {a : Fin n → R},
      IsRightUnimodularRow R a → a i = x → ElementaryRowEquiv R a (Pi.single 0 1) := by
  let P : R → Prop := fun x ↦ ∀ {i j : Fin n}, i ≠ j → ∀ {a : Fin n → R},
    IsRightUnimodularRow R a → a i = x → ElementaryRowEquiv R a (Pi.single 0 1)
  change P x
  refine EuclideanDomain.r_wellFounded.induction x (C := P) ?_
  intro x ih i j hij a ha hai
  by_cases hx : x = 0
  · exact elementaryRowEquiv_single_of_eq_zero 0 ha (hai.trans hx)
  · by_cases haj : a j = 0
    · exact elementaryRowEquiv_single_of_eq_zero 0 ha haj
    · let q : R := -(a j / a i)
      let a' : Fin n → R := Function.update a j (a j + a i * q)
      have hstep : ElementaryRowEquiv R a a' :=
        elementaryRowEquiv_update_add_mul a hij q
      have ha' : IsRightUnimodularRow R a' :=
        hstep.isRightUnimodularRow_iff.mp ha
      have haj' : a' j = a j % x := by
        simp only [a', q, Function.update_self, hai]
        have hdiv := EuclideanDomain.div_add_mod (a j) x
        linear_combination -hdiv
      have hr : EuclideanDomain.r (a' j) x := by
        rw [haj']
        exact EuclideanDomain.mod_lt (a j) hx
      exact hstep.trans (ih (a' j) hr hij.symm ha' rfl)

/-- Over any Euclidean domain `R` and in any rank `n ≥ 2`, every unimodular row `a : Fin n → R` is
elementarily equivalent to `Pi.single 0 1`. -/
theorem elementaryRowEquiv_single_of_euclideanDomain {R : Type*} [EuclideanDomain R]
    {n : ℕ} (hn : 2 ≤ n) {a : Fin n → R} (ha : Module.IsUnimodular R a) :
    ElementaryRowEquiv R a (Pi.single ⟨0, by omega⟩ 1) := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have h01 : (0 : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  exact elementaryRowEquiv_single_of_euclidean_aux (a 0) h01
    (isRightUnimodularRow_iff_isUnimodular.mpr ha) rfl

/-- Over any Euclidean domain `R` and in any rank `n ≥ 2`, for every unimodular row
`a : Fin n → R` there exists `β ∈ TauCeti.elementarySubgroup (Fin n) R` such that
`Matrix.vecMul a (β : Matrix (Fin n) (Fin n) R) = Pi.single ⟨0, _⟩ 1`. -/
theorem exists_elementary_vecMul_eq_single_of_euclideanDomain {R : Type*} [EuclideanDomain R]
    {n : ℕ} (hn : 2 ≤ n) {a : Fin n → R} (ha : Module.IsUnimodular R a) :
    ∃ β ∈ TauCeti.elementarySubgroup (Fin n) R,
      vecMul a (β : Matrix (Fin n) (Fin n) R) = Pi.single ⟨0, by omega⟩ 1 :=
  elementaryRowEquiv_iff.mp (elementaryRowEquiv_single_of_euclideanDomain hn ha)

/-- Concrete positive witness over `ℤ` in rank `2`: `![2, 3]` is elementarily equivalent to
`Pi.single 0 1`. -/
theorem elementaryRowEquiv_int_two_three_single :
    ElementaryRowEquiv ℤ ![2, 3] (Pi.single 0 1) := by
  have ha : Module.IsUnimodular ℤ (![2, 3] : Fin 2 → ℤ) :=
    isRightUnimodularRow_iff_isUnimodular.mp
      (isRightUnimodularRow_iff.mpr ⟨![(-1 : ℤ), 1], by decide⟩)
  exact elementaryRowEquiv_single_of_euclideanDomain (by decide) ha

/-- Concrete positive witness over `ℤ` in rank `3`: `![2, 3, 5]` is elementarily equivalent to
`Pi.single 0 1`. -/
theorem elementaryRowEquiv_int_two_three_five_single :
    ElementaryRowEquiv ℤ ![2, 3, 5] (Pi.single 0 1) := by
  have ha : Module.IsUnimodular ℤ (![2, 3, 5] : Fin 3 → ℤ) :=
    isRightUnimodularRow_iff_isUnimodular.mp
      (isRightUnimodularRow_iff.mpr ⟨![(-1 : ℤ), 1, 0], by decide⟩)
  exact elementaryRowEquiv_single_of_euclideanDomain (by decide) ha

/-- Sharpness witness for `2 ≤ n`: in rank `1`, the unimodular row `![(-1 : ℤ)]` is not
elementarily equivalent to `Pi.single 0 1`. -/
theorem not_elementaryRowEquiv_int_fin_one_neg_one :
    ¬ ElementaryRowEquiv ℤ ![(-1 : ℤ)] (Pi.single 0 1) := by
  intro h
  obtain ⟨g, hg, hvec⟩ := elementaryRowEquiv_iff.mp h
  have hbot : TauCeti.elementarySubgroup (Fin 1) ℤ = ⊥ :=
    eq_bot_iff.mpr (TauCeti.elementarySubgroup_le_iff.mpr fun i j hij _ ↦
      False.elim (hij (Subsingleton.elim i j)))
  have hg1 : g = 1 := by
    rw [hbot, Subgroup.mem_bot] at hg
    exact hg
  have h0 := congrFun hvec 0
  rw [hg1, Units.val_one, vecMul_one] at h0
  simp at h0

end EuclideanRowReduction

end Matrix
