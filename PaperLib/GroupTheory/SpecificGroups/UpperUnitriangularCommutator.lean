module

public import PaperLib.GroupTheory.Commutator.RelativeProbability
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

/-!
# Upper-Unitriangular Transvections, Steinberg Relations, and Iterated Free-Group Commutators

For a finite linearly ordered index type `m` and a ring `R`, this module develops the elementary
upper-unitriangular transvections `u_{i,j}(a) = I + a E_{i,j}` (`i < j`) inside
`TauCeti.upperUnitriangularGroup m R`, proves the Steinberg commutator and commutation relations
over arbitrary (not necessarily commutative) rings, establishes centrality of the corner
transvection `u_{⊥, ⊤}(c)`, evaluates left-normed iterated commutators (`Group.leftIteratedComm`)
along strictly increasing index chains, and applies the integral specialization `U_{n+2}(ℤ)` to
prove deletion triviality, infinite order, and existence of an explicit representation
`FreeGroup (Fin (n + 2)) →* U_{n+2}(ℤ) × Multiplicative ℤ` sending the iterated commutator of the
first `n + 1` generators and the last generator to a central subgroup isomorphic to
`Multiplicative (ℤ × ℤ)`.

## Main declarations

- `TauCeti.UpperUnitriangularGroup.upperTransvectionMatrix`,
  `TauCeti.UpperUnitriangularGroup.isUpperUnitriangular_upperTransvectionMatrix`,
  `TauCeti.UpperUnitriangularGroup.upperTransvection`,
  `TauCeti.UpperUnitriangularGroup.upperTransvectionHom`: elementary upper-unitriangular
  transvections and their injective additive one-parameter subgroups.
- `TauCeti.UpperUnitriangularGroup.commutator_upperTransvection_eq`,
  `TauCeti.UpperUnitriangularGroup.commute_upperTransvection_of_ne`,
  `TauCeti.UpperUnitriangularGroup.not_commute_upperTransvection_of_mul_ne_zero`: Steinberg
  commutator relations and sharpness.
- `TauCeti.UpperUnitriangularGroup.upperTransvection_mem_center`,
  `TauCeti.UpperUnitriangularGroup.upperTransvection_zero_last_mem_center`,
  `TauCeti.UpperUnitriangularGroup.upperTransvection_not_mem_center_fin_three`: centrality of
  corner transvections and non-central witness in `U_3(ℤ)`.
- `TauCeti.UpperUnitriangularGroup.leftIteratedComm_upperTransvection_one`,
  `TauCeti.UpperUnitriangularGroup.leftIteratedComm_upperTransvection`,
  `TauCeti.UpperUnitriangularGroup.leftIteratedComm_adjacentUpperTransvection_one`: Steinberg
  evaluation of `Group.leftIteratedComm` along strictly increasing index chains.
- `Group.leftIteratedComm_eq_one_of_eq_one`: deletion triviality for left-normed iterated
  commutators in arbitrary groups.
- `FreeGroup.leftIteratedCommGen`, `FreeGroup.leftIteratedCommInit`,
  `FreeGroup.mk_leftIteratedComm_of_eq_one`, `FreeGroup.leftIteratedComm_of_mem_normalClosure`:
  iterated free-group commutator words and normal-closure deletion triviality.
- `FreeGroup.toUpperUnitriangularHom`, `FreeGroup.orderOf_leftIteratedComm_of_injective`,
  `FreeGroup.leftIteratedComm_of_ne_one_of_injective`,
  `FreeGroup.toUpperUnitriangularProdHom`, `FreeGroup.centralIntSqHom`,
  `FreeGroup.centralIntSqMulEquiv`: integral upper-unitriangular representations, infinite order of
  iterated commutators of distinct free generators, and the central `ℤ²` subgroup isomorphism.

## References

* Dmitry Fuchs, Alexandre Kirillov, *Representations of the group of two-diagonal triangular
  matrices*, arXiv:2507.03769 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

namespace TauCeti.UpperUnitriangularGroup

section TransvectionMatrix

variable {m R : Type*}

/-- The elementary transvection matrix `I + a E_{i,j}` with `a` at entry `(i, j)`. -/
def upperTransvectionMatrix [DecidableEq m] [Zero R] [One R] [Add R]
    (i j : m) (a : R) : Matrix m m R :=
  1 + Matrix.single i j a

/-- Unfolding identity for `upperTransvectionMatrix`. -/
theorem upperTransvectionMatrix_def [DecidableEq m] [Zero R] [One R] [Add R]
    (i j : m) (a : R) :
    upperTransvectionMatrix i j a = 1 + Matrix.single i j a := by rfl

/-- Entrywise formula for `upperTransvectionMatrix`. -/
theorem upperTransvectionMatrix_apply [DecidableEq m] [Zero R] [One R] [Add R]
    (i j : m) (a : R) (p q : m) :
    upperTransvectionMatrix i j a p q =
      (if p = q then 1 else 0) + (if i = p ∧ j = q then a else 0) := by rfl

@[simp]
theorem upperTransvectionMatrix_zero [DecidableEq m] [AddZeroClass R] [One R] (i j : m) :
    upperTransvectionMatrix i j (0 : R) = 1 := by
  simp [upperTransvectionMatrix_def]

@[simp]
theorem upperTransvectionMatrix_apply_same [DecidableEq m] [AddZeroClass R] [One R]
    {i j : m} (hij : i ≠ j) (a : R) :
    upperTransvectionMatrix i j a i j = a := by
  simp [upperTransvectionMatrix_apply, hij]

@[simp]
theorem upperTransvectionMatrix_apply_diag [DecidableEq m] [AddZeroClass R] [One R]
    {i j : m} (hij : i ≠ j) (a : R) (k : m) :
    upperTransvectionMatrix i j a k k = 1 := by
  by_cases hik : i = k
  · subst hik
    simp [upperTransvectionMatrix_apply, hij.symm]
  · simp [upperTransvectionMatrix_apply, hik]

theorem upperTransvectionMatrix_apply_of_ne [DecidableEq m] [AddZeroClass R] [One R]
    {i j p q : m} (hpq : p ≠ q) (h : ¬ (i = p ∧ j = q)) (a : R) :
    upperTransvectionMatrix i j a p q = 0 := by
  simp [upperTransvectionMatrix_apply, hpq, h]

/-- Multiplying two elementary transvection matrices at the same off-diagonal position `(i, j)` adds
their parameters. -/
theorem upperTransvectionMatrix_mul_same [Fintype m] [DecidableEq m] [Semiring R]
    {i j : m} (hij : i ≠ j) (a b : R) :
    upperTransvectionMatrix i j a * upperTransvectionMatrix i j b =
      upperTransvectionMatrix i j (a + b) := by
  simp [upperTransvectionMatrix_def, Matrix.add_mul, Matrix.mul_add, hij.symm, add_assoc,
    Matrix.single_add]

/-- Every elementary transvection matrix `I + a E_{i,j}` with `i < j` is upper unitriangular. -/
theorem isUpperUnitriangular_upperTransvectionMatrix [LinearOrder m] [AddZeroClass R] [One R]
    {i j : m} (hij : i < j) (a : R) :
    (upperTransvectionMatrix i j a).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun p q hqp ↦ ?_, fun k ↦ upperTransvectionMatrix_apply_diag hij.ne a k⟩
  have hnot : ¬ (i = p ∧ j = q) := by
    rintro ⟨rfl, rfl⟩
    exact hij.asymm hqp
  exact upperTransvectionMatrix_apply_of_ne hqp.ne' hnot a

end TransvectionMatrix

section TransvectionGroup

variable {m R : Type*} [Fintype m] [LinearOrder m] [Ring R]

/-- The elementary upper-unitriangular transvection `I + a E_{i,j}` in
`TauCeti.upperUnitriangularGroup m R` for `i < j`. -/
noncomputable def upperTransvection {i j : m} (hij : i < j) (a : R) :
    upperUnitriangularGroup m R :=
  ⟨(isUpperUnitriangular_upperTransvectionMatrix hij a).toGL,
    toGL_mem_upperUnitriangularGroup _⟩

/-- The underlying matrix of `upperTransvection hij a` is `upperTransvectionMatrix i j a`. -/
theorem coe_upperTransvection {i j : m} (hij : i < j) (a : R) :
    ((upperTransvection hij a : GL m R) : Matrix m m R) = upperTransvectionMatrix i j a := by
  simp [upperTransvection]

@[simp]
theorem upperTransvection_apply {i j : m} (hij : i < j) (a : R) (p q : m) :
    ((upperTransvection hij a : GL m R) : Matrix m m R) p q =
      upperTransvectionMatrix i j a p q := by
  rw [coe_upperTransvection]

theorem upperTransvection_apply_same {i j : m} (hij : i < j) (a : R) :
    ((upperTransvection hij a : GL m R) : Matrix m m R) i j = a := by
  simp [hij.ne]

@[simp]
theorem upperTransvection_zero {i j : m} (hij : i < j) :
    upperTransvection hij (0 : R) = 1 := by
  ext p q hpq
  simp [hpq.ne]

@[simp]
theorem upperTransvection_mul {i j : m} (hij : i < j) (a b : R) :
    upperTransvection hij a * upperTransvection hij b = upperTransvection hij (a + b) := by
  apply Subtype.ext
  apply Units.ext
  change ((upperTransvection hij a : GL m R) : Matrix m m R) *
      ((upperTransvection hij b : GL m R) : Matrix m m R) =
    ((upperTransvection hij (a + b) : GL m R) : Matrix m m R)
  rw [coe_upperTransvection, coe_upperTransvection, coe_upperTransvection]
  exact upperTransvectionMatrix_mul_same hij.ne a b

@[simp]
theorem upperTransvection_inv {i j : m} (hij : i < j) (a : R) :
    (upperTransvection hij a)⁻¹ = upperTransvection hij (-a) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [upperTransvection_mul, add_neg_cancel, upperTransvection_zero]

@[simp]
theorem upperTransvection_pow {i j : m} (hij : i < j) (a : R) (k : ℕ) :
    upperTransvection hij a ^ k = upperTransvection hij ((k : R) * a) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, upperTransvection_mul, Nat.cast_succ, add_mul, one_mul]

@[simp]
theorem upperTransvection_zpow {i j : m} (hij : i < j) (a : R) (k : ℤ) :
    upperTransvection hij a ^ k = upperTransvection hij ((k : R) * a) := by
  cases k with
  | ofNat n => simp
  | negSucc n =>
      rw [zpow_negSucc, upperTransvection_pow, upperTransvection_inv, Int.cast_negSucc,
        Nat.cast_succ, neg_mul]

/-- The parameter map `a ↦ u_{i,j}(a)` into `upperUnitriangularGroup m R` is injective. -/
theorem upperTransvection_injective {i j : m} (hij : i < j) :
    Function.Injective (upperTransvection (R := R) hij) := by
  intro a b hab
  have h := congrArg (fun g : upperUnitriangularGroup m R ↦
    ((g : GL m R) : Matrix m m R) i j) hab
  simpa [hij.ne] using h

@[simp]
theorem upperTransvection_eq_one_iff {i j : m} (hij : i < j) {a : R} :
    upperTransvection hij a = 1 ↔ a = 0 :=
  ⟨fun h ↦ upperTransvection_injective hij (h.trans (upperTransvection_zero hij).symm),
    fun h ↦ h ▸ upperTransvection_zero hij⟩

/-- Over a nontrivial ring, every unit-parameter transvection `u_{i,j}(1)` is nontrivial. -/
theorem upperTransvection_one_ne_one [Nontrivial R] {i j : m} (hij : i < j) :
    upperTransvection hij (1 : R) ≠ 1 := by
  simp

/-- Over a ring of characteristic zero, the integer powers of `u_{i,j}(1)` are pairwise
distinct. -/
theorem upperTransvection_zpow_injective [CharZero R] {i j : m} (hij : i < j) :
    Function.Injective (fun k : ℤ ↦ upperTransvection hij (1 : R) ^ k) := by
  intro k l hkl
  simp only [upperTransvection_zpow, mul_one] at hkl
  exact Int.cast_injective (upperTransvection_injective hij hkl)

/-- Over a ring of characteristic zero, `u_{i,j}(1)` has infinite order (`orderOf = 0`). -/
theorem orderOf_upperTransvection_one [CharZero R] {i j : m} (hij : i < j) :
    orderOf (upperTransvection hij (1 : R)) = 0 := by
  rw [orderOf_eq_zero_iff, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  rw [upperTransvection_pow, mul_one, upperTransvection_eq_one_iff, Nat.cast_eq_zero] at hpow
  exact hn.ne' hpow

/-- The additive one-parameter subgroup `Multiplicative R →* upperUnitriangularGroup m R`
corresponding to a strict upper-triangular position `i < j`. -/
noncomputable def upperTransvectionHom {i j : m} (hij : i < j) :
    Multiplicative R →* upperUnitriangularGroup m R where
  toFun x := upperTransvection hij (Multiplicative.toAdd x)
  map_one' := upperTransvection_zero hij
  map_mul' x y := (upperTransvection_mul hij (Multiplicative.toAdd x) (Multiplicative.toAdd y)).symm

@[simp]
theorem upperTransvectionHom_apply {i j : m} (hij : i < j) (x : Multiplicative R) :
    upperTransvectionHom hij x = upperTransvection hij (Multiplicative.toAdd x) := by rfl

/-- Every elementary one-parameter subgroup homomorphism `upperTransvectionHom hij` is
injective. -/
theorem upperTransvectionHom_injective {i j : m} (hij : i < j) :
    Function.Injective (upperTransvectionHom (R := R) hij) :=
  fun _ _ hxy ↦ Multiplicative.toAdd.injective (upperTransvection_injective hij hxy)

/-- **Steinberg commutator relation**: for `i < j < k` over an arbitrary ring `R`,
`⁅u_{i,j}(a), u_{j,k}(b)⁆ = u_{i,k}(a * b)`. -/
theorem commutator_upperTransvection_eq {i j k : m} (hij : i < j) (hjk : j < k) (a b : R) :
    ⁅upperTransvection hij a, upperTransvection hjk b⁆ =
      upperTransvection (hij.trans hjk) (a * b) := by
  have hik : i < k := hij.trans hjk
  rw [commutatorElement_def, upperTransvection_inv, upperTransvection_inv]
  apply Subtype.ext
  apply Units.ext
  change (((upperTransvection hij a : GL m R) : Matrix m m R) *
      ((upperTransvection hjk b : GL m R) : Matrix m m R) *
      ((upperTransvection hij (-a) : GL m R) : Matrix m m R) *
      ((upperTransvection hjk (-b) : GL m R) : Matrix m m R)) =
    ((upperTransvection hik (a * b) : GL m R) : Matrix m m R)
  rw [coe_upperTransvection, coe_upperTransvection, coe_upperTransvection, coe_upperTransvection,
    coe_upperTransvection]
  simp only [upperTransvectionMatrix_def, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne,
    hij.ne', hjk.ne', hik.ne', ne_eq, not_false_eq_true, add_zero, mul_neg, neg_mul,
    ← Matrix.single_neg]
  abel

/-- **Steinberg commutation relation**: elementary upper-unitriangular transvections at `(i, j)`
and `(k, l)` commute whenever `j ≠ k` and `l ≠ i`. -/
theorem commute_upperTransvection_of_ne {i j k l : m} (hij : i < j) (hkl : k < l)
    (hjk : j ≠ k) (hli : l ≠ i) (a b : R) :
    Commute (upperTransvection hij a) (upperTransvection hkl b) := by
  rw [commute_iff_eq]
  apply Subtype.ext
  apply Units.ext
  change ((upperTransvection hij a : GL m R) : Matrix m m R) *
      ((upperTransvection hkl b : GL m R) : Matrix m m R) =
    ((upperTransvection hkl b : GL m R) : Matrix m m R) *
      ((upperTransvection hij a : GL m R) : Matrix m m R)
  rw [coe_upperTransvection, coe_upperTransvection]
  simp only [upperTransvectionMatrix_def, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.single_mul_single_of_ne, hjk, hli, ne_eq, not_false_eq_true, add_zero]
  abel

/-- Corollary of the Steinberg commutation relation: the commutator of `u_{i,j}(a)` and
`u_{k,l}(b)` is `1` whenever `j ≠ k` and `l ≠ i`. -/
theorem commutator_upperTransvection_eq_one_of_ne {i j k l : m} (hij : i < j) (hkl : k < l)
    (hjk : j ≠ k) (hli : l ≠ i) (a b : R) :
    ⁅upperTransvection hij a, upperTransvection hkl b⁆ = 1 :=
  commutatorElement_eq_one_iff_commute.mpr (commute_upperTransvection_of_ne hij hkl hjk hli a b)

/-- Sharpness of the Steinberg commutation hypothesis `j ≠ k`: when `i < j < k` and `a * b ≠ 0`,
the transvections `u_{i,j}(a)` and `u_{j,k}(b)` do not commute. -/
theorem not_commute_upperTransvection_of_mul_ne_zero {i j k : m} (hij : i < j) (hjk : j < k)
    {a b : R} (hab : a * b ≠ 0) :
    ¬ Commute (upperTransvection hij a) (upperTransvection hjk b) := by
  intro hcomm
  have h1 : ⁅upperTransvection hij a, upperTransvection hjk b⁆ = 1 :=
    commutatorElement_eq_one_iff_commute.mpr hcomm
  rw [commutator_upperTransvection_eq, upperTransvection_eq_one_iff] at h1
  exact hab h1

/-- **Corner centrality**: when `m` has bottom `⊥` and top `⊤` with `⊥ < ⊤`, every corner
transvection `u_{⊥, ⊤}(c)` lies in the center of `upperUnitriangularGroup m R`. -/
theorem upperTransvection_mem_center [OrderBot m] [OrderTop m] (hbt : (⊥ : m) < ⊤) (c : R) :
    upperTransvection hbt c ∈ Subgroup.center (upperUnitriangularGroup m R) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  apply Units.ext
  change ((g : GL m R) : Matrix m m R) *
      ((upperTransvection hbt c : GL m R) : Matrix m m R) =
    ((upperTransvection hbt c : GL m R) : Matrix m m R) *
      ((g : GL m R) : Matrix m m R)
  rw [coe_upperTransvection, upperTransvectionMatrix_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul]
  have hleft : ((g : GL m R) : Matrix m m R) * Matrix.single (⊥ : m) (⊤ : m) c =
      Matrix.single (⊥ : m) (⊤ : m) c := by
    ext p q
    by_cases hq : q = ⊤
    · subst hq
      rw [Matrix.mul_single_apply_same]
      by_cases hp : p = ⊥
      · subst hp; simp [apply_diag]
      · have hbot_lt : (⊥ : m) < p := lt_of_le_of_ne bot_le (Ne.symm hp)
        rw [isUpperTriangular g hbot_lt, zero_mul, Matrix.single_apply_of_row_ne (Ne.symm hp)]
    · rw [Matrix.mul_single_apply_of_ne (hbj := hq), Matrix.single_apply_of_col_ne _ _ (Ne.symm hq)]
  have hright : Matrix.single (⊥ : m) (⊤ : m) c * ((g : GL m R) : Matrix m m R) =
      Matrix.single (⊥ : m) (⊤ : m) c := by
    ext p q
    by_cases hp : p = ⊥
    · subst hp
      rw [Matrix.single_mul_apply_same]
      by_cases hq : q = ⊤
      · subst hq; simp [apply_diag]
      · have hq_lt : q < (⊤ : m) := lt_of_le_of_ne le_top hq
        rw [isUpperTriangular g hq_lt, mul_zero, Matrix.single_apply_of_col_ne _ _ (Ne.symm hq)]
    · rw [Matrix.single_mul_apply_of_ne (h := hp), Matrix.single_apply_of_row_ne (Ne.symm hp)]
  rw [hleft, hright]

/-- Specialization of corner centrality to `Fin (n + 2)`: the upper-right corner transvection
`u_{0, n + 1}(c)` is central in `upperUnitriangularGroup (Fin (n + 2)) R`. -/
theorem upperTransvection_zero_last_mem_center {n : ℕ}
    (h : (0 : Fin (n + 2)) < Fin.last (n + 1)) (c : R) :
    upperTransvection h c ∈ Subgroup.center (upperUnitriangularGroup (Fin (n + 2)) R) :=
  upperTransvection_mem_center (m := Fin (n + 2)) h c

/-- Sharpness witness for corner centrality: in the discrete Heisenberg group `U_3(ℤ)`, the
superdiagonal transvection `u_{0,1}(1)` is not central. -/
theorem upperTransvection_not_mem_center_fin_three :
    upperTransvection (R := ℤ) (show (0 : Fin 3) < 1 by decide) 1 ∉
      Subgroup.center (upperUnitriangularGroup (Fin 3) ℤ) := by
  intro hmem
  have hcomm : Commute
      (upperTransvection (R := ℤ) (show (0 : Fin 3) < 1 by decide) 1)
      (upperTransvection (R := ℤ) (show (1 : Fin 3) < 2 by decide) 1) :=
    (Subgroup.mem_center_iff.mp hmem _).symm
  exact not_commute_upperTransvection_of_mul_ne_zero
    (show (0 : Fin 3) < 1 by decide) (show (1 : Fin 3) < 2 by decide) (by decide : (1 : ℤ) * 1 ≠ 0)
    hcomm

/-- Steinberg evaluation of the left-normed iterated commutator of unit-parameter transvections
along any strictly monotone chain `idx : Fin (k + 2) → m` over an arbitrary ring `R`. -/
theorem leftIteratedComm_upperTransvection_one {k : ℕ} {idx : Fin (k + 2) → m}
    (hidx : StrictMono idx) :
    Group.leftIteratedComm k
        (fun i : Fin (k + 1) ↦ upperTransvection (hidx (Fin.castSucc_lt_succ (i := i))) (1 : R)) =
      upperTransvection
        (hidx (Fin.lt_def.mpr (Nat.zero_lt_succ k) : (0 : Fin (k + 2)) < Fin.last (k + 1)))
        (1 : R) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Group.leftIteratedComm_succ]
      have hinit : Fin.init
          (fun i : Fin (k + 2) ↦
            upperTransvection (hidx (Fin.castSucc_lt_succ (i := i))) (1 : R)) =
          fun i : Fin (k + 1) ↦
            upperTransvection
              ((hidx.comp Fin.strictMono_castSucc) (Fin.castSucc_lt_succ (i := i))) (1 : R) :=
        funext fun _ ↦ rfl
      rw [hinit, ih (hidx.comp Fin.strictMono_castSucc)]
      rw [commutator_upperTransvection_eq]
      ext p q hpq
      simp [Fin.castSucc_zero, Fin.succ_last]

/-- Adjacent-superdiagonal specialization of `leftIteratedComm_upperTransvection_one` in
`upperUnitriangularGroup (Fin (k + 2)) R`: the left-normed iterated commutator of the `k + 1`
adjacent superdiagonal transvections `u_{i, i + 1}(1)` is the corner transvection
`u_{0, k + 1}(1)`. -/
theorem leftIteratedComm_adjacentUpperTransvection_one (k : ℕ) :
    Group.leftIteratedComm k
        (fun i : Fin (k + 1) ↦ upperTransvection (Fin.castSucc_lt_succ (i := i)) (1 : R)) =
      upperTransvection
        (Fin.lt_def.mpr (Nat.zero_lt_succ k) : (0 : Fin (k + 2)) < Fin.last (k + 1)) (1 : R) :=
  leftIteratedComm_upperTransvection_one (idx := id) strictMono_id

end TransvectionGroup

section TransvectionCommRing

variable {m R : Type*} [Fintype m] [LinearOrder m] [CommRing R]

/-- Steinberg evaluation of the left-normed iterated commutator of parameterized transvections
along any strictly monotone chain `idx : Fin (k + 2) → m` over a commutative ring `R`. -/
theorem leftIteratedComm_upperTransvection {k : ℕ} {idx : Fin (k + 2) → m}
    (hidx : StrictMono idx) (a : Fin (k + 1) → R) :
    Group.leftIteratedComm k
        (fun i : Fin (k + 1) ↦
          upperTransvection (hidx (Fin.castSucc_lt_succ (i := i))) (a i)) =
      upperTransvection
        (hidx (Fin.lt_def.mpr (Nat.zero_lt_succ k) : (0 : Fin (k + 2)) < Fin.last (k + 1)))
        (∏ i, a i) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Group.leftIteratedComm_succ]
      have hinit : Fin.init
          (fun i : Fin (k + 2) ↦
            upperTransvection (hidx (Fin.castSucc_lt_succ (i := i))) (a i)) =
          fun i : Fin (k + 1) ↦
            upperTransvection
              ((hidx.comp Fin.strictMono_castSucc) (Fin.castSucc_lt_succ (i := i)))
              (a i.castSucc) :=
        funext fun _ ↦ rfl
      rw [hinit, ih (hidx.comp Fin.strictMono_castSucc) (fun i ↦ a i.castSucc),
        commutator_upperTransvection_eq]
      ext p q hpq
      simp [Fin.castSucc_zero, Fin.succ_last, Fin.prod_univ_castSucc]

end TransvectionCommRing

end TauCeti.UpperUnitriangularGroup

namespace Group

/-- Deletion triviality: if any entry of `f : Fin (n + 1) → G` equals `1`, then its left-normed
iterated commutator `Group.leftIteratedComm n f` equals `1`. -/
theorem leftIteratedComm_eq_one_of_eq_one {G : Type*} [Group G] :
    ∀ {n : ℕ} {f : Fin (n + 1) → G} {i : Fin (n + 1)}, f i = 1 →
      Group.leftIteratedComm n f = 1
  | 0, _, i, hi => by
      rw [Fin.eq_zero i] at hi
      exact hi
  | n + 1, f, i, hi => by
      rw [Group.leftIteratedComm_succ]
      refine Fin.lastCases ?_ ?_ i hi
      · intro hlast
        rw [hlast, commutatorElement_one_right]
      · intro j hj
        rw [leftIteratedComm_eq_one_of_eq_one (i := j) hj, commutatorElement_one_left]

end Group

namespace FreeGroup

open TauCeti TauCeti.UpperUnitriangularGroup

/-- The left-normed iterated commutator `[x_0, x_1, ..., x_n]` of all `n + 1` generators in
`FreeGroup (Fin (n + 1))`. -/
def leftIteratedCommGen (n : ℕ) : FreeGroup (Fin (n + 1)) :=
  Group.leftIteratedComm n (fun i ↦ FreeGroup.of i)

/-- Unfolding identity for `FreeGroup.leftIteratedCommGen`. -/
theorem leftIteratedCommGen_def (n : ℕ) :
    leftIteratedCommGen n = Group.leftIteratedComm n (fun i ↦ FreeGroup.of i) := by rfl

@[simp]
theorem leftIteratedCommGen_zero : leftIteratedCommGen 0 = FreeGroup.of 0 := by rfl

@[simp]
theorem leftIteratedCommGen_one :
    leftIteratedCommGen 1 = ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ := by rfl

/-- Recursive unfolding of `FreeGroup.leftIteratedCommGen` at `n + 1`. -/
theorem leftIteratedCommGen_succ (n : ℕ) :
    leftIteratedCommGen (n + 1) =
      ⁅FreeGroup.map Fin.castSucc (leftIteratedCommGen n),
        FreeGroup.of (Fin.last (n + 1))⁆ := by
  rw [leftIteratedCommGen_def, Group.leftIteratedComm_succ, leftIteratedCommGen_def,
    MonoidHom.map_leftIteratedComm]
  rfl

/-- The left-normed iterated commutator `[x_0, x_1, ..., x_n]` of the first `n + 1` generators
inside `FreeGroup (Fin (n + 2))`, leaving `FreeGroup.of (Fin.last (n + 1))` as an additional
independent generator. -/
def leftIteratedCommInit (n : ℕ) : FreeGroup (Fin (n + 2)) :=
  Group.leftIteratedComm n (fun i : Fin (n + 1) ↦ FreeGroup.of i.castSucc)

/-- Unfolding identity for `FreeGroup.leftIteratedCommInit`. -/
theorem leftIteratedCommInit_def (n : ℕ) :
    leftIteratedCommInit n =
      Group.leftIteratedComm n (fun i : Fin (n + 1) ↦ FreeGroup.of i.castSucc) := by rfl

@[simp]
theorem leftIteratedCommInit_zero : leftIteratedCommInit 0 = FreeGroup.of (0 : Fin 2) := by rfl

@[simp]
theorem leftIteratedCommInit_one :
    leftIteratedCommInit 1 = ⁅FreeGroup.of (0 : Fin 3), FreeGroup.of (1 : Fin 3)⁆ := by rfl

/-- `leftIteratedCommInit n` is the image of `leftIteratedCommGen n` under `Fin.castSucc`. -/
theorem leftIteratedCommInit_eq_map (n : ℕ) :
    leftIteratedCommInit n = FreeGroup.map Fin.castSucc (leftIteratedCommGen n) := by
  rw [leftIteratedCommInit_def, leftIteratedCommGen_def, MonoidHom.map_leftIteratedComm]
  rfl

/-- **Quotient deletion triviality**: killing any participating generator `g i` sends the
left-normed iterated commutator of `fun j ↦ FreeGroup.of (g j)` to `1` in
`FreeGroup α ⧸ Subgroup.normalClosure {FreeGroup.of (g i)}`. -/
theorem mk_leftIteratedComm_of_eq_one {α : Type*} {n : ℕ} (g : Fin (n + 1) → α)
    (i : Fin (n + 1)) :
    QuotientGroup.mk
        (s := Subgroup.normalClosure ({FreeGroup.of (g i)} : Set (FreeGroup α)))
        (Group.leftIteratedComm n (fun j ↦ FreeGroup.of (g j))) = 1 := by
  change QuotientGroup.mk' (Subgroup.normalClosure ({FreeGroup.of (g i)} : Set (FreeGroup α)))
      (Group.leftIteratedComm n (fun j ↦ FreeGroup.of (g j))) = 1
  rw [MonoidHom.map_leftIteratedComm]
  refine Group.leftIteratedComm_eq_one_of_eq_one (i := i) ?_
  change QuotientGroup.mk (FreeGroup.of (g i)) = 1
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure rfl)

/-- Membership form of quotient deletion triviality: the left-normed iterated commutator of
`fun j ↦ FreeGroup.of (g j)` lies in the normal closure of each participating generator
`FreeGroup.of (g i)`. -/
theorem leftIteratedComm_of_mem_normalClosure {α : Type*} {n : ℕ} (g : Fin (n + 1) → α)
    (i : Fin (n + 1)) :
    Group.leftIteratedComm n (fun j ↦ FreeGroup.of (g j)) ∈
      Subgroup.normalClosure ({FreeGroup.of (g i)} : Set (FreeGroup α)) :=
  (QuotientGroup.eq_one_iff _).mp (mk_leftIteratedComm_of_eq_one g i)

/-- Deleting any generator `i : Fin (n + 1)` trivializes `leftIteratedCommGen n`. -/
theorem mk_leftIteratedCommGen_eq_one {n : ℕ} (i : Fin (n + 1)) :
    QuotientGroup.mk
        (s := Subgroup.normalClosure ({FreeGroup.of i} : Set (FreeGroup (Fin (n + 1)))))
        (leftIteratedCommGen n) = 1 :=
  mk_leftIteratedComm_of_eq_one id i

/-- Deleting any of the first `n + 1` generators `i.castSucc` trivializes
`leftIteratedCommInit n`. -/
theorem mk_leftIteratedCommInit_eq_one {n : ℕ} (i : Fin (n + 1)) :
    QuotientGroup.mk
        (s := Subgroup.normalClosure
          ({FreeGroup.of i.castSucc} : Set (FreeGroup (Fin (n + 2)))))
        (leftIteratedCommInit n) = 1 :=
  mk_leftIteratedComm_of_eq_one Fin.castSucc i

/-- Explicit representation `FreeGroup (Fin (n + 1)) →* U_{n+2}(ℤ)` sending the `i`-th generator
to the adjacent superdiagonal transvection `u_{i, i + 1}(1)`. -/
noncomputable def toUpperUnitriangularHom (n : ℕ) :
    FreeGroup (Fin (n + 1)) →* upperUnitriangularGroup (Fin (n + 2)) ℤ :=
  FreeGroup.lift fun i : Fin (n + 1) ↦
    upperTransvection (Fin.castSucc_lt_succ (i := i)) (1 : ℤ)

@[simp]
theorem toUpperUnitriangularHom_of (n : ℕ) (i : Fin (n + 1)) :
    toUpperUnitriangularHom n (FreeGroup.of i) =
      upperTransvection (Fin.castSucc_lt_succ (i := i)) (1 : ℤ) := by
  simp [toUpperUnitriangularHom]

/-- `toUpperUnitriangularHom n` sends `leftIteratedCommGen n` to the corner transvection
`u_{0, n + 1}(1)` in `U_{n+2}(ℤ)`. -/
@[simp]
theorem toUpperUnitriangularHom_leftIteratedCommGen (n : ℕ) :
    toUpperUnitriangularHom n (leftIteratedCommGen n) =
      upperTransvection
        (Fin.lt_def.mpr (Nat.zero_lt_succ n) : (0 : Fin (n + 2)) < Fin.last (n + 1)) (1 : ℤ) := by
  rw [leftIteratedCommGen_def, MonoidHom.map_leftIteratedComm]
  simpa only [toUpperUnitriangularHom_of] using
    leftIteratedComm_adjacentUpperTransvection_one (R := ℤ) n

/-- The image of `leftIteratedCommGen n` under `toUpperUnitriangularHom n` is central in
`U_{n+2}(ℤ)`. -/
theorem toUpperUnitriangularHom_leftIteratedCommGen_mem_center (n : ℕ) :
    toUpperUnitriangularHom n (leftIteratedCommGen n) ∈
      Subgroup.center (upperUnitriangularGroup (Fin (n + 2)) ℤ) := by
  rw [toUpperUnitriangularHom_leftIteratedCommGen]
  exact upperTransvection_zero_last_mem_center _ 1

/-- The image of `leftIteratedCommGen n` under `toUpperUnitriangularHom n` has infinite order
(`orderOf = 0`). -/
theorem orderOf_toUpperUnitriangularHom_leftIteratedCommGen (n : ℕ) :
    orderOf (toUpperUnitriangularHom n (leftIteratedCommGen n)) = 0 := by
  rw [toUpperUnitriangularHom_leftIteratedCommGen]
  exact orderOf_upperTransvection_one (R := ℤ) _

/-- For any injective family `g : Fin (n + 1) → α`, the left-normed iterated commutator of the
distinct free generators `FreeGroup.of (g i)` has infinite order (`orderOf = 0`) in
`FreeGroup α`. -/
theorem orderOf_leftIteratedComm_of_injective {α : Type*} {n : ℕ} {g : Fin (n + 1) → α}
    (hg : Function.Injective g) :
    orderOf (Group.leftIteratedComm n (fun i ↦ FreeGroup.of (g i))) = 0 := by
  classical
  let φ : FreeGroup α →* upperUnitriangularGroup (Fin (n + 2)) ℤ :=
    FreeGroup.lift fun a ↦
      if h : ∃ i : Fin (n + 1), g i = a then
        upperTransvection (Fin.castSucc_lt_succ (i := h.choose)) (1 : ℤ)
      else 1
  have hφ : ∀ i : Fin (n + 1),
      φ (FreeGroup.of (g i)) = upperTransvection (Fin.castSucc_lt_succ (i := i)) (1 : ℤ) := by
    intro i
    have hex : ∃ j : Fin (n + 1), g j = g i := ⟨i, rfl⟩
    have hch : hex.choose = i := hg hex.choose_spec
    simp [φ, hex, hch]
  have himg : φ (Group.leftIteratedComm n (fun i ↦ FreeGroup.of (g i))) =
      upperTransvection
        (Fin.lt_def.mpr (Nat.zero_lt_succ n) : (0 : Fin (n + 2)) < Fin.last (n + 1)) (1 : ℤ) := by
    rw [MonoidHom.map_leftIteratedComm]
    simpa only [hφ] using leftIteratedComm_adjacentUpperTransvection_one (R := ℤ) n
  rw [orderOf_eq_zero_iff, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, hpow⟩
  have hpow' : φ (Group.leftIteratedComm n (fun i ↦ FreeGroup.of (g i))) ^ k = 1 := by
    rw [← _root_.map_pow, hpow, _root_.map_one]
  rw [himg, upperTransvection_pow, mul_one, upperTransvection_eq_one_iff, Nat.cast_eq_zero] at hpow'
  exact hk.ne' hpow'

/-- Non-vacuity witness: for any injective family `g : Fin (n + 1) → α`, the left-normed iterated
commutator of the distinct free generators `FreeGroup.of (g i)` is nontrivial. -/
theorem leftIteratedComm_of_ne_one_of_injective {α : Type*} {n : ℕ} {g : Fin (n + 1) → α}
    (hg : Function.Injective g) :
    Group.leftIteratedComm n (fun i ↦ FreeGroup.of (g i)) ≠ 1 := by
  intro h1
  have hord := orderOf_leftIteratedComm_of_injective hg
  rw [h1, orderOf_one] at hord
  exact one_ne_zero hord

/-- `leftIteratedCommGen n` is nontrivial in `FreeGroup (Fin (n + 1))` for every `n : ℕ`. -/
theorem leftIteratedCommGen_ne_one (n : ℕ) : leftIteratedCommGen n ≠ 1 :=
  leftIteratedComm_of_ne_one_of_injective Function.injective_id

/-- `leftIteratedCommInit n` is nontrivial in `FreeGroup (Fin (n + 2))` for every `n : ℕ`. -/
theorem leftIteratedCommInit_ne_one (n : ℕ) : leftIteratedCommInit n ≠ 1 :=
  leftIteratedComm_of_ne_one_of_injective (Fin.castSucc_injective (n + 1))

/-- Explicit representation
`FreeGroup (Fin (n + 2)) →* U_{n+2}(ℤ) × Multiplicative ℤ` sending each initial generator
`i.castSucc` (`i : Fin (n + 1)`) to `(u_{i, i + 1}(1), 1)` and the last generator
`Fin.last (n + 1)` to `(1, Multiplicative.ofAdd 1)`. -/
noncomputable def toUpperUnitriangularProdHom (n : ℕ) :
    FreeGroup (Fin (n + 2)) →* upperUnitriangularGroup (Fin (n + 2)) ℤ × Multiplicative ℤ :=
  FreeGroup.lift <|
    Fin.lastCases
      (1, Multiplicative.ofAdd (1 : ℤ))
      (fun i : Fin (n + 1) ↦ (upperTransvection (Fin.castSucc_lt_succ (i := i)) (1 : ℤ), 1))

@[simp]
theorem toUpperUnitriangularProdHom_of_castSucc (n : ℕ) (i : Fin (n + 1)) :
    toUpperUnitriangularProdHom n (FreeGroup.of i.castSucc) =
      (upperTransvection (Fin.castSucc_lt_succ (i := i)) (1 : ℤ), 1) := by
  simp [toUpperUnitriangularProdHom]

@[simp]
theorem toUpperUnitriangularProdHom_of_last (n : ℕ) :
    toUpperUnitriangularProdHom n (FreeGroup.of (Fin.last (n + 1))) =
      (1, Multiplicative.ofAdd (1 : ℤ)) := by
  simp [toUpperUnitriangularProdHom]

/-- `toUpperUnitriangularProdHom n` sends `leftIteratedCommInit n` to `(u_{0, n + 1}(1), 1)`. -/
@[simp]
theorem toUpperUnitriangularProdHom_leftIteratedCommInit (n : ℕ) :
    toUpperUnitriangularProdHom n (leftIteratedCommInit n) =
      (upperTransvection
        (Fin.lt_def.mpr (Nat.zero_lt_succ n) : (0 : Fin (n + 2)) < Fin.last (n + 1)) (1 : ℤ),
        1) := by
  have hfst : MonoidHom.fst (upperUnitriangularGroup (Fin (n + 2)) ℤ) (Multiplicative ℤ)
      (toUpperUnitriangularProdHom n (leftIteratedCommInit n)) =
      upperTransvection
        (Fin.lt_def.mpr (Nat.zero_lt_succ n) : (0 : Fin (n + 2)) < Fin.last (n + 1)) (1 : ℤ) := by
    rw [leftIteratedCommInit_def, ← MonoidHom.comp_apply, MonoidHom.map_leftIteratedComm]
    simpa only [MonoidHom.comp_apply, toUpperUnitriangularProdHom_of_castSucc,
      MonoidHom.coe_fst] using leftIteratedComm_adjacentUpperTransvection_one (R := ℤ) n
  have hsnd : MonoidHom.snd (upperUnitriangularGroup (Fin (n + 2)) ℤ) (Multiplicative ℤ)
      (toUpperUnitriangularProdHom n (leftIteratedCommInit n)) = 1 := by
    rw [leftIteratedCommInit_def, ← MonoidHom.comp_apply, MonoidHom.map_leftIteratedComm]
    refine Group.leftIteratedComm_eq_one_of_eq_one (i := 0) ?_
    rw [MonoidHom.comp_apply, toUpperUnitriangularProdHom_of_castSucc]
    rfl
  exact Prod.ext hfst hsnd

/-- The canonical central `ℤ²` embedding
`Multiplicative (ℤ × ℤ) →* U_{n+2}(ℤ) × Multiplicative ℤ` mapping `(a, b)` to
`(u_{0, n + 1}(a), Multiplicative.ofAdd b)`. -/
noncomputable def centralIntSqHom (n : ℕ) :
    Multiplicative (ℤ × ℤ) →* upperUnitriangularGroup (Fin (n + 2)) ℤ × Multiplicative ℤ where
  toFun x :=
    (upperTransvection
        (Fin.lt_def.mpr (Nat.zero_lt_succ n) : (0 : Fin (n + 2)) < Fin.last (n + 1))
        (Multiplicative.toAdd x).1,
      Multiplicative.ofAdd (Multiplicative.toAdd x).2)
  map_one' := by simp
  map_mul' x y := by
    apply Prod.ext
    · exact (upperTransvection_mul
        (Fin.lt_def.mpr (Nat.zero_lt_succ n) : (0 : Fin (n + 2)) < Fin.last (n + 1)) _ _).symm
    · simp [ofAdd_add]

@[simp]
theorem centralIntSqHom_apply (n : ℕ) (x : Multiplicative (ℤ × ℤ)) :
    centralIntSqHom n x =
      (upperTransvection
          (Fin.lt_def.mpr (Nat.zero_lt_succ n) : (0 : Fin (n + 2)) < Fin.last (n + 1))
          (Multiplicative.toAdd x).1,
        Multiplicative.ofAdd (Multiplicative.toAdd x).2) := by rfl

/-- `centralIntSqHom n` is injective. -/
theorem centralIntSqHom_injective (n : ℕ) : Function.Injective (centralIntSqHom n) := by
  intro x y hxy
  simp only [centralIntSqHom_apply] at hxy
  obtain ⟨h1', h2'⟩ := Prod.mk.inj hxy
  exact Multiplicative.toAdd.injective (Prod.ext
    (upperTransvection_injective
      (Fin.lt_def.mpr (Nat.zero_lt_succ n) : (0 : Fin (n + 2)) < Fin.last (n + 1)) h1')
    (Multiplicative.ofAdd.injective h2'))

/-- The range of `centralIntSqHom n` is contained in the center of
`U_{n+2}(ℤ) × Multiplicative ℤ`. -/
theorem centralIntSqHom_range_le_center (n : ℕ) :
    (centralIntSqHom n).range ≤
      Subgroup.center (upperUnitriangularGroup (Fin (n + 2)) ℤ × Multiplicative ℤ) := by
  rintro _ ⟨x, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro g
  exact Prod.ext
    (Subgroup.mem_center_iff.mp
      (upperTransvection_zero_last_mem_center
        (Fin.lt_def.mpr (Nat.zero_lt_succ n) : (0 : Fin (n + 2)) < Fin.last (n + 1))
        (Multiplicative.toAdd x).1) g.1)
    (mul_comm _ _)

/-- The range of `centralIntSqHom n` coincides with the subgroup generated by the images of
`leftIteratedCommInit n` and `FreeGroup.of (Fin.last (n + 1))` under
`toUpperUnitriangularProdHom n`. -/
theorem centralIntSqHom_range_eq_closure (n : ℕ) :
    (centralIntSqHom n).range =
      Subgroup.closure
        {toUpperUnitriangularProdHom n (leftIteratedCommInit n),
          toUpperUnitriangularProdHom n (FreeGroup.of (Fin.last (n + 1)))} := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    set a : ℤ := (Multiplicative.toAdd x).1
    set b : ℤ := (Multiplicative.toAdd x).2
    have heq : centralIntSqHom n x =
        toUpperUnitriangularProdHom n (leftIteratedCommInit n) ^ a *
          toUpperUnitriangularProdHom n (FreeGroup.of (Fin.last (n + 1))) ^ b := by
      apply Prod.ext
      · simp [a]
      · simp [b, ← ofAdd_zsmul]
    rw [heq]
    exact Subgroup.mul_mem _
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) a)
      (Subgroup.zpow_mem _
        (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))) b)
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨Multiplicative.ofAdd (1, 0), by simp⟩
    · exact ⟨Multiplicative.ofAdd (0, 1), by simp⟩

/-- The subgroup of `U_{n+2}(ℤ) × Multiplicative ℤ` generated by the images of
`leftIteratedCommInit n` and `FreeGroup.of (Fin.last (n + 1))` is central. -/
theorem closure_leftIteratedCommInit_last_le_center (n : ℕ) :
    Subgroup.closure
        {toUpperUnitriangularProdHom n (leftIteratedCommInit n),
          toUpperUnitriangularProdHom n (FreeGroup.of (Fin.last (n + 1)))} ≤
      Subgroup.center (upperUnitriangularGroup (Fin (n + 2)) ℤ × Multiplicative ℤ) := by
  rw [← centralIntSqHom_range_eq_closure]
  exact centralIntSqHom_range_le_center n

/-- Explicit group isomorphism identifying `Multiplicative (ℤ × ℤ)` with the central subgroup of
`U_{n+2}(ℤ) × Multiplicative ℤ` generated by the images of `leftIteratedCommInit n` and
`FreeGroup.of (Fin.last (n + 1))`. -/
noncomputable def centralIntSqMulEquiv (n : ℕ) :
    Multiplicative (ℤ × ℤ) ≃*
      Subgroup.closure
        {toUpperUnitriangularProdHom n (leftIteratedCommInit n),
          toUpperUnitriangularProdHom n (FreeGroup.of (Fin.last (n + 1)))} :=
  (MulEquiv.ofBijective (centralIntSqHom n).rangeRestrict
      ⟨fun _ _ h ↦ centralIntSqHom_injective n (congrArg Subtype.val h),
        (centralIntSqHom n).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr (centralIntSqHom_range_eq_closure n))

@[simp]
theorem centralIntSqMulEquiv_apply (n : ℕ) (x : Multiplicative (ℤ × ℤ)) :
    ((centralIntSqMulEquiv n x :
        Subgroup.closure
          {toUpperUnitriangularProdHom n (leftIteratedCommInit n),
            toUpperUnitriangularProdHom n (FreeGroup.of (Fin.last (n + 1)))}) :
        upperUnitriangularGroup (Fin (n + 2)) ℤ × Multiplicative ℤ) =
      centralIntSqHom n x := by rfl

/-- Under `centralIntSqMulEquiv n`, `(1, 0)` maps to the image of `leftIteratedCommInit n`. -/
theorem centralIntSqMulEquiv_ofAdd_one_zero (n : ℕ) :
    ((centralIntSqMulEquiv n (Multiplicative.ofAdd (1, 0)) :
        Subgroup.closure
          {toUpperUnitriangularProdHom n (leftIteratedCommInit n),
            toUpperUnitriangularProdHom n (FreeGroup.of (Fin.last (n + 1)))}) :
        upperUnitriangularGroup (Fin (n + 2)) ℤ × Multiplicative ℤ) =
      toUpperUnitriangularProdHom n (leftIteratedCommInit n) := by
  simp

/-- Under `centralIntSqMulEquiv n`, `(0, 1)` maps to the image of
`FreeGroup.of (Fin.last (n + 1))`. -/
theorem centralIntSqMulEquiv_ofAdd_zero_one (n : ℕ) :
    ((centralIntSqMulEquiv n (Multiplicative.ofAdd (0, 1)) :
        Subgroup.closure
          {toUpperUnitriangularProdHom n (leftIteratedCommInit n),
            toUpperUnitriangularProdHom n (FreeGroup.of (Fin.last (n + 1)))}) :
        upperUnitriangularGroup (Fin (n + 2)) ℤ × Multiplicative ℤ) =
      toUpperUnitriangularProdHom n (FreeGroup.of (Fin.last (n + 1))) := by
  simp

/-- The inverse of `centralIntSqMulEquiv n` sends the image of `leftIteratedCommInit n` to
`Multiplicative.ofAdd (1, 0)`. -/
theorem centralIntSqMulEquiv_symm_leftIteratedCommInit (n : ℕ) :
    (centralIntSqMulEquiv n).symm
        ⟨toUpperUnitriangularProdHom n (leftIteratedCommInit n),
          Subgroup.subset_closure (Set.mem_insert _ _)⟩ =
      Multiplicative.ofAdd (1, 0) :=
  (centralIntSqMulEquiv n).symm_apply_eq.mpr (Subtype.ext (by simp))

/-- The inverse of `centralIntSqMulEquiv n` sends the image of `FreeGroup.of (Fin.last (n + 1))`
to `Multiplicative.ofAdd (0, 1)`. -/
theorem centralIntSqMulEquiv_symm_last (n : ℕ) :
    (centralIntSqMulEquiv n).symm
        ⟨toUpperUnitriangularProdHom n (FreeGroup.of (Fin.last (n + 1))),
          Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ =
      Multiplicative.ofAdd (0, 1) :=
  (centralIntSqMulEquiv n).symm_apply_eq.mpr (Subtype.ext (by simp))

end FreeGroup
