module

public import PaperLib.Algebra.Homology.CocyclicComplex
public import Mathlib.Algebra.Homology.QuasiIso
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The Total Complex of the Cyclic Bicomplex

For an abstract cocyclic cochain complex `C` over a commutative semiring `R` (and over a
commutative ring `R` for categorical cochain complexes and cohomology), Connes' cyclic bicomplex
places `C.cochain q` in column `p` of row `q`. Its horizontal differentials
`C.cochain q →ₗ[R] C.cochain q` alternate between `1 - C.cyclicOp q` (out of even columns) and
`C.cyclicNorm q` (out of odd columns). Its vertical differentials
`C.cochain q →ₗ[R] C.cochain (q + 1)` alternate between `C.coboundary q` (in even columns) and
`-C.barCoboundary q` (in odd columns). The relations `(1 - λ) b = b' (1 - λ)` and `b N = N b'`
make adjacent squares anticommute, so the total differential `D = d_h + d_v` squares to zero.

The degree-`m` term `totalCochains m` consists of families `(x_q)_{q ∈ ℕ}` with `x_q ∈ C.cochain q`
vanishing for `q > m`, where the component `x_q` sits in column `m - q`. Including cyclic
`m`-cochains into column zero gives a cochain map `cyclicComplexToTotal : C.cyclicComplex ⟶
C.totalComplex`, which is a quasi-isomorphism in degree `m` whenever `q + 1` is a unit in `R` for
every `q < m` (and globally over any `ℚ`-algebra).

## Main declarations
- `Homology.CocyclicCochainComplex.bicomplexHorizontal`,
  `Homology.CocyclicCochainComplex.bicomplexVertical`,
  `Homology.CocyclicCochainComplex.range_bicomplexHorizontal_eq_ker_bicomplexHorizontal`,
  `Homology.CocyclicCochainComplex.bicomplexVertical_comp_bicomplexHorizontal`: bicomplex
  differentials, row exactness, and square anticommutativity.
- `Homology.CocyclicCochainComplex.totalCochains`,
  `Homology.CocyclicCochainComplex.cyclicCochainsToTotal`,
  `Homology.CocyclicCochainComplex.totalDifferential`,
  `Homology.CocyclicCochainComplex.totalDifferential_totalDifferential`: total cochains, column-zero
  inclusion, and the total differential.
- `Homology.CocyclicCochainComplex.totalComplex`,
  `Homology.CocyclicCochainComplex.cyclicComplexToTotal`,
  `Homology.CocyclicCochainComplex.quasiIsoAt_cyclicComplexToTotal`,
  `Homology.CocyclicCochainComplex.quasiIso_cyclicComplexToTotal`,
  `Homology.CocyclicCochainComplex.totalHomologyMk`: categorical total complex, comparison
  quasi-isomorphism, and total cohomology classes.

## References

* Kylie Bennett, Elizabeth Heil, Jacob Laubacher, *Secondary Hochschild cohomology and
  derivations*, arXiv:2302.11620 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open CategoryTheory

universe u v

namespace Homology
namespace CocyclicCochainComplex

/-! ### 1. Horizontal and vertical differentials of the cyclic bicomplex -/

section Differentials

variable {R : Type u} [CommSemiring R] (C : CocyclicCochainComplex R)

/-- The horizontal differential of the cyclic bicomplex out of column `p` in row `q`:
`1 - λ` out of an even column and the cyclic norm `N` out of an odd column. -/
def bicomplexHorizontal (p q : ℕ) : Module.End R (C.cochain q) :=
  if Even p then 1 - C.cyclicOp q else C.cyclicNorm q

theorem bicomplexHorizontal_def (p q : ℕ) :
    C.bicomplexHorizontal p q = if Even p then 1 - C.cyclicOp q else C.cyclicNorm q := by
  rfl

/-- Out of an even column the horizontal differential is `1 - λ`. -/
@[simp]
theorem bicomplexHorizontal_of_even {p q : ℕ} (hp : Even p) :
    C.bicomplexHorizontal p q = 1 - C.cyclicOp q :=
  ite_eq_left_iff.mpr fun h ↦ absurd hp h

/-- Out of an odd column the horizontal differential is the cyclic norm `N`. -/
@[simp]
theorem bicomplexHorizontal_of_odd {p q : ℕ} (hp : Odd p) :
    C.bicomplexHorizontal p q = C.cyclicNorm q :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.2 hp)

/-- The horizontal differentials are periodic of period two in the column index. -/
@[simp]
theorem bicomplexHorizontal_add_two (p q : ℕ) :
    C.bicomplexHorizontal (p + 2) q = C.bicomplexHorizontal p q := by
  simp [bicomplexHorizontal_def, Nat.even_add]

/-- Two consecutive horizontal differentials compose to zero: `N (1 - λ) = 0 = (1 - λ) N`. -/
@[simp]
theorem bicomplexHorizontal_succ_mul_bicomplexHorizontal {p q : ℕ} :
    C.bicomplexHorizontal (p + 1) q * C.bicomplexHorizontal p q = 0 := by
  rcases Nat.even_or_odd p with hp | hp
  · rw [C.bicomplexHorizontal_of_odd hp.add_one, C.bicomplexHorizontal_of_even hp,
      mul_sub, mul_one, C.cyclicNorm_mul_cyclicOp, sub_self]
  · rw [C.bicomplexHorizontal_of_even hp.add_one, C.bicomplexHorizontal_of_odd hp,
      sub_mul, one_mul, C.cyclicOp_mul_cyclicNorm, sub_self]

/-- Two consecutive horizontal differentials compose to zero, on elements. -/
@[simp]
theorem bicomplexHorizontal_bicomplexHorizontal {p q : ℕ} (x : C.cochain q) :
    C.bicomplexHorizontal (p + 1) q (C.bicomplexHorizontal p q x) = 0 := by
  rw [← mul_apply_eq_comp, C.bicomplexHorizontal_succ_mul_bicomplexHorizontal,
    LinearMap.zero_apply]

/-- When `q + 1` is invertible in `R`, the rows of the cyclic bicomplex are exact away from
column zero: the image into column `p + 1` equals the kernel out of column `p + 1`. -/
theorem range_bicomplexHorizontal_eq_ker_bicomplexHorizontal (p q : ℕ)
    [Invertible (q + 1 : R)] :
    LinearMap.range (C.bicomplexHorizontal p q) =
      LinearMap.ker (C.bicomplexHorizontal (p + 1) q) := by
  rcases Nat.even_or_odd p with hp | hp
  · rw [C.bicomplexHorizontal_of_even hp, C.bicomplexHorizontal_of_odd hp.add_one,
      C.range_one_sub_cyclicOp_eq_ker_cyclicNorm]
  · rw [C.bicomplexHorizontal_of_odd hp, C.bicomplexHorizontal_of_even hp.add_one,
      C.range_cyclicNorm_eq_ker_one_sub_cyclicOp]

/-- The vertical differential of the cyclic bicomplex in column `p` out of row `q`:
the coboundary `b` in an even column and `-b'` in an odd column. -/
def bicomplexVertical (p q : ℕ) : C.cochain q →ₗ[R] C.cochain (q + 1) :=
  if Even p then C.coboundary q else -C.barCoboundary q

theorem bicomplexVertical_def (p q : ℕ) :
    C.bicomplexVertical p q = if Even p then C.coboundary q else -C.barCoboundary q := by
  rfl

/-- In an even column the vertical differential is the coboundary `b`. -/
@[simp]
theorem bicomplexVertical_of_even {p q : ℕ} (hp : Even p) :
    C.bicomplexVertical p q = C.coboundary q :=
  ite_eq_left_iff.mpr fun h ↦ absurd hp h

/-- In an odd column the vertical differential is `-b'`. -/
@[simp]
theorem bicomplexVertical_of_odd {p q : ℕ} (hp : Odd p) :
    C.bicomplexVertical p q = -C.barCoboundary q :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.2 hp)

/-- The vertical differentials are periodic of period two in the column index. -/
@[simp]
theorem bicomplexVertical_add_two (p q : ℕ) :
    C.bicomplexVertical (p + 2) q = C.bicomplexVertical p q := by
  simp [bicomplexVertical_def, Nat.even_add]

/-- Adjacent squares of the cyclic bicomplex anticommute: going right then up equals minus
going up then right. -/
theorem bicomplexVertical_comp_bicomplexHorizontal (p q : ℕ) :
    C.bicomplexVertical (p + 1) q ∘ₗ C.bicomplexHorizontal p q =
      -(C.bicomplexHorizontal p (q + 1) ∘ₗ C.bicomplexVertical p q) := by
  rcases Nat.even_or_odd p with hp | hp
  · rw [C.bicomplexHorizontal_of_even hp, C.bicomplexVertical_of_even hp,
      C.bicomplexVertical_of_odd hp.add_one, C.bicomplexHorizontal_of_even hp,
      C.one_sub_cyclicOp_comp_coboundary, LinearMap.neg_comp]
  · rw [C.bicomplexHorizontal_of_odd hp, C.bicomplexVertical_of_odd hp,
      C.bicomplexVertical_of_even hp.add_one, C.bicomplexHorizontal_of_odd hp,
      LinearMap.comp_neg, C.coboundary_comp_cyclicNorm, neg_neg]

/-- Adjacent squares of the cyclic bicomplex anticommute, on elements. -/
theorem bicomplexVertical_bicomplexHorizontal {p q : ℕ} (x : C.cochain q) :
    C.bicomplexVertical (p + 1) q (C.bicomplexHorizontal p q x) =
      -C.bicomplexHorizontal p (q + 1) (C.bicomplexVertical p q x) :=
  LinearMap.congr_fun (C.bicomplexVertical_comp_bicomplexHorizontal p q) x

/-- Two consecutive vertical differentials compose to zero: `b² = 0` and `b'² = 0`. -/
@[simp]
theorem bicomplexVertical_bicomplexVertical {p q : ℕ} (x : C.cochain q) :
    C.bicomplexVertical p (q + 1) (C.bicomplexVertical p q x) = 0 := by
  rcases Nat.even_or_odd p with hp | hp <;> simp [hp]

/-- Two consecutive vertical differentials compose to zero, as a composite of linear maps. -/
theorem bicomplexVertical_comp_bicomplexVertical (p q : ℕ) :
    C.bicomplexVertical p (q + 1) ∘ₗ C.bicomplexVertical p q = 0 :=
  LinearMap.ext C.bicomplexVertical_bicomplexVertical

end Differentials

/-! ### 2. Total complex cochains, inclusion, and differential -/

section TotalCochains

variable {R : Type u} [CommSemiring R] (C : CocyclicCochainComplex R)

/-- The degree-`m` term `⊕_{p + q = m} C^q` of the total complex of the cyclic bicomplex:
families `(x_q)_{q ∈ ℕ}` with `x_q ∈ C.cochain q` vanishing for `q > m`. The component `x_q`
sits in column `m - q`. -/
def totalCochains (m : ℕ) : Submodule R (∀ q : ℕ, C.cochain q) :=
  Submodule.pi {q | m < q} fun _ ↦ ⊥

variable {C} in
/-- A family of cochains lies in total degree `m` exactly when it vanishes above row `m`. -/
@[simp]
theorem mem_totalCochains_iff {m : ℕ} {x : ∀ q : ℕ, C.cochain q} :
    x ∈ C.totalCochains m ↔ ∀ q, m < q → x q = 0 := by
  simp [totalCochains, Submodule.mem_pi]

/-- A total cochain of degree `m` vanishes in every row `q > m`. -/
@[simp]
theorem coe_totalCochains_apply_of_lt {m q : ℕ} (x : C.totalCochains m) (hq : m < q) :
    (x : ∀ q : ℕ, C.cochain q) q = 0 :=
  mem_totalCochains_iff.1 x.property q hq

/-- A cochain placed in row `k ≤ m` belongs to total degree `m`. -/
theorem single_mem_totalCochains {m k : ℕ} (hk : k ≤ m) (x : C.cochain k) :
    (Pi.single k x : ∀ q : ℕ, C.cochain q) ∈ C.totalCochains m := by
  rw [mem_totalCochains_iff]
  intro q hq
  exact Pi.single_eq_of_ne (by omega) _

/-- A total cochain of degree `m` belongs to every total degree `n ≥ m`. -/
theorem totalCochains_mono : Monotone C.totalCochains := fun m n hmn x hx ↦ by
  rw [mem_totalCochains_iff] at hx ⊢
  exact fun q hq ↦ hx q (lt_of_le_of_lt hmn hq)

/-- A total cochain of degree `m` vanishing below row `m` is concentrated in column zero. -/
private theorem eq_single_of_forall_lt {m : ℕ} {x : ∀ k : ℕ, C.cochain k}
    (hx : x ∈ C.totalCochains m) (hlt : ∀ q < m, x q = 0) :
    x = (Pi.single m (x m) : ∀ q : ℕ, C.cochain q) := by
  funext q
  rcases lt_trichotomy q m with hq | rfl | hq
  · rw [hlt q hq, Pi.single_eq_of_ne hq.ne]
  · rw [Pi.single_eq_same]
  · rw [mem_totalCochains_iff.1 hx q hq, Pi.single_eq_of_ne hq.ne']

/-- The inclusion of cyclic `m`-cochains into column zero of the total complex. -/
def cyclicCochainsToTotal (m : ℕ) : C.cyclicCochains m →ₗ[R] C.totalCochains m :=
  LinearMap.codRestrict _ ((LinearMap.single R C.cochain m).comp (C.cyclicCochains m).subtype)
    fun x ↦ C.single_mem_totalCochains le_rfl x.val

/-- A cyclic cochain is included as the family concentrated in row `m`, column zero. -/
@[simp]
theorem coe_cyclicCochainsToTotal_apply {m : ℕ} (x : C.cyclicCochains m) :
    (C.cyclicCochainsToTotal m x : ∀ q : ℕ, C.cochain q) = Pi.single m (x : C.cochain m) := by
  rfl

/-- The inclusion of cyclic cochains into column zero is injective. -/
theorem cyclicCochainsToTotal_injective (m : ℕ) :
    Function.Injective (C.cyclicCochainsToTotal m) := fun _ _ h ↦
  Subtype.ext (Pi.single_injective m (congrArg Subtype.val h))

private def totalDifferentialComponent (m : ℕ) :
    ∀ q : ℕ, (∀ k : ℕ, C.cochain k) →ₗ[R] C.cochain q
  | 0 => C.bicomplexHorizontal m 0 ∘ₗ LinearMap.proj 0
  | q + 1 => C.bicomplexVertical (m - q) q ∘ₗ LinearMap.proj q +
      C.bicomplexHorizontal (m - (q + 1)) (q + 1) ∘ₗ LinearMap.proj (q + 1)

private def totalDifferentialAux (m : ℕ) :
    (∀ k : ℕ, C.cochain k) →ₗ[R] ∀ k : ℕ, C.cochain k :=
  LinearMap.pi (C.totalDifferentialComponent m)

private theorem totalDifferentialAux_apply_zero (m : ℕ) (x : ∀ k : ℕ, C.cochain k) :
    C.totalDifferentialAux m x 0 = C.bicomplexHorizontal m 0 (x 0) := by
  rfl

private theorem totalDifferentialAux_apply_succ (m q : ℕ) (x : ∀ k : ℕ, C.cochain k) :
    C.totalDifferentialAux m x (q + 1) =
      C.bicomplexVertical (m - q) q (x q) +
        C.bicomplexHorizontal (m - (q + 1)) (q + 1) (x (q + 1)) := by
  rfl

private theorem totalDifferentialAux_apply_of_forall_lt (m k : ℕ)
    (x : ∀ q : ℕ, C.cochain q) (hx : ∀ q < k, x q = 0) :
    C.totalDifferentialAux m x k = C.bicomplexHorizontal (m - k) k (x k) := by
  cases k with
  | zero => rw [C.totalDifferentialAux_apply_zero, Nat.sub_zero]
  | succ k => rw [C.totalDifferentialAux_apply_succ, hx k k.lt_add_one, map_zero, zero_add]

private theorem totalDifferentialAux_single_apply_of_lt (m : ℕ) {k q : ℕ} (hq : q < k)
    (x : C.cochain k) :
    C.totalDifferentialAux m (Pi.single k x) q = 0 := by
  cases q with
  | zero => rw [C.totalDifferentialAux_apply_zero, Pi.single_eq_of_ne hq.ne, map_zero]
  | succ q =>
    rw [C.totalDifferentialAux_apply_succ, Pi.single_eq_of_ne (by omega),
      Pi.single_eq_of_ne hq.ne, map_zero, map_zero, add_zero]

private theorem totalDifferentialAux_mem {m : ℕ} {x : ∀ k : ℕ, C.cochain k}
    (hx : x ∈ C.totalCochains m) :
    C.totalDifferentialAux m x ∈ C.totalCochains (m + 1) := by
  rw [mem_totalCochains_iff] at hx ⊢
  intro q hq
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.zero_lt_of_lt hq)
  rw [zero_add, C.totalDifferentialAux_apply_succ, hx q (by omega), hx (q + 1) (by omega),
    map_zero, map_zero, add_zero]

/-- The differential `D = d_h + d_v` of the total complex of the cyclic bicomplex, from total
degree `m` to total degree `m + 1`. -/
def totalDifferential (m : ℕ) : C.totalCochains m →ₗ[R] C.totalCochains (m + 1) :=
  (C.totalDifferentialAux m).restrict fun _ ↦ C.totalDifferentialAux_mem

private theorem coe_totalDifferential {m : ℕ} (x : C.totalCochains m) :
    (C.totalDifferential m x : ∀ q : ℕ, C.cochain q) = C.totalDifferentialAux m x.val := by
  rfl

/-- In row zero, the total differential is the horizontal differential out of column `m`. -/
@[simp]
theorem totalDifferential_apply_zero {m : ℕ} (x : C.totalCochains m) :
    (C.totalDifferential m x : ∀ q : ℕ, C.cochain q) 0 =
      C.bicomplexHorizontal m 0 ((x : ∀ q : ℕ, C.cochain q) 0) := by
  rfl

/-- In row `q + 1`, the total differential adds the vertical differential of row `q` in column
`m - q` to the horizontal differential of row `q + 1` in column `m - (q + 1)`. -/
@[simp]
theorem totalDifferential_apply_succ {m : ℕ} (x : C.totalCochains m) (q : ℕ) :
    (C.totalDifferential m x : ∀ q : ℕ, C.cochain q) (q + 1) =
      C.bicomplexVertical (m - q) q ((x : ∀ q : ℕ, C.cochain q) q) +
        C.bicomplexHorizontal (m - (q + 1)) (q + 1) ((x : ∀ q : ℕ, C.cochain q) (q + 1)) := by
  rfl

private theorem totalDifferentialAux_single_self (m : ℕ) (x : C.cochain m) :
    C.totalDifferentialAux m (Pi.single m x) m = (1 - C.cyclicOp m) x ∧
      C.totalDifferentialAux m (Pi.single m x) (m + 1) = C.coboundary m x := by
  refine ⟨?_, ?_⟩
  · rw [C.totalDifferentialAux_apply_of_forall_lt m m _
        fun q hq ↦ Pi.single_eq_of_ne hq.ne _,
      Nat.sub_self, Pi.single_eq_same, C.bicomplexHorizontal_of_even Even.zero]
  · rw [C.totalDifferentialAux_apply_succ, Nat.sub_self, Pi.single_eq_same,
      Pi.single_eq_of_ne (by omega), map_zero, add_zero, C.bicomplexVertical_of_even Even.zero]

/-- The inclusion into column zero commutes with the differentials. -/
@[simp]
theorem totalDifferential_cyclicCochainsToTotal {m : ℕ} (x : C.cyclicCochains m) :
    C.totalDifferential m (C.cyclicCochainsToTotal m x) =
      C.cyclicCochainsToTotal (m + 1) (C.cyclicCoboundary m x) := by
  obtain ⟨hcyc, hb⟩ := C.totalDifferentialAux_single_self m x.val
  have hx : (1 - C.cyclicOp m) x.val = 0 := by
    rw [← LinearMap.mem_ker, C.ker_one_sub_cyclicOp]
    exact x.property
  apply Subtype.ext
  rw [C.coe_totalDifferential, C.coe_cyclicCochainsToTotal_apply,
    C.coe_cyclicCochainsToTotal_apply, C.coe_cyclicCoboundary_apply,
    C.eq_single_of_forall_lt (C.totalDifferentialAux_mem (C.single_mem_totalCochains le_rfl _))
      fun q hq ↦ ?_, hb]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
  · exact C.totalDifferentialAux_single_apply_of_lt m hq x.val
  · rw [hcyc, hx]

private theorem bicomplexHorizontal_bicomplexHorizontal_of_mem {m : ℕ}
    {x : ∀ k : ℕ, C.cochain k} (hx : x ∈ C.totalCochains m) (q : ℕ) :
    C.bicomplexHorizontal (m - q) (q + 1)
      (C.bicomplexHorizontal (m - (q + 1)) (q + 1) (x (q + 1))) = 0 := by
  rcases lt_or_ge q m with hq | hq
  · rw [show m - q = m - (q + 1) + 1 by omega, C.bicomplexHorizontal_bicomplexHorizontal]
  · rw [mem_totalCochains_iff.1 hx (q + 1) (by omega), map_zero, map_zero]

private theorem bicomplexVertical_bicomplexHorizontal_of_mem {m : ℕ}
    {x : ∀ k : ℕ, C.cochain k} (hx : x ∈ C.totalCochains m) (q : ℕ) :
    C.bicomplexVertical (m - q) (q + 1)
        (C.bicomplexHorizontal (m - (q + 1)) (q + 1) (x (q + 1))) =
      -C.bicomplexHorizontal (m - (q + 1)) (q + 2)
        (C.bicomplexVertical (m - (q + 1)) (q + 1) (x (q + 1))) := by
  rcases lt_or_ge q m with hq | hq
  · rw [show m - q = m - (q + 1) + 1 by omega, C.bicomplexVertical_bicomplexHorizontal]
  · rw [mem_totalCochains_iff.1 hx (q + 1) (by omega), map_zero, map_zero, map_zero,
      map_zero, neg_zero]

private theorem totalDifferentialAux_totalDifferentialAux {m : ℕ} {x : ∀ k : ℕ, C.cochain k}
    (hx : x ∈ C.totalCochains m) :
    C.totalDifferentialAux (m + 1) (C.totalDifferentialAux m x) = 0 := by
  funext q
  cases q with
  | zero =>
    rw [C.totalDifferentialAux_apply_zero, C.totalDifferentialAux_apply_zero,
      C.bicomplexHorizontal_bicomplexHorizontal, Pi.zero_apply]
  | succ q =>
    rw [C.totalDifferentialAux_apply_succ, C.totalDifferentialAux_apply_succ,
      Nat.add_sub_add_right, map_add, C.bicomplexHorizontal_bicomplexHorizontal_of_mem hx,
      add_zero, Pi.zero_apply]
    cases q with
    | zero =>
      rw [C.totalDifferentialAux_apply_zero, Nat.sub_zero, Nat.sub_zero,
        C.bicomplexVertical_bicomplexHorizontal]
      exact neg_add_cancel _
    | succ q =>
      rw [C.totalDifferentialAux_apply_succ, Nat.add_sub_add_right, map_add,
        C.bicomplexVertical_bicomplexVertical, zero_add,
        C.bicomplexVertical_bicomplexHorizontal_of_mem hx, neg_add_cancel]

/-- The total differential squares to zero. -/
@[simp]
theorem totalDifferential_totalDifferential {m : ℕ} (x : C.totalCochains m) :
    C.totalDifferential (m + 1) (C.totalDifferential m x) = 0 :=
  Subtype.ext (C.totalDifferentialAux_totalDifferentialAux x.property)

/-- The total differential squares to zero, as a composite of linear maps. -/
theorem totalDifferential_comp_totalDifferential (m : ℕ) :
    C.totalDifferential (m + 1) ∘ₗ C.totalDifferential m = 0 :=
  LinearMap.ext C.totalDifferential_totalDifferential

end TotalCochains

/-! ### 3. Categorical total complex, comparison quasi-isomorphism, and cohomology classes -/

section Complex

variable {R : Type u} [CommRing R] (C : CocyclicCochainComplex R)

private theorem exists_forall_lt_succ_eq_totalDifferentialAux {m k : ℕ} (hk : k ≤ m)
    (hR : IsUnit ((k : R) + 1)) {x : ∀ q : ℕ, C.cochain q}
    (hdx : C.totalDifferentialAux (m + 1) x k = 0)
    {y : ∀ q : ℕ, C.cochain q} (hy : y ∈ C.totalCochains m)
    (hxy : ∀ q < k, x q = C.totalDifferentialAux m y q) :
    ∃ y' ∈ C.totalCochains m, ∀ q < k + 1, x q = C.totalDifferentialAux m y' q := by
  have hlt : ∀ q < k, (x - C.totalDifferentialAux m y) q = 0 := fun q hq ↦ by
    rw [Pi.sub_apply, hxy q hq, sub_self]
  rw [← sub_zero (C.totalDifferentialAux (m + 1) x),
    ← C.totalDifferentialAux_totalDifferentialAux hy, ← map_sub,
    C.totalDifferentialAux_apply_of_forall_lt _ _ _ hlt,
    show m + 1 - k = m - k + 1 by omega] at hdx
  have := hR.invertible
  obtain ⟨z, hz⟩ : (x - C.totalDifferentialAux m y) k ∈
      LinearMap.range (C.bicomplexHorizontal (m - k) k) := by
    rw [C.range_bicomplexHorizontal_eq_ker_bicomplexHorizontal]
    exact hdx
  refine ⟨y + Pi.single k z, add_mem hy (C.single_mem_totalCochains hk z), fun q hq ↦ ?_⟩
  rw [map_add, Pi.add_apply]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
  · rw [C.totalDifferentialAux_single_apply_of_lt m hq, add_zero, hxy q hq]
  · rw [C.totalDifferentialAux_apply_of_forall_lt m q (Pi.single q z)
        fun q' hq' ↦ Pi.single_eq_of_ne hq'.ne _,
      Pi.single_eq_same, hz, Pi.sub_apply, add_sub_cancel]

private theorem exists_eq_single_add_totalDifferentialAux {m : ℕ}
    (hR : ∀ q ≤ m, IsUnit ((q : R) + 1))
    {x : ∀ q : ℕ, C.cochain q} (hx : x ∈ C.totalCochains (m + 1))
    (hdx : ∀ q ≤ m, C.totalDifferentialAux (m + 1) x q = 0) :
    ∃ y ∈ C.totalCochains m, ∃ φ : C.cochain (m + 1),
      x = (Pi.single (m + 1) φ : ∀ q : ℕ, C.cochain q) + C.totalDifferentialAux m y := by
  have key (k : ℕ) (hk : k ≤ m + 1) :
      ∃ y ∈ C.totalCochains m, ∀ q < k, x q = C.totalDifferentialAux m y q := by
    induction k with
    | zero => exact ⟨0, zero_mem _, fun q hq ↦ absurd hq (Nat.not_lt_zero q)⟩
    | succ k ih =>
      obtain ⟨y, hy, hxy⟩ := ih (by omega)
      exact C.exists_forall_lt_succ_eq_totalDifferentialAux (by omega) (hR k (by omega))
        (hdx k (by omega)) hy hxy
  obtain ⟨y, hy, hxy⟩ := key (m + 1) le_rfl
  refine ⟨y, hy, (x - C.totalDifferentialAux m y) (m + 1), ?_⟩
  rw [← C.eq_single_of_forall_lt (sub_mem hx (C.totalDifferentialAux_mem hy))
      fun q hq ↦ by rw [Pi.sub_apply, hxy q hq, sub_self],
    sub_add_cancel]

private theorem exists_coboundary_eq_of_totalDifferentialAux_eq_single {m : ℕ}
    (hR : ∀ q < m, IsUnit ((q : R) + 1))
    {y : ∀ q : ℕ, C.cochain q} (hy : y ∈ C.totalCochains m)
    {φ : C.cochain (m + 1)} (hyφ : C.totalDifferentialAux m y = Pi.single (m + 1) φ) :
    ∃ ψ ∈ C.cyclicCochains m, C.coboundary m ψ = φ := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : C.cochain m,
      C.totalDifferentialAux m (Pi.single m ψ) = Pi.single (m + 1) φ := by
    cases m with
    | zero =>
      exact ⟨y 0, by rwa [← C.eq_single_of_forall_lt hy fun q hq ↦ absurd hq (Nat.not_lt_zero q)]⟩
    | succ m =>
      obtain ⟨u, hu, ψ, rfl⟩ := C.exists_eq_single_add_totalDifferentialAux
        (fun q hq ↦ hR q (by omega)) hy fun q hq ↦ by
          rw [hyφ, Pi.single_eq_of_ne (by omega)]
      refine ⟨ψ, ?_⟩
      rwa [map_add, C.totalDifferentialAux_totalDifferentialAux hu, add_zero] at hyφ
  obtain ⟨hcyc, hb⟩ := C.totalDifferentialAux_single_self m ψ
  rw [hψ, Pi.single_eq_of_ne (Nat.lt_succ_self m).ne] at hcyc
  rw [hψ, Pi.single_eq_same] at hb
  exact ⟨ψ, by rw [← C.ker_one_sub_cyclicOp]; exact hcyc.symm, hb.symm⟩

/-- The total complex of Connes' cyclic bicomplex, a cochain complex of `R`-modules indexed by
`ℕ`. -/
def totalComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun m ↦ ModuleCat.of R (C.totalCochains m))
    (fun m ↦ ModuleCat.ofHom (C.totalDifferential m))
    fun m ↦ ModuleCat.hom_ext (C.totalDifferential_comp_totalDifferential m)

/-- Identification of the degree-`m` term of `totalComplex` with `C.totalCochains m`. -/
def totalComplexXIso (m : ℕ) : C.totalComplex.X m ≅ ModuleCat.of R (C.totalCochains m) :=
  Iso.refl _

/-- Under the identifications `totalComplexXIso`, the differential of the total complex is
the total differential. -/
@[reassoc, elementwise]
theorem totalComplex_d (m : ℕ) :
    C.totalComplex.d m (m + 1) ≫ (C.totalComplexXIso (m + 1)).hom =
      (C.totalComplexXIso m).hom ≫ ModuleCat.ofHom (C.totalDifferential m) := by
  simp [totalComplex, totalComplexXIso]

/-- The cochain map from Connes' cyclic cochain complex to the total complex of the cyclic
bicomplex, including cyclic cochains into column zero. -/
def cyclicComplexToTotal : C.cyclicComplex ⟶ C.totalComplex where
  f m := (C.cyclicComplexXIso m).hom ≫ ModuleCat.ofHom (C.cyclicCochainsToTotal m) ≫
    (C.totalComplexXIso m).inv
  comm' := by
    rintro m _ rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    apply (ModuleCat.mono_iff_injective (C.totalComplexXIso (m + 1)).hom).1 inferInstance
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, totalComplex_d_apply,
      Iso.inv_hom_id_apply, cyclicComplex_d_apply, ModuleCat.hom_ofHom]
    exact C.totalDifferential_cyclicCochainsToTotal _

/-- Under the identifications of the terms of both complexes, `cyclicComplexToTotal` is the
inclusion `cyclicCochainsToTotal` into column zero. -/
@[reassoc, elementwise]
theorem cyclicComplexToTotal_f (m : ℕ) :
    C.cyclicComplexToTotal.f m ≫ (C.totalComplexXIso m).hom =
      (C.cyclicComplexXIso m).hom ≫ ModuleCat.ofHom (C.cyclicCochainsToTotal m) := by
  simp [cyclicComplexToTotal]

private theorem exists_cyclicCochainsToTotal_eq_of_zero (x : C.totalCochains 0)
    (hx : C.totalDifferential 0 x = 0) :
    ∃ φ, C.cyclicCochainsToTotal 0 φ = x := by
  have hx0 := C.eq_single_of_forall_lt x.property fun q hq ↦ absurd hq (Nat.not_lt_zero q)
  have h := (C.totalDifferentialAux_single_self 0 (x.val 0)).1
  rw [← hx0, ← C.coe_totalDifferential, hx, Submodule.coe_zero, Pi.zero_apply] at h
  refine ⟨⟨x.val 0, ?_⟩, Subtype.ext ?_⟩
  · rw [← C.ker_one_sub_cyclicOp]
    exact h.symm
  · rw [C.coe_cyclicCochainsToTotal_apply]
    exact hx0.symm

private theorem exists_cyclicCochainsToTotal_add_totalDifferential_eq {m : ℕ}
    (hR : ∀ q ≤ m, IsUnit ((q : R) + 1)) (x : C.totalCochains (m + 1))
    (hx : C.totalDifferential (m + 1) x = 0) :
    ∃ φ y, C.cyclicCochainsToTotal (m + 1) φ + C.totalDifferential m y = x := by
  have hx' : C.totalDifferentialAux (m + 1) x.val = 0 := by
    rw [← C.coe_totalDifferential, hx, Submodule.coe_zero]
  obtain ⟨y, hy, w, hw⟩ := C.exists_eq_single_add_totalDifferentialAux hR x.property
    fun q _ ↦ by rw [hx', Pi.zero_apply]
  have h := (C.totalDifferentialAux_single_self (m + 1) w).1
  rw [eq_sub_of_add_eq hw.symm, map_sub, hx',
    C.totalDifferentialAux_totalDifferentialAux hy, sub_zero, Pi.zero_apply] at h
  refine ⟨⟨w, ?_⟩, ⟨y, hy⟩, Subtype.ext ?_⟩
  · rw [← C.ker_one_sub_cyclicOp]
    exact h.symm
  · rw [Submodule.coe_add, C.coe_cyclicCochainsToTotal_apply, C.coe_totalDifferential]
    exact hw.symm

private theorem exists_cyclicCoboundary_eq {m : ℕ} (hR : ∀ q < m, IsUnit ((q : R) + 1))
    (φ : C.cyclicCochains (m + 1)) (y : C.totalCochains m)
    (hy : C.totalDifferential m y = C.cyclicCochainsToTotal (m + 1) φ) :
    ∃ ψ, C.cyclicCoboundary m ψ = φ := by
  have hy' := congrArg Subtype.val hy
  rw [C.coe_totalDifferential, C.coe_cyclicCochainsToTotal_apply] at hy'
  obtain ⟨ψ, hψ, hbψ⟩ := C.exists_coboundary_eq_of_totalDifferentialAux_eq_single hR y.property hy'
  exact ⟨⟨ψ, hψ⟩, Subtype.ext (by rw [C.coe_cyclicCoboundary_apply, hbψ])⟩

private theorem cyclicComplexToTotal_f_injective (n : ℕ) :
    Function.Injective (C.cyclicComplexToTotal.f n) := fun _ _ h ↦
  (ModuleCat.mono_iff_injective (C.cyclicComplexXIso n).hom).1 inferInstance <|
    C.cyclicCochainsToTotal_injective n <| by
      rw [← C.cyclicComplexToTotal_f_apply, ← C.cyclicComplexToTotal_f_apply, h]

private theorem exists_cyclicComplex_d_eq {m p : ℕ} (hp : (ComplexShape.up ℕ).prev m = p)
    (hR : ∀ q < m, IsUnit ((q : R) + 1)) (φ : C.cyclicComplex.X m) (y : C.totalComplex.X p)
    (hy : C.totalComplex.d p m y = C.cyclicComplexToTotal.f m φ) :
    ∃ ψ, C.cyclicComplex.d p m ψ = φ := by
  cases m with
  | zero =>
    obtain rfl : p = 0 := hp.symm.trans CochainComplex.prev_nat_zero
    refine ⟨0, C.cyclicComplexToTotal_f_injective 0 ?_⟩
    rw [← hy, C.totalComplex.shape 0 0 (by simp)]
    simp
  | succ m =>
    obtain rfl : m = p := (CochainComplex.prev_nat_succ m).symm.trans hp
    have hy' := congrArg (C.totalComplexXIso (m + 1)).hom hy
    rw [C.totalComplex_d_apply, C.cyclicComplexToTotal_f_apply] at hy'
    obtain ⟨ψ, hψ⟩ := C.exists_cyclicCoboundary_eq (fun q hq ↦ hR q (by omega)) _ _ hy'
    refine ⟨(C.cyclicComplexXIso m).inv ψ,
      (ModuleCat.mono_iff_injective (C.cyclicComplexXIso (m + 1)).hom).1 inferInstance ?_⟩
    rw [C.cyclicComplex_d_apply, Iso.inv_hom_id_apply, hψ]

private theorem exists_cyclicComplexToTotal_f_add_totalComplex_d_eq {m p : ℕ}
    (hp : (ComplexShape.up ℕ).prev m = p) (hR : ∀ q < m, IsUnit ((q : R) + 1))
    (x : C.totalComplex.X m) (hx : C.totalComplex.d m (m + 1) x = 0) :
    ∃ φ y, C.cyclicComplexToTotal.f m φ + C.totalComplex.d p m y = x := by
  have hL (n : ℕ) :=
    (ModuleCat.mono_iff_injective (C.totalComplexXIso n).hom).1 inferInstance
  have hx' : C.totalDifferential m ((C.totalComplexXIso m).hom x) = 0 := by
    rw [← C.totalComplex_d_apply, hx, map_zero]
  cases m with
  | zero =>
    obtain rfl : p = 0 := hp.symm.trans CochainComplex.prev_nat_zero
    obtain ⟨φ, hφ⟩ := C.exists_cyclicCochainsToTotal_eq_of_zero _ hx'
    refine ⟨(C.cyclicComplexXIso 0).inv φ, 0, hL 0 ?_⟩
    rw [map_zero, add_zero, C.cyclicComplexToTotal_f_apply, Iso.inv_hom_id_apply, hφ]
  | succ m =>
    obtain rfl : m = p := (CochainComplex.prev_nat_succ m).symm.trans hp
    obtain ⟨φ, y, hφy⟩ := C.exists_cyclicCochainsToTotal_add_totalDifferential_eq
      (fun q hq ↦ hR q (by omega)) _ hx'
    refine ⟨(C.cyclicComplexXIso (m + 1)).inv φ, (C.totalComplexXIso m).inv y, hL (m + 1) ?_⟩
    rw [map_add, C.cyclicComplexToTotal_f_apply, C.totalComplex_d_apply,
      Iso.inv_hom_id_apply, Iso.inv_hom_id_apply, hφy]

private theorem injective_homologyMap_cyclicComplexToTotal (m : ℕ)
    (hR : ∀ q < m, IsUnit ((q : R) + 1)) :
    Function.Injective (HomologicalComplex.homologyMap C.cyclicComplexToTotal m) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  obtain ⟨φ, hφ, rfl⟩ := C.cyclicComplex.exists_homologyπ_moduleCatCyclesMk_eq
    _ (CochainComplex.next ℕ m) c
  rw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk,
    HomologicalComplex.moduleCat_homologyπ_eq_zero_iff _ rfl] at hc
  obtain ⟨y, hy⟩ := hc
  have hy' := congrArg (C.totalComplex.iCycles m) hy
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk] at hy'
  obtain ⟨ψ, hψ⟩ := C.exists_cyclicComplex_d_eq rfl hR φ y hy'
  rw [HomologicalComplex.moduleCat_homologyπ_eq_zero_iff _ rfl]
  refine ⟨ψ, C.cyclicComplex.moduleCat_iCycles_injective m ?_⟩
  rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, hψ]

private theorem surjective_homologyMap_cyclicComplexToTotal (m : ℕ)
    (hR : ∀ q < m, IsUnit ((q : R) + 1)) :
    Function.Surjective (HomologicalComplex.homologyMap C.cyclicComplexToTotal m) := by
  intro c
  obtain ⟨x, hx, rfl⟩ := C.totalComplex.exists_homologyπ_moduleCatCyclesMk_eq
    _ (CochainComplex.next ℕ m) c
  obtain ⟨φ, y, hφy⟩ := C.exists_cyclicComplexToTotal_f_add_totalComplex_d_eq rfl hR x hx
  have hφ : C.cyclicComplex.d m (m + 1) φ = 0 :=
    C.cyclicComplexToTotal_f_injective (m + 1) (by
      rw [← HomologicalComplex.Hom.comm_apply, eq_sub_of_add_eq hφy, map_sub, hx,
        HomologicalComplex.d_comp_d_apply, sub_zero, map_zero])
  refine ⟨C.cyclicComplex.homologyπ m
    (C.cyclicComplex.moduleCatCyclesMk φ _ (CochainComplex.next ℕ m) hφ), ?_⟩
  rw [HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  refine (C.totalComplex.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d y ?_).symm
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk,
    HomologicalComplex.iCycles_moduleCatCyclesMk, ← hφy, add_sub_cancel_left]

/-- In degree `m`, the inclusion of Connes' cyclic complex into column zero of the total
complex is a quasi-isomorphism, provided `q + 1` is invertible in `R` for every `q < m`. -/
theorem quasiIsoAt_cyclicComplexToTotal (m : ℕ) (hR : ∀ q < m, IsUnit ((q : R) + 1)) :
    QuasiIsoAt C.cyclicComplexToTotal m := by
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  exact ⟨C.injective_homologyMap_cyclicComplexToTotal m hR,
    C.surjective_homologyMap_cyclicComplexToTotal m hR⟩

/-- Over a `ℚ`-algebra, the inclusion of Connes' cyclic complex into the total complex of the
cyclic bicomplex is a quasi-isomorphism. -/
theorem quasiIso_cyclicComplexToTotal [Algebra ℚ R] :
    QuasiIso C.cyclicComplexToTotal := by
  rw [quasiIso_iff]
  refine fun m ↦ C.quasiIsoAt_cyclicComplexToTotal m fun q _ ↦ ?_
  simpa using (Nat.cast_add_one_ne_zero (R := ℚ) q).isUnit.map (algebraMap ℚ R)

/-- Over a `ℚ`-algebra, the inclusion of cyclic cochains into column zero is bijective on
cohomology. -/
theorem bijective_homologyMap_cyclicComplexToTotal [Algebra ℚ R] (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap C.cyclicComplexToTotal n) :=
  (ConcreteCategory.isIso_iff_bijective _).1 ((quasiIsoAt_iff_isIso_homologyMap _ _).1
    ((quasiIso_iff _).1 C.quasiIso_cyclicComplexToTotal n))

end Complex

/-! ### 4. Total cohomology classes -/

section Classes

variable {R : Type u} [CommRing R] (C : CocyclicCochainComplex R)

/-- A total cochain is a total cocycle exactly when the differential of `totalComplex` kills
it. -/
theorem mem_ker_totalDifferential_iff (n : ℕ) (x : C.totalCochains n) :
    x ∈ LinearMap.ker (C.totalDifferential n) ↔
      C.totalComplex.d n (n + 1) ((C.totalComplexXIso n).inv x) = 0 := by
  rw [LinearMap.mem_ker,
    C.totalComplex.moduleCat_d_inv_eq_zero_iff C.totalDifferential C.totalComplex_d]

/-- The class of a total cocycle in the cohomology of the total complex. -/
def totalHomologyMk (n : ℕ) :
    LinearMap.ker (C.totalDifferential n) →ₗ[R] C.totalComplex.homology n :=
  C.totalComplex.moduleCatCohomologyClassOfIso (fun n ↦ C.totalCochains n)
    (fun n ↦ LinearMap.ker (C.totalDifferential n)) C.totalComplexXIso
    C.mem_ker_totalDifferential_iff n

/-- The class of a total cocycle is the homology class of any cycle of `totalComplex` whose
underlying total cochain is that cocycle. -/
theorem totalHomologyMk_eq_homologyπ {n : ℕ} (x : LinearMap.ker (C.totalDifferential n))
    (z : C.totalComplex.cycles n)
    (hz : (C.totalComplexXIso n).hom (C.totalComplex.iCycles n z) = x) :
    C.totalHomologyMk n x = C.totalComplex.homologyπ n z :=
  C.totalComplex.moduleCatCohomologyClassOfIso_eq_homologyπ _ _ _
    C.mem_ker_totalDifferential_iff x z hz

/-- Every class in the cohomology of the total complex is the class of a total cocycle. -/
theorem totalHomologyMk_surjective (n : ℕ) : Function.Surjective (C.totalHomologyMk n) :=
  C.totalComplex.moduleCatCohomologyClassOfIso_surjective _ _ _
    C.mem_ker_totalDifferential_iff n

/-- A total cocycle of degree zero has zero class exactly when it vanishes. -/
@[simp]
theorem totalHomologyMk_zero_eq_zero_iff (x : LinearMap.ker (C.totalDifferential 0)) :
    C.totalHomologyMk 0 x = 0 ↔ x = 0 := by
  rw [totalHomologyMk,
    C.totalComplex.moduleCatCohomologyClassOfIso_eq_zero_iff_exists
      _ _ _ _ CochainComplex.prev_nat_zero, C.totalComplex.shape 0 0 (by simp)]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  refine ⟨fun ⟨_, h⟩ ↦ Subtype.ext ?_, fun h ↦ ⟨0, by simp [h]⟩⟩
  exact ((C.totalComplexXIso 0).inv_hom_id_apply x.val).symm.trans (by rw [← h, map_zero])

/-- A total cocycle of degree `n + 1` has zero class exactly when it is a total coboundary. -/
@[simp]
theorem totalHomologyMk_succ_eq_zero_iff {n : ℕ}
    (x : LinearMap.ker (C.totalDifferential (n + 1))) :
    C.totalHomologyMk (n + 1) x = 0 ↔
      ∃ w, C.totalDifferential n w = (x : C.totalCochains (n + 1)) := by
  rw [totalHomologyMk,
    C.totalComplex.moduleCatCohomologyClassOfIso_eq_zero_iff_exists
      _ _ _ _ (CochainComplex.prev_nat_succ n)]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨(C.totalComplexXIso n).hom w, ?_⟩,
    fun ⟨w, hw⟩ ↦ ⟨(C.totalComplexXIso n).inv w, ?_⟩⟩
  · rw [← C.totalComplex_d_apply, hw, Iso.inv_hom_id_apply]
  · apply (ModuleCat.mono_iff_injective (C.totalComplexXIso (n + 1)).hom).1 inferInstance
    rw [C.totalComplex_d_apply, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply, hw]

/-- A cyclic cocycle, included into column zero, is a total cocycle. -/
theorem cyclicCochainsToTotal_mem_ker {m : ℕ} (x : C.cyclicCocycles m) :
    C.cyclicCochainsToTotal m x ∈ LinearMap.ker (C.totalDifferential m) := by
  rw [LinearMap.mem_ker, C.totalDifferential_cyclicCochainsToTotal]
  convert map_zero (C.cyclicCochainsToTotal (m + 1))
  exact Subtype.ext (by
    rw [C.coe_cyclicCoboundary_apply]; exact mem_cyclicCocycles_iff.1 x.property)

/-- The inclusion of cyclic cochains into column zero sends the class of a cyclic cocycle to
the class of the corresponding total cocycle. -/
@[simp]
theorem homologyMap_cyclicComplexToTotal_mk {m : ℕ} (x : C.cyclicCocycles m) :
    HomologicalComplex.homologyMap C.cyclicComplexToTotal m (cyclicCohomology.mk C m x) =
      C.totalHomologyMk m ⟨C.cyclicCochainsToTotal m x, C.cyclicCochainsToTotal_mem_ker x⟩ := by
  have hx : C.cyclicComplex.d m (m + 1) ((C.cyclicComplexXIso m).inv x.val) = 0 := by
    rw [C.cyclicComplex.moduleCat_d_inv_eq_zero_iff C.cyclicCoboundary C.cyclicComplex_d,
      ← Subtype.coe_inj, C.coe_cyclicCoboundary_apply, ZeroMemClass.coe_zero]
    exact mem_cyclicCocycles_iff.1 x.property
  rw [cyclicCohomology.mk_eq_homologyπ x
      (C.cyclicComplex.moduleCatCyclesMk ((C.cyclicComplexXIso m).inv x.val) (m + 1)
        (CochainComplex.next ℕ m) hx)
      (by simp),
    HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk]
  exact (C.totalHomologyMk_eq_homologyπ _ _ (by simp [C.cyclicComplexToTotal_f_apply])).symm

end Classes

end CocyclicCochainComplex
end Homology
