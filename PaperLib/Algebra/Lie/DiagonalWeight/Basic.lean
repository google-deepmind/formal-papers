module

public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Basic.Real.Basic

/-!
# Diagonal-Weight Solvable Lie Algebras

This module constructs the `(n + 1)`-dimensional diagonal-weight Lie algebra
$\mathfrak{g}_w(R) = R^n \rtimes_w R$ associated to a weight vector `w : Fin n → R` over a
commutative ring `R`, together with its canonical basis, rank, derived series, lower central
series, center, and concrete witnesses.

1. **Carrier and Lie algebra structure**: `LieAlgebra.DiagonalWeight R w` carries coordinates
   `ab : Fin n → R` and `scale : R` with Lie bracket
   `⁅x, y⁆ = ⟨fun i ↦ w i * (x.ab i * y.scale - y.ab i * x.scale), 0⟩`, so
   `⁅abGen w i, scaleGen w⁆ = w i • abGen w i` and `⁅abGen w i, abGen w j⁆ = 0`.
2. **Generators, basis, and rank**: `abGen w i` (`i : Fin n`) and `scaleGen w` form the canonical
   basis `basis w : Module.Basis (Fin (n + 1)) R (DiagonalWeight R w)` via `toFunLinearEquiv w`,
   giving `Module.Free`, `Module.Finite`, and `finrank_diagonalWeight`.
3. **Structural invariants**: exact characterizations of `derivedSeries 1`, solvability
   (`derivedSeries_two_eq_bot`, `instIsSolvable`), `lowerCentralSeries (k + 1)` (with stabilization
   at `derivedSeries 1` over any field or unit weights), nilpotency (`isNilpotent_iff`,
   `not_isNilpotent`, `not_isNilpotent_of_ne_zero`), abelianness (`isLieAbelian_iff`,
   `not_isLieAbelian`), and the center (`mem_center_iff`, `mem_center_iff_of_exists_ne_zero`,
   `center_eq_bot_of_ne_zero`).
4. **Witnesses**: zero-weight sharpness (`isLieAbelian_zero`, `isNilpotent_zero`), the
   nontrivial-ring witness `w = ![1, 0]`, and the real 5-dimensional witness `w = ![1, 2, 2, 0]`.

## Main declarations

* `LieAlgebra.DiagonalWeight`, `DiagonalWeight.abGen`, `DiagonalWeight.scaleGen`,
  `DiagonalWeight.toProdLinearEquiv`, `DiagonalWeight.toFunLinearEquiv`, `DiagonalWeight.basis`,
  `DiagonalWeight.eq_sum_abGen_add_scaleGen`, `DiagonalWeight.finrank_diagonalWeight`.
* `DiagonalWeight.mem_derivedSeries_one_iff`, `DiagonalWeight.mem_derivedSeries_one_iff_of_isUnit`,
  `DiagonalWeight.mem_derivedSeries_one_iff_field`,
  `DiagonalWeight.mem_derivedSeries_one_iff_of_ne_zero`,
  `DiagonalWeight.derivedSeriesOneEquivFunOfIsUnit`,
  `DiagonalWeight.finrank_derivedSeries_one_of_isUnit`,
  `DiagonalWeight.derivedSeries_two_eq_bot`, `DiagonalWeight.instIsSolvable`.
* `DiagonalWeight.mem_lowerCentralSeries_succ_iff`,
  `DiagonalWeight.lowerCentralSeries_succ_eq_derivedSeries_one_of_isUnit`,
  `DiagonalWeight.lowerCentralSeries_succ_eq_derivedSeries_one`,
  `DiagonalWeight.lowerCentralSeries_succ_eq_bot_iff`,
  `DiagonalWeight.isNilpotent_iff`, `DiagonalWeight.not_isNilpotent`,
  `DiagonalWeight.not_isNilpotent_of_ne_zero`, `DiagonalWeight.isLieAbelian_iff`,
  `DiagonalWeight.not_isLieAbelian`, `DiagonalWeight.mem_center_iff`,
  `DiagonalWeight.mem_center_iff_of_exists_ne_zero`, `DiagonalWeight.center_eq_bot_of_ne_zero`.
* `DiagonalWeight.isLieAbelian_zero`, `DiagonalWeight.isNilpotent_zero`,
  `DiagonalWeight.not_isLieAbelian_one_zero`, `DiagonalWeight.not_isNilpotent_one_zero`,
  `DiagonalWeight.center_one_zero_toSubmodule`, `DiagonalWeight.finrank_real_one_two_two_zero`,
  `DiagonalWeight.not_isLieAbelian_real_one_two_two_zero`,
  `DiagonalWeight.not_isNilpotent_real_one_two_two_zero`,
  `DiagonalWeight.center_real_one_two_two_zero_toSubmodule`.

## References

* Rohollah Bakhshandeh-Chamazkoti, Mohsen Alipour, *Lie symmetries reduction and spectral
  methods on the fractional two-dimensional heat equation*, arXiv:2204.08028 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace LieAlgebra

/-- Underlying carrier of the `(n + 1)`-dimensional diagonal-weight Lie algebra
$\mathfrak{g}_w(R) = R^n \rtimes_w R$ associated to a weight vector `w : Fin n → R`. Over a
commutative ring `R`, it carries a Lie algebra structure with abelian ideal generators `abGen w i`
(`i : Fin n`), diagonal scaling generator `scaleGen w`, and brackets
`⁅abGen w i, scaleGen w⁆ = w i • abGen w i` and `⁅abGen w i, abGen w j⁆ = 0`. -/
@[ext]
structure DiagonalWeight (R : Type*) {n : ℕ} (w : Fin n → R) where
  /-- Coordinates along the abelian ideal basis vectors (`i : Fin n`). -/
  ab : Fin n → R
  /-- Coordinate along the diagonal scaling generator. -/
  scale : R

namespace DiagonalWeight

section ModuleStructure

variable {R : Type*} {n : ℕ} {w : Fin n → R}

/-- Componentwise scalar multiplication on `DiagonalWeight R w`. -/
instance {S : Type*} [SMul S R] : SMul S (DiagonalWeight R w) :=
  ⟨fun s x ↦ ⟨s • x.ab, s • x.scale⟩⟩

theorem smul_def {S : Type*} [SMul S R] (s : S) (x : DiagonalWeight R w) :
    s • x = ⟨s • x.ab, s • x.scale⟩ := rfl

@[simp, grind =] theorem smul_ab {S : Type*} [SMul S R] (s : S) (x : DiagonalWeight R w) :
    (s • x).ab = s • x.ab := rfl

@[simp, grind =] theorem smul_scale {S : Type*} [SMul S R] (s : S) (x : DiagonalWeight R w) :
    (s • x).scale = s • x.scale := rfl

/-- Zero element of `DiagonalWeight R w`. -/
instance [Zero R] : Zero (DiagonalWeight R w) := ⟨⟨0, 0⟩⟩

theorem zero_def [Zero R] : (0 : DiagonalWeight R w) = ⟨0, 0⟩ := rfl

@[simp, grind =] theorem zero_ab [Zero R] : (0 : DiagonalWeight R w).ab = 0 := rfl

@[simp, grind =] theorem zero_scale [Zero R] : (0 : DiagonalWeight R w).scale = 0 := rfl

/-- Componentwise addition on `DiagonalWeight R w`. -/
instance [Add R] : Add (DiagonalWeight R w) := ⟨fun x y ↦ ⟨x.ab + y.ab, x.scale + y.scale⟩⟩

theorem add_def [Add R] (x y : DiagonalWeight R w) :
    x + y = ⟨x.ab + y.ab, x.scale + y.scale⟩ := rfl

@[simp, grind =] theorem add_ab [Add R] (x y : DiagonalWeight R w) :
    (x + y).ab = x.ab + y.ab := rfl

@[simp, grind =] theorem add_scale [Add R] (x y : DiagonalWeight R w) :
    (x + y).scale = x.scale + y.scale := rfl

/-- Componentwise negation on `DiagonalWeight R w`. -/
instance [Neg R] : Neg (DiagonalWeight R w) := ⟨fun x ↦ ⟨-x.ab, -x.scale⟩⟩

theorem neg_def [Neg R] (x : DiagonalWeight R w) : -x = ⟨-x.ab, -x.scale⟩ := rfl

@[simp, grind =] theorem neg_ab [Neg R] (x : DiagonalWeight R w) : (-x).ab = -x.ab := rfl

@[simp, grind =] theorem neg_scale [Neg R] (x : DiagonalWeight R w) : (-x).scale = -x.scale := rfl

/-- Componentwise subtraction on `DiagonalWeight R w`. -/
instance [Sub R] : Sub (DiagonalWeight R w) := ⟨fun x y ↦ ⟨x.ab - y.ab, x.scale - y.scale⟩⟩

theorem sub_def [Sub R] (x y : DiagonalWeight R w) :
    x - y = ⟨x.ab - y.ab, x.scale - y.scale⟩ := rfl

@[simp, grind =] theorem sub_ab [Sub R] (x y : DiagonalWeight R w) :
    (x - y).ab = x.ab - y.ab := rfl

@[simp, grind =] theorem sub_scale [Sub R] (x y : DiagonalWeight R w) :
    (x - y).scale = x.scale - y.scale := rfl

/-- Componentwise additive commutative group structure on `DiagonalWeight R w`. -/
instance [AddCommGroup R] : AddCommGroup (DiagonalWeight R w) :=
  Function.Injective.addCommGroup
    (fun x : DiagonalWeight R w ↦ (x.ab, x.scale))
    (fun x y h ↦ by
      cases x; cases y; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Componentwise `S`-module structure on `DiagonalWeight R w`. -/
instance {S : Type*} [AddCommGroup R] [Semiring S] [Module S R] :
    Module S (DiagonalWeight R w) where
  one_smul x := by ext i <;> simp
  mul_smul r s x := by ext i <;> simp [mul_smul]
  smul_zero r := by ext i <;> simp
  smul_add r x y := by ext i <;> simp [smul_add]
  add_smul r s x := by ext i <;> simp [add_smul]
  zero_smul x := by ext i <;> simp

end ModuleStructure

section LieStructure

variable {R : Type*} {n : ℕ} {w : Fin n → R} [CommRing R]

/-- The diagonal-weight Lie bracket on `DiagonalWeight R w`:
`⁅x, y⁆.ab i = w i * (x.ab i * y.scale - y.ab i * x.scale)` and `⁅x, y⁆.scale = 0`. -/
instance : Bracket (DiagonalWeight R w) (DiagonalWeight R w) where
  bracket x y := ⟨fun i ↦ w i * (x.ab i * y.scale - y.ab i * x.scale), 0⟩

theorem lie_def (x y : DiagonalWeight R w) :
    ⁅x, y⁆ = ⟨fun i ↦ w i * (x.ab i * y.scale - y.ab i * x.scale), 0⟩ := rfl

@[simp, grind =] theorem lie_ab (x y : DiagonalWeight R w) (i : Fin n) :
    ⁅x, y⁆.ab i = w i * (x.ab i * y.scale - y.ab i * x.scale) := rfl

@[simp, grind =] theorem lie_scale (x y : DiagonalWeight R w) : ⁅x, y⁆.scale = 0 := rfl

/-- Lie ring structure on `DiagonalWeight R w`. -/
instance : LieRing (DiagonalWeight R w) where
  add_lie x y z := by ext i <;> simp; ring
  lie_add x y z := by ext i <;> simp; ring
  lie_self x := by ext i <;> simp
  leibniz_lie x y z := by ext i <;> simp; ring

/-- `R`-Lie algebra structure on `DiagonalWeight R w`. -/
instance : LieAlgebra R (DiagonalWeight R w) where
  lie_smul r x y := by ext i <;> simp; ring

end LieStructure

section GeneratorsAndBasis

section Generators

variable {R : Type*} {n : ℕ} [Zero R] [One R] (w : Fin n → R)

/-- Canonical `i`-th abelian ideal generator `e_i = ⟨Pi.single i 1, 0⟩` of `DiagonalWeight R w`. -/
def abGen (i : Fin n) : DiagonalWeight R w := ⟨Pi.single i 1, 0⟩

/-- Canonical diagonal scaling generator `d = ⟨0, 1⟩` of `DiagonalWeight R w`. -/
def scaleGen : DiagonalWeight R w := ⟨0, 1⟩

theorem abGen_def (i : Fin n) : abGen w i = ⟨Pi.single i 1, 0⟩ := rfl

@[simp, grind =] theorem abGen_ab (i : Fin n) : (abGen w i).ab = Pi.single i 1 := rfl

@[simp, grind =] theorem abGen_scale (i : Fin n) : (abGen w i).scale = 0 := rfl

theorem scaleGen_def : scaleGen w = ⟨0, 1⟩ := rfl

@[simp, grind =] theorem scaleGen_ab : (scaleGen w).ab = 0 := rfl

@[simp, grind =] theorem scaleGen_scale : (scaleGen w).scale = 1 := rfl

end Generators

section GeneratorBrackets

variable {R : Type*} {n : ℕ} [CommRing R] (w : Fin n → R)

@[simp] theorem lie_abGen_abGen (i j : Fin n) : ⁅abGen w i, abGen w j⁆ = 0 := by
  ext k <;> simp

@[simp] theorem lie_abGen_scaleGen (i : Fin n) :
    ⁅abGen w i, scaleGen w⁆ = w i • abGen w i := by
  ext k
  · by_cases hk : k = i
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  · simp

@[simp] theorem lie_scaleGen_abGen (i : Fin n) :
    ⁅scaleGen w, abGen w i⁆ = -(w i • abGen w i) := by
  rw [← lie_skew, lie_abGen_scaleGen]

/-- The scaling generator commutes with itself: `⁅scaleGen w, scaleGen w⁆ = 0`. -/
theorem lie_scaleGen_self : ⁅scaleGen w, scaleGen w⁆ = 0 := lie_self _

end GeneratorBrackets

section Basis

variable {R : Type*} {n : ℕ} [Ring R] (w : Fin n → R)

/-- Coordinate `R`-linear equivalence `DiagonalWeight R w ≃ₗ[R] ((Fin n → R) × R)`. -/
def toProdLinearEquiv : DiagonalWeight R w ≃ₗ[R] ((Fin n → R) × R) where
  toFun x := (x.ab, x.scale)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toProdLinearEquiv_def (x : DiagonalWeight R w) :
    toProdLinearEquiv w x = (x.ab, x.scale) := rfl

@[simp, grind =] theorem toProdLinearEquiv_apply (x : DiagonalWeight R w) :
    toProdLinearEquiv w x = (x.ab, x.scale) := rfl

@[simp, grind =] theorem toProdLinearEquiv_symm_apply (p : (Fin n → R) × R) :
    (toProdLinearEquiv w).symm p = ⟨p.1, p.2⟩ := rfl

/-- Coordinate `R`-linear equivalence `DiagonalWeight R w ≃ₗ[R] (Fin (n + 1) → R)` placing
`ab` on indices `i.castSucc` and `scale` at `Fin.last n`. -/
def toFunLinearEquiv : DiagonalWeight R w ≃ₗ[R] (Fin (n + 1) → R) where
  toFun x := Fin.snoc x.ab x.scale
  invFun v := ⟨fun i ↦ v i.castSucc, v (Fin.last n)⟩
  left_inv x := by ext i <;> simp
  right_inv v := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  map_add' x y := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  map_smul' r x := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

theorem toFunLinearEquiv_def (x : DiagonalWeight R w) :
    toFunLinearEquiv w x = Fin.snoc x.ab x.scale := rfl

@[simp, grind =] theorem toFunLinearEquiv_apply (x : DiagonalWeight R w) :
    toFunLinearEquiv w x = Fin.snoc x.ab x.scale := rfl

@[simp, grind =] theorem toFunLinearEquiv_symm_apply (v : Fin (n + 1) → R) :
    (toFunLinearEquiv w).symm v = ⟨fun i ↦ v i.castSucc, v (Fin.last n)⟩ := rfl

/-- Canonical `R`-basis of `DiagonalWeight R w` indexed by `Fin (n + 1)`, with `i.castSucc`
mapped to `abGen w i` and `Fin.last n` mapped to `scaleGen w`. -/
noncomputable def basis : Module.Basis (Fin (n + 1)) R (DiagonalWeight R w) :=
  Module.Basis.ofEquivFun (toFunLinearEquiv w)

theorem basis_def : basis w = Module.Basis.ofEquivFun (toFunLinearEquiv w) := rfl

@[simp] theorem basis_equivFun : (basis w).equivFun = toFunLinearEquiv w :=
  Module.Basis.equivFun_ofEquivFun _

@[simp] theorem basis_castSucc (i : Fin n) : basis w i.castSucc = abGen w i := by
  rw [basis_def, Module.Basis.coe_ofEquivFun]
  ext k
  · by_cases hk : k = i
    · subst hk; simp
    · have hne : k.castSucc ≠ i.castSucc := fun h ↦ hk (Fin.castSucc_injective n h)
      simp [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hne]
  · simp

@[simp] theorem basis_last : basis w (Fin.last n) = scaleGen w := by
  rw [basis_def, Module.Basis.coe_ofEquivFun]
  ext k <;> simp

@[simp] theorem basis_repr_castSucc (x : DiagonalWeight R w) (i : Fin n) :
    (basis w).repr x i.castSucc = x.ab i := by
  change (basis w).equivFun x i.castSucc = x.ab i
  simp

@[simp] theorem basis_repr_last (x : DiagonalWeight R w) :
    (basis w).repr x (Fin.last n) = x.scale := by
  change (basis w).equivFun x (Fin.last n) = x.scale
  simp

/-- Canonical expansion of an element of `DiagonalWeight R w` in the generators `abGen w i`
and `scaleGen w`. -/
theorem eq_sum_abGen_add_scaleGen (x : DiagonalWeight R w) :
    x = (∑ i : Fin n, x.ab i • abGen w i) + x.scale • scaleGen w := by
  have h := ((basis w).sum_repr x).symm
  rw [Fin.sum_univ_castSucc] at h
  simpa using h

/-- `DiagonalWeight R w` is a free `R`-module of rank `n + 1`. -/
instance : Module.Free R (DiagonalWeight R w) := Module.Free.of_equiv (toFunLinearEquiv w).symm

/-- `DiagonalWeight R w` is a finite `R`-module. -/
instance : Module.Finite R (DiagonalWeight R w) := Module.Finite.equiv (toFunLinearEquiv w).symm

/-- `DiagonalWeight R w` is nontrivial whenever `R` is nontrivial. -/
instance [Nontrivial R] : Nontrivial (DiagonalWeight R w) :=
  (toFunLinearEquiv w).symm.injective.nontrivial

/-- `DiagonalWeight R w` has rank `n + 1` over any ring satisfying the strong rank condition. -/
@[simp] theorem finrank_diagonalWeight [StrongRankCondition R] :
    Module.finrank R (DiagonalWeight R w) = n + 1 := by
  rw [(toFunLinearEquiv w).finrank_eq, Module.finrank_fin_fun]

end Basis

end GeneratorsAndBasis

section Invariants

variable {R : Type*} {n : ℕ} [CommRing R]

private theorem span_prop_of_scale_zero_dvd {w : Fin n → R} (d : Fin n → R)
    {S : Set (DiagonalWeight R w)}
    (hS : ∀ y ∈ S, y.scale = 0 ∧ ∀ i : Fin n, ∃ r : R, y.ab i = r * d i)
    {x : DiagonalWeight R w} (hx : x ∈ Submodule.span R S) :
    x.scale = 0 ∧ ∀ i : Fin n, ∃ r : R, x.ab i = r * d i := by
  refine Submodule.span_induction
    (p := fun y _ ↦ y.scale = 0 ∧ ∀ i : Fin n, ∃ r : R, y.ab i = r * d i)
    (fun y hy ↦ hS y hy) ⟨rfl, fun _ ↦ ⟨0, by simp⟩⟩ ?_ ?_ hx
  · rintro y z _ _ ⟨hy0, hy⟩ ⟨hz0, hz⟩
    refine ⟨by simp [hy0, hz0], fun i ↦ ?_⟩
    obtain ⟨r₁, hr₁⟩ := hy i
    obtain ⟨r₂, hr₂⟩ := hz i
    exact ⟨r₁ + r₂, by simp [hr₁, hr₂, add_mul]⟩
  · rintro c y _ ⟨hy0, hy⟩
    refine ⟨by simp [hy0], fun i ↦ ?_⟩
    obtain ⟨r, hr⟩ := hy i
    exact ⟨c * r, by simp [hr, mul_assoc]⟩

/-- Exact coordinate characterization of every positive term of the lower central series of
`DiagonalWeight R w`: `x ∈ C^{k+1}(DiagonalWeight R w)` if and only if `x.scale = 0` and every
coordinate `x.ab i` is a multiple of `w i ^ (k + 1)`. -/
theorem mem_lowerCentralSeries_succ_iff (w : Fin n → R) :
    ∀ (k : ℕ) (x : DiagonalWeight R w),
      x ∈ LieModule.lowerCentralSeries R (DiagonalWeight R w) (DiagonalWeight R w) (k + 1) ↔
        x.scale = 0 ∧ ∀ i : Fin n, ∃ r : R, x.ab i = r * w i ^ (k + 1)
  | 0, x => by
    constructor
    · intro hx
      rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
        LieModule.lowerCentralSeries_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
      refine span_prop_of_scale_zero_dvd (fun i ↦ w i ^ 1) ?_ hx
      rintro _ ⟨a, -, b, -, rfl⟩
      exact ⟨rfl, fun i ↦ ⟨a.ab i * b.scale - b.ab i * a.scale, by simp [mul_comm]⟩⟩
    · rintro ⟨hscale, hab⟩
      classical
      choose r hr using hab
      have hx : x = ⁅(⟨r, 0⟩ : DiagonalWeight R w), scaleGen w⁆ := by
        ext i
        · simp [hr i, mul_comm]
        · simp [hscale]
      rw [hx, LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
      exact LieSubmodule.lie_mem_lie trivial trivial
  | k + 1, x => by
    have ih := mem_lowerCentralSeries_succ_iff w k
    constructor
    · intro hx
      rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
      refine span_prop_of_scale_zero_dvd (fun i ↦ w i ^ (k + 2)) ?_ hx
      rintro _ ⟨a, -, b, hb, rfl⟩
      obtain ⟨hb0, hbab⟩ := (ih b).mp hb
      refine ⟨rfl, fun i ↦ ?_⟩
      obtain ⟨r, hr⟩ := hbab i
      exact ⟨-(a.scale * r), by simp [hb0, hr, pow_succ]; ring⟩
    · rintro ⟨hscale, hab⟩
      classical
      choose r hr using hab
      let b : DiagonalWeight R w := ⟨fun i ↦ -(r i * w i ^ (k + 1)), 0⟩
      have hb :
          b ∈ LieModule.lowerCentralSeries R (DiagonalWeight R w) (DiagonalWeight R w) (k + 1) :=
        (ih b).mpr ⟨rfl, fun i ↦ ⟨-r i, by simp [b, neg_mul]⟩⟩
      have hx : x = ⁅scaleGen w, b⁆ := by
        ext i
        · simp [b, hr i, pow_succ]; ring
        · simp [hscale]
      rw [hx, LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie trivial hb

/-- Exact coordinate characterization of the first derived ideal of `DiagonalWeight R w`:
`x ∈ [DiagonalWeight R w, DiagonalWeight R w]` if and only if `x.scale = 0` and every coordinate
`x.ab i` is a multiple of the weight `w i`. -/
theorem mem_derivedSeries_one_iff (w : Fin n → R) (x : DiagonalWeight R w) :
    x ∈ derivedSeries R (DiagonalWeight R w) 1 ↔
      x.scale = 0 ∧ ∀ i : Fin n, ∃ r : R, x.ab i = r * w i := by
  change x ∈ LieModule.lowerCentralSeries R (DiagonalWeight R w) (DiagonalWeight R w) 1 ↔ _
  simpa only [Nat.zero_add, pow_one] using mem_lowerCentralSeries_succ_iff w 0 x

/-- When every weight `w i` is a unit in `R`, the first derived ideal of `DiagonalWeight R w`
consists precisely of elements with vanishing scaling coordinate. -/
theorem mem_derivedSeries_one_iff_of_isUnit {w : Fin n → R} (hw : ∀ i, IsUnit (w i))
    (x : DiagonalWeight R w) :
    x ∈ derivedSeries R (DiagonalWeight R w) 1 ↔ x.scale = 0 := by
  rw [mem_derivedSeries_one_iff]
  refine ⟨And.left, fun hscale ↦ ⟨hscale, fun i ↦ ?_⟩⟩
  obtain ⟨u, hu⟩ := hw i
  exact ⟨x.ab i * ↑u⁻¹, by rw [← hu, mul_assoc, Units.inv_mul, mul_one]⟩

/-- Over a field `K`, an element lies in the first derived ideal of `DiagonalWeight K w` if and
only if its scaling coordinate vanishes and every zero-weight coordinate vanishes. -/
theorem mem_derivedSeries_one_iff_field {K : Type*} [Field K] (w : Fin n → K)
    (x : DiagonalWeight K w) :
    x ∈ derivedSeries K (DiagonalWeight K w) 1 ↔
      x.scale = 0 ∧ ∀ i : Fin n, w i = 0 → x.ab i = 0 := by
  rw [mem_derivedSeries_one_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ⟨?_, ?_⟩
  · rintro ⟨r, hr⟩ hwi; simp [hr, hwi]
  · intro h
    by_cases hwi : w i = 0
    · exact ⟨0, by simp [h hwi, hwi]⟩
    · exact ⟨x.ab i * (w i)⁻¹, by simp [mul_assoc, inv_mul_cancel₀ hwi]⟩

/-- Over a field `K`, if every weight `w i` is nonzero, the first derived ideal of
`DiagonalWeight K w` consists precisely of elements with `x.scale = 0`. -/
theorem mem_derivedSeries_one_iff_of_ne_zero {K : Type*} [Field K] {w : Fin n → K}
    (hw : ∀ i, w i ≠ 0) (x : DiagonalWeight K w) :
    x ∈ derivedSeries K (DiagonalWeight K w) 1 ↔ x.scale = 0 :=
  mem_derivedSeries_one_iff_of_isUnit (fun i ↦ (hw i).isUnit) x

/-- When every weight `w i` is a unit, the first derived ideal of `DiagonalWeight R w` is linearly
isomorphic to `Fin n → R`. -/
def derivedSeriesOneEquivFunOfIsUnit {w : Fin n → R} (hw : ∀ i, IsUnit (w i)) :
    (derivedSeries R (DiagonalWeight R w) 1) ≃ₗ[R] (Fin n → R) where
  toFun x := x.val.ab
  invFun v := ⟨⟨v, 0⟩, (mem_derivedSeries_one_iff_of_isUnit hw _).mpr rfl⟩
  left_inv x := Subtype.ext (by
    have hscale : x.val.scale = 0 := (mem_derivedSeries_one_iff_of_isUnit hw x.val).mp x.property
    ext i <;> simp [hscale])
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- When every weight `w i` is a unit and `R` satisfies the strong rank condition, the first
derived ideal of `DiagonalWeight R w` has rank `n`. -/
theorem finrank_derivedSeries_one_of_isUnit [StrongRankCondition R] {w : Fin n → R}
    (hw : ∀ i, IsUnit (w i)) :
    Module.finrank R (derivedSeries R (DiagonalWeight R w) 1) = n := by
  rw [(derivedSeriesOneEquivFunOfIsUnit hw).finrank_eq, Module.finrank_fin_fun]

/-- The second derived ideal of `DiagonalWeight R w` vanishes for every weight vector `w`. -/
theorem derivedSeries_two_eq_bot (w : Fin n → R) :
    derivedSeries R (DiagonalWeight R w) 2 = ⊥ := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, LieSubmodule.lie_eq_bot_iff]
  intro x hx y hy
  have hx0 : x.scale = 0 := ((mem_derivedSeries_one_iff w x).mp hx).1
  have hy0 : y.scale = 0 := ((mem_derivedSeries_one_iff w y).mp hy).1
  ext i <;> simp [hx0, hy0]

/-- `DiagonalWeight R w` is solvable (of derived length at most `2`) for every weight vector `w`. -/
instance instIsSolvable (w : Fin n → R) : LieAlgebra.IsSolvable (DiagonalWeight R w) :=
  LieAlgebra.IsSolvable.mk (R := R) (derivedSeries_two_eq_bot w)

/-- When every weight `w i` is a unit, every positive term of the lower central series of
`DiagonalWeight R w` stabilizes at the first derived ideal. -/
theorem lowerCentralSeries_succ_eq_derivedSeries_one_of_isUnit {w : Fin n → R}
    (hw : ∀ i, IsUnit (w i)) (k : ℕ) :
    LieModule.lowerCentralSeries R (DiagonalWeight R w) (DiagonalWeight R w) (k + 1) =
      derivedSeries R (DiagonalWeight R w) 1 := by
  ext x
  rw [mem_lowerCentralSeries_succ_iff, mem_derivedSeries_one_iff_of_isUnit hw]
  refine ⟨And.left, fun hscale ↦ ⟨hscale, fun i ↦ ?_⟩⟩
  obtain ⟨u, hu⟩ := (hw i).pow (k + 1)
  exact ⟨x.ab i * ↑u⁻¹, by rw [← hu, mul_assoc, Units.inv_mul, mul_one]⟩

/-- Over any field `K`, every positive term of the lower central series of `DiagonalWeight K w`
stabilizes at the first derived ideal (regardless of whether some weights vanish). -/
theorem lowerCentralSeries_succ_eq_derivedSeries_one {K : Type*} [Field K]
    (w : Fin n → K) (k : ℕ) :
    LieModule.lowerCentralSeries K (DiagonalWeight K w) (DiagonalWeight K w) (k + 1) =
      derivedSeries K (DiagonalWeight K w) 1 := by
  ext x
  rw [mem_lowerCentralSeries_succ_iff, mem_derivedSeries_one_iff_field]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ⟨?_, ?_⟩
  · rintro ⟨r, hr⟩ hwi; simp [hr, hwi]
  · intro h
    by_cases hwi : w i = 0
    · exact ⟨0, by simp [h hwi, hwi]⟩
    · have hpow : w i ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hwi
      exact ⟨x.ab i * (w i ^ (k + 1))⁻¹, by simp [mul_assoc, inv_mul_cancel₀ hpow]⟩

/-- The `(k + 1)`-st lower central ideal of `DiagonalWeight R w` vanishes if and only if every
weight satisfies `w i ^ (k + 1) = 0`. -/
theorem lowerCentralSeries_succ_eq_bot_iff (w : Fin n → R) (k : ℕ) :
    LieModule.lowerCentralSeries R (DiagonalWeight R w) (DiagonalWeight R w) (k + 1) = ⊥ ↔
      ∀ i : Fin n, w i ^ (k + 1) = 0 := by
  constructor
  · intro hbot i
    have hmem :
        w i ^ (k + 1) • abGen w i ∈
          LieModule.lowerCentralSeries R (DiagonalWeight R w) (DiagonalWeight R w) (k + 1) := by
      rw [mem_lowerCentralSeries_succ_iff]
      refine ⟨by simp, fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Pi.single_eq_of_ne hj]⟩
    rw [hbot, LieSubmodule.mem_bot] at hmem
    simpa using congrArg (fun x : DiagonalWeight R w ↦ x.ab i) hmem
  · intro hpow
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hscale, hab⟩ := (mem_lowerCentralSeries_succ_iff w k x).mp hx
    rw [LieSubmodule.mem_bot]
    ext i
    · obtain ⟨r, hr⟩ := hab i; simp [hr, hpow i]
    · simp [hscale]

/-- `DiagonalWeight R w` is a nilpotent Lie algebra if and only if every weight `w i` is a
nilpotent element of `R`. -/
theorem isNilpotent_iff (w : Fin n → R) :
    LieRing.IsNilpotent (DiagonalWeight R w) ↔ ∀ i : Fin n, IsNilpotent (w i) := by
  rw [LieRing.IsNilpotent, LieModule.isNilpotent_iff R]
  constructor
  · rintro ⟨k, hk⟩ i
    cases k with
    | zero =>
      have hscale : scaleGen w = 0 := by
        have hmem :
            scaleGen w ∈ (⊥ : LieSubmodule R (DiagonalWeight R w) (DiagonalWeight R w)) := by
          rw [← hk]; exact trivial
        rwa [LieSubmodule.mem_bot] at hmem
      have h10 : (1 : R) = 0 := by simpa using congrArg scale hscale
      exact ⟨1, by rw [pow_one, ← mul_one (w i), h10, mul_zero]⟩
    | succ m =>
      exact ⟨m + 1, (lowerCentralSeries_succ_eq_bot_iff w m).mp hk i⟩
  · intro hnil
    classical
    choose k hk using hnil
    refine ⟨Finset.univ.sup k + 1, (lowerCentralSeries_succ_eq_bot_iff w _).mpr fun i ↦ ?_⟩
    exact pow_eq_zero_of_le
      (le_trans (Finset.le_sup (f := k) (Finset.mem_univ i)) (Nat.le_succ _)) (hk i)

/-- If some weight `w i` has all powers nonzero, then `DiagonalWeight R w` is not nilpotent. -/
theorem not_isNilpotent {w : Fin n → R} (hw : ∃ i : Fin n, ∀ k : ℕ, w i ^ k ≠ 0) :
    ¬ LieRing.IsNilpotent (DiagonalWeight R w) := by
  rw [isNilpotent_iff]
  intro hnil
  obtain ⟨i, hi⟩ := hw
  obtain ⟨k, hk⟩ := hnil i
  exact hi k hk

/-- Over an integral domain `R`, `DiagonalWeight R w` is not nilpotent whenever at least one
weight `w i` is nonzero. -/
theorem not_isNilpotent_of_ne_zero [IsDomain R] {w : Fin n → R} (hw : ∃ i : Fin n, w i ≠ 0) :
    ¬ LieRing.IsNilpotent (DiagonalWeight R w) :=
  not_isNilpotent (hw.imp fun _ hi k ↦ pow_ne_zero k hi)

/-- `DiagonalWeight R w` is abelian if and only if every weight `w i` vanishes. -/
theorem isLieAbelian_iff (w : Fin n → R) :
    IsLieAbelian (DiagonalWeight R w) ↔ ∀ i : Fin n, w i = 0 := by
  constructor
  · intro hab i
    have h : ⁅abGen w i, scaleGen w⁆ = 0 :=
      trivial_lie_zero (DiagonalWeight R w) (DiagonalWeight R w) (abGen w i) (scaleGen w)
    rw [lie_abGen_scaleGen] at h
    simpa using congrArg (fun x : DiagonalWeight R w ↦ x.ab i) h
  · intro hw
    exact ⟨fun x y ↦ by ext i <;> simp [hw]⟩

/-- `DiagonalWeight R w` is non-abelian whenever at least one weight `w i` is nonzero. -/
theorem not_isLieAbelian {w : Fin n → R} (hw : ∃ i : Fin n, w i ≠ 0) :
    ¬ IsLieAbelian (DiagonalWeight R w) := by
  rw [isLieAbelian_iff]; push Not; exact hw

/-- Exact coordinate characterization of the center of `DiagonalWeight R w`:
`x ∈ center R (DiagonalWeight R w)` if and only if `w i * x.ab i = 0` and `w i * x.scale = 0`
for all `i : Fin n`. -/
theorem mem_center_iff (w : Fin n → R) (x : DiagonalWeight R w) :
    x ∈ center R (DiagonalWeight R w) ↔
      (∀ i : Fin n, w i * x.ab i = 0) ∧ (∀ i : Fin n, w i * x.scale = 0) := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hx
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa using congrArg (fun y : DiagonalWeight R w ↦ y.ab i) (hx (scaleGen w))
    · simpa using congrArg (fun y : DiagonalWeight R w ↦ y.ab i) (hx (abGen w i))
  · rintro ⟨hab, hscale⟩ y
    ext i
    · calc
        ⁅y, x⁆.ab i = y.ab i * (w i * x.scale) - y.scale * (w i * x.ab i) := by
          simp only [lie_ab]; ring
        _ = 0 := by simp [hab i, hscale i]
    · simp

/-- Over a ring with no zero divisors, if at least one weight is nonzero, an element of
`DiagonalWeight R w` is central if and only if its scaling coordinate and all nonzero-weight
coordinates vanish. -/
theorem mem_center_iff_of_exists_ne_zero [NoZeroDivisors R] {w : Fin n → R}
    (hw : ∃ j : Fin n, w j ≠ 0) (x : DiagonalWeight R w) :
    x ∈ center R (DiagonalWeight R w) ↔ x.scale = 0 ∧ ∀ i : Fin n, w i ≠ 0 → x.ab i = 0 := by
  rw [mem_center_iff]
  constructor
  · rintro ⟨hab, hscale⟩
    obtain ⟨j, hj⟩ := hw
    refine ⟨(mul_eq_zero.mp (hscale j)).resolve_left hj, fun i hi ↦ ?_⟩
    exact (mul_eq_zero.mp (hab i)).resolve_left hi
  · rintro ⟨hscale, hab⟩
    refine ⟨fun i ↦ ?_, fun i ↦ by simp [hscale]⟩
    by_cases hi : w i = 0
    · simp [hi]
    · simp [hab i hi]

/-- Over a ring with no zero divisors, if `0 < n` and all weights `w i` are nonzero, then
`DiagonalWeight R w` has trivial center. -/
theorem center_eq_bot_of_ne_zero [NoZeroDivisors R] {w : Fin n → R}
    (hn : 0 < n) (hw : ∀ i : Fin n, w i ≠ 0) :
    center R (DiagonalWeight R w) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨hscale, hab⟩ := (mem_center_iff_of_exists_ne_zero ⟨⟨0, hn⟩, hw ⟨0, hn⟩⟩ x).mp hx
  rw [LieSubmodule.mem_bot]
  ext i
  · simp [hab i (hw i)]
  · simp [hscale]

end Invariants

section Witnesses

variable (R : Type*) [CommRing R]

/-- Sharpness witness: for the zero weight vector, `DiagonalWeight R 0` is abelian. -/
theorem isLieAbelian_zero (n : ℕ) : IsLieAbelian (DiagonalWeight R (0 : Fin n → R)) :=
  (isLieAbelian_iff (0 : Fin n → R)).mpr fun _ ↦ rfl

/-- Sharpness witness: for the zero weight vector, `DiagonalWeight R 0` is nilpotent. -/
theorem isNilpotent_zero (n : ℕ) : LieRing.IsNilpotent (DiagonalWeight R (0 : Fin n → R)) :=
  (isNilpotent_iff (0 : Fin n → R)).mpr fun _ ↦ IsNilpotent.zero

/-- Over any nontrivial commutative ring `R`, `DiagonalWeight R ![1, 0]` is non-abelian. -/
theorem not_isLieAbelian_one_zero [Nontrivial R] :
    ¬ IsLieAbelian (DiagonalWeight R (![1, 0] : Fin 2 → R)) :=
  not_isLieAbelian ⟨0, by simp⟩

/-- Over any nontrivial commutative ring `R`, `DiagonalWeight R ![1, 0]` is not nilpotent. -/
theorem not_isNilpotent_one_zero [Nontrivial R] :
    ¬ LieRing.IsNilpotent (DiagonalWeight R (![1, 0] : Fin 2 → R)) :=
  not_isNilpotent ⟨0, fun k ↦ by simp⟩

/-- Over any commutative ring `R`, the center of `DiagonalWeight R ![1, 0]` is the `R`-span of
the zero-weight generator `abGen ![1, 0] 1`. -/
theorem center_one_zero_toSubmodule :
    (center R (DiagonalWeight R (![1, 0] : Fin 2 → R))).toSubmodule =
      Submodule.span R {abGen (![1, 0] : Fin 2 → R) 1} := by
  ext x
  rw [LieSubmodule.mem_toSubmodule, mem_center_iff, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hab, hscale⟩
    have h0 : x.ab 0 = 0 := by simpa using hab 0
    have hs : x.scale = 0 := by simpa using hscale 0
    refine ⟨x.ab 1, ?_⟩
    ext i
    · fin_cases i <;> simp [h0]
    · simp [hs]
  · rintro ⟨c, rfl⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> simp

/-- The real 5-dimensional diagonal-weight Lie algebra with weights `![1, 2, 2, 0]` has
dimension `5`. -/
theorem finrank_real_one_two_two_zero :
    Module.finrank ℝ (DiagonalWeight ℝ (![1, 2, 2, 0] : Fin 4 → ℝ)) = 5 :=
  finrank_diagonalWeight (![1, 2, 2, 0] : Fin 4 → ℝ)

/-- The real 5-dimensional diagonal-weight Lie algebra with weights `![1, 2, 2, 0]` is
non-abelian. -/
theorem not_isLieAbelian_real_one_two_two_zero :
    ¬ IsLieAbelian (DiagonalWeight ℝ (![1, 2, 2, 0] : Fin 4 → ℝ)) :=
  not_isLieAbelian ⟨0, by simp⟩

/-- The real 5-dimensional diagonal-weight Lie algebra with weights `![1, 2, 2, 0]` is not
nilpotent. -/
theorem not_isNilpotent_real_one_two_two_zero :
    ¬ LieRing.IsNilpotent (DiagonalWeight ℝ (![1, 2, 2, 0] : Fin 4 → ℝ)) :=
  not_isNilpotent_of_ne_zero ⟨0, by simp⟩

/-- The center of `DiagonalWeight ℝ ![1, 2, 2, 0]` is the 1-dimensional subspace spanned by
`abGen ![1, 2, 2, 0] 3`. -/
theorem center_real_one_two_two_zero_toSubmodule :
    (center ℝ (DiagonalWeight ℝ (![1, 2, 2, 0] : Fin 4 → ℝ))).toSubmodule =
      Submodule.span ℝ {abGen (![1, 2, 2, 0] : Fin 4 → ℝ) 3} := by
  ext x
  rw [LieSubmodule.mem_toSubmodule,
    mem_center_iff_of_exists_ne_zero ⟨0, by simp⟩, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hscale, hab⟩
    have h0 : x.ab 0 = 0 := hab 0 (by simp)
    have h1 : x.ab 1 = 0 := hab 1 (by simp)
    have h2 : x.ab 2 = 0 := hab 2 (by simp)
    refine ⟨x.ab 3, ?_⟩
    ext i
    · fin_cases i <;> simp [h0, h1, h2]
    · simp [hscale]
  · rintro ⟨c, rfl⟩
    refine ⟨by simp, fun i hi ↦ ?_⟩
    fin_cases i <;> simp_all

end Witnesses

end DiagonalWeight

end LieAlgebra
