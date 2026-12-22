module

public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
public import TauCeti.RingTheory.KoszulComplex.Basic

/-!
# `α`/`β`-Planes, the Rank-`4` Plücker Quadratic Form, and Klein Decomposability

Given a commutative ring `R`, an `R`-module `M`, and a `4`-element basis
`b : Module.Basis (Fin 4) R M`, this module develops the `α`-planes and `β`-planes in `⋀[R]^2 M`,
the rank-`4` Plücker–Klein quadratic form `b.pluckerQuadraticForm`, top-degree exterior-square
formulas, universal Grassmann–Plücker vanishing, characteristic-free `β`-plane syzygies, and
field-level Plücker–Klein and `β`-plane decomposability.

## Main declarations

- `ExteriorAlgebra.alphaPlane`, `ExteriorAlgebra.betaPlane`
- `Module.Basis.bivector`, `Module.Basis.bivectorCoord`, `Module.Basis.pluckerQuadraticForm`
- `Module.Basis.exteriorPowerTopEquiv_wedge`,
  `Module.Basis.wedge_self_eq_two_mul_pluckerQuadraticForm_smul`,
  `Module.Basis.coe_mul_self_eq_two_mul_pluckerQuadraticForm_smul`
- `Module.Basis.pluckerQuadraticForm_ιMulti`,
  `Module.Basis.pluckerQuadraticForm_eq_zero_of_mem_alphaPlane`,
  `Module.Basis.pluckerQuadraticForm_mul_apply_eq_zero_of_mem_betaPlane`
- `Module.Basis.exists_ιMulti_eq_iff_pluckerQuadraticForm_eq_zero`,
  `Module.Basis.pluckerQuadraticForm_eq_zero_of_mem_betaPlane`,
  `Module.Basis.exists_ιMulti_eq_of_mem_betaPlane`
-/

public section

namespace ExteriorAlgebra

/-! ### 1. `α`-Planes and `β`-Planes in `⋀[R]^2 M` -/

section AlphaBetaPlanes

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

variable (R) in
/-- **The `α`-plane** `alphaPlane R v ≤ ⋀[R]^2 M` attached to `v : M`: the range of
`w ↦ exteriorPower.ιMulti R 2 ![v, w]`. -/
@[expose] noncomputable def alphaPlane (v : M) : Submodule R (⋀[R]^2 M) :=
  LinearMap.range ((TauCeti.ExteriorAlgebra.wedgeLeft v 1).comp
    (_root_.exteriorPower.oneEquiv R M).symm.toLinearMap)

/-- Definitional unfolding of `ExteriorAlgebra.alphaPlane`. -/
theorem alphaPlane_def (v : M) :
    alphaPlane R v =
      LinearMap.range ((TauCeti.ExteriorAlgebra.wedgeLeft v 1).comp
        (_root_.exteriorPower.oneEquiv R M).symm.toLinearMap) :=
  rfl

private theorem wedgeLeft_oneEquiv_symm (v w : M) :
    TauCeti.ExteriorAlgebra.wedgeLeft v 1 ((_root_.exteriorPower.oneEquiv R M).symm w) =
      _root_.exteriorPower.ιMulti R 2 ![v, w] := by
  rw [_root_.exteriorPower.oneEquiv_symm_apply, TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti]
  refine congrArg (_root_.exteriorPower.ιMulti R 2) (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- Membership characterization of `ExteriorAlgebra.alphaPlane R v`: `x` lies in `alphaPlane R v`
if and only if `x = v ∧ w` for some `w : M`. -/
@[simp, grind =]
theorem mem_alphaPlane_iff {v : M} {x : ⋀[R]^2 M} :
    x ∈ alphaPlane R v ↔ ∃ w : M, _root_.exteriorPower.ιMulti R 2 ![v, w] = x := by
  rw [alphaPlane_def, LinearMap.mem_range]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, wedgeLeft_oneEquiv_symm]

/-- Every pure wedge `v ∧ w` belongs to `ExteriorAlgebra.alphaPlane R v`. -/
theorem ιMulti_mem_alphaPlane (v w : M) :
    _root_.exteriorPower.ιMulti R 2 ![v, w] ∈ alphaPlane R v :=
  mem_alphaPlane_iff.mpr ⟨w, rfl⟩

/-- The `α`-plane attached to `0 : M` is the trivial submodule `⊥`. -/
@[simp, grind =]
theorem alphaPlane_zero : alphaPlane R (0 : M) = ⊥ := by
  ext x
  simp only [mem_alphaPlane_iff, Submodule.mem_bot]
  refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ (_root_.exteriorPower.ιMulti R 2).map_coord_zero (i := 0) rfl,
    fun hx ↦ ⟨0, hx ▸ (_root_.exteriorPower.ιMulti R 2).map_coord_zero (i := 0) rfl⟩⟩

variable (R) in
/-- **The `β`-plane** `betaPlane R φ ≤ ⋀[R]^2 M` attached to `φ : Module.Dual R M`: the kernel of
`TauCeti.koszulDifferential φ 1 : ⋀[R]^2 M →ₗ[R] ⋀[R]^1 M`. -/
@[expose] noncomputable def betaPlane (φ : Module.Dual R M) : Submodule R (⋀[R]^2 M) :=
  LinearMap.ker (TauCeti.koszulDifferential φ 1)

/-- Definitional unfolding of `ExteriorAlgebra.betaPlane`. -/
theorem betaPlane_def (φ : Module.Dual R M) :
    betaPlane R φ = LinearMap.ker (TauCeti.koszulDifferential φ 1) :=
  rfl

/-- Membership characterization of `ExteriorAlgebra.betaPlane R φ` via `koszulDifferential`. -/
@[simp, grind =]
theorem mem_betaPlane_iff {φ : Module.Dual R M} {x : ⋀[R]^2 M} :
    x ∈ betaPlane R φ ↔ TauCeti.koszulDifferential φ 1 x = 0 :=
  Iff.rfl

/-- Membership in `betaPlane R φ` is equivalent to vanishing of `CliffordAlgebra.contractLeft φ` on
`(x : ExteriorAlgebra R M)`. -/
theorem mem_betaPlane_iff_contractLeft_eq_zero {φ : Module.Dual R M} {x : ⋀[R]^2 M} :
    x ∈ betaPlane R φ ↔
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R M)) φ
        (x : ExteriorAlgebra R M) = 0 := by
  rw [mem_betaPlane_iff, ← Subtype.coe_inj, TauCeti.coe_koszulDifferential_apply,
    ZeroMemClass.coe_zero]

/-- The `β`-plane attached to the zero linear form is the entire submodule `⊤`. -/
@[simp, grind =]
theorem betaPlane_zero : betaPlane R (0 : Module.Dual R M) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_betaPlane_iff_contractLeft_eq_zero]
  simp

end AlphaBetaPlanes

end ExteriorAlgebra

namespace Module.Basis

/-! ### 2. Rank-`4` Plücker Quadratic Form and Klein Decomposability -/

noncomputable section RankFourPlucker

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Standard basis bivector** `b.bivector i j = b i ∧ b j ∈ ⋀[R]^2 M` for
`b : Module.Basis (Fin 4) R M`. -/
@[expose] def bivector (b : Module.Basis (Fin 4) R M) (i j : Fin 4) : ⋀[R]^2 M :=
  _root_.exteriorPower.ιMulti R 2 ![b i, b j]

/-- Definitional unfolding of `Module.Basis.bivector`. -/
theorem bivector_def (b : Module.Basis (Fin 4) R M) (i j : Fin 4) :
    b.bivector i j = _root_.exteriorPower.ιMulti R 2 ![b i, b j] :=
  rfl

/-- Coercion of `b.bivector i j` to `ExteriorAlgebra R M` equals `ι R (b i) * ι R (b j)`. -/
@[simp, grind =]
theorem coe_bivector (b : Module.Basis (Fin 4) R M) (i j : Fin 4) :
    (b.bivector i j : _root_.ExteriorAlgebra R M) =
      _root_.ExteriorAlgebra.ι R (b i) * _root_.ExteriorAlgebra.ι R (b j) := by
  simp [bivector_def, _root_.ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]

/-- Every repeated basis bivector `b.bivector i i` vanishes. -/
@[simp, grind =]
theorem bivector_self (b : Module.Basis (Fin 4) R M) (i : Fin 4) :
    b.bivector i i = 0 :=
  (_root_.exteriorPower.ιMulti R 2).map_eq_zero_of_eq ![b i, b i] (i := 0) (j := 1) rfl (by decide)

/-- Swapping the indices of `b.bivector i j` negates the bivector. -/
theorem bivector_swap (b : Module.Basis (Fin 4) R M) (i j : Fin 4) :
    b.bivector j i = -b.bivector i j := by
  have hswap : (![b j, b i] : Fin 2 → M) = ![b i, b j] ∘ Equiv.swap 0 1 := by
    ext k; fin_cases k <;> rfl
  rw [bivector_def, bivector_def, hswap,
    AlternatingMap.map_swap (_root_.exteriorPower.ιMulti R 2) ![b i, b j] (by decide)]

/-- For `i < j`, `b.bivector i j` coincides with `b.exteriorPower 2 ⟨{i, j}, ...⟩`. -/
theorem bivector_eq_exteriorPower (b : Module.Basis (Fin 4) R M) {i j : Fin 4} (h : i < j) :
    b.bivector i j =
      b.exteriorPower 2 ⟨{i, j}, Set.powersetCard.mem_iff.mpr (Finset.card_pair h.ne)⟩ := by
  apply Subtype.ext
  rw [coe_bivector, ← _root_.ExteriorAlgebra.basis_eq_coe_basis,
    TauCeti.ExteriorAlgebra.basis_pair b h]

/-- **Pair coordinate functional** `b.bivectorCoord i j h : ⋀[R]^2 M →ₗ[R] R` along
`b.exteriorPower 2 ⟨{i, j}, ...⟩`. -/
@[expose] def bivectorCoord (b : Module.Basis (Fin 4) R M) (i j : Fin 4) (h : i < j) :
    ⋀[R]^2 M →ₗ[R] R :=
  (b.exteriorPower 2).coord ⟨{i, j}, Set.powersetCard.mem_iff.mpr (Finset.card_pair h.ne)⟩

/-- Definitional unfolding of `Module.Basis.bivectorCoord`. -/
theorem bivectorCoord_def (b : Module.Basis (Fin 4) R M) (i j : Fin 4) (h : i < j) :
    b.bivectorCoord i j h =
      (b.exteriorPower 2).coord ⟨{i, j}, Set.powersetCard.mem_iff.mpr (Finset.card_pair h.ne)⟩ :=
  rfl

private theorem finset_card_two_fin_four_cases {t : Finset (Fin 4)} (ht : t.card = 2) :
    t = {0, 1} ∨ t = {0, 2} ∨ t = {0, 3} ∨ t = {1, 2} ∨ t = {1, 3} ∨ t = {2, 3} := by
  rw [Finset.card_eq_two] at ht
  obtain ⟨i, j, hij, rfl⟩ := ht
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · fin_cases i <;> fin_cases j <;> first | exact absurd hlt (by decide) | simp
  · rw [Finset.pair_comm]
    fin_cases j <;> fin_cases i <;> first | exact absurd hgt (by decide) | simp

/-- Extensionality on `⋀[R]^2 M` via the six standard pair coordinates `b.bivectorCoord i j`. -/
theorem ext_bivectorCoord (b : Module.Basis (Fin 4) R M) {x y : ⋀[R]^2 M}
    (h01 : b.bivectorCoord 0 1 (by decide) x = b.bivectorCoord 0 1 (by decide) y)
    (h02 : b.bivectorCoord 0 2 (by decide) x = b.bivectorCoord 0 2 (by decide) y)
    (h03 : b.bivectorCoord 0 3 (by decide) x = b.bivectorCoord 0 3 (by decide) y)
    (h12 : b.bivectorCoord 1 2 (by decide) x = b.bivectorCoord 1 2 (by decide) y)
    (h13 : b.bivectorCoord 1 3 (by decide) x = b.bivectorCoord 1 3 (by decide) y)
    (h23 : b.bivectorCoord 2 3 (by decide) x = b.bivectorCoord 2 3 (by decide) y) :
    x = y := by
  refine (b.exteriorPower 2).ext_elem fun ⟨t, ht⟩ ↦ ?_
  rcases finset_card_two_fin_four_cases (Set.powersetCard.mem_iff.mp ht) with
    rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h01, h02, h03, h12, h13, h23]

/-- The `(i, j)`-coordinate of a pure `2`-fold wedge `ιMulti R 2 v` is the `2 × 2` minor
`b.coord i (v 0) * b.coord j (v 1) - b.coord j (v 0) * b.coord i (v 1)`. -/
@[simp, grind =]
theorem bivectorCoord_ιMulti (b : Module.Basis (Fin 4) R M) {i j : Fin 4} (h : i < j)
    (v : Fin 2 → M) :
    b.bivectorCoord i j h (_root_.exteriorPower.ιMulti R 2 v) =
      b.coord i (v 0) * b.coord j (v 1) - b.coord j (v 0) * b.coord i (v 1) := by
  let s : Set.powersetCard (Fin 4) 2 :=
    ⟨{i, j}, Set.powersetCard.mem_iff.mpr (Finset.card_pair h.ne)⟩
  let e := Set.powersetCard.ofFinEmbEquiv.symm s
  have he_mem : ∀ k : Fin 2, e k ∈ ({i, j} : Finset (Fin 4)) := fun k ↦
    Set.powersetCard.mem_coe_iff.mpr
      ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨k, rfl⟩)
  have h0 := he_mem 0; have h1 := he_mem 1; have he01 : e 0 < e 1 := e.strictMono (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
  rw [bivectorCoord_def, _root_.exteriorPower.basis_coord,
    _root_.exteriorPower.ιMultiDual_apply_ιMulti, Matrix.det_fin_two]
  change b.coord (e 0) (v 0) * b.coord (e 1) (v 1) - b.coord (e 1) (v 0) * b.coord (e 0) (v 1) = _
  rw [show e 0 = i by omega, show e 1 = j by omega]

/-- Evaluation of `b.bivectorCoord i j hij` on a standard basis bivector `b.bivector k l`. -/
@[simp, grind =]
theorem bivectorCoord_bivector (b : Module.Basis (Fin 4) R M) {i j : Fin 4} (hij : i < j)
    (k l : Fin 4) :
    b.bivectorCoord i j hij (b.bivector k l) =
      if i = k ∧ j = l then 1 else if i = l ∧ j = k then -1 else 0 := by
  rw [bivector_def, bivectorCoord_ιMulti]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
    (fin_cases k <;> fin_cases l <;> simp)

/-- Six-term coordinate expansion of any `x : ⋀[R]^2 M` along `b.bivector i j` (`0 ≤ i < j ≤ 3`). -/
theorem eq_sum_bivectorCoord_smul_bivector (b : Module.Basis (Fin 4) R M) (x : ⋀[R]^2 M) :
    x = b.bivectorCoord 0 1 (by decide) x • b.bivector 0 1 +
        b.bivectorCoord 0 2 (by decide) x • b.bivector 0 2 +
        b.bivectorCoord 0 3 (by decide) x • b.bivector 0 3 +
        b.bivectorCoord 1 2 (by decide) x • b.bivector 1 2 +
        b.bivectorCoord 1 3 (by decide) x • b.bivector 1 3 +
        b.bivectorCoord 2 3 (by decide) x • b.bivector 2 3 := by
  refine b.ext_bivectorCoord ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- **The rank-`4` Plücker quadratic form** `Q_b : QuadraticForm R (⋀[R]^2 M)` attached to a
`4`-element basis `b`, sending `x` to `x₀₁ * x₂₃ - x₀₂ * x₁₃ + x₀₃ * x₁₂`. -/
@[expose] def pluckerQuadraticForm (b : Module.Basis (Fin 4) R M) : QuadraticForm R (⋀[R]^2 M) :=
  QuadraticMap.linMulLin (b.bivectorCoord 0 1 (by decide)) (b.bivectorCoord 2 3 (by decide)) -
    QuadraticMap.linMulLin (b.bivectorCoord 0 2 (by decide)) (b.bivectorCoord 1 3 (by decide)) +
    QuadraticMap.linMulLin (b.bivectorCoord 0 3 (by decide)) (b.bivectorCoord 1 2 (by decide))

/-- Definitional unfolding of `Module.Basis.pluckerQuadraticForm`. -/
theorem pluckerQuadraticForm_def (b : Module.Basis (Fin 4) R M) :
    b.pluckerQuadraticForm =
      QuadraticMap.linMulLin (b.bivectorCoord 0 1 (by decide)) (b.bivectorCoord 2 3 (by decide)) -
        QuadraticMap.linMulLin (b.bivectorCoord 0 2 (by decide))
          (b.bivectorCoord 1 3 (by decide)) +
        QuadraticMap.linMulLin (b.bivectorCoord 0 3 (by decide))
          (b.bivectorCoord 1 2 (by decide)) :=
  rfl

/-- Pointwise coordinate formula for `b.pluckerQuadraticForm x` on `⋀[R]^2 M`. -/
@[simp, grind =]
theorem pluckerQuadraticForm_apply (b : Module.Basis (Fin 4) R M) (x : ⋀[R]^2 M) :
    b.pluckerQuadraticForm x =
      b.bivectorCoord 0 1 (by decide) x * b.bivectorCoord 2 3 (by decide) x -
        b.bivectorCoord 0 2 (by decide) x * b.bivectorCoord 1 3 (by decide) x +
        b.bivectorCoord 0 3 (by decide) x * b.bivectorCoord 1 2 (by decide) x :=
  rfl

/-- Coordinate evaluation of the top-degree wedge pairing `b.exteriorPowerTopEquiv (x ∧ y)` on
`⋀[R]^2 M`. -/
theorem exteriorPowerTopEquiv_wedge (b : Module.Basis (Fin 4) R M) (x y : ⋀[R]^2 M) :
    b.exteriorPowerTopEquiv (_root_.exteriorPower.wedge R M 2 2 x y) =
      b.bivectorCoord 0 1 (by decide) x * b.bivectorCoord 2 3 (by decide) y -
        b.bivectorCoord 0 2 (by decide) x * b.bivectorCoord 1 3 (by decide) y +
        b.bivectorCoord 0 3 (by decide) x * b.bivectorCoord 1 2 (by decide) y +
        b.bivectorCoord 1 2 (by decide) x * b.bivectorCoord 0 3 (by decide) y -
        b.bivectorCoord 1 3 (by decide) x * b.bivectorCoord 0 2 (by decide) y +
        b.bivectorCoord 2 3 (by decide) x * b.bivectorCoord 0 1 (by decide) y := by
  let f (i j k l : Fin 4) : R :=
    b.exteriorPowerTopEquiv (_root_.exteriorPower.wedge R M 2 2 (b.bivector i j) (b.bivector k l))
  have hbiv : ∀ i j k l : Fin 4,
      f i j k l = Matrix.det (Matrix.of fun r c : Fin 4 ↦ if r = ![i, j, k, l] c then 1 else 0) :=
      fun i j k l ↦ by
    dsimp only [f]
    rw [bivector_def, bivector_def, _root_.exteriorPower.wedge_ιMulti,
      b.exteriorPowerTopEquiv_apply_ιMulti, b.det_apply]
    refine congrArg Matrix.det (Matrix.ext fun r c ↦ ?_)
    have hvec : Fin.append ![b i, b j] ![b k, b l] c = b (![i, j, k, l] c) := by
      fin_cases c <;> rfl
    rw [Matrix.of_apply, Module.Basis.toMatrix_apply, hvec, Module.Basis.repr_self,
      Finsupp.single_apply]
  have h6 : f 0 1 2 3 = 1 ∧ f 0 2 1 3 = -1 ∧ f 0 3 1 2 = 1 ∧
      f 1 2 0 3 = 1 ∧ f 1 3 0 2 = -1 ∧ f 2 3 0 1 = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hbiv, Matrix.det_succ_row_zero, Fin.sum_univ_four]; simp [Matrix.det_fin_three,
        Fin.succAbove])
  have hrep : ∀ {i j k l p q : Fin 4}, p ≠ q →
      Fin.append ![b i, b j] ![b k, b l] p = Fin.append ![b i, b j] ![b k, b l] q →
      f i j k l = 0 := fun hpq heq ↦ by
    dsimp only [f]
    rw [bivector_def, bivector_def, _root_.exteriorPower.wedge_ιMulti,
      (_root_.exteriorPower.ιMulti R 4).map_eq_zero_of_eq _ heq hpq, map_zero]
  have hr : (∀ i k l, f i k i l = 0) ∧ (∀ i k l, f i k l i = 0) ∧
      (∀ i j l, f i j j l = 0) ∧ (∀ i j k, f i j k j = 0) :=
    ⟨fun _ _ _ ↦ hrep (p := 0) (q := 2) (by decide) rfl,
      fun _ _ _ ↦ hrep (p := 0) (q := 3) (by decide) rfl,
      fun _ _ _ ↦ hrep (p := 1) (q := 2) (by decide) rfl,
      fun _ _ _ ↦ hrep (p := 1) (q := 3) (by decide) rfl⟩
  dsimp only [f] at h6 hr
  conv_lhs => rw [b.eq_sum_bivectorCoord_smul_bivector x, b.eq_sum_bivectorCoord_smul_bivector y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2,
    hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  ring

/-- **Top exterior square in `⋀[R]^4 M`**: for every `x : ⋀[R]^2 M`,
`exteriorPower.wedge R M 2 2 x x = (2 * b.pluckerQuadraticForm x) • exteriorPower.ιMulti R 4 ⇑b`. -/
theorem wedge_self_eq_two_mul_pluckerQuadraticForm_smul (b : Module.Basis (Fin 4) R M)
    (x : ⋀[R]^2 M) :
    _root_.exteriorPower.wedge R M 2 2 x x =
      (2 * b.pluckerQuadraticForm x) • _root_.exteriorPower.ιMulti R 4 ⇑b := by
  apply b.exteriorPowerTopEquiv.injective
  rw [b.exteriorPowerTopEquiv_wedge x x, map_smul, b.exteriorPowerTopEquiv_apply_ιMulti,
    b.det_self, smul_eq_mul, mul_one, pluckerQuadraticForm_apply]
  ring

/-- **Top exterior square in `ExteriorAlgebra R M`**: for every `x : ⋀[R]^2 M`,
`(x : ExteriorAlgebra R M) * (x : ExteriorAlgebra R M) =
(2 * b.pluckerQuadraticForm x) • ExteriorAlgebra.ιMulti R 4 ⇑b`. -/
theorem coe_mul_self_eq_two_mul_pluckerQuadraticForm_smul (b : Module.Basis (Fin 4) R M)
    (x : ⋀[R]^2 M) :
    (x : _root_.ExteriorAlgebra R M) * (x : _root_.ExteriorAlgebra R M) =
      (2 * b.pluckerQuadraticForm x) • _root_.ExteriorAlgebra.ιMulti R 4 ⇑b := by
  simpa only [_root_.exteriorPower.coe_wedge, Submodule.coe_smul,
    _root_.exteriorPower.ιMulti_apply_coe] using
    congrArg (Subtype.val : ⋀[R]^4 M → _root_.ExteriorAlgebra R M)
      (b.wedge_self_eq_two_mul_pluckerQuadraticForm_smul x)

/-- **Universal Grassmann–Plücker vanishing**: over any commutative ring `R`, every pure wedge
`u ∧ w ∈ ⋀[R]^2 M` satisfies `b.pluckerQuadraticForm (u ∧ w) = 0`. -/
@[grind =]
theorem pluckerQuadraticForm_ιMulti (b : Module.Basis (Fin 4) R M) (u w : M) :
    b.pluckerQuadraticForm (_root_.exteriorPower.ιMulti R 2 ![u, w]) = 0 := by
  rw [pluckerQuadraticForm_apply]; simp only [bivectorCoord_ιMulti]; ring

/-- Every standard basis bivector `b.bivector i j` is isotropic for `b.pluckerQuadraticForm`. -/
@[grind =]
theorem pluckerQuadraticForm_bivector (b : Module.Basis (Fin 4) R M) (i j : Fin 4) :
    b.pluckerQuadraticForm (b.bivector i j) = 0 :=
  b.pluckerQuadraticForm_ιMulti (b i) (b j)

/-- Every element of `ExteriorAlgebra.alphaPlane R v` satisfies `b.pluckerQuadraticForm x = 0`. -/
theorem pluckerQuadraticForm_eq_zero_of_mem_alphaPlane (b : Module.Basis (Fin 4) R M) {v : M}
    {x : ⋀[R]^2 M} (hx : x ∈ _root_.ExteriorAlgebra.alphaPlane R v) :
    b.pluckerQuadraticForm x = 0 := by
  obtain ⟨w, rfl⟩ := _root_.ExteriorAlgebra.mem_alphaPlane_iff.mp hx
  exact b.pluckerQuadraticForm_ιMulti v w

/-- **Characteristic-free `β`-plane syzygy**: for every `φ : Module.Dual R M`,
`x ∈ ExteriorAlgebra.betaPlane R φ`, and `m : M`, `b.pluckerQuadraticForm x * φ m = 0`. -/
theorem pluckerQuadraticForm_mul_apply_eq_zero_of_mem_betaPlane (b : Module.Basis (Fin 4) R M)
    {φ : Module.Dual R M} {x : ⋀[R]^2 M} (hx : x ∈ _root_.ExteriorAlgebra.betaPlane R φ)
    (m : M) :
    b.pluckerQuadraticForm x * φ m = 0 := by
  have hk0 : _root_.exteriorPower.oneEquiv R M (TauCeti.koszulDifferential φ 1 x) = 0 := by
    rw [_root_.ExteriorAlgebra.mem_betaPlane_iff.mp hx, map_zero]
  rw [b.eq_sum_bivectorCoord_smul_bivector x] at hk0
  simp only [bivector_def, map_add, map_smul, TauCeti.oneEquiv_koszulDifferential_one,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hk0
  have hc0 := congrArg (b.coord 0) hk0
  have hc1 := congrArg (b.coord 1) hk0
  have hc2 := congrArg (b.coord 2) hk0
  have hc3 := congrArg (b.coord 3) hk0
  simp only [map_add, map_sub, map_smul, map_zero, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    smul_eq_mul, mul_one, mul_zero, sub_zero, zero_sub, add_zero, zero_add] at hc0 hc1 hc2 hc3
  have hbi : ∀ i : Fin 4, b.pluckerQuadraticForm x * φ (b i) = 0 := fun i ↦ by
    rw [pluckerQuadraticForm_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination b.bivectorCoord 2 3 (by decide) x * hc1 -
        b.bivectorCoord 1 3 (by decide) x * hc2 + b.bivectorCoord 1 2 (by decide) x * hc3
    · linear_combination -b.bivectorCoord 2 3 (by decide) x * hc0 +
        b.bivectorCoord 0 3 (by decide) x * hc2 - b.bivectorCoord 0 2 (by decide) x * hc3
    · linear_combination b.bivectorCoord 1 3 (by decide) x * hc0 -
        b.bivectorCoord 0 3 (by decide) x * hc1 + b.bivectorCoord 0 1 (by decide) x * hc3
    · linear_combination -b.bivectorCoord 1 2 (by decide) x * hc0 +
        b.bivectorCoord 0 2 (by decide) x * hc1 - b.bivectorCoord 0 1 (by decide) x * hc2
  conv_lhs => rw [← b.sum_repr m, map_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← mul_assoc, mul_comm (b.pluckerQuadraticForm x), mul_assoc, hbi i,
    mul_zero]

end RankFourPlucker

noncomputable section FieldPluckerKlein

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

private def vecFour (b : Module.Basis (Fin 4) K M) (c0 c1 c2 c3 : K) : M :=
  c0 • b 0 + c1 • b 1 + c2 • b 2 + c3 • b 3

private theorem coord_vecFour (b : Module.Basis (Fin 4) K M) (c0 c1 c2 c3 : K) :
    b.coord 0 (vecFour b c0 c1 c2 c3) = c0 ∧ b.coord 1 (vecFour b c0 c1 c2 c3) = c1 ∧
      b.coord 2 (vecFour b c0 c1 c2 c3) = c2 ∧ b.coord 3 (vecFour b c0 c1 c2 c3) = c3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [vecFour, Module.Basis.coord_apply, Module.Basis.repr_self]

/-- **Plücker–Klein decomposability theorem**: over a field `K`, an element `x : ⋀[K]^2 M` is
decomposable (`x = u ∧ w` for some `u, w : M`) if and only if `b.pluckerQuadraticForm x = 0`. -/
theorem exists_ιMulti_eq_iff_pluckerQuadraticForm_eq_zero (b : Module.Basis (Fin 4) K M)
    (x : ⋀[K]^2 M) :
    (∃ u w : M, _root_.exteriorPower.ιMulti K 2 ![u, w] = x) ↔ b.pluckerQuadraticForm x = 0 := by
  refine ⟨fun ⟨u, w, huw⟩ ↦ huw ▸ b.pluckerQuadraticForm_ιMulti u w, fun hQ ↦ ?_⟩
  set x01 := b.bivectorCoord 0 1 (by decide) x
  set x02 := b.bivectorCoord 0 2 (by decide) x
  set x03 := b.bivectorCoord 0 3 (by decide) x
  set x12 := b.bivectorCoord 1 2 (by decide) x
  set x13 := b.bivectorCoord 1 3 (by decide) x
  set x23 := b.bivectorCoord 2 3 (by decide) x
  have hQ' : x01 * x23 - x02 * x13 + x03 * x12 = 0 := hQ
  have hmk : ∀ u0 u1 u2 u3 w0 w1 w2 w3 : K,
      u0 * w1 - u1 * w0 = x01 → u0 * w2 - u2 * w0 = x02 → u0 * w3 - u3 * w0 = x03 →
      u1 * w2 - u2 * w1 = x12 → u1 * w3 - u3 * w1 = x13 → u2 * w3 - u3 * w2 = x23 →
      ∃ u w : M, _root_.exteriorPower.ιMulti K 2 ![u, w] = x :=
      fun u0 u1 u2 u3 w0 w1 w2 w3 e01 e02 e03 e12 e13 e23 ↦ by
    obtain ⟨hu0, hu1, hu2, hu3⟩ := coord_vecFour b u0 u1 u2 u3
    obtain ⟨hw0, hw1, hw2, hw3⟩ := coord_vecFour b w0 w1 w2 w3
    refine ⟨vecFour b u0 u1 u2 u3, vecFour b w0 w1 w2 w3, b.ext_bivectorCoord ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [bivectorCoord_ιMulti, Matrix.cons_val_zero, Matrix.cons_val_one,
        hu0, hu1, hu2, hu3, hw0, hw1, hw2, hw3]
    exacts [e01, e02, e03, e12, e13, e23]
  by_cases h01 : x01 ≠ 0
  · exact hmk 1 0 (-x12 / x01) (-x13 / x01) 0 x01 x02 x03 (by ring) (by ring) (by ring)
      (by field_simp [h01]; ring) (by field_simp [h01]; ring)
      (by field_simp [h01]; linear_combination -hQ')
  · push Not at h01
    by_cases h02 : x02 ≠ 0
    · exact hmk 1 (x12 / x02) 0 (-x23 / x02) 0 0 x02 x03 (by simp [h01]) (by ring) (by ring)
        (by field_simp [h02]; ring) (by field_simp [h02]; linear_combination hQ' - x23 * h01)
        (by field_simp [h02]; ring)
    · push Not at h02
      by_cases h03 : x03 ≠ 0
      · have hx12 : x12 = 0 :=
          (mul_eq_zero.mp (by linear_combination hQ' - x23 * h01 + x13 * h02)).resolve_left h03
        exact hmk x03 x13 x23 0 0 0 0 1 (by rw [h01]; ring) (by rw [h02]; ring) (by ring)
          (by rw [hx12]; ring) (by ring) (by ring)
      · push Not at h03
        by_cases h12 : x12 ≠ 0
        · exact hmk 0 1 0 (-x23 / x12) 0 0 x12 x13 (by simp [h01]) (by simp [h02]) (by simp [h03])
            (by ring) (by ring) (by field_simp [h12]; ring)
        · push Not at h12
          exact hmk 0 x13 x23 0 0 0 0 1 (by rw [h01]; ring) (by rw [h02]; ring) (by rw [h03]; ring)
            (by rw [h12]; ring) (by ring) (by ring)

/-- **Isotropy of `β`-planes**: over a field `K`, for every `φ : Module.Dual K M` with `φ ≠ 0`,
every `x ∈ ExteriorAlgebra.betaPlane K φ` satisfies `b.pluckerQuadraticForm x = 0`. -/
theorem pluckerQuadraticForm_eq_zero_of_mem_betaPlane (b : Module.Basis (Fin 4) K M)
    {φ : Module.Dual K M} (hφ : φ ≠ 0) {x : ⋀[K]^2 M}
    (hx : x ∈ _root_.ExteriorAlgebra.betaPlane K φ) :
    b.pluckerQuadraticForm x = 0 := by
  obtain ⟨m, hm⟩ : ∃ m : M, φ m ≠ 0 := by
    by_contra h; push Not at h; exact hφ (LinearMap.ext h)
  exact (mul_eq_zero.mp
    (b.pluckerQuadraticForm_mul_apply_eq_zero_of_mem_betaPlane hx m)).resolve_right hm

/-- **Decomposability of `β`-planes**: over a field `K`, for every `φ : Module.Dual K M` with
`φ ≠ 0`, every `x ∈ ExteriorAlgebra.betaPlane K φ` is decomposable. -/
theorem exists_ιMulti_eq_of_mem_betaPlane (b : Module.Basis (Fin 4) K M)
    {φ : Module.Dual K M} (hφ : φ ≠ 0) {x : ⋀[K]^2 M}
    (hx : x ∈ _root_.ExteriorAlgebra.betaPlane K φ) :
    ∃ u w : M, _root_.exteriorPower.ιMulti K 2 ![u, w] = x :=
  (b.exists_ιMulti_eq_iff_pluckerQuadraticForm_eq_zero x).mpr
    (b.pluckerQuadraticForm_eq_zero_of_mem_betaPlane hφ hx)

end FieldPluckerKlein

end Module.Basis

end
