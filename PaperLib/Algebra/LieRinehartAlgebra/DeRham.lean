module

public import PaperLib.Algebra.LieRinehartAlgebra.Basic.Action
public import PaperLib.Algebra.LieRinehartAlgebra.Basic.Equiv
public import PaperLib.Algebra.LieRinehartAlgebra.Basic.Ideal
public import PaperLib.Algebra.LieRinehartAlgebra.Connection.Curvature
public import PaperLib.Algebra.LieRinehartAlgebra.Connection.Module
public import PaperLib.Algebra.LieRinehartAlgebra.Connection.Tensor
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
public import TauCeti.LinearAlgebra.Alternating.RestrictScalars

/-!
# Chevalley–Eilenberg–de Rham Calculus, Cartan Identities, and Cohomology of Lie–Rinehart Algebras

Building on `PaperLib.Algebra.LieRinehartAlgebra.Basic`,
`PaperLib.Algebra.LieRinehartAlgebra.Connection`, and
`TauCeti.LinearAlgebra.Alternating.RestrictScalars`, this module develops the graded differential
calculus and cohomology of Lie–Rinehart algebras `(R, A, L)` over arbitrary commutative rings `R`
and `A` without field, characteristic, or projectivity assumptions:

1. **Interior contraction**: the `A`-bilinear contraction operator `ι_x` on
   `L [⋀^Fin (n + 1)]→ₗ[A] M`, together with `ι_x ∘ ι_x = 0` and anticommutation.
2. **Covariant Lie derivative and Cartan commutators**: covariant Lie derivatives `L^∇_x` along an
   `(A, L)`-connection `conn`, contraction commutators `[L^∇_x, ι_y] = ι_{⁅x, y⁆}`, `A`-scaling
   identities, and the curvature commutator formula `[L^∇_x, L^∇_y] - L^∇_{⁅x, y⁆} = R_∇(x, y)`.
3. **Palais's covariant exterior derivative, Cartan's magic formula, and Chevalley formula**:
   inductive construction of `d^∇_n` via `AlternatingMap.uncurryLeft`, Cartan's magic formula
   `ι_x d^∇ + d^∇ ι_x = L^∇_x`, the `A`-Leibniz rule, and the denominator-free
   Chevalley–Eilenberg–Rinehart alternating sum formula in all characteristics.
4. **Curvature obstruction, differential Bianchi identity, Rinehart cohomology, comparison,
   pullback, and Kähler duality**: flatness characterization `d^∇_1 ∘ d^∇_0 = 0`, the unconditional
   differential Bianchi identity `d^{∇^{\mathrm{End}}}_2 R_∇ = 0`, the flat square-zero complex,
   Rinehart cohomology and degree-`0` invariants/constants, comparison with
   `TauCeti.LieModule.Cohomology`, contravariant pullbacks along morphisms and equivalences, the
   universal Kähler `1`-form comparison `Ω[A⁄R] →ₗ[A] (L [⋀^Fin 1]→ₗ[A] A)`, and `[Nontrivial R]`
   separation witnesses.

## Main declarations

- `LieRinehartAlgebra.interiorProd`, `LieRinehartAlgebra.interiorProd_self_eq_zero`,
  `LieRinehartAlgebra.interiorProd_anticomm`
- `LieRinehartAlgebra.Connection.lieDeriv`, `LieRinehartAlgebra.Connection.curryLeft_lieDeriv`,
  `LieRinehartAlgebra.Connection.lieDeriv_smul_left`,
  `LieRinehartAlgebra.Connection.lieDeriv_commutator_apply`,
  `LieRinehartAlgebra.Connection.IsFlat.lieDeriv_lie`
- `LieRinehartAlgebra.Connection.extDeriv`, `LieRinehartAlgebra.Connection.curryLeft_extDeriv_zero`,
  `LieRinehartAlgebra.Connection.curryLeft_extDeriv_succ`,
  `LieRinehartAlgebra.Connection.interiorProd_add_extDeriv_interiorProd`,
  `LieRinehartAlgebra.Connection.extDeriv_smul`, `LieRinehartAlgebra.Connection.extDeriv_succ_apply`
- `LieRinehartAlgebra.Connection.extDeriv_one_extDeriv_zero_apply`,
  `LieRinehartAlgebra.Connection.isFlat_iff_extDeriv_comp_zero`,
  `LieRinehartAlgebra.Connection.extDeriv_curvature`,
  `LieRinehartAlgebra.Connection.IsFlat.lieDeriv_extDeriv`,
  `LieRinehartAlgebra.Connection.IsFlat.extDeriv_extDeriv`
- `LieRinehartAlgebra.deRhamDeriv`, `LieRinehartAlgebra.cochainComplex`,
  `LieRinehartAlgebra.cohomology`, `LieRinehartAlgebra.invariantsSubmodule`,
  `LieRinehartAlgebra.kerDeRhamDerivZeroEquiv`, `LieRinehartAlgebra.constantsSubalgebra`,
  `LieRinehartAlgebra.restrictScalars_deRhamDeriv`, `LieRinehartAlgebra.toChevalleyEilenberg`,
  `LieRinehartAlgebra.cohomologyToLieCohomology`, `LieRinehartAlgebra.pullback`,
  `LieRinehartAlgebra.Equiv.pullbackEquiv`, `LieRinehartAlgebra.kaehlerToOneForm`

## References

* Antonio Maglio, Fabricio Valencia, *Basic sections of LA-groupoids*, arXiv:2511.04289 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open scoped LieRinehartAlgebra

/-! ### Interior contraction -/

namespace LieRinehartAlgebra
section InteriorProd
variable {A L M : Type*} [CommSemiring A] [AddCommMonoid L] [Module A L]
/-- Interior contraction `ι : L →ₗ[A] (L [⋀^Fin (n + 1)]→ₗ[A] M) →ₗ[A] L [⋀^Fin n]→ₗ[A] M`
inserting `x : L` into slot `0` (with degree `0` identified via `constLinearEquivOfIsEmpty`). -/
def interiorProd [AddCommMonoid M] [Module A M] {n : ℕ} :
    L →ₗ[A] (L [⋀^Fin (n + 1)]→ₗ[A] M) →ₗ[A] L [⋀^Fin n]→ₗ[A] M :=
  AlternatingMap.curryLeftLinearMap.flip

/-- `LieRinehartAlgebra.interiorProd x ω` coincides with `ω.curryLeft x`. -/
theorem interiorProd_def [AddCommMonoid M] [Module A M] {n : ℕ} (x : L)
    (ω : L [⋀^Fin (n + 1)]→ₗ[A] M) : interiorProd x ω = ω.curryLeft x := (rfl)

@[simp, grind =] theorem interiorProd_apply [AddCommMonoid M] [Module A M] {n : ℕ} (x : L)
    (ω : L [⋀^Fin (n + 1)]→ₗ[A] M) (v : Fin n → L) :
    interiorProd x ω v = ω (Matrix.vecCons x v) := (rfl)

/-- Repeated interior contraction with the same element vanishes: `ι_x (ι_x η) = 0`. -/
@[simp, grind =] theorem interiorProd_self_eq_zero [AddCommMonoid M] [Module A M] {n : ℕ}
    (x : L) (η : L [⋀^Fin (n + 2)]→ₗ[A] M) : interiorProd x (interiorProd x η) = 0 :=
  η.curryLeft_same x

/-- Interior contractions anticommute: `ι_x (ι_y η) + ι_y (ι_x η) = 0`. -/
theorem interiorProd_anticomm [AddCommGroup M] [Module A M] {n : ℕ} (x y : L)
    (η : L [⋀^Fin (n + 2)]→ₗ[A] M) :
    interiorProd x (interiorProd y η) + interiorProd y (interiorProd x η) = 0 := by
  rw [interiorProd_def, interiorProd_def, interiorProd_def, interiorProd_def,
    η.curryLeft_curryLeft_eq_neg y x, neg_add_cancel]

/-- Negation form of interior contraction anticommutativity: `ι_y (ι_x η) = -ι_x (ι_y η)`. -/
theorem interiorProd_interiorProd_eq_neg [AddCommGroup M] [Module A M] {n : ℕ} (x y : L)
    (η : L [⋀^Fin (n + 2)]→ₗ[A] M) :
    interiorProd y (interiorProd x η) = -interiorProd x (interiorProd y η) :=
  η.curryLeft_curryLeft_eq_neg x y
end InteriorProd

/-! ### Covariant Lie derivative and Cartan commutators -/

namespace Connection
section LieDeriv
variable {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
private def lieDerivR (conn : Connection R A L M) (n : ℕ) (x : L)
    (ω : L [⋀^Fin n]→ₗ[A] M) : L [⋀^Fin n]→ₗ[R] M :=
  LinearMap.compAlternatingMapₗ R (conn x) (ω.restrictScalars R) -
    (LieModule.toEnd R L L x).alternatingDerivation (ω.restrictScalars R)

private theorem lieDerivR_apply (conn : Connection R A L M) (n : ℕ) (x : L)
    (ω : L [⋀^Fin n]→ₗ[A] M) (v : Fin n → L) :
    lieDerivR conn n x ω v = conn x (ω v) - ∑ i : Fin n, ω (Function.update v i ⁅x, v i⁆) := by
  simp [lieDerivR]

private theorem lieDerivR_map_update_smul (conn : Connection R A L M) (n : ℕ) (x : L)
    (ω : L [⋀^Fin n]→ₗ[A] M) (v : Fin n → L) (j : Fin n) (a : A) (y : L) :
    lieDerivR conn n x ω (Function.update v j (a • y)) =
      a • lieDerivR conn n x ω (Function.update v j y) := by
  set u := Function.update v j y
  have huv : Function.update v j (a • y) = Function.update u j (a • y) := by simp [u]
  have huj : Function.update u j y = u := by simp [u]
  rw [huv, lieDerivR_apply, lieDerivR_apply, ω.map_update_smul, huj, conn.leibniz,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hdiag : ω (Function.update (Function.update u j (a • y)) j
        ⁅x, Function.update u j (a • y) j⁆) =
      a • ω (Function.update u j ⁅x, u j⁆) + ⁅x, a⁆ • ω u := by
    have hu_y : u j = y := Function.update_self j y v
    rw [Function.update_self, Function.update_idem, LieRinehartRing.leibniz_smul_right,
      ω.map_update_add, ω.map_update_smul, ω.map_update_smul, huj, hu_y]
  have hoff : ∑ i ∈ Finset.univ.erase j,
        ω (Function.update (Function.update u j (a • y)) i ⁅x, Function.update u j (a • y) i⁆) =
      a • ∑ i ∈ Finset.univ.erase j, ω (Function.update u i ⁅x, u i⁆) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    rw [Function.update_of_ne hij, Function.update_comm hij.symm, ω.map_update_smul,
      Function.update_comm hij, huj]
  rw [hdiag, hoff, smul_sub, smul_add]; abel

/-- Covariant Lie derivative `(conn.lieDeriv n x ω) v = conn x (ω v) - ∑ i, ω (update v i ⁅x, v i⁆)`
associated to `conn : Connection R A L M`. -/
def lieDeriv (conn : Connection R A L M) (n : ℕ) :
    L →ₗ[R] (L [⋀^Fin n]→ₗ[A] M) →ₗ[R] L [⋀^Fin n]→ₗ[A] M where
  toFun x :=
    { toFun := fun ω ↦
        { toFun := lieDerivR conn n x ω
          map_update_add' := (lieDerivR conn n x ω).toMultilinearMap.map_update_add'
          map_update_smul' := @fun dec m j a y ↦ by
            rw [Subsingleton.elim dec (instDecidableEqFin n)]
            exact lieDerivR_map_update_smul conn n x ω m j a y
          map_eq_zero_of_eq' := (lieDerivR conn n x ω).map_eq_zero_of_eq }
      map_add' := fun _ _ ↦ by ext v; simp [lieDerivR_apply, Finset.sum_add_distrib]; abel
      map_smul' := fun _ _ ↦ by ext v; simp [lieDerivR_apply, Finset.smul_sum, smul_sub] }
  map_add' _ _ := by ext ω v; simp [lieDerivR_apply, Finset.sum_add_distrib]; abel
  map_smul' r x := by
    ext ω v
    have hslot (i : Fin n) :
        ω (Function.update v i (r • ⁅x, v i⁆)) = r • ω (Function.update v i ⁅x, v i⁆) :=
      (ω.toMultilinearMap.toLinearMap v i).map_smul_of_tower r ⁅x, v i⁆
    simp [lieDerivR_apply, hslot, Finset.smul_sum, smul_sub]

@[simp, grind =] theorem lieDeriv_apply (conn : Connection R A L M) (n : ℕ) (x : L)
    (ω : L [⋀^Fin n]→ₗ[A] M) (v : Fin n → L) :
    conn.lieDeriv n x ω v = conn x (ω v) - ∑ i : Fin n, ω (Function.update v i ⁅x, v i⁆) :=
  lieDerivR_apply conn n x ω v

/-- In degree `0`, `(conn.lieDeriv 0 x ω) v = conn x (ω ![])`. -/
theorem lieDeriv_zero_apply (conn : Connection R A L M) (x : L) (ω : L [⋀^Fin 0]→ₗ[A] M)
    (v : Fin 0 → L) : conn.lieDeriv 0 x ω v = conn x (ω ![]) := by
  rw [lieDeriv_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Subsingleton.elim v ![]]

private theorem restrictScalars_lieDeriv_eq (conn : Connection R A L M) (n : ℕ) (x : L)
    (ω : L [⋀^Fin n]→ₗ[A] M) :
    (conn.lieDeriv n x ω).restrictScalars R =
      LinearMap.compAlternatingMapₗ R (conn x) (ω.restrictScalars R) -
        (LieModule.toEnd R L L x).alternatingDerivation (ω.restrictScalars R) := by ext v; simp

/-- Contraction commutator `ι_y (L^∇_x ω) = L^∇_x (ι_y ω) - ι_{⁅x, y⁆} ω`. -/
theorem curryLeft_lieDeriv (conn : Connection R A L M) (n : ℕ) (x : L)
    (ω : L [⋀^Fin (n + 1)]→ₗ[A] M) (y : L) :
    (conn.lieDeriv (n + 1) x ω).curryLeft y =
      conn.lieDeriv n x (ω.curryLeft y) - ω.curryLeft ⁅x, y⁆ := by
  ext v; simp [Fin.sum_univ_succ, Matrix.vecCons, ← Fin.cons_update, Fin.update_cons_zero]; abel

/-- Cartan commutator `[L^∇_x, ι_y] = ι_{⁅x, y⁆}` in terms of `LieRinehartAlgebra.interiorProd`. -/
theorem lieDeriv_interiorProd_sub (conn : Connection R A L M) (n : ℕ) (x y : L)
    (ω : L [⋀^Fin (n + 1)]→ₗ[A] M) :
    conn.lieDeriv n x (interiorProd y ω) - interiorProd y (conn.lieDeriv (n + 1) x ω) =
      interiorProd ⁅x, y⁆ ω := by
  rw [interiorProd_def, interiorProd_def, interiorProd_def, curryLeft_lieDeriv, sub_sub_cancel]

/-- Left `A`-scaling formula `(L^∇_{a • x} ω) v = a • (L^∇_x ω) v + ∑ i, ⁅v i, a⁆ • ω (update v
i x)`. -/
theorem lieDeriv_smul_left (conn : Connection R A L M) (n : ℕ) (a : A) (x : L)
    (ω : L [⋀^Fin n]→ₗ[A] M) (v : Fin n → L) :
    conn.lieDeriv n (a • x) ω v =
      a • conn.lieDeriv n x ω v + ∑ i : Fin n, ⁅v i, a⁆ • ω (Function.update v i x) := by
  simp only [lieDeriv_apply, conn.map_smul_left, LieRinehartRing.smul_lie_left,
    ω.map_update_sub, ω.map_update_smul, Finset.sum_sub_distrib, smul_sub, Finset.smul_sum]; abel

/-- Right `A`-Leibniz rule for the covariant Lie derivative on `a • ω`. -/
theorem lieDeriv_smul_right (conn : Connection R A L M) (n : ℕ) (x : L) (a : A)
    (ω : L [⋀^Fin n]→ₗ[A] M) :
    conn.lieDeriv n x (a • ω) = ⁅x, a⁆ • ω + a • conn.lieDeriv n x ω := by
  ext v; simp only [lieDeriv_apply, _root_.smul_apply, _root_.add_apply, conn.leibniz,
    Finset.smul_sum, smul_sub]; abel

/-- Curvature commutator identity `((L^∇_x ∘ L^∇_y - L^∇_y ∘ L^∇_x - L^∇_{⁅x, y⁆}) ω) v =
R_∇(x, y) (ω v)`. -/
theorem lieDeriv_commutator_apply (conn : Connection R A L M) (n : ℕ) (x y : L)
    (ω : L [⋀^Fin n]→ₗ[A] M) (v : Fin n → L) :
    (conn.lieDeriv n x (conn.lieDeriv n y ω) - conn.lieDeriv n y (conn.lieDeriv n x ω) -
        conn.lieDeriv n ⁅x, y⁆ ω) v = conn.curvatureEnd x y (ω v) := by
  set X := LieModule.toEnd R L L x; set Y := LieModule.toEnd R L L y
  set ρ := fun z : L ↦ LinearMap.compAlternatingMapₗ (ι := Fin n) (M := L) R (conn z)
  set η := ω.restrictScalars R
  have hcomm (z : L) (f : L →ₗ[R] L) (ζ : L [⋀^Fin n]→ₗ[R] M) :
      ρ z (f.alternatingDerivation ζ) = f.alternatingDerivation (ρ z ζ) :=
    (f.alternatingDerivation_compAlternatingMap (conn z) ζ).symm
  have hXY : LieModule.toEnd R L L ⁅x, y⁆ = X ∘ₗ Y - Y ∘ₗ X := by ext z; simp [X, Y]
  have hder := sub_eq_iff_eq_add.mp (X.alternatingDerivation_alternatingDerivation_sub Y η)
  have heq :
      (conn.lieDeriv n x (conn.lieDeriv n y ω) - conn.lieDeriv n y (conn.lieDeriv n x ω) -
          conn.lieDeriv n ⁅x, y⁆ ω).restrictScalars R =
        ρ x (ρ y η) - ρ y (ρ x η) - ρ ⁅x, y⁆ η := by
    simp only [AlternatingMap.restrictScalars_sub, restrictScalars_lieDeriv_eq]
    change ρ x (ρ y η - Y.alternatingDerivation η) -
          X.alternatingDerivation (ρ y η - Y.alternatingDerivation η) -
        (ρ y (ρ x η - X.alternatingDerivation η) -
          Y.alternatingDerivation (ρ x η - X.alternatingDerivation η)) -
        (ρ ⁅x, y⁆ η - (LieModule.toEnd R L L ⁅x, y⁆).alternatingDerivation η) = _
    simp only [_root_.map_sub, hXY, LinearMap.alternatingDerivation_sub, LinearMap.sub_apply]
    rw [hcomm, hcomm, hder]; abel
  simpa [ρ, η, conn.curvatureEnd_apply] using congr($heq v)

/-- When `conn` is flat, `L^∇_{⁅x, y⁆} ω = L^∇_x (L^∇_y ω) - L^∇_y (L^∇_x ω)`. -/
theorem IsFlat.lieDeriv_lie {conn : Connection R A L M} (hflat : conn.IsFlat) (n : ℕ) (x y : L)
    (ω : L [⋀^Fin n]→ₗ[A] M) :
    conn.lieDeriv n ⁅x, y⁆ ω =
      conn.lieDeriv n x (conn.lieDeriv n y ω) - conn.lieDeriv n y (conn.lieDeriv n x ω) := by
  ext v; have h := conn.lieDeriv_commutator_apply n x y ω v
  rw [hflat x y, LinearMap.zero_apply] at h
  simp only [_root_.sub_apply] at h ⊢; exact (sub_eq_zero.mp h).symm
end LieDeriv

/-! ### Palais's covariant exterior derivative, Cartan's magic formula, and Chevalley formula -/

section ExtDeriv
variable {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
omit [CommRing R] [Algebra R A] [LieAlgebra R L] [LieRingModule L A] [LieRinehartRing A L]
  [LieRinehartAlgebra R A L] [Module R M] [IsScalarTower R A M] in
private theorem neg_one_pow_smul_curryLeft_removeNth {n : ℕ}
    (ω : L [⋀^Fin (n + 1)]→ₗ[A] M) (x : L) (w : Fin (n + 1) → L) (i : Fin (n + 1)) :
    (-1 : ℤ) ^ (i : ℕ) • (ω.curryLeft x) (i.removeNth w) = ω (Function.update w i x) := by
  rw [AlternatingMap.curryLeft_apply_apply,
    ← ω.neg_one_pow_smul_map_insertNth i x (i.removeNth w),
    Fin.insertNth_removeNth, smul_smul, ← pow_add, Even.neg_one_pow ⟨i, rfl⟩, one_smul]

private structure ExtDerivPack (conn : Connection R A L M) (n : ℕ) where
  hom : (L [⋀^Fin n]→ₗ[A] M) →ₗ[R] L [⋀^Fin (n + 1)]→ₗ[A] M
  diag_cartan : ∀ (ω : L [⋀^Fin (n + 1)]→ₗ[A] M) (x : L),
    (hom (ω.curryLeft x)).curryLeft x = conn.lieDeriv n x (ω.curryLeft x)
  leibniz_smul : ∀ (a : A) (ω : L [⋀^Fin n]→ₗ[A] M) (u : Fin (n + 1) → L),
    hom (a • ω) u = a • hom ω u +
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (⁅u i, a⁆ • ω (i.removeNth u))

private def extDerivZeroPack (conn : Connection R A L M) : ExtDerivPack conn 0 where
  hom :=
    { toFun := fun ω ↦ AlternatingMap.ofSubsingleton A L M (0 : Fin 1)
        (conn.toALinearMap.flip (ω ![]))
      map_add' := fun ω₁ ω₂ ↦ by
        ext v; change conn (v 0) ((ω₁ + ω₂) ![]) = conn (v 0) (ω₁ ![]) + conn (v 0) (ω₂ ![]); simp
      map_smul' := fun r ω ↦ by
        ext v; change conn (v 0) ((r • ω) ![]) = r • conn (v 0) (ω ![]); simp }
  diag_cartan ω x := by
    ext w; rw [AlternatingMap.curryLeft_apply_apply, conn.lieDeriv_zero_apply]; rfl
  leibniz_smul a ω u := by
    rw [Fin.sum_univ_one]
    change conn (u 0) ((a • ω) ![]) = a • conn (u 0) (ω ![]) + _
    simp only [_root_.smul_apply, conn.leibniz, Fin.val_zero, pow_zero, one_smul,
      Subsingleton.elim (Fin.removeNth 0 u) ![]]; abel

private def extDerivSuccFamily (conn : Connection R A L M) (n : ℕ) (P : ExtDerivPack conn n)
    (ω : L [⋀^Fin (n + 1)]→ₗ[A] M) : L →ₗ[A] L [⋀^Fin (n + 1)]→ₗ[A] M where
  toFun x := conn.lieDeriv (n + 1) x ω - P.hom (ω.curryLeft x)
  map_add' _ _ := by
    ext w; simp only [_root_.map_add, LinearMap.add_apply, _root_.sub_apply, _root_.add_apply]; abel
  map_smul' a x := by
    ext w; simp only [_root_.sub_apply, _root_.smul_apply, RingHom.id_apply,
      conn.lieDeriv_smul_left,
      LinearMap.map_smul, P.leibniz_smul, smul_sub]
    have hsum :
        ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (⁅w i, a⁆ • (ω.curryLeft x) (i.removeNth w)) =
          ∑ i : Fin (n + 1), ⁅w i, a⁆ • ω (Function.update w i x) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [smul_comm ((-1 : ℤ) ^ (i : ℕ)) ⁅w i, a⁆, neg_one_pow_smul_curryLeft_removeNth]
    rw [hsum]; abel

private theorem extDerivSuccFamily_same (conn : Connection R A L M) (n : ℕ)
    (P : ExtDerivPack conn n) (ω : L [⋀^Fin (n + 1)]→ₗ[A] M) (x : L) :
    (extDerivSuccFamily conn n P ω x).curryLeft x = 0 := by
  have hsub (a b : L [⋀^Fin (n + 1)]→ₗ[A] M) :
      (a - b).curryLeft x = a.curryLeft x - b.curryLeft x :=
    congr($(_root_.map_sub AlternatingMap.curryLeftLinearMap a b) x)
  change (conn.lieDeriv (n + 1) x ω - P.hom (ω.curryLeft x)).curryLeft x = 0
  rw [hsub, conn.curryLeft_lieDeriv, P.diag_cartan, lie_self, _root_.map_zero, sub_zero, sub_self]

private def extDerivSuccHom (conn : Connection R A L M) (n : ℕ) (P : ExtDerivPack conn n) :
    (L [⋀^Fin (n + 1)]→ₗ[A] M) →ₗ[R] L [⋀^Fin (n + 2)]→ₗ[A] M where
  toFun ω := AlternatingMap.uncurryLeft (extDerivSuccFamily conn n P ω)
    (extDerivSuccFamily_same conn n P ω)
  map_add' ω₁ ω₂ := by
    ext v; have hcurry : (ω₁ + ω₂).curryLeft (v 0) = ω₁.curryLeft (v 0) + ω₂.curryLeft (v 0) := rfl
    simp only [AlternatingMap.uncurryLeft_apply, _root_.add_apply, extDerivSuccFamily,
      LinearMap.coe_mk, AddHom.coe_mk, _root_.map_add, hcurry, _root_.sub_apply]; abel
  map_smul' r ω := by
    ext v; have hcurry : (r • ω).curryLeft (v 0) = r • ω.curryLeft (v 0) := rfl
    simp only [AlternatingMap.uncurryLeft_apply, _root_.smul_apply, RingHom.id_apply,
      extDerivSuccFamily, LinearMap.coe_mk, AddHom.coe_mk, _root_.map_smul, hcurry,
      _root_.sub_apply, smul_sub]

private theorem curryLeft_extDerivSuccHom (conn : Connection R A L M) (n : ℕ)
    (P : ExtDerivPack conn n) (ω : L [⋀^Fin (n + 1)]→ₗ[A] M) (x : L) :
    (extDerivSuccHom conn n P ω).curryLeft x =
      conn.lieDeriv (n + 1) x ω - P.hom (ω.curryLeft x) := by
  change (AlternatingMap.uncurryLeft (extDerivSuccFamily conn n P ω) _).curryLeft x = _
  rw [AlternatingMap.curryLeft_uncurryLeft]; rfl

private def extDerivSuccPack (conn : Connection R A L M) (n : ℕ) (P : ExtDerivPack conn n) :
    ExtDerivPack conn (n + 1) where
  hom := extDerivSuccHom conn n P
  diag_cartan ω x := by
    rw [curryLeft_extDerivSuccHom, ω.curryLeft_same x, _root_.map_zero, sub_zero]
  leibniz_smul a ω u := by
    obtain ⟨x, w, rfl⟩ : ∃ x w, u = Matrix.vecCons x w :=
      ⟨u 0, Fin.tail u, (Fin.cons_self_tail u).symm⟩
    have hcurry : (a • ω).curryLeft x = a • ω.curryLeft x := rfl
    rw [← AlternatingMap.curryLeft_apply_apply, curryLeft_extDerivSuccHom,
      ← AlternatingMap.curryLeft_apply_apply, curryLeft_extDerivSuccHom]
    simp only [_root_.sub_apply, conn.lieDeriv_smul_right, hcurry, P.leibniz_smul,
      _root_.add_apply, _root_.smul_apply, smul_sub]
    conv_rhs => rw [Fin.sum_univ_succ]
    have htail :
        ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i.succ : ℕ) •
            (⁅Matrix.vecCons x w i.succ, a⁆ • ω (i.succ.removeNth (Matrix.vecCons x w))) =
          -∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
            (⁅w i, a⁆ • (ω.curryLeft x) (i.removeNth w)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.vecCons, Fin.removeNth_succ_cons, pow_succ]
    have htail0 : Fin.removeNth 0 (Matrix.vecCons x w) = w := rfl
    rw [htail]; simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, htail0]; abel

private def extDerivPack (conn : Connection R A L M) : ∀ n : ℕ, ExtDerivPack conn n
  | 0 => extDerivZeroPack conn
  | n + 1 => extDerivSuccPack conn n (extDerivPack conn n)

/-- Palais's covariant exterior derivative `conn.extDeriv n`, determined recursively by
`(d^∇_0 ω)(x) = conn x (ω ![])` and `ι_x (d^∇_{n + 1} ω) = L^∇_x ω - d^∇_n (ι_x ω)`. -/
def extDeriv (conn : Connection R A L M) (n : ℕ) :
    (L [⋀^Fin n]→ₗ[A] M) →ₗ[R] L [⋀^Fin (n + 1)]→ₗ[A] M := (extDerivPack conn n).hom

/-- Cartan's formula in degree `0`: `(conn.extDeriv 0 ω).curryLeft x = conn.lieDeriv 0 x ω`. -/
@[simp, grind =] theorem curryLeft_extDeriv_zero (conn : Connection R A L M)
    (ω : L [⋀^Fin 0]→ₗ[A] M) (x : L) : (conn.extDeriv 0 ω).curryLeft x = conn.lieDeriv 0 x ω := by
  ext w; rw [AlternatingMap.curryLeft_apply_apply, conn.lieDeriv_zero_apply]; rfl

/-- Cartan's recursive formula in positive degree:
`(conn.extDeriv (n + 1) ω).curryLeft x =
conn.lieDeriv (n + 1) x ω - conn.extDeriv n (ω.curryLeft x)`. -/
@[simp, grind =] theorem curryLeft_extDeriv_succ (conn : Connection R A L M) (n : ℕ)
    (ω : L [⋀^Fin (n + 1)]→ₗ[A] M) (x : L) :
    (conn.extDeriv (n + 1) ω).curryLeft x =
      conn.lieDeriv (n + 1) x ω - conn.extDeriv n (ω.curryLeft x) :=
  curryLeft_extDerivSuccHom conn n (extDerivPack conn n) ω x

/-- Cartan's magic formula in degree `0` written with `interiorProd`: `ι_x (d^∇_0 ω) = L^∇_x ω`. -/
theorem interiorProd_extDeriv_zero (conn : Connection R A L M) (x : L)
    (ω : L [⋀^Fin 0]→ₗ[A] M) : interiorProd x (conn.extDeriv 0 ω) = conn.lieDeriv 0 x ω :=
  conn.curryLeft_extDeriv_zero ω x

/-- **Cartan's magic formula**: `ι_x (d^∇_{n + 1} ω) + d^∇_n (ι_x ω) = L^∇_x ω`. -/
theorem interiorProd_add_extDeriv_interiorProd (conn : Connection R A L M) (n : ℕ) (x : L)
    (ω : L [⋀^Fin (n + 1)]→ₗ[A] M) :
    interiorProd x (conn.extDeriv (n + 1) ω) + conn.extDeriv n (interiorProd x ω) =
      conn.lieDeriv (n + 1) x ω := by
  rw [interiorProd_def, interiorProd_def, curryLeft_extDeriv_succ, sub_add_cancel]

/-- Evaluating `conn.extDeriv 0 ω` on `v : Fin 1 → L` gives `conn (v 0) (ω ![])`. -/
@[simp, grind =] theorem extDeriv_zero_apply (conn : Connection R A L M)
    (ω : L [⋀^Fin 0]→ₗ[A] M) (v : Fin 1 → L) : conn.extDeriv 0 ω v = conn (v 0) (ω ![]) := (rfl)

/-- `A`-Leibniz rule for `conn.extDeriv n`:
`d^∇_n(a • ω)(v) = a • d^∇_n ω(v) + ∑ i, (-1)^i • (⁅v i, a⁆ • ω(i.removeNth v))`. -/
theorem extDeriv_smul (conn : Connection R A L M) (n : ℕ) (a : A) (ω : L [⋀^Fin n]→ₗ[A] M)
    (v : Fin (n + 1) → L) :
    conn.extDeriv n (a • ω) v = a • conn.extDeriv n ω v +
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (⁅v i, a⁆ • ω (i.removeNth v)) :=
  (extDerivPack conn n).leibniz_smul a ω v

omit [Algebra R A] [LieRinehartRing A L] [LieRinehartAlgebra R A L] [IsScalarTower R A M] in
private theorem sum_conn_vecCons (conn : Connection R A L M) {n : ℕ}
    (ω : L [⋀^Fin (n + 1)]→ₗ[A] M) (x : L) (w : Fin (n + 1) → L) :
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        conn (Matrix.vecCons x w i) (ω (i.removeNth (Matrix.vecCons x w))) =
      conn x (ω w) -
        ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • conn (w i) (ω.curryLeft x (i.removeNth w)) := by
  rw [Fin.sum_univ_succ]; simp [Matrix.vecCons, Fin.removeNth_succ_cons, pow_succ, sub_eq_add_neg]

omit [CommRing R] [Algebra R A] [LieAlgebra R L] [LieRingModule L A] [LieRinehartRing A L]
  [LieRinehartAlgebra R A L] [Module R M] [IsScalarTower R A M] in
private theorem sum_pair_vecCons_lra {n : ℕ} (ω : L [⋀^Fin (n + 2)]→ₗ[A] M) (x : L)
    (w : Fin (n + 2) → L) :
    ∑ i : Fin (n + 2), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
        ω (Matrix.vecCons ⁅Matrix.vecCons x w i.castSucc, Matrix.vecCons x w j.succ⁆
          (j.removeNth (i.castSucc.removeNth (Matrix.vecCons x w)))) =
      -∑ k : Fin (n + 2), ω (Function.update w k ⁅x, w k⁆) -
        ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          ω.curryLeft x (Matrix.vecCons ⁅w i.castSucc, w j.succ⁆
            (j.removeNth (i.castSucc.removeNth w))) := by
  have hzero :
      ∑ j ≥ (0 : Fin (n + 2)), (-1 : ℤ) ^ ((0 : Fin (n + 2)) + j + 1 : ℕ) •
          ω (Matrix.vecCons
            ⁅Matrix.vecCons x w (0 : Fin (n + 2)).castSucc, Matrix.vecCons x w j.succ⁆
            (j.removeNth ((0 : Fin (n + 2)).castSucc.removeNth (Matrix.vecCons x w)))) =
        -∑ k : Fin (n + 2), ω (Function.update w k ⁅x, w k⁆) := by
    simp only [← Fin.insertNth_removeNth, AlternatingMap.map_insertNth]
    simp [Matrix.vecCons, pow_succ, Finset.sum_neg_distrib]
  have hsign (a b : ℕ) : (-1 : ℤ) ^ (a + 1 + (b + 1) + 1) = (-1) ^ (a + b + 1) := by ring
  conv_lhs => rw [Fin.sum_univ_succ, hzero]
  rw [sub_eq_add_neg]; congr 1
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_Ici_succ, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hω (y : L) (r : Fin n → L) :
      ω (Fin.cons y (Fin.cons x r)) = -ω.curryLeft x (Fin.cons y r) := by
    simpa [AlternatingMap.curryLeft_apply_apply, Matrix.vecCons] using
      congr($(ω.curryLeft_curryLeft_eq_neg y x) r)
  simp only [← Fin.succ_castSucc, Matrix.vecCons, Fin.cons_succ, Fin.removeNth_succ_cons,
    Fin.val_succ, hsign, hω, smul_neg]

/-- **Chevalley–Eilenberg–Rinehart formula** for `conn.extDeriv (n + 1)` in all characteristics. -/
theorem extDeriv_succ_apply (conn : Connection R A L M) (n : ℕ)
    (ω : L [⋀^Fin (n + 1)]→ₗ[A] M) (v : Fin (n + 2) → L) :
    conn.extDeriv (n + 1) ω v =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • conn (v i) (ω (i.removeNth v)) +
        ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          ω (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))) := by
  induction n with
  | zero =>
    obtain ⟨x, y, rfl⟩ : ∃ x y, v = ![x, y] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
    rw [← AlternatingMap.curryLeft_apply_apply, curryLeft_extDeriv_succ, _root_.sub_apply,
      extDeriv_zero_apply, lieDeriv_apply]
    have h₁ : Function.update ![y] 0 ⁅x, y⁆ = ![⁅x, y⁆] := by ext i; fin_cases i; rfl
    have h₂ : Fin.removeNth 1 ![x, y] = ![x] := by ext i; fin_cases i; rfl
    simp [Fin.sum_univ_succ, Subsingleton.elim (Fin.removeNth 0 ![y]) ![], h₁, h₂]; abel
  | succ n ih =>
    obtain ⟨x, w, rfl⟩ : ∃ x w, v = Matrix.vecCons x w :=
      ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    rw [← AlternatingMap.curryLeft_apply_apply, curryLeft_extDeriv_succ, _root_.sub_apply,
      lieDeriv_apply, sum_conn_vecCons, ih, sum_pair_vecCons_lra]; abel

/-- Degree-`1` exterior derivative `(d^∇_1 α) ![x, y] = conn x (α ![y]) - conn y (α ![x]) - α
![⁅x, y⁆]`. -/
@[simp, grind =] theorem extDeriv_one_apply (conn : Connection R A L M) (α : L [⋀^Fin 1]→ₗ[A] M)
    (x y : L) : conn.extDeriv 1 α ![x, y] = conn x (α ![y]) - conn y (α ![x]) - α ![⁅x, y⁆] := by
  rw [← AlternatingMap.curryLeft_apply_apply, curryLeft_extDeriv_succ, _root_.sub_apply,
    extDeriv_zero_apply, lieDeriv_apply, Fin.sum_univ_one]
  have h₁ : Function.update ![y] 0 ⁅x, y⁆ = ![⁅x, y⁆] := by ext i; fin_cases i; rfl
  simp only [Matrix.cons_val_zero, h₁, AlternatingMap.curryLeft_apply_apply]; abel

/-- Explicit degree-`2` exterior derivative formula for `conn.extDeriv 2 η` on `![x, y, z]`. -/
@[simp, grind =] theorem extDeriv_two_apply (conn : Connection R A L M) (η : L [⋀^Fin 2]→ₗ[A] M)
    (x y z : L) :
    conn.extDeriv 2 η ![x, y, z] =
      conn x (η ![y, z]) - conn y (η ![x, z]) + conn z (η ![x, y]) -
        η ![⁅x, y⁆, z] + η ![⁅x, z⁆, y] - η ![⁅y, z⁆, x] := by
  rw [← AlternatingMap.curryLeft_apply_apply, curryLeft_extDeriv_succ, _root_.sub_apply,
    extDeriv_one_apply, lieDeriv_apply, Fin.sum_univ_two]
  have hup0 : Function.update ![y, z] 0 ⁅x, y⁆ = ![⁅x, y⁆, z] := by ext i; fin_cases i <;> rfl
  have hup1 : Function.update ![y, z] 1 ⁅x, z⁆ = ![y, ⁅x, z⁆] := by ext i; fin_cases i <;> rfl
  have hswap (u w : L) : η ![u, w] = -η ![w, u] := by
    have hcomp : (![w, u] ∘ Equiv.swap (0 : Fin 2) 1) = ![u, w] := by ext i; fin_cases i <;> rfl
    simpa [hcomp] using η.map_swap ![w, u] (by decide : (0 : Fin 2) ≠ 1)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, AlternatingMap.curryLeft_apply_apply,
    hup0, hup1, hswap y ⁅x, z⁆, hswap x ⁅y, z⁆]; abel

/-! ### Curvature obstruction, differential Bianchi identity, and flat square-zero complex -/

/-- Curvature obstruction `(conn.extDeriv 1 (conn.extDeriv 0 ω)) ![x, y] = conn.curvatureEnd x
y (ω ![])`. -/
@[grind =] theorem extDeriv_one_extDeriv_zero_apply (conn : Connection R A L M)
    (ω : L [⋀^Fin 0]→ₗ[A] M) (x y : L) :
    conn.extDeriv 1 (conn.extDeriv 0 ω) ![x, y] = conn.curvatureEnd x y (ω ![]) := by
  rw [extDeriv_one_apply, extDeriv_zero_apply, extDeriv_zero_apply, extDeriv_zero_apply]
  simp [curvatureEnd_apply]

/-- An `(A, L)`-connection `conn` is flat if and only if `d^∇_1 ∘ d^∇_0 = 0`. -/
theorem isFlat_iff_extDeriv_comp_zero (conn : Connection R A L M) :
    conn.IsFlat ↔ (conn.extDeriv 1).comp (conn.extDeriv 0) = 0 := by
  rw [conn.isFlat_iff]
  refine ⟨fun h ↦ LinearMap.ext fun ω ↦ AlternatingMap.ext fun v ↦ ?_,
    fun h x y ↦ LinearMap.ext fun m ↦ ?_⟩
  · have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [LinearMap.comp_apply, hv, extDeriv_one_extDeriv_zero_apply, h, LinearMap.zero_apply]; rfl
  · let ω : L [⋀^Fin 0]→ₗ[A] M := AlternatingMap.constOfIsEmpty A L (Fin 0) m
    have hω : ((conn.extDeriv 1).comp (conn.extDeriv 0)) ω ![x, y] = 0 := by rw [h]; rfl
    rwa [LinearMap.comp_apply, extDeriv_one_extDeriv_zero_apply] at hω

/-- **Differential Bianchi identity**: `conn.endConnection.extDeriv 2 conn.curvature = 0` for
every `(A, L)`-connection `conn`. -/
@[simp, grind =] theorem extDeriv_curvature (conn : Connection R A L M) :
    conn.endConnection.extDeriv 2 conn.curvature = 0 := by
  ext v m; have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  set x := v 0; set y := v 1; set z := v 2
  rw [hv, extDeriv_two_apply]; simp only [curvature_apply]
  have hlxz : conn.curvatureEnd ⁅x, z⁆ y = -conn.curvatureEnd ⁅z, x⁆ y := by
    rw [(lie_skew x z).symm, ← conn.curvatureBilinear_apply (-⁅z, x⁆) y, _root_.map_neg,
      LinearMap.neg_apply, curvatureBilinear_apply]
  rw [conn.curvatureEnd_skew z x, hlxz, (conn.endConnection y).map_neg]
  have hbianchi := congr($(conn.bianchi_identity x y z) m)
  simp only [_root_.zero_apply, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.neg_apply] at hbianchi ⊢
  calc
    _ = (conn.endConnection x (conn.curvatureEnd y z) m +
          conn.endConnection y (conn.curvatureEnd z x) m +
          conn.endConnection z (conn.curvatureEnd x y) m) -
        (conn.curvatureEnd ⁅x, y⁆ z m + conn.curvatureEnd ⁅y, z⁆ x m +
          conn.curvatureEnd ⁅z, x⁆ y m) := by abel
    _ = 0 := sub_eq_zero.mpr hbianchi

/-- When `conn` is flat, `conn.extDeriv` intertwines `conn.lieDeriv`. -/
theorem IsFlat.lieDeriv_extDeriv {conn : Connection R A L M} (hflat : conn.IsFlat)
    (n : ℕ) (x : L) (ω : L [⋀^Fin n]→ₗ[A] M) :
    conn.lieDeriv (n + 1) x (conn.extDeriv n ω) = conn.extDeriv n (conn.lieDeriv n x ω) := by
  induction n with
  | zero =>
    refine AlternatingMap.curryLeft_injective (LinearMap.ext fun y ↦ ?_)
    rw [curryLeft_lieDeriv, curryLeft_extDeriv_zero, curryLeft_extDeriv_zero,
      curryLeft_extDeriv_zero, hflat.lieDeriv_lie]; abel
  | succ n ih =>
    refine AlternatingMap.curryLeft_injective (LinearMap.ext fun y ↦ ?_)
    rw [curryLeft_lieDeriv, curryLeft_extDeriv_succ, curryLeft_extDeriv_succ,
      curryLeft_extDeriv_succ, _root_.map_sub, ih, curryLeft_lieDeriv, _root_.map_sub,
      hflat.lieDeriv_lie (n + 1) x y ω]; abel

/-- When `conn` is flat, `conn.extDeriv (n + 1) (conn.extDeriv n ω) = 0` in every degree. -/
theorem IsFlat.extDeriv_extDeriv {conn : Connection R A L M} (hflat : conn.IsFlat)
    (n : ℕ) (ω : L [⋀^Fin n]→ₗ[A] M) : conn.extDeriv (n + 1) (conn.extDeriv n ω) = 0 := by
  induction n with
  | zero =>
    refine AlternatingMap.curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    rw [curryLeft_extDeriv_succ, curryLeft_extDeriv_zero, hflat.lieDeriv_extDeriv,
      AlternatingMap.curryLeft_zero, LinearMap.zero_apply, sub_self]
  | succ n ih =>
    refine AlternatingMap.curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    rw [curryLeft_extDeriv_succ, curryLeft_extDeriv_succ, hflat.lieDeriv_extDeriv, _root_.map_sub,
      ih, sub_zero, AlternatingMap.curryLeft_zero, LinearMap.zero_apply, sub_self]

/-- Composite form `(conn.extDeriv (n + 1)).comp (conn.extDeriv n) = 0` for flat `conn`. -/
theorem IsFlat.extDeriv_comp_extDeriv {conn : Connection R A L M} (hflat : conn.IsFlat) (n : ℕ) :
    (conn.extDeriv (n + 1)).comp (conn.extDeriv n) = 0 := LinearMap.ext (hflat.extDeriv_extDeriv n)
end ExtDeriv
end Connection

/-! ### Rinehart cochain complex, cohomology, invariants, and Chevalley–Eilenberg comparison -/

section DeRhamCohomology
section Invariants
variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
/-- The `R`-submodule `M^L = {m : M | ∀ x : L, ⁅x, m⁆ = 0}` of `L`-invariant elements of `M`. -/
def invariantsSubmodule : Submodule R M :=
  (LieModule.maxTrivSubmodule R L M).toSubmodule

/-- Underlying set of `LieRinehartAlgebra.invariantsSubmodule`. -/
theorem invariantsSubmodule_def :
    (invariantsSubmodule R L M : Set M) = {m : M | ∀ x : L, ⁅x, m⁆ = 0} := (rfl)

@[simp, grind =] theorem mem_invariantsSubmodule_iff {m : M} :
    m ∈ invariantsSubmodule R L M ↔ ∀ x : L, ⁅x, m⁆ = 0 := Iff.rfl
end Invariants
/-- The `R`-subalgebra `A^L = {a : A | ∀ x : L, ⁅x, a⁆ = 0}` of anchor-constant elements of `A`. -/
def constantsSubalgebra (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] : Subalgebra R A where
  carrier := {a : A | ∀ x : L, ⁅x, a⁆ = 0}
  mul_mem' ha hb x := by
    rw [LieRinehartRing.leibniz_mul_right, ha x, hb x, smul_zero, zero_mul, add_zero]
  one_mem' x := LieRinehartRing.lie_one_right x
  add_mem' ha hb x := by rw [lie_add, ha x, hb x, add_zero]
  zero_mem' x := lie_zero x
  algebraMap_mem' r x := by
    rw [Algebra.algebraMap_eq_smul_one, lie_smul, LieRinehartRing.lie_one_right, smul_zero]

/-- Underlying set of `LieRinehartAlgebra.constantsSubalgebra`. -/
theorem constantsSubalgebra_def (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] :
    (constantsSubalgebra R A L : Set A) = {a : A | ∀ x : L, ⁅x, a⁆ = 0} := (rfl)

@[simp, grind =] theorem mem_constantsSubalgebra_iff {R A L : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
    [LieRinehartRing A L] [LieRinehartAlgebra R A L] {a : A} :
    a ∈ constantsSubalgebra R A L ↔ ∀ x : L, ⁅x, a⁆ = 0 := Iff.rfl
section ModuleComplex
variable (R A L M : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [LieRingModule L M] [LieModule R L M] [LieRinehartModule A L M]
/-- Rinehart–de Rham differential `d_{\mathrm{LR}, n}` on `L [⋀^Fin n]→ₗ[A] M`. -/
def deRhamDeriv (n : ℕ) : (L [⋀^Fin n]→ₗ[A] M) →ₗ[R] L [⋀^Fin (n + 1)]→ₗ[A] M :=
  (Connection.ofLieRinehartModule (R := R) (A := A) (L := L) (M := M)).extDeriv n

/-- `deRhamDeriv` is `Connection.extDeriv` of `Connection.ofLieRinehartModule`. -/
theorem deRhamDeriv_def (n : ℕ) :
    deRhamDeriv R A L M n =
      (Connection.ofLieRinehartModule (R := R) (A := A) (L := L) (M := M)).extDeriv n := (rfl)

@[simp, grind =] theorem deRhamDeriv_zero_apply (ω : L [⋀^Fin 0]→ₗ[A] M) (v : Fin 1 → L) :
    deRhamDeriv R A L M 0 ω v = ⁅v 0, ω ![]⁆ := by
  rw [deRhamDeriv_def, Connection.extDeriv_zero_apply, Connection.ofLieRinehartModule_apply]

@[simp, grind =] theorem deRhamDeriv_one_apply (α : L [⋀^Fin 1]→ₗ[A] M) (x y : L) :
    deRhamDeriv R A L M 1 α ![x, y] = ⁅x, α ![y]⁆ - ⁅y, α ![x]⁆ - α ![⁅x, y⁆] :=
  (Connection.ofLieRinehartModule (R := R) (A := A) (L := L) (M := M)).extDeriv_one_apply α x y

/-- Chevalley–Eilenberg–Rinehart alternating-sum formula for `deRhamDeriv R A L M (n + 1)`. -/
theorem deRhamDeriv_succ_apply (n : ℕ) (ω : L [⋀^Fin (n + 1)]→ₗ[A] M) (v : Fin (n + 2) → L) :
    deRhamDeriv R A L M (n + 1) ω v =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ⁅v i, ω (i.removeNth v)⁆ +
        ∑ i : Fin (n + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          ω (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))) :=
  (Connection.ofLieRinehartModule (R := R) (A := A) (L := L) (M := M)).extDeriv_succ_apply n ω v

/-- The Rinehart–de Rham differential squares to zero in every degree. -/
@[simp, grind =] theorem deRhamDeriv_deRhamDeriv (n : ℕ) (ω : L [⋀^Fin n]→ₗ[A] M) :
    deRhamDeriv R A L M (n + 1) (deRhamDeriv R A L M n ω) = 0 :=
  (Connection.isFlat_ofLieRinehartModule (R := R) (A := A) (L := L) (M := M)).extDeriv_extDeriv n ω

/-- Linear-map composition form of `deRhamDeriv_deRhamDeriv`. -/
theorem deRhamDeriv_comp_deRhamDeriv (n : ℕ) :
    (deRhamDeriv R A L M (n + 1)).comp (deRhamDeriv R A L M n) = 0 :=
  LinearMap.ext (deRhamDeriv_deRhamDeriv R A L M n)

/-- `R`-linear equivalence `ker (deRhamDeriv R A L M 0) ≃ₗ[R] invariantsSubmodule R L M`. -/
def kerDeRhamDerivZeroEquiv :
    LinearMap.ker (deRhamDeriv R A L M 0) ≃ₗ[R] invariantsSubmodule R L M where
  toFun ω := ⟨ω.val ![], fun x ↦ by
    have hx := congr($(LinearMap.mem_ker.mp ω.property) ![x])
    rwa [deRhamDeriv_zero_apply, _root_.zero_apply] at hx⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := ⟨AlternatingMap.constOfIsEmpty A L (Fin 0) m.val, LinearMap.mem_ker.mpr <| by
    ext v; rw [deRhamDeriv_zero_apply, _root_.zero_apply]; exact m.property (v 0)⟩
  left_inv ω := Subtype.ext <| AlternatingMap.ext fun u ↦ congrArg ω.val (Subsingleton.elim ![] u)
  right_inv _ := rfl

@[simp, grind =] theorem kerDeRhamDerivZeroEquiv_apply
    (ω : LinearMap.ker (deRhamDeriv R A L M 0)) :
    (kerDeRhamDerivZeroEquiv R A L M ω : M) = ω.val ![] := (rfl)

@[simp, grind =] theorem kerDeRhamDerivZeroEquiv_symm_apply
    (m : invariantsSubmodule R L M) (u : Fin 0 → L) :
    ((kerDeRhamDerivZeroEquiv R A L M).symm m : L [⋀^Fin 0]→ₗ[A] M) u = m.val := (rfl)

/-- The `ℕ`-indexed Rinehart–de Rham cochain complex of `(R, A, L)` with coefficients in `M`. -/
@[expose] noncomputable def cochainComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (L [⋀^Fin n]→ₗ[A] M))
    (fun n ↦ ModuleCat.ofHom (deRhamDeriv R A L M n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, deRhamDeriv_comp_deRhamDeriv, ModuleCat.ofHom_zero]

@[simp, grind =] theorem cochainComplex_X (n : ℕ) :
    (cochainComplex R A L M).X n = ModuleCat.of R (L [⋀^Fin n]→ₗ[A] M) := (rfl)

@[simp, grind =] theorem cochainComplex_d_succ (n : ℕ) :
    (cochainComplex R A L M).d n (n + 1) = ModuleCat.ofHom (deRhamDeriv R A L M n) := by
  simp [cochainComplex]

/-- Lie–Rinehart cohomology `H^n_{\mathrm{LR}}(A, L; M) := (cochainComplex R A L M).homology n`. -/
@[expose] noncomputable def cohomology (n : ℕ) : ModuleCat R := (cochainComplex R A L M).homology n

/-- Definitional identification of `cohomology` as `(cochainComplex R A L M).homology`. -/
theorem cohomology_def (n : ℕ) : cohomology R A L M n = (cochainComplex R A L M).homology n := (rfl)

private theorem restrictScalars_lieDeriv_ofLieRinehartModule (n : ℕ) (x : L)
    (ω : L [⋀^Fin n]→ₗ[A] M) :
    ((Connection.ofLieRinehartModule (R := R) (A := A) (L := L) (M := M)).lieDeriv n x
        ω).restrictScalars R = ⁅x, ω.restrictScalars R⁆ := by ext v; simp

/-- `AlternatingMap.restrictScalars R` intertwines `deRhamDeriv` with
`TauCeti.LieModule.Cohomology.d`. -/
theorem restrictScalars_deRhamDeriv (n : ℕ) (ω : L [⋀^Fin n]→ₗ[A] M) :
    (deRhamDeriv R A L M n ω).restrictScalars R =
      TauCeti.LieModule.Cohomology.d R L M n (ω.restrictScalars R) := by
  induction n with
  | zero =>
    refine AlternatingMap.curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    rw [AlternatingMap.curryLeft_restrictScalars, deRhamDeriv_def,
      Connection.curryLeft_extDeriv_zero, TauCeti.LieModule.Cohomology.curryLeft_d_zero,
      restrictScalars_lieDeriv_ofLieRinehartModule]
  | succ n ih =>
    refine AlternatingMap.curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    rw [AlternatingMap.curryLeft_restrictScalars, deRhamDeriv_def,
      Connection.curryLeft_extDeriv_succ, AlternatingMap.restrictScalars_sub,
      TauCeti.LieModule.Cohomology.curryLeft_d_succ,
      restrictScalars_lieDeriv_ofLieRinehartModule, AlternatingMap.curryLeft_restrictScalars,
      ← deRhamDeriv_def, ih]

/-- Degreewise-injective cochain map `cochainComplex R A L M ⟶
TauCeti.LieModule.Cohomology.cochainComplex R L M`. -/
noncomputable def toChevalleyEilenberg :
    cochainComplex R A L M ⟶ TauCeti.LieModule.Cohomology.cochainComplex R L M :=
  CochainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom (AlternatingMap.restrictScalarsₗ (ι := Fin n) R R))
    fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun (ω : L [⋀^Fin n]→ₗ[A] M) ↦
      let hd₁ := congrArg ModuleCat.Hom.hom (cochainComplex_d_succ R A L M n)
      let hd₂ := congrArg ModuleCat.Hom.hom
        (TauCeti.LieModule.Cohomology.cochainComplex_d_succ R L M n)
      (AlternatingMap.restrictScalarsₗ_apply R R
        (((cochainComplex R A L M).d n (n + 1)).hom ω)).trans <|
        (congrArg (AlternatingMap.restrictScalars R) (DFunLike.congr_fun hd₁ ω)).trans <|
          (restrictScalars_deRhamDeriv R A L M n ω).trans <|
            (DFunLike.congr_fun hd₂ (ω.restrictScalars R)).symm.trans <|
              congrArg ((TauCeti.LieModule.Cohomology.cochainComplex R L M).d n (n + 1)).hom
                (AlternatingMap.restrictScalarsₗ_apply R R ω).symm

@[simp, grind =] theorem toChevalleyEilenberg_f (n : ℕ) :
    (toChevalleyEilenberg R A L M).f n =
      ModuleCat.ofHom (AlternatingMap.restrictScalarsₗ R R) := (rfl)

/-- Each degree-`n` component of `toChevalleyEilenberg` is injective. -/
theorem toChevalleyEilenberg_f_injective (n : ℕ) :
    Function.Injective ⇑((toChevalleyEilenberg R A L M).f n).hom :=
  fun (ω₁ ω₂ : L [⋀^Fin n]→ₗ[A] M) h ↦
    AlternatingMap.restrictScalars_injective R <|
      (AlternatingMap.restrictScalarsₗ_apply R R ω₁).symm.trans <|
        h.trans (AlternatingMap.restrictScalarsₗ_apply R R ω₂)

/-- Each degree-`n` component of `toChevalleyEilenberg` is a monomorphism in `ModuleCat R`. -/
instance instMonoToChevalleyEilenbergF (n : ℕ) :
    CategoryTheory.Mono ((toChevalleyEilenberg R A L M).f n) :=
  (ModuleCat.mono_iff_injective _).mpr (toChevalleyEilenberg_f_injective R A L M n)

/-- Cohomology comparison map `H^n_{\mathrm{LR}}(A, L; M) ⟶ H^n_{\mathrm{Lie}}(L; M)`. -/
noncomputable def cohomologyToLieCohomology (n : ℕ) :
    cohomology R A L M n ⟶ TauCeti.LieModule.Cohomology.cohomology R L M n :=
  HomologicalComplex.homologyMap (toChevalleyEilenberg R A L M) n

/-- `cohomologyToLieCohomology` is `HomologicalComplex.homologyMap` of `toChevalleyEilenberg`. -/
theorem cohomologyToLieCohomology_def (n : ℕ) :
    cohomologyToLieCohomology R A L M n =
      HomologicalComplex.homologyMap (toChevalleyEilenberg R A L M) n := (rfl)
end ModuleComplex
end DeRhamCohomology

/-! ### Contravariant pullback, Kähler differential comparison, and `[Nontrivial R]` witnesses -/

section PullbackAndKaehler
section BasePreservingPullback
variable {R A L₁ L₂ L₃ M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L₁] [LieAlgebra R L₁] [Module A L₁] [LieRingModule L₁ A]
  [LieRing L₂] [LieAlgebra R L₂] [Module A L₂] [LieRingModule L₂ A]
  [LieRing L₃] [LieAlgebra R L₃] [Module A L₃] [LieRingModule L₃ A]
  [AddCommGroup M] [Module A M]
/-- Contravariant `A`-linear pullback along `f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂`. -/
def pullback {n : ℕ} (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) :
    (L₂ [⋀^Fin n]→ₗ[A] M) →ₗ[A] L₁ [⋀^Fin n]→ₗ[A] M where
  toFun ω := ω.compLinearMap f.toBaseLinearMap
  map_add' _ _ := AlternatingMap.add_compLinearMap _ _ _
  map_smul' _ _ := rfl

/-- `pullback f ω` is precomposition of `ω` with `f.toBaseLinearMap`. -/
theorem pullback_def {n : ℕ} (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (ω : L₂ [⋀^Fin n]→ₗ[A] M) :
    pullback f ω = ω.compLinearMap f.toBaseLinearMap := (rfl)

@[simp, grind =] theorem pullback_apply {n : ℕ} (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂)
    (ω : L₂ [⋀^Fin n]→ₗ[A] M) (v : Fin n → L₁) : pullback f ω v = ω (f ∘ v) := (rfl)

@[simp, grind =] theorem pullback_id {n : ℕ} (ω : L₁ [⋀^Fin n]→ₗ[A] M) :
    pullback (Hom.id : L₁ →ₗ⁅AlgHom.id R A⁆ L₁) ω = ω := by ext v; rfl

@[simp, grind =] theorem pullback_comp {n : ℕ} (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂)
    (g : L₂ →ₗ⁅AlgHom.id R A⁆ L₃) (ω : L₃ [⋀^Fin n]→ₗ[A] M) :
    pullback (f.comp g) ω = pullback f (pullback g ω) := by ext v; rfl

/-- Pullback along `f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂` commutes with `deRhamDeriv`. -/
theorem deRhamDeriv_pullback [LieRinehartRing A L₁] [LieRinehartAlgebra R A L₁]
    [LieRinehartRing A L₂] [LieRinehartAlgebra R A L₂]
    (f : L₁ →ₗ⁅AlgHom.id R A⁆ L₂) (n : ℕ) (ω : L₂ [⋀^Fin n]→ₗ[A] A) :
    deRhamDeriv R A L₁ A n (pullback f ω) = pullback f (deRhamDeriv R A L₂ A n ω) := by
  cases n with
  | zero =>
    ext v; rw [deRhamDeriv_zero_apply, pullback_apply, pullback_apply, deRhamDeriv_zero_apply,
      Subsingleton.elim (f ∘ ![]) ![], ← f.apply_lie_id]; rfl
  | succ m =>
    ext v; rw [deRhamDeriv_succ_apply, pullback_apply, deRhamDeriv_succ_apply]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrem : f ∘ i.removeNth v = i.removeNth (f ∘ v) := rfl
      rw [pullback_apply, hrem, ← f.apply_lie_id]; rfl
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hcons :
          f ∘ Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v)) =
            Matrix.vecCons ⁅(f ∘ v) i.castSucc, (f ∘ v) j.succ⁆
              (j.removeNth (i.castSucc.removeNth (f ∘ v))) := by
        ext k; cases k using Fin.cases with | zero => exact f.map_lie _ _ | succ k => rfl
      rw [pullback_apply, hcons]
end BasePreservingPullback
section EquivPullback
variable {R A₁ A₂ A₃ L₁ L₂ L₃ : Type*} [CommRing R]
  [CommRing A₁] [Algebra R A₁] [LieRing L₁] [LieAlgebra R L₁] [Module A₁ L₁] [LieRingModule L₁ A₁]
  [CommRing A₂] [Algebra R A₂] [LieRing L₂] [LieAlgebra R L₂] [Module A₂ L₂] [LieRingModule L₂ A₂]
  [CommRing A₃] [Algebra R A₃] [LieRing L₃] [LieAlgebra R L₃] [Module A₃ L₃] [LieRingModule L₃ A₃]
private def equivPullbackMap {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) (n : ℕ)
    (ω : L₂ [⋀^Fin n]→ₗ[A₂] A₂) : L₁ [⋀^Fin n]→ₗ[A₁] A₁ where
  toFun v := σ.symm (ω (e ∘ v))
  map_update_add' _ _ _ _ := by
    simp only [Function.comp_update, e.map_add, ω.map_update_add, _root_.map_add]
  map_update_smul' _ _ _ _ := by
    simp only [Function.comp_update, e.map_smul_apply, ω.map_update_smul, smul_eq_mul,
      _root_.map_mul, σ.symm_apply_apply, RingHom.id_apply]
  map_eq_zero_of_eq' v _ _ hv hij := by
    rw [ω.map_eq_zero_of_eq (e ∘ v) (congrArg e hv) hij, _root_.map_zero]

/-- Contravariant `R`-linear equivalence pulling back scalar `n`-forms along `e : L₁ ≃ₗ⁅σ⁆ L₂`. -/
def Equiv.pullbackEquiv {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) (n : ℕ) :
    (L₂ [⋀^Fin n]→ₗ[A₂] A₂) ≃ₗ[R] L₁ [⋀^Fin n]→ₗ[A₁] A₁ where
  toFun := equivPullbackMap e n
  map_add' _ _ := by ext v; exact _root_.map_add σ.symm _ _
  map_smul' r ω := by ext v; exact _root_.map_smul σ.symm r (ω (e ∘ v))
  invFun := equivPullbackMap e.symm n
  left_inv ω := by
    ext v; change σ (σ.symm (ω (e ∘ e.symm ∘ v))) = ω v
    have hcomp : e ∘ e.symm ∘ v = v := by ext i; exact e.apply_symm_apply (v i)
    rw [σ.apply_symm_apply, hcomp]
  right_inv η := by
    ext v; change σ.symm (σ (η (e.symm ∘ e ∘ v))) = η v
    have hcomp : e.symm ∘ e ∘ v = v := by ext i; exact e.symm_apply_apply (v i)
    rw [σ.symm_apply_apply, hcomp]

@[simp, grind =] theorem Equiv.pullbackEquiv_apply {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂) (n : ℕ)
    (ω : L₂ [⋀^Fin n]→ₗ[A₂] A₂) (v : Fin n → L₁) : e.pullbackEquiv n ω v = σ.symm (ω (e ∘ v)) :=
  (rfl)

@[simp, grind =] theorem Equiv.pullbackEquiv_symm_apply {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂)
    (n : ℕ) (η : L₁ [⋀^Fin n]→ₗ[A₁] A₁) (w : Fin n → L₂) :
    (e.pullbackEquiv n).symm η w = σ (η (e.symm ∘ w)) := (rfl)

@[simp, grind =] theorem Equiv.pullbackEquiv_refl (n : ℕ) (ω : L₁ [⋀^Fin n]→ₗ[A₁] A₁) :
    (Equiv.refl : L₁ ≃ₗ⁅(AlgEquiv.refl : A₁ ≃ₐ[R] A₁)⁆ L₁).pullbackEquiv n ω = ω := by ext v; rfl

@[simp, grind =] theorem Equiv.pullbackEquiv_trans {σ₁₂ : A₁ ≃ₐ[R] A₂} {σ₂₃ : A₂ ≃ₐ[R] A₃}
    (e₁ : L₁ ≃ₗ⁅σ₁₂⁆ L₂) (e₂ : L₂ ≃ₗ⁅σ₂₃⁆ L₃) (n : ℕ) (ω : L₃ [⋀^Fin n]→ₗ[A₃] A₃) :
    (e₁.trans e₂).pullbackEquiv n ω = e₁.pullbackEquiv n (e₂.pullbackEquiv n ω) := by ext v; rfl

/-- Pullback along `e : L₁ ≃ₗ⁅σ⁆ L₂` commutes with `deRhamDeriv`. -/
theorem Equiv.deRhamDeriv_pullbackEquiv [LieRinehartRing A₁ L₁] [LieRinehartAlgebra R A₁ L₁]
    [LieRinehartRing A₂ L₂] [LieRinehartAlgebra R A₂ L₂] {σ : A₁ ≃ₐ[R] A₂} (e : L₁ ≃ₗ⁅σ⁆ L₂)
    (n : ℕ) (ω : L₂ [⋀^Fin n]→ₗ[A₂] A₂) :
    deRhamDeriv R A₁ L₁ A₁ n (e.pullbackEquiv n ω) =
      e.pullbackEquiv (n + 1) (deRhamDeriv R A₂ L₂ A₂ n ω) := by
  have hlie (x : L₁) (b : A₂) : ⁅x, σ.symm b⁆ = σ.symm ⁅e x, b⁆ :=
    σ.injective (by rw [σ.apply_symm_apply, ← e.apply_lie, σ.apply_symm_apply])
  cases n with
  | zero =>
    ext v; rw [deRhamDeriv_zero_apply, Equiv.pullbackEquiv_apply, Equiv.pullbackEquiv_apply,
      deRhamDeriv_zero_apply, Subsingleton.elim (e ∘ ![]) ![], hlie]; rfl
  | succ m =>
    ext v; rw [deRhamDeriv_succ_apply, Equiv.pullbackEquiv_apply, deRhamDeriv_succ_apply,
      _root_.map_add, _root_.map_sum, _root_.map_sum]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrem : e ∘ i.removeNth v = i.removeNth (e ∘ v) := rfl
      rw [_root_.map_zsmul, Equiv.pullbackEquiv_apply, hrem, hlie]; rfl
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [_root_.map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcons :
          e ∘ Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v)) =
            Matrix.vecCons ⁅(e ∘ v) i.castSucc, (e ∘ v) j.succ⁆
              (j.removeNth (i.castSucc.removeNth (e ∘ v))) := by
        ext k; cases k using Fin.cases with | zero => exact e.map_lie _ _ | succ k => rfl
      rw [_root_.map_zsmul, Equiv.pullbackEquiv_apply, hcons]
end EquivPullback
section KaehlerComparison
variable (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
private def deRhamZeroDerivation : Derivation R A (L [⋀^Fin 1]→ₗ[A] A) where
  toLinearMap := (deRhamDeriv R A L A 0).comp
    ((AlternatingMap.constLinearEquivOfIsEmpty (ι := Fin 0) (R' := A) (M'' := L)
      (N'' := A)).toLinearMap.restrictScalars R)
  map_one_eq_zero' := by
    ext v; change deRhamDeriv R A L A 0 _ v = 0
    rw [deRhamDeriv_zero_apply]; exact LieRinehartRing.lie_one_right (v 0)
  leibniz' a b := by
    ext v
    change deRhamDeriv R A L A 0 _ v =
      a * deRhamDeriv R A L A 0 _ v + b * deRhamDeriv R A L A 0 _ v
    rw [deRhamDeriv_zero_apply, deRhamDeriv_zero_apply, deRhamDeriv_zero_apply]
    change ⁅v 0, a * b⁆ = a * ⁅v 0, b⁆ + b * ⁅v 0, a⁆
    rw [LieRinehartRing.leibniz_mul_right, smul_eq_mul, mul_comm ⁅v 0, a⁆ b, add_comm]

/-- Universal `A`-linear Kähler comparison map `Ω[A⁄R] →ₗ[A] (L [⋀^Fin 1]→ₗ[A] A)` sending `D a`
to `v ↦ ⁅v 0, a⁆`. -/
noncomputable def kaehlerToOneForm : Ω[A⁄R] →ₗ[A] L [⋀^Fin 1]→ₗ[A] A :=
  (deRhamZeroDerivation R A L).liftKaehlerDifferential

/-- Action of `kaehlerToOneForm` on universal Kähler differentials `KaehlerDifferential.D R A a`. -/
theorem kaehlerToOneForm_def (a : A) :
    kaehlerToOneForm R A L (KaehlerDifferential.D R A a) =
      deRhamDeriv R A L A 0
        (AlternatingMap.constLinearEquivOfIsEmpty (ι := Fin 0) (R' := A) (M'' := L)
          (N'' := A) a) := (deRhamZeroDerivation R A L).liftKaehlerDifferential_comp_D a

@[simp, grind =] theorem kaehlerToOneForm_D_apply (a : A) (v : Fin 1 → L) :
    kaehlerToOneForm R A L (KaehlerDifferential.D R A a) v = ⁅v 0, a⁆ := by
  rw [kaehlerToOneForm_def, deRhamDeriv_zero_apply]; rfl

/-- Evaluating `kaehlerToOneForm R A L (KaehlerDifferential.D R A a)` on `![x]` yields `⁅x, a⁆`. -/
theorem kaehlerToOneForm_D_singleton (a : A) (x : L) :
    kaehlerToOneForm R A L (KaehlerDifferential.D R A a) ![x] = ⁅x, a⁆ :=
  kaehlerToOneForm_D_apply R A L a ![x]
end KaehlerComparison

/-! ### `[Nontrivial R]` witnesses for curvature obstruction and nonzero closed `1`-forms -/

section Witnesses
/-- Over a nontrivial commutative ring `R`, `twistedMvPolyConnection R` on `MvPolynomial (Fin 2) R`
admits a `0`-form `ω` with `(d^∇_1 ∘ d^∇_0) ω ≠ 0`, witnessing that flatness cannot be dropped
from `Connection.IsFlat.extDeriv_extDeriv`. -/
theorem exists_extDeriv_extDeriv_ne_zero_twistedMvPolyConnection (R : Type*) [CommRing R]
    [Nontrivial R] :
    ∃ ω : (Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R))
        [⋀^Fin 0]→ₗ[MvPolynomial (Fin 2) R] MvPolynomial (Fin 2) R,
      (twistedMvPolyConnection R).extDeriv 1 ((twistedMvPolyConnection R).extDeriv 0 ω) ≠ 0 := by
  let A := MvPolynomial (Fin 2) R; let L := Derivation R A A
  refine ⟨AlternatingMap.constOfIsEmpty A L (Fin 0) 1, fun hzero ↦ ?_⟩
  have hval := congr($hzero ![MvPolynomial.pderiv 0, MvPolynomial.pderiv 1])
  rw [Connection.extDeriv_one_extDeriv_zero_apply] at hval
  change (twistedMvPolyConnection R).curvatureEnd
      (MvPolynomial.pderiv (0 : Fin 2)) (MvPolynomial.pderiv (1 : Fin 2)) 1 = 0 at hval
  rw [twistedMvPolyConnection_curvatureEnd_pderiv R] at hval; exact one_ne_zero hval

/-- Over a nontrivial commutative ring `R`, the Kähler differential `dX` on `Polynomial R` maps via
`kaehlerToOneForm` to a nonzero closed `1`-form in `deRhamDeriv`. -/
theorem exists_closed_oneForm_ne_zero_polynomial (R : Type*) [CommRing R] [Nontrivial R] :
    let A := Polynomial R
    let L := Derivation R A A
    ∃ α : L [⋀^Fin 1]→ₗ[A] A, α ≠ 0 ∧ deRhamDeriv R A L A 1 α = 0 := by
  intro A L
  let α : L [⋀^Fin 1]→ₗ[A] A := kaehlerToOneForm R A L (KaehlerDifferential.D R A Polynomial.X)
  refine ⟨α, fun h0 ↦ ?_, ?_⟩
  · have hval := congr($h0 ![Polynomial.derivative'])
    change kaehlerToOneForm R A L (KaehlerDifferential.D R A Polynomial.X)
        ![Polynomial.derivative'] = 0 at hval
    rw [kaehlerToOneForm_D_singleton] at hval
    change Polynomial.derivative (Polynomial.X : Polynomial R) = 0 at hval
    rw [Polynomial.derivative_X] at hval; exact one_ne_zero hval
  · rw [show α = deRhamDeriv R A L A 0
        (AlternatingMap.constLinearEquivOfIsEmpty (ι := Fin 0) (R' := A) (M'' := L) (N'' := A)
          Polynomial.X) from kaehlerToOneForm_def R A L Polynomial.X]
    exact deRhamDeriv_deRhamDeriv R A L A 0 _
end Witnesses
end PullbackAndKaehler
end LieRinehartAlgebra
