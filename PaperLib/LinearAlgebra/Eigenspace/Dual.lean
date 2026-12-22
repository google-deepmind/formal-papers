module


public import TauCeti.LinearAlgebra.Charpoly.Dual
public import PaperLib.LinearAlgebra.Eigenspace.BaseChange
public import PaperLib.LinearAlgebra.Eigenspace.Fitting
public import Mathlib.RingTheory.Artinian.Module
public import TauCeti.LinearAlgebra.Dual.Annihilator

import TauCeti.LinearAlgebra.Dual.Exp

/-!
# Dual Generalized Eigenspaces, Biorthogonal Annihilators, and Multiplicity Duality

Let `R` be a commutative ring, `M` an `R`-module, and `f : Module.End R M` an `R`-linear
endomorphism with transpose `f.dualMap` on `Module.Dual R M`. Extending
`TauCeti.LinearAlgebra.Eigenspace.Dual` and `TauCeti.LinearAlgebra.Dual.Annihilator` via the
shifted Fitting theory of `PaperLib.LinearAlgebra.Eigenspace.Fitting`, this module establishes:

1. **Eigenrange-annihilator identities and biorthogonality**:
   transpose laws for shifted powers and polynomial evaluations, exact equality
   `genEigenspace f.dualMap μ k = (f.genEigenrange μ k).dualAnnihilator` at every finite `k : ℕ`,
   the maximal identity `maxGenEigenspace f.dualMap μ = (f.genEigenrange μ ⊤).dualAnnihilator`
   under eigenrange stabilization or `[IsArtinian R M]`, and universal biorthogonality
   `genEigenspace f.dualMap μ k ≤ (f.genEigenspace ν l).dualAnnihilator` across unit-separated
   scalars `IsUnit (μ - ν)` for all `k, l : ℕ∞`.
2. **Canonical dual pairing under Fitting complements**:
   the restriction map `genEigenspaceDualRestrict f μ k`, the canonical `R`-linear isomorphism
   `genEigenspaceDualMapEquiv hc : genEigenspace f.dualMap μ k ≃ₗ[R]`
   `Module.Dual R (f.genEigenspace μ k)`
   whose inverse precomposes with `Submodule.projectionOnto`, and the finite-length maximal
   equivalence `maxGenEigenspaceDualMapEquiv` under `[IsNoetherian R M] [IsArtinian R M]`.
3. **Finite-dimensional multiplicity and spectral duality**:
   unconditional equality
   `finrank K (genEigenspace f.dualMap μ k) = finrank K (f.genEigenspace μ k)`
   for all `k : ℕ∞` over any finite-dimensional vector space `V` over a field `K`, equivalence of
   uniform/ordinary/generalized eigenvalues, chain inclusions and equalities, equality of
   stabilization indices `maxUnifEigenspaceIndex`, and bijectivity of
   `genEigenspaceDualRestrict f μ ⊤`.
4. **Sharpness and nontrivial witnesses**:
   on `ℚ × ℚ`, the nilpotent shift `J (x₁, x₂) = (x₂, 0)` has `1`-dimensional primal and dual
   `0`-eigenspaces yet `genEigenspaceDualRestrict J 0 1 = 0`; on `ℤ × ℤ`, the split coordinate
   projection `fstProjEndo` yields a nontrivial isomorphism over `ℤ`.

## Main declarations

- `Module.End.dualMap_sub_smul_one_pow`, `Module.End.dualMap_aeval`: transpose laws for shifted
  powers and polynomial evaluations.
- `Module.End.genEigenspace_nat_dualMap_eq_dualAnnihilator`,
  `Module.End.eigenspace_dualMap_eq_dualAnnihilator_range`,
  `Module.End.maxGenEigenspace_dualMap_eq_dualAnnihilator_genEigenrange_top`: dual generalized
  eigenspaces as dual annihilators of primal generalized eigenranges.
- `Module.End.apply_eq_zero_of_mem_genEigenspace_dualMap_of_isUnit_sub`,
  `Module.End.genEigenspace_dualMap_le_dualAnnihilator_of_isUnit_sub`: biorthogonality across
  unit-separated scalars at arbitrary indices `k, l : ℕ∞`.
- `Module.End.genEigenspaceDualRestrict`, `Module.End.genEigenspaceDualMapEquiv`,
  `Module.End.maxGenEigenspaceDualMapEquiv`: canonical dual restriction map and `R`-linear
  isomorphisms under Fitting complementarity and finite length.
- `Module.End.finrank_genEigenspace_dualMap`, `Module.End.hasUnifEigenvalue_dualMap_iff`,
  `Module.End.genEigenspace_dualMap_eq_iff`, `Module.End.maxUnifEigenspaceIndex_dualMap`,
  `Module.End.maxGenEigenspaceDualMapEquivOfFiniteDimensional`: finite-dimensional dimension,
  eigenvalue, filtration, and stabilization duality.
- `Module.End.nilpotentShiftRatPlane`,
  `Module.End.genEigenspaceDualRestrict_nilpotentShiftRatPlane_zero_one`,
  `Module.End.fstProjEndoDualEquiv`: sharpness counterexample over `ℚ` and nontrivial positive
  witness over `ℤ`.
-/

@[expose] public section

namespace Module.End

/-! ### Dual generalized eigenspaces as eigenrange annihilators and biorthogonality -/

section AnnihilatorAndBiorthogonality

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Transposition commutes with shifting an `R`-linear endomorphism `f` by `μ • 1`. -/
theorem dualMap_sub_smul_one (f : End R M) (μ : R) :
    (f - μ • (1 : End R M)).dualMap =
      f.dualMap - μ • (1 : End R (Module.Dual R M)) := by
  ext φ x
  simp

/-- Transposition commutes with `k`-th powers of the shifted endomorphism `f - μ • 1`. -/
theorem dualMap_sub_smul_one_pow (f : End R M) (μ : R) (k : ℕ) :
    (((f - μ • (1 : End R M)) ^ k).dualMap) =
      (f.dualMap - μ • (1 : End R (Module.Dual R M))) ^ k := by
  rw [LinearMap.dualMap_pow, dualMap_sub_smul_one]

/-- Transposition commutes with polynomial evaluation on an endomorphism `f : End R M`:
`(Polynomial.aeval f p).dualMap = Polynomial.aeval f.dualMap p`. -/
theorem dualMap_aeval (f : End R M) (p : Polynomial R) :
    (Polynomial.aeval f p).dualMap = Polynomial.aeval f.dualMap p := by
  have hadd (a b : End R M) : (a + b).dualMap = a.dualMap + b.dualMap := by ext; simp
  have hsmul (r : R) (a : End R M) : (r • a).dualMap = r • a.dualMap := by ext; simp
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hadd, map_add, hp, hq]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
    rw [smul_mul_assoc, one_mul, hsmul, LinearMap.dualMap_pow, smul_mul_assoc, one_mul]

/-- At every finite exponent `k : ℕ`, the order-`k` generalized `μ`-eigenspace of `f.dualMap` is
identically the dual annihilator of the order-`k` generalized `μ`-eigenrange of `f`. -/
theorem genEigenspace_nat_dualMap_eq_dualAnnihilator (f : End R M) (μ : R) (k : ℕ) :
    genEigenspace f.dualMap μ k = (f.genEigenrange μ k).dualAnnihilator := by
  rw [genEigenspace_nat, genEigenrange_nat, ← dualMap_sub_smul_one_pow,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range]

/-- The `μ`-eigenspace of `f.dualMap` equals the dual annihilator of
`LinearMap.range (f - μ • 1)`. -/
theorem eigenspace_dualMap_eq_dualAnnihilator_range (f : End R M) (μ : R) :
    eigenspace f.dualMap μ = (LinearMap.range (f - μ • (1 : End R M))).dualAnnihilator := by
  rw [eigenspace_def, ← dualMap_sub_smul_one, LinearMap.ker_dualMap_eq_dualAnnihilator_range]

/-- A linear functional `φ : Module.Dual R M` belongs to `genEigenspace f.dualMap μ k` (`k : ℕ`) if
and only if `φ` vanishes on `f.genEigenrange μ k`. -/
theorem mem_genEigenspace_nat_dualMap_iff {f : End R M} {μ : R} {k : ℕ} {φ : Module.Dual R M} :
    φ ∈ genEigenspace f.dualMap μ k ↔ ∀ x ∈ f.genEigenrange μ k, φ x = 0 := by
  rw [genEigenspace_nat_dualMap_eq_dualAnnihilator, Submodule.mem_dualAnnihilator]

/-- For every index `k : ℕ∞`, `genEigenspace f.dualMap μ k` is contained in the dual annihilator of
`f.genEigenrange μ k`. -/
theorem genEigenspace_dualMap_le_dualAnnihilator_genEigenrange
    (f : End R M) (μ : R) (k : ℕ∞) :
    genEigenspace f.dualMap μ k ≤ (f.genEigenrange μ k).dualAnnihilator := by
  rw [genEigenspace_eq_iSup_genEigenspace_nat]
  refine iSup_le fun ⟨m, hm⟩ φ hφ ↦ ?_
  rw [mem_genEigenspace_nat_dualMap_iff] at hφ
  rw [Submodule.mem_dualAnnihilator]
  exact fun x hx ↦ hφ x (f.genEigenrange_anti μ hm hx)

/-- If the generalized `μ`-eigenrange of `f` stabilizes at `n : ℕ` (`R_μ^{n+1}(f) = R_μ^n(f)`),
then the maximal generalized `μ`-eigenspace of `f.dualMap` stabilizes at `n` as well, with no
Noetherian assumption on `Module.Dual R M`. -/
theorem maxGenEigenspace_dualMap_eq_of_genEigenrange_succ_eq {f : End R M} {μ : R} {n : ℕ}
    (hr : f.genEigenrange μ (n + 1) = f.genEigenrange μ n) :
    maxGenEigenspace f.dualMap μ = genEigenspace f.dualMap μ n := by
  refine le_antisymm ?_ (genEigenspace_le_maximal f.dualMap μ n)
  calc
    maxGenEigenspace f.dualMap μ
      ≤ (f.genEigenrange μ ⊤).dualAnnihilator :=
        genEigenspace_dualMap_le_dualAnnihilator_genEigenrange f μ ⊤
    _ = (f.genEigenrange μ n).dualAnnihilator := by
        rw [genEigenrange_top_eq_of_genEigenrange_succ_eq hr]
    _ = genEigenspace f.dualMap μ n :=
        (genEigenspace_nat_dualMap_eq_dualAnnihilator f μ n).symm

/-- If the generalized `μ`-eigenrange of `f` stabilizes at `n : ℕ` (`R_μ^{n+1}(f) = R_μ^n(f)`),
then `maxGenEigenspace f.dualMap μ` equals `(f.genEigenrange μ ⊤).dualAnnihilator`. -/
theorem maxGenEigenspace_dualMap_eq_dualAnnihilator_of_genEigenrange_succ_eq
    {f : End R M} {μ : R} {n : ℕ}
    (hr : f.genEigenrange μ (n + 1) = f.genEigenrange μ n) :
    maxGenEigenspace f.dualMap μ = (f.genEigenrange μ ⊤).dualAnnihilator := by
  rw [maxGenEigenspace_dualMap_eq_of_genEigenrange_succ_eq hr,
    genEigenrange_top_eq_of_genEigenrange_succ_eq hr,
    genEigenspace_nat_dualMap_eq_dualAnnihilator]

/-- Over an Artinian `R`-module `M`, the descending generalized-eigenrange chain stabilizes, so
`maxGenEigenspace f.dualMap μ` equals `(f.genEigenrange μ ⊤).dualAnnihilator`. -/
theorem maxGenEigenspace_dualMap_eq_dualAnnihilator_genEigenrange_top
    [IsArtinian R M] (f : End R M) (μ : R) :
    maxGenEigenspace f.dualMap μ = (f.genEigenrange μ ⊤).dualAnnihilator := by
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (f - μ • (1 : End R M)).iterateRange
  have hr : f.genEigenrange μ (n + 1) = f.genEigenrange μ n := by
    rw [← Nat.cast_add_one, genEigenrange_nat, genEigenrange_nat]
    exact (hn (n + 1) (Nat.le_succ n)).symm.trans (hn n le_rfl)
  exact maxGenEigenspace_dualMap_eq_dualAnnihilator_of_genEigenrange_succ_eq hr

/-- Biorthogonality across unit-separated scalars: whenever `IsUnit (μ - ν)` in `R`, every dual
generalized eigenvector `φ ∈ genEigenspace f.dualMap μ k` vanishes on every primal generalized
eigenvector `x ∈ f.genEigenspace ν l` for all `k, l : ℕ∞`. -/
theorem apply_eq_zero_of_mem_genEigenspace_dualMap_of_isUnit_sub
    {f : End R M} {μ ν : R} (hμν : IsUnit (μ - ν)) {k l : ℕ∞}
    {φ : Module.Dual R M} (hφ : φ ∈ genEigenspace f.dualMap μ k)
    {x : M} (hx : x ∈ f.genEigenspace ν l) :
    φ x = 0 := by
  obtain ⟨m, -, hφm⟩ := mem_genEigenspace.mp hφ
  have hφ' : φ ∈ genEigenspace f.dualMap μ m := mem_genEigenspace_nat.mpr hφm
  have hνμ : IsUnit (ν - μ) := neg_sub μ ν ▸ hμν.neg
  exact mem_genEigenspace_nat_dualMap_iff.mp hφ' x
    (f.genEigenspace_le_genEigenrange_of_isUnit_sub hνμ m l hx)

/-- Submodule form of biorthogonality across unit-separated scalars: whenever `IsUnit (μ - ν)`,
`genEigenspace f.dualMap μ k ≤ (f.genEigenspace ν l).dualAnnihilator` for all `k, l : ℕ∞`. -/
theorem genEigenspace_dualMap_le_dualAnnihilator_of_isUnit_sub
    (f : End R M) {μ ν : R} (hμν : IsUnit (μ - ν)) (k l : ℕ∞) :
    genEigenspace f.dualMap μ k ≤ (f.genEigenspace ν l).dualAnnihilator := by
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator]
  exact fun x hx ↦ apply_eq_zero_of_mem_genEigenspace_dualMap_of_isUnit_sub hμν hφ hx

/-- Biorthogonality of ordinary eigenspaces across unit-separated scalars: whenever
`IsUnit (μ - ν)`, `eigenspace f.dualMap μ ≤ (f.eigenspace ν).dualAnnihilator`. -/
theorem eigenspace_dualMap_le_dualAnnihilator_eigenspace_of_isUnit_sub
    (f : End R M) {μ ν : R} (hμν : IsUnit (μ - ν)) :
    eigenspace f.dualMap μ ≤ (f.eigenspace ν).dualAnnihilator :=
  genEigenspace_dualMap_le_dualAnnihilator_of_isUnit_sub f hμν 1 1

/-- Biorthogonality of maximal generalized eigenspaces across unit-separated scalars: whenever
`IsUnit (μ - ν)`, `maxGenEigenspace f.dualMap μ ≤ (f.maxGenEigenspace ν).dualAnnihilator`. -/
theorem maxGenEigenspace_dualMap_le_dualAnnihilator_maxGenEigenspace_of_isUnit_sub
    (f : End R M) {μ ν : R} (hμν : IsUnit (μ - ν)) :
    maxGenEigenspace f.dualMap μ ≤ (f.maxGenEigenspace ν).dualAnnihilator :=
  genEigenspace_dualMap_le_dualAnnihilator_of_isUnit_sub f hμν ⊤ ⊤

end AnnihilatorAndBiorthogonality

/-! ### Canonical dual pairing under Fitting complements -/

section FittingDualPairing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The canonical `R`-linear restriction map sending a dual generalized eigenvector
`φ ∈ genEigenspace f.dualMap μ k` to its restriction on `f.genEigenspace μ k` for any `k : ℕ∞`. -/
def genEigenspaceDualRestrict (f : End R M) (μ : R) (k : ℕ∞) :
    genEigenspace f.dualMap μ k →ₗ[R] Module.Dual R (f.genEigenspace μ k) :=
  (f.genEigenspace μ k).dualRestrict ∘ₗ (genEigenspace f.dualMap μ k).subtype

/-- Definitional unfolding of `genEigenspaceDualRestrict`. -/
theorem genEigenspaceDualRestrict_def (f : End R M) (μ : R) (k : ℕ∞) :
    genEigenspaceDualRestrict f μ k =
      (f.genEigenspace μ k).dualRestrict ∘ₗ (genEigenspace f.dualMap μ k).subtype :=
  rfl

/-- `genEigenspaceDualRestrict` evaluates a dual generalized eigenvector by restricting to
`f.genEigenspace μ k`. -/
@[simp, grind =]
theorem genEigenspaceDualRestrict_apply (f : End R M) (μ : R) (k : ℕ∞)
    (φ : genEigenspace f.dualMap μ k) (x : f.genEigenspace μ k) :
    genEigenspaceDualRestrict f μ k φ x = (φ : Module.Dual R M) x :=
  rfl

/-- When `f.genEigenspace μ k` and `f.genEigenrange μ k` are complementary submodules at a finite
exponent `k : ℕ`, restricting functionals from `M` to `f.genEigenspace μ k` defines a canonical
`R`-linear isomorphism `genEigenspace f.dualMap μ k ≃ₗ[R] Module.Dual R (f.genEigenspace μ k)`. -/
noncomputable def genEigenspaceDualMapEquiv {f : End R M} {μ : R} {k : ℕ}
    (hc : IsCompl (f.genEigenspace μ k) (f.genEigenrange μ k)) :
    genEigenspace f.dualMap μ k ≃ₗ[R] Module.Dual R (f.genEigenspace μ k) :=
  (LinearEquiv.ofEq _ _ (genEigenspace_nat_dualMap_eq_dualAnnihilator f μ k)).trans
    (Submodule.dualAnnihilatorEquivOfIsCompl (f.genEigenspace μ k) (f.genEigenrange μ k) hc)

/-- Definitional unfolding of `genEigenspaceDualMapEquiv`. -/
theorem genEigenspaceDualMapEquiv_def {f : End R M} {μ : R} {k : ℕ}
    (hc : IsCompl (f.genEigenspace μ k) (f.genEigenrange μ k)) :
    genEigenspaceDualMapEquiv hc =
      (LinearEquiv.ofEq _ _ (genEigenspace_nat_dualMap_eq_dualAnnihilator f μ k)).trans
        (Submodule.dualAnnihilatorEquivOfIsCompl (f.genEigenspace μ k) (f.genEigenrange μ k) hc) :=
  rfl

/-- `genEigenspaceDualMapEquiv` restricts a dual generalized eigenvector to
`f.genEigenspace μ k`. -/
@[simp, grind =]
theorem genEigenspaceDualMapEquiv_apply {f : End R M} {μ : R} {k : ℕ}
    (hc : IsCompl (f.genEigenspace μ k) (f.genEigenrange μ k))
    (φ : genEigenspace f.dualMap μ k) (x : f.genEigenspace μ k) :
    genEigenspaceDualMapEquiv hc φ x = (φ : Module.Dual R M) x := by
  simp [genEigenspaceDualMapEquiv_def]

/-- The underlying `R`-linear map of `genEigenspaceDualMapEquiv hc` is
`genEigenspaceDualRestrict f μ k`. -/
theorem toLinearMap_genEigenspaceDualMapEquiv {f : End R M} {μ : R} {k : ℕ}
    (hc : IsCompl (f.genEigenspace μ k) (f.genEigenrange μ k)) :
    (genEigenspaceDualMapEquiv hc).toLinearMap = genEigenspaceDualRestrict f μ k := by
  ext φ x
  simp

/-- The inverse of `genEigenspaceDualMapEquiv hc` extends `ψ ∈ Module.Dual R (f.genEigenspace μ k)`
to `M` by precomposing with the projection onto `f.genEigenspace μ k` along
`f.genEigenrange μ k`. -/
@[simp, grind =]
theorem coe_genEigenspaceDualMapEquiv_symm_apply {f : End R M} {μ : R} {k : ℕ}
    (hc : IsCompl (f.genEigenspace μ k) (f.genEigenrange μ k))
    (ψ : Module.Dual R (f.genEigenspace μ k)) (m : M) :
    ((genEigenspaceDualMapEquiv hc).symm ψ : Module.Dual R M) m =
      ψ ((f.genEigenspace μ k).projectionOnto (f.genEigenrange μ k) hc m) := by
  set φ := (genEigenspaceDualMapEquiv hc).symm ψ
  conv_lhs => rw [← Submodule.projection_add_projection_eq_self hc m]
  rw [map_add, ← Submodule.coe_projectionOnto_apply]
  have hzero : (φ : Module.Dual R M)
      ((f.genEigenrange μ k).projection (f.genEigenspace μ k) hc.symm m) = 0 :=
    mem_genEigenspace_nat_dualMap_iff.mp φ.property _ (Submodule.projection_apply_mem hc.symm m)
  rw [hzero, add_zero, ← genEigenspaceDualMapEquiv_apply hc φ,
    LinearEquiv.apply_symm_apply]

/-- On a module `M` that is both Noetherian and Artinian over `R`, restricting functionals induces a
canonical `R`-linear isomorphism between `maxGenEigenspace f.dualMap μ` and
`Module.Dual R (f.maxGenEigenspace μ)`. -/
noncomputable def maxGenEigenspaceDualMapEquiv
    [IsNoetherian R M] [IsArtinian R M] (f : End R M) (μ : R) :
    maxGenEigenspace f.dualMap μ ≃ₗ[R] Module.Dual R (f.maxGenEigenspace μ) :=
  (LinearEquiv.ofEq _ _ (maxGenEigenspace_dualMap_eq_dualAnnihilator_genEigenrange_top f μ)).trans
    (Submodule.dualAnnihilatorEquivOfIsCompl
      (f.maxGenEigenspace μ) (f.genEigenrange μ ⊤)
      (f.isCompl_maxGenEigenspace_genEigenrange_top μ))

/-- Definitional unfolding of `maxGenEigenspaceDualMapEquiv`. -/
theorem maxGenEigenspaceDualMapEquiv_def
    [IsNoetherian R M] [IsArtinian R M] (f : End R M) (μ : R) :
    maxGenEigenspaceDualMapEquiv f μ =
      (LinearEquiv.ofEq _ _
        (maxGenEigenspace_dualMap_eq_dualAnnihilator_genEigenrange_top f μ)).trans
        (Submodule.dualAnnihilatorEquivOfIsCompl
          (f.maxGenEigenspace μ) (f.genEigenrange μ ⊤)
          (f.isCompl_maxGenEigenspace_genEigenrange_top μ)) :=
  rfl

/-- `maxGenEigenspaceDualMapEquiv` restricts a dual generalized eigenvector to
`f.maxGenEigenspace μ`. -/
@[simp, grind =]
theorem maxGenEigenspaceDualMapEquiv_apply
    [IsNoetherian R M] [IsArtinian R M] (f : End R M) (μ : R)
    (φ : maxGenEigenspace f.dualMap μ) (x : f.maxGenEigenspace μ) :
    maxGenEigenspaceDualMapEquiv f μ φ x = (φ : Module.Dual R M) x := by
  simp [maxGenEigenspaceDualMapEquiv_def]

/-- The underlying `R`-linear map of `maxGenEigenspaceDualMapEquiv f μ` is
`genEigenspaceDualRestrict f μ ⊤`. -/
theorem toLinearMap_maxGenEigenspaceDualMapEquiv
    [IsNoetherian R M] [IsArtinian R M] (f : End R M) (μ : R) :
    (maxGenEigenspaceDualMapEquiv f μ).toLinearMap = genEigenspaceDualRestrict f μ ⊤ := by
  ext φ x
  simp

/-- The inverse of `maxGenEigenspaceDualMapEquiv f μ` extends `ψ` by precomposing with the Fitting
projection onto `f.maxGenEigenspace μ` along `f.genEigenrange μ ⊤`. -/
@[simp, grind =]
theorem coe_maxGenEigenspaceDualMapEquiv_symm_apply
    [IsNoetherian R M] [IsArtinian R M] (f : End R M) (μ : R)
    (ψ : Module.Dual R (f.maxGenEigenspace μ)) (m : M) :
    ((maxGenEigenspaceDualMapEquiv f μ).symm ψ : Module.Dual R M) m =
      ψ ((f.maxGenEigenspace μ).projectionOnto (f.genEigenrange μ ⊤)
        (f.isCompl_maxGenEigenspace_genEigenrange_top μ) m) := by
  set hc := f.isCompl_maxGenEigenspace_genEigenrange_top μ
  set φ := (maxGenEigenspaceDualMapEquiv f μ).symm ψ
  conv_lhs => rw [← Submodule.projection_add_projection_eq_self hc m]
  rw [map_add, ← Submodule.coe_projectionOnto_apply]
  have hmem : (φ : Module.Dual R M) ∈ (f.genEigenrange μ ⊤).dualAnnihilator := by
    rw [← maxGenEigenspace_dualMap_eq_dualAnnihilator_genEigenrange_top]
    exact φ.property
  have hzero : (φ : Module.Dual R M)
      ((f.genEigenrange μ ⊤).projection (f.maxGenEigenspace μ) hc.symm m) = 0 :=
    (Submodule.mem_dualAnnihilator _).mp hmem _ (Submodule.projection_apply_mem hc.symm m)
  rw [hzero, add_zero, ← maxGenEigenspaceDualMapEquiv_apply f μ φ,
    LinearEquiv.apply_symm_apply]

end FittingDualPairing

/-! ### Unconditional finite-dimensional multiplicity and spectral duality -/

section FiniteDimensionalDuality

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private lemma finrank_genEigenspace_nat_dualMap (f : End K V) (μ : K) (k : ℕ) :
    Module.finrank K (genEigenspace f.dualMap μ k) = Module.finrank K (f.genEigenspace μ k) := by
  have h₁ := LinearMap.finrank_range_add_finrank_ker ((f - μ • (1 : End K V)) ^ k)
  rw [← genEigenrange_nat, ← genEigenspace_nat] at h₁
  have h₂ := Subspace.finrank_add_finrank_dualAnnihilator_eq (f.genEigenrange μ k)
  rw [← genEigenspace_nat_dualMap_eq_dualAnnihilator] at h₂
  omega

/-- Over a finite-dimensional vector space `V` over an arbitrary field `K`, the primal and dual
generalized eigenspaces at any scalar `μ : K` and index `k : ℕ∞` have equal dimension. -/
@[simp]
theorem finrank_genEigenspace_dualMap (f : End K V) (μ : K) (k : ℕ∞) :
    Module.finrank K (genEigenspace f.dualMap μ k) = Module.finrank K (f.genEigenspace μ k) := by
  cases k with
  | coe k => exact finrank_genEigenspace_nat_dualMap f μ k
  | top =>
    have hV : f.genEigenspace μ ⊤ = f.genEigenspace μ (Module.finrank K V) :=
      le_antisymm (genEigenspace_le_genEigenspace_finrank f μ ⊤)
        ((f.genEigenspace μ).monotone le_top)
    have hD : genEigenspace f.dualMap μ ⊤ =
        genEigenspace f.dualMap μ (Module.finrank K (Module.Dual K V)) :=
      le_antisymm (genEigenspace_le_genEigenspace_finrank f.dualMap μ ⊤)
        ((genEigenspace f.dualMap μ).monotone le_top)
    rw [Subspace.dual_finrank_eq] at hD
    rw [hD, hV]
    exact finrank_genEigenspace_nat_dualMap f μ (Module.finrank K V)

/-- Over a finite-dimensional vector space `V`, `eigenspace f.dualMap μ` and `f.eigenspace μ` have
equal dimension. -/
theorem finrank_eigenspace_dualMap (f : End K V) (μ : K) :
    Module.finrank K (eigenspace f.dualMap μ) = Module.finrank K (f.eigenspace μ) :=
  finrank_genEigenspace_dualMap f μ 1

/-- Over a finite-dimensional vector space `V`, `maxGenEigenspace f.dualMap μ` and
`f.maxGenEigenspace μ` have equal dimension. -/
theorem finrank_maxGenEigenspace_dualMap (f : End K V) (μ : K) :
    Module.finrank K (maxGenEigenspace f.dualMap μ) = Module.finrank K (f.maxGenEigenspace μ) :=
  finrank_genEigenspace_dualMap f μ ⊤

/-- Over a finite-dimensional vector space `V`, `genEigenspace f.dualMap μ k` vanishes if and only
if `f.genEigenspace μ k` vanishes. -/
@[simp, grind =]
theorem genEigenspace_dualMap_eq_bot_iff (f : End K V) (μ : K) (k : ℕ∞) :
    genEigenspace f.dualMap μ k = ⊥ ↔ f.genEigenspace μ k = ⊥ := by
  rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero, finrank_genEigenspace_dualMap]

/-- Over a finite-dimensional vector space `V`, `μ` is a uniform generalized eigenvalue of
`f.dualMap` at index `k : ℕ∞` if and only if `μ` is one of `f` at index `k`. -/
@[simp, grind =]
theorem hasUnifEigenvalue_dualMap_iff (f : End K V) (μ : K) (k : ℕ∞) :
    HasUnifEigenvalue f.dualMap μ k ↔ f.HasUnifEigenvalue μ k := by
  rw [HasUnifEigenvalue, HasUnifEigenvalue, ne_eq, ne_eq, genEigenspace_dualMap_eq_bot_iff]

/-- Over a finite-dimensional vector space `V`, `f.dualMap` and `f` have the exact same order-`k`
generalized eigenvalues. -/
theorem hasGenEigenvalue_dualMap_iff (f : End K V) (μ : K) (k : ℕ) :
    HasGenEigenvalue f.dualMap μ k ↔ f.HasGenEigenvalue μ k :=
  hasUnifEigenvalue_dualMap_iff f μ k

private lemma genEigenspace_dualMap_eq_iff_of_le (f : End K V) (μ : K) {k l : ℕ∞} (hkl : k ≤ l) :
    genEigenspace f.dualMap μ k = genEigenspace f.dualMap μ l ↔
      f.genEigenspace μ k = f.genEigenspace μ l := by
  constructor <;> intro h
  · refine Submodule.eq_of_le_of_finrank_eq ((f.genEigenspace μ).monotone hkl) ?_
    rw [← finrank_genEigenspace_dualMap f μ k, ← finrank_genEigenspace_dualMap f μ l, h]
  · refine Submodule.eq_of_le_of_finrank_eq ((genEigenspace f.dualMap μ).monotone hkl) ?_
    rw [finrank_genEigenspace_dualMap f μ k, finrank_genEigenspace_dualMap f μ l, h]

/-- Over a finite-dimensional vector space `V`, `genEigenspace f.dualMap μ k =
genEigenspace f.dualMap μ l` if and only if `f.genEigenspace μ k = f.genEigenspace μ l` for all
`k, l : ℕ∞`. -/
theorem genEigenspace_dualMap_eq_iff (f : End K V) (μ : K) (k l : ℕ∞) :
    genEigenspace f.dualMap μ k = genEigenspace f.dualMap μ l ↔
      f.genEigenspace μ k = f.genEigenspace μ l := by
  rcases le_total k l with hkl | hlk
  · exact genEigenspace_dualMap_eq_iff_of_le f μ hkl
  · rw [eq_comm, eq_comm (a := f.genEigenspace μ k)]
    exact genEigenspace_dualMap_eq_iff_of_le f μ hlk

/-- Over a finite-dimensional vector space `V`, `genEigenspace f.dualMap μ k ≤
genEigenspace f.dualMap μ l` if and only if `f.genEigenspace μ k ≤ f.genEigenspace μ l` for all
`k, l : ℕ∞`. -/
theorem genEigenspace_dualMap_le_iff (f : End K V) (μ : K) (k l : ℕ∞) :
    genEigenspace f.dualMap μ k ≤ genEigenspace f.dualMap μ l ↔
      f.genEigenspace μ k ≤ f.genEigenspace μ l := by
  rcases le_total k l with hkl | hlk
  · exact iff_of_true ((genEigenspace f.dualMap μ).monotone hkl)
      ((f.genEigenspace μ).monotone hkl)
  · have hD : genEigenspace f.dualMap μ k ≤ genEigenspace f.dualMap μ l ↔
        genEigenspace f.dualMap μ k = genEigenspace f.dualMap μ l :=
      ⟨fun h ↦ le_antisymm h ((genEigenspace f.dualMap μ).monotone hlk), le_of_eq⟩
    have hV : f.genEigenspace μ k ≤ f.genEigenspace μ l ↔
        f.genEigenspace μ k = f.genEigenspace μ l :=
      ⟨fun h ↦ le_antisymm h ((f.genEigenspace μ).monotone hlk), le_of_eq⟩
    rw [hD, hV, genEigenspace_dualMap_eq_iff]

/-- Over a finite-dimensional vector space `V`, `f.dualMap` and `f` have equal generalized
eigenspace stabilization index `maxUnifEigenspaceIndex` at every scalar `μ : K`. -/
theorem maxUnifEigenspaceIndex_dualMap (f : End K V) (μ : K) :
    maxUnifEigenspaceIndex f.dualMap μ = f.maxUnifEigenspaceIndex μ := by
  refine le_antisymm ?_ ?_
  · rw [maxUnifEigenspaceIndex_le_iff, genEigenspace_dualMap_eq_iff,
      ← maxUnifEigenspaceIndex_le_iff]
  · rw [maxUnifEigenspaceIndex_le_iff, ← genEigenspace_dualMap_eq_iff,
      ← maxUnifEigenspaceIndex_le_iff]

/-- Over any finite-dimensional vector space `V`, restricting functionals to `f.maxGenEigenspace μ`
defines a bijective `K`-linear map `maxGenEigenspace f.dualMap μ →ₗ[K] Module.Dual K
(f.maxGenEigenspace μ)`. -/
theorem bijective_genEigenspaceDualRestrict_top (f : End K V) (μ : K) :
    Function.Bijective (genEigenspaceDualRestrict f μ ⊤) := by
  rw [← toLinearMap_maxGenEigenspaceDualMapEquiv]
  exact (maxGenEigenspaceDualMapEquiv f μ).bijective

/-- Finite-dimensional specialization of `maxGenEigenspaceDualMapEquiv`: over any
finite-dimensional vector space `V` over a field `K`, restricting functionals gives a canonical
`K`-linear isomorphism `maxGenEigenspace f.dualMap μ ≃ₗ[K] Module.Dual K (f.maxGenEigenspace μ)`. -/
noncomputable def maxGenEigenspaceDualMapEquivOfFiniteDimensional (f : End K V) (μ : K) :
    maxGenEigenspace f.dualMap μ ≃ₗ[K] Module.Dual K (f.maxGenEigenspace μ) :=
  maxGenEigenspaceDualMapEquiv f μ

/-- Definitional unfolding of `maxGenEigenspaceDualMapEquivOfFiniteDimensional`. -/
theorem maxGenEigenspaceDualMapEquivOfFiniteDimensional_def (f : End K V) (μ : K) :
    maxGenEigenspaceDualMapEquivOfFiniteDimensional f μ = maxGenEigenspaceDualMapEquiv f μ :=
  rfl

/-- `maxGenEigenspaceDualMapEquivOfFiniteDimensional` restricts a dual generalized eigenvector to
`f.maxGenEigenspace μ`. -/
@[simp, grind =]
theorem maxGenEigenspaceDualMapEquivOfFiniteDimensional_apply
    (f : End K V) (μ : K) (φ : maxGenEigenspace f.dualMap μ) (x : f.maxGenEigenspace μ) :
    maxGenEigenspaceDualMapEquivOfFiniteDimensional f μ φ x = (φ : Module.Dual K V) x := by
  simp [maxGenEigenspaceDualMapEquivOfFiniteDimensional_def]

end FiniteDimensionalDuality

/-! ### Sharpness counterexample and nontrivial positive witness -/

section CounterexampleAndWitness

/-- The square-zero shift endomorphism `J (x₁, x₂) = (x₂, 0)` on `ℚ × ℚ`, witnessing necessity of
complementarity `IsCompl (f.genEigenspace μ k) (f.genEigenrange μ k)` in
`genEigenspaceDualMapEquiv`. -/
def nilpotentShiftRatPlane : End ℚ (ℚ × ℚ) :=
  LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ

/-- Definitional unfolding of `nilpotentShiftRatPlane`. -/
theorem nilpotentShiftRatPlane_def :
    nilpotentShiftRatPlane = LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ :=
  rfl

/-- Coordinatewise evaluation of `nilpotentShiftRatPlane` on `ℚ × ℚ`. -/
@[simp, grind =]
theorem nilpotentShiftRatPlane_apply (p : ℚ × ℚ) :
    nilpotentShiftRatPlane p = (p.2, 0) :=
  rfl

/-- The `0`-eigenspace of `nilpotentShiftRatPlane` is the first coordinate axis `ℚ × {0}`. -/
theorem eigenspace_nilpotentShiftRatPlane_zero :
    nilpotentShiftRatPlane.eigenspace 0 = LinearMap.range (LinearMap.inl ℚ ℚ ℚ) := by
  ext ⟨x₁, x₂⟩
  simp [Prod.ext_iff, eq_comm]

/-- The order-`1` generalized `0`-eigenrange of `nilpotentShiftRatPlane` also equals `ℚ × {0}`. -/
theorem genEigenrange_nilpotentShiftRatPlane_zero_one :
    nilpotentShiftRatPlane.genEigenrange 0 (1 : ℕ) = LinearMap.range (LinearMap.inl ℚ ℚ ℚ) := by
  rw [genEigenrange_nat (k := 1), pow_one, zero_smul, sub_zero]
  ext ⟨x₁, x₂⟩
  simp [Prod.ext_iff, eq_comm]

/-- The `0`-eigenspace of `nilpotentShiftRatPlane` on `ℚ × ℚ` has dimension `1`. -/
theorem finrank_eigenspace_nilpotentShiftRatPlane_zero :
    Module.finrank ℚ (nilpotentShiftRatPlane.eigenspace 0) = 1 := by
  have hinj : Function.Injective (LinearMap.inl ℚ ℚ ℚ) := fun a b h ↦ by
    simpa [Prod.ext_iff] using h
  have e : ℚ ≃ₗ[ℚ] nilpotentShiftRatPlane.eigenspace 0 :=
    (LinearEquiv.ofInjective (LinearMap.inl ℚ ℚ ℚ) hinj).trans
      (LinearEquiv.ofEq _ _ eigenspace_nilpotentShiftRatPlane_zero.symm)
  rw [← e.finrank_eq, Module.finrank_self]

/-- The `0`-eigenspace of `nilpotentShiftRatPlane.dualMap` on `Module.Dual ℚ (ℚ × ℚ)` also has
dimension `1`. -/
theorem finrank_eigenspace_dualMap_nilpotentShiftRatPlane_zero :
    Module.finrank ℚ (eigenspace nilpotentShiftRatPlane.dualMap 0) = 1 := by
  rw [finrank_eigenspace_dualMap, finrank_eigenspace_nilpotentShiftRatPlane_zero]

/-- The primal `0`-eigenspace of `nilpotentShiftRatPlane` is nonzero. -/
theorem eigenspace_nilpotentShiftRatPlane_zero_ne_bot :
    nilpotentShiftRatPlane.eigenspace 0 ≠ ⊥ := by
  rw [ne_eq, ← Submodule.finrank_eq_zero, finrank_eigenspace_nilpotentShiftRatPlane_zero]
  exact one_ne_zero

/-- The dual `0`-eigenspace of `nilpotentShiftRatPlane.dualMap` is nonzero. -/
theorem eigenspace_dualMap_nilpotentShiftRatPlane_zero_ne_bot :
    eigenspace nilpotentShiftRatPlane.dualMap 0 ≠ ⊥ := by
  rw [ne_eq, ← Submodule.finrank_eq_zero, finrank_eigenspace_dualMap_nilpotentShiftRatPlane_zero]
  exact one_ne_zero

/-- Necessity of complementarity in `genEigenspaceDualMapEquiv`: at `k = 1`, even though both
`eigenspace nilpotentShiftRatPlane.dualMap 0` and `nilpotentShiftRatPlane.eigenspace 0` are
`1`-dimensional, the canonical restriction `genEigenspaceDualRestrict nilpotentShiftRatPlane 0 1`
is identically zero. -/
theorem genEigenspaceDualRestrict_nilpotentShiftRatPlane_zero_one :
    genEigenspaceDualRestrict nilpotentShiftRatPlane 0 1 = 0 := by
  ext φ x
  have hx : (x : ℚ × ℚ) ∈ nilpotentShiftRatPlane.genEigenrange 0 (1 : ℕ) := by
    rw [genEigenrange_nilpotentShiftRatPlane_zero_one, ← eigenspace_nilpotentShiftRatPlane_zero]
    exact x.property
  have hφ : (φ : Module.Dual ℚ (ℚ × ℚ)) ∈
      genEigenspace nilpotentShiftRatPlane.dualMap 0 (1 : ℕ) := φ.property
  exact mem_genEigenspace_nat_dualMap_iff.mp hφ x.val hx

/-- Consequently, `genEigenspaceDualRestrict nilpotentShiftRatPlane 0 1` is not injective. -/
theorem not_injective_genEigenspaceDualRestrict_nilpotentShiftRatPlane :
    ¬ Function.Injective (genEigenspaceDualRestrict nilpotentShiftRatPlane 0 1) := by
  intro hinj
  obtain ⟨φ, hφ_mem, hφ_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot eigenspace_dualMap_nilpotentShiftRatPlane_zero_ne_bot
  have hzero : genEigenspaceDualRestrict nilpotentShiftRatPlane 0 1 ⟨φ, hφ_mem⟩ =
      genEigenspaceDualRestrict nilpotentShiftRatPlane 0 1 0 := by
    rw [genEigenspaceDualRestrict_nilpotentShiftRatPlane_zero_one]
    rfl
  exact hφ_ne (congrArg Subtype.val (hinj hzero))

/-- Positive nontrivial witness over `ℤ` on `ℤ × ℤ`: for the split coordinate projection
`fstProjEndo`, `genEigenspaceDualMapEquiv` gives a canonical `ℤ`-linear isomorphism between
`genEigenspace fstProjEndo.dualMap 0 1` and `Module.Dual ℤ (fstProjEndo.genEigenspace 0 1)`. -/
noncomputable def fstProjEndoDualEquiv :
    genEigenspace fstProjEndo.dualMap 0 (1 : ℕ) ≃ₗ[ℤ]
      Module.Dual ℤ (fstProjEndo.genEigenspace 0 (1 : ℕ)) :=
  genEigenspaceDualMapEquiv isCompl_genEigenspace_genEigenrange_fstProjEndo

/-- Definitional unfolding of `fstProjEndoDualEquiv`. -/
theorem fstProjEndoDualEquiv_def :
    fstProjEndoDualEquiv =
      genEigenspaceDualMapEquiv isCompl_genEigenspace_genEigenrange_fstProjEndo :=
  rfl

/-- `fstProjEndoDualEquiv` evaluates dual `0`-eigenvectors by restriction. -/
@[simp, grind =]
theorem fstProjEndoDualEquiv_apply
    (φ : genEigenspace fstProjEndo.dualMap 0 (1 : ℕ))
    (x : fstProjEndo.genEigenspace 0 (1 : ℕ)) :
    fstProjEndoDualEquiv φ x = (φ : Module.Dual ℤ (ℤ × ℤ)) x := by
  simp [fstProjEndoDualEquiv_def]

/-- The second coordinate projection `LinearMap.snd ℤ ℤ ℤ` belongs to
`genEigenspace fstProjEndo.dualMap 0 1`. -/
theorem snd_mem_genEigenspace_dualMap_fstProjEndo :
    LinearMap.snd ℤ ℤ ℤ ∈ genEigenspace fstProjEndo.dualMap 0 (1 : ℕ) := by
  rw [mem_genEigenspace_nat_dualMap_iff, genEigenrange_fstProjEndo_zero_one]
  rintro _ ⟨x, rfl⟩
  rfl

/-- Active nontriviality witness for the domain of `fstProjEndoDualEquiv` over `ℤ`. -/
theorem nontrivial_genEigenspace_dualMap_fstProjEndo :
    Nontrivial (genEigenspace fstProjEndo.dualMap 0 (1 : ℕ)) := by
  refine ⟨⟨LinearMap.snd ℤ ℤ ℤ, snd_mem_genEigenspace_dualMap_fstProjEndo⟩, 0, ?_⟩
  intro h
  have hval := congrArg (fun (φ : genEigenspace fstProjEndo.dualMap 0 (1 : ℕ)) ↦
    (φ : Module.Dual ℤ (ℤ × ℤ)) (0, 1)) h
  exact one_ne_zero hval

/-- Active nontriviality witness for the target of `fstProjEndoDualEquiv` over `ℤ`. -/
theorem nontrivial_dual_genEigenspace_fstProjEndo :
    Nontrivial (Module.Dual ℤ (fstProjEndo.genEigenspace 0 (1 : ℕ))) := by
  have := nontrivial_genEigenspace_dualMap_fstProjEndo
  exact fstProjEndoDualEquiv.symm.toEquiv.nontrivial

end CounterexampleAndWitness

end Module.End
