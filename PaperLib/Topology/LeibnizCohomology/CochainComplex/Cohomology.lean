module

public import PaperLib.Topology.LeibnizCohomology.CochainComplex.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Square-Zero Law, Leibniz Cohomology `HL^n(L; M)`, and Low-Degree Bridges

This module builds the square-zero Loday–Pirashvili cochain complex and Leibniz cohomology
`R`-modules `HL^n(L; M)` on top of the Cartan calculus in
`PaperLib.Topology.LeibnizCohomology.CochainComplex.Basic`:

1. **Square-zero coboundary, cocycles, coboundaries, and concrete cohomology**:
   we prove `LeibnizBimodule.coboundary_comp_coboundary = 0` in all degrees by Cartan induction,
   define cocycles `LeibnizBimodule.cocycles`, coboundaries `LeibnizBimodule.coboundaries`,
   concrete cohomology `LeibnizBimodule.cohomology`, and quotient projection
   `LeibnizBimodule.mkCohomology`.
2. **Categorical `ModuleCat R` cochain complex**:
   we bundle the complex as `LeibnizBimodule.cochainComplex` in `CochainComplex (ModuleCat R) ℕ`
   and establish the canonical linear equivalence
   `LeibnizBimodule.cohomologyEquivModuleCatHomology`.
3. **Low-degree bridges and nontriviality witness**:
   we construct currying equivalences in degrees `0`, `1`, `2`, `3`, identify concrete cohomology
   in degrees `0`, `1`, `2` with `HL0`, `HL1`, `HL2` (`LeibnizBimodule.cohomologyZeroEquivHL0`,
   `LeibnizBimodule.cohomologyOneEquivHL1`, `LeibnizBimodule.cohomologyTwoEquivHL2`), and exhibit
   a nontrivial degree-`2` cohomology witness over any nontrivial commutative ring.

## Main declarations

- `LeibnizBimodule.coboundary_comp_coboundary`, `LeibnizBimodule.cocycles`,
  `LeibnizBimodule.coboundaries`, `LeibnizBimodule.cohomology`,
  `LeibnizBimodule.mkCohomology`, `LeibnizBimodule.cochainComplex`,
  `LeibnizBimodule.cohomologyEquivModuleCatHomology`: square-zero law, concrete Leibniz
  cohomology, and categorical `ModuleCat` cohomology equivalence.
- `LeibnizBimodule.cohomologyZeroEquivHL0`, `LeibnizBimodule.cohomologyOneEquivHL1`,
  `LeibnizBimodule.cohomologyTwoEquivHL2`, `LeibnizBimodule.nontrivial_cohomology_two_trivial`:
  low-degree cohomology identifications and nontriviality witness.

## Source correspondence

- `thm:lc_square_zero_and_cohomology`: `LeibnizBimodule.coboundary_comp_coboundary`,
  `LeibnizBimodule.cocycles`, `LeibnizBimodule.coboundaries`,
  `LeibnizBimodule.coboundaries_le_cocycles`, `LeibnizBimodule.cohomology`,
  `LeibnizBimodule.cochainComplex`, `LeibnizBimodule.cohomologyEquivModuleCatHomology`,
  `LeibnizBimodule.cohomologyZeroEquivHL0`, `LeibnizBimodule.cohomologyOneEquivHL1`,
  `LeibnizBimodule.cohomologyTwoEquivHL2`.

## References

* Qinxiu Sun, Shan Chen, *Representations and cohomologies of differential 3-Lie algebras with
  any weight*, arXiv:2204.03171 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory

namespace LeibnizBimodule

universe u v w

section Cohomology

variable {R : Type u} {L : Type v} {M : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup M] [Module R M]

/-- The Loday–Pirashvili coboundary satisfies `δ^{n+1} (δ^n f) = 0` in all degrees `n ≥ 0`. -/
@[simp]
theorem coboundary_coboundary_apply (B : LeibnizBimodule R L M) (n : ℕ) :
    ∀ f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M,
      B.coboundary (n + 1) (B.coboundary n f) = 0 := by
  induction n with
  | zero =>
    intro f₀
    refine ext_of_leibnizInterior fun x ↦ ?_
    rw [map_zero, B.leibnizInterior_coboundary_succ 0 x (B.coboundary 0 f₀),
      B.coadjointLieDeriv_one_coboundary_zero_eq_coboundary_zero_leibnizInterior x f₀, sub_self]
  | succ n ih =>
    intro f
    refine ext_of_leibnizInterior fun x ↦ ?_
    rw [map_zero, B.leibnizInterior_coboundary_succ (n + 1) x (B.coboundary (n + 1) f),
      B.coadjointLieDeriv_coboundary (n + 1) x f, B.leibnizInterior_coboundary_succ n x f,
      map_sub, sub_sub_cancel, ih (leibnizInterior R x f)]

/-- Operator form of the square-zero identity `(B.coboundary (n + 1)).comp (B.coboundary n) = 0`. -/
@[simp]
theorem coboundary_comp_coboundary (B : LeibnizBimodule R L M) (n : ℕ) :
    (B.coboundary (n + 1)).comp (B.coboundary n) = 0 :=
  LinearMap.ext (B.coboundary_coboundary_apply n)

/-- Degree-`n` Leibniz cocycles `ZL^n(L; M) := ker δ^n`. -/
def cocycles (B : LeibnizBimodule R L M) (n : ℕ) :
    Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M) :=
  LinearMap.ker (B.coboundary n)

/-- Definitional characterization of `B.cocycles n` as `LinearMap.ker (B.coboundary n)`. -/
theorem cocycles_def (B : LeibnizBimodule R L M) (n : ℕ) :
    B.cocycles n = LinearMap.ker (B.coboundary n) := rfl

@[simp, grind =]
theorem mem_cocycles_iff (B : LeibnizBimodule R L M) {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M) :
    f ∈ B.cocycles n ↔ B.coboundary n f = 0 := LinearMap.mem_ker

/-- Degree-`n` Leibniz coboundaries `BL^0(L; M) := ⊥` and `BL^{n+1}(L; M) := range δ^n`. -/
def coboundaries (B : LeibnizBimodule R L M) :
    (n : ℕ) → Submodule R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M)
  | 0 => ⊥
  | n + 1 => LinearMap.range (B.coboundary n)

@[simp]
theorem coboundaries_zero (B : LeibnizBimodule R L M) : B.coboundaries 0 = ⊥ := rfl

@[simp]
theorem coboundaries_succ (B : LeibnizBimodule R L M) (n : ℕ) :
    B.coboundaries (n + 1) = LinearMap.range (B.coboundary n) := rfl

/-- A degree-`(n + 1)` cochain is a coboundary if and only if it lies in the range of `δ^n`. -/
theorem mem_coboundaries_succ_iff (B : LeibnizBimodule R L M) (n : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ L) M) :
    f ∈ B.coboundaries (n + 1) ↔
      ∃ g : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M, B.coboundary n g = f :=
  LinearMap.mem_range

/-- Every Leibniz coboundary is a Leibniz cocycle (`BL^n(L; M) ≤ ZL^n(L; M)`). -/
theorem coboundaries_le_cocycles (B : LeibnizBimodule R L M) (n : ℕ) :
    B.coboundaries n ≤ B.cocycles n := by
  cases n with
  | zero => simp
  | succ n => exact LinearMap.range_le_ker_iff.mpr (B.coboundary_comp_coboundary n)

/-- Concrete degree-`n` Leibniz cohomology `R`-module `HL^n(L; M) := ZL^n(L; M) / BL^n(L; M)`. -/
def cohomology (B : LeibnizBimodule R L M) (n : ℕ) : Type (max v w) :=
  B.cocycles n ⧸ (B.coboundaries n).comap (B.cocycles n).subtype

/-- Additive commutative group structure on `B.cohomology n`. -/
instance instAddCommGroupCohomology (B : LeibnizBimodule R L M) (n : ℕ) :
    AddCommGroup (B.cohomology n) :=
  Submodule.Quotient.addCommGroup _

/-- `R`-module structure on `B.cohomology n`. -/
instance instModuleCohomology (B : LeibnizBimodule R L M) (n : ℕ) :
    Module R (B.cohomology n) :=
  Submodule.Quotient.module _

/-- Quotient projection `ZL^n(L; M) →ₗ[R] HL^n(L; M)` sending a cocycle to its cohomology
class. -/
def mkCohomology (B : LeibnizBimodule R L M) (n : ℕ) :
    B.cocycles n →ₗ[R] B.cohomology n :=
  Submodule.mkQ ((B.coboundaries n).comap (B.cocycles n).subtype)

/-- Definitional characterization of `B.mkCohomology n` as `Submodule.mkQ`. -/
theorem mkCohomology_def (B : LeibnizBimodule R L M) (n : ℕ) :
    B.mkCohomology n = Submodule.mkQ ((B.coboundaries n).comap (B.cocycles n).subtype) := rfl

/-- Every Leibniz cohomology class is represented by a cocycle. -/
theorem mkCohomology_surjective (B : LeibnizBimodule R L M) (n : ℕ) :
    Function.Surjective (B.mkCohomology n) :=
  Submodule.mkQ_surjective _

@[simp, grind =]
theorem mkCohomology_eq_zero_iff (B : LeibnizBimodule R L M) (n : ℕ) (z : B.cocycles n) :
    B.mkCohomology n z = 0 ↔ z.val ∈ B.coboundaries n :=
  Submodule.Quotient.mk_eq_zero _

/-- Two cocycles represent the same Leibniz cohomology class if and only if their difference is a
coboundary. -/
theorem mkCohomology_eq_iff (B : LeibnizBimodule R L M) (n : ℕ) (z w : B.cocycles n) :
    B.mkCohomology n z = B.mkCohomology n w ↔ (z - w).val ∈ B.coboundaries n := by
  rw [← sub_eq_zero, ← map_sub, mkCohomology_eq_zero_iff]

/-- The nonnegatively graded Loday–Pirashvili cochain complex in `ModuleCat R`. -/
noncomputable def cochainComplex (B : LeibnizBimodule R L M) :
    CochainComplex (ModuleCat.{max v w} R) ℕ :=
  CochainComplex.of
    (fun n ↦ ModuleCat.of R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M))
    (fun n ↦ ModuleCat.ofHom (B.coboundary n))
    (fun n ↦ ModuleCat.hom_ext (B.coboundary_comp_coboundary n))

/-- Canonical identification of the degree-`n` term of `B.cochainComplex` with degree-`n`
multilinear cochains. -/
noncomputable def cochainComplexXIso (B : LeibnizBimodule R L M) (n : ℕ) :
    B.cochainComplex.X n ≅
      ModuleCat.of R (MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ L) M) := by
  unfold cochainComplex
  exact Iso.refl _

/-- Under `B.cochainComplexXIso`, the categorical differential is `B.coboundary n`. -/
@[reassoc]
theorem cochainComplex_d (B : LeibnizBimodule R L M) (n : ℕ) :
    B.cochainComplex.d n (n + 1) ≫ (B.cochainComplexXIso (n + 1)).hom =
      (B.cochainComplexXIso n).hom ≫ ModuleCat.ofHom (B.coboundary n) := by
  dsimp +instances [cochainComplexXIso, cochainComplex]
  simp

/-- Canonical `R`-linear equivalence between concrete Leibniz cohomology `B.cohomology n` and the
categorical homology `B.cochainComplex.homology n` in `ModuleCat R`. -/
noncomputable def cohomologyEquivModuleCatHomology (B : LeibnizBimodule R L M) (n : ℕ) :
    B.cohomology n ≃ₗ[R] B.cochainComplex.homology n := by
  have hZ : ∀ (k : ℕ) (z : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) M),
      z ∈ B.cocycles k ↔ B.cochainComplex.d k (k + 1) ((B.cochainComplexXIso k).inv z) = 0 := by
    intro k z
    rw [mem_cocycles_iff,
      B.cochainComplex.moduleCat_d_inv_eq_zero_iff B.coboundary B.cochainComplex_d z]
  have hB : ∀ (k : ℕ) (z : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) M),
      z ∈ B.coboundaries k ↔ ∃ y : B.cochainComplex.X ((ComplexShape.up ℕ).prev k),
        B.cochainComplex.d ((ComplexShape.up ℕ).prev k) k y = (B.cochainComplexXIso k).inv z :=
    B.cochainComplex.moduleCat_mem_iff_exists_d_eq_inv B.coboundaries B.coboundary
      B.cochainComplex_d B.coboundaries_zero B.coboundaries_succ
  let π := B.cochainComplex.moduleCatCohomologyClassOfIso
    (fun k ↦ MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) M)
    B.cocycles B.cochainComplexXIso hZ n
  have hker : (B.coboundaries n).comap (B.cocycles n).subtype = LinearMap.ker π := by
    ext z
    exact (B.cochainComplex.moduleCatCohomologyClassOfIso_eq_zero_iff
      (fun k ↦ MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) M) B.cocycles B.coboundaries
      B.cochainComplexXIso hZ hB n z).symm
  exact (Submodule.quotEquivOfEq _ _ hker).trans
    (π.quotKerEquivOfSurjective
      (B.cochainComplex.moduleCatCohomologyClassOfIso_surjective _ _ _ hZ n))

/-- Under intertwining linear equivalences `e₁ (δ₁ a) = δ₂ (e₀ a)`, the image of `range δ₁` under
`e₁` equals `range δ₂`. -/
theorem map_range_intertwine
    {A₀ A₁ C₀ C₁ : Type*} [AddCommGroup A₀] [Module R A₀]
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup C₀] [Module R C₀]
    [AddCommGroup C₁] [Module R C₁]
    (e₀ : A₀ ≃ₗ[R] C₀) (e₁ : A₁ ≃ₗ[R] C₁)
    (δ₁ : A₀ →ₗ[R] A₁) (δ₂ : C₀ →ₗ[R] C₁)
    (hδ : ∀ a, e₁ (δ₁ a) = δ₂ (e₀ a)) :
    (LinearMap.range δ₁).map (e₁ : A₁ →ₗ[R] C₁) = LinearMap.range δ₂ := by
  ext c
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap]
  exact ⟨fun ⟨_, ⟨a, rfl⟩, hc⟩ ↦ ⟨e₀ a, (hδ a).symm.trans hc⟩,
    fun ⟨c₀, hc₀⟩ ↦ ⟨δ₁ (e₀.symm c₀), ⟨e₀.symm c₀, rfl⟩,
      (hδ _).trans ((congrArg δ₂ (e₀.apply_symm_apply c₀)).trans hc₀)⟩⟩

/-- An `R`-linear equivalence of cochain spaces intertwining outgoing differentials and identifying
incoming coboundary submodules induces an `R`-linear equivalence on concrete cohomology
subquotients. -/
def subquotientEquivOfIntertwine
    {A₁ B₁ C₁ D₁ : Type*} [AddCommGroup A₁] [Module R A₁]
    [AddCommGroup B₁] [Module R B₁] [AddCommGroup C₁] [Module R C₁]
    [AddCommGroup D₁] [Module R D₁]
    (e₁ : A₁ ≃ₗ[R] C₁) (e₂ : B₁ ≃ₗ[R] D₁)
    (δ₁ : A₁ →ₗ[R] B₁) (δ₂ : C₁ →ₗ[R] D₁)
    (hδ : ∀ a, e₂ (δ₁ a) = δ₂ (e₁ a))
    (P₁ : Submodule R A₁) (P₂ : Submodule R C₁)
    (hP : P₁.map (e₁ : A₁ →ₗ[R] C₁) = P₂) :
    ((LinearMap.ker δ₁) ⧸ P₁.comap (LinearMap.ker δ₁).subtype) ≃ₗ[R]
      ((LinearMap.ker δ₂) ⧸ P₂.comap (LinearMap.ker δ₂).subtype) := by
  let fKer : LinearMap.ker δ₁ →ₗ[R] LinearMap.ker δ₂ :=
    e₁.toLinearMap.restrict fun a ha ↦ by
      change δ₂ (e₁ a) = 0
      rw [← hδ, LinearMap.mem_ker.mp ha, map_zero]
  let gKer : LinearMap.ker δ₂ →ₗ[R] LinearMap.ker δ₁ :=
    e₁.symm.toLinearMap.restrict fun c hc ↦ by
      change δ₁ (e₁.symm c) = 0
      apply e₂.injective
      rw [map_zero, hδ, e₁.apply_symm_apply, LinearMap.mem_ker.mp hc]
  let eKer : LinearMap.ker δ₁ ≃ₗ[R] LinearMap.ker δ₂ :=
    LinearEquiv.ofLinearMap fKer gKer
      (LinearMap.ext fun w ↦ Subtype.ext (e₁.apply_symm_apply w.val))
      (LinearMap.ext fun z ↦ Subtype.ext (e₁.symm_apply_apply z.val))
  refine Submodule.Quotient.equiv _ _ eKer ?_
  ext w
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply, eKer]
  constructor
  · rintro ⟨z, hz, hw⟩
    rw [← hw, ← hP]
    exact ⟨z.val, hz, rfl⟩
  · intro hw
    rw [← hP, Submodule.mem_map] at hw
    rcases hw with ⟨a, ha, ha_eq⟩
    have ha_eq' : e₁ a = w.val := ha_eq
    have ha_ker : a ∈ LinearMap.ker δ₁ := by
      rw [LinearMap.mem_ker]
      apply e₂.injective
      rw [map_zero, hδ, ha_eq', LinearMap.mem_ker.mp w.property]
    exact ⟨⟨a, ha_ker⟩, ha, Subtype.ext ha_eq'⟩

variable (R L M) in
/-- Evaluation at the empty tuple `0 : Fin 0 → L` identifies degree-`0` multilinear cochains with
`M`. -/
def cochainZeroEquiv : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) M ≃ₗ[R] M where
  toFun f := f 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ L) m
  left_inv f := MultilinearMap.ext fun v ↦ congrArg f (Subsingleton.elim _ v)
  right_inv _ := rfl

@[simp]
theorem cochainZeroEquiv_apply (f : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) M) :
    cochainZeroEquiv R L M f = f 0 := rfl

@[simp]
theorem cochainZeroEquiv_symm_apply (m : M) (v : Fin 0 → L) :
    (cochainZeroEquiv R L M).symm m v = m := rfl

variable (R L M) in
/-- Currying equivalence `CL^1(L; M) ≃ₗ[R] (L →ₗ[R] M)`. -/
def cochainOneEquiv : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ L) M ≃ₗ[R] (L →ₗ[R] M) :=
  (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin 1 ↦ L) M).trans
    (LinearEquiv.refl R L |>.arrowCongr (cochainZeroEquiv R L M))

@[simp]
theorem cochainOneEquiv_apply (f : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ L) M) (x : L) :
    cochainOneEquiv R L M f x = f ![x] := by
  change f (Fin.cons x 0) = f ![x]
  congr 1; ext i; fin_cases i; rfl

@[simp]
theorem cochainOneEquiv_symm_apply (g : L →ₗ[R] M) (v : Fin 1 → L) :
    (cochainOneEquiv R L M).symm g v = g (v 0) := rfl

variable (R L M) in
/-- Currying equivalence `CL^2(L; M) ≃ₗ[R] (L →ₗ[R] L →ₗ[R] M)`. -/
def cochainTwoEquiv :
    MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ L) M ≃ₗ[R] (L →ₗ[R] L →ₗ[R] M) :=
  (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin 2 ↦ L) M).trans
    (LinearEquiv.refl R L |>.arrowCongr (cochainOneEquiv R L M))

@[simp]
theorem cochainTwoEquiv_apply (f : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ L) M) (x y : L) :
    cochainTwoEquiv R L M f x y = f ![x, y] := by
  simp only [cochainTwoEquiv, LinearEquiv.trans_apply, LinearEquiv.arrowCongr_apply,
    LinearEquiv.refl_symm, LinearEquiv.refl_apply, cochainOneEquiv_apply,
    multilinearCurryLeftEquiv_apply, MultilinearMap.curryLeft_apply]
  rfl

@[simp]
theorem cochainTwoEquiv_symm_apply (ω : L →ₗ[R] L →ₗ[R] M) (v : Fin 2 → L) :
    (cochainTwoEquiv R L M).symm ω v = ω (v 0) (v 1) := rfl

variable (R L M) in
/-- Currying equivalence `CL^3(L; M) ≃ₗ[R] (L →ₗ[R] L →ₗ[R] L →ₗ[R] M)`. -/
def cochainThreeEquiv :
    MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ L) M ≃ₗ[R] (L →ₗ[R] L →ₗ[R] L →ₗ[R] M) :=
  (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin 3 ↦ L) M).trans
    (LinearEquiv.refl R L |>.arrowCongr (cochainTwoEquiv R L M))

@[simp]
theorem cochainThreeEquiv_apply
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ L) M) (x y z : L) :
    cochainThreeEquiv R L M f x y z = f ![x, y, z] := by
  simp only [cochainThreeEquiv, LinearEquiv.trans_apply, LinearEquiv.arrowCongr_apply,
    LinearEquiv.refl_symm, LinearEquiv.refl_apply, cochainTwoEquiv_apply,
    multilinearCurryLeftEquiv_apply, MultilinearMap.curryLeft_apply]
  rfl

@[simp]
theorem cochainThreeEquiv_symm_apply (η : L →ₗ[R] L →ₗ[R] L →ₗ[R] M)
    (v : Fin 3 → L) : (cochainThreeEquiv R L M).symm η v = η (v 0) (v 1) (v 2) := rfl

/-- Currying intertwines `B.coboundary 0` with `B.d0`. -/
theorem cochainOneEquiv_coboundary_zero (B : LeibnizBimodule R L M)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 0 ↦ L) M) :
    cochainOneEquiv R L M (B.coboundary 0 f) = B.d0 (cochainZeroEquiv R L M f) := by
  ext x
  rw [cochainOneEquiv_apply, coboundary_zero_apply, cochainZeroEquiv_apply, d0_apply]
  rfl

/-- Currying intertwines `B.coboundary 1` with `B.d1`. -/
theorem cochainTwoEquiv_coboundary_one (B : LeibnizBimodule R L M)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ L) M) :
    cochainTwoEquiv R L M (B.coboundary 1 f) = B.d1 (cochainOneEquiv R L M f) := by
  ext x y
  rw [cochainTwoEquiv_apply, coboundary_one_apply, d1_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cochainOneEquiv_apply]

/-- Currying intertwines `B.coboundary 2` with `B.d2`. -/
theorem cochainThreeEquiv_coboundary_two (B : LeibnizBimodule R L M)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ L) M) :
    cochainThreeEquiv R L M (B.coboundary 2 f) = B.d2 (cochainTwoEquiv R L M f) := by
  ext x y z
  rw [cochainThreeEquiv_apply, coboundary_two_apply, d2_apply]
  have h2 : (![x, y, z] : Fin 3 → L) 2 = z := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2, cochainTwoEquiv_apply]

/-- Canonical `R`-linear isomorphism `B.cohomology 0 ≃ₗ[R] B.HL0`. -/
def cohomologyZeroEquivHL0 (B : LeibnizBimodule R L M) : B.cohomology 0 ≃ₗ[R] B.HL0 := by
  have hbot : (B.coboundaries 0).comap (B.cocycles 0).subtype = ⊥ := by simp
  let fKer : B.cocycles 0 →ₗ[R] LinearMap.ker B.d0 :=
    (cochainZeroEquiv R L M).toLinearMap.restrict fun f hf ↦ by
      rw [LinearMap.mem_ker]
      change B.d0 (cochainZeroEquiv R L M f) = 0
      rw [← B.cochainOneEquiv_coboundary_zero f, (B.mem_cocycles_iff f).mp hf, map_zero]
  let gKer : LinearMap.ker B.d0 →ₗ[R] B.cocycles 0 :=
    (cochainZeroEquiv R L M).symm.toLinearMap.restrict fun m hm ↦ by
      change (cochainZeroEquiv R L M).symm m ∈ B.cocycles 0
      rw [B.mem_cocycles_iff]
      apply (cochainOneEquiv R L M).injective
      rw [map_zero, B.cochainOneEquiv_coboundary_zero,
        (cochainZeroEquiv R L M).apply_symm_apply, LinearMap.mem_ker.mp hm]
  let eKer : B.cocycles 0 ≃ₗ[R] LinearMap.ker B.d0 :=
    LinearEquiv.ofLinearMap fKer gKer
      (LinearMap.ext fun m ↦ Subtype.ext ((cochainZeroEquiv R L M).apply_symm_apply m.val))
      (LinearMap.ext fun f ↦ Subtype.ext ((cochainZeroEquiv R L M).symm_apply_apply f.val))
  exact (Submodule.quotEquivOfEqBot _ hbot).trans eKer

/-- Canonical `R`-linear isomorphism `B.cohomology 1 ≃ₗ[R] B.HL1`. -/
def cohomologyOneEquivHL1 (B : LeibnizBimodule R L M) : B.cohomology 1 ≃ₗ[R] B.HL1 :=
  subquotientEquivOfIntertwine (cochainOneEquiv R L M) (cochainTwoEquiv R L M)
    (B.coboundary 1) B.d1 B.cochainTwoEquiv_coboundary_one
    (B.coboundaries 1) (LinearMap.range B.d0)
    (map_range_intertwine (cochainZeroEquiv R L M) (cochainOneEquiv R L M)
      (B.coboundary 0) B.d0 B.cochainOneEquiv_coboundary_zero)

/-- Canonical `R`-linear isomorphism `B.cohomology 2 ≃ₗ[R] B.HL2`. -/
def cohomologyTwoEquivHL2 (B : LeibnizBimodule R L M) : B.cohomology 2 ≃ₗ[R] B.HL2 :=
  subquotientEquivOfIntertwine (cochainTwoEquiv R L M) (cochainThreeEquiv R L M)
    (B.coboundary 2) B.d2 B.cochainThreeEquiv_coboundary_two
    (B.coboundaries 2) (LinearMap.range B.d1)
    (map_range_intertwine (cochainOneEquiv R L M) (cochainTwoEquiv R L M)
      (B.coboundary 1) B.d1 B.cochainTwoEquiv_coboundary_one)

section NontrivialWitness

attribute [local instance] LieRing.ofAssociativeRing

/-- Over any nontrivial commutative ring `R`, the second Leibniz cohomology module
`(LeibnizBimodule.trivial R R R).cohomology 2` of the abelian Lie algebra `R` with trivial
bimodule `R` is nontrivial. -/
theorem nontrivial_cohomology_two_trivial [Nontrivial R] :
    Nontrivial ((LeibnizBimodule.trivial R R R).cohomology 2) :=
  ((LeibnizBimodule.trivial R R R).cohomologyTwoEquivHL2.symm.toEquiv.nontrivial_congr).mp
    ⟨0,
      (LeibnizBimodule.trivial R R R).mkHL2 (LinearMap.mul R R) (CyclicLeibniz.d2_mul_eq_zero R),
      (CyclicLeibniz.mkHL2_mul_ne_zero R).symm⟩

end NontrivialWitness

end Cohomology

end LeibnizBimodule
