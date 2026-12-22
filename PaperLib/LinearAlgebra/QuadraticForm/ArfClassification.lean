module

public import PaperLib.LinearAlgebra.BilinearForm.SymplecticRadicalBasis
public import Mathlib.LinearAlgebra.QuadraticForm.Radical

/-!
# Gauss Sums, Dieudonné's Formula, and Janssen's Classification of Quadratic Forms over `ZMod 2`

For any quadratic form `q : QuadraticForm (ZMod 2) V` on a module `V` over `ZMod 2` (possibly
degenerate and without assuming `[FiniteDimensional]` or `[Fintype]` in definitions), we define:

* the integer-valued quadratic Gauss sum
  `q.zmod2GaussSum = ∑ᶠ x : V, (-1 : ℤ) ^ (q x).val`, and
* the sign-detected `ZMod 2` Arf invariant
  `q.zmod2Arf = if q.zmod2GaussSum < 0 then 1 else 0`.

We establish the polar-radical dichotomy (`q '' ker q.polarBilin = {0}` versus `Set.univ`), the
linearity of `q` along `LinearMap.ker q.polarBilin`, isometry invariance of all polar, radical, and
Gauss-sum invariants, **Dieudonné's symplectic-radical coordinate formula**
`q.zmod2Arf = ∑ i : Fin k, q (e i) * q (f i)` when `q` vanishes on `LinearMap.ker q.polarBilin`,
exact cancellation `q.zmod2GaussSum = 0` when `q` is nonzero on `LinearMap.ker q.polarBilin`, and
**Janssen's complete four-invariant classification theorem** for finite-dimensional quadratic spaces
over `ZMod 2`, illustrated by three pairwise non-isometric rank-`2` degenerate forms and a
defective absorption isomorphism on `Fin 3 → ZMod 2`.

## Main declarations

* `QuadraticForm.zmod2GaussSum`, `QuadraticForm.zmod2GaussSum_def`,
  `QuadraticForm.zmod2Arf`, `QuadraticForm.zmod2Arf_def`: finitely supported Gauss sum and
  `ZMod 2` Arf invariant on arbitrary `ZMod 2`-modules.
* `QuadraticForm.isAlt_polarBilin_zmod2`, `QuadraticForm.map_add_of_mem_ker_polarBilin`,
  `QuadraticForm.kerPolarLinearMap`,
  `QuadraticForm.mem_radical_iff_ker_polarBilin_and_apply_eq_zero`,
  `QuadraticForm.forall_mem_ker_polarBilin_eq_zero_iff_image_eq_singleton`,
  `QuadraticForm.forall_mem_ker_polarBilin_eq_zero_iff_radical_eq_ker`,
  `QuadraticForm.exists_mem_ker_polarBilin_eq_one_iff_image_eq_univ`,
  `QuadraticForm.image_ker_polarBilin_dichotomy`,
  `QuadraticForm.finrank_radical_add_one_eq_finrank_ker_polarBilin`: polar alternation, radical
  linearity, and image dichotomy on `LinearMap.ker q.polarBilin`.
* `QuadraticForm.map_ker_polarBilin`, `QuadraticForm.zmod2GaussSum_eq_of_isometryEquiv`,
  `QuadraticForm.zmod2Arf_eq_of_isometryEquiv`,
  `QuadraticForm.image_ker_polarBilin_eq_of_isometryEquiv`,
  `QuadraticForm.finrank_ker_polarBilin_eq_of_isometryEquiv`,
  `QuadraticForm.finrank_radical_eq_of_isometryEquiv`: invariance under
  `QuadraticMap.IsometryEquiv`.
* `QuadraticForm.zmod2BinaryGaussSum_eq`,
  `QuadraticForm.zmod2GaussSum_eq_of_isSymplecticRadicalBasis_of_ker_eq_zero`,
  `QuadraticForm.zmod2Arf_eq_sum_of_isSymplecticRadicalBasis`,
  `QuadraticForm.zmod2GaussSum_eq_zero_of_exists_mem_ker_polarBilin_ne_zero`,
  `QuadraticForm.zmod2Arf_eq_zero_of_exists_mem_ker_polarBilin_ne_zero`: Dieudonné's
  symplectic-radical Gauss-sum and Arf formulas and defective Gauss-sum vanishing.
* `QuadraticForm.isSymplecticRadicalBasis_plane_norm`,
  `QuadraticForm.exists_isSymplecticRadicalBasis_apply_eq_mul`,
  `QuadraticForm.nonempty_isometryEquiv_zmod2_iff`, `QuadraticForm.equivalent_zmod2_iff`:
  plane normalizations and Janssen's complete classification of finite-dimensional quadratic forms
  over `ZMod 2`.
* `QuadraticForm.zmod2DegHyperbolic3`, `QuadraticForm.zmod2DegAnisotropic3`,
  `QuadraticForm.zmod2Defective3`, `QuadraticForm.zmod2DefectiveAnisotropic3`,
  `QuadraticForm.polarBilin_zmod2DegHyperbolic3_apply`,
  `QuadraticForm.polarBilin_eq_zmod2DegHyperbolic3`,
  `QuadraticForm.isSymplecticRadicalBasis_zmod2DegHyperbolic3`,
  `QuadraticForm.ker_polarBilin_zmod2DegHyperbolic3`,
  `QuadraticForm.not_equivalent_zmod2DegHyperbolic3_zmod2DegAnisotropic3`,
  `QuadraticForm.not_equivalent_zmod2DegHyperbolic3_zmod2Defective3`,
  `QuadraticForm.not_equivalent_zmod2DegAnisotropic3_zmod2Defective3`,
  `QuadraticForm.equivalent_zmod2Defective3_zmod2DefectiveAnisotropic3`: concrete separation and
  absorption witnesses on `Fin 3 → ZMod 2` (`k = 1, d = 1`).

## References

* Ahmet Seven, İbrahim Ünal, *Congruence invariants of matrix mutation*, arXiv:2403.10626 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QuadraticForm

/-! ### 1. Gauss sum and `ZMod 2` Arf invariant definitions -/

section Defs

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Integer-valued quadratic Gauss sum `∑ᶠ x : V, (-1 : ℤ) ^ (q x).val` of a quadratic form `q`
over `ZMod 2`, defined via `finsum` without finiteness assumptions on `V`. -/
noncomputable def zmod2GaussSum (q : QuadraticForm (ZMod 2) V) : ℤ :=
  ∑ᶠ x : V, (-1 : ℤ) ^ (q x).val

/-- Explicit definition of `QuadraticForm.zmod2GaussSum`. -/
theorem zmod2GaussSum_def (q : QuadraticForm (ZMod 2) V) :
    q.zmod2GaussSum = ∑ᶠ x : V, (-1 : ℤ) ^ (q x).val := rfl

/-- Sign-detected `ZMod 2` Arf invariant of a (possibly degenerate) quadratic form `q` over
`ZMod 2`, equal to `1` when `q.zmod2GaussSum < 0` and `0` otherwise. -/
noncomputable def zmod2Arf (q : QuadraticForm (ZMod 2) V) : ZMod 2 :=
  if q.zmod2GaussSum < 0 then 1 else 0

/-- Explicit definition of `QuadraticForm.zmod2Arf`. -/
theorem zmod2Arf_def (q : QuadraticForm (ZMod 2) V) :
    q.zmod2Arf = if q.zmod2GaussSum < 0 then 1 else 0 := rfl

end Defs

/-! ### 2. Polar alternation, radical linearity, and image dichotomy -/

section PolarAndRadical

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

private lemma zmod2_add_self (x : V) : x + x = 0 := by
  calc
    x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = (0 : ZMod 2) • x := rfl
    _ = 0 := zero_smul (ZMod 2) x

/-- Over `ZMod 2`, the polar bilinear form `q.polarBilin` of every quadratic form `q` is
alternating. -/
theorem isAlt_polarBilin_zmod2 (q : QuadraticForm (ZMod 2) V) : q.polarBilin.IsAlt := by
  intro x
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul,
    CharTwo.add_self_eq_zero]

/-- Adding a vector `x ∈ LinearMap.ker q.polarBilin` acts additively on `q`:
`q (x + y) = q x + q y`. -/
theorem map_add_of_mem_ker_polarBilin {q : QuadraticForm (ZMod 2) V} {x : V}
    (hx : x ∈ LinearMap.ker q.polarBilin) (y : V) : q (x + y) = q x + q y := by
  have hp : QuadraticMap.polar q x y = 0 := by
    simpa only [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] using
      LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
  rw [QuadraticMap.map_add q, hp, add_zero]

/-- Over `ZMod 2`, restricting a quadratic form `q` to `LinearMap.ker q.polarBilin` defines a
`ZMod 2`-linear functional `LinearMap.ker q.polarBilin →ₗ[ZMod 2] ZMod 2`. -/
def kerPolarLinearMap (q : QuadraticForm (ZMod 2) V) :
    LinearMap.ker q.polarBilin →ₗ[ZMod 2] ZMod 2 where
  toFun x := q x.val
  map_add' x y := map_add_of_mem_ker_polarBilin x.property y.val
  map_smul' c x := by
    rw [Submodule.coe_smul, QuadraticMap.map_smul, smul_eq_mul, zmod2_mul_self c,
      RingHom.id_apply, smul_eq_mul]

/-- Explicit definition of `QuadraticForm.kerPolarLinearMap`. -/
theorem kerPolarLinearMap_def (q : QuadraticForm (ZMod 2) V) :
    ⇑q.kerPolarLinearMap = fun x : LinearMap.ker q.polarBilin ↦ q x.val := rfl

@[simp, grind =]
theorem kerPolarLinearMap_apply (q : QuadraticForm (ZMod 2) V)
    (x : LinearMap.ker q.polarBilin) : q.kerPolarLinearMap x = q x.val := rfl

/-- Membership in `q.radical` holds if and only if `x ∈ LinearMap.ker q.polarBilin` and
`q x = 0`. -/
theorem mem_radical_iff_ker_polarBilin_and_apply_eq_zero {q : QuadraticForm (ZMod 2) V} {x : V} :
    x ∈ q.radical ↔ x ∈ LinearMap.ker q.polarBilin ∧ q x = 0 := by
  rw [QuadraticMap.mem_radical_iff']
  constructor
  · rintro ⟨hq0, hadd⟩
    refine ⟨LinearMap.mem_ker.mpr (LinearMap.ext fun y ↦ ?_), hq0⟩
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hadd y, hq0, sub_zero,
      LinearMap.zero_apply, sub_self]
  · rintro ⟨hx, hq0⟩
    refine ⟨hq0, fun y ↦ ?_⟩
    rw [map_add_of_mem_ker_polarBilin hx y, hq0, zero_add]

private lemma map_ker_kerPolarLinearMap (q : QuadraticForm (ZMod 2) V) :
    (LinearMap.ker q.kerPolarLinearMap).map (LinearMap.ker q.polarBilin).subtype = q.radical := by
  ext x
  simp only [Submodule.mem_map, LinearMap.mem_ker, kerPolarLinearMap_apply,
    Submodule.subtype_apply, mem_radical_iff_ker_polarBilin_and_apply_eq_zero]
  exact ⟨fun ⟨y, hy0, hyx⟩ ↦ ⟨hyx ▸ y.property, hyx ▸ hy0⟩, fun ⟨hx, hq0⟩ ↦ ⟨⟨x, hx⟩, hq0, rfl⟩⟩

/-- `q` vanishes identically on `LinearMap.ker q.polarBilin` if and only if the image
`q '' (LinearMap.ker q.polarBilin : Set V)` equals `{0}`. -/
theorem forall_mem_ker_polarBilin_eq_zero_iff_image_eq_singleton
    {q : QuadraticForm (ZMod 2) V} :
    (∀ x ∈ LinearMap.ker q.polarBilin, q x = 0) ↔
      q '' (LinearMap.ker q.polarBilin : Set V) = {0} := by
  constructor
  · intro h
    ext a
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, hx, hqa⟩ ↦ hqa ▸ h x hx, fun ha ↦ ⟨0, zero_mem _, by simp [ha]⟩⟩
  · intro himg x hx
    have hmem : q x ∈ ({0} : Set (ZMod 2)) := himg ▸ ⟨x, hx, rfl⟩
    exact Set.mem_singleton_iff.mp hmem

/-- `q` vanishes identically on `LinearMap.ker q.polarBilin` if and only if
`q.radical = LinearMap.ker q.polarBilin`. -/
theorem forall_mem_ker_polarBilin_eq_zero_iff_radical_eq_ker
    {q : QuadraticForm (ZMod 2) V} :
    (∀ x ∈ LinearMap.ker q.polarBilin, q x = 0) ↔ q.radical = LinearMap.ker q.polarBilin := by
  constructor
  · intro h
    ext x
    rw [mem_radical_iff_ker_polarBilin_and_apply_eq_zero]
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, h x hx⟩⟩
  · intro hrad x hx
    exact (mem_radical_iff_ker_polarBilin_and_apply_eq_zero.mp (hrad ▸ hx)).2

/-- There exists `x ∈ LinearMap.ker q.polarBilin` with `q x = 1` if and only if the image
`q '' (LinearMap.ker q.polarBilin : Set V)` equals `Set.univ`. -/
theorem exists_mem_ker_polarBilin_eq_one_iff_image_eq_univ {q : QuadraticForm (ZMod 2) V} :
    (∃ x ∈ LinearMap.ker q.polarBilin, q x = 1) ↔
      q '' (LinearMap.ker q.polarBilin : Set V) = Set.univ := by
  constructor
  · rintro ⟨x, hx, hqx⟩
    ext a
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_univ, iff_true]
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · exact ⟨0, zero_mem _, map_zero q⟩
    · exact ⟨x, hx, hqx⟩
  · intro huniv
    have h1 : (1 : ZMod 2) ∈ q '' (LinearMap.ker q.polarBilin : Set V) := by
      rw [huniv]; trivial
    rcases h1 with ⟨x, hx, hqx⟩
    exact ⟨x, hx, hqx⟩

/-- **Polar-radical dichotomy (element form).** Either `q` vanishes on every element of
`LinearMap.ker q.polarBilin`, or some element of `LinearMap.ker q.polarBilin` has norm `1`. -/
theorem forall_mem_ker_polarBilin_eq_zero_or_exists_eq_one (q : QuadraticForm (ZMod 2) V) :
    (∀ x ∈ LinearMap.ker q.polarBilin, q x = 0) ∨
      (∃ x ∈ LinearMap.ker q.polarBilin, q x = 1) := by
  by_cases h : ∀ x ∈ LinearMap.ker q.polarBilin, q x = 0
  · exact Or.inl h
  · push Not at h
    rcases h with ⟨x, hx, hne⟩
    rcases zmod2_eq_zero_or_one (q x) with h0 | h1
    · exact absurd h0 hne
    · exact Or.inr ⟨x, hx, h1⟩

/-- **Polar-radical dichotomy (image form).** For every quadratic form `q` over `ZMod 2`, the image
`q '' (LinearMap.ker q.polarBilin : Set V)` is either `{0}` or `Set.univ`. -/
theorem image_ker_polarBilin_dichotomy (q : QuadraticForm (ZMod 2) V) :
    q '' (LinearMap.ker q.polarBilin : Set V) = {0} ∨
      q '' (LinearMap.ker q.polarBilin : Set V) = Set.univ := by
  rcases q.forall_mem_ker_polarBilin_eq_zero_or_exists_eq_one with h0 | h1
  · exact Or.inl (forall_mem_ker_polarBilin_eq_zero_iff_image_eq_singleton.mp h0)
  · exact Or.inr (exists_mem_ker_polarBilin_eq_one_iff_image_eq_univ.mp h1)

/-- On a finite-dimensional `ZMod 2`-space, if `∃ x ∈ LinearMap.ker q.polarBilin, q x = 1`, then
`q.radical` has codimension `1` in `LinearMap.ker q.polarBilin`. -/
theorem finrank_radical_add_one_eq_finrank_ker_polarBilin [FiniteDimensional (ZMod 2) V]
    {q : QuadraticForm (ZMod 2) V} (h : ∃ x ∈ LinearMap.ker q.polarBilin, q x = 1) :
    Module.finrank (ZMod 2) q.radical + 1 =
      Module.finrank (ZMod 2) (LinearMap.ker q.polarBilin) := by
  rcases h with ⟨x, hx, hqx⟩
  have hsurj : Function.Surjective q.kerPolarLinearMap := fun a ↦ by
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨⟨x, hx⟩, hqx⟩
  have hrange : LinearMap.range q.kerPolarLinearMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker q.kerPolarLinearMap
  have htop : Module.finrank (ZMod 2) (LinearMap.range q.kerPolarLinearMap) = 1 := by
    rw [hrange, finrank_top, Module.finrank_self]
  have hker : Module.finrank (ZMod 2) (LinearMap.ker q.kerPolarLinearMap) =
      Module.finrank (ZMod 2) q.radical := by
    rw [← q.map_ker_kerPolarLinearMap]
    exact ((LinearMap.ker q.kerPolarLinearMap).equivMapOfInjective _
      (LinearMap.ker q.polarBilin).injective_subtype).finrank_eq
  omega

end PolarAndRadical

/-! ### 3. Isometry invariance -/

section IsometryInvariance

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
  {q : QuadraticForm (ZMod 2) V} {q' : QuadraticForm (ZMod 2) W}

private lemma polarBilin_isometryEquiv_apply (φ : q.IsometryEquiv q') (x y : V) :
    q'.polarBilin (φ x) (φ y) = q.polarBilin x y := by
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add φ, φ.map_app]

/-- A quadratic isometry equivalence maps `LinearMap.ker q.polarBilin` onto
`LinearMap.ker q'.polarBilin`. -/
@[simp]
theorem map_ker_polarBilin (φ : q.IsometryEquiv q') :
    (LinearMap.ker q.polarBilin).map φ.toLinearEquiv.toLinearMap =
      LinearMap.ker q'.polarBilin := by
  ext w
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply,
    LinearEquiv.coe_toLinearMap, QuadraticMap.IsometryEquiv.coe_toLinearEquiv]
  constructor
  · rintro ⟨x, hx, rfl⟩ y
    obtain ⟨u, rfl⟩ := (φ : V ≃ₗ[ZMod 2] W).surjective y
    rw [QuadraticMap.IsometryEquiv.coe_toLinearEquiv, polarBilin_isometryEquiv_apply, hx]
  · intro hw
    refine ⟨φ.symm w, fun x ↦ ?_, φ.apply_symm_apply w⟩
    rw [← polarBilin_isometryEquiv_apply φ, φ.apply_symm_apply, hw]

/-- `QuadraticForm.zmod2GaussSum` is invariant under quadratic isometries. -/
theorem zmod2GaussSum_eq_of_isometryEquiv (φ : q.IsometryEquiv q') :
    q.zmod2GaussSum = q'.zmod2GaussSum := by
  rw [zmod2GaussSum, zmod2GaussSum, ← finsum_comp_equiv φ.toLinearEquiv.toEquiv]
  exact finsum_congr fun x ↦ by simp

/-- `QuadraticForm.zmod2Arf` is invariant under quadratic isometries. -/
theorem zmod2Arf_eq_of_isometryEquiv (φ : q.IsometryEquiv q') :
    q.zmod2Arf = q'.zmod2Arf := by
  rw [zmod2Arf, zmod2Arf, zmod2GaussSum_eq_of_isometryEquiv φ]

/-- The image `q '' (LinearMap.ker q.polarBilin : Set V)` is invariant under quadratic
isometries. -/
theorem image_ker_polarBilin_eq_of_isometryEquiv (φ : q.IsometryEquiv q') :
    q '' (LinearMap.ker q.polarBilin : Set V) =
      q' '' (LinearMap.ker q'.polarBilin : Set W) := by
  rw [← map_ker_polarBilin φ]
  ext a
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
    QuadraticMap.IsometryEquiv.coe_toLinearEquiv]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨φ x, ⟨x, hx, rfl⟩, φ.map_app x⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (φ.map_app x).symm⟩

/-- The dimension of `LinearMap.ker q.polarBilin` is invariant under quadratic isometries. -/
theorem finrank_ker_polarBilin_eq_of_isometryEquiv (φ : q.IsometryEquiv q') :
    Module.finrank (ZMod 2) (LinearMap.ker q.polarBilin) =
      Module.finrank (ZMod 2) (LinearMap.ker q'.polarBilin) := by
  rw [← map_ker_polarBilin φ, LinearEquiv.finrank_map_eq]

/-- The dimension of `q.radical` is invariant under quadratic isometries. -/
theorem finrank_radical_eq_of_isometryEquiv (φ : q.IsometryEquiv q') :
    Module.finrank (ZMod 2) q.radical = Module.finrank (ZMod 2) q'.radical :=
  QuadraticMap.Equivalent.rank_radical_eq ⟨φ⟩

end IsometryInvariance

/-! ### 4. Dieudonné's symplectic-radical formula and defective Gauss-sum vanishing -/

section DieudonneFormula

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private lemma zmod2Sign_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod2Sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℤ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℤ) ^ (f i).val := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zmod2Sign_add, ih]

/-- **Binary plane exponential sum identity.** For all `a, b : ZMod 2`, summing
`(-1 : ℤ) ^ (u * a + v * b + u * v).val` over `u, v : ZMod 2` yields
`(-1 : ℤ) ^ (a * b).val * 2`. -/
theorem zmod2BinaryGaussSum_eq (a b : ZMod 2) :
    (∑ u : ZMod 2, ∑ v : ZMod 2, (-1 : ℤ) ^ (u * a + v * b + u * v).val) =
      (-1 : ℤ) ^ (a * b).val * 2 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma map_sum_of_polarBilin_eq_zero {q : QuadraticForm (ZMod 2) V} {ι : Type*}
    (s : Finset ι) (v : ι → V)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q.polarBilin (v i) (v j) = 0) :
    q (∑ i ∈ s, v i) = ∑ i ∈ s, q (v i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, QuadraticMap.map_add q,
      ih (fun i hi j hj hij ↦ horth i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij)]
    have hp : QuadraticMap.polar q (v a) (∑ i ∈ s, v i) = 0 := by
      rw [← QuadraticMap.polarBilin_apply_apply, map_sum]
      exact Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_insert_self a s) i
        (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [hp, add_zero]

private def planeRadCoordEquiv (k d : ℕ) :
    ((Fin k → ZMod 2 × ZMod 2) × (Fin d → ZMod 2)) ≃
      (((Fin k ⊕ Fin k) ⊕ Fin d) → ZMod 2) where
  toFun p := Sum.elim (Sum.elim (fun i ↦ (p.1 i).1) (fun i ↦ (p.1 i).2)) p.2
  invFun g := (fun i ↦ (g (.inl (.inl i)), g (.inl (.inr i))), fun l ↦ g (.inr l))
  left_inv p := by ext <;> rfl
  right_inv g := by
    ext u
    rcases u with (i | i) | l <;> rfl

/-- **Dieudonné's Gauss-sum formula.** Given a symplectic-radical basis `(e, f, h)` of
`(V, q.polarBilin)` with parameters `(k, d)`, if `q` vanishes on `LinearMap.ker q.polarBilin`,
then `q.zmod2GaussSum = (-1 : ℤ) ^ (∑ i : Fin k, q (e i) * q (f i)).val * (2 : ℤ) ^ (k + d)`. -/
theorem zmod2GaussSum_eq_of_isSymplecticRadicalBasis_of_ker_eq_zero
    {q : QuadraticForm (ZMod 2) V} {k d : ℕ} {e f : Fin k → V} {h : Fin d → V}
    (hb : LinearMap.BilinForm.IsSymplecticRadicalBasis q.polarBilin e f h)
    (hker : ∀ x ∈ LinearMap.ker q.polarBilin, q x = 0) :
    q.zmod2GaussSum =
      (-1 : ℤ) ^ (∑ i : Fin k, q (e i) * q (f i)).val * (2 : ℤ) ^ (k + d) := by
  let Φ : ((Fin k → ZMod 2 × ZMod 2) × (Fin d → ZMod 2)) ≃ V :=
    (planeRadCoordEquiv k d).trans hb.basis.equivFun.symm.toEquiv
  have hΦ_eval : ∀ (p : Fin k → ZMod 2 × ZMod 2) (c : Fin d → ZMod 2),
      q (Φ (p, c)) = ∑ i : Fin k, ((p i).1 * q (e i) + (p i).2 * q (f i) + (p i).1 * (p i).2) := by
    intro p c
    have hexp : Φ (p, c) =
        (∑ l : Fin d, c l • h l) + ∑ i : Fin k, ((p i).1 • e i + (p i).2 • f i) := by
      change hb.basis.equivFun.symm (planeRadCoordEquiv k d (p, c)) = _
      rw [Module.Basis.equivFun_symm_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
        ← Finset.sum_add_distrib, add_comm]
      simp [planeRadCoordEquiv]
    have hz_ker : (∑ l : Fin d, c l • h l) ∈ LinearMap.ker q.polarBilin :=
      Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (hb.mem_ker l)
    rw [hexp, map_add_of_mem_ker_polarBilin hz_ker, hker _ hz_ker, zero_add]
    rw [map_sum_of_polarBilin_eq_zero Finset.univ (fun i ↦ (p i).1 • e i + (p i).2 • f i)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [QuadraticMap.map_add q, QuadraticMap.map_smul, QuadraticMap.map_smul,
        ← QuadraticMap.polarBilin_apply_apply]
      simp only [smul_eq_mul, zmod2_mul_self, map_smul, LinearMap.smul_apply, hb.apply_e_f_self,
        mul_one]
      ring
    · intro i _ j _ hij
      have hfe : q.polarBilin (f i) (e j) = 0 := by
        rw [hb.apply_f_e q.isAlt_polarBilin_zmod2 i j, ite_eq_right hij.symm]
      simp [hb.apply_e_e, hb.apply_f_f, hb.apply_e_f_of_ne hij, hfe,
        -QuadraticMap.polarBilin_apply_apply]
  rw [zmod2GaussSum, ← finsum_comp_equiv Φ, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  simp_rw [hΦ_eval, zmod2Sign_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]
  have hsum_c : (∑ p : Fin k → ZMod 2 × ZMod 2,
      (2 ^ d) • ∏ i : Fin k,
        (-1 : ℤ) ^ ((p i).1 * q (e i) + (p i).2 * q (f i) + (p i).1 * (p i).2).val) =
      (2 : ℤ) ^ d * ∑ p : Fin k → ZMod 2 × ZMod 2,
        ∏ i : Fin k,
          (-1 : ℤ) ^ ((p i).1 * q (e i) + (p i).2 * q (f i) + (p i).1 * (p i).2).val := by
    simp [Finset.mul_sum]
  rw [hsum_c, ← Fintype.prod_sum (fun (i : Fin k) (uv : ZMod 2 × ZMod 2) ↦
    (-1 : ℤ) ^ (uv.1 * q (e i) + uv.2 * q (f i) + uv.1 * uv.2).val)]
  have hfactor : (∏ i : Fin k, ∑ uv : ZMod 2 × ZMod 2,
      (-1 : ℤ) ^ (uv.1 * q (e i) + uv.2 * q (f i) + uv.1 * uv.2).val) =
      (∏ i : Fin k, (-1 : ℤ) ^ (q (e i) * q (f i)).val) * (2 : ℤ) ^ k := by
    calc
      (∏ i : Fin k, ∑ uv : ZMod 2 × ZMod 2,
          (-1 : ℤ) ^ (uv.1 * q (e i) + uv.2 * q (f i) + uv.1 * uv.2).val)
        = ∏ i : Fin k, ((-1 : ℤ) ^ (q (e i) * q (f i)).val * 2) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Fintype.sum_prod_type, zmod2BinaryGaussSum_eq]
      _ = (∏ i : Fin k, (-1 : ℤ) ^ (q (e i) * q (f i)).val) * (2 : ℤ) ^ k := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hfactor, ← zmod2Sign_sum, pow_add]
  ring

/-- **Dieudonné's symplectic-radical Arf formula.** Given any symplectic-radical basis `(e, f, h)`
of `(V, q.polarBilin)`, if `q` vanishes on `LinearMap.ker q.polarBilin`, then
`q.zmod2Arf = ∑ i : Fin k, q (e i) * q (f i)` (showing in particular that the coordinate sum is
independent of the choice of symplectic-radical basis). -/
theorem zmod2Arf_eq_sum_of_isSymplecticRadicalBasis
    {q : QuadraticForm (ZMod 2) V} {k d : ℕ} {e f : Fin k → V} {h : Fin d → V}
    (hb : LinearMap.BilinForm.IsSymplecticRadicalBasis q.polarBilin e f h)
    (hker : ∀ x ∈ LinearMap.ker q.polarBilin, q x = 0) :
    q.zmod2Arf = ∑ i : Fin k, q (e i) * q (f i) := by
  rw [zmod2Arf, zmod2GaussSum_eq_of_isSymplecticRadicalBasis_of_ker_eq_zero hb hker]
  have hpow : (0 : ℤ) < (2 : ℤ) ^ (k + d) := by positivity
  set s : ZMod 2 := ∑ i : Fin k, q (e i) * q (f i)
  rcases zmod2_eq_zero_or_one s with hs0 | hs1
  · rw [hs0]
    have hval : (-1 : ℤ) ^ (0 : ZMod 2).val = 1 := rfl
    rw [hval, one_mul, ite_eq_right (not_lt.mpr hpow.le)]
  · rw [hs1]
    have hval : (-1 : ℤ) ^ (1 : ZMod 2).val = -1 := rfl
    have hneg : (-1 : ℤ) * (2 : ℤ) ^ (k + d) < 0 := by linarith
    rw [hval, ite_eq_left hneg]

/-- On a finite-dimensional `ZMod 2`-space, if `q` is nonzero somewhere on
`LinearMap.ker q.polarBilin`, then the Gauss sum `q.zmod2GaussSum` vanishes by translation
cancellation. -/
theorem zmod2GaussSum_eq_zero_of_exists_mem_ker_polarBilin_ne_zero
    [FiniteDimensional (ZMod 2) V] {q : QuadraticForm (ZMod 2) V}
    (hx : ∃ x ∈ LinearMap.ker q.polarBilin, q x ≠ 0) :
    q.zmod2GaussSum = 0 := by
  rcases hx with ⟨x₀, hx₀, hne⟩
  have hqx₀ : q x₀ = 1 := by
    rcases zmod2_eq_zero_or_one (q x₀) with h0 | h1
    · exact absurd h0 hne
    · exact h1
  let b := Module.finBasis (ZMod 2) V
  let c₀ := b.equivFun x₀
  have hshift : ∀ c : Fin (Module.finrank (ZMod 2) V) → ZMod 2,
      (-1 : ℤ) ^ (q (b.equivFun.symm (c₀ + c))).val =
        -((-1 : ℤ) ^ (q (b.equivFun.symm c)).val) := fun c ↦ by
    have hc₀ : b.equivFun.symm c₀ = x₀ := b.equivFun.symm_apply_apply x₀
    rw [map_add, hc₀, map_add_of_mem_ker_polarBilin hx₀, hqx₀, zmod2Sign_add]
    have h1 : (-1 : ℤ) ^ (1 : ZMod 2).val = -1 := rfl
    rw [h1, neg_one_mul]
  have hsum : q.zmod2GaussSum =
      ∑ c : Fin (Module.finrank (ZMod 2) V) → ZMod 2,
        (-1 : ℤ) ^ (q (b.equivFun.symm c)).val := by
    rw [zmod2GaussSum, ← finsum_comp_equiv b.equivFun.symm.toEquiv, finsum_eq_sum_of_fintype]
    rfl
  have hneg : q.zmod2GaussSum = -q.zmod2GaussSum := by
    calc
      q.zmod2GaussSum
        = ∑ c : Fin (Module.finrank (ZMod 2) V) → ZMod 2,
            (-1 : ℤ) ^ (q (b.equivFun.symm ((Equiv.addLeft c₀) c))).val := by
          rw [hsum, ← Equiv.sum_comp (Equiv.addLeft c₀)]
      _ = ∑ c : Fin (Module.finrank (ZMod 2) V) → ZMod 2,
            -((-1 : ℤ) ^ (q (b.equivFun.symm c)).val) := by
          refine Finset.sum_congr rfl fun c _ ↦ hshift c
      _ = -q.zmod2GaussSum := by rw [Finset.sum_neg_distrib, ← hsum]
  omega

/-- On a finite-dimensional `ZMod 2`-space, if `q` is nonzero somewhere on
`LinearMap.ker q.polarBilin`, then `q.zmod2Arf = 0`. -/
theorem zmod2Arf_eq_zero_of_exists_mem_ker_polarBilin_ne_zero
    [FiniteDimensional (ZMod 2) V] {q : QuadraticForm (ZMod 2) V}
    (hx : ∃ x ∈ LinearMap.ker q.polarBilin, q x ≠ 0) :
    q.zmod2Arf = 0 := by
  rw [zmod2Arf, zmod2GaussSum_eq_zero_of_exists_mem_ker_polarBilin_ne_zero hx,
    ite_eq_right (lt_irrefl 0)]

end DieudonneFormula

/-! ### 5. Plane normalizations and Janssen's complete classification theorem -/

section Classification

private lemma isSymplecticRadicalBasis_of_span_subset
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} {k d : ℕ}
    {e f e' f' : Fin k → V} {h h' : Fin d → V}
    (hb : LinearMap.BilinForm.IsSymplecticRadicalBasis B e f h)
    (hsub : Set.range (LinearMap.BilinForm.symplecticRadicalFamily e f h) ⊆
      Submodule.span (ZMod 2) (Set.range (LinearMap.BilinForm.symplecticRadicalFamily e' f' h')))
    (hef : ∀ i j : Fin k, B (e' i) (f' j) = if i = j then 1 else 0)
    (hee : ∀ i j : Fin k, B (e' i) (e' j) = 0)
    (hff : ∀ i j : Fin k, B (f' i) (f' j) = 0)
    (hker : ∀ l : Fin d, h' l ∈ LinearMap.ker B) :
    LinearMap.BilinForm.IsSymplecticRadicalBasis B e' f' h' := by
  have : FiniteDimensional (ZMod 2) V := Module.Finite.of_basis hb.basis
  have hspan : Submodule.span (ZMod 2)
      (Set.range (LinearMap.BilinForm.symplecticRadicalFamily e' f' h')) = ⊤ :=
    top_unique (hb.span_eq_top ▸ Submodule.span_le.mpr hsub)
  have hcard : Fintype.card ((Fin k ⊕ Fin k) ⊕ Fin d) = Module.finrank (ZMod 2) V := by
    rw [hb.finrank_eq, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      two_mul]
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge hcard
  exact LinearMap.BilinForm.isSymplecticRadicalBasis_iff.mpr ⟨hli, hspan, hef, hee, hff, hker⟩

/-- **Single-plane normalization on `ZMod 2`-quadratic spaces.** Given any symplectic-radical
basis `(e, f, h)` for `q.polarBilin`, replacing `e i` by `e i + f i` when
`q (e i) = 1 ∧ q (f i) = 0` and `f i` by `e i + f i` when `q (e i) = 0 ∧ q (f i) = 1` yields a
symplectic-radical basis `(e', f', h)` satisfying `q (e' i) = q (f' i) = q (e i) * q (f i)` for
every `i`. -/
theorem isSymplecticRadicalBasis_plane_norm {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {q : QuadraticForm (ZMod 2) V} {k d : ℕ} {e f : Fin k → V} {h : Fin d → V}
    (hb : LinearMap.BilinForm.IsSymplecticRadicalBasis q.polarBilin e f h) :
    let e' : Fin k → V := fun i ↦ if q (e i) = 1 ∧ q (f i) = 0 then e i + f i else e i
    let f' : Fin k → V := fun i ↦ if q (e i) = 0 ∧ q (f i) = 1 then e i + f i else f i
    LinearMap.BilinForm.IsSymplecticRadicalBasis q.polarBilin e' f' h ∧
      ∀ i : Fin k, q (e' i) = q (e i) * q (f i) ∧ q (f' i) = q (e i) * q (f i) := by
  intro e' f'
  have hB := q.isAlt_polarBilin_zmod2
  have hfe_self : ∀ i : Fin k, q.polarBilin (f i) (e i) = 1 := fun i ↦ by
    rw [hb.apply_f_e hB i i, ite_eq_left rfl, CharTwo.neg_eq]
  have hfe_ne : ∀ {i j : Fin k}, i ≠ j → q.polarBilin (f i) (e j) = 0 := fun hij ↦ by
    rw [hb.apply_f_e hB, ite_eq_right hij.symm]
  have hsum_norm : ∀ i : Fin k, q (e i + f i) = q (e i) + q (f i) + 1 := fun i ↦ by
    rw [QuadraticMap.map_add q, ← QuadraticMap.polarBilin_apply_apply, hb.apply_e_f_self]
  have hsub : Set.range (LinearMap.BilinForm.symplecticRadicalFamily e f h) ⊆
      Submodule.span (ZMod 2)
        (Set.range (LinearMap.BilinForm.symplecticRadicalFamily e' f' h)) := by
    rintro _ ⟨(i | i) | l, rfl⟩
    · simp only [LinearMap.BilinForm.symplecticRadicalFamily_inl_inl]
      have he' : e' i ∈ Submodule.span (ZMod 2)
          (Set.range (LinearMap.BilinForm.symplecticRadicalFamily e' f' h)) :=
        Submodule.subset_span ⟨.inl (.inl i), rfl⟩
      have hf' : f' i ∈ Submodule.span (ZMod 2)
          (Set.range (LinearMap.BilinForm.symplecticRadicalFamily e' f' h)) :=
        Submodule.subset_span ⟨.inl (.inr i), rfl⟩
      by_cases hc : q (e i) = 1 ∧ q (f i) = 0
      · have hf_eq : f' i = f i := by simp [f', hc.1]
        have he_eq : e i = e' i + f' i := by
          simp only [e', ite_eq_left hc, hf_eq, add_assoc, zmod2_add_self, add_zero]
        exact he_eq ▸ add_mem he' hf'
      · have he_eq : e' i = e i := ite_eq_right hc
        exact he_eq ▸ he'
    · simp only [LinearMap.BilinForm.symplecticRadicalFamily_inl_inr]
      have he' : e' i ∈ Submodule.span (ZMod 2)
          (Set.range (LinearMap.BilinForm.symplecticRadicalFamily e' f' h)) :=
        Submodule.subset_span ⟨.inl (.inl i), rfl⟩
      have hf' : f' i ∈ Submodule.span (ZMod 2)
          (Set.range (LinearMap.BilinForm.symplecticRadicalFamily e' f' h)) :=
        Submodule.subset_span ⟨.inl (.inr i), rfl⟩
      by_cases hc : q (e i) = 0 ∧ q (f i) = 1
      · have he_eq : e' i = e i := by simp [e', hc.1]
        have hf_eq : f i = e' i + f' i := by
          simp only [f', ite_eq_left hc, he_eq, ← add_assoc, zmod2_add_self, zero_add]
        exact hf_eq ▸ add_mem he' hf'
      · have hf_eq : f' i = f i := ite_eq_right hc
        exact hf_eq ▸ hf'
    · exact Submodule.subset_span ⟨.inr l, rfl⟩
  have hb' : LinearMap.BilinForm.IsSymplecticRadicalBasis q.polarBilin e' f' h := by
    refine isSymplecticRadicalBasis_of_span_subset hb hsub ?_ ?_ ?_ hb.mem_ker
    · intro i j
      by_cases hij : i = j
      · subst hij
        obtain he | he := zmod2_eq_zero_or_one (q (e i)) <;>
          obtain hf | hf := zmod2_eq_zero_or_one (q (f i)) <;>
          simp only [e', f', he, hf, one_ne_zero, zero_ne_one, and_self, and_false, false_and,
            ite_true, ite_false, map_add, LinearMap.add_apply, hb.apply_e_e, hb.apply_f_f,
            hb.apply_e_f_self, add_zero, zero_add]
      · dsimp only [e', f']
        split_ifs <;> simp only [map_add, LinearMap.add_apply, hb.apply_e_e, hb.apply_f_f,
          hb.apply_e_f_of_ne hij, hfe_ne hij, add_zero]
    · intro i j
      by_cases hij : i = j
      · subst hij; exact hB (e' i)
      · dsimp only [e']
        split_ifs <;> simp only [map_add, LinearMap.add_apply, hb.apply_e_e, hb.apply_f_f,
          hb.apply_e_f_of_ne hij, hfe_ne hij, add_zero]
    · intro i j
      by_cases hij : i = j
      · subst hij; exact hB (f' i)
      · dsimp only [f']
        split_ifs <;> simp only [map_add, LinearMap.add_apply, hb.apply_e_e, hb.apply_f_f,
          hb.apply_e_f_of_ne hij, hfe_ne hij, add_zero]
  refine ⟨hb', fun i ↦ ?_⟩
  obtain he | he := zmod2_eq_zero_or_one (q (e i)) <;>
    obtain hf | hf := zmod2_eq_zero_or_one (q (f i)) <;>
    simp [e', f', hsum_norm, he, hf, CharTwo.add_self_eq_zero]

/-- Existential form of single-plane normalization for a symplectic-radical basis of `q.polarBilin`
over `ZMod 2`. -/
theorem exists_isSymplecticRadicalBasis_apply_eq_mul {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {q : QuadraticForm (ZMod 2) V} {k d : ℕ} {e f : Fin k → V} {h : Fin d → V}
    (hb : LinearMap.BilinForm.IsSymplecticRadicalBasis q.polarBilin e f h) :
    ∃ e' f' : Fin k → V,
      LinearMap.BilinForm.IsSymplecticRadicalBasis q.polarBilin e' f' h ∧
        ∀ i : Fin k, q (e' i) = q (e i) * q (f i) ∧ q (f' i) = q (e i) * q (f i) :=
  ⟨_, _, (isSymplecticRadicalBasis_plane_norm hb).1, (isSymplecticRadicalBasis_plane_norm hb).2⟩

private lemma cancel_anisotropic_plane_pair {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {q : QuadraticForm (ZMod 2) V} {k d : ℕ} {e f : Fin k → V} {h : Fin d → V}
    (hb : LinearMap.BilinForm.IsSymplecticRadicalBasis q.polarBilin e f h)
    (heq : ∀ r : Fin k, q (e r) = q (f r))
    {i j : Fin k} (hij : i ≠ j) (hi1 : q (e i) = 1) (hj1 : q (e j) = 1) :
    ∃ e' f' : Fin k → V,
      LinearMap.BilinForm.IsSymplecticRadicalBasis q.polarBilin e' f' h ∧
        (∀ r : Fin k, q (e' r) = q (f' r)) ∧
        q (e' i) = 0 ∧ q (e' j) = 0 ∧
        (∀ r : Fin k, r ≠ i → r ≠ j → q (e' r) = q (e r)) := by
  classical
  let e' : Fin k → V := fun r ↦
    if r = i then e i + e j else if r = j then e j + f i + f j else e r
  let f' : Fin k → V := fun r ↦
    if r = i then e i + e j + f i else if r = j then f i + f j else f r
  have hB := q.isAlt_polarBilin_zmod2
  have hfe : ∀ a b : Fin k, q.polarBilin (f a) (e b) = if b = a then 1 else 0 := fun a b ↦ by
    rw [hb.apply_f_e hB a b]
    split_ifs <;> simp [CharTwo.neg_eq]
  have hji : j ≠ i := hij.symm
  have hsub : Set.range (LinearMap.BilinForm.symplecticRadicalFamily e f h) ⊆
      Submodule.span (ZMod 2)
        (Set.range (LinearMap.BilinForm.symplecticRadicalFamily e' f' h)) := by
    let S := Submodule.span (ZMod 2)
      (Set.range (LinearMap.BilinForm.symplecticRadicalFamily e' f' h))
    have he'_mem : ∀ r : Fin k, e' r ∈ S := fun r ↦ Submodule.subset_span ⟨.inl (.inl r), rfl⟩
    have hf'_mem : ∀ r : Fin k, f' r ∈ S := fun r ↦ Submodule.subset_span ⟨.inl (.inr r), rfl⟩
    have hei : e' i = e i + e j := ite_eq_left rfl
    have hfi : f' i = e i + e j + f i := ite_eq_left rfl
    have hej : e' j = e j + f i + f j := by simp [e', hji]
    have hfj : f' j = f i + f j := by simp [f', hji]
    have h_fi_S : f i ∈ S := by
      have h1 : e' i + f' i = f i := by
        rw [hei, hfi, ← add_assoc (e i + e j), zmod2_add_self, zero_add]
      exact h1 ▸ add_mem (he'_mem i) (hf'_mem i)
    have h_fj_S : f j ∈ S := by
      have h1 : f i + f' j = f j := by
        rw [hfj, ← add_assoc, zmod2_add_self, zero_add]
      exact h1 ▸ add_mem h_fi_S (hf'_mem j)
    have h_ej_S : e j ∈ S := by
      have h1 : e' j + f' j = e j := by
        rw [hej, hfj, add_assoc (e j) (f i) (f j), add_assoc (e j), zmod2_add_self, add_zero]
      exact h1 ▸ add_mem (he'_mem j) (hf'_mem j)
    have h_ei_S : e i ∈ S := by
      have h1 : e' i + e j = e i := by
        rw [hei, add_assoc, zmod2_add_self, add_zero]
      exact h1 ▸ add_mem (he'_mem i) h_ej_S
    rintro _ ⟨(r | r) | l, rfl⟩
    · simp only [LinearMap.BilinForm.symplecticRadicalFamily_inl_inl]
      by_cases hri : r = i
      · exact hri ▸ h_ei_S
      · by_cases hrj : r = j
        · exact hrj ▸ h_ej_S
        · have her : e' r = e r := by simp [e', hri, hrj]
          exact her ▸ he'_mem r
    · simp only [LinearMap.BilinForm.symplecticRadicalFamily_inl_inr]
      by_cases hri : r = i
      · exact hri ▸ h_fi_S
      · by_cases hrj : r = j
        · exact hrj ▸ h_fj_S
        · have hfr : f' r = f r := by simp [f', hri, hrj]
          exact hfr ▸ hf'_mem r
    · exact Submodule.subset_span ⟨.inr l, rfl⟩
  have hb' : LinearMap.BilinForm.IsSymplecticRadicalBasis q.polarBilin e' f' h := by
    refine isSymplecticRadicalBasis_of_span_subset hb hsub ?_ ?_ ?_ hb.mem_ker
    · intro a b
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j
      all_goals try exact absurd (hai.symm.trans haj) hij
      all_goals try exact absurd (hbi.symm.trans hbj) hij
      all_goals
        simp only [e', f', hai, haj, hbi, hbj, ite_true, ite_false, map_add,
          LinearMap.add_apply, hb.apply_e_e, hb.apply_f_f, hb.apply_e_f, hfe, hij, hji,
          add_zero, zero_add, CharTwo.add_self_eq_zero]
      rw [ite_eq_right (Ne.symm hbj), add_zero]
    · intro a b
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j
      all_goals try exact absurd (hai.symm.trans haj) hij
      all_goals try exact absurd (hbi.symm.trans hbj) hij
      all_goals
        simp only [e', hai, haj, hbi, hbj, ite_true, ite_false, map_add,
          LinearMap.add_apply, hb.apply_e_e, hb.apply_f_f, hb.apply_e_f, hfe, hij, hji,
          add_zero, zero_add, CharTwo.add_self_eq_zero]
    · intro a b
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j
      all_goals try exact absurd (hai.symm.trans haj) hij
      all_goals try exact absurd (hbi.symm.trans hbj) hij
      all_goals
        simp only [f', hai, haj, hbi, hbj, ite_true, ite_false, map_add,
          LinearMap.add_apply, hb.apply_e_e, hb.apply_f_f, hb.apply_e_f, hfe, hij, hji,
          add_zero, zero_add, CharTwo.add_self_eq_zero]
      · rw [ite_eq_right (Ne.symm hbi), ite_eq_right (Ne.symm hbj), add_zero]
      · rw [ite_eq_right (Ne.symm hai), ite_eq_right (Ne.symm haj), add_zero]
  have hfi1 : q (f i) = 1 := (heq i).symm.trans hi1
  have hfj1 : q (f j) = 1 := (heq j).symm.trans hj1
  have hq_ei : q (e' i) = 0 := by
    change q (if i = i then e i + e j else _) = 0
    rw [ite_eq_left rfl, QuadraticMap.map_add q, ← QuadraticMap.polarBilin_apply_apply,
      hb.apply_e_e, hi1, hj1]
    decide
  have hq_fi : q (f' i) = 0 := by
    have hdef : f' i = (e i + e j) + f i := ite_eq_left rfl
    have heiej : q (e i + e j) = 0 := by simpa [e'] using hq_ei
    rw [hdef, QuadraticMap.map_add q, ← QuadraticMap.polarBilin_apply_apply, heiej, hfi1,
      map_add, LinearMap.add_apply, hb.apply_e_f_self, hb.apply_e_f_of_ne hji]
    decide
  have hq_fj : q (f' j) = 0 := by
    have hdef : f' j = f i + f j := by simp [f', hji]
    rw [hdef, QuadraticMap.map_add q, ← QuadraticMap.polarBilin_apply_apply, hb.apply_f_f,
      hfi1, hfj1]
    decide
  have hq_ej : q (e' j) = 0 := by
    have hdef : e' j = e j + (f i + f j) := by simp [e', hji, add_assoc]
    have hfifj : q (f i + f j) = 0 := by simpa [f', hji] using hq_fj
    rw [hdef, QuadraticMap.map_add q, ← QuadraticMap.polarBilin_apply_apply, hj1, hfifj,
      map_add, hb.apply_e_f_self, hb.apply_e_f_of_ne hji]
    decide
  refine ⟨e', f', hb', fun r ↦ ?_, hq_ei, hq_ej, fun r hri hrj ↦ by simp [e', hri, hrj]⟩
  by_cases hri : r = i
  · rw [hri, hq_ei, hq_fi]
  · by_cases hrj : r = j
    · rw [hrj, hq_ej, hq_fj]
    · simp [e', f', hri, hrj, heq r]

private lemma reduce_anisotropic_planes_aux {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {q : QuadraticForm (ZMod 2) V} {k d : ℕ} {h : Fin d → V} :
    ∀ (m : ℕ) (e f : Fin k → V),
      LinearMap.BilinForm.IsSymplecticRadicalBasis q.polarBilin e f h →
      (∀ r : Fin k, q (e r) = q (f r)) →
      (Finset.univ.filter fun r : Fin k ↦ q (e r) = 1).card = m →
      ∃ e' f' : Fin k → V,
        LinearMap.BilinForm.IsSymplecticRadicalBasis q.polarBilin e' f' h ∧
          (∀ r : Fin k, q (e' r) = q (f' r)) ∧
          (Finset.univ.filter fun r : Fin k ↦ q (e' r) = 1).card ≤ 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro e f hb heq hcard
    by_cases hm : m ≤ 1
    · exact ⟨e, f, hb, heq, hcard ▸ hm⟩
    · have h1lt : 1 < (Finset.univ.filter fun r : Fin k ↦ q (e r) = 1).card := by omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h1lt
      have hi1 : q (e i) = 1 := (Finset.mem_filter.mp hi).2
      have hj1 : q (e j) = 1 := (Finset.mem_filter.mp hj).2
      obtain ⟨e₁, f₁, hb₁, heq₁, h0i, h0j, hrest⟩ :=
        cancel_anisotropic_plane_pair hb heq hij hi1 hj1
      let S₀ := Finset.univ.filter fun r : Fin k ↦ q (e r) = 1
      let S₁ := Finset.univ.filter fun r : Fin k ↦ q (e₁ r) = 1
      have hS_eq : S₁ = (S₀.erase i).erase j := by
        ext r
        simp only [S₁, S₀, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hr1
          have hri : r ≠ i := fun h ↦ by rw [h, h0i] at hr1; exact zero_ne_one hr1
          have hrj : r ≠ j := fun h ↦ by rw [h, h0j] at hr1; exact zero_ne_one hr1
          exact ⟨hrj, hri, (hrest r hri hrj).symm.trans hr1⟩
        · rintro ⟨hrj, hri, hr1⟩
          exact (hrest r hri hrj).trans hr1
      have hj_erase : j ∈ S₀.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      have hcard₁ : S₁.card + 2 = m := by
        rw [hS_eq, Finset.card_erase_of_mem hj_erase, Finset.card_erase_of_mem hi]
        have hpos : 2 ≤ S₀.card := by dsimp [S₀]; omega
        dsimp [S₀] at hpos ⊢
        omega
      exact ih S₁.card (by omega) e₁ f₁ hb₁ heq₁ rfl

/-- **Canonical symplectic-radical normalization when `q` vanishes on `ker q.polarBilin`.** -/
theorem exists_normalized_isSymplecticRadicalBasis_of_ker_eq_zero
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    {q : QuadraticForm (ZMod 2) V} (hker : ∀ x ∈ LinearMap.ker q.polarBilin, q x = 0) :
    ∃ (k d : ℕ) (e f : Fin k → V) (h : Fin d → V),
      LinearMap.BilinForm.IsSymplecticRadicalBasis q.polarBilin e f h ∧
        (∀ l : Fin d, q (h l) = 0) ∧
        (∀ i : Fin k, q (e i) = (if (i : ℕ) = 0 then q.zmod2Arf else 0) ∧
          q (f i) = (if (i : ℕ) = 0 then q.zmod2Arf else 0)) := by
  obtain ⟨k, d, e₀, f₀, h, hb₀⟩ :=
    LinearMap.BilinForm.IsAlt.exists_isSymplecticRadicalBasis q.isAlt_polarBilin_zmod2
  obtain ⟨e₁, f₁, hb₁, hnorm₁⟩ := exists_isSymplecticRadicalBasis_apply_eq_mul hb₀
  obtain ⟨e₂, f₂, hb₂, heq₂, hle1⟩ := reduce_anisotropic_planes_aux
    (Finset.univ.filter fun r : Fin k ↦ q (e₁ r) = 1).card e₁ f₁ hb₁
    (fun r ↦ (hnorm₁ r).1.trans (hnorm₁ r).2.symm) rfl
  have hh0 : ∀ l : Fin d, q (h l) = 0 := fun l ↦ hker (h l) (hb₂.mem_ker l)
  let S := Finset.univ.filter fun r : Fin k ↦ q (e₂ r) = 1
  have hS_cases : S.card = 0 ∨ S.card = 1 := by
    have hle : S.card ≤ 1 := hle1
    omega
  rcases hS_cases with hS0 | hScard1
  · have hall0 : ∀ i : Fin k, q (e₂ i) = 0 := fun i ↦ by
      rcases zmod2_eq_zero_or_one (q (e₂ i)) with h0 | h1
      · exact h0
      · have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
        rw [Finset.card_eq_zero.mp hS0] at hmem
        exact absurd hmem (Finset.notMem_empty i)
    have harf0 : q.zmod2Arf = 0 := by
      rw [zmod2Arf_eq_sum_of_isSymplecticRadicalBasis hb₂ hker]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hall0 i, zero_mul]
    refine ⟨k, d, e₂, f₂, h, hb₂, hh0, fun i ↦ ?_⟩
    rw [harf0, ite_self, ← heq₂ i, hall0 i]
    exact ⟨rfl, rfl⟩
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hScard1
    have hk_pos : 0 < k := Fin.pos i₀
    let z₀ : Fin k := ⟨0, hk_pos⟩
    let σ : Fin k ≃ Fin k := Equiv.swap i₀ z₀
    let e₃ : Fin k → V := e₂ ∘ σ
    let f₃ : Fin k → V := f₂ ∘ σ
    have hsub₃ : Set.range (LinearMap.BilinForm.symplecticRadicalFamily e₂ f₂ h) ⊆
        Submodule.span (ZMod 2)
          (Set.range (LinearMap.BilinForm.symplecticRadicalFamily e₃ f₃ h)) := by
      rintro _ ⟨(i | i) | l, rfl⟩
      · exact Submodule.subset_span ⟨.inl (.inl (σ.symm i)), by simp [e₃]⟩
      · exact Submodule.subset_span ⟨.inl (.inr (σ.symm i)), by simp [f₃]⟩
      · exact Submodule.subset_span ⟨.inr l, rfl⟩
    have hb₃ : LinearMap.BilinForm.IsSymplecticRadicalBasis q.polarBilin e₃ f₃ h := by
      refine isSymplecticRadicalBasis_of_span_subset hb₂ hsub₃ ?_ ?_ ?_ hb₂.mem_ker
      · intro i j; simp [e₃, f₃, hb₂.apply_e_f, σ.injective.eq_iff]
      · intro i j; exact hb₂.apply_e_e (σ i) (σ j)
      · intro i j; exact hb₂.apply_f_f (σ i) (σ j)
    have hi₀_mem : i₀ ∈ S := by rw [hi₀]; exact Finset.mem_singleton_self i₀
    have hi₀1 : q (e₂ i₀) = 1 := (Finset.mem_filter.mp hi₀_mem).2
    have hne_i₀ : ∀ r : Fin k, r ≠ i₀ → q (e₂ r) = 0 := fun r hr ↦ by
      rcases zmod2_eq_zero_or_one (q (e₂ r)) with h0 | h1
      · exact h0
      · have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, h1⟩
        rw [hi₀, Finset.mem_singleton] at hmem
        exact absurd hmem hr
    have he₃_val : ∀ i : Fin k, q (e₃ i) = if (i : ℕ) = 0 then 1 else 0 := fun i ↦ by
      by_cases hi0 : i = z₀
      · subst hi0
        have hval0 : (z₀ : ℕ) = 0 := rfl
        rw [ite_eq_left hval0]
        simpa [e₃, σ] using hi₀1
      · have hval_ne : (i : ℕ) ≠ 0 := fun hv ↦ hi0 (Fin.ext hv)
        rw [ite_eq_right hval_ne]
        have hσ_ne : σ i ≠ i₀ := by
          intro hcon
          have h1 := σ.injective (hcon.trans (Equiv.swap_apply_right i₀ z₀).symm)
          exact hi0 h1
        exact hne_i₀ (σ i) hσ_ne
    have harf1 : q.zmod2Arf = 1 := by
      rw [zmod2Arf_eq_sum_of_isSymplecticRadicalBasis hb₃ hker]
      rw [Finset.sum_eq_single z₀]
      · have hez : q (e₃ z₀) = 1 := by rw [he₃_val z₀]; rfl
        have hfz : q (f₃ z₀) = 1 := (heq₂ (σ z₀)).symm.trans hez
        rw [hez, hfz, mul_one]
      · intro i _ hne
        have hv : (i : ℕ) ≠ 0 := fun hv ↦ hne (Fin.ext hv)
        rw [he₃_val i, ite_eq_right hv, zero_mul]
      · intro hz; exact absurd (Finset.mem_univ z₀) hz
    refine ⟨k, d, e₃, f₃, h, hb₃, hh0, fun i ↦ ?_⟩
    rw [harf1]
    exact ⟨he₃_val i, (heq₂ (σ i)).symm.trans (he₃_val i)⟩

/-- **Canonical symplectic-radical normalization when `∃ x ∈ ker q.polarBilin, q x = 1`.** -/
theorem exists_normalized_isSymplecticRadicalBasis_of_exists_ker_eq_one
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    {q : QuadraticForm (ZMod 2) V} (hex : ∃ x ∈ LinearMap.ker q.polarBilin, q x = 1) :
    ∃ (k d : ℕ) (e f : Fin k → V) (h : Fin d → V),
      LinearMap.BilinForm.IsSymplecticRadicalBasis q.polarBilin e f h ∧
        (∀ i : Fin k, q (e i) = 0 ∧ q (f i) = 0) ∧
        (∀ l : Fin d, q (h l) = if (l : ℕ) = 0 then 1 else 0) := by
  obtain ⟨k, d, e₀, f₀, h₀, hb₀⟩ :=
    LinearMap.BilinForm.IsAlt.exists_isSymplecticRadicalBasis q.isAlt_polarBilin_zmod2
  obtain ⟨e₁, f₁, hb₁, hnorm₁⟩ := exists_isSymplecticRadicalBasis_apply_eq_mul hb₀
  have hB := q.isAlt_polarBilin_zmod2
  have hd_eq : Module.finrank (ZMod 2) (LinearMap.ker q.polarBilin) = d := hb₁.finrank_ker_eq hB
  have hrad_codim := finrank_radical_add_one_eq_finrank_ker_polarBilin hex
  have hd_pos : 0 < d := by omega
  rcases hex with ⟨x₀, hx₀, hqx₀⟩
  let bRad : Module.Basis (Fin (Module.finrank (ZMod 2) q.radical)) (ZMod 2) q.radical :=
    Module.finBasis (ZMod 2) q.radical
  have hrad_dim : Module.finrank (ZMod 2) q.radical = d - 1 := by omega
  let bRad' : Module.Basis (Fin (d - 1)) (ZMod 2) q.radical := bRad.reindex (finCongr hrad_dim)
  let h₂ : Fin d → V := fun l ↦
    if hl : (l : ℕ) = 0 then x₀ else (bRad' ⟨l.val - 1, by omega⟩ : V)
  have hh₂_ker : ∀ l : Fin d, h₂ l ∈ LinearMap.ker q.polarBilin := fun l ↦ by
    dsimp only [h₂]
    split_ifs with hl
    · exact hx₀
    · exact (mem_radical_iff_ker_polarBilin_and_apply_eq_zero.mp (bRad' _).property).1
  have hh₂_val : ∀ l : Fin d, q (h₂ l) = if (l : ℕ) = 0 then 1 else 0 := fun l ↦ by
    by_cases hl : (l : ℕ) = 0
    · simp [h₂, hl, hqx₀]
    · simp only [h₂, hl, dite_false, ite_false]
      exact (mem_radical_iff_ker_polarBilin_and_apply_eq_zero.mp (bRad' _).property).2
  have hker_sub_span_h₂ : (LinearMap.ker q.polarBilin : Set V) ⊆
      Submodule.span (ZMod 2) (Set.range h₂) := by
    intro y hy
    let z : V := y + q y • x₀
    have hz_ker : z ∈ LinearMap.ker q.polarBilin :=
      add_mem hy (Submodule.smul_mem _ _ hx₀)
    have hz_rad : z ∈ q.radical := by
      rw [mem_radical_iff_ker_polarBilin_and_apply_eq_zero]
      refine ⟨hz_ker, ?_⟩
      rw [map_add_of_mem_ker_polarBilin hy, QuadraticMap.map_smul, smul_eq_mul, zmod2_mul_self,
        hqx₀, mul_one, CharTwo.add_self_eq_zero]
    have hz_span : z ∈ Submodule.span (ZMod 2) (Set.range h₂) := by
      have hz_eq := (bRad'.sum_repr ⟨z, hz_rad⟩).symm
      have hcoe := congrArg q.radical.subtype hz_eq
      rw [map_sum] at hcoe
      change z = _ at hcoe
      rw [hcoe]
      refine Submodule.sum_mem _ fun m _ ↦ ?_
      rw [map_smul, Submodule.subtype_apply]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m.val + 1, by omega⟩, ?_⟩)
      simp [h₂]
    have hx₀_span : x₀ ∈ Submodule.span (ZMod 2) (Set.range h₂) :=
      Submodule.subset_span ⟨⟨0, hd_pos⟩, by simp [h₂]⟩
    have hy_eq : y = q y • x₀ + z := by
      dsimp [z]
      rw [add_left_comm, zmod2_add_self, add_zero]
    exact hy_eq ▸ add_mem (Submodule.smul_mem _ _ hx₀_span) hz_span
  let z₀ : Fin d := ⟨0, hd_pos⟩
  let e₂ : Fin k → V := fun i ↦ e₁ i + q (e₁ i) • h₂ z₀
  let f₂ : Fin k → V := fun i ↦ f₁ i + q (f₁ i) • h₂ z₀
  have hsub₂ : Set.range (LinearMap.BilinForm.symplecticRadicalFamily e₁ f₁ h₀) ⊆
      Submodule.span (ZMod 2)
        (Set.range (LinearMap.BilinForm.symplecticRadicalFamily e₂ f₂ h₂)) := by
    let S := Submodule.span (ZMod 2)
      (Set.range (LinearMap.BilinForm.symplecticRadicalFamily e₂ f₂ h₂))
    have hh₂_S : ∀ l : Fin d, h₂ l ∈ S := fun l ↦ Submodule.subset_span ⟨.inr l, rfl⟩
    have hspan_h₂_le : Submodule.span (ZMod 2) (Set.range h₂) ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact hh₂_S l
    rintro _ ⟨(i | i) | l, rfl⟩
    · simp only [LinearMap.BilinForm.symplecticRadicalFamily_inl_inl]
      have he_eq : e₁ i = e₂ i + q (e₁ i) • h₂ z₀ := by
        dsimp [e₂]
        rw [add_assoc, zmod2_add_self, add_zero]
      exact he_eq ▸ add_mem (Submodule.subset_span ⟨.inl (.inl i), rfl⟩)
        (Submodule.smul_mem _ _ (hh₂_S z₀))
    · simp only [LinearMap.BilinForm.symplecticRadicalFamily_inl_inr]
      have hf_eq : f₁ i = f₂ i + q (f₁ i) • h₂ z₀ := by
        dsimp [f₂]
        rw [add_assoc, zmod2_add_self, add_zero]
      exact hf_eq ▸ add_mem (Submodule.subset_span ⟨.inl (.inr i), rfl⟩)
        (Submodule.smul_mem _ _ (hh₂_S z₀))
    · exact hspan_h₂_le (hker_sub_span_h₂ (hb₁.mem_ker l))
  have hz₀_ker : h₂ z₀ ∈ LinearMap.ker q.polarBilin := hh₂_ker z₀
  have hz₀_left : ∀ x : V, q.polarBilin (h₂ z₀) x = 0 := fun x ↦
    LinearMap.congr_fun (LinearMap.mem_ker.mp hz₀_ker) x
  have hz₀_right : ∀ x : V, q.polarBilin x (h₂ z₀) = 0 := fun x ↦
    hB.isRefl _ _ (hz₀_left x)
  have hb₂ : LinearMap.BilinForm.IsSymplecticRadicalBasis q.polarBilin e₂ f₂ h₂ := by
    refine isSymplecticRadicalBasis_of_span_subset hb₁ hsub₂ ?_ ?_ ?_ hh₂_ker
    · intro i j; simp [e₂, f₂, hz₀_left, hz₀_right, hb₁.apply_e_f,
        -QuadraticMap.polarBilin_apply_apply]
    · intro i j; simp [e₂, hz₀_left, hz₀_right, hb₁.apply_e_e,
        -QuadraticMap.polarBilin_apply_apply]
    · intro i j; simp [f₂, hz₀_left, hz₀_right, hb₁.apply_f_f,
        -QuadraticMap.polarBilin_apply_apply]
  have hz₀_norm : q (h₂ z₀) = 1 := by simpa [z₀] using hh₂_val z₀
  refine ⟨k, d, e₂, f₂, h₂, hb₂, fun i ↦ ⟨?_, ?_⟩, hh₂_val⟩
  · dsimp only [e₂]
    rw [add_comm, map_add_of_mem_ker_polarBilin (Submodule.smul_mem _ _ hz₀_ker),
      QuadraticMap.map_smul, smul_eq_mul, zmod2_mul_self, hz₀_norm, mul_one,
      CharTwo.add_self_eq_zero]
  · dsimp only [f₂]
    rw [add_comm, map_add_of_mem_ker_polarBilin (Submodule.smul_mem _ _ hz₀_ker),
      QuadraticMap.map_smul, smul_eq_mul, zmod2_mul_self, hz₀_norm, mul_one,
      CharTwo.add_self_eq_zero]

private noncomputable def isometryEquivOfSymplecticRadicalBasis
    {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    {q : QuadraticForm (ZMod 2) V} {q' : QuadraticForm (ZMod 2) W}
    {k d : ℕ} {e f : Fin k → V} {h : Fin d → V} {e' f' : Fin k → W} {h' : Fin d → W}
    (hb : LinearMap.BilinForm.IsSymplecticRadicalBasis q.polarBilin e f h)
    (hb' : LinearMap.BilinForm.IsSymplecticRadicalBasis q'.polarBilin e' f' h')
    (he : ∀ i : Fin k, q (e i) = q' (e' i))
    (hf : ∀ i : Fin k, q (f i) = q' (f' i))
    (hh : ∀ l : Fin d, q (h l) = q' (h' l)) :
    q.IsometryEquiv q' := by
  let L : V ≃ₗ[ZMod 2] W := hb.basis.equiv hb'.basis (Equiv.refl _)
  have hL_basis : ∀ u, L (hb.basis u) = hb'.basis u := fun u ↦ by
    simp [L]
  have hpolar_basis : ∀ u v, q'.polarBilin (L (hb.basis u)) (L (hb.basis v)) =
      q.polarBilin (hb.basis u) (hb.basis v) := fun u v ↦ by
    rw [hL_basis, hL_basis]
    rcases u with (i | i) | l <;> rcases v with (j | j) | m
    · simp [hb.apply_e_e, hb'.apply_e_e, -QuadraticMap.polarBilin_apply_apply]
    · simp [hb.apply_e_f, hb'.apply_e_f, -QuadraticMap.polarBilin_apply_apply]
    · simp [hb.apply_h_right q.isAlt_polarBilin_zmod2.isRefl,
        hb'.apply_h_right q'.isAlt_polarBilin_zmod2.isRefl, -QuadraticMap.polarBilin_apply_apply]
    · simp [hb.apply_f_e q.isAlt_polarBilin_zmod2, hb'.apply_f_e q'.isAlt_polarBilin_zmod2,
        -QuadraticMap.polarBilin_apply_apply]
    · simp [hb.apply_f_f, hb'.apply_f_f, -QuadraticMap.polarBilin_apply_apply]
    · simp [hb.apply_h_right q.isAlt_polarBilin_zmod2.isRefl,
        hb'.apply_h_right q'.isAlt_polarBilin_zmod2.isRefl, -QuadraticMap.polarBilin_apply_apply]
    · simp [hb.apply_h_left, hb'.apply_h_left, -QuadraticMap.polarBilin_apply_apply]
    · simp [hb.apply_h_left, hb'.apply_h_left, -QuadraticMap.polarBilin_apply_apply]
    · simp [hb.apply_h_left, hb'.apply_h_left, -QuadraticMap.polarBilin_apply_apply]
  have hpolar_eq : ∀ x y : V, q'.polarBilin (L x) (L y) = q.polarBilin x y := by
    have hlin : q'.polarBilin.compl₁₂ L.toLinearMap L.toLinearMap = q.polarBilin :=
      hb.basis.ext fun u ↦ hb.basis.ext fun v ↦ hpolar_basis u v
    exact fun x y ↦ LinearMap.congr_fun₂ hlin x y
  let S : Submodule (ZMod 2) V :=
    { carrier := {x : V | q' (L x) = q x}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        change q' (L (x + y)) = q (x + y)
        rw [map_add L, QuadraticMap.map_add q', QuadraticMap.map_add q,
          ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply,
          hpolar_eq x y, hx, hy]
      smul_mem' := fun c x hx ↦ by
        change q' (L (c • x)) = q (c • x)
        rw [map_smul L, QuadraticMap.map_smul, QuadraticMap.map_smul, hx] }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← hb.span_eq_top, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    change q' (L (LinearMap.BilinForm.symplecticRadicalFamily e f h u)) =
      q (LinearMap.BilinForm.symplecticRadicalFamily e f h u)
    rw [← hb.coe_basis, hL_basis]
    rcases u with (i | i) | l
    · simpa using (he i).symm
    · simpa using (hf i).symm
    · simpa using (hh l).symm
  exact
    { toLinearEquiv := L
      map_app' := fun x ↦ by
        have hx : x ∈ S := hS_top ▸ Submodule.mem_top
        exact hx }

/-- **Janssen's Complete Classification Theorem** (Janssen, *Math. Ann.* 266, 1983, Section 2.12).
Two quadratic forms `q` on `V` and `q'` on `W` over `ZMod 2` on finite-dimensional spaces are
isometric if and only if `V` and `W` have equal dimension, `LinearMap.ker q.polarBilin` and
`LinearMap.ker q'.polarBilin` have equal dimension, `q '' ker q.polarBilin =
q' '' ker q'.polarBilin`, and whenever `q` vanishes on `LinearMap.ker q.polarBilin` one has
`q.zmod2Arf = q'.zmod2Arf`. -/
theorem nonempty_isometryEquiv_zmod2_iff
    {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]
    (q : QuadraticForm (ZMod 2) V) (q' : QuadraticForm (ZMod 2) W) :
    Nonempty (q.IsometryEquiv q') ↔
      Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) W ∧
        Module.finrank (ZMod 2) (LinearMap.ker q.polarBilin) =
          Module.finrank (ZMod 2) (LinearMap.ker q'.polarBilin) ∧
        q '' (LinearMap.ker q.polarBilin : Set V) =
          q' '' (LinearMap.ker q'.polarBilin : Set W) ∧
        ((∀ x ∈ LinearMap.ker q.polarBilin, q x = 0) → q.zmod2Arf = q'.zmod2Arf) := by
  constructor
  · rintro ⟨φ⟩
    exact ⟨φ.toLinearEquiv.finrank_eq, finrank_ker_polarBilin_eq_of_isometryEquiv φ,
      image_ker_polarBilin_eq_of_isometryEquiv φ, fun _ ↦ zmod2Arf_eq_of_isometryEquiv φ⟩
  · rintro ⟨hdimV, hdimKer, himg, harf⟩
    rcases q.forall_mem_ker_polarBilin_eq_zero_or_exists_eq_one with hker0 | hex1
    · have himg0 : q '' (LinearMap.ker q.polarBilin : Set V) = {0} :=
        forall_mem_ker_polarBilin_eq_zero_iff_image_eq_singleton.mp hker0
      have hker0' : ∀ y ∈ LinearMap.ker q'.polarBilin, q' y = 0 :=
        forall_mem_ker_polarBilin_eq_zero_iff_image_eq_singleton.mpr (himg.symm.trans himg0)
      have harf_eq : q.zmod2Arf = q'.zmod2Arf := harf hker0
      obtain ⟨k, d, e, f, h, hb, hh0, hval⟩ :=
        exists_normalized_isSymplecticRadicalBasis_of_ker_eq_zero hker0
      obtain ⟨k', d', e', f', h', hb', hh0', hval'⟩ :=
        exists_normalized_isSymplecticRadicalBasis_of_ker_eq_zero hker0'
      have hd_eq : d' = d := by
        have hd1 := hb.finrank_ker_eq q.isAlt_polarBilin_zmod2
        have hd2 := hb'.finrank_ker_eq q'.isAlt_polarBilin_zmod2
        omega
      subst hd_eq
      have hk_eq : k' = k := by
        have hv1 := hb.finrank_eq
        have hv2 := hb'.finrank_eq
        omega
      subst hk_eq
      exact ⟨isometryEquivOfSymplecticRadicalBasis hb hb'
        (fun i ↦ by rw [(hval i).1, (hval' i).1, harf_eq])
        (fun i ↦ by rw [(hval i).2, (hval' i).2, harf_eq])
        (fun l ↦ by rw [hh0 l, hh0' l])⟩
    · have himgU : q '' (LinearMap.ker q.polarBilin : Set V) = Set.univ :=
        exists_mem_ker_polarBilin_eq_one_iff_image_eq_univ.mp hex1
      have hex1' : ∃ y ∈ LinearMap.ker q'.polarBilin, q' y = 1 :=
        exists_mem_ker_polarBilin_eq_one_iff_image_eq_univ.mpr (himg.symm.trans himgU)
      obtain ⟨k, d, e, f, h, hb, hval, hh⟩ :=
        exists_normalized_isSymplecticRadicalBasis_of_exists_ker_eq_one hex1
      obtain ⟨k', d', e', f', h', hb', hval', hh'⟩ :=
        exists_normalized_isSymplecticRadicalBasis_of_exists_ker_eq_one hex1'
      have hd_eq : d' = d := by
        have hd1 := hb.finrank_ker_eq q.isAlt_polarBilin_zmod2
        have hd2 := hb'.finrank_ker_eq q'.isAlt_polarBilin_zmod2
        omega
      subst hd_eq
      have hk_eq : k' = k := by
        have hv1 := hb.finrank_eq
        have hv2 := hb'.finrank_eq
        omega
      subst hk_eq
      exact ⟨isometryEquivOfSymplecticRadicalBasis hb hb'
        (fun i ↦ by rw [(hval i).1, (hval' i).1])
        (fun i ↦ by rw [(hval i).2, (hval' i).2])
        (fun l ↦ by rw [hh l, hh' l])⟩

/-- Same-space `QuadraticMap.Equivalent` specialization of Janssen's classification over
`ZMod 2`. -/
theorem equivalent_zmod2_iff
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (q q' : QuadraticForm (ZMod 2) V) :
    q.Equivalent q' ↔
      Module.finrank (ZMod 2) (LinearMap.ker q.polarBilin) =
        Module.finrank (ZMod 2) (LinearMap.ker q'.polarBilin) ∧
        q '' (LinearMap.ker q.polarBilin : Set V) =
          q' '' (LinearMap.ker q'.polarBilin : Set V) ∧
        ((∀ x ∈ LinearMap.ker q.polarBilin, q x = 0) → q.zmod2Arf = q'.zmod2Arf) := by
  rw [QuadraticMap.Equivalent, nonempty_isometryEquiv_zmod2_iff, eq_self, true_and]

end Classification

/-! ### 6. Three-class separation and defective absorption witnesses on `Fin 3 → ZMod 2` -/

section Witnesses

/-- Degenerate hyperbolic quadratic form `x ↦ x 0 * x 1` on `Fin 3 → ZMod 2` (`k = 1, d = 1`,
`q '' ker = {0}`, `zmod2Arf = 0`). -/
def zmod2DegHyperbolic3 : QuadraticForm (ZMod 2) (Fin 3 → ZMod 2) :=
  QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 1)

/-- Explicit definition of `QuadraticForm.zmod2DegHyperbolic3`. -/
theorem zmod2DegHyperbolic3_def :
    zmod2DegHyperbolic3 = QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 1) := rfl

@[simp, grind =]
theorem zmod2DegHyperbolic3_apply (x : Fin 3 → ZMod 2) :
    zmod2DegHyperbolic3 x = x 0 * x 1 := rfl

/-- Degenerate anisotropic-plane quadratic form `x ↦ x 0 * x 0 + x 0 * x 1 + x 1 * x 1` on
`Fin 3 → ZMod 2` (`k = 1, d = 1`, `q '' ker = {0}`, `zmod2Arf = 1`). -/
def zmod2DegAnisotropic3 : QuadraticForm (ZMod 2) (Fin 3 → ZMod 2) :=
  QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 0) +
    QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 1) +
    QuadraticMap.linMulLin (LinearMap.proj 1) (LinearMap.proj 1)

/-- Explicit definition of `QuadraticForm.zmod2DegAnisotropic3`. -/
theorem zmod2DegAnisotropic3_def :
    zmod2DegAnisotropic3 =
      QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 0) +
        QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 1) +
        QuadraticMap.linMulLin (LinearMap.proj 1) (LinearMap.proj 1) := rfl

@[simp, grind =]
theorem zmod2DegAnisotropic3_apply (x : Fin 3 → ZMod 2) :
    zmod2DegAnisotropic3 x = x 0 * x 0 + x 0 * x 1 + x 1 * x 1 := rfl

/-- Polar-degenerate quadratic form `x ↦ x 0 * x 1 + x 2 * x 2` on `Fin 3 → ZMod 2` (`k = 1,
d = 1`, `q '' ker = Set.univ`, `zmod2GaussSum = 0`). -/
def zmod2Defective3 : QuadraticForm (ZMod 2) (Fin 3 → ZMod 2) :=
  QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 1) +
    QuadraticMap.linMulLin (LinearMap.proj 2) (LinearMap.proj 2)

/-- Explicit definition of `QuadraticForm.zmod2Defective3`. -/
theorem zmod2Defective3_def :
    zmod2Defective3 =
      QuadraticMap.linMulLin (LinearMap.proj 0) (LinearMap.proj 1) +
        QuadraticMap.linMulLin (LinearMap.proj 2) (LinearMap.proj 2) := rfl

@[simp, grind =]
theorem zmod2Defective3_apply (x : Fin 3 → ZMod 2) :
    zmod2Defective3 x = x 0 * x 1 + x 2 * x 2 := rfl

/-- Polar-degenerate quadratic form `x ↦ x 0 * x 0 + x 0 * x 1 + x 1 * x 1 + x 2 * x 2` on
`Fin 3 → ZMod 2`, isometric to `zmod2Defective3` by radical norm absorption. -/
def zmod2DefectiveAnisotropic3 : QuadraticForm (ZMod 2) (Fin 3 → ZMod 2) :=
  zmod2DegAnisotropic3 + QuadraticMap.linMulLin (LinearMap.proj 2) (LinearMap.proj 2)

/-- Explicit definition of `QuadraticForm.zmod2DefectiveAnisotropic3`. -/
theorem zmod2DefectiveAnisotropic3_def :
    zmod2DefectiveAnisotropic3 =
      zmod2DegAnisotropic3 + QuadraticMap.linMulLin (LinearMap.proj 2) (LinearMap.proj 2) := rfl

@[simp, grind =]
theorem zmod2DefectiveAnisotropic3_apply (x : Fin 3 → ZMod 2) :
    zmod2DefectiveAnisotropic3 x = x 0 * x 0 + x 0 * x 1 + x 1 * x 1 + x 2 * x 2 := rfl

/-- Explicit coordinate formula for the polar bilinear form of `zmod2DegHyperbolic3`. -/
theorem polarBilin_zmod2DegHyperbolic3_apply (x y : Fin 3 → ZMod 2) :
    zmod2DegHyperbolic3.polarBilin x y = x 0 * y 1 + x 1 * y 0 := by
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, zmod2DegHyperbolic3_apply,
    Pi.add_apply]
  ring

/-- All four ternary `ZMod 2` benchmark forms share the polar bilinear form of
`zmod2DegHyperbolic3`. -/
theorem polarBilin_eq_zmod2DegHyperbolic3 :
    zmod2DegAnisotropic3.polarBilin = zmod2DegHyperbolic3.polarBilin ∧
      zmod2Defective3.polarBilin = zmod2DegHyperbolic3.polarBilin ∧
      zmod2DefectiveAnisotropic3.polarBilin = zmod2DegHyperbolic3.polarBilin := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

/-- Standard basis vectors `e₀ = (1, 0, 0)`, `f₀ = (0, 1, 0)`, and `h₀ = (0, 0, 1)` form a
symplectic-radical basis with `k = 1` and `d = 1` for `zmod2DegHyperbolic3.polarBilin`. -/
theorem isSymplecticRadicalBasis_zmod2DegHyperbolic3 :
    LinearMap.BilinForm.IsSymplecticRadicalBasis zmod2DegHyperbolic3.polarBilin
      (fun _ : Fin 1 ↦ (![1, 0, 0] : Fin 3 → ZMod 2))
      (fun _ : Fin 1 ↦ (![0, 1, 0] : Fin 3 → ZMod 2))
      (fun _ : Fin 1 ↦ (![0, 0, 1] : Fin 3 → ZMod 2)) := by
  let e : Fin 1 → Fin 3 → ZMod 2 := fun _ ↦ ![1, 0, 0]
  let f : Fin 1 → Fin 3 → ZMod 2 := fun _ ↦ ![0, 1, 0]
  let h : Fin 1 → Fin 3 → ZMod 2 := fun _ ↦ ![0, 0, 1]
  have hspan : Submodule.span (ZMod 2)
      (Set.range (LinearMap.BilinForm.symplecticRadicalFamily e f h)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • LinearMap.BilinForm.symplecticRadicalFamily e f h (.inl (.inl 0)) +
        v 1 • LinearMap.BilinForm.symplecticRadicalFamily e f h (.inl (.inr 0)) +
        v 2 • LinearMap.BilinForm.symplecticRadicalFamily e f h (.inr 0) := by
      ext i; fin_cases i <;> simp [e, f, h]
    rw [hv]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl (.inl 0), rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl (.inr 0), rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr 0, rfl⟩))
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (by simp)
  rw [LinearMap.BilinForm.isSymplecticRadicalBasis_iff]
  refine ⟨hli, hspan, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i; fin_cases j; decide
  · intro i j; fin_cases i; fin_cases j; decide
  · intro i j; fin_cases i; fin_cases j; decide
  · intro l; fin_cases l; rw [LinearMap.mem_ker]; ext j; fin_cases j <;> decide

private lemma mem_ker_polarBilin_zmod2DegHyperbolic3_iff (x : Fin 3 → ZMod 2) :
    x ∈ LinearMap.ker zmod2DegHyperbolic3.polarBilin ↔ x 0 = 0 ∧ x 1 = 0 := by
  constructor
  · intro hx
    have h0 : zmod2DegHyperbolic3.polarBilin x ![0, 1, 0] = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.mp hx) ![0, 1, 0]
    have h1 : zmod2DegHyperbolic3.polarBilin x ![1, 0, 0] = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.mp hx) ![1, 0, 0]
    simp only [polarBilin_zmod2DegHyperbolic3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, add_zero, zero_add] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨hx0, hx1⟩
    have hx_eq : x = x 2 • (![0, 0, 1] : Fin 3 → ZMod 2) := by
      ext i; fin_cases i <;> simp [hx0, hx1]
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (isSymplecticRadicalBasis_zmod2DegHyperbolic3.mem_ker 0)

/-- The polar radical `LinearMap.ker zmod2DegHyperbolic3.polarBilin` is spanned over `ZMod 2` by
`(0, 0, 1)`. -/
theorem ker_polarBilin_zmod2DegHyperbolic3 :
    LinearMap.ker zmod2DegHyperbolic3.polarBilin =
      Submodule.span (ZMod 2) {![0, 0, 1]} := by
  rw [← isSymplecticRadicalBasis_zmod2DegHyperbolic3.span_range_eq_ker
    zmod2DegHyperbolic3.isAlt_polarBilin_zmod2]
  have hrange : Set.range (fun _ : Fin 1 ↦ (![0, 0, 1] : Fin 3 → ZMod 2)) = {![0, 0, 1]} := by
    ext x; simp
  rw [hrange]

/-- Exact Gauss sums, Arf invariants, and polar-radical images of the four ternary `ZMod 2`
benchmark forms. -/
theorem zmod2ThreeClassWitness_invariants :
    zmod2DegHyperbolic3 '' (LinearMap.ker zmod2DegHyperbolic3.polarBilin :
        Set (Fin 3 → ZMod 2)) = {0} ∧
      zmod2DegHyperbolic3.zmod2GaussSum = 4 ∧
      zmod2DegHyperbolic3.zmod2Arf = 0 ∧
      zmod2DegAnisotropic3 '' (LinearMap.ker zmod2DegAnisotropic3.polarBilin :
        Set (Fin 3 → ZMod 2)) = {0} ∧
      zmod2DegAnisotropic3.zmod2GaussSum = -4 ∧
      zmod2DegAnisotropic3.zmod2Arf = 1 ∧
      zmod2Defective3 '' (LinearMap.ker zmod2Defective3.polarBilin :
        Set (Fin 3 → ZMod 2)) = Set.univ ∧
      zmod2Defective3.zmod2GaussSum = 0 ∧
      zmod2DefectiveAnisotropic3 '' (LinearMap.ker zmod2DefectiveAnisotropic3.polarBilin :
        Set (Fin 3 → ZMod 2)) = Set.univ ∧
      zmod2DefectiveAnisotropic3.zmod2GaussSum = 0 := by
  obtain ⟨hp1, hp2, hp3⟩ := polarBilin_eq_zmod2DegHyperbolic3
  have hb0 := isSymplecticRadicalBasis_zmod2DegHyperbolic3
  have hb1 : LinearMap.BilinForm.IsSymplecticRadicalBasis zmod2DegAnisotropic3.polarBilin
      (fun _ : Fin 1 ↦ (![1, 0, 0] : Fin 3 → ZMod 2))
      (fun _ : Fin 1 ↦ (![0, 1, 0] : Fin 3 → ZMod 2))
      (fun _ : Fin 1 ↦ (![0, 0, 1] : Fin 3 → ZMod 2)) := hp1.symm ▸ hb0
  have hker0 : ∀ x ∈ LinearMap.ker zmod2DegHyperbolic3.polarBilin, zmod2DegHyperbolic3 x = 0 := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := (mem_ker_polarBilin_zmod2DegHyperbolic3_iff x).mp hx
    simp [hx0, hx1]
  have hker1 : ∀ x ∈ LinearMap.ker zmod2DegAnisotropic3.polarBilin,
      zmod2DegAnisotropic3 x = 0 := by
    intro x hx
    rw [hp1] at hx
    obtain ⟨hx0, hx1⟩ := (mem_ker_polarBilin_zmod2DegHyperbolic3_iff x).mp hx
    simp [hx0, hx1]
  have hex2 : ∃ x ∈ LinearMap.ker zmod2Defective3.polarBilin, zmod2Defective3 x = 1 :=
    ⟨![0, 0, 1], hp2.symm ▸ hb0.mem_ker 0, by decide⟩
  have hex3 : ∃ x ∈ LinearMap.ker zmod2DefectiveAnisotropic3.polarBilin,
      zmod2DefectiveAnisotropic3 x = 1 :=
    ⟨![0, 0, 1], hp3.symm ▸ hb0.mem_ker 0, by decide⟩
  refine ⟨forall_mem_ker_polarBilin_eq_zero_iff_image_eq_singleton.mp hker0, ?_, ?_,
    forall_mem_ker_polarBilin_eq_zero_iff_image_eq_singleton.mp hker1, ?_, ?_,
    exists_mem_ker_polarBilin_eq_one_iff_image_eq_univ.mp hex2,
    zmod2GaussSum_eq_zero_of_exists_mem_ker_polarBilin_ne_zero
      (let ⟨x, hx, h1⟩ := hex2; ⟨x, hx, h1 ▸ one_ne_zero⟩),
    exists_mem_ker_polarBilin_eq_one_iff_image_eq_univ.mp hex3,
    zmod2GaussSum_eq_zero_of_exists_mem_ker_polarBilin_ne_zero
      (let ⟨x, hx, h1⟩ := hex3; ⟨x, hx, h1 ▸ one_ne_zero⟩)⟩
  · rw [zmod2GaussSum_eq_of_isSymplecticRadicalBasis_of_ker_eq_zero hb0 hker0]; decide
  · rw [zmod2Arf_eq_sum_of_isSymplecticRadicalBasis hb0 hker0]; decide
  · rw [zmod2GaussSum_eq_of_isSymplecticRadicalBasis_of_ker_eq_zero hb1 hker1]; decide
  · rw [zmod2Arf_eq_sum_of_isSymplecticRadicalBasis hb1 hker1]; decide

/-- `zmod2DegHyperbolic3` and `zmod2DegAnisotropic3` are not equivalent (separated by
`zmod2Arf`). -/
theorem not_equivalent_zmod2DegHyperbolic3_zmod2DegAnisotropic3 :
    ¬zmod2DegHyperbolic3.Equivalent zmod2DegAnisotropic3 := by
  rw [equivalent_zmod2_iff]
  obtain ⟨himg0, -, harf0, -, -, harf1, -⟩ := zmod2ThreeClassWitness_invariants
  rintro ⟨-, -, himp⟩
  have h01 := himp (forall_mem_ker_polarBilin_eq_zero_iff_image_eq_singleton.mpr himg0)
  rw [harf0, harf1] at h01
  exact zero_ne_one h01

/-- `zmod2DegHyperbolic3` and `zmod2Defective3` are not equivalent (separated by `q '' ker`). -/
theorem not_equivalent_zmod2DegHyperbolic3_zmod2Defective3 :
    ¬zmod2DegHyperbolic3.Equivalent zmod2Defective3 := by
  rw [equivalent_zmod2_iff]
  obtain ⟨himg0, -, -, -, -, -, himg2, -⟩ := zmod2ThreeClassWitness_invariants
  rintro ⟨-, himg_eq, -⟩
  rw [himg0, himg2] at himg_eq
  have h1 : (1 : ZMod 2) ∈ ({0} : Set (ZMod 2)) := himg_eq ▸ Set.mem_univ 1
  exact one_ne_zero (Set.mem_singleton_iff.mp h1)

/-- `zmod2DegAnisotropic3` and `zmod2Defective3` are not equivalent (separated by `q '' ker`). -/
theorem not_equivalent_zmod2DegAnisotropic3_zmod2Defective3 :
    ¬zmod2DegAnisotropic3.Equivalent zmod2Defective3 := by
  rw [equivalent_zmod2_iff]
  obtain ⟨-, -, -, himg1, -, -, himg2, -⟩ := zmod2ThreeClassWitness_invariants
  rintro ⟨-, himg_eq, -⟩
  rw [himg1, himg2] at himg_eq
  have h1 : (1 : ZMod 2) ∈ ({0} : Set (ZMod 2)) := himg_eq ▸ Set.mem_univ 1
  exact one_ne_zero (Set.mem_singleton_iff.mp h1)

/-- `zmod2Defective3` (`x_0 x_1 + x_2^2`) IS equivalent to `zmod2DefectiveAnisotropic3`
(`x_0^2 + x_0 x_1 + x_1^2 + x_2^2`) by Janssen's classification. -/
theorem equivalent_zmod2Defective3_zmod2DefectiveAnisotropic3 :
    zmod2Defective3.Equivalent zmod2DefectiveAnisotropic3 := by
  rw [equivalent_zmod2_iff]
  obtain ⟨_, hp2, hp3⟩ := polarBilin_eq_zmod2DegHyperbolic3
  obtain ⟨-, -, -, -, -, -, himg2, -, himg3, -⟩ := zmod2ThreeClassWitness_invariants
  refine ⟨by rw [hp2, hp3], himg2.trans himg3.symm, fun h0 ↦ ?_⟩
  have hsingleton := forall_mem_ker_polarBilin_eq_zero_iff_image_eq_singleton.mp h0
  rw [himg2] at hsingleton
  have h1 : (1 : ZMod 2) ∈ ({0} : Set (ZMod 2)) := hsingleton ▸ Set.mem_univ 1
  exact absurd (Set.mem_singleton_iff.mp h1) one_ne_zero

end Witnesses

end QuadraticForm
