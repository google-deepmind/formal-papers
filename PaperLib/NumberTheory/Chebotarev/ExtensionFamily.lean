module

public import PaperLib.NumberTheory.Chebotarev.Bauer.Density
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Order.LiminfLimsup
public import TauCeti.FieldTheory.Normal.Embeddings
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import PaperLib.NumberTheory.NumberField.FixedDegreeHermite
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.FieldTheory.Normal.Closure
import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
import TauCeti.NumberTheory.FundamentalDiscriminant
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Invariants
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Splitting

/-!
# Fixed-Degree Extension Families, Dyadic Discriminant Windows, and Relative Degree-One Primes

For a number field `k` and an ambient field `Ω` extending `k`, the subtype
`{F : IntermediateField k Ω // FiniteDimensional k F}` carries canonical `FiniteDimensional k K.1`
and `NumberField K.1` instances, allowing discriminants `NumberField.discr K.1` and prime counts
`TauCeti.primeCount K.1` to be evaluated uniformly across families of finite extensions of `k`.

## Main declarations

* `NumberField.instFiniteDimensionalSubtypeVal`, `NumberField.instNumberFieldSubtypeVal`:
  canonical `FiniteDimensional k K.1` and `NumberField K.1` synthesis on finite intermediate fields.
* `NumberField.extFamily`, `NumberField.galoisGroupFamily`, `NumberField.dyadicDiscrWindow`,
  `NumberField.lowerCountExp`, `NumberField.upperCountExp`: fixed-degree families, Galois closure
  permutation families, dyadic discriminant windows, and logarithmic counting exponents.
* `NumberField.relDegOnePrimeSet`, `NumberField.relDegOnePrimeCount`: relative degree-one primes
  (`e = f = 1` over `𝓞 k`) and their counting function `π_{K/k}^{(1)}`.
* `NumberField.finite_dyadicDiscrWindow`, `NumberField.exists_ncard_dyadicDiscrWindow_le_pow`,
  `NumberField.three_le_abs_discr_of_mem_extFamily`,
  `NumberField.one_lt_log_abs_discr_of_mem_extFamily`: Hermite-Minkowski window bounds.
* `NumberField.mem_galoisGroupFamily_iff_permRange`,
  `NumberField.isPretransitive_of_mem_galoisGroupFamily`,
  `NumberField.extFamily_eq_biUnion_galoisGroupFamily`,
  `NumberField.galoisGroupFamily_two_top_eq_extFamily`: permutation action and decomposition.
* `NumberField.injOn_discr_extFamily_rat_two`, `NumberField.lowerCountExp_extFamily_rat_two`,
  `NumberField.upperCountExp_extFamily_rat_two`: quadratic counting over `ℚ` (`α = β = 1`).
* `NumberField.primeCount_univ_sub_relDegOnePrimeCount_le`: `π_K(x) - π_{K/k}^{(1)}(x)` bound.

## References

* Peter Koymans, Jesse Thorner, *Bounds for moments of $\ell$-torsion in class groups*,
  arXiv:2309.07204 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter IntermediateField IsDedekindDomain Polynomial
open scoped NumberField Topology

namespace NumberField

/-- Canonical `FiniteDimensional k K.1` instance for a bundled finite intermediate field `K`. -/
scoped instance instFiniteDimensionalSubtypeVal {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (K : {F : IntermediateField k Ω // FiniteDimensional k F}) :
    FiniteDimensional k K.val := K.property

/-- Canonical `NumberField K.1` instance for a bundled finite intermediate field `K` over `k`. -/
scoped instance instNumberFieldSubtypeVal {k Ω : Type*} [Field k] [NumberField k] [Field Ω]
    [Algebra k Ω] (K : {F : IntermediateField k Ω // FiniteDimensional k F}) :
    NumberField K.val := @NumberField.of_module_finite k K.val _ _ _ _ K.property

private theorem intermediateField_eq_of_le_of_finrank_eq {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] {E F : IntermediateField k Ω} [FiniteDimensional k E] [FiniteDimensional k F]
    (hle : E ≤ F) (hfr : Module.finrank k E = Module.finrank k F) : E = F := by
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (IntermediateField.inclusion hle).toLinearMap) hfr).mp
    (fun _ _ h ↦ (IntermediateField.inclusion hle).injective h)
  refine le_antisymm hle fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
  have hy' : (y : Ω) = x := congrArg Subtype.val hy
  exact hy' ▸ y.property

private theorem intermediateField_eq_bot_of_finrank_eq_one {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] {F : IntermediateField k Ω} [FiniteDimensional k F]
    (h : Module.finrank k F = 1) : F = ⊥ :=
  (intermediateField_eq_of_le_of_finrank_eq bot_le
    (IntermediateField.finrank_bot.trans h.symm)).symm

/-! ### Fixed-degree extension families, Galois closure families, and dyadic windows -/

/-- The fixed-degree extension family `mathscr{F}_k^d(Ω)` of finite-dimensional intermediate fields
`K` of `Ω / k` satisfying `[K : k] = d`. -/
def extFamily (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω] (d : ℕ) :
    Set {F : IntermediateField k Ω // FiniteDimensional k F} :=
  {K | Module.finrank k K.val = d}

/-- Defining equation for `NumberField.extFamily`. -/
theorem extFamily_def (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω] (d : ℕ) :
    extFamily k Ω d = {K | Module.finrank k K.val = d} := by rw [extFamily]

/-- Membership in `NumberField.extFamily k Ω d` is `[K.1 : k] = d`. -/
@[simp, grind =]
theorem mem_extFamily_iff {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {d : ℕ} {K : {F : IntermediateField k Ω // FiniteDimensional k F}} :
    K ∈ extFamily k Ω d ↔ Module.finrank k K.val = d := by rw [extFamily_def]; rfl

/-- `extFamily k Ω 0` is empty since every finite extension of fields has positive degree. -/
@[simp]
theorem extFamily_zero (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω] :
    extFamily k Ω 0 = ∅ := by ext K; simp [Module.finrank_pos.ne']

/-- `extFamily k Ω 1` consists solely of the base intermediate field `⊥`. -/
theorem extFamily_one_eq_singleton (k Ω : Type*) [Field k] [Field Ω]
    [Algebra k Ω] : extFamily k Ω 1 = {⟨⊥, inferInstance⟩} := by
  ext K; simp only [mem_extFamily_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  exact ⟨intermediateField_eq_bot_of_finrank_eq_one, fun h ↦ h ▸ IntermediateField.finrank_bot⟩

/-- The permutation-group Galois closure family `mathscr{F}_k^{d, G}(Ω)` of extensions
`K ∈ extFamily k Ω d` whose normal closure `K̃ = IntermediateField.normalClosure k K.1 Ω` over `k`
admits `e : (K.1 →ₐ[k] K̃) ≃ Fin d` and `φ : (K̃ ≃ₐ[k] K̃) ≃* G` intertwining postcomposition. -/
def galoisGroupFamily (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω]
    (d : ℕ) (G : Subgroup (Equiv.Perm (Fin d))) :
    Set {F : IntermediateField k Ω // FiniteDimensional k F} :=
  {K ∈ extFamily k Ω d |
    ∃ (e : (K.val →ₐ[k] IntermediateField.normalClosure k K.val Ω) ≃ Fin d)
      (φ : (IntermediateField.normalClosure k K.val Ω ≃ₐ[k]
        IntermediateField.normalClosure k K.val Ω) ≃* G),
      ∀ (σ : IntermediateField.normalClosure k K.val Ω ≃ₐ[k]
          IntermediateField.normalClosure k K.val Ω)
        (τ : K.val →ₐ[k] IntermediateField.normalClosure k K.val Ω),
        e (σ.toAlgHom.comp τ) = (φ σ : Equiv.Perm (Fin d)) (e τ)}

/-- Defining equation for `NumberField.galoisGroupFamily`. -/
theorem galoisGroupFamily_def (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω]
    (d : ℕ) (G : Subgroup (Equiv.Perm (Fin d))) :
    galoisGroupFamily k Ω d G = {K ∈ extFamily k Ω d |
      ∃ (e : (K.val →ₐ[k] IntermediateField.normalClosure k K.val Ω) ≃ Fin d)
        (φ : (IntermediateField.normalClosure k K.val Ω ≃ₐ[k]
          IntermediateField.normalClosure k K.val Ω) ≃* G),
        ∀ σ τ, e (σ.toAlgHom.comp τ) = (φ σ : Equiv.Perm (Fin d)) (e τ)} := by
  rw [galoisGroupFamily]

/-- Membership criterion for `NumberField.galoisGroupFamily`. -/
@[simp, grind =]
theorem mem_galoisGroupFamily_iff {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {d : ℕ} {G : Subgroup (Equiv.Perm (Fin d))}
    {K : {F : IntermediateField k Ω // FiniteDimensional k F}} :
    K ∈ galoisGroupFamily k Ω d G ↔ Module.finrank k K.val = d ∧
      ∃ (e : (K.val →ₐ[k] IntermediateField.normalClosure k K.val Ω) ≃ Fin d)
        (φ : (IntermediateField.normalClosure k K.val Ω ≃ₐ[k]
          IntermediateField.normalClosure k K.val Ω) ≃* G),
        ∀ σ τ, e (σ.toAlgHom.comp τ) = (φ σ : Equiv.Perm (Fin d)) (e τ) := by
  rw [galoisGroupFamily_def]; rfl

/-- Every member of `galoisGroupFamily k Ω d G` belongs to `extFamily k Ω d`. -/
theorem galoisGroupFamily_subset_extFamily (k Ω : Type*) [Field k] [Field Ω]
    [Algebra k Ω] (d : ℕ) (G : Subgroup (Equiv.Perm (Fin d))) :
    galoisGroupFamily k Ω d G ⊆ extFamily k Ω d :=
  fun _ hK ↦ mem_extFamily_iff.mpr (mem_galoisGroupFamily_iff.mp hK).1

/-- `galoisGroupFamily k Ω 0 G` is empty for every `G`. -/
@[simp]
theorem galoisGroupFamily_zero (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω]
    (G : Subgroup (Equiv.Perm (Fin 0))) : galoisGroupFamily k Ω 0 G = ∅ :=
  Set.eq_empty_of_subset (galoisGroupFamily_subset_extFamily k Ω 0 G) (extFamily_zero k Ω)

/-- The dyadic discriminant window `S(Q) = {K ∈ S | Q < |d_K| ≤ 2 Q}`. -/
def dyadicDiscrWindow {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F}) (Q : ℝ) :
    Set {F : IntermediateField k Ω // FiniteDimensional k F} :=
  {K ∈ S | Q < |(NumberField.discr K.val : ℝ)| ∧ |(NumberField.discr K.val : ℝ)| ≤ 2 * Q}

/-- Defining equation for `NumberField.dyadicDiscrWindow`. -/
theorem dyadicDiscrWindow_def {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F}) (Q : ℝ) :
    dyadicDiscrWindow S Q =
      {K ∈ S | Q < |(NumberField.discr K.val : ℝ)| ∧ |(NumberField.discr K.val : ℝ)| ≤ 2 * Q} := by
  rw [dyadicDiscrWindow]

/-- Membership criterion for `NumberField.dyadicDiscrWindow`. -/
@[simp, grind =]
theorem mem_dyadicDiscrWindow_iff {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    {S : Set {F : IntermediateField k Ω // FiniteDimensional k F}} {Q : ℝ}
    {K : {F : IntermediateField k Ω // FiniteDimensional k F}} :
    K ∈ dyadicDiscrWindow S Q ↔
      K ∈ S ∧ Q < |(NumberField.discr K.val : ℝ)| ∧ |(NumberField.discr K.val : ℝ)| ≤ 2 * Q := by
  rw [dyadicDiscrWindow_def]; rfl

/-- `dyadicDiscrWindow S Q` is a subset of `S`. -/
theorem dyadicDiscrWindow_subset {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F}) (Q : ℝ) :
    dyadicDiscrWindow S Q ⊆ S := fun _ hK ↦ (mem_dyadicDiscrWindow_iff.mp hK).1

/-- `dyadicDiscrWindow` is monotone in the family `S`. -/
theorem dyadicDiscrWindow_mono {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    {S T : Set {F : IntermediateField k Ω // FiniteDimensional k F}} (hST : S ⊆ T) (Q : ℝ) :
    dyadicDiscrWindow S Q ⊆ dyadicDiscrWindow T Q := fun _ hK ↦ by
  obtain ⟨h1, h2⟩ := mem_dyadicDiscrWindow_iff.mp hK
  exact mem_dyadicDiscrWindow_iff.mpr ⟨hST h1, h2⟩

/-- `dyadicDiscrWindow` of the empty family is empty. -/
@[simp]
theorem dyadicDiscrWindow_empty (k Ω : Type*) [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (Q : ℝ) :
    dyadicDiscrWindow (∅ : Set {F : IntermediateField k Ω // FiniteDimensional k F}) Q = ∅ := by
  ext K; simp

/-- When `Q ≤ 0`, `2 * Q < 1 ≤ |d_K|`, so `dyadicDiscrWindow S Q` is empty. -/
theorem dyadicDiscrWindow_eq_empty_of_nonpos {k Ω : Type*} [Field k] [NumberField k] [Field Ω]
    [Algebra k Ω] (S : Set {F : IntermediateField k Ω // FiniteDimensional k F}) {Q : ℝ}
    (hQ : Q ≤ 0) : dyadicDiscrWindow S Q = ∅ := by
  ext K; simp only [mem_dyadicDiscrWindow_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ _ hle
  have hpos : (1 : ℝ) ≤ |(NumberField.discr K.val : ℝ)| := by
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K.val)
  linarith

/-- `dyadicDiscrWindow` distributes over binary unions of families. -/
theorem dyadicDiscrWindow_union {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (S T : Set {F : IntermediateField k Ω // FiniteDimensional k F}) (Q : ℝ) :
    dyadicDiscrWindow (S ∪ T) Q = dyadicDiscrWindow S Q ∪ dyadicDiscrWindow T Q := by
  ext K; simp only [mem_dyadicDiscrWindow_iff, Set.mem_union]; tauto

/-- `dyadicDiscrWindow` distributes over indexed unions of families. -/
theorem dyadicDiscrWindow_iUnion {k Ω ι : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (f : ι → Set {F : IntermediateField k Ω // FiniteDimensional k F}) (Q : ℝ) :
    dyadicDiscrWindow (⋃ i, f i) Q = ⋃ i, dyadicDiscrWindow (f i) Q := by ext K; simp

/-- The lower logarithmic counting exponent `α_S = liminf_{Q → ∞} log |S(Q)| / log Q`. -/
noncomputable def lowerCountExp {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F}) : ℝ :=
  Filter.liminf (fun Q : ℝ ↦ Real.log ((dyadicDiscrWindow S Q).ncard : ℝ) / Real.log Q) Filter.atTop

/-- Defining equation for `NumberField.lowerCountExp`. -/
theorem lowerCountExp_def {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F}) :
    lowerCountExp S = Filter.liminf
      (fun Q : ℝ ↦ Real.log ((dyadicDiscrWindow S Q).ncard : ℝ) / Real.log Q) Filter.atTop := by
  rw [lowerCountExp]

/-- The upper logarithmic counting exponent `β_S = limsup_{Q → ∞} log |S(Q)| / log Q`. -/
noncomputable def upperCountExp {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F}) : ℝ :=
  Filter.limsup (fun Q : ℝ ↦ Real.log ((dyadicDiscrWindow S Q).ncard : ℝ) / Real.log Q) Filter.atTop

/-- Defining equation for `NumberField.upperCountExp`. -/
theorem upperCountExp_def {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F}) :
    upperCountExp S = Filter.limsup
      (fun Q : ℝ ↦ Real.log ((dyadicDiscrWindow S Q).ncard : ℝ) / Real.log Q) Filter.atTop := by
  rw [upperCountExp]

/-- The lower counting exponent of the empty family is `0`. -/
@[simp]
theorem lowerCountExp_empty (k Ω : Type*) [Field k] [NumberField k] [Field Ω] [Algebra k Ω] :
    lowerCountExp (∅ : Set {F : IntermediateField k Ω // FiniteDimensional k F}) = 0 := by
  simp [lowerCountExp_def, Filter.liminf_const]

/-- The upper counting exponent of the empty family is `0`. -/
@[simp]
theorem upperCountExp_empty (k Ω : Type*) [Field k] [NumberField k] [Field Ω] [Algebra k Ω] :
    upperCountExp (∅ : Set {F : IntermediateField k Ω // FiniteDimensional k F}) = 0 := by
  simp [upperCountExp_def, Filter.limsup_const]

/-! ### Relative degree-one prime ideals and prime-counting functions -/

/-- The relative degree-one prime set `mathcal{P}_{K/k}^{(1)}` of height-one primes `𝔓` of `𝓞 K`
satisfying `e(𝔓 / 𝔭) = 1` and `f(𝔓 / 𝔭) = 1` over `𝓞 k`. -/
def relDegOnePrimeSet (k K : Type*) [Field k] [Field K]
    [Algebra k K] : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  {𝔓 | 𝔓.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ 𝔓.asIdeal.inertiaDeg (𝓞 k) = 1}

/-- Defining equation for `NumberField.relDegOnePrimeSet`. -/
theorem relDegOnePrimeSet_def (k K : Type*) [Field k] [Field K]
    [Algebra k K] :
    relDegOnePrimeSet k K =
      {𝔓 | 𝔓.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ 𝔓.asIdeal.inertiaDeg (𝓞 k) = 1} := by
  rw [relDegOnePrimeSet]

/-- Membership criterion for `NumberField.relDegOnePrimeSet`. -/
@[simp, grind =]
theorem mem_relDegOnePrimeSet_iff {k K : Type*} [Field k] [Field K]
    [Algebra k K] {𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} :
    𝔓 ∈ relDegOnePrimeSet k K ↔
      𝔓.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ 𝔓.asIdeal.inertiaDeg (𝓞 k) = 1 := by
  rw [relDegOnePrimeSet_def]; rfl

/-- The counting function `π_{K/k}^{(1)}(x)` of primes in `relDegOnePrimeSet k K` of norm `≤ x`. -/
noncomputable def relDegOnePrimeCount (k K : Type*) [Field k] [Field K]
    [NumberField K] [Algebra k K] (x : ℝ) : ℝ :=
  TauCeti.primeCount K (relDegOnePrimeSet k K) x

/-- Defining equation for `NumberField.relDegOnePrimeCount`. -/
theorem relDegOnePrimeCount_def (k K : Type*) [Field k] [Field K] [NumberField K]
    [Algebra k K] (x : ℝ) :
    relDegOnePrimeCount k K x = TauCeti.primeCount K (relDegOnePrimeSet k K) x := by
  rw [relDegOnePrimeCount]

/-- `relDegOnePrimeCount` is nonnegative at every cutoff `x`. -/
theorem relDegOnePrimeCount_nonneg (k K : Type*) [Field k] [Field K]
    [NumberField K] [Algebra k K] (x : ℝ) : 0 ≤ relDegOnePrimeCount k K x := by
  rw [relDegOnePrimeCount_def]; exact TauCeti.primeCount_nonneg _ x

/-- `relDegOnePrimeCount` is bounded above by `TauCeti.primeCount K Set.univ`. -/
theorem relDegOnePrimeCount_le_primeCount_univ (k K : Type*) [Field k] [Field K]
    [NumberField K] [Algebra k K] (x : ℝ) :
    relDegOnePrimeCount k K x ≤ TauCeti.primeCount K Set.univ x := by
  rw [relDegOnePrimeCount_def]; exact TauCeti.primeCount_mono_set (Set.subset_univ _) x

/-- In the trivial extension `k / k`, every height-one prime has `e = f = 1`. -/
@[simp]
theorem relDegOnePrimeSet_self (k : Type*) [Field k] [NumberField k] :
    relDegOnePrimeSet k k = Set.univ := by
  ext 𝔭; rw [mem_relDegOnePrimeSet_iff]
  have _ : 𝔭.asIdeal.LiesOver 𝔭.asIdeal := ⟨rfl⟩
  have he : 𝔭.asIdeal.ramificationIdx (𝓞 k) = 1 := Ideal.ramificationIdx_eq_one 𝔭.asIdeal (𝓞 k)
  have hf : 𝔭.asIdeal.inertiaDeg (𝓞 k) = 1 := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal 𝔭.asIdeal 𝔭.asIdeal]
    exact Module.finrank_self _
  exact iff_of_true ⟨he, hf⟩ trivial

/-- In the trivial extension `k / k`, `relDegOnePrimeCount` equals the full prime count. -/
@[simp]
theorem relDegOnePrimeCount_self (k : Type*) [Field k] [NumberField k] (x : ℝ) :
    relDegOnePrimeCount k k x = TauCeti.primeCount k Set.univ x := by
  rw [relDegOnePrimeCount_def, relDegOnePrimeSet_self]

/-! ### Transport along `k`-algebra embeddings of ambient fields -/

/-- Mapping a bundled finite intermediate field of `Ω / k` along `ι : Ω →ₐ[k] Ω'`. -/
noncomputable def mapFiniteIntermediateField {k Ω Ω' : Type*} [Field k] [Field Ω] [Field Ω']
    [Algebra k Ω] [Algebra k Ω'] (ι : Ω →ₐ[k] Ω')
    (K : {F : IntermediateField k Ω // FiniteDimensional k F}) :
    {F : IntermediateField k Ω' // FiniteDimensional k F} :=
  ⟨K.val.map ι, (K.val.equivMap ι).toLinearEquiv.finiteDimensional⟩

/-- `mapFiniteIntermediateField ι` is injective for every `k`-algebra homomorphism `ι`. -/
theorem mapFiniteIntermediateField_injective {k Ω Ω' : Type*} [Field k] [Field Ω] [Field Ω']
    [Algebra k Ω] [Algebra k Ω'] (ι : Ω →ₐ[k] Ω') :
    Function.Injective (mapFiniteIntermediateField ι) := fun _ _ h ↦
  Subtype.ext (IntermediateField.map_injective ι (congrArg Subtype.val h))

/-- `mapFiniteIntermediateField ι` preserves `k`-vector-space degree. -/
@[simp]
theorem finrank_mapFiniteIntermediateField {k Ω Ω' : Type*} [Field k] [Field Ω] [Field Ω']
    [Algebra k Ω] [Algebra k Ω'] (ι : Ω →ₐ[k] Ω')
    (K : {F : IntermediateField k Ω // FiniteDimensional k F}) :
    Module.finrank k (mapFiniteIntermediateField ι K).val = Module.finrank k K.val :=
  (K.val.equivMap ι).symm.toLinearEquiv.finrank_eq

/-- `mapFiniteIntermediateField ι` preserves the absolute field discriminant. -/
@[simp]
theorem discr_mapFiniteIntermediateField {k Ω Ω' : Type*} [Field k] [NumberField k] [Field Ω]
    [Field Ω'] [Algebra k Ω] [Algebra k Ω'] (ι : Ω →ₐ[k] Ω')
    (K : {F : IntermediateField k Ω // FiniteDimensional k F}) :
    NumberField.discr (mapFiniteIntermediateField ι K).val = NumberField.discr K.val := by
  have _ : FiniteDimensional k (K.val.map ι) := (K.val.equivMap ι).toLinearEquiv.finiteDimensional
  have _ : NumberField (K.val.map ι) := NumberField.of_module_finite k (K.val.map ι)
  exact (NumberField.discr_eq_discr_of_ringEquiv K.val (K.val.equivMap ι).toRingEquiv).symm

/-- `mapFiniteIntermediateField ι` preserves membership in `extFamily`. -/
theorem mapFiniteIntermediateField_mem_extFamily_iff {k Ω Ω' : Type*} [Field k]
    [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω'] (ι : Ω →ₐ[k] Ω') {d : ℕ}
    {K : {F : IntermediateField k Ω // FiniteDimensional k F}} :
    mapFiniteIntermediateField ι K ∈ extFamily k Ω' d ↔ K ∈ extFamily k Ω d := by
  rw [mem_extFamily_iff, mem_extFamily_iff, finrank_mapFiniteIntermediateField]

/-- Ring-isomorphic number fields have identical full prime-counting functions. -/
theorem primeCount_univ_eq_of_ringEquiv {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] (e : K ≃+* L) (x : ℝ) :
    TauCeti.primeCount K Set.univ x = TauCeti.primeCount L Set.univ x := by
  classical
  let eO : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e
  let eP : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 L) :=
    { toFun := fun v ↦ ⟨Ideal.map eO.toRingHom v.asIdeal, Ideal.map_isPrime_of_equiv eO,
        fun h ↦ v.ne_bot (by simpa [Ideal.map_map] using congrArg (Ideal.map eO.symm.toRingHom) h)⟩
      invFun := fun w ↦ ⟨Ideal.map eO.symm.toRingHom w.asIdeal, Ideal.map_isPrime_of_equiv eO.symm,
        fun h ↦ w.ne_bot (by simpa [Ideal.map_map] using congrArg (Ideal.map eO.toRingHom) h)⟩
      left_inv := fun _ ↦ HeightOneSpectrum.ext (by simp [Ideal.map_map])
      right_inv := fun _ ↦ HeightOneSpectrum.ext (by simp [Ideal.map_map]) }
  have hnorm : ∀ v : HeightOneSpectrum (𝓞 K),
      Ideal.absNorm (eP v).asIdeal = Ideal.absNorm v.asIdeal := fun v ↦ by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
    exact (Nat.card_congr (Ideal.quotientEquiv v.asIdeal (eP v).asIdeal eO rfl).toEquiv).symm
  rw [TauCeti.primeCount_eq_card, TauCeti.primeCount_eq_card]; congr 1
  refine Finset.card_bij (fun v _ ↦ eP v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ eP.injective h)
    (fun w hw ↦ ⟨eP.symm w, ?_, eP.apply_symm_apply w⟩)
  · simp only [Finset.mem_filter, TauCeti.mem_normLE, Set.mem_univ, and_true] at hv ⊢
    rwa [hnorm]
  · simp only [Finset.mem_filter, TauCeti.mem_normLE, Set.mem_univ, and_true] at hw ⊢
    have hnorm' := hnorm (eP.symm w); rw [eP.apply_symm_apply] at hnorm'; rwa [← hnorm']

/-- `mapFiniteIntermediateField ι` preserves `TauCeti.primeCount K.1 Set.univ x`. -/
@[simp]
theorem primeCount_univ_mapFiniteIntermediateField {k Ω Ω' : Type*} [Field k] [NumberField k]
    [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω'] (ι : Ω →ₐ[k] Ω')
    (K : {F : IntermediateField k Ω // FiniteDimensional k F}) (x : ℝ) :
    TauCeti.primeCount (mapFiniteIntermediateField ι K).val Set.univ x =
      TauCeti.primeCount K.val Set.univ x := by
  have _ : FiniteDimensional k (K.val.map ι) := (K.val.equivMap ι).toLinearEquiv.finiteDimensional
  have _ : NumberField (K.val.map ι) := NumberField.of_module_finite k (K.val.map ι)
  exact (primeCount_univ_eq_of_ringEquiv (K.val.equivMap ι).toRingEquiv x).symm

/-! ### Hermite-Minkowski finiteness, polynomial window bounds, and discriminant lower bounds -/

section HermiteMinkowski

/-- **Hermite's theorem for dyadic discriminant windows.** Every `dyadicDiscrWindow S Q` is finite.
-/
theorem finite_dyadicDiscrWindow {k Ω : Type*} [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (S : Set {F : IntermediateField k Ω // FiniteDimensional k F}) (Q : ℝ) :
    (dyadicDiscrWindow S Q).Finite := by
  let _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  let φ : {F : IntermediateField k Ω // FiniteDimensional k F} →
      {F : IntermediateField ℚ Ω // FiniteDimensional ℚ F} := fun K ↦
    ⟨K.val.restrictScalars ℚ,
      (NumberField.of_ringEquiv K.val (K.val.restrictScalars ℚ)
        (RingEquiv.subfieldCongr (IntermediateField.restrictScalars_toSubfield ℚ)).symm
      ).to_finiteDimensional⟩
  have hφ : Function.Injective φ := fun _ _ h ↦
    Subtype.ext (IntermediateField.restrictScalars_injective ℚ (congrArg Subtype.val h))
  refine (NumberField.finite_of_discr_bdd Ω ⌊2 * Q⌋₊).preimage hφ.injOn |>.subset fun K hK ↦ ?_
  obtain ⟨_, _, hle⟩ := mem_dyadicDiscrWindow_iff.mp hK
  let e : (K.val.restrictScalars ℚ) ≃+* K.val :=
    RingEquiv.subfieldCongr (IntermediateField.restrictScalars_toSubfield ℚ)
  have _ : NumberField (K.val.restrictScalars ℚ) :=
    NumberField.of_ringEquiv K.val (K.val.restrictScalars ℚ) e.symm
  have hd : NumberField.discr (φ K).val = NumberField.discr K.val :=
    NumberField.discr_eq_discr_of_ringEquiv _ e
  change |NumberField.discr (φ K).val| ≤ (⌊2 * Q⌋₊ : ℤ)
  rw [hd, ← Int.natCast_natAbs]
  refine Int.ofNat_le.mpr (Nat.le_floor ?_)
  rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- **Polynomial Hermite-Minkowski bound for dyadic windows of `extFamily k Ω d`.** For
`D = d * [k : ℚ]`, `|(dyadicDiscrWindow S Q)| ≤ C · Q^{D (D + 1)}` uniformly for `S ⊆ extFamily`
and `1 ≤ Q`. -/
theorem exists_ncard_dyadicDiscrWindow_le_pow (k : Type*) [Field k] [NumberField k] (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [Field Ω] [Algebra k Ω]
      (S : Set {F : IntermediateField k Ω // FiniteDimensional k F}) (Q : ℝ),
      S ⊆ extFamily k Ω d → 1 ≤ Q →
      ((dyadicDiscrWindow S Q).ncard : ℝ) ≤
        C * Q ^ ((d * Module.finrank ℚ k) * (d * Module.finrank ℚ k + 1)) := by
  let D := d * Module.finrank ℚ k
  let C₀ : ℝ :=
    ((2 * ((2 ^ D + 2) ^ D * (D.choose (D / 2) : ℝ)) + 3) ^ (D + 1) * (D : ℝ) + 1) *
      (2 : ℝ) ^ (D * (D + 1))
  refine ⟨C₀, by positivity, fun {Ω} _ _ S Q hS hQ ↦ ?_⟩
  let _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have _ : IsScalarTower ℚ k Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : {F : IntermediateField k Ω // FiniteDimensional k F} →
      {F : IntermediateField ℚ Ω // FiniteDimensional ℚ F} := fun K ↦
    ⟨K.val.restrictScalars ℚ,
      (NumberField.of_ringEquiv K.val (K.val.restrictScalars ℚ)
        (RingEquiv.subfieldCongr (IntermediateField.restrictScalars_toSubfield ℚ)).symm
      ).to_finiteDimensional⟩
  have hφ : Function.Injective φ := fun _ _ h ↦
    Subtype.ext (IntermediateField.restrictScalars_injective ℚ (congrArg Subtype.val h))
  let T : Set {F : IntermediateField ℚ Ω // FiniteDimensional ℚ F} :=
    {L | Module.finrank ℚ L.val ≤ D ∧ ((NumberField.discr L.val).natAbs : ℝ) ≤ 2 * Q}
  have hTfin : T.Finite :=
    PaperLib.NumberField.finite_setOf_finrank_le_natAbs_discr_le Ω D (2 * Q)
  have himg : φ '' dyadicDiscrWindow S Q ⊆ T := by
    rintro _ ⟨K, hK, rfl⟩
    obtain ⟨hKS, _, hle⟩ := mem_dyadicDiscrWindow_iff.mp hK
    let e : (K.val.restrictScalars ℚ) ≃+* K.val :=
      RingEquiv.subfieldCongr (IntermediateField.restrictScalars_toSubfield ℚ)
    have _ : NumberField (K.val.restrictScalars ℚ) :=
      NumberField.of_ringEquiv K.val (K.val.restrictScalars ℚ) e.symm
    have hfinK : Module.finrank k K.val = d := mem_extFamily_iff.mp (hS hKS)
    let eL : (φ K).val ≃ₗ[ℚ] K.val :=
      { e with map_smul' := fun q x ↦ by simp [Algebra.smul_def, map_ratCast] }
    have hdegQ : Module.finrank ℚ (φ K).val = D := by
      rw [eL.finrank_eq, ← Module.finrank_mul_finrank ℚ k K.val, hfinK, mul_comm]
    refine ⟨hdegQ.le, ?_⟩
    change ((NumberField.discr (φ K).val).natAbs : ℝ) ≤ 2 * Q
    rw [NumberField.discr_eq_discr_of_ringEquiv _ e, ← Int.cast_natCast, Int.natCast_natAbs,
      Int.cast_abs]
    exact hle
  have hncard : (dyadicDiscrWindow S Q).ncard ≤ T.ncard := by
    rw [← Set.ncard_image_of_injective _ hφ]; exact Set.ncard_le_ncard himg hTfin
  have hbound : (T.ncard : ℝ) ≤
      (2 * ((2 ^ D + 2) ^ D * (D.choose (D / 2) : ℝ)) + 3) ^ (D + 1) * (D : ℝ) *
        (2 * Q) ^ (D * (D + 1)) :=
    PaperLib.NumberField.ncard_setOf_finrank_le_natAbs_discr_le_le_pow
      Ω D (X := 2 * Q) (by linarith)
  have hpow_pos : (0 : ℝ) ≤ (2 * Q) ^ (D * (D + 1)) := by positivity
  calc ((dyadicDiscrWindow S Q).ncard : ℝ)
      ≤ (T.ncard : ℝ) := by exact_mod_cast hncard
    _ ≤ ((2 * ((2 ^ D + 2) ^ D * (D.choose (D / 2) : ℝ)) + 3) ^ (D + 1) * (D : ℝ) + 1) *
          (2 * Q) ^ (D * (D + 1)) := by nlinarith
    _ = C₀ * Q ^ (D * (D + 1)) := by rw [mul_pow]; ring

/-- When `2 ≤ d` and `K ∈ extFamily k Ω d`, Minkowski's theorem gives `3 ≤ |d_{K.1}|`. -/
theorem three_le_abs_discr_of_mem_extFamily {k Ω : Type*} [Field k] [NumberField k] [Field Ω]
    [Algebra k Ω] {d : ℕ} (hd : 2 ≤ d)
    {K : {F : IntermediateField k Ω // FiniteDimensional k F}} (hK : K ∈ extFamily k Ω d) :
    (3 : ℝ) ≤ |(NumberField.discr K.val : ℝ)| := by
  have _ : IsScalarTower ℚ k K.val := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hfk : 1 ≤ Module.finrank ℚ k := Module.finrank_pos
  have hfK : 1 < Module.finrank ℚ K.val := by
    rw [← Module.finrank_mul_finrank ℚ k K.val, mem_extFamily_iff.mp hK]; nlinarith
  have hgt : (2 : ℤ) < |NumberField.discr K.val| := NumberField.abs_discr_gt_two hfK
  exact_mod_cast (show (3 : ℤ) ≤ |NumberField.discr K.val| by omega)

/-- When `2 ≤ d` and `K ∈ extFamily k Ω d`, `1 < log |d_{K.1}|`. -/
theorem one_lt_log_abs_discr_of_mem_extFamily {k Ω : Type*} [Field k] [NumberField k] [Field Ω]
    [Algebra k Ω] {d : ℕ} (hd : 2 ≤ d)
    {K : {F : IntermediateField k Ω // FiniteDimensional k F}} (hK : K ∈ extFamily k Ω d) :
    1 < Real.log |(NumberField.discr K.val : ℝ)| := by
  have h3 := three_le_abs_discr_of_mem_extFamily hd hK
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le Real.exp_one_lt_three h3)

/-! ### Boundedness and asymptotic comparison lemmas for `lowerCountExp` and `upperCountExp` -/

/-- For every `Q ≥ 1` and family `S`, `0 ≤ log |S(Q)| / log Q`. -/
theorem log_ncard_dyadicDiscrWindow_div_nonneg {k Ω : Type*} [Field k] [NumberField k] [Field Ω]
    [Algebra k Ω] (S : Set {F : IntermediateField k Ω // FiniteDimensional k F}) {Q : ℝ}
    (hQ : 1 ≤ Q) : 0 ≤ Real.log ((dyadicDiscrWindow S Q).ncard : ℝ) / Real.log Q := by
  refine div_nonneg ?_ (Real.log_nonneg hQ)
  rcases Nat.eq_zero_or_pos (dyadicDiscrWindow S Q).ncard with h0 | hpos
  · simp [h0]
  · exact Real.log_nonneg (by exact_mod_cast hpos)

/-- The counting quotient `Q ↦ log |S(Q)| / log Q` is always bounded below at `atTop`. -/
theorem isBoundedUnder_ge_dyadicDiscrWindow {k Ω : Type*} [Field k] [NumberField k] [Field Ω]
    [Algebra k Ω] (S : Set {F : IntermediateField k Ω // FiniteDimensional k F}) :
    IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun Q : ℝ ↦ Real.log ((dyadicDiscrWindow S Q).ncard : ℝ) / Real.log Q) :=
  ⟨0, eventually_map.mpr <|
    (eventually_ge_atTop 1).mono fun _ hQ ↦ log_ncard_dyadicDiscrWindow_div_nonneg S hQ⟩

/-- If `|S(Q)| ≤ C · Q ^ β` eventually (`0 < C`, `0 ≤ β`), then `upperCountExp S ≤ β`. -/
theorem upperCountExp_le_of_eventually_ncard_le {k Ω : Type*} [Field k] [NumberField k] [Field Ω]
    [Algebra k Ω] {S : Set {F : IntermediateField k Ω // FiniteDimensional k F}}
    {C β : ℝ} (hC : 0 < C) (hβ : 0 ≤ β)
    (hbound : ∀ᶠ Q : ℝ in Filter.atTop, ((dyadicDiscrWindow S Q).ncard : ℝ) ≤ C * Q ^ β) :
    upperCountExp S ≤ β := by
  rw [upperCountExp_def]
  refine le_of_forall_pos_le_add fun ε hε ↦
    Filter.limsup_le_of_le (isBoundedUnder_ge_dyadicDiscrWindow S).isCoboundedUnder_le ?_
  let B : ℝ := max (Real.exp 1) (Real.exp (max 0 (Real.log C) / ε))
  filter_upwards [hbound, eventually_gt_atTop B] with Q hQ_card hQB
  have hQe : Real.exp 1 < Q := lt_of_le_of_lt (le_max_left _ _) hQB
  have hQpos : 0 < Q := lt_trans (Real.exp_pos 1) hQe
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr one_pos])
  rcases Nat.eq_zero_or_pos (dyadicDiscrWindow S Q).ncard with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, zero_div]; linarith
  · have hlog_le : Real.log ((dyadicDiscrWindow S Q).ncard : ℝ) ≤
        Real.log C + β * Real.log Q := by
      calc Real.log ((dyadicDiscrWindow S Q).ncard : ℝ)
          ≤ Real.log (C * Q ^ β) := Real.log_le_log (by exact_mod_cast hpos) hQ_card
        _ = Real.log C + β * Real.log Q := by
            rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hQpos β).ne', Real.log_rpow hQpos]
    have hlt : max 0 (Real.log C) / ε < Real.log Q :=
      (Real.lt_log_iff_exp_lt hQpos).mpr (lt_of_le_of_lt (le_max_right _ _) hQB)
    have hlogC_div : Real.log C / Real.log Q ≤ ε := (div_le_iff₀ hlogQ_pos).mpr <| by
      linarith [le_max_right 0 (Real.log C), (div_lt_iff₀ hε).mp hlt]
    calc Real.log ((dyadicDiscrWindow S Q).ncard : ℝ) / Real.log Q
        ≤ (Real.log C + β * Real.log Q) / Real.log Q :=
          div_le_div_of_nonneg_right hlog_le hlogQ_pos.le
      _ = Real.log C / Real.log Q + β := by rw [add_div, mul_div_cancel_right₀ _ hlogQ_pos.ne']
      _ ≤ β + ε := by linarith

/-- For `S ⊆ extFamily k Ω d`, `Q ↦ log |S(Q)| / log Q` is bounded above at `atTop`. -/
theorem isBoundedUnder_le_dyadicDiscrWindow_of_subset_extFamily {k Ω : Type*} [Field k]
    [NumberField k] [Field Ω] [Algebra k Ω] {d : ℕ}
    {S : Set {F : IntermediateField k Ω // FiniteDimensional k F}} (hS : S ⊆ extFamily k Ω d) :
    IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun Q : ℝ ↦ Real.log ((dyadicDiscrWindow S Q).ncard : ℝ) / Real.log Q) := by
  obtain ⟨C, hC, hbound⟩ := exists_ncard_dyadicDiscrWindow_le_pow k d
  let N : ℕ := (d * Module.finrank ℚ k) * (d * Module.finrank ℚ k + 1)
  refine ⟨max 0 (Real.log C) + (N : ℝ), eventually_map.mpr ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with Q hQ
  have hQ1 : 1 ≤ Q := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlogQ1 : 1 ≤ Real.log Q := (Real.le_log_iff_exp_le (by linarith)).mpr hQ
  rcases Nat.eq_zero_or_pos (dyadicDiscrWindow S Q).ncard with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, zero_div]; positivity
  · have hlog_le : Real.log ((dyadicDiscrWindow S Q).ncard : ℝ) ≤
        Real.log C + (N : ℝ) * Real.log Q := by
      calc Real.log ((dyadicDiscrWindow S Q).ncard : ℝ)
          ≤ Real.log (C * Q ^ N) := Real.log_le_log (by exact_mod_cast hpos) (hbound S Q hS hQ1)
        _ = Real.log C + (N : ℝ) * Real.log Q := by
            rw [Real.log_mul hC.ne' (pow_pos (by linarith) _).ne', Real.log_pow]
    calc Real.log ((dyadicDiscrWindow S Q).ncard : ℝ) / Real.log Q
        ≤ (Real.log C + (N : ℝ) * Real.log Q) / Real.log Q :=
          div_le_div_of_nonneg_right hlog_le (by linarith)
      _ = Real.log C / Real.log Q + (N : ℝ) := by
          rw [add_div, mul_div_cancel_right₀ _ (by linarith)]
      _ ≤ max 0 (Real.log C) / Real.log Q + (N : ℝ) := by gcongr; exact le_max_right 0 _
      _ ≤ max 0 (Real.log C) + (N : ℝ) := by
          linarith [div_le_self (le_max_left 0 (Real.log C)) hlogQ1]

/-- For `S ⊆ extFamily k Ω d`, `0 ≤ lowerCountExp S ≤ upperCountExp S ≤ D (D + 1)`. -/
theorem countExp_bounds_of_subset_extFamily {k Ω : Type*} [Field k] [NumberField k] [Field Ω]
    [Algebra k Ω] {d : ℕ} {S : Set {F : IntermediateField k Ω // FiniteDimensional k F}}
    (hS : S ⊆ extFamily k Ω d) :
    0 ≤ lowerCountExp S ∧
      lowerCountExp S ≤ upperCountExp S ∧
      upperCountExp S ≤ (((d * Module.finrank ℚ k) * (d * Module.finrank ℚ k + 1) : ℕ) : ℝ) := by
  have hbdd_le := isBoundedUnder_le_dyadicDiscrWindow_of_subset_extFamily hS
  have hbdd_ge := isBoundedUnder_ge_dyadicDiscrWindow S
  refine ⟨?_, ?_, ?_⟩
  · rw [lowerCountExp_def]
    exact Filter.le_liminf_of_le hbdd_le.isCoboundedUnder_ge
      ((eventually_ge_atTop 1).mono fun _ hQ ↦ log_ncard_dyadicDiscrWindow_div_nonneg S hQ)
  · rw [lowerCountExp_def, upperCountExp_def]; exact Filter.liminf_le_limsup hbdd_le hbdd_ge
  · obtain ⟨C, hC, hbound⟩ := exists_ncard_dyadicDiscrWindow_le_pow k d
    refine upperCountExp_le_of_eventually_ncard_le hC (Nat.cast_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with Q hQ
    rw [Real.rpow_natCast]; exact hbound S Q hS hQ

/-- If `c · Q ^ α ≤ |S(Q)| ≤ C · Q ^ α` eventually (`0 < c`, `0 < C`), then
`log |S(Q)| / log Q → α` as `Q → ∞`. -/
theorem tendsto_log_ncard_dyadicDiscrWindow_div {k Ω : Type*} [Field k] [NumberField k] [Field Ω]
    [Algebra k Ω] {S : Set {F : IntermediateField k Ω // FiniteDimensional k F}}
    {c C α : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlo : ∀ᶠ Q : ℝ in Filter.atTop, c * Q ^ α ≤ ((dyadicDiscrWindow S Q).ncard : ℝ))
    (hhi : ∀ᶠ Q : ℝ in Filter.atTop, ((dyadicDiscrWindow S Q).ncard : ℝ) ≤ C * Q ^ α) :
    Tendsto (fun Q : ℝ ↦ Real.log ((dyadicDiscrWindow S Q).ncard : ℝ) / Real.log Q)
      Filter.atTop (𝓝 α) := by
  have hlim_lo : Tendsto (fun Q : ℝ ↦ Real.log c / Real.log Q + α) Filter.atTop (𝓝 α) := by
    simpa using (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
  have hlim_hi : Tendsto (fun Q : ℝ ↦ Real.log C / Real.log Q + α) Filter.atTop (𝓝 α) := by
    simpa using (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
  · filter_upwards [hlo, eventually_gt_atTop 1] with Q hQlo hQ1
    have hQpos : 0 < Q := by linarith
    have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ1
    have hlog_ge : Real.log c + α * Real.log Q ≤
        Real.log ((dyadicDiscrWindow S Q).ncard : ℝ) := by
      rw [← Real.log_rpow hQpos, ← Real.log_mul hc.ne' (Real.rpow_pos_of_pos hQpos α).ne']
      exact Real.log_le_log (mul_pos hc (Real.rpow_pos_of_pos hQpos α)) hQlo
    calc Real.log c / Real.log Q + α
        = (Real.log c + α * Real.log Q) / Real.log Q := by
            rw [add_div, mul_div_cancel_right₀ _ hlogQ_pos.ne']
      _ ≤ Real.log ((dyadicDiscrWindow S Q).ncard : ℝ) / Real.log Q :=
          div_le_div_of_nonneg_right hlog_ge hlogQ_pos.le
  · filter_upwards [hhi, hlo, eventually_gt_atTop 1] with Q hQhi hQlo hQ1
    have hQpos : 0 < Q := by linarith
    have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ1
    have hpos_card : 0 < ((dyadicDiscrWindow S Q).ncard : ℝ) :=
      lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hQpos α)) hQlo
    have hlog_le : Real.log ((dyadicDiscrWindow S Q).ncard : ℝ) ≤
        Real.log C + α * Real.log Q := by
      calc Real.log ((dyadicDiscrWindow S Q).ncard : ℝ)
          ≤ Real.log (C * Q ^ α) := Real.log_le_log hpos_card hQhi
        _ = Real.log C + α * Real.log Q := by
            rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hQpos α).ne', Real.log_rpow hQpos]
    calc Real.log ((dyadicDiscrWindow S Q).ncard : ℝ) / Real.log Q
        ≤ (Real.log C + α * Real.log Q) / Real.log Q :=
          div_le_div_of_nonneg_right hlog_le hlogQ_pos.le
      _ = Real.log C / Real.log Q + α := by rw [add_div, mul_div_cancel_right₀ _ hlogQ_pos.ne']

end HermiteMinkowski

/-! ### Faithful permutation action and transitive decomposition of `extFamily` -/

section GaloisGroupFamily

/-- The canonical permutation representation of `Aut_k(K̃)` into `Equiv.Perm (Fin d)`. -/
noncomputable def normalClosurePermHom {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ}
    (K : {F : IntermediateField k Ω // FiniteDimensional k F})
    (e : (K.val →ₐ[k] IntermediateField.normalClosure k K.val Ω) ≃ Fin d) :
    (IntermediateField.normalClosure k K.val Ω ≃ₐ[k]
      IntermediateField.normalClosure k K.val Ω) →* Equiv.Perm (Fin d) :=
  e.permCongrHom.toMonoidHom.comp
    (MulAction.toPermHom
      (IntermediateField.normalClosure k K.val Ω ≃ₐ[k] IntermediateField.normalClosure k K.val Ω)
      (K.val →ₐ[k] IntermediateField.normalClosure k K.val Ω))

@[simp]
theorem normalClosurePermHom_apply {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ}
    (K : {F : IntermediateField k Ω // FiniteDimensional k F})
    (e : (K.val →ₐ[k] IntermediateField.normalClosure k K.val Ω) ≃ Fin d)
    (σ : IntermediateField.normalClosure k K.val Ω ≃ₐ[k]
      IntermediateField.normalClosure k K.val Ω)
    (τ : K.val →ₐ[k] IntermediateField.normalClosure k K.val Ω) :
    normalClosurePermHom K e σ (e τ) = e (σ.toAlgHom.comp τ) := by
  simp [normalClosurePermHom, AlgEquiv.smul_algHom_def]

/-- **Faithfulness of `normalClosurePermHom`.** -/
theorem normalClosurePermHom_injective {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ}
    (K : {F : IntermediateField k Ω // FiniteDimensional k F})
    (e : (K.val →ₐ[k] IntermediateField.normalClosure k K.val Ω) ≃ Fin d) :
    Function.Injective (normalClosurePermHom K e) := by
  have htop :
      IntermediateField.normalClosure k K.val (IntermediateField.normalClosure k K.val Ω) = ⊤ := by
    rw [normalClosure_def]; exact TauCeti.normalClosure_iSup_fieldRange_eq_top k K.val Ω
  have _ : FaithfulSMul
      (IntermediateField.normalClosure k K.val Ω ≃ₐ[k] IntermediateField.normalClosure k K.val Ω)
      (K.val →ₐ[k] IntermediateField.normalClosure k K.val Ω) :=
    TauCeti.FieldTheory.faithfulSMul_of_normalClosure_eq_top htop
  exact e.permCongrHom.injective.comp MulAction.toPerm_injective

/-- **Subgroup-range characterization of `galoisGroupFamily`.** -/
theorem mem_galoisGroupFamily_iff_permRange {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] {d : ℕ} {G : Subgroup (Equiv.Perm (Fin d))}
    {K : {F : IntermediateField k Ω // FiniteDimensional k F}} :
    K ∈ galoisGroupFamily k Ω d G ↔
      K ∈ extFamily k Ω d ∧
        ∃ e : (K.val →ₐ[k] IntermediateField.normalClosure k K.val Ω) ≃ Fin d,
          (normalClosurePermHom K e).range = G := by
  rw [mem_galoisGroupFamily_iff, mem_extFamily_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨e, φ, hφ⟩
    refine ⟨e, ?_⟩
    have hcomp : ∀ σ, normalClosurePermHom K e σ = (φ σ : Equiv.Perm (Fin d)) := fun σ ↦ by
      ext i; obtain ⟨τ, rfl⟩ := e.surjective i; rw [normalClosurePermHom_apply, hφ]
    ext g; simp only [MonoidHom.mem_range, hcomp]
    exact ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ (φ σ).property, fun hg ↦ ⟨φ.symm ⟨g, hg⟩, by simp⟩⟩
  · rintro ⟨e, hrange⟩
    let f := normalClosurePermHom K e
    have hf : Function.Injective f := normalClosurePermHom_injective K e
    let φ₀ := MulEquiv.ofBijective f.rangeRestrict
      ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
    let φ := φ₀.trans (MulEquiv.subgroupCongr hrange)
    refine ⟨e, φ, fun σ τ ↦ ?_⟩
    have hcoe : (φ σ : Equiv.Perm (Fin d)) = f σ := rfl
    rw [hcoe, normalClosurePermHom_apply]

private theorem normal_normalClosure_of_equiv_fin {k Ω : Type*} [Field k] [NumberField k]
    [Field Ω] [Algebra k Ω] {d : ℕ}
    {K : {F : IntermediateField k Ω // FiniteDimensional k F}}
    (hdeg : Module.finrank k K.val = d)
    (e : (K.val →ₐ[k] IntermediateField.normalClosure k K.val Ω) ≃ Fin d) :
    Normal k (IntermediateField.normalClosure k K.val Ω) ∧
      ∀ x : K.val, ((minpoly k x).map (algebraMap k Ω)).Splits := by
  classical
  let M := IntermediateField.normalClosure k K.val Ω
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k K.val
  have hα_int : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  have hdeg_p : (minpoly k α).natDegree = d := by
    have hfr := IntermediateField.adjoin.finrank hα_int; rw [hα] at hfr
    exact hfr.symm.trans
      ((IntermediateField.topEquiv (F := k) (E := K.val)).toLinearEquiv.finrank_eq.trans hdeg)
  let pM : Polynomial M := (minpoly k α).map (algebraMap k M)
  have hpM_ne : pM ≠ 0 := ((minpoly.monic hα_int).map (algebraMap k M)).ne_zero
  let evalα : (K.val →ₐ[k] M) → {r : M // r ∈ pM.roots.toFinset} := fun τ ↦
    ⟨τ α, Multiset.mem_toFinset.mpr <| (mem_roots hpM_ne).mpr <| by
      rw [IsRoot.def, eval_map, ← aeval_def, aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have heval_inj : Function.Injective evalα := fun τ₁ τ₂ h ↦ by
    let E : IntermediateField k K.val :=
      { toSubalgebra := AlgHom.equalizer τ₁ τ₂
        inv_mem' := fun x hx ↦ by
          change τ₁ x⁻¹ = τ₂ x⁻¹
          have hx' : τ₁ x = τ₂ x := hx
          rw [map_inv₀, map_inv₀, hx'] }
    have htop : (⊤ : IntermediateField k K.val) ≤ E := by
      rw [← hα, IntermediateField.adjoin_simple_le_iff]; exact congrArg Subtype.val h
    ext x
    exact congrArg Subtype.val
      (show τ₁ x = τ₂ x from htop (show x ∈ (⊤ : IntermediateField k K.val) from trivial))
  have hcard_le : d ≤ pM.roots.toFinset.card := by
    have h1 := Fintype.card_le_of_injective evalα heval_inj
    rwa [Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin] at h1
  have hpM_deg : pM.natDegree = d := by
    rw [natDegree_map_eq_of_injective (algebraMap k M).injective, hdeg_p]
  have hpM_splits : pM.Splits :=
    splits_iff_card_roots.mpr (le_antisymm (card_roots' pM)
      (hpM_deg.trans_le (hcard_le.trans (Multiset.toFinset_card_le _))))
  have hsplitΩ : ∀ x : K.val, ((minpoly k x).map (algebraMap k Ω)).Splits := fun x ↦ by
    let ι₀ : K.val →ₐ[k] M := (normalClosure.algHomEquiv k K.val Ω).symm K.val.val
    have hx_mem : ι₀ x ∈ IntermediateField.adjoin k ({ι₀ α} : Set M) := by
      have hx0 : x ∈ IntermediateField.adjoin k ({α} : Set K.val) := by rw [hα]; trivial
      have hmap : (IntermediateField.adjoin k ({α} : Set K.val)).map ι₀ ≤
          IntermediateField.adjoin k ({ι₀ α} : Set M) := by
        rw [IntermediateField.adjoin_map, Set.image_singleton]
      exact hmap ⟨x, hx0, rfl⟩
    have hspM : ((minpoly k x).map (algebraMap k M)).Splits := by
      rw [← minpoly.algHom_eq ι₀ ι₀.injective x]
      refine splits_of_mem_adjoin k M (S := {ι₀ α}) (fun s hs ↦ ?_) hx_mem
      rw [Set.mem_singleton_iff.mp hs]
      exact ⟨Algebra.IsIntegral.isIntegral _, minpoly.algHom_eq ι₀ ι₀.injective α ▸ hpM_splits⟩
    have hmapΩ := hspM.map M.val.toRingHom
    have hcomp : M.val.toRingHom.comp (algebraMap k M) = algebraMap k Ω := rfl
    rwa [Polynomial.map_map, hcomp] at hmapΩ
  have hNC : IsNormalClosure k K.val M :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := k) (K := K.val) (L := Ω) hsplitΩ
  exact ⟨@IsNormalClosure.normal k K.val M _ _ _ _ _ hNC, hsplitΩ⟩

/-- **Pretransitivity of the Galois permutation group.** -/
theorem isPretransitive_of_mem_galoisGroupFamily {k Ω : Type*} [Field k] [NumberField k]
    [Field Ω] [Algebra k Ω] {d : ℕ} {G : Subgroup (Equiv.Perm (Fin d))}
    {K : {F : IntermediateField k Ω // FiniteDimensional k F}}
    (hK : K ∈ galoisGroupFamily k Ω d G) : MulAction.IsPretransitive G (Fin d) := by
  obtain ⟨hdeg, e, φ, hφ⟩ := mem_galoisGroupFamily_iff.mp hK
  have _ : Normal k (IntermediateField.normalClosure k K.val Ω) :=
    (normal_normalClosure_of_equiv_fin hdeg e).1
  refine ⟨fun i j ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq
    (IntermediateField.normalClosure k K.val Ω ≃ₐ[k] IntermediateField.normalClosure k K.val Ω)
    (e.symm i) (e.symm j)
  refine ⟨φ σ, ?_⟩; change (φ σ : Equiv.Perm (Fin d)) i = j
  calc (φ σ : Equiv.Perm (Fin d)) i
      = (φ σ : Equiv.Perm (Fin d)) (e (e.symm i)) := by rw [e.apply_symm_apply]
    _ = e (σ.toAlgHom.comp (e.symm i)) := (hφ σ (e.symm i)).symm
    _ = e (e.symm j) := congrArg e hσ
    _ = j := e.apply_symm_apply j

/-- Non-pretransitive subgroups have empty `galoisGroupFamily`. -/
theorem galoisGroupFamily_eq_empty_of_not_isPretransitive {k Ω : Type*} [Field k] [NumberField k]
    [Field Ω] [Algebra k Ω] {d : ℕ} {G : Subgroup (Equiv.Perm (Fin d))}
    (hG : ¬ MulAction.IsPretransitive G (Fin d)) : galoisGroupFamily k Ω d G = ∅ := by
  ext K; simp only [Set.mem_empty_iff_false, iff_false]
  exact fun hK ↦ hG (isPretransitive_of_mem_galoisGroupFamily hK)

/-- **Exact splitting criterion for the union of transitive Galois closure families.** -/
theorem mem_biUnion_galoisGroupFamily_iff {k Ω : Type*} [Field k] [NumberField k] [Field Ω]
    [Algebra k Ω] {d : ℕ} {K : {F : IntermediateField k Ω // FiniteDimensional k F}} :
    K ∈ (⋃ (G : Subgroup (Equiv.Perm (Fin d))) (_ : MulAction.IsPretransitive G (Fin d)),
        galoisGroupFamily k Ω d G) ↔
      K ∈ extFamily k Ω d ∧ ∀ x : K.val, ((minpoly k x).map (algebraMap k Ω)).Splits := by
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨?_, ?_⟩
  · rintro ⟨G, _, hK⟩
    obtain ⟨hdeg, e, _, _⟩ := mem_galoisGroupFamily_iff.mp hK
    exact ⟨mem_extFamily_iff.mpr hdeg, (normal_normalClosure_of_equiv_fin hdeg e).2⟩
  · rintro ⟨hdeg, hsplits⟩
    classical
    let M := IntermediateField.normalClosure k K.val Ω
    have hNC : IsNormalClosure k K.val M :=
      Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := k) (K := K.val) (L := Ω) hsplits
    have _ : Normal k M := @IsNormalClosure.normal k K.val M _ _ _ _ _ hNC
    have _ : Nonempty (K.val →ₐ[k] M) := ⟨(normalClosure.algHomEquiv k K.val Ω).symm K.val.val⟩
    have hcard : Fintype.card (K.val →ₐ[k] M) = d :=
      (AlgHom.card_of_normal (F := k) (L := K.val) (M := M)).trans (mem_extFamily_iff.mp hdeg)
    let e : (K.val →ₐ[k] M) ≃ Fin d := Fintype.equivFinOfCardEq hcard
    let G : Subgroup (Equiv.Perm (Fin d)) := (normalClosurePermHom K e).range
    have hmem : K ∈ galoisGroupFamily k Ω d G :=
      mem_galoisGroupFamily_iff_permRange.mpr ⟨hdeg, e, rfl⟩
    exact ⟨G, isPretransitive_of_mem_galoisGroupFamily hmem, hmem⟩

/-- **Transitive permutation-group decomposition over an algebraically closed ambient field.** -/
theorem extFamily_eq_biUnion_galoisGroupFamily (k Ω : Type*) [Field k] [NumberField k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] (d : ℕ) :
    extFamily k Ω d =
      ⋃ (G : Subgroup (Equiv.Perm (Fin d))) (_ : MulAction.IsPretransitive G (Fin d)),
        galoisGroupFamily k Ω d G := by
  ext K; rw [mem_biUnion_galoisGroupFamily_iff]
  exact (and_iff_left fun _ ↦ IsAlgClosed.splits _).symm

/-- **Transitive permutation-group decomposition over a normal ambient extension.** -/
theorem extFamily_eq_biUnion_galoisGroupFamily_of_normal (k Ω : Type*) [Field k] [NumberField k]
    [Field Ω] [Algebra k Ω] [Normal k Ω] (d : ℕ) :
    extFamily k Ω d =
      ⋃ (G : Subgroup (Equiv.Perm (Fin d))) (_ : MulAction.IsPretransitive G (Fin d)),
        galoisGroupFamily k Ω d G := by
  ext K; rw [mem_biUnion_galoisGroupFamily_iff]
  refine (and_iff_left fun x ↦ ?_).symm
  rw [← minpoly.algHom_eq K.val.val K.val.val.injective x]
  exact Normal.splits (inferInstance : Normal k Ω) (K.val.val x)

/-- The full symmetric subgroup `⊤ ≤ Equiv.Perm (Fin d)` always acts pretransitively on `Fin d`. -/
private theorem isPretransitive_top_perm_fin (d : ℕ) :
    MulAction.IsPretransitive (⊤ : Subgroup (Equiv.Perm (Fin d))) (Fin d) := by classical
  refine ⟨fun i j ↦ ⟨⟨Equiv.swap i j, Subgroup.mem_top _⟩, ?_⟩⟩
  change Equiv.swap i j i = j; exact Equiv.swap_apply_left i j

/-- At degree `d = 1`, `galoisGroupFamily k Ω 1 ⊤` coincides with `extFamily k Ω 1`. -/
theorem galoisGroupFamily_one_top_eq_extFamily (k Ω : Type*) [Field k] [NumberField k] [Field Ω]
    [Algebra k Ω] : galoisGroupFamily k Ω 1 ⊤ = extFamily k Ω 1 := by classical
  refine Set.Subset.antisymm (galoisGroupFamily_subset_extFamily k Ω 1 ⊤) fun K hK ↦ ?_
  have hKbot : K = ⟨⊥, inferInstance⟩ := by
    rwa [extFamily_one_eq_singleton, Set.mem_singleton_iff] at hK
  subst hKbot
  have _ : Normal k (⊥ : IntermediateField k Ω) :=
    Normal.of_algEquiv (IntermediateField.botEquiv k Ω).symm
  let M := IntermediateField.normalClosure k (⊥ : IntermediateField k Ω) Ω
  have hM : M = ⊥ := IntermediateField.normalClosure_of_normal (⊥ : IntermediateField k Ω)
  have _ : Normal k M := hM ▸ inferInstance
  have _ : Nonempty ((⊥ : IntermediateField k Ω) →ₐ[k] M) :=
    ⟨(normalClosure.algHomEquiv k (⊥ : IntermediateField k Ω) Ω).symm
      (⊥ : IntermediateField k Ω).val⟩
  have hcard : Fintype.card ((⊥ : IntermediateField k Ω) →ₐ[k] M) = 1 :=
    (AlgHom.card_of_normal (F := k) (L := (⊥ : IntermediateField k Ω)) (M := M)).trans
      IntermediateField.finrank_bot
  let e : ((⊥ : IntermediateField k Ω) →ₐ[k] M) ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  exact mem_galoisGroupFamily_iff_permRange.mpr ⟨hK, e, Subsingleton.elim _ _⟩

/-- **Every quadratic extension has Galois closure group `S_2` in every ambient field `Ω / k`.** -/
theorem galoisGroupFamily_two_top_eq_extFamily (k Ω : Type*) [Field k] [NumberField k] [Field Ω]
    [Algebra k Ω] : galoisGroupFamily k Ω 2 ⊤ = extFamily k Ω 2 := by classical
  refine Set.Subset.antisymm (galoisGroupFamily_subset_extFamily k Ω 2 ⊤) fun K hK ↦ ?_
  have hdeg : Module.finrank k K.val = 2 := mem_extFamily_iff.mp hK
  have _ : Algebra.IsQuadraticExtension k K.val := ⟨hdeg⟩
  have _ : Normal k K.val := inferInstance
  let M := IntermediateField.normalClosure k K.val Ω
  have hM : M = K.val := IntermediateField.normalClosure_of_normal K.val
  have _ : Normal k M := hM ▸ inferInstance
  have _ : IsGalois k M := ⟨⟩
  have hdegM : Module.finrank k M = 2 := by rw [hM, hdeg]
  have _ : Nonempty (K.val →ₐ[k] M) := ⟨(normalClosure.algHomEquiv k K.val Ω).symm K.val.val⟩
  have hcard : Fintype.card (K.val →ₐ[k] M) = 2 :=
    (AlgHom.card_of_normal (F := k) (L := K.val) (M := M)).trans hdeg
  let e : (K.val →ₐ[k] M) ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  refine mem_galoisGroupFamily_iff_permRange.mpr ⟨hK, e, eq_top_iff.mpr fun g _ ↦ ?_⟩
  have hcard_dom : Fintype.card (M ≃ₐ[k] M) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdegM]
  have hcard_cod : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
  exact ((Fintype.bijective_iff_injective_and_card (normalClosurePermHom K e)).mpr
    ⟨normalClosurePermHom_injective K e, hcard_dom.trans hcard_cod.symm⟩).2 g

end GaloisGroupFamily

/-! ### Quadratic extension family over `ℚ`: exact bounds and counting exponents `α = β = 1` -/

section QuadraticRat

/-- **Discriminant injectivity on `extFamily ℚ Ω 2`.** -/
theorem injOn_discr_extFamily_rat_two (Ω : Type*) [Field Ω] [Algebra ℚ Ω] :
    Set.InjOn (fun K : {F : IntermediateField ℚ Ω // FiniteDimensional ℚ F} ↦
      NumberField.discr K.val) (extFamily ℚ Ω 2) := by
  have hex : Nonempty (ℚ →+* Ω) := ⟨algebraMap ℚ Ω⟩
  obtain ⟨f⟩ := hex
  have _ : CharZero Ω := ⟨fun _ _ h ↦ Nat.cast_injective (R := ℚ) (f.injective (by simpa using h))⟩
  have halg : ‹Algebra ℚ Ω› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst halg
  intro K₁ hK₁ K₂ hK₂ hdiscr
  have hdiscr' : NumberField.discr K₁.val = NumberField.discr K₂.val := hdiscr
  have hdeg₁ : Module.finrank ℚ K₁.val = 2 := mem_extFamily_iff.mp hK₁
  have hdeg₂ : Module.finrank ℚ K₂.val = 2 := mem_extFamily_iff.mp hK₂
  have hmod : ∀ (E : IntermediateField ℚ Ω),
      @Module.finrank ℚ E _ _ Algebra.toModule = Module.finrank ℚ E := fun E ↦
    congrArg (@Module.finrank ℚ E _ _) (Subsingleton.elim Algebra.toModule E.module')
  set D : ℤ := NumberField.discr K₁.val
  have : Algebra.IsQuadraticExtension ℚ K₁.val := ⟨(hmod K₁.val).trans hdeg₁⟩
  have : Algebra.IsQuadraticExtension ℚ K₂.val := ⟨(hmod K₂.val).trans hdeg₂⟩
  obtain ⟨δ₁, hδ₁⟩ := NumberField.QuadraticField.exists_sq_eq_discr K₁.val
  obtain ⟨δ₂, hδ₂⟩ := NumberField.QuadraticField.exists_sq_eq_discr K₂.val
  change δ₂ ^ 2 = (NumberField.discr K₂.val : K₂.val) at hδ₂
  rw [← hdiscr'] at hδ₂
  have hfund : Int.IsFundamentalDiscr D :=
    NumberField.QuadraticField.isFundamentalDiscr_discr K₁.val
  have hD_ne_one : D ≠ 1 := by
    have hgt : (2 : ℤ) < |D| :=
      NumberField.abs_discr_gt_two (by rw [hmod K₁.val, hdeg₁]; decide)
    rintro h1; rw [h1] at hgt; norm_num at hgt
  have hnsq : ¬ IsSquare (D : ℚ) := hfund.not_isSquare_rat hD_ne_one
  have hδ₁_not_bot : δ₁ ∉ (⊥ : IntermediateField ℚ K₁.val) := by
    rintro ⟨q, hq⟩; refine hnsq ⟨q, (algebraMap ℚ K₁.val).injective ?_⟩
    change algebraMap ℚ K₁.val q = δ₁ at hq
    have hδ₁' : δ₁ ^ 2 = (D : K₁.val) := hδ₁
    rw [map_mul, hq, ← sq, hδ₁']; simp
  have hgen₁ : IntermediateField.adjoin ℚ ({δ₁} : Set K₁.val) = ⊤ := by
    let A := IntermediateField.adjoin ℚ ({δ₁} : Set K₁.val)
    have _ : FiniteDimensional ℚ A :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ₁)
    have hlt : 1 < Module.finrank ℚ A := by
      by_contra hle
      have h1 : Module.finrank ℚ A = 1 := by have := Module.finrank_pos (R := ℚ) (M := A); omega
      exact hδ₁_not_bot (intermediateField_eq_bot_of_finrank_eq_one h1 ▸
        IntermediateField.mem_adjoin_simple_self ℚ δ₁)
    have hdvd := Module.finrank_mul_finrank ℚ A K₁.val
    have hpos : 0 < Module.finrank A K₁.val := Module.finrank_pos
    have hK₁_alg : @Module.finrank ℚ K₁.val _ _ Algebra.toModule = 2 := (hmod K₁.val).trans hdeg₁
    have heq2 : Module.finrank ℚ A = 2 := by nlinarith
    exact intermediateField_eq_of_le_of_finrank_eq le_top
      (heq2.trans (hK₁_alg.symm.trans
        (IntermediateField.topEquiv (F := ℚ) (E := K₁.val)).toLinearEquiv.finrank_eq.symm))
  have hsqΩ : (δ₁ : Ω) ^ 2 = (δ₂ : Ω) ^ 2 :=
    (show (δ₁ : Ω) ^ 2 = (D : Ω) by exact_mod_cast hδ₁).trans
      (show (δ₂ : Ω) ^ 2 = (D : Ω) by exact_mod_cast hδ₂).symm
  have hmem₂ : (δ₁ : Ω) ∈ K₂.val := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqΩ with heq | hneg
    · rw [heq]; exact δ₂.property
    · rw [hneg]; exact neg_mem δ₂.property
  have hle : K₁.val ≤ K₂.val := fun x hx ↦ by
    have hx' : (⟨x, hx⟩ : K₁.val) ∈ IntermediateField.adjoin ℚ ({δ₁} : Set K₁.val) := by
      rw [hgen₁]; trivial
    have hmap : (IntermediateField.adjoin ℚ ({δ₁} : Set K₁.val)).map K₁.val.val ≤ K₂.val := by
      rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_simple_le_iff]
      exact hmem₂
    exact hmap ⟨⟨x, hx⟩, hx', rfl⟩
  exact Subtype.ext (intermediateField_eq_of_le_of_finrank_eq hle (hdeg₁.trans hdeg₂.symm))

/-- **Linear upper bound on quadratic dyadic windows over `ℚ`.** -/
theorem ncard_dyadicDiscrWindow_extFamily_rat_two_le (Ω : Type*) [Field Ω] [Algebra ℚ Ω]
    {Q : ℝ} (hQ : 0 ≤ Q) :
    ((dyadicDiscrWindow (extFamily ℚ Ω 2) Q).ncard : ℝ) ≤ 4 * Q + 4 := by classical
  have hfin := finite_dyadicDiscrWindow (extFamily ℚ Ω 2) Q
  let F := hfin.toFinset; let N : ℤ := (⌊2 * Q⌋₊ : ℤ)
  have hmaps : Set.MapsTo (fun K : {F : IntermediateField ℚ Ω // FiniteDimensional ℚ F} ↦
      NumberField.discr K.val) (F : Set _) (Finset.Icc (-N) N : Set ℤ) := fun K hK ↦ by
    obtain ⟨_, _, hle⟩ := mem_dyadicDiscrWindow_iff.mp (hfin.mem_toFinset.mp hK)
    have habs : (NumberField.discr K.val).natAbs ≤ ⌊2 * Q⌋₊ :=
      Nat.le_floor (by rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs])
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (abs_le.mp
      (Int.natCast_natAbs _ ▸ Int.ofNat_le.mpr habs)))
  have hinj := (injOn_discr_extFamily_rat_two Ω).mono fun _ hK ↦
    (mem_dyadicDiscrWindow_iff.mp (hfin.mem_toFinset.mp hK)).1
  have hcard : F.card ≤ 2 * ⌊2 * Q⌋₊ + 1 :=
    (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq (by rw [Int.card_Icc]; omega)
  have hncard := Set.ncard_eq_toFinset_card _ hfin
  have hfloor : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by positivity)
  calc ((dyadicDiscrWindow (extFamily ℚ Ω 2) Q).ncard : ℝ)
      ≤ ((2 * ⌊2 * Q⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast (hncard ▸ hcard)
    _ = 2 * (⌊2 * Q⌋₊ : ℝ) + 1 := by push_cast; ring
    _ ≤ 4 * Q + 4 := by linarith

private theorem sum_inv_odd_sq_le_quarter (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 4 := by
  have hterm : ∀ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤
      (1 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hpos1 : (0 : ℝ) < (k : ℝ) := by linarith
    have hpos2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [div_sub_div _ _ hpos1.ne' hpos2.ne',
      show (1 * ((k + 1 : ℕ) : ℝ) - (k : ℝ) * 1) = 1 by push_cast; ring,
      show (1 / 4 : ℝ) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) =
        1 / (4 * (k : ℝ) * ((k + 1 : ℕ) : ℝ)) by ring]
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
  have htel : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) =
      1 - 1 / ((m + 1 : ℕ) : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
  calc (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2)
      ≤ (1 / 4 : ℝ) * (1 - 1 / ((K + 1 : ℕ) : ℝ)) :=
        (Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.mul_sum, htel K])
    _ ≤ 1 / 4 := by linarith [show (0 : ℝ) ≤ 1 / ((K + 1 : ℕ) : ℝ) by positivity]

/-- **Elementary dyadic sieve for squarefree integers `n ≡ 1 (mod 4)`.** -/
private theorem card_squarefree_mod_four_eq_one_Ioc_ge {Q : ℝ} (hQ : 32 ≤ Q) :
    (1 / 32 : ℝ) * Q ≤
      (((Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun n ↦ Squarefree n ∧ n % 4 = 1)).card : ℝ) := by
  classical
  set A := ⌊Q⌋₊; set B := ⌊2 * Q⌋₊
  set I := (Finset.Ioc A B).filter (fun n ↦ n % 4 = 1)
  set S := (Finset.Ioc A B).filter (fun n ↦ Squarefree n ∧ n % 4 = 1)
  set Bad := (Finset.Ioc A B).filter (fun n ↦ ¬ Squarefree n ∧ n % 4 = 1)
  have hI_card : Q / 4 - 1 ≤ (I.card : ℝ) := by
    have hAB : A ≤ B := Nat.floor_mono (by linarith)
    let g : ℕ → ℕ := fun r ↦ A + 4 * r + ((4 - A % 4) % 4 + 1)
    have hmaps : Set.MapsTo g (Finset.range ((B - A) / 4) : Set ℕ) (I : Set ℕ) := fun r hr ↦ by
      have hr' : r < (B - A) / 4 := Finset.mem_range.mp (Finset.mem_coe.mp hr)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩) <;>
        (dsimp only [g]; omega)
    have hinj : Set.InjOn g (Finset.range ((B - A) / 4) : Set ℕ) := fun _ _ _ _ h ↦ by
      dsimp only [g] at h; omega
    have hle_nat : (B - A) / 4 ≤ I.card := by simpa using Finset.card_le_card_of_injOn g hmaps hinj
    have hL_gt : Q - 1 < ((B - A : ℕ) : ℝ) := by
      rw [Nat.cast_sub hAB]
      linarith [Nat.floor_le (by linarith : 0 ≤ Q), Nat.lt_floor_add_one (2 * Q)]
    have hdiv_real : ((B - A : ℕ) : ℝ) ≤ 4 * (((B - A) / 4 : ℕ) : ℝ) + 3 := by
      exact_mod_cast (show B - A ≤ 4 * ((B - A) / 4) + 3 by omega)
    linarith [show (((B - A) / 4 : ℕ) : ℝ) ≤ (I.card : ℝ) by exact_mod_cast hle_nat]
  let K := ⌊Real.sqrt (2 * Q) / 2⌋₊
  let Bk : ℕ → Finset ℕ := fun k ↦
    (Finset.Ioc A B).filter (fun n ↦ (2 * k + 1) ^ 2 ∣ n ∧ n % 4 = 1)
  have hBad_sub : Bad ⊆ (Finset.Icc 1 K).biUnion Bk := fun n hn ↦ by
    obtain ⟨hnIoc, hnsf, hn4⟩ := Finset.mem_filter.mp hn
    rw [Nat.squarefree_iff_prime_squarefree] at hnsf; push Not at hnsf
    obtain ⟨p, hp, hp2⟩ := hnsf
    obtain ⟨k, rfl⟩ := hp.odd_of_ne_two (by rintro rfl; obtain ⟨_, hq⟩ := hp2; omega)
    have hp2' : (2 * k + 1) ^ 2 ∣ n := by simpa [sq] using hp2
    have hn_le_2Q : ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * Q := by
      have h1 : (2 * k + 1) ^ 2 ≤ B :=
        (Nat.le_of_dvd (by have := (Finset.mem_Ioc.mp hnIoc).1; omega) hp2').trans
          (Finset.mem_Ioc.mp hnIoc).2
      have h12 : (((2 * k + 1) ^ 2 : ℕ) : ℝ) ≤ 2 * Q :=
        (show (((2 * k + 1) ^ 2 : ℕ) : ℝ) ≤ (B : ℝ) by exact_mod_cast h1).trans
          (Nat.floor_le (by linarith))
      simpa using h12
    have hk_le : k ≤ K := Nat.le_floor <| by
      have hle_sqrt := (Real.le_sqrt (by positivity) (by linarith)).mpr hn_le_2Q
      have hcast : 2 * (k : ℝ) + 1 = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
      linarith
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨by have := hp.two_le; omega, hk_le⟩,
      Finset.mem_filter.mpr ⟨hnIoc, hp2', hn4⟩⟩
  have hBk_card : ∀ k ∈ Finset.Icc 1 K,
      ((Bk k).card : ℝ) ≤ Q / (4 * ((2 * k + 1 : ℕ) : ℝ) ^ 2) + 1 := fun k _ ↦ by
    by_cases hne : (Bk k).Nonempty
    · let n₀ := (Bk k).min' hne; let M' := 4 * (2 * k + 1) ^ 2
      have hM'_pos : 0 < M' := by positivity
      have hn₀_mem : n₀ ∈ Bk k := Finset.min'_mem (Bk k) hne
      have hn₀_gt : Q < (n₀ : ℝ) := lt_of_lt_of_le (by simpa [A] using Nat.lt_floor_add_one Q)
        (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₀_mem).1).1)
      have hcop : Nat.Coprime ((2 * k + 1) ^ 2) 4 := by
        refine (Nat.coprime_pow_left_iff (by norm_num) _ _).mpr ?_
        have hcop2 : Nat.Coprime (2 * k + 1) 2 := Nat.coprime_two_right.mpr ⟨k, rfl⟩
        simpa using hcop2.mul_right hcop2
      let qmap : ℕ → ℕ := fun n ↦ (n - n₀) / M'
      have hmaps_q : Set.MapsTo qmap (Bk k : Set ℕ)
          (Finset.range (⌊Q / (M' : ℝ)⌋₊ + 1) : Set ℕ) := fun n hn ↦ by
        have hn' := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
        have hn_le_2Q : (n : ℝ) ≤ 2 * Q :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn'.1).2).trans (Nat.floor_le (by linarith))
        have hdiff_lt : ((n - n₀ : ℕ) : ℝ) < Q := by
          rw [Nat.cast_sub (Finset.min'_le (Bk k) n (Finset.mem_coe.mp hn))]; linarith
        refine Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)))
        exact (le_div_iff₀ (by exact_mod_cast hM'_pos)).mpr
          ((show (qmap n : ℝ) * (M' : ℝ) ≤ ((n - n₀ : ℕ) : ℝ) by
            exact_mod_cast Nat.div_mul_le_self (n - n₀) M').trans hdiff_lt.le)
      have hinj_q : Set.InjOn qmap (Bk k : Set ℕ) := fun n₁ hn₁ n₂ hn₂ hq ↦ by
        have hn₁_m := Finset.mem_coe.mp hn₁; have hn₂_m := Finset.mem_coe.mp hn₂
        have hdvdM : ∀ n ∈ Bk k, M' ∣ n - n₀ := fun n hn_m ↦ by
          have hn_f := Finset.mem_filter.mp hn_m; have hn₀_f := Finset.mem_filter.mp hn₀_mem
          have hmod_sq : n₀ ≡ n [MOD (2 * k + 1) ^ 2] := by
            change n₀ % ((2 * k + 1) ^ 2) = n % ((2 * k + 1) ^ 2)
            rw [Nat.dvd_iff_mod_eq_zero.mp hn₀_f.2.1, Nat.dvd_iff_mod_eq_zero.mp hn_f.2.1]
          have hmod_4 : n₀ ≡ n [MOD 4] := by change n₀ % 4 = n % 4; rw [hn₀_f.2.2, hn_f.2.2]
          have hmod_M : n₀ ≡ n [MOD M'] := by
            rw [show M' = (2 * k + 1) ^ 2 * 4 by ring]
            exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_sq, hmod_4⟩
          exact (Nat.modEq_iff_dvd' (Finset.min'_le (Bk k) n hn_m)).mp hmod_M
        have hsub_eq := (Nat.div_mul_cancel (hdvdM n₁ hn₁_m)).symm.trans
          (congrArg (· * M') hq |>.trans (Nat.div_mul_cancel (hdvdM n₂ hn₂_m)))
        have := Finset.min'_le (Bk k) n₁ hn₁_m; have := Finset.min'_le (Bk k) n₂ hn₂_m; omega
      have hcard_le : (Bk k).card ≤ ⌊Q / (M' : ℝ)⌋₊ + 1 := by
        simpa using Finset.card_le_card_of_injOn qmap hmaps_q hinj_q
      have hfl_le : (⌊Q / (M' : ℝ)⌋₊ : ℝ) ≤ Q / (M' : ℝ) :=
        Nat.floor_le (div_nonneg (by linarith) (by positivity))
      have hM'_cast : (M' : ℝ) = 4 * ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by dsimp [M']; push_cast; ring
      calc ((Bk k).card : ℝ)
          ≤ ((⌊Q / (M' : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
        _ = (⌊Q / (M' : ℝ)⌋₊ : ℝ) + 1 := by push_cast; ring
        _ ≤ Q / (4 * ((2 * k + 1 : ℕ) : ℝ) ^ 2) + 1 := by rw [← hM'_cast]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hBad_le : (Bad.card : ℝ) ≤ Q / 16 + Real.sqrt (2 * Q) / 2 := by
    have h12 : (Bad.card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K, ((Bk k).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
    have hsum_le : (∑ k ∈ Finset.Icc 1 K, ((Bk k).card : ℝ)) ≤
        (Q / 4) * (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) + (K : ℝ) := by
      refine (Finset.sum_le_sum hBk_card).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        mul_one]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hK_le : (K : ℝ) ≤ Real.sqrt (2 * Q) / 2 :=
      Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) zero_le_two)
    have hQ4 : (Q / 4) * (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) ≤ Q / 16 := by
      nlinarith [sum_inv_odd_sq_le_quarter K]
    linarith
  have hpart_real : (I.card : ℝ) = (S.card : ℝ) + (Bad.card : ℝ) := by
    have hunion : S ∪ Bad = I := by
      ext n; simp only [S, Bad, I, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint S Bad := Finset.disjoint_left.mpr fun _ hnS hnB ↦
      (Finset.mem_filter.mp hnB).2.1 (Finset.mem_filter.mp hnS).2.1
    have hnat : I.card = S.card + Bad.card := by rw [← hunion, Finset.card_union_of_disjoint hdisj]
    exact_mod_cast hnat
  set u := Real.sqrt (2 * Q)
  have hu_sq : u ^ 2 = 2 * Q := Real.sq_sqrt (by linarith)
  have hu_ge : 8 ≤ u := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hquad : 0 ≤ (u - 8) * (5 * u + 8) := by nlinarith
  linarith

private theorem exists_mem_extFamily_rat_two_discr_eq {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    {d : ℤ} (hsf : Squarefree d) (hd4 : d % 4 = 1) (hd1 : d ≠ 1) {x : Ω}
    (hx : x ^ 2 = algebraMap ℤ Ω d) :
    ∃ K : {F : IntermediateField ℚ Ω // FiniteDimensional ℚ F},
      K ∈ extFamily ℚ Ω 2 ∧ NumberField.discr K.val = d := by
  have hex : Nonempty (ℚ →+* Ω) := ⟨algebraMap ℚ Ω⟩
  obtain ⟨f⟩ := hex
  have _ : CharZero Ω := ⟨fun _ _ h ↦ Nat.cast_injective (R := ℚ) (f.injective (by simpa using h))⟩
  have halg : ‹Algebra ℚ Ω› = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst halg
  have hfund_eq : TauCeti.Multiquadratic.fundamentalDiscriminant d = d :=
    TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hd4
  have hnsq : ¬ IsSquare (d : ℚ) :=
    (hfund_eq ▸ TauCeti.Multiquadratic.isFundamentalDiscr_fundamentalDiscriminant hsf
    ).not_isSquare_rat hd1
  have hx_int : IsIntegral ℚ x := IsIntegral.of_pow (n := 2) (by norm_num) (by
    rw [hx, IsScalarTower.algebraMap_apply ℤ ℚ Ω]; exact isIntegral_algebraMap)
  let F : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ {x}
  have hfin : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hx_int
  have _ : NumberField F := NumberField.of_module_finite ℚ F
  have hdiscrF : NumberField.discr F = d := by
    have hd := TauCeti.Multiquadratic.discr_adjoin_singleton_eq_fundamentalDiscriminant
      hsf hx hnsq
    exact (congrArg (@NumberField.discr F _) (Subsingleton.elim _ _)).trans (hd.trans hfund_eq)
  have hdegF : Module.finrank ℚ F = 2 := by
    have hgt1 : 1 < Module.finrank ℚ F := by
      by_contra hle1
      have h1 : Module.finrank ℚ F = 1 := by have := Module.finrank_pos (R := ℚ) (M := F); omega
      obtain ⟨q, hq⟩ : x ∈ (⊥ : IntermediateField ℚ Ω) :=
        intermediateField_eq_bot_of_finrank_eq_one h1 ▸
          IntermediateField.mem_adjoin_simple_self ℚ x
      change algebraMap ℚ Ω q = x at hq
      refine hnsq ⟨q, (algebraMap ℚ Ω).injective ?_⟩; rw [map_mul, hq, ← sq, hx]; simp
    have hle2 : Module.finrank ℚ F ≤ 2 := by
      rw [IntermediateField.adjoin.finrank hx_int]
      have hdvd := minpoly.dvd ℚ x (p := (X ^ 2 - C (d : ℚ) : Polynomial ℚ)) (by
        rw [aeval_sub, aeval_X_pow, aeval_C, hx]; simp)
      exact (Polynomial.natDegree_le_of_dvd hdvd
        (monic_X_pow_sub_C _ (by norm_num)).ne_zero).trans_eq (natDegree_X_pow_sub_C (n := 2) _)
    omega
  refine ⟨⟨F, hfin⟩, mem_extFamily_iff.mpr hdegF, ?_⟩
  exact (congrArg (@NumberField.discr F _) (Subsingleton.elim _ _)).trans hdiscrF

/-- **Linear lower bound on quadratic dyadic windows over `ℚ` in an algebraically closed field.** -/
theorem le_ncard_dyadicDiscrWindow_extFamily_rat_two (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    [Algebra ℚ Ω] {Q : ℝ} (hQ : 32 ≤ Q) :
    (1 / 32 : ℝ) * Q ≤ ((dyadicDiscrWindow (extFamily ℚ Ω 2) Q).ncard : ℝ) := by classical
  set S_nat := (Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun n ↦ Squarefree n ∧ n % 4 = 1)
  have hexists : ∀ n : S_nat,
      ∃ K : {F : IntermediateField ℚ Ω // FiniteDimensional ℚ F},
        K ∈ dyadicDiscrWindow (extFamily ℚ Ω 2) Q ∧ NumberField.discr K.val = (n.val : ℤ) := by
    rintro ⟨n, hn⟩
    obtain ⟨hnIoc, hsf, hn4⟩ := Finset.mem_filter.mp hn
    have hn_gt_Q : Q < (n : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one Q) (by exact_mod_cast (Finset.mem_Ioc.mp hnIoc).1)
    have hn_le_2Q : (n : ℝ) ≤ 2 * Q :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hnIoc).2).trans (Nat.floor_le (by linarith))
    have hn_gt_one : (n : ℤ) ≠ 1 := by
      have hn33 : 32 < n := by exact_mod_cast (lt_of_le_of_lt hQ hn_gt_Q)
      omega
    obtain ⟨x, hx⟩ : ∃ x : Ω, x ^ 2 = algebraMap ℤ Ω (n : ℤ) := by
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ 2 - C (algebraMap ℤ Ω (n : ℤ)) : Polynomial Ω)
        (by rw [degree_X_pow_sub_C (by norm_num)]; norm_num)
      rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx; exact ⟨x, hx⟩
    obtain ⟨K, hK_ext, hK_discr⟩ := exists_mem_extFamily_rat_two_discr_eq
      (Int.squarefree_natCast.mpr hsf) (by omega) hn_gt_one hx
    refine ⟨K, mem_dyadicDiscrWindow_iff.mpr ⟨hK_ext, ?_, ?_⟩, hK_discr⟩ <;>
      rw [hK_discr, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    · exact hn_gt_Q
    · exact hn_le_2Q
  choose f hf_mem hf_discr using hexists
  have hfin := finite_dyadicDiscrWindow (extFamily ℚ Ω 2) Q
  have hmaps : Set.MapsTo f (S_nat.attach : Set S_nat) (hfin.toFinset : Set _) :=
    fun x _ ↦ hfin.mem_toFinset.mpr (hf_mem x)
  have hinj : Set.InjOn f (S_nat.attach : Set S_nat) := fun x₁ _ x₂ _ heq ↦ by
    have hd := congrArg (fun K ↦ NumberField.discr K.val) heq
    rw [hf_discr x₁, hf_discr x₂] at hd
    exact Subtype.ext (Int.ofNat.inj hd)
  have hcard : S_nat.card ≤ hfin.toFinset.card := by
    rw [← Finset.card_attach]
    exact Finset.card_le_card_of_injOn f hmaps hinj
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact (card_squarefree_mod_four_eq_one_Ioc_ge hQ).trans (by exact_mod_cast hcard)

/-- **Exact limit `log |(extFamily ℚ Ω 2)(Q)| / log Q → 1` over an algebraically closed field.** -/
theorem tendsto_log_ncard_dyadicDiscrWindow_extFamily_rat_two (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    [Algebra ℚ Ω] : Tendsto (fun Q : ℝ ↦
      Real.log ((dyadicDiscrWindow (extFamily ℚ Ω 2) Q).ncard : ℝ) / Real.log Q)
      Filter.atTop (𝓝 1) := by
  refine tendsto_log_ncard_dyadicDiscrWindow_div (c := 1 / 32) (C := 8) (α := 1)
    (by norm_num) (by norm_num) ?_ ?_
  · filter_upwards [eventually_ge_atTop 32] with Q hQ
    simpa [Real.rpow_one] using le_ncard_dyadicDiscrWindow_extFamily_rat_two Ω hQ
  · filter_upwards [eventually_ge_atTop 1] with Q hQ
    rw [Real.rpow_one]
    linarith [ncard_dyadicDiscrWindow_extFamily_rat_two_le Ω (by linarith : 0 ≤ Q)]

/-- **Lower counting exponent `α = 1` for `extFamily ℚ Ω 2` over an algebraically closed field.** -/
theorem lowerCountExp_extFamily_rat_two (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra ℚ Ω] :
    lowerCountExp (extFamily ℚ Ω 2) = 1 := by
  rw [lowerCountExp_def]; exact (tendsto_log_ncard_dyadicDiscrWindow_extFamily_rat_two Ω).liminf_eq

/-- **Upper counting exponent `β = 1` for `extFamily ℚ Ω 2` over an algebraically closed field.** -/
theorem upperCountExp_extFamily_rat_two (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra ℚ Ω] :
    upperCountExp (extFamily ℚ Ω 2) = 1 := by
  rw [upperCountExp_def]; exact (tendsto_log_ncard_dyadicDiscrWindow_extFamily_rat_two Ω).limsup_eq

end QuadraticRat

/-! ### Relative degree-one primes: Bauer compatibility and prime-counting comparison -/

section RelDegOnePrimes

/-- Every prime in `relDegOnePrimeSet k K` contracts into `degreeOnePrimeSet k K`. -/
theorem under_mem_degreeOnePrimeSet_of_mem_relDegOnePrimeSet {k K : Type*} [Field k]
    [Field K] [Algebra k K]
    {𝔓 : HeightOneSpectrum (𝓞 K)} (h𝔓 : 𝔓 ∈ relDegOnePrimeSet k K) :
    𝔓.under (𝓞 k) ∈ NumberField.Chebotarev.degreeOnePrimeSet k K :=
  NumberField.Chebotarev.mem_degreeOnePrimeSet_iff.mpr ⟨𝔓, rfl, (mem_relDegOnePrimeSet_iff.mp h𝔓).2⟩

/-- Over a Galois extension `K / k`, `𝔓 ∈ relDegOnePrimeSet k K ↔ 𝔓.under (𝓞 k) ∈
splitCompletelyPrimeSet k K`. -/
theorem mem_relDegOnePrimeSet_iff_under_mem_splitCompletelyPrimeSet {k K : Type*} [Field k]
    [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K]
    {𝔓 : HeightOneSpectrum (𝓞 K)} :
    𝔓 ∈ relDegOnePrimeSet k K ↔
      𝔓.under (𝓞 k) ∈ NumberField.Chebotarev.splitCompletelyPrimeSet k K := by
  rw [mem_relDegOnePrimeSet_iff, NumberField.Chebotarev.mem_splitCompletelyPrimeSet_iff,
    IsFractionRing.finrank_eq (𝓞 k) k (𝓞 K) K,
    Ideal.ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one]
  have _ : 𝔓.asIdeal.LiesOver (𝔓.under (𝓞 k)).asIdeal := ⟨HeightOneSpectrum.under_asIdeal _ 𝔓⟩
  refine ⟨fun ⟨he, hf⟩ Q ⟨hQprime, hQover⟩ ↦ ?_,
    fun h ↦ h 𝔓.asIdeal ⟨𝔓.isPrime, ⟨HeightOneSpectrum.under_asIdeal _ 𝔓⟩⟩⟩
  have _ : Q.IsPrime := hQprime; have _ : Q.LiesOver (𝔓.under (𝓞 k)).asIdeal := hQover
  exact ⟨(Ideal.ramificationIdx_eq_of_isGaloisGroup (𝔓.under (𝓞 k)).asIdeal Q 𝔓.asIdeal
      (K ≃ₐ[k] K)).trans he,
    (Ideal.inertiaDeg_eq_of_isGaloisGroup (𝔓.under (𝓞 k)).asIdeal Q 𝔓.asIdeal
      (K ≃ₐ[k] K)).trans hf⟩

/-- At most `log |d_K| / log 2` height-one primes of `𝓞 K` divide `differentIdeal ℤ (𝓞 K)`. -/
theorem ncard_primes_dvd_differentIdeal_le_log_abs_discr (K : Type*) [Field K] [NumberField K] :
    (({𝔓 : HeightOneSpectrum (𝓞 K) | 𝔓.asIdeal ∣ differentIdeal ℤ (𝓞 K)}).ncard : ℝ) ≤
      Real.log |(NumberField.discr K : ℝ)| / Real.log 2 := by classical
  set R : Set (HeightOneSpectrum (𝓞 K)) := {𝔓 | 𝔓.asIdeal ∣ differentIdeal ℤ (𝓞 K)}
  have hRfin : R.Finite := Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))
  let F := hRfin.toFinset
  have hcop : (F : Set (HeightOneSpectrum (𝓞 K))).Pairwise fun 𝔓₁ 𝔓₂ ↦
      IsCoprime 𝔓₁.asIdeal 𝔓₂.asIdeal := fun _ _ _ _ hne ↦
    Ideal.isCoprime_of_isMaximal (fun h ↦ hne (HeightOneSpectrum.ext h))
  have hprod_dvd : (∏ 𝔓 ∈ F, 𝔓.asIdeal) ∣ differentIdeal ℤ (𝓞 K) :=
    Finset.prod_dvd_of_coprime hcop fun _ h𝔓 ↦ hRfin.mem_toFinset.mp h𝔓
  have hnorm_le : Ideal.absNorm (∏ 𝔓 ∈ F, 𝔓.asIdeal) ≤ (NumberField.discr K).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
      (NumberField.absNorm_differentIdeal K (𝓞 K) ▸
        Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hprod_dvd))
  have hpow_le : 2 ^ F.card ≤ Ideal.absNorm (∏ 𝔓 ∈ F, 𝔓.asIdeal) := by
    rw [map_prod]
    exact (show 2 ^ F.card = ∏ _𝔓 ∈ F, 2 by simp).trans_le
      (Finset.prod_le_prod fun 𝔓 _ ↦ by exact_mod_cast TauCeti.two_le_absNorm_asIdeal_real 𝔓)
  have hpow_le_real : (2 : ℝ) ^ F.card ≤ |(NumberField.discr K : ℝ)| := by
    have hreal : ((2 ^ F.card : ℕ) : ℝ) ≤ ((NumberField.discr K).natAbs : ℝ) := by
      exact_mod_cast hpow_le.trans hnorm_le
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]; simpa using hreal
  rw [Set.ncard_eq_toFinset_card R hRfin]
  refine (le_div_iff₀ (Real.log_pos one_lt_two)).mpr ?_
  rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow_le_real

/-- **Comparison between `π_K(x)` and `π_{K/k}^{(1)}(x)`.** -/
theorem primeCount_univ_sub_relDegOnePrimeCount_le (k K : Type*) [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] (x : ℝ) :
    TauCeti.primeCount K Set.univ x - relDegOnePrimeCount k K x ≤
      (Module.finrank ℚ K : ℝ) * Real.sqrt x +
        Real.log |(NumberField.discr K : ℝ)| / Real.log 2 := by classical
  have hunion : (Set.univ : Set (HeightOneSpectrum (𝓞 K))) =
      relDegOnePrimeSet k K ∪ (relDegOnePrimeSet k K)ᶜ := (Set.union_compl_self _).symm
  have hdiff : TauCeti.primeCount K Set.univ x - relDegOnePrimeCount k K x =
      TauCeti.primeCount K (relDegOnePrimeSet k K)ᶜ x := by
    rw [relDegOnePrimeCount_def, hunion, TauCeti.primeCount_union disjoint_compl_right]; ring
  rw [hdiff]
  set R : Set (HeightOneSpectrum (𝓞 K)) := {𝔓 | 𝔓.asIdeal ∣ differentIdeal ℤ (𝓞 K)}
  have hsub : (relDegOnePrimeSet k K)ᶜ ⊆ TauCeti.higherDegreePrimes K ∪ R := fun 𝔓 h𝔓 ↦ by
    rw [Set.mem_compl_iff, mem_relDegOnePrimeSet_iff, not_and_or] at h𝔓
    rcases h𝔓 with he | hf
    · right; change 𝔓.asIdeal ∣ differentIdeal ℤ (𝓞 K)
      rw [← not_not (a := _ ∣ _), not_dvd_differentIdeal_iff]
      intro hunr; have _ : Algebra.IsUnramifiedAt ℤ 𝔓.asIdeal := hunr
      have heZ : 𝔓.asIdeal.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one 𝔓.asIdeal ℤ
      have _ : 𝔓.asIdeal.LiesOver (𝔓.under (𝓞 k)).asIdeal := ⟨HeightOneSpectrum.under_asIdeal _ 𝔓⟩
      have htower := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 k)
        (𝔓.under (𝓞 k)).asIdeal 𝔓.asIdeal
      rw [heZ] at htower; exact he (mul_eq_one.mp htower.symm).2
    · left; have hpos : 0 < 𝔓.asIdeal.inertiaDeg (𝓞 k) := Ideal.inertiaDeg_pos _ _
      exact TauCeti.mem_higherDegreePrimes_of_one_lt_inertiaDeg (K := k) (by omega)
  have hcount_union : TauCeti.primeCount K (relDegOnePrimeSet k K)ᶜ x ≤
      TauCeti.primeCount K (TauCeti.higherDegreePrimes K) x + TauCeti.primeCount K R x := by
    calc TauCeti.primeCount K (relDegOnePrimeSet k K)ᶜ x
        ≤ TauCeti.primeCount K (TauCeti.higherDegreePrimes K ∪ R) x :=
          TauCeti.primeCount_mono_set hsub x
      _ = TauCeti.primeCount K (TauCeti.higherDegreePrimes K ∪
            (R \ TauCeti.higherDegreePrimes K)) x := by rw [Set.union_sdiff_self]
      _ = TauCeti.primeCount K (TauCeti.higherDegreePrimes K) x +
            TauCeti.primeCount K (R \ TauCeti.higherDegreePrimes K) x :=
          TauCeti.primeCount_union Set.disjoint_sdiff_right x
      _ ≤ TauCeti.primeCount K (TauCeti.higherDegreePrimes K) x + TauCeti.primeCount K R x :=
          add_le_add_right (TauCeti.primeCount_mono_set Set.sdiff_subset x) _
  have hR_count : TauCeti.primeCount K R x ≤ (R.ncard : ℝ) := by
    have hRfin : R.Finite := Ideal.finite_factors (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))
    rw [TauCeti.primeCount_eq_card, Set.ncard_eq_toFinset_card R hRfin]
    exact_mod_cast Finset.card_le_card fun _ h𝔓 ↦ hRfin.mem_toFinset.mpr (Finset.mem_filter.mp h𝔓).2
  linarith [TauCeti.primeCount_higherDegreePrimes_le (K := K) x,
    ncard_primes_dvd_differentIdeal_le_log_abs_discr K]

end RelDegOnePrimes

/-! ### Concrete `[Nontrivial]` witnesses on `ℚ(√5) ⊆ ℂ` -/

section Witnesses

/-- Positive and negative `[Nontrivial]` witnesses for `extFamily`, `galoisGroupFamily`, and
`dyadicDiscrWindow` inside `ℂ / ℚ` via `ℚ(√5) ⊆ ℂ`. -/
theorem exists_quadratic_complex_family_witnesses :
    (∃ K : {F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F},
      K ∈ galoisGroupFamily ℚ ℂ 2 ⊤ ∧
      K ∈ dyadicDiscrWindow (extFamily ℚ ℂ 2) 4 ∧
      K ∉ dyadicDiscrWindow (extFamily ℚ ℂ 2) 5) ∧
    (⟨⊥, inferInstance⟩ : {F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F}) ∉
      extFamily ℚ ℂ 2 ∧
    galoisGroupFamily ℚ ℂ 2 ⊥ = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · let s5 : ℂ := (Real.sqrt 5 : ℝ)
    have hs5_sq : s5 ^ 2 = algebraMap ℤ ℂ 5 := by
      have hsq : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
      calc s5 ^ 2 = (((Real.sqrt 5) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        _ = ((5 : ℝ) : ℂ) := by rw [hsq]
        _ = algebraMap ℤ ℂ 5 := by norm_num
    obtain ⟨K, hK_ext, hdiscr⟩ := exists_mem_extFamily_rat_two_discr_eq
      (Nat.prime_iff_prime_int.mp Nat.prime_five).irreducible.squarefree
      (by decide) (by decide) hs5_sq
    refine ⟨K, ?_, ?_, ?_⟩
    · rwa [galoisGroupFamily_two_top_eq_extFamily]
    · rw [mem_dyadicDiscrWindow_iff, hdiscr]; exact ⟨hK_ext, by norm_num, by norm_num⟩
    · rw [mem_dyadicDiscrWindow_iff, hdiscr]; norm_num
  · rw [mem_extFamily_iff, IntermediateField.finrank_bot]; norm_num
  · refine galoisGroupFamily_eq_empty_of_not_isPretransitive fun htr ↦ ?_
    obtain ⟨g, hg⟩ := htr.exists_smul_eq (0 : Fin 2) (1 : Fin 2)
    have hg1 : g = 1 := Subsingleton.elim g 1
    rw [hg1, one_smul] at hg; exact Fin.zero_ne_one hg

/-- Positive and negative `[Nontrivial]` witnesses for `relDegOnePrimeSet` on any model `K` of
`ℚ(√5)`: a prime above `11` lies in `relDegOnePrimeSet ℚ K`, whereas the prime above `2` does not.
-/
theorem exists_relDegOnePrimeSet_pos_and_neg_sqrt5 {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hmin : minpoly ℤ θ = X ^ 2 - X - 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (∃ 𝔓₁ : HeightOneSpectrum (𝓞 K), 𝔓₁ ∈ relDegOnePrimeSet ℚ K) ∧
    (∃ 𝔓₂ : HeightOneSpectrum (𝓞 K), 𝔓₂ ∉ relDegOnePrimeSet ℚ K) := by
  have hdegK : Module.finrank ℚ K = 2 := TauCeti.NumberField.Sqrt5.finrank_eq_two hmin hgen
  refine ⟨?_, ?_⟩
  · have _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    have hcard2 : (Ideal.primesOver (Ideal.span {(11 : ℤ)}) (𝓞 K)).ncard = 2 :=
      (TauCeti.NumberField.Sqrt5.ncard_primesOver_eq_two_iff_mod_five hmin hgen).mpr
        (Or.inl (by decide))
    obtain ⟨Q₁, _, _, hQeq⟩ := Set.ncard_eq_two.mp hcard2
    have hQ₁m : Q₁ ∈ Ideal.primesOver (Ideal.span {(11 : ℤ)}) (𝓞 K) := by
      rw [hQeq]; exact Set.mem_insert Q₁ _
    have hQ₁ne : Q₁ ≠ ⊥ := fun hbot ↦ by
      have h := hQ₁m.2.over; rw [hbot, Ideal.under_bot] at h
      have h11 : (11 : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ Ideal.mem_span_singleton_self (11 : ℤ)
      norm_num at h11
    let 𝔓₁ : HeightOneSpectrum (𝓞 K) := ⟨Q₁, hQ₁m.1, hQ₁ne⟩
    have _ : (Ideal.span {(11 : ℤ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp (by decide)).irreducible
    have hdegZ : Module.finrank ℤ (𝓞 K) = 2 := by
      rw [← IsFractionRing.finrank_eq ℤ ℚ (𝓞 K) K]; exact hdegK
    have hforall :=
      (Ideal.ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one
        (P := Ideal.span {(11 : ℤ)}) (S := 𝓞 K)).mp (hcard2.trans hdegZ.symm)
    obtain ⟨heZ, hfZ⟩ := hforall Q₁ ⟨hQ₁m.1, hQ₁m.2⟩
    have _ : Q₁.LiesOver (𝔓₁.under (𝓞 ℚ)).asIdeal := ⟨HeightOneSpectrum.under_asIdeal _ 𝔓₁⟩
    have hte := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 ℚ) (𝔓₁.under (𝓞 ℚ)).asIdeal Q₁
    have htf := Ideal.inertiaDeg_tower (R := ℤ) (S := 𝓞 ℚ) (𝔓₁.under (𝓞 ℚ)).asIdeal Q₁
    rw [heZ] at hte; rw [hfZ] at htf
    exact ⟨𝔓₁, mem_relDegOnePrimeSet_iff.mpr
      ⟨(mul_eq_one.mp hte.symm).2, (mul_eq_one.mp htf.symm).2⟩⟩
  · obtain ⟨Q, hQ⟩ := Set.ncard_eq_one.mp
      (TauCeti.NumberField.Sqrt5.ncard_primesOver_two_eq_one hmin hgen)
    have hQm : Q ∈ Ideal.primesOver (Ideal.span {(2 : ℤ)}) (𝓞 K) := by
      rw [hQ]; exact Set.mem_singleton Q
    have hQne : Q ≠ ⊥ := fun hbot ↦ by
      have h := hQm.2.over; rw [hbot, Ideal.under_bot] at h
      have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ Ideal.mem_span_singleton_self (2 : ℤ)
      norm_num at h2
    let 𝔓₂ : HeightOneSpectrum (𝓞 K) := ⟨Q, hQm.1, hQne⟩
    refine ⟨𝔓₂, fun hmem ↦ ?_⟩
    have hfZ : Q.inertiaDeg ℤ = 2 :=
      TauCeti.NumberField.Sqrt5.inertiaDeg_eq_two_of_mem_primesOver_two hmin hgen hQm
    have _ : Q.LiesOver (𝔓₂.under (𝓞 ℚ)).asIdeal := ⟨HeightOneSpectrum.under_asIdeal _ 𝔓₂⟩
    have htf := Ideal.inertiaDeg_tower (R := ℤ) (S := 𝓞 ℚ) (𝔓₂.under (𝓞 ℚ)).asIdeal Q
    have hfQ1 : (𝔓₂.under (𝓞 ℚ)).asIdeal.inertiaDeg ℤ = 1 := by
      have hdvd := IsDedekindDomain.HeightOneSpectrum.absNorm_dvd_rationalPrimeBelow_pow_finrank
        (K := ℚ) (𝔓₂.under (𝓞 ℚ))
      rw [Module.finrank_self, pow_one, TauCeti.absNorm_eq_rationalPrimeBelow_pow] at hdvd
      have hp := TauCeti.prime_rationalPrimeBelow (K := ℚ) (𝔓₂.under (𝓞 ℚ))
      have hle1 : (𝔓₂.under (𝓞 ℚ)).asIdeal.inertiaDeg ℤ ≤ 1 := by
        by_contra hgt
        have hpow : TauCeti.rationalPrimeBelow (𝔓₂.under (𝓞 ℚ)) ^ 2 ≤
            TauCeti.rationalPrimeBelow (𝔓₂.under (𝓞 ℚ)) ^
              (𝔓₂.under (𝓞 ℚ)).asIdeal.inertiaDeg ℤ :=
          Nat.pow_le_pow_right hp.one_lt.le (by omega)
        have hdvd_le := Nat.le_of_dvd hp.pos hdvd
        nlinarith [hp.two_le]
      have hpos := Ideal.inertiaDeg_pos (𝔓₂.under (𝓞 ℚ)).asIdeal ℤ
      omega
    rw [hfZ, (mem_relDegOnePrimeSet_iff.mp hmem).2, hfQ1] at htf
    omega

end Witnesses

end NumberField

end
