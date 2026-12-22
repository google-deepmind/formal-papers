module

public import Mathlib.Data.Nat.Factorial.NatCast
public import TauCeti.LinearAlgebra.SymmetricPower.Algebra
public import TauCeti.LinearAlgebra.TensorPower.Symmetric.Basic

import TauCeti.LinearAlgebra.Multilinear.Polarization
import TauCeti.LinearAlgebra.SymmetricPower.Coordinates

/-!
# Pure Symmetric Powers, Characteristic-Free Polarization, and Symmetric Tensors

This module develops the Veronese pure symmetric power map on symmetric tensor powers, proves the
characteristic-free inclusion-exclusion polarization identity and pure-power spanning theorems, and
establishes the quantitative comparison between coinvariant symmetric powers $\mathrm{Sym}_R^n(M)$
and permutation-invariant tensors $(M^{\otimes n})^{\mathfrak{S}_n}$:

1. **Pure symmetric power (Veronese) map** (`SymmetricPower.purePower`): over any commutative
   semiring $R$, index type $\iota$, and $R$-module $M$, sends $x \in M$ to the constant pure
   symmetric tensor $x^{\odot \iota} = \bigotimes_{s, i \in \iota} x$, together with homogeneous
   zero and scalar laws (`SymmetricPower.purePower_zero`, `SymmetricPower.purePower_smul`),
   functoriality (`SymmetricPower.map_purePower`), universal-property evaluation
   (`SymmetricPower.lift_purePower`), degree-shift multiplication
   (`SymmetricPower.consMul_purePower`), tensor-power symmetrization
   (`SymmetricPower.toTensorPower_purePower`), symmetric-algebra power compatibility
   (`SymmetricPower.toSymmetricAlgebra_purePower`), and monomial coordinate formulas
   (`Module.Basis.symmetricPower_repr_purePower_ofFn_const`,
   `Module.Basis.symmetricPower_repr_purePower_ne_zero`).
2. **Characteristic-free polarization and pure-power spanning**: over any commutative ring $R$ and
   finite index set $\iota$, the alternating subset sum of pure symmetric powers equals $(|\iota|!)$
   times any pure symmetric tensor
   (`SymmetricPower.sum_neg_one_pow_card_smul_purePower_sum_compl`), placing $(|\iota|!) \cdot z$ in
   the $R$-span of pure powers for every $z \in \mathrm{Sym}_R(\iota, M)$
   (`SymmetricPower.factorial_smul_mem_span_purePower`). Whenever $(|\iota|!)$ is a unit in $R$ (in
   particular over $\mathbb{Q}$-algebras and characteristic-zero fields), pure symmetric powers span
   $\mathrm{Sym}_R(\iota, M)$ and determine $R$-linear maps out of $\mathrm{Sym}_R(\iota, M)$
   (`SymmetricPower.span_range_purePower_eq_top`, `SymmetricPower.ext_purePower`,
   `SymmetricPower.ext_purePower_iff`), whereas over $\mathbb{Z}/2\mathbb{Z}$ on
   $M = (\mathbb{Z}/2\mathbb{Z})^2$ in degree $2$, $e_0 \odot e_1$ lies outside the span of pure
   powers (`SymmetricPower.tprod_stdBasis_notMem_span_purePower_zmod_two`,
   `SymmetricPower.span_range_purePower_ne_top_zmod_two`).
3. **Symmetric coinvariants versus permutation-invariant tensors**: over any commutative semiring
   $R$ and $n \in \mathbb{N}$, restricts `SymmetricPower.toTensorPower` to
   `SymmetricPower.toSymmetricTensors` ($\mathrm{Sym}_R^n(M) \to (M^{\otimes n})^{\mathfrak{S}_n}$)
   and `SymmetricPower.mk` to `SymmetricPower.mkSymmetricTensors`
   ($(M^{\otimes n})^{\mathfrak{S}_n} \to \mathrm{Sym}_R^n(M)$), proves that both round-trip
   compositions equal scalar multiplication by $n!$, establishes characteristic-zero cancellative
   injectivity on free modules (`SymmetricPower.toSymmetricTensors_injective_of_free`,
   `SymmetricPower.toTensorPower_injective_of_free`,
   `SymmetricPower.mkSymmetricTensors_injective_of_free`), constructs the $R$-linear isomorphism
   `SymmetricPower.equivSymmetricTensors` for arbitrary modules when $n!$ is a unit in $R$, and
   proves that neither comparison map is surjective on $\mathbb{Z}^2$ in degree $2$
   (`SymmetricPower.not_surjective_toSymmetricTensors_int`,
   `SymmetricPower.not_surjective_mkSymmetricTensors_int`).

## Main declarations

- `SymmetricPower.purePower`, `SymmetricPower.purePower_zero`, `SymmetricPower.purePower_smul`,
  `SymmetricPower.map_purePower`, `SymmetricPower.lift_purePower`,
  `SymmetricPower.consMul_purePower`, `SymmetricPower.toTensorPower_purePower`,
  `SymmetricPower.toSymmetricAlgebra_purePower`,
  `Module.Basis.symmetricPower_repr_purePower_ofFn_const`,
  `Module.Basis.symmetricPower_repr_purePower_ne_zero`
- `SymmetricPower.sum_neg_one_pow_card_smul_purePower_sum_compl`,
  `SymmetricPower.factorial_smul_tprod_mem_span_purePower`,
  `SymmetricPower.factorial_smul_mem_span_purePower`,
  `SymmetricPower.tprod_mem_span_purePower`, `SymmetricPower.span_range_purePower_eq_top`,
  `SymmetricPower.ext_purePower`, `SymmetricPower.ext_purePower_iff`,
  `SymmetricPower.span_range_purePower_eq_top_of_ratAlgebra`,
  `SymmetricPower.ext_purePower_of_ratAlgebra`,
  `SymmetricPower.span_range_purePower_eq_top_of_charZero`,
  `SymmetricPower.tprod_stdBasis_notMem_span_purePower_zmod_two`,
  `SymmetricPower.span_range_purePower_ne_top_zmod_two`,
  `SymmetricPower.exists_linearMap_ne_of_eq_on_purePower_zmod_two`
- `SymmetricPower.toTensorPower_mem_symmetricTensors`,
  `SymmetricPower.toSymmetricTensors`, `SymmetricPower.mkSymmetricTensors`,
  `SymmetricPower.mkSymmetricTensors_comp_toSymmetricTensors`,
  `SymmetricPower.mkSymmetricTensors_toSymmetricTensors`,
  `SymmetricPower.toSymmetricTensors_comp_mkSymmetricTensors`,
  `SymmetricPower.toSymmetricTensors_mkSymmetricTensors`,
  `SymmetricPower.toSymmetricTensors_injective_of_free`,
  `SymmetricPower.toTensorPower_injective_of_free`,
  `SymmetricPower.mkSymmetricTensors_injective_of_free`,
  `SymmetricPower.equivSymmetricTensors`, `SymmetricPower.equivSymmetricTensorsOfRatAlgebra`,
  `SymmetricPower.tprod_stdBasis_zero_notMem_range_toSymmetricTensors_int`,
  `SymmetricPower.not_surjective_toSymmetricTensors_int`,
  `SymmetricPower.tprod_stdBasis_notMem_range_mkSymmetricTensors_int`,
  `SymmetricPower.not_surjective_mkSymmetricTensors_int`
-/

public section

open scoped TensorProduct

universe u v w

namespace SymmetricPower

/-! ### Pure symmetric power (Veronese) map and homogeneous laws -/

section PurePower

variable {R ι : Type u} {M : Type v}
variable [CommSemiring R] [AddCommMonoid M] [Module R M]

variable (R ι M) in
/-- The pure symmetric power (or Veronese) map $\nu_{\iota, M} : M \to \mathrm{Sym}_R(\iota, M)$
sending each element $x \in M$ to the constant pure symmetric tensor
$x^{\odot \iota} = \bigotimes_{s, i \in \iota} x$. -/
noncomputable def purePower (x : M) : Sym[R] ι M :=
  ⨂ₛ[R] (_ : ι), x

/-- Explicit formula for `SymmetricPower.purePower` as the constant pure symmetric tensor
`⨂ₛ[R] (_ : ι), x`. -/
theorem purePower_def (x : M) : purePower R ι M x = ⨂ₛ[R] (_ : ι), x := by
  rfl

/-- Over any nonempty index type `ι`, the pure symmetric power of `0` vanishes. -/
@[simp, grind =]
theorem purePower_zero [Nonempty ι] : purePower R ι M 0 = 0 := by
  rw [purePower_def]
  exact (tprod R).map_coord_zero (Classical.arbitrary ι) rfl

/-- Over an empty index type `ι`, `purePower R ι M` is constant because `ι → M` is a
subsingleton. -/
theorem purePower_eq_purePower_of_isEmpty [IsEmpty ι] (x y : M) :
    purePower R ι M x = purePower R ι M y := by
  rw [purePower_def, purePower_def, Subsingleton.elim (fun _ : ι ↦ x) (fun _ : ι ↦ y)]

/-- Over a finite index type `ι`, `purePower R ι M` is homogeneous of degree `Fintype.card ι` with
respect to scalar multiplication. -/
@[simp, grind =]
theorem purePower_smul [Fintype ι] (c : R) (x : M) :
    purePower R ι M (c • x) = c ^ Fintype.card ι • purePower R ι M x := by
  rw [purePower_def, purePower_def, (tprod R).map_smul_univ (fun _ : ι ↦ c) (fun _ : ι ↦ x),
    Finset.prod_const, RingHom.id_apply, Finset.card_univ]

/-- Functoriality of `SymmetricPower.map` on pure symmetric powers:
$\mathrm{Sym}_R(\iota, f)(x^{\odot \iota}) = f(x)^{\odot \iota}$. -/
@[simp, grind =]
theorem map_purePower {N : Type w} [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) (x : M) :
    map (ι := ι) f (purePower R ι M x) = purePower R ι N (f x) := by
  rw [purePower_def, map_tprod, purePower_def]

/-- Evaluating the symmetric-power descent `SymmetricPower.lift f hf` on a pure symmetric power
evaluates `f` along the constant diagonal tuple `fun _ ↦ x`. -/
@[simp, grind =]
theorem lift_purePower {N : Type w} [AddCommMonoid N] [Module R N]
    (f : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N)
    (hf : ∀ e : Equiv.Perm ι, f.domDomCongr e = f) (x : M) :
    lift f hf (purePower R ι M x) = f (fun _ ↦ x) := by
  rw [purePower_def, lift_tprod]

/-- Symmetrizing a pure symmetric power into `⨂[R] (_ : ι), M` scales the constant pure tensor
`⨂ₜ[R] (_ : ι), x` by `(Fintype.card ι)!`. -/
@[simp, grind =]
theorem toTensorPower_purePower [Fintype ι] [DecidableEq ι] (x : M) :
    toTensorPower R ι M (purePower R ι M x) = (Fintype.card ι).factorial • ⨂ₜ[R] (_ : ι), x := by
  rw [purePower_def, toTensorPower_tprod, Finset.sum_const, Finset.card_univ, Fintype.card_perm]

/-- Pointwise form of `SymmetricPower.mk_comp_toTensorPower`: projecting the symmetrization of `x`
back to `Sym[R] ι M` multiplies `x` by `(Fintype.card ι)!`. -/
@[simp, grind =]
theorem mk_toTensorPower [Fintype ι] [DecidableEq ι] (x : Sym[R] ι M) :
    mk R ι M (toTensorPower R ι M x) = (Fintype.card ι).factorial • x :=
  LinearMap.congr_fun (mk_comp_toTensorPower (R := R) (ι := ι) (M := M)) x

end PurePower

section PurePowerFin

variable {R : Type} {M : Type v} {κ : Type w} {n : ℕ}
variable [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Multiplying a degree-`k` pure symmetric power of `x` by one further factor of `x` via
`SymmetricPower.consMul` yields the degree-`(k + 1)` pure symmetric power of `x`. -/
@[simp, grind =]
theorem consMul_purePower (k : ℕ) (x : M) :
    consMul R M k x (purePower R (Fin k) M x) = purePower R (Fin (k + 1)) M x := by
  rw [purePower_def, consMul_tprod, purePower_def]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

/-- Under the canonical multiplication map into `SymmetricAlgebra R M`, the degree-`n` pure
symmetric power of `x` maps to `(SymmetricAlgebra.ι R M x) ^ n`. -/
@[simp, grind =]
theorem toSymmetricAlgebra_purePower (x : M) :
    toSymmetricAlgebra R M n (purePower R (Fin n) M x) =
      SymmetricAlgebra.ι R M x ^ n := by
  rw [purePower_def, toSymmetricAlgebra_tprod, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Under `SymmetricPower.toHomogeneous`, the coercion of the image of `purePower` to
`SymmetricAlgebra R M` equals `(SymmetricAlgebra.ι R M x) ^ n`. -/
theorem toHomogeneous_purePower (x : M) :
    (toHomogeneous R M n (purePower R (Fin n) M x) :
        SymmetricAlgebra R M) = SymmetricAlgebra.ι R M x ^ n := by
  rw [coe_toHomogeneous_apply, toSymmetricAlgebra_purePower]

/-- Over a nontrivial commutative semiring `R`, the degree-`0` pure symmetric power of `0` is
nonzero (its image in `SymmetricAlgebra R M` is `1`), showing that `[Nonempty ι]` in
`SymmetricPower.purePower_zero` is sharp. -/
theorem purePower_zero_ne_zero_fin_zero [Nontrivial R] :
    purePower R (Fin 0) M 0 ≠ 0 := by
  intro h
  have h1 : toSymmetricAlgebra R M 0 (purePower R (Fin 0) M 0) = 1 := by
    rw [toSymmetricAlgebra_purePower, pow_zero]
  rw [h, _root_.map_zero] at h1
  exact zero_ne_one h1

/-- In the basis `b.symmetricPower n` induced by a basis `b : Module.Basis κ R M`, the coordinate
of `purePower R (Fin n) M x` at the constant unordered tuple `(k, …, k)` is `(b.repr x k) ^ n`. -/
@[simp]
theorem _root_.Module.Basis.symmetricPower_repr_purePower_ofFn_const
    (b : Module.Basis κ R M) (n : ℕ) (x : M) (k : κ) :
    (b.symmetricPower n).repr (purePower R (Fin n) M x) (Sym.ofFn fun _ ↦ k) =
      (b.repr x k) ^ n := by
  rw [purePower_def, Module.Basis.symmetricPower_repr_tprod_apply_ofFn_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Over a characteristic-zero commutative semiring without zero divisors, the coordinate of
`purePower R (Fin n) M u` at an unordered tuple `s : Sym κ n` is nonzero whenever `b.repr u k ≠ 0`
for every `k ∈ s`. -/
theorem _root_.Module.Basis.symmetricPower_repr_purePower_ne_zero [NoZeroDivisors R] [CharZero R]
    (b : Module.Basis κ R M) (n : ℕ) {u : M} (s : Sym κ n) (hu : ∀ k ∈ s, b.repr u k ≠ 0) :
    (b.symmetricPower n).repr (purePower R (Fin n) M u) s ≠ 0 := by
  rw [purePower_def]
  exact b.symmetricPower_repr_tprod_const_apply_ne_zero s hu

end PurePowerFin

/-! ### Characteristic-free polarization, pure-power spanning, and prime-characteristic failure -/

section Polarization

variable {R ι : Type u} {M : Type v}
variable [CommRing R] [AddCommMonoid M] [Module R M] [Fintype ι]

/-- **Characteristic-free polarization identity in symmetric powers.** Over any commutative ring
`R` and finite index type `ι`, the alternating sum over subsets `S ⊆ ι` of the pure symmetric
powers of `∑ i ∈ Sᶜ, m i` equals `(Fintype.card ι)!` times the pure symmetric tensor
`⨂ₛ[R] i, m i`. -/
theorem sum_neg_one_pow_card_smul_purePower_sum_compl [DecidableEq ι] (m : ι → M) :
    ∑ S : Finset ι, (-1 : R) ^ S.card • purePower R ι M (∑ i ∈ Sᶜ, m i) =
      (Fintype.card ι).factorial • (⨂ₛ[R] i, m i) := by
  have hmk : ∀ f : ι → M, mk R ι M (PiTensorProduct.tprod R f) = ⨂ₛ[R] i, f i := fun _ ↦ rfl
  have h := congrArg (mk R ι M)
    (PiTensorProduct.sum_neg_one_pow_card_smul_tprod_sum_compl (R := R) m)
  simpa only [map_sum, _root_.map_smul, hmk, purePower_def, tprod_equiv, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm] using h

/-- Over any commutative ring `R` and finite index type `ι`, `(Fintype.card ι)! • ⨂ₛ[R] i, m i`
lies in the `R`-submodule spanned by `Set.range (purePower R ι M)` without any invertibility or
decidability assumption. -/
theorem factorial_smul_tprod_mem_span_purePower (m : ι → M) :
    (Fintype.card ι).factorial • (⨂ₛ[R] i, m i) ∈
      Submodule.span R (Set.range (purePower R ι M)) := by
  classical
  rw [← sum_neg_one_pow_card_smul_purePower_sum_compl]
  exact Submodule.sum_mem _ fun S _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Over any commutative ring `R` and finite index type `ι`, `(Fintype.card ι)! • z` belongs to the
`R`-submodule spanned by `Set.range (purePower R ι M)` for every `z : Sym[R] ι M`. -/
theorem factorial_smul_mem_span_purePower (z : Sym[R] ι M) :
    (Fintype.card ι).factorial • z ∈ Submodule.span R (Set.range (purePower R ι M)) := by
  let scaleMap : Sym[R] ι M →ₗ[R] Sym[R] ι M :=
    ((Fintype.card ι).factorial : R) • LinearMap.id
  have hz := LinearMap.apply_mem_of_forall_symmetricPower_tprod scaleMap
    (Submodule.span R (Set.range (purePower R ι M)))
    (fun m ↦ by
      simpa only [scaleMap, LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul]
        using factorial_smul_tprod_mem_span_purePower m) z
  simpa only [scaleMap, LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul] using hz

/-- When `(Fintype.card ι)!` is a unit in `R`, every pure symmetric tensor `⨂ₛ[R] i, m i` belongs
to the `R`-submodule spanned by pure symmetric powers. -/
theorem tprod_mem_span_purePower (h : IsUnit ((Fintype.card ι).factorial : R)) (m : ι → M) :
    (⨂ₛ[R] i, m i) ∈ Submodule.span R (Set.range (purePower R ι M)) := by
  have hmem := Submodule.smul_mem (Submodule.span R (Set.range (purePower R ι M)))
    ((h.unit⁻¹ : Rˣ) : R) (factorial_smul_tprod_mem_span_purePower m)
  rwa [← Nat.cast_smul_eq_nsmul R, smul_smul, IsUnit.val_inv_mul, one_smul] at hmem

/-- **Pure-power spanning theorem.** When `(Fintype.card ι)!` is a unit in the commutative ring
`R`, the image of `purePower R ι M` spans `Sym[R] ι M` as an `R`-module. -/
theorem span_range_purePower_eq_top (h : IsUnit ((Fintype.card ι).factorial : R)) :
    Submodule.span R (Set.range (purePower R ι M)) = ⊤ := by
  rw [eq_top_iff, ← span_tprod_eq_top R ι M, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  exact tprod_mem_span_purePower h m

/-- When `(Fintype.card ι)!` is a unit in `R`, two `R`-linear maps out of `Sym[R] ι M` are equal
whenever they agree on all pure symmetric powers `purePower R ι M x`. -/
theorem ext_purePower {N : Type w} [AddCommMonoid N] [Module R N]
    (h : IsUnit ((Fintype.card ι).factorial : R)) {g f : Sym[R] ι M →ₗ[R] N}
    (hgf : ∀ x : M, g (purePower R ι M x) = f (purePower R ι M x)) : g = f := by
  refine LinearMap.ext_on (span_range_purePower_eq_top h) ?_
  rintro _ ⟨x, rfl⟩
  exact hgf x

/-- Characterization of equality of `R`-linear maps out of `Sym[R] ι M` by agreement on pure
symmetric powers when `(Fintype.card ι)!` is invertible in `R`. -/
theorem ext_purePower_iff {N : Type w} [AddCommMonoid N] [Module R N]
    (h : IsUnit ((Fintype.card ι).factorial : R)) {g f : Sym[R] ι M →ₗ[R] N} :
    g = f ↔ ∀ x : M, g (purePower R ι M x) = f (purePower R ι M x) :=
  ⟨fun hEq x ↦ congrArg (fun φ : Sym[R] ι M →ₗ[R] N ↦ φ (purePower R ι M x)) hEq, ext_purePower h⟩

end Polarization

section RatAlgebra

variable {R ι : Type u} {M : Type v}
variable [CommRing R] [Algebra ℚ R] [AddCommMonoid M] [Module R M] [Finite ι]

/-- Over any commutative `ℚ`-algebra `R` and finite index type `ι`, the pure symmetric powers span
`Sym[R] ι M`. -/
theorem span_range_purePower_eq_top_of_ratAlgebra :
    Submodule.span R (Set.range (purePower R ι M)) = ⊤ := by
  cases nonempty_fintype ι
  exact span_range_purePower_eq_top (IsUnit.natCast_factorial_of_algebra ℚ (Fintype.card ι))

/-- Over any commutative `ℚ`-algebra `R` and finite index type `ι`, `R`-linear maps out of
`Sym[R] ι M` are determined by their values on pure symmetric powers. -/
theorem ext_purePower_of_ratAlgebra {N : Type w} [AddCommMonoid N] [Module R N]
    {g f : Sym[R] ι M →ₗ[R] N}
    (hgf : ∀ x : M, g (purePower R ι M x) = f (purePower R ι M x)) : g = f := by
  cases nonempty_fintype ι
  exact ext_purePower (IsUnit.natCast_factorial_of_algebra ℚ (Fintype.card ι)) hgf

/-- Equivalence form of `SymmetricPower.ext_purePower_of_ratAlgebra`. -/
theorem ext_purePower_iff_of_ratAlgebra {N : Type w} [AddCommMonoid N] [Module R N]
    {g f : Sym[R] ι M →ₗ[R] N} :
    g = f ↔ ∀ x : M, g (purePower R ι M x) = f (purePower R ι M x) := by
  cases nonempty_fintype ι
  exact ext_purePower_iff (IsUnit.natCast_factorial_of_algebra ℚ (Fintype.card ι))

end RatAlgebra

section CharZeroField

variable {K : Type} {V : Type v} {W : Type w}
variable [Field K] [CharZero K] [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]

/-- Over any field `K` of characteristic zero and any `K`-module `V`, the degree-`n` pure symmetric
powers `{purePower K (Fin n) V v | v ∈ V}` span `Sym[K]^n V` for every `n : ℕ`. -/
theorem span_range_purePower_eq_top_of_charZero (n : ℕ) :
    Submodule.span K (Set.range (purePower K (Fin n) V)) = ⊤ :=
  span_range_purePower_eq_top
    (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (Fintype.card (Fin n)))))

/-- Over a characteristic-zero field `K`, two `K`-linear maps out of `Sym[K]^n V` are equal if
they agree on all pure symmetric powers. -/
theorem ext_purePower_of_charZero {n : ℕ} {g f : Sym[K]^n V →ₗ[K] W}
    (hgf : ∀ v : V, g (purePower K (Fin n) V v) = f (purePower K (Fin n) V v)) : g = f :=
  ext_purePower
    (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (Fintype.card (Fin n))))) hgf

/-- Equivalence form of `SymmetricPower.ext_purePower_of_charZero`. -/
theorem ext_purePower_iff_of_charZero {n : ℕ} {g f : Sym[K]^n V →ₗ[K] W} :
    g = f ↔ ∀ v : V, g (purePower K (Fin n) V v) = f (purePower K (Fin n) V v) :=
  ext_purePower_iff
    (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (Fintype.card (Fin n)))))

end CharZeroField

section PrimeCharObstruction

/-- Symmetric bilinear coordinate functional on `Sym[ZMod 2]^2 (Fin 2 → ZMod 2)` induced by
`(u, v) ↦ u 0 * v 1 + u 1 * v 0`, which vanishes on all pure powers while sending `e₀ ⊙ e₁` to
`1`. -/
private noncomputable def zmodTwoOffDiagForm :
    Sym[ZMod 2]^2 (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  let g : MultilinearMap (RingHom.id (ZMod 2)) (fun _ : Fin 2 ↦ Fin 2 → ZMod 2) (ZMod 2) :=
    (MultilinearMap.mkPiAlgebra (ZMod 2) (Fin 2) (ZMod 2)).compLinearMap
      (fun i : Fin 2 ↦ LinearMap.proj i)
  let f : MultilinearMap (RingHom.id (ZMod 2)) (fun _ : Fin 2 ↦ Fin 2 → ZMod 2) (ZMod 2) :=
    ∑ τ : Equiv.Perm (Fin 2), g.domDomCongr τ
  lift f fun e ↦ by
    ext v
    simp only [f, MultilinearMap.domDomCongr_apply, sum_apply]
    exact Fintype.sum_bijective (e * ·) (Group.mulLeft_bijective e) _ _ fun _ ↦ rfl

private theorem zmodTwoOffDiagForm_purePower (x : Fin 2 → ZMod 2) :
    zmodTwoOffDiagForm (purePower (ZMod 2) (Fin 2) (Fin 2 → ZMod 2) x) = 0 := by
  simp only [zmodTwoOffDiagForm, lift_purePower, sum_apply, MultilinearMap.domDomCongr_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul (ZMod 2)]
  have h2 : ((Nat.factorial 2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_smul]

private theorem zmodTwoOffDiagForm_stdBasis :
    zmodTwoOffDiagForm
      (⨂ₛ[ZMod 2] i, ![Pi.single (0 : Fin 2) (1 : ZMod 2),
        Pi.single (1 : Fin 2) (1 : ZMod 2)] i) = 1 := by
  simp only [zmodTwoOffDiagForm, lift_tprod, sum_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, LinearMap.proj_apply]
  decide

/-- **Prime-characteristic pure-power obstruction.** Over `ZMod 2` on `M = Fin 2 → ZMod 2` in
degree `2`, the mixed symmetric tensor `e₀ ⊙ e₁` of the standard basis vectors does not belong to
the `ZMod 2`-span of `Set.range (purePower (ZMod 2) (Fin 2) (Fin 2 → ZMod 2))`. -/
theorem tprod_stdBasis_notMem_span_purePower_zmod_two :
    (⨂ₛ[ZMod 2] i, ![Pi.single (0 : Fin 2) (1 : ZMod 2),
      Pi.single (1 : Fin 2) (1 : ZMod 2)] i) ∉
      Submodule.span (ZMod 2) (Set.range (purePower (ZMod 2) (Fin 2) (Fin 2 → ZMod 2))) := by
  have hker : Submodule.span (ZMod 2)
      (Set.range (purePower (ZMod 2) (Fin 2) (Fin 2 → ZMod 2))) ≤
      LinearMap.ker zmodTwoOffDiagForm := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact zmodTwoOffDiagForm_purePower x
  intro hmem
  have hzero : zmodTwoOffDiagForm
      (⨂ₛ[ZMod 2] i, ![Pi.single (0 : Fin 2) (1 : ZMod 2),
        Pi.single (1 : Fin 2) (1 : ZMod 2)] i) = 0 := hker hmem
  exact one_ne_zero (zmodTwoOffDiagForm_stdBasis.symm.trans hzero)

/-- Over `ZMod 2` on `Fin 2 → ZMod 2` in degree `2`, the `ZMod 2`-submodule spanned by all pure
symmetric powers is a proper submodule of `Sym[ZMod 2]^2 (Fin 2 → ZMod 2)`. -/
theorem span_range_purePower_ne_top_zmod_two :
    Submodule.span (ZMod 2) (Set.range (purePower (ZMod 2) (Fin 2) (Fin 2 → ZMod 2))) ≠ ⊤ := by
  intro htop
  apply tprod_stdBasis_notMem_span_purePower_zmod_two
  rw [htop]
  exact Submodule.mem_top

/-- Sharpness of `IsUnit ((Fintype.card ι).factorial : R)` in `SymmetricPower.ext_purePower`: over
`ZMod 2` in degree `2`, there exist distinct linear maps out of `Sym[ZMod 2]^2 (Fin 2 → ZMod 2)`
that agree on every pure symmetric power. -/
theorem exists_linearMap_ne_of_eq_on_purePower_zmod_two :
    ∃ g f : Sym[ZMod 2]^2 (Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      (∀ x, g (purePower (ZMod 2) (Fin 2) (Fin 2 → ZMod 2) x) =
        f (purePower (ZMod 2) (Fin 2) (Fin 2 → ZMod 2) x)) ∧ g ≠ f := by
  refine ⟨zmodTwoOffDiagForm, 0, fun x ↦ zmodTwoOffDiagForm_purePower x, fun hEq ↦ ?_⟩
  have hval := LinearMap.congr_fun hEq
    (⨂ₛ[ZMod 2] i, ![Pi.single (0 : Fin 2) (1 : ZMod 2), Pi.single (1 : Fin 2) (1 : ZMod 2)] i)
  rw [zmodTwoOffDiagForm_stdBasis, LinearMap.zero_apply] at hval
  exact one_ne_zero hval

end PrimeCharObstruction

/-! ### Comparison between coinvariants `Sym[R]^n M` and invariants `symmetricTensors R M n` -/

section SymmetricTensors

variable {R : Type} {M : Type v} {n : ℕ}
variable [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- For every `x : Sym[R]^n M`, its symmetrization `toTensorPower R (Fin n) M x` in `⨂[R]^n M` is
fixed by every permutation of the `n` tensor factors, so it lies in
`TensorPower.symmetricTensors R M n`. -/
theorem toTensorPower_mem_symmetricTensors (x : Sym[R]^n M) :
    toTensorPower R (Fin n) M x ∈ TensorPower.symmetricTensors R M n := by
  refine LinearMap.apply_mem_of_forall_symmetricPower_tprod _ _ (fun m ↦ ?_) x
  rw [TensorPower.mem_symmetricTensors]
  intro σ
  rw [toTensorPower_tprod, map_sum]
  refine Fintype.sum_bijective (· * σ.symm) (Group.mulRight_bijective σ.symm) _ _ fun τ ↦ ?_
  simp [PiTensorProduct.reindex_tprod]

/-- Symmetrizing the quotient class `mk R (Fin n) M t` of a permutation-invariant tensor
`t ∈ TensorPower.symmetricTensors R M n` scales `t` by `n!`. -/
theorem toTensorPower_mk_of_mem_symmetricTensors {t : ⨂[R]^n M}
    (ht : t ∈ TensorPower.symmetricTensors R M n) :
    toTensorPower R (Fin n) M (mk R (Fin n) M t) = n.factorial • t := by
  rw [toTensorPower_mk]
  have hfix := TensorPower.mem_symmetricTensors.mp ht
  simp [hfix, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

variable (R M) in
/-- The symmetrization linear map
$\sigma_{R, M, n} : \mathrm{Sym}_R^n(M) \to (M^{\otimes n})^{\mathfrak{S}_n}$ from the `n`th
symmetric coinvariant power into the submodule of permutation-invariant tensors, defined by
codomain restriction of `SymmetricPower.toTensorPower`. -/
noncomputable def toSymmetricTensors (n : ℕ) :
    Sym[R]^n M →ₗ[R] TensorPower.symmetricTensors R M n :=
  (toTensorPower R (Fin n) M).codRestrict (TensorPower.symmetricTensors R M n)
    toTensorPower_mem_symmetricTensors

/-- Explicit definition of `SymmetricPower.toSymmetricTensors` as `LinearMap.codRestrict` of
`SymmetricPower.toTensorPower`. -/
theorem toSymmetricTensors_def (n : ℕ) :
    toSymmetricTensors R M n =
      (toTensorPower R (Fin n) M).codRestrict (TensorPower.symmetricTensors R M n)
        toTensorPower_mem_symmetricTensors := by
  rfl

/-- Coercion to `⨂[R]^n M` of `toSymmetricTensors R M n x` equals
`toTensorPower R (Fin n) M x`. -/
@[simp, grind =]
theorem coe_toSymmetricTensors_apply (x : Sym[R]^n M) :
    (toSymmetricTensors R M n x : ⨂[R]^n M) = toTensorPower R (Fin n) M x := by
  rfl

/-- Composing `toSymmetricTensors R M n` with the submodule inclusion of
`TensorPower.symmetricTensors R M n` recovers `toTensorPower R (Fin n) M`. -/
@[simp, grind =]
theorem subtype_comp_toSymmetricTensors :
    (TensorPower.symmetricTensors R M n).subtype ∘ₗ toSymmetricTensors R M n =
      toTensorPower R (Fin n) M := by
  rfl

/-- Evaluating `toSymmetricTensors R M n` on a pure symmetric tensor sums the pure tensors over all
permutations of the `n` factors. -/
@[simp, grind =]
theorem toSymmetricTensors_tprod (m : Fin n → M) :
    toSymmetricTensors R M n (⨂ₛ[R] i, m i) =
      ⟨∑ σ : Equiv.Perm (Fin n), ⨂ₜ[R] i, m (σ i), by
        simpa only [toTensorPower_tprod] using
          toTensorPower_mem_symmetricTensors (⨂ₛ[R] i, m i)⟩ := by
  apply Subtype.ext
  exact toTensorPower_tprod m

/-- Evaluating `toSymmetricTensors R M n` on a pure symmetric power scales the constant invariant
pure tensor by `n!`. -/
@[simp, grind =]
theorem toSymmetricTensors_purePower (x : M) :
    toSymmetricTensors R M n (purePower R (Fin n) M x) =
      n.factorial • ⟨⨂ₜ[R] (_ : Fin n), x, TensorPower.tprod_const_mem_symmetricTensors x⟩ := by
  apply Subtype.ext
  rw [coe_toSymmetricTensors_apply, toTensorPower_purePower, Fintype.card_fin]
  exact (map_nsmul (TensorPower.symmetricTensors R M n).subtype n.factorial
    ⟨⨂ₜ[R] (_ : Fin n), x, TensorPower.tprod_const_mem_symmetricTensors x⟩).symm

variable (R M) in
/-- The canonical quotient-restriction linear map
$\kappa_{R, M, n} : (M^{\otimes n})^{\mathfrak{S}_n} \to \mathrm{Sym}_R^n(M)$ sending each
permutation-invariant tensor to its class in the symmetric tensor power. -/
noncomputable def mkSymmetricTensors (n : ℕ) :
    TensorPower.symmetricTensors R M n →ₗ[R] Sym[R]^n M :=
  (mk R (Fin n) M).comp (TensorPower.symmetricTensors R M n).subtype

/-- Explicit definition of `SymmetricPower.mkSymmetricTensors` as the composition of
`SymmetricPower.mk` with the submodule inclusion of `TensorPower.symmetricTensors R M n`. -/
theorem mkSymmetricTensors_def (n : ℕ) :
    mkSymmetricTensors R M n =
      (mk R (Fin n) M).comp (TensorPower.symmetricTensors R M n).subtype := by
  rfl

/-- Evaluating `SymmetricPower.mkSymmetricTensors` on an invariant tensor `t` projects
`(t : ⨂[R]^n M)` via `SymmetricPower.mk`. -/
@[grind =]
theorem mkSymmetricTensors_apply (t : TensorPower.symmetricTensors R M n) :
    mkSymmetricTensors R M n t = mk R (Fin n) M (t : ⨂[R]^n M) := by
  rfl

/-- Evaluating `mkSymmetricTensors R M n` on a subtype element `⟨t, ht⟩` projects `t` via
`SymmetricPower.mk`. -/
@[simp, grind =]
theorem mkSymmetricTensors_mk (t : ⨂[R]^n M) (ht : t ∈ TensorPower.symmetricTensors R M n) :
    mkSymmetricTensors R M n ⟨t, ht⟩ = mk R (Fin n) M t := by
  rfl

/-- Composing `toSymmetricTensors` followed by `mkSymmetricTensors` equals scalar multiplication by
`n!` on `Sym[R]^n M`. -/
@[simp, grind =]
theorem mkSymmetricTensors_comp_toSymmetricTensors :
    mkSymmetricTensors R M n ∘ₗ toSymmetricTensors R M n = n.factorial • LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, mkSymmetricTensors_apply, coe_toSymmetricTensors_apply,
    mk_toTensorPower, Fintype.card_fin, LinearMap.smul_apply, LinearMap.id_apply]

/-- Pointwise round-trip identity $\kappa_{R, M, n}(\sigma_{R, M, n}(x)) = n! \cdot x$ on
`Sym[R]^n M`. -/
@[simp, grind =]
theorem mkSymmetricTensors_toSymmetricTensors (x : Sym[R]^n M) :
    mkSymmetricTensors R M n (toSymmetricTensors R M n x) = n.factorial • x :=
  LinearMap.congr_fun mkSymmetricTensors_comp_toSymmetricTensors x

/-- Pointwise round-trip identity $\sigma_{R, M, n}(\kappa_{R, M, n}(t)) = n! \cdot t$ on
`TensorPower.symmetricTensors R M n`. -/
@[simp, grind =]
theorem toSymmetricTensors_mkSymmetricTensors (t : TensorPower.symmetricTensors R M n) :
    toSymmetricTensors R M n (mkSymmetricTensors R M n t) = n.factorial • t := by
  apply Subtype.ext
  rw [coe_toSymmetricTensors_apply, mkSymmetricTensors_apply,
    toTensorPower_mk_of_mem_symmetricTensors t.property]
  exact (map_nsmul (TensorPower.symmetricTensors R M n).subtype n.factorial t).symm

/-- Composing `mkSymmetricTensors` followed by `toSymmetricTensors` equals scalar multiplication by
`n!` on `TensorPower.symmetricTensors R M n`. -/
@[simp, grind =]
theorem toSymmetricTensors_comp_mkSymmetricTensors :
    toSymmetricTensors R M n ∘ₗ mkSymmetricTensors R M n = n.factorial • LinearMap.id :=
  LinearMap.ext toSymmetricTensors_mkSymmetricTensors

end SymmetricTensors

section FreeInjectivity

variable {R : Type} {M : Type v} {n : ℕ}
variable [CommSemiring R] [IsCancelMulZero R] [CharZero R]
variable [AddCommMonoid M] [Module R M] [Module.Free R M]

/-- **Characteristic-zero injectivity of `toSymmetricTensors` on free modules.** Over a
characteristic-zero commutative semiring `R` with cancellative nonzero multiplication and any free
`R`-module `M`, `toSymmetricTensors R M n` is injective without assuming `n!` is a unit in `R`. -/
theorem toSymmetricTensors_injective_of_free :
    Function.Injective (toSymmetricTensors R M n) := by
  intro x y h
  apply smul_right_injective (R := R) (Sym[R]^n M) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  simpa only [Nat.cast_smul_eq_nsmul, mkSymmetricTensors_toSymmetricTensors] using
    congrArg (mkSymmetricTensors R M n) h

/-- **Characteristic-zero injectivity of `toTensorPower` on free modules.** Over a
characteristic-zero commutative semiring `R` with cancellative nonzero multiplication and any free
`R`-module `M`, `toTensorPower R (Fin n) M` is injective without assuming `n!` is a unit in `R`. -/
theorem toTensorPower_injective_of_free :
    Function.Injective (toTensorPower R (Fin n) M) := by
  rw [← subtype_comp_toSymmetricTensors, LinearMap.coe_comp]
  exact Subtype.val_injective.comp toSymmetricTensors_injective_of_free

/-- **Characteristic-zero injectivity of `mkSymmetricTensors` on free modules.** Over a
characteristic-zero commutative semiring `R` with cancellative nonzero multiplication and any free
`R`-module `M`, `mkSymmetricTensors R M n` is injective without assuming `n!` is a unit in `R`. -/
theorem mkSymmetricTensors_injective_of_free :
    Function.Injective (mkSymmetricTensors R M n) := by
  let b := Basis.piTensorProduct (fun _ : Fin n ↦ Module.Free.chooseBasis R M)
  have : Module.Free R (⨂[R]^n M) := Module.Free.of_basis b
  intro t s h
  apply Subtype.ext
  apply smul_right_injective (R := R) (⨂[R]^n M) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hts := congrArg (TensorPower.symmetricTensors R M n).subtype
    (congrArg (toSymmetricTensors R M n) h)
  simpa only [Nat.cast_smul_eq_nsmul, toSymmetricTensors_mkSymmetricTensors, map_nsmul,
    Submodule.coe_subtype] using hts

end FreeInjectivity

section FactorialInvertibleEquiv

variable {R : Type} {M : Type v} {n : ℕ}
variable [CommSemiring R] [AddCommMonoid M] [Module R M]

variable (R M) in
/-- **Invariant-coinvariant isomorphism when `n!` is invertible.** For any commutative semiring
`R`, any `R`-module `M` (with no freeness hypothesis), and `n : ℕ` with `IsUnit (n.factorial : R)`,
`toSymmetricTensors R M n` is an `R`-linear equivalence
$\mathrm{Sym}_R^n(M) \simeq_R (M^{\otimes n})^{\mathfrak{S}_n}$ with inverse
`((hn.unit⁻¹ : Rˣ) : R) • mkSymmetricTensors R M n`. -/
noncomputable def equivSymmetricTensors (n : ℕ) (hn : IsUnit (n.factorial : R)) :
    Sym[R]^n M ≃ₗ[R] TensorPower.symmetricTensors R M n :=
  LinearEquiv.ofLinearMap
    (toSymmetricTensors R M n)
    (((hn.unit⁻¹ : Rˣ) : R) • mkSymmetricTensors R M n)
    (by
      rw [LinearMap.comp_smul, toSymmetricTensors_comp_mkSymmetricTensors,
        ← Nat.cast_smul_eq_nsmul R, smul_smul, IsUnit.val_inv_mul, one_smul])
    (by
      rw [LinearMap.smul_comp, mkSymmetricTensors_comp_toSymmetricTensors,
        ← Nat.cast_smul_eq_nsmul R, smul_smul, IsUnit.val_inv_mul, one_smul])

/-- Explicit definition of `SymmetricPower.equivSymmetricTensors` via `LinearEquiv.ofLinearMap`. -/
theorem equivSymmetricTensors_def (n : ℕ) (hn : IsUnit (n.factorial : R)) :
    equivSymmetricTensors R M n hn =
      LinearEquiv.ofLinearMap
        (toSymmetricTensors R M n)
        (((hn.unit⁻¹ : Rˣ) : R) • mkSymmetricTensors R M n)
        (by
          rw [LinearMap.comp_smul, toSymmetricTensors_comp_mkSymmetricTensors,
            ← Nat.cast_smul_eq_nsmul R, smul_smul, IsUnit.val_inv_mul, one_smul])
        (by
          rw [LinearMap.smul_comp, mkSymmetricTensors_comp_toSymmetricTensors,
            ← Nat.cast_smul_eq_nsmul R, smul_smul, IsUnit.val_inv_mul, one_smul]) := by
  rfl

/-- The underlying linear map of `equivSymmetricTensors R M n hn` is
`toSymmetricTensors R M n`. -/
@[simp, grind =]
theorem toLinearMap_equivSymmetricTensors (hn : IsUnit (n.factorial : R)) :
    (equivSymmetricTensors R M n hn).toLinearMap = toSymmetricTensors R M n := by
  rfl

/-- Applying `equivSymmetricTensors R M n hn` evaluates `toSymmetricTensors R M n`. -/
@[simp, grind =]
theorem equivSymmetricTensors_apply (hn : IsUnit (n.factorial : R)) (x : Sym[R]^n M) :
    equivSymmetricTensors R M n hn x = toSymmetricTensors R M n x := by
  rfl

/-- Coercion to `⨂[R]^n M` of `equivSymmetricTensors R M n hn x` equals
`toTensorPower R (Fin n) M x`. -/
@[grind =]
theorem coe_equivSymmetricTensors_apply (hn : IsUnit (n.factorial : R)) (x : Sym[R]^n M) :
    (equivSymmetricTensors R M n hn x : ⨂[R]^n M) = toTensorPower R (Fin n) M x := by
  rfl

/-- Applying `(equivSymmetricTensors R M n hn).symm` scales `mkSymmetricTensors R M n t` by the
inverse of `n!` in `R`. -/
@[simp, grind =]
theorem equivSymmetricTensors_symm_apply (hn : IsUnit (n.factorial : R))
    (t : TensorPower.symmetricTensors R M n) :
    (equivSymmetricTensors R M n hn).symm t =
      ((hn.unit⁻¹ : Rˣ) : R) • mkSymmetricTensors R M n t := by
  rfl

/-- The underlying linear map of `(equivSymmetricTensors R M n hn).symm` is
`mkSymmetricTensors R M n` scaled by the inverse of `n!` in `R`. -/
@[simp, grind =]
theorem toLinearMap_equivSymmetricTensors_symm (hn : IsUnit (n.factorial : R)) :
    (equivSymmetricTensors R M n hn).symm.toLinearMap =
      ((hn.unit⁻¹ : Rˣ) : R) • mkSymmetricTensors R M n := by
  rfl

/-- When `n!` is a unit in `R`, `toSymmetricTensors R M n` is bijective for every `R`-module `M`. -/
theorem bijective_toSymmetricTensors_of_isUnit (hn : IsUnit (n.factorial : R)) :
    Function.Bijective (toSymmetricTensors R M n) :=
  (equivSymmetricTensors R M n hn).bijective

/-- When `n!` is a unit in `R`, `mkSymmetricTensors R M n` is bijective for every `R`-module `M`. -/
theorem bijective_mkSymmetricTensors_of_isUnit (hn : IsUnit (n.factorial : R)) :
    Function.Bijective (mkSymmetricTensors R M n) := by
  have hEq : (mkSymmetricTensors R M n : TensorPower.symmetricTensors R M n → Sym[R]^n M) =
      fun t ↦ (hn.unit : R) • (equivSymmetricTensors R M n hn).symm t := by
    funext t
    rw [equivSymmetricTensors_symm_apply, smul_smul, Units.mul_inv, one_smul]
  rw [hEq]
  exact (DistribMulAction.toLinearEquiv R (Sym[R]^n M) hn.unit).bijective.comp
    (equivSymmetricTensors R M n hn).symm.bijective

variable (R M) in
/-- Canonical `R`-linear equivalence `Sym[R]^n M ≃ₗ[R] TensorPower.symmetricTensors R M n` over any
commutative `ℚ`-algebra `R` and arbitrary `R`-module `M`. -/
noncomputable def equivSymmetricTensorsOfRatAlgebra [Algebra ℚ R] (n : ℕ) :
    Sym[R]^n M ≃ₗ[R] TensorPower.symmetricTensors R M n :=
  equivSymmetricTensors R M n (IsUnit.natCast_factorial_of_algebra ℚ n)

/-- Explicit definition of `SymmetricPower.equivSymmetricTensorsOfRatAlgebra`. -/
theorem equivSymmetricTensorsOfRatAlgebra_def [Algebra ℚ R] (n : ℕ) :
    equivSymmetricTensorsOfRatAlgebra R M n =
      equivSymmetricTensors R M n (IsUnit.natCast_factorial_of_algebra ℚ n) := by
  rfl

/-- Applying `equivSymmetricTensorsOfRatAlgebra R M n` evaluates `toSymmetricTensors R M n`. -/
@[simp, grind =]
theorem equivSymmetricTensorsOfRatAlgebra_apply [Algebra ℚ R] (x : Sym[R]^n M) :
    equivSymmetricTensorsOfRatAlgebra R M n x = toSymmetricTensors R M n x := by
  rfl

/-- Applying `(equivSymmetricTensorsOfRatAlgebra R M n).symm` scales `mkSymmetricTensors R M n t`
by the inverse of `n!` in `R`. -/
@[simp, grind =]
theorem equivSymmetricTensorsOfRatAlgebra_symm_apply [Algebra ℚ R]
    (t : TensorPower.symmetricTensors R M n) :
    (equivSymmetricTensorsOfRatAlgebra R M n).symm t =
      (((IsUnit.natCast_factorial_of_algebra (A := R) ℚ n).unit⁻¹ : Rˣ) : R) •
        mkSymmetricTensors R M n t := by
  rfl

end FactorialInvertibleEquiv

/-! ### Integral divergence between invariants and coinvariants in degree `2` -/

section IntegralDivergence

/-- On the free `ℤ`-module `Fin 2 → ℤ` in degree `2`, the permutation-invariant pure tensor
`e₀ ⊗ e₀` does not lie in the range of `toSymmetricTensors ℤ (Fin 2 → ℤ) 2`. -/
theorem tprod_stdBasis_zero_notMem_range_toSymmetricTensors_int :
    (⟨⨂ₜ[ℤ] (_ : Fin 2), Pi.single (0 : Fin 2) (1 : ℤ),
      TensorPower.tprod_const_mem_symmetricTensors _⟩ :
        TensorPower.symmetricTensors ℤ (Fin 2 → ℤ) 2) ∉
      LinearMap.range (toSymmetricTensors ℤ (Fin 2 → ℤ) 2) := by
  rintro ⟨x, hx⟩
  let g : MultilinearMap (RingHom.id ℤ) (fun _ : Fin 2 ↦ Fin 2 → ℤ) ℤ :=
    (MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap
      (fun _ : Fin 2 ↦ LinearMap.proj (0 : Fin 2))
  let φ : (⨂[ℤ]^2 (Fin 2 → ℤ)) →ₗ[ℤ] ℤ := PiTensorProduct.lift g
  have hEven : ∀ z : Sym[ℤ]^2 (Fin 2 → ℤ),
      φ (toTensorPower ℤ (Fin 2) (Fin 2 → ℤ) z) ∈ Ideal.span {(2 : ℤ)} := by
    refine LinearMap.apply_mem_of_forall_symmetricPower_tprod
      (φ ∘ₗ toTensorPower ℤ (Fin 2) (Fin 2 → ℤ)) (Ideal.span {(2 : ℤ)}) fun m ↦ ?_
    simp only [LinearMap.comp_apply, toTensorPower_tprod, map_sum, φ, PiTensorProduct.lift.tprod,
      g, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      LinearMap.proj_apply]
    have hconst : ∀ σ : Equiv.Perm (Fin 2), (∏ i : Fin 2, m (σ i) 0) = ∏ i : Fin 2, m i 0 :=
      fun σ ↦ Equiv.prod_comp σ (fun i ↦ m i 0)
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [Ideal.mem_span_singleton]
    exact ⟨∏ i : Fin 2, m i 0, by simp [two_mul]⟩
  have hx' : toTensorPower ℤ (Fin 2) (Fin 2 → ℤ) x =
      ⨂ₜ[ℤ] (_ : Fin 2), Pi.single (0 : Fin 2) (1 : ℤ) :=
    congrArg Subtype.val hx
  have h1 : φ (⨂ₜ[ℤ] (_ : Fin 2), Pi.single (0 : Fin 2) (1 : ℤ)) ∈ Ideal.span {(2 : ℤ)} :=
    hx' ▸ hEven x
  rw [Ideal.mem_span_singleton] at h1
  have hval : φ (⨂ₜ[ℤ] (_ : Fin 2), Pi.single (0 : Fin 2) (1 : ℤ)) = 1 := by
    simp [φ, g]
  rw [hval] at h1
  obtain ⟨c, hc⟩ := h1
  omega

/-- On `M = Fin 2 → ℤ` in degree `2`, the symmetrization map
`toSymmetricTensors ℤ (Fin 2 → ℤ) 2` into `TensorPower.symmetricTensors ℤ (Fin 2 → ℤ) 2` is not
surjective. -/
theorem not_surjective_toSymmetricTensors_int :
    ¬ Function.Surjective (toSymmetricTensors ℤ (Fin 2 → ℤ) 2) := by
  intro hsurj
  apply tprod_stdBasis_zero_notMem_range_toSymmetricTensors_int
  exact hsurj _

/-- On the free `ℤ`-module `Fin 2 → ℤ` in degree `2`, the mixed symmetric basis tensor `e₀ ⊙ e₁`
does not lie in the range of `mkSymmetricTensors ℤ (Fin 2 → ℤ) 2`. -/
theorem tprod_stdBasis_notMem_range_mkSymmetricTensors_int :
    (⨂ₛ[ℤ] i, ![Pi.single (0 : Fin 2) (1 : ℤ), Pi.single (1 : Fin 2) (1 : ℤ)] i) ∉
      LinearMap.range (mkSymmetricTensors ℤ (Fin 2 → ℤ) 2) := by
  rintro ⟨t, ht⟩
  have hsym : (2 : ℕ) • (t : ⨂[ℤ]^2 (Fin 2 → ℤ)) =
      toTensorPower ℤ (Fin 2) (Fin 2 → ℤ)
        (⨂ₛ[ℤ] i, ![Pi.single (0 : Fin 2) (1 : ℤ), Pi.single (1 : Fin 2) (1 : ℤ)] i) := by
    have h := congrArg (TensorPower.symmetricTensors ℤ (Fin 2 → ℤ) 2).subtype
      (congrArg (toSymmetricTensors ℤ (Fin 2 → ℤ) 2) ht)
    rw [toSymmetricTensors_mkSymmetricTensors, map_nsmul] at h
    exact h
  let g : MultilinearMap (RingHom.id ℤ) (fun _ : Fin 2 ↦ Fin 2 → ℤ) ℤ :=
    (MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap
      (fun i : Fin 2 ↦ LinearMap.proj i)
  let φ : (⨂[ℤ]^2 (Fin 2 → ℤ)) →ₗ[ℤ] ℤ := PiTensorProduct.lift g
  have hφ := congrArg φ hsym
  have hlhs : φ ((2 : ℕ) • (t : ⨂[ℤ]^2 (Fin 2 → ℤ))) = 2 * φ (t : ⨂[ℤ]^2 (Fin 2 → ℤ)) := by
    simp [two_mul]
  have hrhs : φ (toTensorPower ℤ (Fin 2) (Fin 2 → ℤ)
      (⨂ₛ[ℤ] i, ![Pi.single (0 : Fin 2) (1 : ℤ), Pi.single (1 : Fin 2) (1 : ℤ)] i)) = 1 := by
    simp only [toTensorPower_tprod, map_sum, φ, PiTensorProduct.lift.tprod, g,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, LinearMap.proj_apply]
    decide
  rw [hlhs, hrhs] at hφ
  omega

/-- On `M = Fin 2 → ℤ` in degree `2`, the canonical quotient restriction
`mkSymmetricTensors ℤ (Fin 2 → ℤ) 2` onto `Sym[ℤ]^2 (Fin 2 → ℤ)` is not surjective. -/
theorem not_surjective_mkSymmetricTensors_int :
    ¬ Function.Surjective (mkSymmetricTensors ℤ (Fin 2 → ℤ) 2) := by
  intro hsurj
  apply tprod_stdBasis_notMem_range_mkSymmetricTensors_int
  exact hsurj _

end IntegralDivergence

end SymmetricPower

end
