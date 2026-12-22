module

public import PaperLib.Algebra.Group.GroupPolynomial
public import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Symmetric Multilinear Maps, Multiadditive Lifts, and Mixed-Difference Polarization

This module develops symmetric multilinear and multiadditive maps, canonical rational linear lifts,
diagonal homogeneous monomials, and mixed forward-difference polarization via `TauCeti.fwdDiffList`:

1. *Symmetric multilinear maps, diagonal evaluation, and rational symmetrization*:
   Permutation-invariant multilinear maps (`MultilinearMap.IsSymmetric`), diagonal evaluation
   `m*(x) = m(x, …, x)` (`MultilinearMap.evalDiag`), algebraic closure and scalar homogeneity,
   rational symmetrization (`MultilinearMap.symmetrize`), and positive/negative symmetry witnesses
   (`MultilinearMap.isSymmetric_mkPiAlgebra`, `MultilinearMap.asymBilinearFinTwo`,
   `MultilinearMap.not_isSymmetric_asymBilinearFinTwo`).
2. *Multiadditive maps and canonical `ℚ`-linear lifts*:
   Coordinatewise additive maps `f : V^k → B` (`GroupPolynomial.IsMultiadditive`), canonical
   `ℤ`-multilinear bundling (`GroupPolynomial.IsMultiadditive.toMultilinearMap`), and canonical
   `ℚ`-linear equivalences (`AddMonoidHom.toRatLinearMapLinearEquiv`,
   `MultilinearMap.toRatMultilinearMap`).
3. *Subset-sum expansion and mixed forward-difference polarization of diagonals*:
   Subset-sum expansion of `TauCeti.fwdDiffList` (`TauCeti.fwdDiffList_ofFn_eq_sum_finset`),
   surjection expansion of `(Δ_w a*)(0)` (`MultilinearMap.fwdDiffList_ofFn_evalDiag_zero`), degree
   bound `deg(a*) ≤ k` (`MultilinearMap.isGroupPolynomialOfDegLe_evalDiag`), permutation
   polarization (`MultilinearMap.fwdDiffList_ofFn_evalDiag_eq_sum_perm`, complementing
   `MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_compl`), and unique recovery of symmetric
   multilinear maps into `ℚ`-modules from diagonals
   (`MultilinearMap.IsSymmetric.eq_of_evalDiag_eq`).

## Main declarations

* `MultilinearMap.IsSymmetric`, `MultilinearMap.evalDiag`, `MultilinearMap.symmetrize`,
  `MultilinearMap.asymBilinearFinTwo`: permutation-invariant multilinear maps, diagonal evaluation,
  rational symmetrization, and asymmetric coordinate bilinear witness.
* `GroupPolynomial.IsMultiadditive`, `GroupPolynomial.IsMultiadditive.toMultilinearMap`:
  coordinatewise additive maps and canonical `ℤ`-multilinear bundling on abelian groups.
* `AddMonoidHom.toRatLinearMapLinearEquiv`, `MultilinearMap.toRatMultilinearMap`: canonical
  `ℚ`-linear equivalences lifting additive homomorphisms and `ℤ`-multilinear maps.
* `TauCeti.fwdDiffList_ofFn_eq_sum_finset`, `MultilinearMap.isGroupPolynomialOfDegLe_evalDiag`,
  `MultilinearMap.IsSymmetric.fwdDiffList_ofFn_evalDiag`,
  `MultilinearMap.IsSymmetric.eq_of_evalDiag_eq`: subset-sum expansion, group-polynomial degree
  bound, mixed-difference polarization, and unique recovery from diagonals.

## References

* D. Bambusi, A. Carati, T. Penati, *Boundary effects on the dynamics of chains of coupled
  oscillators*, arXiv:0802.2211 (2008) (source licensed under CC BY 3.0).
-/

@[expose] public section

section SymmetricMultilinear

open Finset

namespace MultilinearMap

variable {R ι M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

/-- A multilinear map `m : M^ι → N` is symmetric if permuting its coordinates via any
`σ : Equiv.Perm ι` leaves `m` unchanged. -/
def IsSymmetric (m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) : Prop :=
  ∀ σ : Equiv.Perm ι, m.domDomCongr σ = m

/-- Explicit definition of `MultilinearMap.IsSymmetric`. -/
theorem isSymmetric_def (m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) :
    m.IsSymmetric = ∀ σ : Equiv.Perm ι, m.domDomCongr σ = m := rfl

/-- Pointwise permutation-invariance characterization of `MultilinearMap.IsSymmetric`. -/
@[simp, grind =]
theorem isSymmetric_iff {m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N} :
    m.IsSymmetric ↔ ∀ (σ : Equiv.Perm ι) (v : ι → M), m (v ∘ σ) = m v :=
  ⟨fun h σ v ↦ DFunLike.congr_fun (h σ) v, fun h σ ↦ ext fun v ↦ h σ v⟩

/-- Applying a symmetric multilinear map to a permuted tuple `v ∘ σ` gives `m v`. -/
theorem IsSymmetric.apply_comp {m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N}
    (hm : m.IsSymmetric) (σ : Equiv.Perm ι) (v : ι → M) : m (v ∘ σ) = m v :=
  isSymmetric_iff.mp hm σ v

/-- Symmetry of a multilinear map is preserved under index equivalences. -/
theorem IsSymmetric.domDomCongr {ι' : Type*} {m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N}
    (hm : m.IsSymmetric) (e : ι ≃ ι') : (m.domDomCongr e).IsSymmetric := by
  rw [isSymmetric_iff]; intro σ v; simp only [domDomCongr_apply]
  simpa [Function.comp_def] using hm.apply_comp (e.trans (σ.trans e.symm)) (v ∘ e)

/-- The zero multilinear map is symmetric. -/
theorem IsSymmetric.zero : (0 : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N).IsSymmetric :=
  isSymmetric_iff.mpr fun _ _ ↦ rfl

/-- The sum of two symmetric multilinear maps is symmetric. -/
theorem IsSymmetric.add {m₁ m₂ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N}
    (hm₁ : m₁.IsSymmetric) (hm₂ : m₂.IsSymmetric) : (m₁ + m₂).IsSymmetric :=
  isSymmetric_iff.mpr fun σ v ↦ by simp [hm₁.apply_comp σ v, hm₂.apply_comp σ v]

/-- Commuting scalar multiples of symmetric multilinear maps are symmetric. -/
theorem IsSymmetric.smul {S : Type*} [Monoid S] [DistribMulAction S N] [SMulCommClass R S N]
    {m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N} (c : S) (hm : m.IsSymmetric)
      : (c • m).IsSymmetric :=
  isSymmetric_iff.mpr fun σ v ↦ by simp [hm.apply_comp σ v]

/-- Finite sums of symmetric multilinear maps are symmetric. -/
theorem IsSymmetric.sum {α : Type*} (s : Finset α)
    {f : α → MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N} (hf : ∀ a ∈ s, (f a).IsSymmetric) :
    (∑ a ∈ s, f a).IsSymmetric := by
  classical
  induction s using Finset.induction with
  | empty => exact IsSymmetric.zero
  | insert a s has ih =>
    rw [sum_insert has]
    exact (hf a (mem_insert_self a s)).add (ih fun b hb ↦ hf b (mem_insert_of_mem hb))

/-- Diagonal evaluation `m*(x) := m(x, …, x)` of a multilinear map `m : M^ι → N`. -/
def evalDiag (m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) (x : M) : N := m (fun _ ↦ x)

/-- Explicit function-level definition of `MultilinearMap.evalDiag`. -/
theorem evalDiag_def (m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) :
    m.evalDiag = fun x ↦ m (fun _ ↦ x) := rfl

/-- Evaluating `MultilinearMap.evalDiag` at `x` applies `m` to the constant tuple `fun _ ↦ x`. -/
@[simp, grind =]
theorem evalDiag_apply (m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) (x : M) :
    m.evalDiag x = m (fun _ ↦ x) := rfl

/-- Diagonal evaluation of the zero multilinear map is the zero function. -/
@[simp, grind =]
theorem evalDiag_zero_map : (0 : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N).evalDiag = 0 :=
    rfl

/-- Diagonal evaluation commutes with addition of multilinear maps. -/
@[simp, grind =]
theorem evalDiag_add (m₁ m₂ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) :
    (m₁ + m₂).evalDiag = m₁.evalDiag + m₂.evalDiag := rfl

/-- Diagonal evaluation commutes with commuting scalar multiplication of multilinear maps. -/
@[simp, grind =]
theorem evalDiag_smul {S : Type*} [Monoid S] [DistribMulAction S N] [SMulCommClass R S N]
    (c : S) (m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) : (c • m).evalDiag =
      c • m.evalDiag := rfl

/-- Diagonal evaluation commutes with finite sums of multilinear maps. -/
theorem evalDiag_sum {α : Type*} (s : Finset α) (f : α →
    MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) :
    (∑ a ∈ s, f a).evalDiag = ∑ a ∈ s, (f a).evalDiag := by ext x; simp

/-- Diagonal evaluation is invariant under reindexing coordinates along an equivalence. -/
@[simp, grind =]
theorem evalDiag_domDomCongr {ι' : Type*} (σ : ι ≃ ι')
    (m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) :
    (m.domDomCongr σ).evalDiag = m.evalDiag := rfl

/-- On a nonempty index type, the diagonal of any multilinear map vanishes at `0`. -/
theorem evalDiag_zero_of_nonempty [Nonempty ι] (m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N)
    :
    m.evalDiag 0 = 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›; exact m.map_coord_zero i rfl

/-- For `1 ≤ k`, the diagonal of any `k`-multilinear map vanishes at `0`. -/
theorem evalDiag_zero_of_pos {k : ℕ} (hk : 1 ≤
    k) (m : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ M) N) :
    m.evalDiag 0 = 0 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩; exact m.evalDiag_zero_of_nonempty

end MultilinearMap

end SymmetricMultilinear

section SymmetricMultilinearScaling

open Finset

namespace MultilinearMap

variable {R ι M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

/-- Diagonal evaluation of a multilinear map over a finite index type `ι` is homogeneous of degree
`Fintype.card ι` with respect to scalar multiplication. -/
theorem evalDiag_smul_arg [Fintype ι] (m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) (r : R)
    (x : M) :
    m.evalDiag (r • x) = r ^ Fintype.card ι • m.evalDiag x := by
  rw [evalDiag_apply, m.map_smul_univ (fun _ ↦ r) (fun _ ↦ x), RingHom.id_apply, prod_const,
    card_univ, evalDiag_apply]

/-- Diagonal evaluation of a `k`-multilinear map over a commutative semiring scales `r • x` by
`r ^ k`. -/
theorem evalDiag_smul_arg_fin {k : ℕ} (m : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ M) N)
    (r : R)
    (x : M) : m.evalDiag (r • x) = r ^ k • m.evalDiag x := by
  rw [m.evalDiag_smul_arg r x, Fintype.card_fin]

/-- Coordinatewise multiplication on `R^ι` over a commutative semiring `R` is symmetric. -/
theorem isSymmetric_mkPiAlgebra [Fintype ι] : (MultilinearMap.mkPiAlgebra R ι R).IsSymmetric := by
  rw [isSymmetric_iff]; intro σ v; simp only [mkPiAlgebra_apply]
  exact Fintype.prod_equiv σ (fun i ↦ v (σ i)) (fun i ↦ v i) fun _ ↦ rfl

variable (R) in
/-- Asymmetric coordinate bilinear form `(u, v) ↦ u 0 * v 1` on `R²` over a commutative semiring
`R`. -/
def asymBilinearFinTwo : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ Fin 2 → R) R :=
  (MultilinearMap.mkPiAlgebra R (Fin 2) R).compLinearMap
    ![LinearMap.proj (0 : Fin 2), LinearMap.proj (1 : Fin 2)]

/-- Explicit definition of `MultilinearMap.asymBilinearFinTwo`. -/
theorem asymBilinearFinTwo_def :
    asymBilinearFinTwo R = (MultilinearMap.mkPiAlgebra R (Fin 2) R).compLinearMap
      ![LinearMap.proj (0 : Fin 2), LinearMap.proj (1 : Fin 2)] := rfl

/-- Evaluating `MultilinearMap.asymBilinearFinTwo` at `v` computes `v 0 0 * v 1 1`. -/
@[simp, grind =]
theorem asymBilinearFinTwo_apply (v : Fin 2 → Fin 2 → R) :
    asymBilinearFinTwo R v = v 0 0 * v 1 1 := by
  simp [asymBilinearFinTwo_def, Fin.prod_univ_two]

/-- Over any nontrivial commutative semiring `R`, `MultilinearMap.asymBilinearFinTwo` is not
symmetric. -/
theorem not_isSymmetric_asymBilinearFinTwo [Nontrivial R] :
    ¬ (asymBilinearFinTwo R).IsSymmetric := by
  intro hsymm
  let v : Fin 2 → Fin 2 → R := fun i j ↦ if i = j then 1 else 0
  have hval := hsymm.apply_comp (Equiv.swap (0 : Fin 2) 1) v
  have hlhs : asymBilinearFinTwo R (v ∘ Equiv.swap (0 : Fin 2) 1) = 0 := by simp [v]
  have hrhs : asymBilinearFinTwo R v = 1 := by simp [v]
  rw [hlhs, hrhs] at hval; exact zero_ne_one hval

end MultilinearMap

end SymmetricMultilinearScaling

section SymmetricMultilinearGroup

open Finset

namespace MultilinearMap

section GroupOps

variable {R ι M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommGroup N]
  [Module R M] [Module R N]

/-- The negation of a symmetric multilinear map is symmetric. -/
theorem IsSymmetric.neg {m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N}
    (hm : m.IsSymmetric) : (-m).IsSymmetric :=
  isSymmetric_iff.mpr fun σ v ↦ by simp [hm.apply_comp σ v]

/-- The difference of two symmetric multilinear maps is symmetric. -/
theorem IsSymmetric.sub {m₁ m₂ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N}
    (hm₁ : m₁.IsSymmetric) (hm₂ : m₂.IsSymmetric) : (m₁ - m₂).IsSymmetric :=
  isSymmetric_iff.mpr fun σ v ↦ by simp [hm₁.apply_comp σ v, hm₂.apply_comp σ v]

/-- Diagonal evaluation commutes with negation of multilinear maps. -/
@[simp, grind =]
theorem evalDiag_neg (m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) : (-m).evalDiag =
    -m.evalDiag := rfl

/-- Diagonal evaluation commutes with subtraction of multilinear maps. -/
@[simp, grind =]
theorem evalDiag_sub (m₁ m₂ : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) :
    (m₁ - m₂).evalDiag = m₁.evalDiag - m₂.evalDiag := rfl

/-- Rational symmetrization of a multilinear map `m : M^ι → N` with values in a `ℚ`-module `N`,
defined by `|Perm(ι)|⁻¹ • ∑ σ, m ∘ σ`. -/
noncomputable def symmetrize [Fintype ι] [Module ℚ N]
    (m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) : MultilinearMap (RingHom.id R)
      (fun _ : ι ↦ M) N := by
  classical
  exact (Fintype.card (Equiv.Perm ι) : ℚ)⁻¹ • ∑ σ : Equiv.Perm ι, m.domDomCongr σ

/-- Explicit sum formula for `MultilinearMap.symmetrize` under a `DecidableEq ι` instance. -/
theorem symmetrize_def [Fintype ι] [DecidableEq ι] [Module ℚ N]
    (m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) :
    m.symmetrize =
      (Fintype.card (Equiv.Perm ι) : ℚ)⁻¹ • ∑ σ : Equiv.Perm ι, m.domDomCongr σ := by
  change (let _ := Classical.decEq ι
    (Fintype.card (Equiv.Perm ι) : ℚ)⁻¹ • ∑ σ : Equiv.Perm ι, m.domDomCongr σ) = _
  congr!

/-- Pointwise evaluation formula for `MultilinearMap.symmetrize`. -/
@[simp, grind =]
theorem symmetrize_apply [Fintype ι] [DecidableEq ι] [Module ℚ N]
    (m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) (v : ι → M) :
    m.symmetrize v = (Fintype.card (Equiv.Perm ι) : ℚ)⁻¹ • ∑ σ : Equiv.Perm ι, m (v ∘ σ) := by
  rw [symmetrize_def]; simp [Function.comp_def]

/-- The rational symmetrization of any multilinear map over a finite index type is symmetric. -/
theorem isSymmetric_symmetrize [Fintype ι] [Module ℚ N]
    (m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) : m.symmetrize.IsSymmetric := by
  classical
  rw [isSymmetric_iff]; intro τ v; simp only [symmetrize_apply]; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) (fun σ ↦ m ((v ∘ τ) ∘ σ)) (fun σ ↦ m (v ∘ σ))
    fun _ ↦ rfl

/-- Rational symmetrization fixes every symmetric multilinear map. -/
theorem IsSymmetric.symmetrize_eq_self [Fintype ι] [Module ℚ N]
    {m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N} (hm : m.IsSymmetric) : m.symmetrize =
      m := by
  classical
  have hcard : (Fintype.card (Equiv.Perm ι) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext v; rw [symmetrize_apply]
  simp [hm.apply_comp _ v, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hcard]

/-- Rational symmetrization preserves diagonal evaluation. -/
@[simp, grind =]
theorem evalDiag_symmetrize [Fintype ι] [Module ℚ N]
    (m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N) : m.symmetrize.evalDiag = m.evalDiag := by
  classical
  have hcard : (Fintype.card (Equiv.Perm ι) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext x; have hcomp : ∀ σ : Equiv.Perm ι, (fun _ : ι ↦ x) ∘ σ = fun _ ↦ x := fun _ ↦ rfl
  simp [hcomp, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hcard]

end GroupOps

/-- Diagonal evaluation of a `k`-multilinear map over a commutative ring scales integer multiples
`z • x` by `z ^ k`. -/
theorem evalDiag_zsmul_fin {R' M' N' : Type*} [CommRing R'] [AddCommGroup M'] [AddCommGroup N']
    [Module R' M'] [Module R' N'] {k : ℕ}
      (m : MultilinearMap (RingHom.id R') (fun _ : Fin k ↦ M') N')
    (z : ℤ) (x : M') : m.evalDiag (z • x) = z ^ k • m.evalDiag x := by
  rw [← Int.cast_smul_eq_zsmul R' z x, m.evalDiag_smul_arg_fin, ← Int.cast_pow,
    Int.cast_smul_eq_zsmul]

end MultilinearMap

end SymmetricMultilinearGroup

section MultiadditiveAndRatLinear

namespace GroupPolynomial

/-- A map `f : V^k → B` between additive commutative monoids is `k`-additive (multiadditive) if it
is additive in each of its `k` coordinates separately. -/
def IsMultiadditive {k : ℕ} {V B : Type*} [AddCommMonoid V] [AddCommMonoid B]
    (f : (Fin k → V) → B) : Prop :=
  ∀ (v : Fin k → V) (i : Fin k) (x y : V),
    f (Function.update v i (x + y)) = f (Function.update v i x) + f (Function.update v i y)

/-- Explicit definition of `GroupPolynomial.IsMultiadditive`. -/
theorem isMultiadditive_def {k : ℕ} {V B : Type*} [AddCommMonoid V] [AddCommMonoid B]
    (f : (Fin k → V) → B) : IsMultiadditive f =
      (∀ (v : Fin k → V) (i : Fin k) (x y : V),
        f (Function.update v i (x + y)) =
          f (Function.update v i x) + f (Function.update v i y)) := rfl

/-- Coordinatewise additivity characterization of `GroupPolynomial.IsMultiadditive`. -/
@[simp, grind =]
theorem isMultiadditive_iff {k : ℕ} {V B : Type*} [AddCommMonoid V]
    [AddCommMonoid B] {f : (Fin k → V) → B} : IsMultiadditive f ↔
      ∀ (v : Fin k → V) (i : Fin k) (x y : V),
        f (Function.update v i (x + y)) =
          f (Function.update v i x) + f (Function.update v i y) := Iff.rfl

/-- Every `R`-multilinear map `V^k → B` is `k`-additive. -/
theorem isMultiadditive_multilinearMap {R V B : Type*} [Semiring R] [AddCommMonoid V]
    [AddCommMonoid B] [Module R V] [Module R B] {k : ℕ}
    (a : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ V) B) : IsMultiadditive a :=
  fun v i x y ↦ a.map_update_add v i x y

/-- A coordinatewise additive map `f : V^k → B` between additive commutative groups canonically
defines a `ℤ`-multilinear map. -/
def IsMultiadditive.toMultilinearMap {k : ℕ} {V B : Type*} [AddCommGroup V] [AddCommGroup B]
    {f : (Fin k → V) → B} (hf : IsMultiadditive f) :
    MultilinearMap (RingHom.id ℤ) (fun _ : Fin k ↦ V) B where
  toFun := f
  map_update_add' {dec} v i x y := by
    have hdec : dec = instDecidableEqFin k := Subsingleton.elim _ _; subst hdec; exact hf v i x y
  map_update_smul' {dec} v i n x := by
    have hdec : dec = instDecidableEqFin k := Subsingleton.elim _ _; subst hdec
    simpa using map_zsmul (AddMonoidHom.mk' (fun u ↦ f (Function.update v i u)) (hf v i)) n x

/-- Evaluating `GroupPolynomial.IsMultiadditive.toMultilinearMap` at `v` returns `f v`. -/
@[simp, grind =]
theorem IsMultiadditive.toMultilinearMap_apply {k : ℕ} {V B : Type*}
    [AddCommGroup V] [AddCommGroup B] {f : (Fin k → V) → B} (hf : IsMultiadditive f)
    (v : Fin k → V) : hf.toMultilinearMap v = f v := rfl

/-- Symmetry of `GroupPolynomial.IsMultiadditive.toMultilinearMap` is equivalent to permutation
invariance of the underlying map. -/
theorem IsMultiadditive.isSymmetric_toMultilinearMap_iff {k : ℕ} {V B : Type*} [AddCommGroup V]
    [AddCommGroup B] {f : (Fin k → V) → B} (hf : IsMultiadditive f) :
    hf.toMultilinearMap.IsSymmetric ↔
      ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → V), f (v ∘ σ) = f v :=
  MultilinearMap.isSymmetric_iff

/-- Multiplication on `ℤ²` is `2`-additive. -/
theorem isMultiadditive_mkPiAlgebra_int :
    IsMultiadditive (MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ) :=
  isMultiadditive_multilinearMap _

/-- The constant map `1 : ℤ² → ℤ` is not `2`-additive. -/
theorem not_isMultiadditive_const_one_int : ¬ IsMultiadditive (fun _ : Fin 2 → ℤ ↦ (1 : ℤ)) := by
  intro h; have hval := h 0 0 0 0; norm_num at hval

end GroupPolynomial

/-- Upgrading the identity additive homomorphism to a `ℚ`-linear map yields `LinearMap.id`. -/
@[simp]
theorem AddMonoidHom.toRatLinearMap_id (V : Type*) [AddCommGroup V] [Module ℚ V] :
    (AddMonoidHom.id V).toRatLinearMap = LinearMap.id := rfl

/-- Upgrading a composite of additive homomorphisms to a `ℚ`-linear map commutes with
composition. -/
@[simp]
theorem AddMonoidHom.toRatLinearMap_comp {U V W : Type*} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (g : V →+ W) (f : U →+ V) :
    (g.comp f).toRatLinearMap = g.toRatLinearMap.comp f.toRatLinearMap := rfl

/-- Canonical `ℚ`-linear equivalence upgrading additive group homomorphisms between `ℚ`-vector
spaces to `ℚ`-linear maps. -/
def AddMonoidHom.toRatLinearMapLinearEquiv {V B : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup B] [Module ℚ B] : (V →+ B) ≃ₗ[ℚ] (V →ₗ[ℚ] B) where
  toFun := AddMonoidHom.toRatLinearMap
  invFun := LinearMap.toAddMonoidHom
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Explicit structure definition of `AddMonoidHom.toRatLinearMapLinearEquiv`. -/
theorem AddMonoidHom.toRatLinearMapLinearEquiv_def {V B : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup B] [Module ℚ B] :
    (AddMonoidHom.toRatLinearMapLinearEquiv : (V →+ B) ≃ₗ[ℚ] (V →ₗ[ℚ] B)) =
      { toFun := AddMonoidHom.toRatLinearMap, invFun := LinearMap.toAddMonoidHom
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := rfl

/-- Applying `AddMonoidHom.toRatLinearMapLinearEquiv` computes `AddMonoidHom.toRatLinearMap`. -/
@[simp, grind =]
theorem AddMonoidHom.toRatLinearMapLinearEquiv_apply {V B : Type*} [AddCommGroup V]
    [Module ℚ V] [AddCommGroup B] [Module ℚ B] (f : V →+ B) :
    AddMonoidHom.toRatLinearMapLinearEquiv f = f.toRatLinearMap := rfl

/-- Applying the inverse of `AddMonoidHom.toRatLinearMapLinearEquiv` forgets `ℚ`-linearity to
`LinearMap.toAddMonoidHom`. -/
@[simp, grind =]
theorem AddMonoidHom.toRatLinearMapLinearEquiv_symm_apply {V B : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup B] [Module ℚ B] (f : V →ₗ[ℚ] B) :
    AddMonoidHom.toRatLinearMapLinearEquiv.symm f = f.toAddMonoidHom := rfl

/-- Any `ℤ`-multilinear map between `ℚ`-vector spaces is `ℚ`-linear in each coordinate. -/
theorem MultilinearMap.map_update_rat_smul {ι V B : Type*} [DecidableEq ι] [AddCommGroup V]
    [Module ℚ V] [AddCommGroup B] [Module ℚ B]
    (a : MultilinearMap (RingHom.id ℤ) (fun _ : ι ↦ V) B)
    (v : ι → V) (i : ι) (r : ℚ) (x : V) :
    a (Function.update v i (r • x)) = r • a (Function.update v i x) := by
  simpa using map_rat_smul (a.toLinearMap v i) r x

/-- Canonical `ℚ`-linear equivalence upgrading `ℤ`-multilinear maps between `ℚ`-vector spaces to
`ℚ`-multilinear maps. -/
def MultilinearMap.toRatMultilinearMap {ι V B : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup B] [Module ℚ B] :
    MultilinearMap (RingHom.id ℤ) (fun _ : ι ↦ V) B ≃ₗ[ℚ]
      MultilinearMap (RingHom.id ℚ) (fun _ : ι ↦ V) B where
  toFun a :=
    { toFun := a, map_update_add' := fun v i x y ↦ a.map_update_add v i x y
      map_update_smul' := fun v i r x ↦ by simpa using a.map_update_rat_smul v i r x }
  invFun a :=
    { toFun := a, map_update_add' := fun v i x y ↦ a.map_update_add v i x y
      map_update_smul' := fun v i n x ↦ by
        rw [← Int.cast_smul_eq_zsmul ℚ n x, a.map_update_smul, RingHom.id_apply, RingHom.id_apply,
          Int.cast_smul_eq_zsmul] }
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Evaluating `MultilinearMap.toRatMultilinearMap` on `a` and `v` returns `a v`. -/
@[simp, grind =]
theorem MultilinearMap.toRatMultilinearMap_apply {ι V B : Type*} [AddCommGroup V]
    [Module ℚ V] [AddCommGroup B] [Module ℚ B]
    (a : MultilinearMap (RingHom.id ℤ) (fun _ : ι ↦ V) B)
    (v : ι → V) : a.toRatMultilinearMap v = a v := rfl

/-- Evaluating the inverse of `MultilinearMap.toRatMultilinearMap` on `a` and `v` returns `a v`. -/
@[simp, grind =]
theorem MultilinearMap.toRatMultilinearMap_symm_apply {ι V B : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup B] [Module ℚ B]
    (a : MultilinearMap (RingHom.id ℚ) (fun _ : ι ↦ V) B) (v : ι → V) :
    MultilinearMap.toRatMultilinearMap.symm a v = a v := rfl

/-- Upgrading a `ℤ`-multilinear map to a `ℚ`-multilinear map preserves symmetry. -/
theorem MultilinearMap.isSymmetric_toRatMultilinearMap_iff {ι V B : Type*} [AddCommGroup V]
    [Module ℚ V] [AddCommGroup B] [Module ℚ B]
    (a : MultilinearMap (RingHom.id ℤ) (fun _ : ι ↦ V) B) :
    (MultilinearMap.toRatMultilinearMap a).IsSymmetric ↔ a.IsSymmetric := by
  simp [MultilinearMap.isSymmetric_iff]

/-- Upgrading a `ℤ`-multilinear map to a `ℚ`-multilinear map preserves diagonal evaluation. -/
@[simp]
theorem MultilinearMap.evalDiag_toRatMultilinearMap {ι V B : Type*} [AddCommGroup V]
    [Module ℚ V] [AddCommGroup B] [Module ℚ B]
    (a : MultilinearMap (RingHom.id ℤ) (fun _ : ι ↦ V) B) :
    (MultilinearMap.toRatMultilinearMap a).evalDiag = a.evalDiag := rfl

/-- For any `ℤ`-multilinear map `a : V^k → B` between `ℚ`-vector spaces, `a*(r • x) = r ^ k • a*(x)`
for all `r : ℚ` and `x : V`. -/
theorem MultilinearMap.evalDiag_rat_smul {k : ℕ} {V B : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup B] [Module ℚ B]
    (a : MultilinearMap (RingHom.id ℤ) (fun _ : Fin k ↦ V) B) (r : ℚ) (x : V) :
    a.evalDiag (r • x) = r ^ k • a.evalDiag x :=
  (MultilinearMap.toRatMultilinearMap a).evalDiag_smul_arg_fin r x

end MultiadditiveAndRatLinear

section DiagonalPolarization

open Finset
open scoped fwdDiff

/-- Subset-sum expansion of the mixed forward difference along a tuple `w : Fin m → Y`:
`(Δ_{w₀} ⋯ Δ_{w_{m-1}} f)(x) = ∑ s : Finset (Fin m), (-1)^(m - s.card) • f(x + ∑ i ∈ s, w i)`. -/
theorem TauCeti.fwdDiffList_ofFn_eq_sum_finset {Y G : Type*} [AddCommMonoid Y] [AddCommGroup G]
    {m : ℕ} (w : Fin m → Y) (f : Y → G) (x : Y) : TauCeti.fwdDiffList (List.ofFn w) f x =
      ∑ s : Finset (Fin m), (-1 : ℤ) ^ (m - s.card) • f (x + ∑ i ∈ s, w i) := by
  induction m generalizing x with
  | zero =>
    have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by
      ext s; simp [eq_empty_of_forall_notMem]
    rw [List.ofFn_zero, TauCeti.fwdDiffList_nil, huniv, sum_singleton]; simp
  | succ m ih =>
    rw [List.ofFn_succ, TauCeti.fwdDiffList_cons, fwdDiff_apply, ih (fun i ↦ w i.succ) (x + w 0),
      ih (fun i ↦ w i.succ) x]
    have hsplit : ∀ g : Finset (Fin (m + 1)) → G,
        ∑ s : Finset (Fin (m + 1)), g s =
          (∑ t : Finset (Fin m), g (insert 0 (t.map ⟨Fin.succ, Fin.succ_injective m⟩))) +
            ∑ t : Finset (Fin m), g (t.map ⟨Fin.succ, Fin.succ_injective m⟩) := by
      intro g; rw [← sum_filter_add_sum_filter_not univ
        (fun s : Finset (Fin (m + 1)) ↦ (0 : Fin (m + 1)) ∈ s)]; congr 1
      · refine (sum_bij (fun t _ ↦ insert 0 (t.map ⟨Fin.succ, Fin.succ_injective m⟩))
          (fun t _ ↦ mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _⟩)
          (fun t₁ _ t₂ _ h ↦ ?_) (fun s hs ↦ ?_) fun _ _ ↦ rfl).symm
        · ext j; simpa [Fin.succ_ne_zero] using Finset.ext_iff.mp h j.succ
        · refine ⟨univ.filter fun j : Fin m ↦ j.succ ∈ s, mem_univ _, ?_⟩
          ext i; exact Fin.cases (by simp [(mem_filter.mp hs).2]) (by simp [Fin.succ_ne_zero]) i
      · refine (sum_bij (fun t _ ↦ t.map ⟨Fin.succ, Fin.succ_injective m⟩)
          (fun t _ ↦ mem_filter.mpr ⟨mem_univ _, by simp [Fin.succ_ne_zero]⟩)
          (fun t₁ _ t₂ _ h ↦ by simpa using h) (fun s hs ↦ ?_) fun _ _ ↦ rfl).symm
        refine ⟨univ.filter fun j : Fin m ↦ j.succ ∈ s, mem_univ _, ?_⟩
        ext i; exact Fin.cases (by simp [(mem_filter.mp hs).2]) (by simp) i
    rw [hsplit, sub_eq_add_neg, ← sum_neg_distrib]; congr 1
    · refine sum_congr rfl fun t _ ↦ ?_
      have h0 : (0 : Fin (m + 1)) ∉ t.map ⟨Fin.succ, Fin.succ_injective m⟩ := by
        simp [Fin.succ_ne_zero]
      have hcard : (insert 0 (t.map ⟨Fin.succ, Fin.succ_injective m⟩)).card = t.card + 1 := by
        rw [card_insert_of_notMem h0, card_map]
      have hsum : ∑ i ∈ insert 0 (t.map ⟨Fin.succ, Fin.succ_injective m⟩), w i =
          w 0 + ∑ j ∈ t, w j.succ := by rw [sum_insert h0, sum_map]; rfl
      rw [hcard, Nat.succ_sub_succ_eq_sub, hsum, add_assoc]
    · refine sum_congr rfl fun t _ ↦ ?_
      have hle : t.card ≤ m := by simpa [Fintype.card_fin] using t.card_le_univ
      have hsub : m + 1 - t.card = (m - t.card) + 1 := by omega
      rw [card_map, hsub, pow_succ, mul_neg_one, neg_zsmul, sum_map]; rfl

namespace MultilinearMap

private lemma sum_superset_neg_one_pow (m : ℕ) (I : Finset (Fin m)) :
    (∑ s : Finset (Fin m) with I ⊆ s, (-1 : ℤ) ^ (m - s.card)) = if I = univ then 1 else 0 := by
  have hbij : (∑ s : Finset (Fin m) with I ⊆ s, (-1 : ℤ) ^ (m - s.card)) =
      ∑ t ∈ Iᶜ.powerset, (-1 : ℤ) ^ t.card := by
    refine sum_bij (fun s _ ↦ sᶜ) (fun s hs ↦ ?_) (fun s₁ _ s₂ _ h ↦ compl_inj_iff.mp h)
      (fun t ht ↦ ⟨tᶜ, ?_, compl_compl t⟩) fun s _ ↦ ?_
    · exact mem_powerset.mpr (compl_subset_compl.mpr (mem_filter.mp hs).2)
    · exact mem_filter.mpr ⟨mem_univ _, subset_compl_comm.mp (mem_powerset.mp ht)⟩
    · rw [card_compl, Fintype.card_fin]
  rw [hbij, sum_powerset_neg_one_pow_card]; simp [compl_eq_empty_iff]

/-- At `0`, the mixed forward difference along `w : Fin m → M` of the diagonal of a multilinear map
`a : M^k → B` equals the sum of `a (w ∘ r)` over all surjective maps `r : Fin k → Fin m`. -/
theorem fwdDiffList_ofFn_evalDiag_zero {R M B : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommGroup B] [Module R M] [Module R B] {k m : ℕ}
    (a : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ M) B) (w : Fin m → M) :
    TauCeti.fwdDiffList (List.ofFn w) a.evalDiag 0 =
      ∑ r : Fin k → Fin m with univ.image r = univ, a (w ∘ r) := by
  rw [TauCeti.fwdDiffList_ofFn_eq_sum_finset, sum_filter]
  have h1 : ∀ s : Finset (Fin m),
      a.evalDiag (0 + ∑ i ∈ s, w i) =
        ∑ r : Fin k → Fin m, if univ.image r ⊆ s then a (w ∘ r) else 0 := by
    intro s
    rw [zero_add, evalDiag_apply, a.map_sum_finset (fun _ i ↦ w i) (fun _ ↦ s), ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl; ext r; simp [Fintype.mem_piFinset, image_subset_iff]
  simp_rw [h1, smul_sum, smul_ite, smul_zero]; rw [sum_comm]; refine sum_congr rfl fun r _ ↦ ?_
  rw [← sum_filter, ← sum_smul, sum_superset_neg_one_pow]; split_ifs <;> simp

/-- Any mixed forward difference of length `m > k` annihilates the diagonal of a `k`-multilinear
map. -/
theorem fwdDiffList_ofFn_evalDiag_eq_zero_of_lt {R M B : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommGroup B] [Module R M] [Module R B] {k m : ℕ}
    (a : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ M) B) (hkm : k < m) (w : Fin m →
      M) (x : M) :
    TauCeti.fwdDiffList (List.ofFn w) a.evalDiag x = 0 := by
  have hzero : ∀ {n : ℕ} (hk : k < n) (u : Fin n → M),
      TauCeti.fwdDiffList (List.ofFn u) a.evalDiag 0 = 0 := by
    intro n hk u; rw [a.fwdDiffList_ofFn_evalDiag_zero]; refine sum_eq_zero fun r hr ↦ ?_
    have hcard := congrArg Finset.card (mem_filter.mp hr).2
    have hle : (univ.image r).card ≤ k := card_image_le.trans (by simp)
    simp only [card_univ, Fintype.card_fin] at hcard; omega
  have hdiff : TauCeti.fwdDiffList (List.ofFn (Fin.cons x w)) a.evalDiag 0 =
      TauCeti.fwdDiffList (List.ofFn w) a.evalDiag x -
        TauCeti.fwdDiffList (List.ofFn w) a.evalDiag 0 := by
    rw [List.ofFn_succ, TauCeti.fwdDiffList_cons, fwdDiff_apply, zero_add]; rfl
  have h1 := hzero (Nat.lt_succ_of_lt hkm) (Fin.cons x w)
  rw [hdiff, hzero hkm w, sub_zero] at h1; exact h1

/-- For any `k`-multilinear map `a : M^k → B` and `h : Fin k → M`, the `k`-increment mixed forward
difference of `a*` at any point `x : M` equals `∑ σ : Equiv.Perm (Fin k), a (h ∘ σ)`. -/
theorem fwdDiffList_ofFn_evalDiag_eq_sum_perm {R M B : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommGroup B] [Module R M] [Module R B] {k : ℕ}
    (a : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ M) B) (h : Fin k → M) (x : M) :
    TauCeti.fwdDiffList (List.ofFn h) a.evalDiag x = ∑ σ : Equiv.Perm (Fin k), a (h ∘ σ) := by
  have hstep : TauCeti.fwdDiffList (List.ofFn (Fin.cons x h)) a.evalDiag 0 = 0 :=
    a.fwdDiffList_ofFn_evalDiag_eq_zero_of_lt (Nat.lt_succ_self k) (Fin.cons x h) 0
  rw [List.ofFn_succ, TauCeti.fwdDiffList_cons, fwdDiff_apply, zero_add] at hstep
  have hx0 : TauCeti.fwdDiffList (List.ofFn h) a.evalDiag x =
      TauCeti.fwdDiffList (List.ofFn h) a.evalDiag 0 := sub_eq_zero.mp (by simpa using hstep)
  rw [hx0, a.fwdDiffList_ofFn_evalDiag_zero]
  refine (sum_bij (fun (σ : Equiv.Perm (Fin k)) _ ↦ (σ : Fin k → Fin k))
    (fun σ _ ↦ ?_) (fun _ _ _ _ hEq ↦ Equiv.coe_fn_injective hEq)
    (fun r hr ↦ ?_) fun _ _ ↦ rfl).symm
  · refine mem_filter.mpr ⟨mem_univ _, eq_univ_iff_forall.mpr fun i ↦ ?_⟩
    exact mem_image.mpr ⟨σ.symm i, mem_univ _, σ.apply_symm_apply i⟩
  · have hsurj : Function.Surjective r := fun i ↦ by
      obtain ⟨j, _, hj⟩ := mem_image.mp (eq_univ_iff_forall.mp (mem_filter.mp hr).2 i)
      exact ⟨j, hj⟩
    exact ⟨Equiv.ofBijective r (Finite.surjective_iff_bijective.mp hsurj), mem_univ _, rfl⟩

/-- The diagonal `a*` of any `k`-multilinear map `a : M^k → B` is a group polynomial of degree at
most `k`. -/
theorem isGroupPolynomialOfDegLe_evalDiag {R M B : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommGroup B] [Module R M] [Module R B] {k : ℕ}
    (a : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ M) B) :
    GroupPolynomial.IsGroupPolynomialOfDegLe k a.evalDiag := by
  rw [GroupPolynomial.isGroupPolynomialOfDegLe_iff]; intro hs hlen; ext x; rw [← List.ofFn_get hs]
  exact a.fwdDiffList_ofFn_evalDiag_eq_zero_of_lt (hlen ▸ Nat.lt_succ_self k) _ x

/-- **Mixed forward-difference polarization identity**: for a symmetric `k`-multilinear map
`a : M^k → B`, tuple `h : Fin k → M`, and any `x : M`,
`(Δ_{h₀} ⋯ Δ_{h_{k-1}} a*)(x) = k! • a(h)`. -/
theorem IsSymmetric.fwdDiffList_ofFn_evalDiag {R M B : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommGroup B] [Module R M] [Module R B] {k : ℕ}
    {a : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ M) B} (ha : a.IsSymmetric) (h : Fin k →
      M) (x : M) :
    TauCeti.fwdDiffList (List.ofFn h) a.evalDiag x = k.factorial • a h := by
  rw [a.fwdDiffList_ofFn_evalDiag_eq_sum_perm]
  simp [ha.apply_comp _ h, Finset.sum_const, Fintype.card_perm, Fintype.card_fin]

/-- Explicit polarization recovery of a symmetric `k`-multilinear map `a : M^k → B` with values in
a `ℚ`-module from its diagonal `a*`. -/
theorem IsSymmetric.apply_eq_inv_factorial_smul_fwdDiffList {R M B : Type*} [Semiring R]
    [AddCommMonoid M] [AddCommGroup B] [Module R M] [Module R B] [Module ℚ B] {k : ℕ}
    {a : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ M) B} (ha : a.IsSymmetric) (h : Fin k → M) :
    a h = (k.factorial : ℚ)⁻¹ • TauCeti.fwdDiffList (List.ofFn h) a.evalDiag 0 := by
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [ha.fwdDiffList_ofFn_evalDiag h 0, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hk]

/-- Symmetric `k`-multilinear maps taking values in a `ℚ`-module are uniquely determined by their
diagonal evaluation maps. -/
theorem IsSymmetric.eq_of_evalDiag_eq {R M B : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommGroup B] [Module R M] [Module R B] [Module ℚ B] {k : ℕ}
    {a₁ a₂ : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ M) B}
    (ha₁ : a₁.IsSymmetric) (ha₂ : a₂.IsSymmetric) (heq : a₁.evalDiag = a₂.evalDiag) :
    a₁ = a₂ := by
  ext h
  rw [ha₁.apply_eq_inv_factorial_smul_fwdDiffList h,
    ha₂.apply_eq_inv_factorial_smul_fwdDiffList h, heq]

end MultilinearMap

end DiagonalPolarization
