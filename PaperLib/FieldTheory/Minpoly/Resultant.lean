module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Relrank
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum.IsSquare
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Additive and Multiplicative Resultant Elimination Polynomials

For arbitrary polynomials `f, g : R[X]` over a commutative ring `R`, this module constructs the
additive and multiplicative resultant elimination polynomials `Polynomial.addResultant f g`
(`f ⊞ g`) and `Polynomial.mulResultant f g` (`f ⊠ g`, via the homogenized reversal
`Polynomial.homogRev g`):

1. **Base change, split root-product factorizations, monicity, and exact degree**: for monic `f`
   and `g`, both `f.addResultant g` and `f.mulResultant g` commute with arbitrary ring
   homomorphisms `R →+* S`, factor over split integral domains into products of `X - C (a + b)`
   and `X - C (a * b)` across the roots of `f` and `g`, and are monic of exact degree
   `f.natDegree * g.natDegree` over every commutative ring `R` (transferred universally via
   `Polynomial.induction_of_Splits_of_injective_of_surjective`).
2. **Universal annihilation in commutative algebras**: whenever `f : R[X]` is monic and `x, y : A`
   satisfy `aeval x f = 0` and `aeval y g = 0` in any commutative `R`-algebra `A`, Bézout's
   resultant identity (`Polynomial.exists_mul_add_mul_eq_C_resultant`) yields
   `aeval (x + y) (f.addResultant g) = 0` and `aeval (x * y) (f.mulResultant g) = 0`, whence
   `minpoly K (x + y) ∣ (minpoly K x).addResultant (minpoly K y)` and
   `minpoly K (x * y) ∣ (minpoly K x).mulResultant (minpoly K y)` over any field `K`.
3. **Exact minimal-polynomial criteria in field extensions and biquadratic witnesses**: for
   algebraic elements `α, β` of a field extension `L / K`, equality
   `minpoly K (α + β) = (minpoly K α).addResultant (minpoly K β)` (and analogously for `α * β`)
   is equivalent both to `[K⟮α + β⟯ : K] = deg(minpoly K α) * deg(minpoly K β)` and to maximal
   compositum degree `[K⟮α⟯ ⊔ K⟮β⟯ : K] = [K⟮α⟯ : K] * [K⟮β⟯ : K]` together with primitive
   generation `K⟮α + β⟯ = K⟮α⟯ ⊔ K⟮β⟯`. Over `ℚ`, `(X ^ 2 - 2).addResultant (X ^ 2 - 3) =
   X ^ 4 - 10 * X ^ 2 + 1` is irreducible and equals `minpoly ℚ (√2 + √3)`, whereas
   `(X ^ 2 - 2).mulResultant (X ^ 2 - 3) = (X ^ 2 - 6) ^ 2` is reducible and strictly larger in
   degree than `minpoly ℚ (√2 * √3) = X ^ 2 - 6`.

## Main declarations

* `Polynomial.addResultant`, `Polynomial.homogRev`, `Polynomial.mulResultant`: additive and
  multiplicative resultant elimination polynomials over any commutative ring `R`, with `_def`,
  `Polynomial.natDegree_homogRev_le`, `Polynomial.eval_C_homogRev`,
  `Polynomial.map_homogRev_of_natDegree_eq`, `Polynomial.map_homogRev`,
  `Polynomial.map_addResultant`, and `Polynomial.map_mulResultant`.
* `Polynomial.addResultant_eq_prod_roots`, `Polynomial.mulResultant_eq_prod_roots`,
  `Polynomial.Monic.addResultant`, `Polynomial.Monic.natDegree_addResultant`,
  `Polynomial.Monic.mulResultant`, `Polynomial.Monic.natDegree_mulResultant`: split root-product
  formulas, monicity, and exact degree `f.natDegree * g.natDegree` over arbitrary commutative rings.
* `Polynomial.aeval_add_addResultant_eq_zero`, `Polynomial.aeval_mul_mulResultant_eq_zero`,
  `minpoly.add_dvd_addResultant`, `minpoly.mul_dvd_mulResultant`: universal annihilation of sums
  and products in commutative algebras and minimal-polynomial divisibility.
* `minpoly.eq_addResultant_iff_finrank_eq`, `minpoly.eq_addResultant_tfae`,
  `minpoly.eq_mulResultant_iff_finrank_eq`, `minpoly.eq_mulResultant_tfae`: exact minimal-polynomial
  characterizations for `α + β` and `α * β` in field extensions.
* `Polynomial.addResultant_X_sq_sub_two_X_sq_sub_three`,
  `Polynomial.mulResultant_X_sq_sub_two_X_sq_sub_three`,
  `Polynomial.binary_resultant_sqrt_two_sqrt_three_witness`: concrete `[Nontrivial]` biquadratic
  computations and witnesses over `ℚ` and `ℝ`.

## References

* Giordano Santilli, Daniele Taufer, *First-degree prime ideals of composite extensions*,
  arXiv:2111.04660 (2021) (source licensed under CC BY 4.0).
-/

public section

open Polynomial IntermediateField

/-! ### Definitions, Homogenized Reversal, and Base Change -/

namespace Polynomial

noncomputable section BinaryResultantDefs

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The **additive resultant elimination polynomial** `(f ⊞ g)(X)` of `f, g : R[X]`, defined as
the resultant in `Y` at degree bounds `(f.natDegree, g.natDegree)` of `f(Y)` and `g(X - Y)` in
`R[X][Y]`. When `f` and `g` are monic and split, its roots are all pairwise sums `a + b` of roots
of `f` and `g`. -/
def addResultant (f g : R[X]) : R[X] :=
  resultant (f.map C) ((g.map C).comp (C X - X) : R[X][X]) f.natDegree g.natDegree

/-- Definitional resultant presentation of `Polynomial.addResultant`. -/
theorem addResultant_def (f g : R[X]) :
    f.addResultant g =
      resultant (f.map C) ((g.map C).comp (C X - X) : R[X][X]) f.natDegree g.natDegree :=
  (rfl)

/-- The **homogenized reversal** `ℋ_g(X, Y) = ∑_{j = 0}^{\deg(g)} g_j X^j Y^{\deg(g) - j}` of
`g : R[X]` in `R[X][Y]`, whose specialization at `Y = C a` equals `g.scaleRoots a`. -/
def homogRev (g : R[X]) : R[X][X] :=
  ∑ j ∈ Finset.range (g.natDegree + 1), C (C (g.coeff j) * X ^ j) * X ^ (g.natDegree - j)

/-- Definitional finite-sum presentation of `Polynomial.homogRev`. -/
theorem homogRev_def (g : R[X]) :
    homogRev g =
      ∑ j ∈ Finset.range (g.natDegree + 1), C (C (g.coeff j) * X ^ j) * X ^ (g.natDegree - j) :=
  (rfl)

/-- The **multiplicative resultant elimination polynomial** `(f ⊠ g)(X)` of `f, g : R[X]`, defined
as the resultant in `Y` at degree bounds `(f.natDegree, g.natDegree)` of `f(Y)` and `homogRev g` in
`R[X][Y]`. When `f` and `g` are monic and split, its roots are all pairwise products `a * b` of
roots of `f` and `g`. -/
def mulResultant (f g : R[X]) : R[X] :=
  resultant (f.map C) (homogRev g) f.natDegree g.natDegree

/-- Definitional resultant presentation of `Polynomial.mulResultant`. -/
theorem mulResultant_def (f g : R[X]) :
    f.mulResultant g = resultant (f.map C) (homogRev g) f.natDegree g.natDegree :=
  (rfl)

/-- The outer `Y`-degree of `homogRev g` is at most `g.natDegree`. -/
theorem natDegree_homogRev_le (g : R[X]) : (homogRev g).natDegree ≤ g.natDegree := by
  rw [homogRev_def]
  refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

private theorem natDegree_map_C_comp_C_X_sub_X_le (g : R[X]) :
    ((g.map C).comp (C X - X) : R[X][X]).natDegree ≤ g.natDegree := by
  have hdeg : (C X - X : R[X][X]).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ natDegree_X_le)
    rw [natDegree_C]
    exact Nat.zero_le 1
  calc
    ((g.map C).comp (C X - X) : R[X][X]).natDegree
      ≤ (g.map C).natDegree * (C X - X : R[X][X]).natDegree := natDegree_comp_le
    _ ≤ g.natDegree * 1 := Nat.mul_le_mul natDegree_map_le hdeg
    _ = g.natDegree := mul_one _

/-- Specializing `homogRev g` at `C a` in the outer variable recovers `g.scaleRoots a`. -/
@[simp]
theorem eval_C_homogRev (g : R[X]) (a : R) :
    eval (C a) (homogRev g) = g.scaleRoots a := by
  rw [homogRev_def, ← coe_evalRingHom, map_sum]
  ext k
  rw [finsetSum_coeff, coeff_scaleRoots]
  have hterm (j : ℕ) :
      ((evalRingHom (C a)) (C (C (g.coeff j) * X ^ j) * X ^ (g.natDegree - j))).coeff k =
        if k = j then g.coeff j * a ^ (g.natDegree - j) else 0 := by
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, ← C_pow]
    rw [mul_comm, ← mul_assoc, ← C_mul, mul_comm (a ^ _), coeff_C_mul_X_pow]
  simp_rw [hterm]
  by_cases hk : k ≤ g.natDegree
  · rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦
      False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))]
  · rw [Finset.sum_ite_eq, ite_eq_right_iff.mpr fun h ↦
      False.elim (hk (Nat.le_of_lt_succ (Finset.mem_range.mp h))),
      coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hk), zero_mul]

/-- `homogRev` commutes with any coefficient map `φ : R →+* S` preserving `g.natDegree`. -/
theorem map_homogRev_of_natDegree_eq (φ : R →+* S) {g : R[X]}
    (hg : (g.map φ).natDegree = g.natDegree) :
    (homogRev g).map (mapRingHom φ) = homogRev (g.map φ) := by
  rw [homogRev_def, homogRev_def, hg, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [coe_mapRingHom]

/-- For monic `g`, `homogRev g` commutes with every ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem map_homogRev {g : R[X]} (hg : g.Monic) (φ : R →+* S) :
    (homogRev g).map (mapRingHom φ) = homogRev (g.map φ) := by
  nontriviality S
  exact map_homogRev_of_natDegree_eq φ (hg.natDegree_map φ)

/-- For monic `f` and `g`, `addResultant` commutes with every ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem map_addResultant {f g : R[X]} (hf : f.Monic) (hg : g.Monic) (φ : R →+* S) :
    (f.addResultant g).map φ = (f.map φ).addResultant (g.map φ) := by
  nontriviality S
  have hC : (mapRingHom φ).comp C = C.comp φ := RingHom.ext fun a ↦ by simp
  have hfmap : (f.map C).map (mapRingHom φ) = (f.map φ).map C := by
    rw [Polynomial.map_map, hC, ← Polynomial.map_map]
  have hgmap : (((g.map C).comp (C X - X) : R[X][X]).map (mapRingHom φ)) =
      ((g.map φ).map C).comp (C X - X) := by
    rw [Polynomial.map_comp, Polynomial.map_map, hC, ← Polynomial.map_map, Polynomial.map_sub,
      Polynomial.map_C, Polynomial.map_X, coe_mapRingHom, Polynomial.map_X]
  rw [addResultant_def, addResultant_def, hf.natDegree_map φ, hg.natDegree_map φ,
    ← coe_mapRingHom φ, ← resultant_map_map, hfmap, hgmap]
  rfl

/-- For monic `f` and `g`, `mulResultant` commutes with every ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem map_mulResultant {f g : R[X]} (hf : f.Monic) (hg : g.Monic) (φ : R →+* S) :
    (f.mulResultant g).map φ = (f.map φ).mulResultant (g.map φ) := by
  nontriviality S
  have hC : (mapRingHom φ).comp C = C.comp φ := RingHom.ext fun a ↦ by simp
  have hfmap : (f.map C).map (mapRingHom φ) = (f.map φ).map C := by
    rw [Polynomial.map_map, hC, ← Polynomial.map_map]
  rw [mulResultant_def, mulResultant_def, hf.natDegree_map φ, hg.natDegree_map φ,
    ← coe_mapRingHom φ, ← resultant_map_map, hfmap, map_homogRev hg φ]
  rfl

end BinaryResultantDefs

/-! ### Split Root-Product Formulas, Monicity, and Exact Degree -/

section SplitAndUniversalProperties

variable {R : Type*} [CommRing R]

private theorem eval_C_map_C_comp_C_X_sub_X (g : R[X]) (a : R) :
    eval (C a) ((g.map C).comp (C X - X) : R[X][X]) = g.comp (X - C a) := by
  rw [eval_comp, eval_sub, eval_C, eval_X, comp_eq_aeval]
  simp [aeval_def, eval_map]

private theorem multiset_prod_comp_X_sub_C (s : Multiset R) (a : R) :
    ((s.map fun b ↦ X - C b).prod).comp (X - C a) =
      (s.map fun b ↦ X - C (a + b)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comp, ih, Multiset.map_cons, Multiset.prod_cons]
    congr 1
    simp only [sub_comp, X_comp, C_comp, sub_sub, ← C_add, add_comm a b]

private theorem multiset_prod_scaleRoots [NoZeroDivisors R] (s : Multiset R) (a : R) :
    ((s.map fun b ↦ X - C b).prod).scaleRoots a =
      (s.map fun b ↦ X - C (a * b)).prod := by
  nontriviality R
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_scaleRoots_of_noZeroDivisors,
      X_sub_C_scaleRoots, mul_comm b a, ih, Multiset.map_cons, Multiset.prod_cons]

/-- Over an integral domain `R` in which monic polynomials `f` and `g` both split,
`f.addResultant g` factors as `∏_{a ∈ f.roots} ∏_{b ∈ g.roots} (X - C (a + b))`. -/
theorem addResultant_eq_prod_roots [IsDomain R] {f g : R[X]} (hf : f.Monic) (hg : g.Monic)
    (hfs : f.Splits) (hgs : g.Splits) :
    f.addResultant g =
      (f.roots.map fun a ↦ (g.roots.map fun b ↦ X - C (a + b)).prod).prod := by
  have hdegf : (f.map C : R[X][X]).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective C_injective f
  have hgprod : g = (g.roots.map fun b ↦ X - C b).prod := hgs.eq_prod_roots_of_monic hg
  rw [addResultant_def, ← hdegf,
    resultant_eq_prod_eval _ _ _ (natDegree_map_C_comp_C_X_sub_X_le g) (hfs.map C),
    leadingCoeff_map_of_injective C_injective, hf.leadingCoeff, C_1, one_pow, one_mul,
    hfs.roots_map_of_injective C_injective, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a _ ↦ ?_
  rw [Function.comp_apply, eval_C_map_C_comp_C_X_sub_X]
  conv_lhs => rw [hgprod]
  exact multiset_prod_comp_X_sub_C g.roots a

/-- Over an integral domain `R` in which monic polynomials `f` and `g` both split,
`f.mulResultant g` factors as `∏_{a ∈ f.roots} ∏_{b ∈ g.roots} (X - C (a * b))`. -/
theorem mulResultant_eq_prod_roots [IsDomain R] {f g : R[X]} (hf : f.Monic) (hg : g.Monic)
    (hfs : f.Splits) (hgs : g.Splits) :
    f.mulResultant g =
      (f.roots.map fun a ↦ (g.roots.map fun b ↦ X - C (a * b)).prod).prod := by
  have hdegf : (f.map C : R[X][X]).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective C_injective f
  have hgprod : g = (g.roots.map fun b ↦ X - C b).prod := hgs.eq_prod_roots_of_monic hg
  rw [mulResultant_def, ← hdegf,
    resultant_eq_prod_eval _ _ _ (natDegree_homogRev_le g) (hfs.map C),
    leadingCoeff_map_of_injective C_injective, hf.leadingCoeff, C_1, one_pow, one_mul,
    hfs.roots_map_of_injective C_injective, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a _ ↦ ?_
  rw [Function.comp_apply, eval_C_homogRev]
  conv_lhs => rw [hgprod]
  exact multiset_prod_scaleRoots g.roots a

private theorem monic_and_natDegree_prod_prod {S : Type*} [CommRing S] [Nontrivial S]
    (s t : Multiset S) (op : S → S → S) :
    ((s.map fun a ↦ (t.map fun b ↦ X - C (op a b)).prod).prod).Monic ∧
      ((s.map fun a ↦ (t.map fun b ↦ X - C (op a b)).prod).prod).natDegree =
        s.card * t.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨hms, hds⟩ := ih
    have hmt : ((t.map fun b ↦ X - C (op a b)).prod).Monic :=
      monic_multiset_prod_of_monic _ _ fun b _ ↦ monic_X_sub_C _
    have hdt : ((t.map fun b ↦ X - C (op a b)).prod).natDegree = t.card := by
      simpa [Multiset.map_map] using natDegree_multiset_prod_X_sub_C_eq_card (t.map (op a))
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_mul, one_mul, add_comm]
    exact ⟨hmt.mul hms, by rw [hmt.natDegree_mul hms, hdt, hds]⟩

private theorem monic_and_natDegree_binary_aux.{u} {R₀ : Type u} [CommRing R₀]
    (B : ∀ {S : Type u} [CommRing S], S[X] → S[X] → S[X])
    (hmap : ∀ {S T : Type u} [CommRing S] [CommRing T] {f g : S[X]},
      f.Monic → g.Monic → ∀ (φ : S →+* T), (B f g).map φ = B (f.map φ) (g.map φ))
    (op : ∀ {S : Type u} [CommRing S], S → S → S)
    (hsplit : ∀ {K : Type u} [Field K] {f g : K[X]},
      f.Monic → g.Monic → f.Splits → g.Splits →
        B f g = (f.roots.map fun a ↦ (g.roots.map fun b ↦ X - C (op a b)).prod).prod)
    {f g : R₀[X]} (hf : f.Monic) (hg : g.Monic) :
    (B f g).Monic ∧ (B f g).natDegree = f.natDegree * g.natDegree := by
  induction f using induction_of_Splits_of_injective_of_surjective with
  | Splits K f hfs =>
    let E := g.SplittingField
    let ι := algebraMap K E
    have hι : Function.Injective ι := ι.injective
    have hgs : (g.map ι).Splits := SplittingField.splits g
    have hfs' : (f.map ι).Splits := hfs.map ι
    have hprod := hsplit (hf.map ι) (hg.map ι) hfs' hgs
    obtain ⟨hm, hd⟩ := monic_and_natDegree_prod_prod (f.map ι).roots (g.map ι).roots op
    rw [← hprod, ← hmap hf hg ι] at hm hd
    rw [natDegree_map_eq_of_injective hι, hfs'.natDegree_eq_card_roots.symm,
      hgs.natDegree_eq_card_roots.symm, hf.natDegree_map, hg.natDegree_map] at hd
    exact ⟨monic_of_injective hι hm, hd⟩
  | injective R₁ S₁ φ hφ f IH =>
    obtain ⟨hm, hd⟩ := IH (hf.map φ) (hg.map φ)
    rw [← hmap hf hg φ] at hm hd
    rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ,
      natDegree_map_eq_of_injective hφ] at hd
    exact ⟨monic_of_injective hφ hm, hd⟩
  | surjective R₁ S₁ φ hφ f IH =>
    obtain ⟨f', rfl, -, hf'⟩ :=
      lifts_and_natDegree_eq_and_monic ((mem_lifts f).2 (map_surjective φ hφ f)) hf
    obtain ⟨g', rfl, -, hg'⟩ :=
      lifts_and_natDegree_eq_and_monic ((mem_lifts g).2 (map_surjective φ hφ g)) hg
    obtain ⟨hm, hd⟩ := IH f' hf' hg'
    rw [← hmap hf' hg' φ]
    rcases subsingleton_or_nontrivial S₁ with hS₁ | hS₁
    · exact ⟨monic_of_subsingleton _, by simp [natDegree_of_subsingleton]⟩
    · exact ⟨hm.map φ, by rw [hm.natDegree_map, hf'.natDegree_map, hg'.natDegree_map, hd]⟩

/-- For monic polynomials `f, g : R[X]` over any commutative ring `R`, `f.addResultant g` is
monic. -/
theorem Monic.addResultant {f g : R[X]} (hf : f.Monic) (hg : g.Monic) :
    (f.addResultant g).Monic :=
  (monic_and_natDegree_binary_aux (fun p q ↦ p.addResultant q)
    (fun hp hq φ ↦ map_addResultant hp hq φ) (· + ·)
    (fun hp hq hps hqs ↦ addResultant_eq_prod_roots hp hq hps hqs) hf hg).1

/-- For monic polynomials `f, g : R[X]` over any commutative ring `R`, `f.addResultant g` has
degree `f.natDegree * g.natDegree`. -/
@[simp]
theorem Monic.natDegree_addResultant {f g : R[X]} (hf : f.Monic) (hg : g.Monic) :
    (f.addResultant g).natDegree = f.natDegree * g.natDegree :=
  (monic_and_natDegree_binary_aux (fun p q ↦ p.addResultant q)
    (fun hp hq φ ↦ map_addResultant hp hq φ) (· + ·)
    (fun hp hq hps hqs ↦ addResultant_eq_prod_roots hp hq hps hqs) hf hg).2

/-- For monic polynomials `f, g : R[X]` over any commutative ring `R`, `f.mulResultant g` is
monic. -/
theorem Monic.mulResultant {f g : R[X]} (hf : f.Monic) (hg : g.Monic) :
    (f.mulResultant g).Monic :=
  (monic_and_natDegree_binary_aux (fun p q ↦ p.mulResultant q)
    (fun hp hq φ ↦ map_mulResultant hp hq φ) (· * ·)
    (fun hp hq hps hqs ↦ mulResultant_eq_prod_roots hp hq hps hqs) hf hg).1

/-- For monic polynomials `f, g : R[X]` over any commutative ring `R`, `f.mulResultant g` has
degree `f.natDegree * g.natDegree`. -/
@[simp]
theorem Monic.natDegree_mulResultant {f g : R[X]} (hf : f.Monic) (hg : g.Monic) :
    (f.mulResultant g).natDegree = f.natDegree * g.natDegree :=
  (monic_and_natDegree_binary_aux (fun p q ↦ p.mulResultant q)
    (fun hp hq φ ↦ map_mulResultant hp hq φ) (· * ·)
    (fun hp hq hps hqs ↦ mulResultant_eq_prod_roots hp hq hps hqs) hf hg).2

end SplitAndUniversalProperties

/-! ### Universal Annihilation over Commutative Algebras -/

section UniversalAnnihilation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Universal additive resultant annihilation.** Over any commutative ring `R` and commutative
`R`-algebra `A`, if `f : R[X]` is monic, `aeval x f = 0`, and `aeval y g = 0`, then
`aeval (x + y) (f.addResultant g) = 0`. -/
theorem aeval_add_addResultant_eq_zero {f : R[X]} (hf : f.Monic) {g : R[X]}
    {x y : A} (hx : aeval x f = 0) (hy : aeval y g = 0) :
    aeval (x + y) (f.addResultant g) = 0 := by
  by_cases h0 : f.natDegree = 0 ∧ g.natDegree = 0
  · obtain rfl : f = 1 := eq_one_of_monic_natDegree_zero hf h0.1
    have h1 : (1 : A) = 0 := by simpa using hx
    have : Subsingleton A := subsingleton_of_zero_eq_one h1.symm
    exact Subsingleton.elim _ _
  · have hne : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0 := by omega
    let φ : R[X] →+* A := (aeval (x + y)).toRingHom
    have hφC : φ.comp C = algebraMap R A := RingHom.ext fun r ↦ by simp [φ]
    set P : A[X] := f.map (algebraMap R A)
    set Q : A[X] := (g.map (algebraMap R A)).comp (C (x + y) - X)
    have hmapP : (f.map C).map φ = P := by simp [P, Polynomial.map_map, hφC]
    have hmapQ : (((g.map C).comp (C X - X) : R[X][X]).map φ) = Q := by
      rw [Polynomial.map_comp, Polynomial.map_map, hφC, Polynomial.map_sub, Polynomial.map_C,
        Polynomial.map_X]
      simp [Q, φ]
    have hres : aeval (x + y) (f.addResultant g) = resultant P Q f.natDegree g.natDegree := by
      rw [addResultant_def]
      change φ (resultant (f.map C) ((g.map C).comp (C X - X)) f.natDegree g.natDegree) = _
      rw [← resultant_map_map, hmapP, hmapQ]
    have hdegP : P.natDegree ≤ f.natDegree := natDegree_map_le
    have hdegQ : Q.natDegree ≤ g.natDegree := by
      have hlin : (C (x + y) - X : A[X]).natDegree ≤ 1 := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ natDegree_X_le)
        rw [natDegree_C]
        exact Nat.zero_le 1
      calc
        Q.natDegree ≤ (g.map (algebraMap R A)).natDegree * (C (x + y) - X : A[X]).natDegree :=
          natDegree_comp_le
        _ ≤ g.natDegree * 1 := Nat.mul_le_mul natDegree_map_le hlin
        _ = g.natDegree := mul_one _
    obtain ⟨U, V, -, -, hUV⟩ := exists_mul_add_mul_eq_C_resultant P Q hdegP hdegQ hne
    have hev := congrArg (eval x) hUV
    have hPx : eval x P = 0 := by simpa [P, eval_map_algebraMap] using hx
    have hQx : eval x Q = 0 := by
      simp only [Q, eval_comp, eval_sub, eval_C, eval_X, add_sub_cancel_left]
      simpa [eval_map_algebraMap] using hy
    simp only [eval_add, eval_mul, hPx, hQx, zero_mul, add_zero, eval_C] at hev
    rw [hres, ← hev]

/-- **Universal multiplicative resultant annihilation.** Over any commutative ring `R` and
commutative `R`-algebra `A`, if `f : R[X]` is monic, `aeval x f = 0`, and `aeval y g = 0`, then
`aeval (x * y) (f.mulResultant g) = 0`. -/
theorem aeval_mul_mulResultant_eq_zero {f : R[X]} (hf : f.Monic) {g : R[X]}
    {x y : A} (hx : aeval x f = 0) (hy : aeval y g = 0) :
    aeval (x * y) (f.mulResultant g) = 0 := by
  by_cases h0 : f.natDegree = 0 ∧ g.natDegree = 0
  · obtain rfl : f = 1 := eq_one_of_monic_natDegree_zero hf h0.1
    have h1 : (1 : A) = 0 := by simpa using hx
    have : Subsingleton A := subsingleton_of_zero_eq_one h1.symm
    exact Subsingleton.elim _ _
  · have hne : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0 := by omega
    let φ : R[X] →+* A := (aeval (x * y)).toRingHom
    have hφC : φ.comp C = algebraMap R A := RingHom.ext fun r ↦ by simp [φ]
    set P : A[X] := f.map (algebraMap R A)
    set Q : A[X] := (homogRev g).map φ
    have hmapP : (f.map C).map φ = P := by simp [P, Polynomial.map_map, hφC]
    have hres : aeval (x * y) (f.mulResultant g) = resultant P Q f.natDegree g.natDegree := by
      rw [mulResultant_def]
      change φ (resultant (f.map C) (homogRev g) f.natDegree g.natDegree) = _
      rw [← resultant_map_map, hmapP]
    have hdegP : P.natDegree ≤ f.natDegree := natDegree_map_le
    have hdegQ : Q.natDegree ≤ g.natDegree := natDegree_map_le.trans (natDegree_homogRev_le g)
    obtain ⟨U, V, -, -, hUV⟩ := exists_mul_add_mul_eq_C_resultant P Q hdegP hdegQ hne
    have hev := congrArg (eval x) hUV
    have hPx : eval x P = 0 := by simpa [P, eval_map_algebraMap] using hx
    have hQx : eval x Q = 0 := by
      rw [show Q = (homogRev g).map φ from rfl, homogRev_def, Polynomial.map_sum, eval_finsetSum]
      have hφ_apply : ∀ p : R[X], φ p = aeval (x * y) p := fun _ ↦ rfl
      have hterm : ∀ j ∈ Finset.range (g.natDegree + 1),
          eval x ((C (C (g.coeff j) * X ^ j) * X ^ (g.natDegree - j)).map φ) =
            x ^ g.natDegree * (algebraMap R A (g.coeff j) * y ^ j) := by
        intro j hj
        have hle : j ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          eval_mul, eval_C, eval_pow, eval_X, hφ_apply, map_mul, aeval_C, map_pow, aeval_X]
        rw [mul_pow]
        calc
          (algebraMap R A (g.coeff j) * (x ^ j * y ^ j)) * x ^ (g.natDegree - j)
            = algebraMap R A (g.coeff j) * (x ^ j * x ^ (g.natDegree - j)) * y ^ j := by ring
          _ = x ^ g.natDegree * (algebraMap R A (g.coeff j) * y ^ j) := by
            rw [← pow_add, Nat.add_sub_of_le hle]
            ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum : ∑ j ∈ Finset.range (g.natDegree + 1), algebraMap R A (g.coeff j) * y ^ j =
          aeval y g := by
        rw [aeval_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def]
      rw [hsum, hy, mul_zero]
    simp only [eval_add, eval_mul, hPx, hQx, zero_mul, add_zero, eval_C] at hev
    rw [hres, ← hev]

end UniversalAnnihilation

end Polynomial

/-! ### Minimal Polynomials of Sums and Products in Commutative Algebras and Field Extensions -/

namespace minpoly

section CommAlgebraDivisibility

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Over a field `K`, for any integral element `x` and arbitrary `y` in a commutative `K`-algebra
`A`, `minpoly K (x + y)` divides `(minpoly K x).addResultant (minpoly K y)` (when `y` is not
integral, `minpoly K y = 0` and `(minpoly K x).addResultant 0 = 0`, which is divisible by every
polynomial). -/
theorem add_dvd_addResultant {x : A} (hx : IsIntegral K x) (y : A) :
    minpoly K (x + y) ∣ (minpoly K x).addResultant (minpoly K y) :=
  minpoly.dvd K (x + y)
    (Polynomial.aeval_add_addResultant_eq_zero (minpoly.monic hx) (minpoly.aeval K x)
      (minpoly.aeval K y))

/-- Over a field `K`, for any integral element `x` and arbitrary `y` in a commutative `K`-algebra
`A`, `minpoly K (x * y)` divides `(minpoly K x).mulResultant (minpoly K y)`. -/
theorem mul_dvd_mulResultant {x : A} (hx : IsIntegral K x) (y : A) :
    minpoly K (x * y) ∣ (minpoly K x).mulResultant (minpoly K y) :=
  minpoly.dvd K (x * y)
    (Polynomial.aeval_mul_mulResultant_eq_zero (minpoly.monic hx) (minpoly.aeval K x)
      (minpoly.aeval K y))

end CommAlgebraDivisibility

section FieldExtensionBinaryCriteria

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- In a field extension `L / K`, for integral elements `α, β : L`, `minpoly K (α + β)` equals
`(minpoly K α).addResultant (minpoly K β)` if and only if
`Module.finrank K K⟮α + β⟯ = (minpoly K α).natDegree * (minpoly K β).natDegree`. -/
theorem eq_addResultant_iff_finrank_eq {α β : L} (hα : IsIntegral K α) (hβ : IsIntegral K β) :
    minpoly K (α + β) = (minpoly K α).addResultant (minpoly K β) ↔
      Module.finrank K K⟮α + β⟯ = (minpoly K α).natDegree * (minpoly K β).natDegree := by
  have hαβ : IsIntegral K (α + β) := hα.add hβ
  have hm1 : (minpoly K (α + β)).Monic := minpoly.monic hαβ
  have hm2 : ((minpoly K α).addResultant (minpoly K β)).Monic :=
    (minpoly.monic hα).addResultant (minpoly.monic hβ)
  have hdvd := add_dvd_addResultant hα β
  have hdeg2 := (minpoly.monic hα).natDegree_addResultant (minpoly.monic hβ)
  rw [adjoin.finrank hαβ]
  refine ⟨fun h ↦ by rw [h, hdeg2], fun hdeg ↦ ?_⟩
  exact (eq_of_monic_of_dvd_of_natDegree_le hm1 hm2 hdvd (by omega)).symm

/-- **Exact additive resultant minimal-polynomial criterion.** For algebraic elements `α, β : L`
over `K`, the following three conditions are equivalent:
1. `minpoly K (α + β) = (minpoly K α).addResultant (minpoly K β)`;
2. `Module.finrank K K⟮α + β⟯ = (minpoly K α).natDegree * (minpoly K β).natDegree`;
3. `Module.finrank K ↥(K⟮α⟯ ⊔ K⟮β⟯) = Module.finrank K K⟮α⟯ * Module.finrank K K⟮β⟯` and
   `K⟮α + β⟯ = K⟮α⟯ ⊔ K⟮β⟯`. -/
theorem eq_addResultant_tfae {α β : L} (hα : IsIntegral K α) (hβ : IsIntegral K β) :
    List.TFAE
      [minpoly K (α + β) = (minpoly K α).addResultant (minpoly K β),
       Module.finrank K K⟮α + β⟯ = (minpoly K α).natDegree * (minpoly K β).natDegree,
       Module.finrank K ↥(K⟮α⟯ ⊔ K⟮β⟯ : IntermediateField K L) =
         Module.finrank K K⟮α⟯ * Module.finrank K K⟮β⟯ ∧ K⟮α + β⟯ = K⟮α⟯ ⊔ K⟮β⟯] := by
  have hfdα : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hα
  have hfdβ : FiniteDimensional K K⟮β⟯ := adjoin.finiteDimensional hβ
  have hfd_sup : FiniteDimensional K ↥(K⟮α⟯ ⊔ K⟮β⟯ : IntermediateField K L) :=
    IntermediateField.finiteDimensional_sup K⟮α⟯ K⟮β⟯
  have hle : K⟮α + β⟯ ≤ K⟮α⟯ ⊔ K⟮β⟯ :=
    adjoin_simple_le_iff.mpr
      (add_mem ((le_sup_left : K⟮α⟯ ≤ _) (mem_adjoin_simple_self K α))
        ((le_sup_right : K⟮β⟯ ≤ _) (mem_adjoin_simple_self K β)))
  have h1 : Module.finrank K K⟮α + β⟯ ≤
      Module.finrank K ↥(K⟮α⟯ ⊔ K⟮β⟯ : IntermediateField K L) :=
    IntermediateField.finrank_le_of_le_right hle
  have h2 : Module.finrank K ↥(K⟮α⟯ ⊔ K⟮β⟯ : IntermediateField K L) ≤
      Module.finrank K K⟮α⟯ * Module.finrank K K⟮β⟯ :=
    IntermediateField.finrank_sup_le K⟮α⟯ K⟮β⟯
  tfae_have 1 ↔ 2 := eq_addResultant_iff_finrank_eq hα hβ
  tfae_have 2 ↔ 3 := by
    rw [← adjoin.finrank hα, ← adjoin.finrank hβ]
    refine ⟨fun h ↦ ?_, fun ⟨hsup, heq⟩ ↦ by rw [heq, hsup]⟩
    refine ⟨by omega, eq_of_le_of_finrank_eq hle (by omega)⟩
  tfae_finish

/-- In a field extension `L / K`, for integral elements `α, β : L`, `minpoly K (α * β)` equals
`(minpoly K α).mulResultant (minpoly K β)` if and only if
`Module.finrank K K⟮α * β⟯ = (minpoly K α).natDegree * (minpoly K β).natDegree`. -/
theorem eq_mulResultant_iff_finrank_eq {α β : L} (hα : IsIntegral K α) (hβ : IsIntegral K β) :
    minpoly K (α * β) = (minpoly K α).mulResultant (minpoly K β) ↔
      Module.finrank K K⟮α * β⟯ = (minpoly K α).natDegree * (minpoly K β).natDegree := by
  have hαβ : IsIntegral K (α * β) := hα.mul hβ
  have hm1 : (minpoly K (α * β)).Monic := minpoly.monic hαβ
  have hm2 : ((minpoly K α).mulResultant (minpoly K β)).Monic :=
    (minpoly.monic hα).mulResultant (minpoly.monic hβ)
  have hdvd := mul_dvd_mulResultant hα β
  have hdeg2 := (minpoly.monic hα).natDegree_mulResultant (minpoly.monic hβ)
  rw [adjoin.finrank hαβ]
  refine ⟨fun h ↦ by rw [h, hdeg2], fun hdeg ↦ ?_⟩
  exact (eq_of_monic_of_dvd_of_natDegree_le hm1 hm2 hdvd (by omega)).symm

/-- **Exact multiplicative resultant minimal-polynomial criterion.** For algebraic elements
`α, β : L` over `K`, the following three conditions are equivalent:
1. `minpoly K (α * β) = (minpoly K α).mulResultant (minpoly K β)`;
2. `Module.finrank K K⟮α * β⟯ = (minpoly K α).natDegree * (minpoly K β).natDegree`;
3. `Module.finrank K ↥(K⟮α⟯ ⊔ K⟮β⟯) = Module.finrank K K⟮α⟯ * Module.finrank K K⟮β⟯` and
   `K⟮α * β⟯ = K⟮α⟯ ⊔ K⟮β⟯`. -/
theorem eq_mulResultant_tfae {α β : L} (hα : IsIntegral K α) (hβ : IsIntegral K β) :
    List.TFAE
      [minpoly K (α * β) = (minpoly K α).mulResultant (minpoly K β),
       Module.finrank K K⟮α * β⟯ = (minpoly K α).natDegree * (minpoly K β).natDegree,
       Module.finrank K ↥(K⟮α⟯ ⊔ K⟮β⟯ : IntermediateField K L) =
         Module.finrank K K⟮α⟯ * Module.finrank K K⟮β⟯ ∧ K⟮α * β⟯ = K⟮α⟯ ⊔ K⟮β⟯] := by
  have hfdα : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hα
  have hfdβ : FiniteDimensional K K⟮β⟯ := adjoin.finiteDimensional hβ
  have hfd_sup : FiniteDimensional K ↥(K⟮α⟯ ⊔ K⟮β⟯ : IntermediateField K L) :=
    IntermediateField.finiteDimensional_sup K⟮α⟯ K⟮β⟯
  have hle : K⟮α * β⟯ ≤ K⟮α⟯ ⊔ K⟮β⟯ :=
    adjoin_simple_le_iff.mpr
      (mul_mem ((le_sup_left : K⟮α⟯ ≤ _) (mem_adjoin_simple_self K α))
        ((le_sup_right : K⟮β⟯ ≤ _) (mem_adjoin_simple_self K β)))
  have h1 : Module.finrank K K⟮α * β⟯ ≤
      Module.finrank K ↥(K⟮α⟯ ⊔ K⟮β⟯ : IntermediateField K L) :=
    IntermediateField.finrank_le_of_le_right hle
  have h2 : Module.finrank K ↥(K⟮α⟯ ⊔ K⟮β⟯ : IntermediateField K L) ≤
      Module.finrank K K⟮α⟯ * Module.finrank K K⟮β⟯ :=
    IntermediateField.finrank_sup_le K⟮α⟯ K⟮β⟯
  tfae_have 1 ↔ 2 := eq_mulResultant_iff_finrank_eq hα hβ
  tfae_have 2 ↔ 3 := by
    rw [← adjoin.finrank hα, ← adjoin.finrank hβ]
    refine ⟨fun h ↦ ?_, fun ⟨hsup, heq⟩ ↦ by rw [heq, hsup]⟩
    refine ⟨by omega, eq_of_le_of_finrank_eq hle (by omega)⟩
  tfae_finish

end FieldExtensionBinaryCriteria

end minpoly

/-! ### Concrete Rational and Real Biquadratic Witnesses -/

namespace Polynomial

section Witnesses

private theorem roots_X_sq_sub_real {c : ℝ} (hc : 0 < c) :
    (X ^ 2 - C c : ℝ[X]).Splits ∧
      (X ^ 2 - C c : ℝ[X]).roots = {Real.sqrt c, -Real.sqrt c} := by
  have hsq : C (Real.sqrt c) ^ 2 = C c := by rw [← C_pow, Real.sq_sqrt hc.le]
  have hfac : (X ^ 2 - C c : ℝ[X]) =
      (({Real.sqrt c, -Real.sqrt c} : Multiset ℝ).map fun r ↦ X - C r).prod := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, map_neg, sub_neg_eq_add]
    calc
      X ^ 2 - C c = X ^ 2 - C (Real.sqrt c) ^ 2 := by rw [hsq]
      _ = (X - C (Real.sqrt c)) * (X + C (Real.sqrt c)) := by ring
  refine ⟨?_, ?_⟩
  · rw [hfac]
    refine Splits.multisetProd fun p hp ↦ ?_
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hp
    exact Splits.X_sub_C r
  · rw [hfac, roots_multiset_prod_X_sub_C]

/-- Over `ℚ`, the additive resultant elimination polynomial of `X ^ 2 - 2` and `X ^ 2 - 3` equals
`X ^ 4 - 10 * X ^ 2 + 1`. -/
theorem addResultant_X_sq_sub_two_X_sq_sub_three :
    (X ^ 2 - 2 : ℚ[X]).addResultant (X ^ 2 - 3) = X ^ 4 - 10 * X ^ 2 + 1 := by
  have h2m : (X ^ 2 - 2 : ℚ[X]).Monic := by
    rw [← C_ofNat 2]; exact monic_X_pow_sub_C 2 (by norm_num)
  have h3m : (X ^ 2 - 3 : ℚ[X]).Monic := by
    rw [← C_ofNat 3]; exact monic_X_pow_sub_C 3 (by norm_num)
  apply Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  rw [map_addResultant h2m h3m]
  have hmap2 : (X ^ 2 - 2 : ℚ[X]).map (algebraMap ℚ ℝ) = X ^ 2 - C (2 : ℝ) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, C_ofNat]
  have hmap3 : (X ^ 2 - 3 : ℚ[X]).map (algebraMap ℚ ℝ) = X ^ 2 - C (3 : ℝ) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, C_ofNat]
  obtain ⟨hs2, hr2⟩ := roots_X_sq_sub_real (c := 2) (by norm_num)
  obtain ⟨hs3, hr3⟩ := roots_X_sq_sub_real (c := 3) (by norm_num)
  have h2mR : (X ^ 2 - C (2 : ℝ)).Monic := monic_X_pow_sub_C 2 (by norm_num)
  have h3mR : (X ^ 2 - C (3 : ℝ)).Monic := monic_X_pow_sub_C 3 (by norm_num)
  rw [hmap2, hmap3, addResultant_eq_prod_roots h2mR h3mR hs2 hs3, hr2, hr3]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_ofNat, map_add, map_neg]
  have hsq2 : C (Real.sqrt 2) ^ 2 = (2 : ℝ[X]) := by
    rw [← C_pow, Real.sq_sqrt (by norm_num), C_ofNat]
  have hsq3 : C (Real.sqrt 3) ^ 2 = (3 : ℝ[X]) := by
    rw [← C_pow, Real.sq_sqrt (by norm_num), C_ofNat]
  calc
    (X - (C (Real.sqrt 2) + C (Real.sqrt 3))) * (X - (C (Real.sqrt 2) + -C (Real.sqrt 3))) *
        ((X - (-C (Real.sqrt 2) + C (Real.sqrt 3))) *
          (X - (-C (Real.sqrt 2) + -C (Real.sqrt 3))))
      = ((X - C (Real.sqrt 2)) ^ 2 - C (Real.sqrt 3) ^ 2) *
          ((X + C (Real.sqrt 2)) ^ 2 - C (Real.sqrt 3) ^ 2) := by ring
    _ = ((X - C (Real.sqrt 2)) ^ 2 - 3) * ((X + C (Real.sqrt 2)) ^ 2 - 3) := by rw [hsq3]
    _ = (X ^ 2 - 3) ^ 2 - (2 * X ^ 2 + 6) * C (Real.sqrt 2) ^ 2 +
          (C (Real.sqrt 2) ^ 2) ^ 2 := by ring
    _ = X ^ 4 - 10 * X ^ 2 + 1 := by rw [hsq2]; ring

/-- Over `ℚ`, the multiplicative resultant elimination polynomial of `X ^ 2 - 2` and `X ^ 2 - 3`
equals `(X ^ 2 - 6) ^ 2`. -/
theorem mulResultant_X_sq_sub_two_X_sq_sub_three :
    (X ^ 2 - 2 : ℚ[X]).mulResultant (X ^ 2 - 3) = (X ^ 2 - 6) ^ 2 := by
  have h2m : (X ^ 2 - 2 : ℚ[X]).Monic := by
    rw [← C_ofNat 2]; exact monic_X_pow_sub_C 2 (by norm_num)
  have h3m : (X ^ 2 - 3 : ℚ[X]).Monic := by
    rw [← C_ofNat 3]; exact monic_X_pow_sub_C 3 (by norm_num)
  apply Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  rw [map_mulResultant h2m h3m]
  have hmap2 : (X ^ 2 - 2 : ℚ[X]).map (algebraMap ℚ ℝ) = X ^ 2 - C (2 : ℝ) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, C_ofNat]
  have hmap3 : (X ^ 2 - 3 : ℚ[X]).map (algebraMap ℚ ℝ) = X ^ 2 - C (3 : ℝ) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, C_ofNat]
  obtain ⟨hs2, hr2⟩ := roots_X_sq_sub_real (c := 2) (by norm_num)
  obtain ⟨hs3, hr3⟩ := roots_X_sq_sub_real (c := 3) (by norm_num)
  have h2mR : (X ^ 2 - C (2 : ℝ)).Monic := monic_X_pow_sub_C 2 (by norm_num)
  have h3mR : (X ^ 2 - C (3 : ℝ)).Monic := monic_X_pow_sub_C 3 (by norm_num)
  rw [hmap2, hmap3, mulResultant_eq_prod_roots h2mR h3mR hs2 hs3, hr2, hr3]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat, mul_neg, neg_mul, neg_neg, map_neg]
  have hsq : C (Real.sqrt 2 * Real.sqrt 3) ^ 2 = (6 : ℝ[X]) := by
    rw [← C_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      show (2 : ℝ) * 3 = 6 by norm_num, C_ofNat]
  calc
    (X - C (Real.sqrt 2 * Real.sqrt 3)) * (X - -C (Real.sqrt 2 * Real.sqrt 3)) *
        ((X - -C (Real.sqrt 2 * Real.sqrt 3)) * (X - C (Real.sqrt 2 * Real.sqrt 3)))
      = (X ^ 2 - C (Real.sqrt 2 * Real.sqrt 3) ^ 2) ^ 2 := by ring
    _ = (X ^ 2 - 6) ^ 2 := by rw [hsq]

private theorem minpoly_rat_sqrt_of_irrational {q : ℚ} (hq : 0 ≤ q)
    (hirr : Irrational (Real.sqrt q)) :
    IsIntegral ℚ (Real.sqrt q) ∧ minpoly ℚ (Real.sqrt q) = X ^ 2 - C q := by
  have hdeg : (X ^ 2 - C q).natDegree = 2 := natDegree_X_pow_sub_C (n := 2) (a := q)
  have hmon : (X ^ 2 - C q).Monic := monic_X_pow_sub_C q (by norm_num)
  have hirr_poly : Irreducible (X ^ 2 - C q) := by
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three]
    · apply Multiset.eq_zero_of_forall_notMem
      intro r hr
      have hroot : r ^ 2 - q = 0 := by simpa [IsRoot] using (mem_roots hmon.ne_zero).mp hr
      have hr2 : (r : ℝ) ^ 2 = (q : ℝ) := by exact_mod_cast sub_eq_zero.mp hroot
      have hrabs : ((|r| : ℚ) : ℝ) = Real.sqrt q := by
        rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hr2]
      exact hirr ⟨|r|, hrabs⟩
    · omega
    · omega
  have hqR : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq
  have haev : Polynomial.aeval (Real.sqrt q) (X ^ 2 - C q) = 0 := by simp [Real.sq_sqrt hqR]
  have hint : IsIntegral ℚ (Real.sqrt q) := ⟨X ^ 2 - C q, hmon, haev⟩
  exact ⟨hint, (minpoly.eq_of_irreducible_of_monic hirr_poly haev hmon).symm⟩

private theorem minpoly_rat_sqrt_two :
    IsIntegral ℚ (Real.sqrt 2) ∧ minpoly ℚ (Real.sqrt 2) = X ^ 2 - 2 := by
  obtain ⟨h1, h2⟩ := minpoly_rat_sqrt_of_irrational (q := 2) (by norm_num)
    (by simpa using irrational_sqrt_two)
  exact ⟨by simpa using h1, h2.trans (by rw [C_ofNat])⟩

private theorem minpoly_rat_sqrt_three :
    IsIntegral ℚ (Real.sqrt 3) ∧ minpoly ℚ (Real.sqrt 3) = X ^ 2 - 3 := by
  have h3irr : Irrational (Real.sqrt 3) := by simpa using Nat.prime_three.irrational_sqrt
  obtain ⟨h1, h2⟩ := minpoly_rat_sqrt_of_irrational (q := 3) (by norm_num)
    (by simpa using h3irr)
  exact ⟨by simpa using h1, h2.trans (by rw [C_ofNat])⟩

private theorem minpoly_rat_sqrt_six :
    IsIntegral ℚ (Real.sqrt 6) ∧ minpoly ℚ (Real.sqrt 6) = X ^ 2 - 6 := by
  have h6irr : Irrational (Real.sqrt 6) := by
    simpa using irrational_sqrt_natCast_iff.mpr (by norm_num : ¬ IsSquare (6 : ℕ))
  obtain ⟨h1, h2⟩ := minpoly_rat_sqrt_of_irrational (q := 6) (by norm_num)
    (by simpa using h6irr)
  exact ⟨by simpa using h1, h2.trans (by rw [C_ofNat])⟩

private theorem sqrt_three_notMem_adjoin_sqrt_two :
    Real.sqrt 3 ∉ ℚ⟮Real.sqrt 2⟯ := by
  have h2irr : Irrational (Real.sqrt 2) := irrational_sqrt_two
  have h3irr : Irrational (Real.sqrt 3) := by simpa using Nat.prime_three.irrational_sqrt
  have h6irr : Irrational (Real.sqrt 6) := by
    simpa using irrational_sqrt_natCast_iff.mpr (by norm_num : ¬ IsSquare (6 : ℕ))
  obtain ⟨h2int, h2min⟩ := minpoly_rat_sqrt_two
  let pb := adjoin.powerBasis h2int
  have hdim : pb.dim = 2 := by
    rw [adjoin.powerBasis_dim h2int, h2min, ← C_ofNat 2]
    exact natDegree_X_pow_sub_C (n := 2) (a := (2 : ℚ))
  intro hmem
  let y : ℚ⟮Real.sqrt 2⟯ := ⟨Real.sqrt 3, hmem⟩
  let a : ℚ := pb.basis.repr y ⟨0, by omega⟩
  let b : ℚ := pb.basis.repr y ⟨1, by omega⟩
  have hy : y = algebraMap ℚ _ a + algebraMap ℚ _ b * pb.gen := by
    have hsum := (pb.basis.sum_repr y).symm
    have huniv : (Finset.univ : Finset (Fin pb.dim)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
      omega
    rw [huniv, Finset.sum_pair (by simp [Fin.ext_iff]), pb.basis_eq_pow, pb.basis_eq_pow,
      pow_zero, pow_one, Algebra.smul_def, Algebra.smul_def, mul_one] at hsum
    exact hsum
  have haevL : Real.sqrt 3 = (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
    have h1 := congrArg (algebraMap ℚ⟮Real.sqrt 2⟯ ℝ) hy
    rw [map_add, map_mul, ← IsScalarTower.algebraMap_apply ℚ ℚ⟮Real.sqrt 2⟯ ℝ,
      ← IsScalarTower.algebraMap_apply ℚ ℚ⟮Real.sqrt 2⟯ ℝ, adjoin.powerBasis_gen h2int] at h1
    simpa only [y, IntermediateField.algebraMap_apply, AdjoinSimple.coe_gen, eq_ratCast] using h1
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hexp : (3 : ℝ) = ((a ^ 2 + 2 * b ^ 2 : ℚ) : ℝ) + ((2 * a * b : ℚ) : ℝ) * Real.sqrt 2 := by
    push_cast
    calc
      (3 : ℝ) = Real.sqrt 3 ^ 2 := h3sq.symm
      _ = ((a : ℝ) + (b : ℝ) * Real.sqrt 2) ^ 2 := by rw [haevL]
      _ = (a : ℝ) ^ 2 + 2 * (b : ℝ) ^ 2 + 2 * (a : ℝ) * (b : ℝ) * Real.sqrt 2 := by
        linear_combination (b : ℝ) ^ 2 * h2sq
  by_cases hab : 2 * a * b = 0
  · rcases mul_eq_zero.mp hab with h2a | hb
    · have ha0 : a = 0 := by linarith
      rw [ha0] at haevL
      have h6 : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      have h6rat : Real.sqrt 6 = ((2 * b : ℚ) : ℝ) := by
        rw [h6, haevL]
        push_cast
        linear_combination (b : ℝ) * h2sq
      exact h6irr ⟨2 * b, h6rat.symm⟩
    · rw [hb, Rat.cast_zero, zero_mul, add_zero] at haevL
      exact h3irr ⟨a, haevL.symm⟩
  · have h2rat : Real.sqrt 2 = (((3 - (a ^ 2 + 2 * b ^ 2)) / (2 * a * b) : ℚ) : ℝ) := by
      have habR : ((2 * a * b : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hab
      rw [Rat.cast_div]
      apply eq_div_of_mul_eq habR
      have hsub : (((3 - (a ^ 2 + 2 * b ^ 2) : ℚ)) : ℝ) =
          (3 : ℝ) - ((a ^ 2 + 2 * b ^ 2 : ℚ) : ℝ) := by push_cast; ring
      rw [hsub]
      linarith
    exact h2irr ⟨(3 - (a ^ 2 + 2 * b ^ 2)) / (2 * a * b), h2rat.symm⟩

/-- Concrete `[Nontrivial]` biquadratic witness for `addResultant` and `mulResultant` on
`α = Real.sqrt 2` and `β = Real.sqrt 3` over `ℚ` inside `ℝ`:
1. `minpoly ℚ (Real.sqrt 2 + Real.sqrt 3) = (X ^ 2 - 2).addResultant (X ^ 2 - 3) =
   X ^ 4 - 10 * X ^ 2 + 1`, which is irreducible over `ℚ` with `[ℚ⟮√2 + √3⟯ : ℚ] = 4`;
2. `(X ^ 2 - 2 : ℚ[X]).mulResultant (X ^ 2 - 3) = (X ^ 2 - 6) ^ 2`, which is reducible over `ℚ`
   and strictly larger in degree than `minpoly ℚ (Real.sqrt 2 * Real.sqrt 3) = X ^ 2 - 6`. -/
theorem binary_resultant_sqrt_two_sqrt_three_witness :
    Nontrivial ℚ ∧
      Nontrivial ℝ ∧
      minpoly ℚ (Real.sqrt 2 + Real.sqrt 3) = X ^ 4 - 10 * X ^ 2 + 1 ∧
      Irreducible ((X ^ 2 - 2 : ℚ[X]).addResultant (X ^ 2 - 3)) ∧
      minpoly ℚ (Real.sqrt 2 * Real.sqrt 3) = X ^ 2 - 6 ∧
      minpoly ℚ (Real.sqrt 2 * Real.sqrt 3) ≠
        (X ^ 2 - 2 : ℚ[X]).mulResultant (X ^ 2 - 3) ∧
      ¬ Irreducible ((X ^ 2 - 2 : ℚ[X]).mulResultant (X ^ 2 - 3)) := by
  obtain ⟨h2int, h2min⟩ := minpoly_rat_sqrt_two
  obtain ⟨h3int, h3min⟩ := minpoly_rat_sqrt_three
  have h6min : minpoly ℚ (Real.sqrt 6) = X ^ 2 - 6 := minpoly_rat_sqrt_six.2
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have heq : ℚ⟮Real.sqrt 2 + Real.sqrt 3⟯ = ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯ := by
    apply le_antisymm
    · exact adjoin_simple_le_iff.mpr
        (add_mem ((le_sup_left : ℚ⟮Real.sqrt 2⟯ ≤ _) (mem_adjoin_simple_self ℚ _))
          ((le_sup_right : ℚ⟮Real.sqrt 3⟯ ≤ _) (mem_adjoin_simple_self ℚ _)))
    · rw [sup_le_iff, adjoin_simple_le_iff, adjoin_simple_le_iff]
      set s := Real.sqrt 2 + Real.sqrt 3
      have hs : s ∈ ℚ⟮s⟯ := mem_adjoin_simple_self ℚ s
      have hsqrt2 : Real.sqrt 2 = (1 / 2 : ℝ) * (s ^ 3 - 9 * s) := by
        dsimp [s]
        linear_combination ((1 / 2 : ℝ) * Real.sqrt 2 + (3 / 2 : ℝ) * Real.sqrt 3) * h2sq.symm +
          ((3 / 2 : ℝ) * Real.sqrt 2 + (1 / 2 : ℝ) * Real.sqrt 3) * h3sq.symm
      have hsqrt2_mem : Real.sqrt 2 ∈ ℚ⟮s⟯ := by
        rw [hsqrt2]
        exact mul_mem (div_mem (one_mem _) (ofNat_mem _ 2))
          (sub_mem (pow_mem hs 3) (mul_mem (ofNat_mem _ 9) hs))
      refine ⟨hsqrt2_mem, ?_⟩
      have hsqrt3 : Real.sqrt 3 = s - Real.sqrt 2 := by dsimp [s]; ring
      rw [hsqrt3]
      exact sub_mem hs hsqrt2_mem
  have hfd2 : FiniteDimensional ℚ ℚ⟮Real.sqrt 2⟯ := adjoin.finiteDimensional h2int
  have hfd3 : FiniteDimensional ℚ ℚ⟮Real.sqrt 3⟯ := adjoin.finiteDimensional h3int
  have hfd_sup : FiniteDimensional ℚ ↥(ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯ : IntermediateField ℚ ℝ) :=
    IntermediateField.finiteDimensional_sup _ _
  have hfin2 : Module.finrank ℚ ℚ⟮Real.sqrt 2⟯ = 2 := by
    rw [adjoin.finrank h2int, h2min, ← C_ofNat 2]
    exact natDegree_X_pow_sub_C (n := 2) (a := (2 : ℚ))
  have hfin3 : Module.finrank ℚ ℚ⟮Real.sqrt 3⟯ = 2 := by
    rw [adjoin.finrank h3int, h3min, ← C_ofNat 3]
    exact natDegree_X_pow_sub_C (n := 2) (a := (3 : ℚ))
  have hle4 : Module.finrank ℚ ↥(ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯ : IntermediateField ℚ ℝ) ≤ 4 := by
    calc
      Module.finrank ℚ ↥(ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯ : IntermediateField ℚ ℝ)
        ≤ Module.finrank ℚ ℚ⟮Real.sqrt 2⟯ * Module.finrank ℚ ℚ⟮Real.sqrt 3⟯ :=
          IntermediateField.finrank_sup_le _ _
      _ = 4 := by rw [hfin2, hfin3]
  have hmul : Module.finrank ℚ ℚ⟮Real.sqrt 2⟯ *
      ℚ⟮Real.sqrt 2⟯.relfinrank (ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯) =
      Module.finrank ℚ ↥(ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯ : IntermediateField ℚ ℝ) := by
    rw [← relfinrank_bot_left ℚ⟮Real.sqrt 2⟯,
      ← relfinrank_bot_left (ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯)]
    exact relfinrank_mul_relfinrank bot_le le_sup_left
  rw [hfin2] at hmul
  have hne2 : Module.finrank ℚ ↥(ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯ : IntermediateField ℚ ℝ) ≠ 2 := by
    intro h2eq
    have hsub : ℚ⟮Real.sqrt 2⟯ = ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯ :=
      eq_of_le_of_finrank_eq le_sup_left (hfin2.trans h2eq.symm)
    have hmem : Real.sqrt 3 ∈ ℚ⟮Real.sqrt 2⟯ := by
      rw [hsub]
      exact (le_sup_right : ℚ⟮Real.sqrt 3⟯ ≤ _) (mem_adjoin_simple_self ℚ _)
    exact sqrt_three_notMem_adjoin_sqrt_two hmem
  have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯ : IntermediateField ℚ ℝ) :=
    Module.finrank_pos
  have hsup4 : Module.finrank ℚ ↥(ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯ : IntermediateField ℚ ℝ) = 4 := by
    omega
  have hcond3 :
      Module.finrank ℚ ↥(ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯ : IntermediateField ℚ ℝ) =
        Module.finrank ℚ ℚ⟮Real.sqrt 2⟯ * Module.finrank ℚ ℚ⟮Real.sqrt 3⟯ ∧
      ℚ⟮Real.sqrt 2 + Real.sqrt 3⟯ = ℚ⟮Real.sqrt 2⟯ ⊔ ℚ⟮Real.sqrt 3⟯ :=
    ⟨by rw [hsup4, hfin2, hfin3], heq⟩
  have hmin_add : minpoly ℚ (Real.sqrt 2 + Real.sqrt 3) =
      (minpoly ℚ (Real.sqrt 2)).addResultant (minpoly ℚ (Real.sqrt 3)) :=
    ((minpoly.eq_addResultant_tfae h2int h3int).out 3 1).mp hcond3
  rw [h2min, h3min, addResultant_X_sq_sub_two_X_sq_sub_three] at hmin_add
  have hirr_add : Irreducible ((X ^ 2 - 2 : ℚ[X]).addResultant (X ^ 2 - 3)) := by
    rw [addResultant_X_sq_sub_two_X_sq_sub_three, ← hmin_add]
    exact minpoly.irreducible (h2int.add h3int)
  have hprod6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hmin_mul : minpoly ℚ (Real.sqrt 2 * Real.sqrt 3) = X ^ 2 - 6 := by
    rw [hprod6, h6min]
  have hnot_irr_mul : ¬ Irreducible ((X ^ 2 - 2 : ℚ[X]).mulResultant (X ^ 2 - 3)) := by
    rw [mulResultant_X_sq_sub_two_X_sq_sub_three]
    exact not_irreducible_pow (by norm_num)
  have hne_mul : minpoly ℚ (Real.sqrt 2 * Real.sqrt 3) ≠
      (X ^ 2 - 2 : ℚ[X]).mulResultant (X ^ 2 - 3) := by
    intro heq_m
    exact hnot_irr_mul (heq_m ▸ minpoly.irreducible (h2int.mul h3int))
  exact ⟨inferInstance, inferInstance, hmin_add, hirr_add, hmin_mul, hne_mul, hnot_irr_mul⟩

end Witnesses

end Polynomial

end
