module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.PerverseSheaves.WeilConjectures.Counterexamples

import PaperLib.AlgebraicGeometry.PerverseSheaves.DworkRationalityProof
import PaperLib.AlgebraicGeometry.PerverseSheaves.GrothendieckLefschetz.EulerChar
import PaperLib.AlgebraicGeometry.PerverseSheaves.GrothendieckLefschetz.PoincareDualityPillar
import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Countable
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Deligne's Weil Conjectures, Frobenius Trace Formula, Base Cases, and Sharpness

This module proves Deligne's Weil Conjectures for smooth proper schemes over finite fields as a
`@[megatheorem_corollary]` (`AlgebraicGeometry.deligne_weil_theorem`) built directly on the
canonical Hasse–Weil zeta series `AlgebraicGeometry.Scheme.Hom.hasseWeilZeta` from
`PaperLib.NumberTheory.ArithmeticGeometry.HasseWeilZeta`, combining:
- unconditional Dwork–Grothendieck rationality (`Dwork.dwork_hasseWeilZeta_rational_proof`),
- the Frobenius-equivariant Poincaré duality and Grothendieck–Lefschetz trace pillar
  (`PaperLib.AlgebraicGeometry.PerverseSheaves.grothendieck_lefschetz_poincare_duality`),
- Deligne's Weil II purity for smooth proper schemes (`deligne_weil_purity_smooth_proper`), and
- Katz–Messing Galois descent and Gauss's lemma.

It further derives the principal consequences as proved `@[megatheorem_corollary]` theorems,
establishes nontrivial base cases under standard Lean axioms, and re-exports the
hypothesis-sharpness counterexamples (under standard Lean axioms) from
`PaperLib.AlgebraicGeometry.PerverseSheaves.WeilConjectures.Counterexamples`:

1. **Extension-cardinality bridge**:
   `AlgebraicGeometry.Scheme.Hom.numberOfRationalPoints_eq_extensionPointCount_of_natCard`
   identifies rational point counts over any finite extension $L / k$ of cardinality $|k|^m$ with
   `a.extensionPointCount m`.
2. **Deligne's Weil Conjectures (`AlgebraicGeometry.deligne_weil_theorem`)**:
   For any smooth proper morphism $a \colon X \to \mathrm{Spec}\,k$ of pure relative dimension $d$
   over a finite field $k$ of cardinality $q = |k|$, there exist integral polynomials
   $P_0, \dots, P_{2d} \in \mathbb{Z}[T]$ with constant term $1$ giving the rational factorization
   of $Z(X / k, T)$, Deligne purity $|\rho^{-1}| = q^{i/2}$ for every complex root $\rho$ of $P_i$,
   and the Poincaré duality functional identity
   $P_i^{\mathrm{rev}}(q^d T) = \mathrm{lc}(P_i) P_{2d - i}(T)$.
3. **Proved `@[megatheorem_corollary]` consequences**:
   - `AlgebraicGeometry.deligne_weil_poincare_betti_symmetry`: Betti-number symmetry
     $\deg P_{2d - i} = \deg P_i$ from the functional equation.
   - `AlgebraicGeometry.deligne_weil_complex_factorization_and_trace`: complex reciprocal-root
     factorization $P_i(T) = \prod_{\alpha \in \alpha_i} (1 - \alpha T)$ with $|\alpha| = q^{i/2}$
     and the Grothendieck–Lefschetz trace formula
     $N_m(X / k) = \sum_{i = 0}^{2d} (-1)^i \sum_{\alpha \in \alpha_i} \alpha^m$ for all $m \ge 1$.
   - `AlgebraicGeometry.deligne_weil_point_count_bound` and
     `AlgebraicGeometry.deligne_weil_point_count_bound_of_finrank`: the Deligne point-count bound
     $N_m(X / k) \le \sum_{i = 0}^{2d} b_i q^{m i / 2}$ with symmetric Betti numbers
     $b_{2d - i} = b_i$.
4. **Base-case witnesses (under standard Lean axioms)**:
   - `AlgebraicGeometry.deligne_weil_base_case_spec_field`: the $0$-dimensional base case
     $\mathrm{id}_{\mathrm{Spec}\,k}$.
   - `AlgebraicGeometry.numberOfRationalPoints_projectiveSpace`,
     `AlgebraicGeometry.hasseWeilZeta_projectiveSpace`, and
     `AlgebraicGeometry.deligne_weil_base_case_projectiveSpace`: projective $n$-space
     $\mathbb{P}^n_k \to \mathrm{Spec}\,k$ for all $n \in \mathbb{N}$.
5. **Hypothesis-sharpness counterexamples (under standard Lean axioms)** (re-exported from
   `PaperLib.AlgebraicGeometry.PerverseSheaves.WeilConjectures.Counterexamples`):
   - Non-proper smooth $1$-dimensional counterexamples $\mathbb{G}_{m, k}$ and $\mathbb{A}^1_k$
     (`AlgebraicGeometry.not_deligne_weil_puncturedAffineLine`,
     `AlgebraicGeometry.not_deligne_weil_affineLine`).
   - Proper singular $1$-dimensional counterexample: the split nodal plane cubic
     `AlgebraicGeometry.nodalCubic` (`AlgebraicGeometry.not_deligne_weil_nodalCubic`).

## Main results

- `AlgebraicGeometry.Scheme.Hom.numberOfRationalPoints_eq_extensionPointCount_of_natCard`
- `AlgebraicGeometry.deligne_weil_theorem`
- `AlgebraicGeometry.deligne_weil_poincare_betti_symmetry`,
  `AlgebraicGeometry.deligne_weil_complex_factorization_and_trace`,
  `AlgebraicGeometry.deligne_weil_point_count_bound`,
  `AlgebraicGeometry.deligne_weil_point_count_bound_of_finrank`
- `AlgebraicGeometry.deligne_weil_base_case_spec_field`,
  `AlgebraicGeometry.numberOfRationalPoints_projectiveSpace`,
  `AlgebraicGeometry.hasseWeilZeta_projectiveSpace`,
  `AlgebraicGeometry.deligne_weil_base_case_projectiveSpace`

## References

- P. Deligne, *La conjecture de Weil. I*, *Publ. Math. IHÉS* **43** (1974), 273–307,
  Théorème 1.6, DOI `10.1007/bf02684373`.
- P. Deligne, *La conjecture de Weil. II*, *Publ. Math. IHÉS* **52** (1980), 137–252,
  Théorème 3.3.1 and Corollaire 3.3.9, DOI `10.1007/bf02684780`.
- N. M. Katz and W. Messing, *Some consequences of the Riemann hypothesis for varieties over
  finite fields*, *Invent. Math.* **23** (1974), 73–77, DOI `10.1007/bf01405203`.
- B. Dwork, *On the rationality of the zeta function of an algebraic variety*, *Amer. J. Math.*
  **82** (1960), no. 3, 631–648, DOI `10.2307/2372974`.
- A. Grothendieck, *Formule de Lefschetz et rationalité des fonctions $L$*, *Séminaire Bourbaki*
  **9** (1964/65), Exp. No. 279, 41–55; *Cohomologie $\ell$-adique et fonctions $L$* (SGA 5),
  Lecture Notes in Math. **589**, Springer-Verlag, Berlin, 1977.
- P. Deligne, *Cohomologie étale* (SGA 4½), Lecture Notes in Math. **569**, Springer-Verlag,
  Berlin, 1977; and Poincaré duality in *SGA 4, Tome 3*, Exposé XVIII, Lecture Notes in Math.
  **305**, Springer-Verlag, Berlin, 1973.
- R. Kiehl and R. Weissauer, *Weil Conjectures, Perverse Sheaves and $\ell$-adic Fourier
  Transform*, Ergeb. Math. Grenzgeb. (3) **42**, Springer-Verlag, Berlin, 2001,
  DOI `10.1007/978-3-662-04576-3`.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped Polynomial PowerSeries

universe u

/-! ### 1. Extension-cardinality bridge and (under standard Lean axioms) algebraic helpers -/

namespace AlgebraicGeometry.Scheme.Hom

/-- For any field extension `L / k` of a finite field `k` with `Nat.card L = Nat.card k ^ m`
(`1 ≤ m`), the `L`-rational point count of `a : X ⟶ Spec (.of k)` agrees with
`a.extensionPointCount m`. -/
theorem numberOfRationalPoints_eq_extensionPointCount_of_natCard
    {k L : Type u} [Field k] [Finite k] [Field L] [Algebra k L] {X : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) {m : ℕ} (hm : 1 ≤ m) (hL : Nat.card L = Nat.card k ^ m) :
    a.numberOfRationalPoints L = a.extensionPointCount m := by
  have hk2 : 2 ≤ Nat.card k := Finite.one_lt_card
  have hLne : Nat.card L ≠ 0 := by rw [hL]; exact pow_ne_zero m (by omega)
  have : Finite L := Nat.finite_of_card_ne_zero hLne
  have : Module.Finite k L := .of_finite
  have hdeg : Module.finrank k L = m := by
    refine Nat.pow_right_injective hk2 ?_
    dsimp only; rw [← Module.natCard_eq_pow_finrank, hL]
  exact a.numberOfRationalPoints_eq_extensionPointCount L hdeg (by omega)

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

section StandardAxiomsHelpers

private lemma natDegree_eq_of_reverse_comp_eq {p q : Polynomial ℤ} {c : ℤ}
    (hp0 : p.coeff 0 = 1) (hc : c ≠ 0)
    (hrev : p.reverse.comp (Polynomial.C c * Polynomial.X) = Polynomial.C p.leadingCoeff * q) :
    q.natDegree = p.natDegree := by
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hp0
  have htrail : p.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by simp [hp0]))
  have hrev_deg : p.reverse.natDegree = p.natDegree := by
    rw [Polynomial.reverse_natDegree, htrail, tsub_zero]
  have hcX_deg : (Polynomial.C c * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X]
  have hlhs : (p.reverse.comp (Polynomial.C c * Polynomial.X)).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_comp, hrev_deg, hcX_deg, mul_one]
  have hrhs : (Polynomial.C p.leadingCoeff * q).natDegree = q.natDegree :=
    Polynomial.natDegree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
  rw [← hrhs, ← hrev, hlhs]

private lemma complex_factorization_of_coeff_zero_eq_one (p : Polynomial ℤ) (hp0 : p.coeff 0 = 1) :
    let q : Polynomial ℂ := p.map (Int.castRingHom ℂ)
    let α : Multiset ℂ := q.roots.map Inv.inv
    α.card = p.natDegree ∧
      (∀ z ∈ α, ∃ ρ : ℂ, q.IsRoot ρ ∧ z = ρ⁻¹) ∧
      q = (α.map fun z ↦ 1 - Polynomial.C z * Polynomial.X).prod := by
  intro q α
  have hq0 : q.coeff 0 = 1 := by simp [q, hp0]
  have hq_ne : q ≠ 0 := fun h ↦ by simp [h] at hq0
  have hq_deg : q.natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective p
  have hcard_roots : q.roots.card = q.natDegree :=
    (IsAlgClosed.splits q).natDegree_eq_card_roots.symm
  have hcard : α.card = p.natDegree := by rw [Multiset.card_map, hcard_roots, hq_deg]
  have hmem : ∀ z ∈ α, ∃ ρ : ℂ, q.IsRoot ρ ∧ z = ρ⁻¹ := fun z hz ↦ by
    rcases Multiset.mem_map.mp hz with ⟨ρ, hρ, rfl⟩
    exact ⟨ρ, (Polynomial.mem_roots hq_ne).mp hρ, rfl⟩
  have hprod_lin :
      q = Polynomial.C q.leadingCoeff *
        (q.roots.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard_roots).symm
  have hroot_ne_zero : ∀ ρ ∈ q.roots, ρ ≠ 0 := fun ρ hρ h0 ↦ by
    have hIsRoot : q.IsRoot ρ := (Polynomial.mem_roots hq_ne).mp hρ
    rw [h0, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, hq0] at hIsRoot
    exact one_ne_zero hIsRoot
  have hterm :
      (q.roots.map fun ρ ↦ Polynomial.X - Polynomial.C ρ) =
        (q.roots.map fun ρ ↦ Polynomial.C (-ρ) * (1 - Polynomial.C ρ⁻¹ * Polynomial.X)) := by
    refine Multiset.map_congr rfl fun ρ hρ ↦ ?_
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, mul_inv_cancel₀ (hroot_ne_zero ρ hρ)]
    simp only [map_neg, map_one]; ring
  have hprod_split :
      (q.roots.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod =
        Polynomial.C (q.roots.map fun ρ ↦ -ρ).prod *
          (α.map fun z ↦ 1 - Polynomial.C z * Polynomial.X).prod := by
    rw [hterm, Multiset.prod_map_mul]
    congr 1
    · rw [map_multiset_prod, Multiset.map_map]; rfl
    · rw [Multiset.map_map]; rfl
  have hconst : q.leadingCoeff * (q.roots.map fun ρ ↦ -ρ).prod = 1 := by
    have heval := congrArg (Polynomial.eval 0) hprod_lin
    rw [← Polynomial.coeff_zero_eq_eval_zero, hq0, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod, Multiset.map_map] at heval
    have hmap : (q.roots.map ((Polynomial.eval 0) ∘ fun ρ ↦ Polynomial.X - Polynomial.C ρ)) =
        (q.roots.map fun ρ ↦ -ρ) := Multiset.map_congr rfl fun _ _ ↦ by simp
    rw [hmap] at heval; exact heval.symm
  refine ⟨hcard, hmem, ?_⟩
  rw [hprod_lin, hprod_split, ← mul_assoc, ← map_mul, hconst, map_one, one_mul]

private lemma logOf_finset_prod {A : Type*} [CommRing A] [Algebra ℚ A] {ι : Type*}
    (s : Finset ι) (f : ι → A⟦X⟧) (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 1) :
    PowerSeries.logOf (∏ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.logOf (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ht1 : PowerSeries.constantCoeff (∏ i ∈ t, f i) = 1 := by
      rw [map_prod]; exact Finset.prod_eq_one fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [PowerSeries.logOf_mul (hf a (Finset.mem_insert_self a t)) ht1,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma logOf_multiset_prod {A : Type*} [CommRing A] [Algebra ℚ A]
    (s : Multiset A⟦X⟧) (hs : ∀ f ∈ s, PowerSeries.constantCoeff f = 1) :
    PowerSeries.logOf s.prod = (s.map PowerSeries.logOf).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have ht1 : PowerSeries.constantCoeff t.prod = 1 := by
      rw [map_multiset_prod]
      exact Multiset.prod_eq_one fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨f, hf, rfl⟩
        exact hs f (Multiset.mem_cons_of_mem hf)
    rw [PowerSeries.logOf_mul (hs a (Multiset.mem_cons_self a t)) ht1,
      ih fun f hf ↦ hs f (Multiset.mem_cons_of_mem hf)]

private lemma logOf_map_rat_complex (f : ℚ⟦X⟧) (hf : PowerSeries.constantCoeff f = 1)
    (c : ℕ → ℚ) (hlog : PowerSeries.logOf f = PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • c n) :
    PowerSeries.logOf (f.map (algebraMap ℚ ℂ)) =
      PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • (c n : ℂ) := by
  have hfc : PowerSeries.constantCoeff (f.map (algebraMap ℚ ℂ)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, map_one]
  rw [PowerSeries.logOf_eq_mk_iff hfc]
  have hmap :=
    congrArg (PowerSeries.map (algebraMap ℚ ℂ)) ((PowerSeries.logOf_eq_mk_iff hf c).mp hlog)
  rw [map_mul] at hmap
  have hmk : (PowerSeries.mk fun n ↦ c (n + 1)).map (algebraMap ℚ ℂ) =
      PowerSeries.mk fun n ↦ (c (n + 1) : ℂ) := by ext n; simp
  have hderiv : (PowerSeries.derivative f).map (algebraMap ℚ ℂ) =
      PowerSeries.derivative (f.map (algebraMap ℚ ℂ)) := by
    ext n; simp [PowerSeries.coeff_derivative]
  rwa [hmk, hderiv] at hmap

private lemma logOf_multiset_one_sub_C_mul_X (α : Multiset ℂ) :
    PowerSeries.logOf ((α.map fun z ↦ (1 - PowerSeries.C z * PowerSeries.X : ℂ⟦X⟧)).prod) =
      PowerSeries.mk fun m ↦ (m : ℚ)⁻¹ • -((α.map fun z ↦ z ^ m).sum) := by
  have hconst : ∀ f ∈ α.map fun z ↦ (1 - PowerSeries.C z * PowerSeries.X : ℂ⟦X⟧),
      PowerSeries.constantCoeff f = 1 := fun f hf ↦ by
    rcases Multiset.mem_map.mp hf with ⟨z, _, rfl⟩; simp
  rw [logOf_multiset_prod _ hconst, Multiset.map_map]
  ext m
  rw [PowerSeries.coeff_mk]
  have hcoeff_sum :
      PowerSeries.coeff m ((α.map (PowerSeries.logOf ∘ fun z : ℂ ↦
        (1 - PowerSeries.C z * PowerSeries.X : ℂ⟦X⟧))).sum) =
        ((α.map fun z : ℂ ↦ PowerSeries.coeff m
          (PowerSeries.logOf (1 - PowerSeries.C z * PowerSeries.X : ℂ⟦X⟧))).sum) := by
    rw [map_multiset_sum, Multiset.map_map]; rfl
  rw [hcoeff_sum]
  have hmap_eq :
      (α.map fun z : ℂ ↦ PowerSeries.coeff m
        (PowerSeries.logOf (1 - PowerSeries.C z * PowerSeries.X : ℂ⟦X⟧))) =
        (α.map fun z : ℂ ↦ (m : ℚ)⁻¹ • -(z ^ m)) :=
    Multiset.map_congr rfl fun z _ ↦ by rw [PowerSeries.logOf_one_sub_C_mul_X, PowerSeries.coeff_mk]
  rw [hmap_eq]
  clear hconst hcoeff_sum hmap_eq
  induction α using Multiset.induction with
  | empty => simp
  | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, neg_add, smul_add]

private lemma norm_multiset_sum_le (s : Multiset ℂ) : ‖s.sum‖ ≤ (s.map norm).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.sum_cons, Multiset.map_cons]
    exact (norm_add_le a t.sum).trans (add_le_add le_rfl ih)

private lemma polynomial_coe_map_rat_complex (p : Polynomial ℤ) :
    ((p.map (Int.castRingHom ℚ) : PowerSeries ℚ).map (algebraMap ℚ ℂ)) =
      ((p.map (Int.castRingHom ℂ) : Polynomial ℂ) : PowerSeries ℂ) := by
  ext n; simp

private lemma one_sub_C_mul_X_natDegree (c : ℤ) (hc : c ≠ 0) :
    (1 - Polynomial.C c * Polynomial.X : Polynomial ℤ).natDegree = 1 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
    exact le_trans Polynomial.natDegree_mul_le (by simp)
  · simp [Polynomial.coeff_one, hc]

private lemma one_sub_C_mul_X_reverse (c : ℤ) (hc : c ≠ 0) :
    (1 - Polynomial.C c * Polynomial.X : Polynomial ℤ).reverse =
      Polynomial.X - Polynomial.C c := by
  ext n
  rw [Polynomial.coeff_reverse, one_sub_C_mul_X_natDegree c hc]
  rcases n with _ | _ | n
  · rw [Polynomial.revAt_le (by omega : 0 ≤ 1)]; simp [Polynomial.coeff_one]
  · rw [Polynomial.revAt_le (by omega : 1 ≤ 1)]
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    simp
  · have hr : Polynomial.revAt 1 (n + 2) = n + 2 := by
      change (if n + 2 ≤ 1 then 1 - (n + 2) else n + 2) = n + 2
      simp [show ¬ n + 2 ≤ 1 by omega]
    rw [hr, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    simp

private lemma one_sub_C_mul_X_leadingCoeff (c : ℤ) (hc : c ≠ 0) :
    (1 - Polynomial.C c * Polynomial.X : Polynomial ℤ).leadingCoeff = -c := by
  rw [Polynomial.leadingCoeff, one_sub_C_mul_X_natDegree c hc]
  simp [Polynomial.coeff_one]

private lemma reverse_map_of_injective {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (hf : Function.Injective f) (p : Polynomial R) :
    (p.map f).reverse = p.reverse.map f := by
  change (p.map f).reflect (p.map f).natDegree = (p.reflect p.natDegree).map f
  rw [Polynomial.natDegree_map_eq_of_injective hf, Polynomial.reflect_map]

private lemma reverse_reverse_of_coeff_zero_ne_zero {R : Type*} [Semiring R] {p : Polynomial R}
    (hp : p.coeff 0 ≠ 0) : p.reverse.reverse = p := by
  have htrail : p.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hp)
  have hdeg : p.reverse.natDegree = p.natDegree := by
    rw [Polynomial.reverse_natDegree, htrail, tsub_zero]
  change p.reverse.reflect p.reverse.natDegree = p
  rw [hdeg]
  exact Polynomial.reflect_reflect

private lemma eval_matrix_charpoly {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (x : K) :
    A.charpoly.eval x = (x • (1 : Matrix (Fin n) (Fin n) K) - A).det := by
  rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]

private lemma charpoly_reverse_poincare_functional_eq
    {K V W : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {F : Module.End K V} {G : Module.End K W} {c : K} (hc : c ≠ 0)
    (B : V →ₗ[K] W →ₗ[K] K) (hB : Function.Bijective B)
    (hFG : ∀ x y, B (F x) (G y) = c * B x y) :
    F.charpoly.reverse.reverse.comp (Polynomial.C c * Polynomial.X) =
      Polynomial.C F.charpoly.reverse.leadingCoeff * G.charpoly.reverse := by
  let e : V ≃ₗ[K] Module.Dual K W := LinearEquiv.ofBijective B hB
  have hF_inj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hBx : B x = 0 := by
      ext y
      have h0 := hFG x y
      rw [hx, map_zero, LinearMap.zero_apply] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left hc
    exact hB.1 (hBx.trans (map_zero B).symm)
  have hF_bij : Function.Bijective F := ⟨hF_inj, LinearMap.injective_iff_surjective.mp hF_inj⟩
  let F_eq : V ≃ₗ[K] V := LinearEquiv.ofBijective F hF_bij
  have hGdual : Module.Dual.transpose (R := K) G = e.conj (c • F_eq.symm.toLinearMap) := by
    ext u y
    let x : V := F_eq.symm (e.symm u)
    have hFx : F x = e.symm u := F_eq.apply_symm_apply (e.symm u)
    have heFx : B (F x) = u := by
      change e (F x) = u
      rw [hFx, e.apply_symm_apply]
    change u (G y) = (e (c • x)) y
    rw [← heFx, hFG x y, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rfl
  have hG_charpoly : G.charpoly = (c • F_eq.symm.toLinearMap).charpoly := by
    let bW := Module.finBasis K W
    calc G.charpoly
        = (LinearMap.toMatrix bW bW G).charpoly := (LinearMap.charpoly_toMatrix G bW).symm
      _ = ((LinearMap.toMatrix bW bW G).transpose).charpoly := (Matrix.charpoly_transpose _).symm
      _ = (LinearMap.toMatrix bW.dualBasis bW.dualBasis
            (Module.Dual.transpose (R := K) G)).charpoly := by rw [LinearMap.toMatrix_transpose]
      _ = (Module.Dual.transpose (R := K) G).charpoly :=
            LinearMap.charpoly_toMatrix _ bW.dualBasis
      _ = (e.conj (c • F_eq.symm.toLinearMap)).charpoly := by rw [hGdual]
      _ = (c • F_eq.symm.toLinearMap).charpoly := e.charpoly_conj _
  let bV := Module.finBasis K V
  let n := Module.finrank K V
  let M : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix bV bV F
  let M' : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix bV bV F_eq.symm.toLinearMap
  have hMM' : M * M' = 1 := by
    dsimp only [M, M']
    rw [← LinearMap.toMatrix_mul,
      show F * F_eq.symm.toLinearMap = LinearMap.id by
        ext v; exact F_eq.apply_symm_apply v, LinearMap.toMatrix_id]
  have hF_cp : F.charpoly = M.charpoly := (LinearMap.charpoly_toMatrix F bV).symm
  have hG_cp : G.charpoly = (c • M').charpoly := by
    rw [hG_charpoly, ← LinearMap.charpoly_toMatrix (c • F_eq.symm.toLinearMap) bV, map_smul]
  have hc0 : F.charpoly.coeff 0 = (-M).det := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hF_cp, eval_matrix_charpoly, zero_smul, zero_sub]
  have hc0_ne : F.charpoly.coeff 0 ≠ 0 := by
    rw [hc0]
    intro h0
    have h1 := congrArg Matrix.det (show (-M) * (-M') = 1 by simp [hMM'])
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hrev_rev : F.charpoly.reverse.reverse = F.charpoly :=
    reverse_reverse_of_coeff_zero_ne_zero hc0_ne
  have hrev_lc : F.charpoly.reverse.leadingCoeff = F.charpoly.coeff 0 := by
    rw [Polynomial.leadingCoeff, Polynomial.reverse_natDegree,
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0_ne), tsub_zero,
      Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, tsub_self]
  rw [hrev_rev, hrev_lc]
  refine mul_left_cancel₀ Polynomial.X_ne_zero (Polynomial.funext fun x ↦ ?_)
  by_cases hx : x = 0
  · simp [hx]
  · simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_C]
    congr 1
    have : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
    have hG_rev_eval : G.charpoly.reverse.eval x = x ^ n * G.charpoly.eval x⁻¹ := by
      have hdeg : G.charpoly.natDegree = n := by
        rw [hG_cp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hev := Polynomial.eval₂_reverse_mul_pow (RingHom.id K) x⁻¹ G.charpoly
      rw [Polynomial.eval₂_id, Polynomial.eval₂_id, invOf_eq_inv, inv_inv, hdeg] at hev
      have hxpow : x ^ n * (x⁻¹) ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
      calc G.charpoly.reverse.eval x
          = G.charpoly.reverse.eval x * ((x⁻¹) ^ n * x ^ n) := by
              rw [mul_comm ((x⁻¹) ^ n), hxpow, mul_one]
        _ = (G.charpoly.reverse.eval x * (x⁻¹) ^ n) * x ^ n := by ring
        _ = x ^ n * G.charpoly.eval x⁻¹ := by rw [hev, mul_comm]
    have hmat_smul : x • (x⁻¹ • (1 : Matrix (Fin n) (Fin n) K) - c • M') =
        1 - (c * x) • M' := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hx, one_smul, smul_smul, mul_comm x c]
    have hmat_prod : (-M) * (1 - (c * x) • M') = (c * x) • 1 - M := by
      rw [mul_sub, mul_one, Matrix.mul_smul, neg_mul, hMM', smul_neg, sub_neg_eq_add,
        add_comm, sub_eq_add_neg]
    rw [hc0, hF_cp, eval_matrix_charpoly, hG_rev_eval, hG_cp, eval_matrix_charpoly,
      show x ^ n * (x⁻¹ • (1 : Matrix (Fin n) (Fin n) K) - c • M').det =
        (x • (x⁻¹ • (1 : Matrix (Fin n) (Fin n) K) - c • M')).det by
        rw [Matrix.det_smul, Fintype.card_fin],
      hmat_smul, ← Matrix.det_mul, hmat_prod]

private lemma complex_poly_eq_of_coeff_zero_one_of_roots_eq {p₁ p₂ : ℂ[X]}
    (h₁ : p₁.coeff 0 = 1) (h₂ : p₂.coeff 0 = 1) (hroots : p₁.roots = p₂.roots) : p₁ = p₂ := by
  have hc₁ : p₁.roots.card = p₁.natDegree :=
    (IsAlgClosed.splits p₁).natDegree_eq_card_roots.symm
  have hc₂ : p₂.roots.card = p₂.natDegree :=
    (IsAlgClosed.splits p₂).natDegree_eq_card_roots.symm
  have hlin₁ := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hc₁).symm
  have hlin₂ := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hc₂).symm
  rw [hroots] at hlin₁
  have hev₁ := congrArg (Polynomial.eval 0) hlin₁
  have hev₂ := congrArg (Polynomial.eval 0) hlin₂
  rw [← Polynomial.coeff_zero_eq_eval_zero, h₁, Polynomial.eval_mul, Polynomial.eval_C] at hev₁
  rw [← Polynomial.coeff_zero_eq_eval_zero, h₂, Polynomial.eval_mul, Polynomial.eval_C] at hev₂
  have hprod_ne : Polynomial.eval 0 (p₂.roots.map fun ρ ↦ Polynomial.X - Polynomial.C ρ).prod ≠ 0 :=
    fun h0 ↦ by rw [h0, mul_zero] at hev₂; exact one_ne_zero hev₂
  have hlc : p₁.leadingCoeff = p₂.leadingCoeff :=
    mul_right_cancel₀ hprod_ne (hev₁.symm.trans hev₂)
  exact hlin₁.trans (by rw [hlc, ← hlin₂])

private lemma roots_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X])
    (hf : ∀ i ∈ s, f i ≠ 0) : (∏ i ∈ s, f i).roots = ∑ i ∈ s, (f i).roots := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have hprod_ne : (∏ i ∈ t, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.roots_mul (mul_ne_zero (hf a (Finset.mem_insert_self a t)) hprod_ne),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma reverse_charpoly_isRoot_norm_inv
    {E V : Type*} [Field E] [IsAlgClosed E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (ι : E →+* ℂ) {q : ℕ} {w : ℤ} {F : V →ₗ[E] V}
    (hpure : Module.End.IsIotaPunctuallyPure ι q 1 w F) {ρ : ℂ}
    (hρ : ((F.charpoly.reverse).map ι).IsRoot ρ) :
    ‖ρ⁻¹‖ = (q : ℝ) ^ ((w : ℝ) / 2) := by
  rw [Polynomial.IsRoot.def, charpoly_reverse_eq_prod_one_sub_C_mul_X,
    ← Polynomial.coe_mapRingHom, map_multiset_prod, Polynomial.eval_multiset_prod,
    Multiset.map_map, Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hρ
  obtain ⟨α, hα_mem, hα_ev⟩ := hρ
  simp only [Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, sub_eq_zero] at hα_ev
  have hρ_ne : ρ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hα_ev; exact one_ne_zero hα_ev
  have hinv : ρ⁻¹ = ι α := mul_right_cancel₀ hρ_ne (by rw [inv_mul_cancel₀ hρ_ne, hα_ev.symm])
  have hroot : F.charpoly.IsRoot α :=
    (Polynomial.mem_roots F.charpoly_monic.ne_zero).mp hα_mem
  have heig : Module.End.HasEigenvalue F α :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly F α).mpr hroot
  have hp := hpure α heig
  rw [hinv, hp, Nat.cast_one, one_mul]

private lemma multiset_filter_finset_sum {ι α : Type*} (p : α → Prop) [DecidablePred p]
    (s : Finset ι) (f : ι → Multiset α) :
    Multiset.filter p (∑ i ∈ s, f i) = ∑ i ∈ s, Multiset.filter p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Multiset.filter_add, ih, Finset.sum_insert ha]

private lemma exists_prime_cast_ne_zero (k : Type*) [Field k] :
    ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : k) ≠ 0 := by
  obtain ⟨ℓ, hge, hprime⟩ := Nat.exists_infinite_primes (ringChar k + 1)
  refine ⟨ℓ, hprime, fun h0 ↦ ?_⟩
  have hdvd : ringChar k ∣ ℓ := (CharP.cast_eq_zero_iff k (ringChar k) ℓ).mp h0
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hz
  · rcases (Nat.dvd_prime hprime).mp hdvd with h1 | heq
    · exact hp.ne_one h1
    · omega
  · rw [hz, zero_dvd_iff] at hdvd
    exact hprime.ne_zero hdvd

private lemma exists_ringHom_algebraicClosure_padic_complex_comp_eq
    (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (φK : E →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ]) (φC : E →ₐ[ℚ] ℂ) :
    ∃ ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ, ∀ x : E, ι (φK x) = φC x := by
  let K := AlgebraicClosure ℚ_[ℓ]
  have hpad : Cardinal.mk ℚ_[ℓ] ≤ Cardinal.continuum :=
    (Cardinal.mk_le_of_surjective Quotient.mk''_surjective).trans <|
      (Cardinal.mk_le_of_injective (f := fun s : CauSeq ℚ (padicNorm ℓ) ↦ (s : ℕ → ℚ))
        fun _ _ h ↦ Subtype.ext h).trans <| by
        rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_nat, ← Cardinal.aleph0_power_aleph0,
          Cardinal.lift_id, Cardinal.lift_id]
        exact Cardinal.power_le_power_right (Cardinal.mk_le_aleph0 (α := ℚ))
  have hle : Cardinal.mk K ≤ Cardinal.continuum :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] K).trans
      (max_le hpad Cardinal.aleph0_le_continuum)
  let : Algebra E K := φK.toRingHom.toAlgebra
  let : Algebra E ℂ := φC.toRingHom.toAlgebra
  have : Countable E := Countable.of_moduleFinite (R := ℚ)
  have hE : Cardinal.mk E ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis E ℂ
  have hs_le : Cardinal.mk s ≤ Cardinal.mk t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' (K' := ℂ) _ ht hE
        (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum),
      Cardinal.mk_complex]
    exact (Cardinal.mk_le_of_injective Subtype.val_injective).trans hle
  obtain ⟨j⟩ : Nonempty (s ↪ t) := Cardinal.lift_mk_le.{0, 0, 0}.mp (by simpa using hs_le)
  let A := Algebra.adjoin E (Set.range (Subtype.val : s → K))
  let r : MvPolynomial s E →ₐ[E] MvPolynomial t E := MvPolynomial.rename j
  let ψ : A →ₐ[E] ℂ :=
    ((Subalgebra.val (Algebra.adjoin E (Set.range (Subtype.val : t → ℂ)))).comp
      ht.1.aevalEquiv.toAlgHom).comp (r.comp hs.1.aevalEquiv.symm.toAlgHom)
  have hψ_inj : Function.Injective ψ :=
    ((Subtype.val_injective.comp ht.1.aevalEquiv.injective).comp
      (MvPolynomial.rename_injective j j.injective)).comp hs.1.aevalEquiv.symm.injective
  let : Algebra A ℂ := ψ.toRingHom.toAlgebra
  have : FaithfulSMul A ℂ := (faithfulSMul_iff_algebraMap_injective A ℂ).mpr hψ_inj
  have : Algebra.IsAlgebraic A K := hs.isAlgebraic
  let ιAlg : K →ₐ[A] ℂ := IsAlgClosed.lift
  refine ⟨ιAlg.toRingHom, fun x ↦ ?_⟩
  change ιAlg (algebraMap E K x) = algebraMap E ℂ x
  rw [IsScalarTower.algebraMap_eq E A K, RingHom.comp_apply, AlgHom.commutes]
  exact ψ.commutes x

private lemma exists_coprime_rat_zeta_of_dwork
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (a : X ⟶ Spec (.of k))
    [IsSeparated a] [QuasiCompact a] [LocallyOfFiniteType a] :
    ∃ (A_Z B_Z : Polynomial ℤ) (A₁ B₁ : Polynomial ℚ),
      A_Z.coeff 0 = 1 ∧ B_Z.coeff 0 = 1 ∧ A₁.coeff 0 = 1 ∧ B₁.coeff 0 = 1 ∧
      IsCoprime A₁ B₁ ∧ A₁ ∣ A_Z.map (Int.castRingHom ℚ) ∧
      B₁ ∣ B_Z.map (Int.castRingHom ℚ) ∧
      B₁.toPowerSeries * a.hasseWeilZeta = A₁.toPowerSeries := by
  obtain ⟨A_Z, B_Z, hAZ0, hBZ0, hDwork⟩ := Dwork.dwork_hasseWeilZeta_rational_proof a
  have hBZ_ne : B_Z ≠ 0 := fun h ↦ by simp [h] at hBZ0
  let A_Q := A_Z.map (Int.castRingHom ℚ)
  let B_Q := B_Z.map (Int.castRingHom ℚ)
  have hAQ0 : A_Q.coeff 0 = 1 := by simp [A_Q, hAZ0]
  have hBQ0 : B_Q.coeff 0 = 1 := by simp [B_Q, hBZ0]
  let g := EuclideanDomain.gcd A_Q B_Q
  obtain ⟨A₀, hA₀⟩ := EuclideanDomain.gcd_dvd_left A_Q B_Q
  obtain ⟨B₀, hB₀⟩ := EuclideanDomain.gcd_dvd_right A_Q B_Q
  have hg0 : g.coeff 0 ≠ 0 := fun h ↦ by
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hA₀
    rw [hAQ0, Polynomial.mul_coeff_zero, h, zero_mul] at hc
    exact one_ne_zero hc
  have hg_ne : g ≠ 0 := fun h ↦ hg0 (by simp [h])
  let A₁ := Polynomial.C (g.coeff 0) * A₀
  let B₁ := Polynomial.C (g.coeff 0) * B₀
  have hcA : g.coeff 0 * A₀.coeff 0 = 1 := by
    simpa [hAQ0, Polynomial.mul_coeff_zero] using
      (congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hA₀).symm
  have hcB : g.coeff 0 * B₀.coeff 0 = 1 := by
    simpa [hBQ0, Polynomial.mul_coeff_zero] using
      (congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) hB₀).symm
  have hcop : IsCoprime A₁ B₁ := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab A_Q B_Q
    have h1 : A₀ * EuclideanDomain.gcdA A_Q B_Q + B₀ * EuclideanDomain.gcdB A_Q B_Q = 1 :=
      (mul_left_cancel₀ hg_ne <| by
        conv_lhs => rw [mul_one]; dsimp only [g]; rw [hbez]
        conv_rhs => rw [mul_add, ← mul_assoc, ← mul_assoc, ← hA₀, ← hB₀]).symm
    refine ⟨Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA A_Q B_Q,
      Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB A_Q B_Q, ?_⟩
    calc (Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA A_Q B_Q) * A₁ +
          (Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB A_Q B_Q) * B₁
        = (Polynomial.C (g.coeff 0)⁻¹ * Polynomial.C (g.coeff 0)) *
            (A₀ * EuclideanDomain.gcdA A_Q B_Q + B₀ * EuclideanDomain.gcdB A_Q B_Q) := by
          dsimp only [A₁, B₁]; ring
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hg0, Polynomial.C_1, h1, mul_one]
  have hdvd_of {X₀ X_Q : Polynomial ℚ} (hX : X_Q = g * X₀) :
      Polynomial.C (g.coeff 0) * X₀ ∣ X_Q :=
    ⟨Polynomial.C (g.coeff 0)⁻¹ * g, Eq.symm <| by
      rw [mul_assoc, mul_left_comm X₀, mul_comm X₀ g, ← mul_assoc, ← Polynomial.C_mul,
        mul_inv_cancel₀ hg0, Polynomial.C_1, one_mul, ← hX]⟩
  have hcross : B₁ * A_Q = A₁ * B_Q := by
    conv_lhs => rhs; rw [hA₀]
    conv_rhs => rhs; rw [hB₀]
    dsimp only [A₁, B₁]; ring
  have hBQ_ps_ne : B_Q.toPowerSeries ≠ 0 := fun h ↦ hBZ_ne <| by
    have h1 : B_Q = 0 := Polynomial.coe_injective (R := ℚ) (h.trans Polynomial.coe_zero.symm)
    exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      (by simpa [B_Q] using h1)
  refine ⟨A_Z, B_Z, A₁, B₁, hAZ0, hBZ0, by simp [A₁, hcA], by simp [B₁, hcB],
    hcop, hdvd_of hA₀, hdvd_of hB₀, mul_left_cancel₀ hBQ_ps_ne ?_⟩
  rw [mul_left_comm, hDwork, ← Polynomial.coe_mul, hcross, Polynomial.coe_mul, mul_comm]

private lemma fin_eq_of_rpow_half_eq {n q : ℕ} (hq : 1 < q) {j₁ j₂ : Fin n}
    (heq : (q : ℝ) ^ ((j₁.val : ℝ) / 2) = (q : ℝ) ^ ((j₂.val : ℝ) / 2)) : j₁ = j₂ := by
  have hgt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hexp := (Real.rpow_right_inj (by positivity) hgt.ne').mp heq
  exact Fin.ext (Nat.cast_injective (by linarith : (j₁.val : ℝ) = (j₂.val : ℝ)))

private lemma ellAdic_charpoly_prod_eq_rat_zeta
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ} (a : X ⟶ Spec (.of k))
    {A₁ B₁ : Polynomial ℚ} (hA₁0 : A₁.coeff 0 = 1) (hB₁0 : B₁.coeff 0 = 1)
    (hcop : IsCoprime A₁ B₁) (hzeta : B₁.toPowerSeries * a.hasseWeilZeta = A₁.toPowerSeries)
    {K : Type} [Field K] [CharZero K] (ι : K →+* ℂ)
    {P_ℓ : Fin (2 * d + 1) → Polynomial K} (hPℓ0 : ∀ j, (P_ℓ j).coeff 0 = 1)
    (hzeta_ℓ : (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Even j.val),
        (P_ℓ j).toPowerSeries) * a.hasseWeilZeta.map (Rat.castHom K) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Odd j.val), (P_ℓ j).toPowerSeries)
    (hQpure : ∀ (j : Fin (2 * d + 1)) (ρ : ℂ), ((P_ℓ j).map ι).IsRoot ρ →
      ‖ρ⁻¹‖ = (Nat.card k : ℝ) ^ ((j.val : ℝ) / 2)) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Even j.val), (P_ℓ j).map ι =
        B₁.map (algebraMap ℚ ℂ)) ∧
      (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Odd j.val), (P_ℓ j).map ι =
        A₁.map (algebraMap ℚ ℂ)) := by
  let evens := Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Even j.val)
  let odds := Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Odd j.val)
  let Q : Fin (2 * d + 1) → ℂ[X] := fun j ↦ (P_ℓ j).map ι
  let AC : ℂ[X] := A₁.map (algebraMap ℚ ℂ)
  let BC : ℂ[X] := B₁.map (algebraMap ℚ ℂ)
  have hQ0 (j : Fin (2 * d + 1)) : (Q j).coeff 0 = 1 := by
    dsimp only [Q]; rw [Polynomial.coeff_map, hPℓ0 j, map_one]
  have hzeta_C : BC.toPowerSeries * a.hasseWeilZeta.map (algebraMap ℚ ℂ) = AC.toPowerSeries := by
    have hm := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) hzeta
    rw [map_mul] at hm
    rwa [show A₁.toPowerSeries.map (algebraMap ℚ ℂ) = AC.toPowerSeries by ext n; simp [AC],
      show B₁.toPowerSeries.map (algebraMap ℚ ℂ) = BC.toPowerSeries by ext n; simp [BC]] at hm
  have hzeta_Q : (∏ j ∈ evens, (Q j).toPowerSeries) * a.hasseWeilZeta.map (algebraMap ℚ ℂ) =
      ∏ j ∈ odds, (Q j).toPowerSeries := by
    have hm := congrArg (PowerSeries.map ι) hzeta_ℓ
    rw [map_mul, map_prod, map_prod,
      show (a.hasseWeilZeta.map (Rat.castHom K)).map ι = a.hasseWeilZeta.map (algebraMap ℚ ℂ) by
        ext n; simp [PowerSeries.coeff_map]] at hm
    have hcong (s : Finset (Fin (2 * d + 1))) :
        (∏ j ∈ s, (P_ℓ j).toPowerSeries.map ι) = ∏ j ∈ s, (Q j).toPowerSeries :=
      Finset.prod_congr rfl fun j _ ↦ by ext n; simp [Q]
    rwa [hcong, hcong] at hm
  have hcross : BC * (∏ j ∈ odds, Q j) = AC * (∏ j ∈ evens, Q j) := by
    apply Polynomial.coe_injective (R := ℂ)
    have hcoe (s : Finset (Fin (2 * d + 1))) :
        ((∏ j ∈ s, Q j : ℂ[X]) : ℂ⟦X⟧) = ∏ j ∈ s, (Q j).toPowerSeries :=
      map_prod Polynomial.coeToPowerSeries.ringHom Q s
    rw [Polynomial.coe_mul, Polynomial.coe_mul, hcoe, hcoe, ← hzeta_Q, mul_left_comm,
      hzeta_C, mul_comm]
  have hcop_EO : IsCoprime (∏ j ∈ evens, Q j) (∏ j ∈ odds, Q j) := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ]
    intro ρ; by_contra! hboth; rcases hboth with ⟨h1, h2⟩
    simp only [map_prod, Finset.prod_eq_zero_iff, Polynomial.aeval_def,
      Algebra.algebraMap_self, Polynomial.eval₂_id] at h1 h2
    obtain ⟨j₁, hj₁, hj₁r⟩ := h1; obtain ⟨j₂, hj₂, hj₂r⟩ := h2
    have hj_eq := fin_eq_of_rpow_half_eq (Finite.one_lt_card (α := k))
      ((hQpure j₁ ρ hj₁r).symm.trans (hQpure j₂ ρ hj₂r))
    have hodd2 : Odd j₂.val := (Finset.mem_filter.mp hj₂).2
    rw [← hj_eq] at hodd2
    exact (Nat.not_even_iff_odd.mpr hodd2) (Finset.mem_filter.mp hj₁).2
  have hcop_AB : IsCoprime AC BC := hcop.map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
  have eq_of_dvd_coeff_zero_one {p q : ℂ[X]} (hp0 : p.coeff 0 = 1) (hq0 : q.coeff 0 = 1)
      (hpq : p ∣ q) (hqp : q ∣ p) : p = q := by
    rcases hpq with ⟨u, hu⟩; rcases hqp with ⟨v, hv⟩
    have hp_ne : p ≠ 0 := fun h ↦ by rw [h, Polynomial.coeff_zero] at hp0; exact zero_ne_one hp0
    have huv : u * v = 1 := mul_left_cancel₀ hp_ne <| by rw [← mul_assoc, ← hu, ← hv, mul_one]
    have hu_eq_C : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero
      (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_exists_inv.mpr ⟨v, huv⟩))
    have hu0 : u.coeff 0 = 1 := by
      have hc := congrArg (fun r : ℂ[X] ↦ r.coeff 0) hu
      rwa [hq0, Polynomial.mul_coeff_zero, hp0, one_mul, eq_comm] at hc
    rw [hu, hu_eq_C, hu0, Polynomial.C_1, mul_one]
  have hprod0 (s : Finset (Fin (2 * d + 1))) : (∏ j ∈ s, Q j).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    exact Finset.prod_eq_one fun j _ ↦ by rw [← Polynomial.coeff_zero_eq_eval_zero, hQ0 j]
  refine ⟨?_, ?_⟩
  · exact (eq_of_dvd_coeff_zero_one (by simp [BC, hB₁0]) (hprod0 evens)
      (hcop_AB.symm.dvd_of_dvd_mul_left ⟨∏ j ∈ odds, Q j, hcross.symm⟩)
      (hcop_EO.dvd_of_dvd_mul_right ⟨AC, hcross.trans (mul_comm _ _)⟩)).symm
  · exact (eq_of_dvd_coeff_zero_one (by simp [AC, hA₁0]) (hprod0 odds)
      (hcop_AB.dvd_of_dvd_mul_left ⟨∏ j ∈ evens, Q j, hcross⟩)
      (hcop_EO.symm.dvd_of_dvd_mul_right ⟨BC, hcross.symm.trans (mul_comm _ _)⟩)).symm

private lemma poly_eq_of_prod_eq_of_pure
    {d q : ℕ} (hq : 1 < q) {Q R : Fin (2 * d + 1) → ℂ[X]}
    (hQ0 : ∀ j, (Q j).coeff 0 = 1) (hR0 : ∀ j, (R j).coeff 0 = 1)
    (hQpure : ∀ (j : Fin (2 * d + 1)) (ρ : ℂ),
      (Q j).IsRoot ρ → ‖ρ⁻¹‖ = (q : ℝ) ^ ((j.val : ℝ) / 2))
    (hRpure : ∀ (j : Fin (2 * d + 1)) (ρ : ℂ),
      (R j).IsRoot ρ → ‖ρ⁻¹‖ = (q : ℝ) ^ ((j.val : ℝ) / 2))
    (hev_eq : (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Even j.val), Q j) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Even j.val), R j)
    (hod_eq : (∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Odd j.val), Q j) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Odd j.val), R j)
    (i : Fin (2 * d + 1)) : Q i = R i := by
  classical
  let evens := Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Even j.val)
  let odds := Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ Odd j.val)
  have hne {X : Fin (2 * d + 1) → ℂ[X]} (hX : ∀ j, (X j).coeff 0 = 1) j : X j ≠ 0 :=
    fun h ↦ by have hc := hX j; rw [h, Polynomial.coeff_zero] at hc; exact zero_ne_one hc
  let pred : ℂ → Prop := fun ρ ↦ ‖ρ⁻¹‖ = (q : ℝ) ^ ((i.val : ℝ) / 2)
  have hfilt {X : Fin (2 * d + 1) → ℂ[X]} (hX0 : ∀ j, (X j).coeff 0 = 1)
      (hXp : ∀ (j : Fin (2 * d + 1)) (ρ : ℂ),
        (X j).IsRoot ρ → ‖ρ⁻¹‖ = (q : ℝ) ^ ((j.val : ℝ) / 2))
      (s : Finset (Fin (2 * d + 1))) (his : i ∈ s) :
      Multiset.filter pred (∏ j ∈ s, X j).roots = (X i).roots := by
    rw [roots_finset_prod s X fun j _ ↦ hne hX0 j, multiset_filter_finset_sum]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ Multiset.filter_eq_nil.mpr fun ρ hρ hp ↦
        hji <| fin_eq_of_rpow_half_eq hq
          ((hXp j ρ ((Polynomial.mem_roots (hne hX0 j)).mp hρ)).symm.trans hp))
        (fun h ↦ (h his).elim),
      Multiset.filter_eq_self.mpr fun ρ hρ ↦ hXp i ρ ((Polynomial.mem_roots (hne hX0 i)).mp hρ)]
  have hroots_eq_of (s : Finset (Fin (2 * d + 1))) (his : i ∈ s)
      (hs : ∏ j ∈ s, Q j = ∏ j ∈ s, R j) : (Q i).roots = (R i).roots := by
    have hr := congrArg (Multiset.filter pred ∘ Polynomial.roots) hs
    dsimp only [Function.comp_apply] at hr
    rwa [hfilt hQ0 hQpure s his, hfilt hR0 hRpure s his] at hr
  rcases Nat.even_or_odd i.val with hev_i | hodd_i
  · exact complex_poly_eq_of_coeff_zero_one_of_roots_eq (hQ0 i) (hR0 i)
      (hroots_eq_of evens (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hev_i⟩) hev_eq)
  · exact complex_poly_eq_of_coeff_zero_one_of_roots_eq (hQ0 i) (hR0 i)
      (hroots_eq_of odds (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hodd_i⟩) hod_eq)

private lemma exists_int_poly_of_coeff_zero_one_of_dvd
    {P_Q : Polynomial ℚ} {F_Z : Polynomial ℤ}
    (hP0 : P_Q.coeff 0 = 1) (hF0 : F_Z.coeff 0 = 1)
    (hdvd : P_Q ∣ F_Z.map (Int.castRingHom ℚ)) :
    ∃ P : Polynomial ℤ, P.coeff 0 = 1 ∧ P.map (Int.castRingHom ℚ) = P_Q := by
  have hF_rev_monic : F_Z.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff,
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by simp [hF0])), hF0]
  have hP_rev_monic : P_Q.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff,
      Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by simp [hP0])), hP0]
  have hdvd_rev : P_Q.reverse ∣ F_Z.reverse.map (Int.castRingHom ℚ) := by
    rcases hdvd with ⟨G, hG⟩
    have hrev := congrArg Polynomial.reverse hG
    rw [Polynomial.reverse_mul_of_domain,
      reverse_map_of_injective (Int.castRingHom ℚ) Int.cast_injective] at hrev
    exact ⟨G.reverse, hrev⟩
  obtain ⟨H, hH⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hF_rev_monic hdvd_rev
  rw [hP_rev_monic.leadingCoeff, Polynomial.C_1, mul_one,
    show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl] at hH
  have hmap_rev : (H.reverse).map (Int.castRingHom ℚ) = P_Q := by
    rw [← reverse_map_of_injective (Int.castRingHom ℚ) Int.cast_injective, hH]
    exact reverse_reverse_of_coeff_zero_ne_zero (by simp [hP0])
  refine ⟨H.reverse, ?_, hmap_rev⟩
  apply Int.cast_injective (α := ℚ)
  have hc := congrArg (fun r : Polynomial ℚ ↦ r.coeff 0) hmap_rev
  simpa [hP0] using hc

private lemma hasseWeilZeta_map_ratCastHom {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) (K : Type*) [Field K] [CharZero K] :
    a.hasseWeilZeta.map (Rat.castHom K) =
      PowerSeries.seqZeta (fun m ↦ (a.extensionPointCount m : K)) := by
  have hconst : PowerSeries.constantCoeff (a.hasseWeilZeta.map (Rat.castHom K)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, a.constantCoeff_hasseWeilZeta, map_one]
  refine (PowerSeries.logOf_inj hconst (PowerSeries.constantCoeff_seqZeta _)).mp ?_
  rw [PowerSeries.logOf_seqZeta, PowerSeries.logOf_eq_mk_iff hconst]
  have hmap := congrArg (PowerSeries.map (Rat.castHom K))
    ((PowerSeries.logOf_eq_mk_iff a.constantCoeff_hasseWeilZeta
      (fun m ↦ (a.extensionPointCount m : ℚ))).mp
      (by rw [a.hasseWeilZeta_def, PowerSeries.logOf_seqZeta]))
  rwa [map_mul, show (PowerSeries.mk fun n ↦
        (a.extensionPointCount (n + 1) : ℚ)).map (Rat.castHom K) =
      PowerSeries.mk fun n ↦ (a.extensionPointCount (n + 1) : K) by ext n; simp,
    show (PowerSeries.derivative a.hasseWeilZeta).map (Rat.castHom K) =
      PowerSeries.derivative (a.hasseWeilZeta.map (Rat.castHom K)) by
      ext n; simp [PowerSeries.coeff_derivative]] at hmap

end StandardAxiomsHelpers

/-! ### 2. Deligne's Weil Conjectures (`@[megatheorem_corollary]`) -/

/-- **Deligne's Weil Conjectures** for smooth proper varieties over finite fields:
- *Rationality*: B. Dwork, *On the rationality of the zeta function of an algebraic variety*,
  *Amer. J. Math.* **82** (1960), no. 3, 631–648, DOI `10.2307/2372974`.
- *Cohomological factorization & Poincaré duality*: A. Grothendieck, *Formule de Lefschetz et
  rationalité des fonctions $L$*, *Séminaire Bourbaki* **9** (1964/65), Exp. No. 279, 41–55;
  *Cohomologie $\ell$-adique et fonctions $L$* (SGA 5), LNM **589**, Springer-Verlag, 1977; and
  P. Deligne, *SGA 4, Tome 3*, Exp. XVIII, LNM **305**, 1973 & *Cohomologie étale* (SGA 4½),
  LNM **569**, 1977.
- *Riemann hypothesis (Deligne purity) & integrality*: P. Deligne, *La conjecture de Weil. I*,
  *Publ. Math. IHÉS* **43** (1974), 273–307, Théorème 1.6, DOI `10.1007/bf02684373`; N. M. Katz
  and W. Messing, *Some consequences of the Riemann hypothesis for varieties over finite fields*,
  *Invent. Math.* **23** (1974), 73–77, DOI `10.1007/bf01405203`; extended to arbitrary smooth
  proper schemes by P. Deligne, *La conjecture de Weil. II*, *Publ. Math. IHÉS* **52** (1980),
  137–252, Corollaire 3.3.9, DOI `10.1007/bf02684780`.

For every smooth proper morphism `a : X ⟶ Spec (.of k)` of pure relative dimension `d` over a
finite field `k`, there exist integral polynomials `P : Fin (2 * d + 1) → Polynomial ℤ` with
constant term `1` giving:
1. the rational factorization of `a.hasseWeilZeta`,
2. Deligne purity `‖ρ⁻¹‖ = (Nat.card k : ℝ) ^ ((i.1 : ℝ) / 2)` for every complex root `ρ` of
   `P i`, and
3. the Poincaré duality functional identity
   `(P i).reverse.comp (C (|k|^d) * X) = C (P i).leadingCoeff * P (2 * d - i)`. -/
@[megatheorem_corollary]
theorem deligne_weil_theorem
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ}
    (a : X ⟶ Spec (.of k)) [IsProper a] [SmoothOfRelativeDimension d a] :
    ∃ P : Fin (2 * d + 1) → Polynomial ℤ,
      (∀ i, (P i).coeff 0 = 1) ∧
      (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * d + 1) ↦ Even i.val),
          ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ)) * a.hasseWeilZeta =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * d + 1) ↦ Odd i.val),
          ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ) ∧
      (∀ (i : Fin (2 * d + 1)) (ρ : ℂ),
        ((P i).map (Int.castRingHom ℂ)).IsRoot ρ →
          ‖ρ⁻¹‖ = (Nat.card k : ℝ) ^ ((i.val : ℝ) / 2)) ∧
      (∀ i : Fin (2 * d + 1),
        (P i).reverse.comp (Polynomial.C ((Nat.card k : ℤ) ^ d) * Polynomial.X) =
          Polynomial.C (P i).leadingCoeff * P ⟨2 * d - i.val, by omega⟩) := by
  have : Smooth a := SmoothOfRelativeDimension.smooth (n := d) (f := a)
  obtain ⟨A_Z, B_Z, A₁, B₁, hAZ0, hBZ0, hA₁0, hB₁0, hcop, hdvdA, hdvdB, hzeta_Q⟩ :=
    exists_coprime_rat_zeta_of_dwork a
  obtain ⟨ℓ₀, hℓ₀_prime, hℓ₀⟩ := exists_prime_cast_ne_zero k
  have : Fact ℓ₀.Prime := ⟨hℓ₀_prime⟩
  let K₀ := AlgebraicClosure ℚ_[ℓ₀]
  obtain ⟨hfin, _, hpd, htrace⟩ :=
    PaperLib.AlgebraicGeometry.PerverseSheaves.grothendieck_lefschetz_poincare_duality
      (d := d) a ℓ₀ hℓ₀
  let P₀ : Fin (2 * d + 1) → Polynomial K₀ := fun i ↦
    let : FiniteDimensional K₀ ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ₀ i.val) :=
      hfin i.val
    (geometricFrobeniusEnd a ℓ₀ i.val).charpoly.reverse
  let evens := Finset.univ.filter (fun i : Fin (2 * d + 1) ↦ Even i.val)
  let odds := Finset.univ.filter (fun i : Fin (2 * d + 1) ↦ Odd i.val)
  let c : Fin (2 * d + 1) → ℕ → K₀ := fun i m ↦
    LinearMap.trace K₀ _ ((geometricFrobeniusEnd a ℓ₀ i.val) ^ m)
  have hP₀0 (i : Fin (2 * d + 1)) : (P₀ i).coeff 0 = 1 := by
    have := hfin i.val
    exact charpoly_reverse_coeff_zero _
  have hinv (i : Fin (2 * d + 1)) : PowerSeries.seqZeta (c i) * (P₀ i).toPowerSeries = 1 := by
    let : FiniteDimensional K₀ ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ₀ i.val) :=
      hfin i.val
    exact seqZeta_trace_pow_mul_charpoly_reverse (geometricFrobeniusEnd a ℓ₀ i.val)
  have hP₀_eq : ∀ (j : Fin (2 * d + 1))
      [FiniteDimensional K₀ ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ₀ j.val)],
      P₀ j = (geometricFrobeniusEnd a ℓ₀ j.val).charpoly.reverse :=
    fun j _ ↦ Polynomial.coe_injective (R := K₀) <|
      (PowerSeries.isUnit_seqZeta (c j)).mul_left_cancel
        ((hinv j).trans (seqZeta_trace_pow_mul_charpoly_reverse _).symm)
  have hzeta₀ : (∏ i ∈ evens, (P₀ i).toPowerSeries) * a.hasseWeilZeta.map (Rat.castHom K₀) =
      ∏ i ∈ odds, (P₀ i).toPowerSeries := by
    have hsum (m : ℕ) (hm : 1 ≤ m) :
        (a.extensionPointCount m : K₀) + ∑ i ∈ odds, c i m = ∑ i ∈ evens, c i m := by
      have h := htrace m hm
      change (a.extensionPointCount m : K₀) = ∑ i : Fin (2 * d + 1), (-1 : K₀) ^ i.val * c i m at h
      have hev : ∑ i ∈ evens, (-1 : K₀) ^ i.val * c i m = ∑ i ∈ evens, c i m :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2.neg_one_pow, one_mul]
      have hodd : ∑ i ∈ odds, (-1 : K₀) ^ i.val * c i m = -∑ i ∈ odds, c i m := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [(Finset.mem_filter.mp hi).2.neg_one_pow, neg_one_mul]
      rw [show (Finset.univ : Finset (Fin (2 * d + 1))) = evens ∪ odds by
          ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
            true_iff, evens, odds]; exact Nat.even_or_odd i.val,
        Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦
          (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp h2).2) (Finset.mem_filter.mp h1).2),
        hev, hodd] at h
      linear_combination h
    have hzeta_eq : a.hasseWeilZeta.map (Rat.castHom K₀) * ∏ i ∈ odds, PowerSeries.seqZeta (c i) =
        ∏ i ∈ evens, PowerSeries.seqZeta (c i) := by
      rw [hasseWeilZeta_map_ratCastHom, ← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_sum,
        ← PowerSeries.seqZeta_add_apply]
      exact PowerSeries.seqZeta_congr fun m hm ↦ hsum m (Nat.one_le_iff_ne_zero.mpr hm)
    have hprod (s : Finset (Fin (2 * d + 1))) :
        (∏ i ∈ s, PowerSeries.seqZeta (c i)) * (∏ i ∈ s, (P₀ i).toPowerSeries) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦ hinv i
    calc (∏ i ∈ evens, (P₀ i).toPowerSeries) * a.hasseWeilZeta.map (Rat.castHom K₀)
        = ((∏ i ∈ evens, (P₀ i).toPowerSeries) * a.hasseWeilZeta.map (Rat.castHom K₀)) *
            ((∏ i ∈ odds, PowerSeries.seqZeta (c i)) * (∏ i ∈ odds, (P₀ i).toPowerSeries)) := by
          rw [hprod odds, mul_one]
      _ = ((a.hasseWeilZeta.map (Rat.castHom K₀) * ∏ i ∈ odds, PowerSeries.seqZeta (c i)) *
            (∏ i ∈ evens, (P₀ i).toPowerSeries)) * (∏ i ∈ odds, (P₀ i).toPowerSeries) := by ring
      _ = ∏ i ∈ odds, (P₀ i).toPowerSeries := by rw [hzeta_eq, hprod evens, one_mul]
  have h_pure_of (ι : K₀ →+* ℂ) (j : Fin (2 * d + 1)) (ρ : ℂ) (hρ : ((P₀ j).map ι).IsRoot ρ) :
      ‖ρ⁻¹‖ = (Nat.card k : ℝ) ^ ((j.val : ℝ) / 2) := by
    obtain ⟨hfin_j, hpure_j⟩ := deligne_weil_purity_smooth_proper a ℓ₀ hℓ₀ ι j.val
    have : FiniteDimensional K₀ ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ₀ j.val) :=
      hfin_j
    rw [hP₀_eq j] at hρ
    exact reverse_charpoly_isRoot_norm_inv ι hpure_j hρ
  let E := (A₁ * B₁).SplittingField
  have hE_gal : IsGalois ℚ E :=
    { to_isSeparable := Algebra.IsSeparable.of_integral ℚ E
      to_normal := Normal.of_isSplittingField (A₁ * B₁) }
  let φK : E →ₐ[ℚ] K₀ := IsAlgClosed.lift
  let φC : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨ι₀, hι₀⟩ := exists_ringHom_algebraicClosure_padic_complex_comp_eq ℓ₀ E φK φC
  obtain ⟨hP₀_ev, hP₀_od⟩ := ellAdic_charpoly_prod_eq_rat_zeta a hA₁0 hB₁0 hcop hzeta_Q
    ι₀ hP₀0 hzeta₀ (h_pure_of ι₀)
  have hP₀_prodK {p : ℕ → Prop} [DecidablePred p] {C_Q : Polynomial ℚ}
      (hC : ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ p j.val), (P₀ j).map ι₀ =
        C_Q.map (algebraMap ℚ ℂ)) :
      ∏ j ∈ Finset.univ.filter (fun j : Fin (2 * d + 1) ↦ p j.val), P₀ j =
        C_Q.map (Rat.castHom K₀) :=
    Polynomial.map_injective ι₀ ι₀.injective <| by
      rw [Polynomial.map_prod, hC, Polynomial.map_map]; congr 1; ext x; simp
  have hP₀_evK := hP₀_prodK hP₀_ev
  have hP₀_odK := hP₀_prodK hP₀_od
  have hP₀_lifts (j : Fin (2 * d + 1)) : ∃ R : E[X], R.map φK.toRingHom = P₀ j := by
    have hP_rev_monic : (P₀ j).reverse.Monic := by
      rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff,
        Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by simp [hP₀0 j])), hP₀0 j]
    have hdvd_AB : P₀ j ∣ (A₁ * B₁).map (Rat.castHom K₀) := by
      rw [Polynomial.map_mul]
      rcases Nat.even_or_odd j.val with hj | hj
      · exact dvd_mul_of_dvd_right (by
          rw [← hP₀_evK]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)) _
      · exact dvd_mul_of_dvd_left (by
          rw [← hP₀_odK]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)) _
    have hAB_ne_K : (A₁ * B₁).map (Rat.castHom K₀) ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : K₀[X] ↦ p.coeff 0) h0
      rw [Polynomial.coeff_map, Polynomial.mul_coeff_zero, hA₁0, hB₁0, mul_one, map_one] at hc
      exact one_ne_zero hc
    have hroots_mem : ∀ ρ ∈ (P₀ j).reverse.roots, ρ ∈ φK.toRingHom.range := by
      intro ρ hρ
      have hρ_root := (Polynomial.mem_roots hP_rev_monic.ne_zero).mp hρ
      have hρ_ne : ρ ≠ 0 := fun h0 ↦ by
        rw [h0, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero,
          Polynomial.coeff_zero_reverse] at hρ_root
        exact Polynomial.leadingCoeff_ne_zero.mpr (fun h ↦ by
          have hc := hP₀0 j; rw [h, Polynomial.coeff_zero] at hc; exact zero_ne_one hc) hρ_root
      have : Invertible ρ⁻¹ := invertibleOfNonzero (inv_ne_zero hρ_ne)
      have hinv_root : (P₀ j).IsRoot ρ⁻¹ := by
        rw [Polynomial.IsRoot.def]
        have hev := Polynomial.eval₂_reflect_eq_zero_iff (RingHom.id K₀) ρ⁻¹ (P₀ j).natDegree
          (P₀ j) le_rfl
        rw [Polynomial.eval₂_id, Polynomial.eval₂_id, invOf_eq_inv, inv_inv] at hev
        change (P₀ j).reverse.eval ρ = 0 ↔ _ at hev
        exact hev.mp hρ_root
      have hmap_comp : ((A₁ * B₁).map (algebraMap ℚ E)).map φK.toRingHom =
          (A₁ * B₁).map (Rat.castHom K₀) := by rw [Polynomial.map_map]; congr 1; ext x; simp
      have hmem_map : ρ⁻¹ ∈ (((A₁ * B₁).map (algebraMap ℚ E)).roots).map φK.toRingHom := by
        rw [Polynomial.roots_map_of_injective_of_card_eq_natDegree φK.injective
          (Polynomial.IsSplittingField.splits E (A₁ * B₁)).natDegree_eq_card_roots.symm,
          hmap_comp]
        exact (Polynomial.mem_roots hAB_ne_K).mpr (Polynomial.IsRoot.dvd hinv_root hdvd_AB)
      rcases Multiset.mem_map.mp hmem_map with ⟨r, _, hr⟩
      exact ⟨r⁻¹, by rw [map_inv₀, hr, inv_inv]⟩
    obtain ⟨R_rev, hR_rev⟩ := (Polynomial.mem_lifts _).mp
      ((IsAlgClosed.splits (P₀ j).reverse).mem_lift_of_roots_mem_range hP_rev_monic φK.toRingHom
        hroots_mem)
    refine ⟨R_rev.reverse, ?_⟩
    rw [← reverse_map_of_injective φK.toRingHom φK.injective, hR_rev]
    exact reverse_reverse_of_coeff_zero_ne_zero (by simp [hP₀0 j])
  choose R hR_eq using hP₀_lifts
  have hR_fixed (j : Fin (2 * d + 1)) (σ : E ≃ₐ[ℚ] E) : R j = (R j).map σ.toRingHom := by
    obtain ⟨ι_σ, hι_σ⟩ :=
      exists_ringHom_algebraicClosure_padic_complex_comp_eq ℓ₀ E φK (φC.comp σ.toAlgHom)
    obtain ⟨hσ_ev, hσ_od⟩ := ellAdic_charpoly_prod_eq_rat_zeta a hA₁0 hB₁0 hcop hzeta_Q
      ι_σ hP₀0 hzeta₀ (h_pure_of ι_σ)
    have hmap_eq : (P₀ j).map ι₀ = (P₀ j).map ι_σ :=
      poly_eq_of_prod_eq_of_pure (Finite.one_lt_card (α := k))
        (fun m ↦ by simp [hP₀0 m]) (fun m ↦ by simp [hP₀0 m])
        (h_pure_of ι₀) (h_pure_of ι_σ)
        (hP₀_ev.trans hσ_ev.symm) (hP₀_od.trans hσ_od.symm) j
    refine Polynomial.map_injective φC.toRingHom φC.injective ?_
    calc (R j).map φC.toRingHom
        = (R j).map (ι₀.comp φK.toRingHom) := by congr 1; ext x; simp [hι₀ x]
      _ = (P₀ j).map ι₀ := by rw [← Polynomial.map_map, hR_eq j]
      _ = (P₀ j).map ι_σ := hmap_eq
      _ = (R j).map (ι_σ.comp φK.toRingHom) := by rw [← hR_eq j, Polynomial.map_map]
      _ = ((R j).map σ.toRingHom).map φC.toRingHom := by
            rw [Polynomial.map_map]; congr 1; ext x; simp [hι_σ x]
  have hP_Q_ex (j : Fin (2 * d + 1)) : ∃ P_Q : Polynomial ℚ, P_Q.map (algebraMap ℚ E) = R j := by
    refine (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr fun n ↦ ?_)
    refine (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := E)
      ((R j).coeff n)).mpr fun σ ↦ ?_
    have hc := congrArg (fun p : E[X] ↦ p.coeff n) (hR_fixed j σ)
    simpa [Polynomial.coeff_map] using hc.symm
  choose P_Q hP_Q_eq using hP_Q_ex
  have hP_Q0 (j : Fin (2 * d + 1)) : (P_Q j).coeff 0 = 1 := by
    have h1 := congrArg (fun p : K₀[X] ↦ p.coeff 0) (hR_eq j)
    rw [← hP_Q_eq j, Polynomial.map_map, Polynomial.coeff_map, hP₀0 j] at h1
    exact (φK.injective.comp (algebraMap ℚ E).injective) (by simpa using h1)
  have hP₀_rat (j : Fin (2 * d + 1)) : P₀ j = (P_Q j).map (Rat.castHom K₀) := by
    rw [← hR_eq j, ← hP_Q_eq j, Polynomial.map_map]; congr 1; ext x; simp
  have hP_Q_ev : (∏ j ∈ evens, P_Q j) = B₁ :=
    Polynomial.map_injective (Rat.castHom K₀) (Rat.castHom K₀).injective <| by
      rw [Polynomial.map_prod]; simpa only [← hP₀_rat] using hP₀_evK
  have hP_Q_od : (∏ j ∈ odds, P_Q j) = A₁ :=
    Polynomial.map_injective (Rat.castHom K₀) (Rat.castHom K₀).injective <| by
      rw [Polynomial.map_prod]; simpa only [← hP₀_rat] using hP₀_odK
  have hP_int (j : Fin (2 * d + 1)) :
      ∃ P : Polynomial ℤ, P.coeff 0 = 1 ∧ P.map (Int.castRingHom ℚ) = P_Q j := by
    rcases Nat.even_or_odd j.val with hj | hj
    · exact exists_int_poly_of_coeff_zero_one_of_dvd (hP_Q0 j) hBZ0 <| dvd_trans (by
        rw [← hP_Q_ev]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)) hdvdB
    · exact exists_int_poly_of_coeff_zero_one_of_dvd (hP_Q0 j) hAZ0 <| dvd_trans (by
        rw [← hP_Q_od]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)) hdvdA
  choose P hP0 hP_rat using hP_int
  have hP_K₀ (j : Fin (2 * d + 1)) : (P j).map (Int.castRingHom K₀) = P₀ j := by
    rw [hP₀_rat j, ← hP_rat j, Polynomial.map_map]
    exact congrArg (fun f ↦ (P j).map f) (RingHom.ext_int _ _)
  refine ⟨P, hP0, ?_, ?_, ?_⟩
  · have hcoe (s : Finset (Fin (2 * d + 1))) :
        (∏ i ∈ s, ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ)) =
          ((∏ i ∈ s, P_Q i : Polynomial ℚ) : PowerSeries ℚ) := by
      change (∏ i ∈ s, ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ)) =
        Polynomial.coeToPowerSeries.ringHom (∏ i ∈ s, P_Q i)
      rw [map_prod Polynomial.coeToPowerSeries.ringHom P_Q s]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hP_rat i]; rfl
    rw [hcoe evens, hcoe odds, hP_Q_ev, hP_Q_od]
    exact hzeta_Q
  · intro i ρ hρ
    have hmap : (P i).map (Int.castRingHom ℂ) = (P₀ i).map ι₀ := by
      rw [← hP_K₀ i, Polynomial.map_map]
      exact congrArg (fun f ↦ (P i).map f) (RingHom.ext_int _ _)
    rw [hmap] at hρ
    exact h_pure_of ι₀ i ρ hρ
  · intro i
    let j : Fin (2 * d + 1) := ⟨2 * d - i.val, by omega⟩
    obtain ⟨B, hB, hFG⟩ := hpd i
    have : FiniteDimensional K₀ ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ₀ i.val) :=
      hfin i.val
    have : FiniteDimensional K₀ ((geometricBaseChange a).EllAdicCohomologyAlgClosed ℓ₀ j.val) :=
      hfin j.val
    have hqd_ne : ((Nat.card k : K₀) ^ d) ≠ 0 :=
      pow_ne_zero d (Nat.cast_ne_zero.mpr (Nat.card_pos (α := k)).ne')
    have hfun := charpoly_reverse_poincare_functional_eq hqd_ne B hB hFG
    rw [← hP₀_eq i, ← hP₀_eq j, ← hP_K₀ i, ← hP_K₀ j] at hfun
    apply Polynomial.map_injective (Int.castRingHom K₀) Int.cast_injective
    have hmap_lhs :
        ((P i).reverse.comp (Polynomial.C ((Nat.card k : ℤ) ^ d) * Polynomial.X)).map
            (Int.castRingHom K₀) =
          ((P i).map (Int.castRingHom K₀)).reverse.comp
            (Polynomial.C ((Nat.card k : K₀) ^ d) * Polynomial.X) := by
      rw [Polynomial.map_comp, reverse_map_of_injective _ Int.cast_injective,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_pow, map_natCast]
    have hmap_rhs :
        (Polynomial.C (P i).leadingCoeff * P j).map (Int.castRingHom K₀) =
          Polynomial.C ((P i).map (Int.castRingHom K₀)).leadingCoeff *
            (P j).map (Int.castRingHom K₀) := by
      rw [Polynomial.map_mul, Polynomial.map_C,
        Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
    exact hmap_lhs.trans (hfun.trans hmap_rhs.symm)

/-! ### 3. Proved `@[megatheorem_corollary]` consequences -/

/-- **Poincaré duality Betti-number symmetry** deduced from `deligne_weil_theorem`: the
characteristic polynomials `P i` satisfy `(P (2 * d - i)).natDegree = (P i).natDegree` for all
`i : Fin (2 * d + 1)`. -/
@[megatheorem_corollary]
theorem deligne_weil_poincare_betti_symmetry
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ}
    (a : X ⟶ Spec (.of k)) [IsProper a] [SmoothOfRelativeDimension d a] :
    ∃ P : Fin (2 * d + 1) → Polynomial ℤ,
      (∀ i, (P i).coeff 0 = 1) ∧
      (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * d + 1) ↦ Even i.val),
          ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ)) * a.hasseWeilZeta =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * d + 1) ↦ Odd i.val),
          ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ) ∧
      (∀ (i : Fin (2 * d + 1)) (ρ : ℂ),
        ((P i).map (Int.castRingHom ℂ)).IsRoot ρ →
          ‖ρ⁻¹‖ = (Nat.card k : ℝ) ^ ((i.val : ℝ) / 2)) ∧
      (∀ i : Fin (2 * d + 1),
        (P i).reverse.comp (Polynomial.C ((Nat.card k : ℤ) ^ d) * Polynomial.X) =
          Polynomial.C (P i).leadingCoeff * P ⟨2 * d - i.val, by omega⟩) ∧
      (∀ i : Fin (2 * d + 1), (P ⟨2 * d - i.val, by omega⟩).natDegree = (P i).natDegree) := by
  obtain ⟨P, h0, hrat, hpure, hpd⟩ := deligne_weil_theorem (d := d) a
  have hcard_ne : ((Nat.card k : ℤ) ^ d) ≠ 0 := by
    have hk : 0 < Nat.card k := Nat.card_pos; exact pow_ne_zero d (by omega)
  exact ⟨P, h0, hrat, hpure, hpd, fun i ↦ natDegree_eq_of_reverse_comp_eq (h0 i) hcard_ne (hpd i)⟩

/-- **Complex reciprocal-root factorization and Grothendieck–Lefschetz trace formula** deduced from
`deligne_weil_theorem`: each `P i` factors over `ℂ` as `∏_{z ∈ α i} (1 - z X)` with
`(α i).card = (P i).natDegree` and `‖z‖ = |k|^(i / 2)`, and for every `m ≥ 1`,
`(a.extensionPointCount m : ℂ) = ∑ i, (-1)^i * ∑_{z ∈ α i} z^m`. -/
@[megatheorem_corollary]
theorem deligne_weil_complex_factorization_and_trace
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ}
    (a : X ⟶ Spec (.of k)) [IsProper a] [SmoothOfRelativeDimension d a] :
    ∃ (P : Fin (2 * d + 1) → Polynomial ℤ) (α : Fin (2 * d + 1) → Multiset ℂ),
      (∀ i : Fin (2 * d + 1), (P ⟨2 * d - i.val, by omega⟩).natDegree = (P i).natDegree) ∧
      (∀ i : Fin (2 * d + 1), (α i).card = (P i).natDegree) ∧
      (∀ (i : Fin (2 * d + 1)), ∀ z ∈ α i, ‖z‖ = (Nat.card k : ℝ) ^ ((i.val : ℝ) / 2)) ∧
      (∀ i : Fin (2 * d + 1),
        (P i).map (Int.castRingHom ℂ) =
          ((α i).map fun z ↦ 1 - Polynomial.C z * Polynomial.X).prod) ∧
      (∀ m : ℕ, 1 ≤ m →
        (a.extensionPointCount m : ℂ) =
          ∑ i : Fin (2 * d + 1), (-1 : ℂ) ^ i.val * ((α i).map fun z ↦ z ^ m).sum) := by
  obtain ⟨P, h0, hrat, hpure, _, hbetti⟩ := deligne_weil_poincare_betti_symmetry (d := d) a
  let α : Fin (2 * d + 1) → Multiset ℂ := fun i ↦
    ((P i).map (Int.castRingHom ℂ)).roots.map Inv.inv
  have hfac (i : Fin (2 * d + 1)) := complex_factorization_of_coeff_zero_eq_one (P i) (h0 i)
  have hcard (i : Fin (2 * d + 1)) : (α i).card = (P i).natDegree := (hfac i).1
  have hnorm (i : Fin (2 * d + 1)) (z : ℂ) (hz : z ∈ α i) :
      ‖z‖ = (Nat.card k : ℝ) ^ ((i.val : ℝ) / 2) := by
    obtain ⟨ρ, hρ, rfl⟩ := (hfac i).2.1 z hz; exact hpure i ρ hρ
  have hpoly (i : Fin (2 * d + 1)) :
      (P i).map (Int.castRingHom ℂ) =
        ((α i).map fun z ↦ 1 - Polynomial.C z * Polynomial.X).prod := (hfac i).2.2
  refine ⟨P, α, hbetti, hcard, hnorm, hpoly, fun m hm ↦ ?_⟩
  let evens := Finset.univ.filter (fun i : Fin (2 * d + 1) ↦ Even i.val)
  let odds := Finset.univ.filter (fun i : Fin (2 * d + 1) ↦ Odd i.val)
  let Pc : Fin (2 * d + 1) → ℂ⟦X⟧ := fun i ↦
    (((P i).map (Int.castRingHom ℂ) : Polynomial ℂ) : PowerSeries ℂ)
  let Zc : ℂ⟦X⟧ := a.hasseWeilZeta.map (algebraMap ℚ ℂ)
  have hPc_const (i : Fin (2 * d + 1)) : PowerSeries.constantCoeff (Pc i) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [Pc, h0 i]
  have hZc_const : PowerSeries.constantCoeff Zc = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, a.constantCoeff_hasseWeilZeta, map_one]
  have hratC : (∏ i ∈ evens, Pc i) * Zc = ∏ i ∈ odds, Pc i := by
    have hmap := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) hrat
    rw [map_mul, map_prod, map_prod] at hmap
    have hcong (s : Finset (Fin (2 * d + 1))) :
        (∏ i ∈ s, ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ).map (algebraMap ℚ ℂ)) =
          ∏ i ∈ s, Pc i := Finset.prod_congr rfl fun i _ ↦ polynomial_coe_map_rat_complex (P i)
    rwa [hcong, hcong] at hmap
  have hev_const : PowerSeries.constantCoeff (∏ i ∈ evens, Pc i) = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one fun i _ ↦ hPc_const i
  have hlog_eq :
      (∑ i ∈ evens, PowerSeries.logOf (Pc i)) + PowerSeries.logOf Zc =
        ∑ i ∈ odds, PowerSeries.logOf (Pc i) := by
    have h := congrArg PowerSeries.logOf hratC
    rwa [PowerSeries.logOf_mul hev_const hZc_const,
      logOf_finset_prod evens Pc fun i _ ↦ hPc_const i,
      logOf_finset_prod odds Pc fun i _ ↦ hPc_const i] at h
  have hlogPc (i : Fin (2 * d + 1)) :
      PowerSeries.logOf (Pc i) =
        PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • -((α i).map fun z ↦ z ^ n).sum := by
    have hcoe : Pc i = ((α i).map fun z ↦ (1 - PowerSeries.C z * PowerSeries.X : ℂ⟦X⟧)).prod := by
      change Polynomial.coeToPowerSeries.ringHom ((P i).map (Int.castRingHom ℂ)) = _
      rw [hpoly i, map_multiset_prod, Multiset.map_map]
      congr 1; exact Multiset.map_congr rfl fun z _ ↦ by simp
    rw [hcoe]; exact logOf_multiset_one_sub_C_mul_X (α i)
  have hlogZc :
      PowerSeries.logOf Zc =
        PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • (a.extensionPointCount n : ℂ) := by
    have hlogQ : PowerSeries.logOf a.hasseWeilZeta =
        PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • (a.extensionPointCount n : ℚ) := by
      rw [a.hasseWeilZeta_def, PowerSeries.logOf_seqZeta]
    simpa using logOf_map_rat_complex a.hasseWeilZeta a.constantCoeff_hasseWeilZeta
      (fun n ↦ (a.extensionPointCount n : ℚ)) hlogQ
  have hcoeff := congrArg (PowerSeries.coeff m) hlog_eq
  simp only [map_add, map_sum, hlogPc, hlogZc, PowerSeries.coeff_mk] at hcoeff
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul := congrArg (fun x : ℂ ↦ (m : ℂ) * x) hcoeff
  simp only [mul_add, Finset.mul_sum, Algebra.smul_def, map_inv₀, map_natCast] at hmul
  have hcancel (x : ℂ) : (m : ℂ) * ((m : ℂ)⁻¹ * x) = x := by
    rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
  simp only [hcancel, Finset.sum_neg_distrib] at hmul
  have hsplit :
      ∑ i : Fin (2 * d + 1), (-1 : ℂ) ^ i.val * ((α i).map fun z ↦ z ^ m).sum =
        (∑ i ∈ evens, ((α i).map fun z ↦ z ^ m).sum) -
          ∑ i ∈ odds, ((α i).map fun z ↦ z ^ m).sum := by
    have hunion : (Finset.univ : Finset (Fin (2 * d + 1))) = evens ∪ odds := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
        evens, odds]
      exact Nat.even_or_odd i.val
    have hdisj : Disjoint evens odds := Finset.disjoint_left.mpr fun i hev hodd ↦
      (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hodd).2) (Finset.mem_filter.mp hev).2
    rw [hunion, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2.neg_one_pow, one_mul]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2.neg_one_pow, neg_one_mul]
  rw [hsplit]
  linear_combination hmul

/-- **Deligne point-count bound** deduced from `deligne_weil_theorem`: there exist symmetric
Betti numbers `b : Fin (2 * d + 1) → ℕ` (`b (2 * d - i) = b i`) such that for all `m ≥ 1`,
`(a.extensionPointCount m : ℝ) ≤ ∑ i, b i * |k| ^ (m * i / 2)`. -/
@[megatheorem_corollary]
theorem deligne_weil_point_count_bound
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ}
    (a : X ⟶ Spec (.of k)) [IsProper a] [SmoothOfRelativeDimension d a] :
    ∃ b : Fin (2 * d + 1) → ℕ,
      (∀ i : Fin (2 * d + 1), b ⟨2 * d - i.val, by omega⟩ = b i) ∧
      (∀ m : ℕ, 1 ≤ m →
        (a.extensionPointCount m : ℝ) ≤
          ∑ i : Fin (2 * d + 1), (b i : ℝ) * (Nat.card k : ℝ) ^ ((m * i.val : ℝ) / 2)) := by
  obtain ⟨P, α, hbetti, hcard, hnorm, _, htrace⟩ :=
    deligne_weil_complex_factorization_and_trace (d := d) a
  refine ⟨fun i ↦ (P i).natDegree, hbetti, fun m hm ↦ ?_⟩
  rw [show (a.extensionPointCount m : ℝ) = ‖(a.extensionPointCount m : ℂ)‖ from
    (Complex.norm_natCast _).symm, htrace m hm]
  calc
    ‖∑ i : Fin (2 * d + 1), (-1 : ℂ) ^ i.val * ((α i).map fun z ↦ z ^ m).sum‖
        ≤ ∑ i : Fin (2 * d + 1), ‖(-1 : ℂ) ^ i.val * ((α i).map fun z ↦ z ^ m).sum‖ :=
          norm_sum_le _ _
    _ = ∑ i : Fin (2 * d + 1), ‖((α i).map fun z ↦ z ^ m).sum‖ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    _ ≤ ∑ i : Fin (2 * d +
      1), ((P i).natDegree : ℝ) * (Nat.card k : ℝ) ^ ((m * i.val : ℝ) / 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hms : ‖((α i).map fun z ↦ z ^ m).sum‖ ≤ ((α i).map fun z ↦ ‖z ^ m‖).sum := by
            simpa [Multiset.map_map] using norm_multiset_sum_le ((α i).map fun z ↦ z ^ m)
          have hconst :
              ((α i).map fun z ↦ ‖z ^ m‖) =
                Multiset.replicate (α i).card ((Nat.card k : ℝ) ^ ((m * i.val : ℝ) / 2)) := by
            rw [Multiset.eq_replicate]
            refine ⟨Multiset.card_map _ _, fun r hr ↦ ?_⟩
            rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
            rw [norm_pow, hnorm i z hz, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
            congr 1; ring
          rwa [hconst, Multiset.sum_replicate, nsmul_eq_mul, hcard i] at hms

/-- **Deligne point-count bound over arbitrary finite extensions `L / k`**: for every degree-`m`
extension `L` of `k` (`1 ≤ m`), the `L`-rational point count satisfies
`(a.numberOfRationalPoints L : ℝ) ≤ ∑ i, b i * |k| ^ (m * i / 2)` with symmetric Betti numbers
`b (2 * d - i) = b i`. -/
@[megatheorem_corollary]
theorem deligne_weil_point_count_bound_of_finrank
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ}
    (a : X ⟶ Spec (.of k)) [IsProper a] [SmoothOfRelativeDimension d a] :
    ∃ b : Fin (2 * d + 1) → ℕ,
      (∀ i : Fin (2 * d + 1), b ⟨2 * d - i.val, by omega⟩ = b i) ∧
      (∀ (m : ℕ) (L : Type u) [Field L] [Algebra k L],
        1 ≤ m → Module.finrank k L = m →
          (a.numberOfRationalPoints L : ℝ) ≤
            ∑ i : Fin (2 * d + 1), (b i : ℝ) * (Nat.card k : ℝ) ^ ((m * i.val : ℝ) / 2)) := by
  obtain ⟨b, hsym, hbound⟩ := deligne_weil_point_count_bound (d := d) a
  refine ⟨b, hsym, fun m L _ _ hm hdeg ↦ ?_⟩
  rw [a.numberOfRationalPoints_eq_extensionPointCount L hdeg (by omega)]
  exact hbound m hm

/-! ### 4. Base-case (under standard Lean axioms) witnesses (`Spec k` and `ℙ^n_k`) -/

section BaseCases

/-- **Base case (under standard Lean axioms) (`d = 0`, `Spec k`)**: the identity morphism `𝟙 (Spec
(.of k))` satisfies
the exact conclusion of `deligne_weil_theorem` at `d = 0` without using any megatheorem. -/
theorem deligne_weil_base_case_spec_field (k : Type u) [Field k] [Finite k] :
    ∃ P : Fin (2 * 0 + 1) → Polynomial ℤ,
      (∀ i, (P i).coeff 0 = 1) ∧
      (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * 0 + 1) ↦ Even i.val),
          ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ)) *
          (𝟙 (Spec (.of k)) : Spec (.of k) ⟶ Spec (.of k)).hasseWeilZeta =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * 0 + 1) ↦ Odd i.val),
          ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ) ∧
      (∀ (i : Fin (2 * 0 + 1)) (ρ : ℂ),
        ((P i).map (Int.castRingHom ℂ)).IsRoot ρ →
          ‖ρ⁻¹‖ = (Nat.card k : ℝ) ^ ((i.val : ℝ) / 2)) ∧
      (∀ i : Fin (2 * 0 + 1),
        (P i).reverse.comp (Polynomial.C ((Nat.card k : ℤ) ^ 0) * Polynomial.X) =
          Polynomial.C (P i).leadingCoeff * P ⟨2 * 0 - i.val, by omega⟩) := by
  refine ⟨fun _ ↦ 1 - Polynomial.X, fun _ ↦ by simp, ?_, ?_, ?_⟩
  · have hev : Finset.univ.filter (fun i : Fin 1 ↦ Even i.val) = {0} := by decide
    have hodd : Finset.univ.filter (fun i : Fin 1 ↦ Odd i.val) = ∅ := by decide
    rw [hev, hodd, Finset.prod_singleton, Finset.prod_empty]
    simpa [mul_comm] using Scheme.Hom.hasseWeilZeta_id_mul_one_sub_X (F := k)
  · intro i ρ hρ
    fin_cases i
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_eq_zero] at hρ
    rw [← hρ]; simp
  · intro i
    fin_cases i
    have hrev : (1 - Polynomial.X : Polynomial ℤ).reverse = Polynomial.X - 1 := by
      simpa using one_sub_C_mul_X_reverse 1 one_ne_zero
    have hlc : (1 - Polynomial.X : Polynomial ℤ).leadingCoeff = -1 := by
      simpa using one_sub_C_mul_X_leadingCoeff 1 one_ne_zero
    rw [hrev, hlc]; simp

/-- The `L`-rational point count of `projectiveSpace k n ↘ Spec (.of k)` over any finite extension
`L / k` is `∑ i ∈ Finset.range (n + 1), (Nat.card L) ^ i`. -/
theorem numberOfRationalPoints_projectiveSpace (k L : Type u) [Field k] [Field L] [Finite L]
    [Algebra k L] (n : ℕ) :
    (projectiveSpace k n ↘ Spec (.of k)).numberOfRationalPoints L =
      ∑ i ∈ Finset.range (n + 1), (Nat.card L) ^ i := by
  let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun k (Fin (n + 1)))
  have he : e.hom ≫ (projectiveSpace k n ↘ Spec (.of k)) =
      TauCeti.SymmetricAlgebra.projToSpec k (Fin (n + 1) → k) := by
    rw [← TauCeti.SymmetricAlgebra.over_eq_projToSpec]
    exact comp_over e.hom (Spec (.of k))
  rw [← Scheme.Hom.numberOfRationalPoints_eq_of_iso L e he,
    TauCeti.SymmetricAlgebra.numberOfRationalPoints_projToSpec L, Module.finrank_fin_fun]

/-- Rationality of the Hasse–Weil zeta series of projective `n`-space over a finite field `k`:
`(∏ i ∈ Finset.range (n + 1), (1 - C (|k|^i) * X)) * Z(ℙ^n_k / k, X) = 1`. -/
theorem hasseWeilZeta_projectiveSpace (k : Type u) [Field k] [Finite k] (n : ℕ) :
    (∏ i ∈ Finset.range (n + 1),
        (1 - PowerSeries.C ((Nat.card k : ℚ) ^ i) * PowerSeries.X)) *
      (projectiveSpace k n ↘ Spec (.of k)).hasseWeilZeta = 1 := by
  let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun k (Fin (n + 1)))
  have he : e.hom ≫ (projectiveSpace k n ↘ Spec (.of k)) =
      TauCeti.SymmetricAlgebra.projToSpec k (Fin (n + 1) → k) := by
    rw [← TauCeti.SymmetricAlgebra.over_eq_projToSpec]
    exact comp_over e.hom (Spec (.of k))
  rw [← Scheme.Hom.hasseWeilZeta_eq_of_iso e he, mul_comm]
  simpa [Module.finrank_fin_fun] using
    TauCeti.SymmetricAlgebra.hasseWeilZeta_projToSpec_mul_prod k (Fin (n + 1) → k)

/-- **Base case (under standard Lean axioms) (`d = n`, `ℙ^n_k` for all `n : ℕ`)**: projective
`n`-space
`projectiveSpace k n ↘ Spec (.of k)` satisfies the exact conclusion of `deligne_weil_theorem`
for every `n : ℕ` without using any megatheorem. -/
theorem deligne_weil_base_case_projectiveSpace (k : Type u) [Field k] [Finite k] (n : ℕ) :
    ∃ P : Fin (2 * n + 1) → Polynomial ℤ,
      (∀ i, (P i).coeff 0 = 1) ∧
      (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) ↦ Even i.val),
          ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ)) *
          (projectiveSpace k n ↘ Spec (.of k)).hasseWeilZeta =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) ↦ Odd i.val),
          ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ) ∧
      (∀ (i : Fin (2 * n + 1)) (ρ : ℂ),
        ((P i).map (Int.castRingHom ℂ)).IsRoot ρ →
          ‖ρ⁻¹‖ = (Nat.card k : ℝ) ^ ((i.val : ℝ) / 2)) ∧
      (∀ i : Fin (2 * n + 1),
        (P i).reverse.comp (Polynomial.C ((Nat.card k : ℤ) ^ n) * Polynomial.X) =
          Polynomial.C (P i).leadingCoeff * P ⟨2 * n - i.val, by omega⟩) := by
  classical
  let q : ℕ := Nat.card k
  have hq_pos : 0 < q := Nat.card_pos
  let P : Fin (2 * n + 1) → Polynomial ℤ := fun i ↦
    if Even i.val then 1 - Polynomial.C ((q : ℤ) ^ (i.val / 2)) * Polynomial.X else 1
  refine ⟨P, fun i ↦ by dsimp only [P]; split_ifs <;> simp, ?_, ?_, ?_⟩
  · have hodd_prod :
        (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) ↦ Odd i.val),
          ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        simp [P, Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hi).2]
    have hev_prod :
        (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) ↦ Even i.val),
          ((P i).map (Int.castRingHom ℚ) : PowerSeries ℚ)) =
          ∏ r ∈ Finset.range (n + 1), (1 - PowerSeries.C ((q : ℚ) ^ r) * PowerSeries.X) := by
      refine (Finset.prod_bij (fun (r : ℕ) (hr : r ∈ Finset.range (n + 1)) ↦
          (⟨2 * r, by rw [Finset.mem_range] at hr; omega⟩ : Fin (2 * n + 1))) ?_ ?_ ?_ ?_).symm
      · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, by dsimp only; omega⟩⟩
      · intro r₁ _ r₂ _ h; have := congrArg Fin.val h; dsimp only at this; omega
      · intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨r, hr⟩
        refine ⟨r, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
        change 2 * r = i.val; omega
      · intro r hr
        have hev : Even (2 * r) := ⟨r, by omega⟩
        have hlt : 2 * r < 2 * n + 1 := by have := Finset.mem_range.mp hr; omega
        have hPr : P ⟨2 * r, hlt⟩ = 1 - Polynomial.C ((q : ℤ) ^ r) * Polynomial.X := by
          simp [P, hev, Nat.mul_div_right r (by decide : 0 < 2)]
        rw [hPr, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_X, eq_intCast, Int.cast_pow, Int.cast_natCast, Polynomial.coe_sub,
          Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    rw [hodd_prod, hev_prod]
    exact hasseWeilZeta_projectiveSpace k n
  · intro i ρ hρ
    dsimp only [P] at hρ
    split_ifs at hρ with hev
    · rcases hev with ⟨r, hr⟩
      have hdiv : i.val / 2 = r := by omega
      rw [hdiv] at hρ
      have hρ' : (1 : ℂ) = (q : ℂ) ^ r * ρ := by
        simpa [Polynomial.IsRoot.def] using
          sub_eq_zero.mp (by simpa [Polynomial.IsRoot.def] using hρ)
      have hρ0 : ρ ≠ 0 := fun h0 ↦ by simp [h0] at hρ'
      have hinv : ρ⁻¹ = (q : ℂ) ^ r := by
        apply mul_left_cancel₀ hρ0; rw [mul_inv_cancel₀ hρ0, mul_comm, ← hρ']
      rw [hinv, norm_pow, Complex.norm_natCast]
      have hexp : (i.val : ℝ) / 2 = (r : ℝ) := by
        have hi : (i.val : ℝ) = 2 * (r : ℝ) := by exact_mod_cast (show i.val = 2 * r by omega)
        linarith
      rw [hexp, Real.rpow_natCast]
    · simp at hρ
  · intro i
    have hev_iff : Even (2 * n - i.val) ↔ Even i.val := by
      rw [Nat.even_sub (by omega : i.val ≤ 2 * n)]; simp [even_two]
    dsimp only [P]
    by_cases hev : Even i.val
    · have hev' : Even (2 * n - i.val) := hev_iff.mpr hev
      simp only [hev, hev', ↓reduceIte]
      rcases hev with ⟨r, hr⟩
      have hrn : r ≤ n := by omega
      have hdiv1 : i.val / 2 = r := by omega
      have hdiv2 : (2 * n - i.val) / 2 = n - r := by omega
      rw [hdiv1, hdiv2]
      have hqr_ne : ((q : ℤ) ^ r) ≠ 0 := pow_ne_zero r (by omega)
      rw [one_sub_C_mul_X_reverse ((q : ℤ) ^ r) hqr_ne,
        one_sub_C_mul_X_leadingCoeff ((q : ℤ) ^ r) hqr_ne,
        Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub, mul_one,
        ← mul_assoc, ← map_mul, neg_mul, ← pow_add, Nat.add_sub_of_le hrn]
      simp only [q, map_neg]; ring
    · have hev' : ¬ Even (2 * n - i.val) := fun h ↦ hev (hev_iff.mp h)
      simp only [hev, hev', ↓reduceIte]
      have hrev1 : (1 : Polynomial ℤ).reverse = 1 := by simpa using Polynomial.reverse_C (1 : ℤ)
      rw [hrev1]; simp

end BaseCases

end AlgebraicGeometry
