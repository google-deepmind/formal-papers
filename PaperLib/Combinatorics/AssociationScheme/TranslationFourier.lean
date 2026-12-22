module

public import PaperLib.Combinatorics.AssociationScheme.Delsarte
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Algebra.BigOperators.Intervals

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation Association Schemes via Bicharacters, Eigenmatrix Transfer, and $q$-Binomial Bounds

This module develops three reusable tools in the theory of finite association schemes on top of
`PaperLib.Combinatorics.AssociationScheme.Delsarte` and
`PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial`:

1. **Unconditional translation scheme builders**:
   - `AssociationScheme.bichar_star_eq_neg`: automatic unitarity $\overline{\chi(a, b)} =
     \chi(-a, b)$ of any additive bicharacter on a finite additive abelian group.
   - `AssociationScheme.isSymmAssociationScheme_translationScheme_of_bichar` and
     `AssociationScheme.isFormallySelfDual_translationScheme_of_bichar`: proving directly that a
     class partition admitting a symmetric nondegenerate bicharacter with class-constant sums $P$
     forms a symmetric, formally self-dual association scheme with $P = Q$.
   - `AssociationScheme.isSymmAssociationScheme_translationScheme_of_equiv`: proving that a class
     partition admitting transitive class-preserving additive automorphisms forms a symmetric
     association scheme without constructing a bicharacter first.
2. **Eigenmatrix and intersection-parameter transfer (`P`/`Q`/intersection-number engine)**:
   - Equality of first eigenmatrices (with shared distinguished index) implies equality of
     valencies, vertex counts, multiplicities, second eigenmatrices, intersection matrices, and
     intersection numbers.
   - Conversely, equality of intersection numbers implies equality of valencies, vertex counts,
     intersection matrices, commutativity, and existence of a matching primitive idempotent basis
     with identical first eigenmatrix, multiplicities, second eigenmatrix, and formal
     self-duality.
3. **Delsarte--Goethals $q$-binomial eigenmatrices, $q$-binomial inversion, and Singleton bounds**:
   - Ring-theoretic $q$-binomial identities (`qBinom_absorption_ring`,
     `qBinom_absorption_left_ring`, `qBinom_mul_qBinom`, `qBinom_mul_qBinom_symm`,
     `qBinom_alt_prod`, `qBinom_inversion`), positivity over $\mathbb{R}$
     (`qBinom_nonneg_of_nonneg`, `qBinom_pos_of_nonneg`, `qBinom_pos_of_one_le`), and the
     Delsarte--Goethals matrix `delsarteMatrixP` with its $q$-binomial summation identity
     `delsarteMatrixP_qBinom_sum`.
   - General Delsarte--Goethals Singleton upper bound (`AssociationScheme.delsarte_singleton_bound`)
     and exact inner-distribution determination at equality
     (`AssociationScheme.innerDist_eq_of_delsarte_singleton_eq`) for any formally self-dual
     scheme whose first eigenmatrix is `delsarteMatrixP b c n`.
4. **Concrete witnesses**: nontrivial translation schemes on $(\mathbb{Z}/2\mathbb{Z})^2$ and
   $\mathbb{Z}/3\mathbb{Z}$, parameter transfer with `cycleFourSchemeAdj`, Singleton-equality
   inner distribution on $(\mathbb{Z}/2\mathbb{Z})^2$, and `delsarteMatrixP` identities at
   $n = 2, b = 4, c = 8$.

## Main declarations

* `AssociationScheme.bichar_star_eq_neg`,
  `AssociationScheme.isSymmAssociationScheme_translationScheme_of_bichar`,
  `AssociationScheme.isFormallySelfDual_translationScheme_of_bichar`,
  `AssociationScheme.isSymmAssociationScheme_translationScheme_of_equiv`.
* `AssociationScheme.valency_eq_of_firstEigenmatrix_eq`,
  `AssociationScheme.card_eq_of_firstEigenmatrix_eq`,
  `AssociationScheme.multiplicity_eq_of_firstEigenmatrix_eq`,
  `AssociationScheme.secondEigenmatrix_eq_of_firstEigenmatrix_eq`,
  `AssociationScheme.intersectionMatrix_eq_of_firstEigenmatrix_eq`,
  `AssociationScheme.intersectionNumber_eq_of_firstEigenmatrix_eq`.
* `AssociationScheme.valency_eq_of_intersectionNumber_eq`,
  `AssociationScheme.card_eq_of_intersectionNumber_eq`,
  `AssociationScheme.intersectionMatrix_eq_of_intersectionNumber_eq`,
  `AssociationScheme.isCommAssociationScheme_of_intersectionNumber_eq`,
  `AssociationScheme.exists_primitiveIdempotentBasis_of_intersectionNumber_eq`,
  `AssociationScheme.exists_formallySelfDual_of_intersectionNumber_eq`.
* `AssociationScheme.qBinom_absorption_ring`, `AssociationScheme.qBinom_absorption_left_ring`,
  `AssociationScheme.qBinom_mul_qBinom`, `AssociationScheme.qBinom_mul_qBinom_symm`,
  `AssociationScheme.qBinom_alt_prod`, `AssociationScheme.sum_neg_one_pow_sub_mul_qBinom`,
  `AssociationScheme.sum_neg_one_pow_mul_qBinom`, `AssociationScheme.qBinom_inversion`,
  `AssociationScheme.qBinom_nonneg_of_nonneg`, `AssociationScheme.qBinom_pos_of_nonneg`,
  `AssociationScheme.qBinom_pos_of_one_le`.
* `AssociationScheme.delsarteMatrixP`, `AssociationScheme.delsarteMatrixP_def`,
  `AssociationScheme.delsarteMatrixP_zero_right`, `AssociationScheme.delsarteMatrixP_zero_left`,
  `RingHom.map_delsarteMatrixP`, `AssociationScheme.delsarteMatrixP_qBinom_sum`.
* `AssociationScheme.delsarte_qBinom_macWilliams_sum_eq`,
  `AssociationScheme.delsarte_singleton_bound`,
  `AssociationScheme.macWilliamsTransform_eq_zero_of_delsarte_singleton_eq`,
  `AssociationScheme.innerDist_eq_of_delsarte_singleton_eq`.

## References

* Xiaogang Liu, Yuan Luo, *The weight distributions of some cyclic codes with three or four
  nonzeros over F3*, arXiv:1302.0394 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped Matrix Polynomial

section TranslationSchemeBuilders

namespace AssociationScheme

private lemma bichar_nsmul {G : Type*} [AddCommGroup G] {χ : G → G → ℂ}
    (hzero : ∀ y, χ 0 y = 1) (hadd : ∀ a b y, χ (a + b) y = χ a y * χ b y)
    (n : ℕ) (a b : G) : χ (n • a) b = (χ a b) ^ n := by
  induction n with
  | zero => simp [hzero]
  | succ n ih => rw [succ_nsmul, hadd, ih, pow_succ]

/-- Any additive bicharacter on a finite additive abelian group automatically takes root-of-unity
values, hence satisfies the unitary conjugation identity $\overline{\chi(a, b)} = \chi(-a, b)$. -/
lemma bichar_star_eq_neg {G : Type*} [AddCommGroup G] [Finite G] {χ : G → G → ℂ}
    (hzero : ∀ y, χ 0 y = 1) (hadd : ∀ a b y, χ (a + b) y = χ a y * χ b y) (a b : G) :
    star (χ a b) = χ (-a) b := by
  let _ := Fintype.ofFinite G
  have hcard_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
  have hpow : (χ a b) ^ Fintype.card G = 1 := by
    rw [← bichar_nsmul hzero hadd, card_nsmul_eq_zero, hzero]
  have hnorm_pow : ‖χ a b‖ ^ Fintype.card G = 1 := by rw [← norm_pow, hpow, norm_one]
  have hnorm : ‖χ a b‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg (χ a b)) hcard_pos.ne').mp hnorm_pow
  have hmul_star : χ a b * star (χ a b) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
      Complex.ofReal_one]
  have hmul_neg : χ a b * χ (-a) b = 1 := by rw [← hadd, add_neg_cancel, hzero]
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hmul_neg) (hmul_star.trans hmul_neg.symm)

private lemma sum_bichar_eq_ite {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {χ : G → G → ℂ} (hzero : ∀ y, χ 0 y = 1) (hadd : ∀ a b y, χ (a + b) y = χ a y * χ b y)
    (hsym : ∀ a b, χ a b = χ b a) (hnondeg : ∀ a, (∀ y, χ a y = 1) → a = 0) (g : G) :
    ∑ z : G, χ g z = if g = 0 then (Fintype.card G : ℂ) else 0 := by
  by_cases hg : g = 0
  · subst hg; simp [hzero]
  · simp only [hg, ↓reduceIte]
    have hex : ∃ y, χ g y ≠ 1 := by by_contra! hall; exact hg (hnondeg g hall)
    obtain ⟨y, hy⟩ := hex
    have hshift : χ g y * ∑ z : G, χ g z = ∑ z : G, χ g z := by
      rw [Finset.mul_sum]
      calc ∑ z : G, χ g y * χ g z
          = ∑ z : G, χ g (y + z) := Finset.sum_congr rfl fun z _ ↦ by
            rw [hsym g y, hsym g z, ← hadd, hsym]
        _ = ∑ z : G, χ g z := Equiv.sum_comp (Equiv.addLeft y) (fun z ↦ χ g z)
    exact (_root_.mul_eq_zero.mp
      (by linear_combination hshift : (χ g y - 1) * ∑ z : G, χ g z = 0)).resolve_left
      (sub_ne_zero.mpr hy)

private lemma bichar_sub {G : Type*} [AddCommGroup G] {χ : G → G → ℂ} (hzero : ∀ y, χ 0 y = 1)
    (hadd : ∀ a b y, χ (a + b) y = χ a y * χ b y) (hsym : ∀ a b, χ a b = χ b a) (a b c' : G) :
    χ a (b - c') = χ a b * χ (-a) c' := by
  have hneg : χ a (-c') = χ (-a) c' := by
    have h1 : χ a c' * χ a (-c') = 1 := by
      rw [hsym a c', hsym a (-c'), ← hadd, add_neg_cancel, hzero]
    have h2 : χ a c' * χ (-a) c' = 1 := by rw [← hadd, add_neg_cancel, hzero]
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)
  rw [sub_eq_add_neg, hsym a (b + -c'), hadd, hsym b a, hsym (-c') a, hneg]

private lemma bichar_flip {G : Type*} [AddCommGroup G] {χ : G → G → ℂ} (hzero : ∀ y, χ 0 y = 1)
    (hadd : ∀ a b y, χ (a + b) y = χ a y * χ b y) (hsym : ∀ a b, χ a b = χ b a) (a b : G) :
    χ a b = χ (-a) (-b) := by
  have h1 : χ (-a) b * χ (-a) (-b) = 1 := by
    rw [hsym (-a) b, hsym (-a) (-b), ← hadd, add_neg_cancel, hzero]
  have h2 : χ (-a) b * χ a b = 1 := by rw [← hadd, neg_add_cancel, hzero]
  exact (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)).symm

private lemma translationIdempotent_sum_eq_one {G I : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Fintype I] [DecidableEq I] {c : G → I} {χ : G → G → ℂ}
    (hzero : ∀ y, χ 0 y = 1) (hadd : ∀ a b y, χ (a + b) y = χ a y * χ b y)
    (hsym : ∀ a b, χ a b = χ b a) (hnondeg : ∀ a, (∀ y, χ a y = 1) → a = 0) :
    ∑ j : I, translationSchemeIdempotent c χ j = 1 := by
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨0⟩).ne'
  ext x y
  simp only [Matrix.sum_apply, translationSchemeIdempotent_apply, ← Finset.mul_sum]
  rw [Finset.sum_fiberwise_of_maps_to (g := c) (fun _ _ ↦ Finset.mem_univ _) _]
  rw [Finset.sum_congr rfl fun g _ ↦ hsym g (x - y),
    sum_bichar_eq_ite hzero hadd hsym hnondeg]
  by_cases hxy : x = y
  · subst hxy; simp [hcard_ne]
  · simp [hxy, sub_ne_zero.mpr hxy]

private lemma translationIdempotent_mul {G I : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq I] {c : G → I} {χ : G → G → ℂ}
    (hzero : ∀ y, χ 0 y = 1) (hadd : ∀ a b y, χ (a + b) y = χ a y * χ b y)
    (hsym : ∀ a b, χ a b = χ b a) (hnondeg : ∀ a, (∀ y, χ a y = 1) → a = 0) (j l : I) :
    translationSchemeIdempotent c χ j * translationSchemeIdempotent c χ l =
      if j = l then translationSchemeIdempotent c χ j else 0 := by
  classical
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨0⟩).ne'
  ext x y
  simp only [Matrix.mul_apply, translationSchemeIdempotent_apply]
  have hinner : ∀ z : G,
      (((Fintype.card G : ℂ)⁻¹) *
        ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ g (x - z)) *
      (((Fintype.card G : ℂ)⁻¹) *
        ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = l), χ h (z - y)) =
      ((Fintype.card G : ℂ)⁻¹) * ((Fintype.card G : ℂ)⁻¹) *
        ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j),
          ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = l),
            χ g x * χ (-h) y * χ (h - g) z := fun z ↦ by
    rw [show ∀ a b d e : ℂ, (a * b) * (d * e) = a * d * (b * e) from fun _ _ _ _ ↦ by ring]
    congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [bichar_sub hzero hadd hsym g x z, bichar_sub hzero hadd hsym h z y,
      sub_eq_add_neg, hadd h (-g) z]; ring
  simp_rw [hinner, ← Finset.mul_sum]
  rw [show ∑ z : G, ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j),
      ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = l), χ g x * χ (-h) y * χ (h - g) z =
      ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j),
        ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = l),
          χ g x * χ (-h) y * ∑ z : G, χ (h - g) z by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ ↦ by rw [Finset.mul_sum]]
  simp_rw [sum_bichar_eq_ite hzero hadd hsym hnondeg]
  by_cases hjl : j = l
  · subst hjl; simp only [↓reduceIte, translationSchemeIdempotent_apply]
    have hsingle : ∀ g ∈ Finset.univ.filter (fun g : G ↦ c g = j),
        ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = j),
          χ g x * χ (-h) y * (if h - g = 0 then (Fintype.card G : ℂ) else 0) =
        χ g (x - y) * (Fintype.card G : ℂ) := fun g hg ↦ by
      rw [Finset.sum_eq_single g (fun h _ hne ↦ by simp [sub_ne_zero.mpr hne])
        (fun hng ↦ absurd hg hng)]
      simp [bichar_sub hzero hadd hsym g x y]
    rw [Finset.sum_congr rfl hsingle, ← Finset.sum_mul]; field_simp [hcard_ne]
  · simp only [hjl, ↓reduceIte, Matrix.zero_apply]
    rw [Finset.sum_eq_zero fun g hg ↦ Finset.sum_eq_zero fun h hh ↦ ?_, mul_zero]
    have hne : h - g ≠ 0 := fun heq ↦ hjl
      ((Finset.mem_filter.mp hg).2.symm.trans ((sub_eq_zero.mp heq) ▸ (Finset.mem_filter.mp hh).2))
    simp [hne]

private lemma translationAdj_mul_idempotent {G I : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq I] {c : G → I} {χ : G → G → ℂ}
    (hadd : ∀ a b y, χ (a + b) y = χ a y * χ b y)
    (hsym : ∀ a b, χ a b = χ b a) (P : I → I → ℂ)
    (hP : ∀ g : G, ∀ i : I, ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = i), χ g h = P (c g) i)
    (i j : I) :
    translationSchemeAdj c i * translationSchemeIdempotent c χ j =
      P j i • translationSchemeIdempotent c χ j := by
  classical
  ext x y
  simp only [Matrix.mul_apply, translationSchemeAdj_apply, translationSchemeIdempotent_apply,
    Matrix.smul_apply, smul_eq_mul]
  have h1 : ∑ z : G, (if c (z - x) = i then (1 : ℂ) else 0) * (((Fintype.card G : ℂ)⁻¹) *
        ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ g (z - y)) =
      ((Fintype.card G : ℂ)⁻¹) * ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = i),
        ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ g (h + (x - y)) := by
    rw [Finset.mul_sum]
    calc ∑ z : G, _ = ∑ z ∈ Finset.univ.filter (fun z : G ↦ c (z - x) = i),
            ((Fintype.card G : ℂ)⁻¹) *
              ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ g (z - y) := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp
      _ = _ := by
          refine Finset.sum_nbij (fun z ↦ z - x) (fun z hz ↦ by simpa using hz)
            (fun _ _ _ _ h ↦ sub_left_inj.mp h)
            (fun h hh ↦ ⟨h + x, by simpa [add_sub_cancel_right] using hh,
              add_sub_cancel_right h x⟩)
            fun z _ ↦ by congr 2; ext g; congr 1; abel
  rw [h1, Finset.sum_comm]
  have h2 : ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j),
        ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = i), χ g (h + (x - y)) =
      ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), P j i * χ g (x - y) := by
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hadd_r : ∀ h, χ g (h + (x - y)) = χ g h * χ g (x - y) := fun h ↦ by
      rw [hsym g (h + (x - y)), hadd, hsym h g, hsym (x - y) g]
    simp_rw [hadd_r, ← Finset.sum_mul, hP g i, (Finset.mem_filter.mp hg).2]
  rw [h2, ← Finset.mul_sum]; ring

private lemma translationIdempotent_eq_sum_adj {G I : Type*} [AddCommGroup G] [Fintype G]
    [Fintype I] [DecidableEq I] {c : G → I} (hcneg : ∀ g : G, c (-g) = c g)
    {χ : G → G → ℂ} (hzero : ∀ y, χ 0 y = 1) (hadd : ∀ a b y, χ (a + b) y = χ a y * χ b y)
    (hsym : ∀ a b, χ a b = χ b a) (P : I → I → ℂ)
    (hP : ∀ g : G, ∀ i : I, ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = i), χ g h = P (c g) i)
    (j : I) :
    translationSchemeIdempotent c χ j =
      ((Fintype.card G : ℂ)⁻¹) • ∑ k : I, P k j • translationSchemeAdj c k := by
  classical
  ext x y
  simp only [translationSchemeIdempotent_apply, Matrix.smul_apply, Matrix.sum_apply,
    translationSchemeAdj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (c (y - x)) (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
  simp only [↓reduceIte, mul_one]; congr 1
  have hxy : ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ g (x - y) =
      ∑ g ∈ Finset.univ.filter (fun g : G ↦ c g = j), χ (y - x) g :=
    Finset.sum_nbij (fun g ↦ -g) (fun g hg ↦ by simpa [hcneg] using hg)
      (fun _ _ _ _ h ↦ neg_injective h)
      (fun g hg ↦ ⟨-g, by simpa [hcneg] using hg, neg_neg g⟩)
      fun g _ ↦ by rw [bichar_flip hzero hadd hsym g (x - y), neg_sub, hsym]
  rw [hxy, hP (y - x) j]

/-- **Unconditional translation association scheme from a bicharacter**: if a finite additive
abelian group $G$ is partitioned by a surjective symmetric class map $c : G \to I$
($c(g) = i_0 \iff g = 0$, $c(-g) = c(g)$) and admits a symmetric nondegenerate additive
bicharacter $\chi : G \times G \to \mathbb{C}$ whose class sums $\sum_{h : c(h) = i} \chi(g, h) =
P_{c(g), i}$ depend only on $c(g)$, then `translationSchemeAdj c` is a symmetric association
scheme on $G$ with diagonal index $i_0$. -/
theorem isSymmAssociationScheme_translationScheme_of_bichar {G I : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] {c : G → I} {i₀ : I}
    (hc₀ : ∀ g : G, c g = i₀ ↔ g = 0) (hcneg : ∀ g : G, c (-g) = c g)
    (hcsurj : Function.Surjective c) {χ : G → G → ℂ} (hzero : ∀ y, χ 0 y = 1)
    (hadd : ∀ a b y, χ (a + b) y = χ a y * χ b y) (hsym : ∀ a b, χ a b = χ b a)
    (hnondeg : ∀ a, (∀ y, χ a y = 1) → a = 0) (P : I → I → ℂ)
    (hP : ∀ g : G, ∀ i : I, ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = i), χ g h = P (c g) i) :
    IsSymmAssociationScheme i₀ (translationSchemeAdj c) := by
  have hE_sum := translationIdempotent_sum_eq_one (c := c) hzero hadd hsym hnondeg
  have hE_mul := translationIdempotent_mul (c := c) hzero hadd hsym hnondeg
  have hA_mul_E := translationAdj_mul_idempotent hadd hsym P hP
  have hE_eq_sum := translationIdempotent_eq_sum_adj hcneg hzero hadd hsym P hP
  have hsymm : ∀ i : I, (translationSchemeAdj c i).IsSymm := fun i ↦ by
    ext x y; simp only [Matrix.transpose_apply, translationSchemeAdj_apply]
    rw [← hcneg (x - y), neg_sub]
  refine ⟨⟨fun i ↦ ?_, fun i h0 ↦ ?_, ?_, ?_, fun i ↦ ⟨i, hsymm i⟩, fun i r ↦ ?_⟩, hsymm⟩
  · rw [translationSchemeAdj_def]; exact isZeroOneMatrix_relAdjMatrix _
  · obtain ⟨g, hg⟩ := hcsurj i
    have heval := congr_fun (congr_fun h0 0) g
    simp only [translationSchemeAdj_apply, sub_zero, hg, ↓reduceIte, Matrix.zero_apply] at heval
    exact one_ne_zero heval
  · ext x y; simp only [translationSchemeAdj_apply, Matrix.one_apply]
    have hiff : c (y - x) = i₀ ↔ x = y := by rw [hc₀, sub_eq_zero, eq_comm]
    by_cases h : x = y
    · subst h; simp [(hc₀ 0).mpr rfl]
    · simp [h, mt hiff.mp h]
  · ext x y; simp only [Matrix.sum_apply, translationSchemeAdj_apply, allOnes_apply]
    rw [Finset.sum_eq_single (c (y - x)) (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]; simp
  · refine ⟨fun k ↦ ((Fintype.card G : ℂ)⁻¹) * ∑ j : I, P j i * P j r * P k j, ?_⟩
    have hAexp : ∀ s : I, translationSchemeAdj c s =
        ∑ j : I, P j s • translationSchemeIdempotent c χ j := fun s ↦ by
      rw [← Matrix.mul_one (translationSchemeAdj c s), ← hE_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hA_mul_E s j
    calc translationSchemeAdj c i * translationSchemeAdj c r
        = (∑ j : I, P j i • translationSchemeIdempotent c χ j) *
            (∑ l : I, P l r • translationSchemeIdempotent c χ l) := by rw [hAexp i, hAexp r]
      _ = ∑ j : I, (P j i * P j r) • translationSchemeIdempotent c χ j := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]; simp_rw [Matrix.smul_mul, Matrix.mul_smul, hE_mul, smul_smul]
          rw [Finset.sum_eq_single j (fun l _ hjl ↦ by simp [Ne.symm hjl]) (by simp)]; simp
      _ = ∑ k : I, (((Fintype.card G : ℂ)⁻¹) * ∑ j : I, P j i * P j r * P k j) •
            translationSchemeAdj c k := by
          simp_rw [hE_eq_sum, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_smul, Finset.mul_sum]
          exact congrArg (· • translationSchemeAdj c k)
            (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- **All-in-one formally self-dual translation scheme builder**: given a finite additive abelian
group $G$, a surjective symmetric class map $c : G \to I$ ($c(g) = i_0 \iff g = 0$,
$c(-g) = c(g)$), and a symmetric nondegenerate additive bicharacter $\chi : G \times G \to
\mathbb{C}$ with class-constant sums $\sum_{h : c(h) = i} \chi(g, h) = P_{c(g), i}$, constructs
the symmetric association scheme `translationSchemeAdj c`, proves that
`translationSchemeIdempotent c χ` is a formally self-dual primitive idempotent basis, and identifies
both the first and second eigenmatrices with `Matrix.of P`. -/
theorem isFormallySelfDual_translationScheme_of_bichar {G I : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I] {c : G → I} {i₀ : I}
    (hc₀ : ∀ g : G, c g = i₀ ↔ g = 0) (hcneg : ∀ g : G, c (-g) = c g)
    (hcsurj : Function.Surjective c) {χ : G → G → ℂ} (hzero : ∀ y, χ 0 y = 1)
    (hadd : ∀ a b y, χ (a + b) y = χ a y * χ b y) (hsym : ∀ a b, χ a b = χ b a)
    (hnondeg : ∀ a, (∀ y, χ a y = 1) → a = 0) (P : I → I → ℂ)
    (hP : ∀ g : G, ∀ i : I, ∑ h ∈ Finset.univ.filter (fun h : G ↦ c h = i), χ g h = P (c g) i) :
    ∃ (hsymScheme : IsSymmAssociationScheme i₀ (translationSchemeAdj c))
      (hBasis : hsymScheme.1.IsPrimitiveIdempotentBasis i₀ (translationSchemeIdempotent c χ)),
      hBasis.IsFormallySelfDual ∧
      firstEigenmatrix (translationSchemeAdj c) (translationSchemeIdempotent c χ) =
        Matrix.of P ∧
      secondEigenmatrix (translationSchemeAdj c) (translationSchemeIdempotent c χ) =
        Matrix.of P := by
  have hsymScheme := isSymmAssociationScheme_translationScheme_of_bichar hc₀ hcneg hcsurj hzero
    hadd hsym hnondeg P hP
  obtain ⟨hBasis, hP_eq, hQ_eq⟩ := isPrimitiveIdempotentBasis_translationScheme hsymScheme hc₀
    hcneg hcsurj hzero hadd hsym (bichar_star_eq_neg hzero hadd) hnondeg P hP
  have hFSD : hBasis.IsFormallySelfDual := by ext j i; rw [hP_eq j i, hQ_eq i j]
  exact ⟨hsymScheme, hBasis, hFSD, Matrix.ext hP_eq, Matrix.ext fun i j ↦ hQ_eq j i⟩

/-- **Unconditional translation association scheme from class-preserving automorphisms**: if a
finite additive abelian group $G$ is partitioned by a surjective symmetric class map $c : G \to I$
($c(g) = i_0 \iff g = 0$, $c(-g) = c(g)$) such that for each $i \in I$ and $x, y \in G$ with
$c(x) = i = c(y)$ there exists a class-preserving additive automorphism $\varphi : G \simeq_+ G$
sending $x \mapsto y$, then `translationSchemeAdj c` is a symmetric association scheme. -/
theorem isSymmAssociationScheme_translationScheme_of_equiv {G I : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] [Fintype I] {c : G → I} {i₀ : I}
    (hc₀ : ∀ g : G, c g = i₀ ↔ g = 0) (hcneg : ∀ g : G, c (-g) = c g)
    (hcsurj : Function.Surjective c)
    (hequiv : ∀ (i : I) (x y : G),
      c x = i → c y = i → ∃ φ : G ≃+ G, (∀ g, c (φ g) = c g) ∧ φ x = y) :
    IsSymmAssociationScheme i₀ (translationSchemeAdj c) := by
  classical
  let R : I → Set (G × G) := fun i ↦ {p : G × G | c (p.2 - p.1) = i}
  have hAdj : translationSchemeAdj c = fun i ↦ relAdjMatrix ℂ (R i) := rfl
  rw [hAdj, isSymmAssociationScheme_relAdjMatrix_iff, isSymmRelAssociationScheme_iff,
    isRelAssociationScheme_iff]
  refine ⟨⟨fun i ↦ let ⟨g, hg⟩ := hcsurj i; ⟨(0, g), by simp [R, hg]⟩,
    fun x y ↦ ⟨c (y - x), rfl, fun _ hi ↦ hi.symm⟩, ?_, fun i ↦ ⟨i, ?_⟩, fun j k i ↦ ?_⟩,
    fun i ↦ ?_⟩
  · ext ⟨x, y⟩; simp only [R, Set.mem_ofPred_eq]; rw [hc₀, sub_eq_zero, eq_comm]
  · ext ⟨x, y⟩; simp only [R, Set.mem_preimage, Prod.swap_prod_mk, Set.mem_ofPred_eq]
    rw [← hcneg (x - y), neg_sub]
  · obtain ⟨g₀, hg₀⟩ := hcsurj i
    refine ⟨(Set.toFinite {w : G | c w = j ∧ c (g₀ - w) = k}).toFinset.card, fun x y hxy ↦ ?_⟩
    obtain ⟨φ, hφ_c, hφ_yx⟩ := hequiv i (y - x) g₀ hxy hg₀
    have hbij : {z : G | (x, z) ∈ R j ∧ (z, y) ∈ R k} ≃
        {w : G | c w = j ∧ c (g₀ - w) = k} :=
      { toFun := fun ⟨z, hz1, hz2⟩ ↦ ⟨φ (z - x), by
          refine ⟨hφ_c (z - x) ▸ hz1, ?_⟩
          rw [← hφ_yx, ← map_sub, show (y - x) - (z - x) = y - z by abel, hφ_c]; exact hz2⟩
        invFun := fun ⟨w, hw1, hw2⟩ ↦ ⟨x + φ.symm w, by
          have hyx : φ.symm g₀ = y - x := by rw [← hφ_yx, φ.symm_apply_apply]
          refine ⟨?_, ?_⟩
          · change c (x + φ.symm w - x) = j
            rw [add_sub_cancel_left, ← hφ_c (φ.symm w), φ.apply_symm_apply]; exact hw1
          · change c (y - (x + φ.symm w)) = k
            rw [show y - (x + φ.symm w) = (y - x) - φ.symm w by abel, ← hyx, ← map_sub,
              ← hφ_c (φ.symm (g₀ - w)), φ.apply_symm_apply]; exact hw2⟩
        left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (by simp) }
    rw [Set.Finite.card_toFinset, Set.Finite.card_toFinset]
    exact Fintype.card_congr hbij
  · ext ⟨x, y⟩; simp only [R, Set.mem_preimage, Prod.swap_prod_mk, Set.mem_ofPred_eq]
    rw [← hcneg (x - y), neg_sub]

end AssociationScheme

end TranslationSchemeBuilders

section EigenmatrixParameterTransfer

namespace AssociationScheme

/-- Two association schemes on $(I, i_0)$ with identical intersection numbers have identical
intersection matrices $L_i$. -/
theorem intersectionMatrix_eq_of_intersectionNumber_eq {X X' I : Type*} [Fintype X] [Fintype X']
    {A : I → Matrix X X ℂ} {A' : I → Matrix X' X' ℂ}
    (hp : ∀ i j k, intersectionNumber A i j k = intersectionNumber A' i j k) (i : I) :
    intersectionMatrix A i = intersectionMatrix A' i := by
  ext k r; simp only [intersectionMatrix_apply, hp]

section WithFintypeI

variable {X X' I : Type*} [Fintype X] [Fintype X'] [Fintype I]
  {i₀ : I} {A : I → Matrix X X ℂ} {A' : I → Matrix X' X' ℂ}

/-- Two association schemes on $(I, i_0)$ with identical intersection numbers have identical
valencies $k_i$. -/
theorem valency_eq_of_intersectionNumber_eq [DecidableEq X] [DecidableEq X']
    (hA : IsAssociationScheme i₀ A) (hA' : IsAssociationScheme i₀ A')
    (hp : ∀ i j k, intersectionNumber A i j k = intersectionNumber A' i j k) (i : I) :
    valency A i = valency A' i := by
  rw [← hA.sum_intersectionNumber_right i i₀, ← hA'.sum_intersectionNumber_right i i₀]
  exact Finset.sum_congr rfl fun j _ ↦ hp i j i₀

/-- Two association schemes on $(I, i_0)$ with identical intersection numbers have equal vertex
counts $|X| = |X'|$. -/
theorem card_eq_of_intersectionNumber_eq [DecidableEq X] [DecidableEq X']
    (hA : IsAssociationScheme i₀ A) (hA' : IsAssociationScheme i₀ A')
    (hp : ∀ i j k, intersectionNumber A i j k = intersectionNumber A' i j k) :
    Fintype.card X = Fintype.card X' := by
  rw [← hA.sum_valency, ← hA'.sum_valency]
  exact Finset.sum_congr rfl fun i _ ↦ valency_eq_of_intersectionNumber_eq hA hA' hp i

/-- Commutativity transfers across equality of intersection numbers on $(I, i_0)$. -/
theorem isCommAssociationScheme_of_intersectionNumber_eq [DecidableEq X] [DecidableEq X']
    (hcomm : IsCommAssociationScheme i₀ A) (hA' : IsAssociationScheme i₀ A')
    (hp : ∀ i j k, intersectionNumber A i j k = intersectionNumber A' i j k) :
    IsCommAssociationScheme i₀ A' := by
  refine ⟨hA', fun i j ↦ ?_⟩
  rw [hA'.mul_eq_sum_intersectionNumber i j, hA'.mul_eq_sum_intersectionNumber j i]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← hp i j k, hcomm.intersectionNumber_comm i j k, hp j i k]

section WithFintypeJ

variable {J : Type*} [Fintype J] {j₀ : J} {E : J → Matrix X X ℂ} {E' : J → Matrix X' X' ℂ}

/-- Two association schemes on the same relation index set $(I, i_0)$ having the same first
eigenmatrix (with shared distinguished index $j_0$) have identical valencies $k_i$. -/
theorem valency_eq_of_firstEigenmatrix_eq [DecidableEq X] [DecidableEq X'] [DecidableEq J]
    {hA : IsAssociationScheme i₀ A} {hA' : IsAssociationScheme i₀ A'}
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (hE' : hA'.IsPrimitiveIdempotentBasis j₀ E')
    (hP : firstEigenmatrix A E = firstEigenmatrix A' E') (i : I) :
    valency A i = valency A' i := by
  have h := congr_fun (congr_fun hP j₀) i
  rw [hE.firstEigenmatrix_j₀ i, hE'.firstEigenmatrix_j₀ i] at h
  exact Nat.cast_injective h

/-- Two association schemes on the same relation index set $(I, i_0)$ having the same first
eigenmatrix have equal vertex cardinalities $|X| = |X'|$. -/
theorem card_eq_of_firstEigenmatrix_eq [DecidableEq X] [DecidableEq X'] [DecidableEq J]
    {hA : IsAssociationScheme i₀ A} {hA' : IsAssociationScheme i₀ A'}
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (hE' : hA'.IsPrimitiveIdempotentBasis j₀ E')
    (hP : firstEigenmatrix A E = firstEigenmatrix A' E') :
    Fintype.card X = Fintype.card X' := by
  rw [← hA.sum_valency, ← hA'.sum_valency]
  exact Finset.sum_congr rfl fun i _ ↦ valency_eq_of_firstEigenmatrix_eq hE hE' hP i

/-- Two association schemes having the same first eigenmatrix have identical multiplicities
$m_j = \dim \mathrm{im}(E_j)$. -/
theorem multiplicity_eq_of_firstEigenmatrix_eq [DecidableEq X] [DecidableEq X'] [DecidableEq J]
    {hA : IsAssociationScheme i₀ A} {hA' : IsAssociationScheme i₀ A'}
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (hE' : hA'.IsPrimitiveIdempotentBasis j₀ E')
    (hP : firstEigenmatrix A E = firstEigenmatrix A' E') (j : J) :
    multiplicity (E j) = multiplicity (E' j) := by
  apply Nat.cast_injective (R := ℝ)
  rw [hE.biggs_multiplicity j, hE'.biggs_multiplicity j,
    card_eq_of_firstEigenmatrix_eq hE hE' hP]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [valency_eq_of_firstEigenmatrix_eq hE hE' hP i, hP]

/-- Two association schemes having the same first eigenmatrix have identical second eigenmatrices
$Q = Q'$. -/
theorem secondEigenmatrix_eq_of_firstEigenmatrix_eq [DecidableEq X] [DecidableEq X'] [DecidableEq J]
    {hA : IsAssociationScheme i₀ A} {hA' : IsAssociationScheme i₀ A'}
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (hE' : hA'.IsPrimitiveIdempotentBasis j₀ E')
    (hP : firstEigenmatrix A E = firstEigenmatrix A' E') :
    secondEigenmatrix A E = secondEigenmatrix A' E' := by
  ext i j
  have hk_ne : (valency A i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hA.valency_pos i).ne'
  have h1 := hE.reciprocity i j
  have h2 := hE'.reciprocity i j
  rw [← valency_eq_of_firstEigenmatrix_eq hE hE' hP i,
    ← multiplicity_eq_of_firstEigenmatrix_eq hE hE' hP j, ← hP] at h2
  exact mul_left_cancel₀ hk_ne (h1.symm.trans h2)

/-- Two association schemes on $(I, i_0)$ having the same first eigenmatrix have identical
intersection matrices $L_i = L'_i$. -/
theorem intersectionMatrix_eq_of_firstEigenmatrix_eq [DecidableEq X] [DecidableEq X']
    [DecidableEq J] {hA : IsAssociationScheme i₀ A} {hA' : IsAssociationScheme i₀ A'}
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (hE' : hA'.IsPrimitiveIdempotentBasis j₀ E')
    (hP : firstEigenmatrix A E = firstEigenmatrix A' E') (i : I) :
    intersectionMatrix A i = intersectionMatrix A' i := by
  classical
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
  have hmul : firstEigenmatrix A E * intersectionMatrix A i =
      firstEigenmatrix A' E' * intersectionMatrix A' i := by
    rw [hE.firstEigenmatrix_mul_intersectionMatrix i,
      hE'.firstEigenmatrix_mul_intersectionMatrix i, hP]
  have hleft := congr_arg (secondEigenmatrix A E * ·) hmul
  rw [← Matrix.mul_assoc, hE.secondEigenmatrix_mul_firstEigenmatrix] at hleft
  conv_rhs at hleft =>
    rw [secondEigenmatrix_eq_of_firstEigenmatrix_eq hE hE' hP, ← Matrix.mul_assoc,
      hE'.secondEigenmatrix_mul_firstEigenmatrix]
  rw [← card_eq_of_firstEigenmatrix_eq hE hE' hP, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.one_mul] at hleft
  exact smul_right_injective (Matrix I I ℂ) hcard_ne hleft

/-- Two association schemes on $(I, i_0)$ having the same first eigenmatrix have identical
intersection numbers $p_{ij}^k$. -/
theorem intersectionNumber_eq_of_firstEigenmatrix_eq [DecidableEq X] [DecidableEq X']
    [DecidableEq J] {hA : IsAssociationScheme i₀ A} {hA' : IsAssociationScheme i₀ A'}
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (hE' : hA'.IsPrimitiveIdempotentBasis j₀ E')
    (hP : firstEigenmatrix A E = firstEigenmatrix A' E') (i j k : I) :
    intersectionNumber A i j k = intersectionNumber A' i j k := by
  have h := congr_fun (congr_fun (intersectionMatrix_eq_of_firstEigenmatrix_eq hE hE' hP i) k) j
  simp only [intersectionMatrix_apply] at h
  exact Nat.cast_injective h

/-- **Converse eigenmatrix transfer**: if two association schemes on $(I, i_0)$ have identical
intersection numbers and the first admits a primitive idempotent basis $E$, then the second admits
a primitive idempotent basis $E'$ with the exact same first eigenmatrix, multiplicities, and second
eigenmatrix. -/
theorem exists_primitiveIdempotentBasis_of_intersectionNumber_eq [DecidableEq X] [DecidableEq X']
    [DecidableEq J] {hA : IsAssociationScheme i₀ A} {hA' : IsAssociationScheme i₀ A'}
    (hp : ∀ i j k, intersectionNumber A i j k = intersectionNumber A' i j k)
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) :
    ∃ (E' : J → Matrix X' X' ℂ) (_hE' : hA'.IsPrimitiveIdempotentBasis j₀ E'),
      firstEigenmatrix A' E' = firstEigenmatrix A E ∧
      (∀ j, multiplicity (E' j) = multiplicity (E j)) ∧
      secondEigenmatrix A' E' = secondEigenmatrix A E := by
  classical
  have hcomm' := isCommAssociationScheme_of_intersectionNumber_eq hE.isCommAssociationScheme hA' hp
  have hrow_inj : Function.Injective fun j : J ↦ fun i : I ↦ firstEigenmatrix A E j i := by
    intro j₁ j₂ hrow; by_contra hne
    have hcard_ne : (Fintype.card X : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne'
    have h11 := congr_fun (congr_fun hE.firstEigenmatrix_mul_secondEigenmatrix j₁) j₁
    have h21 := congr_fun (congr_fun hE.firstEigenmatrix_mul_secondEigenmatrix j₂) j₁
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (Ne.symm hne), smul_eq_mul, mul_one, mul_zero] at h11 h21
    dsimp only at hrow
    have hsum : (∑ i : I, firstEigenmatrix A E j₁ i * secondEigenmatrix A E i j₁) =
        ∑ i : I, firstEigenmatrix A E j₂ i * secondEigenmatrix A E i j₁ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [congr_fun hrow i]
    exact hcard_ne (h11.symm.trans (hsum.trans h21))
  obtain ⟨E', hE', hP'⟩ := hcomm'.exists_primitiveIdempotentBasis_of_mul_intersectionMatrix
    hE.card_eq j₀ (firstEigenmatrix A E) hrow_inj (fun j ↦ hE.firstEigenmatrix_i₀ j)
    (fun i ↦ by rw [hE.firstEigenmatrix_j₀ i, valency_eq_of_intersectionNumber_eq hA hA' hp i])
    (fun i ↦ by
      rw [← intersectionMatrix_eq_of_intersectionNumber_eq hp i]
      exact hE.firstEigenmatrix_mul_intersectionMatrix i)
  exact ⟨E', hE', hP', fun j ↦ multiplicity_eq_of_firstEigenmatrix_eq hE' hE hP' j,
    secondEigenmatrix_eq_of_firstEigenmatrix_eq hE' hE hP'⟩

end WithFintypeJ

/-- Formal self-duality ($P = Q$) transfers across equality of intersection numbers on
$(I, i_0)$. -/
theorem exists_formallySelfDual_of_intersectionNumber_eq [DecidableEq X] [DecidableEq X']
    [DecidableEq I] {hA : IsAssociationScheme i₀ A} {hA' : IsAssociationScheme i₀ A'}
    (hp : ∀ i j k, intersectionNumber A i j k = intersectionNumber A' i j k)
    {E : I → Matrix X X ℂ} (hE : hA.IsPrimitiveIdempotentBasis i₀ E)
    (hFSD : hE.IsFormallySelfDual) :
    ∃ (E' : I → Matrix X' X' ℂ) (hE' : hA'.IsPrimitiveIdempotentBasis i₀ E'),
      hE'.IsFormallySelfDual ∧
      firstEigenmatrix A' E' = firstEigenmatrix A E ∧
      secondEigenmatrix A' E' = secondEigenmatrix A E := by
  obtain ⟨E', hE', hP', _, hQ'⟩ := exists_primitiveIdempotentBasis_of_intersectionNumber_eq hp hE
  refine ⟨E', hE', ?_, hP', hQ'⟩
  rw [IsAssociationScheme.IsPrimitiveIdempotentBasis.isFormallySelfDual_iff, hP', hQ', hFSD]

end WithFintypeI

end AssociationScheme

end EigenmatrixParameterTransfer

section GaussianBinomialRingAndReal

namespace AssociationScheme

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n + n.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

section RingIdentities

variable {R : Type*} [Ring R]

/-- Multiplicative step-absorption identity over any ring $R$: for all $m, r \ge 1$,
$(q^r - 1) \binom{m}{r}_q = (q^m - 1) \binom{m - 1}{r - 1}_q$. -/
theorem qBinom_absorption_ring (q : R) {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (q ^ r - 1) * qBinom q m r = (q ^ m - 1) * qBinom q (m - 1) (r - 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp only [Nat.add_sub_cancel]
  rw [((commute_pow_qBinom q (r' + 1) (m' + 1) (r' + 1)).sub_left (Commute.one_left _)).eq,
    ((commute_pow_qBinom q (m' + 1) m' r').sub_left (Commute.one_left _)).eq]
  rcases lt_or_ge m' r' with hlt | hle
  · rw [qBinom_eq_zero_of_lt q (Nat.succ_lt_succ hlt), qBinom_eq_zero_of_lt q hlt,
      zero_mul, zero_mul]
  · rw [qBinom_succ_succ, add_mul, mul_assoc, qBinom_mul_pow_sub_one_ring]
    have hc := (commute_pow_qBinom q (r' + 1) m' r').eq
    calc q ^ (r' + 1) * (qBinom q m' r' * (q ^ (m' - r') - 1)) +
          qBinom q m' r' * (q ^ (r' + 1) - 1)
        = qBinom q m' r' * (q ^ (r' + 1) * (q ^ (m' - r') - 1) + (q ^ (r' + 1) - 1)) := by
          rw [← mul_assoc, hc, mul_assoc, ← mul_add]
      _ = qBinom q m' r' * (q ^ (m' + 1) - 1) := by
          congr 1; rw [mul_sub, mul_one, ← pow_add,
            show r' + 1 + (m' - r') = m' + 1 by omega, sub_add_sub_cancel]

/-- Left-index absorption identity over any ring $R$: for all $m, r \in \mathbb{N}$,
$(q^{m + 1 - r} - 1) \binom{m + 1}{r}_q = (q^{m + 1} - 1) \binom{m}{r}_q$. -/
theorem qBinom_absorption_left_ring (q : R) (m r : ℕ) :
    (q ^ (m + 1 - r) - 1) * qBinom q (m + 1) r = (q ^ (m + 1) - 1) * qBinom q m r := by
  rcases lt_trichotomy r (m + 1) with hlt | rfl | hgt
  · have hle : r ≤ m := Nat.lt_succ_iff.mp hlt
    rw [← qBinom_symm q (Nat.le_succ_of_le hle), ← qBinom_symm q hle]
    have h := qBinom_absorption_ring q (Nat.succ_le_succ (Nat.zero_le m))
      (Nat.sub_pos_of_lt hlt)
    rw [Nat.succ_eq_add_one] at h ⊢
    simpa only [Nat.add_sub_cancel, show m + 1 - r - 1 = m - r by omega] using h
  · rw [Nat.sub_self, pow_zero, sub_self, zero_mul, qBinom_eq_zero_of_lt q (Nat.lt_succ_self m),
      mul_zero]
  · rw [qBinom_eq_zero_of_lt q hgt, qBinom_eq_zero_of_lt q (Nat.lt_of_succ_lt hgt),
      mul_zero, mul_zero]

end RingIdentities

section CommRingIdentities

variable {R : Type*} [CommRing R]

private lemma poly_X_pow_sub_one_ne_zero {s : ℕ} (hs : 1 ≤ s) :
    (Polynomial.X ^ s - 1 : ℤ[X]) ≠ 0 := fun h ↦ by
  have hcoeff := congr_arg (fun p : ℤ[X] ↦ p.coeff s) h
  have hs0 : s ≠ 0 := by omega
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
    Polynomial.coeff_zero] at hcoeff
  simp [hs0] at hcoeff

private lemma qBinom_mul_qBinom_poly (n k j : ℕ) (hj : j ≤ k) :
    qBinom (Polynomial.X : ℤ[X]) (n - j) (k - j) * qBinom (Polynomial.X : ℤ[X]) n j =
      qBinom (Polynomial.X : ℤ[X]) n k * qBinom (Polynomial.X : ℤ[X]) k j := by
  let q : ℤ[X] := Polynomial.X
  rcases lt_or_ge n k with hlt | hkn
  · rw [qBinom_eq_zero_of_lt q hlt, zero_mul]
    rcases lt_or_ge n j with hnj | hjn
    · rw [qBinom_eq_zero_of_lt q hnj, mul_zero]
    · rw [qBinom_eq_zero_of_lt q (by omega : n - j < k - j), zero_mul]
  · induction j generalizing n k with
    | zero => simp
    | succ j ih =>
      have hjk : j ≤ k := Nat.le_of_succ_le hj
      refine mul_right_cancel₀ (poly_X_pow_sub_one_ne_zero (Nat.succ_pos j)) ?_
      have habsL : qBinom q (n - (j + 1)) (k - (j + 1)) * (q ^ (n - j) - 1) =
          qBinom q (n - j) (k - j) * (q ^ (k - j) - 1) := by
        have h1 := qBinom_absorption_left_ring q (n - (j + 1)) (k - (j + 1))
        rw [show n - (j + 1) + 1 = n - j by omega,
          show n - j - (k - (j + 1)) = n - k + 1 by omega] at h1
        have h2 := qBinom_mul_pow_sub_one_ring q (n - j) (k - (j + 1))
        rw [show k - (j + 1) + 1 = k - j by omega,
          show n - j - (k - (j + 1)) = n - k + 1 by omega] at h2
        rw [mul_comm _ (q ^ (n - j) - 1), ← h1, mul_comm (q ^ (n - k + 1) - 1), h2]
      calc qBinom q (n - (j + 1)) (k - (j + 1)) * qBinom q n (j + 1) * (q ^ (j + 1) - 1)
          = qBinom q (n - (j + 1)) (k - (j + 1)) * (qBinom q n j * (q ^ (n - j) - 1)) := by
            rw [mul_assoc, qBinom_mul_pow_sub_one_ring]
        _ = (qBinom q (n - j) (k - j) * qBinom q n j) * (q ^ (k - j) - 1) := by
            rw [← mul_assoc, mul_right_comm _ (qBinom q n j), habsL]; ring
        _ = qBinom q n k * (qBinom q k j * (q ^ (k - j) - 1)) := by
            rw [ih n k hjk hkn]; ring
        _ = qBinom q n k * qBinom q k (j + 1) * (q ^ (j + 1) - 1) := by
            rw [← qBinom_mul_pow_sub_one_ring, mul_assoc]

/-- Three-term Gaussian $q$-binomial identity over any commutative ring $R$: for $j \le k$,
$\binom{n - j}{k - j}_b \binom{n}{j}_b = \binom{n}{k}_b \binom{k}{j}_b$. -/
theorem qBinom_mul_qBinom (b : R) {n k j : ℕ} (hj : j ≤ k) :
    qBinom b (n - j) (k - j) * qBinom b n j = qBinom b n k * qBinom b k j := by
  have h := congr_arg (Polynomial.eval₂RingHom (Int.castRingHom R) b)
    (qBinom_mul_qBinom_poly n k j hj)
  simpa only [map_mul, RingHom.map_qBinom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] using h

/-- Unconditional four-term Gaussian $q$-binomial symmetry over any commutative ring $R$:
$\binom{m - s}{l}_b \binom{m}{s}_b = \binom{m}{l}_b \binom{m - l}{s}_b$ for all
$m, s, l \in \mathbb{N}$. -/
theorem qBinom_mul_qBinom_symm (b : R) (m s l : ℕ) :
    qBinom b (m - s) l * qBinom b m s = qBinom b m l * qBinom b (m - l) s := by
  rcases le_or_gt (s + l) m with hle | hlt
  · have h1 := qBinom_mul_qBinom b (n := m) (k := s + l) (j := s) (Nat.le_add_right s l)
    have h2 := qBinom_mul_qBinom b (n := m) (k := s + l) (j := l) (Nat.le_add_left l s)
    rw [Nat.add_sub_cancel_left] at h1; rw [Nat.add_sub_cancel_right] at h2
    rw [h1, mul_comm (qBinom b m l), h2, ← qBinom_symm b (Nat.le_add_right s l),
      Nat.add_sub_cancel_left]
  · have hL : qBinom b (m - s) l * qBinom b m s = 0 := by
      rcases lt_or_ge m s with hms | hsm
      · rw [qBinom_eq_zero_of_lt b hms, mul_zero]
      · rw [qBinom_eq_zero_of_lt b (by omega : m - s < l), zero_mul]
    have hR : qBinom b m l * qBinom b (m - l) s = 0 := by
      rcases lt_or_ge m l with hml | hlm
      · rw [qBinom_eq_zero_of_lt b hml, zero_mul]
      · rw [qBinom_eq_zero_of_lt b (by omega : m - l < s), mul_zero]
    exact hL.trans hR.symm

/-- Gauss's $q$-binomial product expansion over any commutative ring $R$:
$\prod_{i = 0}^{r - 1} (c - b^i) = \sum_{j = 0}^r (-1)^{r - j} b^{\binom{r - j}{2}}
\binom{r}{j}_b c^j$. -/
theorem qBinom_alt_prod (b c : R) (r : ℕ) :
    ∏ i ∈ Finset.range r, (c - b ^ i) =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) * qBinom b r j * c ^ j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, mul_comm, ih, sub_mul, Finset.mul_sum, Finset.mul_sum]
    have hleft :
        ∑ j ∈ Finset.range (r + 1),
          c * ((-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) * qBinom b r j * c ^ j) =
        ∑ j ∈ Finset.range r, (-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) *
          qBinom b r j * c ^ (j + 1) + c ^ (r + 1) := by
      rw [Finset.sum_range_succ]; congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ c j]; ring
      · simp [pow_succ']
    have hright :
        ∑ j ∈ Finset.range (r + 1),
          b ^ r * ((-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) * qBinom b r j * c ^ j) =
        ∑ j ∈ Finset.range r,
          b ^ r * ((-1 : R) ^ (r - (j + 1)) * b ^ ((r - (j + 1)).choose 2) *
            qBinom b r (j + 1) * c ^ (j + 1)) + (-1 : R) ^ r * b ^ (r + r.choose 2) := by
      rw [Finset.sum_range_succ']; simp only [Nat.sub_zero, qBinom_zero_right, pow_zero, mul_one]
      congr 1; rw [pow_add]; ring
    rw [hleft, hright, Finset.sum_range_succ (f := fun j ↦
      (-1 : R) ^ (r + 1 - j) * b ^ ((r + 1 - j).choose 2) * qBinom b (r + 1) j * c ^ j),
      Finset.sum_range_succ' (f := fun j ↦
      (-1 : R) ^ (r + 1 - j) * b ^ ((r + 1 - j).choose 2) * qBinom b (r + 1) j * c ^ j)]
    simp only [Nat.sub_self, pow_zero, qBinom_self, one_mul, Nat.sub_zero,
      qBinom_zero_right, mul_one, Nat.add_sub_add_right]
    have hmid :
        ∑ j ∈ Finset.range r, ((-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) * qBinom b r j *
          c ^ (j + 1) - b ^ r * ((-1 : R) ^ (r - (j + 1)) * b ^ ((r - (j + 1)).choose 2) *
          qBinom b r (j + 1) * c ^ (j + 1))) =
        ∑ j ∈ Finset.range r, (-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) *
          qBinom b (r + 1) (j + 1) * c ^ (j + 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j < r := Finset.mem_range.mp hj
      have hrj : r - j = (r - (j + 1)) + 1 := by omega
      have hch : (r - j).choose 2 = (r - (j + 1)).choose 2 + (r - (j + 1)) := by
        rw [hrj, choose_two_succ, add_comm]
      have hpow_b : b ^ r * b ^ ((r - (j + 1)).choose 2) =
          b ^ (j + 1) * b ^ ((r - j).choose 2) := by
        rw [← pow_add, ← pow_add]; congr 1; rw [hch]; omega
      have hneg : (-1 : R) ^ (r - j) = -((-1 : R) ^ (r - (j + 1))) := by
        rw [hrj, pow_succ]; ring
      rw [qBinom_succ_succ]
      calc _ = (-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) * qBinom b r j * c ^ (j + 1) +
            (-1 : R) ^ (r - j) * (b ^ r * b ^ ((r - (j + 1)).choose 2)) *
              qBinom b r (j + 1) * c ^ (j + 1) := by rw [hneg]; ring
        _ = _ := by rw [hpow_b]; ring
    rw [← hmid]
    simp only [Nat.choose_eq_zero_of_lt (by decide : 0 < 2), pow_zero, one_mul,
      Finset.sum_sub_distrib, choose_two_succ, pow_succ (-1 : R)]
    ring

/-- Specialization of `qBinom_alt_prod` at $c = 1$:
$\sum_{j = 0}^r (-1)^{r - j} b^{\binom{r - j}{2}} \binom{r}{j}_b = \delta_{r, 0}$. -/
theorem sum_neg_one_pow_sub_mul_qBinom (b : R) (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1),
      (-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) * qBinom b r j =
      if r = 0 then 1 else 0 := by
  have h := qBinom_alt_prod b 1 r
  simp only [one_pow, mul_one] at h; rw [← h]
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos r)) (by rw [pow_zero, sub_self])

/-- Reversed-index alternating $q$-binomial identity over any commutative ring $R$:
$\sum_{j = 0}^r (-1)^j b^{\binom{j}{2}} \binom{r}{j}_b = \delta_{r, 0}$. -/
theorem sum_neg_one_pow_mul_qBinom (b : R) (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1),
      (-1 : R) ^ j * b ^ (j.choose 2) * qBinom b r j =
      if r = 0 then 1 else 0 := by
  rw [← sum_neg_one_pow_sub_mul_qBinom b r,
    ← Finset.sum_range_reflect (fun j ↦ (-1 : R) ^ j * b ^ (j.choose 2) * qBinom b r j) (r + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Nat.add_sub_cancel, qBinom_symm b hjr]

/-- **Gaussian $q$-binomial inversion**: if $f, g : \mathbb{N} \to R$ satisfy
$\sum_{s = j}^M f(s) \binom{s}{j}_b = g(j)$ for all $j \le M$, then for all $i \le M$,
$f(i) = \sum_{j = i}^M (-1)^{j - i} b^{\binom{j - i}{2}} \binom{j}{i}_b g(j)$. -/
theorem qBinom_inversion (b : R) (M : ℕ) (f g : ℕ → R)
    (hfg : ∀ j ≤ M, ∑ s ∈ Finset.Icc j M, f s * qBinom b s j = g j) :
    ∀ i ≤ M, f i = ∑ j ∈ Finset.Icc i M,
      (-1 : R) ^ (j - i) * b ^ ((j - i).choose 2) * qBinom b j i * g j := by
  intro i hiM
  have h1 :
      ∑ j ∈ Finset.Icc i M, (-1 : R) ^ (j - i) * b ^ ((j - i).choose 2) * qBinom b j i * g j =
      ∑ j ∈ Finset.Icc i M, ∑ s ∈ Finset.Icc j M,
        (-1 : R) ^ (j - i) * b ^ ((j - i).choose 2) * qBinom b j i * (f s * qBinom b s j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [← hfg j (Finset.mem_Icc.mp hj).2, Finset.mul_sum]
  have h2 :
      ∑ j ∈ Finset.Icc i M, ∑ s ∈ Finset.Icc j M,
        (-1 : R) ^ (j - i) * b ^ ((j - i).choose 2) * qBinom b j i * (f s * qBinom b s j) =
      ∑ s ∈ Finset.Icc i M, ∑ j ∈ Finset.Icc i s,
        (-1 : R) ^ (j - i) * b ^ ((j - i).choose 2) * qBinom b j i * (f s * qBinom b s j) := by
    simp only [← Finset.Ico_add_one_right_eq_Icc]; exact Finset.sum_Ico_Ico_comm i (M + 1) _
  rw [h1, h2, Finset.sum_eq_single i]
  · simp [qBinom_self]
  · intro s hs hsi
    have his : i < s := lt_of_le_of_ne (Finset.mem_Icc.mp hs).1 hsi.symm
    have hterm : ∀ j ∈ Finset.Icc i s,
        (-1 : R) ^ (j - i) * b ^ ((j - i).choose 2) * qBinom b j i * (f s * qBinom b s j) =
        (f s * qBinom b s i) *
          ((-1 : R) ^ (j - i) * b ^ ((j - i).choose 2) * qBinom b (s - i) (j - i)) := by
      intro j hj
      have hmul := qBinom_mul_qBinom b (n := s) (k := j) (j := i) (Finset.mem_Icc.mp hj).1
      calc _ = f s * ((-1 : R) ^ (j - i) * b ^ ((j - i).choose 2)) *
              (qBinom b s j * qBinom b j i) := by ring
        _ = f s * ((-1 : R) ^ (j - i) * b ^ ((j - i).choose 2)) *
              (qBinom b (s - i) (j - i) * qBinom b s i) := by rw [hmul]
        _ = _ := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.Ico_add_one_right_eq_Icc]
    have hshift :
        ∑ j ∈ Finset.Ico i (s + 1),
          (-1 : R) ^ (j - i) * b ^ ((j - i).choose 2) * qBinom b (s - i) (j - i) =
        ∑ t ∈ Finset.range (s - i + 1),
          (-1 : R) ^ t * b ^ (t.choose 2) * qBinom b (s - i) t := by
      have hsub := Finset.sum_Ico_add_right_sub_eq
        (f := fun t ↦ (-1 : R) ^ t * b ^ (t.choose 2) * qBinom b (s - i) t) 0 (s - i + 1) i
      simp only [Nat.zero_add] at hsub
      rwa [show s - i + 1 + i = s + 1 by omega, Nat.Ico_zero_eq_range] at hsub
    rw [hshift, sum_neg_one_pow_mul_qBinom, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
  · intro hi; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hiM⟩) hi

end CommRingIdentities

section RealPositivity

/-- Over $\mathbb{R}$, $\binom{n}{k}_b \ge 0$ for every $b \ge 0$ and $n, k \in \mathbb{N}$. -/
theorem qBinom_nonneg_of_nonneg {b : ℝ} (hb : 0 ≤ b) (n k : ℕ) : 0 ≤ qBinom b n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => rw [qBinom_succ_succ]; exact add_nonneg (mul_nonneg (pow_nonneg hb _) (ih _)) (ih _)

/-- Over $\mathbb{R}$, $\binom{n}{k}_b > 0$ whenever $b \ge 0$ and $k \le n$. -/
theorem qBinom_pos_of_nonneg {b : ℝ} (hb : 0 ≤ b) {n k : ℕ} (hk : k ≤ n) :
    0 < qBinom b n k := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinom_succ_succ]
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (pow_nonneg hb _) (qBinom_nonneg_of_nonneg hb n (k + 1)))
        (ih (Nat.le_of_succ_le_succ hk))

/-- Over $\mathbb{R}$, $\binom{n}{k}_b > 0$ whenever $b \ge 1$ and $k \le n$. -/
theorem qBinom_pos_of_one_le {b : ℝ} (hb : 1 ≤ b) {n k : ℕ} (hk : k ≤ n) :
    0 < qBinom b n k :=
  qBinom_pos_of_nonneg (by linarith) hk

end RealPositivity

end AssociationScheme

end GaussianBinomialRingAndReal

section DelsarteMatrixP

namespace AssociationScheme

section DefAndRingProps

variable {R : Type*} [CommRing R]

/-- The Delsarte--Goethals $q$-binomial eigenmatrix entry over a commutative ring $R$:
$$P_{k, r}^{(n)}(b, c) = \sum_{j = 0}^r (-1)^{r - j} b^{\binom{r - j}{2}} \binom{n - j}{r - j}_b
\binom{n - k}{j}_b c^j.$$ -/
def delsarteMatrixP (b c : R) (n k r : ℕ) : R :=
  ∑ j ∈ Finset.range (r + 1), (-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) *
    qBinom b (n - j) (r - j) * qBinom b (n - k) j * c ^ j

/-- Definitional unfolding of `delsarteMatrixP`. -/
lemma delsarteMatrixP_def (b c : R) (n k r : ℕ) : delsarteMatrixP b c n k r =
    ∑ j ∈ Finset.range (r + 1), (-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) *
      qBinom b (n - j) (r - j) * qBinom b (n - k) j * c ^ j := rfl

/-- Column-$0$ evaluation of `delsarteMatrixP`: $P_{k, 0}^{(n)}(b, c) = 1$. -/
@[simp, grind =] lemma delsarteMatrixP_zero_right (b c : R) (n k : ℕ) :
    delsarteMatrixP b c n k 0 = 1 := by simp [delsarteMatrixP_def]

/-- Row-$0$ evaluation of `delsarteMatrixP`:
$P_{0, r}^{(n)}(b, c) = \binom{n}{r}_b \prod_{i = 0}^{r - 1} (c - b^i)$. -/
theorem delsarteMatrixP_zero_left (b c : R) (n r : ℕ) :
    delsarteMatrixP b c n 0 r = qBinom b n r * ∏ i ∈ Finset.range r, (c - b ^ i) := by
  rw [delsarteMatrixP_def, qBinom_alt_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hmul := qBinom_mul_qBinom b (n := n) (k := r) (j := j)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [Nat.sub_zero]
  calc _ = (-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) *
            (qBinom b (n - j) (r - j) * qBinom b n j) * c ^ j := by ring
    _ = (-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) *
          (qBinom b n r * qBinom b r j) * c ^ j := by rw [hmul]
    _ = _ := by ring

/-- Fundamental $q$-binomial weighted column-sum identity for `delsarteMatrixP`: for all
$k \in \mathbb{N}$ and $l \le n$ over a commutative ring $R$,
$$\sum_{r = 0}^n \binom{n - r}{l}_b P_{k, r}^{(n)}(b, c) = \binom{n - k}{n - l}_b c^{n - l}.$$ -/
theorem delsarteMatrixP_qBinom_sum (b c : R) {n l : ℕ} (k : ℕ) (hl : l ≤ n) :
    ∑ r ∈ Finset.range (n + 1), qBinom b (n - r) l * delsarteMatrixP b c n k r =
      qBinom b (n - k) (n - l) * c ^ (n - l) := by
  have h1 : ∑ r ∈ Finset.range (n + 1), qBinom b (n - r) l * delsarteMatrixP b c n k r =
      ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (r + 1), qBinom b (n - k) j * c ^ j *
        ((-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) *
          qBinom b (n - r) l * qBinom b (n - j) (r - j)) :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [delsarteMatrixP_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (r + 1), qBinom b (n - k) j * c ^ j *
        ((-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) *
          qBinom b (n - r) l * qBinom b (n - j) (r - j)) =
      ∑ j ∈ Finset.range (n + 1), ∑ r ∈ Finset.Icc j n, qBinom b (n - k) j * c ^ j *
        ((-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) *
          qBinom b (n - r) l * qBinom b (n - j) (r - j)) := by
    simp only [← Nat.Ico_zero_eq_range, ← Finset.Ico_add_one_right_eq_Icc]
    exact (Finset.sum_Ico_Ico_comm 0 (n + 1) _).symm
  rw [h1, h2, Finset.sum_eq_single (n - l)]
  · rw [← Finset.mul_sum, Finset.sum_eq_single (n - l)]
    · simp [qBinom_self, show n - (n - l) = l by omega]
    · intro r hr hrl
      have hrn : r ≤ n := (Finset.mem_Icc.mp hr).2
      have hnlr : n - l ≤ r := (Finset.mem_Icc.mp hr).1
      rw [qBinom_eq_zero_of_lt b (by omega : n - r < l), mul_zero, zero_mul]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.sub_le n l⟩) hnot
  · intro j hj hjn
    have hjn' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.mul_sum]
    have hshift :
        ∑ r ∈ Finset.Icc j n,
          (-1 : R) ^ (r - j) * b ^ ((r - j).choose 2) *
            qBinom b (n - r) l * qBinom b (n - j) (r - j) =
        ∑ t ∈ Finset.range (n - j + 1),
          (-1 : R) ^ t * b ^ (t.choose 2) * qBinom b (n - j - t) l * qBinom b (n - j) t := by
      rw [← Finset.Ico_add_one_right_eq_Icc]
      have hsub := Finset.sum_Ico_add_right_sub_eq
        (f := fun t ↦ (-1 : R) ^ t * b ^ (t.choose 2) * qBinom b (n - j - t) l *
          qBinom b (n - j) t) 0 (n - j + 1) j
      simp only [Nat.zero_add] at hsub
      rw [show n - j + 1 + j = n + 1 by omega, Nat.Ico_zero_eq_range] at hsub
      rw [← hsub]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hjr : j ≤ r := (Finset.mem_Ico.mp hr).1
      rw [show n - j - (r - j) = n - r by omega]
    have hsymm :
        ∑ t ∈ Finset.range (n - j + 1),
          (-1 : R) ^ t * b ^ (t.choose 2) * qBinom b (n - j - t) l * qBinom b (n - j) t =
        qBinom b (n - j) l *
          ∑ t ∈ Finset.range (n - j + 1),
            (-1 : R) ^ t * b ^ (t.choose 2) * qBinom b (n - j - l) t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      calc _ = (-1 : R) ^ t * b ^ (t.choose 2) * (qBinom b (n - j - t) l * qBinom b (n - j) t) := by
              ring
        _ = (-1 : R) ^ t * b ^ (t.choose 2) * (qBinom b (n - j) l * qBinom b (n - j - l) t) := by
              rw [qBinom_mul_qBinom_symm]
        _ = _ := by ring
    rw [hshift, hsymm]
    rcases lt_or_ge (n - j) l with hlt | hle
    · rw [qBinom_eq_zero_of_lt b hlt, zero_mul, mul_zero]
    · have hsub :
          ∑ t ∈ Finset.range (n - j + 1),
            (-1 : R) ^ t * b ^ (t.choose 2) * qBinom b (n - j - l) t =
          ∑ t ∈ Finset.range (n - j - l + 1),
            (-1 : R) ^ t * b ^ (t.choose 2) * qBinom b (n - j - l) t := by
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun t ht hnt ↦ ?_).symm
        simp only [Finset.mem_range] at ht hnt
        rw [qBinom_eq_zero_of_lt b (by omega : n - j - l < t), mul_zero]
      rw [hsub, sum_neg_one_pow_mul_qBinom, ite_eq_right_iff.mpr (fun h ↦ by omega),
        mul_zero, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

end DefAndRingProps

end AssociationScheme

/-- Every ring homomorphism preserves `AssociationScheme.delsarteMatrixP`. -/
theorem RingHom.map_delsarteMatrixP {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (b c : R) (n k r : ℕ) :
    f (AssociationScheme.delsarteMatrixP b c n k r) =
      AssociationScheme.delsarteMatrixP (f b) (f c) n k r := by
  simp [AssociationScheme.delsarteMatrixP_def, RingHom.map_qBinom]

end DelsarteMatrixP

section SingletonAndEqualityBounds

namespace AssociationScheme

/-- Fundamental weighted MacWilliams identity for any formally self-dual scheme whose first
eigenmatrix is `delsarteMatrixP b c n`: for any $s \le n$ and $Y \subseteq X$,
$$\sum_{l = 0}^n \binom{n - l}{s}_b \mathrm{Re}((a(Y) Q)_l) =
\sum_{r = 0}^n a_r(Y) \binom{n - r}{n - s}_b c^{n - s}.$$ -/
theorem delsarte_qBinom_macWilliams_sum_eq {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    {A E : Fin (n + 1) → Matrix X X ℂ} {hA : IsAssociationScheme (0 : Fin (n + 1)) A}
    {hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (n + 1)) E} (hFSD : hE.IsFormallySelfDual)
    {b c : ℝ}
    (hP : ∀ j k : Fin (n + 1),
      firstEigenmatrix A E j k = ((delsarteMatrixP b c n j.val k.val : ℝ) : ℂ))
    (Y : Set X) {s : ℕ} (hs : s ≤ n) :
    ∑ l : Fin (n + 1), qBinom b (n - l.val) s * (macWilliamsTransform A E Y l).re =
      ∑ r : Fin (n + 1), innerDist A Y r * (qBinom b (n - r.val) (n - s) * c ^ (n - s)) := by
  have hre : ∀ l : Fin (n + 1), (macWilliamsTransform A E Y l).re =
      ∑ r : Fin (n + 1), innerDist A Y r * delsarteMatrixP b c n r.val l.val := fun l ↦ by
    rw [macWilliamsTransform_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← hFSD, hP r l, Complex.re_ofReal_mul, Complex.ofReal_re]
  simp_rw [hre, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hswap :
      (∑ l : Fin (n + 1),
        qBinom b (n - l.val) s * (innerDist A Y r * delsarteMatrixP b c n r.val l.val)) =
      innerDist A Y r *
        ∑ l ∈ Finset.range (n + 1), qBinom b (n - l) s * delsarteMatrixP b c n r.val l := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hswap, delsarteMatrixP_qBinom_sum b c r.val hs]

private lemma innerDist_eq_zero_of_lt_d {X : Type*} [Fintype X] [DecidableEq X] {n d : ℕ}
    {A : Fin (n + 1) → Matrix X X ℂ} (hA : IsAssociationScheme (0 : Fin (n + 1)) A)
    {Y : Set X} (hY : Y.Nonempty)
    (hcode : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∀ k : Fin (n + 1), 1 ≤ k.val → k.val < d → A k x y ≠ 1)
    {r : Fin (n + 1)} (hr1 : 1 ≤ r.val) (hrd : r.val < d) :
    innerDist A Y r = 0 := by
  classical
  rw [innerDist_of_nonempty A hY r]
  have hemp : (Finset.univ.filter fun p : X × X ↦ p.1 ∈ Y ∧ p.2 ∈ Y ∧ A r p.1 p.2 = 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ _ ⟨hx, hy, hAxy⟩
    by_cases hxy : x = y
    · subst hxy
      have hr0 : r ≠ 0 := fun h ↦ by simp [h] at hr1
      have hdiag := hA.diag_apply_eq r x
      simp only [hr0, ↓reduceIte] at hdiag
      exact one_ne_zero (hAxy.symm.trans hdiag)
    · exact hcode x hx y hy hxy r hr1 hrd hAxy
  simp [hemp]

private lemma sum_macWilliams_d_sub_one_eq {X : Type*} [Fintype X] [DecidableEq X] {n d : ℕ}
    {A E : Fin (n + 1) → Matrix X X ℂ} {hA : IsAssociationScheme (0 : Fin (n + 1)) A}
    {hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (n + 1)) E} (hFSD : hE.IsFormallySelfDual)
    {b c : ℝ}
    (hP : ∀ j k : Fin (n + 1),
      firstEigenmatrix A E j k = ((delsarteMatrixP b c n j.val k.val : ℝ) : ℂ))
    (hd1 : 1 ≤ d) (hdn : d ≤ n) {Y : Set X} (hY : Y.Nonempty)
    (hcode : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∀ k : Fin (n + 1), 1 ≤ k.val → k.val < d → A k x y ≠ 1) :
    ∑ l : Fin (n + 1), qBinom b (n - l.val) (d - 1) * (macWilliamsTransform A E Y l).re =
      qBinom b n (d - 1) * c ^ (n - d + 1) := by
  have hid := delsarte_qBinom_macWilliams_sum_eq hFSD hP Y (s := d - 1) (by omega)
  rw [hid, Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, Nat.sub_zero, hA.innerDist_i₀ hY, one_mul]
    rw [qBinom_symm b (by omega : d - 1 ≤ n), show n - (d - 1) = n - d + 1 by omega]
  · intro r _ hr0
    rcases lt_or_ge r.val d with hrd | hdr
    · rw [innerDist_eq_zero_of_lt_d hA hY hcode
        (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hr0)) hrd, zero_mul]
    · rw [qBinom_eq_zero_of_lt b (by omega : n - r.val < n - (d - 1)), zero_mul, mul_zero]
  · simp

/-- **Delsarte--Goethals Singleton bound**: in a formally self-dual association scheme whose first
eigenmatrix is `delsarteMatrixP b c n` ($b \ge 0$, $c > 0$), every subset $Y \subseteq X$ with
minimum distance $d$ ($1 \le d \le n$) satisfies $|Y| \le c^{n - d + 1}$. -/
theorem delsarte_singleton_bound {X : Type*} [Fintype X] [DecidableEq X] {n d : ℕ}
    {A E : Fin (n + 1) → Matrix X X ℂ} {hA : IsAssociationScheme (0 : Fin (n + 1)) A}
    {hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (n + 1)) E} (hFSD : hE.IsFormallySelfDual)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (hP : ∀ j k : Fin (n + 1),
      firstEigenmatrix A E j k = ((delsarteMatrixP b c n j.val k.val : ℝ) : ℂ))
    (hd1 : 1 ≤ d) (hdn : d ≤ n) {Y : Set X}
    (hcode : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∀ k : Fin (n + 1), 1 ≤ k.val → k.val < d → A k x y ≠ 1) :
    (Y.ncard : ℝ) ≤ c ^ (n - d + 1) := by
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp only [Set.ncard_empty, Nat.cast_zero]; positivity
  · have heq := sum_macWilliams_d_sub_one_eq hFSD hP hd1 hdn hY hcode
    have hle_sum : qBinom b n (d - 1) * (Y.ncard : ℝ) ≤
        ∑ l : Fin (n + 1), qBinom b (n - l.val) (d - 1) * (macWilliamsTransform A E Y l).re := by
      have hterm0 : qBinom b n (d - 1) * (Y.ncard : ℝ) =
          qBinom b (n - (0 : Fin (n + 1)).val) (d - 1) * (macWilliamsTransform A E Y 0).re := by
        simp [hE.macWilliamsTransform_j₀ Y]
      rw [hterm0]
      exact Finset.single_le_sum (f := fun l : Fin (n + 1) ↦
        qBinom b (n - l.val) (d - 1) * (macWilliamsTransform A E Y l).re)
        (fun l _ ↦ mul_nonneg (qBinom_nonneg_of_nonneg hb _ _)
          (hE.re_macWilliamsTransform_nonneg Y l))
        (Finset.mem_univ 0)
    exact le_of_mul_le_mul_left (hle_sum.trans_eq heq) (qBinom_pos_of_nonneg hb (by omega))

/-- **Singleton-equality MacWilliams vanishing**: if a minimum-distance-$d$ code attains the
Delsarte--Goethals Singleton bound $|Y| = c^{n - d + 1}$, then $(a(Y) Q)_l = 0$ for every
$1 \le l \le n - d + 1$. -/
theorem macWilliamsTransform_eq_zero_of_delsarte_singleton_eq
    {X : Type*} [Fintype X] [DecidableEq X] {n d : ℕ}
    {A E : Fin (n + 1) → Matrix X X ℂ} {hA : IsAssociationScheme (0 : Fin (n + 1)) A}
    {hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (n + 1)) E} (hFSD : hE.IsFormallySelfDual)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (hP : ∀ j k : Fin (n + 1),
      firstEigenmatrix A E j k = ((delsarteMatrixP b c n j.val k.val : ℝ) : ℂ))
    (hd1 : 1 ≤ d) (hdn : d ≤ n) {Y : Set X}
    (hcode : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∀ k : Fin (n + 1), 1 ≤ k.val → k.val < d → A k x y ≠ 1)
    (heq : (Y.ncard : ℝ) = c ^ (n - d + 1))
    {l : Fin (n + 1)} (hl1 : 1 ≤ l.val) (hl2 : l.val ≤ n - d + 1) :
    macWilliamsTransform A E Y l = 0 := by
  have hY : Y.Nonempty := Set.nonempty_of_ncard_ne_zero fun h0 ↦
    (pow_pos hc (n - d + 1)).ne (by simpa [h0] using heq)
  have hlhs := sum_macWilliams_d_sub_one_eq hFSD hP hd1 hdn hY hcode
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))] at hlhs
  have hterm0 : qBinom b (n - (0 : Fin (n + 1)).val) (d - 1) * (macWilliamsTransform A E Y 0).re =
      qBinom b n (d - 1) * c ^ (n - d + 1) := by
    simp [hE.macWilliamsTransform_j₀ Y, heq]
  have hsum_erase :
      ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
        qBinom b (n - r.val) (d - 1) * (macWilliamsTransform A E Y r).re = 0 := by linarith
  have hnonneg : ∀ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
      0 ≤ qBinom b (n - r.val) (d - 1) * (macWilliamsTransform A E Y r).re := fun r _ ↦
    mul_nonneg (qBinom_nonneg_of_nonneg hb _ _) (hE.re_macWilliamsTransform_nonneg Y r)
  have hl_ne : l ≠ 0 := fun h ↦ by simp [h] at hl1
  have hl_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_erase l
    (Finset.mem_erase.mpr ⟨hl_ne, Finset.mem_univ l⟩)
  have hre0 : (macWilliamsTransform A E Y l).re = 0 :=
    (_root_.mul_eq_zero.mp hl_zero).resolve_left (qBinom_pos_of_nonneg hb (by omega)).ne'
  exact Complex.ext hre0 (hE.im_macWilliamsTransform_eq_zero Y l)

/-- **Exact inner distribution at Singleton equality**: if a minimum-distance-$d$ code $Y$
attains the Delsarte--Goethals Singleton bound $|Y| = c^{n - d + 1}$, then for every
$i \le n - d$,
$$a_{n - i}(Y) = \sum_{j = i}^{n - d} (-1)^{j - i} b^{\binom{j - i}{2}} \binom{j}{i}_b
\binom{n}{j}_b (c^{n - d + 1 - j} - 1).$$ -/
theorem innerDist_eq_of_delsarte_singleton_eq {X : Type*} [Fintype X] [DecidableEq X] {n d : ℕ}
    {A E : Fin (n + 1) → Matrix X X ℂ} {hA : IsAssociationScheme (0 : Fin (n + 1)) A}
    {hE : hA.IsPrimitiveIdempotentBasis (0 : Fin (n + 1)) E} (hFSD : hE.IsFormallySelfDual)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (hP : ∀ j k : Fin (n + 1),
      firstEigenmatrix A E j k = ((delsarteMatrixP b c n j.val k.val : ℝ) : ℂ))
    (hd1 : 1 ≤ d) (hdn : d ≤ n) {Y : Set X}
    (hcode : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∀ k : Fin (n + 1), 1 ≤ k.val → k.val < d → A k x y ≠ 1)
    (heq : (Y.ncard : ℝ) = c ^ (n - d + 1)) {i : ℕ} (hi : i ≤ n - d) :
    innerDist A Y ⟨n - i, by omega⟩ =
      ∑ j ∈ Finset.Icc i (n - d),
        (-1 : ℝ) ^ (j - i) * b ^ ((j - i).choose 2) * qBinom b j i * qBinom b n j *
          (c ^ (n - d + 1 - j) - 1) := by
  have hY : Y.Nonempty := Set.nonempty_of_ncard_ne_zero fun h0 ↦
    (pow_pos hc (n - d + 1)).ne (by simpa [h0] using heq)
  let f : ℕ → ℝ := fun t ↦ innerDist A Y ⟨n - t, Nat.lt_succ_of_le (Nat.sub_le n t)⟩
  let g : ℕ → ℝ := fun j ↦ qBinom b n j * (c ^ (n - d + 1 - j) - 1)
  have hfg : ∀ j ≤ n - d, ∑ s ∈ Finset.Icc j (n - d), f s * qBinom b s j = g j := by
    intro j hj
    have hid := delsarte_qBinom_macWilliams_sum_eq hFSD hP Y (s := n - j) (by omega)
    have hlhs :
        ∑ l : Fin (n + 1), qBinom b (n - l.val) (n - j) * (macWilliamsTransform A E Y l).re =
        qBinom b n j * c ^ (n - d + 1) := by
      rw [Finset.sum_eq_single 0]
      · simp [hE.macWilliamsTransform_j₀ Y, heq, qBinom_symm b (by omega : j ≤ n)]
      · intro l _ hl0
        rcases le_or_gt l.val j with hlj | hjl
        · have hmw0 := macWilliamsTransform_eq_zero_of_delsarte_singleton_eq hFSD hb hc hP hd1 hdn
            hcode heq (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hl0)) (by omega)
          rw [hmw0, Complex.zero_re, mul_zero]
        · rw [qBinom_eq_zero_of_lt b (by omega : n - l.val < n - j), zero_mul]
      · simp
    have hsplit :
        ∑ r : Fin (n + 1), innerDist A Y r * (qBinom b (n - r.val) j * c ^ j) =
        qBinom b n j * c ^ j +
          (∑ s ∈ Finset.Icc j (n - d), f s * qBinom b s j) * c ^ j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      have h0 : innerDist A Y 0 * (qBinom b (n - (0 : Fin (n + 1)).val) j * c ^ j) =
          qBinom b n j * c ^ j := by simp [hA.innerDist_i₀ hY]
      rw [h0]; congr 1
      have hrest_eq :
          ∑ r ∈ Finset.univ.erase (0 : Fin (n + 1)),
            innerDist A Y r * (qBinom b (n - r.val) j * c ^ j) =
          ∑ r ∈ (Finset.univ.erase (0 : Fin (n + 1))).filter (fun r : Fin (n + 1) ↦ d ≤ r.val),
            (innerDist A Y r * qBinom b (n - r.val) j) * c ^ j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        by_cases hdr : d ≤ r.val
        · simp only [hdr, ↓reduceIte]; ring
        · have hr1 := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne (Finset.mem_erase.mp hr).1)
          rw [innerDist_eq_zero_of_lt_d hA hY hcode hr1 (not_le.mp hdr), zero_mul,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hdr)]
      rw [hrest_eq, ← Finset.sum_mul]; congr 1
      have hbij :
          ∑ r ∈ (Finset.univ.erase (0 : Fin (n + 1))).filter (fun r : Fin (n + 1) ↦ d ≤ r.val),
            innerDist A Y r * qBinom b (n - r.val) j =
          ∑ s ∈ Finset.Icc 0 (n - d), f s * qBinom b s j := by
        refine Finset.sum_nbij (fun r ↦ n - r.val) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hr
          have hrn : r.val ≤ n := Nat.lt_succ_iff.mp r.isLt
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
        · intro r₁ _ r₂ _ h
          have hr1n : r₁.val ≤ n := Nat.lt_succ_iff.mp r₁.isLt
          have hr2n : r₂.val ≤ n := Nat.lt_succ_iff.mp r₂.isLt
          dsimp only at h
          exact Fin.ext (by omega)
        · intro s hs
          have hsnd : s ≤ n - d := (Finset.mem_Icc.mp hs).2
          refine ⟨⟨n - s, by omega⟩, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
            and_true]
          exact ⟨Fin.ext_iff.not.mpr (by simp only [Fin.val_zero]; omega), by omega⟩
        · intro r _
          have hrn' : r.val ≤ n := Nat.lt_succ_iff.mp r.isLt
          dsimp only [f]; congr 2; exact Fin.ext (by dsimp only; omega)
      rw [hbij]
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le j))
        fun s hs hns ↦ ?_).symm
      have hsj : s < j := by
        simp only [Finset.mem_Icc, not_and, not_le] at hs hns
        by_contra! hle; exact absurd hs.2 (hns hle).not_ge
      rw [qBinom_eq_zero_of_lt b hsj, mul_zero]
    rw [show n - (n - j) = j by omega] at hid
    have heq_mul : qBinom b n j * c ^ (n - d + 1) =
        qBinom b n j * c ^ j + (∑ s ∈ Finset.Icc j (n - d), f s * qBinom b s j) * c ^ j :=
      hlhs.symm.trans (hid.trans hsplit)
    have hc_split : c ^ (n - d + 1) = c ^ (n - d + 1 - j) * c ^ j := by
      rw [← pow_add, show n - d + 1 - j + j = n - d + 1 by omega]
    have hmul_sub : (∑ s ∈ Finset.Icc j (n - d), f s * qBinom b s j) * c ^ j =
        (qBinom b n j * (c ^ (n - d + 1 - j) - 1)) * c ^ j := by
      rw [hc_split] at heq_mul; linarith
    exact mul_right_cancel₀ (pow_pos hc j).ne' hmul_sub
  have hinv := qBinom_inversion b (n - d) f g hfg i hi
  exact hinv.trans (Finset.sum_congr rfl fun j _ ↦ by dsimp only [g]; ring)

end AssociationScheme

end SingletonAndEqualityBounds

section ConcreteWitnesses

namespace AssociationScheme

/-- Hamming-weight class map on $(\mathbb{Z}/2\mathbb{Z})^2$ into $\mathrm{Fin}\,3$. -/
def zmod2SqClass (g : ZMod 2 × ZMod 2) : Fin 3 :=
  if g = (0, 0) then 0 else if g.1 ≠ 0 ∧ g.2 ≠ 0 then 2 else 1

/-- Standard symmetric nondegenerate additive bicharacter on $(\mathbb{Z}/2\mathbb{Z})^2$:
$\chi(g, h) = (-1)^{g_1 h_1 + g_2 h_2}$. -/
def zmod2SqBichar (g h : ZMod 2 × ZMod 2) : ℂ :=
  (-1 : ℂ) ^ (g.1.val * h.1.val + g.2.val * h.2.val)

private lemma neg_one_pow_eq_ite (m : ℕ) : (-1 : ℂ) ^ m = if m % 2 = 0 then 1 else -1 := by
  rw [← Nat.div_add_mod m 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

private lemma zmod2_eq : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma fin3_eq : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide

private lemma fin3_ne : (1 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 ∧
    (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 := by decide

private lemma zmod2SqClass_vals : zmod2SqClass (0, 0) = 0 ∧ zmod2SqClass (1, 0) = 1 ∧
    zmod2SqClass (0, 1) = 1 ∧ zmod2SqClass (1, 1) = 2 := by decide

private lemma sum_zmod2Sq (f : ZMod 2 × ZMod 2 → ℂ) :
    ∑ h : ZMod 2 × ZMod 2, f h = f (0, 0) + f (1, 0) + f (0, 1) + f (1, 1) := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [Fintype.sum_prod_type, huniv]
  simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  ring

private lemma delsarteMatrixP_one_two_two (j k : Fin 3) :
    delsarteMatrixP (1 : ℝ) 2 2 j.val k.val =
      if j = 0 then (if k = 0 then 1 else if k = 1 then 2 else 1)
      else if j = 1 then (if k = 0 then 1 else if k = 1 then 0 else -1)
      else (if k = 0 then 1 else if k = 1 then -2 else 1) := by
  rw [delsarteMatrixP_def]
  fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
      qBinom_zero_right, qBinom_self, qBinom_one_right, qBinom_succ_succ,
      qBinom_zero_left_succ] <;> norm_num

private lemma zmod2Sq_bichar_props :
    (∀ g : ZMod 2 × ZMod 2, zmod2SqClass g = 0 ↔ g = 0) ∧
    (∀ g : ZMod 2 × ZMod 2, zmod2SqClass (-g) = zmod2SqClass g) ∧
    Function.Surjective zmod2SqClass ∧
    (∀ y, zmod2SqBichar 0 y = 1) ∧
    (∀ a b y, zmod2SqBichar (a + b) y = zmod2SqBichar a y * zmod2SqBichar b y) ∧
    (∀ a b, zmod2SqBichar a b = zmod2SqBichar b a) ∧
    (∀ a, (∀ y, zmod2SqBichar a y = 1) → a = 0) ∧
    (∀ g : ZMod 2 × ZMod 2, ∀ i : Fin 3,
      ∑ h ∈ Finset.univ.filter (fun h : ZMod 2 × ZMod 2 ↦ zmod2SqClass h = i),
        zmod2SqBichar g h =
        ((delsarteMatrixP (1 : ℝ) 2 2 (zmod2SqClass g).val i.val : ℝ) : ℂ)) := by
  refine ⟨by decide, by decide, fun i ↦ ?_, fun y ↦ by simp [zmod2SqBichar], ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> [exact ⟨(0, 0), by decide⟩; exact ⟨(1, 0), by decide⟩;
      exact ⟨(1, 1), by decide⟩]
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨y1, y2⟩
    have hmod : ((a1 + b1).val * y1.val + (a2 + b2).val * y2.val) % 2 =
        ((a1.val * y1.val + a2.val * y2.val) + (b1.val * y1.val + b2.val * y2.val)) % 2 := by
      revert a1 a2 b1 b2 y1 y2; decide
    simp only [zmod2SqBichar, Prod.fst_add, Prod.snd_add, neg_one_pow_eq_ite, hmod]
    rcases Nat.mod_two_eq_zero_or_one (a1.val * y1.val + a2.val * y2.val) with hu | hu <;>
      rcases Nat.mod_two_eq_zero_or_one (b1.val * y1.val + b2.val * y2.val) with hv | hv <;>
      simp [Nat.add_mod, hu, hv]
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩; simp only [zmod2SqBichar]; congr 1; ring
  · intro ⟨a1, a2⟩ h
    have h10 := h (1, 0); have h01 := h (0, 1)
    rcases zmod2_eq a1 with rfl | rfl <;> rcases zmod2_eq a2 with rfl | rfl
    · rfl
    · simp only [zmod2SqBichar, ZMod.val_zero, ZMod.val_one] at h01; norm_num at h01
    · simp only [zmod2SqBichar, ZMod.val_zero, ZMod.val_one] at h10; norm_num at h10
    · simp only [zmod2SqBichar, ZMod.val_one] at h10; norm_num at h10
  · intro ⟨g1, g2⟩ i
    rcases zmod2_eq g1 with rfl | rfl <;> rcases zmod2_eq g2 with rfl | rfl <;>
      rcases fin3_eq i with rfl | rfl | rfl <;>
      rw [delsarteMatrixP_one_two_two, Finset.sum_filter, sum_zmod2Sq] <;>
      simp only [zmod2SqClass_vals, zmod2SqBichar, ZMod.val_zero, ZMod.val_one, ↓reduceIte,
        fin3_ne] <;> norm_num

/-- **Translation bicharacter witness on $(\mathbb{Z}/2\mathbb{Z})^2$**: constructs the formally
self-dual Hamming scheme $H(2, 2)$ directly from `zmod2SqClass` and `zmod2SqBichar` via
`isFormallySelfDual_translationScheme_of_bichar`, identifies its eigenmatrices with
`delsarteMatrixP 1 2 2`, verifies the Singleton bound and equality inner distribution
$a_2(Y) = 1$ on $Y = \{(0, 0), (1, 1)\}$, and transfers intersection numbers to
`cycleFourSchemeAdj` via `intersectionNumber_eq_of_firstEigenmatrix_eq`. -/
theorem translationFourier_zmod2Sq_witness :
    ∃ (hsym : IsSymmAssociationScheme (0 : Fin 3) (translationSchemeAdj zmod2SqClass))
      (hBasis : hsym.1.IsPrimitiveIdempotentBasis 0
        (translationSchemeIdempotent zmod2SqClass zmod2SqBichar)),
      hBasis.IsFormallySelfDual ∧
      (∀ j k : Fin 3,
        firstEigenmatrix (translationSchemeAdj zmod2SqClass)
          (translationSchemeIdempotent zmod2SqClass zmod2SqBichar) j k =
          ((delsarteMatrixP (1 : ℝ) 2 2 j.val k.val : ℝ) : ℂ)) ∧
      innerDist (translationSchemeAdj zmod2SqClass)
        ({(0, 0), (1, 1)} : Set (ZMod 2 × ZMod 2)) 2 = 1 ∧
      (∀ i j k : Fin 3,
        intersectionNumber (translationSchemeAdj zmod2SqClass) i j k =
          intersectionNumber cycleFourSchemeAdj i j k) := by
  obtain ⟨hc₀, hcneg, hcsurj, hzero, hadd, hsym, hnondeg, hP⟩ := zmod2Sq_bichar_props
  obtain ⟨hsymScheme, hBasis, hFSD, hP_eq, _⟩ :=
    isFormallySelfDual_translationScheme_of_bichar hc₀ hcneg hcsurj hzero hadd hsym hnondeg
      (fun j i ↦ ((delsarteMatrixP (1 : ℝ) 2 2 j.val i.val : ℝ) : ℂ)) hP
  have hP_entry : ∀ j k : Fin 3,
      firstEigenmatrix (translationSchemeAdj zmod2SqClass)
        (translationSchemeIdempotent zmod2SqClass zmod2SqBichar) j k =
        ((delsarteMatrixP (1 : ℝ) 2 2 j.val k.val : ℝ) : ℂ) := fun j k ↦ by rw [hP_eq]; rfl
  let Y : Set (ZMod 2 × ZMod 2) := {(0, 0), (1, 1)}
  have hY_card : (Y.ncard : ℝ) = (2 : ℝ) ^ (2 - 2 + 1) := by
    rw [Set.ncard_pair (by decide)]; norm_num
  have hcode : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∀ k : Fin 3, 1 ≤ k.val → k.val < 2 →
      translationSchemeAdj zmod2SqClass k x y ≠ 1 := by
    intro x hx y hy hxy k hk1 hk2 h1
    obtain rfl : k = 1 := Fin.ext (by omega)
    simp only [Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rw [translationSchemeAdj_apply] at h1
    have hbad : ∀ p q : ZMod 2 × ZMod 2, (p = (0, 0) ∨ p = (1, 1)) →
        (q = (0, 0) ∨ q = (1, 1)) → p ≠ q → zmod2SqClass (q - p) ≠ 1 := by decide
    simp only [hbad x y hx hy hxy, ↓reduceIte] at h1
    exact zero_ne_one h1
  have ha2 := innerDist_eq_of_delsarte_singleton_eq hFSD (b := 1) (c := 2) (d := 2)
    zero_le_one zero_lt_two hP_entry (by omega) (by omega) hcode hY_card (i := 0) (by omega)
  simp only [Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton, pow_zero,
    qBinom_zero_right, mul_one, one_mul, one_pow] at ha2
  have hcf_P : firstEigenmatrix cycleFourSchemeAdj cycleFourSchemeIdempotent =
      firstEigenmatrix (translationSchemeAdj zmod2SqClass)
        (translationSchemeIdempotent zmod2SqClass zmod2SqBichar) := by
    obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := firstEigenmatrix_cycleFourScheme
    ext j k; rw [hP_entry j k, delsarteMatrixP_one_two_two j k]
    rcases fin3_eq j with rfl | rfl | rfl <;> rcases fin3_eq k with rfl | rfl | rfl <;>
      (first | rw [h00] | rw [h01] | rw [h02] | rw [h10] | rw [h11] | rw [h12] |
        rw [h20] | rw [h21] | rw [h22]) <;>
      simp only [↓reduceIte, fin3_ne] <;> norm_num
  have hint : ∀ i j k : Fin 3,
      intersectionNumber (translationSchemeAdj zmod2SqClass) i j k =
        intersectionNumber cycleFourSchemeAdj i j k := fun i j k ↦
    intersectionNumber_eq_of_firstEigenmatrix_eq hBasis
      isPrimitiveIdempotentBasis_cycleFourSchemeIdempotent hcf_P.symm i j k
  refine ⟨hsymScheme, hBasis, hFSD, hP_entry, ?_, hint⟩
  norm_num at ha2; exact ha2

/-- **Equivalence translation-scheme witness on $\mathbb{Z}/3\mathbb{Z}$**: the $1$-class complete
partition $c(g) = [g \ne 0]$ on $\mathbb{Z}/3\mathbb{Z}$ satisfies
`isSymmAssociationScheme_translationScheme_of_equiv` via `AddEquiv.refl` and `AddEquiv.neg`. -/
theorem isSymmAssociationScheme_zmodThree_of_equiv :
    IsSymmAssociationScheme (0 : Fin 2)
      (translationSchemeAdj fun g : ZMod 3 ↦ if g = 0 then (0 : Fin 2) else 1) := by
  let c : ZMod 3 → Fin 2 := fun g ↦ if g = 0 then 0 else 1
  refine isSymmAssociationScheme_translationScheme_of_equiv (c := c) (i₀ := 0) (by decide)
    (by decide) (fun i ↦ by fin_cases i <;> [exact ⟨0, by decide⟩; exact ⟨1, by decide⟩])
    fun i x y hx hy ↦ ?_
  have hi2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  have hz3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  rcases hi2 i with rfl | rfl <;> rcases hz3 x with rfl | rfl | rfl <;>
    rcases hz3 y with rfl | rfl | rfl <;> dsimp only [c] at hx hy <;>
    first
    | exact absurd hx (by decide)
    | exact absurd hy (by decide)
    | exact ⟨AddEquiv.refl (ZMod 3), fun _ ↦ rfl, rfl⟩
    | exact ⟨AddEquiv.neg (ZMod 3),
        fun g ↦ by dsimp [c]; by_cases hg : g = 0 <;> simp [hg], by decide⟩

/-- Explicit numerical verification of `delsarteMatrixP` over $\mathbb{Z}$ at $n = 2, b = 4, c = 8$
and its orthogonality identity $P^2 = 64 I_3$. -/
theorem delsarteMatrixP_two_four_eight_witness :
    (∀ k r : Fin 3,
      delsarteMatrixP (4 : ℤ) 8 2 k.val r.val =
        ![![1, 35, 28], ![1, 3, -4], ![1, -5, 4]] k r) ∧
    (Matrix.of fun k r : Fin 3 ↦ delsarteMatrixP (4 : ℤ) 8 2 k.val r.val) *
      (Matrix.of fun k r : Fin 3 ↦ delsarteMatrixP (4 : ℤ) 8 2 k.val r.val) =
      (64 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  have hentry : ∀ k r : Fin 3,
      delsarteMatrixP (4 : ℤ) 8 2 k.val r.val =
        ![![1, 35, 28], ![1, 3, -4], ![1, -5, 4]] k r := by
    intro k r; rw [delsarteMatrixP_def]
    fin_cases k <;> fin_cases r <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self,
        qBinom_zero_right, qBinom_self, qBinom_one_right, qBinom_succ_succ,
        qBinom_zero_left_succ] <;> decide
  refine ⟨hentry, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, hentry, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> decide

end AssociationScheme

end ConcreteWitnesses
