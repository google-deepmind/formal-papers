module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.Henselian
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField
public import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.BadPrimes
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.SelmerGroup
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.SelmerGroupA

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.ClassGroup
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.EtaleTwoDescent
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.RankBound
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.TwoTorsion
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Card
import TauCeti.RingTheory.DedekindDomain.ValuationOfNeZero
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Idempotent
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Henselian.SquareClasses

/-!
# Exact 2-Descent over Finite Fields, Good Odd Primes, and Selmer–Sha Cardinality

This module proves three foundational results in explicit `2`-descent for elliptic curves
$W : y^2 = f(x) = x^3 + a_2 x^2 + a_4 x + a_6$ in characteristic $\neq 2$ normal form:

1. **Exact `2`-descent over finite fields**: over any finite field $F$ of odd characteristic,
   the `x - T` descent map $\mu : W(F) \to W.M = (F[X]/(f))^\times / \square$ has image
   equal to the full norm-square kernel $\ker(\mathrm{normM})$.
2. **Henselian square-lifting and exact local `2`-descent at good odd primes**: for any
   Henselian local ring $O$ with $2 \in O^\times$, reduction modulo the maximal ideal induces
   a bijection on unit square classes $W_O.M \xrightarrow{\sim} W_k.M$. Over the completion
   $K_v$ at a good odd finite place $v$ of a Dedekind domain $R$ with finite residue field
   $R / \mathfrak{p}_v$, the local descent image equals the intersection of unramified square
   classes $A(\emptyset, 2)$ with $\ker(\mathrm{normM})$. Consequently every unit representative
   over $\mathcal{O}_v$ with square norm, and every global class in
   $A(S, 2) \cap \ker(\mathrm{normM})$ at $v \notin S \cup \mathrm{badPrimes}(W)$, satisfies
   the local `2`-descent condition at $v$.
3. **Exact `2`-descent cardinality and parity**: over a number field $K$, the cardinality of
   the explicit `2`-Selmer group factors as
   $2^{\mathrm{rank}\,W(K)} \cdot |W(K)[2]| \cdot |\mathrm{Sha}(W/K)[2]|$, yielding sharp
   rank-`0` and rank-`1` criteria from Selmer size and squareness of $|\mathrm{Sha}(W/K)[2]|$.

## Main declarations

- `WeierstrassCurve.Affine.normM_surjective`: `W.normM` is surjective over every field.
- `WeierstrassCurve.Affine.card_units_mod_sq_of_finite`: for a finite field $E$ of odd
  characteristic, $|E^\times / (E^\times)^2| = 2$.
- `WeierstrassCurve.Affine.card_M_of_finite`,
  `WeierstrassCurve.Affine.card_ker_normM_of_finite`,
  `WeierstrassCurve.Affine.card_range_μ_of_finite`, and
  `WeierstrassCurve.Affine.range_μ_eq_ker_normM_of_finite`: over a finite field of odd
  characteristic, $|W.M| = 2^k$, $|\ker(\mathrm{normM})| = 2^{k-1} = |W(F)[2]|$, and
  $\mathrm{im}(\mu) = \ker(\mathrm{normM})$.
- `WeierstrassCurve.Affine.ker_mapA_residue`,
  `WeierstrassCurve.Affine.mapA_residue_surjective`,
  `WeierstrassCurve.Affine.localRes_residueField_bijective`, and
  `WeierstrassCurve.Affine.isSquare_unit_iff_mapA_residue`: over a Henselian local ring $O$
  with $2 \in O^\times$, reduction to the residue field is bijective on unit square classes
  of $O[X]/(f)$.
- `WeierstrassCurve.Affine.range_μ_eq_selmerGroupA_empty_inf_ker_normM_of_integral`,
  `WeierstrassCurve.Affine.range_μ_eq_selmerGroupA_empty_inf_ker_normM`,
  `WeierstrassCurve.Affine.mem_range_μ_of_good_odd_of_unit`, and
  `WeierstrassCurve.Affine.mem_localCondition_of_selmerGroupA_of_notMem_badPrimes`: exact
  local `2`-descent image at a good odd finite place with finite residue field, unit-lifting
  criterion, and global-to-local unramified condition.
- `WeierstrassCurve.card_range_μ_mul_card_sha_two_eq_card_selmerGroup₂`,
  `WeierstrassCurve.two_pow_finrank_mul_card_two_torsion_mul_card_sha_two_eq_card_selmerGroup₂`,
  `WeierstrassCurve.finrank_eq_zero_of_card_selmerGroup₂_eq_two_torsion`, and
  `WeierstrassCurve.finrank_eq_one_and_range_μ_eq_selmerGroup₂_of_card_eq_four`: exact
  `2`-descent cardinality formula and rank-`0` / rank-`1` parity criteria over a number field.
- `WeierstrassCurve.Affine.card_range_μ_curveX3SubX_zmod_three`: concrete witness on
  $y^2 = x^3 - x$ over $\mathbb{F}_3$, where $|\mathrm{im}(\mu)| = |\ker(\mathrm{normM})| = 4$.

## References

* Adam Logan, David McKinnon, *Modular curves and bad reduction*, arXiv:2604.09536 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Polynomial IsDedekindDomain IsLocalRing

namespace WeierstrassCurve.Affine

/-! ### Auxiliary group, polynomial, and norm identities -/

/-- Over any field, for a squarefree cubic `g`, `1 ≤ #factors` and
`2 ^ (#factors - 1) = #roots + 1`. -/
private theorem two_pow_card_factors_sub_one_eq_card_roots_add_one {K : Type*} [Field K]
    {g : K[X]} (hdeg : g.natDegree = 3) (hsq : Squarefree g) :
    1 ≤ Nat.card g.Factors ∧
      2 ^ (Nat.card g.Factors - 1) = Nat.card {x : K // g.eval x = 0} + 1 := by
  classical
  have : Finite g.Factors := Factors.finite hsq.ne_zero
  let _ : Fintype g.Factors := Fintype.ofFinite _
  have hsum : ∑ p : g.Factors, (p : K[X]).natDegree = 3 := by
    have h1 := Polynomial.sum_natDegree_normalizedFactors g
    rw [Factors.normalizedFactors_eq_map_univ_val hsq, Multiset.map_map, hdeg] at h1
    simpa only [Finset.sum_eq_multiset_sum, Function.comp_apply] using h1
  have hpos : ∀ p : g.Factors, 1 ≤ (p : K[X]).natDegree := fun p ↦
    Nat.succ_le_of_lt p.irreducible.natDegree_pos
  set s1 : Finset g.Factors := Finset.univ.filter fun p ↦ (p : K[X]).natDegree = 1
  set s2 : Finset g.Factors := Finset.univ.filter fun p ↦ (p : K[X]).natDegree ≠ 1
  have hdisj : Disjoint s1 s2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : s1 ∪ s2 = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, s1, s2]
    exact eq_or_ne _ 1
  have hcard : Nat.card g.Factors = s1.card + s2.card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hunion,
      Finset.card_union_of_disjoint hdisj]
  have hsum_s1 : ∑ p ∈ s1, (p : K[X]).natDegree = s1.card :=
    calc ∑ p ∈ s1, (p : K[X]).natDegree = ∑ _ ∈ s1, 1 :=
          Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2
      _ = s1.card := by simp
  have hsum_split : s1.card + ∑ p ∈ s2, (p : K[X]).natDegree = 3 := by
    rw [← hsum, ← hunion, Finset.sum_union hdisj, hsum_s1]
  have hs2_ge : 2 * s2.card ≤ ∑ p ∈ s2, (p : K[X]).natDegree :=
    calc 2 * s2.card = ∑ _ ∈ s2, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ s2, (p : K[X]).natDegree := Finset.sum_le_sum fun p hp ↦ by
          have := hpos p; have := (Finset.mem_filter.mp hp).2; omega
  have hs1_eq : s1.card = Nat.card {x : K // g.eval x = 0} := by
    rw [← Fintype.card_coe s1, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr <|
      (Equiv.subtypeEquivRight fun p ↦ by simp [s1]).trans Factors.linearEquivRoots
  have hs2_zero : s2.card = 0 ↔ ∑ p ∈ s2, (p : K[X]).natDegree = 0 := by
    refine ⟨fun h ↦ by rw [Finset.card_eq_zero.mp h]; simp, fun h ↦ by
      by_contra hne
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      have := Finset.single_le_sum (f := fun q : g.Factors ↦ (q : K[X]).natDegree)
        (fun _ _ ↦ Nat.zero_le _) hp
      have := hpos p; have := (Finset.mem_filter.mp hp).2; omega⟩
  rw [hcard, ← hs1_eq]
  have hs1_le : s1.card ≤ 3 := by omega
  interval_cases h : s1.card <;>
    (have hsum2 : ∑ p ∈ s2, (p : K[X]).natDegree = 3 - s1.card := by omega)
  · have : s2.card ≠ 0 := fun h0 ↦ by rw [hs2_zero.mp h0] at hsum2; omega
    have : s2.card = 1 := by omega
    simp [this]
  · have : s2.card ≠ 0 := fun h0 ↦ by rw [hs2_zero.mp h0] at hsum2; omega
    have : s2.card = 1 := by omega
    simp [this]
  · have : s2.card ≠ 0 := fun h0 ↦ by rw [hs2_zero.mp h0] at hsum2; omega
    omega
  · simp [hs2_zero.mpr (by omega)]

/-- For a finite commutative group `G` and endomorphism `φ : G →* G`, `|G ⧸ im φ| = |ker φ|`. -/
private theorem natCard_quotient_range_eq_ker {G : Type*} [CommGroup G] [Finite G]
    (φ : G →* G) : Nat.card (G ⧸ φ.range) = Nat.card φ.ker := by
  have h1 := (Subgroup.card_eq_card_quotient_mul_card_subgroup φ.range).symm
  have h2 := Subgroup.card_ker_mul_card_range φ
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := φ.range)) (by linarith)

/-- For a finite additive commutative group `G` and endomorphism `φ : G →+ G`,
`|G ⧸ im φ| = |ker φ|`. -/
private theorem natCard_quotient_range_eq_ker_add {G : Type*} [AddCommGroup G] [Finite G]
    (φ : G →+ G) : Nat.card (G ⧸ φ.range) = Nat.card φ.ker := by
  have h1 := (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range).symm
  have h2 := AddSubgroup.card_ker_mul_card_range φ
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := φ.range)) (by linarith)

/-- The set of affine points of a Weierstrass curve over a finite field is finite. -/
private theorem finite_point_of_finite {F : Type*} [Field F] [Finite F] (W : Affine F) :
    Finite W.Point := by
  let f : W.Point → Option (F × F)
    | 0 => none
    | .some x y _ => some (x, y)
  exact Finite.of_injective f fun P Q h ↦ by cases P <;> cases Q <;> cases h <;> rfl

/-- Over nontrivial commutative rings `R`, `S` with `[Algebra R S]`, the algebra norm on
`W.A = AdjoinRoot W.f` commutes with the base-change map `W.mapA S`. -/
private theorem algebraMap_norm_eq_norm_mapA {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Nontrivial S] (W : Affine R) (a : W.A) :
    algebraMap R S (Algebra.norm R a) = Algebra.norm S (W.mapA S a) := by
  let pbR : PowerBasis R W.A := AdjoinRoot.powerBasis' W.monic_f
  let pbS : PowerBasis S (W⁄S).toAffine.A := AdjoinRoot.powerBasis' (W⁄S).toAffine.monic_f
  have hdim : pbR.dim = pbS.dim := by
    change W.f.natDegree = (W⁄S).toAffine.f.natDegree
    rw [W.baseChange_f, W.monic_f.natDegree_map]
  have hmap_gen : W.mapA S pbR.gen = pbS.gen := by
    change W.mapA S (AdjoinRoot.mk W.f X) = AdjoinRoot.mk (W⁄S).toAffine.f X
    rw [mapA_mk, Polynomial.map_X]
  have hmap_basis (i : Fin pbR.dim) :
      W.mapA S (pbR.basis i) = pbS.basis (i.cast hdim) := by
    rw [pbR.basis_eq_pow, pbS.basis_eq_pow, map_pow, hmap_gen]; rfl
  rw [Algebra.norm_eq_matrix_det pbR.basis a, Algebra.norm_eq_matrix_det pbS.basis (W.mapA S a),
    RingHom.map_det]
  have hmat : (algebraMap R S).mapMatrix (Algebra.leftMulMatrix pbR.basis a) =
      (Algebra.leftMulMatrix pbS.basis (W.mapA S a)).submatrix (Fin.cast hdim) (Fin.cast hdim) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
      Algebra.leftMulMatrix_eq_repr_mul]
    have hrepr := congrArg (W.mapA S) (pbR.basis.sum_repr (a * pbR.basis j))
    rw [map_sum] at hrepr
    have hsum : W.mapA S a * pbS.basis (j.cast hdim) =
        ∑ k : Fin pbR.dim,
          algebraMap R S (pbR.basis.repr (a * pbR.basis j) k) • pbS.basis (k.cast hdim) := by
      rw [← hmap_basis j, ← map_mul, ← hrepr]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Algebra.smul_def, map_mul, Algebra.smul_def, hmap_basis k]
      congr 1
      change W.mapA S (AdjoinRoot.mk W.f (C (pbR.basis.repr (a * pbR.basis j) k))) =
        AdjoinRoot.mk (W⁄S).toAffine.f (C (algebraMap R S (pbR.basis.repr (a * pbR.basis j) k)))
      rw [mapA_mk, Polynomial.map_C]
    have heq := congrArg
      (fun x ↦ FunLike.evalLinearMap S _ (i.cast hdim) (pbS.basis.repr x)) hsum
    change pbS.basis.repr (W.mapA S a * pbS.basis (j.cast hdim)) (i.cast hdim) =
      FunLike.evalLinearMap S _ (i.cast hdim) (pbS.basis.repr _) at heq
    rw [map_sum, map_sum, Finset.sum_eq_single i] at heq
    · simp only [FunLike.evalLinearMap_apply, map_smul, pbS.basis.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one] at heq
      exact heq.symm
    · intro k _ hki
      have hne : Fin.cast hdim i ≠ Fin.cast hdim k := fun h ↦
        hki (Fin.ext (congrArg Fin.val h).symm)
      simp only [FunLike.evalLinearMap_apply, map_smul, pbS.basis.repr_self,
        Finsupp.single_eq_of_ne hne, smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hmat]
  exact (Matrix.det_reindex_self (finCongr hdim) _).symm

/-- If `m : W.M` lies in `W.normM.ker`, its local restriction to a field extension `L` lies in
`(W⁄L).toAffine.normM.ker`. -/
private theorem localRes_mem_ker_normM {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W : Affine K) {m : W.M} (hm : W.normM m = 1) :
    (W⁄L).toAffine.normM (W.localRes L m) = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hm
  obtain ⟨y, hy⟩ := hm
  rw [localRes_mk, normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
  refine ⟨algebraMap K L y, ?_⟩
  rw [← map_pow, hy]
  exact algebraMap_norm_eq_norm_mapA (S := L) W (u : W.A)

/-! ### Part 1: Exact `2`-descent image over finite fields of odd characteristic -/

section FiniteField

/-- **Surjectivity of `normM` over every field**: since `W.A = K[X]/(f)` has odd degree `3` over
`K`, the scalar embedding `u ↦ algebraMap K W.A u` satisfies `normM (u) = u ^ 3 = u` modulo
squares, giving an explicit right inverse to `W.normM`. -/
theorem normM_surjective {K : Type*} [Field K] (W : Affine K) :
    Function.Surjective W.normM := by
  intro q
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨QuotientGroup.mk (Units.map (algebraMap K W.A).toMonoidHom u), ?_⟩
  rw [normM_mk]
  have hnorm : Units.map (Algebra.norm K : W.A →* K)
      (Units.map (algebraMap K W.A).toMonoidHom u) = u ^ 3 := by
    ext
    change Algebra.norm K (algebraMap K W.A (u : K)) = (u : K) ^ 3
    rw [Algebra.norm_algebraMap, (AdjoinRoot.powerBasis W.f_ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, natDegree_f]
  rw [hnorm, show (u ^ 3 : Kˣ) = u * u ^ 2 by rw [pow_succ'], QuotientGroup.mk_mul,
    show (QuotientGroup.mk (u ^ 2) : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) = 1 from
      (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩, mul_one]

/-- Over a finite field `E` of odd characteristic (`(2 : E) ≠ 0`), the group of unit square
classes `Eˣ ⧸ (Eˣ)²` has cardinality `2`. -/
theorem card_units_mod_sq_of_finite (E : Type*) [Field E] [Finite E] (h2 : (2 : E) ≠ 0) :
    Nat.card (Eˣ ⧸ (powMonoidHom 2 : Eˣ →* Eˣ).range) = 2 := by
  classical
  let φ : Eˣ →* Eˣ := powMonoidHom 2
  rw [natCard_quotient_range_eq_ker φ]
  have hne : (-1 : Eˣ) ≠ 1 := fun h ↦ by
    have hval : (-1 : E) = 1 := congrArg Units.val h
    exact h2 (by linear_combination -hval)
  have hset : (φ.ker : Set Eˣ) = ({1, -1} : Set Eˣ) := by
    ext u
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply, Set.mem_insert_iff,
      Set.mem_singleton_iff, φ]
    rw [← Units.val_eq_one, Units.val_pow_eq_pow_val, sq_eq_one_iff,
      ← Units.val_eq_one, ← Units.val_inj, Units.val_neg, Units.val_one]
  rw [show Nat.card φ.ker = (φ.ker : Set Eˣ).ncard from Nat.card_coe_set_eq _,
    hset, Set.ncard_pair hne.symm]

variable {F : Type*} [Field F] [Finite F] (W : Affine F) [W.IsElliptic] [W.IsCharNeTwoNF]

/-- Over a finite field `F` of odd characteristic, `|W.M| = 2 ^ k` where `k` is the number of
monic irreducible factors of `W.f`. -/
theorem card_M_of_finite : Nat.card W.M = 2 ^ Nat.card W.f.Factors := by
  classical
  have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero W.ringChar_ne_two
  have : Finite W.f.Factors := Factors.finite W.f_ne_zero
  let _ : Fintype W.f.Factors := Fintype.ofFinite _
  rw [Nat.card_congr (AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).toEquiv,
    Nat.card_pi]
  have hfac (p : W.f.Factors) :
      Nat.card ((AdjoinRoot (p : F[X]))ˣ ⧸
        (powMonoidHom 2 : (AdjoinRoot (p : F[X]))ˣ →* _).range) = 2 := by
    have : Finite (AdjoinRoot (p : F[X])) := Module.finite_of_finite F
    have h2p : (2 : AdjoinRoot (p : F[X])) ≠ 0 := fun h ↦ by
      rw [← map_ofNat (algebraMap F (AdjoinRoot (p : F[X]))) 2] at h
      exact h2F ((map_eq_zero _).mp h)
    exact card_units_mod_sq_of_finite (AdjoinRoot (p : F[X])) h2p
  simp [hfac, Nat.card_eq_fintype_card]

/-- Over a finite field `F` of odd characteristic, `|ker normM| = 2 ^ (k - 1)` where `k` is the
number of monic irreducible factors of `W.f`. -/
theorem card_ker_normM_of_finite :
    Nat.card (normM (W := W)).ker = 2 ^ (Nat.card W.f.Factors - 1) := by
  have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero W.ringChar_ne_two
  have hM : Nat.card W.M = 2 ^ Nat.card W.f.Factors := W.card_M_of_finite
  have : Finite W.M := Nat.finite_of_card_ne_zero (by rw [hM]; positivity)
  have hcard_range : Nat.card (normM (W := W)).range = 2 := by
    rw [MonoidHom.range_eq_top.mpr W.normM_surjective, Subgroup.card_top]
    exact card_units_mod_sq_of_finite F h2F
  have hmul := Subgroup.card_ker_mul_card_range W.normM
  have hk_pos : 1 ≤ Nat.card W.f.Factors :=
    (two_pow_card_factors_sub_one_eq_card_roots_add_one W.natDegree_f W.squarefree_f).1
  rw [hcard_range, hM, show 2 ^ Nat.card W.f.Factors = 2 ^ (Nat.card W.f.Factors - 1) * 2 by
    rw [← pow_succ, Nat.sub_add_cancel hk_pos]] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul

/-- Over any finite field `F` of odd characteristic, the image of the `x - T` descent map has
cardinality equal to the `2`-torsion `#W(F)[2]`. -/
theorem card_range_μ_of_finite [DecidableEq F] :
    Nat.card (μ (W := W)).range = Nat.card (nsmulAddMonoidHom (α := W.Point) 2).ker := by
  have : Finite W.Point := finite_point_of_finite W
  rw [← Subgroup.index_ker (μ (W := W)), ker_μ_eq, AddSubgroup.index_toSubgroup,
    AddSubgroup.index_eq_card]
  exact natCard_quotient_range_eq_ker_add (nsmulAddMonoidHom (α := W.Point) 2)

/-- **Exact `2`-descent image over finite fields**: over any finite field `F` of odd
characteristic, the image of the descent map `μ : W(F) → W.M` is the entire kernel of the
norm map on square classes `W.normM`. -/
theorem range_μ_eq_ker_normM_of_finite [DecidableEq F] :
    (μ (W := W)).range = (normM (W := W)).ker := by
  have : Finite W.M := Nat.finite_of_card_ne_zero (by rw [W.card_M_of_finite]; positivity)
  have hcard_eq : Nat.card (μ (W := W)).range = Nat.card (normM (W := W)).ker := by
    rw [W.card_range_μ_of_finite, W.card_ker_normM_of_finite, W.card_ker_nsmul_two]
    exact (two_pow_card_factors_sub_one_eq_card_roots_add_one W.natDegree_f W.squarefree_f).2.symm
  exact Subgroup.eq_of_le_of_card_ge range_μ_le_ker_normM hcard_eq.ge

end FiniteField

/-! ### Part 2: Henselian square-lifting and good odd prime local `2`-descent -/

section HenselianSquareLifting

variable {O : Type*} [CommRing O] (W : Affine O)

/-- The kernel of `W.mapA (ResidueField O) : O[X]/(f) →+* k[X]/(f̄)` is the extended maximal
ideal `𝔪 · O[X]/(f)`. -/
theorem ker_mapA_residue [IsLocalRing O] :
    RingHom.ker (W.mapA (ResidueField O)) = (maximalIdeal O).map (algebraMap O W.A) := by
  refine le_antisymm ?_ ?_
  · intro a ha
    rw [RingHom.mem_ker] at ha
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    let r : O[X] := p %ₘ W.f
    have hmk : AdjoinRoot.mk W.f p = AdjoinRoot.mk W.f r := by
      rw [AdjoinRoot.mk_eq_mk]
      exact ⟨p /ₘ W.f, by linear_combination (Polynomial.modByMonic_add_div p W.f).symm⟩
    rw [hmk] at ha ⊢
    rw [mapA_mk, AdjoinRoot.mk_eq_zero] at ha
    have hrmap : r.map (residue O) = 0 := by
      have hdeg_f : (W⁄(ResidueField O)).toAffine.f.degree = W.f.degree := by
        rw [W.baseChange_f, W.monic_f.degree_map]
      exact Polynomial.eq_zero_of_dvd_of_degree_lt ha <|
        Polynomial.degree_map_le.trans_lt (hdeg_f ▸ Polynomial.degree_modByMonic_lt p W.monic_f)
    rw [r.as_sum_support_C_mul_X_pow, map_sum]
    refine Ideal.sum_mem _ fun n _ ↦ ?_
    rw [map_mul, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    rw [← residue_eq_zero_iff, ← Polynomial.coeff_map, hrmap, Polynomial.coeff_zero]
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change W.mapA (ResidueField O) (AdjoinRoot.mk W.f (C x)) = 0
    rw [mapA_mk, Polynomial.map_C]
    simp [IsLocalRing.ResidueField.algebraMap_eq, (residue_eq_zero_iff x).mpr hx]

/-- Over any local ring `O`, `W.mapA (ResidueField O) : O[X]/(f) →+* k[X]/(f̄)` is surjective. -/
theorem mapA_residue_surjective [IsLocalRing O] :
    Function.Surjective (W.mapA (ResidueField O)) := by
  intro y
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective y
  obtain ⟨p, hp⟩ := Polynomial.map_surjective (residue O) residue_surjective q
  exact ⟨AdjoinRoot.mk W.f p, by rw [mapA_mk, IsLocalRing.ResidueField.algebraMap_eq, hp]⟩

/-- Over a Henselian local ring `O` with `2` a unit, reduction to the residue field induces a
bijection on unit square classes `W.M →* (W⁄(ResidueField O)).toAffine.M`. -/
theorem localRes_residueField_bijective [HenselianLocalRing O] (h2 : IsUnit (2 : O)) :
    Function.Bijective (W.localRes (ResidueField O)) := by
  let φ := W.mapA (ResidueField O)
  let J : Ideal W.A := (maximalIdeal O).map (algebraMap O W.A)
  have : Module.Finite O W.A := W.monic_f.finite_adjoinRoot
  have : Algebra.IsIntegral O W.A := Algebra.IsIntegral.of_finite O W.A
  have hker : RingHom.ker φ = J := W.ker_mapA_residue
  have hsurj : Function.Surjective φ := W.mapA_residue_surjective
  have hloc : IsLocalHom φ := ⟨fun a ha ↦ by
    have : IsLocalHom (Ideal.Quotient.mk J) := _root_.isLocalHom_of_le_jacobson HenselianRing.jac
    let e := RingHom.quotientKerEquivOfSurjective hsurj
    have hq : IsUnit (Ideal.Quotient.mk (RingHom.ker φ) a) := by simpa [e] using ha.map e.symm
    rw [hker] at hq
    exact isUnit_of_map_unit (Ideal.Quotient.mk J) a hq⟩
  have hunits_surj : Function.Surjective (Units.map φ.toMonoidHom) := fun v ↦ by
    obtain ⟨a, ha⟩ := hsurj (v : (W⁄(ResidueField O)).toAffine.A)
    exact ⟨(isUnit_of_map_unit φ a (ha ▸ v.isUnit)).unit, Units.ext ha⟩
  constructor
  · rw [injective_iff_map_eq_one]
    intro m hm
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
    rw [localRes_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hm
    obtain ⟨tbar, htbar⟩ := hm
    have htbarU : IsUnit tbar := IsUnit.of_mul_eq_one (tbar * ↑(Units.map φ.toMonoidHom u)⁻¹) <|
      by rw [← mul_assoc, ← sq, htbar, Units.mul_inv]
    obtain ⟨t, ht⟩ := hunits_surj htbarU.unit
    let w : W.Aˣ := u * (t ^ 2)⁻¹
    have hw_ker : (w : W.A) - 1 ∈ J := by
      rw [← hker, RingHom.mem_ker, map_sub, map_one]
      have h1 : Units.map φ.toMonoidHom w = 1 := by
        simp only [w, map_mul, map_inv, map_pow, ht]
        rw [show htbarU.unit ^ 2 = Units.map φ.toMonoidHom u from
          Units.ext (by simpa [sq] using htbar), mul_inv_cancel]
      rw [show φ (w : W.A) = 1 from congrArg Units.val h1, sub_self]
    have h2A : IsUnit (2 : W.A) := by simpa [map_ofNat] using h2.map (algebraMap O W.A)
    obtain ⟨a, ha_sq, _⟩ :=
      TauCeti.HenselianRing.exists_pow_eq_and_sub_one_mem_of_sub_one_mem (le_refl J) h2A hw_ker
    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    refine ⟨a * (t : W.A), ?_⟩
    rw [mul_pow, ha_sq]
    change ((u * (t ^ 2)⁻¹ : W.Aˣ) : W.A) * ((t ^ 2 : W.Aˣ) : W.A) = u
    rw [← Units.val_mul, inv_mul_cancel_right]
  · intro q
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨u, rfl⟩ := hunits_surj v
    exact ⟨QuotientGroup.mk u, localRes_mk W (ResidueField O) u⟩

/-- **Henselian square-lifting in `O[X]/(f)`**: over a Henselian local ring `O` with `2` a unit,
a unit `u : W.Aˣ` is a square in `W.Aˣ` if and only if its reduction modulo the maximal ideal
is a square in `(W⁄(ResidueField O)).toAffine.Aˣ`. -/
theorem isSquare_unit_iff_mapA_residue [HenselianLocalRing O] (h2 : IsUnit (2 : O)) (u : W.Aˣ) :
    IsSquare u ↔ IsSquare (Units.map (W.mapA (ResidueField O)).toMonoidHom u) := by
  have hmk₁ : IsSquare u ↔ (QuotientGroup.mk u : W.M) = 1 := by
    rw [QuotientGroup.eq_one_iff]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, by simpa [powMonoidHom, sq] using hy.symm⟩,
      fun ⟨y, hy⟩ ↦ ⟨y, by simpa [powMonoidHom, sq] using hy.symm⟩⟩
  have hmk₂ : IsSquare (Units.map (W.mapA (ResidueField O)).toMonoidHom u) ↔
      (QuotientGroup.mk (Units.map (W.mapA (ResidueField O)).toMonoidHom u) :
        (W⁄(ResidueField O)).toAffine.M) = 1 := by
    rw [QuotientGroup.eq_one_iff]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, by simpa [powMonoidHom, sq] using hy.symm⟩,
      fun ⟨y, hy⟩ ↦ ⟨y, by simpa [powMonoidHom, sq] using hy.symm⟩⟩
  rw [hmk₁, hmk₂, ← localRes_mk W (ResidueField O) u,
    map_eq_one_iff _ (W.localRes_residueField_bijective h2).1]

end HenselianSquareLifting

/-! ### Good odd primes of a Dedekind domain -/

section GoodOddPrime

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- If `B` is finite over a local ring `O` with finite residue field, `B ⧸ 𝔪_O B` is finite. -/
private theorem finite_quot_maximalIdeal_map {O B : Type*} [CommRing O] [IsLocalRing O]
    [Finite (ResidueField O)] [CommRing B] [Algebra O B] [Module.Finite O B] :
    Finite (B ⧸ (maximalIdeal O).map (algebraMap O B)) := by
  classical
  let J : Ideal B := (maximalIdeal O).map (algebraMap O B)
  obtain ⟨n, gen, hgen⟩ := Module.Finite.exists_fin (R := O) (M := B)
  let f : (Fin n → ResidueField O) → B ⧸ J := fun c ↦
    Ideal.Quotient.mk J (∑ i : Fin n, algebraMap O B (Quotient.out (c i)) * gen i)
  refine Finite.of_surjective f fun y ↦ ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hb : b ∈ Submodule.span O (Set.range gen) := by rw [hgen]; trivial
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun O).mp hb
  refine ⟨fun i ↦ residue O (g i), ?_⟩
  simp only [f, ← hg]
  rw [Ideal.Quotient.eq, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun i _ ↦ ?_
  rw [Algebra.smul_def, ← sub_mul, ← map_sub]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
  exact Quotient.out_eq (residue O (g i))

/-- A finite integral domain `B` over a Henselian discrete valuation ring `O` with finite residue
field is a local ring. -/
private theorem isLocalRing_of_finite_henselian {O B : Type*} [CommRing O]
    [HenselianLocalRing O] [Finite (ResidueField O)]
    [CommRing B] [IsDomain B] [Algebra O B] [Module.Finite O B] :
    IsLocalRing B := by
  have : Algebra.IsIntegral O B := Algebra.IsIntegral.of_finite O B
  let J : Ideal B := (maximalIdeal O).map (algebraMap O B)
  have : Finite (B ⧸ J) := finite_quot_maximalIdeal_map (O := O) (B := B)
  have : IsArtinianRing (B ⧸ J) := isArtinian_of_finite
  exact TauCeti.HenselianRing.isLocalRing_of_forall_isIdempotentElem J fun _ he ↦
    IsIdempotentElem.iff_eq_zero_or_one.mp he

/-- A finite local Dedekind domain `B` over a Henselian discrete valuation ring `O` with finite
residue field is itself a Henselian discrete valuation ring with finite residue field. -/
private theorem henselian_dvr_of_finite_henselian {O B : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [HenselianLocalRing O] [Finite (ResidueField O)]
    [CommRing B] [IsDedekindDomain B] [IsLocalRing B] [Algebra O B] [FaithfulSMul O B]
    [Module.Finite O B] :
    HenselianLocalRing B ∧ IsDiscreteValuationRing B ∧ Finite (ResidueField B) := by
  have : Algebra.IsIntegral O B := Algebra.IsIntegral.of_finite O B
  have hhens : HenselianLocalRing B := TauCeti.HenselianLocalRing.of_isIntegral O B
  have hnotfield : ¬ IsField B := fun hf ↦
    IsDiscreteValuationRing.not_isField O <|
      (Algebra.IsIntegral.isField_iff_isField (R := O) (S := B)
        (FaithfulSMul.algebraMap_injective O B)).mpr hf
  have hdvr : IsDiscreteValuationRing B :=
    ((IsDiscreteValuationRing.TFAE B hnotfield).out 1 3).mpr ‹IsDedekindDomain B›
  have : Finite (B ⧸ (maximalIdeal O).map (algebraMap O B)) :=
    finite_quot_maximalIdeal_map (O := O) (B := B)
  have hJ_le : (maximalIdeal O).map (algebraMap O B) ≤ maximalIdeal B :=
    Ideal.map_le_iff_le_comap.mpr
      (IsLocalRing.eq_maximalIdeal
        (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap O B)
          (Algebra.IsIntegral.isIntegral (R := O)) (maximalIdeal B))).ge
  exact ⟨hhens, hdvr, Finite.of_surjective _ (Ideal.Quotient.factor_surjective hJ_le)⟩

/-- For a Henselian discrete valuation ring `B` with finite residue field of odd characteristic
and fraction field `L`, the unramified square-class subgroup `L⟮∅, 2⟯` is finite of cardinality
at most `2`. -/
private theorem card_selmerGroup_empty_le_two_of_dvr {B L : Type*} [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [HenselianLocalRing B] [Finite (ResidueField B)]
    [Field L] [Algebra B L] [IsFractionRing B L] (h2 : IsUnit (2 : B)) :
    Finite (IsDedekindDomain.selmerGroup (R := B) (K := L) (S := ∅) (n := 2)) ∧
      Nat.card (IsDedekindDomain.selmerGroup (R := B) (K := L) (S := ∅) (n := 2)) ≤ 2 := by
  classical
  have h2res : (2 : ResidueField B) ≠ 0 := by
    have h := (h2.map (residue B)).ne_zero; rwa [map_ofNat] at h
  let resQ : Bˣ ⧸ (powMonoidHom 2 : Bˣ →* Bˣ).range →*
      (ResidueField B)ˣ ⧸ (powMonoidHom 2 : (ResidueField B)ˣ →* (ResidueField B)ˣ).range :=
    QuotientGroup.map _ _ (Units.map (residue B).toMonoidHom) (by
      rintro _ ⟨u, rfl⟩; exact ⟨Units.map (residue B).toMonoidHom u, by simp [powMonoidHom]⟩)
  have hresQ_inj : Function.Injective resQ := by
    rw [injective_iff_map_eq_one]
    intro y hy
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
    rw [QuotientGroup.map_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hy
    obtain ⟨z, hz⟩ := hy
    obtain ⟨z', hz'⟩ := (TauCeti.HenselianLocalRing.isSquare_iff_residue_isSquare h2 u.isUnit).mpr
      ⟨z, by simpa [sq] using hz.symm⟩
    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    exact ⟨z', by simpa [sq] using hz'.symm⟩
  have : Finite ((ResidueField B)ˣ ⧸ (powMonoidHom 2 : (ResidueField B)ˣ →* _).range) :=
    Quotient.finite _
  have : Finite (Bˣ ⧸ (powMonoidHom 2 : Bˣ →* Bˣ).range) :=
    Finite.of_injective resQ hresQ_inj
  have hsub_cl : Subsingleton (ClassGroup B) :=
    let _ : UniqueFactorizationMonoid B := inferInstance
    inferInstance
  have hcard_cl : Nat.card (powMonoidHom 2 : ClassGroup B →* ClassGroup B).ker = 1 :=
    Nat.card_unique
  have hcard_eq :
      Nat.card (IsDedekindDomain.selmerGroup (R := B) (K := L) (S := ∅) (n := 2)) =
        Nat.card (Bˣ ⧸ (powMonoidHom 2 : Bˣ →* Bˣ).range) := by
    rw [IsDedekindDomain.selmerGroup.card_empty_eq L 2, hcard_cl, mul_one, Subgroup.index_eq_card]
  have hle : Nat.card (Bˣ ⧸ (powMonoidHom 2 : Bˣ →* Bˣ).range) ≤ 2 :=
    (Nat.card_le_card_of_injective resQ hresQ_inj).trans_eq
      (card_units_mod_sq_of_finite (ResidueField B) h2res)
  exact ⟨Nat.finite_of_card_ne_zero (hcard_eq.symm ▸ Nat.card_pos.ne'), hcard_eq.trans_le hle⟩

/-- For an elliptic integral model `W₀` over `𝒪_v`, the roots of `(W₀⁄K_v).f` in `K_v` are in
bijection with the roots of the reduced cubic `(W₀.map residue).f` in `ResidueField 𝒪_v`. -/
private theorem card_roots_baseChange_eq_residue (v : HeightOneSpectrum R)
    (W₀ : Affine (v.adicCompletionIntegers K)) [W₀.IsElliptic] [W₀.IsCharNeTwoNF] :
    Nat.card {x : v.adicCompletion K // (W₀⁄(v.adicCompletion K)).toAffine.f.eval x = 0} =
      Nat.card {x : ResidueField (v.adicCompletionIntegers K) //
        (W₀.map (residue (v.adicCompletionIntegers K))).toAffine.f.eval x = 0} := by
  let Ov := v.adicCompletionIntegers K
  let Kv := v.adicCompletion K
  let Wv := (W₀⁄Kv).toAffine
  let Wk := (W₀.map (residue Ov)).toAffine
  have : Wk.IsElliptic := inferInstance
  have : Wk.IsCharNeTwoNF := W₀.isCharNeTwoNF_map (residue Ov)
  have hf_eq : W₀.f.map (algebraMap Ov Kv) = Wv.f := (W₀.baseChange_f Kv).symm
  have hroot_mem (x : Kv) (hx : Wv.f.eval x = 0) : x ∈ Ov := by
    have hint : _root_.IsIntegral Ov x :=
      ⟨W₀.f, W₀.monic_f, by rw [← Polynomial.eval_map, hf_eq, hx]⟩
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    exact hy ▸ y.property
  have hWO_eval (y : Ov) (hx : Wv.f.eval (y : Kv) = 0) : W₀.f.eval y = 0 := by
    apply Subtype.ext
    change algebraMap Ov Kv (W₀.f.eval y) = 0
    rw [← W₀.eval_baseChange_f Kv y]
    exact hx
  let red : {x : Kv // Wv.f.eval x = 0} → {x : ResidueField Ov // Wk.f.eval x = 0} :=
    fun x ↦ ⟨residue Ov ⟨x.val, hroot_mem x.val x.property⟩, by
      change (W₀.map (residue Ov)).toAffine.f.eval (residue Ov ⟨x.val,
        hroot_mem x.val x.property⟩) =
        0
      rw [W₀.eval_map_f (residue Ov), hWO_eval ⟨x.val, hroot_mem x.val x.property⟩ x.property,
        map_zero]⟩
  refine Nat.card_congr (Equiv.ofBijective red ⟨?_, ?_⟩)
  · intro x y hxy
    have hxO : W₀.f.eval ⟨x.val, hroot_mem x.val x.property⟩ = 0 := hWO_eval _ x.property
    have hyO : W₀.f.eval ⟨y.val, hroot_mem y.val y.property⟩ = 0 := hWO_eval _ y.property
    have hres : residue Ov ⟨x.val, hroot_mem x.val x.property⟩ =
      residue Ov ⟨y.val, hroot_mem y.val y.property⟩ :=
      congrArg Subtype.val hxy
    by_contra hne
    have hneO : (⟨x.val, hroot_mem x.val x.property⟩ : Ov) ≠ ⟨y.val, hroot_mem y.val y.property⟩ :=
      fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : Ov → Kv) h))
    have hfac := congrArg (Polynomial.eval ⟨y.val, hroot_mem y.val y.property⟩)
      (W₀.fCofactor_mul_eq ⟨x.val, hroot_mem x.val x.property⟩)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      hxO, hyO, sub_zero] at hfac
    have hcof0 : (W₀.fCofactor ⟨x.val, hroot_mem x.val x.property⟩).eval ⟨y.val,
      hroot_mem y.val y.property⟩ = 0 :=
      (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hneO.symm)
    have hcof_res : (Wk.fCofactor (residue Ov ⟨x.val, hroot_mem x.val x.property⟩)).eval
        (residue Ov ⟨x.val, hroot_mem x.val x.property⟩) = 0 := by
      have hmap := congrArg (residue Ov) hcof0
      rw [map_zero, ← Polynomial.eval_map_apply, W₀.map_fCofactor (residue Ov), ← hres] at hmap
      exact hmap
    rw [Wk.eval_fCofactor_self] at hcof_res
    exact Wk.deriv_f_ne_zero (by
      change (W₀.map (residue Ov)).toAffine.f.eval (residue Ov ⟨x.val,
        hroot_mem x.val x.property⟩) =
        0
      rw [W₀.eval_map_f (residue Ov), hxO, map_zero]) hcof_res
  · intro ⟨xbar, hxbar⟩
    obtain ⟨x₀, rfl⟩ := residue_surjective xbar
    have hmem : W₀.f.eval x₀ ∈ maximalIdeal Ov := by
      rw [← residue_eq_zero_iff, ← W₀.eval_map_f (residue Ov)]
      exact hxbar
    have hderiv_res : residue Ov (W₀.f.derivative.eval x₀) ≠ 0 := by
      have h1 : (W₀.f.map (residue Ov)).derivative.eval (residue Ov x₀) =
          residue Ov (W₀.f.derivative.eval x₀) := by
        rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
      rw [← h1, ← W₀.map_f (residue Ov)]
      have hd := Wk.deriv_f_ne_zero hxbar
      rw [Wk.derivative_f]
      simpa only [eval_add, eval_mul, eval_C, eval_pow, eval_X] using hd
    obtain ⟨y, hy_root, hy_res⟩ := HenselianLocalRing.is_henselian W₀.f W₀.monic_f x₀ hmem
      ((residue_ne_zero_iff_isUnit _).mp hderiv_res)
    have hy_Kv : Wv.f.eval (y : Kv) = 0 := by
      change (W₀⁄Kv).toAffine.f.eval (algebraMap Ov Kv y) = 0
      rw [W₀.eval_baseChange_f Kv y, hy_root.eq_zero, map_zero]
    exact ⟨⟨y, hy_Kv⟩, Subtype.ext ((Ideal.Quotient.eq).mpr hy_res)⟩

/-- Over the valuation ring `𝒪_v` of a finite place with finite residue field of odd
characteristic, there exists a unit `u₀ ∈ 𝒪_vˣ` that is not a square in `K_v`. -/
private theorem exists_nonsquare_unit_adicCompletionIntegers (v : HeightOneSpectrum R)
    [Finite (R ⧸ v.asIdeal)] (h2 : IsUnit (2 : v.adicCompletionIntegers K)) :
    ∃ u0 : (v.adicCompletionIntegers K)ˣ,
      ¬ IsSquare (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) (u0 : _)) := by
  let Kv := v.adicCompletion K
  let Ov := v.adicCompletionIntegers K
  let k := ResidueField Ov
  have : Finite k := v.finite_residueField_adicCompletionIntegers (K := K)
  have h2k : (2 : k) ≠ 0 := by
    have h := (h2.map (residue Ov)).ne_zero; rwa [map_ofNat] at h
  have hnontriv_k : Nontrivial (kˣ ⧸ (powMonoidHom 2 : kˣ →* kˣ).range) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [card_units_mod_sq_of_finite k h2k]; decide)
  obtain ⟨ubar_q, hubar_ne⟩ := exists_ne (1 : kˣ ⧸ (powMonoidHom 2 : kˣ →* kˣ).range)
  obtain ⟨ubar, rfl⟩ := QuotientGroup.mk_surjective ubar_q
  obtain ⟨u0_val, hu0_res⟩ := residue_surjective (R := Ov) (ubar : k)
  let u0 : Ovˣ := ((residue_ne_zero_iff_isUnit u0_val).mp (hu0_res.symm ▸ ubar.ne_zero)).unit
  refine ⟨u0, ?_⟩
  rintro ⟨z, hz⟩
  have hz_val : Valued.v z ^ 2 = 1 := by
    rw [← map_pow, sq, ← hz]
    exact (Valuation.valuationSubring.integers
      (Valued.v : Valuation Kv (WithZero (Multiplicative ℤ)))).isUnit_iff_valuation_eq_one.mp
      u0.isUnit
  have hz_one : Valued.v z = 1 := by
    have hne0 : Valued.v z ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hz_val; exact zero_ne_one hz_val
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hne0
    rw [← hm, ← WithZero.coe_pow, ← WithZero.coe_one, WithZero.coe_inj] at hz_val
    rw [← hm, (pow_eq_one_iff_left two_ne_zero).mp hz_val, WithZero.coe_one]
  have hres_sq : residue Ov ⟨z, le_of_eq hz_one⟩ ^ 2 = (ubar : k) := by
    rw [← map_pow, show (⟨z, le_of_eq hz_one⟩ : Ov) ^ 2 = (u0 : Ov) from
      Subtype.ext (by change z ^ 2 = (algebraMap Ov Kv (u0 : Ov)); rw [sq, hz])]
    exact hu0_res
  exact hubar_ne ((TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow _ _).mpr
    ⟨residue Ov ⟨z, le_of_eq hz_one⟩, hres_sq⟩)

/-- Generic membership characterization of `L⟮∅, 2⟯` avoiding heavy `whnf` on concrete rings. -/
private lemma selmerGroup_empty_mem_iff {B L : Type*} [CommRing B] [IsDedekindDomain B]
    [Field L] [Algebra B L] [IsFractionRing B L]
    (m : Lˣ ⧸ (powMonoidHom 2 : Lˣ →* Lˣ).range) :
    m ∈ IsDedekindDomain.selmerGroup (R := B) (K := L) (S := ∅) (n := 2) ↔
      ∀ w : HeightOneSpectrum B, w.valuationOfNeZeroMod 2 m = 1 :=
  ⟨fun h w ↦ h w (Set.notMem_empty w), fun h w _ ↦ h w⟩

/-- Upper bound `|A_{K_v}(∅, 2) ⊓ ker normM| ≤ 2 ^ (#factors - 1)` for an integral elliptic model
`W₀` over `𝒪_v` with `2 ∈ 𝒪_vˣ` and finite residue field. -/
private theorem card_selmerGroupA_empty_inf_ker_normM_le (v : HeightOneSpectrum R)
    [Finite (R ⧸ v.asIdeal)] (h2 : IsUnit (2 : v.adicCompletionIntegers K))
    (W₀ : Affine (v.adicCompletionIntegers K)) [W₀.IsElliptic] [W₀.IsCharNeTwoNF] :
    Finite ↥((W₀⁄(v.adicCompletion K)).toAffine.selmerGroupA (v.adicCompletionIntegers K) ∅ ⊓
        (W₀⁄(v.adicCompletion K)).toAffine.normM.ker) ∧
      Nat.card ↥((W₀⁄(v.adicCompletion K)).toAffine.selmerGroupA (v.adicCompletionIntegers K) ∅ ⊓
        (W₀⁄(v.adicCompletion K)).toAffine.normM.ker) ≤
        2 ^ (Nat.card (W₀⁄(v.adicCompletion K)).toAffine.f.Factors - 1) := by
  let Kv := v.adicCompletion K
  let Ov := v.adicCompletionIntegers K
  let Wv := (W₀⁄Kv).toAffine
  have : Finite (ResidueField Ov) := v.finite_residueField_adicCompletionIntegers (K := K)
  have : Finite Wv.f.Factors := Factors.finite Wv.f_ne_zero
  let _ : Fintype Wv.f.Factors := Fintype.ofFinite _
  have hfac (q : Wv.f.Factors) :
      Finite (Wv.selmerGroupFactor Ov ∅ q) ∧ Nat.card (Wv.selmerGroupFactor Ov ∅ q) ≤ 2 := by
    let Bq := Wv.ringOfIntegersFactor Ov q
    let Lq := AdjoinRoot (q : Kv[X])
    have : Algebra.IsSeparable Kv Lq := AdjoinRoot.isSeparable_of_separable Wv.separable_f q
    have : Module.Finite Ov Bq := IsIntegralClosure.finite Ov Kv Lq Bq
    have : IsLocalRing Bq := isLocalRing_of_finite_henselian (O := Ov) (B := Bq)
    obtain ⟨_, _, _⟩ := henselian_dvr_of_finite_henselian (O := Ov) (B := Bq)
    have h2B : IsUnit (2 : Bq) := by
      have h := h2.map (algebraMap Ov Bq); rwa [map_ofNat] at h
    have heq_sg : Wv.selmerGroupFactor Ov ∅ q =
        IsDedekindDomain.selmerGroup (R := Bq) (K := Lq) (S := ∅) (n := 2) := by
      ext m
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
      rw [Wv.mem_selmerGroupFactor_unit_iff Ov ∅ q u, HeightOneSpectrum.primesAbove_empty,
        selmerGroup_empty_mem_iff]
      simp only [Set.mem_empty_iff_false, not_false_eq_true, forall_const]
      exact forall_congr' fun w ↦ by
        rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff,
          ← HeightOneSpectrum.toAdd_valuationOfNeZero_eq_log]
        rfl
    rw [heq_sg]
    exact card_selmerGroup_empty_le_two_of_dvr (B := Bq) (L := Lq) h2B
  have hcard_A_eq := Wv.card_selmerGroupA Ov ∅
  have hfin_A : Finite (Wv.selmerGroupA Ov ∅) := by
    have hpos : 0 < Nat.card (Wv.selmerGroupA Ov ∅) := by
      rw [hcard_A_eq]; exact Finset.prod_pos fun q _ ↦ have := (hfac q).1; Nat.card_pos
    exact Nat.finite_of_card_ne_zero hpos.ne'
  have hcard_A_le : Nat.card (Wv.selmerGroupA Ov ∅) ≤ 2 ^ Nat.card Wv.f.Factors := by
    rw [hcard_A_eq, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod fun q _ ↦ (hfac q).2
  obtain ⟨u0, hu0_nsq⟩ := exists_nonsquare_unit_adicCompletionIntegers v h2
  let uKv : Kvˣ := Units.map (algebraMap Ov Kv).toMonoidHom u0
  let uA : Wv.Aˣ := Units.map (algebraMap Kv Wv.A).toMonoidHom uKv
  have huA_mem : QuotientGroup.mk uA ∈ Wv.selmerGroupA Ov ∅ := by
    rw [mem_selmerGroupA_iff]
    intro q
    rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
    intro w _
    have hval1 : w.valuationOfNeZero (Units.map
        (AdjoinRoot.projFactor Wv.f_ne_zero Wv.squarefree_f q).toRingHom.toMonoidHom uA) = 1 := by
      rw [HeightOneSpectrum.valuationOfNeZero_eq_one_iff]
      have heq_val : ((Units.map
          (AdjoinRoot.projFactor Wv.f_ne_zero Wv.squarefree_f q).toRingHom.toMonoidHom uA :
          (AdjoinRoot (q : Kv[X]))ˣ) : AdjoinRoot (q : Kv[X])) =
          algebraMap (Wv.ringOfIntegersFactor Ov q) (AdjoinRoot (q : Kv[X]))
            (algebraMap Ov (Wv.ringOfIntegersFactor Ov q) (u0 : Ov)) := by
        change AdjoinRoot.projFactor Wv.f_ne_zero Wv.squarefree_f q
            (algebraMap Kv Wv.A (algebraMap Ov Kv (u0 : Ov))) = _
        rw [AlgHom.commutes]
        exact (IsScalarTower.algebraMap_apply Ov Kv (AdjoinRoot (q : Kv[X])) (u0 : Ov)).symm.trans
          (IsScalarTower.algebraMap_apply Ov (Wv.ringOfIntegersFactor Ov q)
            (AdjoinRoot (q : Kv[X])) (u0 : Ov))
      rw [heq_val, HeightOneSpectrum.valuation_eq_one_iff_notMem]
      exact fun hmem ↦ w.isMaximal.ne_top
        (Ideal.eq_top_of_isUnit_mem _ hmem (u0.isUnit.map _))
    rw [hval1, toAdd_one]
    exact dvd_zero 2
  set φ := Wv.normM.domRestrict (Wv.selmerGroupA Ov ∅)
  have hφ_ne : φ ⟨QuotientGroup.mk uA, huA_mem⟩ ≠ 1 := by
    rw [MonoidHom.domRestrict_apply, normM_mk]
    have hnorm : Units.map (Algebra.norm Kv : Wv.A →* Kv) uA = uKv ^ 3 := by
      refine Units.ext ?_
      change Algebra.norm Kv (algebraMap Kv Wv.A (uKv : Kv)) = (uKv : Kv) ^ 3
      rw [Algebra.norm_algebraMap, (AdjoinRoot.powerBasis Wv.f_ne_zero).finrank,
        AdjoinRoot.powerBasis_dim, natDegree_f]
    rw [hnorm, show (uKv ^ 3 : Kvˣ) = uKv * uKv ^ 2 by rw [pow_succ'], QuotientGroup.mk_mul,
      show (QuotientGroup.mk (uKv ^ 2) : Kvˣ ⧸ (powMonoidHom 2 : Kvˣ →* Kvˣ).range) = 1 from
        (QuotientGroup.eq_one_iff _).mpr ⟨uKv, rfl⟩,
      mul_one, Ne, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    rintro ⟨z, hz⟩
    exact hu0_nsq ⟨z, by rw [← sq]; exact hz.symm⟩
  have : Finite φ.range := Finite.of_surjective _ φ.rangeRestrict_surjective
  have hrange_ge : 2 ≤ Nat.card φ.range :=
    Finite.one_lt_card_iff_nontrivial.mpr
      ⟨⟨1, ⟨_, ⟨_, rfl⟩⟩, fun h1 ↦ hφ_ne (congrArg Subtype.val h1).symm⟩⟩
  have hker_card : Nat.card ↥(Wv.selmerGroupA Ov ∅ ⊓ Wv.normM.ker) = Nat.card φ.ker :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩
        invFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hfin_inf : Finite ↥(Wv.selmerGroupA Ov ∅ ⊓ Wv.normM.ker) :=
    Finite.of_injective _ (Subgroup.inclusion_injective inf_le_left)
  have hk_pos : 1 ≤ Nat.card Wv.f.Factors :=
    (two_pow_card_factors_sub_one_eq_card_roots_add_one Wv.natDegree_f Wv.squarefree_f).1
  refine ⟨hfin_inf, ?_⟩
  have hmul : 2 * Nat.card ↥(Wv.selmerGroupA Ov ∅ ⊓ Wv.normM.ker) ≤
      2 * 2 ^ (Nat.card Wv.f.Factors - 1) :=
    calc 2 * Nat.card ↥(Wv.selmerGroupA Ov ∅ ⊓ Wv.normM.ker)
        = 2 * Nat.card φ.ker := by rw [hker_card]
      _ ≤ Nat.card φ.range * Nat.card φ.ker := Nat.mul_le_mul_right _ hrange_ge
      _ = Nat.card (Wv.selmerGroupA Ov ∅) := by
          rw [mul_comm]; exact Subgroup.card_ker_mul_card_range φ
      _ ≤ 2 ^ Nat.card Wv.f.Factors := hcard_A_le
      _ = 2 * 2 ^ (Nat.card Wv.f.Factors - 1) := by
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk_pos]
  exact Nat.le_of_mul_le_mul_left hmul (by norm_num)

/-- Congruence helper for `Nat.card (W.Point ⧸ 2 • W.Point)` along an equality of curves. -/
private lemma card_quot_nsmul_congr {k : Type*} [Field k] [DecidableEq k]
    {W₁ W₂ : Affine k} (h : W₁ = W₂) :
    Nat.card (W₁.Point ⧸ (nsmulAddMonoidHom (α := W₁.Point) 2).range) =
      Nat.card (W₂.Point ⧸ (nsmulAddMonoidHom (α := W₂.Point) 2).range) := by
  subst h; rfl

/-- **Exact local `2`-descent for an integral elliptic model over `𝒪_v`**: if `v` has finite
residue field and `2` is a unit in `𝒪_v = v.adicCompletionIntegers K`, then for any elliptic
model `W₀ : Affine 𝒪_v` in characteristic-`≠ 2` normal form, the descent image over `K_v` equals
`A_{K_v}(∅, 2) ⊓ ker(normM)`. -/
theorem range_μ_eq_selmerGroupA_empty_inf_ker_normM_of_integral (v : HeightOneSpectrum R)
    [Finite (R ⧸ v.asIdeal)] [DecidableEq (v.adicCompletion K)]
    (h2 : IsUnit (2 : v.adicCompletionIntegers K))
    (W₀ : Affine (v.adicCompletionIntegers K)) [W₀.IsElliptic] [W₀.IsCharNeTwoNF] :
    (μ (W := (W₀⁄(v.adicCompletion K)).toAffine)).range =
      (W₀⁄(v.adicCompletion K)).toAffine.selmerGroupA (v.adicCompletionIntegers K) ∅ ⊓
        (W₀⁄(v.adicCompletion K)).toAffine.normM.ker := by
  classical
  let Kv := v.adicCompletion K
  let Ov := v.adicCompletionIntegers K
  let Wv := (W₀⁄Kv).toAffine
  let k := ResidueField Ov
  have : Finite k := v.finite_residueField_adicCompletionIntegers (K := K)
  let Wk := (W₀.map (residue Ov)).toAffine
  have : Wk.IsElliptic := inferInstance
  have : Wk.IsCharNeTwoNF := W₀.isCharNeTwoNF_map (residue Ov)
  have : HenselianLocalRing
      (Valued.v : Valuation Kv (WithZero (Multiplicative ℤ))).valuationSubring :=
    inferInstanceAs (HenselianLocalRing Ov)
  -- 1. Inclusion `im μ ≤ A(∅, 2) ⊓ ker normM`.
  have hle : (μ (W := Wv)).range ≤ Wv.selmerGroupA Ov ∅ ⊓ Wv.normM.ker := by
    refine le_inf ?_ range_μ_le_ker_normM
    have hdiscr_unit : IsUnit W₀.f.discr := by
      have hΔ : IsUnit W₀.Δ := W₀.isUnit_Δ
      rw [W₀.Δ_eq_sixteen_mul_discr_f] at hΔ
      exact isUnit_of_mul_isUnit_right hΔ
    refine Wv.range_μ_le_selmerGroupA (S := ∅) Ov
      (fun P _ ↦ HeightOneSpectrum.valuation_le_one P W₀.a₂)
      (fun P _ ↦ HeightOneSpectrum.valuation_le_one P W₀.a₄)
      (fun P _ ↦ HeightOneSpectrum.valuation_le_one P W₀.a₆)
      (fun P _ ↦ by
        rw [W₀.baseChange_discr_f Kv, HeightOneSpectrum.valuation_eq_one_iff_notMem]
        exact fun hmem ↦ P.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hdiscr_unit))
  -- 2. Upper bound `|A(∅, 2) ⊓ ker normM| ≤ 2 ^ (r - 1)`.
  obtain ⟨hfin_inf, hcard_inf_le⟩ := card_selmerGroupA_empty_inf_ker_normM_le v h2 W₀
  -- 3. Lower bound `2 ^ (r - 1) ≤ |(μ W_v).range|` via `reductionHom_surjective`.
  have : WeierstrassCurve.IsIntegral
      (Valued.v : Valuation Kv (WithZero (Multiplicative ℤ))).valuationSubring (W₀⁄Kv) :=
    ⟨W₀, rfl⟩
  have hint_eq : WeierstrassCurve.integralModel Ov (W₀⁄Kv) = W₀ :=
    WeierstrassCurve.integralModel_baseChange_self W₀
  have : (WeierstrassCurve.integralModel
      (Valued.v : Valuation Kv (WithZero (Multiplicative ℤ))).valuationSubring
      (W₀⁄Kv)).IsElliptic := by
    change (WeierstrassCurve.integralModel Ov (W₀⁄Kv)).IsElliptic
    rw [hint_eq]; exact inferInstance
  let redHom := Point.reductionHom
    (Valued.v : Valuation Kv (WithZero (Multiplicative ℤ))) (W := Wv)
  have hred_surj : Function.Surjective redHom :=
    Point.reductionHom_surjective (Valued.v : Valuation Kv (WithZero (Multiplicative ℤ)))
  let Wk' := ((WeierstrassCurve.integralModel Ov (W₀⁄Kv)).map (residue Ov)).toAffine
  let qmap : Wv.Point ⧸ (nsmulAddMonoidHom (α := Wv.Point) 2).range →+
      Wk'.Point ⧸ (nsmulAddMonoidHom (α := Wk'.Point) 2).range :=
    QuotientAddGroup.map _ _ redHom (by
      rintro _ ⟨P, rfl⟩; exact ⟨redHom P, (map_nsmul redHom 2 P).symm⟩)
  have hqmap_surj : Function.Surjective qmap := fun y ↦ by
    obtain ⟨Q, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨P, rfl⟩ := hred_surj Q
    exact ⟨QuotientAddGroup.mk P, rfl⟩
  have : Finite (μ (W := Wv)).range := Finite.of_injective _ (Subgroup.inclusion_injective hle)
  have hcard_μ_eq : Nat.card (μ (W := Wv)).range =
      Nat.card (Wv.Point ⧸ (nsmulAddMonoidHom (α := Wv.Point) 2).range) := by
    rw [← Subgroup.index_ker (μ (W := Wv)), ker_μ_eq, AddSubgroup.index_toSubgroup,
      AddSubgroup.index_eq_card]
  have : Finite (Wv.Point ⧸ (nsmulAddMonoidHom (α := Wv.Point) 2).range) :=
    Nat.finite_of_card_ne_zero (by rw [← hcard_μ_eq]; exact Nat.card_pos.ne')
  have : Finite Wk.Point := finite_point_of_finite Wk
  have hcard_μ_ge : 2 ^ (Nat.card Wv.f.Factors - 1) ≤ Nat.card (μ (W := Wv)).range :=
    calc 2 ^ (Nat.card Wv.f.Factors - 1)
        = Nat.card {x : Kv // Wv.f.eval x = 0} + 1 :=
            (two_pow_card_factors_sub_one_eq_card_roots_add_one Wv.natDegree_f Wv.squarefree_f).2
      _ = Nat.card {x : k // Wk.f.eval x = 0} + 1 := by
            rw [card_roots_baseChange_eq_residue v W₀]
      _ = Nat.card (nsmulAddMonoidHom (α := Wk.Point) 2).ker := Wk.card_ker_nsmul_two.symm
      _ = Nat.card (Wk.Point ⧸ (nsmulAddMonoidHom (α := Wk.Point) 2).range) :=
            (natCard_quotient_range_eq_ker_add (nsmulAddMonoidHom (α := Wk.Point) 2)).symm
      _ = Nat.card (Wk'.Point ⧸ (nsmulAddMonoidHom (α := Wk'.Point) 2).range) :=
            card_quot_nsmul_congr (by simp only [Wk', Wk, hint_eq])
      _ ≤ Nat.card (Wv.Point ⧸ (nsmulAddMonoidHom (α := Wv.Point) 2).range) :=
            Nat.card_le_card_of_surjective qmap hqmap_surj
      _ = Nat.card (μ (W := Wv)).range := hcard_μ_eq.symm
  exact Subgroup.eq_of_le_of_card_ge hle (hcard_inf_le.trans hcard_μ_ge)

/-- **Good odd prime descent on integral units**: at a finite place `v` with finite residue field
and `2 ∈ 𝒪_vˣ`, any unit `u` of the integral étale algebra `W₀.A` over `𝒪_v` whose image in
`(W₀⁄K_v).M` has trivial norm class lies in `(μ (W := (W₀⁄K_v).toAffine)).range`. -/
theorem mem_range_μ_of_good_odd_of_unit (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)]
    [DecidableEq (v.adicCompletion K)] (h2 : IsUnit (2 : v.adicCompletionIntegers K))
    (W₀ : Affine (v.adicCompletionIntegers K)) [W₀.IsElliptic] [W₀.IsCharNeTwoNF]
    (u : W₀.Aˣ)
    (hnorm : (W₀⁄(v.adicCompletion K)).toAffine.normM
      (W₀.localRes (v.adicCompletion K) (QuotientGroup.mk u)) = 1) :
    W₀.localRes (v.adicCompletion K) (QuotientGroup.mk u) ∈
      (μ (W := (W₀⁄(v.adicCompletion K)).toAffine)).range := by
  let Kv := v.adicCompletion K
  let Ov := v.adicCompletionIntegers K
  let Wv := (W₀⁄Kv).toAffine
  rw [range_μ_eq_selmerGroupA_empty_inf_ker_normM_of_integral v h2 W₀, Subgroup.mem_inf]
  refine ⟨?_, hnorm⟩
  rw [mem_selmerGroupA_iff]
  intro q
  rw [localRes_mk, AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
  intro w _
  let Lq := AdjoinRoot (q : Kv[X])
  let Bq := Wv.ringOfIntegersFactor Ov q
  let πq : W₀.A →+* Lq :=
    (AdjoinRoot.projFactor Wv.f_ne_zero Wv.squarefree_f q).toRingHom.comp (W₀.mapA Kv)
  have hint (x : W₀.A) : _root_.IsIntegral Ov (πq x) := by
    have : Module.Finite Ov W₀.A := W₀.monic_f.finite_adjoinRoot
    obtain ⟨P, hPm, hPe⟩ := Algebra.IsIntegral.isIntegral (R := Ov) x
    refine ⟨P, hPm, ?_⟩
    have h2' := congrArg πq hPe
    rw [map_zero, Polynomial.hom_eval₂] at h2'
    have hring : algebraMap Ov Lq = πq.comp (algebraMap Ov W₀.A) := RingHom.ext fun c ↦ by
      change algebraMap Ov Lq c =
        AdjoinRoot.projFactor Wv.f_ne_zero Wv.squarefree_f q (W₀.mapA Kv (AdjoinRoot.mk W₀.f (C c)))
      rw [W₀.mapA_mk, Polynomial.map_C, AdjoinRoot.projFactor_mk, AdjoinRoot.mk_C,
        ← AdjoinRoot.algebraMap_eq, IsScalarTower.algebraMap_apply Ov Kv Lq]
    exact (congrArg (fun g : Ov →+* Lq ↦ Polynomial.eval₂ g (πq x) P) hring).trans h2'
  have hu_unit : IsUnit (⟨πq (u : W₀.A), hint (u : W₀.A)⟩ : Bq) :=
    IsUnit.of_mul_eq_one ⟨πq ((u⁻¹ : W₀.Aˣ) : W₀.A), hint _⟩ <| Subtype.ext <| by
      change πq (u : W₀.A) * πq ((u⁻¹ : W₀.Aˣ) : W₀.A) = 1
      rw [← map_mul, Units.mul_inv, map_one]
  have hval1 : w.valuationOfNeZero (Units.map
      (AdjoinRoot.projFactor Wv.f_ne_zero Wv.squarefree_f q).toRingHom.toMonoidHom
      (Units.map (W₀.mapA Kv).toMonoidHom u)) = 1 := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq_one_iff]
    change w.valuation Lq (algebraMap Bq Lq ⟨πq (u : W₀.A), hint (u : W₀.A)⟩) = 1
    rw [HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact fun hmem ↦ w.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu_unit)
  rw [hval1, toAdd_one]
  exact dvd_zero 2

variable (W : Affine K) [W.IsElliptic] [W.IsCharNeTwoNF]

/-- Global-to-local semilocal comparison over an arbitrary Dedekind domain `R`: a class in
`W.selmerGroupA R S` restricts at any `v ∉ S` to an unramified class in
`(W⁄K_v).toAffine.selmerGroupA 𝒪_v ∅`. -/
private theorem localRes_mem_selmerGroupA_of_notMem {S : Set (HeightOneSpectrum R)}
    {v : HeightOneSpectrum R} (hv : v ∉ S) {m : W.M} (hm : m ∈ W.selmerGroupA R S) :
    W.localRes (v.adicCompletion K) m ∈
      (W⁄(v.adicCompletion K)).toAffine.selmerGroupA (v.adicCompletionIntegers K) ∅ := by
  let Kv := v.adicCompletion K
  let Ov := v.adicCompletionIntegers K
  let Wv := (W⁄Kv).toAffine
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ m
  simp only [QuotientGroup.mk'_apply] at hm ⊢
  simp only [mem_selmerGroupA_iff, AdjoinRoot.modPowEquivPiFactors_mk,
    mem_selmerGroupFactor_unit_iff] at hm
  rw [localRes_mk]
  simp only [mem_selmerGroupA_iff, AdjoinRoot.modPowEquivPiFactors_mk,
    mem_selmerGroupFactor_unit_iff, HeightOneSpectrum.primesAbove_empty,
    Set.mem_empty_iff_false, not_false_eq_true, forall_const]
  intro q w
  obtain ⟨p, hq⟩ := Polynomial.Factors.exists_dvd_map (algebraMap K Kv) W.f_ne_zero q.prime
    (q.dvd.trans (W.baseChange_f Kv).dvd)
  let φ : AdjoinRoot (p : K[X]) →+* AdjoinRoot (q : Kv[X]) :=
    AdjoinRoot.map (algebraMap K Kv) (p : K[X]) (q : Kv[X]) hq
  have hcomp_R := AdjoinRoot.map_comp_algebraMap v hq
  have hint (x : W.ringOfIntegersFactor R p) :
      _root_.IsIntegral Ov (φ (x : AdjoinRoot (p : K[X]))) := by
    obtain ⟨P, hPm, hPe⟩ := x.property
    refine ⟨P.map (algebraMap R Ov), hPm.map _, ?_⟩
    have h2 := congrArg φ hPe
    rw [map_zero, Polynomial.hom_eval₂] at h2
    rw [Polynomial.eval₂_map]
    exact (congrArg (fun g ↦ Polynomial.eval₂ g (φ (x : AdjoinRoot (p : K[X]))) P)
      hcomp_R).symm.trans h2
  let ψ : W.ringOfIntegersFactor R p →+* Wv.ringOfIntegersFactor Ov q :=
    (φ.comp (algebraMap (W.ringOfIntegersFactor R p) (AdjoinRoot (p : K[X])))).codRestrict
      (integralClosure Ov (AdjoinRoot (q : Kv[X]))).toSubring hint
  have hψ_comp : ψ.comp (algebraMap R (W.ringOfIntegersFactor R p)) =
      (algebraMap Ov (Wv.ringOfIntegersFactor Ov q)).comp (algebraMap R Ov) := by
    ext c; exact RingHom.congr_fun hcomp_R c
  have hcomap : (w.asIdeal.comap ψ).comap (algebraMap R (W.ringOfIntegersFactor R p)) =
      v.asIdeal := by
    rw [Ideal.comap_comap, hψ_comp, ← Ideal.comap_comap]
    have h1 : w.asIdeal.comap (algebraMap Ov (Wv.ringOfIntegersFactor Ov q)) = maximalIdeal Ov :=
      IsLocalRing.eq_maximalIdeal (HeightOneSpectrum.under Ov w).isMaximal
    rw [h1, ← Ideal.under_def, HeightOneSpectrum.under_maximalIdeal_adicCompletionIntegers]
  have hne : w.asIdeal.comap ψ ≠ ⊥ :=
    Ideal.ne_bot_of_comap_ne_bot (algebraMap R (W.ringOfIntegersFactor R p))
      (FaithfulSMul.algebraMap_injective R (W.ringOfIntegersFactor R p))
      (by change Ideal.comap (algebraMap R (W.ringOfIntegersFactor R p)) _ ≠ ⊥
          rw [hcomap]; exact v.ne_bot)
  have hunder : HeightOneSpectrum.under R (HeightOneSpectrum.comapOfNeBot ψ w hne) = v :=
    HeightOneSpectrum.ext (by
      simpa [HeightOneSpectrum.under, HeightOneSpectrum.comapOfNeBot_asIdeal] using hcomap)
  have hdvd := hm p (HeightOneSpectrum.comapOfNeBot ψ w hne) fun hmem ↦
    hv (hunder ▸ (HeightOneSpectrum.mem_primesAbove_iff R _ _ _).mp hmem)
  have hkey := HeightOneSpectrum.dvd_toAdd_valuationOfNeZero_map φ ψ
    (RingHom.ext fun _ ↦ rfl) w hne _ hdvd
  have hunits :
      Units.map (AdjoinRoot.projFactor Wv.f_ne_zero Wv.squarefree_f q).toRingHom.toMonoidHom
          (Units.map (W.mapA Kv).toMonoidHom a) =
        Units.map φ.toMonoidHom
          (Units.map (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p).toRingHom.toMonoidHom
            a) :=
    Units.ext <| by
      obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (a : W.A)
      change AdjoinRoot.projFactor Wv.f_ne_zero Wv.squarefree_f q (W.mapA Kv (a : W.A)) =
        φ (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p (a : W.A))
      rw [← hg, mapA_mk, AdjoinRoot.projFactor_mk, AdjoinRoot.projFactor_mk, AdjoinRoot.map_mk]
  rw [hunits]
  exact hkey

/-- **Exact local `2`-descent at a good odd finite place**: if `v ∉ W.badPrimes R` and the
residue field `R ⧸ v.asIdeal` is finite, then the image of the local descent map `μ` over
`K_v = v.adicCompletion K` equals `A_{K_v}(∅, 2) ⊓ ker(normM)`. -/
theorem range_μ_eq_selmerGroupA_empty_inf_ker_normM (v : HeightOneSpectrum R)
    [Finite (R ⧸ v.asIdeal)] [DecidableEq (v.adicCompletion K)] (hv : v ∉ W.badPrimes R) :
    (μ (W := (W⁄(v.adicCompletion K)).toAffine)).range =
      (W⁄(v.adicCompletion K)).toAffine.selmerGroupA (v.adicCompletionIntegers K) ∅ ⊓
        (W⁄(v.adicCompletion K)).toAffine.normM.ker := by
  let Kv := v.adicCompletion K
  let Ov := v.adicCompletionIntegers K
  have hval (z : K) : Valued.v (algebraMap K Kv z) = v.valuation K z :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v z
  have h2O : IsUnit (2 : Ov) :=
    (Valuation.valuationSubring.integers
      (Valued.v : Valuation Kv (WithZero (Multiplicative ℤ)))).isUnit_iff_valuation_eq_one.mpr <| by
      change Valued.v (2 : Kv) = 1
      rw [← map_ofNat (algebraMap K Kv) 2, hval]
      exact W.valuation_two_eq_one_of_notMem_badPrimes R hv
  let lift (z : K) (hz : v.valuation K z ≤ 1) : Ov :=
    ⟨algebraMap K Kv z, by change Valued.v (algebraMap K Kv z) ≤ 1; rwa [hval]⟩
  let W₀ : Affine Ov :=
    ⟨0, lift W.a₂ (W.valuation_a₂_le_one_of_notMem_badPrimes R hv),
     0, lift W.a₄ (W.valuation_a₄_le_one_of_notMem_badPrimes R hv),
     lift W.a₆ (W.valuation_a₆_le_one_of_notMem_badPrimes R hv)⟩
  have hbase : (W₀⁄Kv) = (W⁄Kv) := by
    ext
    · simp [W₀, WeierstrassCurve.baseChange, a₁_of_isCharNeTwoNF]
    · rfl
    · simp [W₀, WeierstrassCurve.baseChange, a₃_of_isCharNeTwoNF]
    · rfl
    · rfl
  have hW₀_ell : W₀.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    refine (Valuation.valuationSubring.integers
      (Valued.v : Valuation Kv (WithZero (Multiplicative ℤ)))).isUnit_iff_valuation_eq_one.mpr ?_
    change Valued.v (algebraMap Ov Kv W₀.Δ) = 1
    rw [← WeierstrassCurve.map_Δ]
    have hΔ_eq : (W₀.map (algebraMap Ov Kv)).Δ = (W.map (algebraMap K Kv)).Δ :=
      congrArg WeierstrassCurve.Δ hbase
    rw [hΔ_eq, WeierstrassCurve.map_Δ, hval]
    exact W.valuation_Δ_eq_one_of_notMem_badPrimes R hv
  have hW₀_nf : W₀.IsCharNeTwoNF := ⟨rfl, rfl⟩
  have haux : ∀ (W₁ W₂ : Affine Kv) [W₁.IsElliptic] [W₁.IsCharNeTwoNF]
      [W₂.IsElliptic] [W₂.IsCharNeTwoNF], W₁ = W₂ →
      (μ (W := W₁)).range = W₁.selmerGroupA Ov ∅ ⊓ W₁.normM.ker →
      (μ (W := W₂)).range = W₂.selmerGroupA Ov ∅ ⊓ W₂.normM.ker := by
    rintro W₁ W₂ _ _ _ _ rfl h; exact h
  exact haux (W₀⁄Kv).toAffine (W⁄Kv).toAffine (congrArg WeierstrassCurve.toAffine hbase)
    (range_μ_eq_selmerGroupA_empty_inf_ker_normM_of_integral v h2O W₀)

/-- **Good odd prime local condition from `A(S, 2) ⊓ ker normM`**: over any Dedekind domain `R`
with fraction field `K`, if a square class `m ∈ W.M` has trivial norm class (`W.normM m = 1`)
and lies in `W.selmerGroupA R S`, then at every finite place `v ∉ S` with `v ∉ W.badPrimes R`
and finite residue field `R ⧸ v.asIdeal`, `m` satisfies the local `2`-descent condition
`m ∈ W.localCondition (v.adicCompletion K)`. -/
theorem mem_localCondition_of_selmerGroupA_of_notMem_badPrimes {S : Set (HeightOneSpectrum R)}
    {v : HeightOneSpectrum R} [Finite (R ⧸ v.asIdeal)] (hvS : v ∉ S)
    (hvBad : v ∉ W.badPrimes R) {m : W.M} (hmA : m ∈ W.selmerGroupA R S)
    (hnorm : W.normM m = 1) :
    m ∈ W.localCondition (v.adicCompletion K) := by
  classical
  rw [mem_localCondition_iff, W.range_μ_eq_selmerGroupA_empty_inf_ker_normM v hvBad]
  exact ⟨W.localRes_mem_selmerGroupA_of_notMem hvS hmA,
    W.localRes_mem_ker_normM (L := v.adicCompletion K) hnorm⟩

end GoodOddPrime

/-! ### Concrete witness over `ZMod 3` -/

section ConcreteWitness

open TauCeti.CurveX3SubX

/-- Concrete witness over `ZMod 3`: for `W : y² = x³ - x`, `W.f = X³ - X` has three distinct
roots `0, 1, 2 ∈ ZMod 3`, so `range_μ_eq_ker_normM_of_finite` yields
`|im μ| = |ker normM| = 4`. -/
theorem card_range_μ_curveX3SubX_zmod_three :
    let W := (curve (ZMod 3)).toAffine
    have : NeZero (2 : ZMod 3) := ⟨by decide⟩
    have : W.IsCharNeTwoNF := ⟨curve_a₁ _, curve_a₃ _⟩
    (μ (W := W)).range = W.normM.ker ∧ Nat.card (μ (W := W)).range = 4 := by
  let W := (curve (ZMod 3)).toAffine
  have : NeZero (2 : ZMod 3) := ⟨by decide⟩
  have : W.IsCharNeTwoNF := ⟨curve_a₁ _, curve_a₃ _⟩
  refine ⟨W.range_μ_eq_ker_normM_of_finite, ?_⟩
  rw [W.card_range_μ_of_finite, W.card_ker_nsmul_two]
  have hroots : ∀ x : ZMod 3, W.f.eval x = 0 := fun x ↦ by
    rw [W.eval_f x]
    change x ^ 3 + (curve (ZMod 3)).a₂ * x ^ 2 + (curve (ZMod 3)).a₄ * x + (curve (ZMod 3)).a₆ = 0
    rw [curve_a₂, curve_a₄, curve_a₆]
    fin_cases x <;> decide
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hroots), Nat.card_zmod]

end ConcreteWitness

end WeierstrassCurve.Affine

/-! ### Part 3: `2`-descent exact sequence cardinality and Sha parity -/

namespace WeierstrassCurve

open IsDedekindDomain Module NumberField TauCeti TauCeti.ContCohomology
open TauCeti.GlobalNumberFields
open scoped NumberField

section SelmerShaCardinality

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K)
  [W.IsElliptic] [W.toAffine.IsCharNeTwoNF]

/-- **Exact `2`-descent cardinality formula** over a number field `K`:
`#(im μ) * #Sha(W/K)[2] = #Sel₂(W/K)`. -/
theorem card_range_μ_mul_card_sha_two_eq_card_selmerGroup₂ :
    Nat.card (Affine.μ (W := W.toAffine)).range * Nat.card (AddSubgroup.torsionBy W.sha 2) =
      Nat.card (W.toAffine.selmerGroup₂ (𝓞 K)
        (fun v : NumberField.InfinitePlace K ↦ v.Completion)) := by
  revert ‹DecidableEq K›
  intro d
  obtain rfl : d = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have h2 : IsUnit ((2 : ℕ) : K) := by norm_num
  obtain ⟨τ⟩ : Nonempty (∀ v : Place K,
      SeparableClosure K →ₐ[K] SeparableClosure v.Completion) := ⟨fun _ ↦ IsSepClosed.lift⟩
  obtain ⟨τV⟩ : Nonempty (∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)) :=
    ⟨fun _ ↦ IsSepClosed.lift⟩
  obtain ⟨τL⟩ : Nonempty (∀ v : NumberField.InfinitePlace K,
      SeparableClosure K →ₐ[K] SeparableClosure v.Completion) :=
    ⟨fun _ ↦ IsSepClosed.lift⟩
  have hsel_eq : W.selmerGroup τ 2 = W.selmerGroup τV 2 ⊓ W.selmerGroup τL 2 := by
    ext c
    rw [AddSubgroup.mem_inf,
      W.mem_selmerGroup_two_iff_forall_cohomologicalMap_mem_localCondition _ τ h2,
      W.mem_selmerGroup_two_iff_forall_cohomologicalMap_mem_localCondition _ τV h2,
      W.mem_selmerGroup_two_iff_forall_cohomologicalMap_mem_localCondition _ τL h2]
    refine ⟨fun h ↦ ⟨fun v ↦ h (.inl v), fun w ↦ h (.inr w)⟩, fun ⟨hV, hL⟩ u ↦ ?_⟩
    rcases u with v | w
    · exact hV v
    · exact hL w
  have hcard_sel : Nat.card (W.selmerGroup τ 2) =
      Nat.card (W.toAffine.selmerGroup₂ (𝓞 K)
        (fun v : NumberField.InfinitePlace K ↦ v.Completion)) := by
    rw [hsel_eq]
    let e1 : ↥(W.selmerGroup τV 2 ⊓ W.selmerGroup τL 2) ≃
        ↥(W.selmerGroup τV 2 ⊓ W.selmerGroup τL 2).toSubgroup :=
      { toFun := fun x ↦ ⟨Multiplicative.ofAdd x.val, x.property⟩
        invFun := fun x ↦ ⟨Multiplicative.toAdd x.val, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Nat.card_congr <| e1.trans
      (W.selmerGroupTwoMulEquivSelmerGroup₂ h2 (𝓞 K)
        (fun v : NumberField.InfinitePlace K ↦ v.Completion) τV τL).toEquiv
  have : Finite (W.selmerGroup τ 2) := W.finite_selmerGroup_place 2 τ
  let kMap := W.kummerSelmerMap τ h2
  let sMap := W.selmerShaMap τ 2
  have hker_sMap : sMap.ker = kMap.range := by
    ext c; exact W.exact_kummerSelmerMap_selmerShaMap τ h2 c
  have hrange_sMap : sMap.range = ⊤ :=
    AddMonoidHom.range_eq_top.mpr (W.selmerShaMap_surjective τ h2)
  have hmul : Nat.card sMap.ker * Nat.card sMap.range = Nat.card (W.selmerGroup τ 2) :=
    AddSubgroup.card_ker_mul_card_range sMap
  have hcard_ker : Nat.card sMap.ker = Nat.card (Affine.μ (W := W.toAffine)).range := by
    rw [hker_sMap]
    have hinj := W.kummerSelmerMap_injective τ h2
    have hcard_range_k : Nat.card kMap.range =
        Nat.card (W.toAffine.Point ⧸ (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range) :=
      Nat.card_congr (AddEquiv.ofBijective kMap.rangeRestrict
        ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), kMap.rangeRestrict_surjective⟩).toEquiv.symm
    rw [hcard_range_k, ← Subgroup.index_ker (Affine.μ (W := W.toAffine)), Affine.ker_μ_eq,
      AddSubgroup.index_toSubgroup, AddSubgroup.index_eq_card]
  have hcard_sha : Nat.card sMap.range = Nat.card (AddSubgroup.torsionBy W.sha 2) := by
    rw [hrange_sMap, AddSubgroup.card_top, W.sha_eq_shafarevichTateGroup τ]
    rfl
  rw [← hcard_ker, ← hcard_sha, hmul, hcard_sel]

/-- **Exact `2`-descent cardinality in terms of rank, `2`-torsion, and `Sha[2]`**:
`2 ^ rank W(K) * #W(K)[2] * #Sha(W/K)[2] = #Sel₂(W/K)`. -/
theorem two_pow_finrank_mul_card_two_torsion_mul_card_sha_two_eq_card_selmerGroup₂ :
    2 ^ finrank ℤ W.toAffine.Point *
        Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker *
        Nat.card (AddSubgroup.torsionBy W.sha 2) =
      Nat.card (W.toAffine.selmerGroup₂ (𝓞 K)
        (fun v : NumberField.InfinitePlace K ↦ v.Completion)) := by
  revert ‹DecidableEq K›
  intro d
  obtain rfl : d = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have : AddGroup.FG W.toAffine.Point := Affine.fg_point_of_numberField (W := W.toAffine)
  rw [← W.toAffine.card_range_μ]
  exact W.card_range_μ_mul_card_sha_two_eq_card_selmerGroup₂

/-- **Rank-`0` criterion from the `2`-Selmer group**: if `#Sel₂(W/K) = #W(K)[2]`, then
`rank W(K) = 0`. -/
theorem finrank_eq_zero_of_card_selmerGroup₂_eq_two_torsion
    (hcard : Nat.card (W.toAffine.selmerGroup₂ (𝓞 K)
        (fun v : NumberField.InfinitePlace K ↦ v.Completion)) =
      Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker) :
    finrank ℤ W.toAffine.Point = 0 := by
  revert hcard
  revert ‹DecidableEq K›
  intro d hcard
  obtain rfl : d = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have hle := W.toAffine.pow_rank_le_card_selmerGroup₂
    (fun v : NumberField.InfinitePlace K ↦ v.Completion)
  rw [hcard] at hle
  have : Finite (W.toAffine.selmerGroup₂ (𝓞 K)
      (fun v : NumberField.InfinitePlace K ↦ v.Completion)) :=
    W.toAffine.finite_selmerGroup₂ _
  have htors_pos : 0 < Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker := by
    rw [← hcard]; exact Nat.card_pos
  have hpow_le : 2 ^ finrank ℤ W.toAffine.Point ≤ 1 := by nlinarith
  by_contra hne
  have : 2 ≤ 2 ^ finrank ℤ W.toAffine.Point :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hne))
  omega

/-- **Rank-`1` criterion from the `2`-Selmer group and squareness of `#Sha[2]`**: if
`#Sel₂(W/K) = 4`, `#W(K)[2] = 2`, and `#Sha(W/K)[2]` is a square, then `rank W(K) = 1`,
`#Sha(W/K)[2] = 1`, and `im μ = Sel₂(W/K)`. -/
theorem finrank_eq_one_and_range_μ_eq_selmerGroup₂_of_card_eq_four
    (hsel : Nat.card (W.toAffine.selmerGroup₂ (𝓞 K)
        (fun v : NumberField.InfinitePlace K ↦ v.Completion)) = 4)
    (htors : Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker = 2)
    (hsq : IsSquare (Nat.card (AddSubgroup.torsionBy W.sha 2))) :
    finrank ℤ W.toAffine.Point = 1 ∧
      Nat.card (AddSubgroup.torsionBy W.sha 2) = 1 ∧
      (Affine.μ (W := W.toAffine)).range =
        W.toAffine.selmerGroup₂ (𝓞 K)
          (fun v : NumberField.InfinitePlace K ↦ v.Completion) := by
  revert htors
  revert ‹DecidableEq K›
  intro d htors
  obtain rfl : d = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have heq := W.two_pow_finrank_mul_card_two_torsion_mul_card_sha_two_eq_card_selmerGroup₂
  rw [hsel, htors] at heq
  obtain ⟨m, hm⟩ := hsq
  have hm_eq : 2 ^ finrank ℤ W.toAffine.Point * (m * m) = 2 := by
    have : 2 ^ finrank ℤ W.toAffine.Point * (m * m) * 2 = 4 := by linarith [hm ▸ heq]
    omega
  have hm_le : m ≤ 1 := by
    by_contra h
    have h2m : 2 ≤ m := by omega
    have h4 : 4 ≤ m * m := Nat.mul_le_mul h2m h2m
    have hpow_pos : 1 ≤ 2 ^ finrank ℤ W.toAffine.Point := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  have hm_pos : m ≠ 0 := fun h0 ↦ by rw [h0, mul_zero, mul_zero] at hm_eq; omega
  have hm1 : m = 1 := by omega
  have hsha1 : Nat.card (AddSubgroup.torsionBy W.sha 2) = 1 := by rw [hm, hm1, mul_one]
  have hpow2 : 2 ^ finrank ℤ W.toAffine.Point = 2 := by simpa [hm1] using hm_eq
  have hrank : finrank ℤ W.toAffine.Point = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : finrank ℤ W.toAffine.Point = 0 := by omega
      rw [h0] at hpow2; norm_num at hpow2
    · have : 4 ≤ 2 ^ finrank ℤ W.toAffine.Point :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hgt)
      omega
  have : AddGroup.FG W.toAffine.Point := Affine.fg_point_of_numberField (W := W.toAffine)
  have : Finite (W.toAffine.selmerGroup₂ (𝓞 K)
      (fun v : NumberField.InfinitePlace K ↦ v.Completion)) :=
    W.toAffine.finite_selmerGroup₂ _
  have hrange_card : Nat.card (Affine.μ (W := W.toAffine)).range = 4 := by
    rw [W.toAffine.card_range_μ, hrank, htors]; norm_num
  exact ⟨hrank, hsha1, Subgroup.eq_of_le_of_card_ge
    (W.toAffine.range_μ_le_selmerGroup₂ (𝓞 K) _) (by rw [hrange_card, hsel])⟩

end SelmerShaCardinality

end WeierstrassCurve
