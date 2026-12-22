module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface
public import PaperLib.FieldTheory.IsRealClosed.Ultraproduct
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Nullstellensatz

import PaperLib.FieldTheory.IsAlgClosed.Ultraproduct.Basic
import PaperLib.FieldTheory.Separable.Regular
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed

/-!
# Ultraproduct Polynomial Lifting and Birational Hypersurface Models

This module provides the two algebraic-geometric pillars underlying the uniform finite-field
bounded-degree affine algebraic set dichotomy
(`PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineDichotomy`):

1. **Ultraproduct multivariate polynomials (`MvPolynomial.UltraMvPoly`)**: perfection of
   ultraproducts of finite fields (`perfectField_of_finite`), coordinatewise filter-product
   homomorphisms (`mapRingHom`), bounded-degree monomial lifting and assembly
   (`exists_lift_mvPoly`, `ofMvPoly`, `embedPoly`), and transfer of geometric irreducibility along
   ultraproducts (`eventually_isAbsolutelyIrreducible_of_lift`).
2. **Prime vanishing ideals and birational hypersurface models**: extraction of an infinite-locus
   minimal prime with equal vanishing ideal (`exists_prime_vanishingIdeal_infinite`), integral
   closure of $K$ in $\mathrm{Frac}(K[X]/\mathfrak{p})$
   (`isIntegrallyClosedIn_fractionRing_of_eq_vanishingIdeal`), cleared rational substitution
   (`rationalSubst`), and existence of a monic absolutely irreducible hypersurface model with a
   Bézout-certified birational parameterization over any perfect field
   (`exists_birational_hypersurface_model`).

## Main declarations

* `MvPolynomial.boundedMonomials`, `MvPolynomial.mem_boundedMonomials_of_sum_le`: finite set of
  bounded-degree monomial exponents.
* `MvPolynomial.UltraMvPoly.perfectField_of_finite`: ultraproducts of finite fields are perfect.
* `MvPolynomial.UltraMvPoly.mapRingHom`, `MvPolynomial.UltraMvPoly.ofMvPoly`,
  `MvPolynomial.UltraMvPoly.embedPoly`, `MvPolynomial.UltraMvPoly.exists_lift_mvPoly`,
  `MvPolynomial.UltraMvPoly.eventually_isAbsolutelyIrreducible_of_lift`: ultraproduct polynomial
  lifting and geometric-irreducibility transfer.
* `MvPolynomial.rationalSubst`, `MvPolynomial.aeval_rationalSubst`,
  `MvPolynomial.eval_rationalSubst`, `MvPolynomial.embedPoly_rationalSubst`: cleared rational
  substitution of multivariate polynomials.
* `MvPolynomial.exists_prime_vanishingIdeal_infinite`,
  `MvPolynomial.isIntegrallyClosedIn_fractionRing_of_eq_vanishingIdeal`,
  `MvPolynomial.exists_birational_hypersurface_model`: prime vanishing-ideal decomposition and
  birational hypersurface parameterization.
-/

@[expose] public section

open Filter
open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin

universe u

namespace MvPolynomial

/-! ### 1. Ultraproducts of finite fields, perfection, and polynomial lifting -/

section UltraproductInfra

/-- Finite set of exponent vectors in `Fin m →₀ ℕ` with coordinatewise bound `≤ d`, containing all
monomials of total degree at most `d`. -/
noncomputable def boundedMonomials (m d : ℕ) : Finset (Fin m →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (d + 1)).image Finsupp.equivFunOnFinite.symm

/-- Every exponent vector of total degree at most `d` belongs to `boundedMonomials m d`. -/
theorem mem_boundedMonomials_of_sum_le {m d : ℕ} {e : Fin m →₀ ℕ}
    (hle : (e.sum fun _ n ↦ n) ≤ d) : e ∈ boundedMonomials m d := by
  rw [boundedMonomials, Finset.mem_image]
  refine ⟨fun i ↦ e i, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_, by ext i; simp⟩
  have hi : e i ≤ e.sum (fun _ n ↦ n) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

namespace UltraMvPoly

variable {u : Ultrafilter ℕ} {F : ℕ → Type*}

/-- Finite products commute with coercion into a filter product of commutative rings. -/
theorem coe_prod [∀ k, CommRing (F k)] {ι : Type*} (s : Finset ι)
    (f : ι → (k : ℕ) → F k) :
    ((∏ i ∈ s, f i : (k : ℕ) → F k) : (u : Filter ℕ).Product F) =
      ∏ i ∈ s, (f i : (u : Filter ℕ).Product F) :=
  map_prod (Filter.Product.coeRingHom (u : Filter ℕ) F) f s

/-- An ultraproduct of finite fields is a perfect field. -/
theorem perfectField_of_finite [∀ k, Field (F k)] [∀ k, Finite (F k)] :
    PerfectField ((u : Filter ℕ).Product F) := by
  let K := (u : Filter ℕ).Product F
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · set p := ringChar K
    have : CharP K p := ringChar.charP K
    have : ExpChar K p := .prime hp
    have hp_ev : ∀ᶠ k in (u : Filter ℕ), CharP (F k) p := by
      have hp0 : ((p : ℕ) : K) = 0 := CharP.cast_eq_zero K p
      rw [Filter.Product.natCast_eq_zero_iff] at hp0
      exact hp0.mono fun k hk ↦ (CharP.charP_iff_prime_eq_zero hp).mpr hk
    have : PerfectRing K p := PerfectRing.ofSurjective K p fun x ↦
      Filter.Product.inductionOn x fun f ↦ by
        classical
        let g : (k : ℕ) → F k := fun k ↦
          if hk : ∃ y : F k, y ^ p = f k then hk.choose else 0
        refine ⟨(g : K), Filter.Product.coe_eq.mpr ?_⟩
        filter_upwards [hp_ev] with k hck
        have : ExpChar (F k) p := .prime hp
        obtain ⟨y, hy⟩ :=
          (PerfectRing.ofFiniteOfIsReduced (p := p) (F k)).bijective_frobenius.2 (f k)
        have hex : ∃ z : F k, z ^ p = f k := ⟨y, hy⟩
        change g k ^ p = f k; simp only [g, dite_eq_left hex]; exact hex.choose_spec
    exact PerfectRing.toPerfectField K p
  · have : CharP K 0 := h0 ▸ ringChar.charP K
    have : CharZero K := CharP.charP_to_charZero K
    exact PerfectField.ofCharZero

/-- Coordinatewise ring homomorphism between filter products induced by a family of ring homs. -/
def mapRingHom {G : ℕ → Type*} [∀ k, CommRing (F k)] [∀ k, CommRing (G k)]
    (φ : ∀ k, F k →+* G k) : (u : Filter ℕ).Product F →+* (u : Filter ℕ).Product G where
  toFun := @Quotient.map' _ _ ((u : Filter ℕ).productSetoid F) ((u : Filter ℕ).productSetoid G)
    (fun f k ↦ φ k (f k)) fun _ _ hf ↦ hf.mono fun k hk ↦ congrArg (φ k) hk
  map_one' := Filter.Product.coe_eq.mpr (Eventually.of_forall fun k ↦ map_one (φ k))
  map_mul' x y := Filter.Product.inductionOn₂ x y fun f g ↦
    Filter.Product.coe_eq.mpr (Eventually.of_forall fun k ↦ map_mul (φ k) (f k) (g k))
  map_zero' := Filter.Product.coe_eq.mpr (Eventually.of_forall fun k ↦ map_zero (φ k))
  map_add' x y := Filter.Product.inductionOn₂ x y fun f g ↦
    Filter.Product.coe_eq.mpr (Eventually.of_forall fun k ↦ map_add (φ k) (f k) (g k))

@[simp]
theorem mapRingHom_coe {G : ℕ → Type*} [∀ k, CommRing (F k)] [∀ k, CommRing (G k)]
    (φ : ∀ k, F k →+* G k) (f : (k : ℕ) → F k) :
    mapRingHom (u := u) φ (f : (u : Filter ℕ).Product F) =
      ((fun k ↦ φ k (f k) : (k : ℕ) → G k) : (u : Filter ℕ).Product G) := rfl

/-- Lift `p ∈ ((u : Filter ℕ).Product F)[X_σ]` to `p_k ∈ (F k)[X_σ]` supported in `p.support`. -/
theorem exists_lift_mvPoly {σ : Type*} [∀ k, CommRing (F k)]
    (p : MvPolynomial σ ((u : Filter ℕ).Product F)) :
    ∃ pk : (k : ℕ) → MvPolynomial σ (F k),
      (∀ m, p.coeff m = ((fun k ↦ (pk k).coeff m : (k : ℕ) → F k) : (u : Filter ℕ).Product F)) ∧
      (∀ k, (pk k).support ⊆ p.support) ∧
      (∀ k, (pk k).totalDegree ≤ p.totalDegree) := by
  classical
  choose c hc using fun m : σ →₀ ℕ ↦
    (Filter.Product.inductionOn (p.coeff m) fun c ↦ ⟨c, rfl⟩ :
      ∃ c : (k : ℕ) → F k, p.coeff m = (c : (u : Filter ℕ).Product F))
  let pk : (k : ℕ) → MvPolynomial σ (F k) := fun k ↦ ∑ m ∈ p.support, monomial m (c m k)
  have hsupp : ∀ k, (pk k).support ⊆ p.support := fun k m hm ↦ by
    by_contra hnot; exact mem_support_iff.mp hm (by simp [pk, coeff_monomial, hnot])
  refine ⟨pk, fun m ↦ ?_, hsupp, fun k ↦ Finset.sup_le fun m hm ↦ le_totalDegree (hsupp k hm)⟩
  by_cases hm : m ∈ p.support
  · rw [hc m]; congr 1; ext k; simp [pk, coeff_monomial, hm]
  · rw [notMem_support_iff.mp hm, ← Filter.Product.coe_zero]
    congr 1; ext k; simp [pk, coeff_monomial, hm]

/-- Construct the ultraproduct polynomial from a uniformly bounded-degree family of polynomials. -/
noncomputable def ofMvPoly {m : ℕ} (d : ℕ) [∀ k, CommRing (F k)]
    (pk : (k : ℕ) → MvPolynomial (Fin m) (F k)) : MvPolynomial (Fin m) ((u : Filter ℕ).Product F) :=
  ∑ e ∈ boundedMonomials m d,
    monomial e (((fun k ↦ (pk k).coeff e : (k : ℕ) → F k) : (u : Filter ℕ).Product F))

/-- Coefficient formula for `ofMvPoly` when every coordinate polynomial has total degree `≤ d`. -/
theorem coeff_ofMvPoly {m d : ℕ} [∀ k, CommRing (F k)]
    (pk : (k : ℕ) → MvPolynomial (Fin m) (F k)) (hdeg : ∀ k, (pk k).totalDegree ≤ d)
    (e : Fin m →₀ ℕ) :
    (ofMvPoly (u := u) d pk).coeff e =
      (((fun k ↦ (pk k).coeff e : (k : ℕ) → F k) : (u : Filter ℕ).Product F)) := by
  classical
  simp only [ofMvPoly, coeff_sum, coeff_monomial]
  by_cases he : e ∈ boundedMonomials m d
  · simp [he]
  · have hgt : d < e.sum (fun _ n ↦ n) :=
      not_le.mp fun hle ↦ he (mem_boundedMonomials_of_sum_le hle)
    rw [Finset.sum_ite_eq, ite_eq_right he, ← Filter.Product.coe_zero]
    congr 1; ext k; exact (coeff_eq_zero_of_totalDegree_lt ((hdeg k).trans_lt hgt)).symm

/-- Canonical ring homomorphism `K[X_σ] →+* ∏_u (F_k[X_σ])`. -/
noncomputable def embedPoly {σ : Type*} [∀ k, CommRing (F k)] :
    MvPolynomial σ ((u : Filter ℕ).Product F) →+*
      (u : Filter ℕ).Product (fun k ↦ MvPolynomial σ (F k)) :=
  eval₂Hom (mapRingHom (fun k ↦ (C : F k →+* MvPolynomial σ (F k))))
    (fun i ↦ (((fun k ↦ (X i : MvPolynomial σ (F k))) :
      (k : ℕ) → MvPolynomial σ (F k)) :
      (u : Filter ℕ).Product (fun k ↦ MvPolynomial σ (F k))))

@[simp]
theorem embedPoly_C {σ : Type*} [∀ k, CommRing (F k)] (c : (k : ℕ) → F k) :
    embedPoly (u := u) (C (c : (u : Filter ℕ).Product F) :
        MvPolynomial σ ((u : Filter ℕ).Product F)) =
      (((fun k ↦ (C (c k) : MvPolynomial σ (F k))) :
        (k : ℕ) → MvPolynomial σ (F k)) :
        (u : Filter ℕ).Product (fun k ↦ MvPolynomial σ (F k))) :=
  eval₂_C _ _ _

@[simp]
theorem embedPoly_X {σ : Type*} [∀ k, CommRing (F k)] (i : σ) :
    embedPoly (u := u) (X i : MvPolynomial σ ((u : Filter ℕ).Product F)) =
      (((fun k ↦ (X i : MvPolynomial σ (F k))) :
        (k : ℕ) → MvPolynomial σ (F k)) :
        (u : Filter ℕ).Product (fun k ↦ MvPolynomial σ (F k))) :=
  eval₂_X _ _ i

theorem embedPoly_monomial {σ : Type*} [∀ k, CommRing (F k)] (e : σ →₀ ℕ)
    (c : (k : ℕ) → F k) :
    embedPoly (u := u)
        (monomial e (c : (u : Filter ℕ).Product F) : MvPolynomial σ ((u : Filter ℕ).Product F)) =
      (((fun k ↦ (monomial e (c k) : MvPolynomial σ (F k))) :
        (k : ℕ) → MvPolynomial σ (F k)) :
        (u : Filter ℕ).Product (fun k ↦ MvPolynomial σ (F k))) := by
  classical
  rw [monomial_eq, map_mul, embedPoly_C, Finsupp.prod, map_prod]
  have hpow : (∏ x ∈ e.support,
      embedPoly (u := u) ((X x : MvPolynomial σ ((u : Filter ℕ).Product F)) ^ e x)) =
      (((fun k ↦ ∏ x ∈ e.support, (X x : MvPolynomial σ (F k)) ^ e x) :
        (k : ℕ) → MvPolynomial σ (F k)) :
        (u : Filter ℕ).Product (fun k ↦ MvPolynomial σ (F k))) := by
    have h1 := (coe_prod (u := u) (F := fun k ↦ MvPolynomial σ (F k)) e.support
      (fun x k ↦ (X x : MvPolynomial σ (F k)) ^ e x)).symm
    have h2 : (∏ x ∈ e.support,
        embedPoly (u := u) ((X x : MvPolynomial σ ((u : Filter ℕ).Product F)) ^ e x)) =
        ∏ x ∈ e.support, (((fun k ↦ (X x : MvPolynomial σ (F k)) ^ e x) :
          (k : ℕ) → MvPolynomial σ (F k)) :
          (u : Filter ℕ).Product (fun k ↦ MvPolynomial σ (F k))) :=
      Finset.prod_congr rfl fun x _ ↦ by rw [map_pow, embedPoly_X]; rfl
    rw [h2, h1]; congr 1; ext k; simp [Finset.prod_apply]
  rw [hpow, ← Filter.Product.coe_mul]
  refine Filter.Product.coe_eq.mpr (Eventually.of_forall fun k ↦ ?_)
  change C (c k) * (∏ x ∈ e.support, (X x : MvPolynomial σ (F k)) ^ e x) = monomial e (c k)
  rw [monomial_eq, Finsupp.prod]

/-- `embedPoly` sends a polynomial `p` to the filter-product class of any support-bounded lift
`pk`. -/
theorem embedPoly_eq_coe_of_lift {σ : Type*} [∀ k, CommRing (F k)]
    {p : MvPolynomial σ ((u : Filter ℕ).Product F)} {pk : (k : ℕ) → MvPolynomial σ (F k)}
    (hcoeff : ∀ m, p.coeff m =
      (((fun k ↦ (pk k).coeff m : (k : ℕ) → F k) : (u : Filter ℕ).Product F)))
    (hsupp : ∀ k, (pk k).support ⊆ p.support) :
    embedPoly (u := u) p = (pk : (u : Filter ℕ).Product (fun k ↦ MvPolynomial σ (F k))) := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  have hterms : ∀ m ∈ p.support, embedPoly (u := u) (monomial m (p.coeff m)) =
      (((fun k ↦ monomial m ((pk k).coeff m)) : (k : ℕ) → MvPolynomial σ (F k)) :
        (u : Filter ℕ).Product (fun k ↦ MvPolynomial σ (F k))) :=
    fun m _ ↦ by rw [hcoeff m, embedPoly_monomial]
  rw [Finset.sum_congr rfl hterms, ← Filter.Product.coe_sum]
  refine Filter.Product.coe_eq.mpr (Eventually.of_forall fun k ↦ ?_)
  simp only [Finset.sum_apply]
  have hsum : ∑ m ∈ (pk k).support, monomial m ((pk k).coeff m) =
      ∑ m ∈ p.support, monomial m ((pk k).coeff m) :=
    Finset.sum_subset (hsupp k) fun m _ hnot ↦ by rw [notMem_support_iff.mp hnot, map_zero]
  rw [← hsum, ← (pk k).as_sum]

/-- `embedPoly` commutes with variable renaming. -/
theorem embedPoly_rename {σ τ : Type*} [∀ k, CommRing (F k)] (f : σ → τ)
    (p : MvPolynomial σ ((u : Filter ℕ).Product F)) :
    embedPoly (u := u) (rename f p) =
      mapRingHom (fun _ ↦ (rename f).toRingHom) (embedPoly (u := u) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => refine Filter.Product.inductionOn c fun ck ↦ by simp [embedPoly_C, mapRingHom_coe]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, embedPoly_X, mapRingHom_coe]

private lemma not_isUnit_ofMvPoly_of_eventually_pos_deg {s D : ℕ} [∀ k, Field (F k)]
    (Ak : (k : ℕ) → MvPolynomial (Fin s) (F k))
    (hAdeg_le : ∀ k, (Ak k).totalDegree ≤ D)
    (hApos_ev : ∀ᶠ k in (u : Filter ℕ), 1 ≤ (Ak k).totalDegree) :
    ¬ IsUnit (ofMvPoly (u := u) D Ak) := by
  classical
  intro hu
  have hA_eqC : ofMvPoly (u := u) D Ak = C ((ofMvPoly (u := u) D Ak).coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.mp (isUnit_iff_totalDegree_of_isReduced.mp hu).2
  set S : Finset (Fin s →₀ ℕ) := (boundedMonomials s D).erase 0
  have hzero_ev : ∀ e ∈ S, ∀ᶠ k in (u : Filter ℕ), (Ak k).coeff e = 0 := fun e he ↦ by
    have h0 : ((fun k ↦ (Ak k).coeff e : (k : ℕ) → F k) : (u : Filter ℕ).Product F) = 0 := by
      rw [← coeff_ofMvPoly Ak hAdeg_le e, hA_eqC, coeff_C,
        ite_eq_right (Finset.mem_erase.mp he).1]
    exact Filter.Product.coe_eq.mp (h0.trans Filter.Product.coe_zero.symm)
  obtain ⟨k, hApos, hk0⟩ := (hApos_ev.and ((Finset.eventually_all S).mpr hzero_ev)).exists
  have hne : (Ak k).support.Nonempty :=
    support_nonempty.mpr fun h0' ↦ by rw [h0', totalDegree_zero] at hApos; omega
  obtain ⟨e, he, hedeg⟩ := Finset.exists_mem_eq_sup (Ak k).support hne (fun m ↦ m.sum fun _ n ↦ n)
  have he_ne0 : e ≠ 0 := fun h0' ↦ by
    have : (Ak k).totalDegree = e.sum (fun _ n ↦ n) := hedeg; simp [h0'] at this; omega
  exact mem_support_iff.mp he (hk0 e (Finset.mem_erase.mpr
    ⟨he_ne0, mem_boundedMonomials_of_sum_le ((le_totalDegree he).trans (hAdeg_le k))⟩))

/-- If `H ∈ ((u : Filter ℕ).Product F)[X_σ]` is absolutely irreducible and `H_k` lifts `H` with
support in `H.support`, then `H_k` is absolutely irreducible `u`-eventually. -/
theorem eventually_isAbsolutelyIrreducible_of_lift {s : ℕ} [∀ k, Field (F k)]
    {H : MvPolynomial (Fin s) ((u : Filter ℕ).Product F)} (hH : H.IsAbsolutelyIrreducible)
    (Hk : (k : ℕ) → MvPolynomial (Fin s) (F k))
    (hcoeff : ∀ m, H.coeff m =
      (((fun k ↦ (Hk k).coeff m : (k : ℕ) → F k) : (u : Filter ℕ).Product F)))
    (hsupp : ∀ k, (Hk k).support ⊆ H.support) :
    ∀ᶠ k in (u : Filter ℕ), (Hk k).IsAbsolutelyIrreducible := by
  by_contra hnot; rw [← Ultrafilter.eventually_not] at hnot
  have hdeg_ev : ∀ᶠ k in (u : Filter ℕ), Hk k ≠ 0 ∧ (Hk k).totalDegree = H.totalDegree := by
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup H.support
      (support_nonempty.mpr hH.ne_zero) (fun e ↦ e.sum fun _ n ↦ n)
    have hne : ∀ᶠ k in (u : Filter ℕ), (Hk k).coeff m ≠ 0 :=
      (u.eventually_not (p := fun k ↦ (Hk k).coeff m = 0)).mpr fun h0 ↦
        mem_support_iff.mp hm ((hcoeff m).trans (Filter.Product.coe_eq.mpr h0))
    filter_upwards [hne] with k hk
    refine ⟨fun h0 ↦ hk (by rw [h0]; simp),
      le_antisymm (Finset.sup_le fun e he ↦ le_totalDegree (hsupp k he)) ?_⟩
    have : H.totalDegree = m.sum (fun _ n ↦ n) := hmax
    rw [this]; exact le_totalDegree (mem_support_iff.mpr hk)
  let G : ℕ → Type _ := fun k ↦ AlgebraicClosure (F k)
  let Ω := (u : Filter ℕ).Product G
  let ι : (u : Filter ℕ).Product F →+* Ω := mapRingHom (fun k ↦ algebraMap (F k) (G k))
  let _ : Algebra ((u : Filter ℕ).Product F) Ω := ι.toAlgebra
  have hHΩ : Irreducible (H.map (algebraMap ((u : Filter ℕ).Product F) Ω)) :=
    (isAbsolutelyIrreducible_iff_of_isAlgClosed Ω).mp hH
  have hHdeg_pos : 0 < H.totalDegree := hH.totalDegree_pos
  let FacPred (k : ℕ) (A B : MvPolynomial (Fin s) (G k)) : Prop :=
    (Hk k).map (algebraMap (F k) (G k)) = A * B ∧ 1 ≤ A.totalDegree ∧ 1 ≤ B.totalDegree ∧
      A.totalDegree ≤ H.totalDegree ∧ B.totalDegree ≤ H.totalDegree
  have hfac : ∀ᶠ k in (u : Filter ℕ), ∃ A B, FacPred k A B := by
    filter_upwards [hnot, hdeg_ev] with k hnotk ⟨hne, hdk⟩
    rw [isAbsolutelyIrreducible_iff, irreducible_iff] at hnotk; push Not at hnotk
    have hnotunit : ¬ IsUnit ((Hk k).map (algebraMap (F k) (G k))) := fun hu ↦ by
      have h0 := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
      rw [totalDegree_map_algebraMap, hdk] at h0; omega
    obtain ⟨A, B, hAB, hAu, hBu⟩ := hnotk hnotunit
    have hmap_ne : (Hk k).map (algebraMap (F k) (G k)) ≠ 0 := fun h0 ↦
      hne (map_injective _ (algebraMap (F k) (G k)).injective (by simpa using h0))
    have hA0 : A ≠ 0 := left_ne_zero_of_mul (hAB ▸ hmap_ne)
    have hB0 : B ≠ 0 := right_ne_zero_of_mul (hAB ▸ hmap_ne)
    have hpos : ∀ {Q : MvPolynomial (Fin s) (G k)}, Q ≠ 0 → ¬ IsUnit Q → 1 ≤ Q.totalDegree :=
      fun {Q} hQ0 hQu ↦ Nat.pos_of_ne_zero fun h0 ↦ by
        have hQC : Q = C (Q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp h0
        have hc0 : Q.coeff 0 ≠ 0 := fun hc ↦ hQ0 (by rw [hQC, hc, map_zero])
        exact hQu (hQC ▸ hc0.isUnit.map C)
    have hsum : A.totalDegree + B.totalDegree = H.totalDegree := by
      rw [← totalDegree_mul_of_isDomain hA0 hB0, ← hAB, totalDegree_map_algebraMap, hdk]
    exact ⟨A, B, hAB, hpos hA0 hAu, hpos hB0 hBu, by omega, by omega⟩
  have hfac_all : ∀ k, ∃ A B : MvPolynomial (Fin s) (G k),
      A.totalDegree ≤ H.totalDegree ∧ B.totalDegree ≤ H.totalDegree ∧
      ((∃ A' B', FacPred k A' B') → (Hk k).map (algebraMap (F k) (G k)) = A * B ∧
        1 ≤ A.totalDegree ∧ 1 ≤ B.totalDegree) := fun k ↦ by
    classical
    by_cases hk : ∃ A' B', FacPred k A' B'
    · obtain ⟨A, B, hAB, hA1, hB1, hAle, hBle⟩ := hk
      exact ⟨A, B, hAle, hBle, fun _ ↦ ⟨hAB, hA1, hB1⟩⟩
    · exact ⟨1, 1, by simp, by simp, fun h ↦ absurd h hk⟩
  choose Ak Bk hAdeg_le hBdeg_le hAB_spec using hfac_all
  let A : MvPolynomial (Fin s) Ω := ofMvPoly (u := u) H.totalDegree Ak
  let B : MvPolynomial (Fin s) Ω := ofMvPoly (u := u) H.totalDegree Bk
  have hAB_eq : H.map (algebraMap ((u : Filter ℕ).Product F) Ω) = A * B := by
    ext e; rw [coeff_map, hcoeff e, coeff_mul]
    change ι ((fun k ↦ (Hk k).coeff e : (k : ℕ) → F k)) = _; rw [mapRingHom_coe]
    have hrhs : ∑ x ∈ Finset.antidiagonal e, A.coeff x.1 * B.coeff x.2 =
        (((fun k ↦ ((Ak k) * (Bk k)).coeff e : (k : ℕ) → G k) : Ω)) := by
      have hsum : ∑ x ∈ Finset.antidiagonal e, A.coeff x.1 * B.coeff x.2 =
          ∑ x ∈ Finset.antidiagonal e,
            (((fun k ↦ (Ak k).coeff x.1 * (Bk k).coeff x.2 : (k : ℕ) → G k) : Ω)) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [coeff_ofMvPoly Ak hAdeg_le x.1, coeff_ofMvPoly Bk hBdeg_le x.2,
            ← Filter.Product.coe_mul]; rfl
      rw [hsum, ← Filter.Product.coe_sum]; congr 1; ext k; simp [coeff_mul, Finset.sum_apply]
    rw [hrhs, Filter.Product.coe_eq]
    exact hfac.mono fun k hk ↦ by rw [← coeff_map, (hAB_spec k hk).1]
  have hAnu := not_isUnit_ofMvPoly_of_eventually_pos_deg Ak hAdeg_le
    (hfac.mono fun k hk ↦ (hAB_spec k hk).2.1)
  have hBnu := not_isUnit_ofMvPoly_of_eventually_pos_deg Bk hBdeg_le
    (hfac.mono fun k hk ↦ (hAB_spec k hk).2.2)
  exact (hHΩ.isUnit_or_isUnit hAB_eq).elim hAnu hBnu

end UltraMvPoly

end UltraproductInfra

/-! ### 2. Prime vanishing ideals and birational hypersurface models -/

section BirationalHypersurface

/-- Minimal prime `𝔭` of `vanishingIdeal K Z` with `Z ∩ zeroLocus K 𝔭` infinite and equal
vanishing ideal. -/
theorem exists_prime_vanishingIdeal_infinite {K : Type*} [Field K] {m : ℕ}
    {Z : Set (Fin m → K)} (hZ : Z.Infinite) :
    ∃ (𝔭 : Ideal (MvPolynomial (Fin m) K)),
      𝔭.IsPrime ∧ vanishingIdeal K Z ≤ 𝔭 ∧
      (Z ∩ zeroLocus K 𝔭).Infinite ∧
      vanishingIdeal K (Z ∩ zeroLocus K 𝔭) = 𝔭 := by
  classical
  set J : Ideal (MvPolynomial (Fin m) K) := vanishingIdeal K Z
  have hfin : J.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ J
  have hcov : Z ⊆ ⋃ 𝔭 ∈ J.minimalPrimes, (Z ∩ zeroLocus K 𝔭) := fun x hx ↦ by
    have hle : J ≤ vanishingIdeal K {x} :=
      vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hx)
    obtain ⟨𝔭, h𝔭, h𝔭le⟩ := Ideal.exists_minimalPrimes_le hle
    exact Set.mem_biUnion h𝔭 ⟨hx, mem_zeroLocus_iff.mpr fun f hf ↦
      (mem_vanishingIdeal_singleton_iff x f).mp (h𝔭le hf)⟩
  have hex : ∃ 𝔭 ∈ J.minimalPrimes, (Z ∩ zeroLocus K 𝔭).Infinite := by
    by_contra! hall; exact hZ ((hfin.biUnion fun 𝔭 h𝔭 ↦ hall 𝔭 h𝔭).subset hcov)
  obtain ⟨𝔭, h𝔭, hinf⟩ := hex
  have h𝔭prime : 𝔭.IsPrime := h𝔭.1.1
  have hJle : J ≤ 𝔭 := h𝔭.1.2
  have hle_van : 𝔭 ≤ vanishingIdeal K (Z ∩ zeroLocus K 𝔭) := fun f hf ↦
    mem_vanishingIdeal_iff.mpr fun x hx ↦ (mem_zeroLocus_iff.mp hx.2) f hf
  refine ⟨𝔭, h𝔭prime, hJle, hinf, le_antisymm ?_ hle_van⟩
  intro f hf
  set S : Finset (Ideal (MvPolynomial (Fin m) K)) := hfin.toFinset.erase 𝔭
  have hchoose : ∀ 𝔮 ∈ S, ∃ g : MvPolynomial (Fin m) K, g ∈ 𝔮 ∧ g ∉ 𝔭 := fun 𝔮 h𝔮 ↦ by
    have h𝔮_ne : 𝔮 ≠ 𝔭 := (Finset.mem_erase.mp h𝔮).1
    have h𝔮_min : 𝔮 ∈ J.minimalPrimes := hfin.mem_toFinset.mp (Finset.mem_erase.mp h𝔮).2
    by_contra! hle
    have hsub : 𝔮 ≤ 𝔭 := fun g hg ↦ hle g hg
    exact h𝔮_ne (le_antisymm hsub (h𝔭.2 h𝔮_min.1 hsub))
  choose g hg using hchoose
  have hprod_mem : f * ∏ 𝔮 ∈ S.attach, g 𝔮.val 𝔮.property ∈ J := by
    rw [mem_vanishingIdeal_iff]; intro x hx
    obtain ⟨𝔮, h𝔮, hx𝔮⟩ := Set.mem_iUnion₂.mp (hcov hx)
    rw [map_mul]
    by_cases hEq : 𝔮 = 𝔭
    · subst hEq; rw [(mem_vanishingIdeal_iff.mp hf) x hx𝔮, zero_mul]
    · have h𝔮S : 𝔮 ∈ S := Finset.mem_erase.mpr ⟨hEq, hfin.mem_toFinset.mpr h𝔮⟩
      have hx_zero : x ∈ zeroLocus K 𝔮 := hx𝔮.2
      rw [map_prod, Finset.prod_eq_zero (Finset.mem_attach S ⟨𝔮, h𝔮S⟩)
        ((mem_zeroLocus_iff.mp hx_zero) (g 𝔮 h𝔮S) (hg 𝔮 h𝔮S).1), mul_zero]
  have hprod_not_p : (∏ 𝔮 ∈ S.attach, g 𝔮.val 𝔮.property) ∉ 𝔭 := fun hmem ↦ by
    obtain ⟨⟨𝔮, h𝔮S⟩, -, hmem_g⟩ := h𝔭prime.prod_mem_iff.mp hmem
    exact (hg 𝔮 h𝔮S).2 hmem_g
  exact (h𝔭prime.mem_or_mem (hJle hprod_mem)).resolve_right hprod_not_p

/-- If `𝔭 = vanishingIdeal K S` is prime for `S ⊆ K^m`, then `K` is integrally closed in
`FractionRing (MvPolynomial (Fin m) K ⧸ 𝔭)`. -/
theorem isIntegrallyClosedIn_fractionRing_of_eq_vanishingIdeal {K : Type u} [Field K] {m : ℕ}
    {S : Set (Fin m → K)} {𝔭 : Ideal (MvPolynomial (Fin m) K)} [𝔭.IsPrime]
    (h𝔭 : vanishingIdeal K S = 𝔭) :
    IsIntegrallyClosedIn K (FractionRing (MvPolynomial (Fin m) K ⧸ 𝔭)) := by
  let A := MvPolynomial (Fin m) K ⧸ 𝔭
  let L := FractionRing A
  refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap K L).injective, fun {z} hz ↦ ?_⟩
  let q := minpoly K z
  have hq_irr : Irreducible q := minpoly.irreducible hz
  have hq_monic : q.Monic := minpoly.monic hz
  have hq_eval : Polynomial.aeval z q = 0 := minpoly.aeval K z
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hzb⟩ := IsLocalization.surj (nonZeroDivisors A) z
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g, hg_eq⟩ := Ideal.Quotient.mk_surjective b
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hg_not_p : g ∉ 𝔭 := fun hg ↦
    hb0 (by rw [← hg_eq]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hg)
  have hS_ex : ∃ x ∈ S, aeval x g ≠ 0 := by
    by_contra! hall; exact hg_not_p (h𝔭 ▸ mem_vanishingIdeal_iff.mpr hall)
  obtain ⟨x, hxS, hxg_ne⟩ := hS_ex
  set d := q.natDegree
  let poly : MvPolynomial (Fin m) K :=
    ∑ i ∈ Finset.range (d + 1), C (q.coeff i) * f ^ i * g ^ (d - i)
  have hhom : ∀ {E : Type u} [Field E] [Algebra K E] (φ : MvPolynomial (Fin m) K →ₐ[K] E)
      (hφg : φ g ≠ 0), φ poly = (φ g) ^ d * Polynomial.aeval (φ f / φ g) q := by
    intro E _ _ φ hφg
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    simp only [poly, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (φ g) ^ d = (φ g) ^ (d - i) * (φ g) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi_le]
    have hC : φ (C (q.coeff i)) = algebraMap K E (q.coeff i) := AlgHom.commutes φ (q.coeff i)
    have hgi_ne : (φ g) ^ i ≠ 0 := pow_ne_zero i hφg
    rw [hC, div_pow, Algebra.smul_def, hpow]; field_simp [hgi_ne]
  have hpoly_mem : poly ∈ 𝔭 := by
    let φL : MvPolynomial (Fin m) K →ₐ[K] L :=
      (IsScalarTower.toAlgHom K A L).comp (Ideal.Quotient.mkₐ K 𝔭)
    have hbg_ne : φL g ≠ 0 := by
      change algebraMap A L (Ideal.Quotient.mk 𝔭 g) ≠ 0; rw [hg_eq]
      exact (map_ne_zero_iff (algebraMap A L) (IsFractionRing.injective A L)).mpr hb0
    have hzb' : z * φL g = φL f := by
      change z * algebraMap A L (Ideal.Quotient.mk 𝔭 g) = algebraMap A L (Ideal.Quotient.mk 𝔭 f)
      simpa [hg_eq] using hzb
    have hφL0 : φL poly = 0 := by
      rw [hhom φL hbg_ne, (eq_div_of_mul_eq hbg_ne hzb').symm, hq_eval, mul_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective A L (hφL0.trans (map_zero _).symm))
  have hpoly_x : aeval x poly = 0 := (mem_vanishingIdeal_iff.mp (h𝔭.symm ▸ hpoly_mem)) x hxS
  set c : K := aeval x f / aeval x g
  have hqc : q.eval c = 0 := by
    have hmul : (aeval x g) ^ d * Polynomial.aeval c q = 0 :=
      (hhom (aeval x) hxg_ne).symm.trans hpoly_x
    have hq0 : Polynomial.aeval c q = 0 := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero d hxg_ne)
    simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using hq0
  obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.mpr hqc
  have hu_unit : IsUnit u :=
    (hq_irr.isUnit_or_isUnit hu).resolve_left (Polynomial.irreducible_X_sub_C c).not_isUnit
  have huC : u = Polynomial.C (u.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hu_unit)
  have hlc : u.coeff 0 = 1 := by
    have h := hq_monic.leadingCoeff
    rw [hu, huC, Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C c).leadingCoeff,
      one_mul, Polynomial.leadingCoeff_C] at h; exact h
  have hu_eq : q = Polynomial.X - Polynomial.C c := by rw [hu, huC, hlc, map_one, mul_one]
  exact ⟨c, (sub_eq_zero.mp (by simpa [hu_eq] using hq_eval)).symm⟩

/-- Clear denominators of `f ∈ R[X_0, ..., X_{m-1}]` at `(a / b)` to degree `f.totalDegree`. -/
noncomputable def rationalSubst {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {m : ℕ} (f : MvPolynomial (Fin m) R) (a : Fin m → S) (b : S) : S :=
  ∑ e ∈ f.support,
    algebraMap R S (f.coeff e) * b ^ (f.totalDegree - e.sum fun _ n ↦ n) *
      ∏ i : Fin m, a i ^ e i

/-- Evaluation identity for `rationalSubst` under `MvPolynomial.aeval`. -/
theorem aeval_rationalSubst {K L : Type*} [Field K] [Field L] [Algebra K L] {σ : Type*}
    {m : ℕ} (f : MvPolynomial (Fin m) K) (a : Fin m → MvPolynomial σ K) (b : MvPolynomial σ K)
    (v : σ → L) (hb : aeval v b ≠ 0) :
    aeval v (rationalSubst f a b) =
      (aeval v b) ^ f.totalDegree * aeval (fun i ↦ aeval v (a i) / aeval v b) f := by
  rw [rationalSubst, map_sum,
    show aeval (fun i ↦ aeval v (a i) / aeval v b) f =
      ∑ e ∈ f.support, algebraMap K L (f.coeff e) *
        ∏ i : Fin m, (aeval v (a i) / aeval v b) ^ e i by rw [aeval_def, eval₂_eq']]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hle : e.sum (fun _ n ↦ n) ≤ f.totalDegree := le_totalDegree he
  simp only [map_mul, map_pow, map_prod, algebraMap_eq, aeval_C]
  have hdiv : (∏ i : Fin m, (aeval v (a i) / aeval v b) ^ e i) =
      (∏ i : Fin m, aeval v (a i) ^ e i) / (aeval v b) ^ (e.sum fun _ n ↦ n) := by
    simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  have hpow : (aeval v b) ^ f.totalDegree =
      (aeval v b) ^ (f.totalDegree - e.sum fun _ n ↦ n) * (aeval v b) ^ (e.sum fun _ n ↦ n) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hbe : (aeval v b) ^ (e.sum fun _ n ↦ n) ≠ 0 := pow_ne_zero _ hb
  rw [hdiv, hpow]; field_simp [hbe]

/-- Evaluation identity for `rationalSubst` under `MvPolynomial.eval`. -/
theorem eval_rationalSubst {R : Type*} [Field R] {σ : Type*} {m : ℕ}
    (f : MvPolynomial (Fin m) R) (a : Fin m → MvPolynomial σ R) (b : MvPolynomial σ R)
    (v : σ → R) (hb : eval v b ≠ 0) :
    eval v (rationalSubst f a b) =
      (eval v b) ^ f.totalDegree * eval (fun i ↦ eval v (a i) / eval v b) f := by
  simpa using aeval_rationalSubst (K := R) (L := R) f a b v (by simpa using hb)

/-- `UltraMvPoly.embedPoly` commutes with `rationalSubst` whenever supports stabilize
`u`-eventually. -/
theorem embedPoly_rationalSubst {u : Ultrafilter ℕ} {F : ℕ → Type*} [∀ k, CommRing (F k)]
    {m : ℕ} {σ : Type*}
    {f : MvPolynomial (Fin m) ((u : Filter ℕ).Product F)}
    {fk : (k : ℕ) → MvPolynomial (Fin m) (F k)}
    (hf_c : ∀ e, f.coeff e =
      (((fun k ↦ (fk k).coeff e : (k : ℕ) → F k) : (u : Filter ℕ).Product F)))
    (hf_s : ∀ᶠ k in (u : Filter ℕ), (fk k).support = f.support)
    {a : Fin m → MvPolynomial σ ((u : Filter ℕ).Product F)}
    {ak : Fin m → (k : ℕ) → MvPolynomial σ (F k)}
    (ha : ∀ i, UltraMvPoly.embedPoly (u := u) (a i) =
      (ak i : (u : Filter ℕ).Product (fun k ↦ MvPolynomial σ (F k))))
    {b : MvPolynomial σ ((u : Filter ℕ).Product F)}
    {bk : (k : ℕ) → MvPolynomial σ (F k)}
    (hb : UltraMvPoly.embedPoly (u := u) b =
      (bk : (u : Filter ℕ).Product (fun k ↦ MvPolynomial σ (F k)))) :
    UltraMvPoly.embedPoly (u := u) (rationalSubst f a b) =
      (((fun k ↦ rationalSubst (fk k) (fun i ↦ ak i k) (bk k)) :
        (k : ℕ) → MvPolynomial σ (F k)) :
        (u : Filter ℕ).Product (fun k ↦ MvPolynomial σ (F k))) := by
  classical
  rw [rationalSubst, map_sum]
  have hterm : ∀ e ∈ f.support,
      UltraMvPoly.embedPoly (u := u)
        (algebraMap ((u : Filter ℕ).Product F)
          (MvPolynomial σ ((u : Filter ℕ).Product F)) (f.coeff e) *
          b ^ (f.totalDegree - e.sum fun _ n ↦ n) * ∏ i : Fin m, a i ^ e i) =
      (((fun k ↦
        algebraMap (F k) (MvPolynomial σ (F k)) ((fk k).coeff e) *
          (bk k) ^ (f.totalDegree - e.sum fun _ n ↦ n) * ∏ i : Fin m, (ak i k) ^ e i) :
        (k : ℕ) → MvPolynomial σ (F k)) :
        (u : Filter ℕ).Product (fun k ↦ MvPolynomial σ (F k))) := by
    intro e _
    simp only [algebraMap_eq, hf_c e, map_mul, map_pow, map_prod, UltraMvPoly.embedPoly_C, hb, ha]
    have hprod : (∏ i : Fin m,
        (ak i : (u : Filter ℕ).Product (fun k ↦ MvPolynomial σ (F k))) ^ e i) =
        (((fun k ↦ ∏ i : Fin m, (ak i k) ^ e i) : (k : ℕ) → MvPolynomial σ (F k)) :
          (u : Filter ℕ).Product (fun k ↦ MvPolynomial σ (F k))) := by
      have h1 := (UltraMvPoly.coe_prod (u := u) (F := fun k ↦ MvPolynomial σ (F k)) Finset.univ
        (fun i k ↦ (ak i k) ^ e i)).symm
      have h2 : (∏ i : Fin m,
          (ak i : (u : Filter ℕ).Product (fun k ↦ MvPolynomial σ (F k))) ^ e i) =
          ∏ i : Fin m, (((fun k ↦ (ak i k) ^ e i) : (k : ℕ) → MvPolynomial σ (F k)) :
            (u : Filter ℕ).Product (fun k ↦ MvPolynomial σ (F k))) :=
        Finset.prod_congr rfl fun _ _ ↦ rfl
      rw [h2, h1]; congr 1; ext k; simp [Finset.prod_apply]
    rw [hprod, ← Filter.Product.coe_pow, ← Filter.Product.coe_mul, ← Filter.Product.coe_mul]
    rfl
  rw [Finset.sum_congr rfl hterm, ← Filter.Product.coe_sum, Filter.Product.coe_eq]
  filter_upwards [hf_s] with k hsk
  have hdk : (fk k).totalDegree = f.totalDegree := by simp [totalDegree, hsk]
  simp only [Finset.sum_apply, rationalSubst, hsk, hdk]

private lemma isAbsolutelyIrreducible_of_quotient_injective_regular {K L : Type*} [Field K]
    [Field L] [Algebra K L] [Algebra.IsRegularExtension K L] {σ : Type*}
    {H : MvPolynomial σ K} (hH0 : H ≠ 0)
    (φ : MvPolynomial σ K ⧸ Ideal.span {H} →ₐ[K] L) (hφ : Function.Injective φ) :
    H.IsAbsolutelyIrreducible := by
  classical
  let Kbar := AlgebraicClosure K
  have : IsDomain (L ⊗[K] Kbar) := Algebra.IsRegularExtension.isDomain_tensorProduct Kbar
  let ψ : (MvPolynomial σ K ⧸ Ideal.span {H}) ⊗[K] Kbar →ₐ[K] L ⊗[K] Kbar :=
    Algebra.TensorProduct.map φ (AlgHom.id K Kbar)
  have hdomT : IsDomain ((MvPolynomial σ K ⧸ Ideal.span {H}) ⊗[K] Kbar) :=
    Function.Injective.isDomain ψ.toRingHom
      (Module.Flat.rTensor_preserves_injective_linearMap φ.toLinearMap hφ)
  let e1 :=
    Algebra.TensorProduct.quotientTensorEquiv (R := K) K Kbar (MvPolynomial σ K) (Ideal.span {H})
  let e2 : MvPolynomial σ K ⊗[K] Kbar ≃ₐ[K] MvPolynomial σ Kbar :=
    (Algebra.TensorProduct.comm K (MvPolynomial σ K) Kbar).trans
      ((MvPolynomial.algebraTensorAlgEquiv K Kbar).restrictScalars K)
  have hmap : Ideal.span {H.map (algebraMap K Kbar)} =
      ((Ideal.span {H}).map (algebraMap (MvPolynomial σ K) (MvPolynomial σ K ⊗[K] Kbar))).map
        (e2.toRingEquiv : MvPolynomial σ K ⊗[K] Kbar →+* MvPolynomial σ Kbar) := by
    rw [Ideal.map_map, Ideal.map_span, Set.image_singleton]
    congr 1; ext d; simp [e2, MvPolynomial.algebraTensorAlgEquiv_tmul]
  let eqv := e1.toRingEquiv.trans (Ideal.quotientEquiv _ _ e2.toRingEquiv hmap)
  have hdomQ : IsDomain (MvPolynomial σ Kbar ⧸ Ideal.span {H.map (algebraMap K Kbar)}) :=
    eqv.symm.toMulEquiv.isDomain ((MvPolynomial σ K ⧸ Ideal.span {H}) ⊗[K] Kbar)
  have hHK : H.map (algebraMap K Kbar) ≠ 0 := fun h0 ↦
    hH0 (map_injective _ (algebraMap K Kbar).injective (by simpa using h0))
  rw [isAbsolutelyIrreducible_iff]
  exact ((Ideal.span_singleton_prime hHK).mp ((Ideal.Quotient.isDomain_iff_prime _).mp hdomQ))
    |>.irreducible

/-- Clear denominators in a univariate polynomial over the fraction field of an integral domain. -/
private lemma exists_clear_poly_denom {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] (f : Polynomial F) :
    ∃ (g : Polynomial R) (r0 : R), r0 ≠ 0 ∧
      Polynomial.C (algebraMap R F r0) * f = g.map (algebraMap R F) := by
  classical
  let m0 := IsLocalization.commonDenom (nonZeroDivisors R) f.support f.coeff
  let g : Polynomial R :=
    ∑ j ∈ f.support.attach,
      Polynomial.monomial j.val (IsLocalization.integerMultiple (nonZeroDivisors R)
        f.support f.coeff j)
  refine ⟨g, m0.val, nonZeroDivisors.ne_zero m0.property, ?_⟩
  ext j; rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  by_cases hj : j ∈ f.support
  · have hg_j : g.coeff j =
        IsLocalization.integerMultiple (nonZeroDivisors R) f.support f.coeff ⟨j, hj⟩ := by
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro k _ hne; exact ite_eq_right fun h ↦ hne (Subtype.ext h.symm)
      · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
    rw [hg_j, IsLocalization.map_integerMultiple]
    exact (Algebra.smul_def m0.val (f.coeff j)).symm
  · have hg0 : g.coeff j = 0 := by
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h : j = k.val ↦ hj (h.symm ▸ k.property)
    rw [Polynomial.notMem_support_iff.mp hj, hg0, mul_zero, map_zero]

/-- Bézout relation in `K[T_0, ..., T_{s-1}, Y]` clearing denominators into `0 ≠ R ∈ K[T]`. -/
private lemma exists_bezout_option_base {K : Type*} [Field K] {s : ℕ}
    {H Dtilde : MvPolynomial (Option (Fin s)) K}
    (hH_monic : (optionEquivLeft K (Fin s) H).Monic)
    (hH_irr : Irreducible (optionEquivLeft K (Fin s) H))
    (hnot_dvd : ¬ H ∣ Dtilde) :
    ∃ (R : MvPolynomial (Fin s) K) (U V : MvPolynomial (Option (Fin s)) K),
      R ≠ 0 ∧ U * H + V * Dtilde = rename Option.some R := by
  let FK := FractionRing (MvPolynomial (Fin s) K)
  let H_poly := optionEquivLeft K (Fin s) H
  let H_FK : Polynomial FK := H_poly.map (algebraMap (MvPolynomial (Fin s) K) FK)
  let D_FK : Polynomial FK :=
    (optionEquivLeft K (Fin s) Dtilde).map (algebraMap (MvPolynomial (Fin s) K) FK)
  have hprim : H_poly.IsPrimitive := hH_monic.isPrimitive
  have hH_FK_irr : Irreducible H_FK :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).mp hH_irr
  have hcop : IsCoprime H_FK D_FK := hH_FK_irr.coprime_iff_not_dvd.mpr fun hdvd ↦ hnot_dvd <| by
    obtain ⟨q, hq⟩ :=
      (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map FK hprim).mpr hdvd
    refine ⟨(optionEquivLeft K (Fin s)).symm q, (optionEquivLeft K (Fin s)).injective ?_⟩
    rw [map_mul, (optionEquivLeft K (Fin s)).apply_symm_apply, hq]
  obtain ⟨uFK, vFK, huvFK⟩ := hcop
  obtain ⟨uP, rU, hrU_ne, huP⟩ :=
    exists_clear_poly_denom (R := MvPolynomial (Fin s) K) (F := FK) uFK
  obtain ⟨vP, rV, hrV_ne, hvP⟩ :=
    exists_clear_poly_denom (R := MvPolynomial (Fin s) K) (F := FK) vFK
  let R : MvPolynomial (Fin s) K := rU * rV
  let U : MvPolynomial (Option (Fin s)) K :=
    (optionEquivLeft K (Fin s)).symm (Polynomial.C rV * uP)
  let V : MvPolynomial (Option (Fin s)) K :=
    (optionEquivLeft K (Fin s)).symm (Polynomial.C rU * vP)
  refine ⟨R, U, V, mul_ne_zero hrU_ne hrV_ne, (optionEquivLeft K (Fin s)).injective ?_⟩
  have hrenC : optionEquivLeft K (Fin s) (rename Option.some R) = Polynomial.C R := by
    induction R using MvPolynomial.induction_on with
    | C c => simp [optionEquivLeft_C]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p l hp => simp [map_mul, hp, optionEquivLeft_X_some]
  rw [map_add, map_mul, map_mul, hrenC,
    (optionEquivLeft K (Fin s)).apply_symm_apply, (optionEquivLeft K (Fin s)).apply_symm_apply]
  apply Polynomial.map_injective (algebraMap (MvPolynomial (Fin s) K) FK)
    (IsFractionRing.injective _ _)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
  change Polynomial.C (algebraMap _ FK rV) * uP.map (algebraMap _ FK) * H_FK +
      Polynomial.C (algebraMap _ FK rU) * vP.map (algebraMap _ FK) * D_FK =
      Polynomial.C (algebraMap _ FK (rU * rV))
  rw [← huP, ← hvP, map_mul, Polynomial.C_mul]
  calc Polynomial.C (algebraMap _ FK rV) * (Polynomial.C (algebraMap _ FK rU) * uFK) * H_FK +
        Polynomial.C (algebraMap _ FK rU) * (Polynomial.C (algebraMap _ FK rV) * vFK) * D_FK
    _ = Polynomial.C (algebraMap _ FK rU) * Polynomial.C (algebraMap _ FK rV) *
        (uFK * H_FK + vFK * D_FK) := by ring
    _ = Polynomial.C (algebraMap _ FK rU) * Polynomial.C (algebraMap _ FK rV) := by
        rw [huvFK, mul_one]

private lemma aeval_quotient_X {K : Type*} [Field K] {m : ℕ}
    (𝔭 : Ideal (MvPolynomial (Fin m) K)) (f : MvPolynomial (Fin m) K) :
    aeval (fun i ↦ algebraMap (MvPolynomial (Fin m) K ⧸ 𝔭)
      (FractionRing (MvPolynomial (Fin m) K ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 (X i))) f =
      algebraMap (MvPolynomial (Fin m) K ⧸ 𝔭)
        (FractionRing (MvPolynomial (Fin m) K ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, show C c = algebraMap K _ c from rfl, Ideal.Quotient.mk_algebraMap,
      ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin m) K ⧸ 𝔭) _]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- Construct the monic minimal polynomial `H` and rational forward map `(a / b)` from `V(H)` to
`V(𝔭)` inside `L = Frac(K[X]/𝔭)`. -/
private lemma exists_hypersurface_forward_map {K : Type*} [Field K] [PerfectField K]
    {m : ℕ} {𝔭 : Ideal (MvPolynomial (Fin m) K)} [𝔭.IsPrime]
    (hic : IsIntegrallyClosedIn K (FractionRing (MvPolynomial (Fin m) K ⧸ 𝔭)))
    (hinf : (zeroLocus K 𝔭).Infinite) :
    ∃ (s : ℕ) (_ : 1 ≤ s) (tf : Fin s → FractionRing (MvPolynomial (Fin m) K ⧸ 𝔭))
      (y : FractionRing (MvPolynomial (Fin m) K ⧸ 𝔭))
      (H : MvPolynomial (Option (Fin s)) K)
      (a : Fin m → MvPolynomial (Option (Fin s)) K)
      (b : MvPolynomial (Fin s) K),
      H.IsAbsolutelyIrreducible ∧
      (optionEquivLeft K (Fin s) H).Monic ∧
      Irreducible (optionEquivLeft K (Fin s) H) ∧
      1 ≤ (optionEquivLeft K (Fin s) H).natDegree ∧
      b ≠ 0 ∧
      aeval (Option.elim' y tf) (rename Option.some b) ≠ 0 ∧
      (∀ f : MvPolynomial (Option (Fin s)) K, aeval (Option.elim' y tf) f = 0 ↔ H ∣ f) ∧
      (∀ i : Fin m, aeval (Option.elim' y tf) (a i) /
        aeval (Option.elim' y tf) (rename Option.some b) =
        algebraMap (MvPolynomial (Fin m) K ⧸ 𝔭) _ (Ideal.Quotient.mk 𝔭 (X i))) := by
  classical
  let A := MvPolynomial (Fin m) K ⧸ 𝔭
  let L := FractionRing A
  have : Algebra.EssFiniteType K A := inferInstance
  have : Algebra.EssFiniteType A L :=
    Algebra.EssFiniteType.of_isLocalization (S := L) (nonZeroDivisors A)
  have : Algebra.EssFiniteType K L := Algebra.EssFiniteType.comp K A L
  have : Algebra.IsRegularExtension K L :=
    (Algebra.isRegularExtension_iff_isIntegrallyClosedIn_of_perfectField K L).mpr hic
  obtain ⟨t, ht_tb, ht_sep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField K L
  set s := t.card
  let xL : Fin m → L := fun i ↦ algebraMap A L (Ideal.Quotient.mk 𝔭 (X i))
  have hs : 1 ≤ s := by
    by_contra h0
    have ht0 : t = ∅ := Finset.card_eq_zero.mp (by omega)
    have hE_eq : IntermediateField.adjoin K (Set.range ((↑) : t → L)) = ⊥ := by
      simp [show Set.range ((↑) : t → L) = ∅ by simp [ht0]]
    have halg_bot : Algebra.IsAlgebraic (⊥ : IntermediateField K L) L := by
      have h1 := ht_tb.isAlgebraic_field; rwa [hE_eq] at h1
    choose c hc using fun i ↦ Algebra.IsRegularExtension.mem_range_algebraMap_of_isAlgebraic
      (k := K) (F := L) (by
        have halg_x : IsAlgebraic K (xL i) := by
          obtain ⟨p, hp0, hpx⟩ := halg_bot.isAlgebraic (xL i)
          let e := IntermediateField.botEquiv K L
          refine ⟨p.map e.toRingHom, fun hm ↦
            hp0 (Polynomial.map_injective e.toRingHom e.injective (by simpa using hm)), ?_⟩
          have hcomp : (algebraMap K L).comp e.toRingHom =
              algebraMap (⊥ : IntermediateField K L) L := by
            ext ⟨z, hz⟩; obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hz
            change algebraMap K L (e (algebraMap K (⊥ : IntermediateField K L) c)) =
              algebraMap K L c
            rw [AlgEquiv.commutes e c]; rfl
          rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]; exact hpx
        exact halg_x)
    have hsub : zeroLocus K 𝔭 ⊆ {c} := fun y hy ↦ by
      rw [Set.mem_singleton_iff]; ext i
      have hmem : X i - C (c i) ∈ 𝔭 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]; apply IsFractionRing.injective A L
        rw [← aeval_quotient_X 𝔭, map_sub, aeval_X, aeval_C, hc i, sub_self, map_zero]
      simpa [sub_eq_zero] using (mem_zeroLocus_iff.mp hy) (X i - C (c i)) hmem
    exact hinf ((Set.finite_singleton c).subset hsub)
  let e_t : t ≃ Fin s := t.equivFin
  let tf : Fin s → L := fun l ↦ (e_t.symm l : L)
  have hrange_tf : Set.range tf = (t : Set L) := by
    ext x; simp only [Set.mem_range, tf, Finset.mem_coe]
    exact ⟨fun ⟨l, hl⟩ ↦ hl ▸ (e_t.symm l).property, fun hx ↦ ⟨e_t ⟨x, hx⟩, by simp⟩⟩
  have htf_indep : AlgebraicIndependent K tf := ht_tb.1.comp e_t.symm e_t.symm.injective
  let Rring := Algebra.adjoin K (Set.range tf)
  let Efield := IntermediateField.adjoin K (Set.range tf)
  have hE_eq_t : Efield = IntermediateField.adjoin K (t : Set L) := by simp only [Efield, hrange_tf]
  have : Algebra.IsAlgebraic Efield L := by
    have h1 := ht_tb.isAlgebraic_field
    rwa [show Set.range ((↑) : t → L) = Set.range tf by
      rw [hrange_tf]; exact Subtype.range_coe_subtype] at h1
  have : Algebra.EssFiniteType Efield L := Algebra.EssFiniteType.of_comp K Efield L
  have : Module.Finite Efield L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Algebra.IsSeparable Efield L := by rwa [hE_eq_t]
  obtain ⟨α, hα_top⟩ := Field.exists_primitive_element Efield L
  have : IsIntegrallyClosed Rring := IsIntegrallyClosed.of_equiv htf_indep.aevalEquiv.toRingEquiv
  have : IsFractionRing Rring Efield := inferInstance
  obtain ⟨⟨m₀, hm₀⟩, hy_int⟩ :=
    (Algebra.IsIntegral.isIntegral (R := Efield) α).exists_multiple_integral_of_isLocalization
      (nonZeroDivisors Rring) α
  set y : L := (⟨m₀, hm₀⟩ : nonZeroDivisors Rring) • α
  have hm₀_ne : (m₀ : L) ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hm₀ (Subtype.ext h0)
  have hy_top : IntermediateField.adjoin Efield {y} = ⊤ := by
    rw [eq_top_iff, ← hα_top, IntermediateField.adjoin_le_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz
    have hm₀_E : (m₀ : L) ∈ Efield := IntermediateField.algebra_adjoin_le_adjoin K _ m₀.property
    have hz_eq : z = (algebraMap Efield L ⟨m₀.val, hm₀_E⟩)⁻¹ * y := by
      rw [hz]; change α = (m₀.val)⁻¹ * (m₀.val * α); rw [inv_mul_cancel_left₀ hm₀_ne]
    rw [hz_eq]
    exact mul_mem (inv_mem (IntermediateField.algebraMap_mem _ _))
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton y))
  let eqR : MvPolynomial (Fin s) K ≃ₐ[K] Rring := htf_indep.aevalEquiv
  let pR : Polynomial Rring := minpoly Rring y
  have hpR_monic : pR.Monic := minpoly.monic hy_int
  have hpR_irr : Irreducible pR := minpoly.irreducible hy_int
  let H_poly : Polynomial (MvPolynomial (Fin s) K) := pR.map eqR.symm.toRingHom
  let H : MvPolynomial (Option (Fin s)) K := (optionEquivLeft K (Fin s)).symm H_poly
  have hH_opt : optionEquivLeft K (Fin s) H = H_poly :=
    (optionEquivLeft K (Fin s)).apply_symm_apply _
  have hH_monic : (optionEquivLeft K (Fin s) H).Monic := by
    rw [hH_opt]; exact hpR_monic.map eqR.symm.toRingHom
  have hH_irr : Irreducible (optionEquivLeft K (Fin s) H) := by
    rw [hH_opt]
    exact (MulEquiv.irreducible_iff (Polynomial.mapAlgEquiv eqR.symm).toMulEquiv).mpr hpR_irr
  have hH_deg : 1 ≤ (optionEquivLeft K (Fin s) H).natDegree := by
    rw [hH_opt, hpR_monic.natDegree_map]; exact minpoly.natDegree_pos hy_int
  have hH_ne0 : H ≠ 0 := fun h0 ↦ hH_monic.ne_zero (by rw [h0, map_zero])
  let vL : Option (Fin s) → L := Option.elim' y tf
  have haeval_eq : ∀ f : MvPolynomial (Option (Fin s)) K,
      aeval vL f =
        Polynomial.aeval y ((optionEquivLeft K (Fin s) f).map eqR.toRingHom) := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C c =>
      simp only [aeval_C, optionEquivLeft_C, Polynomial.map_C, Polynomial.aeval_C]
      change algebraMap K L c = algebraMap Rring L (eqR (C c))
      rw [show C c = algebraMap K _ c from rfl, AlgEquiv.commutes,
        ← IsScalarTower.algebraMap_apply K Rring L]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      cases i with
      | none => simp [map_mul, hp, optionEquivLeft_X_none, vL]
      | some l =>
        simp only [map_mul, hp, optionEquivLeft_X_some, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.aeval_C, aeval_X, vL, Option.elim'_some]
        congr 1; have h := htf_indep.algebraMap_aevalEquiv (X l); rw [aeval_X] at h; exact h.symm
  have hcomp_LR : eqR.symm.toRingHom.comp eqR.toRingHom = RingHom.id (MvPolynomial (Fin s) K) :=
    RingHom.ext fun z ↦ eqR.symm_apply_apply z
  have hcomp_RL : eqR.toRingHom.comp eqR.symm.toRingHom = RingHom.id Rring :=
    RingHom.ext fun z ↦ eqR.apply_symm_apply z
  have hdvd_iff : ∀ f : MvPolynomial (Option (Fin s)) K, aeval vL f = 0 ↔ H ∣ f := fun f ↦ by
    rw [haeval_eq f, minpoly.isIntegrallyClosed_dvd_iff hy_int]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨(optionEquivLeft K (Fin s)).symm (q.map eqR.symm.toRingHom), ?_⟩
      apply (optionEquivLeft K (Fin s)).injective
      rw [map_mul, hH_opt, (optionEquivLeft K (Fin s)).apply_symm_apply, ← Polynomial.map_mul,
        ← hq, Polynomial.map_map, hcomp_LR, Polynomial.map_id]
    · rintro ⟨q, rfl⟩
      refine ⟨(optionEquivLeft K (Fin s) q).map eqR.toRingHom, ?_⟩
      rw [map_mul, hH_opt, Polynomial.map_mul, Polynomial.map_map, hcomp_RL, Polynomial.map_id]
  have hH_abs : H.IsAbsolutelyIrreducible := by
    have hker : Ideal.span {H} ≤ RingHom.ker (aeval vL).toRingHom := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; exact (hdvd_iff H).mpr dvd_rfl
    let φ : MvPolynomial (Option (Fin s)) K ⧸ Ideal.span {H} →ₐ[K] L :=
      Ideal.Quotient.liftₐ (Ideal.span {H}) (aeval vL) fun f hf ↦ hker hf
    refine isAbsolutelyIrreducible_of_quotient_injective_regular hH_ne0 φ ?_
    rw [injective_iff_map_eq_zero]
    intro z hz; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ((hdvd_iff f).mp hz))
  have hren_vL : ∀ p : MvPolynomial (Fin s) K, aeval vL (rename Option.some p) = aeval tf p :=
    fun p ↦ by rw [aeval_rename]; rfl
  have hclear_i : ∀ i : Fin m, ∃ (ai : MvPolynomial (Option (Fin s)) K)
      (bi : MvPolynomial (Fin s) K), bi ≠ 0 ∧ aeval vL ai = aeval tf bi * xL i := fun i ↦ by
    have hmem : xL i ∈ Algebra.adjoin Efield ({y} : Set L) := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic z), hy_top]; trivial
    obtain ⟨gE, hgE⟩ := (Algebra.adjoin_singleton_eq_range_aeval Efield y).symm ▸ hmem
    obtain ⟨gR, bR, hbR_ne, hgR⟩ := exists_clear_poly_denom (R := Rring) (F := Efield) gE
    let bi : MvPolynomial (Fin s) K := eqR.symm bR
    let ai : MvPolynomial (Option (Fin s)) K :=
      (optionEquivLeft K (Fin s)).symm (gR.map eqR.symm.toRingHom)
    refine ⟨ai, bi, fun h0 ↦ hbR_ne (eqR.symm.injective (by simpa [bi] using h0)), ?_⟩
    rw [haeval_eq ai, (optionEquivLeft K (Fin s)).apply_symm_apply, Polynomial.map_map,
      hcomp_RL, Polynomial.map_id, ← Polynomial.aeval_map_algebraMap Efield y gR, ← hgR,
      map_mul, Polynomial.aeval_C, show Polynomial.aeval y gE = xL i from hgE,
      ← IsScalarTower.algebraMap_apply Rring Efield L]
    congr 1; simpa [bi, eqR] using htf_indep.algebraMap_aevalEquiv bi
  choose a0 b0 hb0_ne ha0_eq using hclear_i
  let b : MvPolynomial (Fin s) K := ∏ i : Fin m, b0 i
  have hb_ne : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb0_ne i
  let a : Fin m → MvPolynomial (Option (Fin s)) K := fun i ↦
    a0 i * rename Option.some (∏ j ∈ Finset.univ.erase i, b0 j)
  have hb_vL_ne : aeval vL (rename Option.some b) ≠ 0 := by
    rw [hren_vL]
    exact fun h0 ↦
      hb_ne ((algebraicIndependent_iff_injective_aeval.mp htf_indep) (by simpa using h0))
  have ha_div_b : ∀ i : Fin m, aeval vL (a i) / aeval vL (rename Option.some b) = xL i := fun i ↦ by
    rw [div_eq_iff hb_vL_ne]
    have hsplit : b = b0 i * ∏ j ∈ Finset.univ.erase i, b0 j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    simp only [a, map_mul, hren_vL, hsplit, ha0_eq i]; ring
  exact ⟨s, hs, tf, y, H, a, b, hH_abs, hH_monic, hH_irr, hH_deg,
    hb_ne, hb_vL_ne, hdvd_iff, ha_div_b⟩

/-- Birational hypersurface parameterization of a positive-dimensional prime vanishing ideal over a
perfect field `K`. -/
theorem exists_birational_hypersurface_model {K : Type*} [Field K] [PerfectField K]
    {m r : ℕ} (P : Fin r → MvPolynomial (Fin m) K)
    {𝔭 : Ideal (MvPolynomial (Fin m) K)} [𝔭.IsPrime]
    (hP : ∀ j, P j ∈ 𝔭)
    (hic : IsIntegrallyClosedIn K (FractionRing (MvPolynomial (Fin m) K ⧸ 𝔭)))
    (hinf : (zeroLocus K 𝔭).Infinite) :
    ∃ (s : ℕ) (_ : 1 ≤ s) (H : MvPolynomial (Option (Fin s)) K)
      (a : Fin m → MvPolynomial (Option (Fin s)) K)
      (b R : MvPolynomial (Fin s) K)
      (U V : MvPolynomial (Option (Fin s)) K)
      (c0 d : MvPolynomial (Fin m) K)
      (ct : Fin s → MvPolynomial (Fin m) K)
      (QP : Fin r → MvPolynomial (Option (Fin s)) K)
      (Qy : MvPolynomial (Option (Fin s)) K)
      (Qt : Fin s → MvPolynomial (Option (Fin s)) K),
      H.IsAbsolutelyIrreducible ∧
      (optionEquivLeft K (Fin s) H).Monic ∧
      1 ≤ (optionEquivLeft K (Fin s) H).natDegree ∧
      b ≠ 0 ∧ R ≠ 0 ∧
      U * H + V * rationalSubst d a (rename Option.some b) = rename Option.some R ∧
      (∀ j, rationalSubst (P j) a (rename Option.some b) = QP j * H) ∧
      (rename Option.some b) ^ d.totalDegree * rationalSubst c0 a (rename Option.some b) -
        X none * (rename Option.some b) ^ c0.totalDegree *
          rationalSubst d a (rename Option.some b) = Qy * H ∧
      (∀ l, (rename Option.some b) ^ d.totalDegree *
          rationalSubst (ct l) a (rename Option.some b) -
        X (some l) * (rename Option.some b) ^ (ct l).totalDegree *
          rationalSubst d a (rename Option.some b) = Qt l * H) := by
  classical
  let A := MvPolynomial (Fin m) K ⧸ 𝔭
  let L := FractionRing A
  obtain ⟨s, hs, tf, y, H, a, b, hH_abs, hH_monic, hH_irr, hH_deg, hb_ne, hb_vL_ne, hdvd_iff,
    ha_div_b⟩ := exists_hypersurface_forward_map hic hinf
  let xL : Fin m → L := fun i ↦ algebraMap A L (Ideal.Quotient.mk 𝔭 (X i))
  let vL : Option (Fin s) → L := Option.elim' y tf
  have ha_div_b' : ∀ i : Fin m, aeval vL (a i) / aeval vL (rename Option.some b) = xL i := ha_div_b
  have hfrac_L : ∀ z : L, ∃ c d : MvPolynomial (Fin m) K, d ∉ 𝔭 ∧
      aeval xL c = z * aeval xL d := fun z ↦ by
    obtain ⟨⟨num, ⟨den, hden⟩⟩, hzd⟩ := IsLocalization.surj (nonZeroDivisors A) z
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective num
    obtain ⟨d, hd_eq⟩ := Ideal.Quotient.mk_surjective den
    have hd_not : d ∉ 𝔭 := fun hm ↦
      nonZeroDivisors.ne_zero hden (by rw [← hd_eq]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hm)
    exact ⟨c, d, hd_not, by rw [aeval_quotient_X 𝔭 c, aeval_quotient_X 𝔭 d, hd_eq, hzd]⟩
  obtain ⟨c0', d0', hd0'_not, hc0'_eq⟩ := hfrac_L y
  choose ct' dt' hdt'_not hct'_eq using fun l : Fin s ↦ hfrac_L (tf l)
  let d : MvPolynomial (Fin m) K := d0' * ∏ l : Fin s, dt' l
  have hd_not : d ∉ 𝔭 := fun hmem ↦ by
    rcases (inferInstance : 𝔭.IsPrime).mem_or_mem hmem with h1 | h2
    · exact hd0'_not h1
    · obtain ⟨l, -, hl⟩ := (inferInstance : 𝔭.IsPrime).prod_mem_iff.mp h2
      exact hdt'_not l hl
  let c0 : MvPolynomial (Fin m) K := c0' * ∏ l : Fin s, dt' l
  let ct : Fin s → MvPolynomial (Fin m) K := fun l ↦
    ct' l * d0' * ∏ l' ∈ Finset.univ.erase l, dt' l'
  have hd_xL_ne : aeval xL d ≠ 0 := by
    rw [aeval_quotient_X 𝔭]; intro h0
    exact hd_not (Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective A L (h0.trans (map_zero _).symm)))
  have hc0_eq : aeval xL c0 = y * aeval xL d := by simp only [c0, d, map_mul, hc0'_eq]; ring
  have hct_eq : ∀ l : Fin s, aeval xL (ct l) = tf l * aeval xL d := fun l ↦ by
    have hsplit : (∏ l' : Fin s, dt' l') = dt' l * ∏ l' ∈ Finset.univ.erase l, dt' l' :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ l)).symm
    simp only [ct, d, hsplit, map_mul, hct'_eq l]; ring
  let Dtilde : MvPolynomial (Option (Fin s)) K := rationalSubst d a (rename Option.some b)
  have hsubst_vL : ∀ f : MvPolynomial (Fin m) K,
      aeval vL (rationalSubst f a (rename Option.some b)) =
        (aeval vL (rename Option.some b)) ^ f.totalDegree * aeval xL f := fun f ↦ by
    rw [aeval_rationalSubst f a (rename Option.some b) vL hb_vL_ne]; simp_rw [ha_div_b']
  have hDtilde_vL_ne : aeval vL Dtilde ≠ 0 := by
    rw [hsubst_vL d]; exact mul_ne_zero (pow_ne_zero _ hb_vL_ne) hd_xL_ne
  obtain ⟨R, U, V, hR_ne, hbezout⟩ :=
    exists_bezout_option_base hH_monic hH_irr
      (fun hdvd ↦ hDtilde_vL_ne ((hdvd_iff Dtilde).mpr hdvd))
  have hQP_ex : ∀ j : Fin r, ∃ q, rationalSubst (P j) a (rename Option.some b) = q * H :=
    fun j ↦ by
      obtain ⟨q, hq⟩ := (hdvd_iff _).mp (by
        rw [hsubst_vL, aeval_quotient_X 𝔭 (P j), Ideal.Quotient.eq_zero_iff_mem.mpr (hP j),
          map_zero, mul_zero])
      exact ⟨q, hq.trans (mul_comm _ _)⟩
  choose QP hQP using hQP_ex
  obtain ⟨Qy, hQy⟩ := (hdvd_iff _).mp (show aeval vL ((rename Option.some b) ^ d.totalDegree *
      rationalSubst c0 a (rename Option.some b) -
      X none * (rename Option.some b) ^ c0.totalDegree * Dtilde) = 0 by
    simp only [map_sub, map_mul, map_pow, aeval_X, vL, Option.elim'_none, Dtilde]
    rw [hsubst_vL c0, hsubst_vL d, hc0_eq]; ring)
  have hQt_ex : ∀ l : Fin s, ∃ q, (rename Option.some b) ^ d.totalDegree *
      rationalSubst (ct l) a (rename Option.some b) -
      X (some l) * (rename Option.some b) ^ (ct l).totalDegree * Dtilde = q * H := fun l ↦ by
    obtain ⟨q, hq⟩ := (hdvd_iff _).mp (show aeval vL ((rename Option.some b) ^ d.totalDegree *
        rationalSubst (ct l) a (rename Option.some b) -
        X (some l) * (rename Option.some b) ^ (ct l).totalDegree * Dtilde) = 0 by
      simp only [map_sub, map_mul, map_pow, aeval_X, vL, Option.elim'_some, Dtilde]
      rw [hsubst_vL (ct l), hsubst_vL d, hct_eq l]; ring)
    exact ⟨q, hq.trans (mul_comm _ _)⟩
  choose Qt hQt using hQt_ex
  exact ⟨s, hs, H, a, b, R, U, V, c0, d, ct, QP, Qy, Qt,
    hH_abs, hH_monic, hH_deg, hb_ne, hR_ne, hbezout, hQP, hQy.trans (mul_comm _ _), hQt⟩

end BirationalHypersurface

end MvPolynomial
