/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Curves.ProjectiveIntersection
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
public import Mathlib.Algebra.Field.Rat
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation
import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.RingTheory.Nullstellensatz

/-!
# Plane Bézout's Theorem via Affine CRT and Graded Koszul Dimension

Over an algebraically closed field `K`, this module proves the classical Plane Bézout Theorem for
relatively prime homogeneous plane curves `F, G : MvPolynomial (Fin 3) K` of degrees `d` and `e`
under standard Lean axioms (`0` megatheorems):

1. **Affine Chinese Remainder decomposition**: when `f, g : MvPolynomial (Fin 2) K` are relatively
   prime with common zero finset `S`, `finrank K (K[X₀, X₁] / ⟨f, g⟩) = ∑ p ∈ S, I(p, f ∩ g)`.
2. **Graded Koszul quotient dimension**: when `F, G` have positive degrees `d, e` and no common
   zeros on the line at infinity `X 2 = 0`, `finrank K (K[X₀, X₁] / ⟨dehom₂ F, dehom₂ G⟩) = d * e`.
3. **Plane Bézout Theorem**: after a projective `GL_3(K)` shear avoiding `X 2 = 0` at every common
   zero of `F` and `G`, `∑ P ∈ S, projIntersectionMult K P F G = d * e` and
   `∑ᶠ P, projIntersectionMult K P F G = d * e`, accompanied by `AlgebraicClosure ℚ` witnesses.

## Main declarations

* `MvPolynomial.finrank_quotient_span_pair_eq_sum_affineIntersectionMult`: affine CRT dimension
  formula `finrank K (K[X₀, X₁] / ⟨f, g⟩) = ∑ p ∈ S, affineIntersectionMult K p f g`.
* `MvPolynomial.finrank_quotient_span_pair_dehomogenize_eq_mul`: Koszul exact sequence and graded
  coordinate-ring dimension `finrank K (K[X₀, X₁] / ⟨dehom₂ F, dehom₂ G⟩) = d * e`.
* `MvPolynomial.projective_bezout_sum`, `MvPolynomial.projective_bezout`: the projective Plane
  Bézout Theorem over any algebraically closed field `K`.
* `MvPolynomial.projective_bezout_witness_lines`,
  `MvPolynomial.projective_bezout_witness_conic_line`: `AlgebraicClosure ℚ` witnesses.

## References

* Adriano De Santana, Rene Baltazar, Robson Vinciguerra, Wilian De Araujo, *On Isotropy Groups
  of Quantum Plane*, arXiv:2505.19295 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
namespace MvPolynomial
open scoped Matrix

/-! ### 1. Affine Chinese Remainder decomposition -/

section AffineCRT
variable {K : Type*} [Field K]

private def stalkQuotAlgHom (p : Fin 2 → K) (f g : MvPolynomial (Fin 2) K) :
    MvPolynomial (Fin 2) K →ₐ[K] localIntersectionQuotient K p f g :=
  (Ideal.Quotient.mkₐ K (localIntersectionIdeal K p f g)).comp
    (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
      (Localization.AtPrime (pointMaximalIdeal p)))

private lemma sup_pow_le_pow_sup_pow {A : Type*} [CommRing A] (I₁ I₂ : Ideal A) :
    ∀ n u v : ℕ, u + v = n → (I₁ ⊔ I₂) ^ n ≤ I₁ ^ u ⊔ I₂ ^ v
  | 0, u, v, huv => by obtain ⟨rfl, rfl⟩ : u = 0 ∧ v = 0 := (by omega); simp [Ideal.one_eq_top]
  | _ + 1, 0, _, _ => by simp [Ideal.one_eq_top]
  | _ + 1, _ + 1, 0, _ => by simp [Ideal.one_eq_top]
  | n + 1, u + 1, v + 1, huv => by
    rw [pow_succ', ← Submodule.add_eq_sup, add_mul, Submodule.add_eq_sup]
    refine sup_le ?_ ?_
    · refine (Ideal.mul_mono_right (sup_pow_le_pow_sup_pow I₁ I₂ n u (v + 1) (by omega))).trans ?_
      rw [← Submodule.add_eq_sup, mul_add, ← pow_succ', Submodule.add_eq_sup]
      exact sup_le_sup_left Ideal.mul_le_right _
    · refine (Ideal.mul_mono_right (sup_pow_le_pow_sup_pow I₁ I₂ n (u + 1) v (by omega))).trans ?_
      rw [← Submodule.add_eq_sup, mul_add, ← pow_succ', Submodule.add_eq_sup]
      exact sup_le_sup_right Ideal.mul_le_right _

private lemma exists_X_pow_mul_eval_zero_ne_zero {r : Polynomial K} (hr : r ≠ 0) :
    ∃ u : Polynomial K, r = Polynomial.X ^ r.natTrailingDegree * u ∧ u.eval 0 ≠ 0 := by
  obtain ⟨u, hu⟩ : Polynomial.X ^ r.natTrailingDegree ∣ r :=
    Polynomial.X_pow_dvd_iff.mpr fun k hk ↦ Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk
  have hu0 : u ≠ 0 := right_ne_zero_of_mul (hu ▸ hr)
  have hdeg : u.natTrailingDegree = 0 := by
    have hmul := Polynomial.natTrailingDegree_mul
      (pow_ne_zero r.natTrailingDegree Polynomial.X_ne_zero) hu0
    rw [← hu, Polynomial.natTrailingDegree_X_pow] at hmul; omega
  exact ⟨u, hu, Polynomial.coeff_zero_eq_eval_zero u ▸
    (Polynomial.natTrailingDegree_eq_zero.mp hdeg).resolve_left hu0⟩

private lemma exists_pow_pointMaximalIdeal_le_ker_and_surjective (p : Fin 2 → K)
    {f g : MvPolynomial (Fin 2) K} (hfg : IsRelPrime f g) :
    ∃ N : ℕ, 1 ≤ N ∧ pointMaximalIdeal p ^ N ≤ RingHom.ker (stalkQuotAlgHom p f g).toRingHom ∧
      Function.Surjective (stalkQuotAlgHom p f g) := by
  have : FiniteDimensional K (localIntersectionQuotient K p f g) :=
    finiteDimensional_localQuotient_of_isRelPrime p hfg
  rcases subsingleton_or_nontrivial (localIntersectionQuotient K p f g) with hsub | _
  · refine ⟨1, le_rfl, ?_, fun q ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    have hker : RingHom.ker (stalkQuotAlgHom p f g).toRingHom = ⊤ := by
      ext x; simp [Subsingleton.eq_zero]
    rw [hker]; exact le_top
  · have hnil (i : Fin 2) :
        ∃ n : ℕ, (X i - C (p i)) ^ n ∈ RingHom.ker (stalkQuotAlgHom p f g).toRingHom := by
      let x := stalkQuotAlgHom p f g (X i - C (p i))
      let r := minpoly K x
      have hr0 : r ≠ 0 := minpoly.ne_zero_of_finite K x
      obtain ⟨u, hu_eq, hu0⟩ := exists_X_pow_mul_eval_zero_ne_zero hr0
      let U : MvPolynomial (Fin 2) K := Polynomial.aeval (X i - C (p i)) u
      have hU_compl : U ∈ (pointMaximalIdeal p).primeCompl := fun hm ↦ by
        change U ∈ pointMaximalIdeal p at hm
        rw [mem_pointMaximalIdeal_iff] at hm
        have hev : eval p U = u.eval 0 := by
          change ((aeval p).comp (Polynomial.aeval (X i - C (p i)))) u = Polynomial.aeval 0 u
          congr 1; apply Polynomial.algHom_ext; simp
        exact hu0 (hev ▸ hm)
      obtain ⟨v, hv⟩ := IsLocalization.map_units
        (Localization.AtPrime (pointMaximalIdeal p)) ⟨U, hU_compl⟩
      have hcomp : Polynomial.aeval x =
          (stalkQuotAlgHom p f g).comp (Polynomial.aeval (X i - C (p i))) := by
        apply Polynomial.algHom_ext; simp [x]
      have haev0 : Polynomial.aeval x r = 0 := minpoly.aeval K x
      rw [hu_eq, map_mul, map_pow, Polynomial.aeval_X, hcomp, AlgHom.comp_apply] at haev0
      have hv_quot : stalkQuotAlgHom p f g U =
          Ideal.Quotient.mk (localIntersectionIdeal K p f g) (v : _) := by
        change Ideal.Quotient.mk _ (algebraMap _ _ U) = _; rw [← hv]
      have hmul0 : x ^ r.natTrailingDegree *
          Ideal.Quotient.mk (localIntersectionIdeal K p f g) (v : _) = 0 := by
        change (stalkQuotAlgHom p f g (X i - C (p i))) ^ r.natTrailingDegree *
          Ideal.Quotient.mk (localIntersectionIdeal K p f g) (v : _) = 0
        rw [← hv_quot]
        exact haev0
      have hv_unit : IsUnit (Ideal.Quotient.mk (localIntersectionIdeal K p f g) (v : _)) :=
        v.isUnit.map (Ideal.Quotient.mk (localIntersectionIdeal K p f g))
      have hx0 : x ^ r.natTrailingDegree = 0 := hv_unit.mul_left_eq_zero.mp hmul0
      refine ⟨r.natTrailingDegree, ?_⟩
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow]
      exact hx0
    obtain ⟨n₀, hn₀⟩ := hnil 0
    obtain ⟨n₁, hn₁⟩ := hnil 1
    let N := n₀ + n₁ + 1
    have hpow : pointMaximalIdeal p ^ N ≤ RingHom.ker (stalkQuotAlgHom p f g).toRingHom := by
      have hrange : (Set.range fun i : Fin 2 ↦ X i - C (p i) : Set (MvPolynomial (Fin 2) K)) =
          {X 0 - C (p 0)} ∪ {X 1 - C (p 1)} := by
        ext q
        simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
        refine ⟨?_, fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩)⟩
        rintro ⟨j, rfl⟩; fin_cases j <;> simp
      have hmax : pointMaximalIdeal p =
          Ideal.span {X 0 - C (p 0)} ⊔ Ideal.span {X 1 - C (p 1)} := by
        rw [pointMaximalIdeal_eq_span_X_sub_C, hrange, Ideal.span_union]
      have hmono : pointMaximalIdeal p ^ N ≤ pointMaximalIdeal p ^ (n₀ + n₁) :=
        Ideal.pow_le_pow_right (by omega)
      refine hmono.trans ?_
      conv_lhs => rw [hmax]
      refine (sup_pow_le_pow_sup_pow _ _ (n₀ + n₁) n₀ n₁ rfl).trans (sup_le ?_ ?_)
      · rwa [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
      · rwa [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    refine ⟨N, by omega, hpow, fun q ↦ ?_⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    let Ip := pointMaximalIdeal p
    let Op := Localization.AtPrime Ip
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq Ip.primeCompl z
    rcases Ideal.Quotient.isUnit_mk_pow_of_notMem (I := Ip) (n := N) s.property with ⟨u, hu⟩
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : MvPolynomial (Fin 2) K ⧸ Ip ^ N)
    have hbs : b * (s : MvPolynomial (Fin 2) K) - 1 ∈ Ip ^ N := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hb, ← hu]; simp
    have hbs_ker : stalkQuotAlgHom p f g (b * (s : MvPolynomial (Fin 2) K) - 1) = 0 :=
      RingHom.mem_ker.mp (hpow hbs)
    refine ⟨b * a, ?_⟩
    have hdiff : algebraMap (MvPolynomial (Fin 2) K) Op (b * a) - IsLocalization.mk' Op a s =
        algebraMap _ Op (b * (s : MvPolynomial (Fin 2) K) - 1) * IsLocalization.mk' Op a s := by
      simp only [map_sub, map_mul, map_one, sub_mul, one_mul, mul_assoc, IsLocalization.mk'_spec']
    have hq_diff : stalkQuotAlgHom p f g (b * a) -
        Ideal.Quotient.mk (localIntersectionIdeal K p f g) (IsLocalization.mk' Op a s) = 0 := by
      change Ideal.Quotient.mk (localIntersectionIdeal K p f g)
          (algebraMap (MvPolynomial (Fin 2) K) Op (b * a) - IsLocalization.mk' Op a s) = 0
      rw [hdiff, map_mul]
      have h0 : Ideal.Quotient.mk (localIntersectionIdeal K p f g)
          (algebraMap (MvPolynomial (Fin 2) K) Op (b * (s : MvPolynomial (Fin 2) K) - 1)) = 0 :=
        hbs_ker
      rw [h0, zero_mul]
    exact sub_eq_zero.mp hq_diff

private lemma iInf_ker_stalkQuotAlgHom_eq_span_pair [IsAlgClosed K]
    {f g : MvPolynomial (Fin 2) K} (S : Finset (Fin 2 → K))
    (hS : ∀ p : Fin 2 → K, p ∈ S ↔ eval p f = 0 ∧ eval p g = 0) :
    (⨅ p ∈ S, RingHom.ker (stalkQuotAlgHom p f g).toRingHom) = Ideal.span {f, g} := by
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {f, g}
  refine le_antisymm (fun h hh ↦ ?_) (le_iInf₂ fun p _ ↦ Ideal.span_le.mpr ?_)
  · let C_ideal : Ideal (MvPolynomial (Fin 2) K) :=
      { carrier := {u | u * h ∈ I}
        add_mem' := fun {u v} hu hv ↦ by simpa [add_mul] using I.add_mem hu hv
        zero_mem' := by simp
        smul_mem' := fun r {u} hu ↦ by simpa [smul_eq_mul, mul_assoc] using I.mul_mem_left r hu }
    have hall : ∀ x : Fin 2 → K, ∃ u ∈ C_ideal, aeval x u ≠ 0 := by
      intro x
      by_cases hx : x ∈ S
      · have hxker : h ∈ RingHom.ker (stalkQuotAlgHom x f g).toRingHom :=
          Ideal.mem_iInf.mp ((Ideal.mem_iInf.mp hh) x) hx
        let Ox := Localization.AtPrime (pointMaximalIdeal x)
        have hmem : algebraMap (MvPolynomial (Fin 2) K) Ox h ∈
            Ideal.span {algebraMap (MvPolynomial (Fin 2) K) Ox f,
              algebraMap (MvPolynomial (Fin 2) K) Ox g} := by
          change Ideal.Quotient.mk (localIntersectionIdeal K x f g) (algebraMap _ _ h) = 0 at hxker
          exact Ideal.Quotient.eq_zero_iff_mem.mp hxker
        obtain ⟨q₁, q₂, hq⟩ := Ideal.mem_span_pair.mp hmem
        obtain ⟨a₁, s₁, rfl⟩ := IsLocalization.exists_mk'_eq (pointMaximalIdeal x).primeCompl q₁
        obtain ⟨a₂, s₂, rfl⟩ := IsLocalization.exists_mk'_eq (pointMaximalIdeal x).primeCompl q₂
        have hmul : algebraMap (MvPolynomial (Fin 2) K) Ox ((s₁.val * s₂.val) * h) =
            algebraMap (MvPolynomial (Fin 2) K) Ox ((a₁ * s₂.val) * f + (a₂ * s₁.val) * g) := by
          calc algebraMap (MvPolynomial (Fin 2) K) Ox ((s₁.val * s₂.val) * h)
              = algebraMap _ Ox s₁.val * algebraMap _ Ox s₂.val * algebraMap _ Ox h := by
                  simp only [map_mul]
            _ = algebraMap _ Ox s₁.val * algebraMap _ Ox s₂.val *
                  (IsLocalization.mk' Ox a₁ s₁ * algebraMap _ Ox f +
                    IsLocalization.mk' Ox a₂ s₂ * algebraMap _ Ox g) := by rw [← hq]
            _ = algebraMap _ Ox s₂.val * (algebraMap _ Ox s₁.val * IsLocalization.mk' Ox a₁ s₁) *
                  algebraMap _ Ox f +
                algebraMap _ Ox s₁.val * (algebraMap _ Ox s₂.val * IsLocalization.mk' Ox a₂ s₂) *
                  algebraMap _ Ox g := by ring
            _ = algebraMap (MvPolynomial (Fin 2) K) Ox ((a₁ * s₂.val) * f + (a₂ * s₁.val) * g) := by
                  rw [IsLocalization.mk'_spec', IsLocalization.mk'_spec']
                  simp only [map_add, map_mul]; ring
        have hEq :=
          IsLocalization.injective Ox (pointMaximalIdeal x).primeCompl_le_nonZeroDivisors hmul
        refine ⟨s₁.val * s₂.val, ?_, ?_⟩
        · change (s₁.val * s₂.val) * h ∈ I
          rw [hEq]
          exact Ideal.mem_span_pair.mpr ⟨a₁ * s₂.val, a₂ * s₁.val, rfl⟩
        · rw [map_mul, aeval_eq_eval]
          exact mul_ne_zero (fun hs1 ↦ s₁.property (mem_pointMaximalIdeal_iff.mpr hs1))
            (fun hs2 ↦ s₂.property (mem_pointMaximalIdeal_iff.mpr hs2))
      · have hne := (hS x).not.mp hx
        rw [not_and_or] at hne
        rcases hne with hf0 | hg0
        · refine ⟨f, ?_, by simpa [aeval_eq_eval] using hf0⟩
          change f * h ∈ I
          exact I.mul_mem_right h (Ideal.subset_span (Set.mem_insert _ _))
        · refine ⟨g, ?_, by simpa [aeval_eq_eval] using hg0⟩
          change g * h ∈ I
          exact I.mul_mem_right h
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have htop : C_ideal = ⊤ := by
      rw [← C_ideal.span_eq]
      exact (MvPolynomial.span_eq_top_iff_forall_exists_aeval_ne_zero (K := K)
        (S := (C_ideal : Set (MvPolynomial (Fin 2) K)))).mpr fun x ↦ by
          obtain ⟨u, hu, hu0⟩ := hall x
          exact ⟨u, SetLike.mem_coe.mpr hu, hu0⟩
    have h1 : (1 : MvPolynomial (Fin 2) K) ∈ C_ideal := htop ▸ Submodule.mem_top
    simpa [C_ideal] using h1
  · rintro y (hy | hy) <;> rw [hy]
    · change Ideal.Quotient.mk (localIntersectionIdeal K p f g) (algebraMap _ _ f) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
    · change Ideal.Quotient.mk (localIntersectionIdeal K p f g) (algebraMap _ _ g) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- **Affine Chinese Remainder Theorem for Plane Curves**: over an algebraically closed field `K`,
if `f, g : MvPolynomial (Fin 2) K` are relatively prime with common affine zero finset `S`, then
`Module.finrank K (MvPolynomial (Fin 2) K ⧸ Ideal.span {f, g}) = ∑ p ∈ S, I(p, f ∩ g)`. -/
theorem finrank_quotient_span_pair_eq_sum_affineIntersectionMult [IsAlgClosed K]
    {f g : MvPolynomial (Fin 2) K} (hfg : IsRelPrime f g) (S : Finset (Fin 2 → K))
    (hS : ∀ p : Fin 2 → K, p ∈ S ↔ eval p f = 0 ∧ eval p g = 0) :
    Module.finrank K (MvPolynomial (Fin 2) K ⧸ Ideal.span {f, g}) =
      ∑ p ∈ S, affineIntersectionMult K p f g := by
  classical
  let R := MvPolynomial (Fin 2) K
  let K_ideal : S → Ideal R := fun p ↦ RingHom.ker (stalkQuotAlgHom p.val f g).toRingHom
  have hspec (p : S) : ∃ N : ℕ, 1 ≤ N ∧ pointMaximalIdeal p.val ^ N ≤ K_ideal p ∧
      Function.Surjective (stalkQuotAlgHom p.val f g) :=
    exists_pow_pointMaximalIdeal_le_ker_and_surjective p.val hfg
  let N : S → ℕ := fun p ↦ Classical.choose (hspec p)
  have hN_le (p : S) : pointMaximalIdeal p.val ^ N p ≤ K_ideal p :=
    (Classical.choose_spec (hspec p)).2.1
  have hsurj (p : S) : Function.Surjective (stalkQuotAlgHom p.val f g) :=
    (Classical.choose_spec (hspec p)).2.2
  have hiInf : ⨅ p : S, K_ideal p = Ideal.span {f, g} := by
    rw [← iInf_ker_stalkQuotAlgHom_eq_span_pair S hS]
    refine le_antisymm (le_iInf fun p ↦ le_iInf fun hp ↦ iInf_le K_ideal ⟨p, hp⟩)
      (le_iInf fun ⟨p, hp⟩ ↦ iInf₂_le p hp)
  have hcop : Pairwise (Function.onFun IsCoprime K_ideal) := fun p q hpq ↦ by
    have hpt : p.val ≠ q.val := fun h ↦ hpq (Subtype.ext h)
    have hmax_ne : pointMaximalIdeal p.val ≠ pointMaximalIdeal q.val := fun heq ↦ hpt <| by
      ext i
      have hmem : X i - C (p.val i) ∈ pointMaximalIdeal q.val := heq ▸ (by simp)
      rw [mem_pointMaximalIdeal_iff, eval_sub, eval_X, eval_C, sub_eq_zero] at hmem
      exact hmem.symm
    have hcop_max : IsCoprime (pointMaximalIdeal p.val) (pointMaximalIdeal q.val) :=
      Ideal.isCoprime_iff_sup_eq.mpr
        (Ideal.IsMaximal.coprime_of_ne (pointMaximalIdeal_isMaximal p.val)
          (pointMaximalIdeal_isMaximal q.val) hmax_ne)
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq, ← top_le_iff]
    rw [← (Ideal.isCoprime_iff_sup_eq.mp (hcop_max.pow (m := N p) (n := N q)))]
    exact sup_le_sup (hN_le p) (hN_le q)
  let eRing : (R ⧸ Ideal.span {f, g}) ≃+* ∀ p : S, R ⧸ K_ideal p :=
    (Ideal.quotEquivOfEq hiInf.symm).trans (Ideal.quotientInfRingEquivPiQuotient K_ideal hcop)
  let eLin : (R ⧸ Ideal.span {f, g}) ≃ₗ[K] ∀ p : S, R ⧸ K_ideal p :=
    { eRing.toAddEquiv with
      map_smul' := fun r x ↦ by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hL : r • Ideal.Quotient.mk (Ideal.span {f, g}) y =
            Ideal.Quotient.mk (Ideal.span {f, g}) (r • y) :=
          (map_smul (Ideal.Quotient.mkₐ K (Ideal.span {f, g})) r y).symm
        rw [hL, Algebra.smul_def, MvPolynomial.algebraMap_eq]
        change eRing (Ideal.Quotient.mk _ (C r) * Ideal.Quotient.mk _ y) = _
        rw [map_mul]
        funext p
        have hR : r • Ideal.Quotient.mk (K_ideal p) y = Ideal.Quotient.mk (K_ideal p) (r • y) :=
          (map_smul (Ideal.Quotient.mkₐ K (K_ideal p)) r y).symm
        change Ideal.Quotient.mk (K_ideal p) (C r) * Ideal.Quotient.mk (K_ideal p) y =
          r • Ideal.Quotient.mk (K_ideal p) y
        rw [hR, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul] }
  have hfin (p : S) : Module.Finite K (R ⧸ K_ideal p) :=
    have := finiteDimensional_localQuotient_of_isRelPrime p.val hfg
    Module.Finite.equiv (Ideal.quotientKerAlgEquivOfSurjective (hsurj p)).symm.toLinearEquiv
  have heq_dim (p : S) : Module.finrank K (R ⧸ K_ideal p) = affineIntersectionMult K p.val f g := by
    rw [affineIntersectionMult_def]
    exact (Ideal.quotientKerAlgEquivOfSurjective (hsurj p)).toLinearEquiv.finrank_eq
  calc
    Module.finrank K (R ⧸ Ideal.span {f, g})
      = Module.finrank K (∀ p : S, R ⧸ K_ideal p) := eLin.finrank_eq
    _ = ∑ p : S, Module.finrank K (R ⧸ K_ideal p) := Module.finrank_pi_fintype K
    _ = ∑ p : S, affineIntersectionMult K p.val f g := Finset.sum_congr rfl fun p _ ↦ heq_dim p
    _ = ∑ p ∈ S, affineIntersectionMult K p f g :=
      Finset.sum_coe_sort S fun p ↦ affineIntersectionMult K p f g

end AffineCRT

/-! ### 2. Graded Koszul quotient dimension and homogeneous coordinate rings -/

section GradedKoszul
variable {K : Type*} [Field K]

private def koszulSubmodule (F G : MvPolynomial (Fin 3) K) (n : ℕ) :
    Submodule K (homogeneousSubmodule (Fin 3) K n) :=
  ((Ideal.span {F, G}).restrictScalars K).comap (homogeneousSubmodule (Fin 3) K n).subtype

private abbrev koszulQuot (F G : MvPolynomial (Fin 3) K) (n : ℕ) : Type _ :=
  homogeneousSubmodule (Fin 3) K n ⧸ koszulSubmodule F G n

private lemma finrank_homogeneous_fin_three (n : ℕ) :
    2 * Module.finrank K (homogeneousSubmodule (Fin 3) K n) = (n + 2) * (n + 1) := by
  have hch : (n + 2).choose n = (n + 2).choose 2 := by
    rw [← Nat.choose_symm (by omega : 2 ≤ n + 2)]
    simp
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq,
    show 3 + n - 1 = n + 2 by omega, hch, Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega]
  refine Nat.mul_div_cancel' ?_
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 3) * (k + 1), by ring⟩

private lemma ne_zero_of_isHomogeneous_pos_isRelPrime {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (hFG : IsRelPrime F G) : F ≠ 0 ∧ G ≠ 0 := by
  constructor
  · rintro rfl
    obtain ⟨u, hu⟩ := isRelPrime_zero_left.mp hFG
    have hmul := totalDegree_mul_of_isDomain u.ne_zero (u⁻¹).ne_zero
    rw [Units.mul_inv, totalDegree_one] at hmul
    have hdeg := hG.totalDegree (hu ▸ u.ne_zero)
    rw [← hu] at hdeg
    omega
  · rintro rfl
    obtain ⟨u, hu⟩ := isRelPrime_zero_right.mp hFG
    have hmul := totalDegree_mul_of_isDomain u.ne_zero (u⁻¹).ne_zero
    rw [Units.mul_inv, totalDegree_one] at hmul
    have hdeg := hF.totalDegree (hu ▸ u.ne_zero)
    rw [← hu] at hdeg
    omega

private lemma finrank_koszulQuot_eq_mul {d e n : ℕ} (hd : 0 < d) (he : 0 < e) (hn : d + e ≤ n)
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (hFG : IsRelPrime F G) : Module.finrank K (koszulQuot F G n) = d * e := by
  obtain ⟨hF0, hG0⟩ := ne_zero_of_isHomogeneous_pos_isRelPrime hd he hF hG hFG
  let S (m : ℕ) := homogeneousSubmodule (Fin 3) K m
  let φ : S (n - d) × S (n - e) →ₗ[K] S n :=
    { toFun := fun ⟨A, B⟩ ↦ ⟨A.val * F + B.val * G, (mem_homogeneousSubmodule n _).mpr (by
        have hA : (A.val * F).IsHomogeneous n := by
          have := ((mem_homogeneousSubmodule (n - d) A.val).mp A.property).mul hF
          rwa [Nat.sub_add_cancel (by omega)] at this
        have hB : (B.val * G).IsHomogeneous n := by
          have := ((mem_homogeneousSubmodule (n - e) B.val).mp B.property).mul hG
          rwa [Nat.sub_add_cancel (by omega)] at this
        exact hA.add hB)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp only [Submodule.coe_add]; ring)
      map_smul' := fun r _ ↦ Subtype.ext (by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, Algebra.smul_def,
          RingHom.id_apply]
        ring) }
  have hrange_φ : LinearMap.range φ = koszulSubmodule F G n := by
    ext ⟨P, hP⟩
    refine ⟨?_, fun hPmem ↦ ?_⟩
    · rintro ⟨⟨A, B⟩, hAB⟩
      change P ∈ Ideal.span {F, G}
      have hPeq : A.val * F + B.val * G = P := congrArg Subtype.val hAB
      rw [← hPeq]
      exact Ideal.mem_span_pair.mpr ⟨A.val, B.val, rfl⟩
    · obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.mp (hPmem : P ∈ Ideal.span {F, G})
      change A * F + B * G = P at hAB
      have hhom := congrArg (homogeneousComponent n) hAB.symm
      rw [homogeneousComponent_eq_self ((mem_homogeneousSubmodule n P).mp hP), map_add,
        hF.homogeneousComponent_mul_right A n, hG.homogeneousComponent_mul_right B n] at hhom
      simp only [show d ≤ n by omega, show e ≤ n by omega, ↓reduceIte] at hhom
      refine ⟨(⟨homogeneousComponent (n - d) A,
          (mem_homogeneousSubmodule (n - d) _).mpr (homogeneousComponent_isHomogeneous _ _)⟩,
          ⟨homogeneousComponent (n - e) B,
          (mem_homogeneousSubmodule (n - e) _).mpr (homogeneousComponent_isHomogeneous _ _)⟩),
        Subtype.ext hhom.symm⟩
  let ι : S (n - d - e) →ₗ[K] S (n - d) × S (n - e) :=
    { toFun := fun C ↦
        (⟨C.val * G, (mem_homogeneousSubmodule (n - d) _).mpr (by
            have := ((mem_homogeneousSubmodule (n - d - e) C.val).mp C.property).mul hG
            rwa [Nat.sub_add_cancel (by omega)] at this)⟩,
         ⟨-(C.val * F), (mem_homogeneousSubmodule (n - e) _).mpr (by
            have := (((mem_homogeneousSubmodule (n - d - e) C.val).mp C.property).mul hF).neg
            rwa [show n - d - e + d = n - e by omega] at this)⟩)
      map_add' := fun _ _ ↦ Prod.ext
        (Subtype.ext (by simp only [Prod.fst_add, Submodule.coe_add]; ring))
        (Subtype.ext (by simp only [Prod.snd_add, Submodule.coe_add]; ring))
      map_smul' := fun r _ ↦ Prod.ext
        (Subtype.ext (by
          simp only [Prod.smul_fst, SetLike.val_smul, Algebra.smul_def, RingHom.id_apply]; ring))
        (Subtype.ext (by
          simp only [Prod.smul_snd, SetLike.val_smul, Algebra.smul_def, RingHom.id_apply]; ring)) }
  have hinj_ι : Function.Injective ι := fun C₁ C₂ hC ↦ Subtype.ext <| by
    have h1 := congrArg (fun p : S (n - d) × S (n - e) ↦ p.1.val) hC
    exact mul_right_cancel₀ hG0 h1
  have hker_φ : LinearMap.ker φ = LinearMap.range ι := by
    ext ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
    refine ⟨fun hmem ↦ ?_, ?_⟩
    · have h0 : A * F + B * G = 0 := congrArg Subtype.val hmem
      have hdvd : G ∣ A * F := ⟨-B, by linear_combination h0⟩
      obtain ⟨C₀, hC₀⟩ := hFG.symm.dvd_of_dvd_mul_right hdvd
      rw [mul_comm] at hC₀
      rcases eq_or_ne A 0 with rfl | hA0
      · have hB0 : B = 0 := mul_right_cancel₀ hG0 (by simpa using h0)
        refine ⟨0, Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp [hB0]))⟩
      · have hC₀0 : C₀ ≠ 0 := left_ne_zero_of_mul (hC₀ ▸ hA0)
        have hC_hom : C₀.IsHomogeneous C₀.totalDegree :=
          (hC₀ ▸ (mem_homogeneousSubmodule (n - d) A).mp hA).of_mul_left hG0
        have htot := totalDegree_mul_of_isDomain hC₀0 hG0
        rw [← hC₀, ((mem_homogeneousSubmodule (n - d) A).mp hA).totalDegree hA0,
          hG.totalDegree hG0] at htot
        have hC_mem : C₀ ∈ S (n - d - e) := (mem_homogeneousSubmodule (n - d - e) C₀).mpr (by
          rwa [show C₀.totalDegree = n - d - e by omega] at hC_hom)
        refine ⟨⟨C₀, hC_mem⟩, Prod.ext (Subtype.ext hC₀.symm) (Subtype.ext ?_)⟩
        have hGmul : G * (C₀ * F + B) = 0 := by linear_combination h0 - F * hC₀
        exact (eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hGmul).resolve_left hG0)).symm
    · rintro ⟨C, hC⟩
      rw [← hC, LinearMap.mem_ker]
      apply Subtype.ext
      change (C.val * G) * F + (-(C.val * F)) * G = 0
      ring
  have hrank_ι : Module.finrank K (LinearMap.ker φ) = Module.finrank K (S (n - d - e)) := by
    rw [hker_φ, LinearMap.finrank_range_of_inj hinj_ι]
  have hrank_φ := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange_φ, hrank_ι, Module.finrank_prod] at hrank_φ
  have hquot := Submodule.finrank_quotient_add_finrank (koszulSubmodule F G n)
  have hr := finrank_homogeneous_fin_three (K := K) n
  have hr₁ := finrank_homogeneous_fin_three (K := K) (n - d)
  have hr₂ := finrank_homogeneous_fin_three (K := K) (n - e)
  have hr₁₂ := finrank_homogeneous_fin_three (K := K) (n - d - e)
  zify at hr
  zify [show d ≤ n by omega, show e ≤ n by omega, show e ≤ n - d by omega] at hr₁ hr₂ hr₁₂
  have hid : (2 : ℤ) * ((Module.finrank K (S n) : ℤ) + Module.finrank K (S (n - d - e)) -
      Module.finrank K (S (n - d)) - Module.finrank K (S (n - e))) = 2 * ((d : ℤ) * e) := by
    linear_combination hr + hr₁₂ - hr₁ - hr₂
  change Module.finrank K (S n ⧸ koszulSubmodule F G n) = d * e
  zify at hrank_φ hquot
  linarith

private def mulXTwoHom (m : ℕ) :
    homogeneousSubmodule (Fin 3) K m →ₗ[K] homogeneousSubmodule (Fin 3) K (m + 1) where
  toFun P := ⟨P.val * X 2, (mem_homogeneousSubmodule (m + 1) _).mpr
    (((mem_homogeneousSubmodule m P.val).mp P.property).mul (isHomogeneous_X K (2 : Fin 3)))⟩
  map_add' _ _ := Subtype.ext (by simp only [Submodule.coe_add]; ring)
  map_smul' r _ := Subtype.ext (by
    simp only [SetLike.val_smul, Algebra.smul_def, RingHom.id_apply]; ring)

private def mulXTwoKoszul (F G : MvPolynomial (Fin 3) K) (m : ℕ) :
    koszulQuot F G m →ₗ[K] koszulQuot F G (m + 1) :=
  Submodule.mapQ (koszulSubmodule F G m) (koszulSubmodule F G (m + 1)) (mulXTwoHom m)
    fun P hP ↦ by change P.val * X 2 ∈ Ideal.span {F, G}; exact Ideal.mul_mem_right (X 2) _ hP

private def mulXTwoPowHom (n k : ℕ) :
    homogeneousSubmodule (Fin 3) K n →ₗ[K] homogeneousSubmodule (Fin 3) K (n + k) where
  toFun P := ⟨P.val * X 2 ^ k, (mem_homogeneousSubmodule (n + k) _).mpr
    (((mem_homogeneousSubmodule n P.val).mp P.property).mul (isHomogeneous_X_pow (R :=
        K) (2 : Fin 3) k))⟩
  map_add' _ _ := Subtype.ext (by simp only [Submodule.coe_add]; ring)
  map_smul' r _ := Subtype.ext (by
    simp only [SetLike.val_smul, Algebra.smul_def, RingHom.id_apply]; ring)

private def mulXTwoPowKoszul (F G : MvPolynomial (Fin 3) K) (n k : ℕ) :
    koszulQuot F G n →ₗ[K] koszulQuot F G (n + k) :=
  Submodule.mapQ (koszulSubmodule F G n) (koszulSubmodule F G (n + k)) (mulXTwoPowHom n k)
    fun P hP ↦ by
      change P.val * X 2 ^ k ∈ Ideal.span {F, G}; exact Ideal.mul_mem_right (X 2 ^ k) _ hP

private lemma restrictCoordZero_rename_succAbove (i : Fin 3) (q : MvPolynomial (Fin 2) K) :
    TauCeti.restrictCoordZero i (rename i.succAbove q) = q := by
  change ((TauCeti.restrictCoordZero (R := K) i).comp (rename i.succAbove)) q = AlgHom.id K _ q
  congr 1; ext j; simp [TauCeti.restrictCoordZero_def]

private lemma mulXTwoKoszul_surjective [IsAlgClosed K] {d e : ℕ}
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (hinf : F.projectiveZeroSet K ∩ G.projectiveZeroSet K ∩
      (X (2 : Fin 3) : MvPolynomial (Fin 3) K).projectiveZeroSet K = ∅) :
    ∃ N₀ : ℕ, ∀ m : ℕ, N₀ ≤ m → d + e ≤ m + 1 →
      Function.Surjective (mulXTwoKoszul F G m) := by
  let F₀ := TauCeti.restrictCoordZero 2 F
  let G₀ := TauCeti.restrictCoordZero 2 G
  have hz : zeroLocus K (Ideal.span {F₀, G₀}) ⊆ {(0 : Fin 2 → K)} := by
    intro x hx
    rw [Set.mem_singleton_iff]
    by_contra hx0
    let v : Fin 3 → K := Fin.insertNth 2 0 x
    have hv0 : v ≠ 0 := fun h ↦ hx0 (_root_.funext fun j ↦ by
      have := congrFun h (Fin.succAbove 2 j)
      simpa [v] using this)
    have hev (P : MvPolynomial (Fin 3) K) :
        eval x (TauCeti.restrictCoordZero 2 P) = aeval v P := by
      change eval x (aeval (Fin.insertNth 2 (0 : MvPolynomial (Fin 2) K) X) P) = aeval v P
      rw [← aeval_eq_eval]
      change ((aeval x).comp (aeval (Fin.insertNth 2 (0 : MvPolynomial (Fin 2) K) X))) P = aeval v P
      congr 1; ext j
      refine Fin.succAboveCases 2 ?_ (fun k ↦ ?_) j <;> simp [v]
    have hF0 : aeval v F = 0 := by
      rw [← hev, ← aeval_eq_eval]
      exact hx F₀ (Ideal.subset_span (Set.mem_insert _ _))
    have hG0 : aeval v G = 0 := by
      rw [← hev, ← aeval_eq_eval]
      exact hx G₀ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hX2 : aeval v (X (2 : Fin 3) : MvPolynomial (Fin 3) K) = 0 := by simp [v]
    have hmem : Projectivization.mk K v hv0 ∈
        F.projectiveZeroSet K ∩ G.projectiveZeroSet K ∩
          (X (2 : Fin 3) : MvPolynomial (Fin 3) K).projectiveZeroSet K :=
      ⟨⟨(hF.mem_projectiveZeroSet_mk_iff hv0).mpr hF0,
        (hG.mem_projectiveZeroSet_mk_iff hv0).mpr hG0⟩,
       ((isHomogeneous_X K (2 : Fin 3)).mem_projectiveZeroSet_mk_iff hv0).mpr hX2⟩
    rw [hinf] at hmem
    exact hmem
  have hrad (j : Fin 2) : (X j : MvPolynomial (Fin 2) K) ∈ (Ideal.span {F₀, G₀}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro x hx
    rw [hz hx]
    simp
  obtain ⟨k₀, hk₀⟩ := hrad 0
  obtain ⟨k₁, hk₁⟩ := hrad 1
  refine ⟨k₀ + k₁, fun m hm hde q ↦ ?_⟩
  obtain ⟨⟨P, hP⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hP0_mem : TauCeti.restrictCoordZero 2 P ∈ Ideal.span {F₀, G₀} := by
    have hPm : (TauCeti.restrictCoordZero 2 P).IsHomogeneous (m + 1) :=
      ((mem_homogeneousSubmodule (m + 1) P).mp hP).restrictCoordZero 2
    rw [(TauCeti.restrictCoordZero 2 P).as_sum]
    refine sum_mem fun s hs ↦ ?_
    have hdeg : s 0 + s 1 = m + 1 := by
      have := hPm (mem_support_iff.mp hs)
      simpa [Finsupp.degree, Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have hmon : monomial s ((TauCeti.restrictCoordZero 2 P).coeff s) =
        C ((TauCeti.restrictCoordZero 2 P).coeff s) * (X 0 ^ s 0 * X 1 ^ s 1) := by
      rw [monomial_eq,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_two]
    rw [hmon]
    refine Ideal.mul_mem_left _ _ ?_
    rcases le_or_gt k₀ (s 0) with h0 | h0
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h0
      rw [ht, pow_add, mul_assoc]
      exact Ideal.mul_mem_right _ _ hk₀
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show k₁ ≤ s 1 by omega)
      rw [ht, pow_add, mul_left_comm]
      exact Ideal.mul_mem_right _ _ hk₁
  obtain ⟨A₀, B₀, hAB₀⟩ := Ideal.mem_span_pair.mp hP0_mem
  have hhom₀ := congrArg (homogeneousComponent (m + 1)) hAB₀.symm
  rw [homogeneousComponent_eq_self
      (((mem_homogeneousSubmodule (m + 1) P).mp hP).restrictCoordZero 2),
    map_add, (hF.restrictCoordZero 2).homogeneousComponent_mul_right A₀ (m + 1),
    (hG.restrictCoordZero 2).homogeneousComponent_mul_right B₀ (m + 1)] at hhom₀
  simp only [show d ≤ m + 1 by omega, show e ≤ m + 1 by omega, ↓reduceIte] at hhom₀
  let A : MvPolynomial (Fin 3) K := rename (Fin.succAbove 2) (homogeneousComponent (m + 1 - d) A₀)
  let B : MvPolynomial (Fin 3) K := rename (Fin.succAbove 2) (homogeneousComponent (m + 1 - e) B₀)
  let H : MvPolynomial (Fin 3) K := A * F + B * G
  have hH_hom : H.IsHomogeneous (m + 1) := by
    have hA_hom : (A * F).IsHomogeneous (m + 1) := by
      have hA₀ : (homogeneousComponent (m + 1 - d) A₀).IsHomogeneous (m + 1 - d) :=
        homogeneousComponent_isHomogeneous (m + 1 - d) A₀
      have hA : A.IsHomogeneous (m + 1 - d) :=
        hA₀.rename_isHomogeneous (f := Fin.succAbove (2 : Fin 3))
      have := hA.mul hF
      rwa [Nat.sub_add_cancel (by omega)] at this
    have hB_hom : (B * G).IsHomogeneous (m + 1) := by
      have hB₀ : (homogeneousComponent (m + 1 - e) B₀).IsHomogeneous (m + 1 - e) :=
        homogeneousComponent_isHomogeneous (m + 1 - e) B₀
      have hB : B.IsHomogeneous (m + 1 - e) :=
        hB₀.rename_isHomogeneous (f := Fin.succAbove (2 : Fin 3))
      have := hB.mul hG
      rwa [Nat.sub_add_cancel (by omega)] at this
    exact hA_hom.add hB_hom
  have hH_mem : H ∈ Ideal.span {F, G} := Ideal.mem_span_pair.mpr ⟨A, B, rfl⟩
  have hres : TauCeti.restrictCoordZero 2 (P - H) = 0 := by
    rw [map_sub, sub_eq_zero, map_add, map_mul, map_mul,
      restrictCoordZero_rename_succAbove, restrictCoordZero_rename_succAbove]
    exact hhom₀
  obtain ⟨Q₀, hQ₀⟩ := (TauCeti.restrictCoordZero_eq_zero_iff_X_dvd 2 (P - H)).mp hres
  have hQ_mem : Q₀ ∈ homogeneousSubmodule (Fin 3) K m := by
    rw [mem_homogeneousSubmodule]
    rcases eq_or_ne Q₀ 0 with rfl | hQ₀0
    · exact isHomogeneous_zero _ _ m
    · have hPH_ne : X 2 * Q₀ ≠ 0 := mul_ne_zero (X_ne_zero 2) hQ₀0
      have hPH_hom : (X 2 * Q₀).IsHomogeneous (m + 1) := by
        rw [← hQ₀]; exact ((mem_homogeneousSubmodule (m + 1) P).mp hP).sub hH_hom
      have hQ_hom : Q₀.IsHomogeneous Q₀.totalDegree := hPH_hom.of_mul_right (X_ne_zero 2)
      have htot := totalDegree_mul_of_isDomain (X_ne_zero (2 : Fin 3) (R := K)) hQ₀0
      rw [hPH_hom.totalDegree hPH_ne, totalDegree_X] at htot
      rwa [show Q₀.totalDegree = m by omega] at hQ_hom
  refine ⟨Submodule.Quotient.mk ⟨Q₀, hQ_mem⟩, ?_⟩
  change Submodule.Quotient.mk (p := koszulSubmodule F G (m + 1)) ⟨Q₀ * X 2, _⟩ =
    Submodule.Quotient.mk ⟨P, hP⟩
  rw [Submodule.Quotient.eq]
  change Q₀ * X 2 - P ∈ Ideal.span {F, G}
  rw [show Q₀ * X 2 - P = -H by linear_combination mul_comm Q₀ (X 2) - hQ₀]
  exact (Ideal.span {F, G}).neg_mem hH_mem

private def homogenizeTo (N : ℕ) (p : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 3) K :=
  ∑ s ∈ p.support, C (p.coeff s) * X 0 ^ s 0 * X 1 ^ s 1 * X 2 ^ (N - s 0 - s 1)

private lemma homogenizeTo_isHomogeneous {N : ℕ} {p : MvPolynomial (Fin 2) K}
    (hp : p.totalDegree ≤ N) : (homogenizeTo N p).IsHomogeneous N := by
  refine IsHomogeneous.sum p.support _ N fun s hs ↦ ?_
  have hdeg : s 0 + s 1 ≤ N := by
    have := (le_totalDegree hs).trans hp
    simpa [Finsupp.degree, Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  have h1 := ((isHomogeneous_C (Fin 3) (p.coeff s)).mul (isHomogeneous_X_pow (R := K) 0 (s 0))).mul
    (isHomogeneous_X_pow (R := K) 1 (s 1))
  have h2 := h1.mul (isHomogeneous_X_pow (R := K) 2 (N - s 0 - s 1))
  rwa [show 0 + s 0 + s 1 + (N - s 0 - s 1) = N by omega] at h2

private lemma dehomogenize_two_homogenizeTo (N : ℕ) (p : MvPolynomial (Fin 2) K) :
    TauCeti.dehomogenize (2 : Fin 3) (homogenizeTo N p) = p := by
  classical
  have hdehom_C (c : K) : TauCeti.dehomogenize (R := K) (2 : Fin 3) (C c) = C c := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
  rw [homogenizeTo, map_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [map_mul, map_pow, hdehom_C, TauCeti.dehomogenize_X,
    show Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) K) 2 1 X 0 = X 0 from rfl,
    show Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) K) 2 1 X 1 = X 1 from rfl,
    show Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) K) 2 1 X 2 = 1 from rfl,
    one_pow, mul_one]
  rw [monomial_eq,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_two, mul_assoc]

/-- **Homogeneous Coordinate Ring Quotient Dimension**: over an algebraically closed field `K`,
if `F, G : MvPolynomial (Fin 3) K` are relatively prime homogeneous polynomials of positive degrees
`d, e` with no common zeros on the line at infinity `X 2 = 0`, then
`Module.finrank K (MvPolynomial (Fin 2) K ⧸ Ideal.span {dehomogenize 2 F, dehomogenize 2 G}) =
d * e`. -/
theorem finrank_quotient_span_pair_dehomogenize_eq_mul [IsAlgClosed K] {d e : ℕ}
    (hd : 0 < d) (he : 0 < e) {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d)
    (hG : G.IsHomogeneous e) (hFG : IsRelPrime F G)
    (hinf : F.projectiveZeroSet K ∩ G.projectiveZeroSet K ∩
      (X (2 : Fin 3) : MvPolynomial (Fin 3) K).projectiveZeroSet K = ∅) :
    Module.finrank K
        (MvPolynomial (Fin 2) K ⧸
          Ideal.span {TauCeti.dehomogenize 2 F, TauCeti.dehomogenize 2 G}) =
      d * e := by
  classical
  let f := TauCeti.dehomogenize 2 F
  let g := TauCeti.dehomogenize 2 G
  obtain ⟨N₀, hN₀⟩ := mulXTwoKoszul_surjective hF hG hinf
  set n := max N₀ (d + e)
  have stepBij (m : ℕ) (hm : n ≤ m) : Function.Bijective (mulXTwoKoszul F G m) := by
    have hsurj := hN₀ m (le_trans (le_max_left _ _) hm) (by have := le_max_right N₀ (d + e); omega)
    have hr_m := finrank_koszulQuot_eq_mul (n := m) hd he (le_trans (le_max_right _ _) hm) hF hG hFG
    have hr_m1 := finrank_koszulQuot_eq_mul (n := m + 1) hd he
      (by have := le_trans (le_max_right _ _) hm; omega) hF hG hFG
    have : Module.Finite K (koszulQuot F G m) := inferInstance
    have : Module.Finite K (koszulQuot F G (m + 1)) := inferInstance
    refine ⟨?_, hsurj⟩
    have hrank := LinearMap.finrank_range_add_finrank_ker (mulXTwoKoszul F G m)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hr_m, hr_m1] at hrank
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have powBij : ∀ k : ℕ, Function.Bijective (mulXTwoPowKoszul F G n k) := by
    intro k
    induction k with
    | zero =>
      have hid : mulXTwoPowKoszul F G n 0 = LinearMap.id := by
        ext ⟨P, hP⟩
        rw [LinearMap.comp_apply, Submodule.mkQ_apply, mulXTwoPowKoszul, Submodule.mapQ_apply,
          LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply]
        congr 1
        apply Subtype.ext
        change P * X 2 ^ 0 = P
        simp
      rw [hid]
      exact Function.bijective_id
    | succ k ih =>
      have hcomp : mulXTwoPowKoszul F G n (k + 1) =
          (mulXTwoKoszul F G (n + k)).comp (mulXTwoPowKoszul F G n k) := by
        ext ⟨P, hP⟩
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply, mulXTwoPowKoszul, mulXTwoKoszul,
          Submodule.mapQ_apply]
        congr 1
        apply Subtype.ext
        change P * X 2 ^ (k + 1) = P * X 2 ^ k * X 2
        rw [pow_succ, mul_assoc]
      rw [hcomp]
      exact (stepBij (n + k) (by omega)).comp ih
  let ψBase : homogeneousSubmodule (Fin 3) K n →ₗ[K] MvPolynomial (Fin 2) K ⧸ Ideal.span {f, g} :=
    (Ideal.Quotient.mkₐ K (Ideal.span {f, g})).toLinearMap.comp
      ((TauCeti.dehomogenize (R := K) 2).toLinearMap.comp
        (homogeneousSubmodule (Fin 3) K n).subtype)
  have hker_ψBase : koszulSubmodule F G n ≤ LinearMap.ker ψBase := by
    intro ⟨P, _⟩ hP
    obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.mp (hP : P ∈ Ideal.span {F, G})
    change A * F + B * G = P at hAB
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk (Ideal.span {f, g}) (TauCeti.dehomogenize 2 P) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hAB, map_add, map_mul, map_mul]
    exact Ideal.mem_span_pair.mpr ⟨TauCeti.dehomogenize 2 A, TauCeti.dehomogenize 2 B, rfl⟩
  let ψ : koszulQuot F G n →ₗ[K] MvPolynomial (Fin 2) K ⧸ Ideal.span {f, g} :=
    Submodule.liftQ (koszulSubmodule F G n) ψBase hker_ψBase
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨⟨P, hP⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hmem : TauCeti.dehomogenize 2 P ∈ Ideal.span {f, g} := by
      change Ideal.Quotient.mk (Ideal.span {f, g}) (TauCeti.dehomogenize 2 P) = 0 at hq
      exact Ideal.Quotient.eq_zero_iff_mem.mp hq
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hmem
    set N := max n (max (a.totalDegree + d) (b.totalDegree + e))
    set k := N - n
    have hnN : n + k = N := Nat.add_sub_cancel' (le_max_left _ _)
    let A := homogenizeTo (N - d) a
    let B := homogenizeTo (N - e) b
    have hAF_hom : (A * F).IsHomogeneous N := by
      have := (homogenizeTo_isHomogeneous (N := N - d) (p := a) (by omega)).mul hF
      rwa [Nat.sub_add_cancel (by omega)] at this
    have hBG_hom : (B * G).IsHomogeneous N := by
      have := (homogenizeTo_isHomogeneous (N := N - e) (p := b) (by omega)).mul hG
      rwa [Nat.sub_add_cancel (by omega)] at this
    have hPX_hom : (P * X 2 ^ k).IsHomogeneous N := by
      have := ((mem_homogeneousSubmodule n P).mp hP).mul (isHomogeneous_X_pow (R := K) 2 k)
      rwa [hnN] at this
    have hdehom_eq :
        TauCeti.dehomogenize 2 (P * X 2 ^ k) = TauCeti.dehomogenize 2 (A * F + B * G) := by
      rw [map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_pow, mul_one,
        ← hab, map_add, map_mul, map_mul, dehomogenize_two_homogenizeTo,
        dehomogenize_two_homogenizeTo]
    have hEq := TauCeti.dehomogenize_injOn 2 N hPX_hom (hAF_hom.add hBG_hom) hdehom_eq
    have hpow0 : mulXTwoPowKoszul F G n k (Submodule.Quotient.mk ⟨P, hP⟩) = 0 := by
      rw [mulXTwoPowKoszul, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
      change P * X 2 ^ k ∈ Ideal.span {F, G}
      rw [hEq]
      exact Ideal.mem_span_pair.mpr ⟨A, B, rfl⟩
    exact (powBij k).1 (hpow0.trans (map_zero _).symm)
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    set M := max n q.totalDegree
    set k := M - n
    have hnM : n + k = M := Nat.add_sub_cancel' (le_max_left _ _)
    let Q := homogenizeTo M q
    have hQ_mem : Q ∈ homogeneousSubmodule (Fin 3) K (n + k) :=
      (mem_homogeneousSubmodule (n + k) Q).mpr
        (hnM ▸ homogenizeTo_isHomogeneous (N := M) (p := q) (le_max_right _ _))
    obtain ⟨x, hx⟩ := (powBij k).2 (Submodule.Quotient.mk ⟨Q, hQ_mem⟩)
    obtain ⟨⟨P, hP⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨Submodule.Quotient.mk ⟨P, hP⟩, ?_⟩
    have hsub : P * X 2 ^ k - Q ∈ Ideal.span {F, G} := by
      rw [mulXTwoPowKoszul, Submodule.mapQ_apply, Submodule.Quotient.eq] at hx
      exact hx
    have hdehom_mem : TauCeti.dehomogenize 2 P - q ∈ Ideal.span {f, g} := by
      obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.mp hsub
      have hmap := congrArg (TauCeti.dehomogenize 2) hAB
      rw [map_sub, map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_pow,
        mul_one, dehomogenize_two_homogenizeTo, map_add, map_mul, map_mul] at hmap
      exact Ideal.mem_span_pair.mpr ⟨TauCeti.dehomogenize 2 A, TauCeti.dehomogenize 2 B, hmap⟩
    change Ideal.Quotient.mk (Ideal.span {f, g}) (TauCeti.dehomogenize 2 P) =
      Ideal.Quotient.mk (Ideal.span {f, g}) q
    exact Ideal.Quotient.eq.mpr hdehom_mem
  let eKoszul : koszulQuot F G n ≃ₗ[K] (MvPolynomial (Fin 2) K ⧸ Ideal.span {f, g}) :=
    LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  exact eKoszul.finrank_eq.symm.trans (finrank_koszulQuot_eq_mul hd he (le_max_right _ _) hF hG hFG)

end GradedKoszul

/-! ### 3. Projective Plane Bézout Theorem -/

section ProjectiveBezout
variable {K : Type*} [Field K]

private lemma exists_linearForm_ne_zero_on_finset [Infinite K]
    (S : Finset (Projectivization K (Fin 3 → K))) :
    ∃ a : Fin 2 → K, ∀ P ∈ S, a 0 * P.rep 0 + a 1 * P.rep 1 + P.rep 2 ≠ 0 := by
  let H_prod : MvPolynomial (Fin 2) K :=
    ∏ P ∈ S, (C (P.rep 0) * X 0 + C (P.rep 1) * X 1 + C (P.rep 2))
  have hH_ne : H_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun P _ h0 ↦ P.rep_ne_zero <| by
    have hc2 : P.rep 2 = 0 := by simpa using congrArg (eval ![0, 0]) h0
    have hc0 : P.rep 0 = 0 := by simpa [hc2] using congrArg (eval ![1, 0]) h0
    have hc1 : P.rep 1 = 0 := by simpa [hc2] using congrArg (eval ![0, 1]) h0
    exact _root_.funext fun i ↦ by fin_cases i <;> assumption
  have hex : ∃ a : Fin 2 → K, eval a H_prod ≠ 0 := by
    by_contra! hall
    exact hH_ne (MvPolynomial.funext fun a ↦ by simp [hall a])
  obtain ⟨a, ha⟩ := hex
  exact ⟨a, fun P hP hP0 ↦ ha (map_prod (eval a) _ _ ▸
    Finset.prod_eq_zero hP (by simpa [mul_comm] using hP0))⟩

private lemma projectiveZeroSet_empty_of_isHomogeneous_zero {m : ℕ} (hm : m = 0)
    {H : MvPolynomial (Fin 3) K} (hH : H.IsHomogeneous m) (hH0 : H ≠ 0) :
    H.projectiveZeroSet K = ∅ := by
  subst hm
  have htot : H.totalDegree = 0 := hH.totalDegree hH0
  have hc := totalDegree_eq_zero_iff_eq_C.mp htot
  have hc0 : H.coeff 0 ≠ 0 := fun h0 ↦ hH0 (by rw [hc, h0, map_zero])
  rw [hc]
  exact projectiveZeroSet_C_of_ne_zero K (by simpa using hc0)

/-- **Plane Bézout Theorem (finset-sum form)**: over an algebraically closed field `K`, for
relatively prime homogeneous polynomials `F, G : MvPolynomial (Fin 3) K` of degrees `d, e` with
common projective zero finset `S`, `∑ P ∈ S, projIntersectionMult K P F G = d * e`. -/
theorem projective_bezout_sum [IsAlgClosed K] {d e : ℕ} {F G : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e) (hFG : IsRelPrime F G)
    (S : Finset (Projectivization K (Fin 3 → K)))
    (hS : ∀ P, P ∈ S ↔ P ∈ F.projectiveZeroSet K ∩ G.projectiveZeroSet K) :
    ∑ P ∈ S, projIntersectionMult K P F G = d * e := by
  classical
  by_cases hde : d = 0 ∨ e = 0
  · have hinter_empty : F.projectiveZeroSet K ∩ G.projectiveZeroSet K = ∅ := by
      rcases hde with rfl | rfl
      · rcases eq_or_ne F 0 with rfl | hF0
        · obtain ⟨u, rfl⟩ := isRelPrime_zero_left.mp hFG
          have hG0 : (u : MvPolynomial (Fin 3) K) ≠ 0 := u.ne_zero
          have hmul := totalDegree_mul_of_isDomain u.ne_zero (u⁻¹).ne_zero
          rw [Units.mul_inv, totalDegree_one] at hmul
          have hu_eq := totalDegree_eq_zero_iff_eq_C.mp
            (by omega : (u : MvPolynomial (Fin 3) K).totalDegree = 0)
          have hc0 : (u : MvPolynomial (Fin 3) K).coeff 0 ≠ 0 := fun h0 ↦
            hG0 (by rw [hu_eq, h0, map_zero])
          rw [hu_eq, projectiveZeroSet_C_of_ne_zero K (by simpa using hc0), Set.inter_empty]
        · rw [projectiveZeroSet_empty_of_isHomogeneous_zero rfl hF hF0, Set.empty_inter]
      · rcases eq_or_ne G 0 with rfl | hG0
        · obtain ⟨u, rfl⟩ := isRelPrime_zero_right.mp hFG
          have hF0 : (u : MvPolynomial (Fin 3) K) ≠ 0 := u.ne_zero
          have hmul := totalDegree_mul_of_isDomain u.ne_zero (u⁻¹).ne_zero
          rw [Units.mul_inv, totalDegree_one] at hmul
          have hu_eq := totalDegree_eq_zero_iff_eq_C.mp
            (by omega : (u : MvPolynomial (Fin 3) K).totalDegree = 0)
          have hc0 : (u : MvPolynomial (Fin 3) K).coeff 0 ≠ 0 := fun h0 ↦
            hF0 (by rw [hu_eq, h0, map_zero])
          rw [hu_eq, projectiveZeroSet_C_of_ne_zero K (by simpa using hc0), Set.empty_inter]
        · rw [projectiveZeroSet_empty_of_isHomogeneous_zero rfl hG hG0, Set.inter_empty]
    have hS_empty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦ by
      have hmem := (hS P).mp hP
      rw [hinter_empty] at hmem
      exact hmem
    rw [hS_empty, Finset.sum_empty]
    rcases hde with rfl | rfl <;> simp
  push Not at hde
  have hd : 0 < d := Nat.pos_of_ne_zero hde.1
  have he : 0 < e := Nat.pos_of_ne_zero hde.2
  obtain ⟨a, ha⟩ := exists_linearForm_ne_zero_on_finset S
  let M_mat : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-a 0, -a 1, 1]]
  let Minv_mat : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![a 0, a 1, 1]]
  have hM_inv : M_mat * Minv_mat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M_mat, Minv_mat, Matrix.mul_apply, Fin.sum_univ_three]
  have hMinv_M : Minv_mat * M_mat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M_mat, Minv_mat, Matrix.mul_apply, Fin.sum_univ_three]
  let M : Matrix.GeneralLinearGroup (Fin 3) K := ⟨M_mat, Minv_mat, hM_inv, hMinv_M⟩
  let eSubst : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K :=
    AlgEquiv.ofAlgHom (linearSubst M_mat) (linearSubst Minv_mat)
      (algHom_ext fun i ↦ by
        rw [AlgHom.comp_apply, ← linearSubst_mul_apply, hMinv_M, linearSubst_one, AlgHom.id_apply])
      (algHom_ext fun i ↦ by
        rw [AlgHom.comp_apply, ← linearSubst_mul_apply, hM_inv, linearSubst_one, AlgHom.id_apply])
  let F' := linearSubst M_mat F
  let G' := linearSubst M_mat G
  have hF' : F'.IsHomogeneous d := hF.linearSubst M_mat
  have hG' : G'.IsHomogeneous e := hG.linearSubst M_mat
  have hFG' : IsRelPrime F' G' := fun D hDF hDG ↦ by
    have hDF' : eSubst.symm D ∣ F := by
      have h := map_dvd eSubst.symm.toRingHom hDF
      change eSubst.symm D ∣ linearSubst Minv_mat (linearSubst M_mat F) at h
      rwa [← linearSubst_mul_apply, hM_inv, linearSubst_one, AlgHom.id_apply] at h
    have hDG' : eSubst.symm D ∣ G := by
      have h := map_dvd eSubst.symm.toRingHom hDG
      change eSubst.symm D ∣ linearSubst Minv_mat (linearSubst M_mat G) at h
      rwa [← linearSubst_mul_apply, hM_inv, linearSubst_one, AlgHom.id_apply] at h
    exact eSubst.apply_symm_apply D ▸ (hFG hDF' hDG').map eSubst.toRingHom
  have hinv_symm : ∀ Q : Projectivization K (Fin 3 → K),
      generalLinearProjectivizationEquiv K M⁻¹ Q =
        (generalLinearProjectivizationEquiv K M).symm Q := fun Q ↦ by
    induction Q using Projectivization.ind with | h v hv =>
      exact (generalLinearProjectivizationEquiv_symm_mk K M hv).symm
  have hinf : F'.projectiveZeroSet K ∩ G'.projectiveZeroSet K ∩
      (X (2 : Fin 3) : MvPolynomial (Fin 3) K).projectiveZeroSet K = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro Q ⟨⟨hQF', hQG'⟩, hQX2⟩
    let P := generalLinearProjectivizationEquiv K M Q
    have hPF : P ∈ F.projectiveZeroSet K :=
        (projectiveZeroSetLinearSubstEquiv K M F ⟨Q, hQF'⟩).property
    have hPG : P ∈ G.projectiveZeroSet K :=
        (projectiveZeroSetLinearSubstEquiv K M G ⟨Q, hQG'⟩).property
    have hPS : P ∈ S := (hS P).mpr ⟨hPF, hPG⟩
    have hne : Minv_mat *ᵥ P.rep ≠ 0 := fun h0 ↦ P.rep_ne_zero <| by
      have h1 := congrArg (M_mat *ᵥ ·) h0
      rwa [Matrix.mulVec_mulVec, hM_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    have hQ_mk : Q = Projectivization.mk K (Minv_mat *ᵥ P.rep) hne := by
      have hsymm : Q = generalLinearProjectivizationEquiv K M⁻¹ P := by
        dsimp only [P]
        rw [hinv_symm, Equiv.symm_apply_apply]
      rw [hsymm]
      conv_lhs => rw [← P.mk_rep, generalLinearProjectivizationEquiv_mk]
      refine (Projectivization.mk_eq_mk_iff' K _ _ _ hne).mpr ⟨1, ?_⟩
      simp [M, Algebra.algebraMap_self]
    rw [hQ_mk, (isHomogeneous_X K (2 : Fin 3)).mem_projectiveZeroSet_mk_iff hne] at hQX2
    have hzero : a 0 * P.rep 0 + a 1 * P.rep 1 + P.rep 2 = 0 := by
      simpa [Minv_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hQX2
    exact ha P hPS hzero
  let S' : Finset (Projectivization K (Fin 3 → K)) :=
    S.image (generalLinearProjectivizationEquiv K M⁻¹)
  have hS' : ∀ Q, Q ∈ S' ↔ Q ∈ F'.projectiveZeroSet K ∩ G'.projectiveZeroSet K := fun Q ↦ by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨P, hPS, rfl⟩
      obtain ⟨hPF, hPG⟩ := (hS P).mp hPS
      exact ⟨((projectiveZeroSetLinearSubstEquiv K M F).symm ⟨P, hPF⟩).property,
        ((projectiveZeroSetLinearSubstEquiv K M G).symm ⟨P, hPG⟩).property⟩
    · rintro ⟨hQF', hQG'⟩
      refine ⟨generalLinearProjectivizationEquiv K M Q, (hS _).mpr
        ⟨(projectiveZeroSetLinearSubstEquiv K M F ⟨Q, hQF'⟩).property,
         (projectiveZeroSetLinearSubstEquiv K M G ⟨Q, hQG'⟩).property⟩, ?_⟩
      rw [hinv_symm, Equiv.symm_apply_apply]
  have hQ2 : ∀ Q ∈ S', Q.rep 2 ≠ 0 := fun Q hQ hQ0 ↦ by
    have hQX2 : Q ∈ (X (2 : Fin 3) : MvPolynomial (Fin 3) K).projectiveZeroSet K := by
      rw [(isHomogeneous_X K (2 : Fin 3)).mem_projectiveZeroSet_iff_aeval_rep]; simp [hQ0]
    have hmem : Q ∈ F'.projectiveZeroSet K ∩ G'.projectiveZeroSet K ∩
        (X (2 : Fin 3) : MvPolynomial (Fin 3) K).projectiveZeroSet K := ⟨(hS' Q).mp hQ, hQX2⟩
    rw [hinf] at hmem
    exact hmem
  have hsum1 : ∑ P ∈ S, projIntersectionMult K P F G =
      ∑ Q ∈ S', projIntersectionMult K Q F' G' := by
    rw [Finset.sum_image (fun P₁ _ P₂ _ h ↦ (generalLinearProjectivizationEquiv K M⁻¹).injective h)]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hM_id : generalLinearProjectivizationEquiv K M
        (generalLinearProjectivizationEquiv K M⁻¹ P) = P := by
      rw [hinv_symm, Equiv.apply_symm_apply]
    have hlin :=
      projIntersectionMult_linearSubst M (generalLinearProjectivizationEquiv K M⁻¹ P) hF hG
    rw [hM_id] at hlin
    exact hlin.symm
  let f' := TauCeti.dehomogenize 2 F'
  let g' := TauCeti.dehomogenize 2 G'
  have hinj_chart : Set.InjOn (projChartCoord 2) (S' : Set (Projectivization K (Fin 3 → K))) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hEq
    have h1 := Fin.insertNth_one_div_eq_inv_smul 2 Q₁.rep (hQ2 Q₁ hQ₁)
    have h2 := Fin.insertNth_one_div_eq_inv_smul 2 Q₂.rep (hQ2 Q₂ hQ₂)
    have hins : (fun j : Fin 2 ↦ Q₁.rep (Fin.succAbove 2 j) / Q₁.rep 2) =
        (fun j : Fin 2 ↦ Q₂.rep (Fin.succAbove 2 j) / Q₂.rep 2) := by
      simpa [projChartCoord_def] using hEq
    have hsm : (Q₁.rep 2)⁻¹ • Q₁.rep = (Q₂.rep 2)⁻¹ • Q₂.rep := h1.symm.trans (hins ▸ h2)
    rw [← Q₁.mk_rep, ← Q₂.mk_rep]
    refine (Projectivization.mk_eq_mk_iff' K _ _ Q₁.rep_ne_zero Q₂.rep_ne_zero).mpr
      ⟨Q₁.rep 2 * (Q₂.rep 2)⁻¹, ?_⟩
    have h3 := congrArg (Q₁.rep 2 • ·) hsm.symm
    rw [smul_smul, smul_smul, mul_inv_cancel₀ (hQ2 Q₁ hQ₁), one_smul] at h3
    exact h3
  let S_aff : Finset (Fin 2 → K) := S'.image (projChartCoord 2)
  have hS_aff : ∀ p : Fin 2 → K, p ∈ S_aff ↔ eval p f' = 0 ∧ eval p g' = 0 := fun p ↦ by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      obtain ⟨hQF', hQG'⟩ := (hS' Q).mp hQ
      have hQrep := hQ2 Q hQ
      refine ⟨?_, ?_⟩
      · rw [projChartCoord_def, TauCeti.eval_dehomogenize_div 2 hF' Q.rep hQrep,
          ← aeval_eq_eval, (hF'.mem_projectiveZeroSet_iff_aeval_rep Q).mp hQF', mul_zero]
      · rw [projChartCoord_def, TauCeti.eval_dehomogenize_div 2 hG' Q.rep hQrep,
          ← aeval_eq_eval, (hG'.mem_projectiveZeroSet_iff_aeval_rep Q).mp hQG', mul_zero]
    · rintro ⟨hf'p, hg'p⟩
      let Q := Projectivization.mk K (Fin.insertNth (α := fun _ ↦ K) 2 1 p)
        (Fin.insertNth_one_ne_zero 2 p)
      have hQ_mem : Q ∈ S' := (hS' Q).mpr
        ⟨(hF'.mem_projectiveZeroSet_mk_iff _).mpr
            (by rw [← TauCeti.aeval_dehomogenize]; exact hf'p),
         (hG'.mem_projectiveZeroSet_mk_iff _).mpr
            (by rw [← TauCeti.aeval_dehomogenize]; exact hg'p)⟩
      refine ⟨Q, hQ_mem, ?_⟩
      rw [projChartCoord_mk 2 (Fin.insertNth_one_ne_zero 2 p)]
      ext j
      simp
  have hsum2 : ∑ Q ∈ S', projIntersectionMult K Q F' G' =
      ∑ p ∈ S_aff, affineIntersectionMult K p f' g' := by
    rw [Finset.sum_image hinj_chart]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    exact projIntersectionMult_eq_chart 2 (hQ2 Q hQ) hF' hG'
  rw [hsum1, hsum2,
    ← finrank_quotient_span_pair_eq_sum_affineIntersectionMult
      (isRelPrime_dehomogenize_of_isHomogeneous 2 hF' hG' hFG') S_aff hS_aff,
    finrank_quotient_span_pair_dehomogenize_eq_mul hd he hF' hG' hFG' hinf]

/-- **Plane Bézout Theorem (`finsum` form)**: over an algebraically closed field `K`, for
relatively prime homogeneous polynomials `F, G : MvPolynomial (Fin 3) K` of degrees `d` and `e`,
`∑ᶠ P : Projectivization K (Fin 3 → K), projIntersectionMult K P F G = d * e`. -/
theorem projective_bezout [IsAlgClosed K] {d e : ℕ} {F G : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e) (hFG : IsRelPrime F G) :
    ∑ᶠ P : Projectivization K (Fin 3 → K), projIntersectionMult K P F G = d * e := by
  classical
  let hfin := hF.finite_inter_projectiveZeroSet K hG hFG
  let S := hfin.toFinset
  have hsupp : Function.support (fun P ↦ projIntersectionMult K P F G) ⊆ (S : Set _) := by
    intro P hP
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hnot
    exact hP (projIntersectionMult_eq_zero_of_notMem_inter hF hG hnot)
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  exact projective_bezout_sum hF hG hFG S fun P ↦ hfin.mem_toFinset

end ProjectiveBezout

/-! ### 4. Concrete witnesses over `AlgebraicClosure ℚ` -/

section Witnesses

/-- Over `K = AlgebraicClosure ℚ`, the coordinate lines `X 0` and `X 1` intersect solely at
`[0 : 0 : 1]` with multiplicity `1` and Bézout total `1 * 1 = 1`. -/
theorem projective_bezout_witness_lines :
    let K := AlgebraicClosure ℚ
    let P₀ : Projectivization K (Fin 3 → K) := Projectivization.mk K ![0, 0, 1] (by simp)
    projIntersectionMult K P₀ (X 0) (X 1) = 1 ∧
      ∑ᶠ P : Projectivization K (Fin 3 → K), projIntersectionMult K P (X 0) (X 1) = 1 := by
  intro K P₀
  have hX0_hom : (X (0 : Fin 3) : MvPolynomial (Fin 3) K).IsHomogeneous 1 := isHomogeneous_X K 0
  have hX1_hom : (X (1 : Fin 3) : MvPolynomial (Fin 3) K).IsHomogeneous 1 := isHomogeneous_X K 1
  have hX0_irr : Irreducible (X (0 : Fin 3) : MvPolynomial (Fin 3) K) :=
    irreducible_iff.mpr ⟨fun hu ↦ by
      have hm := totalDegree_mul_of_isDomain hu.unit.ne_zero (hu.unit⁻¹).ne_zero
      rw [Units.mul_inv, totalDegree_one, hu.unit_spec, totalDegree_X] at hm
      omega,
      fun a b hab ↦ by
        have hX0_ne : (X (0 : Fin 3) : MvPolynomial (Fin 3) K) ≠ 0 := X_ne_zero 0
        have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hX0_ne)
        have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hX0_ne)
        have hm := totalDegree_mul_of_isDomain ha0 hb0
        rw [← hab, totalDegree_X] at hm
        rcases show a.totalDegree = 0 ∨ b.totalDegree = 0 by omega with ha | hb
        · left
          have hC := totalDegree_eq_zero_iff_eq_C.mp ha
          exact hC ▸ (IsUnit.mk0 (a.coeff 0) fun hc0 ↦ ha0 (by rw [hC, hc0, map_zero])).map C
        · right
          have hC := totalDegree_eq_zero_iff_eq_C.mp hb
          exact hC ▸ (IsUnit.mk0 (b.coeff 0) fun hc0 ↦ hb0 (by rw [hC, hc0, map_zero])).map C⟩
  have hrel : IsRelPrime (X (0 : Fin 3) : MvPolynomial (Fin 3) K) (X 1) :=
    hX0_irr.dvd_or_isRelPrime.resolve_left fun ⟨q, hq⟩ ↦ by
      have hev := congrArg (eval (![(0 : K), 1, 0])) hq
      simp at hev
  constructor
  · rw [projIntersectionMult_mk_one 0 0 hX0_hom hX1_hom]
    have h0 : (![(0 : K), 0] : Fin 2 → K) = 0 := by ext i; fin_cases i <;> simp
    have hdx0 : TauCeti.dehomogenize (2 : Fin 3) (X 0 : MvPolynomial (Fin 3) K) = X 0 := by
      simp [show Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) K) 2 1 X 0 = X 0 from rfl]
    have hdx1 : TauCeti.dehomogenize (2 : Fin 3) (X 1 : MvPolynomial (Fin 3) K) = X 1 := by
      simp [show Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) K) 2 1 X 1 = X 1 from rfl]
    rw [h0, hdx0, hdx1]
    exact affineIntersectionMult_eq_one_of_jacobian_ne_zero (by simp) (by simp) (by simp [pderiv_X])
  · simpa using projective_bezout hX0_hom hX1_hom hrel

/-- Over `K = AlgebraicClosure ℚ`, the parabola `X 1 * X 2 - X 0 ^ 2` and its tangent line `X 1`
intersect at `[0 : 0 : 1]` with multiplicity `2` and Bézout total `2 * 1 = 2`. -/
theorem projective_bezout_witness_conic_line :
    let K := AlgebraicClosure ℚ
    let F : MvPolynomial (Fin 3) K := X 1 * X 2 - X 0 ^ 2
    let G : MvPolynomial (Fin 3) K := X 1
    let P₀ : Projectivization K (Fin 3 → K) := Projectivization.mk K ![0, 0, 1] (by simp)
    projIntersectionMult K P₀ F G = 2 ∧
      ∑ᶠ P : Projectivization K (Fin 3 → K), projIntersectionMult K P F G = 2 := by
  intro K F G P₀
  have hF_hom : F.IsHomogeneous 2 :=
    ((isHomogeneous_X K 1).mul (isHomogeneous_X K 2)).sub (isHomogeneous_X_pow (R := K) 0 2)
  have hG_hom : G.IsHomogeneous 1 := isHomogeneous_X K 1
  have hG_irr : Irreducible G := irreducible_iff.mpr ⟨fun hu ↦ by
      have hm := totalDegree_mul_of_isDomain hu.unit.ne_zero (hu.unit⁻¹).ne_zero
      rw [Units.mul_inv, totalDegree_one, hu.unit_spec, show G.totalDegree = 1 from totalDegree_X 1]
        at hm
      omega,
      fun a b hab ↦ by
        have hG_ne : G ≠ 0 := X_ne_zero 1
        have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hG_ne)
        have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hG_ne)
        have hm := totalDegree_mul_of_isDomain ha0 hb0
        rw [← hab, show G.totalDegree = 1 from totalDegree_X 1] at hm
        rcases show a.totalDegree = 0 ∨ b.totalDegree = 0 by omega with ha | hb
        · left
          have hC := totalDegree_eq_zero_iff_eq_C.mp ha
          exact hC ▸ (IsUnit.mk0 (a.coeff 0) fun hc0 ↦ ha0 (by rw [hC, hc0, map_zero])).map C
        · right
          have hC := totalDegree_eq_zero_iff_eq_C.mp hb
          exact hC ▸ (IsUnit.mk0 (b.coeff 0) fun hc0 ↦ hb0 (by rw [hC, hc0, map_zero])).map C⟩
  have hrel : IsRelPrime F G := (hG_irr.dvd_or_isRelPrime.resolve_left fun ⟨q, hq⟩ ↦ by
    have hev := congrArg (eval (![(1 : K), 0, 1])) hq
    simp [F, G] at hev).symm
  constructor
  · rw [projIntersectionMult_mk_one 0 0 hF_hom hG_hom]
    have h0 : (![(0 : K), 0] : Fin 2 → K) = 0 := by ext i; fin_cases i <;> simp
    have hdF : TauCeti.dehomogenize (2 : Fin 3) F = -(X 0 ^ 2 - X 1 ^ 1) := by
      simp [F, show Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) K) 2 1 X 0 = X 0 from rfl,
        show Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) K) 2 1 X 1 = X 1 from rfl]
    have hdG : TauCeti.dehomogenize (2 : Fin 3) G = X 1 := by
      simp [G, show Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) K) 2 1 X 1 = X 1 from rfl]
    have haev : aeval (![Polynomial.X ^ 1, Polynomial.X ^ 2] : Fin 2 → Polynomial K)
        (X 1 : MvPolynomial (Fin 2) K) = Polynomial.X ^ 2 := by simp
    rw [h0, hdF, hdG, affineIntersectionMult_neg_left,
      affineIntersectionMult_monomialBranch_eq_natTrailingDegree (by decide) (by decide)
        (by decide)]
    · rw [haev, Polynomial.natTrailingDegree_X_pow]
    · rw [haev]; exact pow_ne_zero 2 Polynomial.X_ne_zero
  · simpa using projective_bezout hF_hom hG_hom hrel

end Witnesses

end MvPolynomial
end
