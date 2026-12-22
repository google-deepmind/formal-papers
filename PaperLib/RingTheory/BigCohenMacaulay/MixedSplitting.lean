/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.BigCohenMacaulay.LocalReduction
import PaperLib.RingTheory.BigCohenMacaulay.ResiduePerfection
import PaperLib.RingTheory.BigCohenMacaulay.PerfectoidTower
import PaperLib.RingTheory.BigCohenMacaulay.AndreLemma
public import PaperLib.RingTheory.BigCohenMacaulay.FractionTower
import PaperLib.RingTheory.BigCohenMacaulay.MonicSplitting
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.Ideal.Quotient.Colon
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.WittVector.Quotient

/-!
# Mixed-Characteristic Direct Summand Theorem (André 2018)

This module completes the pure-proof under standard Lean axioms of **André's Direct Summand
Theorem**
(`DirectSummand.isLinearlySplit_of_finite`) by resolving the remaining mixed-characteristic
case `(R, 𝔪)` complete regular local of characteristic `0` with residue characteristic `p > 0`
and integral-domain finite extension `R ↪ S`.

## Proof architecture

1. **Primitive element & `p`-regular conductor** (`exists_primitive_minpoly_conductor`):
   Using Serre's `(R₁) + (S₂)` normality of regular rings, prime avoidance on associated primes
   of `R ⧸ (p)` (each of height `1`, hence a DVR upon localization), and the primitive element
   theorem over `FractionRing R`, produce `θ ∈ S`, monic `F := minpoly R θ`, and a conductor
   `(p : R) ^ a * g` with `g` regular on `R ⧸ (p)`.
2. **Perfectoid base and `p`-power root tower** (`exists_invert_g_perfectoid_with_mod_map`):
   Build the `p`-completely faithfully flat perfectoid tower `R → A₀ → A'` extracting `p`-th
   power roots of `g`, and for every `r ≥ 1` (`m := M * p ^ r`) construct the perfectoid extension
   `A' → A'_m` inverting `g` via `g * u₀ = (w.untilt) ^ m`, together with the comparison
   homomorphism `ψ : A'_m →+* C_∞ ⧸ (p) ^ M` built via `WittVector.ghostComponentModPPow`.
3. **Monic splitting & integral-closure bound** (`g_r_mul_varpi_mul_z_mem`):
   Split `F` in a `p`-completely faithfully flat perfectoid extension `A'_m → B_m` via
   `exists_perfectoid_root_of_monic`, extend `R[θ] → B_m` to `S → B_m[1/p]`, apply
   `untilt_mul_mem_of_isIntegral_away_p`, descend along `A'_m → B_m` modulo `p ^ M`, push along
   `ψ` to `C_∞`, and eliminate `X` at stage `k ≥ r` to obtain `g_r r * ϖ_k r * z ∈ J A'`.
4. **Krull intersection contradiction**
   (`isLinearlySplit_of_complete_mixedChar_perfectResidueField`):
   Flat base change along `R ⧸ (p ^ M) → A' ⧸ (p ^ M)` yields `g_r r * ϖ_k r ∈ 𝔪 A'`.
   Raising to the `p ^ r`-th power and faithfully flat descent modulo `p ^ (p ^ r)` puts
   `p * g ∈ ⋂_r 𝔪 ^ (p ^ r) = (0)`, contradicting `CharZero R`, `IsDomain R`, and `g ≠ 0`.
5. **Final assembly** (`DirectSummand.isLinearlySplit_of_finite`):
   Pass to a perfect residue field via `exists_faithfullyFlat_perfectResidueField` and plug into
   `isLinearlySplit_of_complete_mixedChar`.

## Main declarations

- `DirectSummand.isLinearlySplit_of_finite`: André's Direct Summand Theorem in Lean with standard
  axioms.
-/

public section

open Ideal IsLocalRing
open scoped nonZeroDivisors TensorProduct

universe u v

namespace DirectSummand

section Helpers

/-- For any nonempty list `x : List R` and any `k : ℕ`,
`(Ideal.ofList x) ^ (x.length * k) ≤ Ideal.ofList (x.map (· ^ k))`. -/
private lemma ofList_pow_le_ofList_map_pow {R : Type u} [CommSemiring R] :
    ∀ (x : List R), x ≠ [] → ∀ k : ℕ,
      (Ideal.ofList x) ^ (x.length * k) ≤ Ideal.ofList (x.map (· ^ k))
  | [], h, _ => (h rfl).elim
  | [a], _, k => by
    simp only [List.length_singleton, one_mul, List.map_singleton, Ideal.ofList_cons,
      Ideal.ofList_nil, sup_bot_eq, Ideal.span_singleton_pow]
    exact le_rfl
  | a :: b :: xs, _, k => by
    have htail : b :: xs ≠ [] := List.cons_ne_nil b xs
    have ih := ofList_pow_le_ofList_map_pow (b :: xs) htail k
    rw [List.length_cons, Nat.succ_mul, add_comm, List.map_cons, Ideal.ofList_cons a,
      Ideal.ofList_cons (a ^ k)]
    calc (Ideal.span {a} ⊔ Ideal.ofList (b :: xs)) ^ (k + (b :: xs).length * k)
        ≤ (Ideal.span {a}) ^ k ⊔ (Ideal.ofList (b :: xs)) ^ ((b :: xs).length * k) :=
          Ideal.sup_pow_add_le_pow_sup_pow
      _ ≤ Ideal.span {a ^ k} ⊔ Ideal.ofList ((b :: xs).map (· ^ k)) := by
          rw [Ideal.span_singleton_pow]
          exact sup_le le_sup_left (le_sup_of_le_right ih)

/-- Transitivity of `p`-complete faithful flatness along `R → A₀ → A'`. -/
private lemma faithfullyFlat_mod_p_pow_trans {R A₀ A' : Type u} [CommRing R] [CommRing A₀]
    [CommRing A'] [Algebra R A₀] [Algebra A₀ A'] [Algebra R A'] [IsScalarTower R A₀ A']
    {p : ℕ}
    (h1 : ∀ N : ℕ, Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)))
    (h2 : ∀ N : ℕ, Module.FaithfullyFlat (A₀ ⧸ Ideal.span {(p : A₀) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A'))) :
    ∀ N : ℕ, Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A')) := by
  intro N
  have hmap1 :
      (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀) = Ideal.span {(p : A₀) ^ N} := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  have hmap2 : (Ideal.span {(p : R) ^ N}).map (algebraMap R A') =
      (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A') := by
    rw [← hmap1, Ideal.map_map, ← IsScalarTower.algebraMap_eq R A₀ A']
  let e1 : (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)) ≃+*
      (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) := Ideal.quotEquivOfEq hmap1
  let e2 : (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) ≃+*
      (A' ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A')) := Ideal.quotEquivOfEq hmap2.symm
  let _ : Algebra (R ⧸ Ideal.span {(p : R) ^ N}) (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) :=
    (e1.toRingHom.comp (algebraMap _ _)).toAlgebra
  have h1' : Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) :=
    faithfullyFlat_of_ringEquiv (RingEquiv.refl _) e1 (fun _ ↦ rfl) (h1 N)
  let _ : Algebra (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) :=
    ((algebraMap (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) _).comp
      (algebraMap (R ⧸ Ideal.span {(p : R) ^ N}) _)).toAlgebra
  have : IsScalarTower (R ⧸ Ideal.span {(p : R) ^ N}) (A₀ ⧸ Ideal.span {(p : A₀) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have h12 : Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) :=
    Module.FaithfullyFlat.trans _ (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) _
  refine faithfullyFlat_of_ringEquiv (RingEquiv.refl _) e2 (fun r ↦ ?_) h12
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  change e2 (algebraMap (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) _
    (e1 (algebraMap (R ⧸ Ideal.span {(p : R) ^ N}) _ (Ideal.Quotient.mk _ x)))) = _
  have hstep1 : algebraMap (R ⧸ Ideal.span {(p : R) ^ N})
      (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)) (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (algebraMap R A₀ x) := by
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R (R ⧸ Ideal.span {(p : R) ^ N}),
      IsScalarTower.algebraMap_apply R A₀, Ideal.Quotient.algebraMap_eq]
  have hstep2 : e1 (Ideal.Quotient.mk _ (algebraMap R A₀ x)) =
      Ideal.Quotient.mk _ (algebraMap R A₀ x) := Ideal.quotEquivOfEq_mk hmap1 _
  have hstep3 : algebraMap (A₀ ⧸ Ideal.span {(p : A₀) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A'))
      (Ideal.Quotient.mk _ (algebraMap R A₀ x)) =
      Ideal.Quotient.mk _ (algebraMap R A' x) := by
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply A₀ (A₀ ⧸ Ideal.span {(p : A₀) ^ N}),
      IsScalarTower.algebraMap_apply A₀ A', Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R A₀ A']
  have hstep4 : algebraMap (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A'))
      (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap R A' x) := by
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R (R ⧸ Ideal.span {(p : R) ^ N}),
      IsScalarTower.algebraMap_apply R A', Ideal.Quotient.algebraMap_eq]
  rw [hstep1, hstep2, hstep3, RingEquiv.refl_apply, hstep4]
  exact Ideal.quotEquivOfEq_mk hmap2.symm _

end Helpers

/-! ### Step 1: Primitive Element and `p`-Regular Conductor -/

section PrimitiveConductor

/-- **Step 1 of André's Mixed-Characteristic Proof**: for a regular local ring `(R, 𝔪)` of
characteristic `0` with residue characteristic `p` and an injective module-finite integral domain
extension `R ↪ S`, there exist `θ ∈ S`, `g : R`, and `a : ℕ` such that `F := minpoly R θ` is
monic of degree `≥ 1` with `ker (aeval θ) = (F)`, `g` is regular on `R ⧸ (p)`, `g ≠ 0`, and
`(p ^ a * g) * S ⊆ R[θ]`. -/
theorem exists_primitive_minpoly_conductor {R S : Type u} [CommRing R]
    [IsRegularLocalRing R] [CharZero R] (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S)) :
    ∃ (θ : S) (g : R) (a : ℕ),
      (minpoly R θ).Monic ∧
      1 ≤ (minpoly R θ).natDegree ∧
      RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial R →+* S) =
        Ideal.span {minpoly R θ} ∧
      IsSMulRegular (R ⧸ Ideal.span {(p : R)}) g ∧
      g ≠ 0 ∧
      ∀ s : S, algebraMap R S ((p : R) ^ a * g) * s ∈ Algebra.adjoin R ({θ} : Set S) := by
  classical
  have : IsIntegrallyClosed R := TauCeti.IsRegularRing.isIntegrallyClosed R
  have : FaithfulSMul R S :=
    ⟨fun h ↦ hinj (by simpa only [Algebra.smul_def, mul_one] using h 1)⟩
  let K := FractionRing R
  let L := FractionRing S
  have : FaithfulSMul R L := inferInstance
  let _ : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  have hK_char0 : CharZero K :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have hRS_int : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  -- Clear any denominator in `L` into `R \ {0}` using integrality of `S` over `R`.
  have hclear_L : ∀ x : L, ∃ (s : S) (r : R), r ≠ 0 ∧
      x = algebraMap S L s / algebraMap R L r := by
    intro x
    obtain ⟨s, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := S) x
    have ht_int : IsIntegral R t := hRS_int.isIntegral t
    let q := minpoly R t
    have hq_ne : q ≠ 0 := minpoly.ne_zero ht_int
    have hq_c0 : q.coeff 0 ≠ 0 := by
      intro h0
      have hdvd : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr h0
      obtain ⟨q', hq'⟩ := hdvd
      have hq'_ne : q' ≠ 0 := fun h ↦ hq_ne (by rw [hq', h, mul_zero])
      have heval : t * Polynomial.aeval t q' = 0 := by
        have h1 : Polynomial.aeval t q = 0 := minpoly.aeval R t
        rw [hq', map_mul, Polynomial.aeval_X] at h1
        exact h1
      have hq'_zero : Polynomial.aeval t q' = 0 :=
        (mul_eq_zero.mp heval).resolve_left (nonZeroDivisors.ne_zero ht)
      have hq_dvd : q ∣ q' := (minpoly.isIntegrallyClosed_dvd_iff ht_int q').mp hq'_zero
      have hdeg_le : q.natDegree ≤ q'.natDegree := Polynomial.natDegree_le_of_dvd hq_dvd hq'_ne
      have hdeg_eq : q.natDegree = q'.natDegree + 1 := by
        rw [hq', Polynomial.natDegree_X_mul hq'_ne]
      omega
    obtain ⟨q', hq'⟩ :
        ∃ q' : Polynomial R, q = Polynomial.C (q.coeff 0) + Polynomial.X * q' := by
      refine ⟨q.divX, ?_⟩
      simpa only [add_comm] using (Polynomial.X_mul_divX_add q).symm
    have hmul_eq : t * (-Polynomial.aeval t q') = algebraMap R S (q.coeff 0) := by
      have h1 : Polynomial.aeval t q = 0 := minpoly.aeval R t
      rw [hq', map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at h1
      linear_combination -h1
    refine ⟨s * (-Polynomial.aeval t q'), q.coeff 0, hq_c0, ?_⟩
    have htL : algebraMap S L t ≠ 0 :=
      fun h ↦ nonZeroDivisors.ne_zero ht (IsFractionRing.injective S L (by rw [h, map_zero]))
    have hrL : algebraMap R L (q.coeff 0) ≠ 0 :=
      fun h ↦ hq_c0 (FaithfulSMul.algebraMap_injective R L (by rw [h, map_zero]))
    rw [div_eq_div_iff htL hrL, ← map_mul, mul_assoc, mul_comm (-Polynomial.aeval t q') t,
      hmul_eq, IsScalarTower.algebraMap_apply R S L, map_mul]
  -- `L` is finite-dimensional over `K`.
  have hKL_fin : Module.Finite K L := by
    obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R) (M := S)
    have hs_L : ∀ s : S,
        algebraMap S L s ∈ Submodule.span K (G.image (algebraMap S L) : Set L) := by
      intro s
      have hs_mem : s ∈ Submodule.span R (G : Set S) := hG ▸ Submodule.mem_top
      induction hs_mem using Submodule.span_induction with
      | mem g hg =>
        exact Submodule.subset_span (by rw [Finset.coe_image]; exact ⟨g, hg, rfl⟩)
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha =>
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R S L,
          IsScalarTower.algebraMap_apply R K L, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ ha
    refine Module.Finite.of_fg_top ⟨G.image (algebraMap S L), eq_top_iff.mpr fun x _ ↦ ?_⟩
    obtain ⟨s, r, hr, rfl⟩ := hclear_L x
    rw [div_eq_mul_inv, mul_comm, IsScalarTower.algebraMap_apply R K L, ← map_inv₀,
      ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hs_L s)
  have hKL_int : Algebra.IsIntegral K L := Algebra.IsIntegral.of_finite K L
  have hKL_sep : Algebra.IsSeparable K L := Algebra.IsSeparable.of_integral K L
  -- Primitive element `θ₀ ∈ L`, cleared to `θ ∈ S`.
  obtain ⟨θ₀, hθ₀⟩ := Field.exists_primitive_element K L
  obtain ⟨θ, r₀, hr₀, hθ₀_eq⟩ := hclear_L θ₀
  have hθ_gen : IntermediateField.adjoin K ({algebraMap S L θ} : Set L) = ⊤ := by
    rw [eq_top_iff, ← hθ₀, IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy, hθ₀_eq, div_eq_mul_inv, mul_comm,
      IsScalarTower.algebraMap_apply R K L, ← map_inv₀, ← Algebra.smul_def]
    exact Subalgebra.smul_mem _ (IntermediateField.subset_adjoin K _ rfl) _
  have hθ_int : IsIntegral R θ := hRS_int.isIntegral θ
  have hF_monic : (minpoly R θ).Monic := minpoly.monic hθ_int
  have hF_deg : 1 ≤ (minpoly R θ).natDegree := by
    by_contra hlt
    have h0 : (minpoly R θ).natDegree = 0 := by omega
    have h1 : minpoly R θ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF_monic h0
    have hzero := minpoly.aeval R θ
    rw [h1, map_one] at hzero
    exact one_ne_zero hzero
  have hF_ker : RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial R →+* S) =
      Ideal.span {minpoly R θ} := minpoly.ker_eval hθ_int
  -- Every `s ∈ S` has a nonzero `R`-multiplier landing in `R[θ]`.
  have hmult_adjoin : ∀ s : S, ∃ d : R, d ≠ 0 ∧
      algebraMap R S d * s ∈ Algebra.adjoin R ({θ} : Set S) := by
    intro s
    have hmem : algebraMap S L s ∈ Algebra.adjoin K ({algebraMap S L θ} : Set L) := by
      have h1 : algebraMap S L s ∈
          (IntermediateField.adjoin K ({algebraMap S L θ} : Set L)).toSubalgebra := by
        rw [hθ_gen]; trivial
      rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        fun _ _ ↦ (hKL_int.isIntegral _).isAlgebraic] at h1
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨Q, hQ⟩ := hmem
    have hcoeff : ∀ i : ℕ, ∃ (a b : R), b ≠ 0 ∧
        Q.coeff i = algebraMap R K a / algebraMap R K b := fun i ↦ by
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) (Q.coeff i)
      exact ⟨a, b, nonZeroDivisors.ne_zero hb, hab.symm⟩
    choose a b hb hQb using hcoeff
    let d : R := ∏ i ∈ Finset.range (Q.natDegree + 1), b i
    have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb i
    have hclear_i : ∀ i ∈ Finset.range (Q.natDegree + 1),
        ∃ c : R, algebraMap R K d * Q.coeff i = algebraMap R K c := fun i hi ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem b hi
      refine ⟨q * a i, ?_⟩
      have hbi : algebraMap R K (b i) ≠ 0 :=
        fun h ↦ hb i (IsFractionRing.injective R K (by rw [h, map_zero]))
      dsimp only [d]
      rw [hq, map_mul, hQb i, map_mul]
      have hcancel : algebraMap R K (b i) * algebraMap R K q *
          (algebraMap R K (a i) / algebraMap R K (b i)) =
          algebraMap R K q *
            (algebraMap R K (a i) / algebraMap R K (b i) * algebraMap R K (b i)) := by ring
      rw [hcancel, div_mul_cancel₀ _ hbi]
    choose c hc using fun i : Fin (Q.natDegree + 1) ↦ hclear_i i.val (Finset.mem_range.mpr i.isLt)
    let rhs : S := ∑ i : Fin (Q.natDegree + 1), algebraMap R S (c i) * θ ^ (i : ℕ)
    refine ⟨d, hd_ne, ?_⟩
    have heq : algebraMap R S d * s = rhs := by
      apply IsFractionRing.injective S L
      have hQ' : Polynomial.aeval (algebraMap S L θ) Q = algebraMap S L s := hQ
      rw [map_mul, ← IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R K L,
        ← hQ', Polynomial.aeval_eq_sum_range, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range,
        map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, hc i, map_mul, map_pow,
        ← IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply R S L]
    rw [heq]
    refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) _
  -- Conductor ideal `I_c` is nonzero, hence saturated conductor `I_∞` avoids all `Ass(R/(p))`.
  let I_c : Ideal R :=
    { carrier := { r : R | ∀ s : S, algebraMap R S r * s ∈ Algebra.adjoin R ({θ} : Set S) }
      add_mem' := fun {r₁ r₂} h₁ h₂ s ↦ by
        rw [map_add, add_mul]; exact Subalgebra.add_mem _ (h₁ s) (h₂ s)
      zero_mem' := fun s ↦ by rw [map_zero, zero_mul]; exact Subalgebra.zero_mem _
      smul_mem' := fun c {r} hr s ↦ by
        rw [smul_eq_mul, map_mul, mul_assoc]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) (hr s) }
  have hIc_nonzero : ∃ h₀ ∈ I_c, h₀ ≠ 0 := by
    obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := R) (M := S)
    choose d hd_ne hd_mem using hmult_adjoin
    refine ⟨∏ g ∈ G, d g, fun s ↦ ?_, Finset.prod_ne_zero_iff.mpr fun g _ ↦ hd_ne g⟩
    have hs : s ∈ Submodule.span R (G : Set S) := hG ▸ Submodule.mem_top
    induction hs using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem d hg
      rw [hq, map_mul, mul_comm (algebraMap R S (d g)), mul_assoc]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ q) (hd_mem g)
    | zero => rw [mul_zero]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Subalgebra.add_mem _ hx hy
    | smul c x _ hx =>
      rw [Algebra.smul_def, mul_left_comm]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) hx
  obtain ⟨h₀, hh₀_mem, hh₀_ne⟩ := hIc_nonzero
  let I_inf : Ideal R :=
    { carrier := { r : R | ∃ a : ℕ, (p : R) ^ a * r ∈ I_c }
      add_mem' := fun {r₁ r₂} ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ ↦ ⟨a₁ + a₂, by
        rw [mul_add]
        refine I_c.add_mem ?_ ?_
        · rw [pow_add, mul_comm ((p : R) ^ a₁), mul_assoc]; exact I_c.mul_mem_left _ h₁
        · rw [pow_add, mul_assoc]; exact I_c.mul_mem_left _ h₂⟩
      zero_mem' := ⟨0, by rw [mul_zero]; exact I_c.zero_mem⟩
      smul_mem' := fun c {r} ⟨a, ha⟩ ↦ ⟨a, by
        rw [smul_eq_mul, ← mul_assoc, mul_comm ((p : R) ^ a) c, mul_assoc]
        exact I_c.mul_mem_left c ha⟩ }
  have hp_ne : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp_nzd : (p : R) ∈ R⁰ := mem_nonZeroDivisors_of_ne_zero hp_ne
  have havoid : ∀ P ∈ associatedPrimes R (R ⧸ Ideal.span {(p : R)}), ¬ I_inf ≤ P := by
    intro P hPass hle
    have hPprime : P.IsPrime := hPass.isPrime
    obtain ⟨_, y, hPy⟩ := isAssociatedPrime_iff.mp hPass
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hPc : ∀ r, r ∈ P ↔ r * c ∈ Ideal.span {(p : R)} := fun r ↦ by
      rw [hPy, TauCeti.Ideal.Quotient.mem_colon_singleton_mk]
    have hPp : (p : R) ∈ P := (hPc p).mpr (Ideal.mem_span_singleton'.mpr ⟨c, mul_comm _ _⟩)
    let A := Localization.AtPrime P
    have hPht : P.height = 1 :=
      (IsRegularRing.satisfiesSerreS 2).height_eq_one_of_isAssociatedPrime_quotient_span_singleton
        hp_nzd hPass
    have : IsRegularLocalRing A :=
      Ring.satisfiesSerreR_iff.1 (IsRegularRing.satisfiesSerreR 1) P hPht.le
    have : IsDiscreteValuationRing A :=
      TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr <| by
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height P A, hPht, WithBot.coe_one]
    have hRP_inj : Function.Injective (algebraMap R A) :=
      IsLocalization.injective (M := P.primeCompl) A fun x hx ↦
        mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0.symm ▸ P.zero_mem)
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
    have hpA_ne : algebraMap R A (p : R) ≠ 0 :=
      fun h ↦ hp_ne (hRP_inj (by rw [h, map_zero]))
    have hh₀A_ne : algebraMap R A h₀ ≠ 0 :=
      fun h ↦ hh₀_ne (hRP_inj (by rw [h, map_zero]))
    obtain ⟨n₁, hn₁⟩ := IsDiscreteValuationRing.associated_pow_irreducible hpA_ne hϖ
    obtain ⟨n₂, hn₂⟩ := IsDiscreteValuationRing.associated_pow_irreducible hh₀A_ne hϖ
    have hn₁_pos : 1 ≤ n₁ := by
      by_contra h0
      have hn10 : n₁ = 0 := by omega
      rw [hn10, pow_zero] at hn₁
      have hp_unit : IsUnit (algebraMap R A (p : R)) := hn₁.symm.isUnit_iff.mp isUnit_one
      have hp_max : algebraMap R A (p : R) ∈ maximalIdeal A := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P A]
        exact Ideal.mem_map_of_mem _ hPp
      exact (IsLocalRing.notMem_maximalIdeal.mpr hp_unit) hp_max
    have hdvd : algebraMap R A h₀ ∣ algebraMap R A ((p : R) ^ n₂) := by
      rw [map_pow]
      have h1 : ϖ ^ (n₁ * n₂) ∣ algebraMap R A (p : R) ^ n₂ := by
        rw [pow_mul]
        exact pow_dvd_pow_of_dvd hn₁.symm.dvd n₂
      exact hn₂.dvd.trans ((pow_dvd_pow ϖ (Nat.le_mul_of_pos_left n₂ hn₁_pos)).trans h1)
    have hmemA : algebraMap R A ((p : R) ^ n₂) ∈ (Ideal.span {h₀}).map (algebraMap R A) := by
      rw [Ideal.map_span, Set.image_singleton]
      exact Ideal.mem_span_singleton.mpr hdvd
    obtain ⟨s, hs, hs_mem⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl A _ _).mp hmemA
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hs_mem
    have hs_inf : s ∈ I_inf := ⟨n₂, by
      rw [mul_comm, hq]
      exact I_c.mul_mem_right q hh₀_mem⟩
    exact hs (hle hs_inf)
  obtain ⟨g, hg_inf, hg_reg⟩ :=
    (Ideal.exists_mem_isSMulRegular_iff (M := R ⧸ Ideal.span {(p : R)}) I_inf).mpr havoid
  obtain ⟨a, ha⟩ := hg_inf
  have hp_mem_max : (p : R) ∈ maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  have hQ_nt : Nontrivial (R ⧸ Ideal.span {(p : R)}) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
      (Ideal.IsMaximal.ne_top inferInstance)
        (eq_top_iff.mpr (htop ▸ (Ideal.span_singleton_le_iff_mem _).mpr hp_mem_max))
  have hg_ne : g ≠ 0 := by
    intro h0
    have h01 : (0 : R ⧸ Ideal.span {(p : R)}) = 1 :=
      hg_reg (by dsimp only; rw [h0, zero_smul, zero_smul])
    exact zero_ne_one h01
  exact ⟨θ, g, a, hF_monic, hF_deg, hF_ker, hg_reg, hg_ne, ha⟩

end PrimitiveConductor

/-! ### Steps 4–5: Monic Splitting, Integral-Closure Bound, and Polynomial Elimination -/

section RootBoundElimination

/-- Abstract Steps 4–5a: given an integral perfectoid `A'`-algebra `A'_m` inverting `g` via
`g * u₀ = (w.untilt) ^ m` and a comparison map `ψ : A'_m →+* C ⧸ (p) ^ M` to an abstract ring
`C`, push `z ∈ J S` into
`ι_C ((w_k r).untilt * algebraMap R A' z) ∈ J.map (ι_C.comp (algebraMap R A'))`.
Keeping `C` abstract prevents Lean from unfolding `Ring.DirectLimit` alongside `WittVector`. -/
private theorem g_r_mul_varpi_mul_z_mem_abstract {p : ℕ} [Fact p.Prime] {R S A' A'_m C : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    [CommRing A'] [Algebra R A'] [TauCeti.Perfectoid.IsIntegralPerfectoid p A']
    [Fact ¬IsUnit (p : A')]
    {ξ : WittVector p (PreTilt A' p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A' p) = Ideal.span {ξ})
    {θ : S} {g : R} {a : ℕ}
    (hF_monic : (minpoly R θ).Monic) (hF_deg : 1 ≤ (minpoly R θ).natDegree)
    (hF_ker : RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial R →+* S) =
      Ideal.span {minpoly R θ})
    (hcond : ∀ s : S, algebraMap R S ((p : R) ^ a * g) * s ∈ Algebra.adjoin R ({θ} : Set S))
    {g_tilt : PreTilt A' p} (hg_tilt : g_tilt.untilt = algebraMap R A' g)
    {J : Ideal R} {M : ℕ} (hpM_mem : (p : R) ^ M ∈ J)
    {z : R} (hz_mem : algebraMap R S z ∈ J.map (algebraMap R S))
    {r m : ℕ} (hr : 1 ≤ r)
    [CommRing A'_m] [Nontrivial A'_m] [Algebra A' A'_m]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p A'_m] [Fact ¬IsUnit (p : A'_m)]
    (hA'm_reg : IsSMulRegular A'_m (p : A'_m))
    (u₀ : A'_m)
    (hu₀_eq : algebraMap A' A'_m g_tilt.untilt * u₀ =
      (algebraMap A' A'_m (ξ.coeff 0).untilt) ^ m)
    [CommRing C] (ι_C : A' →+* C) (ψ : A'_m →+* C ⧸ Ideal.span {(p : C)} ^ M)
    (hψ_eq : ∀ x : A', ψ (algebraMap A' A'_m x) =
      Ideal.Quotient.mk (Ideal.span {(p : C)} ^ M) (ι_C x)) :
    let w_k (k : ℕ) : PreTilt A' p :=
      (_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k] (ξ.coeff 0)
    ι_C ((w_k r).untilt * algebraMap R A' z) ∈ J.map (ι_C.comp (algebraMap R A')) := by
  intro w_k
  let ϖ_k (k : ℕ) : A' := (w_k k).untilt
  let _ : Algebra R A'_m := ((algebraMap A' A'_m).comp (algebraMap R A')).toAlgebra
  have : IsScalarTower R A' A'_m := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  -- Step 4a: Split `F := minpoly R θ` in a `p`-completely faithfully flat `A'_m → B_m`.
  let F := minpoly R θ
  let F_A'm : Polynomial A'_m := F.map (algebraMap R A'_m)
  have hFA'm_monic : F_A'm.Monic := hF_monic.map _
  have hFA'm_deg : 1 ≤ F_A'm.natDegree := by rw [hF_monic.natDegree_map]; exact hF_deg
  obtain ⟨B_m, _, hBm_nt, _, hBm_perf, hBm_notUnit, hBm_reg, _, ⟨α, hα_root⟩, hBm_ff⟩ :=
    exists_perfectoid_root_of_monic hA'm_reg hFA'm_monic hFA'm_deg
  let _ : Algebra A' B_m := ((algebraMap A'_m B_m).comp (algebraMap A' A'_m)).toAlgebra
  have : IsScalarTower A' A'_m B_m := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra R B_m := ((algebraMap A' B_m).comp (algebraMap R A')).toAlgebra
  have : IsScalarTower R A' B_m := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R A'_m B_m := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  -- Step 4b: Map `R[θ] →+* B_m` via `α`, and extend to `ψ_m : S →+* B_m[1/p]`.
  let Rθ := Algebra.adjoin R ({θ} : Set S)
  let θ_sub : Rθ := ⟨θ, Algebra.subset_adjoin rfl⟩
  let evθ : Polynomial R →+* Rθ := (Polynomial.aeval θ_sub).toRingHom
  have hevθ_val : ∀ q : Polynomial R, (evθ q : S) = Polynomial.aeval θ q := fun q ↦ by
    change (Rθ.val) (Polynomial.aeval θ_sub q) = Polynomial.aeval θ q
    exact (Polynomial.aeval_algHom_apply Rθ.val θ_sub q).symm
  have hevθ_surj : Function.Surjective evθ := fun y ↦ by
    have hy : (y : S) ∈ Algebra.adjoin R ({θ} : Set S) := y.property
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨q, hq⟩ := hy
    exact ⟨q, Subtype.ext ((hevθ_val q).trans hq)⟩
  have hevθ_ker : RingHom.ker evθ = Ideal.span {F} := by
    ext q
    rw [RingHom.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, hevθ_val]
    exact SetLike.ext_iff.mp hF_ker q
  let evα : Polynomial R →+* B_m := (Polynomial.aeval α).toRingHom
  have hevα_ker : RingHom.ker evθ ≤ RingHom.ker evα := by
    rw [hevθ_ker, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change Polynomial.aeval α F = 0
    have h1 : Polynomial.aeval α F_A'm = Polynomial.aeval α F := by
      dsimp only [F_A'm]
      rw [Polynomial.aeval_map_algebraMap]
    rw [← h1, hα_root]
  let φθ : Rθ →+* B_m := RingHom.liftOfSurjective evθ hevθ_surj ⟨evα, hevα_ker⟩
  have hφθ_alg : ∀ x : R, φθ (algebraMap R Rθ x) = algebraMap R B_m x := fun x ↦ by
    have hC : evθ (Polynomial.C x) = algebraMap R Rθ x := Polynomial.aeval_C _ x
    rw [← hC, RingHom.liftOfSurjective_comp_apply]
    exact Polynomial.aeval_C _ x
  -- Show `c := p ^ a * g` maps to a unit in `L_m := Localization.Away (p : B_m)`.
  let L_m := Localization.Away (p : B_m)
  have hBm_sub : Submonoid.powers (p : B_m) ≤ B_m⁰ := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_left.mpr fun x hx ↦
      hBm_reg.pow n (by simpa only [smul_eq_mul, mul_zero] using hx)
  have hBm_inj : Function.Injective (algebraMap B_m L_m) := IsLocalization.injective L_m hBm_sub
  have hξ_dist : ξ.IsDistinguished :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hξ
  obtain ⟨uA, huA⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ_dist
  have hθξ : WittVector.fontaineTheta A' p ξ = 0 :=
    RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)
  have hw_untilt_eq : (ξ.coeff 0).untilt =
      -(WittVector.fontaineTheta A' p (uA : WittVector p (PreTilt A' p))) * (p : A') := by
    have h2 := congrArg (WittVector.fontaineTheta A' p) huA
    rw [hθξ, map_add, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast] at h2
    linear_combination -h2
  have huA_unit : IsUnit (-(WittVector.fontaineTheta A' p (uA : WittVector p (PreTilt A' p)))) :=
    (uA.isUnit.map (WittVector.fontaineTheta A' p)).neg
  have hc_unit : IsUnit (algebraMap B_m L_m (algebraMap R B_m ((p : R) ^ a * g))) := by
    have hp_u : IsUnit (p : L_m) := by
      simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (p : B_m)
    have hg_u : IsUnit (algebraMap B_m L_m (algebraMap R B_m g)) := by
      have hmul : algebraMap B_m L_m (algebraMap R B_m g) *
          algebraMap B_m L_m (algebraMap A'_m B_m u₀) =
          (algebraMap B_m L_m (algebraMap A' B_m (ξ.coeff 0).untilt)) ^ m := by
        rw [← map_mul, ← map_pow, IsScalarTower.algebraMap_apply R A' B_m,
          IsScalarTower.algebraMap_apply A' A'_m B_m, ← hg_tilt, ← map_mul, hu₀_eq, map_pow,
          ← IsScalarTower.algebraMap_apply A' A'_m B_m]
      have hrhs_u : IsUnit ((algebraMap B_m L_m (algebraMap A' B_m (ξ.coeff 0).untilt)) ^ m) := by
        rw [hw_untilt_eq, map_mul, map_natCast, map_mul, map_natCast]
        exact ((huA_unit.map (algebraMap A' B_m)).map (algebraMap B_m L_m) |>.mul hp_u).pow m
      exact isUnit_of_mul_isUnit_left (hmul.symm ▸ hrhs_u)
    rw [map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast]
    exact (hp_u.pow a).mul hg_u
  obtain ⟨u_c, hu_c⟩ := hc_unit
  let mkRθ (s : S) : Rθ := ⟨algebraMap R S ((p : R) ^ a * g) * s, hcond s⟩
  let ψ_m : S →+* L_m :=
    { toFun := fun s ↦ algebraMap B_m L_m (φθ (mkRθ s)) * (u_c⁻¹ : L_mˣ)
      map_one' := by
        have h1 : mkRθ 1 = algebraMap R Rθ ((p : R) ^ a * g) := Subtype.ext (mul_one _)
        rw [h1, hφθ_alg, ← hu_c, Units.mul_inv]
      map_zero' := by
        have h0 : mkRθ 0 = 0 := Subtype.ext (mul_zero _)
        rw [h0, map_zero, map_zero, zero_mul]
      map_add' := fun s₁ s₂ ↦ by
        have ha' : mkRθ (s₁ + s₂) = mkRθ s₁ + mkRθ s₂ := Subtype.ext (mul_add _ _ _)
        rw [ha', map_add, map_add, add_mul]
      map_mul' := fun s₁ s₂ ↦ by
        apply u_c.isUnit.mul_left_cancel
        have hmul_sub : mkRθ s₁ * mkRθ s₂ =
            algebraMap R Rθ ((p : R) ^ a * g) * mkRθ (s₁ * s₂) := by
          apply Subtype.ext
          change (algebraMap R S ((p : R) ^ a * g) * s₁) *
            (algebraMap R S ((p : R) ^ a * g) * s₂) =
            algebraMap R S ((p : R) ^ a * g) * (algebraMap R S ((p : R) ^ a * g) * (s₁ * s₂))
          ring
        have hφ : algebraMap B_m L_m (φθ (mkRθ s₁)) * algebraMap B_m L_m (φθ (mkRθ s₂)) =
            (u_c : L_m) * algebraMap B_m L_m (φθ (mkRθ (s₁ * s₂))) := by
          have h1 := congrArg (fun x ↦ algebraMap B_m L_m (φθ x)) hmul_sub
          rw [map_mul, map_mul, map_mul, map_mul, hφθ_alg, ← hu_c] at h1
          exact h1
        have hcancel : (u_c : L_m) * (u_c⁻¹ : L_mˣ) = 1 := Units.mul_inv u_c
        calc (u_c : L_m) * (algebraMap B_m L_m (φθ (mkRθ (s₁ * s₂))) * (u_c⁻¹ : L_mˣ))
            = (u_c : L_m) * algebraMap B_m L_m (φθ (mkRθ (s₁ * s₂))) *
                (u_c⁻¹ : L_mˣ) := by ring
          _ = (algebraMap B_m L_m (φθ (mkRθ s₁)) * algebraMap B_m L_m (φθ (mkRθ s₂))) *
              (u_c⁻¹ : L_mˣ) := by rw [← hφ]
          _ = (u_c : L_m) * ((algebraMap B_m L_m (φθ (mkRθ s₁)) * (u_c⁻¹ : L_mˣ)) *
              (algebraMap B_m L_m (φθ (mkRθ s₂)) * (u_c⁻¹ : L_mˣ))) := by
            calc (algebraMap B_m L_m (φθ (mkRθ s₁)) * algebraMap B_m L_m (φθ (mkRθ s₂))) *
                  (u_c⁻¹ : L_mˣ)
                = ((u_c : L_m) * (u_c⁻¹ : L_mˣ)) * algebraMap B_m L_m (φθ (mkRθ s₁)) *
                  algebraMap B_m L_m (φθ (mkRθ s₂)) *
                  (u_c⁻¹ : L_mˣ) := by rw [hcancel, one_mul]
              _ = _ := by ring }
  have hψ_m_alg : ∀ x : R,
      ψ_m (algebraMap R S x) = algebraMap B_m L_m (algebraMap R B_m x) := by
    intro x
    have hx : (⟨algebraMap R S ((p : R) ^ a * g) * algebraMap R S x,
        hcond (algebraMap R S x)⟩ : Rθ) = algebraMap R Rθ (((p : R) ^ a * g) * x) :=
      Subtype.ext (map_mul (algebraMap R S) _ _).symm
    change algebraMap B_m L_m (φθ ⟨algebraMap R S ((p : R) ^ a * g) * algebraMap R S x, _⟩) *
      (u_c⁻¹ : L_mˣ) = _
    rw [hx, hφθ_alg, map_mul, map_mul, ← hu_c, mul_comm (u_c : L_m), mul_assoc, Units.mul_inv,
      mul_one]
  -- Step 4c: Apply `untilt_mul_mem_of_isIntegral_away_p` and `pow_p_pow_dvd_imp_dvd_of_perfectoid`
  -- to get `algebraMap A' B_m (ϖ_k r) * ψ_m s ∈ range (algebraMap B_m L_m)`.
  obtain ⟨η, hη⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta
    (p := p) (A := B_m)
  let ϖ_η : B_m := ((_root_.frobeniusEquiv (PreTilt B_m p) p).symm^[r] (η.coeff 0)).untilt
  have hϖ_η_dvd : ϖ_η ∣ algebraMap A' B_m (ϖ_k r) := by
    have hiter : ∀ {K : Type u} [CommRing K] [CharP K p] [PerfectRing K p] (n : ℕ) (x : K),
        ((_root_.frobeniusEquiv K p).symm^[n] x) ^ (p ^ n) = x := by
      intro K _ _ _ n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply', pow_succ', pow_mul, frobeniusEquiv_symm_pow_p, ih]
    have hη_dist : η.IsDistinguished :=
      TauCeti.Perfectoid.IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hη
    obtain ⟨uη, huη⟩ := WittVector.isDistinguished_iff_exists_unit.mp hη_dist
    have hθη : WittVector.fontaineTheta B_m p η = 0 :=
      RingHom.mem_ker.mp (hη ▸ Ideal.mem_span_singleton_self η)
    have hϖ_η_pow : ϖ_η ^ (p ^ r) =
        -(WittVector.fontaineTheta B_m p (uη : WittVector p (PreTilt B_m p))) * (p : B_m) := by
      have h1 : ϖ_η ^ (p ^ r) = (η.coeff 0).untilt := by rw [← map_pow, hiter]
      have h2 := congrArg (WittVector.fontaineTheta B_m p) huη
      rw [hθη, map_add, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast] at h2
      rw [h1]; linear_combination -h2
    have hϖ_k_pow : (algebraMap A' B_m (ϖ_k r)) ^ (p ^ r) =
        algebraMap A' B_m (-(WittVector.fontaineTheta A' p (uA : WittVector p (PreTilt A' p)))) *
          (p : B_m) := by
      rw [← map_pow]
      have h1 : (ϖ_k r) ^ (p ^ r) = (ξ.coeff 0).untilt := by
        dsimp only [ϖ_k, w_k]; rw [← map_pow, hiter]
      rw [h1, hw_untilt_eq, map_mul, map_natCast]
    have huη_u : IsUnit (-(WittVector.fontaineTheta B_m p (uη : WittVector p (PreTilt B_m p)))) :=
      (uη.isUnit.map (WittVector.fontaineTheta B_m p)).neg
    obtain ⟨uη', huη'⟩ := huη_u
    have hdiv_pow : ϖ_η ^ (p ^ r * 1) ∣ (algebraMap A' B_m (ϖ_k r)) ^ (p ^ r) := by
      rw [mul_one, hϖ_k_pow]
      refine ⟨(uη'⁻¹ : B_mˣ) * algebraMap A' B_m
        (-(WittVector.fontaineTheta A' p (uA : WittVector p (PreTilt A' p)))), ?_⟩
      rw [hϖ_η_pow, ← huη']
      symm
      calc (uη' : B_m) * (p : B_m) *
            ((uη'⁻¹ : B_mˣ) * algebraMap A' B_m (-(WittVector.fontaineTheta A' p (uA : _))))
          = ((uη' : B_m) * (uη'⁻¹ : B_mˣ)) *
            algebraMap A' B_m (-(WittVector.fontaineTheta A' p (uA : _))) * (p : B_m) := by ring
        _ = _ := by rw [Units.mul_inv, one_mul]
    have h1 := pow_p_pow_dvd_imp_dvd_of_perfectoid hBm_reg hη hr r hdiv_pow
    simpa only [pow_one] using h1
  obtain ⟨d_η, hd_η⟩ := hϖ_η_dvd
  have hclear_s : ∀ s : S, ∃ b : B_m,
      algebraMap B_m L_m b = algebraMap B_m L_m (algebraMap A' B_m (ϖ_k r)) * ψ_m s := by
    intro s
    have hs_int_R : IsIntegral R s := (Algebra.IsIntegral.of_finite R S).isIntegral s
    obtain ⟨P, hP_monic, hP_eval⟩ := hs_int_R
    have hs_int_Bm : IsIntegral B_m (ψ_m s) := by
      refine ⟨P.map (algebraMap R B_m), hP_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap B_m L_m).comp (algebraMap R B_m) = ψ_m.comp (algebraMap R S) :=
        RingHom.ext fun x ↦ (hψ_m_alg x).symm
      rw [hcomp, ← Polynomial.hom_eval₂, hP_eval, map_zero]
    obtain ⟨b, hb⟩ := untilt_mul_mem_of_isIntegral_away_p hBm_reg hη hr hs_int_Bm
    refine ⟨b * d_η, ?_⟩
    rw [map_mul, hb, hd_η, map_mul]
    ring
  -- Push `algebraMap R S z ∈ J.map (algebraMap R S)` to `B_m`.
  have hmem_Bm : algebraMap A' B_m (ϖ_k r * algebraMap R A' z) ∈ J.map (algebraMap R B_m) := by
    rw [Ideal.map, Submodule.mem_span_set] at hz_mem
    obtain ⟨c, hc_supp, hc_sum⟩ := hz_mem
    have hcoeff_clear : ∀ x ∈ c.support, ∃ b ∈ J.map (algebraMap R B_m),
        algebraMap B_m L_m b =
          algebraMap B_m L_m (algebraMap A' B_m (ϖ_k r)) * ψ_m (c x * x) := by
      intro x hx
      obtain ⟨j, hj, hxj⟩ := hc_supp hx
      obtain ⟨b₀, hb₀⟩ := hclear_s (c x)
      refine ⟨b₀ * algebraMap R B_m j, Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hj), ?_⟩
      rw [map_mul, hb₀, map_mul, ← hxj, hψ_m_alg j, mul_assoc]
    choose b hb_mem hb_eq using fun x : c.support ↦ hcoeff_clear x.val x.property
    have hsum_mem : ∑ x : c.support, b x ∈ J.map (algebraMap R B_m) :=
      Submodule.sum_mem _ fun x _ ↦ hb_mem x
    have hsum_eq : ∑ x : c.support, b x = algebraMap A' B_m (ϖ_k r * algebraMap R A' z) := by
      apply hBm_inj
      rw [map_sum, map_mul, ← IsScalarTower.algebraMap_apply R A' B_m, map_mul, ← hψ_m_alg z,
        ← hc_sum, Finsupp.sum, map_sum, Finset.mul_sum, ← Finset.sum_coe_sort c.support]
      refine Finset.sum_congr rfl fun x _ ↦ hb_eq x
    rwa [← hsum_eq]
  -- Step 4d: Descend `B_m → A'_m` modulo `p ^ M` by faithful flatness.
  have hmem_A'm :
      algebraMap A' A'_m (ϖ_k r * algebraMap R A' z) ∈ J.map (algebraMap R A'_m) := by
    let pM_A'm : Ideal A'_m := Ideal.span {(p : A'_m) ^ M}
    let pM_Bm : Ideal B_m := pM_A'm.map (algebraMap A'_m B_m)
    have hpM_le_A'm : pM_A'm ≤ J.map (algebraMap R A'_m) := by
      rw [Ideal.span_singleton_le_iff_mem]
      have h1 : (p : A'_m) ^ M = algebraMap R A'_m ((p : R) ^ M) := by rw [map_pow, map_natCast]
      rw [h1]
      exact Ideal.mem_map_of_mem _ hpM_mem
    let JA'm_mod : Ideal (A'_m ⧸ pM_A'm) :=
      (J.map (algebraMap R A'_m)).map (Ideal.Quotient.mk pM_A'm)
    have hffM : Module.FaithfullyFlat (A'_m ⧸ pM_A'm) (B_m ⧸ pM_Bm) := hBm_ff M
    have hmem_mod_Bm : algebraMap (A'_m ⧸ pM_A'm) (B_m ⧸ pM_Bm)
        (Ideal.Quotient.mk pM_A'm (algebraMap A' A'_m (ϖ_k r * algebraMap R A' z))) ∈
        JA'm_mod.map (algebraMap (A'_m ⧸ pM_A'm) (B_m ⧸ pM_Bm)) := by
      have hmap_J : JA'm_mod.map (algebraMap (A'_m ⧸ pM_A'm) (B_m ⧸ pM_Bm)) =
          (J.map (algebraMap R B_m)).map (Ideal.Quotient.mk pM_Bm) := by
        dsimp only [JA'm_mod]
        rw [Ideal.map_map, Ideal.map_map]
        have hcomp :
            (algebraMap (A'_m ⧸ pM_A'm) (B_m ⧸ pM_Bm)).comp (Ideal.Quotient.mk pM_A'm) =
            (Ideal.Quotient.mk pM_Bm).comp (algebraMap A'_m B_m) := RingHom.ext fun x ↦ by
          rw [RingHom.comp_apply, RingHom.comp_apply, ← Ideal.Quotient.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply A'_m (A'_m ⧸ pM_A'm),
            IsScalarTower.algebraMap_apply A'_m B_m, Ideal.Quotient.algebraMap_eq]
        rw [hcomp, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq R A'_m B_m,
          ← Ideal.map_map]
      rw [hmap_J]
      have halg : algebraMap (A'_m ⧸ pM_A'm) (B_m ⧸ pM_Bm)
          (Ideal.Quotient.mk pM_A'm (algebraMap A' A'_m (ϖ_k r * algebraMap R A' z))) =
          Ideal.Quotient.mk pM_Bm (algebraMap A' B_m (ϖ_k r * algebraMap R A' z)) := by
        rw [← Ideal.Quotient.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply A'_m (A'_m ⧸ pM_A'm),
          IsScalarTower.algebraMap_apply A'_m B_m, Ideal.Quotient.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply A' A'_m B_m]
      rw [halg]
      exact Ideal.mem_map_of_mem _ hmem_Bm
    have hmem_mod_A'm : Ideal.Quotient.mk pM_A'm
        (algebraMap A' A'_m (ϖ_k r * algebraMap R A' z)) ∈ JA'm_mod := by
      have hcomap := Ideal.comap_map_eq_self_of_faithfullyFlat (B := B_m ⧸ pM_Bm) JA'm_mod
      rw [← hcomap]
      exact hmem_mod_Bm
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem_mod_A'm
    obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := hmem_mod_A'm
    have hdiff : algebraMap A' A'_m (ϖ_k r * algebraMap R A' z) - w₀ ∈ pM_A'm :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hw₀_eq, sub_self])
    have heq : algebraMap A' A'_m (ϖ_k r * algebraMap R A' z) =
        w₀ + (algebraMap A' A'_m (ϖ_k r * algebraMap R A' z) - w₀) := by ring
    rw [heq]
    exact Ideal.add_mem _ hw₀_mem (hpM_le_A'm hdiff)
  -- Step 5a: Push along `ψ : A'_m →+* C ⧸ (p) ^ M` to `C`.
  let ι_RC : R →+* C := ι_C.comp (algebraMap R A')
  let pM_C : Ideal C := Ideal.span {(p : C)} ^ M
  have hpM_le_C : pM_C ≤ J.map ι_RC := by
    dsimp only [pM_C]
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    have h1 : (p : C) ^ M = ι_RC ((p : R) ^ M) := by rw [map_pow, map_natCast]
    rw [h1]
    exact Ideal.mem_map_of_mem _ hpM_mem
  have hψ_comp : ψ.comp (algebraMap R A'_m) = (Ideal.Quotient.mk pM_C).comp ι_RC :=
    RingHom.ext fun x ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, IsScalarTower.algebraMap_apply R A' A'_m, hψ_eq]
      rfl
  have hmem_mod : Ideal.Quotient.mk pM_C (ι_C (ϖ_k r * algebraMap R A' z)) ∈
      (J.map ι_RC).map (Ideal.Quotient.mk pM_C) := by
    rw [← hψ_eq, Ideal.map_map, ← hψ_comp, ← Ideal.map_map]
    exact Ideal.mem_map_of_mem ψ hmem_A'm
  rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem_mod
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := hmem_mod
  have hdiff : ι_C (ϖ_k r * algebraMap R A' z) - w₀ ∈ pM_C :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hw₀_eq, sub_self])
  have heq : ι_C (ϖ_k r * algebraMap R A' z) =
      w₀ + (ι_C (ϖ_k r * algebraMap R A' z) - w₀) := by ring
  rw [heq]
  exact Ideal.add_mem _ hw₀_mem (hpM_le_C hdiff)

/-- Step 5b (pure `Ring.DirectLimit` polynomial elimination): if `ι_C y_target ∈ J'.map ι_C` in
the direct limit `C_inf` of `A'[X] ⧸ (a k * X - b k)` where `a (k+1)^p = a k`, `b (k+1)^p = b k`,
and `b r ∈ J'`, then `a r * y_target ∈ J'`. -/
theorem fracLimit_elim_mem_ideal (p : ℕ) {A' : Type u} [CommRing A']
    (a_seq b_seq : ℕ → A') (ha_pow : ∀ k, a_seq (k + 1) ^ p = a_seq k)
    (hb_pow : ∀ k, b_seq (k + 1) ^ p = b_seq k)
    [DirectedSystem (FracStage a_seq b_seq)
      (fun _ _ h ↦ fracTrans p a_seq b_seq ha_pow hb_pow h)]
    (J' : Ideal A') (y_target : A') (r : ℕ) (hb_r_mem : b_seq r ∈ J')
    (hmem_Cinf :
      let ι_C : A' →+* Ring.DirectLimit (FracStage a_seq b_seq)
          (fun _ _ h ↦ fracTrans p a_seq b_seq ha_pow hb_pow h) :=
        (Ring.DirectLimit.of (FracStage a_seq b_seq)
          (fun _ _ h ↦ fracTrans p a_seq b_seq ha_pow hb_pow h) 0).comp
          ((Ideal.Quotient.mk _).comp Polynomial.C)
      ι_C y_target ∈ J'.map ι_C) :
    a_seq r * y_target ∈ J' := by
  let C_inf := Ring.DirectLimit (FracStage a_seq b_seq)
    (fun _ _ h ↦ fracTrans p a_seq b_seq ha_pow hb_pow h)
  let ofC (k : ℕ) : FracStage a_seq b_seq k →+* C_inf := Ring.DirectLimit.of _ _ k
  let ι_C : A' →+* C_inf := (ofC 0).comp ((Ideal.Quotient.mk _).comp Polynomial.C)
  have hι_C_stage : ∀ (k : ℕ) (x : A'),
      ofC k (Ideal.Quotient.mk _ (Polynomial.C x)) = ι_C x := fun k x ↦ by
    have h0k : (0 : ℕ) ≤ k := Nat.zero_le k
    dsimp only [ι_C, RingHom.comp_apply, ofC]
    rw [← Ring.DirectLimit.of_f (G := FracStage a_seq b_seq)
      (f := fun _ _ h ↦ fracTrans p a_seq b_seq ha_pow hb_pow h) h0k, fracTrans_mk_C]
  have hmem_Cinf' : ι_C y_target ∈ J'.map ι_C := hmem_Cinf
  rw [Ideal.map, Submodule.mem_span_set] at hmem_Cinf'
  obtain ⟨cC, hcC_supp, hcC_sum⟩ := hmem_Cinf'
  have hex_stage : ∀ x : cC.support, ∃ (k : ℕ) (y : FracStage a_seq b_seq k),
      ofC k y = cC x.val := fun x ↦ Ring.DirectLimit.exists_of (cC x.val)
  choose k_x y_x hy_x using hex_stage
  let k₀ : ℕ := max r (Finset.univ.sup k_x)
  have hr_k₀ : r ≤ k₀ := le_max_left _ _
  have hkx_le : ∀ x : cC.support, k_x x ≤ k₀ :=
    fun x ↦ le_trans (Finset.le_sup (Finset.mem_univ x)) (le_max_right _ _)
  let y_k₀ (x : cC.support) : FracStage a_seq b_seq k₀ :=
    fracTrans p a_seq b_seq ha_pow hb_pow (hkx_le x) (y_x x)
  have hy_k₀ : ∀ x : cC.support, ofC k₀ (y_k₀ x) = cC x.val := fun x ↦ by
    rw [← hy_x x]
    exact Ring.DirectLimit.of_f (G := FracStage a_seq b_seq)
      (f := fun _ _ h ↦ fracTrans p a_seq b_seq ha_pow hb_pow h) (hkx_le x) (y_x x)
  choose j_x hj_x hxj using fun x : cC.support ↦ hcC_supp x.property
  have hzero_Cinf : ofC k₀ (Ideal.Quotient.mk _ (Polynomial.C y_target) -
      ∑ x : cC.support, y_k₀ x * Ideal.Quotient.mk _ (Polynomial.C (j_x x))) = 0 := by
    rw [map_sub, hι_C_stage, map_sum]
    have hsum :
        (∑ x : cC.support, ofC k₀ (y_k₀ x * Ideal.Quotient.mk _ (Polynomial.C (j_x x)))) =
        ι_C y_target := by
      rw [← hcC_sum, Finsupp.sum, ← Finset.sum_coe_sort cC.support]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_mul, hy_k₀ x, hι_C_stage, hxj x, smul_eq_mul]
    rw [hsum, sub_self]
  obtain ⟨k, hk₀k, hk_zero⟩ := Ring.DirectLimit.of.zero_exact hzero_Cinf
  have hrk : r ≤ k := hr_k₀.trans hk₀k
  let y_k (x : cC.support) : FracStage a_seq b_seq k :=
    fracTrans p a_seq b_seq ha_pow hb_pow hk₀k (y_k₀ x)
  have hk_eq : Ideal.Quotient.mk _ (Polynomial.C y_target) =
      ∑ x : cC.support, y_k x * Ideal.Quotient.mk _ (Polynomial.C (j_x x)) := by
    rw [map_sub, fracTrans_mk_C, map_sum, sub_eq_zero] at hk_zero
    rw [hk_zero]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul, fracTrans_mk_C]
  choose P_x hP_x using fun x : cC.support ↦ Ideal.Quotient.mk_surjective (y_k x)
  let fPoly : Polynomial A' := ∑ x : cC.support, P_x x * Polynomial.C (j_x x)
  have hfPoly_coeff : ∀ i : ℕ, fPoly.coeff i ∈ J' := fun i ↦ by
    dsimp only [fPoly]
    rw [Polynomial.finsetSum_coeff]
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    rw [Polynomial.coeff_mul_C]
    exact J'.mul_mem_left _ (hj_x x)
  have hdiff_mem : Polynomial.C y_target - fPoly ∈
      Ideal.span {Polynomial.C (a_seq k) * Polynomial.X - Polynomial.C (b_seq k)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hk_eq]
    dsimp only [fPoly]
    rw [map_sum]
    have hsum : (∑ x : cC.support,
        Ideal.Quotient.mk _ (P_x x * Polynomial.C (j_x x))) =
        ∑ x : cC.support, y_k x * Ideal.Quotient.mk _ (Polynomial.C (j_x x)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_mul, hP_x x]
    rw [hsum, sub_self]
  obtain ⟨qPoly, hqPoly⟩ := Ideal.mem_span_singleton.mp hdiff_mem
  let a_k : A' := a_seq k
  let b_k : A' := b_seq k
  have hpoly_eq : Polynomial.C y_target =
      fPoly + (Polynomial.C a_k * Polynomial.X - Polynomial.C b_k) * qPoly := by
    linear_combination hqPoly
  have hind : ∀ n : ℕ, a_k ^ n * y_target + b_k ^ (n + 1) * qPoly.coeff n ∈ J' := by
    intro n
    induction n with
    | zero =>
      have h0 := congrArg (fun P : Polynomial A' ↦ P.coeff 0) hpoly_eq
      simp only [Polynomial.coeff_C_zero, Polynomial.coeff_add, sub_mul, Polynomial.coeff_sub,
        mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero, zero_sub] at h0
      have hrew : a_k ^ 0 * y_target + b_k ^ 1 * qPoly.coeff 0 = fPoly.coeff 0 := by
        rw [pow_zero, one_mul, pow_one]; linear_combination h0
      rw [hrew]
      exact hfPoly_coeff 0
    | succ n ih =>
      have hsucc := congrArg (fun P : Polynomial A' ↦ P.coeff (n + 1)) hpoly_eq
      have hC0 : (Polynomial.C y_target).coeff (n + 1) = 0 := Polynomial.coeff_C_succ
      rw [hC0, Polynomial.coeff_add, sub_mul, Polynomial.coeff_sub, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] at hsucc
      have hstep : b_k * qPoly.coeff (n + 1) - a_k * qPoly.coeff n = fPoly.coeff (n + 1) := by
        linear_combination hsucc
      have hcomb : a_k ^ (n + 1) * y_target + b_k ^ (n + 2) * qPoly.coeff (n + 1) =
          a_k * (a_k ^ n * y_target + b_k ^ (n + 1) * qPoly.coeff n) +
            b_k ^ (n + 1) * (b_k * qPoly.coeff (n + 1) - a_k * qPoly.coeff n) := by ring
      rw [hcomb, hstep]
      exact J'.add_mem (J'.mul_mem_left _ ih) (J'.mul_mem_left _ (hfPoly_coeff (n + 1)))
  have hspec := hind (p ^ (k - r))
  have ha_pow' : a_k ^ (p ^ (k - r)) = a_seq r := pow_p_iter_eq p a_seq ha_pow r k hrk
  have hb_pow_mem : b_k ^ (p ^ (k - r)) ∈ J' := by
    rw [pow_p_iter_eq p b_seq hb_pow r k hrk]
    exact hb_r_mem
  have hb_succ_mem : b_k ^ (p ^ (k - r) + 1) * qPoly.coeff (p ^ (k - r)) ∈ J' := by
    rw [pow_succ, mul_assoc]
    exact J'.mul_mem_right _ hb_pow_mem
  have hfinal := J'.sub_mem hspec hb_succ_mem
  rwa [add_sub_cancel_right, ha_pow'] at hfinal

/-- **Steps 4–5 of André's Mixed-Characteristic Proof**:
assuming `z ∈ J S`, for every `r ≥ 1` we have
`(g_k r).untilt * (w_k r).untilt * algebraMap R A' z ∈ J.map (algebraMap R A')`. -/
private theorem g_r_mul_varpi_mul_z_mem {p : ℕ} [Fact p.Prime] {R S A' : Type u}
    [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    [CommRing A'] [Algebra R A']
    [TauCeti.Perfectoid.IsIntegralPerfectoid p A'] [Fact ¬IsUnit (p : A')]
    (hA'p : IsSMulRegular A' (p : A'))
    {ξ : WittVector p (PreTilt A' p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A' p) = Ideal.span {ξ})
    {θ : S} {g : R} {a : ℕ}
    (hF_monic : (minpoly R θ).Monic) (hF_deg : 1 ≤ (minpoly R θ).natDegree)
    (hF_ker : RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial R →+* S) =
      Ideal.span {minpoly R θ})
    (hcond : ∀ s : S, algebraMap R S ((p : R) ^ a * g) * s ∈ Algebra.adjoin R ({θ} : Set S))
    {g_tilt : PreTilt A' p} (hg_tilt : g_tilt.untilt = algebraMap R A' g)
    (hg_mod : IsSMulRegular (PreTilt A' p ⧸ Ideal.span {ξ.coeff 0})
      (Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) g_tilt))
    {J : Ideal R} {M : ℕ} (hM : 1 ≤ M) (hpM_mem : (p : R) ^ M ∈ J)
    {z : R} (hz_mem : algebraMap R S z ∈ J.map (algebraMap R S))
    {r : ℕ} (hr : 1 ≤ r) :
    let w_k (k : ℕ) : PreTilt A' p :=
      (_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k] (ξ.coeff 0)
    let g_k (k : ℕ) : PreTilt A' p :=
      (_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k] g_tilt
    (g_k r).untilt * (w_k r).untilt * algebraMap R A' z ∈ J.map (algebraMap R A') := by
  intro w_k g_k
  let ϖ_k (k : ℕ) : A' := (w_k k).untilt
  let g_r (k : ℕ) : A' := (g_k k).untilt
  let m : ℕ := M * p ^ r
  have hm : 1 ≤ m := Nat.mul_pos hM (Nat.pow_pos (Fact.out : p.Prime).pos)
  obtain ⟨A'_m, _, hA'm_nt, _, hA'm_perf, hA'm_notUnit, u₀, ψ, hA'm_reg, hu₀_eq, hψ_eq⟩ :=
    exists_invert_g_perfectoid_with_mod_map hA'p hξ hg_mod hm hM
  have hmem_C := g_r_mul_varpi_mul_z_mem_abstract hξ hF_monic hF_deg hF_ker hcond hg_tilt
    hpM_mem hz_mem hr hA'm_reg u₀ hu₀_eq _ ψ hψ_eq
  have hb_r_mem : (ϖ_k r) ^ m ∈ J.map (algebraMap R A') := by
    have hξ_dist : ξ.IsDistinguished :=
      TauCeti.Perfectoid.IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hξ
    obtain ⟨uA, huA⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ_dist
    have hθξ : WittVector.fontaineTheta A' p ξ = 0 :=
      RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)
    have hw_eq : (ξ.coeff 0).untilt =
        -(WittVector.fontaineTheta A' p (uA : WittVector p (PreTilt A' p))) * (p : A') := by
      have h2 := congrArg (WittVector.fontaineTheta A' p) huA
      rw [hθξ, map_add, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast] at h2
      linear_combination -h2
    have hiter : ∀ (n : ℕ) (s : PreTilt A' p),
        ((_root_.frobeniusEquiv (PreTilt A' p) p).symm^[n] s) ^ (p ^ n) = s := by
      intro n
      induction n with
      | zero => intro s; simp
      | succ n ih =>
        intro s
        rw [Function.iterate_succ_apply', pow_succ', pow_mul, frobeniusEquiv_symm_pow_p, ih]
    have h1 : (ϖ_k r) ^ m = ((ϖ_k r) ^ (p ^ r)) ^ M := by
      dsimp only [m]; rw [mul_comm M (p ^ r), pow_mul]
    have h2 : (ϖ_k r) ^ (p ^ r) = (ξ.coeff 0).untilt := by
      dsimp only [ϖ_k, w_k]; rw [← map_pow, hiter]
    rw [h1, h2, hw_eq, mul_pow]
    have hpM_J' : (p : A') ^ M ∈ J.map (algebraMap R A') := by
      have hcast : (p : A') ^ M = algebraMap R A' ((p : R) ^ M) := by rw [map_pow, map_natCast]
      rw [hcast]
      exact Ideal.mem_map_of_mem _ hpM_mem
    exact Ideal.mul_mem_left _ _ hpM_J'
  have : DirectedSystem (FracStage g_r (fun k ↦ (ϖ_k k) ^ m))
      (fun _ _ h ↦ fracTrans p g_r (fun k ↦ (ϖ_k k) ^ m)
        (untilt_frob_symm_pow g_tilt) (untilt_frob_symm_pow_pow (ξ.coeff 0) m) h) :=
    fracTrans_directed p g_r (fun k ↦ (ϖ_k k) ^ m)
      (untilt_frob_symm_pow g_tilt) (untilt_frob_symm_pow_pow (ξ.coeff 0) m)
  have hmem_C' :
      let ι_C : A' →+* Ring.DirectLimit (FracStage g_r (fun k ↦ (ϖ_k k) ^ m))
          (fun _ _ h ↦ fracTrans p g_r (fun k ↦ (ϖ_k k) ^ m)
            (untilt_frob_symm_pow g_tilt) (untilt_frob_symm_pow_pow (ξ.coeff 0) m) h) :=
        (Ring.DirectLimit.of (FracStage g_r (fun k ↦ (ϖ_k k) ^ m))
          (fun _ _ h ↦ fracTrans p g_r (fun k ↦ (ϖ_k k) ^ m)
            (untilt_frob_symm_pow g_tilt) (untilt_frob_symm_pow_pow (ξ.coeff 0) m) h) 0).comp
          ((Ideal.Quotient.mk _).comp Polynomial.C)
      ι_C (ϖ_k r * algebraMap R A' z) ∈ (J.map (algebraMap R A')).map ι_C := by
    intro ι_C
    rw [Ideal.map_map]
    exact hmem_C
  have hres := fracLimit_elim_mem_ideal p g_r (fun k ↦ (ϖ_k k) ^ m)
    (untilt_frob_symm_pow g_tilt) (untilt_frob_symm_pow_pow (ξ.coeff 0) m)
    (J.map (algebraMap R A')) (ϖ_k r * algebraMap R A' z) r hb_r_mem hmem_C'
  simpa only [mul_assoc] using hres

end RootBoundElimination

/-! ### Step 6: Krull Intersection Contradiction and Final Assembly -/

section FinalAssembly

/-- **Mixed-Characteristic Direct Summand Theorem (perfect residue field)**: if `(R, 𝔪)` is a
complete regular local ring of characteristic `0` with perfect residue field of prime
characteristic `p`, and `R ↪ S` is an injective module-finite integral domain extension, then
`S` is `R`-linearly split. -/
private theorem isLinearlySplit_of_complete_mixedChar_perfectResidueField {R S : Type u}
    [CommRing R] [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R] [CharZero R]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] [PerfectRing (ResidueField R) p]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S)) :
    Algebra.IsLinearlySplit R S := by
  obtain ⟨x, hx_sop, hx_gen⟩ := exists_regular_sop_generating_maximalIdeal R
  refine isLinearlySplit_of_notMem_pow_succ hx_sop hx_gen fun t hz_mem ↦ ?_
  -- Step 0.5: Find `M ≥ 1` with `(p : R) ^ M ∈ J := Ideal.ofList (x.map (· ^ (t + 1)))`.
  let J : Ideal R := Ideal.ofList (x.map (· ^ (t + 1)))
  let z : R := x.prod ^ t
  have hp_mem_max : (p : R) ∈ maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  have hp_ne : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hx_ne : x ≠ [] := by
    intro hnil
    rw [hnil, Ideal.ofList_nil] at hx_gen
    exact hp_ne (by simpa only [← hx_gen, Ideal.mem_bot] using hp_mem_max)
  let M : ℕ := x.length * (t + 1)
  have hM_pos : 1 ≤ M := Nat.mul_pos (List.length_pos_of_ne_nil hx_ne) (Nat.succ_pos t)
  have hpM_mem : (p : R) ^ M ∈ J :=
    ofList_pow_le_ofList_map_pow x hx_ne (t + 1)
      (by rw [hx_gen]; exact Ideal.pow_mem_pow hp_mem_max M)
  -- Step 1: Primitive element `θ`, monic `minpoly R θ`, and `p`-regular conductor `(p^a * g)`.
  obtain ⟨θ, g, a, hF_monic, hF_deg, hF_ker, hg_reg_modp, hg_ne, hcond⟩ :=
    exists_primitive_minpoly_conductor p hinj
  -- Step 2: Perfectoid tower `R → A₀` and André's Lemma `A₀ → A'` extracting roots of `g`.
  obtain ⟨A₀, _, hA₀_nt, _, hA₀_perf, hA₀_notUnit, hA₀p, _, hA₀_ff⟩ :=
    exists_perfectoidTower_of_perfectResidueField (p := p) (R := R)
  obtain ⟨A', _, hA'_nt, _, hA'_perf, hA'_notUnit, hA'p, _,
      ⟨g_tilt, hg_tilt_A₀⟩, hA'_ff⟩ :=
    exists_perfectoid_roots_of_mem hA₀p (algebraMap R A₀ g)
  let _ : Algebra R A' := ((algebraMap A₀ A').comp (algebraMap R A₀)).toAlgebra
  have : IsScalarTower R A₀ A' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hg_tilt : g_tilt.untilt = algebraMap R A' g := by
    rw [hg_tilt_A₀, ← IsScalarTower.algebraMap_apply R A₀ A']
  have hRA'_ff : ∀ N : ℕ, Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A')) :=
    faithfullyFlat_mod_p_pow_trans hA₀_ff hA'_ff
  obtain ⟨ξ, hξ⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta
    (p := p) (A := A')
  obtain ⟨_, hξ_dist, eA', heA'_mk⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_converse_of_ker_fontaineTheta_eq_span hξ
  -- Transfer regularity of `g` mod `p` from `R ⧸ (p)` to `PreTilt A' p ⧸ (ξ.coeff 0)`.
  have hg_mod_w : IsSMulRegular (PreTilt A' p ⧸ Ideal.span {ξ.coeff 0})
      (Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) g_tilt) := by
    have hff1 : Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ 1})
        (A' ⧸ (Ideal.span {(p : R) ^ 1}).map (algebraMap R A')) := hRA'_ff 1
    have h1R : Ideal.span {(p : R) ^ 1} = Ideal.span {(p : R)} := by rw [pow_one]
    have h1A' : (Ideal.span {(p : R) ^ 1}).map (algebraMap R A') = Ideal.span {(p : A')} := by
      rw [pow_one, Ideal.map_span, Set.image_singleton, map_natCast]
    let eR1 : (R ⧸ Ideal.span {(p : R) ^ 1}) ≃+* (R ⧸ Ideal.span {(p : R)}) :=
      Ideal.quotEquivOfEq h1R
    let eA'1 : (A' ⧸ (Ideal.span {(p : R) ^ 1}).map (algebraMap R A')) ≃+*
        (A' ⧸ Ideal.span {(p : A')}) := Ideal.quotEquivOfEq h1A'
    let _ : Algebra (R ⧸ Ideal.span {(p : R)}) (A' ⧸ Ideal.span {(p : A')}) :=
      (Ideal.quotientMap (Ideal.span {(p : A')}) (algebraMap R A') fun r hr ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
        rw [Ideal.mem_comap, map_mul, map_natCast]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)).toAlgebra
    have hff1' :
        Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R)}) (A' ⧸ Ideal.span {(p : A')}) := by
      refine faithfullyFlat_of_ringEquiv eR1 eA'1 (fun r ↦ ?_) hff1
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
      have h1 : algebraMap (R ⧸ Ideal.span {(p : R) ^ 1})
          (A' ⧸ (Ideal.span {(p : R) ^ 1}).map (algebraMap R A')) (Ideal.Quotient.mk _ x) =
          Ideal.Quotient.mk _ (algebraMap R A' x) := by
        rw [← Ideal.Quotient.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply R (R ⧸ Ideal.span {(p : R) ^ 1}),
          IsScalarTower.algebraMap_apply R A', Ideal.Quotient.algebraMap_eq]
      rw [h1]
      exact (Ideal.quotEquivOfEq_mk h1A' _).trans (by
        rw [Ideal.quotEquivOfEq_mk h1R]; rfl)
    have hg_reg_A' : IsSMulRegular (A' ⧸ Ideal.span {(p : A')})
        (Ideal.Quotient.mk (Ideal.span {(p : A')}) (algebraMap R A' g)) := by
      have hg_R : IsSMulRegular (R ⧸ Ideal.span {(p : R)})
          (Ideal.Quotient.mk (Ideal.span {(p : R)}) g) := fun a b hab ↦ hg_reg_modp (by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact hab)
      exact (isSMulRegular_map
        (algebraMap (R ⧸ Ideal.span {(p : R)}) (A' ⧸ Ideal.span {(p : A')}))
        fun _ ↦ (Algebra.smul_def _ _).symm).mpr
        (Module.Flat.isSMulRegular_of_isRegular (M := A' ⧸ Ideal.span {(p : A')})
          (isLeftRegular_iff_isRegular.mp (isLeftRegular_iff.mpr hg_R)))
    have hmap_ξ : (Ideal.span {ξ}).map
        (WittVector.constantCoeff : WittVector p (PreTilt A' p) →+* PreTilt A' p) =
        Ideal.span {ξ.coeff 0} := by
      simp [Ideal.map_span]
    let eMod : (A' ⧸ Ideal.span {(p : A')}) ≃+* (PreTilt A' p ⧸ Ideal.span {ξ.coeff 0}) :=
      ((Ideal.quotientEquiv _ _ eA'.symm (by
        rw [Ideal.map_span, Set.image_singleton, map_natCast])).trans
        (Ideal.span {ξ}).wittVectorQuotientPEquiv).trans (Ideal.quotEquivOfEq hmap_ξ)
    have heMod_g : eMod (Ideal.Quotient.mk (Ideal.span {(p : A')}) (algebraMap R A' g)) =
        Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) g_tilt := by
      have h1 : eA'.symm (algebraMap R A' g) =
          Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p g_tilt) := by
        apply eA'.injective
        rw [eA'.apply_symm_apply, heA'_mk, WittVector.fontaineTheta_teichmuller, hg_tilt]
      change Ideal.quotEquivOfEq hmap_ξ ((Ideal.span {ξ}).wittVectorQuotientPEquiv
        (Ideal.Quotient.mk (Ideal.span {(p : WittVector p (PreTilt A' p) ⧸ Ideal.span {ξ})})
          (eA'.symm (algebraMap R A' g)))) = _
      rw [h1, Ideal.wittVectorQuotientPEquiv_mk_mk, Ideal.quotEquivOfEq_mk,
        WittVector.teichmuller_coeff_zero]
    intro a b hab
    apply eMod.symm.injective
    apply hg_reg_A'
    apply eMod.injective
    change eMod (Ideal.Quotient.mk (Ideal.span {(p : A')}) (algebraMap R A' g) * eMod.symm a) =
      eMod (Ideal.Quotient.mk (Ideal.span {(p : A')}) (algebraMap R A' g) * eMod.symm b)
    rw [map_mul, map_mul, heMod_g, eMod.apply_symm_apply, eMod.apply_symm_apply]
    exact hab
  -- Step 6: For EVERY `r ≥ 1`, show `(p : R) * g ∈ (maximalIdeal R) ^ (p ^ r)`!
  have hpg_pow : ∀ r : ℕ, 1 ≤ r → (p : R) * g ∈ (maximalIdeal R) ^ (p ^ r) := by
    intro r hr
    let w_k (k : ℕ) : PreTilt A' p :=
      (_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k] (ξ.coeff 0)
    let g_k (k : ℕ) : PreTilt A' p :=
      (_root_.frobeniusEquiv (PreTilt A' p) p).symm^[k] g_tilt
    have hmem_J' : (g_k r).untilt * (w_k r).untilt * algebraMap R A' z ∈
        J.map (algebraMap R A') :=
      g_r_mul_varpi_mul_z_mem hA'p hξ hF_monic hF_deg hF_ker hcond hg_tilt hg_mod_w hM_pos
        hpM_mem hz_mem hr
    -- Flat base change colon modulo `p ^ M`: `g_r r * ϖ_k r ∈ 𝔪 A'`.
    have hmem_maxA' : (g_k r).untilt * (w_k r).untilt ∈
        (maximalIdeal R).map (algebraMap R A') := by
      let pMR : Ideal R := Ideal.span {(p : R) ^ M}
      let pMA' : Ideal A' := pMR.map (algebraMap R A')
      let Rbar := R ⧸ pMR
      let Abar := A' ⧸ pMA'
      have hffM : Module.FaithfullyFlat Rbar Abar := hRA'_ff M
      let I_m : Ideal Rbar := (maximalIdeal R).map (Ideal.Quotient.mk pMR)
      let I_J : Ideal Rbar := J.map (Ideal.Quotient.mk pMR)
      let zbar : Rbar := Ideal.Quotient.mk pMR z
      have hpMR_le_J : pMR ≤ J := (Ideal.span_singleton_le_iff_mem _).mpr hpM_mem
      have hpMR_le_max : pMR ≤ maximalIdeal R :=
        (Ideal.span_singleton_le_iff_mem _).mpr
          (Ideal.pow_le_self (by omega) (Ideal.pow_mem_pow hp_mem_max M))
      -- Multiplication by `zbar` gives an injective `Rbar`-linear map
      -- `Rbar ⧸ I_m →ₗ[Rbar] Rbar ⧸ I_J`.
      let μ : (Rbar ⧸ I_m) →ₗ[Rbar] (Rbar ⧸ I_J) :=
        Submodule.liftQ I_m
          ((Ideal.Quotient.mkₐ Rbar I_J).toLinearMap.comp (LinearMap.mulLeft Rbar zbar))
          fun u hu ↦ by
            rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
              LinearMap.mulLeft_apply]
            change Ideal.Quotient.mk I_J (zbar * u) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem]
            rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hu
            obtain ⟨m_elt, hm_elt, rfl⟩ := hu
            rw [← map_mul]
            refine Ideal.mem_map_of_mem _ ?_
            rw [← hx_gen] at hm_elt
            exact Ideal.prod_pow_mul_mem_ofList_map_pow_succ x t hm_elt
      have hμ_inj : Function.Injective μ := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro q hq
        rw [LinearMap.mem_ker] at hq
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective q
        obtain ⟨r_elt, rfl⟩ := Ideal.Quotient.mk_surjective u
        have hmul_J : Ideal.Quotient.mk I_J (Ideal.Quotient.mk pMR (z * r_elt)) = 0 := by
          change Ideal.Quotient.mk I_J (zbar * Ideal.Quotient.mk pMR r_elt) = 0 at hq
          rwa [map_mul]
        rw [Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmul_J
        obtain ⟨j_elt, hj_elt, hj_eq⟩ := hmul_J
        have hzr_mem : z * r_elt ∈ J := by
          have hdiff : z * r_elt - j_elt ∈ pMR :=
            Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hj_eq, sub_self])
          have heq : z * r_elt = j_elt + (z * r_elt - j_elt) := by ring
          rw [heq]
          exact J.add_mem hj_elt (hpMR_le_J hdiff)
        have hr_max : r_elt ∈ maximalIdeal R := by
          by_contra hnot
          have hru : IsUnit r_elt := IsLocalRing.notMem_maximalIdeal.mp hnot
          obtain ⟨u', hu'⟩ := hru
          have hzJ : z ∈ J := by
            have h1 : z = (z * r_elt) * (u'⁻¹ : Rˣ) := by
              rw [← hu', mul_assoc, Units.mul_inv, mul_one]
            rw [h1]
            exact J.mul_mem_right _ hzr_mem
          exact IsRegularLocalRing.prod_pow_notMem_ofList_map_pow_succ hx_sop t hzJ
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr_max)
      have hlt_inj : Function.Injective (LinearMap.lTensor Abar μ) :=
        Module.Flat.lTensor_preserves_injective_linearMap μ hμ_inj
      let ybar : Abar := Ideal.Quotient.mk pMA' ((g_k r).untilt * (w_k r).untilt)
      have hyz_mem : ybar * algebraMap Rbar Abar zbar ∈ I_J.map (algebraMap Rbar Abar) := by
        have hmap_J : I_J.map (algebraMap Rbar Abar) =
            (J.map (algebraMap R A')).map (Ideal.Quotient.mk pMA') := by
          dsimp only [I_J]
          rw [Ideal.map_map, Ideal.map_map]
          have hcomp : (algebraMap Rbar Abar).comp (Ideal.Quotient.mk pMR) =
              (Ideal.Quotient.mk pMA').comp (algebraMap R A') := RingHom.ext fun c ↦ by
            rw [RingHom.comp_apply, RingHom.comp_apply, ← Ideal.Quotient.algebraMap_eq,
              ← IsScalarTower.algebraMap_apply R Rbar, IsScalarTower.algebraMap_apply R A',
              Ideal.Quotient.algebraMap_eq]
          rw [hcomp]
        rw [hmap_J]
        have halg_z : algebraMap Rbar Abar zbar = Ideal.Quotient.mk pMA' (algebraMap R A' z) := by
          dsimp only [zbar]
          rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply R Rbar,
            IsScalarTower.algebraMap_apply R A', Ideal.Quotient.algebraMap_eq]
        rw [halg_z, ← map_mul]
        exact Ideal.mem_map_of_mem _ hmem_J'
      have htmul0 : (LinearMap.lTensor Abar μ) (ybar ⊗ₜ[Rbar] (1 : Rbar ⧸ I_m)) = 0 := by
        rw [LinearMap.lTensor_tmul]
        have hμ1 : μ (1 : Rbar ⧸ I_m) = zbar • (1 : Rbar ⧸ I_J) := by
          change Ideal.Quotient.mk I_J (zbar * 1) = zbar • Ideal.Quotient.mk I_J 1
          rw [mul_one, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_one, mul_one]
        rw [hμ1, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
        have h0 : Ideal.Quotient.mk (I_J.map (algebraMap Rbar Abar))
            (ybar * algebraMap Rbar Abar zbar) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hyz_mem
        rw [← Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk Abar I_J, h0, map_zero]
      have htmul_m0 : ybar ⊗ₜ[Rbar] (1 : Rbar ⧸ I_m) = 0 :=
        hlt_inj (htmul0.trans (map_zero _).symm)
      have hy_mem_Im : ybar ∈ I_m.map (algebraMap Rbar Abar) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        apply (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Abar I_m).injective
        rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk, map_zero]
        exact htmul_m0
      have hmap_m : I_m.map (algebraMap Rbar Abar) =
          ((maximalIdeal R).map (algebraMap R A')).map (Ideal.Quotient.mk pMA') := by
        dsimp only [I_m]
        rw [Ideal.map_map, Ideal.map_map]
        have hcomp : (algebraMap Rbar Abar).comp (Ideal.Quotient.mk pMR) =
            (Ideal.Quotient.mk pMA').comp (algebraMap R A') := RingHom.ext fun c ↦ by
          rw [RingHom.comp_apply, RingHom.comp_apply, ← Ideal.Quotient.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply R Rbar, IsScalarTower.algebraMap_apply R A',
            Ideal.Quotient.algebraMap_eq]
        rw [hcomp]
      rw [hmap_m, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy_mem_Im
      obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := hy_mem_Im
      have hdiff : (g_k r).untilt * (w_k r).untilt - w₀ ∈ pMA' :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hw₀_eq, sub_self])
      have hpMA'_le : pMA' ≤ (maximalIdeal R).map (algebraMap R A') := Ideal.map_mono hpMR_le_max
      have heq : (g_k r).untilt * (w_k r).untilt =
          w₀ + ((g_k r).untilt * (w_k r).untilt - w₀) := by ring
      rw [heq]
      exact Ideal.add_mem _ hw₀_mem (hpMA'_le hdiff)
    -- Raise to the `p ^ r`-th power and descend via faithful flatness modulo `p ^ (p ^ r)`.
    have hiter : ∀ (n : ℕ) (s : PreTilt A' p),
        ((_root_.frobeniusEquiv (PreTilt A' p) p).symm^[n] s) ^ (p ^ n) = s := by
      intro n
      induction n with
      | zero => intro s; simp
      | succ n ih =>
        intro s
        rw [Function.iterate_succ_apply', pow_succ', pow_mul, frobeniusEquiv_symm_pow_p, ih]
    obtain ⟨uA, huA⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ_dist
    have hθξ : WittVector.fontaineTheta A' p ξ = 0 :=
      RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)
    have hw_eq : (ξ.coeff 0).untilt =
        -(WittVector.fontaineTheta A' p (uA : WittVector p (PreTilt A' p))) * (p : A') := by
      have h2 := congrArg (WittVector.fontaineTheta A' p) huA
      rw [hθξ, map_add, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast] at h2
      linear_combination -h2
    have huA_u : IsUnit (-(WittVector.fontaineTheta A' p (uA : WittVector p (PreTilt A' p)))) :=
      (uA.isUnit.map (WittVector.fontaineTheta A' p)).neg
    obtain ⟨uA', huA'⟩ := huA_u
    have hpow_mem : algebraMap R A' ((p : R) * g) ∈
        ((maximalIdeal R) ^ (p ^ r)).map (algebraMap R A') := by
      have h1 : ((g_k r).untilt * (w_k r).untilt) ^ (p ^ r) ∈
          ((maximalIdeal R) ^ (p ^ r)).map (algebraMap R A') := by
        rw [Ideal.map_pow]
        exact Ideal.pow_mem_pow hmem_maxA' (p ^ r)
      have h2 : ((g_k r).untilt * (w_k r).untilt) ^ (p ^ r) =
          (uA' : A') * algebraMap R A' ((p : R) * g) := by
        rw [mul_pow, ← map_pow, ← map_pow, hiter, hiter, hg_tilt, hw_eq, ← huA', map_mul,
          map_natCast]
        ring
      rw [h2] at h1
      have h3 := Ideal.mul_mem_left _ ((uA'⁻¹ : A'ˣ) : A') h1
      rwa [← mul_assoc, Units.inv_mul, one_mul] at h3
    let N := p ^ r
    let pNR : Ideal R := Ideal.span {(p : R) ^ N}
    let pNA' : Ideal A' := pNR.map (algebraMap R A')
    have hffN : Module.FaithfullyFlat (R ⧸ pNR) (A' ⧸ pNA') := hRA'_ff N
    have hpNR_le : pNR ≤ (maximalIdeal R) ^ N :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow hp_mem_max N)
    let IN_mod : Ideal (R ⧸ pNR) := ((maximalIdeal R) ^ N).map (Ideal.Quotient.mk pNR)
    have hmem_mod_A' : algebraMap (R ⧸ pNR) (A' ⧸ pNA')
        (Ideal.Quotient.mk pNR ((p : R) * g)) ∈
        IN_mod.map (algebraMap (R ⧸ pNR) (A' ⧸ pNA')) := by
      have hmap_I : IN_mod.map (algebraMap (R ⧸ pNR) (A' ⧸ pNA')) =
          (((maximalIdeal R) ^ N).map (algebraMap R A')).map (Ideal.Quotient.mk pNA') := by
        dsimp only [IN_mod]
        rw [Ideal.map_map, Ideal.map_map]
        have hcomp : (algebraMap (R ⧸ pNR) (A' ⧸ pNA')).comp (Ideal.Quotient.mk pNR) =
            (Ideal.Quotient.mk pNA').comp (algebraMap R A') := RingHom.ext fun c ↦ by
          rw [RingHom.comp_apply, RingHom.comp_apply, ← Ideal.Quotient.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply R (R ⧸ pNR), IsScalarTower.algebraMap_apply R A',
            Ideal.Quotient.algebraMap_eq]
        rw [hcomp]
      rw [hmap_I]
      have halg : algebraMap (R ⧸ pNR) (A' ⧸ pNA') (Ideal.Quotient.mk pNR ((p : R) * g)) =
          Ideal.Quotient.mk pNA' (algebraMap R A' ((p : R) * g)) := by
        rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply R (R ⧸ pNR),
          IsScalarTower.algebraMap_apply R A', Ideal.Quotient.algebraMap_eq]
      rw [halg]
      exact Ideal.mem_map_of_mem _ hpow_mem
    have hmem_mod_R : Ideal.Quotient.mk pNR ((p : R) * g) ∈ IN_mod := by
      have hcomap := Ideal.comap_map_eq_self_of_faithfullyFlat (B := A' ⧸ pNA') IN_mod
      rw [← hcomap]
      exact hmem_mod_A'
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem_mod_R
    obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := hmem_mod_R
    have hdiff : (p : R) * g - w₀ ∈ pNR :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hw₀_eq, sub_self])
    have heq : (p : R) * g = w₀ + ((p : R) * g - w₀) := by ring
    rw [heq]
    exact Ideal.add_mem _ hw₀_mem (hpNR_le hdiff)
  -- Krull's Intersection Theorem: `(p : R) * g ∈ ⋂_n 𝔪 ^ n = ⊥`, contradiction!
  have hpg_all : (p : R) * g ∈ ⨅ n : ℕ, (maximalIdeal R) ^ n := by
    rw [Ideal.mem_iInf]
    intro n
    let r := max 1 n
    have hr : 1 ≤ r := le_max_left 1 n
    have hnr : n ≤ p ^ r := le_trans (le_max_right 1 n)
      (le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le r))
    exact Ideal.pow_le_pow_right hnr (hpg_pow r hr)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R)
    (Ideal.IsMaximal.ne_top inferInstance), Ideal.mem_bot] at hpg_all
  exact mul_ne_zero hp_ne hg_ne hpg_all

/-- **Mixed-Characteristic Direct Summand Theorem (arbitrary residue field)**: drop the
perfection hypothesis on `ResidueField R` via `exists_faithfullyFlat_perfectResidueField`. -/
private theorem isLinearlySplit_of_complete_mixedChar_domain {R S : Type u} [CommRing R]
    [IsRegularLocalRing R] [CharZero R] (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p]
    [CommRing S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S)) :
    Algebra.IsLinearlySplit R S := by
  obtain ⟨R', _, _, _, _, _, _, _, hR'_perf, _⟩ :=
    exists_faithfullyFlat_perfectResidueField (R := R) (p := p)
  have hRS_fp : Module.FinitePresentation R S := Module.finitePresentation_of_finite R S
  refine isLinearlySplit_of_faithfullyFlat (A := R') ?_
  have hinj' : Function.Injective (algebraMap R' (R' ⊗[R] S)) :=
    algebraMap_baseChange_injective_of_flat hinj
  refine isLinearlySplit_of_isDomain_quotient hinj' fun Q hQ_prime hQ_comap ↦ ?_
  have : IsDomain ((R' ⊗[R] S) ⧸ Q) := Ideal.Quotient.isDomain Q
  have hinjQ : Function.Injective (algebraMap R' ((R' ⊗[R] S) ⧸ Q)) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    ext x
    simp only [RingHom.mem_ker, Ideal.mem_bot]
    change Ideal.Quotient.mk Q (algebraMap R' (R' ⊗[R] S) x) = 0 ↔ x = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.mem_comap (f := algebraMap R' (R' ⊗[R] S))).symm.trans (by
      rw [hQ_comap, Ideal.mem_bot])
  exact isLinearlySplit_of_complete_mixedChar_perfectResidueField p hinjQ

/-- **André's Direct Summand Theorem** (under standard Lean axioms): for every commutative regular
ring `R` and
every module-finite commutative `R`-algebra `S` with injective structure homomorphism
`algebraMap R S`, `S` is `R`-linearly split (`Algebra.IsLinearlySplit R S`). -/
theorem isLinearlySplit_of_finite {R : Type u} {S : Type v} [CommRing R] [IsRegularRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S]
    (hinj : Function.Injective (algebraMap R S)) :
    Algebra.IsLinearlySplit R S :=
  isLinearlySplit_of_complete_mixedChar hinj fun _ _ _ _ _ _ p _ _ _ _ _ _ h ↦
    isLinearlySplit_of_complete_mixedChar_domain p h

end FinalAssembly

end DirectSummand

