module

public import PaperLib.Algebra.CharP.ArtinSchreier
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.FieldTheory.ArtinSchreier.Basic

import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.FieldTheory.RatFunc.Degree
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Artin–Schreier Polynomials, Closed Fields, Unit-Trace Normal Bases, and Cokernel Composita

This module bridges `TauCeti.FieldTheory.ArtinSchreier.Basic` and
`PaperLib.Algebra.CharP.ArtinSchreier` to develop Artin–Schreier polynomials, Artin–Schreier
closed fields, unit-trace Galois normal bases, and Artin–Schreier cokernel composita over `RatFunc`:

## Main declarations

* `RingHom.map_zmodCast`: characteristic-`p` ring homomorphisms preserve `ZMod.cast`.
* `Polynomial.artinSchreier`, `Polynomial.aeval_artinSchreier_eq_zero_iff_exists_zmod`,
  `Polynomial.map_artinSchreier_eq_prod`, `Polynomial.irreducible_artinSchreier_iff`,
  `Polynomial.exists_aeval_artinSchreier_eq_zero_of_isSepClosed`
* `IntermediateField.isSplittingField_adjoin_artinSchreier`,
  `IntermediateField.finrank_eq_of_aeval_artinSchreier_eq_zero_of_adjoin_eq_top`,
  `IntermediateField.minpoly_eq_artinSchreier_of_notMem_bot`,
  `IntermediateField.artinSchreierAutEquivZMod`, `AdjoinRoot.isGalois_artinSchreier`
* `Field.IsArtinSchreierClosed`, `Field.isArtinSchreierClosed_iff_surjective_artinSchreierHom`,
  `IsGalois.exists_normalBasis_trace_eq_one`
* `Field.ArtinSchreierCoker`, `Field.artinSchreierCokerMk`,
  `Field.ArtinSchreierCoker.exists_eq_smul_of_mem_adjoin`,
  `RatFunc.linearIndependent_artinSchreierCokerMk`,
  `RatFunc.exists_elementaryAbelian_artinSchreier_compositum`
-/

@[expose] public section

open Polynomial IntermediateField

/-- Every ring homomorphism between rings of characteristic `p` preserves `ZMod.cast`. -/
theorem RingHom.map_zmodCast {p : ℕ} {R S : Type*} [Ring R] [Ring S] [CharP R p] [CharP S p]
    (f : R →+* S) (c : ZMod p) : f (ZMod.cast c : R) = (ZMod.cast c : S) := by
  simpa [ZMod.castHom_apply] using
    RingHom.congr_fun
      (RingHom.ext_zmod (f.comp (ZMod.castHom dvd_rfl R)) (ZMod.castHom dvd_rfl S)) c

/-! ### 1. Artin–Schreier Polynomials and Bridges to `TauCeti.ArtinSchreier` -/

namespace Polynomial

section CommRing
variable {R : Type*} [CommRing R]

/-- The Artin–Schreier polynomial `X ^ p - X - C a` over a commutative ring `R`. -/
noncomputable def artinSchreier (p : ℕ) (a : R) : R[X] := X ^ p - X - C a

/-- Definitional unfolding of `Polynomial.artinSchreier p a`. -/
theorem artinSchreier_def (p : ℕ) (a : R) : artinSchreier p a = X ^ p - X - C a := rfl

/-- Evaluation of `Polynomial.artinSchreier p a` at `x : R`. -/
@[simp, grind =]
theorem eval_artinSchreier (p : ℕ) (a x : R) : (artinSchreier p a).eval x = x ^ p - x - a := by
  simp [artinSchreier]

/-- Evaluation of `Polynomial.artinSchreier p a` along a ring homomorphism `f : R →+* S`. -/
@[simp, grind =]
theorem eval₂_artinSchreier {S : Type*} [CommRing S] (f : R →+* S) (p : ℕ) (a : R) (x : S) :
    (artinSchreier p a).eval₂ f x = x ^ p - x - f a := by simp [artinSchreier]

/-- Mapping `Polynomial.artinSchreier p a` along a ring homomorphism `f : R →+* S`. -/
@[simp, grind =] theorem map_artinSchreier {S : Type*} [CommRing S] (f : R →+* S) (p : ℕ) (a : R) :
    (artinSchreier p a).map f = artinSchreier p (f a) := by simp [artinSchreier]

/-- `x : R` is a root of `Polynomial.artinSchreier p a` if and only if `x ^ p - x = a`. -/
@[grind =] theorem isRoot_artinSchreier_iff (p : ℕ) (a x : R) :
    (artinSchreier p a).IsRoot x ↔ x ^ p - x = a := by
  rw [IsRoot.def, eval_artinSchreier, sub_eq_zero]

/-- Algebra evaluation of `Polynomial.artinSchreier p a` at `x : S`. -/
@[simp, grind =]
theorem aeval_artinSchreier {S : Type*} [CommRing S] [Algebra R S] (p : ℕ) (a : R) (x : S) :
    aeval x (artinSchreier p a) = x ^ p - x - algebraMap R S a := by simp [artinSchreier]

/-- `x : S` is a root of `Polynomial.artinSchreier p a` iff `x ^ p - x = algebraMap R S a`. -/
theorem aeval_artinSchreier_eq_zero_iff {S : Type*} [CommRing S] [Algebra R S] (p : ℕ) (a : R)
    (x : S) : aeval x (artinSchreier p a) = 0 ↔ x ^ p - x = algebraMap R S a := by
  rw [aeval_artinSchreier, sub_eq_zero]

/-- Evaluating `Polynomial.artinSchreier p a` equals `ExpChar.artinSchreierHom R p x - a`. -/
theorem eval_artinSchreier_eq_artinSchreierHom_sub (p : ℕ) [ExpChar R p] (a x : R) :
    (artinSchreier p a).eval x = ExpChar.artinSchreierHom R p x - a := by simp

private lemma degree_X_add_C_lt_X_pow [Nontrivial R] {p : ℕ} (hp : 1 < p) (a : R) :
    (X + C a : R[X]).degree < (X ^ p : R[X]).degree := by
  rw [degree_X_pow]
  exact (degree_add_le X (C a)).trans_lt
    (max_lt_iff.mpr ⟨by simpa using hp, degree_C_le.trans_lt (by simpa using zero_lt_one.trans hp)⟩)

/-- Over a nontrivial commutative ring, `Polynomial.artinSchreier p a` has degree `p` (`1 < p`). -/
@[simp, grind =] theorem degree_artinSchreier [Nontrivial R] {p : ℕ} (hp : 1 < p) (a : R) :
    (artinSchreier p a).degree = p := by
  rw [artinSchreier, sub_sub, degree_sub_eq_left_of_degree_lt (degree_X_add_C_lt_X_pow hp a),
    degree_X_pow]

/-- Over a nontrivial commutative ring `R`, `Polynomial.artinSchreier p a` has `natDegree` `p`. -/
@[simp, grind =] theorem natDegree_artinSchreier [Nontrivial R] {p : ℕ} (hp : 1 < p) (a : R) :
    (artinSchreier p a).natDegree = p := natDegree_eq_of_degree_eq_some (degree_artinSchreier hp a)

/-- For `1 < p`, `Polynomial.artinSchreier p a` is monic over any commutative ring `R`. -/
theorem monic_artinSchreier {p : ℕ} (hp : 1 < p) (a : R) : (artinSchreier p a).Monic := by
  nontriviality R; rw [artinSchreier, sub_sub]
  exact (monic_X_pow p).sub_of_left (degree_X_add_C_lt_X_pow hp a)

/-- Over a nontrivial commutative ring `R`, `Polynomial.artinSchreier p a ≠ 0` whenever `1 < p`. -/
theorem artinSchreier_ne_zero [Nontrivial R] {p : ℕ} (hp : 1 < p) (a : R) :
    artinSchreier p a ≠ 0 := (monic_artinSchreier hp a).ne_zero

/-- In characteristic `p`, the formal derivative of `Polynomial.artinSchreier p a` is `-1`. -/
@[simp, grind =] theorem derivative_artinSchreier (p : ℕ) [CharP R p] (a : R) :
    derivative (artinSchreier p a) = -1 := by simp [artinSchreier, derivative_X_pow]

/-- In characteristic `p`, `Polynomial.artinSchreier p a` is separable over `R`. -/
theorem separable_artinSchreier (p : ℕ) [CharP R p] (a : R) : (artinSchreier p a).Separable :=
  ⟨0, -1, by simp [derivative_artinSchreier]⟩

end CommRing
section RootTranslates
private lemma add_zmodCast_injective {L : Type*} [Field L] (p : ℕ) [CharP L p]
    (θ : L) : Function.Injective (fun c : ZMod p ↦ θ + (ZMod.cast c : L)) := fun _ _ hij ↦
  ZMod.castHom_injective L (add_left_cancel hij)

/-- Over any separably closed extension `L` of a characteristic-`p` field `K` (`1 < p`),
`Polynomial.artinSchreier p a` has a root in `L`. -/
theorem exists_aeval_artinSchreier_eq_zero_of_isSepClosed (L : Type*) {K : Type*}
    [Field K] [Field L] [Algebra K L] [IsSepClosed L] {p : ℕ} [CharP K p] (hp : 1 < p) (a : K) :
    ∃ θ : L, aeval θ (artinSchreier p a) = 0 := by
  obtain ⟨θ, hθ⟩ := IsSepClosed.exists_eval₂_eq_zero_of_injective (algebraMap K L)
    (algebraMap K L).injective (artinSchreier p a)
    (by rw [degree_artinSchreier hp]; exact Nat.cast_ne_zero.mpr (by omega))
    (separable_artinSchreier p a)
  exact ⟨θ, by simpa [aeval_def] using hθ⟩

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Translating a root `θ : L` of `Polynomial.artinSchreier p a` by `ZMod.cast c` gives a root. -/
theorem aeval_add_zmodCast_artinSchreier (p : ℕ) [Fact p.Prime] [CharP K p] {a : K} {θ : L}
    (hθ : aeval θ (artinSchreier p a) = 0) (c : ZMod p) :
    aeval (θ + (ZMod.cast c : L)) (artinSchreier p a) = 0 := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  rw [aeval_artinSchreier_eq_zero_iff] at hθ ⊢
  have hadd := map_add (ExpChar.artinSchreierHom L p) θ (ZMod.cast c : L)
  simp only [ExpChar.artinSchreierHom_apply, ← ZMod.cast_pow' c p, ZMod.pow_card, sub_self,
    add_zero] at hadd
  exact hadd.trans hθ

/-- **Root-set characterization of `Polynomial.artinSchreier` by `ZMod p`-translates**. -/
theorem aeval_artinSchreier_eq_zero_iff_exists_zmod (p : ℕ) [Fact p.Prime] [CharP K p] {a : K}
    {θ : L} (hθ : aeval θ (artinSchreier p a) = 0) (x : L) :
    aeval x (artinSchreier p a) = 0 ↔ ∃ c : ZMod p, x = θ + (ZMod.cast c : L) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ aeval_add_zmodCast_artinSchreier p hθ c⟩
  rw [aeval_artinSchreier_eq_zero_iff] at hθ hx
  have hker : x - θ ∈ (ExpChar.iterateArtinSchreierHom L p 1).ker := by
    rw [AddMonoidHom.mem_ker, ExpChar.iterateArtinSchreierHom_one, map_sub,
      ExpChar.artinSchreierHom_apply, ExpChar.artinSchreierHom_apply, hx, hθ, sub_self]
  rw [ExpChar.ker_iterateArtinSchreierHom, Subring.mem_toAddSubgroup,
    ExpChar.frobeniusFixedSubring_one_eq_range_castHom L p] at hker
  obtain ⟨c, hc⟩ := hker
  exact ⟨c, eq_add_of_sub_eq' (hc.symm.trans (ZMod.castHom_apply c))⟩

/-- **Complete linear factorization of `Polynomial.artinSchreier`** in prime characteristic `p`. -/
theorem map_artinSchreier_eq_prod (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : K} {θ : L} (hθ : aeval θ (artinSchreier p a) = 0) :
    (artinSchreier p a).map (algebraMap K L) = ∏ c : ZMod p, (X - C (θ + (ZMod.cast c : L))) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  rw [map_artinSchreier]
  have hPmonic : (artinSchreier p (algebraMap K L a)).Monic := monic_artinSchreier hp1 _
  have hPdeg : (artinSchreier p (algebraMap K L a)).natDegree = p := natDegree_artinSchreier hp1 _
  let S : Finset L := Finset.univ.image (fun c : ZMod p ↦ θ + (ZMod.cast c : L))
  have hScard : S.card = p := by
    rw [Finset.card_image_of_injective _ (add_zmodCast_injective p θ), Finset.card_univ, ZMod.card]
  have hS : ∀ x ∈ S, (artinSchreier p (algebraMap K L a)).eval x = 0 := by
    rintro x hx; rcases Finset.mem_image.mp hx with ⟨c, -, rfl⟩
    rw [← map_artinSchreier, eval_map_algebraMap]; exact aeval_add_zmodCast_artinSchreier p hθ c
  have hroots : (artinSchreier p (algebraMap K L a)).roots = S.val :=
    roots_eq_of_natDegree_le_card_of_ne_zero hS (hPdeg.trans_le hScard.ge) hPmonic.ne_zero
  have hcard : Multiset.card (artinSchreier p (algebraMap K L a)).roots =
      (artinSchreier p (algebraMap K L a)).natDegree := by
    rw [hroots, Finset.card_val, hScard, hPdeg]
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPmonic hcard, hroots,
    ← Finset.prod_eq_multiset_prod,
    Finset.prod_image (fun _ _ _ _ hij ↦ add_zmodCast_injective p θ hij)]

/-- Bridging `TauCeti.ArtinSchreier.splits`: `Polynomial.artinSchreier p a` splits over `L`. -/
theorem splits_artinSchreier_of_aeval_eq_zero (p : ℕ) [CharP K p]
    {a : K} {θ : L} (hθ : aeval θ (artinSchreier p a) = 0) :
    ((artinSchreier p a).map (algebraMap K L)).Splits :=
  TauCeti.ArtinSchreier.splits ((aeval_artinSchreier_eq_zero_iff p a θ).mp hθ)

/-- Bridging `TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C_iff` for `artinSchreier p a`. -/
theorem irreducible_artinSchreier_iff (p : ℕ) [Fact p.Prime] [CharP K p] (a : K) :
    Irreducible (artinSchreier p a) ↔ ∀ w : K, w ^ p - w ≠ a :=
  TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C_iff p

end RootTranslates
end Polynomial

namespace IntermediateField
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private lemma adjoin_gen_pow_sub_eq {p : ℕ} {a : K} {θ : L}
    (hθ : aeval θ (artinSchreier p a) = 0) :
    (AdjoinSimple.gen K θ) ^ p - AdjoinSimple.gen K θ = algebraMap K K⟮θ⟯ a :=
  K⟮θ⟯.val.injective (by simpa using (aeval_artinSchreier_eq_zero_iff p a θ).mp hθ)

/-- Any root `θ : L` of `Polynomial.artinSchreier p a` (`1 < p`) is integral over `K`. -/
theorem isIntegral_of_aeval_artinSchreier_eq_zero {p : ℕ} (hp : 1 < p)
    {a : K} {θ : L} (hθ : aeval θ (artinSchreier p a) = 0) : IsIntegral K θ :=
  ⟨artinSchreier p a, monic_artinSchreier hp a, hθ⟩

/-- For `1 < p`, `K⟮θ⟯ / K` generated by a root of `Polynomial.artinSchreier p a` is finite. -/
theorem finiteDimensional_adjoin_of_aeval_artinSchreier_eq_zero {p : ℕ} (hp : 1 < p)
    {a : K} {θ : L} (hθ : aeval θ (artinSchreier p a) = 0) : FiniteDimensional K K⟮θ⟯ :=
  adjoin.finiteDimensional (isIntegral_of_aeval_artinSchreier_eq_zero hp hθ)

/-- If `K⟮θ⟯ = ⊤` for a root `θ : L` of `Polynomial.artinSchreier p a` (`1 < p`), then `L / K`
is finite-dimensional. -/
theorem finiteDimensional_of_aeval_artinSchreier_eq_zero_of_adjoin_eq_top {p : ℕ} (hp : 1 < p)
    {a : K} {θ : L} (hθ : aeval θ (artinSchreier p a) = 0)
    (htop : (K⟮θ⟯ : IntermediateField K L) = ⊤) : FiniteDimensional K L :=
  have : FiniteDimensional K (⊤ : IntermediateField K L) :=
    htop ▸ finiteDimensional_adjoin_of_aeval_artinSchreier_eq_zero hp hθ
  Module.Finite.equiv (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv

section CharP
variable (p : ℕ) [CharP K p] {a : K} {θ : L}

/-- Bridging `TauCeti.ArtinSchreier.isSplittingField` for `K⟮θ⟯`. -/
theorem isSplittingField_adjoin_artinSchreier (hθ : aeval θ (artinSchreier p a) = 0) :
    IsSplittingField K K⟮θ⟯ (artinSchreier p a) :=
  TauCeti.ArtinSchreier.isSplittingField (adjoin_gen_pow_sub_eq hθ)
    (adjoin_adjoinSimple_gen_eq_top θ)

/-- Bridging `TauCeti.ArtinSchreier.isGalois` for `K⟮θ⟯ / K`. -/
theorem isGalois_adjoin_of_aeval_artinSchreier_eq_zero (hθ : aeval θ (artinSchreier p a) = 0) :
    IsGalois K K⟮θ⟯ :=
  TauCeti.ArtinSchreier.isGalois (adjoin_gen_pow_sub_eq hθ) (adjoin_adjoinSimple_gen_eq_top θ)

/-- Every simple Artin–Schreier extension `K⟮θ⟯ / K` in characteristic `p` is separable. -/
theorem isSeparable_adjoin_of_aeval_artinSchreier_eq_zero (hθ : aeval θ (artinSchreier p a) = 0) :
    Algebra.IsSeparable K K⟮θ⟯ :=
  (isGalois_adjoin_of_aeval_artinSchreier_eq_zero p hθ).to_isSeparable

/-- Every simple Artin–Schreier extension `K⟮θ⟯ / K` in characteristic `p` is normal. -/
theorem normal_adjoin_of_aeval_artinSchreier_eq_zero (hθ : aeval θ (artinSchreier p a) = 0) :
    Normal K K⟮θ⟯ := (isGalois_adjoin_of_aeval_artinSchreier_eq_zero p hθ).to_normal

/-- Bridging `TauCeti.ArtinSchreier.isCyclic` for `Gal(K⟮θ⟯/K)`. -/
theorem isCyclic_gal_adjoin_of_aeval_artinSchreier_eq_zero (hθ : aeval θ (artinSchreier p a) = 0) :
    IsCyclic Gal(K⟮θ⟯/K) :=
  TauCeti.ArtinSchreier.isCyclic (adjoin_gen_pow_sub_eq hθ) (adjoin_adjoinSimple_gen_eq_top θ)

end CharP

private lemma forall_pow_sub_ne_of_notMem_bot (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : K} {θ : L} (hθ : aeval θ (artinSchreier p a) = 0)
    (hnot : θ ∉ (⊥ : IntermediateField K L)) : ∀ w : K, w ^ p - w ≠ a := by
  intro w hw
  have hroot_w : aeval (algebraMap K L w) (artinSchreier p a) = 0 := by
    rw [aeval_artinSchreier_eq_zero_iff, ← map_pow, ← map_sub, hw]
  obtain ⟨c, hc⟩ := (aeval_artinSchreier_eq_zero_iff_exists_zmod p hroot_w θ).mp hθ
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  apply hnot; rw [hc, ← ZMod.natCast_val c]
  exact (⊥ : IntermediateField K L).add_mem (IntermediateField.algebraMap_mem _ w) (natCast_mem _ _)

/-- Bridging `TauCeti.ArtinSchreier.finrank_eq`: `[K⟮θ⟯ : K] = p` when `θ ∉ ⊥`. -/
theorem finrank_adjoin_eq_of_aeval_artinSchreier_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : K} {θ : L} (hθ : aeval θ (artinSchreier p a) = 0)
    (hnot : θ ∉ (⊥ : IntermediateField K L)) : Module.finrank K K⟮θ⟯ = p :=
  TauCeti.ArtinSchreier.finrank_eq (adjoin_gen_pow_sub_eq hθ) (adjoin_adjoinSimple_gen_eq_top θ)
    (forall_pow_sub_ne_of_notMem_bot p hθ hnot)

/-- If `K⟮θ⟯ = ⊤` for a root `θ ∉ ⊥` of `Polynomial.artinSchreier p a`, then `[L : K] = p`. -/
theorem finrank_eq_of_aeval_artinSchreier_eq_zero_of_adjoin_eq_top (p : ℕ) [Fact p.Prime]
    [CharP K p] {a : K} {θ : L} (hθ : aeval θ (artinSchreier p a) = 0)
    (hnot : θ ∉ (⊥ : IntermediateField K L)) (htop : (K⟮θ⟯ : IntermediateField K L) = ⊤) :
    Module.finrank K L = p := by
  have h1 := finrank_adjoin_eq_of_aeval_artinSchreier_eq_zero p hθ hnot
  rw [htop] at h1
  exact (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv.finrank_eq.symm.trans h1

/-- When `θ ∉ (⊥ : IntermediateField K L)`, `minpoly K θ = Polynomial.artinSchreier p a`. -/
theorem minpoly_eq_artinSchreier_of_notMem_bot (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : K} {θ : L} (hθ : aeval θ (artinSchreier p a) = 0)
    (hnot : θ ∉ (⊥ : IntermediateField K L)) : minpoly K θ = artinSchreier p a := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hint := isIntegral_of_aeval_artinSchreier_eq_zero hp1 hθ
  have hdeg : (minpoly K θ).natDegree = p :=
    (adjoin.finrank hint).symm.trans (finrank_adjoin_eq_of_aeval_artinSchreier_eq_zero p hθ hnot)
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (monic_artinSchreier hp1 a)
    (minpoly.dvd K θ hθ) ((natDegree_artinSchreier hp1 a).trans_le hdeg.ge)).symm

end IntermediateField
end

public section
open Polynomial IntermediateField
namespace IntermediateField
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Canonical isomorphism `Gal(K⟮θ⟯/K) ≃* Multiplicative (ZMod p)` via `TauCeti.ArtinSchreier`. -/
noncomputable def artinSchreierAutEquivZMod (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : K} {θ : L} (hθ : aeval θ (artinSchreier p a) = 0)
    (hnot : θ ∉ (⊥ : IntermediateField K L)) : Gal(K⟮θ⟯/K) ≃* Multiplicative (ZMod p) :=
  TauCeti.ArtinSchreier.autEquivZmod (adjoin_gen_pow_sub_eq hθ) (adjoin_adjoinSimple_gen_eq_top θ)
    (forall_pow_sub_ne_of_notMem_bot p hθ hnot)

/-- Action of `σ : Gal(K⟮θ⟯/K)` on the generator `AdjoinSimple.gen K θ` in terms of
`artinSchreierAutEquivZMod`. -/
theorem artinSchreierAutEquivZMod_apply_gen (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : K} {θ : L} (hθ : aeval θ (artinSchreier p a) = 0)
    (hnot : θ ∉ (⊥ : IntermediateField K L)) (σ : Gal(K⟮θ⟯/K)) :
    σ (AdjoinSimple.gen K θ) =
      AdjoinSimple.gen K θ + (ZMod.cast (artinSchreierAutEquivZMod p hθ hnot σ).toAdd : K⟮θ⟯) := by
  dsimp [artinSchreierAutEquivZMod]
  rw [TauCeti.ArtinSchreier.autEquivZmod_apply,
    TauCeti.ArtinSchreier.aut_apply_eq_add_translationHom]

/-- Action of `(artinSchreierAutEquivZMod p hθ hnot).symm c` on `AdjoinSimple.gen K θ`. -/
@[simp] theorem artinSchreierAutEquivZMod_symm_apply_gen (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : K} {θ : L} (hθ : aeval θ (artinSchreier p a) = 0)
    (hnot : θ ∉ (⊥ : IntermediateField K L)) (c : Multiplicative (ZMod p)) :
    (artinSchreierAutEquivZMod p hθ hnot).symm c (AdjoinSimple.gen K θ) =
      AdjoinSimple.gen K θ + (ZMod.cast c.toAdd : K⟮θ⟯) := by
  dsimp [artinSchreierAutEquivZMod]; rw [TauCeti.ArtinSchreier.autEquivZmod_symm_apply]

end IntermediateField
end

@[expose] public section
open Polynomial IntermediateField

namespace AdjoinRoot
variable {K : Type*} [Field K]

/-- Over any field `K` and `1 < p`, `AdjoinRoot (artinSchreier p a)` is finite-dimensional. -/
theorem finiteDimensional_artinSchreier_of_one_lt {p : ℕ} (hp : 1 < p) (a : K) :
    FiniteDimensional K (AdjoinRoot (artinSchreier p a)) :=
  PowerBasis.finite (AdjoinRoot.powerBasis (artinSchreier_ne_zero hp a))

/-- Over any field `K` and `1 < p`, `Module.finrank K (AdjoinRoot (artinSchreier p a)) = p`. -/
theorem finrank_artinSchreier_of_one_lt {p : ℕ} (hp : 1 < p) (a : K) :
    Module.finrank K (AdjoinRoot (artinSchreier p a)) = p := by
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis (artinSchreier_ne_zero hp a)),
    AdjoinRoot.powerBasis_dim, natDegree_artinSchreier hp a]

/-- Over any field `K` and prime `p`, `Module.finrank K (AdjoinRoot (artinSchreier p a)) = p`. -/
@[simp] theorem finrank_artinSchreier (p : ℕ) [Fact p.Prime] (a : K) :
    Module.finrank K (AdjoinRoot (artinSchreier p a)) = p :=
  finrank_artinSchreier_of_one_lt (Fact.out : p.Prime).one_lt a

section Irreducible
variable (p : ℕ) [CharP K p] (a : K) [Fact (Irreducible (artinSchreier p a))]

/-- When `artinSchreier p a` is irreducible in char `p`, `AdjoinRoot` is its splitting field. -/
theorem isSplittingField_artinSchreier :
    IsSplittingField K (AdjoinRoot (artinSchreier p a)) (artinSchreier p a) :=
  TauCeti.ArtinSchreier.isSplittingField (TauCeti.ArtinSchreier.root_pow_sub_root_of_dvd dvd_rfl)
    (IntermediateField.adjoin_root_eq_top (artinSchreier p a))

/-- When `artinSchreier p a` is irreducible in char `p`, `AdjoinRoot` is Galois over `K`. -/
theorem isGalois_artinSchreier : IsGalois K (AdjoinRoot (artinSchreier p a)) :=
  TauCeti.ArtinSchreier.isGalois (TauCeti.ArtinSchreier.root_pow_sub_root_of_dvd dvd_rfl)
    (IntermediateField.adjoin_root_eq_top (artinSchreier p a))

/-- When `artinSchreier p a` is irreducible in char `p`, `AdjoinRoot` is separable over `K`. -/
theorem isSeparable_artinSchreier : Algebra.IsSeparable K (AdjoinRoot (artinSchreier p a)) :=
  (isGalois_artinSchreier p a).to_isSeparable

/-- When `artinSchreier p a` is irreducible in char `p`, `AdjoinRoot` is normal over `K`. -/
theorem normal_artinSchreier : Normal K (AdjoinRoot (artinSchreier p a)) :=
  (isGalois_artinSchreier p a).to_normal

end Irreducible
end AdjoinRoot

/-! ### 2. Artin–Schreier Closed Fields and Prime Characteristic Transfer -/

namespace Field

/-- A field `K` is **Artin–Schreier closed** if for every prime `p = ringChar K` and `a : K`,
`∃ x : K, x ^ p - x = a`. -/
def IsArtinSchreierClosed (K : Type*) [Field K] : Prop :=
  ∀ p : ℕ, p.Prime → ringChar K = p → ∀ a : K, ∃ x : K, x ^ p - x = a

/-- Definitional characterization of `Field.IsArtinSchreierClosed K`. -/
@[simp, grind =] theorem isArtinSchreierClosed_iff (K : Type*) [Field K] :
    IsArtinSchreierClosed K ↔
      ∀ p : ℕ, p.Prime → ringChar K = p → ∀ a : K, ∃ x : K, x ^ p - x = a := Iff.rfl

/-- Formulation of `Field.IsArtinSchreierClosed` quantifying over `CharP K p`. -/
theorem isArtinSchreierClosed_iff_charP (K : Type*) [Field K] :
    IsArtinSchreierClosed K ↔
      ∀ p : ℕ, p.Prime → CharP K p → ∀ a : K, ∃ x : K, x ^ p - x = a := by
  rw [isArtinSchreierClosed_iff]
  exact ⟨fun h p hp _ ↦ h p hp (ringChar.eq K p), fun h p hp heq ↦ h p hp (heq ▸ ringChar.charP K)⟩

/-- Over `[Fact p.Prime] [CharP K p]`, `IsArtinSchreierClosed K` holds iff
`Function.Surjective (ExpChar.artinSchreierHom K p)`. -/
theorem isArtinSchreierClosed_iff_surjective_artinSchreierHom (K : Type*) [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] :
    IsArtinSchreierClosed K ↔ Function.Surjective (ExpChar.artinSchreierHom K p) := by
  rw [isArtinSchreierClosed_iff]
  refine ⟨fun h ↦ h p Fact.out (ringChar.eq K p), fun h q _ hq ↦ ?_⟩
  obtain rfl : p = q := (ringChar.eq K p).symm.trans hq; exact h

/-- Characterization of `Field.IsArtinSchreierClosed` via roots of `Polynomial.artinSchreier`. -/
theorem isArtinSchreierClosed_iff_exists_isRoot (K : Type*) [Field K] :
    IsArtinSchreierClosed K ↔
      ∀ p : ℕ, p.Prime → ringChar K = p → ∀ a : K, ∃ x : K, (artinSchreier p a).IsRoot x := by
  simp_rw [isArtinSchreierClosed_iff, isRoot_artinSchreier_iff]

/-- Every field of characteristic zero is Artin–Schreier closed. -/
theorem IsArtinSchreierClosed.of_charZero (K : Type*) [Field K] [CharZero K] :
    IsArtinSchreierClosed K :=
  fun _ hp hchar ↦ False.elim (hp.ne_zero (hchar.symm.trans (ringChar.eq_zero (R := K))))

/-- Every separably closed field is Artin–Schreier closed. -/
theorem IsArtinSchreierClosed.of_isSepClosed (K : Type*) [Field K] [IsSepClosed K] :
    IsArtinSchreierClosed K := by
  rw [isArtinSchreierClosed_iff_charP]; intro p hp _ a
  obtain ⟨x, hx⟩ := exists_aeval_artinSchreier_eq_zero_of_isSepClosed K hp.one_lt a
  exact ⟨x, (aeval_artinSchreier_eq_zero_iff p a x).mp hx⟩

/-- Every algebraically closed field is Artin–Schreier closed. -/
theorem IsArtinSchreierClosed.of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] :
    IsArtinSchreierClosed K := of_isSepClosed K

/-- An Artin–Schreier closed field of prime characteristic `p` has `K⟮θ⟯ = ⊥` for any root `θ` of
`Polynomial.artinSchreier p a`. -/
theorem IsArtinSchreierClosed.adjoin_eq_bot_of_aeval_artinSchreier_eq_zero
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (h : IsArtinSchreierClosed K) (p : ℕ) [Fact p.Prime] [CharP K p]
    {a : K} {θ : L} (hθ : aeval θ (artinSchreier p a) = 0) : K⟮θ⟯ = ⊥ := by
  rw [IntermediateField.adjoin_simple_eq_bot_iff]; by_contra hnot
  obtain ⟨x, hx⟩ := (isArtinSchreierClosed_iff_surjective_artinSchreierHom K p).mp h a
  have hirr : Irreducible (artinSchreier p a) :=
    IntermediateField.minpoly_eq_artinSchreier_of_notMem_bot p hθ hnot ▸ minpoly.irreducible
      (IntermediateField.isIntegral_of_aeval_artinSchreier_eq_zero (Fact.out : p.Prime).one_lt hθ)
  exact (irreducible_artinSchreier_iff p a).mp hirr x hx

/-- For every prime `p`, the finite prime field `ZMod p` is not Artin–Schreier closed. -/
theorem not_isArtinSchreierClosed_zmod (p : ℕ) [Fact p.Prime] :
    ¬ IsArtinSchreierClosed (ZMod p) := by
  rw [isArtinSchreierClosed_iff_surjective_artinSchreierHom (ZMod p) p]
  intro hsurj; obtain ⟨x, hx⟩ := hsurj 1; simp [ZMod.pow_card] at hx

/-- For every field `K`, `AlgebraicClosure K` is Artin–Schreier closed. -/
theorem isArtinSchreierClosed_algebraicClosure (K : Type*) [Field K] :
    IsArtinSchreierClosed (AlgebraicClosure K) :=
  IsArtinSchreierClosed.of_isAlgClosed (AlgebraicClosure K)

/-- Positive `[Nontrivial]` witness in prime characteristic `p`: `AlgebraicClosure (ZMod p)`. -/
theorem exists_isArtinSchreierClosed_charP (p : ℕ) [Fact p.Prime] :
    ∃ (K : Type) (_ : Field K) (_ : Nontrivial K) (_ : CharP K p), IsArtinSchreierClosed K :=
  ⟨AlgebraicClosure (ZMod p), inferInstance, inferInstance,
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p,
    isArtinSchreierClosed_algebraicClosure (ZMod p)⟩

/-- Negative `[Nontrivial]` witness in prime characteristic `p`: `ZMod p`. -/
theorem exists_not_isArtinSchreierClosed (p : ℕ) [Fact p.Prime] :
    ∃ (K : Type) (_ : Field K) (_ : Nontrivial K) (_ : CharP K p), ¬ IsArtinSchreierClosed K :=
  ⟨ZMod p, inferInstance, inferInstance, inferInstance, not_isArtinSchreierClosed_zmod p⟩

end Field

namespace RingEquiv

/-- `Field.IsArtinSchreierClosed` transfers forward along a ring isomorphism of fields. -/
theorem isArtinSchreierClosed {K L : Type*} [Field K] [Field L] (e : K ≃+* L)
    (h : Field.IsArtinSchreierClosed K) : Field.IsArtinSchreierClosed L := by
  rw [Field.isArtinSchreierClosed_iff_charP] at h ⊢; intro p hp _ a
  obtain ⟨x, hx⟩ := h p hp (charP_of_injective_ringHom e.symm.toRingHom.injective p) (e.symm a)
  exact ⟨e x, by rw [← map_pow, ← map_sub, hx, e.apply_symm_apply]⟩

/-- Two ring-isomorphic fields are simultaneously Artin–Schreier closed. -/
theorem isArtinSchreierClosed_iff {K L : Type*} [Field K] [Field L] (e : K ≃+* L) :
    Field.IsArtinSchreierClosed K ↔ Field.IsArtinSchreierClosed L :=
  ⟨e.isArtinSchreierClosed, e.symm.isArtinSchreierClosed⟩

end RingEquiv

/-! ### 3. Unit-Trace Normal Basis Theorem -/

/-- **Unit-trace normal basis theorem** for any finite Galois extension `E / k`. -/
theorem IsGalois.exists_normalBasis_trace_eq_one (k E : Type*) [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E] :
    ∃ (α : E) (b : Module.Basis Gal(E/k) k E),
      (∀ σ : Gal(E/k), b σ = σ α) ∧ Algebra.trace k E α = 1 ∧ ∑ σ : Gal(E/k), σ α = 1 := by
  let b₀ := IsGalois.normalBasis k E
  let β : E := b₀ 1
  have htr_ne : Algebra.trace k E β ≠ 0 := fun h0 ↦ by
    obtain ⟨y, hy⟩ := Algebra.trace_surjective k E (1 : k)
    have htr_b₀ : ∀ σ : Gal(E/k), Algebra.trace k E (b₀ σ) = 0 := fun σ ↦ by
      rw [IsGalois.normalBasis_apply]; apply (algebraMap k E).injective
      rw [map_zero, trace_eq_sum_automorphisms]
      have h0' : ∑ ρ : Gal(E/k), ρ β = 0 := by
        simpa [trace_eq_sum_automorphisms] using congr_arg (algebraMap k E) h0
      exact (Equiv.sum_comp (Equiv.mulRight σ) (fun ρ : Gal(E/k) ↦ ρ β)).trans h0'
    have hy0 : Algebra.trace k E y = 0 := by
      rw [← b₀.sum_repr y, map_sum]
      exact Finset.sum_eq_zero fun σ _ ↦ by rw [LinearMap.map_smul, htr_b₀ σ, smul_zero]
    exact one_ne_zero (hy.symm.trans hy0)
  let c : k := Algebra.trace k E β
  let u : kˣ := Units.mk0 c htr_ne
  refine ⟨c⁻¹ • β, b₀.unitsSMul (fun _ ↦ u⁻¹), fun σ ↦ ?_, by simp [c, inv_mul_cancel₀ htr_ne],
    by rw [← trace_eq_sum_automorphisms]; simp [c, inv_mul_cancel₀ htr_ne]⟩
  rw [Module.Basis.unitsSMul_apply, IsGalois.normalBasis_apply]
  change (↑(u⁻¹) : k) • σ β = σ (c⁻¹ • β); rw [map_smul]; simp [u, c]

/-! ### 4. Artin–Schreier Cokernel, Descent, and Rational Function Field Composita -/

namespace Field
section Cokernel
variable (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The **Artin–Schreier cokernel** `k ⧸ (ExpChar.artinSchreierHom k p).range` in char `p`. -/
def ArtinSchreierCoker : Type _ := k ⧸ (ExpChar.artinSchreierHom k p).range

/-- Definitional unfolding of `Field.ArtinSchreierCoker k p`. -/
theorem artinSchreierCoker_def :
    ArtinSchreierCoker k p = (k ⧸ (ExpChar.artinSchreierHom k p).range) := rfl

/-- Additive commutative group structure on `Field.ArtinSchreierCoker k p`. -/
instance ArtinSchreierCoker.instAddCommGroup : AddCommGroup (ArtinSchreierCoker k p) :=
  QuotientAddGroup.Quotient.addCommGroup (ExpChar.artinSchreierHom k p).range

/-- The additive quotient projection `k →+ Field.ArtinSchreierCoker k p`. -/
def artinSchreierCokerMk : k →+ ArtinSchreierCoker k p :=
  QuotientAddGroup.mk' (ExpChar.artinSchreierHom k p).range

/-- Definitional unfolding of `Field.artinSchreierCokerMk k p`. -/
theorem artinSchreierCokerMk_def :
    artinSchreierCokerMk k p = QuotientAddGroup.mk' (ExpChar.artinSchreierHom k p).range := rfl

/-- The quotient projection `Field.artinSchreierCokerMk k p` is surjective. -/
theorem artinSchreierCokerMk_surjective : Function.Surjective (artinSchreierCokerMk k p) :=
  QuotientAddGroup.mk'_surjective _

/-- Canonical `(ZMod p)`-module structure on `Field.ArtinSchreierCoker k p`. -/
instance ArtinSchreierCoker.instModuleZMod : Module (ZMod p) (ArtinSchreierCoker k p) :=
  AddCommGroup.zmodModule fun q ↦ by
    obtain ⟨x, rfl⟩ := artinSchreierCokerMk_surjective k p q
    rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero]

variable {k}

/-- `Field.artinSchreierCokerMk k p` is `(ZMod p)`-homogeneous under `ZMod.cast`. -/
@[simp, grind =] theorem artinSchreierCokerMk_zmodCast_mul (c : ZMod p) (x : k) :
    artinSchreierCokerMk k p ((ZMod.cast c : k) * x) = c • artinSchreierCokerMk k p x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective c
  have hn : (ZMod.cast (n : ZMod p) : k) = (n : k) := by
    rw [← ZMod.castHom_apply (h := dvd_rfl), map_natCast]
  rw [hn, ← nsmul_eq_mul, map_nsmul, Nat.cast_smul_eq_nsmul]

variable (k) in
/-- `Field.artinSchreierCokerMk k p` upgraded to a `(ZMod p)`-linear map over `ZMod.castHom`. -/
def artinSchreierCokerLinearMap :
    let _ : Algebra (ZMod p) k := (ZMod.castHom dvd_rfl k).toAlgebra
    k →ₗ[ZMod p] ArtinSchreierCoker k p :=
  let _ : Algebra (ZMod p) k := (ZMod.castHom dvd_rfl k).toAlgebra
  { toFun := artinSchreierCokerMk k p, map_add' := map_add (artinSchreierCokerMk k p),
    map_smul' := fun c x ↦ by
      change artinSchreierCokerMk k p (ZMod.castHom dvd_rfl k c * x) = _
      rw [ZMod.castHom_apply, artinSchreierCokerMk_zmodCast_mul]; rfl }

variable (k) in
/-- Evaluating `Field.artinSchreierCokerLinearMap k p` agrees with `Field.artinSchreierCokerMk`. -/
@[simp, grind =] theorem artinSchreierCokerLinearMap_apply (x : k) :
    artinSchreierCokerLinearMap k p x = artinSchreierCokerMk k p x := rfl

/-- `artinSchreierCokerMk k p b = 0` if and only if `b = x ^ p - x` for some `x : k`. -/
@[simp, grind =] theorem artinSchreierCokerMk_eq_zero_iff (b : k) :
    artinSchreierCokerMk k p b = 0 ↔ ∃ x : k, x ^ p - x = b := by
  change QuotientAddGroup.mk' (ExpChar.artinSchreierHom k p).range b = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  simp only [ExpChar.artinSchreierHom_apply]

/-- Every Artin–Schreier image `x ^ p - x` vanishes in `Field.ArtinSchreierCoker k p`. -/
@[simp, grind =] theorem artinSchreierCokerMk_pow_sub_self (x : k) :
    artinSchreierCokerMk k p (x ^ p - x) = 0 :=
  (artinSchreierCokerMk_eq_zero_iff p (x ^ p - x)).mpr ⟨x, rfl⟩

/-- `Field.artinSchreierCokerMk k p` vanishes on the range of `ExpChar.artinSchreierHom k p`. -/
@[grind =] theorem artinSchreierCokerMk_artinSchreierHom (x : k) :
    artinSchreierCokerMk k p (ExpChar.artinSchreierHom k p x) = 0 := by simp

/-- Two elements `a, b : k` have the same class in `Field.ArtinSchreierCoker k p` iff
`a - b = x ^ p - x` for some `x : k`. -/
theorem artinSchreierCokerMk_eq_iff (a b : k) :
    artinSchreierCokerMk k p a = artinSchreierCokerMk k p b ↔ ∃ x : k, x ^ p - x = a - b := by
  rw [← sub_eq_zero, ← map_sub, artinSchreierCokerMk_eq_zero_iff]

end Cokernel
/-- **Artin–Schreier cokernel descent**: if `b : k` becomes `y ^ p - y` inside `k⟮θ⟯` where
`θ ^ p - θ = a`, then `artinSchreierCokerMk k p b = c • artinSchreierCokerMk k p a`. -/
theorem ArtinSchreierCoker.exists_eq_smul_of_mem_adjoin (p : ℕ) [Fact p.Prime]
    {k L : Type*} [Field k] [Field L] [CharP k p] [Algebra k L]
    {a b : k} {θ : L} (hθ : aeval θ (artinSchreier p a) = 0)
    {y : k⟮θ⟯} (hy : y ^ p - y = algebraMap k k⟮θ⟯ b) :
    ∃ c : ZMod p, artinSchreierCokerMk k p b = c • artinSchreierCokerMk k p a := by
  by_cases hmem : θ ∈ (⊥ : IntermediateField k L)
  · rcases IntermediateField.mem_bot.mp hmem with ⟨θk, rfl⟩
    have htop : k⟮algebraMap k L θk⟯ = ⊥ :=
      IntermediateField.adjoin_eq_bot_iff.mpr (Set.singleton_subset_iff.mpr ⟨θk, rfl⟩)
    have hy_bot : (y : L) ∈ (⊥ : IntermediateField k L) := htop ▸ y.property
    rcases IntermediateField.mem_bot.mp hy_bot with ⟨zk, hzk⟩
    rw [show y = algebraMap k _ zk from Subtype.ext hzk.symm, ← map_pow, ← map_sub] at hy
    refine ⟨0, ?_⟩
    rw [zero_smul, artinSchreierCokerMk_eq_zero_iff]
    exact ⟨zk, (algebraMap k _).injective hy⟩
  · have : CharP k⟮θ⟯ p := charP_of_injective_algebraMap (algebraMap k k⟮θ⟯).injective p
    have : FiniteDimensional k k⟮θ⟯ :=
      IntermediateField.finiteDimensional_adjoin_of_aeval_artinSchreier_eq_zero
        (Fact.out : p.Prime).one_lt hθ
    have : IsGalois k k⟮θ⟯ := IntermediateField.isGalois_adjoin_of_aeval_artinSchreier_eq_zero p hθ
    let e := IntermediateField.artinSchreierAutEquivZMod p hθ hmem
    let σ : Gal(k⟮θ⟯/k) := e.symm (Multiplicative.ofAdd 1)
    let θ₀ : k⟮θ⟯ := AdjoinSimple.gen k θ
    have hσθ : σ θ₀ = θ₀ + 1 := by
      have h := IntermediateField.artinSchreierAutEquivZMod_symm_apply_gen p hθ hmem (.ofAdd 1)
      rwa [toAdd_ofAdd, ZMod.cast_one (h := dvd_rfl)] at h
    have hker : σ y - y ∈ (ExpChar.iterateArtinSchreierHom k⟮θ⟯ p 1).ker := by
      rw [AddMonoidHom.mem_ker, ExpChar.iterateArtinSchreierHom_one, map_sub,
        ExpChar.artinSchreierHom_apply, ExpChar.artinSchreierHom_apply, ← map_pow, ← map_sub, hy,
        σ.commutes, sub_self]
    rw [ExpChar.ker_iterateArtinSchreierHom, Subring.mem_toAddSubgroup,
      ExpChar.frobeniusFixedSubring_one_eq_range_castHom k⟮θ⟯ p] at hker
    obtain ⟨c, hc⟩ := hker
    have hσy : σ y = y + (ZMod.cast c : k⟮θ⟯) :=
      eq_add_of_sub_eq' (hc.symm.trans (ZMod.castHom_apply c))
    let w : k⟮θ⟯ := y - (ZMod.cast c : k⟮θ⟯) * θ₀
    have hσw : σ w = w := by
      have hσc : σ (ZMod.cast c : k⟮θ⟯) = (ZMod.cast c : k⟮θ⟯) :=
        RingHom.map_zmodCast σ.toRingHom c
      simp only [w, map_sub, map_mul, hσc, hσy, hσθ, mul_add, mul_one]; ring
    have hw_bot : w ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(k⟮θ⟯/k)) := fun ⟨τ, _⟩ ↦ by
      change τ w = w
      have hτ : τ = σ ^ (Multiplicative.toAdd (e τ)).val := e.injective <|
        Multiplicative.toAdd.injective <| by
          rw [map_pow, toAdd_pow, e.apply_symm_apply, toAdd_ofAdd, nsmul_one, ZMod.natCast_zmod_val]
      rw [hτ]; induction (Multiplicative.toAdd (e τ)).val with
      | zero => simp
      | succ _ ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hσw]
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hw_bot
    rcases hw_bot with ⟨z, hzw⟩
    have hy_decomp : y = (ZMod.cast c : k⟮θ⟯) * θ₀ + algebraMap k k⟮θ⟯ z := by rw [hzw]; simp [w]
    have hθ₀ : θ₀ ^ p - θ₀ = algebraMap k k⟮θ⟯ a :=
      k⟮θ⟯.val.injective (by simpa [θ₀] using (aeval_artinSchreier_eq_zero_iff p a θ).mp hθ)
    have hadd := map_add (ExpChar.artinSchreierHom k⟮θ⟯ p) ((ZMod.cast c : k⟮θ⟯) * θ₀)
      (algebraMap k k⟮θ⟯ z)
    simp only [ExpChar.artinSchreierHom_apply] at hadd
    rw [hy_decomp, hadd, mul_pow, ← ZMod.cast_pow' c p, ZMod.pow_card, ← mul_sub, hθ₀,
      ← RingHom.map_zmodCast (algebraMap k k⟮θ⟯) c, ← map_mul, ← map_pow, ← map_sub,
      ← map_add] at hy
    exact ⟨c, by rw [(algebraMap k k⟮θ⟯).injective hy.symm, map_add,
      artinSchreierCokerMk_zmodCast_mul, artinSchreierCokerMk_pow_sub_self, add_zero]⟩

end Field

section RatFuncCokernelIndependence

private lemma ratFunc_intDegree_pow {F : Type*} [Field F] {x : RatFunc F} (hx0 : x ≠ 0) (n : ℕ) :
    (x ^ n).intDegree = n * x.intDegree := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hx0) hx0, ih]; push_cast; ring

private lemma ratFunc_intDegree_pow_sub {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    {x : RatFunc F} (hpos : 0 < x.intDegree) : (x ^ p - x).intDegree = p * x.intDegree := by
  have hp1 : (1 : ℤ) < p := Nat.cast_lt.mpr (Fact.out : p.Prime).one_lt
  have hx0 : x ≠ 0 := by rintro rfl; simp at hpos
  have hdeg_pow : (x ^ p).intDegree = p * x.intDegree := ratFunc_intDegree_pow hx0 p
  have hlt : (-x).intDegree < (x ^ p).intDegree := by
    rw [RatFunc.intDegree_neg, hdeg_pow]; nlinarith
  have hsub_ne : x ^ p - x ≠ 0 := fun h0 ↦ by
    have hdeg_eq := congr_arg RatFunc.intDegree (sub_eq_zero.mp h0)
    rw [hdeg_pow] at hdeg_eq; nlinarith
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]
    exact (RatFunc.intDegree_add_le (by rwa [← sub_eq_add_neg])).trans
      ((max_eq_left hlt.le).trans hdeg_pow).le
  · have hxp_eq : x ^ p = (x ^ p - x) + x := (sub_add_cancel (x ^ p) x).symm
    have hmax : p * x.intDegree ≤ max (x ^ p - x).intDegree x.intDegree := by
      rw [← hdeg_pow, congr_arg RatFunc.intDegree hxp_eq]
      exact RatFunc.intDegree_add_le (hxp_eq ▸ pow_ne_zero p hx0)
    rcases le_max_iff.mp hmax with h | h
    · exact h
    · nlinarith

/-- **Infinite Artin–Schreier cokernel rank over `RatFunc F`** on `(X ^ (m * p + 1))_{m : ℕ}`. -/
theorem RatFunc.linearIndependent_artinSchreierCokerMk (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] :
    LinearIndependent (ZMod p)
      (fun m : ℕ ↦ Field.artinSchreierCokerMk (RatFunc F) p (RatFunc.X ^ (m * p + 1))) := by
  rw [linearIndependent_iff']; intro s g hg; by_contra hnot; push Not at hnot
  let S : Finset ℕ := s.filter (fun m ↦ g m ≠ 0)
  have hS_ne : S.Nonempty := let ⟨m, hm, hgm⟩ := hnot; ⟨m, Finset.mem_filter.mpr ⟨hm, hgm⟩⟩
  let M : ℕ := S.max' hS_ne
  have hM_mem : M ∈ S := Finset.max'_mem S hS_ne
  have hgM : g M ≠ 0 := (Finset.mem_filter.mp hM_mem).2
  let polySum : Polynomial F := ∑ m ∈ S, (ZMod.cast (g m) : F) • Polynomial.X ^ (m * p + 1)
  have hpoly_map : algebraMap (Polynomial F) (RatFunc F) polySum =
      ∑ m ∈ s, (ZMod.cast (g m) : RatFunc F) * (RatFunc.X : RatFunc F) ^ (m * p + 1) := by
    rw [← Finset.sum_subset (Finset.filter_subset _ s) fun m hms hmS ↦ by
      have hgm0 : g m = 0 := by by_contra hne'; exact hmS (Finset.mem_filter.mpr ⟨hms, hne'⟩)
      simp [hgm0]]
    simp only [polySum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Algebra.smul_def, ← Polynomial.C_eq_algebraMap, map_mul, map_pow, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
    exact congr_arg (· * _) (RingHom.map_zmodCast (algebraMap F (RatFunc F)) (g m))
  have hcM_ne : (ZMod.cast (g M) : F) ≠ 0 := fun h0 ↦ hgM <|
    (ZMod.castHom (dvd_rfl : p ∣ p) F).injective (by rw [map_zero, ZMod.castHom_apply, h0])
  have hdeg_lead : ((ZMod.cast (g M) : F) • (Polynomial.X : F[X]) ^ (M * p + 1)).degree =
      (M * p + 1 : ℕ) := by
    rw [Algebra.smul_def, ← Polynomial.C_eq_algebraMap, Polynomial.degree_C_mul_X_pow _ hcM_ne]
  have hpoly_deg : polySum.natDegree = M * p + 1 := Polynomial.natDegree_eq_of_degree_eq_some <| by
    dsimp only [polySum]
    rw [← Finset.add_sum_erase S _ hM_mem, Polynomial.degree_add_eq_left_of_degree_lt, hdeg_lead]
    rw [hdeg_lead]
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
      fun m hm ↦ ?_)
    have hm_lt := lt_of_le_of_ne (Finset.le_max' S m (Finset.mem_of_mem_erase hm))
      (Finset.ne_of_mem_erase hm)
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    rw [Algebra.smul_def, ← Polynomial.C_eq_algebraMap]
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (by nlinarith))
  have hmap_sum : Field.artinSchreierCokerMk (RatFunc F) p
      (algebraMap (Polynomial F) (RatFunc F) polySum) = 0 := by
    rwa [hpoly_map, map_sum,
      Finset.sum_congr rfl fun m _ ↦ Field.artinSchreierCokerMk_zmodCast_mul p (g m) _]
  obtain ⟨x, hx⟩ := (Field.artinSchreierCokerMk_eq_zero_iff p _).mp hmap_sum
  have hsum_deg : (x ^ p - x).intDegree = (M * p + 1 : ℤ) := by
    rw [hx, RatFunc.intDegree_polynomial, hpoly_deg]; push_cast; rfl
  by_cases hx_pos : 0 < x.intDegree
  · rw [ratFunc_intDegree_pow_sub hx_pos] at hsum_deg
    have hp_gt : (1 : ℤ) < p := Nat.cast_lt.mpr (Fact.out : p.Prime).one_lt
    have hp_le : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨x.intDegree - M, by linarith⟩
    omega
  · push Not at hx_pos
    have hdeg_le : (x ^ p - x).intDegree ≤ 0 := by
      by_cases hsub0 : x ^ p - x = 0
      · simp [hsub0]
      · have hx0 : x ≠ 0 := fun h0 ↦
          hsub0 (by rw [h0, zero_pow (Fact.out : p.Prime).ne_zero, sub_zero])
        rw [sub_eq_add_neg]
        refine (RatFunc.intDegree_add_le (by rwa [← sub_eq_add_neg])).trans
          (max_le ?_ (by rwa [RatFunc.intDegree_neg]))
        rw [ratFunc_intDegree_pow hx0 p]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg p) hx_pos
    have hM_nonneg : (0 : ℤ) ≤ M * p := by positivity
    linarith

end RatFuncCokernelIndependence

section ElementaryAbelianCompositum

private lemma notMem_of_linearIndependent_artinSchreierCokerMk (p : ℕ) [Fact p.Prime]
    {k Ω : Type*} [Field k] [Field Ω] [CharP k p] [Algebra k Ω]
    {n m : ℕ} (hm : m + 1 ≤ n) {a : Fin n → k} {θ : Fin n → Ω}
    (hθ : ∀ i : Fin n, aeval (θ i) (artinSchreier p (a i)) = 0)
    (hli : LinearIndependent (ZMod p) (fun i : Fin n ↦ Field.artinSchreierCokerMk k p (a i)))
    (Em : IntermediateField k Ω)
    (hspan_m : ∀ (b : k) (y : Em), y ^ p - y = algebraMap k Em b →
      Field.artinSchreierCokerMk k p b ∈ Submodule.span (ZMod p) (Set.range fun j : Fin m ↦
        Field.artinSchreierCokerMk k p (a ⟨j.val, j.isLt.trans_le (Nat.le_of_succ_le hm)⟩))) :
    θ ⟨m, hm⟩ ∉ Em := fun hmem ↦ by
  let idx_m : Fin n := ⟨m, hm⟩
  have hy : (⟨θ idx_m, hmem⟩ : Em) ^ p - ⟨θ idx_m, hmem⟩ = algebraMap k Em (a idx_m) := Subtype.ext
      (by simpa using (aeval_artinSchreier_eq_zero_iff p (a idx_m) (θ idx_m)).mp (hθ idx_m))
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan_m (a idx_m) _ hy)
  let f : Fin n →₀ ZMod p :=
    c.mapDomain (fun j : Fin m ↦ (⟨j.val, j.isLt.trans_le (Nat.le_of_succ_le hm)⟩ : Fin n)) -
      Finsupp.single idx_m 1
  have hf0 : f = 0 := hli <| by
    simp only [f, map_sub, Finsupp.linearCombination_single, one_smul]
    rw [Finsupp.linearCombination_mapDomain]; exact sub_eq_zero.mpr hc
  have hf_idx : f idx_m = -1 := by
    simp only [f, FunLike.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
    rw [Finsupp.mapDomain_of_notMem_range]
    · exact zero_sub 1
    · rintro ⟨j, hj⟩; exact j.isLt.ne (congr_arg Fin.val hj)
  exact one_ne_zero (neg_eq_zero.mp (hf_idx.symm.trans (by simp [hf0])))

private lemma exists_sup_artinSchreier_step (p : ℕ) [Fact p.Prime] {k Ω : Type*} [Field k] [Field Ω]
    [CharP k p] [Algebra k Ω] {n m : ℕ} (hm : m + 1 ≤ n) {a : Fin n → k} {θ : Fin n → Ω}
    (hθ : ∀ i : Fin n, aeval (θ i) (artinSchreier p (a i)) = 0)
    (hli : LinearIndependent (ZMod p) (fun i : Fin n ↦ Field.artinSchreierCokerMk k p (a i)))
    (Em : IntermediateField k Ω) [FiniteDimensional k Em] [IsGalois k Em]
    (hEm_eq : Em = ⨆ j : Fin m, k⟮θ ⟨j.val, j.isLt.trans_le (Nat.le_of_succ_le hm)⟩⟯)
    (hdeg_m : Module.finrank k Em = p ^ m)
    (hgal_m : Nonempty (Gal(Em/k) ≃* (Fin m → Multiplicative (ZMod p))))
    (hspan_m : ∀ (b : k) (y : Em), y ^ p - y = algebraMap k Em b →
      Field.artinSchreierCokerMk k p b ∈ Submodule.span (ZMod p) (Set.range fun j : Fin m ↦
        Field.artinSchreierCokerMk k p (a ⟨j.val, j.isLt.trans_le (Nat.le_of_succ_le hm)⟩))) :
    ∃ (E_next : IntermediateField k Ω) (_ : FiniteDimensional k E_next) (_ : IsGalois k E_next),
      E_next = (⨆ j : Fin (m + 1), k⟮θ ⟨j.val, j.isLt.trans_le hm⟩⟯) ∧
        Module.finrank k E_next = p ^ (m + 1) ∧
        Nonempty (Gal(E_next/k) ≃* (Fin (m + 1) → Multiplicative (ZMod p))) ∧
        (∀ (b : k) (y : E_next), y ^ p - y = algebraMap k E_next b →
          Field.artinSchreierCokerMk k p b ∈
            Submodule.span (ZMod p) (Set.range fun j : Fin (m + 1) ↦
            Field.artinSchreierCokerMk k p (a ⟨j.val, j.isLt.trans_le hm⟩))) := by
  obtain ⟨φm⟩ := hgal_m
  let idx_m : Fin n := ⟨m, hm⟩
  let Km : IntermediateField k Ω := k⟮θ idx_m⟯
  have : FiniteDimensional k Km :=
    IntermediateField.finiteDimensional_adjoin_of_aeval_artinSchreier_eq_zero
      (Fact.out : p.Prime).one_lt (hθ idx_m)
  have : IsGalois k Km :=
    IntermediateField.isGalois_adjoin_of_aeval_artinSchreier_eq_zero p (hθ idx_m)
  let E_next : IntermediateField k Ω := Em ⊔ Km
  have : FiniteDimensional k E_next := IntermediateField.finiteDimensional_sup Em Km
  have : IsGalois k E_next := show IsGalois k (Em ⊔ Km : IntermediateField k Ω) from ⟨⟩
  have hθ_not_Em : θ idx_m ∉ Em :=
    notMem_of_linearIndependent_artinSchreierCokerMk p hm hθ hli Em hspan_m
  have hθ_not_bot : θ idx_m ∉ (⊥ : IntermediateField k Ω) :=
    fun h ↦ hθ_not_Em ((bot_le : (⊥ : IntermediateField k Ω) ≤ Em) h)
  let θ_in_next : E_next :=
    ⟨θ idx_m, (le_sup_right : Km ≤ Em ⊔ Km) (mem_adjoin_simple_self k (θ idx_m))⟩
  let _ : Algebra Em E_next := (IntermediateField.inclusion le_sup_left).toAlgebra
  have : IsScalarTower k Em E_next := IsScalarTower.of_algebraMap_eq' rfl
  have hθ_Em_root : aeval θ_in_next (artinSchreier p (algebraMap k Em (a idx_m))) = 0 := by
    rw [aeval_artinSchreier_eq_zero_iff, ← IsScalarTower.algebraMap_apply k Em E_next]
    exact Subtype.ext ((aeval_artinSchreier_eq_zero_iff p (a idx_m) (θ idx_m)).mp (hθ idx_m))
  have hθ_not_bot_Em : θ_in_next ∉ (⊥ : IntermediateField Em E_next) := by
    rintro ⟨z, hz⟩; have hval : (z : Ω) = θ idx_m := congr_arg Subtype.val hz
    exact hθ_not_Em (hval ▸ z.property)
  have htop_Em : (Em⟮θ_in_next⟯ : IntermediateField Em E_next) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    let Lsub : IntermediateField k Ω := (Em⟮θ_in_next⟯.restrictScalars k).map
      (IsScalarTower.toAlgHom k E_next Ω)
    have hEm : Em ≤ Lsub := fun u hu ↦
      ⟨⟨u, (le_sup_left : Em ≤ Em ⊔ Km) hu⟩, Em⟮θ_in_next⟯.algebraMap_mem ⟨u, hu⟩, rfl⟩
    have hKm : Km ≤ Lsub := IntermediateField.adjoin_le_iff.mpr <|
      Set.singleton_subset_iff.mpr ⟨θ_in_next, mem_adjoin_simple_self Em θ_in_next, rfl⟩
    rcases (sup_le hEm hKm) x.property with ⟨x', hx', hval⟩; exact (Subtype.ext hval : x' = x) ▸ hx'
  have : CharP Em p := charP_of_injective_algebraMap (algebraMap k Em).injective p
  have hdeg_rel : Module.finrank Em E_next = p :=
    IntermediateField.finrank_eq_of_aeval_artinSchreier_eq_zero_of_adjoin_eq_top p
      hθ_Em_root hθ_not_bot_Em htop_Em
  have hdeg_next : Module.finrank k E_next = p ^ (m + 1) := by
    rw [← Module.finrank_mul_finrank k Em E_next, hdeg_m, hdeg_rel, pow_succ]
  let prodToPi : (Gal(Em/k) × Gal(Km/k)) ≃* (Fin (m + 1) → Multiplicative (ZMod p)) :=
    (MulEquiv.prodCongr φm
      (IntermediateField.artinSchreierAutEquivZMod p (hθ idx_m) hθ_not_bot)).trans
      { toFun := fun pq ↦ Fin.snoc pq.1 pq.2, invFun := fun f ↦ (Fin.init f, f (Fin.last m)),
        left_inv := fun pq ↦ by ext <;> simp, right_inv := Fin.snoc_init_self,
        map_mul' := fun _ _ ↦ funext fun j ↦
          Fin.lastCases (by simp) (fun _ ↦ by simp [Fin.snoc_castSucc]) j }
  let homNext := prodToPi.toMonoidHom.comp (IntermediateField.restrictNormalHomSupProd Em Km)
  have hhom_inj : Function.Injective homNext :=
    prodToPi.injective.comp (IntermediateField.restrictNormalHomSupProd_injective Em Km)
  let : Fintype Gal(E_next/k) := Fintype.ofFinite Gal(E_next/k)
  have hcard_eq : Fintype.card Gal(E_next/k) =
      Fintype.card (Fin (m + 1) → Multiplicative (ZMod p)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank k E_next, hdeg_next,
      Nat.card_fun, Nat.card_fin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  refine ⟨E_next, inferInstance, inferInstance,
    le_antisymm (sup_le (hEm_eq ▸ iSup_le fun j ↦ le_iSup_of_le j.castSucc le_rfl)
      (le_iSup_of_le (Fin.last m) le_rfl)) (iSup_le fun j ↦ Fin.lastCases le_sup_right
        (fun i ↦ (hEm_eq ▸ le_iSup_of_le i le_rfl).trans le_sup_left) j),
    hdeg_next, ⟨MulEquiv.ofBijective homNext
      ((Fintype.bijective_iff_injective_and_card homNext).mpr ⟨hhom_inj, hcard_eq⟩)⟩,
    fun b y hy ↦ ?_⟩
  let y' : Em⟮θ_in_next⟯ := ⟨y, htop_Em.symm ▸ IntermediateField.mem_top⟩
  have hy' : y' ^ p - y' = algebraMap Em Em⟮θ_in_next⟯ (algebraMap k Em b) :=
    Subtype.ext (hy.trans (IsScalarTower.algebraMap_apply k Em E_next b).symm)
  obtain ⟨c, hc⟩ := Field.ArtinSchreierCoker.exists_eq_smul_of_mem_adjoin p hθ_Em_root hy'
  rw [← Field.artinSchreierCokerMk_zmodCast_mul, Field.artinSchreierCokerMk_eq_iff] at hc
  obtain ⟨z, hz⟩ := hc
  have hz' : z ^ p - z = algebraMap k Em (b - (ZMod.cast c : k) * a idx_m) := by
    rw [map_sub, map_mul, RingHom.map_zmodCast]
    exact hz
  have hb_decomp : Field.artinSchreierCokerMk k p b =
      Field.artinSchreierCokerMk k p (b - (ZMod.cast c : k) * a idx_m) +
        c • Field.artinSchreierCokerMk k p (a idx_m) := by
    rw [← Field.artinSchreierCokerMk_zmodCast_mul, ← map_add, sub_add_cancel]
  rw [hb_decomp]
  exact Submodule.add_mem _ (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩)
    (hspan_m _ z hz')) (Submodule.smul_mem _ c (Submodule.subset_span ⟨Fin.last m, rfl⟩))

/-- **Elementary abelian Artin–Schreier composita** of degree `p ^ n` from `(ZMod p)`-linearly
independent classes in `Field.ArtinSchreierCoker k p`. -/
theorem IntermediateField.exists_elementaryAbelian_artinSchreier_compositum
    (p : ℕ) [Fact p.Prime] {k Ω : Type*} [Field k] [Field Ω] [CharP k p]
    [Algebra k Ω] [IsSepClosed Ω] {n : ℕ} {a : Fin n → k}
    (hli : LinearIndependent (ZMod p) (fun i : Fin n ↦ Field.artinSchreierCokerMk k p (a i))) :
    ∃ (θ : Fin n → Ω) (E : IntermediateField k Ω)
      (_ : FiniteDimensional k E) (_ : IsGalois k E),
      (∀ i : Fin n, aeval (θ i) (artinSchreier p (a i)) = 0) ∧
        E = (⨆ i : Fin n, k⟮θ i⟯) ∧ Module.finrank k E = p ^ n ∧
        Nonempty (Gal(E/k) ≃* (Fin n → Multiplicative (ZMod p))) := by
  choose θ hθ using fun i : Fin n ↦
    exists_aeval_artinSchreier_eq_zero_of_isSepClosed Ω (Fact.out : p.Prime).one_lt (a i)
  suffices hmain : ∀ (m : ℕ) (hm : m ≤ n),
      ∃ (Em : IntermediateField k Ω) (_ : FiniteDimensional k Em) (_ : IsGalois k Em),
        Em = (⨆ j : Fin m, k⟮θ ⟨j.val, j.isLt.trans_le hm⟩⟯) ∧
          Module.finrank k Em = p ^ m ∧
          Nonempty (Gal(Em/k) ≃* (Fin m → Multiplicative (ZMod p))) ∧
          (∀ (b : k) (y : Em), y ^ p - y = algebraMap k Em b →
            Field.artinSchreierCokerMk k p b ∈ Submodule.span (ZMod p) (Set.range fun j : Fin m ↦
              Field.artinSchreierCokerMk k p (a ⟨j.val, j.isLt.trans_le hm⟩))) by
    obtain ⟨E, hfd, hgal, hE_eq, hdeg, hphi, -⟩ := hmain n le_rfl
    exact ⟨θ, E, hfd, hgal, hθ, hE_eq, hdeg, hphi⟩
  intro m; induction m with
  | zero =>
    intro _
    have hgal_bot : IsGalois k (⊥ : IntermediateField k Ω) :=
      IsGalois.of_algEquiv (IntermediateField.botEquiv k Ω).symm
    have : Subsingleton Gal((⊥ : IntermediateField k Ω)/k) :=
      Finite.card_le_one_iff_subsingleton.mp <| by
        rw [IsGalois.card_aut_eq_finrank, IntermediateField.finrank_bot]
    refine ⟨⊥, inferInstance, hgal_bot, by simp, by simp [IntermediateField.finrank_bot],
      ⟨{ toFun := fun _ ↦ Fin.elim0
         invFun := fun _ ↦ 1
         left_inv := fun _ ↦ Subsingleton.elim _ _
         right_inv := fun _ ↦ funext fun x ↦ Fin.elim0 x
         map_mul' := fun _ _ ↦ funext fun x ↦ Fin.elim0 x }⟩, fun b y hy ↦ ?_⟩
    rcases IntermediateField.mem_bot.mp y.property with ⟨x, hx⟩
    rw [show y = algebraMap k _ x from Subtype.ext hx.symm, ← map_pow, ← map_sub] at hy
    rw [(Field.artinSchreierCokerMk_eq_zero_iff p b).mpr
      ⟨x, (algebraMap k (⊥ : IntermediateField k Ω)).injective hy⟩]
    exact Submodule.zero_mem _
  | succ m ih =>
    intro hm
    obtain ⟨Em, _, _, hEm_eq, hdeg_m, hphi_m, hspan_m⟩ := ih (Nat.le_of_succ_le hm)
    exact exists_sup_artinSchreier_step p hm hθ hli Em hEm_eq hdeg_m hphi_m hspan_m

/-- **Elementary abelian Artin–Schreier composita over `RatFunc F`** of degree `p ^ n` inside any
separably closed extension `Ω`. -/
theorem RatFunc.exists_elementaryAbelian_artinSchreier_compositum (p : ℕ) [Fact p.Prime]
    {F Ω : Type*} [Field F] [Field Ω] [CharP F p] [Algebra (RatFunc F) Ω] [IsSepClosed Ω]
    (n : ℕ) :
    ∃ (θ : Fin n → Ω) (E : IntermediateField (RatFunc F) Ω)
      (_ : FiniteDimensional (RatFunc F) E) (_ : IsGalois (RatFunc F) E),
      (∀ i : Fin n, aeval (θ i) (artinSchreier p ((RatFunc.X : RatFunc F) ^ (i.val * p + 1))) = 0) ∧
        E = (⨆ i : Fin n, (RatFunc F)⟮θ i⟯) ∧ Module.finrank (RatFunc F) E = p ^ n ∧
        Nonempty (Gal(E/(RatFunc F)) ≃* (Fin n → Multiplicative (ZMod p))) :=
  IntermediateField.exists_elementaryAbelian_artinSchreier_compositum (Ω := Ω) p <|
    (RatFunc.linearIndependent_artinSchreierCokerMk F p).comp
      (Fin.val : Fin n → ℕ) (Fin.val_injective (n := n))

end ElementaryAbelianCompositum
end
