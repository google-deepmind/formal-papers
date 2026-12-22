module

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.FieldTheory.FiniteDirection.Theorem
public import PaperLib.LinearAlgebra.LinearSet.Basic
public import PaperLib.LinearAlgebra.LinearSet.BlockingSet
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Affine Space Glue, Multivariate Redei Polynomials, and Secant Multiplicity Bridges

`PaperLib` coset counting, exponent divisibility, Storme-Sziklai Section 3 multivariate Redei
polynomials, Bose-Burton secant-pencil bounds, unconditional secant `p`-divisibility, and ground
`sharpness_*` witnesses.

## References

* Olga Polverino, Paolo Santonastaso, John Sheekey, Ferdinando Zullo, *Divisible linear rank
  metric codes*, arXiv:2211.08180 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization

namespace LinearAlgebra.LinearSet.AffineSpaceGlue

private theorem injOn_mkQ_of_notMem_affineDirectionSet
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S : Set V} {P : ℙ F V} (hP : P ∉ Projectivization.affineDirectionSet F S) :
    Function.Injective (fun x : S ↦ P.submodule.mkQ x.val) := by
  induction P using Projectivization.ind with | h d hd =>
  intro x₁ x₂ hq
  apply Subtype.ext
  by_contra hne
  apply hP
  rw [Projectivization.mem_affineDirectionSet_iff]
  have hker : x₁.val - x₂.val ∈ (Projectivization.mk F d hd).submodule := by
    rw [← Submodule.ker_mkQ (Projectivization.mk F d hd).submodule, LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr hq
  rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hker
  obtain ⟨c, hc⟩ := hker
  have hsub_ne : x₁.val - x₂.val ≠ 0 := sub_ne_zero.mpr hne
  have hc0 : c ≠ 0 := fun h0 ↦ hsub_ne (by rw [← hc, h0, zero_smul])
  refine ⟨x₁.val, x₁.property, x₂.val, x₂.property, hsub_ne, ?_⟩
  refine (Projectivization.mk_eq_mk_iff F (x₁.val - x₂.val) d hsub_ne hd).mpr ⟨Units.mk0 c hc0, ?_⟩
  simpa [Units.smul_def] using hc

private theorem finrank_quotient_point_submodule_add_one
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] (P : ℙ F V) :
    Module.finrank F (V ⧸ P.submodule) + 1 = Module.finrank F V := by
  have hrn := LinearMap.finrank_range_add_finrank_ker P.submodule.mkQ
  rw [LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective P.submodule), finrank_top,
    Submodule.ker_mkQ, P.finrank_submodule] at hrn
  exact hrn

private theorem ncard_inter_subspace_coset_of_notMem
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {S : Set V} (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    {U : Submodule F V} {P : ℙ F V} (hPU : P.submodule ≤ U)
    (hP : P ∉ Projectivization.affineDirectionSet F S) (v : V) :
    (S ∩ {w : V | w - v ∈ U}).ncard = Nat.card F ^ (Module.finrank F U - 1) := by
  classical
  have : Finite V := Module.finite_of_finite F
  let P₀ : Submodule F U := P.submodule.comap U.subtype
  have hP₀_map : P₀.map U.subtype = P.submodule := Submodule.ext fun x ↦
    ⟨fun ⟨_, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨⟨x, hPU hx⟩, hx, rfl⟩⟩
  have hP₀_dim : Module.finrank F P₀ = 1 := by
    have hmap := Submodule.finrank_map_subtype_eq U P₀
    rw [hP₀_map, P.finrank_submodule] at hmap
    exact hmap.symm
  have hQ_dim : Module.finrank F (U ⧸ P₀) = Module.finrank F U - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker P₀.mkQ
    rw [LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective P₀), finrank_top,
      Submodule.ker_mkQ, hP₀_dim] at hrn
    omega
  have : Finite (U ⧸ P₀) := Finite.of_surjective P₀.mkQ (Submodule.mkQ_surjective P₀)
  set T : Set V := S ∩ {w : V | w - v ∈ U}
  let g : T → U ⧸ P₀ := fun x ↦ P₀.mkQ ⟨x.val - v, x.property.2⟩
  have hg_inj : Function.Injective g := fun x₁ x₂ hgx ↦ by
    have hsub : (⟨x₁.val - v, x₁.property.2⟩ : U) - ⟨x₂.val - v, x₂.property.2⟩ ∈ P₀ := by
      rw [← Submodule.ker_mkQ P₀, LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr hgx
    have hmemP : x₁.val - x₂.val ∈ P.submodule := by
      change (x₁.val - v) - (x₂.val - v) ∈ P.submodule at hsub
      rwa [sub_sub_sub_cancel_right] at hsub
    have h0 : P.submodule.mkQ (x₁.val - x₂.val) = 0 := by
        rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
    have hmkQ : P.submodule.mkQ x₁.val = P.submodule.mkQ x₂.val :=
      sub_eq_zero.mp (by rwa [map_sub] at h0)
    have heqS : (⟨x₁.val, x₁.property.1⟩ : S) = ⟨x₂.val, x₂.property.1⟩ :=
      injOn_mkQ_of_notMem_affineDirectionSet hP hmkQ
    exact Subtype.ext (congrArg (Subtype.val : S → V) heqS)
  have hg_surj : Function.Surjective g := fun z ↦ by
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective P₀ z
    have hc1 := Projectivization.ncard_inter_affineLine_eq_one_of_notMem hS hP (v + u.val)
    have hpos_c1 : 0 < (S ∩ Projectivization.affineLine F (v + u.val) P).ncard := by omega
    obtain ⟨w, hwS, hwP⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos_c1
    have hwU : w - v ∈ U := by
      rw [show w - v = (w - (v + u.val)) + u.val by abel]
      exact U.add_mem (hPU hwP) u.property
    refine ⟨⟨w, hwS, hwU⟩, ?_⟩
    have hdiff : (⟨w - v, hwU⟩ : U) - u = ⟨w - (v + u.val), hPU hwP⟩ :=
      Subtype.ext (show (w - v) - u.val = w - (v + u.val) by abel)
    have hker : (⟨w - v, hwU⟩ : U) - u ∈ LinearMap.ker P₀.mkQ := by
      rw [Submodule.ker_mkQ, hdiff]
      exact hwP
    rw [LinearMap.mem_ker, map_sub] at hker
    exact sub_eq_zero.mp hker
  rw [← Nat.card_coe_set_eq T, Nat.card_congr (Equiv.ofBijective g ⟨hg_inj, hg_surj⟩),
    Module.natCard_eq_pow_finrank (K := F), hQ_dim]

/-- Under `2 ≤ Module.finrank F V`, `S.ncard = Nat.card F ^ (Module.finrank F V - 1)`, and the
strict Storme-Sziklai direction bound, `Projectivization.affineDirectionSet F S` is nonempty and
omits at least one projective point `P₀ : ℙ F V`. -/
theorem affineDirectionSet_nonempty_and_not_univ
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hn : 2 ≤ Module.finrank F V) {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    (hD : 2 * (Projectivization.affineDirectionSet F S).ncard <
      (Nat.card F + 3) * Nat.card F ^ (Module.finrank F V - 2) +
        2 * Projectivization.qSum (Nat.card F) (Module.finrank F V - 2)) :
    (Projectivization.affineDirectionSet F S).Nonempty ∧
      ∃ P₀ : ℙ F V, P₀ ∉ Projectivization.affineDirectionSet F S := by
  have : Finite V := Module.finite_of_finite F
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  refine ⟨?_, ?_⟩
  · have h2le : 2 ≤ S.ncard := by
      rw [hS]
      exact (pow_one (Nat.card F) ▸ hq).trans (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ S, ∃ v ∈ S, u ≠ v := by
      by_contra hall
      push Not at hall
      rcases Set.eq_empty_or_nonempty S with hS0 | ⟨x₀, hx₀⟩
      · rw [hS0, Set.ncard_empty] at h2le
        omega
      · rw [Set.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun x hx ↦ hall x hx x₀ hx₀⟩,
          Set.ncard_singleton] at h2le
        omega
    exact ⟨Projectivization.mk F (u - v) (sub_ne_zero.mpr huv),
      u, hu, v, hv, sub_ne_zero.mpr huv, rfl⟩
  · by_contra hall
    push Not at hall
    rw [Set.eq_univ_iff_forall.mpr hall, Projectivization.ncard_univ_eq_qSum] at hD
    set m := Module.finrank F V - 2
    rw [show Module.finrank F V = m + 2 by omega, Projectivization.qSum_succ,
      Projectivization.qSum_succ, pow_succ' _ m] at hD
    have hpow_pos : 1 ≤ Nat.card F ^ m := Nat.one_le_pow m (Nat.card F) (by omega)
    nlinarith [Nat.card_pos (α := F)]

/-- Whenever `(Projectivization.affineDirectionSet F S).Nonempty` and `ringChar F` divides every
secant-direction affine-line intersection count, there exists a maximal exponent `e ≥ 1`. -/
theorem existsUnique_maxPrimePow_of_ringChar_dvd
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {S : Set V} (hD : (Projectivization.affineDirectionSet F S).Nonempty)
    (hp_dvd : ∀ P ∈ Projectivization.affineDirectionSet F S,
      ∀ v : V, ringChar F ∣ (S ∩ Projectivization.affineLine F v P).ncard) :
    ∃ e : ℕ, 1 ≤ e ∧
      (∀ P ∈ Projectivization.affineDirectionSet F S,
        ∀ v : V, ringChar F ^ e ∣ (S ∩ Projectivization.affineLine F v P).ncard) ∧
      ∀ e' : ℕ,
        (∀ P ∈ Projectivization.affineDirectionSet F S,
          ∀ v : V, ringChar F ^ e' ∣ (S ∩ Projectivization.affineLine F v P).ncard) →
        e' ≤ e := by
  classical
  have : Finite V := Module.finite_of_finite F
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  obtain ⟨P₀, hP₀⟩ := hD
  obtain ⟨u₁, hu₁, _, _, _, _⟩ := Projectivization.mem_affineDirectionSet_iff.mp hP₀
  have hu₁_mem : u₁ ∈ S ∩ Projectivization.affineLine F u₁ P₀ :=
    ⟨hu₁, Projectivization.self_mem_affineLine F u₁ P₀⟩
  have hpos : 0 < (S ∩ Projectivization.affineLine F u₁ P₀).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨u₁, hu₁_mem⟩
  have hbdd : ∀ e' : ℕ,
      (∀ P ∈ Projectivization.affineDirectionSet F S,
        ∀ v : V, ringChar F ^ e' ∣ (S ∩ Projectivization.affineLine F v P).ncard) →
      e' ≤ Nat.card V := fun e' he' ↦ by
    have hle : ringChar F ^ e' ≤ (S ∩ Projectivization.affineLine F u₁ P₀).ncard :=
      Nat.le_of_dvd hpos (he' P₀ hP₀ u₁)
    have hsub : (S ∩ Projectivization.affineLine F u₁ P₀).ncard ≤ Nat.card V :=
      Set.ncard_univ V ▸ Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    have hlt : e' < ringChar F ^ e' := Nat.lt_pow_self hp.one_lt
    omega
  let A : Finset ℕ := (Finset.range (Nat.card V + 1)).filter fun e' ↦
    ∀ P ∈ Projectivization.affineDirectionSet F S,
      ∀ v : V, ringChar F ^ e' ∣ (S ∩ Projectivization.affineLine F v P).ncard
  have hcardV_pos : 1 ≤ Nat.card V := Nat.card_pos
  have h1A : 1 ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_range, pow_one]
    exact ⟨by omega, hp_dvd⟩
  let e := A.max' ⟨1, h1A⟩
  refine ⟨e, Finset.le_max' A 1 h1A, (Finset.mem_filter.mp (Finset.max'_mem A ⟨1, h1A⟩)).2,
    fun e' he' ↦ ?_⟩
  have he'_le : e' ≤ Nat.card V := hbdd e' he'
  exact Finset.le_max' A e' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), he'⟩)

/-- **Master Exponent-Divisibility Assembly (`1 ≤ e` and `e ∣ h`)**: if `1 ≤ e` and conditional
subfield existence `(2 < ringChar F ^ e → ∃ K : Subfield F, Nat.card K = ringChar F ^ e)` hold over
a finite field `F`, then `∃ h : ℕ, Nat.card F = ringChar F ^ h ∧ e ∣ h`. -/
theorem exists_natCard_eq_pow_and_dvd_of_maxPrimePow
    {F : Type*} [Field F] [Finite F] {e : ℕ} (he1 : 1 ≤ e)
    (hsub : 2 < ringChar F ^ e → ∃ K : Subfield F, Nat.card K = ringChar F ^ e) :
    ∃ h : ℕ, Nat.card F = ringChar F ^ h ∧ e ∣ h := by
  let : Fintype F := Fintype.ofFinite F
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  obtain ⟨h, _, hcard⟩ := FiniteField.card F (ringChar F)
  have hcard' : Nat.card F = ringChar F ^ (h : ℕ) := Nat.card_eq_fintype_card.trans hcard
  refine ⟨(h : ℕ), hcard', ?_⟩
  by_cases hs2 : 2 < ringChar F ^ e
  · obtain ⟨K, hKcard⟩ := hsub hs2
    have : FiniteDimensional K F := Module.Finite.of_finite
    have hpow : (ringChar F ^ e) ^ Module.finrank K F = ringChar F ^ (h : ℕ) := by
      rw [← hKcard, ← Module.natCard_eq_pow_finrank (K := K) (V := F), hcard']
    rw [← pow_mul] at hpow
    exact ⟨Module.finrank K F, (Nat.pow_right_injective hp.two_le hpow).symm⟩
  · have he_eq_one : e = 1 := by
      by_contra hne1
      have h4 : 4 ≤ ringChar F ^ e := (show 4 ≤ 2 ^ 2 by norm_num).trans
        ((Nat.pow_le_pow_left hp.two_le 2).trans (Nat.pow_le_pow_right hp.pos (by omega)))
      omega
    exact he_eq_one ▸ one_dvd _

/-- Multivariate graph-and-pencil configuration in `(F × (Fin k → F)) × F` (`AG(k + 2, q)`),
packaging a height profile `profile : F × (Fin k → F) → F` together with a hyperplane covector
`covector : Fin k → F`. -/
structure AffineGraphSlice (F : Type*) (k : ℕ) where
  /-- Graph height function on `F × (Fin k → F)`. -/
  profile : F × (Fin k → F) → F
  /-- Auxiliary hyperplane covector selecting a `1`-parameter pencil of hyperplanes at infinity. -/
  covector : Fin k → F

/-- The affine graph point set `{(p, G.profile p) | p : F × (Fin k → F)}` in
`(F × (Fin k → F)) × F`. -/
@[expose]
def slicePointSet {F : Type*} {k : ℕ} (G : AffineGraphSlice F k) :
    Set ((F × (Fin k → F)) × F) :=
  {v : (F × (Fin k → F)) × F | v.2 = G.profile v.1}

/-- Membership characterization for `slicePointSet`. -/
@[scoped simp]
theorem mem_slicePointSet_iff {F : Type*} {k : ℕ} (G : AffineGraphSlice F k)
    (v : (F × (Fin k → F)) × F) :
    v ∈ slicePointSet G ↔ v.2 = G.profile v.1 := Iff.rfl

/-- The projective hyperplane at infinity in `ℙ F ((F × (Fin k → F)) × F)` defined by
`w = p.1 * y + ∑ j, p.2 j * G.covector j`. -/
@[expose]
def sliceHyperplaneDirSet {F : Type*} [Field F] {k : ℕ}
    (G : AffineGraphSlice F k) (y : F) : Set (ℙ F ((F × (Fin k → F)) × F)) :=
  {P | ∃ p : F × (Fin k → F),
    ∃ hp : (p, p.1 * y + ∑ j : Fin k, p.2 j * G.covector j) ≠ 0,
      Projectivization.mk F (p, p.1 * y + ∑ j : Fin k, p.2 j * G.covector j) hp = P}

/-- Storme-Sziklai Section 3 multivariate Redei polynomial specialization
`∏ p : F × (Fin k → F), (X - C (G.profile p - p.1 * y - ∑ j, p.2 j * G.covector j))`. -/
@[expose]
noncomputable def multivarRedeiPoly {F : Type*} [Field F] [Finite F] {k : ℕ}
    (G : AffineGraphSlice F k) (y : F) : Polynomial F := by
  let : Fintype F := Fintype.ofFinite F
  exact ∏ p : F × (Fin k → F),
    (Polynomial.X - Polynomial.C (G.profile p - p.1 * y - ∑ j : Fin k, p.2 j * G.covector j))

private theorem rootMultiplicity_prod_ne_zero {F ι : Type*} [Field F] (S : Finset ι)
    (p : ι → Polynomial F) (hp : ∀ i ∈ S, p i ≠ 0) (c : F) :
    (∏ i ∈ S, p i).rootMultiplicity c = ∑ i ∈ S, (p i).rootMultiplicity c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hpa : p a ≠ 0 := hp a (Finset.mem_insert_self a S)
    have hpS : ∀ i ∈ S, p i ≠ 0 := fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hpa (Finset.prod_ne_zero_iff.mpr hpS)), ih hpS]

private theorem sub_pow_ringChar_pow {F : Type*} [Field F] [Finite F]
    (A B : Polynomial F) (m : ℕ) :
    (A - B) ^ (ringChar F ^ m) = A ^ (ringChar F ^ m) - B ^ (ringChar F ^ m) := by
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (Polynomial F) p := Polynomial.instCharP
  rw [sub_eq_add_neg, add_pow_char_pow (R := Polynomial F) A (-B) p m]
  by_cases hp2 : p = 2
  · have hneg : ∀ P : Polynomial F, -P = P := fun P ↦ by
      have hp0 : ((p : ℕ) : Polynomial F) = 0 := CharP.cast_eq_zero (Polynomial F) p
      rw [hp2, Nat.cast_ofNat] at hp0
      exact neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, hp0, zero_mul])
    rw [hneg B, sub_eq_add_neg, hneg (B ^ p ^ m)]
  · rw [(hp.odd_of_ne_two hp2).pow.neg_pow, ← sub_eq_add_neg]

/-- The root multiplicity of `c : F` in `multivarRedeiPoly G y` equals the number of points
`p : F × (Fin k → F)` on the affine hyperplane `G.profile p - p.1 * y - ∑ j, p.2 j * z j = c`. -/
theorem rootMultiplicity_multivarRedeiPoly {F : Type*} [Field F] [Finite F] {k : ℕ}
    (G : AffineGraphSlice F k) (y c : F) :
    (multivarRedeiPoly G y).rootMultiplicity c =
      {p : F × (Fin k → F) |
        G.profile p - p.1 * y - ∑ j : Fin k, p.2 j * G.covector j = c}.ncard := by
  classical
  let : Fintype F := Fintype.ofFinite F
  let φ : F × (Fin k → F) → F := fun p ↦ G.profile p - p.1 * y - ∑ j : Fin k, p.2 j * G.covector j
  have hpoly : multivarRedeiPoly G y = ∏ p, (Polynomial.X - Polynomial.C (φ p)) := rfl
  rw [hpoly, rootMultiplicity_prod_ne_zero Finset.univ
    (fun p ↦ Polynomial.X - Polynomial.C (φ p)) (fun p _ ↦ Polynomial.X_sub_C_ne_zero (φ p)) c]
  have hterm : ∀ p : F × (Fin k → F),
      (Polynomial.X - Polynomial.C (φ p)).rootMultiplicity c = if φ p = c then 1 else 0 :=
    fun p ↦ by
    rw [Polynomial.rootMultiplicity_X_sub_C]
    by_cases hpc : φ p = c
    · rw [ite_eq_left hpc.symm, ite_eq_left hpc]
    · rw [ite_eq_right (Ne.symm hpc), ite_eq_right hpc]
  simp_rw [hterm]
  rw [← Finset.card_filter, ← Set.ncard_coe_finset]
  exact congrArg Set.ncard (Set.ext fun p ↦ by simp [φ])

/-- **Storme-Sziklai Section 3 Multivariate Redei Hyperplane Theorem**: whenever the projective
hyperplane `sliceHyperplaneDirSet G y` is not contained in
`Projectivization.affineDirectionSet F (slicePointSet G)`, the polynomial `multivarRedeiPoly G y`
equals `Polynomial.X ^ (Nat.card F ^ (k + 1)) - Polynomial.X ^ (Nat.card F ^ k)`. -/
theorem multivarRedeiPoly_eq_of_not_subset {F : Type*} [Field F] [Finite F] {k : ℕ}
    (G : AffineGraphSlice F k) (y : F)
    (hnot : ¬ (sliceHyperplaneDirSet G y ⊆
      Projectivization.affineDirectionSet F (slicePointSet G))) :
    multivarRedeiPoly G y =
      Polynomial.X ^ (Nat.card F ^ (k + 1)) - Polynomial.X ^ (Nat.card F ^ k) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨_, ⟨v₀, hv, rfl⟩, hPD⟩ := Set.not_subset.mp hnot
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ hv (by simp [h0])
  let L₀ : Submodule F (F × (Fin k → F)) := F ∙ v₀
  let Q := (F × (Fin k → F)) ⧸ L₀
  have hsurj : Function.Surjective L₀.mkQ := Submodule.mkQ_surjective L₀
  have : Finite Q := Finite.of_surjective L₀.mkQ hsurj
  let : Fintype Q := Fintype.ofFinite Q
  choose sec hsec using hsurj
  let eFun : Q × F → F × (Fin k → F) := fun qs ↦ sec qs.1 + qs.2 • v₀
  have he_inj : Function.Injective eFun := fun ⟨q₁, s₁⟩ ⟨q₂, s₂⟩ heq ↦ by
    have hv0_ker : L₀.mkQ v₀ = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact Submodule.mem_span_singleton_self v₀
    have hq_eq : q₁ = q₂ := by
      have hmk := congrArg L₀.mkQ heq
      dsimp only [eFun] at hmk
      rw [map_add, map_add, map_smul, map_smul, hsec, hsec, hv0_ker, smul_zero, add_zero,
        smul_zero, add_zero] at hmk
      exact hmk
    subst hq_eq
    have hsub0 : (s₁ - s₂) • v₀ = 0 := by rw [sub_smul, add_left_cancel heq, sub_self]
    exact Prod.ext rfl (sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right hv₀))
  have he_surj : Function.Surjective eFun := fun p ↦ by
    have hmem : p - sec (L₀.mkQ p) ∈ LinearMap.ker L₀.mkQ := by
      rw [LinearMap.mem_ker, map_sub, hsec, sub_self]
    rw [Submodule.ker_mkQ] at hmem
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨(L₀.mkQ p, s), show sec (L₀.mkQ p) + s • v₀ = p by rw [hs, add_sub_cancel]⟩
  let e : Q × F ≃ F × (Fin k → F) := Equiv.ofBijective eFun ⟨he_inj, he_surj⟩
  have hcardQ : Fintype.card Q = Nat.card F ^ k := by
    have hc := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
      Finset.card_fin] at hc
    rw [Nat.card_eq_fintype_card]
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos (by linarith)
  let φ : F × (Fin k → F) → F := fun p ↦ G.profile p - p.1 * y - ∑ j : Fin k, p.2 j * G.covector j
  have hpoly : multivarRedeiPoly G y = ∏ p, (Polynomial.X - Polynomial.C (φ p)) := rfl
  have hfiber_prod : ∀ q₀ : Q, (∏ s : F, (Polynomial.X - Polynomial.C (φ (e (q₀, s))))) =
      Polynomial.X ^ Nat.card F - Polynomial.X := fun q₀ ↦ by
    have hinj_s : Function.Injective (fun s : F ↦ φ (e (q₀, s))) := fun s₁ s₂ hφs ↦ by
      by_contra hs_ne
      apply hPD
      rw [Projectivization.mem_affineDirectionSet_iff]
      let p₁ := e (q₀, s₁)
      let p₂ := e (q₀, s₂)
      have hp_diff : p₁ - p₂ = (s₁ - s₂) • v₀ := by
        change (sec q₀ + s₁ • v₀) - (sec q₀ + s₂ • v₀) = (s₁ - s₂) • v₀
        rw [sub_smul]
        abel
      have hp1_fst : p₁.1 - p₂.1 = (s₁ - s₂) * v₀.1 := by simpa using congrArg Prod.fst hp_diff
      have hp1_snd : ∀ j : Fin k, p₁.2 j - p₂.2 j = (s₁ - s₂) * v₀.2 j := fun j ↦ by
        simpa using congrFun (congrArg Prod.snd hp_diff) j
      have hg_diff : G.profile p₁ - G.profile p₂ =
          (s₁ - s₂) * (v₀.1 * y + ∑ j : Fin k, v₀.2 j * G.covector j) := by
        have hsum_diff : (∑ j, p₁.2 j * G.covector j) - (∑ j, p₂.2 j * G.covector j) =
            (s₁ - s₂) * ∑ j, v₀.2 j * G.covector j := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← sub_mul, hp1_snd j, mul_assoc]
        have hfst_diff : p₁.1 * y - p₂.1 * y = (s₁ - s₂) * (v₀.1 * y) := by
          rw [← sub_mul, hp1_fst, mul_assoc]
        linear_combination hφs + hfst_diff + hsum_diff
      have hs_sub : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hs_ne
      have hvec_eq : ((p₁, G.profile p₁) : (F × (Fin k → F)) × F) - (p₂, G.profile p₂) =
          (s₁ - s₂) • (v₀, v₀.1 * y + ∑ j : Fin k, v₀.2 j * G.covector j) :=
        Prod.ext (Prod.ext hp1_fst (funext hp1_snd)) (by simpa [smul_eq_mul] using hg_diff)
      have hvec_ne : ((p₁, G.profile p₁) : (F × (Fin k → F)) × F) - (p₂, G.profile p₂) ≠ 0 :=
        hvec_eq ▸ smul_ne_zero hs_sub hv
      refine ⟨(p₁, G.profile p₁), rfl, (p₂, G.profile p₂), rfl, hvec_ne, ?_⟩
      refine (Projectivization.mk_eq_mk_iff F _ _ hvec_ne hv).mpr ⟨Units.mk0 (s₁ - s₂) hs_sub, ?_⟩
      rw [Units.smul_def, Units.val_mk0]
      exact hvec_eq.symm
    rw [Fintype.prod_bijective _ (Finite.injective_iff_bijective.mp hinj_s) _
      (fun c ↦ Polynomial.X - Polynomial.C c) (fun _ ↦ rfl)]
    exact FiniteField.prod_X_sub_C_eq_X_pow_natCard_sub_X
  rw [hpoly, ← Fintype.prod_equiv e _ _ (fun _ ↦ rfl), Fintype.prod_prod_type]
  simp_rw [hfiber_prod]
  rw [Finset.prod_const, Finset.card_univ, hcardQ]
  obtain ⟨h, _, hcard⟩ := FiniteField.card F (ringChar F)
  have hqk : Nat.card F ^ k = ringChar F ^ ((h : ℕ) * k) := by
    rw [Nat.card_eq_fintype_card, hcard, ← pow_mul]
  rw [hqk, sub_pow_ringChar_pow, ← hqk, ← pow_mul, pow_succ']

/-- **Storme-Sziklai Dual Hyperplane-Pencil Bound**: if `D = affineDirectionSet F (slicePointSet G)`
satisfies the Storme-Sziklai bound, then
`2 * {y : F | sliceHyperplaneDirSet G y ⊆ D}.ncard < Nat.card F + 3`. -/
theorem two_mul_ncard_hyperplane_subset_lt_of_bound {F : Type*} [Field F] [Finite F] {k : ℕ}
    (G : AffineGraphSlice F k)
    (hD : 2 * (Projectivization.affineDirectionSet F (slicePointSet G)).ncard <
      (Nat.card F + 3) * Nat.card F ^ k + 2 * Projectivization.qSum (Nat.card F) k) :
    2 * {y : F | sliceHyperplaneDirSet G y ⊆
      Projectivization.affineDirectionSet F (slicePointSet G)}.ncard < Nat.card F + 3 := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have : Finite (ℙ F ((F × (Fin k → F)) × F)) := Finite.of_surjective
    (fun u : {v : (F × (Fin k → F)) × F // v ≠ 0} ↦ Projectivization.mk F u.val u.property)
    fun P ↦ ⟨⟨P.rep, P.rep_ne_zero⟩, P.mk_rep⟩
  set D := Projectivization.affineDirectionSet F (slicePointSet G)
  set Yset : Set F := {y : F | sliceHyperplaneDirSet G y ⊆ D}
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  by_cases hm2 : Yset.ncard < 2
  · omega
  · obtain ⟨y₁, hy₁, _, _, _⟩ : ∃ y₁ ∈ Yset, ∃ y₂ ∈ Yset, y₁ ≠ y₂ := by
      by_contra hall
      push Not at hall
      rcases Set.eq_empty_or_nonempty Yset with hY0 | ⟨y₀, hy₀⟩
      · rw [hY0, Set.ncard_empty] at hm2
        omega
      · rw [Set.eq_singleton_iff_unique_mem.mpr ⟨hy₀, fun y hy ↦ hall y hy y₀ hy₀⟩,
          Set.ncard_singleton] at hm2
        omega
    let Axis : Set (ℙ F ((F × (Fin k → F)) × F)) := {P | ∃ u : Fin k → F,
      ∃ hu : (((0 : F), u), ∑ j, u j * G.covector j) ≠ 0,
        Projectivization.mk F (((0 : F), u), ∑ j, u j * G.covector j) hu = P}
    have hAxis_sub_D : Axis ⊆ D := (show Axis ⊆ sliceHyperplaneDirSet G y₁ from fun _ ⟨u, hu, hP⟩ ↦
      ⟨(0, u), by simpa using hu, by
        rw [← hP]
        congr 1
        simp⟩).trans hy₁
    have hAxis_card : Axis.ncard = Projectivization.qSum (Nat.card F) k := by
      let ψ : (Fin k → F) →ₗ[F] (F × (Fin k → F)) × F :=
        { toFun := fun u ↦ ((0, u), ∑ j : Fin k, u j * G.covector j)
          map_add' := fun u₁ u₂ ↦ Prod.ext (Prod.ext (by simp) (by simp))
            (by simp [add_mul, Finset.sum_add_distrib])
          map_smul' := fun c u ↦ Prod.ext (Prod.ext (by simp) (by simp)) (by
            simp only [Prod.smul_snd, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ mul_assoc c (u j) (G.covector j)) }
      have hψ_inj : Function.Injective ψ := fun _ _ h ↦ congrArg Prod.snd (congrArg Prod.fst h)
      let S_axis := Projectivization.Subspace.map ψ hψ_inj ⊤
      have hAxis_eq : Axis = (S_axis : Set (ℙ F ((F × (Fin k → F)) × F))) := by
        ext P
        simp only [Axis, S_axis, Projectivization.Subspace.coe_map,
          Projectivization.Subspace.coe_top, Set.image_univ, Set.mem_range, Set.mem_ofPred_eq]
        refine ⟨fun ⟨u, hu, hP⟩ ↦ ?_, fun ⟨Q, hQ⟩ ↦ ?_⟩
        · have hu0 : u ≠ 0 := fun h0 ↦ hu (by simp [h0])
          exact ⟨Projectivization.mk F u hu0, (Projectivization.map_mk ψ hψ_inj u hu0).trans hP⟩
        · induction Q using Projectivization.ind with | h u hu =>
          exact ⟨u, map_zero ψ ▸ hψ_inj.ne hu,
            (Projectivization.map_mk ψ hψ_inj u hu).symm.trans hQ⟩
      rw [hAxis_eq, Projectivization.ncard_subspace_eq_qSum,
        Projectivization.Subspace.submodule_map, Projectivization.Subspace.submodule.map_top,
        Submodule.map_top, LinearMap.finrank_range_of_inj hψ_inj, Module.finrank_fin_fun]
    let punc (y : F) : Set (ℙ F ((F × (Fin k → F)) × F)) :=
      Set.range fun u : Fin k → F ↦
        Projectivization.mk F (((1 : F), u), y + ∑ j : Fin k, u j * G.covector j)
          (fun h ↦ one_ne_zero (congrArg Prod.fst (congrArg Prod.fst h)))
    have hpunc_card : ∀ y : F, (punc y).ncard = Nat.card F ^ k := fun y ↦ by
      have hinj : Function.Injective (fun u : Fin k → F ↦
          Projectivization.mk F (((1 : F), u), y + ∑ j : Fin k, u j * G.covector j)
            (fun h ↦ one_ne_zero (congrArg Prod.fst (congrArg Prod.fst h)))) := fun u₁ u₂ hmk ↦ by
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp hmk
        have hc1 : (c : F) = 1 := by
          simpa [Units.smul_def] using congrArg Prod.fst (congrArg Prod.fst hc)
        simpa [Units.smul_def, hc1] using (congrArg Prod.snd (congrArg Prod.fst hc)).symm
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_pi,
        Finset.prod_const, Finset.card_fin, ← Nat.card_eq_fintype_card]
    have hpunc_sub_H : ∀ y : F, punc y ⊆ sliceHyperplaneDirSet G y := by
      rintro y _ ⟨u, rfl⟩
      refine ⟨(1, u), fun h ↦ one_ne_zero (congrArg Prod.fst (congrArg Prod.fst h)), ?_⟩
      congr 1
      simp
    have hpunc_disj_Axis : ∀ y : F, Disjoint (punc y) Axis := fun y ↦ by
      rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ ⟨w, hw, hmk⟩
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ hw _).mp hmk
      have h10 := congrArg Prod.fst (congrArg Prod.fst hc)
      simp [Units.smul_def] at h10
    have hpunc_disj : Pairwise fun y₁ y₂ : F ↦ Disjoint (punc y₁) (punc y₂) := fun a₁ a₂ hne ↦ by
      change Disjoint (punc a₁) (punc a₂)
      rw [Set.disjoint_left]
      rintro _ ⟨u₁, rfl⟩ ⟨u₂, hmk⟩
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp hmk
      have hc1 : (c : F) = 1 := by
        simpa [Units.smul_def] using congrArg Prod.fst (congrArg Prod.fst hc)
      rw [Units.smul_def, hc1, one_smul] at hc
      have hu_eq : u₁ = u₂ := congrArg Prod.snd (congrArg Prod.fst hc)
      subst hu_eq
      exact hne (add_right_cancel (congrArg Prod.snd hc))
    let Yfin : Finset F := (Set.toFinite Yset).toFinset
    let puncFin : F → Finset (ℙ F ((F × (Fin k → F)) × F)) :=
      fun y ↦ (Set.toFinite (punc y)).toFinset
    let AxisFin : Finset (ℙ F ((F × (Fin k → F)) × F)) := (Set.toFinite Axis).toFinset
    let Dfin : Finset (ℙ F ((F × (Fin k → F)) × F)) := (Set.toFinite D).toFinset
    have hdisj_bi : (Yfin : Set F).PairwiseDisjoint puncFin := fun a₁ _ a₂ _ hne ↦ by
      change Disjoint (puncFin a₁) (puncFin a₂)
      rw [Finset.disjoint_left]
      exact fun P hP₁ hP₂ ↦ Set.disjoint_left.mp (hpunc_disj hne)
        ((Set.Finite.mem_toFinset _).mp hP₁) ((Set.Finite.mem_toFinset _).mp hP₂)
    have hdisj_union_axis : Disjoint (Yfin.biUnion puncFin) AxisFin := by
      rw [Finset.disjoint_left]
      intro P hP hAx
      obtain ⟨y, _, hPy⟩ := Finset.mem_biUnion.mp hP
      exact Set.disjoint_left.mp (hpunc_disj_Axis y)
        ((Set.Finite.mem_toFinset _).mp hPy) ((Set.Finite.mem_toFinset _).mp hAx)
    have hsub_Dfin : Yfin.biUnion puncFin ∪ AxisFin ⊆ Dfin := fun P hP ↦ by
      rw [Set.Finite.mem_toFinset]
      rcases Finset.mem_union.mp hP with hbi | hax
      · obtain ⟨y, hyY, hPy⟩ := Finset.mem_biUnion.mp hbi
        exact ((Set.Finite.mem_toFinset _).mp hyY)
          (hpunc_sub_H y ((Set.Finite.mem_toFinset _).mp hPy))
      · exact hAxis_sub_D ((Set.Finite.mem_toFinset _).mp hax)
    have hcard_le := Finset.card_le_card hsub_Dfin
    rw [Finset.card_union_of_disjoint hdisj_union_axis, Finset.card_biUnion hdisj_bi] at hcard_le
    have hsum_eq : ∑ y ∈ Yfin, (puncFin y).card = Yset.ncard * Nat.card F ^ k := by
      have h1 : ∀ y ∈ Yfin, (puncFin y).card = Nat.card F ^ k := fun y _ ↦ by
        rw [← Set.ncard_eq_toFinset_card (punc y) (Set.toFinite _), hpunc_card y]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul,
        ← Set.ncard_eq_toFinset_card Yset (Set.toFinite _)]
    rw [hsum_eq, ← Set.ncard_eq_toFinset_card Axis (Set.toFinite _), hAxis_card,
      ← Set.ncard_eq_toFinset_card D (Set.toFinite _)] at hcard_le
    have hqk_pos : 0 < Nat.card F ^ k := pow_pos (by omega) k
    exact lt_of_mul_lt_mul_right (show 2 * Yset.ncard * Nat.card F ^ k <
      (Nat.card F + 3) * Nat.card F ^ k by nlinarith) (Nat.zero_le _)

private noncomputable def liftQuotientPoint {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (R : ℙ F V) (x : ℙ F (V ⧸ R.submodule)) : Projectivization.Subspace F V :=
  (x.submodule.comap R.submodule.mkQ).projectivization

private theorem finrank_comap_mkQ_eq_succ {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (R : ℙ F V) (N : Submodule F (V ⧸ R.submodule)) :
    Module.finrank F ↥(N.comap R.submodule.mkQ) = Module.finrank F N + 1 := by
  set U := N.comap R.submodule.mkQ
  have hR_le : R.submodule ≤ U := fun v hv ↦ by
    rw [Submodule.mem_comap]
    have h0 : R.submodule.mkQ v = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
    rw [h0]
    exact N.zero_mem
  let f : U →ₗ[F] N :=
    { toFun := fun u ↦ ⟨R.submodule.mkQ u.val, u.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hf_surj : Function.Surjective f := fun ⟨q, hq⟩ ↦ by
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective R.submodule q
    exact ⟨⟨v, hq⟩, rfl⟩
  let inc : R.submodule →ₗ[F] LinearMap.ker f :=
    { toFun := fun r ↦ ⟨⟨r.val, hR_le r.property⟩, Subtype.ext (by
        change R.submodule.mkQ r.val = 0
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact r.property)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinc_bij : Function.Bijective inc := by
    refine ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun z : LinearMap.ker f ↦ z.val.val) h), ?_⟩
    rintro ⟨⟨v, _⟩, hvker⟩
    have h0 : R.submodule.mkQ v = 0 := congrArg Subtype.val hvker
    have hvR : v ∈ R.submodule := by rwa [← Submodule.ker_mkQ R.submodule, LinearMap.mem_ker]
    exact ⟨⟨v, hvR⟩, rfl⟩
  have hker_dim : Module.finrank F (LinearMap.ker f) = 1 := by
    rw [← (LinearEquiv.ofBijective inc hinc_bij).finrank_eq, R.finrank_submodule]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, hker_dim] at hrn
  exact hrn.symm

private theorem liftQuotientPoint_mem_linePencil {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (R : ℙ F V) (x : ℙ F (V ⧸ R.submodule)) :
    liftQuotientPoint R x ∈ Projectivization.linePencil R := by
  rw [Projectivization.mem_linePencil_iff]
  have hsub_eq : (liftQuotientPoint R x).submodule = x.submodule.comap R.submodule.mkQ :=
    Projectivization.Subspace.submodule.apply_symm_apply _
  refine ⟨?_, ?_⟩
  · rw [liftQuotientPoint]
    refine (Submodule.mem_projectivization_iff_submodule_le _ R).mpr fun v hv ↦ ?_
    rw [Submodule.mem_comap]
    have h0 : R.submodule.mkQ v = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
    rw [h0]
    exact x.submodule.zero_mem
  · rw [hsub_eq, finrank_comap_mkQ_eq_succ R x.submodule, x.finrank_submodule]

private theorem liftQuotientPoint_injective {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (R : ℙ F V) : Function.Injective (liftQuotientPoint R) := fun x₁ x₂ h ↦ by
  have hsub := congrArg Projectivization.Subspace.submodule h
  simp only [liftQuotientPoint, Projectivization.Subspace.submodule.apply_symm_apply] at hsub
  refine Projectivization.submodule_injective (Submodule.ext fun q ↦ ?_)
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective R.submodule q
  change v ∈ x₁.submodule.comap R.submodule.mkQ ↔ v ∈ x₂.submodule.comap R.submodule.mkQ
  rw [hsub]

/-- **Bose-Burton Secant-Pencil Subspace Bound**: under `2 ≤ Module.finrank F V`,
`S.ncard = Nat.card F ^ (Module.finrank F V - 1)`, and `R ∈ affineDirectionSet F S`,
at least `Projectivization.qSum (Nat.card F) (Module.finrank F V - 2)` projective lines in
`Projectivization.linePencil R` lie inside `Projectivization.affineDirectionSet F S`. -/
theorem qSum_le_ncard_full_lines_in_linePencil
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hn : 2 ≤ Module.finrank F V) {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    {R : ℙ F V} (hR : R ∈ Projectivization.affineDirectionSet F S) :
    Projectivization.qSum (Nat.card F) (Module.finrank F V - 2) ≤
      {L ∈ Projectivization.linePencil R |
        (L : Set (ℙ F V)) ⊆ Projectivization.affineDirectionSet F S}.ncard := by
  classical
  by_cases hn2 : Module.finrank F V = 2
  · rw [hn2, Nat.sub_self, Projectivization.qSum_zero]
    exact Nat.zero_le _
  · have hn3 : 3 ≤ Module.finrank F V := by omega
    have : Finite V := Module.finite_of_finite F
    have : Finite (Projectivization.Subspace F V) :=
      Finite.of_injective (fun L : Projectivization.Subspace F V ↦ (L : Set (ℙ F V)))
        SetLike.coe_injective
    let Q := V ⧸ R.submodule
    have : Finite Q :=
      Finite.of_surjective R.submodule.mkQ (Submodule.mkQ_surjective R.submodule)
    have hdimQ : Module.finrank F Q + 1 = Module.finrank F V :=
      finrank_quotient_point_submodule_add_one R
    set D := Projectivization.affineDirectionSet F S
    set FullLines := {L ∈ Projectivization.linePencil R | (L : Set (ℙ F V)) ⊆ D}
    set B : Set (ℙ F Q) := {x : ℙ F Q | (liftQuotientPoint R x : Set (ℙ F V)) ⊆ D}
    have hB_le : B.ncard ≤ FullLines.ncard := by
      rw [← Set.ncard_image_of_injective B (liftQuotientPoint_injective R)]
      exact Set.ncard_le_ncard (fun _ ⟨x, hxB, h⟩ ↦ h ▸ ⟨liftQuotientPoint_mem_linePencil R x, hxB⟩)
        (Set.toFinite _)
    by_contra hlt
    have hB_lt : B.ncard < Projectivization.qSum (Nat.card F) (Module.finrank F Q - 2 + 1) := by
      rw [show Module.finrank F Q - 2 + 1 = Module.finrank F V - 2 by omega]
      omega
    obtain ⟨M, hMdim, hMdisj⟩ := Projectivization.exists_disjoint_subspace_of_ncard_lt_qSum
      (K := F) (V := Q) (k := 2) (by omega) (by omega) hB_lt
    let W : Submodule F V := M.submodule.comap R.submodule.mkQ
    have hR_le_W : R.submodule ≤ W := fun v hv ↦ by
      rw [Submodule.mem_comap]
      have h0 : R.submodule.mkQ v = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
      rw [h0]
      exact M.submodule.zero_mem
    have hWdim : Module.finrank F W = 3 := by rw [finrank_comap_mkQ_eq_succ R M.submodule, hMdim]
    have hM_card : (M : Set (ℙ F Q)).ncard = Nat.card F + 1 := by
      rw [Projectivization.ncard_subspace_eq_qSum, hMdim, Projectivization.qSum_succ,
        Projectivization.qSum_one, pow_one, add_comm]
    have hM_pos : 0 < (M : Set (ℙ F Q)).ncard := by omega
    obtain ⟨x₀, hx₀M⟩ := (Set.ncard_pos (Set.toFinite _)).mp hM_pos
    obtain ⟨P₀, hP₀L, hP₀D⟩ := Set.not_subset.mp (Set.disjoint_left.mp hMdisj hx₀M)
    have hP₀_le_W : P₀.submodule ≤ W := by
      have hP₀_le_L : P₀.submodule ≤ (liftQuotientPoint R x₀).submodule :=
        (Submodule.mem_projectivization_iff_submodule_le _ P₀).mp
          (by simpa [Projectivization.Subspace.submodule.symm_apply_apply] using hP₀L)
      rw [liftQuotientPoint, Projectivization.Subspace.submodule.apply_symm_apply] at hP₀_le_L
      exact hP₀_le_L.trans fun v hv ↦ ((Submodule.mem_projectivization_iff_submodule_le
        M.submodule x₀).mp (by simpa [Projectivization.Subspace.submodule.symm_apply_apply]
          using hx₀M)) hv
    have hW_coset : ∀ v : V, (S ∩ {w : V | w - v ∈ W}).ncard = Nat.card F ^ 2 := fun v ↦ by
      rw [ncard_inter_subspace_coset_of_notMem hS hP₀_le_W hP₀D v, hWdim]
    have hL_coset : ∀ x ∈ M, ∀ v : V,
        (S ∩ {w : V | w - v ∈ (liftQuotientPoint R x).submodule}).ncard = Nat.card F :=
      fun x hxM v ↦ by
      obtain ⟨Px, hPxL, hPxD⟩ := Set.not_subset.mp (Set.disjoint_left.mp hMdisj hxM)
      have hPx_le : Px.submodule ≤ (liftQuotientPoint R x).submodule :=
        (Submodule.mem_projectivization_iff_submodule_le _ Px).mp
          (by simpa [Projectivization.Subspace.submodule.symm_apply_apply] using hPxL)
      have hc := ncard_inter_subspace_coset_of_notMem hS hPx_le hPxD v
      rw [(liftQuotientPoint_mem_linePencil R x).2] at hc
      simpa using hc
    obtain ⟨u₁, hu₁S, u₂, hu₂S, hu_ne, hmkR⟩ := Projectivization.mem_affineDirectionSet_iff.mp hR
    have hu12_R : u₁ - u₂ ∈ R.submodule := by
      rw [← hmkR, Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self (u₁ - u₂)
    set S₁ : Set V := S ∩ {w : V | w - u₁ ∈ W}
    let : Fintype S₁ := Fintype.ofFinite S₁
    let : Fintype M.submodule := Fintype.ofFinite M.submodule
    let projM : S₁ → M.submodule := fun w ↦ ⟨R.submodule.mkQ (w.val - u₁), w.property.2⟩
    have hproj_not_inj : ¬ Function.Injective projM := fun hinj ↦ by
      have hu₁_in : u₁ ∈ S₁ := ⟨hu₁S, by simp [W.zero_mem]⟩
      have hu₂_in : u₂ ∈ S₁ := ⟨hu₂S, by
        change u₂ - u₁ ∈ W
        rw [show u₂ - u₁ = -(u₁ - u₂) by abel]
        exact W.neg_mem (hR_le_W hu12_R)⟩
      have heq_proj : projM ⟨u₁, hu₁_in⟩ = projM ⟨u₂, hu₂_in⟩ := Subtype.ext (by
        change R.submodule.mkQ (u₁ - u₁) = R.submodule.mkQ (u₂ - u₁)
        rw [sub_self, map_zero]
        symm
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ, show u₂ - u₁ = -(u₁ - u₂) by abel]
        exact R.submodule.neg_mem hu12_R)
      exact hu_ne (sub_eq_zero.mpr (congrArg Subtype.val (hinj heq_proj)))
    have hcard_eq : Fintype.card S₁ = Fintype.card M.submodule := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        hW_coset u₁, Module.natCard_eq_pow_finrank (K := F) (V := M.submodule), hMdim]
    have hproj_not_surj : ¬ Function.Surjective projM := fun hsurj ↦ by
      let eCard : M.submodule ≃ S₁ := (Fintype.equivOfCardEq hcard_eq).symm
      have hbij_comp : Function.Bijective (projM ∘ eCard) :=
        Finite.surjective_iff_bijective.mp (hsurj.comp eCard.surjective)
      refine hproj_not_inj fun a b hab ↦ ?_
      have heq : eCard (eCard.symm a) = eCard (eCard.symm b) := congrArg eCard (hbij_comp.1
        (by change projM (eCard (eCard.symm a)) = projM (eCard (eCard.symm b))
            rw [eCard.apply_symm_apply, eCard.apply_symm_apply, hab]))
      simpa using heq
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : M.submodule, m₀ ∉ Set.range projM := by
      by_contra hall
      push Not at hall
      exact hproj_not_surj fun m ↦ hall m
    obtain ⟨z₀, hz₀⟩ := Submodule.mkQ_surjective R.submodule m₀.val
    let w₀ : V := u₁ + z₀
    have hz₀_W : z₀ ∈ W := by
      rw [Submodule.mem_comap, hz₀]
      exact m₀.property
    have hcoset_W_eq : {w : V | w - w₀ ∈ W} = {w : V | w - u₁ ∈ W} := by
      ext w
      simp only [Set.mem_ofPred_eq, w₀]
      refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · rw [show w - u₁ = (w - (u₁ + z₀)) + z₀ by abel]
        exact W.add_mem hw hz₀_W
      · rw [show w - (u₁ + z₀) = (w - u₁) - z₀ by abel]
        exact W.sub_mem hw hz₀_W
    have hempty_R : S ∩ Projectivization.affineLine F w₀ R = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, Projectivization.mem_affineLine_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hwS hwR
      apply hm₀
      have hwW : w - u₁ ∈ W := by
        change w ∈ {v : V | v - u₁ ∈ W}
        rw [← hcoset_W_eq]
        exact hR_le_W hwR
      refine ⟨⟨w, hwS, hwW⟩, Subtype.ext ?_⟩
      change R.submodule.mkQ (w - u₁) = m₀.val
      have hdecomp : w - u₁ = (w - w₀) + z₀ := by
        dsimp only [w₀]
        abel
      have h0 : R.submodule.mkQ (w - w₀) = 0 := by rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]
      rw [hdecomp, map_add, h0, zero_add, hz₀]
    let Mfin : Finset (ℙ F Q) := (Set.toFinite (M : Set (ℙ F Q))).toFinset
    let S₀fin : Finset V := (Set.toFinite (S ∩ {w : V | w - w₀ ∈ W})).toFinset
    let fib : ℙ F Q → Finset V := fun x ↦
      (Set.toFinite (S ∩ {w : V | w - w₀ ∈ (liftQuotientPoint R x).submodule})).toFinset
    have hfib_disj : (Mfin : Set (ℙ F Q)).PairwiseDisjoint fib := fun x₁ _ x₂ _ hne ↦ by
      change Disjoint (fib x₁) (fib x₂)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      obtain ⟨hwS, hwL₁⟩ := (Set.Finite.mem_toFinset _).mp hw₁
      obtain ⟨_, hwL₂⟩ := (Set.Finite.mem_toFinset _).mp hw₂
      rw [Set.mem_ofPred_eq, liftQuotientPoint,
        Projectivization.Subspace.submodule.apply_symm_apply, Submodule.mem_comap] at hwL₁ hwL₂
      by_cases hq0 : R.submodule.mkQ (w - w₀) = 0
      · have hwR : w - w₀ ∈ R.submodule := by
          rwa [← Submodule.ker_mkQ R.submodule, LinearMap.mem_ker]
        have hmem_emp : w ∈ S ∩ Projectivization.affineLine F w₀ R := ⟨hwS, hwR⟩
        rw [hempty_R] at hmem_emp
        exact hmem_emp
      · have hx1_eq : Projectivization.mk F (R.submodule.mkQ (w - w₀)) hq0 = x₁ := by
          induction x₁ using Projectivization.ind with | h q₁ hq₁ =>
          rw [Projectivization.submodule_mk] at hwL₁
          exact (Projectivization.mk_eq_mk_iff_mem_span hq0 hq₁).mpr hwL₁
        have hx2_eq : Projectivization.mk F (R.submodule.mkQ (w - w₀)) hq0 = x₂ := by
          induction x₂ using Projectivization.ind with | h q₂ hq₂ =>
          rw [Projectivization.submodule_mk] at hwL₂
          exact (Projectivization.mk_eq_mk_iff_mem_span hq0 hq₂).mpr hwL₂
        exact hne (hx1_eq.symm.trans hx2_eq)
    have hbi_eq : Mfin.biUnion fib = S₀fin := by
      ext w
      simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Mfin, S₀fin, fib, SetLike.mem_coe]
      refine ⟨fun ⟨x, hxM, hwS, hwLx⟩ ↦ ?_, fun ⟨hwS, hwW⟩ ↦ ?_⟩
      · rw [liftQuotientPoint, Projectivization.Subspace.submodule.apply_symm_apply,
          Submodule.mem_comap] at hwLx
        exact ⟨hwS, ((Submodule.mem_projectivization_iff_submodule_le M.submodule x).mp
          (by simpa [Projectivization.Subspace.submodule.symm_apply_apply] using hxM)) hwLx⟩
      · have hq_ne : R.submodule.mkQ (w - w₀) ≠ 0 := fun h0 ↦ by
          have hwR : w - w₀ ∈ R.submodule := by
            rwa [← Submodule.ker_mkQ R.submodule, LinearMap.mem_ker]
          have hmem_emp : w ∈ S ∩ Projectivization.affineLine F w₀ R := ⟨hwS, hwR⟩
          rw [hempty_R] at hmem_emp
          exact hmem_emp
        refine ⟨Projectivization.mk F (R.submodule.mkQ (w - w₀)) hq_ne,
          (Projectivization.Subspace.mem_submodule_iff M hq_ne).mp hwW, hwS, ?_⟩
        rw [liftQuotientPoint, Projectivization.Subspace.submodule.apply_symm_apply,
          Submodule.mem_comap, Projectivization.submodule_mk]
        exact Submodule.mem_span_singleton_self _
    have hcard_bi := congrArg Finset.card hbi_eq
    have hfib_each : ∀ x ∈ Mfin, (fib x).card = Nat.card F := fun x hx ↦ by
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      exact hL_coset x ((Set.Finite.mem_toFinset _).mp hx) w₀
    rw [Finset.card_biUnion hfib_disj, Finset.sum_congr rfl hfib_each, Finset.sum_const,
      smul_eq_mul, ← Set.ncard_eq_toFinset_card (M : Set (ℙ F Q)) (Set.toFinite _), hM_card,
      ← Set.ncard_eq_toFinset_card _ (Set.toFinite _), hcoset_W_eq, hW_coset u₁] at hcard_bi
    nlinarith [Nat.card_pos (α := F)]

/-- **Unconditional All-Dimensions Secant-Line `p`-Divisibility**: under `2 ≤ Module.finrank F V`,
`S.ncard = Nat.card F ^ (Module.finrank F V - 1)`, and the strict Storme-Sziklai direction bound,
every secant affine line (`2 ≤ ncard`) in direction `R ∈ Projectivization.affineDirectionSet F S`
meets `S` in a multiple of `ringChar F` points. -/
theorem ringChar_dvd_ncard_inter_coset_of_two_le
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hn : 2 ≤ Module.finrank F V) {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    (hD : 2 * (Projectivization.affineDirectionSet F S).ncard <
      (Nat.card F + 3) * Nat.card F ^ (Module.finrank F V - 2) +
        2 * Projectivization.qSum (Nat.card F) (Module.finrank F V - 2))
    {R : ℙ F V} (hR : R ∈ Projectivization.affineDirectionSet F S) {v : V}
    (hsec : 2 ≤ (S ∩ Projectivization.affineLine F v R).ncard) :
    ringChar F ∣ (S ∩ Projectivization.affineLine F v R).ncard := by
  classical
  have : Finite V := Module.finite_of_finite F
  have : Finite (Projectivization.Subspace F V) :=
    Finite.of_injective (fun L : Projectivization.Subspace F V ↦ (L : Set (ℙ F V)))
      SetLike.coe_injective
  set q := Nat.card F
  set m := Module.finrank F V - 2
  set D := Projectivization.affineDirectionSet F S
  have hq : 2 ≤ q := Finite.one_lt_card
  have hL_exists : ∃ L₀ ∈ Projectivization.linePencil R,
      ¬ ((L₀ : Set (ℙ F V)) ⊆ D) ∧ 2 * ((L₀ : Set (ℙ F V)) ∩ D).ncard < q + 3 := by
    let PencilFin : Finset (Projectivization.Subspace F V) :=
      (Set.toFinite (Projectivization.linePencil R)).toFinset
    let FullFin : Finset (Projectivization.Subspace F V) :=
      PencilFin.filter fun L ↦ (L : Set (ℙ F V)) ⊆ D
    let PartFin : Finset (Projectivization.Subspace F V) := PencilFin \ FullFin
    have hFull_ge : Projectivization.qSum q m ≤ FullFin.card := by
      have h1 := qSum_le_ncard_full_lines_in_linePencil hn hS hR
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at h1
      refine h1.trans (Finset.card_le_card fun L hL ↦ ?_)
      obtain ⟨hLp, hLsub⟩ := (Set.Finite.mem_toFinset _).mp hL
      exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hLp, hLsub⟩
    have hPencil_card : PencilFin.card = Projectivization.qSum q (m + 1) := by
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), Projectivization.ncard_linePencil,
        show Module.finrank F V - 1 = m + 1 by omega]
    have hFull_sub : FullFin ⊆ PencilFin := Finset.filter_subset _ _
    have hPart_card : PartFin.card + FullFin.card = PencilFin.card :=
      Finset.card_sdiff_add_card_eq_card hFull_sub
    by_contra hall
    push Not at hall
    let puncD : Projectivization.Subspace F V → Finset (ℙ F V) := fun L ↦
      (Set.toFinite (((L : Set (ℙ F V)) ∩ D) \ {R})).toFinset
    have hpunc_disj : (PencilFin : Set (Projectivization.Subspace F V)).PairwiseDisjoint puncD :=
      fun L₁ hL₁ L₂ hL₂ hne ↦ by
      change Disjoint (puncD L₁) (puncD L₂)
      rw [Finset.disjoint_left]
      intro P hP₁ hP₂
      obtain ⟨⟨hPL₁, _⟩, hPR₁⟩ := (Set.Finite.mem_toFinset _).mp hP₁
      obtain ⟨⟨hPL₂, _⟩, hPR₂⟩ := (Set.Finite.mem_toFinset _).mp hP₂
      exact Set.disjoint_left.mp
        (Projectivization.linePencil_pairwiseDisjoint R
          ((Set.Finite.mem_toFinset _).mp hL₁) ((Set.Finite.mem_toFinset _).mp hL₂) hne)
        ⟨hPL₁, hPR₁⟩ ⟨hPL₂, hPR₂⟩
    let D_sdiff : Finset (ℙ F V) := (Set.toFinite (D \ {R})).toFinset
    have hbi_D : PencilFin.biUnion puncD = D_sdiff := by
      ext P
      simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_inter_iff,
        Set.mem_singleton_iff, SetLike.mem_coe, PencilFin, puncD, D_sdiff]
      exact ⟨fun ⟨_, _, ⟨_, hPD⟩, hPR⟩ ↦ ⟨hPD, hPR⟩, fun ⟨hPD, hPR⟩ ↦
        ⟨Projectivization.joinLine R P, Projectivization.joinLine_mem_linePencil hPR,
          ⟨Projectivization.mem_joinLine_right R P, hPD⟩, hPR⟩⟩
    have hD_card_eq : D.ncard = 1 + ∑ L ∈ PencilFin, (puncD L).card := by
      have hsdiff : (D \ {R}).ncard + 1 = D.ncard := by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hR), Set.ncard_singleton]
        have hpos : 1 ≤ D.ncard := (Set.ncard_pos (Set.toFinite D)).mpr ⟨R, hR⟩
        omega
      have hbi_card := congrArg Finset.card hbi_D
      rw [Finset.card_biUnion hpunc_disj,
        ← Set.ncard_eq_toFinset_card (D \ {R}) (Set.toFinite _)] at hbi_card
      omega
    have hFull_each : ∀ L ∈ FullFin, (puncD L).card = q := fun L hL ↦ by
      obtain ⟨hLp_mem, hLsub⟩ := Finset.mem_filter.mp hL
      have hLp := (Set.Finite.mem_toFinset _).mp hLp_mem
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _), Set.inter_eq_left.mpr hLsub,
        Set.ncard_sdiff (Set.singleton_subset_iff.mpr hLp.1),
        Set.ncard_singleton, Projectivization.ncard_subspace_eq_qSum, hLp.2,
        Projectivization.qSum_succ, Projectivization.qSum_one, pow_one]
      omega
    have hPart_each : ∀ L ∈ PartFin, q + 1 ≤ 2 * (puncD L).card := fun L hL ↦ by
      obtain ⟨hLp_mem, hnotFull⟩ := Finset.mem_sdiff.mp hL
      have hLp := (Set.Finite.mem_toFinset _).mp hLp_mem
      have hge := hall L hLp (fun hs ↦ hnotFull (Finset.mem_filter.mpr ⟨hLp_mem, hs⟩))
      have hRLD : R ∈ (L : Set (ℙ F V)) ∩ D := ⟨hLp.1, hR⟩
      have hsdiff : (((L : Set (ℙ F V)) ∩ D) \ {R}).ncard + 1 = ((L : Set (ℙ F V)) ∩ D).ncard := by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hRLD), Set.ncard_singleton]
        have hpos : 1 ≤ ((L : Set (ℙ F V)) ∩ D).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨R, hRLD⟩
        omega
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      omega
    have hsplit_sum : ∑ L ∈ PencilFin, (puncD L).card =
        ∑ L ∈ FullFin, (puncD L).card + ∑ L ∈ PartFin, (puncD L).card := by
      rw [← Finset.sdiff_union_of_subset hFull_sub, Finset.sum_union Finset.disjoint_sdiff.symm,
        add_comm]
    have hFull_sum : ∑ L ∈ FullFin, (puncD L).card = FullFin.card * q := by
      rw [Finset.sum_congr rfl hFull_each, Finset.sum_const, smul_eq_mul]
    have hPart_sum : PartFin.card * (q + 1) ≤ 2 * ∑ L ∈ PartFin, (puncD L).card := by
      rw [Finset.mul_sum]
      calc PartFin.card * (q + 1) = ∑ _L ∈ PartFin, (q + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ L ∈ PartFin, 2 * (puncD L).card := Finset.sum_le_sum hPart_each
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hFull_ge
    have hFull_le : FullFin.card ≤ PencilFin.card := Finset.card_le_card hFull_sub
    have hqSum_succ := Projectivization.qSum_succ q m
    have hqSum_horner := Projectivization.qSum_succ_eq_mul_add_one q m
    have ht_le : t ≤ q ^ m := by omega
    have hPart_eq : PartFin.card = q ^ m - t := by omega
    have h2D_ge : 2 + 2 * FullFin.card * q + PartFin.card * (q + 1) ≤ 2 * D.ncard := by linarith
    have hident : 2 + 2 * (Projectivization.qSum q m + t) * q + (q ^ m - t) * (q + 1) =
        (q + 3) * q ^ m + 2 * Projectivization.qSum q m + (q - 1) * t := by
      set u := q ^ m - t
      have hqm_u : q ^ m = u + t := (Nat.sub_add_cancel ht_le).symm
      have hhorner2 : 2 + 2 * q * Projectivization.qSum q m =
          2 * Projectivization.qSum q m + 2 * (u + t) := by linarith
      have hq1 : (q - 1) * t + t = q * t := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ q)]
      nlinarith [Nat.card_pos (α := F)]
    rw [ht, hPart_eq, hident] at h2D_ge
    omega
  obtain ⟨L₀, hL₀_pen, hL₀_not_sub, hL₀_bound⟩ := hL_exists
  obtain ⟨P₀, hP₀L₀, hP₀_notD⟩ := Set.not_subset.mp hL₀_not_sub
  induction R using Projectivization.ind with | h e₁ he₁ =>
  induction P₀ using Projectivization.ind with | h e₂ he₂ =>
  have hPR_ne : Projectivization.mk F e₂ he₂ ≠ Projectivization.mk F e₁ he₁ :=
    fun heq ↦ hP₀_notD (heq ▸ hR)
  have he₁L₀ : e₁ ∈ L₀.submodule :=
    (Projectivization.Subspace.mem_submodule_iff L₀ he₁).mpr hL₀_pen.1
  have he₂L₀ : e₂ ∈ L₀.submodule :=
    (Projectivization.Subspace.mem_submodule_iff L₀ he₂).mpr hP₀L₀
  have hex_y : ∀ x : F, ∃ y : F, v + x • e₁ + y • e₂ ∈ S := fun x ↦ by
    set C_x := S ∩ Projectivization.affineLine F (v + x • e₁) (Projectivization.mk F e₂ he₂)
    have hc1 : C_x.ncard = 1 :=
      Projectivization.ncard_inter_affineLine_eq_one_of_notMem hS hP₀_notD (v + x • e₁)
    obtain ⟨w, hwS, hwP₀⟩ := (Set.ncard_pos (Set.toFinite C_x)).mp (by omega)
    rw [Projectivization.mem_affineLine_iff, Projectivization.submodule_mk,
      Submodule.mem_span_singleton] at hwP₀
    obtain ⟨y, hy⟩ := hwP₀
    exact ⟨y, (by rw [hy, add_sub_cancel] : v + x • e₁ + y • e₂ = w) ▸ hwS⟩
  choose f hf using hex_y
  have hf_unique : ∀ x y : F, v + x • e₁ + y • e₂ ∈ S → y = f x := fun x y hmem ↦ by
    by_contra hne
    apply hP₀_notD
    rw [Projectivization.mem_affineDirectionSet_iff]
    have hdiff : (v + x • e₁ + y • e₂) - (v + x • e₁ + f x • e₂) = (y - f x) • e₂ := by
      rw [sub_smul]
      abel
    have hysub : y - f x ≠ 0 := sub_ne_zero.mpr hne
    have hvec_ne : (v + x • e₁ + y • e₂) - (v + x • e₁ + f x • e₂) ≠ 0 :=
      hdiff ▸ smul_ne_zero hysub he₂
    exact ⟨v + x • e₁ + y • e₂, hmem, v + x • e₁ + f x • e₂, hf x, hvec_ne,
      (Projectivization.mk_eq_mk_iff F _ e₂ hvec_ne he₂).mpr
        ⟨Units.mk0 (y - f x) hysub, by simpa [Units.smul_def] using hdiff.symm⟩⟩
  have hcount_eq : (S ∩ Projectivization.affineLine F v (Projectivization.mk F e₁ he₁)).ncard =
      FiniteField.lineIntersectionCount f 0 0 := by
    symm
    rw [FiniteField.lineIntersectionCount_def]
    refine Set.ncard_congr (fun x _ ↦ v + x • e₁) ?_ ?_ ?_
    · intro x hx
      have hfx0 : f x = 0 := by simpa using hx
      refine ⟨?_, ?_⟩
      · have hmem := hf x
        rwa [hfx0, zero_smul, add_zero] at hmem
      · change (v + x • e₁) - v ∈ (Projectivization.mk F e₁ he₁).submodule
        rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]
        exact ⟨x, by abel⟩
    · intro x₁ x₂ _ _ hveq
      have hsub0 : (x₁ - x₂) • e₁ = 0 := by rw [sub_smul, add_left_cancel hveq, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right he₁)
    · rintro w ⟨hwS, hwR⟩
      change w - v ∈ (Projectivization.mk F e₁ he₁).submodule at hwR
      rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hwR
      obtain ⟨x, hx⟩ := hwR
      have hw_eq : v + x • e₁ = w := by rw [hx, add_sub_cancel]
      refine ⟨x, ?_, hw_eq⟩
      simp only [Set.mem_ofPred_eq, zero_mul, sub_zero]
      refine (hf_unique x 0 ?_).symm
      rw [zero_smul, add_zero, hw_eq]
      exact hwS
  have hvec_ne_dir : ∀ d : F, e₁ + d • e₂ ≠ 0 := fun d h0 ↦ hPR_ne (by
    have he1_eq : e₁ = (-d) • e₂ := (eq_neg_of_add_eq_zero_left h0).trans (neg_smul d e₂).symm
    have hd0 : -d ≠ 0 := fun hd ↦ he₁ (by rw [he1_eq, hd, zero_smul])
    exact ((Projectivization.mk_eq_mk_iff F e₁ e₂ he₁ he₂).mpr
      ⟨Units.mk0 (-d) hd0, by simpa [Units.smul_def] using he1_eq.symm⟩).symm)
  let embedSlope : F → ℙ F V := fun d ↦ Projectivization.mk F (e₁ + d • e₂) (hvec_ne_dir d)
  have hembed_inj : Function.Injective embedSlope := fun d₁ d₂ hmk ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp hmk
    have hrel : ((c : F) - 1) • e₁ + ((c : F) * d₂ - d₁) • e₂ = 0 := by
      have hc' : (c : F) • e₁ + ((c : F) * d₂) • e₂ = e₁ + d₁ • e₂ := by
        simpa [Units.smul_def, smul_add, mul_smul] using hc
      calc ((c : F) - 1) • e₁ + ((c : F) * d₂ - d₁) • e₂
          = ((c : F) • e₁ + ((c : F) * d₂) • e₂) - (e₁ + d₁ • e₂) := by
            simp only [sub_smul, one_smul]
            abel
        _ = 0 := by rw [hc', sub_self]
    by_cases hc1 : (c : F) = 1
    · rw [hc1, sub_self, zero_smul, zero_add, one_mul] at hrel
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hrel).resolve_right he₂)).symm
    · exfalso
      apply hPR_ne
      have hc_sub : (c : F) - 1 ≠ 0 := sub_ne_zero.mpr hc1
      have he1_span : e₁ = (-(((c : F) - 1)⁻¹ * ((c : F) * d₂ - d₁))) • e₂ := by
        have h1 := congrArg (((c : F) - 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hrel)
        simpa [inv_smul_smul₀ hc_sub, mul_smul, neg_smul] using h1
      have hsc_ne : -(((c : F) - 1)⁻¹ * ((c : F) * d₂ - d₁)) ≠ 0 :=
        fun h0 ↦ he₁ (by rw [he1_span, h0, zero_smul])
      exact ((Projectivization.mk_eq_mk_iff F e₁ e₂ he₁ he₂).mpr
        ⟨Units.mk0 _ hsc_ne, by simpa [Units.smul_def] using he1_span.symm⟩).symm
  have hembed_sub : embedSlope '' FiniteField.directionSet f ⊆ (L₀ : Set (ℙ F V)) ∩ D := by
    rintro _ ⟨d, ⟨x₁, x₂, hx_ne, rfl⟩, rfl⟩
    refine ⟨(Projectivization.Subspace.mem_submodule_iff L₀ _).mp
      (L₀.submodule.add_mem he₁L₀ (L₀.submodule.smul_mem _ he₂L₀)), ?_⟩
    rw [Projectivization.mem_affineDirectionSet_iff]
    have hx_sub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx_ne
    let p₁ := v + x₁ • e₁ + f x₁ • e₂
    let p₂ := v + x₂ • e₁ + f x₂ • e₂
    have hp_eq : p₁ - p₂ = (x₁ - x₂) • (e₁ + ((f x₁ - f x₂) / (x₁ - x₂)) • e₂) := by
      calc p₁ - p₂ = (x₁ - x₂) • e₁ + (f x₁ - f x₂) • e₂ := by
            dsimp [p₁, p₂]
            simp only [sub_smul]
            abel
        _ = (x₁ - x₂) • (e₁ + ((f x₁ - f x₂) / (x₁ - x₂)) • e₂) := by
            rw [smul_add, ← mul_smul, mul_div_cancel₀ _ hx_sub]
    have hp_ne : p₁ - p₂ ≠ 0 := hp_eq ▸ smul_ne_zero hx_sub (hvec_ne_dir _)
    exact ⟨p₁, hf x₁, p₂, hf x₂, hp_ne, (Projectivization.mk_eq_mk_iff F _ _ hp_ne _).mpr
      ⟨Units.mk0 (x₁ - x₂) hx_sub, by simpa [Units.smul_def] using hp_eq.symm⟩⟩
  have hdir_bound : 2 * (FiniteField.directionSet f).ncard < q + 3 := by
    have hle : (FiniteField.directionSet f).ncard ≤ ((L₀ : Set (ℙ F V)) ∩ D).ncard := by
      rw [← Set.ncard_image_of_injective _ hembed_inj]
      exact Set.ncard_le_ncard hembed_sub (Set.toFinite _)
    omega
  obtain ⟨ef, hef, _⟩ := FiniteField.existsUnique_isMaxDirectionPrimePow f
  have hef_pos : 1 ≤ ef := by
    by_contra hef0
    have hz : ef = 0 := by omega
    subst hz
    have hlow := FiniteField.case_s_eq_one_bound hef
    omega
  have h0_dir : (0 : F) ∈ FiniteField.directionSet f :=
    FiniteField.mem_directionSet_iff_exists_two_le_lineIntersectionCount.mpr ⟨0, hcount_eq ▸ hsec⟩
  rw [hcount_eq]
  exact dvd_trans (dvd_pow_self (ringChar F) (by omega)) (hef.1 0 h0_dir 0)

/-- Closed ground producer over `ZMod 3`: parabolic cylinder `g(t, u) = t ^ 2` in `AG(3, 3)` with
zero covector. -/
@[expose]
def parabolicSliceZMod3 : AffineGraphSlice (ZMod 3) 1 where
  profile p := p.1 ^ 2
  covector _ := 0

/-- Closed ground producer over `ZMod 3`: linear hyperplane `g(t, u) = t + u 0` in `AG(3, 3)` with
unit covector. -/
@[expose]
def linearSliceZMod3 : AffineGraphSlice (ZMod 3) 1 where
  profile p := p.1 + p.2 0
  covector _ := 1

/-- Closed ground producer over `ZMod 2`: hyperbolic quadric `g(t, u) = t * u 0` in `AG(3, 2)` with
zero covector. -/
@[expose]
def bilinearSliceZMod2 : AffineGraphSlice (ZMod 2) 1 where
  profile p := p.1 * p.2 0
  covector _ := 0

private theorem ncard_slicePointSet {F : Type*} [Fintype F] (G : AffineGraphSlice F 1) :
    (slicePointSet G).ncard = Fintype.card F ^ 2 := by
  have heq : slicePointSet G = Set.range (fun p : F × (Fin 1 → F) ↦ (p, G.profile p)) := by
    ext ⟨p, w⟩
    simp only [slicePointSet, Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq]
    exact ⟨fun hw ↦ ⟨p, rfl, hw.symm⟩, fun ⟨q, hqp, hw⟩ ↦ hqp ▸ hw.symm⟩
  rw [heq, Set.ncard_range_of_injective (fun _ _ h ↦ congrArg Prod.fst h),
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
    Finset.card_fin, pow_one, sq]

/-- Concrete evaluation of `sliceHyperplaneDirSet`, `slicePointSet`, and `multivarRedeiPoly` on
`linearSliceZMod3` at `y = 1`. -/
theorem linearSliceZMod3_hyperplane_and_poly :
    sliceHyperplaneDirSet linearSliceZMod3 1 =
        Projectivization.affineDirectionSet (ZMod 3) (slicePointSet linearSliceZMod3) ∧
      multivarRedeiPoly linearSliceZMod3 1 = Polynomial.X ^ 9 := by
  refine ⟨?_, ?_⟩
  · ext P
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [Projectivization.mem_affineDirectionSet_iff]
      have hp_eq : p.1 * (1 : ZMod 3) + ∑ j : Fin 1, p.2 j * linearSliceZMod3.covector j =
          linearSliceZMod3.profile p := by simp [linearSliceZMod3]
      have hv_ne : ((p, linearSliceZMod3.profile p) : (ZMod 3 × (Fin 1 → ZMod 3)) × ZMod 3) -
          0 ≠ 0 := by rwa [sub_zero, ← hp_eq]
      refine ⟨(p, linearSliceZMod3.profile p), rfl, 0,
        by simp [slicePointSet, linearSliceZMod3], hv_ne, ?_⟩
      refine (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ hv_ne hp).mpr ⟨1, ?_⟩
      rw [one_smul, sub_zero]
      exact Prod.ext rfl hp_eq
    · rintro ⟨u, hu, v, hv, hne, rfl⟩
      change u.2 = u.1.1 + u.1.2 0 at hu
      change v.2 = v.1.1 + v.1.2 0 at hv
      have hw_eq : (u - v).2 =
          (u.1 - v.1).1 * 1 + ∑ j : Fin 1, (u.1 - v.1).2 j * linearSliceZMod3.covector j := by
        simp only [Prod.snd_sub, hu, hv, linearSliceZMod3, Fin.sum_univ_one, mul_one,
          Prod.fst_sub, Pi.sub_apply]
        ring
      have hp_ne : (u.1 - v.1, (u.1 - v.1).1 * 1 +
          ∑ j : Fin 1, (u.1 - v.1).2 j * linearSliceZMod3.covector j) ≠ 0 := by rwa [← hw_eq]
      refine ⟨u.1 - v.1, hp_ne, (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ hp_ne hne).mpr ⟨1, ?_⟩⟩
      rw [one_smul]
      exact Prod.ext rfl hw_eq
  · rw [multivarRedeiPoly]
    have hzero : ∀ p : ZMod 3 × (Fin 1 → ZMod 3),
        linearSliceZMod3.profile p - p.1 * 1 -
          ∑ j : Fin 1, p.2 j * linearSliceZMod3.covector j = 0 := fun p ↦ by
      simp only [linearSliceZMod3, Fin.sum_univ_one, mul_one]
      ring
    have hcard : (@Finset.univ (ZMod 3 × (Fin 1 → ZMod 3)) _).card = 9 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_fin,
        pow_one, ZMod.card 3]
    trans (∏ _ ∈ (@Finset.univ (ZMod 3 × (Fin 1 → ZMod 3)) _),
        (Polynomial.X : Polynomial (ZMod 3)))
    · refine Finset.prod_congr (Finset.ext fun p ↦ by simp) fun p _ ↦ ?_
      rw [hzero p, map_zero, sub_zero]
    · rw [Finset.prod_const, hcard]

/-- **Sharpness 1 (`multivarRedeiPoly_eq_of_not_subset`)**: when the non-inclusion hypothesis
`¬ (sliceHyperplaneDirSet G y ⊆ affineDirectionSet F (slicePointSet G))` is dropped (witnessed by
`linearSliceZMod3` at `y = 1`), `multivarRedeiPoly G y` fails to equal `X ^ 9 - X ^ 3`. -/
theorem sharpness_hyperplane_multivarRedeiPoly :
    sliceHyperplaneDirSet linearSliceZMod3 1 ⊆
        Projectivization.affineDirectionSet (ZMod 3) (slicePointSet linearSliceZMod3) ∧
      multivarRedeiPoly linearSliceZMod3 1 ≠
        Polynomial.X ^ (Nat.card (ZMod 3) ^ 2) - Polynomial.X ^ (Nat.card (ZMod 3) ^ 1) := by
  obtain ⟨heq_dir, heq_poly⟩ := linearSliceZMod3_hyperplane_and_poly
  refine ⟨heq_dir.subset, ?_⟩
  rw [heq_poly, Nat.card_zmod, pow_one]
  intro hcontra
  have hc3 := congrArg (fun P : Polynomial (ZMod 3) ↦ P.coeff 3) hcontra
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow] at hc3
  norm_num at hc3

/-- **Sharpness 2 (Storme-Sziklai direction bound at `2 * D.ncard = 20` on `AG(3, 3)`)**: the
parabolic cylinder `parabolicSliceZMod3` has `9 = 3 ^ 2` points and `2 * D.ncard = 20` (attaining
equality in `(3 + 3) * 3 + 2 * 1 = 20`), while admitting a secant line meeting `slicePointSet` in
`2` points (not divisible by `ringChar (ZMod 3) = 3`). -/
theorem sharpness_parabolicSliceZMod3 :
    (slicePointSet parabolicSliceZMod3).ncard = 9 ∧
      2 * (Projectivization.affineDirectionSet (ZMod 3) (slicePointSet parabolicSliceZMod3)).ncard =
        20 ∧
      ∃ R ∈ Projectivization.affineDirectionSet (ZMod 3) (slicePointSet parabolicSliceZMod3),
        (slicePointSet parabolicSliceZMod3 ∩
          Projectivization.affineLine (ZMod 3) ((0, 0), 1) R).ncard = 2 := by
  have hcard9 : (slicePointSet parabolicSliceZMod3).ncard = 9 := by
    rw [ncard_slicePointSet parabolicSliceZMod3, ZMod.card 3]
    norm_num
  have hsec_ex : ∃ R ∈ Projectivization.affineDirectionSet (ZMod 3)
        (slicePointSet parabolicSliceZMod3),
      (slicePointSet parabolicSliceZMod3 ∩
        Projectivization.affineLine (ZMod 3) ((0, 0), 1) R).ncard = 2 := by
    have hr_ne : (((1 : ZMod 3), (0 : Fin 1 → ZMod 3)), (0 : ZMod 3)) ≠ 0 :=
      fun h ↦ one_ne_zero (congrArg Prod.fst (congrArg Prod.fst h))
    let R := Projectivization.mk (ZMod 3) ((1, 0), 0) hr_ne
    let q₁ : (ZMod 3 × (Fin 1 → ZMod 3)) × ZMod 3 := ((1, 0), 1)
    let q₂ : (ZMod 3 × (Fin 1 → ZMod 3)) × ZMod 3 := ((2, 0), 1)
    have hq₁_mem : q₁ ∈ slicePointSet parabolicSliceZMod3 := by
      change (1 : ZMod 3) = 1 ^ 2
      norm_num
    have hq₂_mem : q₂ ∈ slicePointSet parabolicSliceZMod3 := by
      change (1 : ZMod 3) = 2 ^ 2
      have h3 : (3 : ZMod 3) = 0 := CharP.cast_eq_zero (ZMod 3) 3
      calc (1 : ZMod 3) = 3 + 1 := by rw [h3, zero_add]
        _ = 2 ^ 2 := by ring
    have hq_diff : q₁ - q₂ = (-1 : ZMod 3) • ((1, 0), 0) :=
      Prod.ext (Prod.ext (show (1 : ZMod 3) - 2 = -1 * 1 by ring)
        (funext fun i ↦ (Subsingleton.elim i 0).symm ▸ (by simp [q₁, q₂]))) (by simp [q₁, q₂])
    have hm1_ne : (-1 : ZMod 3) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hq_ne : q₁ - q₂ ≠ 0 := hq_diff ▸ smul_ne_zero hm1_ne hr_ne
    have hR_mem : R ∈ Projectivization.affineDirectionSet (ZMod 3)
        (slicePointSet parabolicSliceZMod3) :=
      ⟨q₁, hq₁_mem, q₂, hq₂_mem, hq_ne,
        (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ hq_ne hr_ne).mpr
          ⟨Units.mk0 (-1) hm1_ne, by
            rw [Units.smul_def, Units.val_mk0]
            exact hq_diff.symm⟩⟩
    refine ⟨R, hR_mem, ?_⟩
    have hinter_eq : slicePointSet parabolicSliceZMod3 ∩
        Projectivization.affineLine (ZMod 3) ((0, 0), 1) R = {q₁, q₂} := by
      ext w
      simp only [Set.mem_inter_iff, Projectivization.mem_affineLine_iff, R,
        Projectivization.submodule_mk, Submodule.mem_span_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hwS, c, hc⟩
        change w.2 = w.1.1 ^ 2 at hwS
        have hw1 : w.1.1 = c := by simpa using (congrArg Prod.fst (congrArg Prod.fst hc)).symm
        have hw2 : ∀ i : Fin 1, w.1.2 i = 0 := fun i ↦ by
          rw [Subsingleton.elim i 0]
          simpa using (congrFun (congrArg Prod.snd (congrArg Prod.fst hc)) 0).symm
        have hw3 : w.2 = 1 := by simpa [sub_eq_zero] using (congrArg Prod.snd hc).symm
        rw [hw3, hw1] at hwS
        have hfac : (c - 1) * (c - 2) = 0 := by
          have h3 : (3 : ZMod 3) = 0 := CharP.cast_eq_zero (ZMod 3) 3
          calc (c - 1) * (c - 2) = c ^ 2 - 3 * c + (3 - 1) := by ring
            _ = 1 - 0 * c + (0 - 1) := by rw [← hwS, h3]
            _ = 0 := by ring
        rcases mul_eq_zero.mp hfac with hc1 | hc2
        · exact Or.inl (Prod.ext (Prod.ext (hw1.trans (sub_eq_zero.mp hc1)) (funext hw2)) hw3)
        · exact Or.inr (Prod.ext (Prod.ext (hw1.trans (sub_eq_zero.mp hc2)) (funext hw2)) hw3)
      · rintro (rfl | rfl)
        · exact ⟨hq₁_mem, 1, Prod.ext (Prod.ext (by simp [q₁]) (by simp [q₁])) (by simp [q₁])⟩
        · exact ⟨hq₂_mem, 2, Prod.ext (Prod.ext (by simp [q₂]) (by simp [q₂])) (by simp [q₂])⟩
    rw [hinter_eq, Set.ncard_pair (fun h ↦ hq_ne (sub_eq_zero.mpr h))]
  refine ⟨hcard9, ?_, hsec_ex⟩
  set D := Projectivization.affineDirectionSet (ZMod 3) (slicePointSet parabolicSliceZMod3)
  have hdim3 : Module.finrank (ZMod 3) ((ZMod 3 × (Fin 1 → ZMod 3)) × ZMod 3) = 3 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
  have hnot_lt : ¬ 2 * D.ncard < 20 := fun hlt20 ↦ by
    obtain ⟨R, hR, hR2⟩ := hsec_ex
    have hdvd := ringChar_dvd_ncard_inter_coset_of_two_le
      (F := ZMod 3) (V := (ZMod 3 × (Fin 1 → ZMod 3)) × ZMod 3) (by omega)
      (by
        rw [hcard9, Nat.card_zmod, hdim3]
        norm_num)
      (by
        rw [Nat.card_zmod, hdim3, Projectivization.qSum_one]
        omega)
      hR (v := ((0, 0), 1)) (by omega)
    rw [hR2, ZMod.ringChar_zmod_n 3] at hdvd
    omega
  have hax_ne : (((0 : ZMod 3), fun _ : Fin 1 ↦ (1 : ZMod 3)), (0 : ZMod 3)) ≠ 0 :=
    fun h ↦ one_ne_zero (congrFun (congrArg Prod.snd (congrArg Prod.fst h)) 0)
  let P_ax := Projectivization.mk (ZMod 3) ((0, fun _ : Fin 1 ↦ (1 : ZMod 3)), (0 : ZMod 3)) hax_ne
  let φ : ZMod 3 × ZMod 3 → ℙ (ZMod 3) ((ZMod 3 × (Fin 1 → ZMod 3)) × ZMod 3) := fun ab ↦
    Projectivization.mk (ZMod 3) ((1, fun _ ↦ ab.1), ab.2)
      (fun h ↦ one_ne_zero (congrArg Prod.fst (congrArg Prod.fst h)))
  have hD_sub : D ⊆ insert P_ax (Set.range φ) := by
    rintro P ⟨u, hu, w, hw, hne, rfl⟩
    change u.2 = u.1.1 ^ 2 at hu
    change w.2 = w.1.1 ^ 2 at hw
    by_cases ht : u.1.1 = w.1.1
    · left
      have hsub_t : (u - w).1.1 = 0 := sub_eq_zero.mpr ht
      have hsub_w : (u - w).2 = 0 := by
        change u.2 - w.2 = 0
        rw [hu, hw, ht, sub_self]
      have hsub_u : (u - w).1.2 0 ≠ 0 := fun hu0 ↦ hne
        (Prod.ext (Prod.ext hsub_t (funext fun i ↦ (Subsingleton.elim i 0).symm ▸ hu0)) hsub_w)
      refine (Projectivization.mk_eq_mk_iff (ZMod 3) (u - w) _ hne hax_ne).mpr
        ⟨Units.mk0 ((u - w).1.2 0) hsub_u, ?_⟩
      rw [Units.smul_def, Units.val_mk0]
      refine Prod.ext (Prod.ext (by simpa using hsub_t.symm) (funext fun i ↦ ?_))
        (by simpa using hsub_w.symm)
      rw [Subsingleton.elim i 0]
      simp
    · right
      have ht0 : u.1.1 - w.1.1 ≠ 0 := sub_ne_zero.mpr ht
      refine ⟨((u.1.1 - w.1.1)⁻¹ * (u.1.2 0 - w.1.2 0), u.1.1 + w.1.1), ?_⟩
      symm
      refine (Projectivization.mk_eq_mk_iff (ZMod 3) (u - w) _ hne _).mpr
        ⟨Units.mk0 (u.1.1 - w.1.1) ht0, ?_⟩
      rw [Units.smul_def, Units.val_mk0]
      refine Prod.ext (Prod.ext (by simp) (funext fun i ↦ ?_)) ?_
      · rw [Subsingleton.elim i 0]
        simp only [Prod.smul_fst, Prod.fst_sub]
        exact mul_inv_cancel_left₀ ht0 _
      · simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_sub, hu, hw]
        ring
  have : Finite (ℙ (ZMod 3) ((ZMod 3 × (Fin 1 → ZMod 3)) × ZMod 3)) :=
    Finite.of_surjective
      (fun u : {v : (ZMod 3 × (Fin 1 → ZMod 3)) × ZMod 3 // v ≠ 0} ↦
        Projectivization.mk (ZMod 3) u.val u.property)
      fun P ↦ ⟨⟨P.rep, P.rep_ne_zero⟩, P.mk_rep⟩
  have hD_le : D.ncard ≤ 10 := by
    have h1 := (Set.ncard_le_ncard hD_sub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
    have h2 : (Set.range φ).ncard ≤ 9 := by
      have hr := Set.ncard_image_le (Set.toFinite (Set.univ : Set (ZMod 3 × ZMod 3))) (f := φ)
      rw [Set.image_univ, Set.ncard_univ, Nat.card_prod, Nat.card_zmod] at hr
      omega
    omega
  omega

/-- **Sharpness 3 (Characteristic-`2` hyperbolic quadric `bilinearSliceZMod2` in `AG(3, 2)`)**:
`slicePointSet bilinearSliceZMod2` has size `4 = 2 ^ 2` and root multiplicity `3` at `0` in
`multivarRedeiPoly bilinearSliceZMod2 0`, and is not an affine subspace over `ZMod 2`. -/
theorem sharpness_bilinearSliceZMod2 :
    (slicePointSet bilinearSliceZMod2).ncard = 4 ∧
      (multivarRedeiPoly bilinearSliceZMod2 0).rootMultiplicity 0 = 3 ∧
      ¬ ∃ A : AffineSubspace (ZMod 2) ((ZMod 2 × (Fin 1 → ZMod 2)) × ZMod 2),
          (A : Set ((ZMod 2 × (Fin 1 → ZMod 2)) × ZMod 2)) = slicePointSet bilinearSliceZMod2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ncard_slicePointSet bilinearSliceZMod2, ZMod.card 2]
    norm_num
  · rw [rootMultiplicity_multivarRedeiPoly]
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    let z0 : ZMod 2 × (Fin 1 → ZMod 2) := (0, fun _ ↦ 0)
    let z1 : ZMod 2 × (Fin 1 → ZMod 2) := (1, fun _ ↦ 0)
    let z2 : ZMod 2 × (Fin 1 → ZMod 2) := (0, fun _ ↦ 1)
    have hset : {p : ZMod 2 × (Fin 1 → ZMod 2) |
        bilinearSliceZMod2.profile p - p.1 * 0 -
          ∑ j : Fin 1, p.2 j * bilinearSliceZMod2.covector j = 0} = {z0, z1, z2} := by
      ext ⟨t, u⟩
      simp only [Set.mem_ofPred_eq, bilinearSliceZMod2, mul_zero, sub_zero, Fin.sum_univ_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hmul
        rcases mul_eq_zero.mp hmul with rfl | hu0
        · rcases hz2 (u 0) with hu_z | hu_o
          · exact Or.inl (Prod.ext rfl (funext fun i ↦ (Subsingleton.elim i 0).symm ▸ hu_z))
          · exact Or.inr (Or.inr
              (Prod.ext rfl (funext fun i ↦ (Subsingleton.elim i 0).symm ▸ hu_o)))
        · rcases hz2 t with ht_z | ht_o
          · exact Or.inl (Prod.ext ht_z (funext fun i ↦ (Subsingleton.elim i 0).symm ▸ hu0))
          · exact Or.inr (Or.inl
              (Prod.ext ht_o (funext fun i ↦ (Subsingleton.elim i 0).symm ▸ hu0)))
      · rintro (h | h | h)
        · rw [show t = 0 from congrArg Prod.fst h, zero_mul]
        · rw [show u 0 = 0 from congrFun (congrArg Prod.snd h) 0, mul_zero]
        · rw [show t = 0 from congrArg Prod.fst h, zero_mul]
    have hz01 : z0 ≠ z1 := fun h ↦ zero_ne_one (congrArg Prod.fst h)
    have hz02 : z0 ≠ z2 := fun h ↦ zero_ne_one (congrFun (congrArg Prod.snd h) 0)
    have hz12 : z1 ≠ z2 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
    have hnot0 : z0 ∉ ({z1, z2} : Set (ZMod 2 × (Fin 1 → ZMod 2))) := by simp [hz01, hz02]
    rw [hset, Set.ncard_insert_of_notMem hnot0 (Set.toFinite _), Set.ncard_pair hz12]
  · rintro ⟨A, hAS⟩
    let p0 : (ZMod 2 × (Fin 1 → ZMod 2)) × ZMod 2 := ((0, fun _ ↦ 0), 0)
    let p1 : (ZMod 2 × (Fin 1 → ZMod 2)) × ZMod 2 := ((1, fun _ ↦ 0), 0)
    let p2 : (ZMod 2 × (Fin 1 → ZMod 2)) × ZMod 2 := ((0, fun _ ↦ 1), 0)
    have hmemA : ∀ q, q ∈ slicePointSet bilinearSliceZMod2 → q ∈ A := fun q hq ↦ by
      rw [← SetLike.mem_coe, hAS]
      exact hq
    have hp0 : p0 ∈ A := hmemA p0 (by simp [p0, bilinearSliceZMod2])
    have hp1 : p1 ∈ A := hmemA p1 (by simp [p1, bilinearSliceZMod2])
    have hp2 : p2 ∈ A := hmemA p2 (by simp [p2, bilinearSliceZMod2])
    have hsumS : ((p1 -ᵥ p0) + (p2 -ᵥ p0)) +ᵥ p0 ∈ slicePointSet bilinearSliceZMod2 :=
      hAS ▸ AffineSubspace.vadd_mem_of_mem_direction
        (A.direction.add_mem (AffineSubspace.vsub_mem_direction hp1 hp0)
          (AffineSubspace.vsub_mem_direction hp2 hp0)) hp0
    change (((p1 - p0) + (p2 - p0)) + p0).2 =
      bilinearSliceZMod2.profile (((p1 - p0) + (p2 - p0)) + p0).1 at hsumS
    simp [bilinearSliceZMod2, p0, p1, p2] at hsumS

/-- **Sharpness 4 (`Projectivization.ncard_inter_affineLine_eq_one_of_notMem`)**: when the
cardinality hypothesis `S.ncard = Nat.card F ^ (Module.finrank F V - 1)` is dropped
(`S = {(0, 0)}` of size `1 < 3` in `ZMod 3 × ZMod 3`), a non-determined direction can have empty
affine-line intersection (`ncard = 0`). -/
theorem sharpness_card_hypothesis_nonMem_coset :
    ∃ (S : Set (ZMod 3 × ZMod 3)) (P : ℙ (ZMod 3) (ZMod 3 × ZMod 3)) (v : ZMod 3 × ZMod 3),
      S.ncard < Nat.card (ZMod 3) ^ (Module.finrank (ZMod 3) (ZMod 3 × ZMod 3) - 1) ∧
      P ∉ Projectivization.affineDirectionSet (ZMod 3) S ∧
      (S ∩ Projectivization.affineLine (ZMod 3) v P).ncard = 0 := by
  have he_ne : ((0 : ZMod 3), (1 : ZMod 3)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.snd h)
  refine ⟨{(0, 0)}, Projectivization.mk (ZMod 3) (0, 1) he_ne, (1, 0), ?_, ?_, ?_⟩
  · have hdim : Module.finrank (ZMod 3) (ZMod 3 × ZMod 3) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    rw [Set.ncard_singleton, Nat.card_zmod, hdim]
    norm_num
  · rintro ⟨u, hu, w, hw, hne, _⟩
    rw [Set.mem_singleton_iff] at hu hw
    rw [hu, hw, sub_self] at hne
    exact hne rfl
  · have hemp : ({((0 : ZMod 3), (0 : ZMod 3))} ∩
        Projectivization.affineLine (ZMod 3) (1, 0) (Projectivization.mk (ZMod 3) (0, 1) he_ne)) =
        ∅ := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Projectivization.mem_affineLine_iff,
        Projectivization.submodule_mk, Submodule.mem_span_singleton, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl ⟨c, hc⟩
      have h1 := congrArg Prod.fst hc
      simp at h1
    rw [hemp, Set.ncard_empty]

end LinearAlgebra.LinearSet.AffineSpaceGlue
