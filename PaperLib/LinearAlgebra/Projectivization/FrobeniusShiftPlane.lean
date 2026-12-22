module

public import PaperLib.LinearAlgebra.LinearSet.Evasive

import PaperLib.LinearAlgebra.LinearSet.Scattered
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Explicit Frobenius-Shift Scattered Planes for Odd Extension Degree

For a finite field extension $E / F$ of degree $m = [E : F]$ with $q = |F|$, this module defines
the explicit $(m + 2)$-dimensional $F$-subspace
$$U = \{ (x, x^q + a, x^{q^2} + b) : x \in E, \; a, b \in F \} \le E^3$$
and proves that when $q \in \{2, 3\}$, $m$ is odd, and $3 \nmid m$, the subspace $U$ is
$1$-scattered in $\mathbb{P}_E(E^3)$. Together with the cubic-subfield counting construction for
$m \equiv 1 \pmod 3$, this gives an explicit family of $(m + 2)$-dimensional $1$-scattered
subspaces in $E^3$ whenever $q \in \{2, 3\}$ and $m$ is odd with $3 \nmid m$.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Projectivization.frobShiftSubmodule`: the $(m + 2)$-dimensional $F$-subspace
  $\{ (x, x^q + a, x^{q^2} + b) : x \in E, \; a, b \in F \} \le E^3$.

## Main results

* `PaperLib.Projectivization.mem_frobShiftSubmodule_iff`: membership characterization in
  `frobShiftSubmodule`.
* `PaperLib.Projectivization.finrank_frobShiftSubmodule`: dimension formula
  `Module.finrank F (frobShiftSubmodule F E) = Module.finrank F E + 2`.
* `PaperLib.Projectivization.isHScattered_one_frobShiftSubmodule_of_card_two`: $1$-scatteredness
  of `frobShiftSubmodule F E` when $|F| = 2$, $m$ is odd, and $3 \nmid m$.
* `PaperLib.Projectivization.isHScattered_one_frobShiftSubmodule_of_card_three`: $1$-scatteredness
  of `frobShiftSubmodule F E` when $|F| = 3$, $m$ is odd, and $3 \nmid m$.

## References

* A. Blokhuis, M. Lavrauw, *Scattered spaces with respect to a spread in $\mathrm{PG}(n, q)$*,
  Geom. Dedicata **81** (2000), 15–31, doi:10.1023/A:1005283806897.
* S. Lia, G. Longobardi, G. Marino, R. Trombetti, *Short rank-metric codes and scattered
  subspaces*, SIAM J. Discrete Math. **38** (2024), no. 4, 2578–2598, doi:10.1137/23M1574749.
* Yang Xu, Haibin Kan, Guangyue Han, *$r$-Minimal Codes with Respect to Rank Metric*,
  arXiv:2408.15592 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Projectivization

open scoped LinearAlgebra.Projectivization

/-! ### 1. Frobenius Helpers and Subspace Definition -/

private lemma pow_natCard_add {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (x y : E) :
    (x + y) ^ Nat.card F = x ^ Nat.card F + y ^ Nat.card F := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  simpa only [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
    map_add (FiniteField.frobeniusAlgHom F E) x y

private lemma pow_natCard_sub {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (x y : E) :
    (x - y) ^ Nat.card F = x ^ Nat.card F - y ^ Nat.card F := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  simpa only [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
    map_sub (FiniteField.frobeniusAlgHom F E) x y

private lemma pow_natCard_algebraMap {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (c : F) :
    (algebraMap F E c) ^ Nat.card F = algebraMap F E c := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  have hc : c ^ Nat.card F = c := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card c
  rw [← map_pow, hc]

private lemma pow_natCard_sq_add {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (x y : E) :
    (x + y) ^ (Nat.card F ^ 2) = x ^ (Nat.card F ^ 2) + y ^ (Nat.card F ^ 2) := by
  rw [sq, pow_mul, pow_mul, pow_mul, pow_natCard_add, pow_natCard_add]

private lemma pow_natCard_sq_sub {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (x y : E) :
    (x - y) ^ (Nat.card F ^ 2) = x ^ (Nat.card F ^ 2) - y ^ (Nat.card F ^ 2) := by
  rw [sq, pow_mul, pow_mul, pow_mul, pow_natCard_sub, pow_natCard_sub]

private lemma pow_natCard_sq_algebraMap {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (c : F) :
    (algebraMap F E c) ^ (Nat.card F ^ 2) = algebraMap F E c := by
  rw [sq, pow_mul, pow_natCard_algebraMap, pow_natCard_algebraMap]

private lemma pow_natCard_pow_finrank {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (x : E) :
    x ^ (Nat.card F ^ Module.finrank F E) = x := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype E := Fintype.ofFinite E
  rw [← Module.natCard_eq_pow_finrank (K := F) (V := E), Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

private lemma mem_range_algebraMap_iff_pow_natCard {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (x : E) :
    x ∈ Set.range (algebraMap F E) ↔ x ^ Nat.card F = x := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have h1 : x ∈ (⊥ : IntermediateField F E) ↔ x ^ Nat.card F = x := by
    rw [← IntermediateField.frobeniusPow_one (K := F) (L := E),
      IntermediateField.mem_frobeniusPow, pow_one]
  simpa [IntermediateField.mem_bot] using h1

private lemma mem_range_algebraMap_of_pow_coprime {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {k : ℕ} (hk : Nat.Coprime k (Module.finrank F E)) {x : E}
    (hx : x ^ (Nat.card F ^ k) = x) :
    x ∈ Set.range (algebraMap F E) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hmem : x ∈ IntermediateField.frobeniusPow F E k :=
    (IntermediateField.mem_frobeniusPow (K := F) (L := E)).mpr hx
  rw [IntermediateField.frobeniusPow_eq_gcd, hk.gcd_eq_one, IntermediateField.frobeniusPow_one]
    at hmem
  simpa [IntermediateField.mem_bot] using hmem

private noncomputable def frobShiftMap (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Finite E] :
    E × F × F →ₗ[F] (Fin 3 → E) where
  toFun p :=
    ![p.1, p.1 ^ Nat.card F + algebraMap F E p.2.1,
      p.1 ^ (Nat.card F ^ 2) + algebraMap F E p.2.2]
  map_add' p₁ p₂ := by
    ext i
    fin_cases i
    · rfl
    · change (p₁.1 + p₂.1) ^ Nat.card F + algebraMap F E (p₁.2.1 + p₂.2.1) =
        (p₁.1 ^ Nat.card F + algebraMap F E p₁.2.1) + (p₂.1 ^ Nat.card F + algebraMap F E p₂.2.1)
      rw [pow_natCard_add, map_add]
      ring
    · change (p₁.1 + p₂.1) ^ (Nat.card F ^ 2) + algebraMap F E (p₁.2.2 + p₂.2.2) =
        (p₁.1 ^ (Nat.card F ^ 2) + algebraMap F E p₁.2.2) +
          (p₂.1 ^ (Nat.card F ^ 2) + algebraMap F E p₂.2.2)
      rw [pow_natCard_sq_add, map_add]
      ring
  map_smul' c p := by
    ext i
    fin_cases i
    · rfl
    · change (c • p.1) ^ Nat.card F + algebraMap F E (c • p.2.1) =
        c • (p.1 ^ Nat.card F + algebraMap F E p.2.1)
      rw [Algebra.smul_def, smul_eq_mul, Algebra.smul_def, mul_pow, pow_natCard_algebraMap,
        map_mul]
      ring
    · change (c • p.1) ^ (Nat.card F ^ 2) + algebraMap F E (c • p.2.2) =
        c • (p.1 ^ (Nat.card F ^ 2) + algebraMap F E p.2.2)
      rw [Algebra.smul_def, smul_eq_mul, Algebra.smul_def, mul_pow, pow_natCard_sq_algebraMap,
        map_mul]
      ring

private lemma frobShiftMap_injective (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Finite E] :
    Function.Injective (frobShiftMap F E) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hq0 : Nat.card F ≠ 0 := Finite.card_pos.ne'
  have hq20 : Nat.card F ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, a, b⟩ h
  have h0 : x = 0 := congr_fun h 0
  have h1 : x ^ Nat.card F + algebraMap F E a = 0 := congr_fun h 1
  have h2 : x ^ (Nat.card F ^ 2) + algebraMap F E b = 0 := congr_fun h 2
  rw [h0, zero_pow hq0, zero_add, map_eq_zero_iff _ (algebraMap F E).injective] at h1
  rw [h0, zero_pow hq20, zero_add, map_eq_zero_iff _ (algebraMap F E).injective] at h2
  simp [h0, h1, h2]

/-- The explicit $([E : F] + 2)$-dimensional $F$-subspace
$\{(x, x^q + a, x^{q^2} + b) : x \in E, \; a, b \in F\} \le E^3$, where $q = |F|$. -/
noncomputable def frobShiftSubmodule (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E] :
    Submodule F (Fin 3 → E) :=
  LinearMap.range (frobShiftMap F E)

/-- Membership characterization for `PaperLib.Projectivization.frobShiftSubmodule`. -/
theorem mem_frobShiftSubmodule_iff {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {v : Fin 3 → E} :
    v ∈ frobShiftSubmodule F E ↔
      ∃ (x : E) (a b : F),
        v = ![x, x ^ Nat.card F + algebraMap F E a,
          x ^ (Nat.card F ^ 2) + algebraMap F E b] := by
  constructor
  · rintro ⟨⟨x, a, b⟩, rfl⟩
    exact ⟨x, a, b, rfl⟩
  · rintro ⟨x, a, b, rfl⟩
    exact ⟨(x, a, b), rfl⟩

/-- The $F$-dimension of `frobShiftSubmodule F E` is `[E : F] + 2`. -/
theorem finrank_frobShiftSubmodule (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E] :
    Module.finrank F (frobShiftSubmodule F E) = Module.finrank F E + 2 := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : Module.Finite F E := Module.Finite.of_finite
  rw [frobShiftSubmodule, LinearMap.finrank_range_of_inj (frobShiftMap_injective F E),
    Module.finrank_prod, Module.finrank_prod, Module.finrank_self]

/-! ### 2. Characteristic and Scatteredness Reduction Helpers -/

private lemma charP_of_natCard_eq_two {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (hq : Nat.card F = 2) :
    CharP E 2 := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  have h2F : (2 : F) = 0 := by
    have hcard : Fintype.card F = 2 := by rw [← Nat.card_eq_fintype_card, hq]
    have hns : Fintype.card F • (1 : F) = 0 := by
      obtain ⟨k, hk⟩ := addOrderOf_dvd_card (x := (1 : F))
      have := addOrderOf_nsmul_eq_zero (1 : F)
      rw [hk, mul_comm, mul_smul, this, smul_zero]
    simpa [hcard] using hns
  have h2E : (2 : E) = 0 := by
    rw [← map_ofNat (algebraMap F E) 2, h2F, map_zero]
  exact (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2E

private lemma charP_of_natCard_eq_three {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (hq : Nat.card F = 3) :
    CharP E 3 := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  have h3F : (3 : F) = 0 := by
    have hcard : Fintype.card F = 3 := by rw [← Nat.card_eq_fintype_card, hq]
    have hns : Fintype.card F • (1 : F) = 0 := by
      obtain ⟨k, hk⟩ := addOrderOf_dvd_card (x := (1 : F))
      have := addOrderOf_nsmul_eq_zero (1 : F)
      rw [hk, mul_comm, mul_smul, this, smul_zero]
    simpa [hcard] using hns
  have h3E : (3 : E) = 0 := by
    rw [← map_ofNat (algebraMap F E) 3, h3F, map_zero]
  exact (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr h3E

private lemma unit_eq_one_of_natCard_eq_two {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F = 2) {c : F} (hc : c ≠ 0) :
    c = 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card Fˣ = 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hq]
  have hsub : Subsingleton Fˣ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact congr_arg Units.val (Subsingleton.elim (Units.mk0 c hc) 1)

private lemma unit_eq_one_or_neg_one_of_natCard_eq_three {F : Type*} [Field F] [Finite F]
    (hq : Nat.card F = 3) {c : F} (hc : c ≠ 0) :
    c = 1 ∨ c = -1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card Fˣ = 2 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hq]
  have hpow : (Units.mk0 c hc) ^ 2 = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  have hc2 : c ^ 2 = 1 := congr_arg Units.val hpow
  have hfac : (c - 1) * (c + 1) = 0 := by linear_combination hc2
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

private lemma linear_not_zero_of_notMem_range {F E : Type*} [Field F] [Field E] [Algebra F E]
    {y : E} (hy : y ∉ Set.range (algebraMap F E)) {c c' : F} (hcc : ¬ (c = 0 ∧ c' = 0)) :
    algebraMap F E c * y - algebraMap F E c' ≠ 0 := by
  intro h0
  by_cases hc : c = 0
  · rw [hc, map_zero, zero_mul, zero_sub, neg_eq_zero,
      map_eq_zero_iff _ (algebraMap F E).injective] at h0
    exact hcc ⟨hc, h0⟩
  · apply hy
    refine ⟨c' / c, ?_⟩
    rw [map_div₀]
    symm
    apply eq_div_of_mul_eq ((map_ne_zero _).mpr hc)
    linear_combination h0

private lemma pow_natCard_notMem_range {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {y : E} (hy : y ∉ Set.range (algebraMap F E)) :
    y ^ Nat.card F ∉ Set.range (algebraMap F E) := by
  rintro ⟨c, hc⟩
  apply hy
  refine ⟨c, ?_⟩
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hfeq : FiniteField.frobeniusAlgHom F E (algebraMap F E c) =
      FiniteField.frobeniusAlgHom F E y := by
    simp only [FiniteField.coe_frobeniusAlgHom, ← hcard]
    rw [← hc, pow_natCard_algebraMap]
  exact (FiniteField.frobeniusAlgHom F E).injective hfeq

private lemma span_frobShiftSubmodule_eq_top (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Finite E] :
    Submodule.span E (frobShiftSubmodule F E : Set (Fin 3 → E)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have h0 : (![(1 : E), 0, 0]) ∈ frobShiftSubmodule F E := by
    rw [mem_frobShiftSubmodule_iff]
    refine ⟨1, -1, -1, ?_⟩
    ext i
    fin_cases i <;> simp
  have h1 : (![(0 : E), 1, 0]) ∈ frobShiftSubmodule F E := by
    let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
    have hq0 : Nat.card F ≠ 0 := Finite.card_pos.ne'
    have hq20 : Nat.card F ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    rw [mem_frobShiftSubmodule_iff]
    refine ⟨0, 1, 0, ?_⟩
    ext i
    fin_cases i <;> simp [zero_pow hq0, zero_pow hq20]
  have h2 : (![(0 : E), 0, 1]) ∈ frobShiftSubmodule F E := by
    let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
    have hq0 : Nat.card F ≠ 0 := Finite.card_pos.ne'
    have hq20 : Nat.card F ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    rw [mem_frobShiftSubmodule_iff]
    refine ⟨0, 0, 1, ?_⟩
    ext i
    fin_cases i <;> simp [zero_pow hq0, zero_pow hq20]
  have hv : v = v 0 • ![(1 : E), 0, 0] + v 1 • ![(0 : E), 1, 0] + v 2 • ![(0 : E), 0, 1] := by
    ext i
    fin_cases i <;> simp
  rw [hv]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h0))
      (Submodule.smul_mem _ _ (Submodule.subset_span h1)))
    (Submodule.smul_mem _ _ (Submodule.subset_span h2))

/-! ### 3. Core Algebraic Elimination for $q \in \{2, 3\}$ -/

private structure FrobCollision (F E : Type*) [Field F] [Field E] [Algebra F E] where
  lam : E
  lam_not_mem : lam ∉ Set.range (algebraMap F E)
  a : F
  a' : F
  b : F
  b' : F
  ha_ne : ¬ (a = 0 ∧ a' = 0)
  hb_ne : ¬ (b = 0 ∧ b' = 0)
  key_id :
    (lam ^ (Nat.card F ^ 2) - lam) * (lam ^ Nat.card F * algebraMap F E a - algebraMap F E a') =
      (lam ^ (Nat.card F ^ 2) - lam ^ Nat.card F) * (lam * algebraMap F E b - algebraMap F E b')

private lemma exists_frobCollision_of_not_isScatteredLinearSet {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (hodd : Odd (Module.finrank F E))
    (hnot : ¬ _root_.Projectivization.IsScatteredLinearSet E (frobShiftSubmodule F E)) :
    Nonempty (FrobCollision F E) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have hq0 : Nat.card F ≠ 0 := Finite.card_pos.ne'
  have hq20 : Nat.card F ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  rw [_root_.Projectivization.isScatteredLinearSet_iff] at hnot
  push Not at hnot
  obtain ⟨P, hP⟩ := hnot
  let K : Submodule F (Fin 3 → E) := (P.submodule.restrictScalars F) ⊓ frobShiftSubmodule F E
  have hK_gt : 1 < Module.finrank F K := by
    simpa [_root_.Projectivization.linearSetWeight_def, K] using hP
  have hK_nt : Nontrivial K := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have := Module.finrank_zero_of_subsingleton (R := F) (M := K)
    omega
  obtain ⟨uK, huK0⟩ := exists_ne (0 : K)
  have hspan_ne : Submodule.span F ({uK} : Set K) ≠ ⊤ := by
    intro htop
    have hle : Module.finrank F K ≤ 1 := by
      have h1 := finrank_span_singleton (K := F) huK0
      rw [htop, finrank_top] at h1
      exact h1.le
    omega
  have hdiff : ∃ u'K : K, u'K ∉ Submodule.span F ({uK} : Set K) := by
    by_contra hno
    push Not at hno
    apply hspan_ne
    rw [eq_top_iff]
    intro z _
    exact hno z
  obtain ⟨u'K, hu'K⟩ := hdiff
  let u : Fin 3 → E := uK.val
  let u' : Fin 3 → E := u'K.val
  have hu0 : u ≠ 0 := fun h0 ↦ huK0 (Subtype.ext h0)
  have huP : u ∈ P.submodule := uK.property.1
  have huU : u ∈ frobShiftSubmodule F E := uK.property.2
  have hu'P : u' ∈ P.submodule := u'K.property.1
  have hu'U : u' ∈ frobShiftSubmodule F E := u'K.property.2
  rw [← Projectivization.mk_rep P, Projectivization.submodule_mk] at huP hu'P
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp huP
  obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp hu'P
  have hα0 : α ≠ 0 := by
    intro h0
    apply hu0
    rw [← hα, h0, zero_smul]
  obtain ⟨lam, hlam_def⟩ : ∃ lam : E, lam = β / α := ⟨β / α, rfl⟩
  have hlam_eq : u' = lam • u := by
    rw [hlam_def, ← hβ, ← hα, smul_smul, div_mul_cancel₀ β hα0]
  have hlam_not : lam ∉ Set.range (algebraMap F E) := by
    rintro ⟨c, hc⟩
    apply hu'K
    rw [Submodule.mem_span_singleton]
    refine ⟨c, Subtype.ext ?_⟩
    change c • u = u'
    rw [hlam_eq, ← hc, algebraMap_smul]
  obtain ⟨x, a, b, hu_form⟩ := mem_frobShiftSubmodule_iff.mp huU
  obtain ⟨x', a', b', hu'_form⟩ := mem_frobShiftSubmodule_iff.mp hu'U
  have heq0 : x' = lam * x := by
    have := congr_fun hlam_eq 0
    simpa [u, u', hu_form, hu'_form] using this
  have heq1 : (lam ^ Nat.card F - lam) * x ^ Nat.card F =
      lam * algebraMap F E a - algebraMap F E a' := by
    have := congr_fun hlam_eq 1
    simp only [u, u', hu_form, hu'_form, Pi.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul] at this
    rw [heq0, mul_pow] at this
    linear_combination this
  have heq2 : (lam ^ (Nat.card F ^ 2) - lam) * x ^ (Nat.card F ^ 2) =
      lam * algebraMap F E b - algebraMap F E b' := by
    have := congr_fun hlam_eq 2
    simp only [u, u', hu_form, hu'_form, Pi.smul_apply, Matrix.cons_val, smul_eq_mul] at this
    rw [heq0, mul_pow] at this
    linear_combination this
  have hlam_q_ne : lam ^ Nat.card F - lam ≠ 0 := by
    intro h0
    apply hlam_not
    exact (mem_range_algebraMap_iff_pow_natCard lam).mpr (sub_eq_zero.mp h0)
  have hlam_q2_ne : lam ^ (Nat.card F ^ 2) - lam ≠ 0 := by
    intro h0
    apply hlam_not
    have hcop : Nat.Coprime 2 (Module.finrank F E) := hodd.coprime_two_left
    exact mem_range_algebraMap_of_pow_coprime hcop (sub_eq_zero.mp h0)
  have ha_ne : ¬ (a = 0 ∧ a' = 0) := by
    rintro ⟨rfl, rfl⟩
    rw [map_zero, mul_zero, sub_zero, mul_eq_zero] at heq1
    rcases heq1 with h0 | hxq
    · exact hlam_q_ne h0
    · have hx0 : x = 0 := eq_zero_of_pow_eq_zero hxq
      rw [hx0, zero_pow hq20, mul_zero] at heq2
      have hb0 : lam * algebraMap F E b - algebraMap F E b' = 0 := heq2.symm
      by_cases hb : b = 0
      · rw [hb, map_zero, mul_zero, zero_sub, neg_eq_zero,
          map_eq_zero_iff _ (algebraMap F E).injective] at hb0
        apply hu0
        rw [hu_form, hx0, hb]
        ext i
        fin_cases i <;> simp [zero_pow hq0, zero_pow hq20]
      · apply hlam_not
        refine ⟨b' / b, ?_⟩
        rw [map_div₀]
        symm
        apply eq_div_of_mul_eq ((map_ne_zero _).mpr hb)
        linear_combination hb0
  have hb_ne : ¬ (b = 0 ∧ b' = 0) := by
    rintro ⟨rfl, rfl⟩
    rw [map_zero, mul_zero, sub_zero, mul_eq_zero] at heq2
    rcases heq2 with h0 | hxq2
    · exact hlam_q2_ne h0
    · have hx0 : x = 0 := eq_zero_of_pow_eq_zero hxq2
      rw [hx0, zero_pow hq0, mul_zero] at heq1
      have ha0 : lam * algebraMap F E a - algebraMap F E a' = 0 := heq1.symm
      by_cases ha : a = 0
      · rw [ha, map_zero, mul_zero, zero_sub, neg_eq_zero,
          map_eq_zero_iff _ (algebraMap F E).injective] at ha0
        apply hu0
        rw [hu_form, hx0, ha]
        ext i
        fin_cases i <;> simp [zero_pow hq0, zero_pow hq20]
      · apply hlam_not
        refine ⟨a' / a, ?_⟩
        rw [map_div₀]
        symm
        apply eq_div_of_mul_eq ((map_ne_zero _).mpr ha)
        linear_combination ha0
  have heq1_q : (lam ^ (Nat.card F ^ 2) - lam ^ Nat.card F) * x ^ (Nat.card F ^ 2) =
      lam ^ Nat.card F * algebraMap F E a - algebraMap F E a' := by
    have hpow := congr_arg (· ^ Nat.card F) heq1
    rw [mul_pow, pow_natCard_sub, ← pow_mul, ← pow_mul, ← sq] at hpow
    rw [pow_natCard_sub, mul_pow, pow_natCard_algebraMap, pow_natCard_algebraMap] at hpow
    exact hpow
  have hkey :
      (lam ^ (Nat.card F ^ 2) - lam) * (lam ^ Nat.card F * algebraMap F E a - algebraMap F E a') =
        (lam ^ (Nat.card F ^ 2) - lam ^ Nat.card F) *
          (lam * algebraMap F E b - algebraMap F E b') := by
    rw [← heq1_q, ← heq2]
    ring
  exact ⟨⟨lam, hlam_not, a, a', b, b', ha_ne, hb_ne, hkey⟩⟩

private lemma frobCollision_case_det_eq_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (col : FrobCollision F E)
    (hdet : col.a * col.b' = col.a' * col.b) :
    ∃ (c : F) (ξ : E),
      c ≠ 0 ∧ ξ ∉ Set.range (algebraMap F E) ∧
        algebraMap F E c * (ξ ^ (Nat.card F ^ 2) - ξ) =
          ξ ^ (Nat.card F ^ 2) - ξ ^ Nat.card F := by
  let q := Nat.card F
  have hkey := col.key_id
  by_cases hb : col.b = 0
  · have hb' : col.b' ≠ 0 := fun h0 ↦ col.hb_ne ⟨hb, h0⟩
    have ha0 : col.a = 0 := by
      have := hdet
      rw [hb, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hb'
    have ha' : col.a' ≠ 0 := fun h0 ↦ col.ha_ne ⟨ha0, h0⟩
    refine ⟨col.a' / col.b', col.lam, div_ne_zero ha' hb', col.lam_not_mem, ?_⟩
    simp only [hb, ha0, map_zero, mul_zero, zero_sub] at hkey
    have hca : col.a' = (col.a' / col.b') * col.b' := (div_mul_cancel₀ col.a' hb').symm
    rw [hca, map_mul] at hkey
    have hbb' : -algebraMap F E col.b' ≠ 0 :=
      neg_ne_zero.mpr ((map_ne_zero _).mpr hb')
    apply mul_right_cancel₀ hbb'
    linear_combination hkey
  · set c : F := col.a / col.b
    have hc_ne : c ≠ 0 := by
      intro h0
      have ha0 : col.a = 0 := (div_eq_zero_iff.mp h0).resolve_right hb
      have ha'0 : col.a' = 0 := by
        have := hdet
        rw [ha0, zero_mul] at this
        exact (mul_eq_zero.mp this.symm).resolve_right hb
      exact col.ha_ne ⟨ha0, ha'0⟩
    have ha_eq : col.a = c * col.b := (div_mul_cancel₀ col.a hb).symm
    have ha'_eq : col.a' = c * col.b' := by
      apply mul_right_cancel₀ hb
      calc
        col.a' * col.b = col.a * col.b' := hdet.symm
        _ = (c * col.b) * col.b' := by rw [ha_eq]
        _ = (c * col.b') * col.b := by ring
    set ν : E := algebraMap F E col.b * col.lam - algebraMap F E col.b'
    have hν0 : ν ≠ 0 :=
      linear_not_zero_of_notMem_range col.lam_not_mem col.hb_ne
    have hνq : ν ^ q = algebraMap F E col.b * col.lam ^ q - algebraMap F E col.b' := by
      dsimp [ν]
      rw [pow_natCard_sub, mul_pow, pow_natCard_algebraMap, pow_natCard_algebraMap]
    have hνq2 : ν ^ (q ^ 2) =
        algebraMap F E col.b * col.lam ^ (q ^ 2) - algebraMap F E col.b' := by
      dsimp [ν]
      rw [pow_natCard_sq_sub, mul_pow, pow_natCard_sq_algebraMap, pow_natCard_sq_algebraMap]
    have hνq0 : ν ^ q ≠ 0 := pow_ne_zero q hν0
    have hνq20 : ν ^ (q ^ 2) ≠ 0 := pow_ne_zero (q ^ 2) hν0
    set ξ : E := ν⁻¹
    have hξ_not : ξ ∉ Set.range (algebraMap F E) := by
      rintro ⟨k, hk⟩
      have hν_mem : ν = algebraMap F E k⁻¹ := by
        have : ξ⁻¹ = (algebraMap F E k)⁻¹ := by rw [hk]
        simpa [ξ, map_inv₀] using this
      apply col.lam_not_mem
      refine ⟨(k⁻¹ + col.b') / col.b, ?_⟩
      rw [map_div₀]
      symm
      apply eq_div_of_mul_eq ((map_ne_zero _).mpr hb)
      have hν_eq : algebraMap F E col.b * col.lam - algebraMap F E col.b' = algebraMap F E k⁻¹ :=
        hν_mem
      rw [map_add]
      linear_combination hν_eq
    refine ⟨c, ξ, hc_ne, hξ_not, ?_⟩
    have hkey' :
        algebraMap F E c * (col.lam ^ (q ^ 2) - col.lam) * ν ^ q =
          (col.lam ^ (q ^ 2) - col.lam ^ q) * ν := by
      rw [hνq]
      dsimp [ν, q]
      rw [ha_eq, ha'_eq, map_mul, map_mul] at hkey
      linear_combination hkey
    have hξq : ξ ^ q = (ν ^ q)⁻¹ := by simp [ξ, inv_pow]
    have hξq2 : ξ ^ (q ^ 2) = (ν ^ (q ^ 2))⁻¹ := by simp [ξ, inv_pow]
    change algebraMap F E c * (ξ ^ (q ^ 2) - ξ) = ξ ^ (q ^ 2) - ξ ^ q
    rw [hξq2, hξq]
    change algebraMap F E c * ((ν ^ (q ^ 2))⁻¹ - ν⁻¹) = (ν ^ (q ^ 2))⁻¹ - (ν ^ q)⁻¹
    field_simp [hν0, hνq0, hνq20]
    have hdiff1 : ν - ν ^ (q ^ 2) = -algebraMap F E col.b * (col.lam ^ (q ^ 2) - col.lam) := by
      rw [hνq2]
      dsimp [ν]
      ring
    have hdiff2 : ν ^ q - ν ^ (q ^ 2) =
      -algebraMap F E col.b * (col.lam ^ (q ^ 2) - col.lam ^ q) := by
      rw [hνq, hνq2]
      ring
    calc
      algebraMap F E c * (ν - ν ^ (q ^ 2)) * ν ^ q
          = -algebraMap F E col.b * (algebraMap F E c * (col.lam ^ (q ^ 2) - col.lam) * ν ^ q) := by
            rw [hdiff1]
            ring
      _ = -algebraMap F E col.b * ((col.lam ^ (q ^ 2) - col.lam ^ q) * ν) := by rw [hkey']
      _ = ν * (ν ^ q - ν ^ (q ^ 2)) := by
            rw [hdiff2]
            ring

private lemma frobCollision_case_det_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (col : FrobCollision F E)
    (hdet : col.a * col.b' ≠ col.a' * col.b) :
    ∃ μ : E, μ ∉ Set.range (algebraMap F E) ∧
      (μ ^ (Nat.card F ^ 2) - μ) * μ ^ Nat.card F = μ ^ (Nat.card F ^ 2) - μ ^ Nat.card F := by
  let q := Nat.card F
  let N0 := algebraMap F E col.a * col.lam - algebraMap F E col.a'
  let D0 := algebraMap F E col.b * col.lam - algebraMap F E col.b'
  let N1 := algebraMap F E col.a * col.lam ^ q - algebraMap F E col.a'
  let D1 := algebraMap F E col.b * col.lam ^ q - algebraMap F E col.b'
  let N2 := algebraMap F E col.a * col.lam ^ (q ^ 2) - algebraMap F E col.a'
  let D2 := algebraMap F E col.b * col.lam ^ (q ^ 2) - algebraMap F E col.b'
  have hD0 : D0 ≠ 0 := linear_not_zero_of_notMem_range col.lam_not_mem col.hb_ne
  have hlam_q_not : col.lam ^ q ∉ Set.range (algebraMap F E) :=
    pow_natCard_notMem_range col.lam_not_mem
  have hlam_q2_not : col.lam ^ (q ^ 2) ∉ Set.range (algebraMap F E) := by
    rw [sq, pow_mul]
    exact pow_natCard_notMem_range hlam_q_not
  have hD1 : D1 ≠ 0 := linear_not_zero_of_notMem_range hlam_q_not col.hb_ne
  have hD2 : D2 ≠ 0 := linear_not_zero_of_notMem_range hlam_q2_not col.hb_ne
  set μ : E := N0 / D0
  have hμ_not : μ ∉ Set.range (algebraMap F E) := by
    rintro ⟨k, hk⟩
    have heq : algebraMap F E (col.a - k * col.b) * col.lam =
        algebraMap F E (col.a' - k * col.b') := by
      have hmul : N0 = algebraMap F E k * D0 := ((eq_div_iff hD0).mp hk).symm
      rw [map_sub, map_sub, map_mul, map_mul]
      linear_combination hmul
    by_cases hkab : col.a - k * col.b = 0
    · have ha : col.a = k * col.b := sub_eq_zero.mp hkab
      rw [hkab, map_zero, zero_mul, eq_comm,
        map_eq_zero_iff _ (algebraMap F E).injective] at heq
      have ha' : col.a' = k * col.b' := sub_eq_zero.mp heq
      apply hdet
      rw [ha, ha']
      ring
    · apply col.lam_not_mem
      refine ⟨(col.a' - k * col.b') / (col.a - k * col.b), ?_⟩
      rw [map_div₀]
      symm
      apply eq_div_of_mul_eq ((map_ne_zero _).mpr hkab)
      rw [mul_comm]
      exact heq
  have hμq : μ ^ q = N1 / D1 := by
    dsimp [μ, N0, D0, N1, D1]
    rw [div_pow, pow_natCard_sub, pow_natCard_sub, mul_pow, mul_pow,
      pow_natCard_algebraMap, pow_natCard_algebraMap, pow_natCard_algebraMap,
      pow_natCard_algebraMap]
  have hμq2 : μ ^ (q ^ 2) = N2 / D2 := by
    dsimp [μ, N0, D0, N2, D2]
    rw [div_pow, pow_natCard_sq_sub, pow_natCard_sq_sub, mul_pow, mul_pow,
      pow_natCard_sq_algebraMap, pow_natCard_sq_algebraMap, pow_natCard_sq_algebraMap,
      pow_natCard_sq_algebraMap]
  refine ⟨μ, hμ_not, ?_⟩
  change (μ ^ (q ^ 2) - μ) * μ ^ q = μ ^ (q ^ 2) - μ ^ q
  rw [hμq2, hμq]
  change (N2 / D2 - N0 / D0) * (N1 / D1) = N2 / D2 - N1 / D1
  field_simp [hD0, hD1, hD2]
  have hnd1 : N2 * D0 - D2 * N0 =
      -(algebraMap F E col.a * algebraMap F E col.b' -
        algebraMap F E col.a' * algebraMap F E col.b) *
        (col.lam ^ (q ^ 2) - col.lam) := by
    dsimp [N0, D0, N2, D2]
    ring
  have hnd2 : N2 * D1 - D2 * N1 =
      -(algebraMap F E col.a * algebraMap F E col.b' -
        algebraMap F E col.a' * algebraMap F E col.b) *
        (col.lam ^ (q ^ 2) - col.lam ^ q) := by
    dsimp [N1, D1, N2, D2]
    ring
  have hkey : (col.lam ^ (q ^ 2) - col.lam) * N1 = (col.lam ^ (q ^ 2) - col.lam ^ q) * D0 := by
    dsimp [N1, D0, q]
    have := col.key_id
    linear_combination this
  rw [hnd1, hnd2]
  calc
    -(algebraMap F E col.a * algebraMap F E col.b' - algebraMap F E col.a' * algebraMap F E col.b) *
          (col.lam ^ (q ^ 2) - col.lam) * N1
        = -(algebraMap F E col.a * algebraMap F E col.b' -
            algebraMap F E col.a' * algebraMap F E col.b) *
            ((col.lam ^ (q ^ 2) - col.lam) * N1) := by ring
    _ = -(algebraMap F E col.a * algebraMap F E col.b' -
            algebraMap F E col.a' * algebraMap F E col.b) *
            ((col.lam ^ (q ^ 2) - col.lam ^ q) * D0) := by rw [hkey]
    _ = D0 * (-(algebraMap F E col.a * algebraMap F E col.b' -
            algebraMap F E col.a' * algebraMap F E col.b) *
            (col.lam ^ (q ^ 2) - col.lam ^ q)) := by ring

/-! ### 4. Scatteredness for $q = 2$ and $q = 3$ -/

private lemma isScatteredLinearSet_frobShiftSubmodule_of_card_two (F E : Type*) [Field F]
    [Field E] [Algebra F E] [Finite E] (hq : Nat.card F = 2)
    (hodd : Odd (Module.finrank F E)) (hm3 : ¬ 3 ∣ Module.finrank F E) :
    _root_.Projectivization.IsScatteredLinearSet E (frobShiftSubmodule F E) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : CharP E 2 := charP_of_natCard_eq_two (F := F) (E := E) hq
  have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  by_contra hnot
  obtain ⟨col⟩ := exists_frobCollision_of_not_isScatteredLinearSet hodd hnot
  by_cases hdet : col.a * col.b' = col.a' * col.b
  · obtain ⟨c, ξ, hc, hξ_not, heq⟩ := frobCollision_case_det_eq_zero col hdet
    have hc1 : c = 1 := unit_eq_one_of_natCard_eq_two hq hc
    rw [hc1, map_one, one_mul] at heq
    set η : E := ξ ^ Nat.card F - ξ
    have hη_ne : η ≠ 0 := by
      intro h0
      exact hξ_not ((mem_range_algebraMap_iff_pow_natCard ξ).mpr (sub_eq_zero.mp h0))
    have hηq : η ^ Nat.card F = ξ ^ (Nat.card F ^ 2) - ξ ^ Nat.card F := by
      dsimp [η]
      rw [pow_natCard_sub, ← pow_mul, ← sq]
    have hsum : η ^ Nat.card F + η = ξ ^ (Nat.card F ^ 2) - ξ := by
      rw [hηq]
      ring
    rw [← hsum, ← hηq] at heq
    have hη0 : η = 0 := by linear_combination heq
    exact hη_ne hη0
  · obtain ⟨μ, hμ_not, heq⟩ := frobCollision_case_det_ne_zero col hdet
    have hμ0 : μ ≠ 0 := by
      intro h0
      apply hμ_not
      exact ⟨0, by rw [map_zero, h0]⟩
    have hμ1 : μ ≠ 1 := by
      intro h1
      apply hμ_not
      exact ⟨1, by rw [map_one, h1]⟩
    rw [hq] at heq
    norm_num at heq
    have hpoly : μ ^ 2 * (μ ^ 4 - μ ^ 2 - μ + 1) = 0 := by linear_combination heq
    have h4 : μ ^ 4 - μ ^ 2 - μ + 1 = 0 :=
      (mul_eq_zero.mp hpoly).resolve_left (pow_ne_zero 2 hμ0)
    have hfac : (μ - 1) * (μ ^ 3 + μ ^ 2 + 1) = 0 := by
      linear_combination h4 + (μ - 1) * h2E
    have h3 : μ ^ 3 + μ ^ 2 + 1 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hμ1)
    have h8 : μ ^ 8 = μ := by
      linear_combination
        (μ ^ 5 + μ ^ 4 + μ ^ 3 + μ) * h3 +
          (-μ ^ 7 - μ ^ 6 - μ ^ 5 - μ ^ 4 - μ ^ 3 - μ) * h2E
    have hpow : μ ^ (Nat.card F ^ 3) = μ := by
      rw [hq]
      norm_num
      exact h8
    have hcop : Nat.Coprime 3 (Module.finrank F E) :=
      Nat.prime_three.coprime_iff_not_dvd.mpr hm3
    exact hμ_not (mem_range_algebraMap_of_pow_coprime hcop hpow)

private lemma isScatteredLinearSet_frobShiftSubmodule_of_card_three (F E : Type*) [Field F]
    [Field E] [Algebra F E] [Finite E] (hq : Nat.card F = 3)
    (hodd : Odd (Module.finrank F E)) (hm3 : ¬ 3 ∣ Module.finrank F E) :
    _root_.Projectivization.IsScatteredLinearSet E (frobShiftSubmodule F E) := by
  let _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : CharP E 3 := charP_of_natCard_eq_three (F := F) (E := E) hq
  have h3E : (3 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 3
  by_contra hnot
  obtain ⟨col⟩ := exists_frobCollision_of_not_isScatteredLinearSet hodd hnot
  by_cases hdet : col.a * col.b' = col.a' * col.b
  · obtain ⟨c, ξ, hc, hξ_not, heq⟩ := frobCollision_case_det_eq_zero col hdet
    set η : E := ξ ^ Nat.card F - ξ
    have hη_ne : η ≠ 0 := by
      intro h0
      exact hξ_not ((mem_range_algebraMap_iff_pow_natCard ξ).mpr (sub_eq_zero.mp h0))
    have hηq : η ^ Nat.card F = ξ ^ (Nat.card F ^ 2) - ξ ^ Nat.card F := by
      dsimp [η]
      rw [pow_natCard_sub, ← pow_mul, ← sq]
    have hsum : η ^ Nat.card F + η = ξ ^ (Nat.card F ^ 2) - ξ := by
      rw [hηq]
      ring
    rw [← hsum, ← hηq] at heq
    rcases unit_eq_one_or_neg_one_of_natCard_eq_three hq hc with rfl | rfl
    · rw [map_one, one_mul] at heq
      have hη0 : η = 0 := by linear_combination heq
      exact hη_ne hη0
    · rw [map_neg, map_one, neg_one_mul] at heq
      have hη_fix : η ^ Nat.card F = η := by
        linear_combination heq + η ^ Nat.card F * h3E
      have hpow_i : ∀ i : ℕ, η ^ (Nat.card F ^ i) = η := by
        intro i
        induction i with
        | zero => simp
        | succ k hk => rw [pow_succ, pow_mul, hk, hη_fix]
      have hstep : ∀ i : ℕ,
          η ^ (Nat.card F ^ i) = ξ ^ (Nat.card F ^ (i + 1)) - ξ ^ (Nat.card F ^ i) := by
        intro i
        induction i with
        | zero => simp [η]
        | succ k hk =>
          rw [pow_succ, pow_mul, hk, pow_natCard_sub, ← pow_mul, ← pow_mul,
            ← pow_succ, ← pow_succ]
      have htel :
          ∑ i ∈ Finset.range (Module.finrank F E), η ^ (Nat.card F ^ i) =
            ξ ^ (Nat.card F ^ Module.finrank F E) - ξ ^ (Nat.card F ^ 0) := by
        calc
          ∑ i ∈ Finset.range (Module.finrank F E), η ^ (Nat.card F ^ i)
              = ∑ i ∈ Finset.range (Module.finrank F E),
                  (ξ ^ (Nat.card F ^ (i + 1)) - ξ ^ (Nat.card F ^ i)) := by
                refine Finset.sum_congr rfl fun i _ ↦ hstep i
          _ = ξ ^ (Nat.card F ^ Module.finrank F E) - ξ ^ (Nat.card F ^ 0) :=
            Finset.sum_range_sub (fun i ↦ ξ ^ (Nat.card F ^ i)) (Module.finrank F E)
      rw [pow_zero, pow_one, pow_natCard_pow_finrank, sub_self] at htel
      have hconst :
          ∑ i ∈ Finset.range (Module.finrank F E), η ^ (Nat.card F ^ i) =
            (Module.finrank F E : E) * η := by
        calc
          ∑ i ∈ Finset.range (Module.finrank F E), η ^ (Nat.card F ^ i)
              = ∑ _ ∈ Finset.range (Module.finrank F E), η := by
                refine Finset.sum_congr rfl fun i _ ↦ hpow_i i
          _ = (Module.finrank F E : E) * η := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hconst] at htel
      have hm_zero : (Module.finrank F E : E) = 0 := (mul_eq_zero.mp htel).resolve_right hη_ne
      exact hm3 ((CharP.cast_eq_zero_iff E 3 (Module.finrank F E)).mp hm_zero)
  · obtain ⟨μ, hμ_not, heq⟩ := frobCollision_case_det_ne_zero col hdet
    have hμ0 : μ ≠ 0 := by
      intro h0
      apply hμ_not
      exact ⟨0, by rw [map_zero, h0]⟩
    have hμ1 : μ ≠ 1 := by
      intro h1
      apply hμ_not
      exact ⟨1, by rw [map_one, h1]⟩
    have hμ_neg1 : μ ≠ -1 := by
      intro h1
      apply hμ_not
      exact ⟨-1, by rw [map_neg, map_one, h1]⟩
    rw [hq] at heq
    norm_num at heq
    have hpoly : μ ^ 3 * (μ ^ 9 - μ ^ 6 - μ + 1) = 0 := by linear_combination heq
    have h9 : μ ^ 9 - μ ^ 6 - μ + 1 = 0 :=
      (mul_eq_zero.mp hpoly).resolve_left (pow_ne_zero 3 hμ0)
    have hfac : (μ ^ 2 - 1) * (μ ^ 3 + μ ^ 2 - μ + 1) * (μ ^ 4 - μ ^ 3 - 1) = 0 := by
      linear_combination h9 - μ ^ 3 * (μ ^ 4 - μ ^ 3 + μ - 1) * h3E
    have hμ2_ne : μ ^ 2 - 1 ≠ 0 := by
      intro h0
      have hfac2 : (μ - 1) * (μ + 1) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfac2 with h | h
      · exact hμ1 (sub_eq_zero.mp h)
      · exact hμ_neg1 (eq_neg_of_add_eq_zero_left h)
    rcases mul_eq_zero.mp hfac with h12 | h4
    · have h3 : μ ^ 3 + μ ^ 2 - μ + 1 = 0 := (mul_eq_zero.mp h12).resolve_left hμ2_ne
      have h6 : μ ^ 6 - μ ^ 2 - 1 = 0 := by
        linear_combination (μ ^ 3 - μ ^ 2 - μ - 1) * h3 + μ ^ 4 * h3E
      have h9' : μ ^ 9 - μ ^ 2 - μ = 0 := by
        linear_combination (μ ^ 6 - μ ^ 5 - μ ^ 4 - μ ^ 3 + μ ^ 2 - μ) * h3 +
          μ ^ 2 * (μ ^ 5 + μ - 1) * h3E
      have h9'' : μ ^ 9 = μ ^ 2 + μ := by linear_combination h9'
      have h27 : μ ^ 27 = μ := by
        have hcube : (μ ^ 9) ^ 3 = (μ ^ 2 + μ) ^ 3 := congr_arg (· ^ 3) h9''
        linear_combination hcube + h6 + h3 + μ ^ 4 * (μ + 1) * h3E
      have hpow : μ ^ (Nat.card F ^ 3) = μ := by
        rw [hq]
        norm_num
        exact h27
      have hcop : Nat.Coprime 3 (Module.finrank F E) :=
        Nat.prime_three.coprime_iff_not_dvd.mpr hm3
      exact hμ_not (mem_range_algebraMap_of_pow_coprime hcop hpow)
    · have h9' : μ ^ 9 - μ ^ 3 - μ ^ 2 + μ = 0 := by
        linear_combination (μ ^ 5 + μ ^ 4 + μ ^ 3 + μ ^ 2 - μ) * h4 + μ ^ 5 * h3E
      have h9'' : μ ^ 9 = μ ^ 3 + μ ^ 2 - μ := by linear_combination h9'
      have h81 : μ ^ 81 = μ := by
        have h3_1 : (μ ^ 9) ^ 3 = (μ ^ 3 + μ ^ 2 - μ) ^ 3 := congr_arg (· ^ 3) h9''
        have h6 : μ ^ 6 - μ ^ 3 - μ ^ 2 - μ - 1 = 0 := by
          linear_combination (μ ^ 2 + μ + 1) * h4
        have h27 : μ ^ 27 = μ ^ 3 - μ ^ 2 + 1 := by
          linear_combination h3_1 + h9' + h6 +
            (μ ^ 8 - 2 * μ ^ 6 + μ ^ 4 + μ ^ 2) * h3E
        have h3_2 : (μ ^ 27) ^ 3 = (μ ^ 3 - μ ^ 2 + 1) ^ 3 := congr_arg (· ^ 3) h27
        linear_combination h3_2 + h9' - h6 +
          (μ ^ 2 * (-μ ^ 6 + μ ^ 5 + μ ^ 4 - 2 * μ ^ 3 + μ ^ 2 + μ - 1) - μ) * h3E
      have hpow : μ ^ (Nat.card F ^ 4) = μ := by
        rw [hq]
        norm_num
        exact h81
      have hcop : Nat.Coprime 4 (Module.finrank F E) :=
        (hodd.coprime_two_left).pow_left 2
      exact hμ_not (mem_range_algebraMap_of_pow_coprime hcop hpow)

/-! ### 5. Main $1$-Scatteredness Theorems and Non-Vacuity Witnesses -/

/-- When $|F| = 2$ and $m = [E : F]$ is odd with $3 \nmid m$, the $(m + 2)$-dimensional
Frobenius-shift subspace `frobShiftSubmodule F E` is $1$-scattered in $E^3$. -/
theorem isHScattered_one_frobShiftSubmodule_of_card_two (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Finite E] (hq : Nat.card F = 2)
    (hodd : Odd (Module.finrank F E)) (hm3 : ¬ 3 ∣ Module.finrank F E) :
    _root_.Projectivization.IsHScattered E 1 (frobShiftSubmodule F E) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : Module.Finite F (frobShiftSubmodule F E) := Module.Finite.of_finite
  exact _root_.Projectivization.isHScattered_one_iff_isScatteredLinearSet.mpr
    ⟨span_frobShiftSubmodule_eq_top F E,
      isScatteredLinearSet_frobShiftSubmodule_of_card_two F E hq hodd hm3⟩

/-- When $|F| = 3$ and $m = [E : F]$ is odd with $3 \nmid m$, the $(m + 2)$-dimensional
Frobenius-shift subspace `frobShiftSubmodule F E` is $1$-scattered in $E^3$. -/
theorem isHScattered_one_frobShiftSubmodule_of_card_three (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Finite E] (hq : Nat.card F = 3)
    (hodd : Odd (Module.finrank F E)) (hm3 : ¬ 3 ∣ Module.finrank F E) :
    _root_.Projectivization.IsHScattered E 1 (frobShiftSubmodule F E) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : Module.Finite F (frobShiftSubmodule F E) := Module.Finite.of_finite
  exact _root_.Projectivization.isHScattered_one_iff_isScatteredLinearSet.mpr
    ⟨span_frobShiftSubmodule_eq_top F E,
      isScatteredLinearSet_frobShiftSubmodule_of_card_three F E hq hodd hm3⟩

example :
    _root_.Projectivization.IsHScattered (GaloisField 2 5) 1
        (frobShiftSubmodule (ZMod 2) (GaloisField 2 5)) ∧
      Module.finrank (ZMod 2) (frobShiftSubmodule (ZMod 2) (GaloisField 2 5)) = 7 := by
  have hq : Nat.card (ZMod 2) = 2 := by simp
  have hm : Module.finrank (ZMod 2) (GaloisField 2 5) = 5 :=
    GaloisField.finrank 2 (by decide)
  refine ⟨isHScattered_one_frobShiftSubmodule_of_card_two (ZMod 2) (GaloisField 2 5)
    hq ?_ (by omega), ?_⟩
  · rw [hm]
    decide
  · rw [finrank_frobShiftSubmodule, hm]

example :
    _root_.Projectivization.IsHScattered (GaloisField 3 5) 1
        (frobShiftSubmodule (ZMod 3) (GaloisField 3 5)) ∧
      Module.finrank (ZMod 3) (frobShiftSubmodule (ZMod 3) (GaloisField 3 5)) = 7 := by
  have hq : Nat.card (ZMod 3) = 3 := by simp
  have hm : Module.finrank (ZMod 3) (GaloisField 3 5) = 5 :=
    GaloisField.finrank 3 (by decide)
  refine ⟨isHScattered_one_frobShiftSubmodule_of_card_three (ZMod 3) (GaloisField 3 5)
    hq ?_ (by omega), ?_⟩
  · rw [hm]
    decide
  · rw [finrank_frobShiftSubmodule, hm]

end PaperLib.Projectivization
