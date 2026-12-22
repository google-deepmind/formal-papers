module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.Matrix.MaximalMinor

import PaperLib.Combinatorics.HypergraphRegularity.AbelianRemovalProof
import PaperLib.Combinatorics.HypergraphRegularity.LinearProof
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Linear-System Removal Lemmas over Finite Fields and Finite Abelian Groups

Proves the uniform finite-field linear-system removal lemma of Shapira (2009) and
Král'–Serra–Vena (2009, 2012) (via hypergraph simplex removal in `LinearProof`) and the uniform
coprime determinantal-minor abelian-group linear-system removal lemma of Král'–Serra–Vena (2013)
(via rectangular Smith normal form and hypergraph simplex removal in `AbelianRemovalProof`) under
standard Lean axioms, together with Galois-extension vector-space transfer, diagonal and
fixed-matrix
removal
corollaries, Varnavides three-term arithmetic progression counting, Green's arithmetic triangle
removal lemma, explicit small-parameter base cases, and hypothesis-sharpness counterexamples.

## Main declarations

* `FiniteField.exists_field_extension_linearEquiv`: Galois-extension linear equivalence
  `V ≃ₗ[F] E` for any finite vector space `V` with `1 ≤ Module.finrank F V` over a finite field.
* `Matrix.threeAPMatrix`, `Matrix.minorGcd_threeAPMatrix`,
  `Matrix.threeAPMatrix_sum_smul_eq_zero_iff`: `1 × 3` matrix `(1, -2, 1)` for 3-APs.
* `Matrix.greenTriangleMatrix`, `Matrix.minorGcd_greenTriangleMatrix`,
  `Matrix.greenTriangleMatrix_sum_smul_eq_zero_iff`: `1 × 3` matrix `(1, 1, -1)` for `x + y = z`.
* `Matrix.uniform_finiteField_linear_removal`: uniform finite-field linear-system removal
  (theorem under standard Lean axioms).
* `Matrix.uniform_finiteField_linear_removal_of_cols`, `Matrix.module_linear_removal`,
  `Matrix.pi_linear_removal`, `Matrix.module_linear_removal_diag_removed`,
  `Matrix.module_linear_removal_diag`, `Matrix.pi_linear_removal_diag`,
  `Matrix.fixed_finiteField_linear_removal`: finite-field and vector-space removal corollaries.
* `Matrix.uniform_abelian_linear_removal`, `Matrix.abelian_linear_removal`: uniform and
  fixed-matrix abelian-group linear-system removal (theorems (under standard Lean axioms)).
* `Matrix.abelian_linear_removal_diag_removed`, `Matrix.abelian_linear_removal_diag`,
  `AddCommGroup.exists_card_threeAP_ge`, `AddCommGroup.exists_card_inj_threeAP_ge_of_odd`,
  `AddCommGroup.green_triangle_removal`: diagonal abelian removal, Varnavides 3-AP counting, and
  Green's arithmetic triangle removal lemma.
* `Matrix.uniform_finiteField_linear_removal_self`,
  `Matrix.uniform_finiteField_linear_removal_one_two`,
  `Matrix.fixed_finiteField_linear_removal_pairDiff`, `Matrix.abelian_linear_removal_zero_rows`,
  `Matrix.abelian_linear_removal_of_cols_eq_rows`, `Matrix.abelian_linear_removal_pairDiff`:
  base cases under standard Lean axioms.
* `Matrix.not_uniform_finiteField_linear_removal_zero_eps`,
  `Matrix.not_abelian_linear_removal_zero_eps`, `AddCommGroup.no_inj_threeAP_zmod_two`: proved in
  standard Lean axioms, hypothesis-sharpness counterexamples.
-/

public section

open Finset

/-! ### standard Lean axioms Galois extension and solution-set transfer infrastructure -/

namespace FiniteField

/-- Every finite vector space `V` of dimension `N = Module.finrank F V ≥ 1` over a finite field
`F` is `F`-linearly isomorphic to a Galois field extension `E` of `F` with `|E| = |V|`. -/
theorem exists_field_extension_linearEquiv {F : Type*} [Field F] [Finite F]
    {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] (hV : 1 ≤ Module.finrank F V) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E),
      Fintype.card E = Fintype.card V ∧ Nonempty (V ≃ₗ[F] E) := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨p, _⟩ := CharP.exists F
  obtain ⟨d, hp, hd⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp⟩
  let N := Module.finrank F V
  have hdn : (d : ℕ) * N ≠ 0 := Nat.mul_ne_zero d.ne_zero (by omega)
  let E : Type := GaloisField p ((d : ℕ) * N)
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hfinF : Module.finrank (ZMod p) F = d :=
    Nat.pow_right_injective hp.one_lt ((FiniteField.pow_finrank_eq_card p F).trans hd)
  have hdvd : Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) E := by
    rw [hfinF, GaloisField.finrank p hdn]
    exact dvd_mul_right (d : ℕ) N
  obtain ⟨ψ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := F) (L := E) hdvd
  let _ : Algebra F E := ψ.toRingHom.toAlgebra
  have hcardE : Fintype.card E = Fintype.card V := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p ((d : ℕ) * N) hdn, pow_mul, ← hd,
      Module.card_eq_pow_finrank (K := F) (V := V)]
  have hfinE : Module.finrank F E = N := Nat.pow_right_injective Fintype.one_lt_card
    ((Module.card_eq_pow_finrank (K := F) (V := E)).symm.trans
      (hcardE.trans (Module.card_eq_pow_finrank (K := F) (V := V))))
  exact ⟨E, inferInstance, inferInstance, inferInstance, hcardE,
    ⟨LinearEquiv.ofFinrankEq V E hfinE.symm⟩⟩

end FiniteField

section TransferHelpers

private lemma card_filter_piFinset_map_equiv {α β : Type*}
    {m : ℕ} (e : α ≃ β) (X : Fin m → Finset α) {P : (Fin m → α) → Prop}
    {Q : (Fin m → β) → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x : Fin m → α, Q (e ∘ x) ↔ P x) :
    #{y ∈ Fintype.piFinset fun j ↦ (X j).map e.toEmbedding | Q y} =
      #{x ∈ Fintype.piFinset X | P x} := by
  classical
  let ePi : (Fin m → α) ≃ (Fin m → β) := Equiv.piCongrRight fun _ ↦ e
  have hbij : ((Fintype.piFinset X).filter P).map ePi.toEmbedding =
      (Fintype.piFinset fun j ↦ (X j).map e.toEmbedding).filter Q := by
    ext y
    simp only [mem_map, mem_filter, Fintype.mem_piFinset, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, ⟨hxX, hPx⟩, rfl⟩
      exact ⟨fun j ↦ ⟨x j, hxX j, rfl⟩, (hPQ x).mpr hPx⟩
    · rintro ⟨hyX, hQy⟩
      refine ⟨ePi.symm y, ⟨fun j ↦ ?_, ?_⟩, ePi.apply_symm_apply y⟩
      · rcases hyX j with ⟨a, ha, ha_eq⟩
        simpa [ePi] using (e.symm_apply_eq.mpr ha_eq.symm) ▸ ha
      · have hcomp : e ∘ ePi.symm y = y := funext fun j ↦ e.apply_symm_apply (y j)
        exact (hPQ (ePi.symm y)).mp (hcomp.symm ▸ hQy)
  rw [← hbij, card_map]

private lemma card_sdiff_map_symm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (s : Finset α) (t : Finset β) :
    #(s \ t.map e.symm.toEmbedding) = #(s.map e.toEmbedding \ t) := by
  have heq : (s.map e.toEmbedding \ t).map e.symm.toEmbedding = s \ t.map e.symm.toEmbedding := by
    ext a
    simp only [mem_map, mem_sdiff, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨b, ⟨⟨a', ha', ha'b⟩, hbt⟩, rfl⟩
      exact ⟨(e.symm_apply_eq.mpr ha'b.symm) ▸ ha',
        fun ⟨b', hb', hb'_eq⟩ ↦ hbt ((e.symm.injective hb'_eq) ▸ hb')⟩
    · rintro ⟨ha, hat⟩
      exact ⟨e a, ⟨⟨a, ha, rfl⟩, fun hbt ↦ hat ⟨e a, hbt, e.symm_apply_apply a⟩⟩,
        e.symm_apply_apply a⟩
  rw [← heq, card_map]

private lemma exists_subset_pullback_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {m : ℕ} (e : α ≃ β) (X : Fin m → Finset α)
    {P : (Fin m → α) → Prop} {Q : (Fin m → β) → Prop}
    (hPQ : ∀ x : Fin m → α, Q (e ∘ x) ↔ P x) {ε : ℝ}
    {Z' : Fin m → Finset β} (hZ'sub : ∀ j, Z' j ⊆ (X j).map e.toEmbedding)
    (hZ'card : ∀ j, (#((X j).map e.toEmbedding \ Z' j) : ℝ) ≤ ε * (Fintype.card β : ℝ))
    (hZ'no : ∀ y ∈ Fintype.piFinset Z', ¬ Q y) :
    ∃ X' : Fin m → Finset α, (∀ j, X' j ⊆ X j) ∧
      (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card α : ℝ)) ∧
      ∀ x ∈ Fintype.piFinset X', ¬ P x := by
  have hcard : Fintype.card β = Fintype.card α := Fintype.card_congr e.symm
  refine ⟨fun j ↦ (Z' j).map e.symm.toEmbedding, fun j a ha ↦ ?_, fun j ↦ ?_,
    fun x hx hPx ↦ ?_⟩
  · rcases mem_map.mp ha with ⟨b, hb, rfl⟩
    rcases mem_map.mp (hZ'sub j hb) with ⟨a', ha', hab⟩
    exact (e.symm_apply_eq.mpr hab.symm) ▸ ha'
  · rw [card_sdiff_map_symm e (X j) (Z' j), ← hcard]; exact hZ'card j
  · rw [Fintype.mem_piFinset] at hx
    have hy : e ∘ x ∈ Fintype.piFinset Z' := by
      rw [Fintype.mem_piFinset]
      intro j
      rcases mem_map.mp (hx j) with ⟨b, hb, hbx⟩
      have hxb : e (x j) = b := e.eq_symm_apply.mp (by simpa using hbx.symm)
      simpa [Function.comp_apply, hxb] using hb
    exact hZ'no (e ∘ x) hy ((hPQ x).mpr hPx)

private lemma exists_subset_of_card_filter_lt_one {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (X : Fin m → Finset α) {P : (Fin m → α) → Prop} [DecidablePred P]
    {ε : ℝ} (hε : 0 ≤ ε) (hcard : (#{x ∈ Fintype.piFinset X | P x} : ℝ) < 1) :
    ∃ X' : Fin m → Finset α, (∀ j, X' j ⊆ X j) ∧
      (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card α : ℝ)) ∧
      ∀ x ∈ Fintype.piFinset X', ¬ P x := by
  have hnat : #((Fintype.piFinset X).filter P) < 1 := by exact_mod_cast hcard
  have hzero : (Fintype.piFinset X).filter P = ∅ := card_eq_zero.mp (Nat.lt_one_iff.mp hnat)
  refine ⟨X, fun _ ↦ Subset.rfl, fun j ↦ by
    rw [sdiff_self, bot_eq_empty, card_empty, Nat.cast_zero]; positivity, fun x hx hPx ↦ ?_⟩
  exact notMem_empty x (hzero ▸ mem_filter.mpr ⟨hx, hPx⟩)

private lemma exists_diag_removed_of_family {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    {P : (Fin m → α) → Prop} {Y : Finset α} {ε : ℝ}
    {X' : Fin m → Finset α} (hX'card : ∀ j, (#(Y \ X' j) : ℝ) ≤ ε * (Fintype.card α : ℝ))
    (hX'no : ∀ x ∈ Fintype.piFinset X', P x) :
    ∃ R : Finset α, R ⊆ Y ∧ (#R : ℝ) ≤ (m : ℝ) * ε * (Fintype.card α : ℝ) ∧
      ∀ x ∈ Fintype.piFinset (fun _ : Fin m ↦ Y \ R), P x := by
  let R : Finset α := univ.biUnion fun j : Fin m ↦ Y \ X' j
  refine ⟨R, biUnion_subset.mpr fun _ _ ↦ sdiff_subset, ?_, fun x hx ↦ hX'no x ?_⟩
  · have hbi : (#R : ℝ) ≤ ∑ j : Fin m, (#(Y \ X' j) : ℝ) := by exact_mod_cast card_biUnion_le
    calc
      (#R : ℝ) ≤ ∑ j : Fin m, (#(Y \ X' j) : ℝ) := hbi
      _ ≤ ∑ _ : Fin m, ε * (Fintype.card α : ℝ) := sum_le_sum fun j _ ↦ hX'card j
      _ = (m : ℝ) * ε * (Fintype.card α : ℝ) := by simp [mul_assoc]
  · rw [Fintype.mem_piFinset] at hx ⊢
    intro j
    rcases mem_sdiff.mp (hx j) with ⟨hyY, hyR⟩
    by_contra hyX'
    exact hyR (mem_biUnion.mpr ⟨j, mem_univ j, mem_sdiff.mpr ⟨hyY, hyX'⟩⟩)

private lemma one_le_mul_prime_pow {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) {p : ℕ}
    (hp : p.Prime) (hp_ge : ⌈(1 : ℝ) / δ⌉₊ + 2 ≤ p) :
    1 ≤ δ * (p : ℝ) ^ d := by
  have hp_real : (1 : ℝ) / δ ≤ (p : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ 2).trans hp_ge)
  have h1_le_δp : 1 ≤ δ * (p : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hp_real hδ.le
    rwa [mul_div_cancel₀ 1 hδ.ne'] at h
  have hp_ge_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  exact h1_le_δp.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hp_ge_one (by omega)) hδ.le)

end TransferHelpers

/-! ### Canonical `1 × 3` matrices and maximal-minor helpers -/

namespace Matrix

/-- The `1 × 3` integer matrix `(1, -2, 1)` encoding three-term arithmetic progressions
`x 0 - 2 • x 1 + x 2 = 0` in an additive abelian group. -/
def threeAPMatrix : Matrix (Fin 1) (Fin 3) ℤ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else if j = 1 then -2 else 1

/-- Definitional constructor formula for `Matrix.threeAPMatrix`. -/
theorem threeAPMatrix_def :
    threeAPMatrix = Matrix.of fun _ j ↦ if j = 0 then 1 else if j = 1 then -2 else 1 := by
  rfl

/-- Entrywise evaluation of `Matrix.threeAPMatrix`. -/
@[simp, grind =]
theorem threeAPMatrix_apply (i : Fin 1) (j : Fin 3) :
    threeAPMatrix i j = if j = 0 then 1 else if j = 1 then -2 else 1 := by
  rfl

/-- The `1 × 3` integer matrix `(1, 1, -1)` encoding arithmetic triangles `x 0 + x 1 = x 2` in an
additive abelian group. -/
def greenTriangleMatrix : Matrix (Fin 1) (Fin 3) ℤ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else if j = 1 then 1 else -1

/-- Definitional constructor formula for `Matrix.greenTriangleMatrix`. -/
theorem greenTriangleMatrix_def :
    greenTriangleMatrix = Matrix.of fun _ j ↦ if j = 0 then 1 else if j = 1 then 1 else -1 := by
  rfl

/-- Entrywise evaluation of `Matrix.greenTriangleMatrix`. -/
@[simp, grind =]
theorem greenTriangleMatrix_apply (i : Fin 1) (j : Fin 3) :
    greenTriangleMatrix i j = if j = 0 then 1 else if j = 1 then 1 else -1 := by
  rfl

private lemma minorGcd_eq_one_of_entry_eq_one {m : ℕ} {A : Matrix (Fin 1) (Fin m) ℤ}
    (j₀ : Fin m) (hj₀ : A 0 j₀ = 1) : A.minorGcd = 1 := by
  refine Int.eq_one_of_dvd_one (minorGcd_nonneg A) ?_
  have hdvd := minorGcd_dvd A ⟨fun _ ↦ j₀, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  rw [det_unique] at hdvd
  exact hj₀ ▸ hdvd

/-- The three-term arithmetic progression matrix `Matrix.threeAPMatrix` has maximal-minor gcd
equal to `1`. -/
@[simp]
theorem minorGcd_threeAPMatrix : threeAPMatrix.minorGcd = 1 :=
  minorGcd_eq_one_of_entry_eq_one 0 (by simp)

/-- The arithmetic triangle matrix `Matrix.greenTriangleMatrix` has maximal-minor gcd equal to
`1`. -/
@[simp]
theorem minorGcd_greenTriangleMatrix : greenTriangleMatrix.minorGcd = 1 :=
  minorGcd_eq_one_of_entry_eq_one 0 (by simp)

/-- A triple `x : Fin 3 → G` in an additive abelian group satisfies the homogeneous system of
`Matrix.threeAPMatrix` if and only if `x 0 - (2 : ℤ) • x 1 + x 2 = 0`. -/
theorem threeAPMatrix_sum_smul_eq_zero_iff {G : Type*} [AddCommGroup G] (x : Fin 3 → G) :
    (∀ i : Fin 1, ∑ j : Fin 3, threeAPMatrix i j • x j = 0) ↔
      x 0 - (2 : ℤ) • x 1 + x 2 = 0 := by
  simp [Fin.sum_univ_three, sub_eq_add_neg, add_assoc]

/-- A triple `x : Fin 3 → G` in an additive abelian group satisfies the homogeneous system of
`Matrix.greenTriangleMatrix` if and only if `x 0 + x 1 = x 2`. -/
theorem greenTriangleMatrix_sum_smul_eq_zero_iff {G : Type*} [AddCommGroup G] (x : Fin 3 → G) :
    (∀ i : Fin 1, ∑ j : Fin 3, greenTriangleMatrix i j • x j = 0) ↔
      x 0 + x 1 = x 2 := by
  simp [Fin.sum_univ_three, sub_eq_zero, ← sub_eq_add_neg]

private lemma minorGcd_eq_zero_of_cols_lt {k m : ℕ} (hmk : m < k)
    (A : Matrix (Fin k) (Fin m) ℤ) : A.minorGcd = 0 := by
  rw [minorGcd_eq_zero_iff]
  intro e
  have hle := Fintype.card_le_of_embedding e
  simp only [Fintype.card_fin] at hle
  omega

private lemma card_zpow_sub_eq_pow_of_coprime_minorGcd {k m : ℕ} {A : Matrix (Fin k) (Fin m) ℤ}
    {n : ℕ} (hcop : Nat.Coprime n A.minorGcd.natAbs) :
    (n : ℝ) ^ ((m : ℤ) - (k : ℤ)) = (n : ℝ) ^ (m - k) := by
  by_cases hkm : k ≤ m
  · rw [← Nat.cast_sub hkm, zpow_natCast]
  · have hmk : m < k := Nat.lt_of_not_ge hkm
    rw [minorGcd_eq_zero_of_cols_lt hmk A, Int.natAbs_zero, Nat.coprime_zero_right] at hcop
    rw [hcop, Nat.cast_one, one_zpow, one_pow]

/-! ### Uniform Finite-Field Linear-System Removal -/

/-- **Uniform Finite-Field Linear-System Removal Lemma** (Shapira 2009; Král'–Serra–Vena 2009,
2012): for all matrix dimensions `1 ≤ k ≤ m` and every `ε > 0`, there exists `δ > 0` such that
for every finite field `F`, every `k × m` matrix `A` over `F`, and every family
`X : Fin m → Finset F` admitting at most `δ * |F| ^ (m - k)` solutions to `A.mulVec x = 0`, there
exist subsets `X' j ⊆ X j` with `|X j \ X' j| ≤ ε * |F|` and no solution to `A.mulVec x = 0` in
`Fintype.piFinset X'`. -/
theorem uniform_finiteField_linear_removal.{u} {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F]
        (A : Matrix (Fin k) (Fin m) F) (X : Fin m → Finset F),
        (#{x ∈ Fintype.piFinset X | A.mulVec x = 0} : ℝ) ≤
          δ * (Fintype.card F : ℝ) ^ (m - k) →
        ∃ X' : Fin m → Finset F, (∀ j, X' j ⊆ X j) ∧
          (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card F : ℝ)) ∧
          ∀ x ∈ Fintype.piFinset X', A.mulVec x ≠ 0 :=
  uniform_finiteField_linear_removal_proof.{u} hk hkm hε

/-- Uniform-in-row-count finite-field linear-system removal: for every column count `m` and
`ε > 0`, there exists `δ = δ(m, ε) > 0` working simultaneously across all row counts `1 ≤ k ≤ m`,
all finite fields `F`, and all `k × m` matrices `A` over `F`. -/
theorem uniform_finiteField_linear_removal_of_cols.{u} (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {k : ℕ}, 1 ≤ k → k ≤ m →
        ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F]
          (A : Matrix (Fin k) (Fin m) F) (X : Fin m → Finset F),
          (#{x ∈ Fintype.piFinset X | A.mulVec x = 0} : ℝ) ≤
            δ * (Fintype.card F : ℝ) ^ (m - k) →
          ∃ X' : Fin m → Finset F, (∀ j, X' j ⊆ X j) ∧
            (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card F : ℝ)) ∧
            ∀ x ∈ Fintype.piFinset X', A.mulVec x ≠ 0 := by
  by_cases hm : 1 ≤ m
  · have h_ex : ∀ k : Icc 1 m, ∃ δ : ℝ, 0 < δ ∧
        ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F]
          (A : Matrix (Fin k.val) (Fin m) F) (X : Fin m → Finset F),
          (#{x ∈ Fintype.piFinset X | A.mulVec x = 0} : ℝ) ≤
            δ * (Fintype.card F : ℝ) ^ (m - k.val) →
          ∃ X' : Fin m → Finset F, (∀ j, X' j ⊆ X j) ∧
            (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card F : ℝ)) ∧
            ∀ x ∈ Fintype.piFinset X', A.mulVec x ≠ 0 :=
      fun ⟨k, hk⟩ ↦ uniform_finiteField_linear_removal.{u} (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 hε
    choose δ_fn hδ_pos hδ_spec using h_ex
    have hSne : ((univ : Finset (Icc 1 m)).image δ_fn).Nonempty :=
      Finset.Nonempty.image ⟨⟨1, mem_Icc.mpr ⟨le_rfl, hm⟩⟩, mem_univ _⟩ δ_fn
    refine ⟨((univ : Finset (Icc 1 m)).image δ_fn).min' hSne, ?_,
      fun {k} hk1 hkm {F} _ _ _ A X hsol ↦ ?_⟩
    · rcases mem_image.mp (min'_mem _ hSne) with ⟨idx, _, h_eq⟩
      exact h_eq ▸ hδ_pos idx
    · let idx : Icc 1 m := ⟨k, mem_Icc.mpr ⟨hk1, hkm⟩⟩
      have hle : ((univ : Finset (Icc 1 m)).image δ_fn).min' hSne ≤ δ_fn idx :=
        min'_le _ _ (mem_image_of_mem δ_fn (mem_univ _))
      exact hδ_spec idx A X (hsol.trans (mul_le_mul_of_nonneg_right hle (by positivity)))
  · exact ⟨1, one_pos, fun hk1 hkm ↦ by omega⟩

/-- Vector-space linear-system removal via Galois-extension transfer: for every `m` and `ε > 0`,
there exists `δ = δ(m, ε) > 0` such that for all `1 ≤ k ≤ m`, every finite field `F`, every finite
`F`-vector space `V` (including `Module.finrank F V = 0`), every `A : Matrix (Fin k) (Fin m) F`,
and every `X : Fin m → Finset V` with at most `δ * |V| ^ (m - k)` solutions to
`∀ i, ∑ j, A i j • x j = 0`, there exist `X' j ⊆ X j` with `|X j \ X' j| ≤ ε * |V|` and no
solution in `Fintype.piFinset X'`. -/
theorem module_linear_removal.{u, v} (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {k : ℕ}, 1 ≤ k → k ≤ m →
        ∀ {F : Type u} [Field F] [Finite F]
          {V : Type v} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
          (A : Matrix (Fin k) (Fin m) F) (X : Fin m → Finset V),
          (#{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
            δ * (Fintype.card V : ℝ) ^ (m - k) →
          ∃ X' : Fin m → Finset V, (∀ j, X' j ⊆ X j) ∧
            (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card V : ℝ)) ∧
            ∀ x ∈ Fintype.piFinset X', ∃ i, ∑ j, A i j • x j ≠ 0 := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := uniform_finiteField_linear_removal_of_cols.{0} m hε
  refine ⟨min δ₀ (1 / 2), lt_min hδ₀_pos (by norm_num),
    fun {k} hk1 hkm {F} _ _ {V} _ _ _ _ A X hsol ↦ ?_⟩
  classical
  let _ : Fintype F := Fintype.ofFinite F
  by_cases hV : 1 ≤ Module.finrank F V
  · obtain ⟨E, _, _, _, hcardE, ⟨ψ⟩⟩ :=
      FiniteField.exists_field_extension_linearEquiv (F := F) (V := V) hV
    let AE : Matrix (Fin k) (Fin m) E := A.map (algebraMap F E)
    have hrel : ∀ x : Fin m → V,
        AE.mulVec (ψ.toEquiv ∘ x) = 0 ↔ ∀ i, ∑ j, A i j • x j = 0 := by
      intro x
      simp only [funext_iff, Matrix.mulVec, dotProduct, AE, Matrix.map_apply, Pi.zero_apply,
        Function.comp_apply, LinearEquiv.coe_toEquiv]
      refine forall_congr' fun i ↦ ?_
      have hmap : (∑ j : Fin m, algebraMap F E (A i j) * ψ (x j)) =
          ψ (∑ j : Fin m, A i j • x j) := by simp [map_sum, map_smul, Algebra.smul_def]
      rw [hmap, map_eq_zero_iff ψ ψ.injective]
    have hsolE : (#{y ∈ Fintype.piFinset fun j ↦ (X j).map ψ.toEquiv.toEmbedding |
          AE.mulVec y = 0} : ℝ) ≤
        δ₀ * (Fintype.card E : ℝ) ^ (m - k) := by
      rw [card_filter_piFinset_map_equiv ψ.toEquiv X hrel, hcardE]
      exact hsol.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    obtain ⟨Z', hZ'sub, hZ'card, hZ'no⟩ :=
      hδ₀ hk1 hkm AE (fun j ↦ (X j).map ψ.toEquiv.toEmbedding) hsolE
    obtain ⟨X', hX'sub, hX'card, hX'no⟩ :=
      exists_subset_pullback_equiv ψ.toEquiv X hrel hZ'sub hZ'card hZ'no
    exact ⟨X', hX'sub, hX'card, fun x hx ↦ not_forall.mp (hX'no x hx)⟩
  · have hfin0 : Module.finrank F V = 0 := by omega
    have hcardV : Fintype.card V = 1 := by
      rw [Module.card_eq_pow_finrank (K := F) (V := V), hfin0, pow_zero]
    have hlt : (#{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) < 1 := by
      rw [hcardV, Nat.cast_one, one_pow, mul_one] at hsol
      exact hsol.trans_lt ((min_le_right δ₀ (1 / 2)).trans_lt (by norm_num))
    obtain ⟨X', hX'sub, hX'card, hX'no⟩ := exists_subset_of_card_filter_lt_one X hε.le hlt
    exact ⟨X', hX'sub, hX'card, fun x hx ↦ not_forall.mp (hX'no x hx)⟩

/-- Coordinate-space `Fin N → F` specialization of uniform vector-space linear-system removal with
`δ = δ(m, ε)` independent of `N`, `F`, `k`, and `A`. -/
theorem pi_linear_removal.{u} (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {k : ℕ}, 1 ≤ k → k ≤ m →
        ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F] (N : ℕ)
          (A : Matrix (Fin k) (Fin m) F) (X : Fin m → Finset (Fin N → F)),
          (#{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
            δ * ((Fintype.card F : ℝ) ^ N) ^ (m - k) →
          ∃ X' : Fin m → Finset (Fin N → F), (∀ j, X' j ⊆ X j) ∧
            (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card F : ℝ) ^ N) ∧
            ∀ x ∈ Fintype.piFinset X', ∃ i, ∑ j, A i j • x j ≠ 0 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := module_linear_removal.{u, u} m hε
  refine ⟨δ, hδ_pos, fun {k} hk1 hkm {F} _ _ _ N A X hsol ↦ ?_⟩
  have hcard : (Fintype.card (Fin N → F) : ℝ) = (Fintype.card F : ℝ) ^ N := by simp
  rw [← hcard] at hsol ⊢
  exact hδ hk1 hkm A X hsol

/-- Single-set (diagonal) vector-space linear-system removal producing a removed subset `R ⊆ Y`
with `|R| ≤ m * ε * |V|` and no solution in `(Y \ R)^m`. -/
theorem module_linear_removal_diag_removed.{u, v} (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {k : ℕ}, 1 ≤ k → k ≤ m →
        ∀ {F : Type u} [Field F] [Finite F]
          {V : Type v} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
          (A : Matrix (Fin k) (Fin m) F) (Y : Finset V),
          (#{x ∈ Fintype.piFinset fun _ : Fin m ↦ Y | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
            δ * (Fintype.card V : ℝ) ^ (m - k) →
          ∃ R : Finset V, R ⊆ Y ∧
            (#R : ℝ) ≤ (m : ℝ) * ε * (Fintype.card V : ℝ) ∧
            ∀ x ∈ Fintype.piFinset (fun _ : Fin m ↦ Y \ R), ∃ i, ∑ j, A i j • x j ≠ 0 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := module_linear_removal.{u, v} m hε
  refine ⟨δ, hδ_pos, fun {k} hk1 hkm {F} _ _ {V} _ _ _ _ A Y hsol ↦ ?_⟩
  obtain ⟨_, _, hX'card, hX'no⟩ := hδ hk1 hkm A (fun _ ↦ Y) hsol
  exact exists_diag_removed_of_family hX'card hX'no

/-- Rescaled single-set (diagonal) vector-space linear-system removal producing a surviving subset
`X' ⊆ X` with `|X \ X'| ≤ ε * |V|` and no solution in `(X')^m`. -/
theorem module_linear_removal_diag.{u, v} (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {k : ℕ}, 1 ≤ k → k ≤ m →
        ∀ {F : Type u} [Field F] [Finite F]
          {V : Type v} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
          (A : Matrix (Fin k) (Fin m) F) (X : Finset V),
          (#{x ∈ Fintype.piFinset fun _ : Fin m ↦ X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
            δ * (Fintype.card V : ℝ) ^ (m - k) →
          ∃ X' : Finset V, X' ⊆ X ∧
            (#(X \ X') : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧
            ∀ x ∈ Fintype.piFinset (fun _ : Fin m ↦ X'), ∃ i, ∑ j, A i j • x j ≠ 0 := by
  by_cases hm : 1 ≤ m
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      module_linear_removal_diag_removed.{u, v} m (div_pos hε hm_pos)
    refine ⟨δ, hδ_pos, fun {k} hk1 hkm {F} _ _ {V} _ _ _ _ A X hsol ↦ ?_⟩
    obtain ⟨R, hRsub, hRcard, hRno⟩ := hδ hk1 hkm A X hsol
    refine ⟨X \ R, sdiff_subset, ?_, hRno⟩
    rw [sdiff_sdiff_right_self, inter_eq_right.mpr hRsub]
    rwa [mul_div_cancel₀ ε hm_pos.ne'] at hRcard
  · exact ⟨1, one_pos, fun hk1 hkm ↦ by omega⟩

/-- Coordinate-space `Fin N → F` specialization of single-set diagonal linear-system removal. -/
theorem pi_linear_removal_diag.{u} (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {k : ℕ}, 1 ≤ k → k ≤ m →
        ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F] (N : ℕ)
          (A : Matrix (Fin k) (Fin m) F) (X : Finset (Fin N → F)),
          (#{x ∈ Fintype.piFinset fun _ : Fin m ↦ X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
            δ * ((Fintype.card F : ℝ) ^ N) ^ (m - k) →
          ∃ X' : Finset (Fin N → F), X' ⊆ X ∧
            (#(X \ X') : ℝ) ≤ ε * (Fintype.card F : ℝ) ^ N ∧
            ∀ x ∈ Fintype.piFinset (fun _ : Fin m ↦ X'), ∃ i, ∑ j, A i j • x j ≠ 0 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := module_linear_removal_diag.{u, u} m hε
  refine ⟨δ, hδ_pos, fun {k} hk1 hkm {F} _ _ _ N A X hsol ↦ ?_⟩
  have hcard : (Fintype.card (Fin N → F) : ℝ) = (Fintype.card F : ℝ) ^ N := by simp
  rw [← hcard] at hsol ⊢
  exact hδ hk1 hkm A X hsol

/-- **Král'–Serra–Vena (2009) Fixed-Matrix Linear-System Removal Lemma**: for any `1 ≤ k ≤ m`,
any `k × m` matrix `A` over a finite field `F`, and any `ε > 0`, there exists `δ > 0` such that
for every `N : ℕ` and every `S : Fin m → Finset (Fin N → F)` with at most
`δ * (|F| ^ N) ^ (m - k)` solutions to `∀ i, ∑ j, A i j • x j = 0`, there exist `S' j ⊆ S j` with
total deletion `∑ j, |S j \ S' j| ≤ ε * |F| ^ N` leaving no solution in `Fintype.piFinset S'`. -/
theorem fixed_finiteField_linear_removal.{u} {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (A : Matrix (Fin k) (Fin m) F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (N : ℕ) (S : Fin m → Finset (Fin N → F)),
        (#{x ∈ Fintype.piFinset S | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
          δ * ((Fintype.card F : ℝ) ^ N) ^ (m - k) →
        ∃ S' : Fin m → Finset (Fin N → F), (∀ j, S' j ⊆ S j) ∧
          (∑ j : Fin m, (#(S j \ S' j) : ℝ)) ≤ ε * (Fintype.card F : ℝ) ^ N ∧
          ∀ x ∈ Fintype.piFinset S', ∃ i, ∑ j, A i j • x j ≠ 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hk.trans hkm
  obtain ⟨δ, hδ_pos, hδ⟩ := pi_linear_removal.{u} m (div_pos hε hm_pos)
  refine ⟨δ, hδ_pos, fun N S hsol ↦ ?_⟩
  obtain ⟨S', hS'sub, hS'card, hS'no⟩ := hδ hk hkm N A S hsol
  refine ⟨S', hS'sub, ?_, hS'no⟩
  calc
    (∑ j : Fin m, (#(S j \ S' j) : ℝ))
      ≤ ∑ _ : Fin m, ε / (m : ℝ) * (Fintype.card F : ℝ) ^ N := sum_le_sum fun j _ ↦ hS'card j
    _ = ε * (Fintype.card F : ℝ) ^ N := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, mul_div_cancel₀ ε hm_pos.ne']

/-! ### Uniform and Fixed-Matrix Abelian-Group Linear-System Removal -/

/-- **Uniform Abelian-Group Linear-System Removal Lemma** (Král'–Serra–Vena 2013): for any matrix
dimensions `k, m : ℕ` and every `ε > 0`, there exists `δ > 0` (independent of `A` and `G`) such
that for every integer matrix `A : Matrix (Fin k) (Fin m) ℤ`, every finite abelian group `G` whose
order is coprime to `A.minorGcd.natAbs`, and every family `X : Fin m → Finset G` with at most
`δ * |G| ^ ((m : ℤ) - (k : ℤ))` solutions to `∀ i, ∑ j, A i j • x j = 0`, there exist subsets
`X' j ⊆ X j` with `|X j \ X' j| ≤ ε * |G|` and no solution in `Fintype.piFinset X'`. -/
theorem uniform_abelian_linear_removal.{u} (k m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (A : Matrix (Fin k) (Fin m) ℤ)
        {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G],
        Nat.Coprime (Fintype.card G) A.minorGcd.natAbs →
        ∀ X : Fin m → Finset G,
          (#{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
            δ * (Fintype.card G : ℝ) ^ ((m : ℤ) - (k : ℤ)) →
          ∃ X' : Fin m → Finset G, (∀ j, X' j ⊆ X j) ∧
            (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card G : ℝ)) ∧
            ∀ x ∈ Fintype.piFinset X', ∃ i, ∑ j, A i j • x j ≠ 0 :=
  uniform_abelian_linear_removal_proof.{u} k m hε

/-- **Abelian-Group Linear-System Removal Lemma** (Král'–Serra–Vena 2013): for any integer matrix
`A : Matrix (Fin k) (Fin m) ℤ` and every `ε > 0`, there exists `δ > 0` such that for every finite
abelian group `G` whose order is coprime to `A.minorGcd.natAbs` and every family
`X : Fin m → Finset G` with at most `δ * |G| ^ ((m : ℤ) - (k : ℤ))` solutions to
`∀ i, ∑ j, A i j • x j = 0`, there exist subsets `X' j ⊆ X j` with `|X j \ X' j| ≤ ε * |G|` and
no solution in `Fintype.piFinset X'`. -/
theorem abelian_linear_removal.{u} {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G],
        Nat.Coprime (Fintype.card G) A.minorGcd.natAbs →
        ∀ X : Fin m → Finset G,
          (#{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
            δ * (Fintype.card G : ℝ) ^ ((m : ℤ) - (k : ℤ)) →
          ∃ X' : Fin m → Finset G, (∀ j, X' j ⊆ X j) ∧
            (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card G : ℝ)) ∧
            ∀ x ∈ Fintype.piFinset X', ∃ i, ∑ j, A i j • x j ≠ 0 :=
  abelian_linear_removal_proof.{u} A hε

/-- Single-set (diagonal) abelian-group linear-system removal producing a removed subset `R ⊆ Y`
with `|R| ≤ m * ε * |G|` and no solution in `(Y \ R)^m`. -/
theorem abelian_linear_removal_diag_removed.{u} {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G],
        Nat.Coprime (Fintype.card G) A.minorGcd.natAbs →
        ∀ Y : Finset G,
          (#{x ∈ Fintype.piFinset fun _ : Fin m ↦ Y | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
            δ * (Fintype.card G : ℝ) ^ ((m : ℤ) - (k : ℤ)) →
          ∃ R : Finset G, R ⊆ Y ∧
            (#R : ℝ) ≤ (m : ℝ) * ε * (Fintype.card G : ℝ) ∧
            ∀ x ∈ Fintype.piFinset (fun _ : Fin m ↦ Y \ R), ∃ i, ∑ j, A i j • x j ≠ 0 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := abelian_linear_removal.{u} A hε
  refine ⟨δ, hδ_pos, fun {G} _ _ _ hcop Y hsol ↦ ?_⟩
  obtain ⟨_, _, hX'card, hX'no⟩ := hδ hcop (fun _ ↦ Y) hsol
  exact exists_diag_removed_of_family hX'card hX'no

/-- Rescaled single-set (diagonal) abelian-group linear-system removal producing a surviving subset
`X' ⊆ X` with `|X \ X'| ≤ ε * |G|` and no solution in `(X')^m`. -/
theorem abelian_linear_removal_diag.{u} {k m : ℕ} (A : Matrix (Fin k) (Fin m) ℤ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G],
        Nat.Coprime (Fintype.card G) A.minorGcd.natAbs →
        ∀ X : Finset G,
          (#{x ∈ Fintype.piFinset fun _ : Fin m ↦ X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
            δ * (Fintype.card G : ℝ) ^ (m - k) →
          ∃ X' : Finset G, X' ⊆ X ∧
            (#(X \ X') : ℝ) ≤ ε * (Fintype.card G : ℝ) ∧
            ∀ x ∈ Fintype.piFinset (fun _ : Fin m ↦ X'), ∃ i, ∑ j, A i j • x j ≠ 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨1 / 2, by norm_num, fun {G} _ _ _ _ X hsol ↦ False.elim ?_⟩
    have hall : ((Fintype.piFinset fun _ : Fin 0 ↦ X).filter
          fun x ↦ ∀ i : Fin k, ∑ j : Fin 0, A i j • x j = 0) =
        Fintype.piFinset fun _ : Fin 0 ↦ X :=
      filter_true_of_mem fun _ _ _ ↦ by simp
    rw [hall, Fintype.card_piFinset, univ_eq_empty, prod_empty, Nat.cast_one, Nat.zero_sub,
      pow_zero, mul_one] at hsol
    linarith
  · have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      abelian_linear_removal_diag_removed.{u} A (div_pos hε hm_real)
    refine ⟨δ, hδ_pos, fun {G} _ _ _ hcop X hsol ↦ ?_⟩
    rw [← card_zpow_sub_eq_pow_of_coprime_minorGcd hcop] at hsol
    obtain ⟨R, hRsub, hRcard, hRno⟩ := hδ hcop X hsol
    refine ⟨X \ R, sdiff_subset, ?_, hRno⟩
    rw [sdiff_sdiff_right_self, inter_eq_right.mpr hRsub]
    rwa [mul_div_cancel₀ ε hm_real.ne'] at hRcard

end Matrix

/-! ### Varnavides 3-AP counting and Green's arithmetic triangle removal -/

namespace AddCommGroup

/-- **Varnavides Three-Term Arithmetic Progression Counting in Finite Abelian Groups**: for every
`η > 0`, there exists `δ > 0` such that in every finite abelian group `G`, every subset `Y ⊆ G`
with `|Y| ≥ η * |G|` contains at least `δ * |G| ^ 2` triples `(x 0, x 1, x 2) ∈ Y^3` satisfying
`x 0 - (2 : ℤ) • x 1 + x 2 = 0`. -/
theorem exists_card_threeAP_ge.{u} {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] (Y : Finset G),
        η * (Fintype.card G : ℝ) ≤ (#Y : ℝ) →
        δ * (Fintype.card G : ℝ) ^ 2 ≤
          (#{x ∈ Fintype.piFinset fun _ : Fin 3 ↦ Y | x 0 - (2 : ℤ) • x 1 + x 2 = 0} : ℝ) := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Matrix.abelian_linear_removal_diag_removed.{u} Matrix.threeAPMatrix (by linarith : 0 < η / 4)
  refine ⟨δ, hδ_pos, fun {G} _ _ _ Y hY ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hfilt : ((Fintype.piFinset fun _ : Fin 3 ↦ Y).filter fun x ↦
        ∀ i, ∑ j, Matrix.threeAPMatrix i j • x j = 0) =
      ((Fintype.piFinset fun _ : Fin 3 ↦ Y).filter fun x ↦ x 0 - (2 : ℤ) • x 1 + x 2 = 0) := by
    ext x; simp only [mem_filter, Matrix.threeAPMatrix_sum_smul_eq_zero_iff]
  have hsol : (#{x ∈ Fintype.piFinset fun _ : Fin 3 ↦ Y |
        ∀ i, ∑ j, Matrix.threeAPMatrix i j • x j = 0} : ℝ) ≤
      δ * (Fintype.card G : ℝ) ^ ((3 : ℤ) - (1 : ℤ)) := by
    rw [hfilt]; norm_num; exact hlt.le
  obtain ⟨R, hRsub, hRcard, hRno⟩ := hδ (by simp) Y hsol
  have hcardG_pos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hsdiff_pos : (0 : ℝ) < (#(Y \ R) : ℝ) := by
    have hcast : (#(Y \ R) : ℝ) = (#Y : ℝ) - (#R : ℝ) := by
      rw [card_sdiff_of_subset hRsub, Nat.cast_sub (card_le_card hRsub)]
    push_cast at hRcard; nlinarith
  obtain ⟨y, hy⟩ := card_pos.mp (by exact_mod_cast hsdiff_pos : 0 < #(Y \ R))
  obtain ⟨i, hi⟩ := hRno (fun _ ↦ y) (Fintype.mem_piFinset.mpr fun _ ↦ hy)
  exact hi ((Matrix.threeAPMatrix_sum_smul_eq_zero_iff (fun _ ↦ y)).mpr (by rw [two_zsmul]; abel) i)

/-- **Varnavides Nontrivial 3-AP Counting in Odd-Order Finite Abelian Groups**: for every `η > 0`,
there exist `c > 0` and `N₀ ≥ 1` such that in every finite abelian group `G` of odd order
`|G| ≥ N₀`, every subset `Y ⊆ G` with `|Y| ≥ η * |G|` contains at least `c * |G| ^ 2` injective
triples `(x 0, x 1, x 2) ∈ Y^3` satisfying `x 0 - (2 : ℤ) • x 1 + x 2 = 0`. -/
theorem exists_card_inj_threeAP_ge_of_odd.{u} {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G],
        Odd (Fintype.card G) → N₀ ≤ Fintype.card G →
        ∀ Y : Finset G, η * (Fintype.card G : ℝ) ≤ (#Y : ℝ) →
          c * (Fintype.card G : ℝ) ^ 2 ≤
            (#{x ∈ Fintype.piFinset fun _ : Fin 3 ↦ Y |
              Function.Injective x ∧ x 0 - (2 : ℤ) • x 1 + x 2 = 0} : ℝ) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_card_threeAP_ge.{u} hη
  refine ⟨δ / 2, half_pos hδ_pos, Nat.ceil (2 / δ) + 1, Nat.succ_le_succ (Nat.zero_le _),
    fun {G} _ _ _ hodd hN₀ Y hY ↦ ?_⟩
  let S := (Fintype.piFinset fun _ : Fin 3 ↦ Y).filter fun x ↦ x 0 - (2 : ℤ) • x 1 + x 2 = 0
  have hdiag : S.filter (fun x ↦ ¬ Function.Injective x) ⊆
      Y.image (fun y : G ↦ (fun _ : Fin 3 ↦ y)) := by
    intro x hx
    rcases mem_filter.mp hx with ⟨hxS, hnotinj⟩
    rcases mem_filter.mp hxS with ⟨hxY, heq⟩
    rw [Fintype.mem_piFinset] at hxY
    have hconst : x 0 = x 1 ∧ x 2 = x 1 := by
      rw [two_zsmul] at heq
      by_cases h01 : x 0 = x 1
      · exact ⟨h01, sub_eq_zero.mp (by rw [h01] at heq; abel_nf at heq ⊢; exact heq)⟩
      · by_cases h12 : x 1 = x 2
        · exact ⟨sub_eq_zero.mp (by rw [← h12] at heq; abel_nf at heq ⊢; exact heq), h12.symm⟩
        · have h02 : x 0 = x 2 := by
            by_contra h02
            refine hnotinj fun i j hij ↦ ?_
            fin_cases i <;> fin_cases j <;>
              first | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h12 |
                exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h12
          have h2d : (2 : ℤ) • (x 0 - x 1) = 0 := by
            rw [two_zsmul]; rw [← h02] at heq; abel_nf at heq ⊢; exact heq
          rcases hodd with ⟨t, ht⟩
          have hcard0 : (Fintype.card G : ℤ) • (x 0 - x 1) = 0 := by
            rw [natCast_zsmul, card_nsmul_eq_zero]
          rw [ht] at hcard0; push_cast at hcard0
          rw [add_zsmul, one_zsmul, mul_comm, mul_zsmul, h2d, smul_zero, zero_add] at hcard0
          exact absurd (sub_eq_zero.mp hcard0) h01
    refine mem_image.mpr ⟨x 1, hxY 1, funext fun k ↦ ?_⟩
    fin_cases k <;> [exact hconst.1.symm; rfl; exact hconst.2.symm]
  have hdiag_le : (#(S.filter fun x ↦ ¬ Function.Injective x) : ℝ) ≤ Fintype.card G := by
    exact_mod_cast ((card_le_card hdiag).trans card_image_le).trans (card_le_univ Y)
  have hN_real : 2 / δ ≤ (Fintype.card G : ℝ) :=
    (Nat.le_ceil (2 / δ)).trans (by exact_mod_cast le_of_lt hN₀)
  have hG_le : (Fintype.card G : ℝ) ≤ (δ / 2) * (Fintype.card G : ℝ) ^ 2 := by
    have hmul : 2 ≤ δ * (Fintype.card G : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hN_real hδ_pos.le
      rwa [mul_div_cancel₀ 2 hδ_pos.ne'] at h
    have hcard_nn : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
    nlinarith
  have htot : δ * (Fintype.card G : ℝ) ^ 2 ≤ (#S : ℝ) := hδ Y hY
  have hsplit_real : (#S : ℝ) = (#(S.filter Function.Injective) : ℝ) +
      (#(S.filter fun x ↦ ¬ Function.Injective x) : ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := S) Function.Injective).symm
  have hfilt_eq : S.filter Function.Injective =
      (Fintype.piFinset fun _ : Fin 3 ↦ Y).filter fun x ↦
        Function.Injective x ∧ x 0 - (2 : ℤ) • x 1 + x 2 = 0 := by
    ext x; simp only [S, mem_filter]; tauto
  rw [← hfilt_eq]; linarith

/-- **Green's Arithmetic Triangle Removal Lemma**: for every `ε > 0`, there exists `δ > 0` such
that in every finite abelian group `G` and for all subsets `A, B, C ⊆ G` with at most
`δ * |G| ^ 2` triples `(a, b, c) ∈ A × B × C` satisfying `a + b = c`, there exist `A' ⊆ A`,
`B' ⊆ B`, `C' ⊆ C` with `|A \ A'|, |B \ B'|, |C \ C'| ≤ ε * |G|` and no triple in
`A' × B' × C'` satisfying `a + b = c`. -/
theorem green_triangle_removal.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] (A B C : Finset G),
        (#{p ∈ A ×ˢ B ×ˢ C | p.1 + p.2.1 = p.2.2} : ℝ) ≤ δ * (Fintype.card G : ℝ) ^ 2 →
        ∃ A' B' C' : Finset G, A' ⊆ A ∧ B' ⊆ B ∧ C' ⊆ C ∧
          (#(A \ A') : ℝ) ≤ ε * (Fintype.card G : ℝ) ∧
          (#(B \ B') : ℝ) ≤ ε * (Fintype.card G : ℝ) ∧
          (#(C \ C') : ℝ) ≤ ε * (Fintype.card G : ℝ) ∧
          ∀ a ∈ A', ∀ b ∈ B', ∀ c ∈ C', a + b ≠ c := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Matrix.abelian_linear_removal.{u} Matrix.greenTriangleMatrix hε
  refine ⟨δ, hδ_pos, fun {G} _ _ _ A B C hsol ↦ ?_⟩
  let X : Fin 3 → Finset G := ![A, B, C]
  have hcard_eq : #{x ∈ Fintype.piFinset X |
        ∀ i, ∑ j, Matrix.greenTriangleMatrix i j • x j = 0} =
      #{p ∈ A ×ˢ B ×ˢ C | p.1 + p.2.1 = p.2.2} := by
    refine card_bij (fun x _ ↦ (x 0, x 1, x 2)) ?_ ?_ ?_
    · intro x hx
      rcases mem_filter.mp hx with ⟨hxX, hx0⟩
      rw [Fintype.mem_piFinset] at hxX
      rw [mem_filter, mem_product, mem_product]
      exact ⟨⟨hxX 0, hxX 1, hxX 2⟩, (Matrix.greenTriangleMatrix_sum_smul_eq_zero_iff x).mp hx0⟩
    · intro x₁ _ x₂ _ hEq
      ext j
      fin_cases j
      · exact congrArg Prod.fst hEq
      · exact congrArg (fun p ↦ p.2.1) hEq
      · exact congrArg (fun p ↦ p.2.2) hEq
    · intro p hp
      rcases mem_filter.mp hp with ⟨hpABC, hsum⟩
      rcases mem_product.mp hpABC with ⟨hpA, hpBC⟩
      rcases mem_product.mp hpBC with ⟨hpB, hpC⟩
      refine ⟨![p.1, p.2.1, p.2.2], mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · rw [Fintype.mem_piFinset]; intro j; fin_cases j <;> simpa [X]
      · exact (Matrix.greenTriangleMatrix_sum_smul_eq_zero_iff _).mpr hsum
  have hsol' : (#{x ∈ Fintype.piFinset X |
        ∀ i, ∑ j, Matrix.greenTriangleMatrix i j • x j = 0} : ℝ) ≤
      δ * (Fintype.card G : ℝ) ^ ((3 : ℤ) - (1 : ℤ)) := by
    rw [hcard_eq]; norm_num; exact hsol
  obtain ⟨X', hX'sub, hX'card, hX'no⟩ := hδ (by simp) X hsol'
  refine ⟨X' 0, X' 1, X' 2, hX'sub 0, hX'sub 1, hX'sub 2, hX'card 0, hX'card 1, hX'card 2,
    fun a ha b hb c hc hab ↦ ?_⟩
  have hmem : ![a, b, c] ∈ Fintype.piFinset X' := by
    rw [Fintype.mem_piFinset]; intro j; fin_cases j <;> simpa
  obtain ⟨i, hi⟩ := hX'no ![a, b, c] hmem
  exact hi ((Matrix.greenTriangleMatrix_sum_smul_eq_zero_iff ![a, b, c]).mpr hab i)

end AddCommGroup

/-! ### Base cases (under standard Lean axioms) (unmarked, zero megatheorem axioms) -/

namespace Matrix

/-- **standard Lean axioms Square Finite-Field Removal (`k = m`)**: taking `δ = 1 / 2` forces
zero solutions,
so `X' = X` satisfies all removal requirements without deleting any elements. -/
theorem uniform_finiteField_linear_removal_self.{u} (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F]
        (A : Matrix (Fin m) (Fin m) F) (X : Fin m → Finset F),
        (#{x ∈ Fintype.piFinset X | A.mulVec x = 0} : ℝ) ≤
          δ * (Fintype.card F : ℝ) ^ (m - m) →
        ∃ X' : Fin m → Finset F, (∀ j, X' j ⊆ X j) ∧
          (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card F : ℝ)) ∧
          ∀ x ∈ Fintype.piFinset X', A.mulVec x ≠ 0 := by
  refine ⟨1 / 2, by norm_num, fun {F} _ _ _ A X hsol ↦ ?_⟩
  rw [Nat.sub_self, pow_zero, mul_one] at hsol
  simpa only [ne_eq] using exists_subset_of_card_filter_lt_one X hε.le
    (hsol.trans_lt (by norm_num))

private lemma exists_subset_remove_zero_fin_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (A : Matrix (Fin 1) (Fin 2) F) (X : Fin 2 → Finset F)
    {ε : ℝ} (hsmall : 1 ≤ ε * (Fintype.card F : ℝ))
    (j₀ j₁ : Fin 2) (hj₁ : A 0 j₁ = 0) (hj₀ : A 0 j₀ ≠ 0) :
    ∃ X' : Fin 2 → Finset F, (∀ j, X' j ⊆ X j) ∧
      (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card F : ℝ)) ∧
      ∀ x ∈ Fintype.piFinset X', A.mulVec x ≠ 0 := by
  refine ⟨fun j ↦ if j = j₀ then X j \ {0} else X j, fun j ↦ ?_, fun j ↦ ?_, fun x hx hAx ↦ ?_⟩
  · by_cases hj : j = j₀ <;> simp [hj, sdiff_subset]
  · by_cases hj : j = j₀
    · subst hj; simp only [↓reduceIte]
      have hle1 : #(X j \ (X j \ {0})) ≤ #({0} : Finset F) := by
        rw [sdiff_sdiff_right_self]; exact card_le_card inter_subset_right
      exact (show (#(X j \ (X j \ {0})) : ℝ) ≤ 1 by simpa using hle1).trans hsmall
    · simp only [hj, ↓reduceIte, sdiff_self, bot_eq_empty, card_empty, CharP.cast_eq_zero]
      exact zero_le_one.trans hsmall
  · rw [Fintype.mem_piFinset] at hx
    have hxj₀ : x j₀ ≠ 0 := by
      have hm := hx j₀; simp only [↓reduceIte, mem_sdiff, mem_singleton] at hm; exact hm.2
    have h0 := congrFun hAx 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.zero_apply] at h0
    fin_cases j₀ <;> fin_cases j₁ <;> simp_all

/-- **standard Lean axioms `(1, 2)` Uniform Finite-Field Removal**: unconditional proof of
`Matrix.uniform_finiteField_linear_removal` at `(k, m) = (1, 2)` across all `1 × 2` matrices and
all finite fields with explicit `δ = min (ε / 2) (ε ^ 2)`. -/
theorem uniform_finiteField_linear_removal_one_two.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F]
        (A : Matrix (Fin 1) (Fin 2) F) (X : Fin 2 → Finset F),
        (#{x ∈ Fintype.piFinset X | A.mulVec x = 0} : ℝ) ≤
          δ * (Fintype.card F : ℝ) ^ (2 - 1) →
        ∃ X' : Fin 2 → Finset F, (∀ j, X' j ⊆ X j) ∧
          (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card F : ℝ)) ∧
          ∀ x ∈ Fintype.piFinset X', A.mulVec x ≠ 0 := by
  refine ⟨min (ε / 2) (ε ^ 2), lt_min (half_pos hε) (pow_pos hε 2), fun {F} _ _ _ A X hsol ↦ ?_⟩
  rw [show 2 - 1 = 1 from rfl, pow_one] at hsol
  by_cases hsmall : ε * (Fintype.card F : ℝ) < 1
  · have hle :=
      mul_le_mul_of_nonneg_right (min_le_left (ε / 2) (ε ^ 2)) (Nat.cast_nonneg (Fintype.card F))
    simpa only [ne_eq] using exists_subset_of_card_filter_lt_one X hε.le (by linarith)
  · push Not at hsmall
    by_cases ha : A 0 0 = 0
    · by_cases hb : A 0 1 = 0
      · have hall : ((Fintype.piFinset X).filter fun x ↦ A.mulVec x = 0) = Fintype.piFinset X :=
          filter_true_of_mem fun x _ ↦ by
            ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha, hb]
        have h1_le_q : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
          exact_mod_cast le_of_lt Fintype.one_lt_card
        have hprod_le : (#(X 0) : ℝ) * (#(X 1) : ℝ) ≤ (ε * (Fintype.card F : ℝ)) ^ 2 := by
          rw [hall, Fintype.card_piFinset, Fin.prod_univ_two, Nat.cast_mul] at hsol
          have h2 : min (ε / 2) (ε ^ 2) * (Fintype.card F : ℝ) ≤ ε ^ 2 * (Fintype.card F : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
          have hq2 : (Fintype.card F : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by nlinarith
          calc
            (#(X 0) : ℝ) * (#(X 1) : ℝ) ≤ ε ^ 2 * (Fintype.card F : ℝ) := hsol.trans h2
            _ ≤ ε ^ 2 * (Fintype.card F : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hq2 (sq_nonneg ε)
            _ = (ε * (Fintype.card F : ℝ)) ^ 2 := (mul_pow _ _ 2).symm
        have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 2, (#(X j₀) : ℝ) ≤ ε * (Fintype.card F : ℝ) := by
          by_contra! hgt; nlinarith [hgt 0, hgt 1]
        refine ⟨fun j ↦ if j = j₀ then ∅ else X j, fun j ↦ ?_, fun j ↦ ?_, fun x hx _ ↦ ?_⟩
        · by_cases hj : j = j₀ <;> simp [hj]
        · by_cases hj : j = j₀
          · simpa [hj] using hj₀
          · simp only [hj, ↓reduceIte, sdiff_self, bot_eq_empty, card_empty, CharP.cast_eq_zero]
            positivity
        · exact notMem_empty (x j₀) (by simpa using Fintype.mem_piFinset.mp hx j₀)
      · exact exists_subset_remove_zero_fin_two A X hsmall 1 0 ha hb
    · by_cases hb : A 0 1 = 0
      · exact exists_subset_remove_zero_fin_two A X hsmall 0 1 hb ha
      · let c : F := -(A 0 0)⁻¹ * A 0 1
        have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha)) hb
        let img : Finset F := (X 1).image (fun y ↦ c * y)
        refine ⟨fun j ↦ if j = 0 then X 0 \ img else X 1, fun j ↦ ?_, fun j ↦ ?_,
          fun x hx hAx ↦ ?_⟩
        · fin_cases j <;> simp [sdiff_subset]
        · fin_cases j
          · have hinj : Function.Injective (fun z : F ↦ ![z, c⁻¹ * z]) :=
              fun _ _ hz ↦ congrFun hz 0
            have hsub_sol : (X 0 ∩ img).image (fun z : F ↦ ![z, c⁻¹ * z]) ⊆
                (Fintype.piFinset X).filter fun x ↦ A.mulVec x = 0 := by
              intro x hx_im
              rcases mem_image.mp hx_im with ⟨z, hz, rfl⟩
              rcases mem_inter.mp hz with ⟨hz0, hz_img⟩
              rcases mem_image.mp hz_img with ⟨y, hy1, rfl⟩
              have hcy : c⁻¹ * (c * y) = y := inv_mul_cancel_left₀ hc y
              rw [mem_filter, Fintype.mem_piFinset]
              refine ⟨fun j ↦ by fin_cases j <;> simp [hz0, hcy, hy1], ?_⟩
              ext i; fin_cases i
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
                Matrix.cons_val_zero, Matrix.cons_val_one, hcy, Pi.zero_apply, c]
              calc
                A 0 0 * (-(A 0 0)⁻¹ * A 0 1 * y) + A 0 1 * y
                  = -(A 0 0 * (A 0 0)⁻¹) * (A 0 1 * y) + A 0 1 * y := by ring
                _ = 0 := by rw [mul_inv_cancel₀ ha]; ring
            have hcard_le : #(X 0 \ (X 0 \ img)) ≤
                #{x ∈ Fintype.piFinset X | A.mulVec x = 0} := by
              rw [sdiff_sdiff_right_self, ← card_image_of_injective _ hinj]
              exact card_le_card hsub_sol
            have h2 : min (ε / 2) (ε ^ 2) ≤ ε := (min_le_left _ _).trans (half_le_self hε.le)
            simpa using ((Nat.cast_le.mpr hcard_le).trans hsol).trans
              (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
          · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, sdiff_self,
              bot_eq_empty, card_empty, CharP.cast_eq_zero]
            positivity
        · rw [Fintype.mem_piFinset] at hx
          have hx0 : x 0 ∈ X 0 \ img := by simpa using hx 0
          have hx1 : x 1 ∈ X 1 := by simpa using hx 1
          have h0 := congrFun hAx 0
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.zero_apply] at h0
          have hx0_eq : x 0 = c * x 1 := by
            have hmul := congrArg ((A 0 0)⁻¹ * ·) h0
            simp only [mul_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ ha, one_mul] at hmul
            exact (eq_neg_of_add_eq_zero_left hmul).trans (by simp [c, mul_assoc])
          exact (mem_sdiff.mp hx0).2 (hx0_eq ▸ mem_image_of_mem _ hx1)

private lemma card_sdiff_pairDiff_le {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DecidableEq M] (S : Fin 2 → Finset M) :
    #(S 0 \ (S 0 \ S 1)) ≤
      #{x ∈ Fintype.piFinset S | ∀ i : Fin 1,
        ∑ j : Fin 2, (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
          if j = 0 then (1 : R) else -1) i j • x j = 0} := by
  have hinj : Function.Injective (fun g : M ↦ (fun _ : Fin 2 ↦ g)) :=
    fun _ _ h ↦ congrFun h 0
  have hmap : (S 0 ∩ S 1).image (fun g : M ↦ (fun _ : Fin 2 ↦ g)) ⊆
      (Fintype.piFinset S).filter fun x ↦ ∀ i : Fin 1,
        ∑ j : Fin 2, (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
          if j = 0 then (1 : R) else -1) i j • x j = 0 := by
    intro x hx
    rcases mem_image.mp hx with ⟨g, hg, rfl⟩
    rcases mem_inter.mp hg with ⟨hg0, hg1⟩
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun j ↦ by fin_cases j <;> assumption, fun i ↦ ?_⟩
    fin_cases i; simp [Fin.sum_univ_two]
  rw [sdiff_sdiff_right_self, ← card_image_of_injective _ hinj]
  exact card_le_card hmap

/-- **standard Lean axioms Difference-Matrix Removal over `Fin N → F`**: unconditional proof of
`Matrix.fixed_finiteField_linear_removal` for the `1 × 2` difference matrix `(1, -1)` with
explicit `δ = ε`. -/
theorem fixed_finiteField_linear_removal_pairDiff.{u}
    {F : Type u} [Field F] [Fintype F] [DecidableEq F] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (N : ℕ) (S : Fin 2 → Finset (Fin N → F)),
        (#{x ∈ Fintype.piFinset S | ∀ i : Fin 1,
          ∑ j : Fin 2, (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
            if j = 0 then (1 : F) else -1) i j • x j = 0} : ℝ) ≤
          δ * ((Fintype.card F : ℝ) ^ N) ^ (2 - 1) →
        ∃ S' : Fin 2 → Finset (Fin N → F), (∀ j, S' j ⊆ S j) ∧
          (∑ j : Fin 2, (#(S j \ S' j) : ℝ)) ≤ ε * (Fintype.card F : ℝ) ^ N ∧
          ∀ x ∈ Fintype.piFinset S', ∃ i : Fin 1,
            ∑ j : Fin 2, (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
              if j = 0 then (1 : F) else -1) i j • x j ≠ 0 := by
  refine ⟨ε, hε, fun N S hsol ↦ ⟨fun j ↦ if j = 0 then S 0 \ S 1 else S 1,
    fun j ↦ by fin_cases j <;> simp [sdiff_subset], ?_, fun x hx ↦ ⟨0, fun hzero ↦ ?_⟩⟩⟩
  · have hsum : (∑ j : Fin 2, (#(S j \ (if j = 0 then S 0 \ S 1 else S 1)) : ℝ)) =
        (#(S 0 \ (S 0 \ S 1)) : ℝ) := by simp [Fin.sum_univ_two]
    rw [hsum]
    simpa using (Nat.cast_le.mpr (card_sdiff_pairDiff_le (R := F) S)).trans hsol
  · rw [Fintype.mem_piFinset] at hx
    have hx0 : x 0 ∈ S 0 \ S 1 := by simpa using hx 0
    have hx1 : x 1 ∈ S 1 := by simpa using hx 1
    have heq : x 0 - x 1 = 0 := by simpa [Fin.sum_univ_two, sub_eq_add_neg] using hzero
    exact (mem_sdiff.mp hx0).2 (sub_eq_zero.mp heq ▸ hx1)

/-- **standard Lean axioms Zero-Row Abelian Removal (`k = 0`)**: unconditional proof of
`Matrix.abelian_linear_removal` for any `0 × m` integer matrix with explicit
`δ = min (1 / 2) (ε ^ m)`. -/
theorem abelian_linear_removal_zero_rows.{u} {m : ℕ} (A : Matrix (Fin 0) (Fin m) ℤ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
        (X : Fin m → Finset G),
        (#{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
          δ * (Fintype.card G : ℝ) ^ ((m : ℤ) - (0 : ℤ)) →
        ∃ X' : Fin m → Finset G, (∀ j, X' j ⊆ X j) ∧
          (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card G : ℝ)) ∧
          ∀ x ∈ Fintype.piFinset X', ∃ i, ∑ j, A i j • x j ≠ 0 := by
  refine ⟨min (1 / 2) (ε ^ m), lt_min (by norm_num) (pow_pos hε m), fun {G} _ _ _ X hsol ↦ ?_⟩
  have hall : ((Fintype.piFinset X).filter fun x ↦ ∀ i : Fin 0, ∑ j, A i j • x j = 0) =
      Fintype.piFinset X :=
    filter_true_of_mem fun _ _ i ↦ Fin.elim0 i
  rw [hall, Fintype.card_piFinset] at hsol
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [univ_eq_empty, prod_empty, Nat.cast_one, CharP.cast_eq_zero, sub_zero, zpow_zero,
      mul_one] at hsol
    linarith [min_le_left (1 / 2) (ε ^ 0)]
  · simp only [sub_zero, zpow_natCast, Nat.cast_prod] at hsol
    have hprod_le : (∏ j : Fin m, (#(X j) : ℝ)) ≤ ∏ _ : Fin m, (ε * (Fintype.card G : ℝ)) := by
      calc
        (∏ j : Fin m, (#(X j) : ℝ)) ≤ ε ^ m * (Fintype.card G : ℝ) ^ m :=
          hsol.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
        _ = (ε * (Fintype.card G : ℝ)) ^ m := (mul_pow _ _ m).symm
        _ = ∏ _ : Fin m, (ε * (Fintype.card G : ℝ)) := by simp
    have hex : ∃ j₀ : Fin m, (#(X j₀) : ℝ) ≤ ε * (Fintype.card G : ℝ) := by
      by_contra h_all
      push Not at h_all
      let j₀ : Fin m := ⟨0, hm_pos⟩
      have hc : 0 < ε * (Fintype.card G : ℝ) :=
        mul_pos hε (by exact_mod_cast Fintype.card_pos (α := G))
      have hp_pos : 0 < ∏ _ ∈ univ.erase j₀, (ε * (Fintype.card G : ℝ)) := prod_pos fun _ _ ↦ hc
      have hp_le : (∏ _ ∈ univ.erase j₀, (ε * (Fintype.card G : ℝ))) ≤
          ∏ j ∈ univ.erase j₀, (#(X j) : ℝ) := by gcongr with j _; exact (h_all j).le
      have h1 := (mul_prod_erase univ (fun _ : Fin m ↦ ε * (Fintype.card G : ℝ))
        (mem_univ j₀)).symm
      have h2 := (mul_prod_erase univ (fun j : Fin m ↦ (#(X j) : ℝ)) (mem_univ j₀)).symm
      have hj₀_lt := h_all j₀
      nlinarith
    rcases hex with ⟨j₀, hj₀⟩
    refine ⟨fun j ↦ if j = j₀ then ∅ else X j, fun j ↦ ?_, fun j ↦ ?_, fun x hx ↦ ?_⟩
    · by_cases hj : j = j₀ <;> simp [hj]
    · by_cases hj : j = j₀
      · simpa [hj] using hj₀
      · simp only [hj, ↓reduceIte, sdiff_self, bot_eq_empty, card_empty, CharP.cast_eq_zero]
        positivity
    · exact absurd (by simpa using Fintype.mem_piFinset.mp hx j₀) (notMem_empty (x j₀))

/-- **standard Lean axioms Square Abelian Removal (`m = k`)**: taking `δ = 1 / 2` forces zero
solutions, so
`X' = X` satisfies all removal requirements without deleting any elements. -/
theorem abelian_linear_removal_of_cols_eq_rows.{u} {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
        (X : Fin k → Finset G),
        (#{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
          δ * (Fintype.card G : ℝ) ^ ((k : ℤ) - (k : ℤ)) →
        ∃ X' : Fin k → Finset G, (∀ j, X' j ⊆ X j) ∧
          (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card G : ℝ)) ∧
          ∀ x ∈ Fintype.piFinset X', ∃ i, ∑ j, A i j • x j ≠ 0 := by
  refine ⟨1 / 2, by norm_num, fun {G} _ _ _ X hsol ↦ ?_⟩
  rw [sub_self, zpow_zero, mul_one] at hsol
  obtain ⟨X', hX'sub, hX'card, hX'no⟩ :=
    exists_subset_of_card_filter_lt_one X hε.le (hsol.trans_lt (by norm_num))
  exact ⟨X', hX'sub, hX'card, fun x hx ↦ not_forall.mp (hX'no x hx)⟩

/-- **standard Lean axioms Difference-Matrix Abelian Removal**: unconditional proof of
`Matrix.abelian_linear_removal` for the `1 × 2` integer difference matrix `(1, -1)` across all
finite abelian groups with explicit `δ = ε`. -/
theorem abelian_linear_removal_pairDiff.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
        (X : Fin 2 → Finset G),
        (#{x ∈ Fintype.piFinset X | ∀ i : Fin 1,
          ∑ j : Fin 2, (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
            if j = 0 then (1 : ℤ) else -1) i j • x j = 0} : ℝ) ≤
          δ * (Fintype.card G : ℝ) ^ ((2 : ℤ) - (1 : ℤ)) →
        ∃ X' : Fin 2 → Finset G, (∀ j, X' j ⊆ X j) ∧
          (∀ j, (#(X j \ X' j) : ℝ) ≤ ε * (Fintype.card G : ℝ)) ∧
          ∀ x ∈ Fintype.piFinset X', ∃ i : Fin 1,
            ∑ j : Fin 2, (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
              if j = 0 then (1 : ℤ) else -1) i j • x j ≠ 0 := by
  refine ⟨ε, hε, fun {G} _ _ _ X hsol ↦ ?_⟩
  rw [show (2 : ℤ) - (1 : ℤ) = 1 by norm_num, zpow_one] at hsol
  refine ⟨fun j ↦ if j = 0 then X 0 \ X 1 else X 1,
    fun j ↦ by fin_cases j <;> simp [sdiff_subset], fun j ↦ ?_, fun x hx ↦ ⟨0, fun hzero ↦ ?_⟩⟩
  · fin_cases j
    · simpa using (Nat.cast_le.mpr (card_sdiff_pairDiff_le (R := ℤ) X)).trans hsol
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, sdiff_self, bot_eq_empty,
        card_empty, CharP.cast_eq_zero]
      positivity
  · rw [Fintype.mem_piFinset] at hx
    have hx0 : x 0 ∈ X 0 \ X 1 := by simpa using hx 0
    have hx1 : x 1 ∈ X 1 := by simpa using hx 1
    have heq : x 0 - x 1 = 0 := by simpa [Fin.sum_univ_two, sub_eq_add_neg] using hzero
    exact (mem_sdiff.mp hx0).2 (sub_eq_zero.mp heq ▸ hx1)

/-! ### Sharpness (under standard Lean axioms) and hypothesis-necessity counterexamples -/

/-- **Sharpness of `0 < ε` in Finite-Field Linear-System Removal**: for every `k < m` and every
`δ > 0`, there exists a prime field `ZMod p` such that every `k × m` matrix `A` over `ZMod p`
admits a family `X : Fin m → Finset (ZMod p)` with at most `δ * |ZMod p| ^ (m - k)` solutions
that still contains a solution (refuting zero-deletion removal for every `δ > 0`). -/
theorem not_uniform_finiteField_linear_removal_zero_eps {k m : ℕ} (hkm : k < m)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      ∀ A : Matrix (Fin k) (Fin m) (ZMod p),
        ∃ X : Fin m → Finset (ZMod p),
          (#{x ∈ Fintype.piFinset X | A.mulVec x = 0} : ℝ) ≤
            δ * (Fintype.card (ZMod p) : ℝ) ^ (m - k) ∧
          ∃ x ∈ Fintype.piFinset X, A.mulVec x = 0 := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (⌈(1 : ℝ) / δ⌉₊ + 2)
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, ⟨hp⟩, fun A ↦ ⟨fun _ ↦ {0}, ?_, 0, Fintype.mem_piFinset.mpr fun _ ↦
    mem_singleton_self 0, A.mulVec_zero⟩⟩
  have hle_card : #{x ∈ Fintype.piFinset (fun _ : Fin m ↦ ({0} : Finset (ZMod p))) |
      A.mulVec x = 0} ≤ 1 := by
    calc
      #{x ∈ Fintype.piFinset (fun _ : Fin m ↦ ({0} : Finset (ZMod p))) | A.mulVec x = 0}
        ≤ #(Fintype.piFinset (fun _ : Fin m ↦ ({0} : Finset (ZMod p)))) := card_filter_le _ _
      _ = 1 := by simp
  rw [ZMod.card]
  exact (by exact_mod_cast hle_card : _ ≤ (1 : ℝ)).trans
    (one_le_mul_prime_pow (by omega) hδ hp hp_ge)

/-- **Sharpness of `0 < ε` in Abelian-Group Linear-System Removal**: for every `k < m`, every
integer matrix `A : Matrix (Fin k) (Fin m) ℤ` with `A.minorGcd ≠ 0`, and every `δ > 0`, there
exist a prime `p` coprime to `A.minorGcd.natAbs` and a family `X : Fin m → Finset (ZMod p)` with
at most `δ * |ZMod p| ^ ((m : ℤ) - (k : ℤ))` solutions that still contains a solution (refuting
zero-deletion removal for every `δ > 0`). -/
theorem not_abelian_linear_removal_zero_eps {k m : ℕ} (hkm : k < m)
    (A : Matrix (Fin k) (Fin m) ℤ) (hA : A.minorGcd ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (X : Fin m → Finset (ZMod p)),
      Nat.Coprime (Fintype.card (ZMod p)) A.minorGcd.natAbs ∧
      (#{x ∈ Fintype.piFinset X | ∀ i, ∑ j, A i j • x j = 0} : ℝ) ≤
        δ * (Fintype.card (ZMod p) : ℝ) ^ ((m : ℤ) - (k : ℤ)) ∧
      ∃ x ∈ Fintype.piFinset X, ∀ i, ∑ j, A i j • x j = 0 := by
  obtain ⟨p, hp_ge, hp⟩ :=
    Nat.exists_infinite_primes (max (A.minorGcd.natAbs + 1) (⌈(1 : ℝ) / δ⌉₊ + 2))
  have : Fact p.Prime := ⟨hp⟩
  have hcop : Nat.Coprime (Fintype.card (ZMod p)) A.minorGcd.natAbs := by
    rw [ZMod.card, hp.coprime_iff_not_dvd]
    intro hdvd
    have hle : p ≤ A.minorGcd.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hA) hdvd
    have hlt : A.minorGcd.natAbs < p :=
      lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hp_ge)
    omega
  refine ⟨p, ⟨hp⟩, fun _ ↦ {0}, hcop, ?_, 0,
    Fintype.mem_piFinset.mpr fun _ ↦ mem_singleton_self 0, fun _ ↦ by simp⟩
  have hle_card : #{x ∈ Fintype.piFinset (fun _ : Fin m ↦ ({0} : Finset (ZMod p))) |
      ∀ i, ∑ j, A i j • x j = 0} ≤ 1 := by
    calc
      #{x ∈ Fintype.piFinset (fun _ : Fin m ↦ ({0} : Finset (ZMod p))) |
          ∀ i, ∑ j, A i j • x j = 0}
        ≤ #(Fintype.piFinset (fun _ : Fin m ↦ ({0} : Finset (ZMod p)))) := card_filter_le _ _
      _ = 1 := by simp
  rw [ZMod.card, ← Nat.cast_sub hkm.le, zpow_natCast]
  exact (by exact_mod_cast hle_card : _ ≤ (1 : ℝ)).trans
    (one_le_mul_prime_pow (by omega) hδ hp ((le_max_right _ _).trans hp_ge))

end Matrix

namespace AddCommGroup

/-- **Sharpness of `Odd (Fintype.card G)` in Varnavides Injective 3-AP Counting**: in every
elementary abelian `2`-group `Fin n → ZMod 2`, any solution to `x 0 - (2 : ℤ) • x 1 + x 2 = 0`
satisfies `x 0 = x 2`, so every subset `Y` (including `Finset.univ` of density `1` and size
`2 ^ n`) contains zero injective three-term arithmetic progressions. -/
theorem no_inj_threeAP_zmod_two (n : ℕ) (Y : Finset (Fin n → ZMod 2)) :
    #{x ∈ Fintype.piFinset fun _ : Fin 3 ↦ Y |
      Function.Injective x ∧ x 0 - (2 : ℤ) • x 1 + x 2 = 0} = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro x hx
  rcases (mem_filter.mp hx).2 with ⟨hinj, heq⟩
  have h02 : x 0 = x 2 := by
    funext j
    have hj := congrFun heq j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at hj
    have h2 : ((2 : ℤ) • x 1 j) = 0 := by
      have : (2 : ZMod 2) = 0 := rfl
      rw [zsmul_eq_mul, Int.cast_ofNat, this, zero_mul]
    rw [h2, sub_zero] at hj
    have hneg : x 0 j = -x 2 j := eq_neg_of_add_eq_zero_left hj
    have hself : (-x 2 j : ZMod 2) = x 2 j := by
      generalize x 2 j = a; fin_cases a <;> rfl
    exact hneg.trans hself
  exact absurd (hinj h02) (by decide)

end AddCommGroup
