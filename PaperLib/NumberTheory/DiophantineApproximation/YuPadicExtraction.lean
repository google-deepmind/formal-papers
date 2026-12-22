/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicDeriv
public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicLength
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Regular.RegularSequence

import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Regular-Sequence Extraction and Graded Local Length for Yu's Theorem

This module provides the extraction and local-length machinery for Yu's multiplicity estimate:

1. `yuEvalOrigin` and `yuDerivs`: origin evaluation and commuting derivations on `YuCoordRing k Λ₀`.
2. `exists_regular_seq_and_prime`: Cohen–Macaulay regular-sequence induction with linear prime
   avoidance, extracting a weakly regular sequence `g : Fin j → V₁` and a minimal prime `P` of
   height `j` whose translates `P_s = τ_{-s}(P)` satisfy mixed-order vanishing.
3. `linearIndependent_yuDerivs_resField` and `exists_jacobian_submatrix`: full-rank Jacobian
   extraction modulo `P`.
4. `homogenizeIdeal_mem_minimalPrimes`, `length_homogenizeIdeal_ge_prod`, and
   `length_homogenizeIdeal_ge_prod_weighted`: transferring minimal primes and mixed-order local
   length lower bounds directly into `YuGradedRing k Λ₀ L₀ Ω`.
-/

@[expose] public section

namespace NumberField.YuPadic

section OriginAndDerivs

variable {k : Type*} [Field k] {n : ℕ} {Λ₀ : Submodule ℤ (Fin n → ℤ)}

/-- Evaluation at the origin `(0, 1) ∈ G_a × G_m^r` on `YuCoordRing k Λ₀`: sends `X ↦ 0` and
`e^x ↦ 1`. -/
noncomputable def yuEvalOrigin : YuCoordRing k Λ₀ →ₐ[k] k :=
  (AddMonoidAlgebra.lift k k Λ₀ (1 : Multiplicative Λ₀ →* k)).comp
    ((Polynomial.aeval (0 : AddMonoidAlgebra k Λ₀)).restrictScalars k)

@[simp]
theorem yuEvalOrigin_coordX : yuEvalOrigin (coordX : YuCoordRing k Λ₀) = 0 := by
  simp [yuEvalOrigin, coordX]

@[simp]
theorem yuEvalOrigin_coordExp (x : Λ₀) : yuEvalOrigin (coordExp x : YuCoordRing k Λ₀) = 1 := by
  simp [yuEvalOrigin, coordExp, AddMonoidAlgebra.lift_single]

@[simp]
theorem yuEvalOrigin_coordMon (ℓ : ℕ) (x : Λ₀) :
    yuEvalOrigin (coordMon ℓ x : YuCoordRing k Λ₀) = if ℓ = 0 then 1 else 0 := by
  rw [← coordX_pow_mul_coordExp, map_mul, map_pow, yuEvalOrigin_coordX, yuEvalOrigin_coordExp,
    mul_one]
  by_cases hℓ : ℓ = 0
  · subst hℓ; simp
  · simp [hℓ, zero_pow hℓ]

/-- The `(m + 1)`-tuple of commuting derivations `(∂_X, D_{w_0}, …, D_{w_{m-1}})` on
`YuCoordRing k Λ₀`. -/
noncomputable def yuDerivs {m : ℕ} (w : Fin m → (Λ₀ →+ k)) :
    Fin (m + 1) → Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀) :=
  Fin.cons coordDerivX (fun i ↦ coordDerivWeight (w i))

@[simp]
theorem yuDerivs_zero {m : ℕ} (w : Fin m → (Λ₀ →+ k)) :
    yuDerivs w 0 = coordDerivX := rfl

@[simp]
theorem yuDerivs_succ {m : ℕ} (w : Fin m → (Λ₀ →+ k)) (i : Fin m) :
    yuDerivs w i.succ = coordDerivWeight (w i) := rfl

theorem yuDerivs_comm {m : ℕ} (w : Fin m → (Λ₀ →+ k)) (i j : Fin (m + 1))
    (f : YuCoordRing k Λ₀) :
    yuDerivs w i (yuDerivs w j f) = yuDerivs w j (yuDerivs w i f) := by
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · rfl
  · exact coordDerivX_comm_coordDerivWeight (w j') f
  · exact (coordDerivX_comm_coordDerivWeight (w i') f).symm
  · exact coordDerivWeight_comm (w i') (w j') f

theorem yuDerivs_mapsTo_degOne {m : ℕ} (w : Fin m → (Λ₀ →+ k))
    (L₀ : ℕ) (Ω : Set (Fin n → ℤ)) (i : Fin (m + 1)) :
    ∀ f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω, yuDerivs w i f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω := by
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · exact coordDerivX_mapsTo_degOne L₀ Ω
  · exact coordDerivWeight_mapsTo_degOne (w i') L₀ Ω

theorem coordTranslate_comm_yuDerivs {m : ℕ} (w : Fin m → (Λ₀ →+ k))
    (χ : Multiplicative Λ₀ →* kˣ) (s : ℤ) (i : Fin (m + 1)) (f : YuCoordRing k Λ₀) :
    coordTranslate χ s (yuDerivs w i f) = yuDerivs w i (coordTranslate χ s f) := by
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · exact coordTranslate_comm_coordDerivX χ s f
  · exact coordTranslate_comm_coordDerivWeight χ s (w i') f

end OriginAndDerivs

section IterDerivHelpers

private theorem iterDeriv_comm_powDeriv {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {t : ℕ} (D : Fin t → Derivation k R R) (E : Derivation k R R)
    (hcomm : ∀ i x, D i (E x) = E (D i x)) (α : Fin t → ℕ) (m : ℕ) (x : R) :
    iterDeriv D α (powDeriv E m x) = powDeriv E m (iterDeriv D α x) := by
  induction t generalizing x with
  | zero => rw [Subsingleton.elim α 0, iterDeriv_zero, iterDeriv_zero]
  | succ t ih =>
    rw [iterDeriv_succ, iterDeriv_succ,
      powDeriv_comm (hcomm (Fin.last t)) (α (Fin.last t)) m x,
      ih (fun i ↦ D i.castSucc) (fun i y ↦ hcomm i.castSucc y) (fun i ↦ α i.castSucc)]

private theorem iterDeriv_add {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {t : ℕ} (D : Fin t → Derivation k R R) (hcomm : ∀ i j x, D i (D j x) = D j (D i x))
    (α β : Fin t → ℕ) (x : R) :
    iterDeriv D α (iterDeriv D β x) = iterDeriv D (α + β) x := by
  induction t generalizing x with
  | zero =>
    rw [Subsingleton.elim α 0, Subsingleton.elim β 0, add_zero, iterDeriv_zero, iterDeriv_zero]
  | succ t ih =>
    rw [iterDeriv_succ, iterDeriv_succ, iterDeriv_succ,
      ← iterDeriv_comm_powDeriv (fun i ↦ D i.castSucc) (D (Fin.last t))
        (fun i y ↦ hcomm i.castSucc (Fin.last t) y),
      ih (fun i ↦ D i.castSucc) (fun i j y ↦ hcomm i.castSucc j.castSucc y)
        (fun i ↦ α i.castSucc) (fun i ↦ β i.castSucc),
      ← powDeriv_add]
    rfl

private theorem iterDeriv_single {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {t : ℕ} (D : Fin t → Derivation k R R) (j : Fin t) (m : ℕ) (x : R) :
    iterDeriv D (Pi.single j m) x = powDeriv (D j) m x := by
  induction t generalizing x with
  | zero => exact j.elim0
  | succ t ih =>
    rw [iterDeriv_succ]
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [Pi.single_eq_same]
      have h0 : (fun i : Fin t ↦ (Pi.single (Fin.last t) m : Fin (t + 1) → ℕ) i.castSucc) = 0 := by
        ext i; exact Pi.single_eq_of_ne (Fin.castSucc_ne_last i) _
      rw [h0, iterDeriv_zero]
    · have hlast : (Pi.single j'.castSucc m : Fin (t + 1) → ℕ) (Fin.last t) = 0 :=
        Pi.single_eq_of_ne (Fin.castSucc_ne_last j').symm _
      rw [hlast, powDeriv_zero]
      have hcast : (fun i : Fin t ↦ (Pi.single j'.castSucc m : Fin (t + 1) → ℕ) i.castSucc) =
          Pi.single j' m := by
        ext i
        by_cases h : i = j'
        · subst h; simp
        · have hne : i.castSucc ≠ j'.castSucc := fun heq ↦ h (Fin.castSucc_injective _ heq)
          simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
      rw [hcast]
      exact ih (fun i ↦ D i.castSucc) j' x

theorem iterDeriv_comp_embedding {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {t m : ℕ} (D : Fin m → Derivation k R R) (hcomm : ∀ i j x, D i (D j x) = D j (D i x))
    (σ : Fin t ↪ Fin m) (α : Fin t → ℕ) (x : R) :
    ∃ β : Fin m → ℕ, (∑ j, β j) = ∑ i, α i ∧ iterDeriv (fun i ↦ D (σ i)) α x = iterDeriv D β x := by
  induction t generalizing x with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    rw [Subsingleton.elim α 0, iterDeriv_zero, iterDeriv_zero]
  | succ t ih =>
    obtain ⟨β', hsum', hiter'⟩ := ih (Fin.castSuccEmb.trans σ) (fun i ↦ α i.castSucc)
      (powDeriv (D (σ (Fin.last t))) (α (Fin.last t)) x)
    simp only [Function.Embedding.trans_apply, Fin.castSuccEmb_apply] at hiter'
    refine ⟨β' + Pi.single (σ (Fin.last t)) (α (Fin.last t)), ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc, ← hsum']
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single']
      simp
    · rw [iterDeriv_succ, hiter', ← iterDeriv_single D (σ (Fin.last t)) (α (Fin.last t)) x,
        iterDeriv_add D hcomm]

private theorem iterDeriv_mem_submodule {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {t : ℕ} (D : Fin t → Derivation k R R) (M : Submodule k R)
    (hM : ∀ i, ∀ x ∈ M, D i x ∈ M) (α : Fin t → ℕ) {x : R} (hx : x ∈ M) :
    iterDeriv D α x ∈ M := by
  induction t generalizing x with
  | zero => rwa [Subsingleton.elim α 0, iterDeriv_zero]
  | succ t ih =>
    rw [iterDeriv_succ]
    refine ih (fun i ↦ D i.castSucc) (fun i ↦ hM i.castSucc) (fun i ↦ α i.castSucc) ?_
    have hpow : ∀ (m : ℕ), powDeriv (D (Fin.last t)) m x ∈ M := by
      intro m
      induction m with
      | zero => exact hx
      | succ m ihm => rw [powDeriv_succ]; exact hM (Fin.last t) _ ihm
    exact hpow (α (Fin.last t))

theorem deriv_aeval {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) (b : R) (f : Polynomial k) :
    D (Polynomial.aeval b f) = Polynomial.aeval b f.derivative * D b := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, add_mul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      D.leibniz, D.map_algebraMap, smul_zero, add_zero, D.leibniz_pow, smul_eq_mul,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

end IterDerivHelpers

section RegularSequenceExtraction

variable {k : Type*} [Field k] [CharZero k] {n : ℕ} {Λ₀ : Submodule ℤ (Fin n → ℤ)}

/-- Linear prime avoidance over a characteristic-zero field: if a `k`-subspace `W` is not
contained in any ideal from a finite set `S`, then `W` contains an element outside `⋃ P ∈ S, P`. -/
private theorem exists_mem_notMem_finset_ideals {B : Type*} [CommRing B] [Algebra k B]
    (W : Submodule k B) (S : Finset (Ideal B))
    (hnot : ∀ P ∈ S, ¬ ((W : Set B) ⊆ P)) :
    ∃ g ∈ W, ∀ P ∈ S, g ∉ P := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, W.zero_mem, by simp⟩
  | @insert P S hPS ih =>
    obtain ⟨x, hxW, hxP⟩ : ∃ x ∈ W, x ∉ P := by
      have h := hnot P (Finset.mem_insert_self P S)
      exact Set.not_subset.mp h
    obtain ⟨y, hyW, hyS⟩ := ih (fun Q hQ ↦ hnot Q (Finset.mem_insert_of_mem hQ))
    by_cases hyP : y ∈ P
    · -- For each `Q ∈ S`, at most one `c : ℕ` satisfies `x + (c : k) • y ∈ Q`.
      have huniq : ∀ Q ∈ S, ∀ c₁ c₂ : ℕ,
          x + (c₁ : k) • y ∈ Q → x + (c₂ : k) • y ∈ Q → c₁ = c₂ := by
        intro Q hQ c₁ c₂ h1 h2
        by_contra hne
        have hsub : ((c₁ : k) - (c₂ : k)) • y ∈ Q := by
          have h := Q.sub_mem h1 h2
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at h
        have hne_k : (c₁ : k) - (c₂ : k) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
        have hyQ : y ∈ Q := by
          have h := Q.mul_mem_left (algebraMap k B ((c₁ : k) - (c₂ : k))⁻¹) hsub
          rwa [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne_k, map_one,
            one_mul] at h
        exact hyS Q hQ hyQ
      let bad : Finset ℕ := S.biUnion fun Q ↦
        if h : ∃ c : ℕ, x + (c : k) • y ∈ Q then {Classical.choose h} else ∅
      have hnot_bad : ∃ c : ℕ, c ∉ bad :=
        ⟨bad.sup id + 1, fun hmem ↦ by
          have hle : bad.sup id + 1 ≤ bad.sup id := Finset.le_sup (f := id) hmem
          omega⟩
      obtain ⟨c, hc⟩ := hnot_bad
      refine ⟨x + (c : k) • y, W.add_mem hxW (W.smul_mem _ hyW), fun Q hQ ↦ ?_⟩
      rcases Finset.mem_insert.mp hQ with rfl | hQS
      · intro hmem
        have hcy : (c : k) • y ∈ Q := by
          rw [Algebra.smul_def]
          exact Q.mul_mem_left _ hyP
        have hxmem : x ∈ Q := by
          have h := Q.sub_mem hmem hcy
          simpa using h
        exact hxP hxmem
      · intro hmem
        have hex : ∃ c' : ℕ, x + (c' : k) • y ∈ Q := ⟨c, hmem⟩
        have heq : c = Classical.choose hex := huniq Q hQS c _ hmem (Classical.choose_spec hex)
        apply hc
        refine Finset.mem_biUnion.mpr ⟨Q, hQS, ?_⟩
        simp [hex, heq]
    · exact ⟨y, hyW, fun Q hQ ↦ by
        rcases Finset.mem_insert.mp hQ with rfl | hQS
        · exact hyP
        · exact hyS Q hQS⟩

private theorem isWeaklyRegular_append_singleton {R : Type*} [CommRing R]
    {rs : List R} (hreg : RingTheory.Sequence.IsWeaklyRegular R rs) {g : R}
    (hg : IsSMulRegular (R ⧸ Ideal.ofList rs) g) :
    RingTheory.Sequence.IsWeaklyRegular R (rs ++ [g]) := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff]
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hilt : i < rs.length
  · have htake : (rs ++ [g]).take i = rs.take i := by
      rw [List.take_append_of_le_length hilt.le]
    have hget : (rs ++ [g])[i] = rs[i] := List.getElem_append_left hilt
    rw [htake, hget]
    exact hreg.regular_mod_prev i hilt
  · have hieq : i = rs.length := by omega
    subst hieq
    have htake : (rs ++ [g]).take rs.length = rs := by simp
    have hget : (rs ++ [g])[rs.length] = g := by simp
    rw [htake, hget]
    have heq : Ideal.ofList rs • (⊤ : Submodule R R) = Ideal.ofList rs := by
      rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
      rfl
    rw [heq]
    exact hg

/-- Regular-sequence induction in `YuCoordRing k Λ₀`: given a nonzero `F ∈ V₁` whose derivatives
up to order `(r + 1) * T'` at translates `0 ≤ t ≤ (r + 1) * S'` all vanish at `(0, 1)`, extracts a
stopping height `1 ≤ j ≤ r + 1`, a weakly regular sequence `g : Fin j → V₁`, and a minimal prime
`P` of `Ideal.ofList (List.ofFn g)` of height `j` such that at every translate `P_s = τ_{-s}(P)`
(`0 ≤ s ≤ S'`), `g i` vanishes to order `≤ (j - i) * T'` along `yuDerivs w`. -/
theorem exists_regular_seq_and_prime
    {m : ℕ} (hm : m + 1 = Module.finrank ℤ Λ₀)
    {L₀ : ℕ} {Ω : Set (Fin n → ℤ)}
    (χ : Multiplicative Λ₀ →* kˣ) (w : Fin m → (Λ₀ →+ k))
    {S' T' : ℕ} {F : YuCoordRing k Λ₀} (hF0 : F ≠ 0)
    (hFV : F ∈ yuDegOneSubmodule k Λ₀ L₀ Ω)
    (hvan : ∀ (t : ℕ) (α : Fin (m + 1) → ℕ), t ≤ (m + 2) * S' → (∑ i, α i) ≤ (m + 2) * T' →
      yuEvalOrigin (coordTranslate χ (t : ℤ) (iterDeriv (yuDerivs w) α F)) = 0) :
    ∃ (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ m + 2) (g : Fin j → YuCoordRing k Λ₀)
      (P : Ideal (YuCoordRing k Λ₀)) (_ : P.IsPrime),
      (∀ i, g i ∈ yuDegOneSubmodule k Λ₀ L₀ Ω) ∧
      RingTheory.Sequence.IsWeaklyRegular (YuCoordRing k Λ₀) (List.ofFn g) ∧
      P ∈ (Ideal.ofList (List.ofFn g)).minimalPrimes ∧
      P.height = (j : ℕ∞) ∧
      (∀ (s : ℕ), s ≤ S' → ∀ (i : Fin j) (α : Fin (m + 1) → ℕ),
        (∑ u, α u) ≤ (j - i.val) * T' →
        iterDeriv (yuDerivs w) α (g i) ∈ P.map (coordTranslate χ (-(s : ℤ))).toRingHom) := by
  classical
  let B := YuCoordRing k Λ₀
  let _ : IsDomain B := isDomain_yuCoordRing
  let _ : IsNoetherianRing B := isNoetherianRing_yuCoordRing
  let D := yuDerivs w
  let m₀ : Ideal B := RingHom.ker yuEvalOrigin.toRingHom
  have hm₀_prime : m₀.IsPrime := RingHom.ker_isPrime _
  -- Define `W s` as the `k`-span of translates `0 ≤ t ≤ s * S'` and derivatives `∑ α ≤ s * T'`.
  let W : ℕ → Submodule k B := fun step ↦ Submodule.span k
    { x : B | ∃ (t : ℕ) (α : Fin (m + 1) → ℕ), t ≤ step * S' ∧ (∑ u, α u) ≤ step * T' ∧
      x = coordTranslate χ (t : ℤ) (iterDeriv D α F) }
  have hW_le_V1 : ∀ step, W step ≤ yuDegOneSubmodule k Λ₀ L₀ Ω := by
    intro step
    rw [Submodule.span_le]
    rintro _ ⟨t, α, _, _, rfl⟩
    exact coordTranslate_mapsTo_degOne χ (t : ℤ) L₀ Ω _
      (iterDeriv_mem_submodule D (yuDegOneSubmodule k Λ₀ L₀ Ω)
        (yuDerivs_mapsTo_degOne w L₀ Ω) α hFV)
  have hW_le_m₀ : ∀ step, step ≤ m + 2 → (W step : Set B) ⊆ m₀ := by
    intro step hstep
    change W step ≤ m₀.restrictScalars k
    rw [Submodule.span_le]
    rintro _ ⟨t, α, ht, hα, rfl⟩
    change yuEvalOrigin (coordTranslate χ (t : ℤ) (iterDeriv D α F)) = 0
    exact hvan t α (ht.trans (Nat.mul_le_mul_right S' hstep))
      (hα.trans (Nat.mul_le_mul_right T' hstep))
  have hW_shift : ∀ step₁ step₂ g, g ∈ W step₁ → ∀ (s : ℕ) (α : Fin (m + 1) → ℕ),
      s ≤ step₂ * S' → (∑ u, α u) ≤ step₂ * T' →
      coordTranslate χ (s : ℤ) (iterDeriv D α g) ∈ W (step₁ + step₂) := by
    intro step₁ step₂ g hg s α hs hα
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, map_add]; exact (W _).add_mem hx hy)
      (fun a x _ hx ↦ by rw [map_smul, map_smul]; exact (W _).smul_mem a hx) hg
    rintro _ ⟨t, β, ht, hβ, rfl⟩
    have hcomm : iterDeriv D α (coordTranslate χ (t : ℤ) (iterDeriv D β F)) =
        coordTranslate χ (t : ℤ) (iterDeriv D α (iterDeriv D β F)) :=
      iterDeriv_map_of_comm (coordTranslate χ (t : ℤ)).toAlgHom D D
        (fun i y ↦ (coordTranslate_comm_yuDerivs w χ (t : ℤ) i y).symm) α (iterDeriv D β F)
    have htr : coordTranslate χ (s : ℤ)
        (iterDeriv D α (coordTranslate χ (t : ℤ) (iterDeriv D β F))) =
        coordTranslate χ (((s + t : ℕ) : ℤ)) (iterDeriv D (α + β) F) := by
      rw [hcomm]
      change ((coordTranslate χ (t : ℤ)).trans (coordTranslate χ (s : ℤ)))
        (iterDeriv D α (iterDeriv D β F)) = _
      rw [coordTranslate_trans, iterDeriv_add D (yuDerivs_comm w), add_comm (t : ℤ), Nat.cast_add]
    rw [htr]
    refine Submodule.subset_span ⟨s + t, α + β, ?_, ?_, rfl⟩
    · rw [add_mul]; omega
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
      rw [add_mul]; omega
  -- Helper: build a regular sequence of length `k` or terminate earlier.
  let Goal : Prop := ∃ (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ m + 2) (g : Fin j → B)
      (P : Ideal B) (_ : P.IsPrime),
      (∀ i, g i ∈ yuDegOneSubmodule k Λ₀ L₀ Ω) ∧
      RingTheory.Sequence.IsWeaklyRegular B (List.ofFn g) ∧
      P ∈ (Ideal.ofList (List.ofFn g)).minimalPrimes ∧
      P.height = (j : ℕ∞) ∧
      (∀ (s : ℕ), s ≤ S' → ∀ (i : Fin j) (α : Fin (m + 1) → ℕ),
        (∑ u, α u) ≤ (j - i.val) * T' →
        iterDeriv D α (g i) ∈ P.map (coordTranslate χ (-(s : ℤ))).toRingHom)
  have hfinish : ∀ (j : ℕ), 1 ≤ j → j ≤ m + 2 → ∀ (g : Fin j → B),
      (∀ i, g i ∈ W i.val) →
      RingTheory.Sequence.IsWeaklyRegular B (List.ofFn g) →
      ∀ (P : Ideal B), P ∈ (Ideal.ofList (List.ofFn g)).minimalPrimes →
      (W j : Set B) ⊆ P → Goal := by
    intro j hj1 hj2 g hgW hreg P hPmin hWP
    have hPprime : P.IsPrime := hPmin.1.1
    have hPht : P.height = (j : ℕ∞) := by
      have h := (associatedPrimes_quotient_ofList_and_height (List.ofFn g) hreg).2 P hPmin
      simpa only [List.length_ofFn] using h
    refine ⟨j, hj1, hj2, g, P, hPprime, fun i ↦ hW_le_V1 i.val (hgW i), hreg, hPmin, hPht, ?_⟩
    intro s hs i α hα
    have hmemW : coordTranslate χ (s : ℤ) (iterDeriv D α (g i)) ∈ W j := by
      have hstep : i.val + (j - i.val) = j := Nat.add_sub_of_le i.isLt.le
      have hsle : s ≤ (j - i.val) * S' := by
        have h1 : 1 ≤ j - i.val := by omega
        calc s ≤ 1 * S' := by simpa using hs
          _ ≤ (j - i.val) * S' := Nat.mul_le_mul_right S' h1
      rw [← hstep]
      exact hW_shift i.val (j - i.val) (g i) (hgW i) s α hsle hα
    have hmemP : coordTranslate χ (s : ℤ) (iterDeriv D α (g i)) ∈ P := hWP hmemW
    have hmap : coordTranslate χ (-(s : ℤ)) (coordTranslate χ (s : ℤ) (iterDeriv D α (g i))) ∈
        P.map (coordTranslate χ (-(s : ℤ))).toRingHom :=
      Ideal.mem_map_of_mem _ hmemP
    have hcancel : coordTranslate χ (-(s : ℤ)) (coordTranslate χ (s : ℤ) (iterDeriv D α (g i))) =
        iterDeriv D α (g i) := by
      change ((coordTranslate χ (s : ℤ)).trans (coordTranslate χ (-(s : ℤ)))) _ = _
      rw [coordTranslate_trans, add_neg_cancel, coordTranslate_zero]; rfl
    rwa [hcancel] at hmap
  -- Inductively construct either `Goal` or a regular sequence of length `k` inside `W`.
  have hbuild : ∀ k : ℕ, 1 ≤ k → k ≤ m + 2 →
      Goal ∨ ∃ g : Fin k → B, (∀ i, g i ∈ W i.val) ∧
        RingTheory.Sequence.IsWeaklyRegular B (List.ofFn g) := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · right
        refine ⟨fun _ ↦ F, fun i ↦ ?_, ?_⟩
        · have hi0 : i.val = 0 := by omega
          rw [hi0]
          refine Submodule.subset_span ⟨0, 0, by simp, by simp, ?_⟩
          simp [iterDeriv_zero, coordTranslate_zero]
        · rw [List.ofFn_succ, List.ofFn_zero, RingTheory.Sequence.isWeaklyRegular_cons_iff]
          refine ⟨?_, ?_⟩
          · intro x y hxy
            exact mul_left_cancel₀ hF0 hxy
          · rw [RingTheory.Sequence.isWeaklyRegular_iff]; intro i hi; simp at hi
      · rcases ih (Nat.pos_of_ne_zero hk0) (by omega) with hgoal | ⟨g, hgW, hreg⟩
        · exact Or.inl hgoal
        · set J : Ideal B := Ideal.ofList (List.ofFn g)
          have hpair := associatedPrimes_quotient_ofList_and_height (List.ofFn g) hreg
          have hfin : (associatedPrimes B (B ⧸ J)).Finite := associatedPrimes.finite B (B ⧸ J)
          by_cases hex : ∃ P ∈ associatedPrimes B (B ⧸ J), (W k : Set B) ⊆ P
          · rcases hex with ⟨P, hPass, hWP⟩
            rw [hpair.1] at hPass
            exact Or.inl (hfinish k (Nat.pos_of_ne_zero hk0) (by omega) g hgW hreg P hPass hWP)
          · push Not at hex
            obtain ⟨g_new, hg_newW, hg_avoid⟩ :=
              exists_mem_notMem_finset_ideals (W k) hfin.toFinset
                (fun P hP ↦ hex P (hfin.mem_toFinset.mp hP))
            have hg_reg : IsSMulRegular (B ⧸ J) g_new := by
              intro x y hxy
              have hxy' : g_new • x = g_new • y := hxy
              have h0 : g_new • (x - y) = 0 := by rw [smul_sub, hxy', sub_self]
              by_contra hne
              have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
              have hmem_zd : g_new ∈ ⋃ P ∈ associatedPrimes B (B ⧸ J), (P : Set B) := by
                rw [biUnion_associatedPrimes_eq_zero_divisors B (B ⧸ J)]
                exact ⟨x - y, hsub_ne, h0⟩
              rcases Set.mem_iUnion₂.mp hmem_zd with ⟨P, hPass, hgP⟩
              exact hg_avoid P (hfin.mem_toFinset.mpr hPass) hgP
            right
            let g' : Fin (k + 1) → B := Fin.snoc (α := fun _ ↦ B) g g_new
            have hlist : List.ofFn g' = List.ofFn g ++ [g_new] := by
              apply List.ext_getElem
              · simp
              · intro i h1 h2
                rw [List.getElem_ofFn]
                by_cases hi : i < k
                · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
                  simp [g', Fin.snoc, hi]
                · have hieq : i = k := by simp at h1; omega
                  subst hieq
                  rw [List.getElem_append_right (by simp)]
                  simp [g', Fin.snoc]
            refine ⟨g', fun i ↦ Fin.lastCases (by simpa [g'] using hg_newW)
              (fun i' ↦ by simpa [g'] using hgW i') i, ?_⟩
            rw [hlist]
            exact isWeaklyRegular_append_singleton hreg hg_reg
  -- At `k = m + 2`, any minimal prime `P ≤ m₀` has height `m + 2 = ringKrullDim B`, hence `P = m₀`.
  rcases hbuild (m + 2) (by omega) le_rfl with hgoal | ⟨g, hgW, hreg⟩
  · exact hgoal
  · set J : Ideal B := Ideal.ofList (List.ofFn g)
    have hJm₀ : J ≤ m₀ := by
      dsimp only [J, Ideal.ofList]
      rw [Ideal.span_le]
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact hW_le_m₀ i.val (by omega) (hgW i)
    obtain ⟨P, hPmin, hPm₀⟩ := Ideal.exists_minimalPrimes_le hJm₀
    have hPprime : P.IsPrime := hPmin.1.1
    have hPht : P.height = ((m + 2 : ℕ) : ℕ∞) := by
      have h := (associatedPrimes_quotient_ofList_and_height (List.ofFn g) hreg).2 P hPmin
      simpa only [List.length_ofFn] using h
    have hPeq : P = m₀ := by
      by_contra hne
      have hlt : P < m₀ := lt_of_le_of_ne hPm₀ hne
      have hht_lt : P.height < m₀.height := Ideal.height_strict_mono_of_isPrime hlt
      have hm₀_le : (m₀.height : WithBot ℕ∞) ≤ ringKrullDim B :=
        Ideal.height_le_ringKrullDim_of_isPrime
      rw [ringKrullDim_yuCoordRing, ← hm] at hm₀_le
      rw [hPht] at hht_lt
      have hm₀_le' : m₀.height ≤ ((m + 2 : ℕ) : ℕ∞) := by
        exact_mod_cast hm₀_le
      exact not_lt_of_ge hm₀_le' hht_lt
    exact hfinish (m + 2) (by omega) le_rfl g hgW hreg P hPmin (hPeq ▸ hW_le_m₀ (m + 2) le_rfl)

end RegularSequenceExtraction

section LocalLengthInGradedRing

variable {k : Type*} [Field k] {n : ℕ} {Λ₀ : Submodule ℤ (Fin n → ℤ)}

/-- Typeclass instance witnessing that `homogenizeIdeal P` is prime whenever `P` is prime. -/
instance instIsPrimeHomogenizeIdeal {L₀ : ℕ} {Ω : Set (Fin n → ℤ)}
    (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime] :
    (homogenizeIdeal (L₀ := L₀) (Ω := Ω) P).IsPrime :=
  homogenizeIdeal_isPrime

/-- `yuDerivs w` is `κ(P)`-linearly independent in `Der_k(B, κ(P))` whenever `(w i (x j))` has
nonzero determinant over `k`. -/
theorem linearIndependent_yuDerivs_resField
    {m : ℕ} (w : Fin m → (Λ₀ →+ k))
    (hw_det : ∃ x : Fin m → Λ₀, Matrix.det (fun i j : Fin m ↦ w i (x j)) ≠ 0)
    (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime] :
    LinearIndependent P.ResidueField (fun i : Fin (m + 1) ↦
      fun f : YuCoordRing k Λ₀ ↦
        algebraMap (YuCoordRing k Λ₀ ⧸ P) P.ResidueField
          (Ideal.Quotient.mk P (yuDerivs w i f))) := by
  classical
  let B := YuCoordRing k Λ₀
  let κ := P.ResidueField
  let π : B →ₐ[k] κ := (IsScalarTower.toAlgHom k (B ⧸ P) κ).comp (Ideal.Quotient.mkₐ k P)
  obtain ⟨x, hxdet⟩ := hw_det
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have ha0 : a 0 = 0 := by
    have hX := congrFun ha coordX
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hX
    rw [Fin.sum_univ_succ] at hX
    have hrest : ∑ i : Fin m, a i.succ * π (yuDerivs w i.succ coordX) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [yuDerivs, coordDerivWeight_coordX]
    change a 0 * π (yuDerivs w 0 coordX) + ∑ i : Fin m, a i.succ * π (yuDerivs w i.succ coordX) = 0
      at hX
    rw [hrest, add_zero, yuDerivs_zero, coordDerivX_coordX, map_one, mul_one] at hX
    exact hX
  have hasucc : ∀ i : Fin m, a i.succ = 0 := by
    let M : Matrix (Fin m) (Fin m) κ := fun i j ↦ algebraMap k κ (w i (x j))
    have hMdet : M.det ≠ 0 := by
      have hmap : M.det = algebraMap k κ (Matrix.det fun i j : Fin m ↦ w i (x j)) := by
        change ((algebraMap k κ).mapMatrix (Matrix.of fun i j : Fin m ↦ w i (x j))).det = _
        exact ((algebraMap k κ).map_det (Matrix.of fun i j : Fin m ↦ w i (x j))).symm
      rw [hmap]
      exact (map_ne_zero_iff _ (algebraMap k κ).injective).mpr hxdet
    have hvec : Matrix.vecMul (fun i : Fin m ↦ a i.succ) M = 0 := by
      ext j
      have hE := congrFun ha (coordExp (x j))
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hE
      rw [Fin.sum_univ_succ] at hE
      change a 0 * π (yuDerivs w 0 (coordExp (x j))) +
        ∑ i : Fin m, a i.succ * π (yuDerivs w i.succ (coordExp (x j))) = 0 at hE
      rw [ha0, zero_mul, zero_add] at hE
      have hfac : ∑ i : Fin m, a i.succ * π (yuDerivs w i.succ (coordExp (x j))) =
          (∑ i : Fin m, a i.succ * M i j) * π (coordExp (x j)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [yuDerivs_succ, coordDerivWeight_coordExp, map_smul, Algebra.smul_def]
        dsimp only [M]
        ring
      rw [hfac] at hE
      have hne0 : π (coordExp (x j)) ≠ 0 :=
        ((isUnit_coordExp (k := k) (x j)).map π.toRingHom).ne_zero
      exact (mul_eq_zero.mp hE).resolve_right hne0
    have hlin : (fun i : Fin m ↦ a i.succ) = 0 := by
      have h1 := congrArg (fun v ↦ Matrix.vecMul v M.adjugate) hvec
      rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.zero_vecMul,
        Matrix.vecMul_smul, Matrix.vecMul_one] at h1
      exact (smul_eq_zero.mp h1).resolve_left hMdet
    intro i
    exact congrFun hlin i
  intro i
  exact Fin.cases ha0 hasucc i

/-- Extract a full-rank `t × t` Jacobian submatrix from `t ≤ finrank κ Ψ` where `Ψ` is spanned by
`{ (π (D i f))_i | f ∈ P }`. -/
theorem exists_jacobian_submatrix {B : Type*} [CommRing B] [Algebra k B]
    (P : Ideal B) [P.IsPrime] {m t : ℕ} (D : Fin m → Derivation k B B)
    (ht : t ≤ Module.finrank P.ResidueField (Submodule.span P.ResidueField
      (Set.range fun f : P ↦ fun i : Fin m ↦
        algebraMap (B ⧸ P) P.ResidueField (Ideal.Quotient.mk P (D i f.val))))) :
    ∃ (a : Fin t → B) (σ : Fin t ↪ Fin m), (∀ u, a u ∈ P) ∧
      Matrix.det (fun u i : Fin t ↦ Ideal.Quotient.mk P (D (σ i) (a u))) ≠ 0 := by
  classical
  let κ := P.ResidueField
  let π : B →+* κ := (algebraMap (B ⧸ P) κ).comp (Ideal.Quotient.mk P)
  let S : Set (Fin m → κ) := Set.range fun f : P ↦ fun i : Fin m ↦ π (D i f.val)
  let Ψ : Submodule κ (Fin m → κ) := Submodule.span κ S
  obtain ⟨B_set, hBsub, hBspan, hBli⟩ := exists_linearIndependent κ S
  have hBfin : B_set.Finite := hBli.setFinite
  let _ : Fintype B_set := hBfin.fintype
  have hBcard : t ≤ Fintype.card B_set := by
    let fB : B_set → Ψ := fun x ↦ ⟨x.val, Submodule.subset_span (hBsub x.property)⟩
    have hfB_li : LinearIndependent κ fB := hBli.of_comp Ψ.subtype
    have hbas : Module.Basis B_set κ Ψ :=
      Module.Basis.mk hfB_li (by
        rw [← Submodule.map_le_map_iff_of_injective Ψ.injective_subtype, Submodule.map_top,
          Submodule.range_subtype, Submodule.map_span]
        have hrange : Ψ.subtype '' Set.range fB = B_set := by
          ext v
          simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Submodule.coe_subtype, fB]
          exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.property, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩
        rw [hrange]
        exact hBspan.symm.le)
    rwa [← Module.finrank_eq_card_basis hbas]
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hBcard : Fintype.card (Fin t) ≤ Fintype.card B_set)
  have hmemS : ∀ u : Fin t, (ι u).val ∈ S := fun u ↦ hBsub (ι u).property
  choose f hf using fun u : Fin t ↦ hmemS u
  let a : Fin t → B := fun u ↦ (f u).val
  let M : Matrix (Fin t) (Fin m) κ := fun u i ↦ π (D i (a u))
  have hMrows_li : LinearIndependent κ (fun u : Fin t ↦ M u) := by
    have hcomp : (fun u : Fin t ↦ M u) = (fun x : B_set ↦ x.val) ∘ ι := by
      ext u i
      exact congrFun (hf u) i
    rw [hcomp]
    exact hBli.comp ι ι.injective
  -- Since the `t` rows of `M` are linearly independent, `Mᵀ` has rank `t`, so `t` columns are LI.
  let cols : Set (Fin t → κ) := Set.range fun j : Fin m ↦ fun u : Fin t ↦ M u j
  have hspan_cols : Submodule.span κ cols = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφspan⟩ :=
      Submodule.exists_le_ker_of_lt_top (Submodule.span κ cols) (lt_top_iff_ne_top.mpr hne)
    let w : Fin t → κ := fun u ↦ φ (Pi.single u 1)
    have hw_zero : ∀ j : Fin m, ∑ u : Fin t, w u * M u j = 0 := by
      intro j
      have hmem : (fun u : Fin t ↦ M u j) ∈ LinearMap.ker φ :=
        hφspan (Submodule.subset_span ⟨j, rfl⟩)
      have hdecomp : (fun u : Fin t ↦ M u j) = ∑ u : Fin t, M u j • Pi.single u (1 : κ) := by
        ext u; simp [Finset.sum_apply, Pi.single_apply]
      rw [LinearMap.mem_ker, hdecomp, map_sum] at hmem
      simpa only [map_smul, smul_eq_mul, mul_comm] using hmem
    have hlin : ∑ u : Fin t, w u • M u = 0 := by
      ext j
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using hw_zero j
    have hw0 : ∀ u, w u = 0 := Fintype.linearIndependent_iff.mp hMrows_li w hlin
    apply hφ0
    apply LinearMap.ext
    intro v
    have hv : v = ∑ u : Fin t, v u • Pi.single u (1 : κ) := by
      ext u; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp [map_smul, w, hw0]
  obtain ⟨C_set, hCsub, hCspan, hCli⟩ := exists_linearIndependent κ cols
  have hCfin : C_set.Finite := (Set.finite_range _).subset hCsub
  let _ : Fintype C_set := hCfin.fintype
  have hCcard : Fintype.card C_set = t := by
    have hbas : Module.Basis C_set κ (Fin t → κ) :=
      Module.Basis.mk hCli
        (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hCspan, hspan_cols])
    simpa only [Module.finrank_fin_fun] using (Module.finrank_eq_card_basis hbas).symm
  let eC : Fin t ≃ C_set := (Fintype.equivFinOfCardEq hCcard).symm
  choose j_col hj_col using fun i : Fin t ↦ hCsub (eC i).property
  have hj_inj : Function.Injective j_col := by
    intro i₁ i₂ heq
    have h1 : (eC i₁).val = (eC i₂).val := by rw [← hj_col i₁, ← hj_col i₂, heq]
    exact eC.injective (Subtype.ext h1)
  let σ : Fin t ↪ Fin m := ⟨j_col, hj_inj⟩
  have hsub_li : LinearIndependent κ (fun i : Fin t ↦ fun u : Fin t ↦ M u (σ i)) := by
    have hcomp : (fun i : Fin t ↦ fun u : Fin t ↦ M u (σ i)) = (fun x : C_set ↦ x.val) ∘ eC := by
      ext i u
      exact congrFun (hj_col i) u
    rw [hcomp]
    exact hCli.comp eC eC.injective
  have hdet_κ : Matrix.det (fun u i : Fin t ↦ M u (σ i)) ≠ 0 := by
    have hunit :=
      (Matrix.linearIndependent_col_iff_isUnit (A := Matrix.of fun u i : Fin t ↦ M u (σ i))).mp
        hsub_li
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero
  refine ⟨a, σ, fun u ↦ (f u).property, ?_⟩
  intro hdet0
  have hmap := congrArg (algebraMap (B ⧸ P) κ) hdet0
  rw [map_zero] at hmap
  have hmap_det : algebraMap (B ⧸ P) κ
      (Matrix.det (Matrix.of fun u i : Fin t ↦ Ideal.Quotient.mk P (D (σ i) (a u)))) =
      Matrix.det (fun u i : Fin t ↦ M u (σ i)) :=
    (algebraMap (B ⧸ P) κ).map_det (Matrix.of fun u i : Fin t ↦ Ideal.Quotient.mk P (D (σ i) (a u)))
  exact hdet_κ (hmap_det.symm.trans hmap)

/-- Dehomogenization `R →+* B` sending `f(T) ↦ f(1)` on `YuGradedRing k Λ₀ L₀ Ω`. -/
private noncomputable def yuDehom {L₀ : ℕ} {Ω : Set (Fin n → ℤ)} :
    YuGradedRing k Λ₀ L₀ Ω →+* YuCoordRing k Λ₀ :=
  (Polynomial.evalRingHom (1 : YuCoordRing k Λ₀)).comp (YuGradedRing k Λ₀ L₀ Ω).val.toRingHom

private theorem yuDehom_monomial {L₀ : ℕ} {Ω : Set (Fin n → ℤ)} (m : ℕ) (b : YuCoordRing k Λ₀)
    (hb : b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) :
    yuDehom (TauCeti.coeffSubalgebra.monomial (fun j ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ j) m b hb) =
      b := by
  simp [yuDehom, TauCeti.coeffSubalgebra.coe_monomial]

private theorem yuDehom_maps_homogenizeIdeal {L₀ : ℕ} {Ω : Set (Fin n → ℤ)}
    (P : Ideal (YuCoordRing k Λ₀)) {f : YuGradedRing k Λ₀ L₀ Ω}
    (hf : f ∈ homogenizeIdeal (L₀ := L₀) (Ω := Ω) P) : yuDehom f ∈ P := by
  dsimp only [yuDehom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Subalgebra.coe_val, Polynomial.coe_evalRingHom]
  rw [Polynomial.eval_eq_sum_range]
  refine P.sum_mem fun j _ ↦ ?_
  rw [one_pow, mul_one]
  exact (mem_homogenizeIdeal (J := P)).mp hf j

/-- `homogenizeIdeal P` is a minimal prime of `homogenizeIdeal J` whenever `P ∈ J.minimalPrimes`
and `⨆ m, V₁^m = ⊤`. -/
theorem homogenizeIdeal_mem_minimalPrimes
    {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {Ω : Set (Fin n → ℤ)} (h0 : 0 ∈ Ω)
    (hex : (⨆ m : ℕ, yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) = ⊤)
    {J P : Ideal (YuCoordRing k Λ₀)} [P.IsPrime] (hPmin : P ∈ J.minimalPrimes) :
    homogenizeIdeal (L₀ := L₀) (Ω := Ω) P ∈
      (homogenizeIdeal (L₀ := L₀) (Ω := Ω) J).minimalPrimes := by
  classical
  let B := YuCoordRing k Λ₀
  let V := fun m : ℕ ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m
  let R := YuGradedRing k Λ₀ L₀ Ω
  have h1V : (1 : B) ∈ V 1 := by
    dsimp only [V]; rw [pow_one]; exact one_mem_yuDegOneSubmodule hL₀ h0
  let T : R := TauCeti.coeffSubalgebra.X V h1V
  have hmono := yuDegOneSubmodule_monotone (k := k) (Λ₀ := Λ₀) hL₀ h0
  have hTp : T ∉ homogenizeIdeal (L₀ := L₀) (Ω := Ω) P :=
    X_notMem_homogenizeIdeal hL₀ h0
  have hmemV : ∀ b : B, ∃ m : ℕ, b ∈ V m := fun b ↦ by
    have hb : b ∈ ⨆ m : ℕ, V m := hex.symm ▸ Submodule.mem_top
    rwa [Submodule.mem_iSup_of_directed V hmono.directed_le] at hb
  refine ⟨⟨homogenizeIdeal_isPrime, homogenizeIdeal_mono hPmin.1.2⟩, ?_⟩
  rintro q ⟨hq_prime, hJq⟩ hqp
  have hTq : T ∉ q := fun hmem ↦ hTp (hqp hmem)
  -- Contraction `Q = { b ∈ B | ∃ m hb, monomial m b hb ∈ q }` is a prime of `B` with `J ≤ Q ≤ P`.
  let Q : Ideal B :=
    { carrier := { b : B | ∃ (m : ℕ) (hb : b ∈ V m), TauCeti.coeffSubalgebra.monomial V m b hb ∈ q }
      add_mem' := fun {a b} ⟨ma, ha, hqa⟩ ⟨mb, hb, hqb⟩ ↦ by
        let M := max ma mb
        have haM : a ∈ V M := hmono (le_max_left ma mb) ha
        have hbM : b ∈ V M := hmono (le_max_right ma mb) hb
        refine ⟨M, (V M).add_mem haM hbM, ?_⟩
        have hsum : TauCeti.coeffSubalgebra.monomial V M (a + b) ((V M).add_mem haM hbM) =
            T ^ (M - ma) * TauCeti.coeffSubalgebra.monomial V ma a ha +
            T ^ (M - mb) * TauCeti.coeffSubalgebra.monomial V mb b hb := by
          apply Subtype.ext
          rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow,
            Subalgebra.coe_pow, TauCeti.coeffSubalgebra.coe_monomial,
            TauCeti.coeffSubalgebra.coe_monomial, TauCeti.coeffSubalgebra.coe_monomial,
            TauCeti.coeffSubalgebra.coe_X, Polynomial.X_pow_mul_monomial,
            Polynomial.X_pow_mul_monomial, Nat.add_sub_cancel' (le_max_left ma mb),
            Nat.add_sub_cancel' (le_max_right ma mb), map_add]
        rw [hsum]
        exact q.add_mem (q.mul_mem_left _ hqa) (q.mul_mem_left _ hqb)
      zero_mem' := ⟨0, (V 0).zero_mem, by
        have h0eq : TauCeti.coeffSubalgebra.monomial V 0 (0 : B) (V 0).zero_mem = 0 := by
          apply Subtype.ext; simp [TauCeti.coeffSubalgebra.coe_monomial]
        rw [h0eq]; exact q.zero_mem⟩
      smul_mem' := fun r {b} ⟨mb, hb, hqb⟩ ↦ by
        obtain ⟨mr, hr⟩ := hmemV r
        have hrb : r * b ∈ V (mr + mb) := by
          rw [show V (mr + mb) = V mr * V mb from pow_add _ mr mb]
          exact Submodule.mul_mem_mul hr hb
        refine ⟨mr + mb, hrb, ?_⟩
        have hmul : TauCeti.coeffSubalgebra.monomial V (mr + mb) (r * b) hrb =
            TauCeti.coeffSubalgebra.monomial V mr r hr *
              TauCeti.coeffSubalgebra.monomial V mb b hb := by
          apply Subtype.ext
          simp [TauCeti.coeffSubalgebra.coe_monomial, Polynomial.monomial_mul_monomial]
        change TauCeti.coeffSubalgebra.monomial V (mr + mb) (r * b) hrb ∈ q
        rw [hmul]
        exact q.mul_mem_left _ hqb }
  have hQ_prime : Q.IsPrime := by
    refine ⟨fun htop ↦ ?_, fun {a b} ⟨m, hab, hqab⟩ ↦ ?_⟩
    · rcases (Ideal.eq_top_iff_one Q).mp htop with ⟨m, h1, hq1⟩
      have hTm : TauCeti.coeffSubalgebra.monomial V m (1 : B) h1 = T ^ m := by
        apply Subtype.ext
        rw [Subalgebra.coe_pow, TauCeti.coeffSubalgebra.coe_monomial,
          TauCeti.coeffSubalgebra.coe_X, Polynomial.monomial_one_right_eq_X_pow]
      rw [hTm] at hq1
      exact hTq (hq_prime.mem_of_pow_mem m hq1)
    · obtain ⟨ma, ha⟩ := hmemV a
      obtain ⟨mb, hb⟩ := hmemV b
      have hprod : TauCeti.coeffSubalgebra.monomial V ma a ha *
          TauCeti.coeffSubalgebra.monomial V mb b hb ∈ q := by
        have hTm : T ^ m * (TauCeti.coeffSubalgebra.monomial V ma a ha *
            TauCeti.coeffSubalgebra.monomial V mb b hb) =
            T ^ (ma + mb) * TauCeti.coeffSubalgebra.monomial V m (a * b) hab := by
          apply Subtype.ext
          rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow,
            Subalgebra.coe_pow, TauCeti.coeffSubalgebra.coe_monomial,
            TauCeti.coeffSubalgebra.coe_monomial, TauCeti.coeffSubalgebra.coe_monomial,
            TauCeti.coeffSubalgebra.coe_X, Polynomial.monomial_mul_monomial,
            Polynomial.X_pow_mul_monomial, Polynomial.X_pow_mul_monomial, add_comm m (ma + mb)]
        have hmem : T ^ m * (TauCeti.coeffSubalgebra.monomial V ma a ha *
            TauCeti.coeffSubalgebra.monomial V mb b hb) ∈ q := by
          rw [hTm]; exact q.mul_mem_left _ hqab
        rcases hq_prime.mem_or_mem hmem with hTpow | hres
        · exact absurd (hq_prime.mem_of_pow_mem m hTpow) hTq
        · exact hres
      rcases hq_prime.mem_or_mem hprod with hqa | hqb
      · exact Or.inl ⟨ma, ha, hqa⟩
      · exact Or.inr ⟨mb, hb, hqb⟩
  have hJQ : J ≤ Q := fun b hb ↦ by
    obtain ⟨m, hm⟩ := hmemV b
    refine ⟨m, hm, hJq ?_⟩
    rw [mem_homogenizeIdeal]
    intro j
    rw [TauCeti.coeffSubalgebra.coe_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs
    · exact hb
    · exact J.zero_mem
  have hQP : Q ≤ P := fun b ⟨m, hb, hqb⟩ ↦ by
    have hp := (mem_homogenizeIdeal (J := P)).mp (hqp hqb) m
    simpa [TauCeti.coeffSubalgebra.coe_monomial] using hp
  have hQeq : Q = P := le_antisymm hQP (hPmin.2 ⟨hQ_prime, hJQ⟩ hQP)
  -- Every `f ∈ homogenizeIdeal P` has each coefficient in `Q`, so `T^N * f ∈ q`, hence `f ∈ q`.
  intro f hf
  have hcoeff : ∀ j ∈ f.val.support, ∃ (kj : ℕ) (hb : f.val.coeff j ∈ V kj),
      TauCeti.coeffSubalgebra.monomial V kj (f.val.coeff j) hb ∈ q := fun j _ ↦ by
    have hmemQ : f.val.coeff j ∈ Q := hQeq.symm ▸ (mem_homogenizeIdeal (J := P)).mp hf j
    exact hmemQ
  choose k_of hb_of hq_of using hcoeff
  let N : ℕ := f.val.support.attach.sup fun j ↦ k_of j.val j.property
  have hTNf : T ^ N * f ∈ q := by
    have hdecomp : T ^ N * f = ∑ j ∈ f.val.support.attach,
        T ^ (N + j.val - k_of j.val j.property) *
          TauCeti.coeffSubalgebra.monomial V (k_of j.val j.property) (f.val.coeff j.val)
              (hb_of j.val j.property) := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, TauCeti.coeffSubalgebra.coe_X]
      change Polynomial.X ^ N * f.val = (YuGradedRing k Λ₀ L₀ Ω).val _
      rw [map_sum]
      conv_lhs => rw [Polynomial.as_sum_support f.val]
      rw [Finset.mul_sum, ← Finset.sum_attach f.val.support]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hle : k_of j.val j.property ≤ N := Finset.le_sup (f := fun j : {x // x ∈ f.val.support} ↦
        k_of j.val j.property) (Finset.mem_attach _ j)
      dsimp only [T]
      rw [Subalgebra.coe_val, Subalgebra.coe_mul, Subalgebra.coe_pow,
        TauCeti.coeffSubalgebra.coe_X, TauCeti.coeffSubalgebra.coe_monomial,
        Polynomial.X_pow_mul_monomial, Polynomial.X_pow_mul_monomial,
        Nat.add_sub_cancel' (hle.trans (Nat.le_add_right N j.val)), add_comm j.val N]
    rw [hdecomp]
    exact q.sum_mem fun j _ ↦ q.mul_mem_left _ (hq_of j.val j.property)
  rcases hq_prime.mem_or_mem hTNf with hTpow | hfq
  · exact absurd (hq_prime.mem_of_pow_mem N hTpow) hTq
  · exact hfq

private theorem powDeriv_liftGradedDeriv_coeff {L₀ : ℕ} {Ω : Set (Fin n → ℤ)}
    (D : Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀))
    (hD : ∀ f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω, D f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω)
    (m : ℕ) (f : YuGradedRing k Λ₀ L₀ Ω) (d : ℕ) :
    ((powDeriv (liftGradedDeriv D hD) m f : YuGradedRing k Λ₀ L₀ Ω) :
      Polynomial (YuCoordRing k Λ₀)).coeff d =
      powDeriv D m ((f : Polynomial (YuCoordRing k Λ₀)).coeff d) := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    rw [powDeriv_succ, powDeriv_succ, coe_liftGradedDeriv_coeff, ihm]

private theorem iterDeriv_liftGradedDeriv_coeff {L₀ : ℕ} {Ω : Set (Fin n → ℤ)}
    {t : ℕ} (D : Fin t → Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀))
    (hD_V1 : ∀ i, ∀ f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω, D i f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω)
    (α : Fin t → ℕ) (f : YuGradedRing k Λ₀ L₀ Ω) (d : ℕ) :
    ((iterDeriv (fun i ↦ liftGradedDeriv (D i) (hD_V1 i)) α f : YuGradedRing k Λ₀ L₀ Ω) :
      Polynomial (YuCoordRing k Λ₀)).coeff d =
      iterDeriv D α ((f : Polynomial (YuCoordRing k Λ₀)).coeff d) := by
  induction t generalizing f with
  | zero => rw [Subsingleton.elim α 0, iterDeriv_zero, iterDeriv_zero]
  | succ t ih =>
    rw [iterDeriv_succ, iterDeriv_succ,
      ih (fun i ↦ D i.castSucc) (fun i ↦ hD_V1 i.castSucc) (fun i ↦ α i.castSucc),
      powDeriv_liftGradedDeriv_coeff]

/-- Local length of `(R ⧸ H)_p` as an `R_p`-module, parameterized over an abstract `CommRing R`
so typeclass synthesis for `R ⧸ H` never unfolds concrete subalgebra stacks. -/
noncomputable def localizedQuotLength {R : Type*} [CommRing R]
    (p H : Ideal R) [p.IsPrime] : ℕ∞ :=
  Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl (R ⧸ H))

private theorem localizedQuotLength_eq_of_sat {R : Type*} [CommRing R]
    (p I H : Ideal R) [p.IsPrime] {T : R} (hTp : T ∉ p) (hIH : I ≤ H)
    (hsat : ∀ x ∈ H, ∃ N : ℕ, T ^ N * x ∈ I) :
    localizedQuotLength p I = localizedQuotLength p H :=
  LinearEquiv.length_eq (localizedModuleQuotEquivOfSat p I H hTp hIH hsat)

private theorem length_homogenizeIdeal_eq_span
    {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {Ω : Set (Fin n → ℤ)} (h0 : 0 ∈ Ω)
    (hex : (⨆ m : ℕ, yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) = ⊤)
    {t : ℕ} (g : Fin t → YuCoordRing k Λ₀) (hgV : ∀ i, g i ∈ yuDegOneSubmodule k Λ₀ L₀ Ω)
    (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime] :
    let V := fun m : ℕ ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m
    let p := homogenizeIdeal (L₀ := L₀) (Ω := Ω) P
    let g_grad : Fin t → YuGradedRing k Λ₀ L₀ Ω := fun i ↦
      TauCeti.coeffSubalgebra.monomial V 1 (g i) (by dsimp only [V]; rw [pow_one]; exact hgV i)
    localizedQuotLength p (Ideal.span (Set.range g_grad)) =
      localizedQuotLength p
        (homogenizeIdeal (L₀ := L₀) (Ω := Ω) (Ideal.ofList (List.ofFn g))) := by
  classical
  let V := fun m : ℕ ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m
  let p := homogenizeIdeal (L₀ := L₀) (Ω := Ω) P
  let H := homogenizeIdeal (L₀ := L₀) (Ω := Ω) (Ideal.ofList (List.ofFn g))
  have h1V : (1 : YuCoordRing k Λ₀) ∈ V 1 := by
    dsimp only [V]; rw [pow_one]; exact one_mem_yuDegOneSubmodule hL₀ h0
  let g_grad : Fin t → YuGradedRing k Λ₀ L₀ Ω := fun i ↦
    TauCeti.coeffSubalgebra.monomial V 1 (g i) (by dsimp only [V]; rw [pow_one]; exact hgV i)
  let I_grad : Ideal (YuGradedRing k Λ₀ L₀ Ω) := Ideal.span (Set.range g_grad)
  have hI_eq_ofList : I_grad = Ideal.ofList ((List.ofFn g).attach.map fun x ↦
      TauCeti.coeffSubalgebra.monomial V 1 x.val (by
        dsimp only [V]; rw [pow_one]
        obtain ⟨i, hi⟩ := List.mem_ofFn.mp x.property; exact hi ▸ hgV i)) := by
    change Ideal.span (Set.range g_grad) = Ideal.span _
    congr 1
    ext z
    simp only [Set.mem_range, List.mem_map, List.mem_attach, true_and,
      Subtype.exists, List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨g i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
  have hIH : I_grad ≤ H := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change g_grad i ∈ homogenizeIdeal (L₀ := L₀) (Ω := Ω) (Ideal.ofList (List.ofFn g))
    rw [mem_homogenizeIdeal]
    intro d
    rw [TauCeti.coeffSubalgebra.coe_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs
    · exact Ideal.subset_span (List.mem_ofFn.mpr ⟨i, rfl⟩)
    · exact Ideal.zero_mem _
  have hsat : ∀ x ∈ H, ∃ N : ℕ, (TauCeti.coeffSubalgebra.X V h1V) ^ N * x ∈ I_grad :=
    fun x hx ↦ by
      rw [hI_eq_ofList]
      exact exists_X_pow_mul_mem_ofList_of_mem_homogenizeIdeal hL₀ h0 hex
        (fun x hx ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hgV i) hx
  have hTp : TauCeti.coeffSubalgebra.X V h1V ∉ p :=
    X_notMem_homogenizeIdeal hL₀ h0
  exact localizedQuotLength_eq_of_sat p I_grad H hTp hIH hsat

private theorem lift_homog_of_mem_P {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {Ω : Set (Fin n → ℤ)} (h0 : 0 ∈ Ω)
    (hex : (⨆ m : ℕ, yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) = ⊤)
    (P : Ideal (YuCoordRing k Λ₀)) (b : YuCoordRing k Λ₀) (hbP : b ∈ P) :
    ∃ (d : ℕ) (hbV : b ∈ yuDegOneSubmodule k Λ₀ L₀ Ω ^ d),
      TauCeti.coeffSubalgebra.monomial (fun m ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) d b hbV ∈
        homogenizeIdeal (L₀ := L₀) (Ω := Ω) P := by
  have hmono := yuDegOneSubmodule_monotone (k := k) (Λ₀ := Λ₀) hL₀ h0
  have hb : b ∈ ⨆ m : ℕ, yuDegOneSubmodule k Λ₀ L₀ Ω ^ m := hex.symm ▸ Submodule.mem_top
  rw [Submodule.mem_iSup_of_directed _ hmono.directed_le] at hb
  rcases hb with ⟨d, hd⟩
  refine ⟨d, hd, ?_⟩
  rw [mem_homogenizeIdeal]
  intro j
  rw [TauCeti.coeffSubalgebra.coe_monomial, Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs
  · exact hbP
  · exact P.zero_mem

private theorem det_liftGradedDeriv_ne_zero {L₀ : ℕ} {Ω : Set (Fin n → ℤ)}
    (P : Ideal (YuCoordRing k Λ₀))
    {t : ℕ} (D : Fin t → Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀))
    (hD_V1 : ∀ i, ∀ f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω, D i f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω)
    (a : Fin t → YuCoordRing k Λ₀) (d : Fin t → ℕ)
    (haV : ∀ u, a u ∈ yuDegOneSubmodule k Λ₀ L₀ Ω ^ d u)
    (hdet : Matrix.det (fun u i : Fin t ↦ Ideal.Quotient.mk P (D i (a u))) ≠ 0) :
    Matrix.det (fun u i : Fin t ↦
      Ideal.Quotient.mk (homogenizeIdeal (L₀ := L₀) (Ω := Ω) P)
        (liftGradedDeriv (D i) (hD_V1 i)
          (TauCeti.coeffSubalgebra.monomial (fun m ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m)
            (d u) (a u) (haV u)))) ≠ 0 := by
  let p := homogenizeIdeal (L₀ := L₀) (Ω := Ω) P
  let φ : (YuGradedRing k Λ₀ L₀ Ω ⧸ p) →+* (YuCoordRing k Λ₀ ⧸ P) :=
    Ideal.Quotient.lift p ((Ideal.Quotient.mk P).comp yuDehom)
      (fun f hf ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (yuDehom_maps_homogenizeIdeal P hf))
  intro hdet0
  have hmap := congrArg φ hdet0
  rw [map_zero] at hmap
  let M_grad : Matrix (Fin t) (Fin t) (YuGradedRing k Λ₀ L₀ Ω ⧸ p) :=
    Matrix.of fun u i ↦ Ideal.Quotient.mk p (liftGradedDeriv (D i) (hD_V1 i)
      (TauCeti.coeffSubalgebra.monomial (fun m ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m)
        (d u) (a u) (haV u)))
  have hmap_det : φ M_grad.det = (M_grad.map φ).det := φ.map_det M_grad
  have hmat : M_grad.map φ = fun u i : Fin t ↦ Ideal.Quotient.mk P (D i (a u)) := by
    ext u i
    change Ideal.Quotient.mk P (yuDehom (liftGradedDeriv (D i) (hD_V1 i) _)) = _
    rw [liftGradedDeriv_monomial, yuDehom_monomial]
  exact hdet (by rw [← hmat, ← hmap_det]; exact hmap)

/-- Mixed-order local length lower bound (Case I) directly in `YuGradedRing k Λ₀ L₀ Ω`. -/
theorem length_homogenizeIdeal_ge_prod [CharZero k]
    {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {Ω : Set (Fin n → ℤ)} (h0 : 0 ∈ Ω)
    (hex : (⨆ m : ℕ, yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) = ⊤)
    {t : ℕ} (g : Fin t → YuCoordRing k Λ₀) (hgV : ∀ i, g i ∈ yuDegOneSubmodule k Λ₀ L₀ Ω)
    (m_ord : Fin t → ℕ) (hm : ∀ i, 1 ≤ m_ord i)
    (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime]
    (D : Fin t → Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀))
    (hD_V1 : ∀ i, ∀ f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω, D i f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω)
    (hvan : ∀ i : Fin t, ∀ α : Fin t → ℕ, (∑ j, α j) < m_ord i → iterDeriv D α (g i) ∈ P)
    (a : Fin t → YuCoordRing k Λ₀) (ha : ∀ u, a u ∈ P)
    (hdet : Matrix.det (fun u i : Fin t ↦ Ideal.Quotient.mk P (D i (a u))) ≠ 0) :
    let p := homogenizeIdeal (L₀ := L₀) (Ω := Ω) P
    let H := homogenizeIdeal (L₀ := L₀) (Ω := Ω) (Ideal.ofList (List.ofFn g))
    ((∏ i : Fin t, m_ord i : ℕ) : ℕ∞) ≤ localizedQuotLength p H := by
  classical
  dsimp only
  let V := fun m : ℕ ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m
  let p := homogenizeIdeal (L₀ := L₀) (Ω := Ω) P
  rw [← length_homogenizeIdeal_eq_span hL₀ h0 hex g hgV P]
  let g_grad : Fin t → YuGradedRing k Λ₀ L₀ Ω := fun i ↦
    TauCeti.coeffSubalgebra.monomial V 1 (g i) (by dsimp only [V]; rw [pow_one]; exact hgV i)
  let D_grad : Fin t → Derivation k (YuGradedRing k Λ₀ L₀ Ω) (YuGradedRing k Λ₀ L₀ Ω) :=
    fun i ↦ liftGradedDeriv (D i) (hD_V1 i)
  have hvan_grad : ∀ i : Fin t, ∀ α : Fin t → ℕ, (∑ j, α j) < m_ord i →
      iterDeriv D_grad α (g_grad i) ∈ p := by
    intro i α hα
    change iterDeriv D_grad α (g_grad i) ∈ homogenizeIdeal (L₀ := L₀) (Ω := Ω) P
    rw [mem_homogenizeIdeal]
    intro d
    rw [iterDeriv_liftGradedDeriv_coeff, TauCeti.coeffSubalgebra.coe_monomial,
      Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs
    · exact hvan i α hα
    · rw [map_zero]; exact P.zero_mem
  choose d haV ha_grad_mem using fun u ↦ lift_homog_of_mem_P hL₀ h0 hex P (a u) (ha u)
  let a_grad : Fin t → YuGradedRing k Λ₀ L₀ Ω :=
    fun u ↦ TauCeti.coeffSubalgebra.monomial V (d u) (a u) (haV u)
  exact length_localizedModule_ge_prod p g_grad m_ord hm D_grad hvan_grad a_grad ha_grad_mem
    (det_liftGradedDeriv_ne_zero P D hD_V1 a d haV hdet)

/-- Mixed-order weighted local length lower bound (Case II) directly in `YuGradedRing k Λ₀ L₀ Ω`. -/
theorem length_homogenizeIdeal_ge_prod_weighted [CharZero k]
    {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {Ω : Set (Fin n → ℤ)} (h0 : 0 ∈ Ω)
    (hex : (⨆ m : ℕ, yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) = ⊤)
    {t : ℕ} (g : Fin (t + 1) → YuCoordRing k Λ₀) (hgV : ∀ i, g i ∈ yuDegOneSubmodule k Λ₀ L₀ Ω)
    (m_ord : Fin (t + 1) → ℕ) (hm : ∀ i, 1 ≤ m_ord i) (hm0 : ∀ i, m_ord i ≤ m_ord 0)
    (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime]
    (D : Fin t → Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀))
    (hD_V1 : ∀ i, ∀ f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω, D i f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω)
    (D_extra : Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀))
    (hDextra_V1 : ∀ f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω, D_extra f ∈ yuDegOneSubmodule k Λ₀ L₀ Ω)
    (hvan : ∀ j : Fin (t + 1), ∀ α : Fin t → ℕ, (∑ i, α i) < m_ord j → iterDeriv D α (g j) ∈ P)
    (a : Fin (t + 1) → YuCoordRing k Λ₀) (ha : ∀ u, a u ∈ P)
    (hDa_last : ∀ i : Fin t, D i (a (Fin.last t)) = 0)
    (hDextra : D_extra (a (Fin.last t)) ∉ P)
    (hdet : Matrix.det (fun u i : Fin t ↦ Ideal.Quotient.mk P (D i (a u.castSucc))) ≠ 0) :
    let p := homogenizeIdeal (L₀ := L₀) (Ω := Ω) P
    let H := homogenizeIdeal (L₀ := L₀) (Ω := Ω) (Ideal.ofList (List.ofFn g))
    ((∏ i : Fin t, m_ord i.succ : ℕ) : ℕ∞) ≤ localizedQuotLength p H := by
  classical
  dsimp only
  let V := fun m : ℕ ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m
  let p := homogenizeIdeal (L₀ := L₀) (Ω := Ω) P
  rw [← length_homogenizeIdeal_eq_span hL₀ h0 hex g hgV P]
  let g_grad : Fin (t + 1) → YuGradedRing k Λ₀ L₀ Ω := fun i ↦
    TauCeti.coeffSubalgebra.monomial V 1 (g i) (by dsimp only [V]; rw [pow_one]; exact hgV i)
  let D_grad : Fin t → Derivation k (YuGradedRing k Λ₀ L₀ Ω) (YuGradedRing k Λ₀ L₀ Ω) :=
    fun i ↦ liftGradedDeriv (D i) (hD_V1 i)
  let D_extra_grad : Derivation k (YuGradedRing k Λ₀ L₀ Ω) (YuGradedRing k Λ₀ L₀ Ω) :=
    liftGradedDeriv D_extra hDextra_V1
  have hvan_grad : ∀ j : Fin (t + 1), ∀ α : Fin t → ℕ, (∑ i, α i) < m_ord j →
      iterDeriv D_grad α (g_grad j) ∈ p := by
    intro j α hα
    change iterDeriv D_grad α (g_grad j) ∈ homogenizeIdeal (L₀ := L₀) (Ω := Ω) P
    rw [mem_homogenizeIdeal]
    intro d
    rw [iterDeriv_liftGradedDeriv_coeff, TauCeti.coeffSubalgebra.coe_monomial,
      Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs
    · exact hvan j α hα
    · rw [map_zero]; exact P.zero_mem
  choose d haV ha_grad_mem using fun u ↦ lift_homog_of_mem_P hL₀ h0 hex P (a u) (ha u)
  let a_grad : Fin (t + 1) → YuGradedRing k Λ₀ L₀ Ω :=
    fun u ↦ TauCeti.coeffSubalgebra.monomial V (d u) (a u) (haV u)
  have hDa_last_grad : ∀ i : Fin t, D_grad i (a_grad (Fin.last t)) = 0 := by
    intro i
    apply Subtype.ext
    rw [liftGradedDeriv_monomial, TauCeti.coeffSubalgebra.coe_monomial, hDa_last i]
    simp
  have hDextra_grad : D_extra_grad (a_grad (Fin.last t)) ∉ p := by
    intro hmem
    have hcoeff := (mem_homogenizeIdeal (J := P)).mp hmem (d (Fin.last t))
    rw [liftGradedDeriv_monomial, TauCeti.coeffSubalgebra.coe_monomial,
      Polynomial.coeff_monomial_same] at hcoeff
    exact hDextra hcoeff
  have hdet_grad := det_liftGradedDeriv_ne_zero P D hD_V1 (fun u ↦ a u.castSucc)
    (fun u ↦ d u.castSucc) (fun u ↦ haV u.castSucc) hdet
  exact length_localizedModule_ge_prod_weighted p g_grad m_ord hm hm0 D_grad D_extra_grad
    hvan_grad a_grad ha_grad_mem hDa_last_grad hDextra_grad hdet_grad

end LocalLengthInGradedRing

end NumberField.YuPadic
