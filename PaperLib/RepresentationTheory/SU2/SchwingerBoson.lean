module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Schwinger Two-Boson Realization of `su(2)` and Spin-`n/2` Coherent States

This module develops the Schwinger two-boson oscillator realization of the Lie algebra
`su(2)` (and `sl(2, ℂ)`) on fixed-total-number Fock sectors
`FockSector n := EuclideanSpace ℂ (Fin (n + 1))`.

1. **Fixed-total-number Fock sectors and ladder operators**:
   `FockSector n` has orthonormal basis `fockKet n k` (`|n - k, k⟩`, `0 ≤ k ≤ n`). Two-mode bosonic
   annihilation and creation maps `annihilateA`, `createA`, `annihilateB`, `createB` act between
   consecutive sectors `FockSector (n + 1)` and `FockSector n`, satisfy the Weyl–Heisenberg
   canonical commutation relations `[a, a†] = 1`, `[b, b†] = 1`, and `[a, b†] = [a, b] = 0`, and
   obey `numberA n + numberB n = n • id`.
2. **Schwinger `su(2)` generators and Casimir**:
   `schwingerPlus n := a b†`, `schwingerMinus n := a† b`, and
   `schwingerThird n := (1 / 2) • (b† b - a† a)` satisfy `[K₊, K₋] = 2 K₃`, `[K₃, K±] = ± K±`
   (forming an `IsSl2Triple (2 • K₃) K₊ K₋`), have Casimir
   `K₃² + (1 / 2) • (K₊ K₋ + K₋ K₊) = (n / 2) (n / 2 + 1) • id`, and satisfy the iterated
   raising formula `(K₊ ^ k) |0⟩ₙ = √(n! k! / (n - k)!) |k⟩ₙ`.
3. **Standard `su(2)` Perelomov coherent states**:
   `su2CoherentState n z` is normalized to unit norm and satisfies the overlap formula
   `⟪z₁, z₂⟫ = (1 + star z₁ * z₂) ^ n / ((1 + ‖z₁‖ ^ 2) ^ (n / 2) * (1 + ‖z₂‖ ^ 2) ^ (n / 2))`.

## Main declarations

* `RepresentationTheory.SU2.SchwingerBoson.FockSector`,
  `RepresentationTheory.SU2.SchwingerBoson.fockKet`,
  `RepresentationTheory.SU2.SchwingerBoson.annihilateA`,
  `RepresentationTheory.SU2.SchwingerBoson.createA`,
  `RepresentationTheory.SU2.SchwingerBoson.annihilateB`,
  `RepresentationTheory.SU2.SchwingerBoson.createB`,
  `RepresentationTheory.SU2.SchwingerBoson.numberA`,
  `RepresentationTheory.SU2.SchwingerBoson.numberB`.
* `RepresentationTheory.SU2.SchwingerBoson.annihilateA_comp_createA_sub_createA_comp_annihilateA`,
  `RepresentationTheory.SU2.SchwingerBoson.annihilateB_comp_createB_sub_createB_comp_annihilateB`,
  `RepresentationTheory.SU2.SchwingerBoson.numberA_add_numberB`.
* `RepresentationTheory.SU2.SchwingerBoson.schwingerPlus`,
  `RepresentationTheory.SU2.SchwingerBoson.schwingerMinus`,
  `RepresentationTheory.SU2.SchwingerBoson.schwingerThird`,
  `RepresentationTheory.SU2.SchwingerBoson.comm_schwingerPlus_schwingerMinus`,
  `RepresentationTheory.SU2.SchwingerBoson.comm_schwingerThird_schwingerPlus`,
  `RepresentationTheory.SU2.SchwingerBoson.comm_schwingerThird_schwingerMinus`,
  `RepresentationTheory.SU2.SchwingerBoson.isSl2Triple_schwinger`,
  `RepresentationTheory.SU2.SchwingerBoson.schwingerCasimir_eq`,
  `RepresentationTheory.SU2.SchwingerBoson.schwingerPlus_pow_fockKet_zero`.
* `RepresentationTheory.SU2.SchwingerBoson.su2CoherentState`,
  `RepresentationTheory.SU2.SchwingerBoson.norm_su2CoherentState`,
  `RepresentationTheory.SU2.SchwingerBoson.inner_su2CoherentState`.

## References

* A. Dehghani, B. Mojaveri, *Generalized $su(2)$ coherent states for the Landau levels and their
  nonclassical properties*, arXiv:1404.3838 (2014) (source licensed under CC BY 3.0).
-/

namespace RepresentationTheory.SU2.SchwingerBoson

open scoped InnerProductSpace ComplexConjugate

noncomputable section

@[expose] public section

/-- The `(n + 1)`-dimensional two-mode Fock subspace of fixed total boson number `n`,
spanned by `|n - k, k⟩` for `k = 0, …, n`. -/
abbrev FockSector (n : ℕ) : Type := EuclideanSpace ℂ (Fin (n + 1))

/-- Complex square root `((Real.sqrt m : ℝ) : ℂ)` of a natural number. -/
abbrev csqrt (m : ℕ) : ℂ := ((Real.sqrt m : ℝ) : ℂ)

private theorem csqrt_mul_csqrt (m : ℕ) : csqrt m * csqrt m = (m : ℂ) := by
  simp only [csqrt, ← Complex.ofReal_mul]
  rw [Real.mul_self_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]

private theorem conj_csqrt (m : ℕ) : conj (csqrt m) = csqrt m := by
  simp [csqrt]

/-- The `k`-th orthonormal Fock basis state `|n - k, k⟩` in `FockSector n`. -/
def fockKet (n : ℕ) (k : Fin (n + 1)) : FockSector n :=
  WithLp.toLp 2 fun j : Fin (n + 1) ↦ if j = k then 1 else 0

@[simp]
theorem fockKet_apply (n : ℕ) (k j : Fin (n + 1)) :
    fockKet n k j = if j = k then 1 else 0 := rfl

@[simp]
theorem inner_fockKet (n : ℕ) (j k : Fin (n + 1)) :
    ⟪fockKet n j, fockKet n k⟫_ℂ = if j = k then 1 else 0 := by
  simp only [PiLp.inner_apply, fockKet_apply, RCLike.inner_apply]
  rw [Finset.sum_eq_single j]
  · by_cases h : j = k <;> simp [h]
  · intro i _ hij
    simp [hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

@[simp]
theorem norm_fockKet (n : ℕ) (k : Fin (n + 1)) : ‖fockKet n k‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_fockKet]
  simp

/-- Mode-`a` annihilation operator `a : FockSector (n + 1) →ₗ[ℂ] FockSector n`,
acting by `a |n + 1 - k, k⟩ = √(n + 1 - k) |n - k, k⟩` (and `0` for `k = n + 1`). -/
def annihilateA (n : ℕ) : FockSector (n + 1) →ₗ[ℂ] FockSector n where
  toFun u := WithLp.toLp 2 fun j : Fin (n + 1) ↦
    csqrt (n + 1 - j.val) * u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  map_add' u v := by
    ext j
    simp [mul_add]
  map_smul' c u := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
theorem annihilateA_apply (n : ℕ) (u : FockSector (n + 1)) (j : Fin (n + 1)) :
    annihilateA n u j = csqrt (n + 1 - j.val) * u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := rfl

/-- Mode-`a` creation operator `a† : FockSector n →ₗ[ℂ] FockSector (n + 1)`,
acting by `a† |n - k, k⟩ = √(n + 1 - k) |n + 1 - k, k⟩`. -/
def createA (n : ℕ) : FockSector n →ₗ[ℂ] FockSector (n + 1) where
  toFun u := WithLp.toLp 2 fun j : Fin (n + 2) ↦
    if h : j.val < n + 1 then csqrt (n + 1 - j.val) * u ⟨j.val, h⟩ else 0
  map_add' u v := by
    ext j
    simp only [PiLp.add_apply]
    by_cases h : j.val < n + 1 <;> simp [h, mul_add]
  map_smul' c u := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases h : j.val < n + 1
    · simp only [h, ↓reduceDIte]
      ring
    · simp [h]

@[simp]
theorem createA_apply (n : ℕ) (u : FockSector n) (j : Fin (n + 2)) :
    createA n u j = if h : j.val < n + 1 then csqrt (n + 1 - j.val) * u ⟨j.val, h⟩ else 0 := rfl

/-- Mode-`b` annihilation operator `b : FockSector (n + 1) →ₗ[ℂ] FockSector n`,
acting by `b |n + 1 - k, k⟩ = √k |n + 1 - k, k - 1⟩` (and `0` for `k = 0`). -/
def annihilateB (n : ℕ) : FockSector (n + 1) →ₗ[ℂ] FockSector n where
  toFun u := WithLp.toLp 2 fun j : Fin (n + 1) ↦
    csqrt (j.val + 1) * u ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩
  map_add' u v := by
    ext j
    simp [mul_add]
  map_smul' c u := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
theorem annihilateB_apply (n : ℕ) (u : FockSector (n + 1)) (j : Fin (n + 1)) :
    annihilateB n u j = csqrt (j.val + 1) * u ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ := rfl

/-- Mode-`b` creation operator `b† : FockSector n →ₗ[ℂ] FockSector (n + 1)`,
acting by `b† |n - k, k⟩ = √(k + 1) |n - k, k + 1⟩`. -/
def createB (n : ℕ) : FockSector n →ₗ[ℂ] FockSector (n + 1) where
  toFun u := WithLp.toLp 2 fun j : Fin (n + 2) ↦
    if h : 0 < j.val then csqrt j.val * u ⟨j.val - 1, by omega⟩ else 0
  map_add' u v := by
    ext j
    simp only [PiLp.add_apply]
    by_cases h : 0 < j.val <;> simp [h, mul_add]
  map_smul' c u := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases h : 0 < j.val
    · simp only [h, ↓reduceDIte]
      ring
    · simp [h]

@[simp]
theorem createB_apply (n : ℕ) (u : FockSector n) (j : Fin (n + 2)) :
    createB n u j = if h : 0 < j.val then csqrt j.val * u ⟨j.val - 1, by omega⟩ else 0 := rfl

/-- Mode-`a` number operator `Nₐ = a† a` on `FockSector n`. -/
def numberA (n : ℕ) : FockSector n →ₗ[ℂ] FockSector n where
  toFun u := WithLp.toLp 2 fun j : Fin (n + 1) ↦ ((n - j.val : ℕ) : ℂ) * u j
  map_add' u v := by ext j; simp [mul_add]
  map_smul' c u := by ext j; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
theorem numberA_apply (n : ℕ) (u : FockSector n) (j : Fin (n + 1)) :
    numberA n u j = ((n - j.val : ℕ) : ℂ) * u j := rfl

/-- Mode-`b` number operator `N_b = b† b` on `FockSector n`. -/
def numberB (n : ℕ) : FockSector n →ₗ[ℂ] FockSector n where
  toFun u := WithLp.toLp 2 fun j : Fin (n + 1) ↦ (j.val : ℂ) * u j
  map_add' u v := by ext j; simp [mul_add]
  map_smul' c u := by ext j; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
theorem numberB_apply (n : ℕ) (u : FockSector n) (j : Fin (n + 1)) :
    numberB n u j = (j.val : ℂ) * u j := rfl

theorem numberA_add_numberB (n : ℕ) :
    numberA n + numberB n = (n : ℂ) • (LinearMap.id : FockSector n →ₗ[ℂ] FockSector n) := by
  ext u j
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, numberA_apply, numberB_apply]
  have hle : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
  have hcast : ((n - j.val : ℕ) : ℂ) + (j.val : ℂ) = (n : ℂ) := by
    exact_mod_cast Nat.sub_add_cancel hle
  calc
    ((n - j.val : ℕ) : ℂ) * u j + (j.val : ℂ) * u j
      = (((n - j.val : ℕ) : ℂ) + (j.val : ℂ)) * u j := by ring
    _ = (n : ℂ) * u j := by rw [hcast]

theorem createA_comp_annihilateA_eq_numberA (n : ℕ) :
    createA n ∘ₗ annihilateA n = numberA (n + 1) := by
  ext u j
  simp only [LinearMap.comp_apply, createA_apply, annihilateA_apply, numberA_apply]
  by_cases h : j.val < n + 1
  · simp only [h, ↓reduceDIte]
    calc
      csqrt (n + 1 - j.val) * (csqrt (n + 1 - j.val) * u j)
        = (csqrt (n + 1 - j.val) * csqrt (n + 1 - j.val)) * u j := by ring
      _ = ((n + 1 - j.val : ℕ) : ℂ) * u j := by rw [csqrt_mul_csqrt]
  · have hj : j.val = n + 1 := Nat.eq_of_lt_succ_of_not_lt j.isLt h
    simp [hj]

theorem createB_comp_annihilateB_eq_numberB (n : ℕ) :
    createB n ∘ₗ annihilateB n = numberB (n + 1) := by
  ext u j
  simp only [LinearMap.comp_apply, createB_apply, annihilateB_apply, numberB_apply]
  by_cases h : 0 < j.val
  · simp only [h, ↓reduceDIte]
    have hsub : j.val - 1 + 1 = j.val := Nat.sub_add_cancel h
    have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin (n + 2)) = j := Fin.ext hsub
    rw [hfin, hsub]
    calc
      csqrt j.val * (csqrt j.val * u j) = (csqrt j.val * csqrt j.val) * u j := by ring
      _ = (j.val : ℂ) * u j := by rw [csqrt_mul_csqrt]
  · have hj : j.val = 0 := Nat.eq_zero_of_not_pos h
    simp [hj]

/-- Canonical Weyl–Heisenberg commutation relation `[a, a†] = I` on `FockSector (n + 1)`. -/
theorem annihilateA_comp_createA_sub_createA_comp_annihilateA :
    ∀ (n : ℕ),
      annihilateA (n + 1) ∘ₗ createA (n + 1) -
        createA n ∘ₗ annihilateA n =
      (LinearMap.id : FockSector (n + 1) →ₗ[ℂ] FockSector (n + 1))
  | 0 => by
      ext u j
      fin_cases j
      · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, PiLp.sub_apply,
          annihilateA_apply, createA_apply, Nat.lt_add_one, ↓reduceDIte, Nat.sub_zero]
        calc
          csqrt 2 * (csqrt 2 * u 0) - csqrt 1 * (csqrt 1 * u 0)
            = ((csqrt 2 * csqrt 2) - (csqrt 1 * csqrt 1)) * u 0 := by ring
          _ = u 0 := by rw [csqrt_mul_csqrt, csqrt_mul_csqrt]; norm_num
      · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, PiLp.sub_apply,
          annihilateA_apply, createA_apply, Nat.lt_add_one, ↓reduceDIte, Nat.add_sub_cancel,
          lt_self_iff_false, sub_zero]
        calc
          csqrt 1 * (csqrt 1 * u 1) = (csqrt 1 * csqrt 1) * u 1 := by ring
          _ = u 1 := by rw [csqrt_mul_csqrt]; norm_num
  | m + 1 => by
      ext u j
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, PiLp.sub_apply,
        annihilateA_apply, createA_apply]
      have hj : j.val < m + 3 := j.isLt
      simp only [hj, ↓reduceDIte]
      by_cases h : j.val < m + 2
      · simp only [h, ↓reduceDIte]
        have h1 : ((m + 3 - j.val : ℕ) : ℂ) - ((m + 2 - j.val : ℕ) : ℂ) = 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast
          ring
        calc
          csqrt (m + 3 - j.val) * (csqrt (m + 3 - j.val) * u j) -
              csqrt (m + 2 - j.val) * (csqrt (m + 2 - j.val) * u j)
            = ((csqrt (m + 3 - j.val) * csqrt (m + 3 - j.val)) -
                (csqrt (m + 2 - j.val) * csqrt (m + 2 - j.val))) * u j := by ring
          _ = (((m + 3 - j.val : ℕ) : ℂ) - ((m + 2 - j.val : ℕ) : ℂ)) * u j := by
                rw [csqrt_mul_csqrt, csqrt_mul_csqrt]
          _ = u j := by rw [h1, one_mul]
      · simp only [h, ↓reduceDIte, sub_zero]
        have hsub : m + 3 - j.val = 1 := by omega
        rw [hsub]
        calc
          csqrt 1 * (csqrt 1 * u j) = (csqrt 1 * csqrt 1) * u j := by ring
          _ = u j := by rw [csqrt_mul_csqrt]; norm_num

/-- Canonical Weyl–Heisenberg commutation relation `[b, b†] = I` on `FockSector (n + 1)`. -/
theorem annihilateB_comp_createB_sub_createB_comp_annihilateB :
    ∀ (n : ℕ),
      annihilateB (n + 1) ∘ₗ createB (n + 1) -
        createB n ∘ₗ annihilateB n =
      (LinearMap.id : FockSector (n + 1) →ₗ[ℂ] FockSector (n + 1))
  | 0 => by
      ext u j
      fin_cases j
      · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, PiLp.sub_apply,
          annihilateB_apply, createB_apply, zero_add, Nat.succ_pos, lt_self_iff_false,
          ↓reduceDIte, sub_zero]
        calc
          csqrt 1 * (csqrt 1 * u 0) = (csqrt 1 * csqrt 1) * u 0 := by ring
          _ = u 0 := by rw [csqrt_mul_csqrt]; norm_num
      · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, PiLp.sub_apply,
          annihilateB_apply, createB_apply, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
        calc
          csqrt 2 * (csqrt 2 * u 1) - csqrt 1 * (csqrt 1 * u 1)
            = ((csqrt 2 * csqrt 2) - (csqrt 1 * csqrt 1)) * u 1 := by ring
          _ = u 1 := by rw [csqrt_mul_csqrt, csqrt_mul_csqrt]; norm_num
  | m + 1 => by
      ext u j
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, PiLp.sub_apply,
        annihilateB_apply, createB_apply]
      have hpos : 0 < j.val + 1 := Nat.succ_pos _
      simp only [hpos, ↓reduceDIte]
      by_cases h : 0 < j.val
      · simp only [h, ↓reduceDIte]
        have hsub : j.val - 1 + 1 = j.val := Nat.sub_add_cancel h
        have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin (m + 3)) = j := Fin.ext hsub
        rw [hfin, hsub]
        calc
          csqrt (j.val + 1) * (csqrt (j.val + 1) * u j) - csqrt j.val * (csqrt j.val * u j)
            = ((csqrt (j.val + 1) * csqrt (j.val + 1)) - (csqrt j.val * csqrt j.val)) * u j := by
              ring
          _ = (((j.val + 1 : ℕ) : ℂ) - (j.val : ℂ)) * u j := by
                rw [csqrt_mul_csqrt, csqrt_mul_csqrt]
          _ = u j := by push_cast; ring
      · have hj : j.val = 0 := Nat.eq_zero_of_not_pos h
        simp only [h, ↓reduceDIte]
        have h0 : (⟨j.val + 1 - 1, by omega⟩ : Fin (m + 3)) = j := by ext; dsimp
        rw [h0, hj, zero_add, sub_zero]
        calc
          csqrt 1 * (csqrt 1 * u j) = (csqrt 1 * csqrt 1) * u j := by ring
          _ = u j := by rw [csqrt_mul_csqrt]; norm_num

/-- Commutativity between mode-`a` and mode-`b` operators: `[a, b†] = 0`. -/
theorem annihilateA_comp_createB_eq_createB_comp_annihilateA (n : ℕ) :
    annihilateA (n + 1) ∘ₗ createB (n + 1) = createB n ∘ₗ annihilateA n := by
  ext u j
  simp only [LinearMap.comp_apply, annihilateA_apply, createB_apply]
  by_cases h : 0 < j.val
  · simp only [h, ↓reduceDIte]
    have hsub : (n + 2) - j.val = (n + 1) - (j.val - 1) := by omega
    rw [hsub]
    ring
  · simp [h]

/-- Commutativity between mode-`b` and mode-`a` operators: `[b, a†] = 0`. -/
theorem annihilateB_comp_createA_eq_createA_comp_annihilateB (n : ℕ) :
    annihilateB (n + 1) ∘ₗ createA (n + 1) = createA n ∘ₗ annihilateB n := by
  ext u j
  simp only [LinearMap.comp_apply, annihilateB_apply, createA_apply]
  by_cases h : j.val < n + 1
  · have h1 : j.val + 1 < n + 2 := Nat.add_lt_add_right h 1
    simp only [h1, h, ↓reduceDIte]
    have hsub : n + 2 - (j.val + 1) = n + 1 - j.val := by omega
    rw [hsub]
    ring
  · have h1 : ¬ j.val + 1 < n + 2 := by omega
    simp [h1, h]

/-- Commutativity of annihilation operators: `[a, b] = 0`. -/
theorem annihilateA_comp_annihilateB_eq (n : ℕ) :
    annihilateA n ∘ₗ annihilateB (n + 1) = annihilateB n ∘ₗ annihilateA (n + 1) := by
  ext u j
  simp only [LinearMap.comp_apply, annihilateA_apply, annihilateB_apply]
  have hsub : n + 2 - (j.val + 1) = n + 1 - j.val := by omega
  rw [hsub]
  ring

/-- Commutativity of creation operators: `[a†, b†] = 0`. -/
theorem createA_comp_createB_eq (n : ℕ) :
    createA (n + 1) ∘ₗ createB n = createB (n + 1) ∘ₗ createA n := by
  ext u j
  simp only [LinearMap.comp_apply, createA_apply, createB_apply]
  by_cases h1 : j.val < n + 2
  · by_cases h2 : 0 < j.val
    · have h3 : j.val - 1 < n + 1 := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      have hsub : n + 2 - j.val = n + 1 - (j.val - 1) := by omega
      rw [hsub]
      ring
    · simp [h1, h2]
  · by_cases h2 : 0 < j.val
    · have h3 : ¬ j.val - 1 < n + 1 := by omega
      simp [h1, h2, h3]
    · simp [h1, h2]

/-- Adjointness `⟪a† u, v⟫ = ⟪u, a v⟫`. -/
theorem inner_createA_left (n : ℕ) (u : FockSector n) (v : FockSector (n + 1)) :
    ⟪createA n u, v⟫_ℂ = ⟪u, annihilateA n v⟫_ℂ := by
  simp only [PiLp.inner_apply, createA_apply, annihilateA_apply, RCLike.inner_apply]
  rw [Fin.sum_univ_castSucc (n := n + 1)]
  simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
    map_zero, mul_zero, add_zero]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [map_mul, conj_csqrt, mul_assoc]
    exact mul_left_comm (G := ℂ) _ _ _

/-- Adjointness `⟪b† u, v⟫ = ⟪u, b v⟫`. -/
theorem inner_createB_left (n : ℕ) (u : FockSector n) (v : FockSector (n + 1)) :
    ⟪createB n u, v⟫_ℂ = ⟪u, annihilateB n v⟫_ℂ := by
  simp only [PiLp.inner_apply, createB_apply, annihilateB_apply, RCLike.inner_apply]
  rw [Fin.sum_univ_succ (n := n + 1)]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, map_zero, mul_zero, Fin.val_succ,
    Nat.succ_pos, Nat.add_sub_cancel, zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [map_mul, conj_csqrt, mul_assoc]
    exact mul_left_comm (G := ℂ) _ _ _

/-- Schwinger raising generator `K₊ = a b†` on `FockSector n`. -/
def schwingerPlus (n : ℕ) : FockSector n →ₗ[ℂ] FockSector n :=
  annihilateA n ∘ₗ createB n

/-- Schwinger lowering generator `K₋ = a† b` on `FockSector n`. -/
def schwingerMinus : (n : ℕ) → FockSector n →ₗ[ℂ] FockSector n
  | 0 => 0
  | m + 1 => createA m ∘ₗ annihilateB m

/-- Schwinger Cartan generator `K₃ = (1 / 2) • (b† b - a† a)` on `FockSector n`. -/
def schwingerThird (n : ℕ) : FockSector n →ₗ[ℂ] FockSector n :=
  ((1 / 2 : ℂ)) • (numberB n - numberA n)

@[simp]
theorem schwingerPlus_apply (n : ℕ) (u : FockSector n) (j : Fin (n + 1)) :
    schwingerPlus n u j =
      if h : 0 < j.val then
        csqrt (n + 1 - j.val) * csqrt j.val * u ⟨j.val - 1, by omega⟩
      else 0 := by
  simp only [schwingerPlus, LinearMap.comp_apply, annihilateA_apply, createB_apply]
  by_cases h : 0 < j.val <;> simp [h, mul_assoc]

@[simp]
theorem schwingerMinus_apply (n : ℕ) (u : FockSector n) (j : Fin (n + 1)) :
    schwingerMinus n u j =
      if h : j.val < n then
        csqrt (n - j.val) * csqrt (j.val + 1) * u ⟨j.val + 1, by omega⟩
      else 0 := by
  cases n with
  | zero =>
      simp [schwingerMinus]
  | succ m =>
      simp only [schwingerMinus, LinearMap.comp_apply, createA_apply, annihilateB_apply]
      by_cases h : j.val < m + 1
      · simp [h, mul_assoc]
      · simp [h]

@[simp]
theorem schwingerThird_apply (n : ℕ) (u : FockSector n) (j : Fin (n + 1)) :
    schwingerThird n u j = ((j.val : ℂ) - (n : ℂ) / 2) * u j := by
  simp only [schwingerThird, LinearMap.smul_apply, LinearMap.sub_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, numberB_apply, numberA_apply]
  have hle : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
  rw [Nat.cast_sub hle]
  ring

theorem schwingerPlus_fockKet (n : ℕ) (k : Fin (n + 1)) :
    schwingerPlus n (fockKet n k) =
      if h : k.val + 1 < n + 1 then
        (csqrt (n - k.val) * csqrt (k.val + 1)) • fockKet n ⟨k.val + 1, h⟩
      else 0 := by
  ext j
  simp only [schwingerPlus_apply, fockKet_apply]
  by_cases hj : 0 < j.val
  · simp only [hj, ↓reduceDIte]
    by_cases hk : k.val + 1 < n + 1
    · simp only [hk, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul, fockKet_apply]
      by_cases hjk : j = ⟨k.val + 1, hk⟩
      · subst hjk
        have hfin : (⟨k.val + 1 - 1, by omega⟩ : Fin (n + 1)) = k := by ext; dsimp
        simp
      · have hfin : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) ≠ k := by
          intro h
          apply hjk
          ext
          have hv : j.val - 1 = k.val := congrArg Fin.val h
          dsimp
          omega
        simp [hjk, hfin]
    · simp only [hk, ↓reduceDIte, PiLp.zero_apply]
      have hne : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) ≠ k := by
        intro h
        have hv : j.val - 1 = k.val := congrArg Fin.val h
        omega
      simp [hne]
  · simp only [hj, ↓reduceDIte]
    by_cases hk : k.val + 1 < n + 1
    · have hne : j ≠ ⟨k.val + 1, hk⟩ := by
        intro h
        have hv : j.val = k.val + 1 := congrArg Fin.val h
        omega
      simp [hk, hne]
    · simp [hk]

theorem schwingerMinus_fockKet (n : ℕ) (k : Fin (n + 1)) :
    schwingerMinus n (fockKet n k) =
      if h : 0 < k.val then
        (csqrt (n + 1 - k.val) * csqrt k.val) • fockKet n ⟨k.val - 1, by omega⟩
      else 0 := by
  ext j
  simp only [schwingerMinus_apply, fockKet_apply]
  by_cases hj : j.val < n
  · simp only [hj, ↓reduceDIte]
    by_cases hk : 0 < k.val
    · simp only [hk, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul, fockKet_apply]
      by_cases hjk : j = ⟨k.val - 1, by omega⟩
      · simp only [hjk, ↓reduceIte, mul_one]
        have hfin : (⟨k.val - 1 + 1, by omega⟩ : Fin (n + 1)) = k := by ext; dsimp; omega
        have hsub : n - (k.val - 1) = n + 1 - k.val := by omega
        have hadd : k.val - 1 + 1 = k.val := Nat.sub_add_cancel hk
        simp [hsub, hadd]
      · have hfin : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ≠ k := by
          intro h
          apply hjk
          ext
          have hv : j.val + 1 = k.val := congrArg Fin.val h
          dsimp
          omega
        simp [hjk, hfin]
    · simp only [hk, ↓reduceDIte, PiLp.zero_apply]
      have hne : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ≠ k := by
        intro h
        have hv : j.val + 1 = k.val := congrArg Fin.val h
        omega
      simp [hne]
  · simp only [hj, ↓reduceDIte]
    by_cases hk : 0 < k.val
    · have hne : j ≠ ⟨k.val - 1, by omega⟩ := by
        intro h
        have hv : j.val = k.val - 1 := congrArg Fin.val h
        omega
      simp [hk, hne]
    · simp [hk]

theorem schwingerThird_fockKet (n : ℕ) (k : Fin (n + 1)) :
    schwingerThird n (fockKet n k) = ((k.val : ℂ) - (n : ℂ) / 2) • fockKet n k := by
  ext j
  simp only [schwingerThird_apply, fockKet_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : j = k <;> simp [h]

/-- `su(2)` commutation relation `[K₊, K₋] = 2 K₃`. -/
theorem comm_schwingerPlus_schwingerMinus (n : ℕ) :
    schwingerPlus n ∘ₗ schwingerMinus n - schwingerMinus n ∘ₗ schwingerPlus n =
      (2 : ℂ) • schwingerThird n := by
  ext u j
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, schwingerPlus_apply, schwingerMinus_apply, schwingerThird_apply]
  have hle : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
  by_cases hpos : 0 < j.val <;> by_cases hlt : j.val < n
  · have h1 : j.val - 1 < n := by omega
    have h2 : 0 < j.val + 1 := Nat.succ_pos _
    have hfin1 : (⟨j.val - 1 + 1, by omega⟩ : Fin (n + 1)) = j := by ext; dsimp; omega
    have hfin2 : (⟨j.val + 1 - 1, by omega⟩ : Fin (n + 1)) = j := by ext; dsimp
    simp only [hpos, hlt, h1, h2, ↓reduceDIte, hfin1, hfin2]
    have hsub1 : n - (j.val - 1) = n + 1 - j.val := by omega
    have hsub2 : n + 1 - (j.val + 1) = n - j.val := by omega
    have hsub3 : j.val - 1 + 1 = j.val := Nat.sub_add_cancel hpos
    rw [hsub1, hsub2, hsub3]
    have hprod1 :
        (csqrt (n + 1 - j.val) * csqrt j.val) * (csqrt (n + 1 - j.val) * csqrt j.val) =
          ((n + 1 - j.val : ℕ) : ℂ) * (j.val : ℂ) := by
      calc
        _ = (csqrt (n + 1 - j.val) * csqrt (n + 1 - j.val)) * (csqrt j.val * csqrt j.val) := by ring
        _ = ((n + 1 - j.val : ℕ) : ℂ) * (j.val : ℂ) := by rw [csqrt_mul_csqrt, csqrt_mul_csqrt]
    have hprod2 :
        (csqrt (n - j.val) * csqrt (j.val + 1)) * (csqrt (n - j.val) * csqrt (j.val + 1)) =
          ((n - j.val : ℕ) : ℂ) * ((j.val + 1 : ℕ) : ℂ) := by
      calc
        _ = (csqrt (n - j.val) * csqrt (n - j.val)) * (csqrt (j.val + 1) * csqrt (j.val + 1)) := by
          ring
        _ = ((n - j.val : ℕ) : ℂ) * ((j.val + 1 : ℕ) : ℂ) := by
              rw [csqrt_mul_csqrt, csqrt_mul_csqrt]
    calc
      csqrt (n + 1 - j.val) * csqrt j.val * (csqrt (n + 1 - j.val) * csqrt j.val * u j) -
          csqrt (n - j.val) * csqrt (j.val + 1) * (csqrt (n - j.val) * csqrt (j.val + 1) * u j)
        = (((csqrt (n + 1 - j.val) * csqrt j.val) * (csqrt (n + 1 - j.val) * csqrt j.val)) -
            ((csqrt (n - j.val) * csqrt (j.val + 1)) * (csqrt (n - j.val) * csqrt (j.val +
              1)))) * u j := by
              ring
      _ = (((n + 1 - j.val : ℕ) : ℂ) * (j.val : ℂ) -
            ((n - j.val : ℕ) : ℂ) * ((j.val + 1 : ℕ) : ℂ)) * u j := by
              rw [hprod1, hprod2]
      _ = 2 * (((j.val : ℂ) - (n : ℂ) / 2) * u j) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub hle]
              push_cast
              ring
  · have hj : j.val = n := by omega
    simp only [hpos, hlt, ↓reduceDIte]
    have h1 : j.val - 1 < n := by omega
    have hfin1 : (⟨j.val - 1 + 1, by omega⟩ : Fin (n + 1)) = j := by ext; dsimp; omega
    simp only [h1, ↓reduceDIte, hfin1]
    have hsub1 : n - (j.val - 1) = n + 1 - j.val := by omega
    have hsub3 : j.val - 1 + 1 = j.val := Nat.sub_add_cancel hpos
    rw [hsub1, hsub3]
    have hprod1 :
        (csqrt (n + 1 - j.val) * csqrt j.val) * (csqrt (n + 1 - j.val) * csqrt j.val) =
          ((n + 1 - j.val : ℕ) : ℂ) * (j.val : ℂ) := by
      calc
        _ = (csqrt (n + 1 - j.val) * csqrt (n + 1 - j.val)) * (csqrt j.val * csqrt j.val) := by ring
        _ = ((n + 1 - j.val : ℕ) : ℂ) * (j.val : ℂ) := by rw [csqrt_mul_csqrt, csqrt_mul_csqrt]
    calc
      csqrt (n + 1 - j.val) * csqrt j.val * (csqrt (n + 1 - j.val) * csqrt j.val * u j) - 0
        = ((csqrt (n + 1 - j.val) * csqrt j.val) * (csqrt (n +
          1 - j.val) * csqrt j.val)) * u j := by
              ring
      _ = ((n + 1 - j.val : ℕ) : ℂ) * (j.val : ℂ) * u j := by rw [hprod1]
      _ = 2 * (((j.val : ℂ) - (n : ℂ) / 2) * u j) := by
              simp only [hj, Nat.add_sub_cancel_left, Nat.cast_one, one_mul]
              ring
  · have hj : j.val = 0 := Nat.eq_zero_of_not_pos hpos
    simp only [hpos, hlt, ↓reduceDIte]
    have h2 : 0 < j.val + 1 := Nat.succ_pos _
    have hfin2 : (⟨j.val + 1 - 1, by omega⟩ : Fin (n + 1)) = j := by ext; dsimp
    simp only [h2, ↓reduceDIte, hfin2]
    have hsub2 : n + 1 - (j.val + 1) = n - j.val := by omega
    rw [hsub2]
    have hprod2 :
        (csqrt (n - j.val) * csqrt (j.val + 1)) * (csqrt (n - j.val) * csqrt (j.val + 1)) =
          ((n - j.val : ℕ) : ℂ) * ((j.val + 1 : ℕ) : ℂ) := by
      calc
        _ = (csqrt (n - j.val) * csqrt (n - j.val)) * (csqrt (j.val + 1) * csqrt (j.val + 1)) := by
          ring
        _ = ((n - j.val : ℕ) : ℂ) * ((j.val + 1 : ℕ) : ℂ) := by
              rw [csqrt_mul_csqrt, csqrt_mul_csqrt]
    calc
      0 - csqrt (n - j.val) * csqrt (j.val + 1) * (csqrt (n - j.val) * csqrt (j.val + 1) * u j)
        = -((csqrt (n - j.val) * csqrt (j.val + 1)) * (csqrt (n - j.val) * csqrt (j.val +
          1))) * u j := by
              ring
      _ = -(((n - j.val : ℕ) : ℂ) * ((j.val + 1 : ℕ) : ℂ)) * u j := by rw [hprod2]
      _ = 2 * (((j.val : ℂ) - (n : ℂ) / 2) * u j) := by
              simp only [hj, Nat.sub_zero, zero_add, Nat.cast_one, mul_one, Nat.cast_zero]
              ring
  · have hj0 : j.val = 0 := Nat.eq_zero_of_not_pos hpos
    have hjn : j.val = n := by omega
    have hn0 : n = 0 := by omega
    subst hn0
    simp

/-- `su(2)` commutation relation `[K₃, K₊] = K₊`. -/
theorem comm_schwingerThird_schwingerPlus (n : ℕ) :
    schwingerThird n ∘ₗ schwingerPlus n - schwingerPlus n ∘ₗ schwingerThird n =
      schwingerPlus n := by
  ext u j
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, PiLp.sub_apply, schwingerThird_apply,
    schwingerPlus_apply]
  by_cases h : 0 < j.val
  · simp only [h, ↓reduceDIte]
    have hcast : ((j.val - 1 : ℕ) : ℂ) = (j.val : ℂ) - 1 := by
      rw [Nat.cast_sub h, Nat.cast_one]
    rw [hcast]
    ring
  · simp [h]

/-- `su(2)` commutation relation `[K₃, K₋] = -K₋`. -/
theorem comm_schwingerThird_schwingerMinus (n : ℕ) :
    schwingerThird n ∘ₗ schwingerMinus n - schwingerMinus n ∘ₗ schwingerThird n =
      -schwingerMinus n := by
  ext u j
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, PiLp.sub_apply,
    PiLp.neg_apply, schwingerThird_apply, schwingerMinus_apply]
  by_cases h : j.val < n
  · simp only [h, ↓reduceDIte, Nat.cast_add, Nat.cast_one]
    ring
  · simp [h]

attribute [local instance] LieRing.ofAssociativeRing in
/-- For `n ≥ 1`, the Schwinger triple `(2 K₃, K₊, K₋)` forms a nontrivial `sl(2, ℂ)`-triple in
`Module.End ℂ (FockSector n)`. -/
theorem isSl2Triple_schwinger {n : ℕ} (hn : 1 ≤ n) :
    IsSl2Triple (L := Module.End ℂ (FockSector n))
      ((2 : ℂ) • schwingerThird n) (schwingerPlus n) (schwingerMinus n) where
  h_ne_zero := by
    intro h0
    have heval := congrArg (fun (f : Module.End ℂ (FockSector n)) ↦ f (fockKet n 0) 0) h0
    simp only [LinearMap.smul_apply, LinearMap.zero_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul, schwingerThird_apply, fockKet_apply, Fin.val_zero, CharP.cast_eq_zero,
      zero_sub, ↓reduceIte, mul_one] at heval
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply hn0
    linear_combination -heval
  lie_e_f := by
    change schwingerPlus n ∘ₗ schwingerMinus n - schwingerMinus n ∘ₗ schwingerPlus n = _
    exact comm_schwingerPlus_schwingerMinus n
  lie_h_e_nsmul := by
    change ((2 : ℂ) • schwingerThird n) ∘ₗ schwingerPlus n -
      schwingerPlus n ∘ₗ ((2 : ℂ) • schwingerThird n) = 2 • schwingerPlus n
    rw [LinearMap.smul_comp, LinearMap.comp_smul, ← smul_sub, comm_schwingerThird_schwingerPlus,
      two_smul, two_smul]
  lie_h_f_nsmul := by
    change ((2 : ℂ) • schwingerThird n) ∘ₗ schwingerMinus n -
      schwingerMinus n ∘ₗ ((2 : ℂ) • schwingerThird n) = -(2 • schwingerMinus n)
    rw [LinearMap.smul_comp, LinearMap.comp_smul, ← smul_sub, comm_schwingerThird_schwingerMinus,
      two_smul, two_smul, neg_add_rev]

/-- Quadratic `su(2)` Casimir identity on `FockSector n`:
`K₃² + (1 / 2) • (K₊ K₋ + K₋ K₊) = (n / 2) (n / 2 + 1) • id`. -/
theorem schwingerCasimir_eq (n : ℕ) :
    schwingerThird n ∘ₗ schwingerThird n +
      ((1 / 2 : ℂ)) • (schwingerPlus n ∘ₗ schwingerMinus n +
        schwingerMinus n ∘ₗ schwingerPlus n) =
      (((n : ℂ) / 2) * ((n : ℂ) / 2 + 1)) •
        (LinearMap.id : FockSector n →ₗ[ℂ] FockSector n) := by
  ext u j
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, schwingerThird_apply, schwingerPlus_apply,
    schwingerMinus_apply]
  have hle : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
  by_cases hpos : 0 < j.val <;> by_cases hlt : j.val < n
  · have h1 : j.val - 1 < n := by omega
    have h2 : 0 < j.val + 1 := Nat.succ_pos _
    have hfin1 : (⟨j.val - 1 + 1, by omega⟩ : Fin (n + 1)) = j := by ext; dsimp; omega
    have hfin2 : (⟨j.val + 1 - 1, by omega⟩ : Fin (n + 1)) = j := by ext; dsimp
    simp only [hpos, hlt, h1, h2, ↓reduceDIte, hfin1, hfin2]
    have hsub1 : n - (j.val - 1) = n + 1 - j.val := by omega
    have hsub2 : n + 1 - (j.val + 1) = n - j.val := by omega
    have hsub3 : j.val - 1 + 1 = j.val := Nat.sub_add_cancel hpos
    rw [hsub1, hsub2, hsub3]
    have hprod1 :
        (csqrt (n + 1 - j.val) * csqrt j.val) * (csqrt (n + 1 - j.val) * csqrt j.val) =
          ((n + 1 - j.val : ℕ) : ℂ) * (j.val : ℂ) := by
      calc
        _ = (csqrt (n + 1 - j.val) * csqrt (n + 1 - j.val)) * (csqrt j.val * csqrt j.val) := by ring
        _ = ((n + 1 - j.val : ℕ) : ℂ) * (j.val : ℂ) := by rw [csqrt_mul_csqrt, csqrt_mul_csqrt]
    have hprod2 :
        (csqrt (n - j.val) * csqrt (j.val + 1)) * (csqrt (n - j.val) * csqrt (j.val + 1)) =
          ((n - j.val : ℕ) : ℂ) * ((j.val + 1 : ℕ) : ℂ) := by
      calc
        _ = (csqrt (n - j.val) * csqrt (n - j.val)) * (csqrt (j.val + 1) * csqrt (j.val + 1)) := by
          ring
        _ = ((n - j.val : ℕ) : ℂ) * ((j.val + 1 : ℕ) : ℂ) := by
              rw [csqrt_mul_csqrt, csqrt_mul_csqrt]
    calc
      ((j.val : ℂ) - (n : ℂ) / 2) * (((j.val : ℂ) - (n : ℂ) / 2) * u j) +
          1 / 2 * (csqrt (n + 1 - j.val) * csqrt j.val *
            (csqrt (n + 1 - j.val) * csqrt j.val * u j) +
            csqrt (n - j.val) * csqrt (j.val + 1) *
              (csqrt (n - j.val) * csqrt (j.val + 1) * u j))
        = (((j.val : ℂ) - (n : ℂ) / 2) ^ 2 +
            1 / 2 * (((csqrt (n + 1 - j.val) * csqrt j.val) * (csqrt (n +
              1 - j.val) * csqrt j.val)) +
              ((csqrt (n - j.val) * csqrt (j.val + 1)) * (csqrt (n - j.val) * csqrt (j.val +
                1))))) *
            u j := by ring
      _ = (((j.val : ℂ) - (n : ℂ) / 2) ^ 2 +
            1 / 2 * (((n + 1 - j.val : ℕ) : ℂ) * (j.val : ℂ) +
              ((n - j.val : ℕ) : ℂ) * ((j.val + 1 : ℕ) : ℂ))) * u j := by
              rw [hprod1, hprod2]
      _ = ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1)) * u j := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub hle]
              push_cast
              ring
  · have hj : j.val = n := by omega
    simp only [hpos, hlt, ↓reduceDIte]
    have h1 : j.val - 1 < n := by omega
    have hfin1 : (⟨j.val - 1 + 1, by omega⟩ : Fin (n + 1)) = j := by ext; dsimp; omega
    simp only [h1, ↓reduceDIte, hfin1]
    have hsub1 : n - (j.val - 1) = n + 1 - j.val := by omega
    have hsub3 : j.val - 1 + 1 = j.val := Nat.sub_add_cancel hpos
    rw [hsub1, hsub3]
    have hprod1 :
        (csqrt (n + 1 - j.val) * csqrt j.val) * (csqrt (n + 1 - j.val) * csqrt j.val) =
          ((n + 1 - j.val : ℕ) : ℂ) * (j.val : ℂ) := by
      calc
        _ = (csqrt (n + 1 - j.val) * csqrt (n + 1 - j.val)) * (csqrt j.val * csqrt j.val) := by ring
        _ = ((n + 1 - j.val : ℕ) : ℂ) * (j.val : ℂ) := by rw [csqrt_mul_csqrt, csqrt_mul_csqrt]
    calc
      ((j.val : ℂ) - (n : ℂ) / 2) * (((j.val : ℂ) - (n : ℂ) / 2) * u j) +
          1 / 2 * (csqrt (n + 1 - j.val) * csqrt j.val *
            (csqrt (n + 1 - j.val) * csqrt j.val * u j) + 0)
        = (((j.val : ℂ) - (n : ℂ) / 2) ^ 2 +
            1 / 2 * ((csqrt (n + 1 - j.val) * csqrt j.val) * (csqrt (n +
              1 - j.val) * csqrt j.val))) *
            u j := by ring
      _ = (((j.val : ℂ) - (n : ℂ) / 2) ^ 2 +
            1 / 2 * (((n + 1 - j.val : ℕ) : ℂ) * (j.val : ℂ))) * u j := by rw [hprod1]
      _ = ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1)) * u j := by
              simp only [hj, Nat.add_sub_cancel_left, Nat.cast_one, one_mul]
              ring
  · have hj : j.val = 0 := Nat.eq_zero_of_not_pos hpos
    simp only [hpos, hlt, ↓reduceDIte]
    have h2 : 0 < j.val + 1 := Nat.succ_pos _
    have hfin2 : (⟨j.val + 1 - 1, by omega⟩ : Fin (n + 1)) = j := by ext; dsimp
    simp only [h2, ↓reduceDIte, hfin2]
    have hsub2 : n + 1 - (j.val + 1) = n - j.val := by omega
    rw [hsub2]
    have hprod2 :
        (csqrt (n - j.val) * csqrt (j.val + 1)) * (csqrt (n - j.val) * csqrt (j.val + 1)) =
          ((n - j.val : ℕ) : ℂ) * ((j.val + 1 : ℕ) : ℂ) := by
      calc
        _ = (csqrt (n - j.val) * csqrt (n - j.val)) * (csqrt (j.val + 1) * csqrt (j.val + 1)) := by
          ring
        _ = ((n - j.val : ℕ) : ℂ) * ((j.val + 1 : ℕ) : ℂ) := by
              rw [csqrt_mul_csqrt, csqrt_mul_csqrt]
    calc
      ((j.val : ℂ) - (n : ℂ) / 2) * (((j.val : ℂ) - (n : ℂ) / 2) * u j) +
          1 / 2 * (0 + csqrt (n - j.val) * csqrt (j.val + 1) *
            (csqrt (n - j.val) * csqrt (j.val + 1) * u j))
        = (((j.val : ℂ) - (n : ℂ) / 2) ^ 2 +
            1 / 2 * ((csqrt (n - j.val) * csqrt (j.val + 1)) * (csqrt (n - j.val) * csqrt (j.val +
              1)))) *
            u j := by ring
      _ = (((j.val : ℂ) - (n : ℂ) / 2) ^ 2 +
            1 / 2 * (((n - j.val : ℕ) : ℂ) * ((j.val + 1 : ℕ) : ℂ))) * u j := by rw [hprod2]
      _ = ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1)) * u j := by
              simp only [hj, Nat.sub_zero, zero_add, Nat.cast_one, mul_one, Nat.cast_zero]
              ring
  · have hj0 : j.val = 0 := Nat.eq_zero_of_not_pos hpos
    have hjn : j.val = n := by omega
    have hn0 : n = 0 := by omega
    subst hn0
    simp

/-- `K₊` and `K₋` are Hermitian conjugates on `FockSector n`: `⟪K₊ u, v⟫ = ⟪u, K₋ v⟫`. -/
theorem inner_schwingerPlus_left (n : ℕ) (u v : FockSector n) :
    ⟪schwingerPlus n u, v⟫_ℂ = ⟪u, schwingerMinus n v⟫_ℂ := by
  cases n with
  | zero =>
      simp only [schwingerPlus, schwingerMinus, LinearMap.comp_apply, LinearMap.zero_apply,
        inner_zero_right]
      have h0 : annihilateA 0 (createB 0 u) = 0 := by
        ext j
        fin_cases j
        simp [annihilateA_apply, createB_apply]
      rw [h0, inner_zero_left]
  | succ m =>
      have h1 := inner_createA_left (m + 1) v (createB (m + 1) u)
      have h2 := inner_createB_left (m + 1) u (createA (m + 1) v)
      have h3 := LinearMap.congr_fun (annihilateB_comp_createA_eq_createA_comp_annihilateB m) v
      simp only [schwingerPlus, schwingerMinus, LinearMap.comp_apply] at h3 ⊢
      rw [← h3, ← h2]
      calc
        ⟪annihilateA (m + 1) (createB (m + 1) u), v⟫_ℂ
          = (starRingEnd ℂ) ⟪v, annihilateA (m + 1) (createB (m + 1) u)⟫_ℂ :=
              (inner_conj_symm _ _).symm
        _ = (starRingEnd ℂ) ⟪createA (m + 1) v, createB (m + 1) u⟫_ℂ := by rw [← h1]
        _ = ⟪createB (m + 1) u, createA (m + 1) v⟫_ℂ := inner_conj_symm _ _

/-- `K₃` is self-adjoint on `FockSector n`: `⟪K₃ u, v⟫ = ⟪u, K₃ v⟫`. -/
theorem inner_schwingerThird_left (n : ℕ) (u v : FockSector n) :
    ⟪schwingerThird n u, v⟫_ℂ = ⟪u, schwingerThird n v⟫_ℂ := by
  simp only [PiLp.inner_apply, schwingerThird_apply, RCLike.inner_apply, map_mul,
    map_sub, map_div₀, Complex.conj_natCast]
  simp only [map_ofNat]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Iterated action of `K₊` on the lowest-weight state `|0⟩ₙ = |n, 0⟩`:
`(K₊ ^ k) |0⟩ₙ = √(n! * k! / (n - k)!) |k⟩ₙ` for `k ≤ n`. -/
theorem schwingerPlus_pow_fockKet_zero (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ((schwingerPlus n) ^ k) (fockKet n ⟨0, Nat.succ_pos n⟩) =
        ((Real.sqrt ((n.factorial * k.factorial : ℕ) / ((n - k).factorial : ℝ)) : ℝ) : ℂ) •
          fockKet n ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, hk => by
      have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      simp [div_self hpos.ne']
  | k + 1, hk => by
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      rw [pow_succ', mul_apply_eq_comp, schwingerPlus_pow_fockKet_zero n k hk_le,
        map_smul, schwingerPlus_fockKet]
      have hlt : k + 1 < n + 1 := Nat.lt_succ_of_le hk
      simp only [hlt, ↓reduceDIte, smul_smul]
      congr 1
      simp only [csqrt, ← Complex.ofReal_mul]
      congr 1
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hfac1 : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
        have h1 := Nat.factorial_succ (n - (k + 1))
        rwa [← hsub] at h1
      have hfac2 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      have hpos_nk : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr (by omega)
      have hpos_fac : (0 : ℝ) < ((n - (k + 1)).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity)]
      congr 1
      rw [hfac1, hfac2]
      push_cast
      field_simp [hpos_nk.ne', hpos_fac.ne']

/-- Standard spin-`n/2` `su(2)` Perelomov coherent state on `FockSector n`:
`|z⟩_{SU(2)} = (1 + ‖z‖²) ^ (-n / 2) ∑_{k=0}^n √(n choose k) z^k |k⟩ₙ`. -/
def su2CoherentState (n : ℕ) (z : ℂ) : FockSector n :=
  (((1 + ‖z‖ ^ 2) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) •
    ∑ k : Fin (n + 1),
      (((Real.sqrt (n.choose k.val) : ℝ) : ℂ) * z ^ k.val) • fockKet n k

@[simp]
theorem su2CoherentState_apply (n : ℕ) (z : ℂ) (j : Fin (n + 1)) :
    su2CoherentState n z j =
      (((1 + ‖z‖ ^ 2) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        (((Real.sqrt (n.choose j.val) : ℝ) : ℂ) * z ^ j.val) := by
  simp [su2CoherentState, PiLp.smul_apply, Finset.sum_apply, fockKet_apply]

@[simp]
theorem su2CoherentState_zero (n : ℕ) :
    su2CoherentState n 0 = fockKet n ⟨0, Nat.succ_pos n⟩ := by
  ext j
  simp only [su2CoherentState_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.one_rpow, Complex.ofReal_one, one_mul, fockKet_apply]
  by_cases hj : j = ⟨0, Nat.succ_pos n⟩
  · subst hj; simp
  · have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [hj0, show j ≠ 0 from hj]

/-- Inner product of two standard `su(2)` Perelomov coherent states on `FockSector n`. -/
theorem inner_su2CoherentState (n : ℕ) (z₁ z₂ : ℂ) :
    ⟪su2CoherentState n z₁, su2CoherentState n z₂⟫_ℂ =
      (((1 + ‖z₁‖ ^ 2) ^ (-(n : ℝ) / 2) * (1 + ‖z₂‖ ^ 2) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        (1 + conj z₁ * z₂) ^ n := by
  simp only [PiLp.inner_apply, su2CoherentState_apply, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal, map_pow]
  have hsum :
      (∑ j : Fin (n + 1),
        (((1 + ‖z₂‖ ^ 2) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          (((Real.sqrt (n.choose j.val) : ℝ) : ℂ) * z₂ ^ j.val) *
          ((((1 + ‖z₁‖ ^ 2) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            (((Real.sqrt (n.choose j.val) : ℝ) : ℂ) * conj z₁ ^ j.val))) =
      (((1 + ‖z₁‖ ^ 2) ^ (-(n : ℝ) / 2) * (1 + ‖z₂‖ ^ 2) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ∑ j : Fin (n + 1), (n.choose j.val : ℂ) * (conj z₁ * z₂) ^ j.val := by
    rw [Finset.mul_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq :
        ((Real.sqrt (n.choose j.val) : ℝ) : ℂ) * ((Real.sqrt (n.choose j.val) : ℝ) : ℂ) =
          (n.choose j.val : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    calc
      _ = (((1 + ‖z₁‖ ^ 2) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            (((1 + ‖z₂‖ ^ 2) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
            (((Real.sqrt (n.choose j.val) : ℝ) : ℂ) * ((Real.sqrt (n.choose j.val) : ℝ) : ℂ)) *
            (conj z₁ ^ j.val * z₂ ^ j.val) := by ring
      _ = _ := by rw [hsq, ← mul_pow]; ring
  rw [hsum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (n.choose k : ℂ) * (conj z₁ * z₂) ^ k)]
  have hbin := add_pow (conj z₁ * z₂) (1 : ℂ) n
  rw [add_comm] at hbin
  rw [hbin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [one_pow, mul_one]
  ring

/-- Every standard `su(2)` Perelomov coherent state `su2CoherentState n z` has unit norm. -/
theorem norm_su2CoherentState (n : ℕ) (z : ℂ) :
    ‖su2CoherentState n z‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_su2CoherentState]
  have hcz : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
  rw [hcz, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    RCLike.re_to_complex, Complex.ofReal_re]
  have hbase : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hpow :
      (1 + ‖z‖ ^ 2) ^ (-(n : ℝ) / 2) * (1 + ‖z‖ ^ 2) ^ (-(n : ℝ) / 2) *
        (1 + ‖z‖ ^ 2) ^ n = 1 := by
    rw [← Real.rpow_add hbase, ← Real.rpow_natCast (1 + ‖z‖ ^ 2) n, ← Real.rpow_add hbase]
    have hexp : -(n : ℝ) / 2 + -(n : ℝ) / 2 + (n : ℝ) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  rw [hpow, Real.sqrt_one]

end

end

end RepresentationTheory.SU2.SchwingerBoson
