module

public import PaperLib.Algebra.Lie.NLie
public import PaperLib.Algebra.TransposedPoisson.Basic
public import PaperLib.Algebra.TransposedPoisson.ThreeLie

import Mathlib.Tactic.FinCases

/-!
# Transposed Poisson $n$-Lie Algebras, Wronskian Lifts, and the BBGW Conjecture

Coordinate-free foundations for transposed Poisson $n$-Lie algebras ($n = m + 2 \ge 2$) over a
commutative ring `R`, without assuming a multiplicative identity on `L`:

1. **Predicates (`AlternatingMap.IsTransposedPoissonNLie`)**: Filippov `(m + 2)`-Lie brackets
   satisfying the transposed Leibniz rule `(m + 2) • (h * μ x) = ∑ i, μ (update x i (h * x i))`.
2. **Low-arity bridges**: equivalences with `LinearMap.IsTransposedPoissonBracket` at arity `2`
   (`Fin 2`) and `AlternatingMap.IsTransposedPoisson3Lie` at arity `3` (`Fin 3`), together with a
   concrete binary family induced by `Derivation.transposedBracket`.
3. **Wronskian lifts (`AlternatingMap.wronskianLift`)**: the `(m + 3)`-ary alternating bracket
   `wronskianLift μ D x = ∑ i, (-1)^i • (D (x i) * μ (i.removeNth x))`, together with
   preservation of commuting derivations (`AlternatingMap.IsNLieDerivation.wronskianLift_of_comm`).
4. **Canonical conjecture (`AlternatingMap.TransposedPoissonNLieConjecture`)**: the open
   Bai--Bai--Guo--Wu conjecture predicting that `μ.wronskianLift D` is a transposed Poisson
   `(m + 3)`-Lie bracket over characteristic-zero fields whenever `D` is a common derivation of
   `(L, *)` and `(L, μ)`.

## Main declarations

* `AlternatingMap.IsTransposedPoissonNLie`,
  `AlternatingMap.IsTransposedPoissonNLie.isNLieBracket`,
  `AlternatingMap.IsTransposedPoissonNLie.transposedLeibniz`,
  `AlternatingMap.IsTransposedPoissonNLie.smul_transposedLeibniz`
* `AlternatingMap.isTransposedPoissonNLie_iff_isTransposedPoissonBracket`,
  `AlternatingMap.isTransposedPoissonNLie_iff_isTransposedPoisson3Lie`,
  `AlternatingMap.isTransposedPoissonNLie_ofSkewBilinear_transposedBracket`
* `AlternatingMap.wronskianLift`, `AlternatingMap.wronskianLift_cons`,
  `AlternatingMap.IsNLieDerivation.wronskianLift_of_comm`
* `AlternatingMap.TransposedPoissonNLieConjecture`,
  `AlternatingMap.transposedPoissonNLieConjecture_iff`,
  `AlternatingMap.TransposedPoissonNLieConjecture.apply`

## References

* Junyuan Huang, Xueqing Chen, Zhiqi Chen, Ming Ding, *On a conjecture of transposed Poisson
  $n$-Lie algebras*, arXiv:2312.04010 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace AlternatingMap

section Helpers

private lemma removeNth_zero_cons {L : Type*} {k : ℕ} (a : L) (v : Fin k → L) :
    (0 : Fin (k + 1)).removeNth (Fin.cons a v : Fin (k + 1) → L) = v := by
  ext i; simp [Fin.removeNth_apply]

private lemma removeNth_succ_cons {L : Type*} {k : ℕ} (i : Fin (k + 1)) (a : L)
    (v : Fin (k + 1) → L) :
    i.succ.removeNth (Fin.cons a v : Fin (k + 2) → L) =
      (Fin.cons a (i.removeNth v) : Fin (k + 1) → L) := by
  ext r
  cases r using Fin.cases with
  | zero => rfl
  | succ r' => simp [Fin.removeNth_apply]

private lemma removeNth_update_succAbove {L : Type*} {k : ℕ} (v : Fin (k + 1) → L)
    (i : Fin (k + 1)) (r : Fin k) (z : L) :
    i.removeNth (Function.update v (i.succAbove r) z) = Function.update (i.removeNth v) r z := by
  ext s
  simp [Fin.removeNth_apply, Function.update_apply]

private lemma removeNth_update_of_le {L : Type*} {n : ℕ} (v : Fin (n + 2) → L)
    {i j : Fin (n + 1)} (hij : i ≤ j) (z : L) :
    i.castSucc.removeNth (Function.update v j.succ z) =
      j.insertNth z (j.removeNth (i.castSucc.removeNth v)) := by
  rw [Fin.insertNth_removeNth]
  ext k
  simp only [Fin.removeNth_apply, Function.update_apply]
  have hs : i.castSucc.succAbove j = j.succ :=
    Fin.succAbove_of_le_castSucc i.castSucc j (Fin.castSucc_le_castSucc_iff.mpr hij)
  have hiff : i.castSucc.succAbove k = j.succ ↔ k = j :=
    ⟨fun h ↦ Fin.succAbove_right_injective (h.trans hs.symm), fun h ↦ h ▸ hs⟩
  simp [hiff]

private lemma removeNth_update_of_lt {L : Type*} {n : ℕ} (v : Fin (n + 2) → L)
    {i j : Fin (n + 1)} (hij : i ≤ j) (z : L) :
    j.succ.removeNth (Function.update v i.castSucc z) =
      i.insertNth z (i.removeNth (j.succ.removeNth v)) := by
  rw [Fin.insertNth_removeNth]
  ext k
  simp only [Fin.removeNth_apply, Function.update_apply]
  have hs : j.succ.succAbove i = i.castSucc :=
    Fin.succAbove_of_castSucc_lt j.succ i (Fin.castSucc_lt_succ_iff.mpr hij)
  have hiff : j.succ.succAbove k = i.castSucc ↔ k = i :=
    ⟨fun h ↦ Fin.succAbove_right_injective (h.trans hs.symm), fun h ↦ h ▸ hs⟩
  simp [hiff]

private lemma neg_one_pow_removeNth_update_add_zero {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {n : ℕ} (μ : L [⋀^Fin (n + 1)]→ₗ[R] L) (v : Fin (n + 2) → L)
    {i j : Fin (n + 2)} (hij : i ≠ j) (z : L) :
    (-1 : ℤ) ^ (i : ℕ) • μ (i.removeNth (Function.update v j z)) +
        (-1 : ℤ) ^ (j : ℕ) • μ (j.removeNth (Function.update v i z)) = 0 := by
  suffices hlt : ∀ {a b : Fin (n + 2)}, a < b →
      (-1 : ℤ) ^ (a : ℕ) • μ (a.removeNth (Function.update v b z)) +
        (-1 : ℤ) ^ (b : ℕ) • μ (b.removeNth (Function.update v a z)) = 0 by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt h
    · rw [add_comm]; exact hlt h
  intro a b hab
  obtain ⟨p, hp⟩ : ∃ p : Fin (n + 1), p.castSucc = a :=
    Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hab)
  obtain ⟨q, hq⟩ : ∃ q : Fin (n + 1), q.succ = b :=
    Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hab)
  subst hp hq
  have hpq : p ≤ q := by simpa [Fin.castSucc_lt_succ_iff] using hab
  have hswap_rem : p.removeNth (q.succ.removeNth v) = q.removeNth (p.castSucc.removeNth v) := by
    rw [Fin.removeNth_removeNth_eq_swap]
    have hp1 : p.predAbove q.succ = q := by simp [Fin.predAbove, hpq]
    have hp2 : q.succ.succAbove p = p.castSucc :=
      Fin.succAbove_of_castSucc_lt q.succ p (Fin.castSucc_lt_succ_iff.mpr hpq)
    rw [hp1, hp2]
  rw [removeNth_update_of_le v hpq z, removeNth_update_of_lt v hpq z,
    ← hswap_rem, μ.map_insertNth, μ.map_insertNth]
  simp only [smul_smul, Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg, mul_one]
  rw [← pow_add, neg_mul, ← pow_add, add_comm (q : ℕ) (p : ℕ), neg_smul, add_neg_cancel]

private lemma sum_eq_add_sum_ite_ne {L : Type*} [AddCommGroup L] {n : ℕ}
    (j : Fin n) (f : Fin n → L) :
    ∑ i : Fin n, f i = f j + ∑ i : Fin n, if i = j then 0 else f i := by
  have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)).symm
  have h2 := (Finset.add_sum_erase Finset.univ (fun i ↦ if i = j then 0 else f i)
    (Finset.mem_univ j)).symm
  rw [ite_eq_left rfl, zero_add] at h2
  rw [h1, h2]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ (ite_eq_right (Finset.ne_of_mem_erase hi)).symm

private lemma sum_ite_ne_eq_sum_succAbove {L : Type*} [AddCommGroup L] {n : ℕ}
    (j : Fin (n + 1)) (f : Fin (n + 1) → L) :
    (∑ i : Fin (n + 1), if i = j then 0 else f i) = ∑ k : Fin n, f (j.succAbove k) := by
  have hsplit : ∑ i : Fin (n + 1), f i = f j + ∑ k : Fin n, f (j.succAbove k) :=
    Fin.sum_univ_succAbove f j
  rw [sum_eq_add_sum_ite_ne j f] at hsplit
  exact add_left_cancel hsplit

end Helpers

section Definitions

variable {R L : Type*} [CommRing R] [NonUnitalCommRing L] [Module R L]

/-- An alternating `(m + 2)`-ary map `μ : L [⋀^Fin (m + 2)]→ₗ[R] L` is a *transposed Poisson
`(m + 2)`-Lie bracket* on `L` if `μ` is a Filippov `(m + 2)`-Lie bracket satisfying the transposed
Leibniz rule `(m + 2) • (h * μ x) = ∑ i, μ (Function.update x i (h * x i))`. -/
@[expose] def IsTransposedPoissonNLie {m : ℕ} (μ : L [⋀^Fin (m + 2)]→ₗ[R] L) : Prop :=
  μ.IsNLieBracket ∧
    ∀ (h : L) (x : Fin (m + 2) → L),
      ((m + 2 : ℕ) • (h * μ x)) = ∑ i : Fin (m + 2), μ (Function.update x i (h * x i))

/-- Definitional unfolding of `AlternatingMap.IsTransposedPoissonNLie`. -/
theorem isTransposedPoissonNLie_def {m : ℕ} (μ : L [⋀^Fin (m + 2)]→ₗ[R] L) :
    μ.IsTransposedPoissonNLie =
      (μ.IsNLieBracket ∧ ∀ (h : L) (x : Fin (m + 2) → L),
        ((m + 2 : ℕ) • (h * μ x)) = ∑ i : Fin (m + 2), μ (Function.update x i (h * x i))) :=
  rfl

/-- Characterization of `AlternatingMap.IsTransposedPoissonNLie`. -/
@[simp, grind =] theorem isTransposedPoissonNLie_iff {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[R] L} :
    μ.IsTransposedPoissonNLie ↔
      μ.IsNLieBracket ∧ ∀ (h : L) (x : Fin (m + 2) → L),
        ((m + 2 : ℕ) • (h * μ x)) = ∑ i : Fin (m + 2), μ (Function.update x i (h * x i)) :=
  Iff.rfl

/-- Underlying Filippov `(m + 2)`-Lie bracket property of a transposed Poisson `(m + 2)`-Lie
bracket. -/
theorem IsTransposedPoissonNLie.isNLieBracket {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[R] L}
    (hμ : μ.IsTransposedPoissonNLie) : μ.IsNLieBracket :=
  hμ.1

/-- Transposed Leibniz rule for a transposed Poisson `(m + 2)`-Lie bracket. -/
theorem IsTransposedPoissonNLie.transposedLeibniz {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[R] L}
    (hμ : μ.IsTransposedPoissonNLie) (h : L) (x : Fin (m + 2) → L) :
    ((m + 2 : ℕ) • (h * μ x)) = ∑ i : Fin (m + 2), μ (Function.update x i (h * x i)) :=
  hμ.2 h x

/-- `R`-scalar form of the transposed Leibniz condition in `IsTransposedPoissonNLie`. -/
theorem IsTransposedPoissonNLie.smul_transposedLeibniz {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[R] L}
    (hμ : μ.IsTransposedPoissonNLie) (h : L) (x : Fin (m + 2) → L) :
    ((m + 2 : ℕ) : R) • (h * μ x) = ∑ i : Fin (m + 2), μ (Function.update x i (h * x i)) := by
  rw [Nat.cast_smul_eq_nsmul]
  exact hμ.transposedLeibniz h x

/-- The zero alternating map is a transposed Poisson `(m + 2)`-Lie bracket. -/
theorem isTransposedPoissonNLie_zero {m : ℕ} :
    (0 : L [⋀^Fin (m + 2)]→ₗ[R] L).IsTransposedPoissonNLie :=
  ⟨isNLieBracket_zero, fun _ _ ↦ by simp⟩

/-- Negating a transposed Poisson `(m + 2)`-Lie bracket preserves the Filippov identity and
transposed Leibniz rule. -/
theorem IsTransposedPoissonNLie.neg {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[R] L}
    (hμ : μ.IsTransposedPoissonNLie) : (-μ).IsTransposedPoissonNLie := by
  refine ⟨fun y x ↦ ?_, fun h x ↦ ?_⟩
  · have hcons : ∀ (a : L) (v : Fin (m + 1) → L),
        μ (Fin.cons (-a) v) = -μ (Fin.cons a v) := fun a v ↦ by
      simpa only [rightAdjoint_apply] using map_neg (μ.rightAdjoint v) a
    simp only [neg_apply, hcons, neg_neg]
    exact hμ.isNLieBracket.filippov y x
  · simp only [neg_apply, mul_neg, smul_neg, Finset.sum_neg_distrib, neg_inj]
    exact hμ.transposedLeibniz h x

/-- Rescaling a transposed Poisson `(m + 2)`-Lie bracket by a scalar `r : R` preserves the
transposed Poisson `(m + 2)`-Lie condition. -/
theorem IsTransposedPoissonNLie.smul [SMulCommClass R L L] {m : ℕ}
    {μ : L [⋀^Fin (m + 2)]→ₗ[R] L} (hμ : μ.IsTransposedPoissonNLie) (r : R) :
    (r • μ).IsTransposedPoissonNLie := by
  refine ⟨fun y x ↦ ?_, fun h x ↦ ?_⟩
  · have hcons : ∀ (a : L) (v : Fin (m + 1) → L),
        μ (Fin.cons (r • a) v) = r • μ (Fin.cons a v) := fun a v ↦ by
      simpa only [rightAdjoint_apply] using map_smul (μ.rightAdjoint v) r a
    simp only [smul_apply, hcons, smul_smul]
    rw [hμ.isNLieBracket.filippov y x, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm (r * r) _ _
  · simp only [smul_apply, mul_smul_comm, smul_comm (m + 2 : ℕ) r, ← Finset.smul_sum]
    rw [hμ.transposedLeibniz h x]

end Definitions

section LowArityBridges

variable {R L : Type*} [CommRing R] [NonUnitalCommRing L] [Module R L]

/-- An alternating binary map `μ : L [⋀^Fin 2]→ₗ[R] L` is a transposed Poisson `2`-Lie bracket if
and only if `μ.toBilinear` is a transposed Poisson bracket in the sense of
`LinearMap.IsTransposedPoissonBracket`. -/
theorem isTransposedPoissonNLie_iff_isTransposedPoissonBracket (μ : L [⋀^Fin 2]→ₗ[R] L) :
    μ.IsTransposedPoissonNLie ↔ μ.toBilinear.IsTransposedPoissonBracket := by
  rw [isTransposedPoissonNLie_iff, LinearMap.isTransposedPoissonBracket_iff,
    isNLieBracket_iff_isLieBracket]
  refine and_congr Iff.rfl ?_
  constructor
  · intro hTL x y z
    have h := hTL z ![x, y]
    rw [Fin.sum_univ_two] at h
    have hu0 : Function.update ![x, y] 0 (z * ![x, y] 0) = ![z * x, y] := by
      ext i; fin_cases i <;> rfl
    have hu1 : Function.update ![x, y] 1 (z * ![x, y] 1) = ![x, z * y] := by
      ext i; fin_cases i <;> rfl
    rw [hu0, hu1] at h
    exact h
  · intro hTL h x
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx, Fin.sum_univ_two]
    have hu0 : Function.update ![x 0, x 1] 0 (h * ![x 0, x 1] 0) = ![h * x 0, x 1] := by
      ext i; fin_cases i <;> rfl
    have hu1 : Function.update ![x 0, x 1] 1 (h * ![x 0, x 1] 1) = ![x 0, h * x 1] := by
      ext i; fin_cases i <;> rfl
    rw [hu0, hu1]
    exact hTL (x 0) (x 1) h

/-- An alternating ternary map `μ : L [⋀^Fin 3]→ₗ[R] L` is a transposed Poisson `3`-Lie bracket
if and only if it satisfies `AlternatingMap.IsTransposedPoisson3Lie`. -/
theorem isTransposedPoissonNLie_iff_isTransposedPoisson3Lie (μ : L [⋀^Fin 3]→ₗ[R] L) :
    μ.IsTransposedPoissonNLie ↔ μ.IsTransposedPoisson3Lie := by
  rw [isTransposedPoissonNLie_iff, isTransposedPoisson3Lie_iff,
    isNLieBracket_iff_isThreeLieBracket]
  refine and_congr Iff.rfl ?_
  constructor
  · intro hTL x y z u
    have h := hTL u ![x, y, z]
    rw [Fin.sum_univ_three] at h
    have hu0 : Function.update ![x, y, z] 0 (u * ![x, y, z] 0) = ![u * x, y, z] := by
      ext i; fin_cases i <;> rfl
    have hu1 : Function.update ![x, y, z] 1 (u * ![x, y, z] 1) = ![x, u * y, z] := by
      ext i; fin_cases i <;> rfl
    have hu2 : Function.update ![x, y, z] 2 (u * ![x, y, z] 2) = ![x, y, u * z] := by
      ext i; fin_cases i <;> rfl
    rwa [hu0, hu1, hu2] at h
  · intro hTL u v
    have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rw [hv, Fin.sum_univ_three]
    have hu0 : Function.update ![v 0, v 1, v 2] 0 (u * ![v 0, v 1, v 2] 0) =
        ![u * v 0, v 1, v 2] := by
      ext i; fin_cases i <;> rfl
    have hu1 : Function.update ![v 0, v 1, v 2] 1 (u * ![v 0, v 1, v 2] 1) =
        ![v 0, u * v 1, v 2] := by
      ext i; fin_cases i <;> rfl
    have hu2 : Function.update ![v 0, v 1, v 2] 2 (u * ![v 0, v 1, v 2] 2) =
        ![v 0, v 1, u * v 2] := by
      ext i; fin_cases i <;> rfl
    rw [hu0, hu1, hu2]
    exact hTL (v 0) (v 1) (v 2) u

end LowArityBridges

section UnitalWitness

/-- Any `R`-derivation `D : Derivation R A A` on a commutative unital `R`-algebra induces a
transposed Poisson `2`-Lie bracket via `AlternatingMap.ofSkewBilinear D.transposedBracket`. -/
theorem isTransposedPoissonNLie_ofSkewBilinear_transposedBracket {R A : Type*} [CommRing R]
    [CommRing A] [Algebra R A] (D : Derivation R A A) :
    (ofSkewBilinear D.transposedBracket
      (fun x ↦ D.transposedBracket_apply x x ▸ sub_self (x * D x))).IsTransposedPoissonNLie := by
  rw [isTransposedPoissonNLie_iff_isTransposedPoissonBracket, toBilinear_ofSkewBilinear]
  exact D.isTransposedPoissonBracket_transposedBracket

end UnitalWitness

section WronskianLift

variable {R L : Type*} [CommRing R] [NonUnitalCommRing L] [Module R L]

private lemma neg_one_pow_smul_removeNth_swap {m : ℕ} (μ : L [⋀^Fin (m + 2)]→ₗ[R] L)
    (D : L →ₗ[R] L) (v : Fin (m + 3) → L) {a b : Fin (m + 3)} (hab : a ≠ b)
    (hv : v a = v b) :
    (-1 : ℤ) ^ (a : ℕ) • (D (v a) * μ (a.removeNth v)) +
      (-1 : ℤ) ^ (b : ℕ) • (D (v b) * μ (b.removeNth v)) = 0 := by
  have hswap := neg_one_pow_removeNth_update_add_zero μ v hab (v a)
  have ha : a.removeNth (Function.update v b (v a)) = a.removeNth v := by
    rw [hv, Function.update_eq_self]
  have hb : b.removeNth (Function.update v a (v a)) = b.removeNth v := by
    rw [Function.update_eq_self]
  rw [ha, hb] at hswap
  rw [← hv, ← mul_smul_comm, ← mul_smul_comm, ← mul_add, hswap, mul_zero]

variable [IsScalarTower R L L] [SMulCommClass R L L]

/-- The *Wronskian lift* of an `(m + 2)`-ary alternating map `μ : L [⋀^Fin (m + 2)]→ₗ[R] L`
along an `R`-linear map `D : L →ₗ[R] L`:
`wronskianLift μ D x = ∑ i, (-1)^i • (D (x i) * μ (i.removeNth x))`. -/
@[expose] def wronskianLift {m : ℕ} (μ : L [⋀^Fin (m + 2)]→ₗ[R] L) (D : L →ₗ[R] L) :
    L [⋀^Fin (m + 3)]→ₗ[R] L where
  toFun x := ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • (D (x i) * μ (i.removeNth x))
  map_update_add' v i a b := by
    cases Subsingleton.elim ‹DecidableEq (Fin (m + 3))› (instDecidableEqFin (m + 3))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases eq_or_ne j i with rfl | hji
    · have hrem₁ : j.removeNth (Function.update v j (a + b)) = j.removeNth v := by
        ext r; simp [Fin.removeNth_apply, Fin.succAbove_ne]
      have hrem₂ : j.removeNth (Function.update v j a) = j.removeNth v := by
        ext r; simp [Fin.removeNth_apply, Fin.succAbove_ne]
      have hrem₃ : j.removeNth (Function.update v j b) = j.removeNth v := by
        ext r; simp [Fin.removeNth_apply, Fin.succAbove_ne]
      rw [Function.update_self, Function.update_self, Function.update_self,
        hrem₁, hrem₂, hrem₃, map_add, add_mul, smul_add]
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hji.symm
      rw [Function.update_of_ne hji, Function.update_of_ne hji, Function.update_of_ne hji,
        ← hr, removeNth_update_succAbove, removeNth_update_succAbove, removeNth_update_succAbove,
        μ.map_update_add, mul_add, smul_add]
  map_update_smul' v i r a := by
    cases Subsingleton.elim ‹DecidableEq (Fin (m + 3))› (instDecidableEqFin (m + 3))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases eq_or_ne j i with rfl | hji
    · have hrem₁ : j.removeNth (Function.update v j (r • a)) = j.removeNth v := by
        ext s; simp [Fin.removeNth_apply, Fin.succAbove_ne]
      have hrem₂ : j.removeNth (Function.update v j a) = j.removeNth v := by
        ext s; simp [Fin.removeNth_apply, Fin.succAbove_ne]
      rw [Function.update_self, Function.update_self, hrem₁, hrem₂, map_smul, smul_mul_assoc,
        smul_comm, RingHom.id_apply]
    · obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hji.symm
      rw [Function.update_of_ne hji, Function.update_of_ne hji, ← hs,
        removeNth_update_succAbove, removeNth_update_succAbove, μ.map_update_smul,
        RingHom.id_apply, mul_smul_comm, smul_comm]
  map_eq_zero_of_eq' v a b hv hab := by
    rw [← Finset.sum_add_sum_compl {a, b}]
    have hpair : ∑ i ∈ ({a, b} : Finset (Fin (m + 3))),
        (-1 : ℤ) ^ (i : ℕ) • (D (v i) * μ (i.removeNth v)) = 0 := by
      rw [Finset.sum_pair hab]
      exact neg_one_pow_smul_removeNth_swap μ D v hab hv
    have hrest : ∑ i ∈ ({a, b} : Finset (Fin (m + 3)))ᶜ,
        (-1 : ℤ) ^ (i : ℕ) • (D (v i) * μ (i.removeNth v)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq (Ne.symm hi.1)
      obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq (Ne.symm hi.2)
      have hpq : p ≠ q := fun h ↦ hab (hp.symm.trans (h ▸ hq))
      have heq : (i.removeNth v) p = (i.removeNth v) q := by
        simpa only [Fin.removeNth_apply, hp, hq] using hv
      rw [μ.map_eq_zero_of_eq (i.removeNth v) heq hpq, mul_zero, smul_zero]
    rw [hpair, hrest, zero_add]

/-- Definitional unfolding of `AlternatingMap.wronskianLift`. -/
theorem wronskianLift_def {m : ℕ} (μ : L [⋀^Fin (m + 2)]→ₗ[R] L) (D : L →ₗ[R] L)
    (x : Fin (m + 3) → L) :
    μ.wronskianLift D x =
      ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • (D (x i) * μ (i.removeNth x)) :=
  rfl

/-- Pointwise evaluation of `AlternatingMap.wronskianLift`. -/
@[simp, grind =] theorem wronskianLift_apply {m : ℕ} (μ : L [⋀^Fin (m + 2)]→ₗ[R] L)
    (D : L →ₗ[R] L) (x : Fin (m + 3) → L) :
    μ.wronskianLift D x =
      ∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ) • (D (x i) * μ (i.removeNth x)) :=
  rfl

/-- The Wronskian lift of the zero alternating map is zero. -/
@[simp] theorem wronskianLift_zero_bracket {m : ℕ} (D : L →ₗ[R] L) :
    (0 : L [⋀^Fin (m + 2)]→ₗ[R] L).wronskianLift D = 0 := by
  ext x
  simp

/-- Evaluation of `wronskianLift` on `Fin.cons a x`. -/
theorem wronskianLift_cons {m : ℕ} (μ : L [⋀^Fin (m + 2)]→ₗ[R] L) (D : L →ₗ[R] L)
    (a : L) (x : Fin (m + 2) → L) :
    μ.wronskianLift D (Fin.cons a x) =
      D a * μ x +
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) •
          (D (x i) * μ (Fin.cons a (i.removeNth x))) := by
  rw [wronskianLift_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, removeNth_zero_cons,
    Fin.val_succ, Fin.cons_succ, removeNth_succ_cons]

/-- If `D₁` is a multiplicative derivation, an `(m + 2)`-Lie derivation of `μ`, and commutes
with `D₂ : L →ₗ[R] L`, then `D₁` is an `(m + 3)`-Lie derivation of `μ.wronskianLift D₂`. -/
theorem IsNLieDerivation.wronskianLift_of_comm {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[R] L}
    {D₁ D₂ : L →ₗ[R] L} (hD₁_mul : D₁.IsMulDerivation) (hD₁_lie : μ.IsNLieDerivation D₁)
    (hcomm : D₁ ∘ₗ D₂ = D₂ ∘ₗ D₁) :
    (μ.wronskianLift D₂).IsNLieDerivation D₁ := by
  intro x
  have hc : ∀ a : L, D₁ (D₂ a) = D₂ (D₁ a) := LinearMap.congr_fun hcomm
  have h1 : D₁ (μ.wronskianLift D₂ x) =
      (∑ s : Fin (m + 3), (-1 : ℤ) ^ (s : ℕ) • (D₂ (D₁ (x s)) * μ (s.removeNth x))) +
      ∑ i : Fin (m + 3), ∑ s : Fin (m + 3), if s = i then 0 else
        (-1 : ℤ) ^ (i : ℕ) • (D₂ (x i) * μ (i.removeNth (Function.update x s (D₁ (x s))))) := by
    have hrew : ∀ i : Fin (m + 3),
        D₁ ((-1 : ℤ) ^ (i : ℕ) • (D₂ (x i) * μ (i.removeNth x))) =
          (-1 : ℤ) ^ (i : ℕ) • (μ (i.removeNth x) * D₁ (D₂ (x i))) +
          (-1 : ℤ) ^ (i : ℕ) • (D₂ (x i) * D₁ (μ (i.removeNth x))) := fun i ↦ by
      rw [map_zsmul, hD₁_mul, smul_add, add_comm]
    rw [wronskianLift_apply, map_sum]
    simp_rw [hrew, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hc, mul_comm (μ _)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hD₁_lie.map_apply (i.removeNth x), Finset.mul_sum, Finset.smul_sum]
      rw [sum_ite_ne_eq_sum_succAbove i]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [removeNth_update_succAbove, Fin.removeNth_apply]
  have h2 : (∑ s : Fin (m + 3), μ.wronskianLift D₂ (Function.update x s (D₁ (x s)))) =
      (∑ s : Fin (m + 3), (-1 : ℤ) ^ (s : ℕ) • (D₂ (D₁ (x s)) * μ (s.removeNth x))) +
      ∑ s : Fin (m + 3), ∑ i : Fin (m + 3), if i = s then 0 else
        (-1 : ℤ) ^ (i : ℕ) • (D₂ (x i) * μ (i.removeNth (Function.update x s (D₁ (x s))))) := by
    have hterm : ∀ s : Fin (m + 3),
        μ.wronskianLift D₂ (Function.update x s (D₁ (x s))) =
          (-1 : ℤ) ^ (s : ℕ) • (D₂ (D₁ (x s)) * μ (s.removeNth x)) +
          ∑ i : Fin (m + 3), if i = s then 0 else
            (-1 : ℤ) ^ (i : ℕ) •
              (D₂ (x i) * μ (i.removeNth (Function.update x s (D₁ (x s))))) := by
      intro s
      rw [wronskianLift_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
      congr 1
      · have hs : s.removeNth (Function.update x s (D₁ (x s))) = s.removeNth x := by
          ext r; simp [Fin.removeNth_apply, Fin.succAbove_ne]
        rw [Function.update_self, hs]
      · rw [← Finset.add_sum_erase Finset.univ (fun i ↦ if i = s then (0 : L) else _)
          (Finset.mem_univ s), ite_eq_left rfl, zero_add]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have his : i ≠ s := Finset.ne_of_mem_erase hi
        rw [ite_eq_right his, Function.update_of_ne his]
    simp_rw [hterm, Finset.sum_add_distrib]
  rw [h1, h2]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by simp [eq_comm]

end WronskianLift

section ConjectureDef

universe u v

/-- The **Bai--Bai--Guo--Wu conjecture** (2023): over any field `K` of characteristic `0`,
any (not necessarily unital) commutative associative `K`-algebra `L`, any `m : ℕ`, any transposed
Poisson `(m + 2)`-Lie bracket `μ` on `L`, and any common derivation `D` of `(L, *)` and `(L, μ)`,
the Wronskian lift `μ.wronskianLift D` is a transposed Poisson `(m + 3)`-Lie bracket. -/
@[expose] def TransposedPoissonNLieConjecture : Prop :=
  ∀ (K : Type u) (L : Type v) [Field K] [CharZero K] [NonUnitalCommRing L]
    [Module K L] [IsScalarTower K L L] [SMulCommClass K L L]
    (m : ℕ) (μ : L [⋀^Fin (m + 2)]→ₗ[K] L) (D : L →ₗ[K] L),
    μ.IsTransposedPoissonNLie → D.IsMulDerivation → μ.IsNLieDerivation D →
      (μ.wronskianLift D).IsTransposedPoissonNLie

/-- Definitional unfolding of `AlternatingMap.TransposedPoissonNLieConjecture`. -/
theorem transposedPoissonNLieConjecture_def :
    TransposedPoissonNLieConjecture.{u, v} =
      (∀ (K : Type u) (L : Type v) [Field K] [CharZero K] [NonUnitalCommRing L]
        [Module K L] [IsScalarTower K L L] [SMulCommClass K L L]
        (m : ℕ) (μ : L [⋀^Fin (m + 2)]→ₗ[K] L) (D : L →ₗ[K] L),
        μ.IsTransposedPoissonNLie → D.IsMulDerivation → μ.IsNLieDerivation D →
          (μ.wronskianLift D).IsTransposedPoissonNLie) :=
  rfl

/-- Characterization of `AlternatingMap.TransposedPoissonNLieConjecture`. -/
@[simp, grind =] theorem transposedPoissonNLieConjecture_iff :
    TransposedPoissonNLieConjecture.{u, v} ↔
      ∀ (K : Type u) (L : Type v) [Field K] [CharZero K] [NonUnitalCommRing L]
        [Module K L] [IsScalarTower K L L] [SMulCommClass K L L]
        (m : ℕ) (μ : L [⋀^Fin (m + 2)]→ₗ[K] L) (D : L →ₗ[K] L),
        μ.IsTransposedPoissonNLie → D.IsMulDerivation → μ.IsNLieDerivation D →
          (μ.wronskianLift D).IsTransposedPoissonNLie :=
  Iff.rfl

/-- Specialization of `AlternatingMap.TransposedPoissonNLieConjecture` to an explicit algebra and
bracket. -/
theorem TransposedPoissonNLieConjecture.apply (hConj : TransposedPoissonNLieConjecture.{u, v})
    {K : Type u} {L : Type v} [Field K] [CharZero K] [NonUnitalCommRing L]
    [Module K L] [IsScalarTower K L L] [SMulCommClass K L L]
    {m : ℕ} {μ : L [⋀^Fin (m + 2)]→ₗ[K] L} {D : L →ₗ[K] L}
    (hμ : μ.IsTransposedPoissonNLie) (hD_mul : D.IsMulDerivation)
    (hD_lie : μ.IsNLieDerivation D) :
    (μ.wronskianLift D).IsTransposedPoissonNLie :=
  hConj K L m μ D hμ hD_mul hD_lie

/-- Base case: the Wronskian lift of the trivial `0` bracket along any linear endomorphism is a
transposed Poisson `(m + 3)`-Lie bracket. -/
theorem isTransposedPoissonNLie_wronskianLift_zero {R L : Type*} [CommRing R]
    [NonUnitalCommRing L] [Module R L] [IsScalarTower R L L] [SMulCommClass R L L]
    (m : ℕ) (D : L →ₗ[R] L) :
    ((0 : L [⋀^Fin (m + 2)]→ₗ[R] L).wronskianLift D).IsTransposedPoissonNLie := by
  rw [wronskianLift_zero_bracket]
  exact isTransposedPoissonNLie_zero

end ConjectureDef

end AlternatingMap
