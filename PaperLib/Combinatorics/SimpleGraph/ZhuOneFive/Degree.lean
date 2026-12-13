/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.EdgeSpan
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Degree in a Block of Variables

For a finite set `J` of variables we bound the `J`-degree of every monomial of a polynomial from
below, from above and strictly from above, and show that the factorial-weighted pairing vanishes as
soon as two such bounds are incompatible. We also record how `edgeSum` and `edgeDiff` look on an
edge `s(a, b)`.

## Main definitions

* `jdeg J m`: the degree `∑_{v ∈ J} m v` of the monomial `x ^ m` in the variables of `J`.
* `JDegGE J d p`, `JDegLE J d p`, `JDegLT J d p`: every monomial of `p` has `J`-degree at least, at
  most, less than `d`.

## Main results

* `factorialPair_eq_zero_of_jDegGE_of_jDegLT`: the pairing of two polynomials with incompatible
  `J`-degrees vanishes.
* `exists_prod_add_eq_of_jDegGE`, `exists_prod_add_eq_of_jDegLE`: splitting a product of binomials
  by `J`-degree.

All results are proved under the standard Lean axioms.

## References

* [Zhu2022] Xuding Zhu, *Every nice graph is (1,5)-choosable*, J. Combin. Theory Ser. B **157**
  (2022), 524–551, DOI `10.1016/j.jctb.2022.08.006` (`arXiv:2104.05410`), the degree
  bookkeeping in the proof of Lemma 2.
-/

public section

open Finset MvPolynomial
open scoped Pointwise

namespace PaperLib.ZhuOneFive

variable {σ ι : Type*}

/-! ### 1. Edge Polynomials on `s(a, b)` -/

theorem edgeSum_mk (a b : σ) : edgeSum s(a, b) = X a + X b := by
  have h : s((Quot.out s(a, b)).fst, (Quot.out s(a, b)).snd) = s(a, b) := Quot.out_eq _
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp only [edgeSum, h₁, h₂]
  exact add_comm _ _

theorem edgeDiff_mk (a b : σ) :
    edgeDiff s(a, b) = X a - X b ∨ edgeDiff s(a, b) = -(X a - X b) := by
  have h : s((Quot.out s(a, b)).fst, (Quot.out s(a, b)).snd) = s(a, b) := Quot.out_eq _
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · left; simp only [edgeDiff, h₁, h₂]
  · right; simp only [edgeDiff, h₁, h₂, neg_sub]

theorem edgeDiff_ne_zero {e : Sym2 σ} (he : ¬ e.IsDiag) : edgeDiff e ≠ 0 := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff] at he
    rcases edgeDiff_mk a b with h | h <;> rw [h]
    · exact sub_ne_zero.mpr ((X_injective (R := ℝ)).ne he)
    · exact neg_ne_zero.mpr (sub_ne_zero.mpr ((X_injective (R := ℝ)).ne he))

theorem edgeQ_ne_zero {E : Finset (Sym2 σ)} (hE : ∀ e ∈ E, ¬ e.IsDiag) : edgeQ E ≠ 0 :=
  prod_ne_zero_iff.mpr fun e he ↦ edgeDiff_ne_zero (hE e he)

private theorem support_edgeDiff_mk [DecidableEq σ] (a b : σ) :
    (edgeDiff s(a, b)).support ⊆ {Finsupp.single a 1, Finsupp.single b 1} := by
  have h : (X a - X b : MvPolynomial σ ℝ).support ⊆ {Finsupp.single a 1, Finsupp.single b 1} :=
    (support_sub _ _ _).trans (by simp [support_X])
  rcases edgeDiff_mk a b with h' | h' <;> rw [h']
  · exact h
  · rwa [support_neg]

/-- Every monomial of `Q_E` picks one end of each edge of `E`. -/
theorem exists_eq_sum_single_of_mem_support_edgeQ {E : Finset (Sym2 σ)}
    {m : σ →₀ ℕ} (hm : m ∈ (edgeQ E).support) :
    ∃ w : Sym2 σ → σ, (∀ e ∈ E, w e ∈ e) ∧ m = ∑ e ∈ E, Finsupp.single (w e) 1 := by
  classical
  induction E using Finset.induction_on generalizing m with
  | empty =>
    refine ⟨fun e ↦ (Quot.out e).fst, by simp, ?_⟩
    simp only [edgeQ, prod_empty] at hm
    simpa using hm
  | insert e E he ih =>
    rw [edgeQ_insert he] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
    obtain ⟨w, hw, rfl⟩ := ih hb
    induction e using Sym2.ind with
    | _ x y =>
      have ha' := support_edgeDiff_mk x y ha
      simp only [mem_insert, mem_singleton] at ha'
      have hx : ∃ z ∈ s(x, y), a = Finsupp.single z 1 := by
        rcases ha' with rfl | rfl
        · exact ⟨x, Sym2.mem_mk_left x y, rfl⟩
        · exact ⟨y, Sym2.mem_mk_right x y, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hx
      refine ⟨Function.update w s(x, y) z, fun f hf ↦ ?_, ?_⟩
      · rcases mem_insert.mp hf with rfl | hf
        · simpa using hz
        · rw [Function.update_of_ne (by rintro rfl; exact he hf)]; exact hw f hf
      · rw [sum_insert he, Function.update_self]
        congr 1
        exact sum_congr rfl fun f hf ↦ by rw [Function.update_of_ne (by rintro rfl; exact he hf)]

/-! ### 2. The `J`-Degree of a Monomial -/

/-- The degree of `x^m` in the variables of `J`. -/
def jdeg (J : Finset σ) (m : σ →₀ ℕ) : ℕ := ∑ v ∈ J, m v

variable {J : Finset σ}

theorem jdeg_def (m : σ →₀ ℕ) : jdeg J m = ∑ v ∈ J, m v := by
  rfl

@[simp] theorem jdeg_zero : jdeg J 0 = 0 := by simp [jdeg]

theorem jdeg_add (a b : σ →₀ ℕ) : jdeg J (a + b) = jdeg J a + jdeg J b := by
  simp [jdeg, sum_add_distrib]

theorem jdeg_sum (s : Finset ι) (f : ι → σ →₀ ℕ) :
    jdeg J (∑ i ∈ s, f i) = ∑ i ∈ s, jdeg J (f i) := by
  simp only [jdeg, Finsupp.finsetSum_apply]
  exact sum_comm

theorem jdeg_nsmul (n : ℕ) (a : σ →₀ ℕ) : jdeg J (n • a) = n * jdeg J a := by
  simp [jdeg, mul_sum]

theorem jdeg_single_of_mem {v : σ} (hv : v ∈ J) (n : ℕ) : jdeg J (Finsupp.single v n) = n := by
  classical
  simp only [jdeg, Finsupp.single_apply]
  rw [sum_ite_eq]; simp [hv]

theorem jdeg_single_of_notMem {v : σ} (hv : v ∉ J) (n : ℕ) :
    jdeg J (Finsupp.single v n) = 0 := by
  classical
  simp only [jdeg, Finsupp.single_apply]
  rw [sum_ite_eq]; simp [hv]

@[gcongr]
theorem jdeg_mono {a b : σ →₀ ℕ} (h : a ≤ b) : jdeg J a ≤ jdeg J b :=
  sum_le_sum fun v _ ↦ h v

/-! ### 3. Bounds on the `J`-Degree of a Polynomial -/

variable {α : Type*} [CommRing α]

/-- Every monomial of `p` has `J`-degree at least `d`. -/
def JDegGE (J : Finset σ) (d : ℕ) (p : MvPolynomial σ α) : Prop :=
  ∀ m ∈ p.support, d ≤ jdeg J m

/-- Every monomial of `p` has `J`-degree at most `d`. -/
def JDegLE (J : Finset σ) (d : ℕ) (p : MvPolynomial σ α) : Prop :=
  ∀ m ∈ p.support, jdeg J m ≤ d

/-- Every monomial of `p` has `J`-degree less than `d`. -/
def JDegLT (J : Finset σ) (d : ℕ) (p : MvPolynomial σ α) : Prop :=
  ∀ m ∈ p.support, jdeg J m < d

variable {d d₁ d₂ : ℕ} {p q : MvPolynomial σ α}

theorem jDegGE_iff : JDegGE J d p ↔ ∀ m ∈ p.support, d ≤ jdeg J m := Iff.rfl

theorem jDegLE_iff : JDegLE J d p ↔ ∀ m ∈ p.support, jdeg J m ≤ d := Iff.rfl

theorem jDegLT_iff : JDegLT J d p ↔ ∀ m ∈ p.support, jdeg J m < d := Iff.rfl

theorem jDegGE_zero (p : MvPolynomial σ α) : JDegGE J 0 p := fun _ _ ↦ Nat.zero_le _

theorem JDegGE.mono (h : JDegGE J d p) (hd : d₁ ≤ d) : JDegGE J d₁ p :=
  fun m hm ↦ hd.trans (h m hm)

theorem JDegLE.mono (h : JDegLE J d p) (hd : d ≤ d₁) : JDegLE J d₁ p :=
  fun m hm ↦ (h m hm).trans hd

theorem JDegLT.mono (h : JDegLT J d p) (hd : d ≤ d₁) : JDegLT J d₁ p :=
  fun m hm ↦ (h m hm).trans_le hd

theorem JDegLE.jDegLT (h : JDegLE J d p) : JDegLT J (d + 1) p :=
  fun m hm ↦ Nat.lt_succ_of_le (h m hm)

theorem JDegGE.add (hp : JDegGE J d p) (hq : JDegGE J d q) : JDegGE J d (p + q) := by
  classical
  intro m hm
  rcases mem_union.mp (support_add hm) with h | h
  exacts [hp m h, hq m h]

theorem JDegLE.add (hp : JDegLE J d p) (hq : JDegLE J d q) : JDegLE J d (p + q) := by
  classical
  intro m hm
  rcases mem_union.mp (support_add hm) with h | h
  exacts [hp m h, hq m h]

theorem JDegLT.add (hp : JDegLT J d p) (hq : JDegLT J d q) : JDegLT J d (p + q) := by
  classical
  intro m hm
  rcases mem_union.mp (support_add hm) with h | h
  exacts [hp m h, hq m h]

theorem JDegGE.smul (c : α) (hp : JDegGE J d p) : JDegGE J d (c • p) :=
  fun m hm ↦ hp m (support_smul hm)

theorem JDegLE.smul (c : α) (hp : JDegLE J d p) : JDegLE J d (c • p) :=
  fun m hm ↦ hp m (support_smul hm)

theorem JDegLE.neg (hp : JDegLE J d p) : JDegLE J d (-p) :=
  fun m hm ↦ hp m (by rwa [support_neg] at hm)

theorem JDegGE.mul (hp : JDegGE J d₁ p) (hq : JDegGE J d₂ q) : JDegGE J (d₁ + d₂) (p * q) := by
  classical
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  rw [jdeg_add]
  exact add_le_add (hp a ha) (hq b hb)

theorem JDegLE.mul (hp : JDegLE J d₁ p) (hq : JDegLE J d₂ q) : JDegLE J (d₁ + d₂) (p * q) := by
  classical
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  rw [jdeg_add]
  exact add_le_add (hp a ha) (hq b hb)

theorem JDegLE.mul_lt (hp : JDegLE J d₁ p) (hq : JDegLT J d₂ q) :
    JDegLT J (d₁ + d₂) (p * q) := by
  classical
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  rw [jdeg_add]
  exact Nat.add_lt_add_of_le_of_lt (hp a ha) (hq b hb)

theorem JDegLT.mul_le (hp : JDegLT J d₁ p) (hq : JDegLE J d₂ q) :
    JDegLT J (d₁ + d₂) (p * q) := by
  rw [mul_comm, add_comm]; exact hq.mul_lt hp

theorem jDegGE_prod (s : Finset ι) (f : ι → MvPolynomial σ α) (d : ι → ℕ)
    (h : ∀ i ∈ s, JDegGE J (d i) (f i)) : JDegGE J (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi ↦ h i (mem_insert_of_mem hi))

theorem jDegLE_prod (s : Finset ι) (f : ι → MvPolynomial σ α) (d : ι → ℕ)
    (h : ∀ i ∈ s, JDegLE J (d i) (f i)) : JDegLE J (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m hm
    have : m = 0 := by
      by_contra h
      rw [Finset.prod_empty, mem_support_iff, coeff_one] at hm
      exact hm (ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm h)
    simp [this]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi ↦ h i (mem_insert_of_mem hi))

theorem JDegGE.pow (hp : JDegGE J d p) (n : ℕ) : JDegGE J (n * d) (p ^ n) := by
  simpa using jDegGE_prod (J := J) (range n) (fun _ ↦ p) (fun _ ↦ d) (fun _ _ ↦ hp)

theorem JDegLE.pow (hp : JDegLE J d p) (n : ℕ) : JDegLE J (n * d) (p ^ n) := by
  simpa using jDegLE_prod (J := J) (range n) (fun _ ↦ p) (fun _ ↦ d) (fun _ _ ↦ hp)

theorem jDegGE_monomial (m : σ →₀ ℕ) (r : α) : JDegGE J (jdeg J m) (monomial m r) := by
  classical
  intro m' hm'
  rw [support_monomial] at hm'
  split_ifs at hm' <;> simp_all

theorem jDegLE_monomial (m : σ →₀ ℕ) (r : α) : JDegLE J (jdeg J m) (monomial m r) := by
  classical
  intro m' hm'
  rw [support_monomial] at hm'
  split_ifs at hm' <;> simp_all

theorem jDegGE_X {v : σ} (hv : v ∈ J) : JDegGE J 1 (X v : MvPolynomial σ α) := by
  have := jDegGE_monomial (J := J) (Finsupp.single v 1) (1 : α)
  rwa [jdeg_single_of_mem hv] at this

theorem jDegLE_X_of_notMem {v : σ} (hv : v ∉ J) : JDegLE J 0 (X v : MvPolynomial σ α) := by
  have := jDegLE_monomial (J := J) (Finsupp.single v 1) (1 : α)
  rwa [jdeg_single_of_notMem hv] at this

theorem jDegLE_X (v : σ) : JDegLE J 1 (X v : MvPolynomial σ α) := by
  classical
  by_cases hv : v ∈ J
  · have := jDegLE_monomial (J := J) (Finsupp.single v 1) (1 : α)
    rwa [jdeg_single_of_mem hv] at this
  · exact (jDegLE_X_of_notMem hv).mono zero_le_one

theorem jDegGE_X_add_smul_X {a b : σ} (ha : a ∈ J) (hb : b ∈ J) (c : α) :
    JDegGE J 1 (X a + c • X b : MvPolynomial σ α) :=
  (jDegGE_X ha).add ((jDegGE_X hb).smul c)

theorem jDegLE_X_add_smul_X (a b : σ) (c : α) : JDegLE J 1 (X a + c • X b : MvPolynomial σ α) :=
  (jDegLE_X a).add ((jDegLE_X b).smul c)

theorem jDegGE_X_sub_X {a b : σ} (ha : a ∈ J) (hb : b ∈ J) :
    JDegGE J 1 (X a - X b : MvPolynomial σ α) := by
  rw [sub_eq_add_neg, ← neg_one_smul α (X b)]
  exact jDegGE_X_add_smul_X ha hb (-1)

theorem jDegLE_edgeDiff (e : Sym2 σ) : JDegLE J 1 (edgeDiff e) := by
  rw [edgeDiff, sub_eq_add_neg]
  exact (jDegLE_X _).add (jDegLE_X _).neg

/-- A polynomial in variables outside `J` has `J`-degree `0`. -/
theorem jDegLE_zero_of_mem_supported {S : Set σ} (hS : ∀ v ∈ J, v ∉ S)
    (hp : p ∈ supported α S) : JDegLE J 0 p := by
  intro m hm
  rw [Nat.le_zero, jdeg]
  refine sum_eq_zero fun v hv ↦ ?_
  rw [mem_supported] at hp
  by_contra h
  exact hS v hv (hp ((mem_vars_iff_mem_support v).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h⟩))

/-- The pairing vanishes when every monomial of `p` has larger `J`-degree than every monomial
of `q`. -/
theorem factorialPair_eq_zero_of_jDegGE_of_jDegLT (hp : JDegGE J d p) (hq : JDegLT J d q) :
    factorialPair p q = 0 := by
  rw [factorialPair_def]
  refine sum_eq_zero fun m hm ↦ ?_
  have : p.coeff m = 0 := by
    by_contra h
    exact absurd (hp m (mem_support_iff.mpr h)) (not_le.mpr (hq m hm))
  simp [this]

/-! ### 4. Splitting Products by `J`-Degree -/

/-- If every `b i` has positive `J`-degree, then `∏ (a i + b i) = ∏ a i + R` with `R` of
positive `J`-degree. -/
theorem exists_prod_add_eq_of_jDegGE (s : Finset ι) (a b : ι → MvPolynomial σ α)
    (hb : ∀ i ∈ s, JDegGE J 1 (b i)) :
    ∃ R, JDegGE J 1 R ∧ ∏ i ∈ s, (a i + b i) = ∏ i ∈ s, a i + R := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun m hm ↦ by simp at hm, by simp⟩
  | insert x s hx ih =>
    obtain ⟨R, hR, hRe⟩ := ih fun i hi ↦ hb i (mem_insert_of_mem hi)
    refine ⟨a x * R + b x * (∏ i ∈ s, a i + R), ?_, ?_⟩
    · refine ((jDegGE_zero (a x)).mul hR).mono (by simp) |>.add ?_
      exact ((hb x (mem_insert_self x s)).mul (jDegGE_zero _)).mono (by simp)
    · rw [prod_insert hx, prod_insert hx, hRe]; ring

/-- If every `a i` has `J`-degree at most `1` and every `b i` has `J`-degree `0`, then
`∏ (a i + b i) = ∏ a i + R` with `R` of `J`-degree less than `#s`. -/
theorem exists_prod_add_eq_of_jDegLE (s : Finset ι) (a b : ι → MvPolynomial σ α)
    (ha : ∀ i ∈ s, JDegLE J 1 (a i)) (hb : ∀ i ∈ s, JDegLE J 0 (b i)) :
    ∃ R, JDegLT J s.card R ∧ ∏ i ∈ s, (a i + b i) = ∏ i ∈ s, a i + R := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun m hm ↦ by simp at hm, by simp⟩
  | insert x s hx ih =>
    obtain ⟨R, hR, hRe⟩ := ih (fun i hi ↦ ha i (mem_insert_of_mem hi))
      fun i hi ↦ hb i (mem_insert_of_mem hi)
    have hA : JDegLE J s.card (∏ i ∈ s, a i) := by
      simpa using jDegLE_prod (J := J) s a (fun _ ↦ 1) fun i hi ↦ ha i (mem_insert_of_mem hi)
    refine ⟨a x * R + b x * (∏ i ∈ s, a i + R), ?_, ?_⟩
    · rw [card_insert_of_notMem hx]
      refine (((ha x (mem_insert_self x s)).mul_lt hR).mono (by omega)).add ?_
      · have h1 : JDegLT J (s.card + 1) (∏ i ∈ s, a i + R) :=
          hA.jDegLT.add fun m hm ↦ Nat.lt_succ_of_lt (hR m hm)
        simpa using (hb x (mem_insert_self x s)).mul_lt h1
    · rw [prod_insert hx, prod_insert hx, hRe]; ring

/-! ### Non-vacuity of the degree bounds -/

example : JDegGE (∅ : Finset (Fin 1)) 0 (X 0 : MvPolynomial (Fin 1) ℤ) := jDegGE_zero _

example : JDegLE ({0} : Finset (Fin 1)) 1 (X 0 : MvPolynomial (Fin 1) ℤ) := jDegLE_X 0

example : JDegLT ({0} : Finset (Fin 1)) 2 (X 0 : MvPolynomial (Fin 1) ℤ) := (jDegLE_X 0).jDegLT

end PaperLib.ZhuOneFive
