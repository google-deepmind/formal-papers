/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldCech
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Twisted Polynomial Modules and Laurent Čech Cohomology

Defines the graded homogeneous polynomial modules `S(k)` (`twistedPoly k`) on `ℙ²(ℂ)` and
computes their Čech cohomology and Euler characteristic `2 * χ(S(k)) = (k + 2)(k + 1)` via an
explicit isomorphism to a Laurent-monomial three-term complex.

## Main declarations

* `Projectivization.HomogPoly`
* `Projectivization.twistedPoly`
* `Projectivization.cechIsoLaurent`
* `Projectivization.isFiniteCohomology_twistedPoly`
* `Projectivization.two_mul_eulerChar_twistedPoly`
-/

@[expose] public section

namespace Projectivization

/-! ### Part 1: Homogeneous polynomials and twisted modules `S(k)` -/

/-- Homogeneous polynomials in `ℂ[X₀, X₁, X₂]` of integer degree `d` (zero for `d < 0`). -/
def homogSubmodule (d : ℤ) : Submodule ℂ (MvPolynomial (Fin 3) ℂ) where
  carrier := { p | ∀ e ∈ p.support, (e 0 + e 1 + e 2 : ℤ) = d }
  add_mem' {p q} hp hq e he := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h1 | h2
    · exact hp e h1
    · exact hq e h2
  zero_mem' e he := by simp at he
  smul_mem' c {p} hp e he := hp e (MvPolynomial.support_smul he)

/-- The `ℂ`-vector space of homogeneous polynomials in `ℂ[X₀, X₁, X₂]` of degree `d : ℤ`. -/
abbrev HomogPoly (d : ℤ) : Type := homogSubmodule d

theorem mem_homogSubmodule_iff_isHomogeneous {n : ℕ} {p : MvPolynomial (Fin 3) ℂ} :
    p ∈ homogSubmodule n ↔ p.IsHomogeneous n := by
  constructor
  · intro hp e he
    have h := hp e (MvPolynomial.mem_support_iff.mpr he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    omega
  · intro hp e he
    have h := hp (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at h
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at h
    omega

theorem eq_zero_of_mem_homogSubmodule_neg {d : ℤ} (hd : d < 0) {p : MvPolynomial (Fin 3) ℂ}
    (hp : p ∈ homogSubmodule d) : p = 0 := by
  rw [MvPolynomial.eq_zero_iff]
  intro e
  by_contra hne
  have := hp e (MvPolynomial.mem_support_iff.mpr hne)
  omega

theorem subsingleton_homogPoly_of_neg {d : ℤ} (hd : d < 0) : Subsingleton (HomogPoly d) :=
  ⟨fun x y ↦ Subtype.ext ((eq_zero_of_mem_homogSubmodule_neg hd x.property).trans
    (eq_zero_of_mem_homogSubmodule_neg hd y.property).symm)⟩

theorem mul_mem_homogSubmodule {n : ℕ} {P : MvPolynomial (Fin 3) ℂ} (hP : P.IsHomogeneous n)
    {d : ℤ} {p : MvPolynomial (Fin 3) ℂ} (hp : p ∈ homogSubmodule d) :
    P * p ∈ homogSubmodule (d + n) := by
  by_cases hd : d < 0
  · rw [eq_zero_of_mem_homogSubmodule_neg hd hp, mul_zero]
    exact (homogSubmodule _).zero_mem
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m := ⟨d.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [show (m : ℤ) + (n : ℤ) = ((n + m : ℕ) : ℤ) by push_cast; omega,
      mem_homogSubmodule_iff_isHomogeneous]
    exact hP.mul (mem_homogSubmodule_iff_isHomogeneous.mp hp)

theorem mulX_mem_homogSubmodule (i : Fin 3) {d : ℤ} {p : MvPolynomial (Fin 3) ℂ}
    (hp : p ∈ homogSubmodule d) : MvPolynomial.X i * p ∈ homogSubmodule (d + 1) :=
  mul_mem_homogSubmodule (MvPolynomial.isHomogeneous_X ℂ i) hp

/-- Index type for monomials of degree `n` in 3 variables. -/
abbrev TriIndex (n : ℕ) : Type := { ab : Fin (n + 1) × Fin (n + 1) // ab.1.val + ab.2.val ≤ n }

/-- Exponent vector associated to a `TriIndex n`. -/
noncomputable def triExp (n : ℕ) (ab : TriIndex n) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![ab.val.1.val, ab.val.2.val, n - ab.val.1.val - ab.val.2.val]

@[simp] theorem triExp_zero (n : ℕ) (ab : TriIndex n) : triExp n ab 0 = ab.val.1.val := rfl

@[simp] theorem triExp_one (n : ℕ) (ab : TriIndex n) : triExp n ab 1 = ab.val.2.val := rfl

@[simp] theorem triExp_two (n : ℕ) (ab : TriIndex n) :
    triExp n ab 2 = n - ab.val.1.val - ab.val.2.val := rfl

theorem triExp_sum (n : ℕ) (ab : TriIndex n) :
    triExp n ab 0 + triExp n ab 1 + triExp n ab 2 = n := by
  have := ab.property; simp only [triExp_zero, triExp_one, triExp_two]; omega

theorem triExp_injective (n : ℕ) : Function.Injective (triExp n) := by
  intro a b hab
  have h0 : a.val.1.val = b.val.1.val := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) hab
  have h1 : a.val.2.val = b.val.2.val := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) hab
  exact Subtype.ext (Prod.ext (Fin.ext h0) (Fin.ext h1))

/-- Explicit basis equivalence `HomogPoly n ≃ₗ[ℂ] (TriIndex n → ℂ)`. -/
noncomputable def homogPolyEquivFun (n : ℕ) : HomogPoly n ≃ₗ[ℂ] (TriIndex n → ℂ) where
  toFun p ab := p.val.coeff (triExp n ab)
  map_add' p q := funext fun ab ↦ by simp
  map_smul' c p := funext fun ab ↦ by simp
  invFun f := ⟨∑ ab : TriIndex n, MvPolynomial.monomial (triExp n ab) (f ab),
    (homogSubmodule n).sum_mem fun ab _ ↦ fun e he ↦ by
      have hsub := MvPolynomial.support_monomial_subset he
      rw [Finset.mem_singleton.mp hsub]
      have := triExp_sum n ab; omega⟩
  left_inv p := by
    apply Subtype.ext
    ext e
    dsimp only
    rw [MvPolynomial.coeff_sum]
    by_cases hdeg : e 0 + e 1 + e 2 = n
    · let ab₀ : TriIndex n := ⟨(⟨e 0, by omega⟩, ⟨e 1, by omega⟩), by dsimp; omega⟩
      have hab₀ : triExp n ab₀ = e := by
        ext i; fin_cases i
        · rfl
        · rfl
        · change n - e 0 - e 1 = e 2; omega
      rw [Finset.sum_eq_single ab₀]
      · rw [hab₀, MvPolynomial.coeff_monomial]; simp only [↓reduceIte]
      · intro ab _ hne
        rw [MvPolynomial.coeff_monomial]
        have hne' : triExp n ab ≠ e := fun h ↦ hne (triExp_injective n (h.trans hab₀.symm))
        simp only [hne'.symm, ↓reduceIte]
      · intro h; exact (h (Finset.mem_univ ab₀)).elim
    · rw [Finset.sum_eq_zero]
      · symm; by_contra hne
        have := p.property e (MvPolynomial.mem_support_iff.mpr hne); omega
      · intro ab _
        rw [MvPolynomial.coeff_monomial]
        have hne' : triExp n ab ≠ e := fun h ↦ by rw [← h] at hdeg; exact hdeg (triExp_sum n ab)
        simp only [hne'.symm, ↓reduceIte]
  right_inv f := funext fun ab ↦ by
    dsimp only
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single ab]
    · simp
    · intro ab' _ hne
      rw [MvPolynomial.coeff_monomial]
      have hne' : triExp n ab' ≠ triExp n ab := fun h ↦ hne (triExp_injective n h)
      simp only [hne'.symm, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ ab)).elim

theorem homogPolyEquivFun_apply (n : ℕ) (p : HomogPoly n) (ab : TriIndex n) :
    homogPolyEquivFun n p ab = p.val.coeff (triExp n ab) := rfl

theorem two_mul_card_triIndex (n : ℕ) : 2 * Fintype.card (TriIndex n) = (n + 2) * (n + 1) := by
  induction n with
  | zero =>
    have h1 : Fintype.card (TriIndex 0) = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨(0, 0), by simp⟩, fun ⟨⟨a, b⟩, h⟩ ↦ ?_⟩
      exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    rw [h1]
  | succ n ih =>
    let e : TriIndex (n + 1) ≃ TriIndex n ⊕ Fin (n + 2) :=
      { toFun := fun ab ↦
          if h : ab.val.1.val + ab.val.2.val ≤ n then
            Sum.inl ⟨(⟨ab.val.1.val, by omega⟩, ⟨ab.val.2.val, by omega⟩), h⟩
          else Sum.inr ab.val.1,
        invFun := fun
          | Sum.inl ab =>
            ⟨(ab.val.1.castSucc, ab.val.2.castSucc), by have := ab.property; simp; omega⟩
          | Sum.inr i => ⟨(i, ⟨n + 1 - i.val, by omega⟩), by simp; omega⟩,
        left_inv := fun ab ↦ by
          by_cases h : ab.val.1.val + ab.val.2.val ≤ n
          · simp only [h, ↓reduceDIte]; exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
          · simp only [h, ↓reduceDIte]
            have := ab.property
            exact Subtype.ext (Prod.ext rfl (Fin.ext (by dsimp; omega)))
        right_inv := fun
          | Sum.inl ab => by
            have h := ab.property
            simp only [Fin.val_castSucc, h, ↓reduceDIte]
          | Sum.inr i => by
            have hnot : ¬ (i.val + (n + 1 - i.val) ≤ n) := by omega
            simp only [hnot, ↓reduceDIte] }
    have hcard : Fintype.card (TriIndex (n + 1)) = Fintype.card (TriIndex n) + (n + 2) := by
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
    linarith

instance finiteDimensional_homogPoly (d : ℤ) : FiniteDimensional ℂ (HomogPoly d) := by
  by_cases hd : d < 0
  · have : Subsingleton (HomogPoly d) := subsingleton_homogPoly_of_neg hd
    exact Module.Finite.of_surjective (0 : (Fin 0 → ℂ) →ₗ[ℂ] HomogPoly d)
      (fun x ↦ ⟨0, Subsingleton.elim _ _⟩)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n := ⟨d.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    exact (homogPolyEquivFun n).symm.finiteDimensional

theorem two_mul_finrank_homogPoly (n : ℕ) :
    2 * Module.finrank ℂ (HomogPoly n) = (n + 2) * (n + 1) := by
  rw [(homogPolyEquivFun n).finrank_eq, Module.finrank_fintype_fun_eq_card, two_mul_card_triIndex]

/-- The twisted coordinate ring `S(k)` as a `GradedP2Module` (`n`-piece is `HomogPoly (n + k)`). -/
noncomputable def twistedPoly (k : ℤ) : GradedP2Module where
  piece n := HomogPoly (n + k)
  act i n :=
    { toFun := fun p ↦ ⟨MvPolynomial.X i * p.val, by
        rw [show n + 1 + k = (n + k) + 1 by omega]
        exact mulX_mem_homogSubmodule i p.property⟩,
      map_add' := fun p q ↦ Subtype.ext (mul_add _ _ _),
      map_smul' := fun c p ↦ Subtype.ext (mul_smul_comm _ _ _) }
  act_comm i j n p := Subtype.ext (by
    change MvPolynomial.X i * (MvPolynomial.X j * p.val) =
      MvPolynomial.X j * (MvPolynomial.X i * p.val)
    ring)

@[simp] theorem twistedPoly_castPiece_val (k : ℤ) {a b : ℤ} (h : a = b)
    (p : (twistedPoly k).piece a) : ((twistedPoly k).castPiece h p).val = p.val := by
  subst h; rfl

@[simp] theorem twistedPoly_act_val (k : ℤ) (i : Fin 3) (n : ℤ) (p : (twistedPoly k).piece n) :
    ((twistedPoly k).act i n p).val = MvPolynomial.X i * p.val := rfl

@[simp] theorem twistedPoly_actPow_val (k : ℤ) (i : Fin 3) (r : ℕ) (n : ℤ)
    (p : (twistedPoly k).piece n) :
    ((twistedPoly k).actPow i r n p).val = MvPolynomial.X i ^ r * p.val := by
  induction r with
  | zero => rw [GradedP2Module.actPow_zero, twistedPoly_castPiece_val, pow_zero, one_mul]
  | succ r ih =>
    rw [GradedP2Module.actPow_succ, twistedPoly_castPiece_val, twistedPoly_act_val, ih,
      pow_succ', mul_assoc]

theorem twistedPoly_actMonom_val (k : ℤ) (a b c : ℕ) (n : ℤ)
    (p : (twistedPoly k).piece n) :
    ((twistedPoly k).actMonom a b c n p).val =
      MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * p.val := by
  rw [GradedP2Module.actMonom_apply]
  simp only [twistedPoly_castPiece_val, twistedPoly_actPow_val]
  ring

end Projectivization

end

public section

namespace Projectivization

/-! ### Part 2: Laurent-monomial Čech complex and cohomology of `S(k)` -/

/-- Laurent polynomials in `X₀^{±1}, X₁^{±1}, X₂^{±1}` of total degree `k : ℤ` whose exponents on
coordinates outside `S` are nonnegative. -/
def laurentSub (k : ℤ) (S : Finset (Fin 3)) : Submodule ℂ ((Fin 3 → ℤ) →₀ ℂ) where
  carrier := { f | ∀ m ∈ f.support, m 0 + m 1 + m 2 = k ∧ ∀ i ∉ S, 0 ≤ m i }
  add_mem' {f g} hf hg m hm := by
    rcases Finset.mem_union.mp (Finsupp.support_add hm) with h1 | h2
    · exact hf m h1
    · exact hg m h2
  zero_mem' m hm := by simp at hm
  smul_mem' c {f} hf m hm := hf m (Finsupp.support_smul hm)

/-- Inclusion of Laurent subspaces `laurentSub k S →ₗ[ℂ] laurentSub k T` when `S ⊆ T`. -/
def laurentIncl {k : ℤ} {S T : Finset (Fin 3)} (h : S ⊆ T) :
    laurentSub k S →ₗ[ℂ] laurentSub k T where
  toFun f := ⟨f.val, fun m hm ↦ ⟨(f.property m hm).1, fun i hi ↦ (f.property m hm).2 i
      (fun hiS ↦ hi (h hiS))⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The explicit Laurent-monomial Čech complex for `𝒪(k)` on `ℙ²(ℂ)`. -/
noncomputable def laurentComplex (k : ℤ) : ThreeTermComplex where
  C0 := laurentSub k {0} × laurentSub k {1} × laurentSub k {2}
  C1 := laurentSub k {0, 1} × laurentSub k {0, 2} × laurentSub k {1, 2}
  C2 := laurentSub k {0, 1, 2}
  d0 :=
    { toFun := fun s ↦
        (laurentIncl (by decide) s.2.1 - laurentIncl (by decide) s.1,
         laurentIncl (by decide) s.2.2 - laurentIncl (by decide) s.1,
         laurentIncl (by decide) s.2.2 - laurentIncl (by decide) s.2.1),
      map_add' := fun a b ↦ Prod.ext (by simp; abel) (Prod.ext (by simp; abel) (by simp; abel)),
      map_smul' := fun c a ↦ Prod.ext (by simp [smul_sub])
        (Prod.ext (by simp [smul_sub]) (by simp [smul_sub])) }
  d1 :=
    { toFun := fun t ↦
        laurentIncl (by decide) t.2.2 - laurentIncl (by decide) t.2.1 +
          laurentIncl (by decide) t.1,
      map_add' := fun a b ↦ by simp; abel,
      map_smul' := fun c a ↦ by simp [smul_sub, smul_add] }
  d1_comp_d0 := LinearMap.ext fun s ↦ Subtype.ext (by
    change (s.2.2.val - s.2.1.val) - (s.2.2.val - s.1.val) + (s.2.1.val - s.1.val) = 0
    abel)

private lemma equivFunOnFinite_symm_apply (f : Fin 3 → ℕ) (i : Fin 3) :
    Finsupp.equivFunOnFinite.symm f i = f i := rfl

private lemma finsupp_finset_sum_apply {α β : Type*} [AddCommMonoid β] {ι : Type*}
    (s : Finset ι) (f : ι → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => simp [Finset.sum_cons, add_apply, ih]

private lemma neg_pred_toNat_inj {m₁ m₂ : Fin 3 → ℤ}
    (h₁ : m₁ 0 < 0 ∧ m₁ 1 < 0 ∧ m₁ 2 < 0) (h₂ : m₂ 0 < 0 ∧ m₂ 1 < 0 ∧ m₂ 2 < 0)
    (heq : (Finsupp.equivFunOnFinite.symm fun i ↦ (-m₁ i - 1).toNat) =
      (Finsupp.equivFunOnFinite.symm fun i ↦ (-m₂ i - 1).toNat)) : m₁ = m₂ := by
  have hcoord : ∀ j : Fin 3, m₁ j < 0 → m₂ j < 0 → m₁ j = m₂ j := fun j hj1 hj2 ↦ by
    have hi := congrArg (fun x : Fin 3 →₀ ℕ ↦ (x j : ℤ)) heq
    simp only [equivFunOnFinite_symm_apply] at hi
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hi
    omega
  ext i
  fin_cases i
  · exact hcoord 0 h₁.1 h₂.1
  · exact hcoord 1 h₁.2.1 h₂.2.1
  · exact hcoord 2 h₁.2.2 h₂.2.2

private def shiftExp (S : Finset (Fin 3)) (r : ℕ) (e : Fin 3 →₀ ℕ) : Fin 3 → ℤ :=
  fun i ↦ (e i : ℤ) - if i ∈ S then (r : ℤ) else 0

private lemma shiftExp_injective (S : Finset (Fin 3)) (r : ℕ) :
    Function.Injective (shiftExp S r) := by
  intro e₁ e₂ h
  ext i
  have hi := congr_fun h i
  simp only [shiftExp] at hi
  omega

private noncomputable def shiftPoly (S : Finset (Fin 3)) (r : ℕ) (p : MvPolynomial (Fin 3) ℂ) :
    (Fin 3 → ℤ) →₀ ℂ :=
  ∑ e ∈ p.support, Finsupp.single (shiftExp S r e) (p.coeff e)

private lemma shiftPoly_apply_shiftExp (S : Finset (Fin 3)) (r : ℕ)
    (p : MvPolynomial (Fin 3) ℂ) (e : Fin 3 →₀ ℕ) :
    shiftPoly S r p (shiftExp S r e) = p.coeff e := by
  classical
  simp only [shiftPoly, finsupp_finset_sum_apply, Finsupp.single_apply]
  by_cases he : e ∈ p.support
  · rw [Finset.sum_eq_single e]
    · simp only [↓reduceIte]
    · intro e' _ hne
      have hne' : shiftExp S r e' ≠ shiftExp S r e := fun h ↦ hne (shiftExp_injective S r h)
      simp only [hne'.symm, ↓reduceIte]
    · intro h; exact (h he).elim
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp he]
    intro e' he'
    have hne' : shiftExp S r e' ≠ shiftExp S r e := fun h ↦ he (shiftExp_injective S r h ▸ he')
    simp only [hne'.symm, ↓reduceIte]

private lemma shiftPoly_support_mem (S : Finset (Fin 3)) (r : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    {m : Fin 3 → ℤ} (hm : m ∈ (shiftPoly S r p).support) :
    ∃ e ∈ p.support, shiftExp S r e = m := by
  classical
  have hne : shiftPoly S r p m ≠ 0 := Finsupp.mem_support_iff.mp hm
  simp only [shiftPoly, finsupp_finset_sum_apply, Finsupp.single_apply] at hne
  obtain ⟨e, he, hte⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨e, he, ?_⟩
  by_cases h : m = shiftExp S r e
  · exact h.symm
  · simp [h] at hte

private lemma shiftPoly_add (S : Finset (Fin 3)) (r : ℕ) (p q : MvPolynomial (Fin 3) ℂ) :
    shiftPoly S r (p + q) = shiftPoly S r p + shiftPoly S r q := by
  ext m
  simp only [add_apply]
  by_cases hm : ∃ e, shiftExp S r e = m
  · rcases hm with ⟨e, rfl⟩
    rw [shiftPoly_apply_shiftExp, shiftPoly_apply_shiftExp, shiftPoly_apply_shiftExp]
    exact congrArg (fun f ↦ f e) (AddMonoidAlgebra.coeff_add p q)
  · have h0 : ∀ R : MvPolynomial (Fin 3) ℂ, shiftPoly S r R m = 0 := fun R ↦ by
      by_contra hne
      obtain ⟨e, _, he⟩ := shiftPoly_support_mem S r R (Finsupp.mem_support_iff.mpr hne)
      exact hm ⟨e, he⟩
    rw [h0, h0, h0, add_zero]

private lemma shiftPoly_smul (S : Finset (Fin 3)) (r : ℕ) (c : ℂ) (p : MvPolynomial (Fin 3) ℂ) :
    shiftPoly S r (c • p) = c • shiftPoly S r p := by
  ext m
  simp only [smul_apply]
  by_cases hm : ∃ e, shiftExp S r e = m
  · rcases hm with ⟨e, rfl⟩
    rw [shiftPoly_apply_shiftExp, shiftPoly_apply_shiftExp]
    exact congrArg (fun f ↦ f e) (AddMonoidAlgebra.coeff_smul c p)
  · have h0 : ∀ R : MvPolynomial (Fin 3) ℂ, shiftPoly S r R m = 0 := fun R ↦ by
      by_contra hne
      obtain ⟨e, _, he⟩ := shiftPoly_support_mem S r R (Finsupp.mem_support_iff.mpr hne)
      exact hm ⟨e, he⟩
    rw [h0, h0, smul_zero]

private lemma shiftPoly_mul_monomial_eq {S T : Finset (Fin 3)} {r₁ r₂ : ℕ} (d : Fin 3 →₀ ℕ)
    (hshift : ∀ e : Fin 3 →₀ ℕ, shiftExp S r₁ (d + e) = shiftExp T r₂ e)
    (p : MvPolynomial (Fin 3) ℂ) :
    shiftPoly S r₁ (MvPolynomial.monomial d 1 * p) = shiftPoly T r₂ p := by
  ext m
  by_cases hm : ∃ e, shiftExp T r₂ e = m
  · rcases hm with ⟨e, rfl⟩
    rw [shiftPoly_apply_shiftExp T r₂ p e, ← hshift e,
      shiftPoly_apply_shiftExp S r₁ _ (d + e), MvPolynomial.coeff_monomial_mul, one_mul]
  · have hR : shiftPoly T r₂ p m = 0 := by
      by_contra hne
      obtain ⟨e, _, he⟩ := shiftPoly_support_mem T r₂ p (Finsupp.mem_support_iff.mpr hne)
      exact hm ⟨e, he⟩
    have hL : shiftPoly S r₁ (MvPolynomial.monomial d 1 * p) m = 0 := by
      by_contra hne
      obtain ⟨e', he', hm'⟩ := shiftPoly_support_mem S r₁ _ (Finsupp.mem_support_iff.mpr hne)
      have hc := MvPolynomial.mem_support_iff.mp he'
      rw [MvPolynomial.coeff_monomial_mul'] at hc
      split_ifs at hc with hle
      · refine hm ⟨e' - d, ?_⟩
        rw [← hshift (e' - d), add_tsub_cancel_of_le hle, hm']
      · exact hc rfl
    rw [hL, hR]

private lemma shiftPoly_mem_laurentSub (k : ℤ) (s : ℕ) (S : Finset (Fin 3)) (hcard : S.card = s)
    (r : ℕ) (p : HomogPoly ((r * s : ℕ) + k)) :
    shiftPoly S r p.val ∈ laurentSub k S := by
  intro m hm
  obtain ⟨e, he, rfl⟩ := shiftPoly_support_mem S r p.val hm
  have hdeg := p.property e he
  have hsum_card : (if (0 : Fin 3) ∈ S then (r : ℤ) else 0) +
      (if (1 : Fin 3) ∈ S then (r : ℤ) else 0) +
      (if (2 : Fin 3) ∈ S then (r : ℤ) else 0) = (r * s : ℕ) := by
    have hsum : ∑ i : Fin 3, (if i ∈ S then (r : ℤ) else 0) = (r * s : ℕ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        show Finset.univ.filter (· ∈ S) = S by ext x; simp, hcard, mul_comm, Nat.cast_mul]
    rw [Fin.sum_univ_three] at hsum
    exact hsum
  refine ⟨?_, fun i hi ↦ ?_⟩
  · simp only [shiftExp]; linarith
  · simp only [shiftExp, hi, ↓reduceIte, sub_zero]; omega

private noncomputable def locEquivLaurent (k : ℤ) (s : ℕ) (S : Finset (Fin 3))
    (hcard : S.card = s)
    (T : ∀ n : ℤ, (twistedPoly k).piece n →ₗ[ℂ] (twistedPoly k).piece (n + s))
    (dT : Fin 3 →₀ ℕ) (hdT : ∀ i, dT i = if i ∈ S then 1 else 0)
    (hT : ∀ n x, (T n x).val = MvPolynomial.monomial dT 1 * x.val) :
    GradedLoc (twistedPoly k) s T ≃ₗ[ℂ] laurentSub k S := by
  have hstep : ∀ (r : ℕ) (x : (twistedPoly k).piece (r * s : ℕ)),
      shiftPoly S (r + 1) (T (r * s : ℕ) x).val = shiftPoly S r x.val := by
    intro r x
    rw [hT]
    refine shiftPoly_mul_monomial_eq dT (fun e ↦ funext fun i ↦ ?_) x.val
    simp only [shiftExp, FunLike.coe_add, Pi.add_apply, hdT i]
    split_ifs <;> push_cast <;> omega
  have hiter : ∀ {r N : ℕ} (h : r ≤ N) (x : (twistedPoly k).piece (r * s : ℕ)),
      shiftPoly S N (shiftTo (twistedPoly k) s T h x).val = shiftPoly S r x.val := by
    intro r N h x
    induction N, h using Nat.le_induction with
    | base => rw [shiftTo_refl]
    | succ n hn ih =>
      have h2 : n ≤ n + 1 := Nat.le_succ n
      rw [← shiftTo_trans (twistedPoly k) s T hn h2 x]
      have hsh : (shiftTo (twistedPoly k) s T h2
          (shiftTo (twistedPoly k) s T hn x)).val =
          (T (n * s : ℕ) (shiftTo (twistedPoly k) s T hn x)).val := by
        rw [shiftTo_apply, twistedPoly_castPiece_val,
          iterStep_congr (twistedPoly k) s T (Nat.add_sub_cancel_left n 1),
          twistedPoly_castPiece_val, iterStep_succ, twistedPoly_castPiece_val, hT, hT]
        congr 1
        exact twistedPoly_castPiece_val k _ _
      rw [hsh, hstep, ih]
  let φ : GradedLoc (twistedPoly k) s T →ₗ[ℂ] laurentSub k S :=
    { toFun := Quotient.lift
        (fun p ↦ ⟨shiftPoly S p.1 p.2.val, shiftPoly_mem_laurentSub k s S hcard p.1 p.2⟩)
        fun p q ⟨N, h1, h2, h⟩ ↦ Subtype.ext (by
          change shiftPoly S p.1 p.2.val = shiftPoly S q.1 q.2.val
          rw [← hiter h1, ← hiter h2, h]),
      map_add' := fun a b ↦ by
        induction a using Quotient.ind with | _ a =>
        induction b using Quotient.ind with | _ b =>
        apply Subtype.ext
        change shiftPoly S (max a.1 b.1) (_ + _) = shiftPoly S a.1 a.2.val + shiftPoly S b.1 b.2.val
        rw [shiftPoly_add, hiter (le_max_left a.1 b.1), hiter (le_max_right a.1 b.1)],
      map_smul' := fun c a ↦ by
        induction a using Quotient.ind with | _ a =>
        apply Subtype.ext
        change shiftPoly S a.1 (c • a.2.val) = c • shiftPoly S a.1 a.2.val
        rw [shiftPoly_smul] }
  refine LinearEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro a
    induction a using Quotient.ind with | _ p =>
    intro h0
    have hp0 : p.2 = 0 := Subtype.ext (by
      ext e
      rw [← shiftPoly_apply_shiftExp S p.1 p.2.val e]
      exact congrArg (fun f : laurentSub k S ↦ f.val (shiftExp S p.1 e)) h0)
    change GradedLoc.mk (T := T) p.1 p.2 = GradedLoc.mk (T := T) 0 0
    rw [hp0, GradedLoc.mk_eq_iff]
    exact ⟨p.1, le_rfl, Nat.zero_le _, by simp⟩
  · intro f
    let r : ℕ := f.val.support.sup fun m ↦
      max (max (-m 0).toNat (-m 1).toNat) (-m 2).toNat
    have hr : ∀ m ∈ f.val.support, ∀ i : Fin 3, 0 ≤ m i + if i ∈ S then (r : ℤ) else 0 := by
      intro m hm i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        have hle : max (max (-m 0).toNat (-m 1).toNat) (-m 2).toNat ≤ r :=
          Finset.le_sup (f := fun m ↦ max (max (-m 0).toNat (-m 1).toNat) (-m 2).toNat) hm
        fin_cases i
        · change 0 ≤ m 0 + r; omega
        · change 0 ≤ m 1 + r; omega
        · change 0 ≤ m 2 + r; omega
      · simp only [hi, ↓reduceIte, add_zero]
        exact (f.property m hm).2 i hi
    let toExp : (Fin 3 → ℤ) → (Fin 3 →₀ ℕ) := fun m ↦
      Finsupp.equivFunOnFinite.symm fun i ↦ (m i + if i ∈ S then (r : ℤ) else 0).toNat
    let p : MvPolynomial (Fin 3) ℂ := f.val.sum fun m c ↦ MvPolynomial.monomial (toExp m) c
    have hp_mem : p ∈ homogSubmodule ((r * s : ℕ) + k) := by
      refine (homogSubmodule _).sum_mem fun m hm ↦ fun e he ↦ ?_
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)]
      have h0 := hr m hm 0; have h1 := hr m hm 1; have h2 := hr m hm 2
      have hsum := (f.property m hm).1
      have hsum_card : (if (0 : Fin 3) ∈ S then (r : ℤ) else 0) +
          (if (1 : Fin 3) ∈ S then (r : ℤ) else 0) +
          (if (2 : Fin 3) ∈ S then (r : ℤ) else 0) = (r * s : ℕ) := by
        have hs : ∑ i : Fin 3, (if i ∈ S then (r : ℤ) else 0) = (r * s : ℕ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            show Finset.univ.filter (· ∈ S) = S by ext x; simp, hcard, mul_comm, Nat.cast_mul]
        rw [Fin.sum_univ_three] at hs
        exact hs
      have he0 : ((toExp m 0 : ℕ) : ℤ) = m 0 + if (0 : Fin 3) ∈ S then (r : ℤ) else 0 :=
        Int.toNat_of_nonneg h0
      have he1 : ((toExp m 1 : ℕ) : ℤ) = m 1 + if (1 : Fin 3) ∈ S then (r : ℤ) else 0 :=
        Int.toNat_of_nonneg h1
      have he2 : ((toExp m 2 : ℕ) : ℤ) = m 2 + if (2 : Fin 3) ∈ S then (r : ℤ) else 0 :=
        Int.toNat_of_nonneg h2
      linarith
    refine ⟨GradedLoc.mk (T := T) r ⟨p, hp_mem⟩, Subtype.ext ?_⟩
    change shiftPoly S r p = f.val
    have hlin : ∀ (t : Finset (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) → MvPolynomial (Fin 3) ℂ),
        shiftPoly S r (∑ m ∈ t, g m) = ∑ m ∈ t, shiftPoly S r (g m) := by
      intro t g
      induction t using Finset.cons_induction with
      | empty => simp [shiftPoly]
      | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, shiftPoly_add, ih]
    simp only [p, Finsupp.sum, hlin]
    conv_rhs => rw [← Finsupp.sum_single f.val, Finsupp.sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hshift_eq : shiftExp S r (toExp m) = m := funext fun i ↦ by
      have hi := hr m hm i
      simp only [shiftExp, toExp, equivFunOnFinite_symm_apply]
      rw [Int.toNat_of_nonneg hi]; ring
    ext m'
    by_cases h' : ∃ e, shiftExp S r e = m'
    · rcases h' with ⟨e, rfl⟩
      rw [shiftPoly_apply_shiftExp, MvPolynomial.coeff_monomial, Finsupp.single_apply]
      by_cases he : toExp m = e
      · subst he; simp only [hshift_eq, ↓reduceIte]
      · have hne : m ≠ shiftExp S r e :=
          fun h ↦ he (shiftExp_injective S r (hshift_eq.trans h))
        simp only [Ne.symm he, hne.symm, ↓reduceIte]
    · have hL : shiftPoly S r (MvPolynomial.monomial (toExp m) (f.val m)) m' = 0 := by
        by_contra hne
        obtain ⟨e, _, he⟩ := shiftPoly_support_mem S r _ (Finsupp.mem_support_iff.mpr hne)
        exact h' ⟨e, he⟩
      have hne : m ≠ m' := fun heq ↦ h' ⟨toExp m, hshift_eq.trans heq⟩
      rw [hL, Finsupp.single_apply]
      simp only [hne.symm, ↓reduceIte]

private lemma monomial_X_pow (i : Fin 3) (r : ℕ) :
    (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ) ^ r =
      MvPolynomial.monomial (Finsupp.single i r) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial]

/-- Isomorphism between the Čech complex of `twistedPoly k` and `laurentComplex k`. -/
noncomputable def cechIsoLaurent (k : ℤ) :
    ThreeTermComplex.Iso (cechComplex (twistedPoly k)) (laurentComplex k) := by
  let e1 : ∀ i : Fin 3,
      GradedLoc (twistedPoly k) 1 (step1 (twistedPoly k) i) ≃ₗ[ℂ] laurentSub k {i} := fun i ↦
    locEquivLaurent k 1 {i} (Finset.card_singleton i) (step1 (twistedPoly k) i) (Finsupp.single i 1)
      (fun t ↦ by by_cases h : t = i <;> simp [h])
      (fun _ x ↦ by rw [step1_apply, twistedPoly_act_val, MvPolynomial.X])
  let e2 : ∀ (i j : Fin 3) (hij : i ≠ j),
      GradedLoc (twistedPoly k) 2 (step2 (twistedPoly k) i j) ≃ₗ[ℂ] laurentSub k {i, j} :=
    fun i j hij ↦
      locEquivLaurent k 2 {i, j} (Finset.card_pair hij) (step2 (twistedPoly k) i j)
        (Finsupp.single i 1 + Finsupp.single j 1)
        (fun t ↦ by
          by_cases h1 : t = i
          · subst h1; simp [hij.symm]
          · by_cases h2 : t = j
            · subst h2; simp [hij]
            · simp [h1, h2])
        (fun _ x ↦ by
          rw [step2_apply, twistedPoly_castPiece_val, twistedPoly_act_val, twistedPoly_act_val]
          have hm : MvPolynomial.X j * (MvPolynomial.X i * x.val) =
              (MvPolynomial.X i * MvPolynomial.X j) * x.val := by ring
          rw [hm]; simp [MvPolynomial.X])
  let e3 : GradedLoc (twistedPoly k) 3 (step3 (twistedPoly k)) ≃ₗ[ℂ] laurentSub k {0, 1, 2} :=
    locEquivLaurent k 3 {0, 1, 2} (by decide) (step3 (twistedPoly k))
      (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1)
      (fun t ↦ by fin_cases t <;> simp)
      (fun _ x ↦ by
        rw [step3_apply, twistedPoly_castPiece_val, twistedPoly_act_val, twistedPoly_act_val,
          twistedPoly_act_val]
        have hm : MvPolynomial.X 2 * (MvPolynomial.X 1 * (MvPolynomial.X 0 * x.val)) =
            (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) * x.val := by ring
        rw [hm]; simp [MvPolynomial.X])
  have h12 : ∀ (i j : Fin 3) (hij : i ≠ j) (x : GradedLoc (twistedPoly k) 1
      (step1 (twistedPoly k) i)),
      (e2 i j hij (res12 (twistedPoly k) i j x)).val = (e1 i x).val := by
    intro i j hij x
    induction x using Quotient.ind with | _ p =>
    change shiftPoly {i, j} p.1
      (((twistedPoly k).castPiece _ ((twistedPoly k).actPow j p.1 _ p.2)).val) =
      shiftPoly {i} p.1 p.2.val
    rw [twistedPoly_castPiece_val, twistedPoly_actPow_val, monomial_X_pow]
    refine shiftPoly_mul_monomial_eq _ (fun e ↦ funext fun t ↦ ?_) p.2.val
    simp only [shiftExp, FunLike.coe_add, Pi.add_apply, Finsupp.single_apply]
    by_cases ht1 : t = i
    · subst ht1; simp [hij]
    · by_cases ht2 : t = j
      · subst ht2; simp [ht1]
      · simp [ht1, ht2]
  have h12' : ∀ (i j : Fin 3) (hij : i ≠ j) (x : GradedLoc (twistedPoly k) 1
      (step1 (twistedPoly k) j)),
      (e2 i j hij (res12' (twistedPoly k) i j x)).val = (e1 j x).val := by
    intro i j hij x
    induction x using Quotient.ind with | _ p =>
    change shiftPoly {i, j} p.1
      (((twistedPoly k).castPiece _ ((twistedPoly k).actPow i p.1 _ p.2)).val) =
      shiftPoly {j} p.1 p.2.val
    rw [twistedPoly_castPiece_val, twistedPoly_actPow_val, monomial_X_pow]
    refine shiftPoly_mul_monomial_eq _ (fun e ↦ funext fun t ↦ ?_) p.2.val
    simp only [shiftExp, FunLike.coe_add, Pi.add_apply, Finsupp.single_apply]
    by_cases ht1 : t = i
    · subst ht1; simp [hij]
    · by_cases ht2 : t = j
      · subst ht2; simp [ht1]
      · simp [ht1, ht2]
  have h23 : ∀ (i j l : Fin 3) (hij : i ≠ j) (hijl : ({i, j, l} : Finset (Fin 3)) = Finset.univ)
      (x : GradedLoc (twistedPoly k) 2 (step2 (twistedPoly k) i j)),
      (e3 (res23 (twistedPoly k) i j l hijl x)).val = (e2 i j hij x).val := by
    intro i j l hij hijl x
    induction x using Quotient.ind with | _ p =>
    change shiftPoly {0, 1, 2} p.1
      (((twistedPoly k).castPiece _ ((twistedPoly k).actPow l p.1 _ p.2)).val) =
      shiftPoly {i, j} p.1 p.2.val
    rw [twistedPoly_castPiece_val, twistedPoly_actPow_val, monomial_X_pow]
    refine shiftPoly_mul_monomial_eq _ (fun e ↦ funext fun t ↦ ?_) p.2.val
    simp only [shiftExp, FunLike.coe_add, Pi.add_apply, Finsupp.single_apply]
    have hl_ne_i : l ≠ i := by
      intro h; subst h
      have hcard : ({l, j, l} : Finset (Fin 3)).card ≤ 2 := by
        rw [show ({l, j, l} : Finset (Fin 3)) = {l, j} by ext a; simp [or_comm]]
        exact Finset.card_le_two
      rw [hijl, Finset.card_univ, Fintype.card_fin] at hcard; omega
    have hl_ne_j : l ≠ j := by
      intro h; subst h
      have hcard : ({i, l, l} : Finset (Fin 3)).card ≤ 2 := by
        rw [show ({i, l, l} : Finset (Fin 3)) = {i, l} by ext a; simp]
        exact Finset.card_le_two
      rw [hijl, Finset.card_univ, Fintype.card_fin] at hcard; omega
    have h012 : t ∈ ({0, 1, 2} : Finset (Fin 3)) := by fin_cases t <;> decide
    have ht_mem : t ∈ ({i, j, l} : Finset (Fin 3)) := by rw [hijl]; exact Finset.mem_univ t
    simp only [h012, ↓reduceIte]
    rcases Finset.mem_insert.mp ht_mem with rfl | ht_mem
    · simp [hl_ne_i.symm]
    · rcases Finset.mem_insert.mp ht_mem with rfl | ht_mem
      · simp [hl_ne_j.symm]
      · rw [Finset.mem_singleton.mp ht_mem]; simp [hl_ne_i, hl_ne_j]
  exact
    { e0 := (e1 0).prodCongr ((e1 1).prodCongr (e1 2)),
      e1 := (e2 0 1 (by decide)).prodCongr
        ((e2 0 2 (by decide)).prodCongr (e2 1 2 (by decide))),
      e2 := e3,
      comm0 := fun s ↦ by
        have hd := cechComplex_d0_apply (twistedPoly k) s
        refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
        · change (e2 0 1 (by decide) ((cechComplex (twistedPoly k)).d0 s).1).val =
            (e1 1 s.2.1).val - (e1 0 s.1).val
          rw [congrArg Prod.fst hd, map_sub, Submodule.coe_sub,
            h12' 0 1 (by decide), h12 0 1 (by decide)]
        · change (e2 0 2 (by decide) ((cechComplex (twistedPoly k)).d0 s).2.1).val =
            (e1 2 s.2.2).val - (e1 0 s.1).val
          rw [congrArg (fun p ↦ p.2.1) hd, map_sub, Submodule.coe_sub,
            h12' 0 2 (by decide), h12 0 2 (by decide)]
        · change (e2 1 2 (by decide) ((cechComplex (twistedPoly k)).d0 s).2.2).val =
            (e1 2 s.2.2).val - (e1 1 s.2.1).val
          rw [congrArg (fun p ↦ p.2.2) hd, map_sub, Submodule.coe_sub,
            h12' 1 2 (by decide), h12 1 2 (by decide)],
      comm1 := fun t ↦ Subtype.ext (by
        have hd := cechComplex_d1_apply (twistedPoly k) t
        change (e3 ((cechComplex (twistedPoly k)).d1 t)).val =
          (e2 1 2 (by decide) t.2.2).val - (e2 0 2 (by decide) t.2.1).val +
          (e2 0 1 (by decide) t.1).val
        rw [hd, map_add, map_sub, Submodule.coe_add, Submodule.coe_sub,
          h23 1 2 0 (by decide), h23 0 2 1 (by decide), h23 0 1 2 (by decide)]) }

private noncomputable def laurentH0Equiv (k : ℤ) :
    (laurentComplex k).H0 ≃ₗ[ℂ] HomogPoly k := by
  let fwd : (laurentComplex k).H0 →ₗ[ℂ] HomogPoly k :=
    { toFun := fun s ↦
        ⟨s.val.1.val.sum fun m c ↦
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat) c, by
          have hker := LinearMap.mem_ker.mp s.property
          have h01 : s.val.2.1.val = s.val.1.val := sub_eq_zero.mp (congrArg (fun x ↦ x.1.val) hker)
          have h02 : s.val.2.2.val = s.val.1.val :=
              sub_eq_zero.mp (congrArg (fun x ↦ x.2.1.val) hker)
          refine (homogSubmodule k).sum_mem fun m hm ↦ fun e he ↦ ?_
          rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)]
          have hsum := (s.val.1.property m hm).1
          have hm1 := (s.val.1.property m hm).2 1 (by decide)
          have hm2 := (s.val.1.property m hm).2 2 (by decide)
          have hm0 := (s.val.2.1.property m (h01.symm ▸ hm)).2 0 (by decide)
          simp only [equivFunOnFinite_symm_apply]
          rw [Int.toNat_of_nonneg hm0, Int.toNat_of_nonneg hm1, Int.toNat_of_nonneg hm2]
          exact hsum⟩,
      map_add' := fun a b ↦ Subtype.ext (by
        change (a.val.1.val + b.val.1.val).sum _ = a.val.1.val.sum _ + b.val.1.val.sum _
        exact Finsupp.sum_add_index' (fun _ ↦ map_zero _) (fun _ _ _ ↦ map_add _ _ _)),
      map_smul' := fun c a ↦ Subtype.ext (by
        change (c • a.val.1.val).sum _ = c • a.val.1.val.sum _
        rw [Finsupp.sum_smul_index' (fun _ ↦ map_zero _), Finsupp.smul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ (MvPolynomial.smul_monomial c).symm) }
  let inv : HomogPoly k →ₗ[ℂ] (laurentComplex k).H0 :=
    { toFun := fun p ↦
        have hmem : ∀ S : Finset (Fin 3), shiftPoly ∅ 0 p.val ∈ laurentSub k S := fun S m hm ↦ by
          obtain ⟨e, he, rfl⟩ := shiftPoly_support_mem ∅ 0 p.val hm
          refine ⟨?_, fun i _ ↦ ?_⟩
          · simpa [shiftExp] using p.property e he
          · simp [shiftExp]
        ⟨(⟨shiftPoly ∅ 0 p.val, hmem {0}⟩, ⟨shiftPoly ∅ 0 p.val, hmem {1}⟩,
          ⟨shiftPoly ∅ 0 p.val, hmem {2}⟩), by
          change (laurentComplex k).d0 _ = 0
          exact Prod.ext (Subtype.ext (sub_self _))
            (Prod.ext (Subtype.ext (sub_self _)) (Subtype.ext (sub_self _)))⟩,
      map_add' := fun p q ↦ Subtype.ext (Prod.ext (Subtype.ext (shiftPoly_add _ _ _ _))
        (Prod.ext (Subtype.ext (shiftPoly_add _ _ _ _)) (Subtype.ext (shiftPoly_add _ _ _ _)))),
      map_smul' := fun c p ↦ Subtype.ext (Prod.ext (Subtype.ext (shiftPoly_smul _ _ _ _))
        (Prod.ext (Subtype.ext (shiftPoly_smul _ _ _ _)) (Subtype.ext (shiftPoly_smul _ _ _ _)))) }
  refine LinearEquiv.ofLinearMap fwd inv (LinearMap.ext fun p ↦ Subtype.ext ?_)
    (LinearMap.ext fun s ↦ Subtype.ext ?_)
  · change (shiftPoly ∅ 0 p.val).sum (fun m c ↦
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat) c) = p.val
    ext e
    rw [Finsupp.sum, MvPolynomial.coeff_sum]
    by_cases he : e ∈ p.val.support
    · have hme : shiftExp ∅ 0 e ∈ (shiftPoly ∅ 0 p.val).support := by
        rw [Finsupp.mem_support_iff, shiftPoly_apply_shiftExp]
        exact MvPolynomial.mem_support_iff.mp he
      rw [Finset.sum_eq_single (shiftExp ∅ 0 e)]
      · have heq : (Finsupp.equivFunOnFinite.symm fun i ↦ (shiftExp ∅ 0 e i).toNat) = e := by
          ext i; simp [shiftExp]
        rw [heq, MvPolynomial.coeff_monomial, shiftPoly_apply_shiftExp]; simp only [↓reduceIte]
      · intro m hm hne
        obtain ⟨e', _, rfl⟩ := shiftPoly_support_mem ∅ 0 p.val hm
        have heq : (Finsupp.equivFunOnFinite.symm fun i ↦ (shiftExp ∅ 0 e' i).toNat) = e' := by
          ext i; simp [shiftExp]
        have hne' : e' ≠ e := fun h ↦ hne (congrArg (shiftExp ∅ 0) h)
        rw [heq, MvPolynomial.coeff_monomial]; simp only [hne'.symm, ↓reduceIte]
      · intro h; exact (h hme).elim
    · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp he]
      intro m hm
      obtain ⟨e', he', rfl⟩ := shiftPoly_support_mem ∅ 0 p.val hm
      have heq : (Finsupp.equivFunOnFinite.symm fun i ↦ (shiftExp ∅ 0 e' i).toNat) = e' := by
        ext i; simp [shiftExp]
      have hne' : e' ≠ e := fun h ↦ he (h ▸ he')
      rw [heq, MvPolynomial.coeff_monomial]; simp only [hne'.symm, ↓reduceIte]
  · have hker := LinearMap.mem_ker.mp s.property
    have h01 : s.val.2.1.val = s.val.1.val := sub_eq_zero.mp (congrArg (fun x ↦ x.1.val) hker)
    have h02 : s.val.2.2.val = s.val.1.val := sub_eq_zero.mp (congrArg (fun x ↦ x.2.1.val) hker)
    have hsp : shiftPoly ∅ 0 (s.val.1.val.sum fun m c ↦
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat) c) =
        s.val.1.val := by
      have hlin : ∀ (t : Finset (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) → MvPolynomial (Fin 3) ℂ),
          shiftPoly ∅ 0 (∑ m ∈ t, g m) = ∑ m ∈ t, shiftPoly ∅ 0 (g m) := by
        intro t g
        induction t using Finset.cons_induction with
        | empty => simp [shiftPoly]
        | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, shiftPoly_add, ih]
      simp only [Finsupp.sum, hlin]
      conv_rhs => rw [← Finsupp.sum_single s.val.1.val, Finsupp.sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 := (s.val.1.property m hm).2 1 (by decide)
      have hm2 := (s.val.1.property m hm).2 2 (by decide)
      have hm0 := (s.val.2.1.property m (h01.symm ▸ hm)).2 0 (by decide)
      have hsh : shiftExp ∅ 0 (Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat) = m :=
        funext fun i ↦ by
          simp only [shiftExp, equivFunOnFinite_symm_apply, Finset.notMem_empty,
            ↓reduceIte, sub_zero]
          fin_cases i
          · exact Int.toNat_of_nonneg hm0
          · exact Int.toNat_of_nonneg hm1
          · exact Int.toNat_of_nonneg hm2
      ext m'
      by_cases h' : ∃ e, shiftExp ∅ 0 e = m'
      · rcases h' with ⟨e, rfl⟩
        rw [shiftPoly_apply_shiftExp, MvPolynomial.coeff_monomial, Finsupp.single_apply]
        by_cases he : (Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat) = e
        · subst he; simp only [hsh, ↓reduceIte]
        · have hne : m ≠ shiftExp ∅ 0 e :=
            fun h ↦ he (shiftExp_injective ∅ 0 (hsh.trans h))
          simp only [Ne.symm he, hne.symm, ↓reduceIte]
      · have hL : shiftPoly ∅ 0 (MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat) (s.val.1.val m)) m' = 0 := by
          by_contra hne
          obtain ⟨e, _, he⟩ := shiftPoly_support_mem ∅ 0 _ (Finsupp.mem_support_iff.mpr hne)
          exact h' ⟨e, he⟩
        have hne : m ≠ m' := fun heq ↦ h' ⟨_, hsh.trans heq⟩
        rw [hL, Finsupp.single_apply]
        simp only [hne.symm, ↓reduceIte]
    exact Prod.ext (Subtype.ext hsp)
      (Prod.ext (Subtype.ext (hsp.trans h01.symm)) (Subtype.ext (hsp.trans h02.symm)))

private lemma subsingleton_laurentH1 (k : ℤ) : Subsingleton (laurentComplex k).H1 := by
  classical
  refine ⟨fun x y ↦ ?_⟩
  suffices h0 : ∀ z : (laurentComplex k).H1, z = 0 by exact (h0 x).trans (h0 y).symm
  intro z
  obtain ⟨⟨⟨g01, g02, g12⟩, hker⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [Submodule.Quotient.mk_eq_zero]
  have hcoc : ∀ m : Fin 3 → ℤ, g12.val m - g02.val m + g01.val m = 0 := fun m ↦ by
    have hker' : (laurentComplex k).d1 (g01, g02, g12) = 0 := hker
    have := congrArg (fun f : laurentSub k {0, 1, 2} ↦ f.val m) hker'
    change (g12.val - g02.val + g01.val) m = 0 at this
    simpa using this
  have hg01_neg : ∀ m, m 2 < 0 → g01.val m = 0 := fun m hm ↦ by
    by_contra hne
    have := (g01.property m (Finsupp.mem_support_iff.mpr hne)).2 2 (by decide); omega
  have hg02_neg : ∀ m, m 1 < 0 → g02.val m = 0 := fun m hm ↦ by
    by_contra hne
    have := (g02.property m (Finsupp.mem_support_iff.mpr hne)).2 1 (by decide); omega
  have hg12_neg : ∀ m, m 0 < 0 → g12.val m = 0 := fun m hm ↦ by
    by_contra hne
    have := (g12.property m (Finsupp.mem_support_iff.mpr hne)).2 0 (by decide); omega
  let f0 : (Fin 3 → ℤ) →₀ ℂ := -(g01.val.filter fun m ↦ m 0 < 0 ∧ 0 ≤ m 1 ∧ 0 ≤ m 2)
  let f1 : (Fin 3 → ℤ) →₀ ℂ := g01.val.filter (fun m ↦ 0 ≤ m 0 ∧ 0 ≤ m 2)
  let f2 : (Fin 3 → ℤ) →₀ ℂ := g02.val.filter (fun m ↦ 0 ≤ m 0 ∧ 0 ≤ m 1)
  have hf0 : f0 ∈ laurentSub k {0} := fun m hm ↦ by
    have hmem : m ∈ (g01.val.filter (fun m ↦ m 0 < 0 ∧ 0 ≤ m 1 ∧ 0 ≤ m 2)).support := by
      simpa [f0] using hm
    rw [Finsupp.support_filter, Finset.mem_filter] at hmem
    refine ⟨(g01.property m hmem.1).1, fun i hi ↦ ?_⟩
    fin_cases i
    · exact (hi (by decide)).elim
    · exact hmem.2.2.1
    · exact hmem.2.2.2
  have hf1 : f1 ∈ laurentSub k {1} := fun m hm ↦ by
    rw [Finsupp.support_filter, Finset.mem_filter] at hm
    refine ⟨(g01.property m hm.1).1, fun i hi ↦ ?_⟩
    fin_cases i
    · exact hm.2.1
    · exact (hi (by decide)).elim
    · exact hm.2.2
  have hf2 : f2 ∈ laurentSub k {2} := fun m hm ↦ by
    rw [Finsupp.support_filter, Finset.mem_filter] at hm
    refine ⟨(g02.property m hm.1).1, fun i hi ↦ ?_⟩
    fin_cases i
    · exact hm.2.1
    · exact hm.2.2
    · exact (hi (by decide)).elim
  refine ⟨(⟨f0, hf0⟩, ⟨f1, hf1⟩, ⟨f2, hf2⟩), ?_⟩
  apply Prod.ext
  · apply Subtype.ext; ext m
    change f1 m - f0 m = g01.val m
    simp only [f0, f1, neg_apply, Finsupp.filter_apply, sub_neg_eq_add]
    by_cases h2 : 0 ≤ m 2
    · by_cases h0 : 0 ≤ m 0
      · simp [h0, h2]
      · by_cases h1 : 0 ≤ m 1
        · have h0' : m 0 < 0 ∧ 0 ≤ m 1 ∧ 0 ≤ m 2 := ⟨by omega, h1, h2⟩
          simp [h0, h0']
        · have hc := hcoc m
          rw [hg12_neg m (by omega), hg02_neg m (by omega)] at hc
          have h0' : ¬(m 0 < 0 ∧ 0 ≤ m 1 ∧ 0 ≤ m 2) := by omega
          simp [h0, h0']; linear_combination -hc
    · rw [hg01_neg m (by omega)]; simp [h2]
  · apply Prod.ext
    · apply Subtype.ext; ext m
      change f2 m - f0 m = g02.val m
      simp only [f0, f2, neg_apply, Finsupp.filter_apply, sub_neg_eq_add]
      by_cases h1 : 0 ≤ m 1
      · by_cases h0 : 0 ≤ m 0
        · simp [h0, h1]
        · have hc := hcoc m
          rw [hg12_neg m (by omega)] at hc
          by_cases h2 : 0 ≤ m 2
          · have h0' : m 0 < 0 ∧ 0 ≤ m 1 ∧ 0 ≤ m 2 := ⟨by omega, h1, h2⟩
            simp [h0, h0']; linear_combination hc
          · rw [hg01_neg m (by omega)] at hc
            have h0' : ¬(m 0 < 0 ∧ 0 ≤ m 1 ∧ 0 ≤ m 2) := by omega
            simp [h0, h0']; linear_combination hc
      · rw [hg02_neg m (by omega)]; simp [h1]
    · apply Subtype.ext; ext m
      change f2 m - f1 m = g12.val m
      simp only [f1, f2, Finsupp.filter_apply]
      have hc := hcoc m
      by_cases h0 : 0 ≤ m 0
      · by_cases h1 : 0 ≤ m 1 <;> by_cases h2 : 0 ≤ m 2
        · simp [h0, h1, h2]; linear_combination -hc
        · rw [hg01_neg m (by omega)] at hc; simp [h0, h1, h2]; linear_combination -hc
        · rw [hg02_neg m (by omega)] at hc; simp [h0, h1, h2]; linear_combination -hc
        · rw [hg01_neg m (by omega), hg02_neg m (by omega)] at hc
          simp [h0, h1, h2]; linear_combination -hc
      · rw [hg12_neg m (by omega)]; simp [h0]

private noncomputable def laurentH2Equiv (k : ℤ) :
    (laurentComplex k).H2 ≃ₗ[ℂ] HomogPoly (-k - 3) := by
  classical
  let proj : (laurentComplex k).C2 →ₗ[ℂ] HomogPoly (-k - 3) :=
    { toFun := fun f ↦
        ⟨(f.val.filter fun m ↦ m 0 < 0 ∧ m 1 < 0 ∧ m 2 < 0).sum fun m c ↦
            MvPolynomial.monomial
              (Finsupp.equivFunOnFinite.symm fun i ↦ (-m i - 1).toNat) c, by
          refine (homogSubmodule (-k - 3)).sum_mem fun m hm ↦ fun e he ↦ ?_
          rw [Finsupp.support_filter, Finset.mem_filter] at hm
          rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)]
          have hsum := (f.property m hm.1).1
          simp only [equivFunOnFinite_symm_apply]
          rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
            Int.toNat_of_nonneg (by omega)]
          omega⟩,
      map_add' := fun a b ↦ Subtype.ext (by
        change ((a.val + b.val).filter _).sum _ = (a.val.filter _).sum _ + (b.val.filter _).sum _
        rw [Finsupp.filter_add]
        exact Finsupp.sum_add_index' (fun _ ↦ map_zero _) (fun _ _ _ ↦ map_add _ _ _)),
      map_smul' := fun c a ↦ Subtype.ext (by
        change ((c • a.val).filter _).sum _ = c • (a.val.filter _).sum _
        rw [Finsupp.filter_smul, Finsupp.sum_smul_index' (fun _ ↦ map_zero _),
          Finsupp.smul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ (MvPolynomial.smul_monomial c).symm) }
  have hker : LinearMap.ker proj = LinearMap.range (laurentComplex k).d1 := by
    ext f; constructor
    · intro hf
      have hneg : ∀ m : Fin 3 → ℤ, m 0 < 0 → m 1 < 0 → m 2 < 0 → f.val m = 0 := by
        intro m h0 h1 h2
        let e : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (-m i - 1).toNat
        have hcoeff := congrArg (fun p : HomogPoly (-k -
            3) ↦ p.val.coeff e) (LinearMap.mem_ker.mp hf)
        change ((f.val.filter fun m' ↦ m' 0 < 0 ∧ m' 1 < 0 ∧ m' 2 < 0).sum fun m' c ↦
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (-m' i - 1).toNat) c).coeff e
          = 0 at hcoeff
        rw [Finsupp.sum, MvPolynomial.coeff_sum] at hcoeff
        by_cases hm : m ∈ (f.val.filter fun m' ↦ m' 0 < 0 ∧ m' 1 < 0 ∧ m' 2 < 0).support
        · rw [Finset.sum_eq_single m] at hcoeff
          · rw [MvPolynomial.coeff_monomial,
              Finsupp.filter_apply_pos (p := fun m' ↦ m' 0 < 0 ∧ m' 1 < 0 ∧ m' 2 < 0)
                f.val ⟨h0, h1, h2⟩] at hcoeff
            change (if e = e then f.val m else 0) = 0 at hcoeff
            simpa only [↓reduceIte] using hcoeff
          · intro m' hm' hne
            rw [Finsupp.support_filter, Finset.mem_filter] at hm'
            have hne' : (Finsupp.equivFunOnFinite.symm fun i ↦ (-m' i - 1).toNat) ≠ e :=
              fun heq ↦ hne (neg_pred_toNat_inj hm'.2 ⟨h0, h1, h2⟩ heq)
            rw [MvPolynomial.coeff_monomial]; simp only [hne'.symm, ↓reduceIte]
          · intro h; exact (h hm).elim
        · rw [Finsupp.mem_support_iff, not_not,
            Finsupp.filter_apply_pos (p := fun m' ↦ m' 0 < 0 ∧ m' 1 < 0 ∧ m' 2 < 0)
              f.val ⟨h0, h1, h2⟩] at hm
          exact hm
      let g12 : (Fin 3 → ℤ) →₀ ℂ := f.val.filter fun m ↦ 0 ≤ m 0
      let g02 : (Fin 3 → ℤ) →₀ ℂ := -(f.val.filter fun m ↦ m 0 < 0 ∧ 0 ≤ m 1)
      let g01 : (Fin 3 → ℤ) →₀ ℂ := f.val.filter fun m ↦ m 0 < 0 ∧ m 1 < 0 ∧ 0 ≤ m 2
      have hg12 : g12 ∈ laurentSub k {1, 2} := fun m hm ↦ by
        rw [Finsupp.support_filter, Finset.mem_filter] at hm
        refine ⟨(f.property m hm.1).1, fun i hi ↦ ?_⟩
        fin_cases i
        · exact hm.2
        · exact (hi (by decide)).elim
        · exact (hi (by decide)).elim
      have hg02 : g02 ∈ laurentSub k {0, 2} := fun m hm ↦ by
        have hmem : m ∈ (f.val.filter fun m ↦ m 0 < 0 ∧ 0 ≤ m 1).support := by simpa [g02] using hm
        rw [Finsupp.support_filter, Finset.mem_filter] at hmem
        refine ⟨(f.property m hmem.1).1, fun i hi ↦ ?_⟩
        fin_cases i
        · exact (hi (by decide)).elim
        · exact hmem.2.2
        · exact (hi (by decide)).elim
      have hg01 : g01 ∈ laurentSub k {0, 1} := fun m hm ↦ by
        rw [Finsupp.support_filter, Finset.mem_filter] at hm
        refine ⟨(f.property m hm.1).1, fun i hi ↦ ?_⟩
        fin_cases i
        · exact (hi (by decide)).elim
        · exact (hi (by decide)).elim
        · exact hm.2.2.2
      refine ⟨(⟨g01, hg01⟩, ⟨g02, hg02⟩, ⟨g12, hg12⟩), Subtype.ext (Finsupp.ext fun m ↦ ?_)⟩
      change g12 m - g02 m + g01 m = f.val m
      simp only [g12, g02, g01, neg_apply, Finsupp.filter_apply, sub_neg_eq_add]
      by_cases h0 : 0 ≤ m 0
      · have h0' : ¬(m 0 < 0 ∧ 0 ≤ m 1) := by omega
        have h0'' : ¬(m 0 < 0 ∧ m 1 < 0 ∧ 0 ≤ m 2) := by omega
        simp [h0, h0', h0'']
      · by_cases h1 : 0 ≤ m 1
        · have h0' : m 0 < 0 ∧ 0 ≤ m 1 := ⟨by omega, h1⟩
          simp [h0, h0']
        · by_cases h2 : 0 ≤ m 2
          · have h0'' : m 0 < 0 ∧ m 1 < 0 ∧ 0 ≤ m 2 := ⟨by omega, by omega, h2⟩
            simp [h0, h0'']
          · have h0' : ¬(m 0 < 0 ∧ 0 ≤ m 1) := by omega
            have h0'' : ¬(m 0 < 0 ∧ m 1 < 0 ∧ 0 ≤ m 2) := by omega
            simp [h0, h0', h0'', hneg m (by omega) (by omega) (by omega)]
    · rintro ⟨⟨g01, g02, g12⟩, rfl⟩
      change proj ((laurentComplex k).d1 (g01, g02, g12)) = 0
      apply Subtype.ext
      change ((g12.val - g02.val + g01.val).filter fun m ↦ m 0 < 0 ∧ m 1 < 0 ∧ m 2 < 0).sum _ = 0
      suffices hfilt : (g12.val - g02.val + g01.val).filter (fun m ↦ m 0 < 0 ∧ m 1 < 0 ∧
          m 2 < 0) = 0 by
        rw [hfilt]; simp
      ext m
      rw [Finsupp.filter_apply, FunLike.coe_zero, Pi.zero_apply]
      split_ifs with h
      · have h12 : g12.val m = 0 := by
          by_contra hne
          have := (g12.property m (Finsupp.mem_support_iff.mpr hne)).2 0 (by decide); omega
        have h02 : g02.val m = 0 := by
          by_contra hne
          have := (g02.property m (Finsupp.mem_support_iff.mpr hne)).2 1 (by decide); omega
        have h01 : g01.val m = 0 := by
          by_contra hne
          have := (g01.property m (Finsupp.mem_support_iff.mpr hne)).2 2 (by decide); omega
        simp [h12, h02, h01]
      · rfl
  have hsurj : Function.Surjective proj := fun p ↦ by
    let f : (Fin 3 → ℤ) →₀ ℂ := ∑ e ∈ p.val.support,
      Finsupp.single (fun i ↦ -(e i : ℤ) - 1) (p.val.coeff e)
    have hf : f ∈ laurentSub k {0, 1, 2} := fun m hm ↦ by
      have hne : f m ≠ 0 := Finsupp.mem_support_iff.mp hm
      simp only [f, finsupp_finset_sum_apply, Finsupp.single_apply] at hne
      obtain ⟨e, he, hte⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hm_eq : (fun i ↦ -(e i : ℤ) - 1) = m := by
        by_cases h : m = (fun i ↦ -(e i : ℤ) - 1)
        · exact h.symm
        · simp [h] at hte
      refine ⟨?_, fun i hi ↦ (hi (by fin_cases i <;> decide)).elim⟩
      have hdeg := p.property e he
      rw [← hm_eq]; dsimp only; omega
    refine ⟨⟨f, hf⟩, Subtype.ext ?_⟩
    have hf_apply : ∀ e : Fin 3 →₀ ℕ, f (fun i ↦ -(e i : ℤ) - 1) = p.val.coeff e := fun e ↦ by
      simp only [f, finsupp_finset_sum_apply, Finsupp.single_apply]
      have hinj : Function.Injective (fun e' : Fin 3 →₀ ℕ ↦ (fun i ↦ -(e' i : ℤ) - 1)) := by
        intro e1 e2 heq; ext i
        have := congr_fun heq i; dsimp only at this; omega
      by_cases he : e ∈ p.val.support
      · rw [Finset.sum_eq_single e]
        · simp only [↓reduceIte]
        · intro e' _ hne
          have hne' : (fun i ↦ -(e' i : ℤ) - 1) ≠ (fun i ↦ -(e i : ℤ) - 1) :=
            fun h ↦ hne (hinj h)
          simp only [hne'.symm, ↓reduceIte]
        · intro h; exact (h he).elim
      · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp he]
        intro e' he'
        have hne' : (fun i ↦ -(e' i : ℤ) - 1) ≠ (fun i ↦ -(e i : ℤ) - 1) :=
          fun h ↦ he (hinj h ▸ he')
        simp only [hne'.symm, ↓reduceIte]
    ext e
    change ((f.filter fun m ↦ m 0 < 0 ∧ m 1 < 0 ∧ m 2 < 0).sum fun m c ↦
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (-m i - 1).toNat) c).coeff e =
      p.val.coeff e
    rw [Finsupp.sum, MvPolynomial.coeff_sum]
    let m₀ : Fin 3 → ℤ := fun i ↦ -(e i : ℤ) - 1
    have hm₀_neg : m₀ 0 < 0 ∧ m₀ 1 < 0 ∧ m₀ 2 < 0 := ⟨by dsimp [m₀]; omega,
      by dsimp [m₀]; omega, by dsimp [m₀]; omega⟩
    have heq₀ : (Finsupp.equivFunOnFinite.symm fun i ↦ (-m₀ i - 1).toNat) = e := by
      ext i; simp [m₀]
    by_cases hmem : m₀ ∈ (f.filter fun m ↦ m 0 < 0 ∧ m 1 < 0 ∧ m 2 < 0).support
    · rw [Finset.sum_eq_single m₀]
      · rw [heq₀, MvPolynomial.coeff_monomial,
          Finsupp.filter_apply_pos (p := fun m ↦ m 0 < 0 ∧ m 1 < 0 ∧ m 2 < 0) f hm₀_neg, hf_apply]
        simp only [↓reduceIte]
      · intro m hm hne
        rw [Finsupp.support_filter, Finset.mem_filter] at hm
        have hne' : (Finsupp.equivFunOnFinite.symm fun i ↦ (-m i - 1).toNat) ≠ e :=
          fun heq ↦ hne (neg_pred_toNat_inj hm.2 hm₀_neg (heq.trans heq₀.symm))
        rw [MvPolynomial.coeff_monomial]; simp only [hne'.symm, ↓reduceIte]
      · intro h; exact (h hmem).elim
    · rw [Finset.sum_eq_zero]
      · rw [Finsupp.mem_support_iff, not_not,
          Finsupp.filter_apply_pos (p := fun m ↦ m 0 < 0 ∧ m 1 < 0 ∧ m 2 < 0) f hm₀_neg,
          hf_apply] at hmem
        exact hmem.symm
      · intro m hm
        rw [Finsupp.support_filter, Finset.mem_filter] at hm
        have hne' : (Finsupp.equivFunOnFinite.symm fun i ↦ (-m i - 1).toNat) ≠ e := by
          intro heq; apply hmem
          have hm_eq : m = m₀ := neg_pred_toNat_inj hm.2 hm₀_neg (heq.trans heq₀.symm)
          rw [← hm_eq, Finsupp.support_filter, Finset.mem_filter]
          exact hm
        rw [MvPolynomial.coeff_monomial]; simp only [hne'.symm, ↓reduceIte]
  exact (Submodule.quotEquivOfEq (LinearMap.range (laurentComplex k).d1) (LinearMap.ker proj)
    hker.symm).trans (proj.quotKerEquivOfSurjective hsurj)

private lemma finiteDimensional_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℂ V]
    (_ : Subsingleton V) : FiniteDimensional ℂ V :=
  Module.Finite.of_surjective (0 : (Fin 0 → ℂ) →ₗ[ℂ] V) (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)

private lemma finrank_zero_of_subsingleton' {V : Type*} [AddCommGroup V] [Module ℂ V]
    (_ : Subsingleton V) : Module.finrank ℂ V = 0 :=
  Module.finrank_zero_of_subsingleton

theorem isFiniteCohomology_twistedPoly (k : ℤ) :
    (cechComplex (twistedPoly k)).IsFiniteCohomology :=
  (cechIsoLaurent k).isFiniteCohomology_iff.mpr
    ⟨(laurentH0Equiv k).symm.finiteDimensional,
     finiteDimensional_of_subsingleton (subsingleton_laurentH1 k),
     (laurentH2Equiv k).symm.finiteDimensional⟩

theorem two_mul_eulerChar_twistedPoly (k : ℤ) :
    2 * (cechComplex (twistedPoly k)).eulerChar = (k + 2) * (k + 1) := by
  rw [(cechIsoLaurent k).eulerChar_eq, ThreeTermComplex.eulerChar_def,
    (laurentH0Equiv k).finrank_eq, finrank_zero_of_subsingleton' (subsingleton_laurentH1 k),
    (laurentH2Equiv k).finrank_eq]
  push_cast
  by_cases h0 : 0 ≤ k
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, (Int.toNat_of_nonneg h0).symm⟩
    have h2 : Module.finrank ℂ (HomogPoly (-(n : ℤ) - 3)) = 0 :=
      finrank_zero_of_subsingleton' (subsingleton_homogPoly_of_neg (by omega))
    rw [h2]; push_cast
    have hfr : (2 * Module.finrank ℂ (HomogPoly n) : ℤ) = ((n + 2) * (n + 1) : ℕ) := by
      exact_mod_cast two_mul_finrank_homogPoly n
    push_cast at hfr; linarith
  · by_cases h3 : k ≤ -3
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, -k - 3 = n :=
        ⟨(-k - 3).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
      have h0' : Module.finrank ℂ (HomogPoly k) = 0 :=
        finrank_zero_of_subsingleton' (subsingleton_homogPoly_of_neg (by omega))
      rw [h0', hn]; push_cast
      have hfr : (2 * Module.finrank ℂ (HomogPoly n) : ℤ) = ((n + 2) * (n + 1) : ℕ) := by
        exact_mod_cast two_mul_finrank_homogPoly n
      push_cast at hfr
      have hk : k = -(n : ℤ) - 3 := by omega
      rw [hk]; nlinarith
    · have h0' : Module.finrank ℂ (HomogPoly k) = 0 :=
        finrank_zero_of_subsingleton' (subsingleton_homogPoly_of_neg (by omega))
      have h2' : Module.finrank ℂ (HomogPoly (-k - 3)) = 0 :=
        finrank_zero_of_subsingleton' (subsingleton_homogPoly_of_neg (by omega))
      rw [h0', h2']; push_cast
      have : k = -1 ∨ k = -2 := by omega
      rcases this with rfl | rfl <;> norm_num


end Projectivization

end
