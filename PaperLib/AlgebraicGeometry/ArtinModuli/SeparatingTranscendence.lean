module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field

/-!
# Separating Transcendence Bases and Jacobian Converse

Unified separating transcendence basis and Jacobian criterion machinery for Néron
`p`-desingularization.

## Main declarations

- `HasSeparableMinimalRelations`: abstract separability criterion for minimal-degree relations.
- `hasSeparableMinimalRelations_of_charZero`, `hasSeparableMinimalRelations_of_linearIndepOn_pow`:
  characteristic-zero and Mac Lane `p`-power criteria for `HasSeparableMinimalRelations`.
- `exists_separating_jacobian_system`: separating transcendence basis with nonzero Jacobian minor.
- `exists_disjoint_separating_basis_of_jacobian_det_ne_zero`,
  `algebraicIndependent_and_separable_of_jacobian_det_ne_zero_of_separable`,
  `algebraicIndependent_and_separable_of_jacobian_det_ne_zero`: Jacobian converse theorems.
-/

universe u

namespace TauCeti.AlgebraicGeometry

open MvPolynomial

/-- A field extension `K → Ω` has separable minimal relations if every nonzero multivariate
polynomial relation of minimal total degree has at least one nonzero partial derivative. -/
public def HasSeparableMinimalRelations (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] : Prop :=
  ∀ {S : Type} [Fintype S] (a : S → Ω) (F : MvPolynomial S K),
    F ≠ 0 → aeval a F = 0 →
    (∀ F' : MvPolynomial S K, F' ≠ 0 → aeval a F' = 0 → F.totalDegree ≤ F'.totalDegree) →
    ∃ i : S, pderiv i F ≠ 0

/-- Partial differentiation strictly decreases the total degree whenever the derivative is
nonzero. -/
private lemma pderiv_totalDegree_lt {K : Type*} [CommRing K] {ι : Type*}
    (F : MvPolynomial ι K) (i : ι) (h : pderiv i F ≠ 0) :
    (pderiv i F).totalDegree < F.totalDegree := by
  classical
  have hne : (pderiv i F).support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hempty
    exact h (support_eq_empty.mp hempty)
  have hlt_all : ∀ m ∈ (pderiv i F).support, m.sum (fun _ k ↦ k) < F.totalDegree := by
    intro m hm
    have hcm : (pderiv i F).coeff m ≠ 0 := mem_support_iff.mp hm
    rw [coeff_pderiv] at hcm
    have hFm : F.coeff (m + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hcm
    have hmem : m + Finsupp.single i 1 ∈ F.support := mem_support_iff.mpr hFm
    have hle : (m + Finsupp.single i 1).sum (fun _ k ↦ k) ≤ F.totalDegree :=
      Finset.le_sup (f := fun s : ι →₀ ℕ ↦ s.sum fun _ k ↦ k) hmem
    have hsum : (m + Finsupp.single i 1).sum (fun _ k ↦ k) = m.sum (fun _ k ↦ k) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    omega
  obtain ⟨m₀, hm₀⟩ := hne
  have hpos : 0 < F.totalDegree := Nat.lt_of_le_of_lt (Nat.zero_le _) (hlt_all m₀ hm₀)
  rw [totalDegree, Finset.sup_lt_iff hpos]
  exact hlt_all

/-- If a polynomial relation `F` vanishes at `w|_S` and `(∂F/∂X_i)(w|_S) ≠ 0`, then `w i` is
separable algebraic over `K(w|_{S \ {i}})`. -/
private lemma isSeparable_of_mvPolynomial_pderiv_ne_zero
    {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    {M : ℕ} {S : Finset (Fin M)} {w : Fin M → Ω}
    (i : S) (F : MvPolynomial S K)
    (hFa : aeval (fun ν : S ↦ w ν.val) F = 0)
    (hFp : aeval (fun ν : S ↦ w ν.val) (pderiv i F) ≠ 0) :
    IsSeparable (IntermediateField.adjoin K
      (Set.range (fun ν : S.erase i.val ↦ w ν.val))) (w i.val) := by
  classical
  let S' := S.erase i.val
  let E' : IntermediateField K Ω := IntermediateField.adjoin K (Set.range (fun ν : S' ↦ w ν.val))
  let e : S ≃ Option S' :=
    { toFun := fun ν ↦
        if h : ν = i then none
        else some ⟨ν.val, Finset.mem_erase.mpr ⟨fun h1 ↦ h (Subtype.ext h1), ν.property⟩⟩
      invFun := fun o ↦
        match o with
        | none => i
        | some ν => ⟨ν.val, Finset.mem_of_mem_erase ν.property⟩
      left_inv := fun ν ↦ by
        by_cases h : ν = i
        · subst h; simp
        · simp [h]
      right_inv := fun o ↦ by
        cases o with
        | none => simp
        | some ν =>
          have hne : (⟨ν.val, Finset.mem_of_mem_erase ν.property⟩ : S) ≠ i :=
            fun h ↦ (Finset.ne_of_mem_erase ν.property) (congrArg Subtype.val h)
          simp [hne] }
  let evS' : MvPolynomial S' K →ₐ[K] E' :=
    aeval fun ν : S' ↦ (⟨w ν.val, IntermediateField.subset_adjoin K _ ⟨ν, rfl⟩⟩ : E')
  let toUni : MvPolynomial S K →ₐ[K] Polynomial E' :=
    (Polynomial.mapAlgHom evS').comp
      ((optionEquivLeft K S').toAlgHom.comp (renameEquiv K e).toAlgHom)
  have htoUni_X_i : toUni (X i) = Polynomial.X := by
    simp [toUni, e]
  have htoUni_X_ne : ∀ (ν : S) (hν : ν ≠ i),
      toUni (X ν) = Polynomial.C
        ⟨w ν.val, IntermediateField.subset_adjoin K _
          ⟨⟨ν.val, Finset.mem_erase.mpr ⟨fun h ↦ hν (Subtype.ext h), ν.property⟩⟩, rfl⟩⟩ := by
    intro ν hν
    simp [toUni, e, hν, evS']
  have heval_toUni : ∀ P : MvPolynomial S K,
      Polynomial.aeval (w i.val) (toUni P) = aeval (fun ν : S ↦ w ν.val) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [← algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
      change Polynomial.aeval (w i.val) (Polynomial.C (algebraMap K E' c)) = algebraMap K Ω c
      rw [Polynomial.aeval_C]
      rfl
    | add p₁ p₂ hp₁ hp₂ =>
      simp [map_add, hp₁, hp₂]
    | mul_X p ν hp =>
      simp only [map_mul, hp]
      congr 1
      by_cases hν : ν = i
      · subst hν; simp [htoUni_X_i]
      · simp [htoUni_X_ne ν hν]
  have hderiv_toUni : ∀ P : MvPolynomial S K,
      Polynomial.aeval (w i.val) (Polynomial.derivative (toUni P)) =
        aeval (fun ν : S ↦ w ν.val) (pderiv i P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [pderiv_C, map_zero, ← algebraMap_eq, AlgHom.commutes]
      change Polynomial.aeval (w i.val) (Polynomial.derivative (Polynomial.C (algebraMap K E' c))) =
        0
      rw [Polynomial.derivative_C, map_zero]
    | add p₁ p₂ hp₁ hp₂ =>
      simp [map_add, hp₁, hp₂]
    | mul_X p ν hp =>
      rw [map_mul, Polynomial.derivative_mul, map_add, map_mul, map_mul,
        pderiv_mul, map_add, map_mul, map_mul, hp, heval_toUni p]
      by_cases hν : ν = i
      · subst hν
        rw [htoUni_X_i, Polynomial.derivative_X, pderiv_X_self]
        simp
      · rw [htoUni_X_ne ν hν, Polynomial.derivative_C, pderiv_X_of_ne hν]
        simp
  let P : Polynomial E' := toUni F
  have hP_eval : Polynomial.aeval (w i.val) P = 0 := (heval_toUni F).trans hFa
  have hP_deriv : Polynomial.aeval (w i.val) (Polynomial.derivative P) ≠ 0 := by
    rw [hderiv_toUni F]
    exact hFp
  have hP_ne : P ≠ 0 := fun h0 ↦ hP_deriv (by simp [h0])
  have hint : IsIntegral E' (w i.val) :=
    isAlgebraic_iff_isIntegral.mp ⟨P, hP_ne, hP_eval⟩
  obtain ⟨Q, hQ⟩ := minpoly.dvd E' (w i.val) hP_eval
  have hmp_deriv_ne : Polynomial.derivative (minpoly E' (w i.val)) ≠ 0 := by
    intro h0
    apply hP_deriv
    rw [hQ, Polynomial.derivative_mul, h0, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
  exact (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).mpr hmp_deriv_ne

private lemma pderiv_ne_zero_of_mem_support {K : Type*} [Field K] {S : Type*}
    {F : MvPolynomial S K} {d : S →₀ ℕ} {i : S} (hd : d ∈ F.support)
    (hi : d i ≠ 0) (hcast : ((d i : ℕ) : K) ≠ 0) : pderiv i F ≠ 0 := by
  intro hp0
  let m : S →₀ ℕ := d - Finsupp.single i 1
  have hm_add : m + Finsupp.single i 1 = d := by
    ext j
    simp only [FunLike.coe_add, Pi.add_apply, m, Finsupp.tsub_apply]
    by_cases hij : i = j
    · subst hij; simp; omega
    · simp [hij]
  have hm_i : m i + 1 = d i := by
    simpa [Finsupp.single_eq_same] using congrArg (fun f : S →₀ ℕ ↦ f i) hm_add
  have hc := congrArg (fun p : MvPolynomial S K ↦ p.coeff m) hp0
  rw [coeff_pderiv, hm_add, ← Nat.cast_one, ← Nat.cast_add, hm_i] at hc
  rcases mul_eq_zero.mp (by simpa using hc : F.coeff d * (d i : K) = 0) with hFd | hdi
  · exact (mem_support_iff.mp hd) hFd
  · exact hcast hdi

public section

/-- Characteristic-zero field extensions always have separable minimal relations. -/
theorem hasSeparableMinimalRelations_of_charZero
    (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [CharZero K] :
    HasSeparableMinimalRelations K Ω := by
  classical
  intro S _ a F hF0 hFa _
  have hdeg_ne : F.totalDegree ≠ 0 := by
    intro h0
    have hC := totalDegree_eq_zero_iff_eq_C.mp h0
    rw [hC, aeval_C, map_eq_zero] at hFa
    rw [hC, hFa, map_zero] at hF0
    exact hF0 rfl
  have hdeg_pos : 0 < F.totalDegree := Nat.pos_of_ne_zero hdeg_ne
  obtain ⟨d, hd_supp, hd_pos⟩ : ∃ d ∈ F.support, 0 < d.sum (fun _ k ↦ k) := by
    by_contra hall
    push Not at hall
    have hle : F.totalDegree ≤ 0 := Finset.sup_le fun d hd ↦ hall d hd
    omega
  obtain ⟨i, hi_ne⟩ : ∃ i : S, d i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hd0 : d.sum (fun _ k ↦ k) = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    omega
  exact ⟨i, pderiv_ne_zero_of_mem_support hd_supp hi_ne (Nat.cast_ne_zero.mpr hi_ne)⟩

/-- Characteristic-`p` field extensions where `p`-th powers preserve `K`-linear independence
(Mac Lane's criterion) have separable minimal relations. -/
theorem hasSeparableMinimalRelations_of_linearIndepOn_pow
    (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]
    (p : ℕ) (hp : p.Prime) [CharP K p]
    (H : ∀ s : Finset Ω,
      LinearIndepOn K _root_.id (s : Set Ω) → LinearIndepOn K (· ^ p) (s : Set Ω)) :
    HasSeparableMinimalRelations K Ω := by
  classical
  intro S _ a F hF0 hFa hFmin
  obtain ⟨i, d, hd_supp, hndvd⟩ :=
    MvPolynomial.exists_mem_support_not_dvd_of_forall_totalDegree_le p hp H hFmin hF0 hFa
  have hi_ne : d i ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero p)
  have hcast_ne : ((d i : ℕ) : K) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff K p]
  exact ⟨i, pderiv_ne_zero_of_mem_support hd_supp hi_ne hcast_ne⟩

/-- Unified construction of a separating transcendence basis of `w|_S` and a polynomial system
with variables in `S` vanishing at `w` with nonvanishing `r × r` Jacobian minor on `τ`, over any
field extension `K → Ω` with separable minimal relations. -/
theorem exists_separating_jacobian_system
    {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    (hsepRel : HasSeparableMinimalRelations K Ω)
    {M : ℕ} (w : Fin M → Ω) (S : Finset (Fin M)) :
    ∃ (r : ℕ) (τ : Fin r ↪ Fin M) (f : Fin r → MvPolynomial (Fin M) K),
      (∀ a : Fin r, τ a ∈ S) ∧
      (∀ a : Fin r, (f a).vars ⊆ S) ∧
      (∀ a : Fin r, aeval w (f a) = 0) ∧
      aeval w (Matrix.det (Matrix.of fun a b : Fin r ↦ pderiv (τ b) (f a))) ≠ 0 ∧
      AlgebraicIndependent K (fun ν : {ν : Fin M // ν ∈ S ∧ ν ∉ Set.range τ} ↦ w ν.val) ∧
      ∀ j ∈ S, IsSeparable (IntermediateField.adjoin K
        (Set.range (fun ν : {ν : Fin M // ν ∈ S ∧ ν ∉ Set.range τ} ↦ w ν.val))) (w j) := by
  classical
  induction hcard : S.card using Nat.strongRecOn generalizing S with
  | ind n ih =>
    by_cases hind : AlgebraicIndependent K (fun ν : S ↦ w ν.val)
    · refine ⟨0, ⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, Fin.elim0,
        fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, ?_, ?_, ?_⟩
      · simp
      · let e : {ν : Fin M // ν ∈ S ∧ ν ∉ Set.range (Fin.elim0 : Fin 0 → Fin M)} ≃ S :=
          { toFun := fun ν ↦ ⟨ν.val, ν.property.1⟩
            invFun := fun ν ↦ ⟨ν.val, ν.property, by simp⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact hind.comp e e.injective
      · intro j hj
        have hmem : w j ∈ IntermediateField.adjoin K
            (Set.range (fun ν : {ν : Fin M // ν ∈ S ∧ ν ∉ Set.range (Fin.elim0 : Fin 0 → Fin M)} ↦
              w ν.val)) :=
          IntermediateField.subset_adjoin K _ ⟨⟨j, hj, by simp⟩, rfl⟩
        exact isSeparable_algebraMap
          (⟨w j, hmem⟩ : IntermediateField.adjoin K _)
    · have hrel_nonempty :
          ∃ F : MvPolynomial S K, F ≠ 0 ∧ aeval (fun ν : S ↦ w ν.val) F = 0 := by
        rw [algebraicIndependent_iff] at hind
        push Not at hind
        obtain ⟨F, hFa, hF0⟩ := hind
        exact ⟨F, hF0, hFa⟩
      have hdeg_ex : ∃ d : ℕ, ∃ F : MvPolynomial S K,
          F ≠ 0 ∧ aeval (fun ν : S ↦ w ν.val) F = 0 ∧ F.totalDegree = d := by
        obtain ⟨F, hF0, hFa⟩ := hrel_nonempty
        exact ⟨F.totalDegree, F, hF0, hFa, rfl⟩
      obtain ⟨F, hF0, hFa, hFdeg⟩ := Nat.find_spec hdeg_ex
      have hFmin : ∀ F' : MvPolynomial S K,
          F' ≠ 0 → aeval (fun ν : S ↦ w ν.val) F' = 0 → F.totalDegree ≤ F'.totalDegree := by
        intro F' hF'0 hF'a
        rw [hFdeg]
        exact Nat.find_min' hdeg_ex ⟨F', hF'0, hF'a, rfl⟩
      obtain ⟨i, hi_deriv⟩ := hsepRel (fun ν : S ↦ w ν.val) F hF0 hFa hFmin
      have hFp_ne : aeval (fun ν : S ↦ w ν.val) (pderiv i F) ≠ 0 := by
        intro h0
        have hle := hFmin (pderiv i F) hi_deriv h0
        have hlt := pderiv_totalDegree_lt F i hi_deriv
        omega
      have hi_sep : IsSeparable (IntermediateField.adjoin K
          (Set.range (fun ν : S.erase i.val ↦ w ν.val))) (w i.val) :=
        isSeparable_of_mvPolynomial_pderiv_ne_zero i F hFa hFp_ne
      let S' := S.erase i.val
      have hS'_card : S'.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem i.property
      obtain ⟨r', τ', f', hτ'_mem, hf'_vars, hf'_eval, hdet', hind', hsep'⟩ :=
        ih S'.card hS'_card S' rfl
      have hi_not_range : i.val ∉ Set.range τ' := by
        rintro ⟨a, ha⟩
        have hmem := hτ'_mem a
        rw [ha] at hmem
        exact (Finset.notMem_erase i.val S) hmem
      let τ_fun : Fin (r' + 1) → Fin M := Fin.snoc τ' i.val
      have hτ_inj : Function.Injective τ_fun := by
        intro a b
        refine Fin.lastCases ?_ (fun a' ↦ ?_) a
        · refine Fin.lastCases (fun _ ↦ rfl) (fun b' h ↦ ?_) b
          simp only [τ_fun, Fin.snoc_last, Fin.snoc_castSucc] at h
          exact absurd ⟨b', h.symm⟩ hi_not_range
        · refine Fin.lastCases (fun h ↦ ?_) (fun b' h ↦ ?_) b
          · simp only [τ_fun, Fin.snoc_last, Fin.snoc_castSucc] at h
            exact absurd ⟨a', h⟩ hi_not_range
          · simp only [τ_fun, Fin.snoc_castSucc] at h
            exact congrArg Fin.castSucc (τ'.injective h)
      let τ : Fin (r' + 1) ↪ Fin M := ⟨τ_fun, hτ_inj⟩
      let F_M : MvPolynomial (Fin M) K := rename Subtype.val F
      let f : Fin (r' + 1) → MvPolynomial (Fin M) K := Fin.snoc f' F_M
      have hrange_eq : Set.range τ = insert i.val (Set.range τ') := by
        ext x
        simp only [Set.mem_range, Set.mem_insert_iff]
        constructor
        · rintro ⟨a, rfl⟩
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a
          · left; simp [τ, τ_fun]
          · right; exact ⟨a', by simp [τ, τ_fun]⟩
        · rintro (rfl | ⟨a', rfl⟩)
          · exact ⟨Fin.last r', by simp [τ, τ_fun]⟩
          · exact ⟨a'.castSucc, by simp [τ, τ_fun]⟩
      have hτ_last : τ (Fin.last r') = i.val := by simp [τ, τ_fun]
      have hτ_cast : ∀ a' : Fin r', τ a'.castSucc = τ' a' := fun a' ↦ by simp [τ, τ_fun]
      let hB_equiv :
          {ν : Fin M // ν ∈ S ∧ ν ∉ Set.range τ} ≃ {ν : Fin M // ν ∈ S' ∧ ν ∉ Set.range τ'} :=
        { toFun := fun ν ↦ ⟨ν.val,
            Finset.mem_erase.mpr ⟨fun h ↦ ν.property.2 ⟨Fin.last r', by rw [hτ_last, h]⟩,
              ν.property.1⟩,
            fun ⟨a', ha'⟩ ↦ ν.property.2 ⟨a'.castSucc, by rw [hτ_cast, ha']⟩⟩
          invFun := fun ν ↦ ⟨ν.val, Finset.mem_of_mem_erase ν.property.1,
            fun h ↦ by
              rw [hrange_eq] at h
              rcases h with h1 | h'
              · have hm : i.val ∈ S' := h1 ▸ ν.property.1
                exact (Finset.notMem_erase i.val S) hm
              · exact ν.property.2 h'⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hB_range : Set.range (fun ν : {ν : Fin M // ν ∈ S ∧ ν ∉ Set.range τ} ↦ w ν.val) =
          Set.range (fun ν : {ν : Fin M // ν ∈ S' ∧ ν ∉ Set.range τ'} ↦ w ν.val) := by
        ext x
        constructor
        · rintro ⟨ν, rfl⟩; exact ⟨hB_equiv ν, rfl⟩
        · rintro ⟨ν, rfl⟩; exact ⟨hB_equiv.symm ν, rfl⟩
      refine ⟨r' + 1, τ, f, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a
        refine Fin.lastCases ?_ (fun a' ↦ ?_) a
        · rw [hτ_last]; exact i.property
        · rw [hτ_cast]; exact Finset.mem_of_mem_erase (hτ'_mem a')
      · intro a
        refine Fin.lastCases ?_ (fun a' ↦ ?_) a
        · simp only [f, Fin.snoc_last, F_M]
          intro x hx
          have hsub := vars_rename (f := (Subtype.val : S → Fin M)) F hx
          obtain ⟨ν, _, rfl⟩ := Finset.mem_image.mp hsub
          exact ν.property
        · simp only [f, Fin.snoc_castSucc]
          exact (hf'_vars a').trans (Finset.erase_subset i.val S)
      · intro a
        refine Fin.lastCases ?_ (fun a' ↦ ?_) a
        · simp only [f, Fin.snoc_last, F_M, aeval_rename]
          exact hFa
        · simp only [f, Fin.snoc_castSucc]
          exact hf'_eval a'
      · let evW : MvPolynomial (Fin M) K →+* Ω := (aeval w).toRingHom
        let J : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Ω :=
          Matrix.of fun a b ↦ evW (pderiv (τ b) (f a))
        have hdet_eq :
            aeval w (Matrix.det (Matrix.of fun a b : Fin (r' + 1) ↦ pderiv (τ b) (f a))) =
              J.det := by
          change evW (Matrix.det (Matrix.of fun a b : Fin (r' + 1) ↦ pderiv (τ b) (f a))) = J.det
          rw [RingHom.map_det evW]
          rfl
        rw [hdet_eq, Matrix.det_succ_column J (Fin.last r'), Fin.sum_univ_castSucc]
        have htop_zero : ∀ a' : Fin r', J a'.castSucc (Fin.last r') = 0 := by
          intro a'
          have hnotmem : i.val ∉ (f' a').vars := fun hm ↦
            (Finset.notMem_erase i.val S) (hf'_vars a' hm)
          simp only [J, Matrix.of_apply, hτ_last, f, Fin.snoc_castSucc]
          rw [pderiv_eq_zero_of_notMem_vars hnotmem, map_zero]
        have hsum_zero : ∑ a' : Fin r',
            (-1 : Ω) ^ (a'.castSucc.val + (Fin.last r').val) *
              J a'.castSucc (Fin.last r') *
                (J.submatrix a'.castSucc.succAbove (Fin.last r').succAbove).det = 0 :=
          Finset.sum_eq_zero fun a' _ ↦ by rw [htop_zero a', mul_zero, zero_mul]
        rw [hsum_zero, zero_add]
        have hsign : (-1 : Ω) ^ ((Fin.last r').val + (Fin.last r').val) = 1 := by
          rw [← two_mul, pow_mul]
          norm_num
        have hlast_entry :
            J (Fin.last r') (Fin.last r') = aeval (fun ν : S ↦ w ν.val) (pderiv i F) := by
          simp only [J, Matrix.of_apply, hτ_last, f, Fin.snoc_last, F_M, evW,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          rw [pderiv_rename Subtype.val_injective i F, aeval_rename]
          rfl
        have hsub_det : (J.submatrix (Fin.last r').succAbove (Fin.last r').succAbove).det =
            aeval w (Matrix.det (Matrix.of fun a b : Fin r' ↦ pderiv (τ' b) (f' a))) := by
          change (J.submatrix (Fin.last r').succAbove (Fin.last r').succAbove).det =
            evW (Matrix.det (Matrix.of fun a b : Fin r' ↦ pderiv (τ' b) (f' a)))
          rw [RingHom.map_det evW]
          congr 1
          ext a b
          simp [J, f, Fin.succAbove_last, hτ_cast]
        rw [hsign, one_mul, hlast_entry, hsub_det]
        exact mul_ne_zero hFp_ne hdet'
      · exact hind'.comp hB_equiv hB_equiv.injective
      · intro j hj
        let K_B := IntermediateField.adjoin K
          (Set.range (fun ν : {ν : Fin M // ν ∈ S ∧ ν ∉ Set.range τ} ↦ w ν.val))
        let K_B' := IntermediateField.adjoin K
          (Set.range (fun ν : {ν : Fin M // ν ∈ S' ∧ ν ∉ Set.range τ'} ↦ w ν.val))
        have hKB_eq : K_B = K_B' := by simp only [K_B, K_B', hB_range]
        change IsSeparable K_B (w j)
        rw [hKB_eq]
        by_cases hji : j = i.val
        · subst hji
          let E' : IntermediateField K Ω :=
            IntermediateField.adjoin K (Set.range (fun ν : S' ↦ w ν.val))
          let E'' : IntermediateField K_B' Ω :=
            IntermediateField.adjoin K_B' (Set.range (fun ν : S' ↦ w ν.val))
          have hE''_sep : Algebra.IsSeparable K_B' E'' := by
            rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
            rintro _ ⟨ν, rfl⟩
            exact hsep' ν.val ν.property
          have hE'_le : E' ≤ E''.restrictScalars K := by
            rw [IntermediateField.adjoin_le_iff]
            rintro _ ⟨ν, rfl⟩
            exact IntermediateField.subset_adjoin K_B' _ ⟨ν, rfl⟩
          have hi_sep_E'' : IsSeparable E'' (w i.val) := by
            let _ : Algebra E' E'' :=
              RingHom.toAlgebra (IntermediateField.inclusion hE'_le).toRingHom
            have _ : IsScalarTower E' E'' Ω := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
            exact IsSeparable.tower_top E'' hi_sep
          exact IsSeparable.of_algebra_isSeparable_of_isSeparable K_B' hi_sep_E''
        · exact hsep' j (Finset.mem_erase.mpr ⟨hji, hj⟩)

end

/-- Chain rule for an algebra derivation `D : Derivation K L L` applied to `aeval wL f`. -/
private lemma derivation_aeval_eq_sum_pderiv {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    {ι : Type*} [Fintype ι] (w : ι → L) (D : Derivation K L L) (f : MvPolynomial ι K) :
    D (aeval w f) = ∑ i : ι, aeval w (pderiv i f) * D (w i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, Derivation.map_algebraMap]
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, ← Finset.sum_add_distrib, add_mul]
  | mul_X p k hp =>
    rw [map_mul, Derivation.leibniz, aeval_X, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    have hsplit : ∀ i : ι,
        aeval w (pderiv i (p * X k)) * D (w i) =
          w k * (aeval w (pderiv i p) * D (w i)) +
            (if i = k then aeval w p * D (w k) else 0) := by
      intro i
      rw [pderiv_mul]
      by_cases hik : i = k
      · subst hik
        simp only [pderiv_X_self, mul_one, map_add, map_mul, aeval_X, ↓reduceIte]
        ring
      · simp only [pderiv_X_of_ne (Ne.symm hik), mul_zero, add_zero, map_mul, aeval_X, hik,
          ↓reduceIte]
        ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [add_comm]

/-- Extends the partial derivative `∂/∂b_{i₀}` on `K[b]` to a `K`-derivation on any separable
algebraic extension `L` of `K(b)` via formal smoothness and `TrivSqZeroExt`. -/
private lemma exists_derivation_of_algebraicIndependent_isSeparable
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    {ι : Type*} [DecidableEq ι] (b : ι → L) (hind : AlgebraicIndependent K b)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin K (Set.range b)) L)
    (i₀ : ι) :
    ∃ D : Derivation K L L, ∀ i : ι, D (b i) = if i = i₀ then 1 else 0 := by
  classical
  let B_sub : Subalgebra K L := Algebra.adjoin K (Set.range b)
  let K₀ : IntermediateField K L := IntermediateField.adjoin K (Set.range b)
  let e_B : MvPolynomial ι K ≃ₐ[K] B_sub := hind.aevalEquiv
  have hEtale_K₀L : Algebra.FormallyEtale K₀ L := Algebra.FormallyEtale.of_isSeparable K₀ L
  have hSmooth_BL : Algebra.FormallySmooth B_sub L := by
    open scoped IntermediateField.algebraAdjoinAdjoin in
    have hEtale_BK₀ : Algebra.FormallyEtale B_sub K₀ :=
      Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors B_sub)
    have hEtale_BL : Algebra.FormallyEtale B_sub L := Algebra.FormallyEtale.comp B_sub K₀ L
    exact inferInstance
  let d_B : B_sub → L := fun x ↦ ((e_B (pderiv i₀ (e_B.symm x)) : B_sub) : L)
  have hd_B_add : ∀ x₁ x₂ : B_sub, d_B (x₁ + x₂) = d_B x₁ + d_B x₂ := fun x₁ x₂ ↦ by
    simp [d_B, map_add]
  have hd_B_mul : ∀ x₁ x₂ : B_sub, d_B (x₁ * x₂) = (x₁ : L) * d_B x₂ + (x₂ : L) * d_B x₁ := by
    intro x₁ x₂
    simp only [d_B, map_mul, pderiv_mul, map_add, Subalgebra.coe_add, Subalgebra.coe_mul,
      AlgEquiv.apply_symm_apply]
    ring
  have hd_B_alg : ∀ c : K, d_B (algebraMap K B_sub c) = 0 := by
    intro c
    have hsymm : e_B.symm (algebraMap K B_sub c) = C c := by
      apply e_B.injective
      rw [AlgEquiv.apply_symm_apply, ← algebraMap_eq]
      exact (AlgEquiv.commutes e_B c).symm
    simp [d_B, hsymm]
  let f_B : B_sub →+* TrivSqZeroExt L L :=
    { toFun := fun x ↦ TrivSqZeroExt.inl (x : L) + TrivSqZeroExt.inr (d_B x)
      map_one' := by
        have h1 : d_B 1 = 0 := by simpa using hd_B_alg 1
        simp [h1]
      map_mul' := fun x₁ x₂ ↦ by
        simp only [Subalgebra.coe_mul, hd_B_mul, add_mul, mul_add, TrivSqZeroExt.inl_mul_inl,
          TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inr_mul_inl, TrivSqZeroExt.inr_mul_inr,
          smul_eq_mul, op_smul_eq_mul, add_zero, TrivSqZeroExt.inr_add]
        rw [mul_comm (d_B x₁) (x₂ : L)]
        abel
      map_zero' := by
        have h0 : d_B 0 = 0 := by simpa using hd_B_alg 0
        simp [h0]
      map_add' := fun x₁ x₂ ↦ by
        simp only [Subalgebra.coe_add, hd_B_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
        abel }
  let _ : Algebra B_sub (TrivSqZeroExt L L) := RingHom.toAlgebra f_B
  let fst_alg : TrivSqZeroExt L L →ₐ[B_sub] L :=
    { toRingHom := (TrivSqZeroExt.fstHom ℕ L L).toRingHom
      commutes' := fun x ↦ by
        change TrivSqZeroExt.fst (f_B x) = (x : L)
        simp [f_B] }
  have hfst_surj : Function.Surjective fst_alg := fun x ↦ ⟨TrivSqZeroExt.inl x, by simp [fst_alg]⟩
  have hfst_ker_sq : (RingHom.ker fst_alg.toRingHom) ^ 2 = ⊥ := by
    rw [eq_bot_iff, pow_two, Ideal.mul_le]
    intro a ha b hb
    have ha0 : TrivSqZeroExt.fst a = 0 := ha
    have hb0 : TrivSqZeroExt.fst b = 0 := hb
    have ha_eq : a = TrivSqZeroExt.inr (TrivSqZeroExt.snd a) := by
      conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq a]
      rw [ha0, TrivSqZeroExt.inl_zero, zero_add]
    have hb_eq : b = TrivSqZeroExt.inr (TrivSqZeroExt.snd b) := by
      conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq b]
      rw [hb0, TrivSqZeroExt.inl_zero, zero_add]
    rw [Ideal.mem_bot, ha_eq, hb_eq, TrivSqZeroExt.inr_mul_inr]
  let g_lift : L →ₐ[B_sub] TrivSqZeroExt L L :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id B_sub L) fst_alg hfst_surj ⟨2, hfst_ker_sq⟩
  have hfst_glift : ∀ x : L, TrivSqZeroExt.fst (g_lift x) = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply
      (AlgHom.id B_sub L) fst_alg hfst_surj ⟨2, hfst_ker_sq⟩
  let D : Derivation K L L :=
    { toFun := fun x ↦ TrivSqZeroExt.snd (g_lift x)
      map_add' := fun x y ↦ by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun c x ↦ by
        have hc_eq : c • x = algebraMap B_sub L (algebraMap K B_sub c) * x := by
          rw [Algebra.smul_def]; rfl
        rw [hc_eq, map_mul, AlgHom.commutes]
        have hf_c : algebraMap B_sub (TrivSqZeroExt L L) (algebraMap K B_sub c) =
            TrivSqZeroExt.inl (algebraMap K L c) := by
          change TrivSqZeroExt.inl ((algebraMap K B_sub c : B_sub) : L) +
            TrivSqZeroExt.inr (d_B (algebraMap K B_sub c)) = _
          rw [hd_B_alg c, TrivSqZeroExt.inr_zero, add_zero]
          rfl
        rw [hf_c, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
          smul_eq_mul, op_smul_eq_mul, zero_mul, add_zero, Algebra.smul_def]
        rfl
      map_one_eq_zero' := by
        change TrivSqZeroExt.snd (g_lift 1) = 0
        rw [map_one, TrivSqZeroExt.snd_one]
      leibniz' := fun x y ↦ by
        change TrivSqZeroExt.snd (g_lift (x * y)) =
          x • TrivSqZeroExt.snd (g_lift y) + y • TrivSqZeroExt.snd (g_lift x)
        rw [map_mul, TrivSqZeroExt.snd_mul, hfst_glift, hfst_glift]
        simp only [smul_eq_mul, op_smul_eq_mul]
        ring }
  refine ⟨D, fun i ↦ ?_⟩
  have hX : b i = algebraMap B_sub L (e_B (X i)) := by
    change b i = (aeval b (X i) : L)
    simp
  have hgX : g_lift (b i) = f_B (e_B (X i)) := by
    rw [hX, AlgHom.commutes]; rfl
  change TrivSqZeroExt.snd (g_lift (b i)) = if i = i₀ then 1 else 0
  rw [hgX]
  simp only [f_B, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, d_B, AlgEquiv.symm_apply_apply]
  by_cases hi : i = i₀
  · subst hi; simp
  · simp [pderiv_X_of_ne hi, hi]

/-- In a field extension `L / K` that is algebraic over `K(b)` for a finite algebraically
independent family `b : ι₁ → L`, any algebraically independent family `c : ι₂ → L` of the same
finite cardinality makes `L` algebraic over `K(c)`. -/
private lemma isAlgebraic_of_algebraicIndependent_card_eq
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (b : ι₁ → L) (c : ι₂ → L)
    (hb_ind : AlgebraicIndependent K b)
    (hb_alg : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range b)) L)
    (hc_ind : AlgebraicIndependent K c)
    (hcard : Fintype.card ι₂ = Fintype.card ι₁) :
    Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range c)) L := by
  classical
  have hb_tb : IsTranscendenceBasis K b := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨hb_ind, ?_⟩
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact hb_alg
  let s : Set L := Set.range c
  have hs_ind : AlgebraicIndependent K ((↑) : s → L) := hc_ind.to_subtype_range
  obtain ⟨T, hsT, hT_tb⟩ := exists_isTranscendenceBasis_superset hs_ind
  have hfin_s : s.Finite := Set.finite_range _
  let _ : Fintype s := hfin_s.fintype
  have hcard_s : Fintype.card s = Fintype.card ι₁ := by
    have heq : Fintype.card s = Fintype.card ι₂ :=
      Fintype.card_of_bijective (Equiv.ofInjective _ hc_ind.injective).symm.bijective
    rw [heq, hcard]
  have hcard_T : Cardinal.mk T = Cardinal.mk s := by
    have h1 := hT_tb.lift_cardinalMk_eq hb_tb
    have h2 : Cardinal.lift.{0, u} (Cardinal.mk T) =
        Cardinal.lift.{u, 0} (Cardinal.mk ι₁) := by
      simpa using h1
    have h3 : Cardinal.mk s = (Fintype.card ι₁ : Cardinal.{u}) := by
      rw [Cardinal.mk_fintype, hcard_s]
    have h4 : Cardinal.mk T = (Fintype.card ι₁ : Cardinal.{u}) := by
      simpa [Cardinal.lift_id', Cardinal.mk_fintype] using h2
    rw [h4, h3]
  have hT_eq : T = s := by
    have hfin_T : T.Finite := by
      rw [← Cardinal.mk_set_lt_aleph0_iff, hcard_T, Cardinal.mk_set_lt_aleph0_iff]
      exact hfin_s
    let _ : Fintype T := hfin_T.fintype
    have hnat : Fintype.card T = Fintype.card s := by
      rw [← Nat.cast_inj (R := Cardinal.{u}), ← Cardinal.mk_fintype, ← Cardinal.mk_fintype]
      exact hcard_T
    have hle : T.ncard ≤ s.ncard := by
      rw [← Set.fintypeCard_eq_ncard T, ← Set.fintypeCard_eq_ncard s, hnat]
    exact (Set.eq_of_subset_of_ncard_le hsT hle hfin_T).symm
  have hs_tb : IsTranscendenceBasis K ((↑) : s → L) := hT_eq ▸ hT_tb
  have h := hs_tb.isAlgebraic_field
  have hrange : Set.range ((↑) : s → L) = Set.range c := by
    ext x
    simp [s]
  rwa [hrange] at h

/-- Transfers separability inside an intermediate field `L` of `Ω / K` to separability of
elements in `Ω` over the corresponding intermediate field. -/
private lemma isSeparable_coe_of_isSeparable_adjoin
    {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    (L : IntermediateField K Ω) {ι : Type*} (wL : ι → L)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin K (Set.range wL)) L)
    (x : L) :
    IsSeparable (IntermediateField.adjoin K (Set.range (fun i : ι ↦ (wL i : Ω)))) (x : Ω) := by
  let s : Set L := Set.range wL
  let K_s : IntermediateField K L := IntermediateField.adjoin K s
  let K_Ω : IntermediateField K Ω :=
    IntermediateField.adjoin K (Set.range (fun i : ι ↦ (wL i : Ω)))
  have hmap : K_s.map L.val = K_Ω := by
    rw [IntermediateField.adjoin_map]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨wL i, ⟨i, rfl⟩, rfl⟩
  let e : K_s ≃ₐ[K] K_Ω := (K_s.equivMap L.val).trans (IntermediateField.equivOfEq hmap)
  have hsep_x : IsSeparable K_s x := Algebra.IsSeparable.isSeparable K_s x
  let P : Polynomial K_Ω := (minpoly K_s x).map e.toRingHom
  have hP_sep : P.Separable := Polynomial.Separable.map hsep_x
  have hP_eval : Polynomial.aeval (x : Ω) P = 0 := by
    have heval : ∀ Q : Polynomial K_s,
        Polynomial.aeval (x : Ω) (Q.map e.toRingHom) = L.val (Polynomial.aeval x Q) := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        rw [Polynomial.map_add, map_add, map_add, map_add, hq₁, hq₂]
      | monomial k c =>
        simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, map_mul, map_pow]
        rfl
    rw [heval (minpoly K_s x), minpoly.aeval, map_zero]
  exact hP_sep.of_dvd (minpoly.dvd K_Ω (x : Ω) hP_eval)

/-- If a finite field extension `L / F` has no nonzero `F`-derivations `L → L`, then
`L / F` is separable. -/
private lemma isSeparable_of_forall_derivation_eq_zero
    {F L : Type u} [Field F] [Field L] [Algebra F L] [Module.Finite F L]
    (hD0 : ∀ d : Derivation F L L, d = 0) :
    Algebra.IsSeparable F L := by
  classical
  obtain ⟨p, hp_char⟩ := CharP.exists F
  by_cases hp0 : p = 0
  · subst hp0
    have _ : CharZero F := CharP.charP_to_charZero F
    exact Algebra.IsSeparable.of_integral F L
  · have hp : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp0
    have _ : ExpChar F p := ExpChar.prime hp
    by_contra hnot
    let S : IntermediateField F L := separableClosure F L
    have hS_ne : S ≠ ⊤ := fun htop ↦
      hnot ⟨fun x ↦ by
        have hx : x ∈ S := htop.symm ▸ trivial
        exact mem_separableClosure_iff.mp hx⟩
    have hgap_ex : ∃ d : ℕ, ∃ E : IntermediateField F L,
        S ≤ E ∧ E ≠ ⊤ ∧ Module.finrank F L - Module.finrank F E = d :=
      ⟨Module.finrank F L - Module.finrank F S, S, le_rfl, hS_ne, rfl⟩
    obtain ⟨E, hSE, hE_ne, hE_gap⟩ := Nat.find_spec hgap_ex
    have hE_max : ∀ E' : IntermediateField F L, S ≤ E' → E' ≠ ⊤ →
        Module.finrank F E' ≤ Module.finrank F E := by
      intro E' hSE' hE'_ne
      have hle := Nat.find_min' hgap_ex ⟨E', hSE', hE'_ne, rfl⟩
      have hleL : Module.finrank F E ≤ Module.finrank F L :=
        Submodule.finrank_le E.toSubmodule
      have hleL' : Module.finrank F E' ≤ Module.finrank F L :=
        Submodule.finrank_le E'.toSubmodule
      omega
    have hα_ex : ∃ α : L, α ∉ E := by
      by_contra hall
      push Not at hall
      exact hE_ne (eq_top_iff.mpr fun x _ ↦ hall x)
    obtain ⟨α, hα⟩ := hα_ex
    have hpi_S : IsPurelyInseparable S L :=
      separableClosure.eq_bot_iff.mp (separableClosure.separableClosure_eq_bot F L)
    have _ : CharP S p := charP_of_injective_algebraMap (algebraMap F S).injective p
    have _ : ExpChar S p := ExpChar.prime hp
    have hpow_ex : ∃ k : ℕ, α ^ (p ^ k) ∈ E := by
      obtain ⟨k, s, hs⟩ := IsPurelyInseparable.pow_mem S p α
      refine ⟨k, hSE ?_⟩
      rw [← hs]
      exact s.property
    let k := Nat.find hpow_ex
    have hk_mem : α ^ (p ^ k) ∈ E := Nat.find_spec hpow_ex
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, pow_one] at hk_mem
      exact hα hk_mem
    let β : L := α ^ (p ^ (k - 1))
    have hβ_not : β ∉ E := Nat.find_min hpow_ex (by omega : k - 1 < k)
    have htop_β : IntermediateField.adjoin E ({β} : Set L) = ⊤ := by
      by_contra hne
      let E' : IntermediateField F L :=
        (IntermediateField.adjoin E ({β} : Set L)).restrictScalars F
      have hE_lt : E.toSubmodule < E'.toSubmodule := by
        refine lt_of_le_of_ne (fun x hx ↦ IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : E)) ?_
        intro heq
        have : β ∈ E.toSubmodule := by
          rw [heq]
          exact IntermediateField.subset_adjoin E ({β} : Set L) rfl
        exact hβ_not this
      have hE'_ne : E' ≠ ⊤ := fun h ↦ hne (eq_top_iff.mpr fun x _ ↦ by
        have hx : x ∈ E' := h ▸ trivial
        exact hx)
      have hlt_rk : Module.finrank F E < Module.finrank F E' :=
        Submodule.finrank_lt_finrank_of_lt hE_lt
      have hle_rk := hE_max E' (hSE.trans hE_lt.le) hE'_ne
      omega
    have _ : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
    have _ : ExpChar E p := ExpChar.prime hp
    have hpi_E : IsPurelyInseparable E L := by
      rw [isPurelyInseparable_iff_pow_mem E p]
      intro x
      obtain ⟨n, s, hs⟩ := IsPurelyInseparable.pow_mem S p x
      exact ⟨n, ⟨(s : L), hSE s.property⟩, hs⟩
    let mβ : Polynomial E := minpoly E β
    have hmβ_deriv : Polynomial.derivative mβ = 0 := by
      obtain ⟨n, y, hn⟩ := (isPurelyInseparable_iff_minpoly_eq_X_pow_sub_C E p).mp hpi_E β
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        rw [hn0, pow_zero, pow_one] at hn
        have h1 : Polynomial.aeval β (minpoly E β) = 0 := minpoly.aeval E β
        rw [hn] at h1
        have hβ_eq : β = (y : L) := sub_eq_zero.mp (by simpa using h1)
        exact hβ_not (hβ_eq ▸ y.property)
      have hpn : p ∣ p ^ n := dvd_pow_self p hn_pos.ne'
      change Polynomial.derivative (minpoly E β) = 0
      rw [hn, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
        Polynomial.derivative_X_pow]
      have hcast : ((p ^ n : ℕ) : E) = 0 := by
        obtain ⟨r, hr⟩ := hpn
        rw [hr, Nat.cast_mul, CharP.cast_eq_zero E p, zero_mul]
      rw [hcast, Polynomial.C_0, zero_mul]
    let e_adj : AdjoinRoot mβ ≃ₐ[E] IntermediateField.adjoin E ({β} : Set L) :=
      IntermediateField.adjoinRootEquivAdjoin E (Algebra.IsIntegral.isIntegral β)
    let e_top : IntermediateField.adjoin E ({β} : Set L) ≃ₐ[E] L :=
      (IntermediateField.equivOfEq htop_β).trans IntermediateField.topEquiv
    let eL : AdjoinRoot mβ ≃ₐ[E] L := e_adj.trans e_top
    have hker_deriv : ∀ q ∈ Ideal.span ({mβ} : Set (Polynomial E)),
        AdjoinRoot.mk mβ (Polynomial.derivative q) = 0 := by
      intro q hq
      rw [Ideal.mem_span_singleton] at hq
      obtain ⟨r, rfl⟩ := hq
      rw [Polynomial.derivative_mul, hmβ_deriv, zero_mul, zero_add, map_mul,
        AdjoinRoot.mk_self, zero_mul]
    let mk_lin : Polynomial E →ₗ[E] AdjoinRoot mβ :=
      (Ideal.Quotient.mkₐ E (Ideal.span ({mβ} : Set (Polynomial E)))).toLinearMap
    let f_lin : Polynomial E →ₗ[E] AdjoinRoot mβ := mk_lin.comp Polynomial.derivative
    let I_E : Submodule E (Polynomial E) :=
      (Ideal.span ({mβ} : Set (Polynomial E))).restrictScalars E
    let d_adj_lin : AdjoinRoot mβ →ₗ[E] AdjoinRoot mβ :=
      Submodule.liftQ I_E f_lin (fun q hq ↦ hker_deriv q hq)
    have hd_adj_mk : ∀ q : Polynomial E,
        d_adj_lin (AdjoinRoot.mk mβ q) = AdjoinRoot.mk mβ (Polynomial.derivative q) :=
      fun _ ↦ rfl
    let D_adj : Derivation E (AdjoinRoot mβ) (AdjoinRoot mβ) :=
      { toLinearMap := d_adj_lin
        map_one_eq_zero' := by
          change d_adj_lin (AdjoinRoot.mk mβ 1) = 0
          rw [hd_adj_mk, Polynomial.derivative_one, map_zero]
        leibniz' := fun x y ↦ by
          obtain ⟨p₁, rfl⟩ := AdjoinRoot.mk_surjective x
          obtain ⟨p₂, rfl⟩ := AdjoinRoot.mk_surjective y
          change d_adj_lin (AdjoinRoot.mk mβ (p₁ * p₂)) = _
          rw [hd_adj_mk, Polynomial.derivative_mul, map_add, map_mul, map_mul,
            hd_adj_mk, hd_adj_mk, smul_eq_mul, smul_eq_mul]
          ring }
    let D_E : Derivation E L L :=
      { toFun := fun x ↦ eL (D_adj (eL.symm x))
        map_add' := fun x y ↦ by simp [map_add]
        map_smul' := fun c x ↦ by simp
        map_one_eq_zero' := by simp
        leibniz' := fun x y ↦ by
          change eL (D_adj (eL.symm (x * y))) =
            x • eL (D_adj (eL.symm y)) + y • eL (D_adj (eL.symm x))
          simp only [map_mul, Derivation.leibniz, map_add, smul_eq_mul,
            AlgEquiv.apply_symm_apply] }
    let D_F : Derivation F L L :=
      { toFun := D_E
        map_add' := D_E.map_add'
        map_smul' := fun c x ↦ by
          have hc : c • x = (algebraMap F E c) • x := by
            rw [Algebra.smul_def, Algebra.smul_def]; rfl
          rw [hc, D_E.map_smul, Algebra.smul_def, Algebra.smul_def]
          rfl
        map_one_eq_zero' := D_E.map_one_eq_zero'
        leibniz' := D_E.leibniz' }
    have hDF0 : D_F = 0 := hD0 D_F
    have hD_root : D_adj (AdjoinRoot.root mβ) = 1 := by
      change d_adj_lin (AdjoinRoot.mk mβ Polynomial.X) = 1
      rw [hd_adj_mk, Polynomial.derivative_X, map_one]
    have hD_eval : D_F (eL (AdjoinRoot.root mβ)) = 1 := by
      change eL (D_adj (eL.symm (eL (AdjoinRoot.root mβ)))) = 1
      rw [AlgEquiv.symm_apply_apply, hD_root, map_one]
    rw [hDF0] at hD_eval
    exact zero_ne_one hD_eval

/-- If a finite family `v : ι → L` in a field extension `L / K` with separable minimal relations
admits dual `K`-derivations `d_{i₀}(v_i) = δ_{i, i₀}`, then `v` is algebraically independent
over `K`. -/
private lemma algebraicIndependent_of_dual_derivations
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    (hsepRel : HasSeparableMinimalRelations K L)
    {ι : Type} [Finite ι] [DecidableEq ι] (v : ι → L)
    (hdual : ∀ i₀ : ι, ∃ d : Derivation K L L, ∀ i : ι, d (v i) = if i = i₀ then 1 else 0) :
    AlgebraicIndependent K v := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_contra hdep
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  have hdeg_ex : ∃ d : ℕ, ∃ q : MvPolynomial ι K,
      q ≠ 0 ∧ aeval v q = 0 ∧ q.totalDegree = d := by
    obtain ⟨q, hqa, hq0⟩ := hdep
    exact ⟨q.totalDegree, q, hq0, hqa, rfl⟩
  obtain ⟨q, hq0, hqa, hqdeg⟩ := Nat.find_spec hdeg_ex
  have hqmin : ∀ q' : MvPolynomial ι K,
      q' ≠ 0 → aeval v q' = 0 → q.totalDegree ≤ q'.totalDegree := by
    intro q' hq'0 hq'a
    rw [hqdeg]
    exact Nat.find_min' hdeg_ex ⟨q', hq'0, hq'a, rfl⟩
  obtain ⟨i₁, hi₁_deriv⟩ := hsepRel v q hq0 hqa hqmin
  have hqp_ne : aeval v (pderiv i₁ q) ≠ 0 := by
    intro h0
    have hle := hqmin (pderiv i₁ q) hi₁_deriv h0
    have hlt := pderiv_totalDegree_lt q i₁ hi₁_deriv
    omega
  obtain ⟨d, hd⟩ := hdual i₁
  have h0 : d (aeval v q) = 0 := by rw [hqa, map_zero]
  rw [derivation_aeval_eq_sum_pderiv] at h0
  simp_rw [hd] at h0
  exact hqp_ne (by simpa using h0)

/-- Transfers separability over `K(w|_{B₀})` in `Ω` down to the intermediate field
`L = K(w)` over `K(wL|_{B₀})`. -/
private lemma isSeparable_adjoin_of_isSeparable_coe
    {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    {M : ℕ} (w : Fin M → Ω) (B₀ : Finset (Fin M))
    (hB₀_sep : ∀ j : Fin M,
      IsSeparable (IntermediateField.adjoin K (Set.range (fun ν : B₀ ↦ w ν.val))) (w j)) :
    let L : IntermediateField K Ω := IntermediateField.adjoin K (Set.range w)
    let wL : Fin M → L := fun j ↦ ⟨w j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩
    Algebra.IsSeparable (IntermediateField.adjoin K (Set.range (fun ν : B₀ ↦ wL ν.val))) L := by
  classical
  intro L wL
  have hL_gen : IntermediateField.adjoin K (Set.range wL) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hle : L ≤ (IntermediateField.adjoin K (Set.range wL)).map L.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact ⟨wL j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle x.property
    have hxy : y = x := L.val.injective hyx
    exact hxy ▸ hy
  let K₀ : IntermediateField K L := IntermediateField.adjoin K (Set.range (fun ν : B₀ ↦ wL ν.val))
  let K₀Ω : IntermediateField K Ω := IntermediateField.adjoin K (Set.range (fun ν : B₀ ↦ w ν.val))
  have hmap_eq : K₀.map L.val = K₀Ω := by
    rw [IntermediateField.adjoin_map]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨ν, rfl⟩, rfl⟩; exact ⟨ν, rfl⟩
    · rintro ⟨ν, rfl⟩; exact ⟨wL ν.val, ⟨ν, rfl⟩, rfl⟩
  let eK₀ : K₀ ≃ₐ[K] K₀Ω := (K₀.equivMap L.val).trans (IntermediateField.equivOfEq hmap_eq)
  have hwL_sep : ∀ j : Fin M, IsSeparable K₀ (wL j) := by
    intro j
    let P : Polynomial K₀ := (minpoly K₀Ω (w j)).map eK₀.symm.toRingHom
    have hP_sep : P.Separable := Polynomial.Separable.map (hB₀_sep j)
    have hP_eval : Polynomial.aeval (wL j) P = 0 := by
      apply L.val.injective
      rw [map_zero]
      have heval : ∀ Q : Polynomial K₀Ω,
          L.val (Polynomial.aeval (wL j) (Q.map eK₀.symm.toRingHom)) =
            Polynomial.aeval (w j) Q := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add q₁ q₂ hq₁ hq₂ =>
          rw [Polynomial.map_add, map_add, map_add, map_add, hq₁, hq₂]
        | monomial k c =>
          simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, map_mul, map_pow]
          congr 1
          have hc : L.val ((eK₀.symm c : K₀) : L) = (c : Ω) := by
            have h1 := congrArg Subtype.val (eK₀.apply_symm_apply c)
            simpa [eK₀] using h1
          exact hc
      exact (heval (minpoly K₀Ω (w j))).trans (minpoly.aeval K₀Ω (w j))
    exact hP_sep.of_dvd (minpoly.dvd K₀ (wL j) hP_eval)
  have htop_K₀ : IntermediateField.adjoin K₀ (Set.range wL) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hle : IntermediateField.adjoin K (Set.range wL) ≤
        (IntermediateField.adjoin K₀ (Set.range wL)).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact IntermediateField.subset_adjoin K₀ _ ⟨j, rfl⟩
    rw [hL_gen] at hle
    exact hle trivial
  have hsep_adj : Algebra.IsSeparable K₀ (IntermediateField.adjoin K₀ (Set.range wL)) := by
    rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
    rintro _ ⟨j, rfl⟩
    exact hwL_sep j
  have eTop : IntermediateField.adjoin K₀ (Set.range wL) ≃ₐ[K₀] L :=
    (IntermediateField.equivOfEq htop_K₀).trans IntermediateField.topEquiv
  exact ⟨fun x ↦ by
    have hs : IsSeparable K₀ (eTop.symm x) := Algebra.IsSeparable.isSeparable K₀ (eTop.symm x)
    have hmin : minpoly K₀ (eTop (eTop.symm x)) = minpoly K₀ (eTop.symm x) :=
      minpoly.algEquiv_eq eTop (eTop.symm x)
    rw [AlgEquiv.apply_symm_apply] at hmin
    rwa [IsSeparable, hmin]⟩

/-- The kernel `{x : L | d x = 0}` of a `K`-derivation `d : Derivation K L L` as an intermediate
field of `L / K`. -/
private def derivationKerField {K L : Type*} [Field K] [Field L] [Algebra K L]
    (d : Derivation K L L) : IntermediateField K L where
  carrier := {x : L | d x = 0}
  add_mem' := fun {a b} ha hb ↦ by change d (a + b) = 0; rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero d
  mul_mem' := fun {a b} ha hb ↦ by
    change d (a * b) = 0; rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := d.map_one_eq_zero
  inv_mem' := fun {a} ha ↦ by
    change d a⁻¹ = 0
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have h1 : d (a * a⁻¹) = 0 := by rw [mul_inv_cancel₀ ha0, d.map_one_eq_zero]
      rw [Derivation.leibniz, ha, smul_zero, add_zero, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left ha0
  algebraMap_mem' := fun c ↦ d.map_algebraMap c

/-- Any `K`-derivation of `L = K(wL)` that vanishes on `wL|_{other}` and respects relations `g`
with invertible `σ`-Jacobian must be identically zero. -/
private lemma derivation_eq_zero_of_eval_other_eq_zero
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    {M h : ℕ} (wL : Fin M → L) (hL_gen : IntermediateField.adjoin K (Set.range wL) = ⊤)
    (σ : Fin h ↪ Fin M) (g : Fin h → MvPolynomial (Fin M) K)
    (hg : ∀ i : Fin h, aeval wL (g i) = 0)
    (hdet : (Matrix.of fun i j : Fin h ↦ aeval wL (pderiv (σ j) (g i))).det ≠ 0)
    (d : Derivation K L L)
    (hd_other : ∀ ν : {ν : Fin M // ν ∉ Set.range σ}, d (wL ν.val) = 0) :
    d = 0 := by
  classical
  let M_L : Matrix (Fin h) (Fin h) L :=
    Matrix.of fun i j ↦ aeval wL (pderiv (σ j) (g i))
  have hML_inv : M_L⁻¹ * M_L = 1 := Matrix.nonsing_inv_mul M_L (IsUnit.mk0 _ hdet)
  have hMv : M_L.mulVec (fun j : Fin h ↦ d (wL (σ j))) = 0 := by
    ext i
    have h0 : d (aeval wL (g i)) = 0 := by rw [hg i, map_zero]
    rw [derivation_aeval_eq_sum_pderiv] at h0
    simp only [Matrix.mulVec, dotProduct, M_L, Matrix.of_apply, Pi.zero_apply]
    rw [← h0]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image σ))]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]
    · intro ν _ hν_not
      have hν_other : ν ∉ Set.range σ := by
        rintro ⟨j, rfl⟩
        exact hν_not (Finset.mem_image_of_mem σ (Finset.mem_univ j))
      rw [hd_other ⟨ν, hν_other⟩, mul_zero]
  have hd_σ : ∀ j : Fin h, d (wL (σ j)) = 0 := by
    have hv0 : (fun j : Fin h ↦ d (wL (σ j))) = 0 := by
      calc
        (fun j : Fin h ↦ d (wL (σ j))) = (1 : Matrix (Fin h) (Fin h) L).mulVec _ :=
          (Matrix.one_mulVec _).symm
        _ = (M_L⁻¹ * M_L).mulVec _ := by rw [hML_inv]
        _ = M_L⁻¹.mulVec (M_L.mulVec _) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hMv, Matrix.mulVec_zero]
    intro j
    exact congr_fun hv0 j
  have hd_all : ∀ ν : Fin M, d (wL ν) = 0 := by
    intro ν
    by_cases hν : ν ∈ Set.range σ
    · obtain ⟨j, rfl⟩ := hν
      exact hd_σ j
    · exact hd_other ⟨ν, hν⟩
  have htop_le : (⊤ : IntermediateField K L) ≤ derivationKerField d := by
    rw [← hL_gen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨ν, rfl⟩
    exact hd_all ν
  exact Derivation.ext fun x ↦ htop_le (x := x) trivial

/-- Any `K₀`-derivation of a separable algebraic field extension `L / K₀` is zero. -/
private lemma derivation_eq_zero_of_isSeparable
    {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    [Algebra.IsSeparable K₀ L] (d : Derivation K₀ L L) : d = 0 := by
  ext x
  have hsep_x : IsSeparable K₀ x := Algebra.IsSeparable.isSeparable K₀ x
  have hpow : ∀ k : ℕ, d (x ^ k) = (k : L) * x ^ (k - 1) * d x := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ, Derivation.leibniz, ihm, smul_eq_mul, smul_eq_mul]
      cases m with
      | zero => simp
      | succ m' => push_cast; rw [pow_succ x m']; ring
  have hderiv : ∀ f : Polynomial K₀,
      d (Polynomial.aeval x f) = Polynomial.aeval x (Polynomial.derivative f) * d x := fun f ↦ by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]; ring
    | monomial n c =>
      simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial]
      rw [← Algebra.smul_def, d.map_smul, hpow n, Algebra.smul_def, map_mul, map_natCast]
      ring
  have h0 : d (Polynomial.aeval x (minpoly K₀ x)) = 0 := by rw [minpoly.aeval, map_zero]
  rw [hderiv] at h0
  have hne : Polynomial.aeval x (Polynomial.derivative (minpoly K₀ x)) ≠ 0 := by
    intro hdz
    have hirr := minpoly.irreducible hsep_x.isIntegral
    have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd K₀ x hdz)
      ((Polynomial.separable_iff_derivative_ne_zero hirr).mp hsep_x)
    have hlt := Polynomial.natDegree_derivative_lt (ne_of_gt hirr.natDegree_pos)
    omega
  exact (mul_eq_zero.mp h0).resolve_left hne

/-- Given a separating transcendence basis `B₀` of `K(w)/K` and `g : Fin h → K[W]` vanishing at
`w` with invertible `σ`-Jacobian minor, extracts a separating transcendence basis `S₀ ⊆ Fin M`
of the same cardinality `|B₀|` disjoint from `Set.range σ`. -/
private lemma exists_disjoint_separating_basis_of_basis
    {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    (hsepRel : HasSeparableMinimalRelations K Ω)
    {M h : ℕ} (w : Fin M → Ω) (σ : Fin h ↪ Fin M)
    (g : Fin h → MvPolynomial (Fin M) K)
    (hg : ∀ i : Fin h, aeval w (g i) = 0)
    (hdet : aeval w (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g i))) ≠ 0)
    (B₀ : Finset (Fin M))
    (hB₀_ind : AlgebraicIndependent K (fun ν : B₀ ↦ w ν.val))
    (hB₀_sep : ∀ j : Fin M,
      IsSeparable (IntermediateField.adjoin K (Set.range (fun ν : B₀ ↦ w ν.val))) (w j)) :
    ∃ S₀ : Finset (Fin M),
      S₀.card = B₀.card ∧
      (∀ ν ∈ S₀, ν ∉ Set.range σ) ∧
      AlgebraicIndependent K (fun ν : S₀ ↦ w ν.val) ∧
      ∀ j : Fin M, IsSeparable (IntermediateField.adjoin K
        (Set.range (fun ν : S₀ ↦ w ν.val))) (w j) := by
  classical
  let other := {ν : Fin M // ν ∉ Set.range σ}
  let L : IntermediateField K Ω := IntermediateField.adjoin K (Set.range w)
  let wL : Fin M → L := fun j ↦ ⟨w j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩
  have hL_gen : IntermediateField.adjoin K (Set.range wL) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hle : L ≤ (IntermediateField.adjoin K (Set.range wL)).map L.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact ⟨wL j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle x.property
    have hxy : y = x := L.val.injective hyx
    exact hxy ▸ hy
  have hB₀_indL : AlgebraicIndependent K (fun ν : B₀ ↦ wL ν.val) := by
    rw [algebraicIndependent_iff] at hB₀_ind ⊢
    intro p hp
    apply hB₀_ind p
    have h1 := congrArg L.val hp
    have hcomp : L.val.comp (aeval (fun ν : B₀ ↦ wL ν.val)) = aeval (fun ν : B₀ ↦ w ν.val) := by
      apply MvPolynomial.algHom_ext
      intro ν; simp [wL]
    simpa [← hcomp] using h1
  let K₀L : IntermediateField K L :=
    IntermediateField.adjoin K (Set.range (fun ν : B₀ ↦ wL ν.val))
  have hK₀_sep : Algebra.IsSeparable K₀L L :=
    isSeparable_adjoin_of_isSeparable_coe w B₀ hB₀_sep
  have hK₀_alg : Algebra.IsAlgebraic K₀L L := Algebra.IsIntegral.isAlgebraic
  have hD_exists : ∀ ν₀ : B₀, ∃ D : Derivation K L L,
      ∀ ν : B₀, D (wL ν.val) = if ν = ν₀ then 1 else 0 :=
    fun ν₀ ↦ exists_derivation_of_algebraicIndependent_isSeparable
      (fun ν : B₀ ↦ wL ν.val) hB₀_indL hK₀_sep ν₀
  choose D hD using hD_exists
  have hcomp_w : L.val.comp (aeval wL) = aeval w := by
    apply MvPolynomial.algHom_ext; intro ν; simp [wL]
  have hgL : ∀ i : Fin h, aeval wL (g i) = 0 := fun i ↦ by
    apply L.val.injective
    rw [map_zero]
    exact (congrArg (fun f : MvPolynomial (Fin M) K →ₐ[K] Ω ↦ f (g i)) hcomp_w).trans (hg i)
  have hdetL : (Matrix.of fun i j : Fin h ↦ aeval wL (pderiv (σ j) (g i))).det ≠ 0 := by
    intro h0
    apply hdet
    let evW : MvPolynomial (Fin M) K →+* Ω := (aeval w).toRingHom
    have hcoe : L.val.toRingHom
        (Matrix.of fun i j : Fin h ↦ aeval wL (pderiv (σ j) (g i))).det =
        evW (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g i))) := by
      rw [RingHom.map_det L.val.toRingHom, RingHom.map_det evW]
      congr 1; ext i j
      simp [evW, ← hcomp_w]
    change evW (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g i))) = 0
    rw [← hcoe, h0, map_zero]
  let Φ_ev : Derivation K L L →ₗ[L] (other → L) :=
    { toFun := fun d ν ↦ d (wL ν.val)
      map_add' := fun d₁ d₂ ↦ by ext ν; simp
      map_smul' := fun c d ↦ by ext ν; simp }
  have hΦ_ev_inj : Function.Injective Φ_ev := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    exact derivation_eq_zero_of_eval_other_eq_zero wL hL_gen σ g hgL hdetL d
      (fun ν ↦ congr_fun hd ν)
  have hD_li : LinearIndependent L D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ν₁
    have h0 : (∑ ν₀ : B₀, c ν₀ • D ν₀) (wL ν₁.val) = 0 := by rw [hc]; rfl
    have hsum : (∑ ν₀ : B₀, c ν₀ • D ν₀) (wL ν₁.val) = ∑ ν₀ : B₀, c ν₀ * D ν₀ (wL ν₁.val) := by
      simp [smul_eq_mul]
    rw [hsum] at h0
    have hval : ∑ ν₀ : B₀, c ν₀ * D ν₀ (wL ν₁.val) = c ν₁ := by simp_rw [hD _ ν₁]; simp
    rwa [hval] at h0
  have hΦD_li : LinearIndependent L (fun ν₀ : B₀ ↦ Φ_ev (D ν₀)) :=
    hD_li.map' Φ_ev (LinearMap.ker_eq_bot.mpr hΦ_ev_inj)
  -- Extract a `|B₀| × |B₀|` invertible submatrix of `M_D := (D b (wL ν))_{b : B₀, ν : other}`.
  let M_D : Matrix B₀ other L := Matrix.of fun b ν ↦ D b (wL ν.val)
  have hrank : M_D.rank = Fintype.card B₀ := by
    rw [← Matrix.rank_transpose, ← Matrix.finrank_span_range_col]
    have hcols : Set.range M_D.transpose.col = Set.range (fun b : B₀ ↦ Φ_ev (D b)) := by
      ext v
      simp only [Set.mem_range, Matrix.col]
      rfl
    rw [hcols, finrank_span_eq_card hΦD_li]
  have hspan_cols : Submodule.span L (Set.range (fun ν : other ↦ M_D.col ν)) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [Matrix.finrank_span_range_col, hrank, Module.finrank_pi]
  obtain ⟨s, hs_sub, hs_span_eq, hs_li⟩ :=
    exists_linearIndependent L (Set.range (fun ν : other ↦ M_D.col ν))
  have hs_span : Submodule.span L (Set.range ((↑) : s → B₀ → L)) = ⊤ := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span_eq, hspan_cols]
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  let b_s := Module.Basis.mk hs_li (le_of_eq hs_span.symm)
  have hcard_s : Fintype.card s = Fintype.card B₀ := by
    have := Module.finrank_eq_card_basis b_s
    simpa [Module.finrank_pi] using this.symm
  let e_s : B₀ ≃ s := (Fintype.equivOfCardEq hcard_s).symm
  have hmem_col : ∀ b : B₀, ∃ ν : other, M_D.col ν = (e_s b).val := fun b ↦ hs_sub (e_s b).property
  choose ψ hψ using hmem_col
  have hψ_inj : Function.Injective ψ := fun b₁ b₂ h ↦ by
    apply e_s.injective; apply Subtype.ext; rw [← hψ b₁, ← hψ b₂, h]
  let P : Matrix B₀ B₀ L := Matrix.of fun b₁ b₂ ↦ D b₁ (wL (ψ b₂).val)
  have hP_li : LinearIndependent L P.col := by
    have heq : P.col = (fun b : B₀ ↦ (e_s b).val) := by
      ext b₁ b₂; simpa [P, M_D, Matrix.col] using congr_fun (hψ b₁) b₂
    rw [heq]; exact hs_li.comp e_s e_s.injective
  have hP_unit : IsUnit P.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit]
    exact hP_li
  have hP_inv_mul : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_unit
  have hP_mul_inv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_unit
  let S₀ : Finset (Fin M) := Finset.univ.image (fun b : B₀ ↦ (ψ b).val)
  have hψ_val_inj : Function.Injective (fun b : B₀ ↦ (ψ b).val) :=
    Subtype.val_injective.comp hψ_inj
  have hS₀_card : S₀.card = B₀.card := by
    rw [Finset.card_image_of_injective _ hψ_val_inj, Finset.card_univ, Fintype.card_coe]
  have hS₀_disj : ∀ ν ∈ S₀, ν ∉ Set.range σ := by
    intro ν hν
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hν
    exact (ψ b).property
  let eS : B₀ ≃ S₀ :=
    Equiv.ofBijective (fun b ↦ ⟨(ψ b).val, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩)
      ⟨fun b₁ b₂ h ↦ hψ_inj (Subtype.ext (congrArg (Subtype.val : S₀ → Fin M) h)),
       fun ⟨ν, hν⟩ ↦ by obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hν; exact ⟨b, rfl⟩⟩
  have hdual_deriv : ∀ ν₁ : S₀, ∃ d : Derivation K L L,
      ∀ ν : S₀, d (wL ν.val) = if ν = ν₁ then 1 else 0 := by
    intro ν₁
    refine ⟨∑ b : B₀, P⁻¹ (eS.symm ν₁) b • D b, fun ν ↦ ?_⟩
    have hsum : (∑ b : B₀, P⁻¹ (eS.symm ν₁) b • D b) (wL ν.val) =
        ∑ b : B₀, P⁻¹ (eS.symm ν₁) b * D b (wL ν.val) := by simp [smul_eq_mul]
    rw [hsum]
    have hν_eq : ν.val = (ψ (eS.symm ν)).val := congrArg Subtype.val (eS.apply_symm_apply ν).symm
    have hprod : ∑ b : B₀, P⁻¹ (eS.symm ν₁) b * D b (wL ν.val) =
        (P⁻¹ * P) (eS.symm ν₁) (eS.symm ν) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [P, hν_eq]
    rw [hprod, hP_inv_mul, Matrix.one_apply]
    by_cases h : ν = ν₁
    · subst h; simp
    · have hne : eS.symm ν₁ ≠ eS.symm ν := fun he ↦ h (eS.symm.injective he.symm)
      simp [h, hne]
  have hsepRel_L : HasSeparableMinimalRelations K L := by
    intro S _ a F hF0 hFa hFmin
    have hcomp : L.val.comp (aeval a) = aeval (fun i ↦ (a i : Ω)) := by
      apply MvPolynomial.algHom_ext; intro i; simp
    have hFaΩ : aeval (fun i ↦ (a i : Ω)) F = 0 := by
      have := congrArg L.val hFa
      rw [map_zero] at this
      exact (congrArg (fun f : MvPolynomial S K →ₐ[K] Ω ↦ f F) hcomp).symm.trans this
    refine hsepRel (fun i ↦ (a i : Ω)) F hF0 hFaΩ fun F' hF'0 hF'a ↦ hFmin F' hF'0 ?_
    apply L.val.injective
    rw [map_zero]
    exact (congrArg (fun f : MvPolynomial S K →ₐ[K] Ω ↦ f F') hcomp).trans hF'a
  have hind_S₀L : AlgebraicIndependent K (fun ν : S₀ ↦ wL ν.val) :=
    algebraicIndependent_of_dual_derivations hsepRel_L (fun ν : S₀ ↦ wL ν.val) hdual_deriv
  have hind_S₀ : AlgebraicIndependent K (fun ν : S₀ ↦ w ν.val) := by
    rw [algebraicIndependent_iff] at hind_S₀L ⊢
    intro p hp
    apply hind_S₀L p
    apply L.val.injective
    rw [map_zero]
    have hcomp : L.val.comp (aeval (fun ν : S₀ ↦ wL ν.val)) = aeval (fun ν : S₀ ↦ w ν.val) := by
      apply MvPolynomial.algHom_ext; intro ν; simp [wL]
    exact (congrArg (fun f : MvPolynomial S₀ K →ₐ[K] Ω ↦ f p) hcomp).trans hp
  refine ⟨S₀, hS₀_card, hS₀_disj, hind_S₀, ?_⟩
  let K_S₀L : IntermediateField K L :=
    IntermediateField.adjoin K (Set.range (fun ν : S₀ ↦ wL ν.val))
  have hL_alg_S₀ : Algebra.IsAlgebraic K_S₀L L :=
    isAlgebraic_of_algebraicIndependent_card_eq
      (fun ν : B₀ ↦ wL ν.val) (fun ν : S₀ ↦ wL ν.val)
      hB₀_indL hK₀_alg hind_S₀L (by simp [hS₀_card])
  have hL_fin_S₀ : Module.Finite K_S₀L L := by
    have htop : IntermediateField.adjoin K_S₀L (Set.range wL) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hle : IntermediateField.adjoin K (Set.range wL) ≤
          (IntermediateField.adjoin K_S₀L (Set.range wL)).restrictScalars K := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨j, rfl⟩
        exact IntermediateField.subset_adjoin K_S₀L _ ⟨j, rfl⟩
      rw [hL_gen] at hle
      exact hle trivial
    have _ : Finite (Set.range wL) := Set.finite_range wL
    have hfin_adj : FiniteDimensional K_S₀L (IntermediateField.adjoin K_S₀L (Set.range wL)) :=
      IntermediateField.finiteDimensional_adjoin
        (fun x _ ↦ (hL_alg_S₀.isAlgebraic x).isIntegral)
    exact Module.Finite.equiv
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv
  have hL_sep_S₀ : Algebra.IsSeparable K_S₀L L := by
    refine isSeparable_of_forall_derivation_eq_zero fun d ↦ ?_
    let dK : Derivation K L L :=
      { toFun := d
        map_add' := d.map_add'
        map_smul' := fun c x ↦ by
          have hc : c • x = (algebraMap K K_S₀L c) • x := by
            rw [Algebra.smul_def, Algebra.smul_def]; rfl
          rw [hc, d.map_smul, Algebra.smul_def, Algebra.smul_def]; rfl
        map_one_eq_zero' := d.map_one_eq_zero'
        leibniz' := d.leibniz' }
    let d' : Derivation K L L := dK - ∑ b : B₀, dK (wL b.val) • D b
    have hd'_B₀ : ∀ b : B₀, d' (wL b.val) = 0 := fun b ↦ by
      have h1 : d' (wL b.val) = dK (wL b.val) - ∑ b' : B₀, dK (wL b'.val) * D b' (wL b.val) := by
        simp [d', smul_eq_mul]
      rw [h1]
      simp_rw [hD _ b]
      simp
    have hd'_K₀ : ∀ x : K₀L, d' x.val = 0 := by
      have hle : K₀L ≤ derivationKerField d' := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨b, rfl⟩; exact hd'_B₀ b
      exact fun x ↦ hle x.property
    have hd'_zero : d' = 0 := by
      let d'_K₀ : Derivation K₀L L L :=
        { toFun := d'
          map_add' := d'.map_add'
          map_smul' := fun c x ↦ by
            change d' (c.val * x) = c.val * d' x
            rw [Derivation.leibniz, hd'_K₀ c, smul_zero, add_zero, smul_eq_mul]
          map_one_eq_zero' := d'.map_one_eq_zero'
          leibniz' := d'.leibniz' }
      have h0 : d'_K₀ = 0 := derivation_eq_zero_of_isSeparable d'_K₀
      exact Derivation.ext fun x ↦ congrArg (fun f : Derivation K₀L L L ↦ f x) h0
    have hdK_eq : dK = ∑ b : B₀, dK (wL b.val) • D b := sub_eq_zero.mp hd'_zero
    have hdK_B₀ : ∀ b : B₀, dK (wL b.val) = 0 := by
      have hrow0 : ∀ b' : B₀, ∑ b : B₀, dK (wL b.val) * P b b' = 0 := fun b' ↦ by
        have h0 : dK (wL (ψ b').val) = 0 := by
          change d (algebraMap K_S₀L L
            ⟨wL (ψ b').val, IntermediateField.subset_adjoin K _ ⟨eS b', rfl⟩⟩) = 0
          exact d.map_algebraMap _
        rw [hdK_eq] at h0
        simpa [P, smul_eq_mul] using h0
      intro b₀
      have hsum : ∑ b' : B₀, (∑ b : B₀, dK (wL b.val) * P b b') * P⁻¹ b' b₀ = 0 :=
        Finset.sum_eq_zero fun b' _ ↦ by rw [hrow0 b', zero_mul]
      have hswap : ∑ b' : B₀, (∑ b : B₀, dK (wL b.val) * P b b') * P⁻¹ b' b₀ =
          ∑ b : B₀, dK (wL b.val) * (P * P⁻¹) b b₀ := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.mul_sum, Matrix.mul_apply]
      rw [hswap, hP_mul_inv] at hsum
      simpa [Matrix.one_apply] using hsum
    exact Derivation.ext fun x ↦ by
      change dK x = 0
      rw [hdK_eq]
      simp [hdK_B₀]
  intro j
  exact isSeparable_coe_of_isSeparable_adjoin L (fun ν : S₀ ↦ wL ν.val) hL_sep_S₀ (wL j)

public section

/-- Given `g : Fin h → K[W]` vanishing at `w : Fin M → Ω` with nonzero `h × h` Jacobian minor on
`σ : Fin h ↪ Fin M` over a field extension `K → Ω` with separable minimal relations, there exists a
separating transcendence basis `S₀ ⊆ Fin M` of `K(w)/K` disjoint from `Set.range σ`. -/
theorem exists_disjoint_separating_basis_of_jacobian_det_ne_zero
    {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    (hsepRel : HasSeparableMinimalRelations K Ω)
    {M h : ℕ} (w : Fin M → Ω) (σ : Fin h ↪ Fin M)
    (g : Fin h → MvPolynomial (Fin M) K)
    (hg : ∀ i : Fin h, aeval w (g i) = 0)
    (hdet : aeval w (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g i))) ≠ 0) :
    ∃ S₀ : Finset (Fin M),
      (∀ ν ∈ S₀, ν ∉ Set.range σ) ∧
      AlgebraicIndependent K (fun ν : S₀ ↦ w ν.val) ∧
      ∀ j : Fin M, IsSeparable (IntermediateField.adjoin K
        (Set.range (fun ν : S₀ ↦ w ν.val))) (w j) := by
  classical
  obtain ⟨r, τ, _, _, _, _, _, hind, hsep⟩ :=
    exists_separating_jacobian_system hsepRel w Finset.univ
  let B₀ : Finset (Fin M) := Finset.univ.filter (fun ν ↦ ν ∉ Set.range τ)
  let eB : B₀ ≃ {ν : Fin M // ν ∈ (Finset.univ : Finset (Fin M)) ∧ ν ∉ Set.range τ} :=
    { toFun := fun ν ↦ ⟨ν.val, Finset.mem_univ _, (Finset.mem_filter.mp ν.property).2⟩
      invFun := fun ν ↦ ⟨ν.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ν.property.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hB₀_ind : AlgebraicIndependent K (fun ν : B₀ ↦ w ν.val) := hind.comp eB eB.injective
  have hrange : Set.range (fun ν : B₀ ↦ w ν.val) =
      Set.range (fun ν : {ν : Fin M // ν ∈ (Finset.univ : Finset (Fin M)) ∧ ν ∉ Set.range τ} ↦
        w ν.val) := by
    ext x; constructor
    · rintro ⟨ν, rfl⟩; exact ⟨eB ν, rfl⟩
    · rintro ⟨ν, rfl⟩; exact ⟨eB.symm ν, rfl⟩
  have hB₀_sep : ∀ j : Fin M,
      IsSeparable (IntermediateField.adjoin K (Set.range (fun ν : B₀ ↦ w ν.val))) (w j) := by
    intro j; rw [hrange]; exact hsep j (Finset.mem_univ j)
  obtain ⟨S₀, _, hdisj, hS₀_ind, hS₀_sep⟩ :=
    exists_disjoint_separating_basis_of_basis hsepRel w σ g hg hdet B₀ hB₀_ind hB₀_sep
  exact ⟨S₀, hdisj, hS₀_ind, hS₀_sep⟩

/-- Characteristic-free Jacobian converse: if `K → Ω` has separable minimal relations,
`g : Fin h → K[W_0, ..., W_{M-1}]` vanishes at `w : Fin M → Ω` with nonzero `h × h` Jacobian
minor on `σ : Fin h ↪ Fin M`, and `K(w)` has a separating transcendence basis `B₀ ⊆ Fin M` over
`K` with `|B₀| + h = M`, then `w|_{other}` (where `other = (range σ)ᶜ`) is algebraically
independent over `K` and every `w j` is separable algebraic over `K(w|_{other})`. -/
theorem algebraicIndependent_and_separable_of_jacobian_det_ne_zero_of_separable
    {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    (hsepRel : HasSeparableMinimalRelations K Ω)
    {M h : ℕ} (w : Fin M → Ω) (σ : Fin h ↪ Fin M)
    (g : Fin h → MvPolynomial (Fin M) K)
    (hg : ∀ i : Fin h, aeval w (g i) = 0)
    (hdet : aeval w (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g i))) ≠ 0)
    (B₀ : Finset (Fin M)) (hB₀_card : B₀.card + h = M)
    (hB₀_ind : AlgebraicIndependent K (fun ν : B₀ ↦ w ν.val))
    (hB₀_sep : ∀ j : Fin M,
      IsSeparable (IntermediateField.adjoin K (Set.range (fun ν : B₀ ↦ w ν.val))) (w j)) :
    AlgebraicIndependent K (fun ν : {ν : Fin M // ν ∉ Set.range σ} ↦ w ν.val) ∧
      ∀ j : Fin M, IsSeparable (IntermediateField.adjoin K
        (Set.range (fun ν : {ν : Fin M // ν ∉ Set.range σ} ↦ w ν.val))) (w j) := by
  classical
  obtain ⟨S₀, hS₀_card, hS₀_disj, hS₀_ind, hS₀_sep⟩ :=
    exists_disjoint_separating_basis_of_basis hsepRel w σ g hg hdet B₀ hB₀_ind hB₀_sep
  let other := {ν : Fin M // ν ∉ Set.range σ}
  let otherF : Finset (Fin M) := Finset.univ.filter (fun ν ↦ ν ∉ Set.range σ)
  have hS₀_sub : S₀ ⊆ otherF := fun ν hν ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀_disj ν hν⟩
  have hother_card : otherF.card = B₀.card := by
    have h1 : Fintype.card {ν : Fin M // ν ∈ Set.range σ} = h := by
      have hbij : Function.Bijective
          (fun j : Fin h ↦ (⟨σ j, ⟨j, rfl⟩⟩ : {ν : Fin M // ν ∈ Set.range σ})) :=
        ⟨fun a b hab ↦ σ.injective (congrArg Subtype.val hab), fun ⟨_, j, rfl⟩ ↦ ⟨j, rfl⟩⟩
      simpa using (Fintype.card_of_bijective hbij).symm
    have h2 : Fintype.card other = M - Fintype.card {ν : Fin M // ν ∈ Set.range σ} := by
      simpa [other] using Fintype.card_subtype_compl (fun ν : Fin M ↦ ν ∈ Set.range σ)
    have h3 : otherF.card = Fintype.card other := by
      simpa [otherF, other] using (Fintype.card_subtype (fun ν : Fin M ↦ ν ∉ Set.range σ)).symm
    omega
  have hS₀_eq : S₀ = otherF := Finset.eq_of_subset_of_card_le hS₀_sub (by omega)
  let e : other ≃ S₀ :=
    { toFun := fun ν ↦ ⟨ν.val, hS₀_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ν.property⟩⟩
      invFun := fun ν ↦ ⟨ν.val, hS₀_disj ν.val ν.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hrange : Set.range (fun ν : other ↦ w ν.val) = Set.range (fun ν : S₀ ↦ w ν.val) := by
    ext x; constructor
    · rintro ⟨ν, rfl⟩; exact ⟨e ν, rfl⟩
    · rintro ⟨ν, rfl⟩; exact ⟨e.symm ν, rfl⟩
  refine ⟨hS₀_ind.comp e e.injective, fun j ↦ ?_⟩
  rw [hrange]; exact hS₀_sep j

/-- Characteristic-zero converse: if `g : Fin h → K[W_0, ..., W_{M-1}]` vanishes at `w : Fin M → Ω`
with nonzero `h × h` Jacobian minor on `σ : Fin h ↪ Fin M`, and `K(w)` has a transcendence basis
`B₀ ⊆ Fin M` over `K` with `|B₀| + h = M`, then `w|_{other}` (where `other = (range σ)ᶜ`) is
algebraically independent over `K` and every `w j` is separable algebraic over `K(w|_{other})`. -/
theorem algebraicIndependent_and_separable_of_jacobian_det_ne_zero
    {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [CharZero K]
    {M h : ℕ} (w : Fin M → Ω) (σ : Fin h ↪ Fin M)
    (g : Fin h → MvPolynomial (Fin M) K)
    (hg : ∀ i : Fin h, aeval w (g i) = 0)
    (hdet : aeval w (Matrix.det (Matrix.of fun i j : Fin h ↦ pderiv (σ j) (g i))) ≠ 0)
    (B₀ : Finset (Fin M)) (hB₀_card : B₀.card + h = M)
    (hB₀_ind : AlgebraicIndependent K (fun ν : B₀ ↦ w ν.val))
    (hB₀_alg : ∀ j : Fin M,
      IsAlgebraic (IntermediateField.adjoin K (Set.range (fun ν : B₀ ↦ w ν.val))) (w j)) :
    AlgebraicIndependent K (fun ν : {ν : Fin M // ν ∉ Set.range σ} ↦ w ν.val) ∧
      ∀ j : Fin M, IsSeparable (IntermediateField.adjoin K
        (Set.range (fun ν : {ν : Fin M // ν ∉ Set.range σ} ↦ w ν.val))) (w j) := by
  let K₀ : IntermediateField K Ω := IntermediateField.adjoin K (Set.range (fun ν : B₀ ↦ w ν.val))
  have _ : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap K K₀).injective
  have hB₀_sep : ∀ j : Fin M, IsSeparable K₀ (w j) := fun j ↦
    PerfectField.separable_of_irreducible (minpoly.irreducible (hB₀_alg j).isIntegral)
  exact algebraicIndependent_and_separable_of_jacobian_det_ne_zero_of_separable
    (hasSeparableMinimalRelations_of_charZero K Ω) w σ g hg hdet B₀ hB₀_card hB₀_ind hB₀_sep

end

end TauCeti.AlgebraicGeometry
