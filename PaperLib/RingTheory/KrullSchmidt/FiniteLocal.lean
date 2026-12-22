module

public import PaperLib.RingTheory.SimpleModule.ExactAlgebra
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.FullSubcategory

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Elementary
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Opposite
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness
import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Finite Monoid Idempotents, Finite Local Rings, Galois-Ring Lifts, and Bass–Krull–Schmidt

Finite-quotient and nilpotent-kernel criteria for idempotents, locality of rings, Galois-ring lifts
of finite fields, and the categorical Bass / Krull–Schmidt theorem for objects whose endomorphism
rings admit a nil-kernel homomorphism to a finite ring.

## Main declarations

- `exists_pow_isIdempotentElem`, `exists_pow_isIdempotentElem_of_nil_ker`
- `isLocalRing_of_forall_not_isUnit_isNilpotent`,
  `isLocalRing_of_idempotent_eq_zero_or_one_of_nil_ker_finite`, `IsLocalRing.isIndecomposableRing`
- `isLocalRing_of_finite_of_isIndecomposableRing`, `isLocalRing_iff_isIndecomposableRing_of_finite`,
  `isNilpotent_of_mem_maximalIdeal_of_finite`, `exists_maximalIdeal_pow_eq_bot_of_finite`,
  `exists_prime_charP_residueField_of_finite`,
  `exists_prime_charP_residueField_of_finite_of_isIndecomposableRing`, `exists_galoisRing_lift`
- `CategoryTheory.isLocalRing_end_of_indecomposable_of_nil_ker_finite`,
  `CategoryTheory.exists_iso_biproduct_indecomposable_of_nil_ker_finite`,
  `CategoryTheory.bass_krullSchmidt_refinement`,
  `CategoryTheory.exists_iso_of_indecomposable_of_iso_biprod_biproduct`,
  `CategoryTheory.bass_krullSchmidt_uniqueness`, `CategoryTheory.isKrullSchmidt_of_nil_ker_finite`,
  `CategoryTheory.isKrullSchmidt_fullSubcategory_of_nil_ker_finite`
- `isIndecomposableRing_zmod_four`, `isLocalRing_zmod_four`, `exists_galoisRing_lift_zmod_two`,
  `not_isIndecomposableRing_zmod_six`, `not_isLocalRing_zmod_six`
-/

public section

universe u v w

section FiniteIdempotents

private lemma exists_pow_isIdempotentElem_of_exists_lt_pow_eq {M : Type*} [Monoid M] {a : M}
    (h : ∃ i j : ℕ, i < j ∧ a ^ i = a ^ j) : ∃ n : ℕ, 0 < n ∧ IsIdempotentElem (a ^ n) := by
  obtain ⟨i, j, hij, hpow⟩ := h
  set d := j - i
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  have hstep : ∀ m, i ≤ m → a ^ (m + d) = a ^ m := fun m hm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_right_comm, pow_add, Nat.add_sub_of_le hij.le, ← hpow, ← pow_add]
  have hmult : ∀ r m, i ≤ m → a ^ (m + r * d) = a ^ m := fun r ↦ by
    induction r with
    | zero => intro m _; simp
    | succ r ih => intro m hm; rw [Nat.succ_mul, ← add_assoc,
        hstep _ (le_trans hm (Nat.le_add_right m _)), ih m hm]
  refine ⟨(i + 1) * d, Nat.mul_pos (Nat.succ_pos i) hd, ?_⟩
  rw [IsIdempotentElem, ← pow_add]
  exact hmult (i + 1) ((i + 1) * d) (le_trans (Nat.le_succ i) (Nat.le_mul_of_pos_right _ hd))

/-- In any finite monoid `M`, every element `a : M` has a positive idempotent power `a ^ n`. -/
theorem exists_pow_isIdempotentElem {M : Type*} [Monoid M] [Finite M] (a : M) :
    ∃ n : ℕ, 0 < n ∧ IsIdempotentElem (a ^ n) := by
  obtain ⟨i, j, hne, hpow⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ a ^ k)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact exists_pow_isIdempotentElem_of_exists_lt_pow_eq ⟨i, j, hlt, hpow⟩
  · exact exists_pow_isIdempotentElem_of_exists_lt_pow_eq ⟨j, i, hgt, hpow.symm⟩

/-- If `φ : R →+* S` is a ring homomorphism into a finite ring `S` whose kernel consists of
nilpotent elements, then every element `a : R` has a positive idempotent power `a ^ n`. -/
theorem exists_pow_isIdempotentElem_of_nil_ker {R S : Type*} [Ring R] [Ring S] [Finite S]
    (φ : R →+* S) (hker : ∀ x : R, φ x = 0 → IsNilpotent x) (a : R) :
    ∃ n : ℕ, 0 < n ∧ IsIdempotentElem (a ^ n) := by
  have ⟨c, hc_pos, hc_zero⟩ : ∃ c : ℕ, 0 < c ∧ (c : S) = 0 := by
    obtain ⟨i, j, hne, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (k : S))
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨j - i, Nat.sub_pos_of_lt h, by rw [Nat.cast_sub h.le, ← hEq, sub_self]⟩
    · exact ⟨i - j, Nat.sub_pos_of_lt h, by rw [Nat.cast_sub h.le, hEq, sub_self]⟩
  obtain ⟨k, hk⟩ := hker (c : R) (by simpa using hc_zero)
  set M := c ^ k
  have hM_pos : 0 < M := pow_pos hc_pos k
  have hM_zero : (M : R) = 0 := by rw [Nat.cast_pow, hk]
  obtain ⟨m, hm_pos, hm_idem⟩ := exists_pow_isIdempotentElem (φ a)
  set g := a ^ m
  obtain ⟨N, hN⟩ := hker (g ^ 2 - g)
    (by rw [map_sub, map_pow, map_pow, pow_two, hm_idem.eq, sub_self])
  by_cases hN0 : N = 0
  · subst hN0
    have ha0 : a = 0 := by rw [← mul_one a, show (1 : R) = 0 by simpa using hN, mul_zero]
    exact ⟨1, Nat.one_pos, by simp [IsIdempotentElem, ha0]⟩
  let q : Polynomial ℤ := (Polynomial.X ^ 2 - Polynomial.X) ^ N
  have hq_monic : q.Monic := (Polynomial.monic_X_pow_sub (by simp)).pow N
  have hq_deg : q.natDegree = 2 * N := by
    rw [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_pow_sub (by simp)),
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow,
      mul_comm]
  have hq_ne_one : q ≠ 1 := fun hq1 ↦ by
    have : q.natDegree = 0 := by rw [hq1, Polynomial.natDegree_one]
    omega
  let ev : Polynomial ℤ →+* R :=
    Polynomial.eval₂RingHom' (Int.castRingHom R) g fun _ ↦ Commute.intCast_left
  have hevX : ev Polynomial.X = g := Polynomial.eval₂_X _ _
  have hevC : ∀ z : ℤ, ev (Polynomial.C z) = (z : R) := fun _ ↦ Polynomial.eval₂_C _ _
  have hq_eval : ev q = 0 := by
    rw [show q = (Polynomial.X ^ 2 - Polynomial.X) ^ N from rfl, map_pow, map_sub, map_pow, hevX,
      hN]
  have hmem : ∀ t : ℕ, ∃ v : Fin (2 * N) → Fin M,
      (∑ i : Fin (2 * N), ((v i : ℕ) : R) * g ^ i.val) = g ^ t := fun t ↦ by
    let r : Polynomial ℤ := (Polynomial.X ^ t) %ₘ q
    have hr_deg : r.natDegree < 2 * N :=
      hq_deg ▸ Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ t) hq_monic hq_ne_one
    have heval : ev r = g ^ t := by
      have h := congrArg ev (Polynomial.modByMonic_add_div (Polynomial.X ^ t) q)
      rwa [map_add, map_mul, hq_eval, zero_mul, add_zero, map_pow, hevX] at h
    have hM_int : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hM_pos
    refine ⟨fun i ↦ ⟨(r.coeff i.val % (M : ℤ)).toNat, by
      have := Int.emod_lt_of_pos (r.coeff i.val) hM_int
      have := Int.emod_nonneg (r.coeff i.val) hM_int.ne'; omega⟩, ?_⟩
    rw [← heval]; conv_rhs => rw [Polynomial.as_sum_range' r (2 * N) hr_deg]
    rw [map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hevC, hevX]
    congr 1
    have hR := congrArg (Int.castRingHom R) (Int.mul_ediv_add_emod (r.coeff i.val) (M : ℤ)).symm
    simp only [map_add, map_mul, Int.coe_castRingHom, Int.cast_natCast, hM_zero, zero_mul,
      zero_add] at hR
    rw [hR, ← Int.toNat_of_nonneg (Int.emod_nonneg (r.coeff i.val) hM_int.ne'), Int.cast_natCast]
  choose v hv using hmem
  obtain ⟨i, j, hne, hEq⟩ := Finite.exists_ne_map_eq_of_infinite v
  have hpow_eq : g ^ i = g ^ j := by rw [← hv i, ← hv j, hEq]
  have ⟨r, hr_pos, hr_idem⟩ : ∃ r : ℕ, 0 < r ∧ IsIdempotentElem (g ^ r) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact exists_pow_isIdempotentElem_of_exists_lt_pow_eq ⟨i, j, h, hpow_eq⟩
    · exact exists_pow_isIdempotentElem_of_exists_lt_pow_eq ⟨j, i, h, hpow_eq.symm⟩
  exact ⟨m * r, Nat.mul_pos hm_pos hr_pos, by simpa [g, pow_mul] using hr_idem⟩

end FiniteIdempotents

section LocalRingCriteria

/-- A nontrivial (possibly noncommutative) ring in which every non-unit is nilpotent is local. -/
theorem isLocalRing_of_forall_not_isUnit_isNilpotent {R : Type*} [Ring R] [Nontrivial R]
    (h : ∀ x : R, ¬ IsUnit x → IsNilpotent x) : IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ by
    by_cases ha : IsUnit a
    · exact Or.inl ha
    · exact Or.inr (h a ha).isUnit_one_sub

private lemma isUnit_of_pow_eq_one {R : Type*} [Monoid R] {x : R} {n : ℕ} (hn : 0 < n)
    (hx : x ^ n = 1) : IsUnit x :=
  ⟨⟨x, x ^ (n - 1), by rw [← pow_succ', Nat.sub_add_cancel hn, hx],
    by rw [← pow_succ, Nat.sub_add_cancel hn, hx]⟩, rfl⟩

/-- A nontrivial ring whose only idempotents are `0` and `1` and which admits a nil-kernel ring
homomorphism into a finite ring is a local ring. -/
theorem isLocalRing_of_idempotent_eq_zero_or_one_of_nil_ker_finite {R S : Type*} [Ring R]
    [Nontrivial R] [Ring S] [Finite S] (hidem : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (φ : R →+* S) (hker : ∀ x : R, φ x = 0 → IsNilpotent x) : IsLocalRing R := by
  refine isLocalRing_of_forall_not_isUnit_isNilpotent fun x hx ↦ ?_
  obtain ⟨n, hn_pos, hn_idem⟩ := exists_pow_isIdempotentElem_of_nil_ker φ hker x
  rcases hidem (x ^ n) hn_idem with h0 | h1
  · exact ⟨n, h0⟩
  · exact absurd (isUnit_of_pow_eq_one hn_pos h1) hx

/-- Every (possibly noncommutative) local ring is an indecomposable ring. -/
theorem IsLocalRing.isIndecomposableRing {R : Type*} [Ring R] [IsLocalRing R] :
    IsIndecomposableRing R :=
  ⟨inferInstance, fun _ _ he ↦ he.eq_zero_or_eq_one_of_isLocalRing⟩

/-- Every finite indecomposable commutative ring is a local ring. -/
theorem isLocalRing_of_finite_of_isIndecomposableRing {Λ : Type*} [CommRing Λ] [Finite Λ]
    (h : IsIndecomposableRing Λ) : IsLocalRing Λ := by
  obtain ⟨hnt, hidem⟩ := (CommSemiring.isIndecomposableRing_iff Λ).mp h
  have : Nontrivial Λ := hnt
  exact isLocalRing_of_idempotent_eq_zero_or_one_of_nil_ker_finite hidem (RingHom.id Λ)
    fun _ hx ↦ by rw [RingHom.id_apply] at hx; rw [hx]; exact IsNilpotent.zero

/-- A finite commutative ring is local if and only if it is indecomposable. -/
theorem isLocalRing_iff_isIndecomposableRing_of_finite {Λ : Type*} [CommRing Λ] [Finite Λ] :
    IsLocalRing Λ ↔ IsIndecomposableRing Λ :=
  ⟨fun _ ↦ IsLocalRing.isIndecomposableRing, isLocalRing_of_finite_of_isIndecomposableRing⟩

/-- In a finite commutative local ring, every element of the maximal ideal is nilpotent. -/
theorem isNilpotent_of_mem_maximalIdeal_of_finite {Λ : Type*} [CommRing Λ] [Finite Λ]
    [IsLocalRing Λ] {x : Λ} (hx : x ∈ IsLocalRing.maximalIdeal Λ) : IsNilpotent x := by
  obtain ⟨n, hn_pos, hn_idem⟩ := exists_pow_isIdempotentElem x
  rcases hn_idem.eq_zero_or_eq_one_of_isLocalRing with h0 | h1
  · exact ⟨n, h0⟩
  · exact absurd (isUnit_of_pow_eq_one hn_pos h1) ((IsLocalRing.mem_maximalIdeal x).mp hx)

/-- In a finite commutative local ring, the maximal ideal is nilpotent: some power equals `⊥`. -/
theorem exists_maximalIdeal_pow_eq_bot_of_finite {Λ : Type*} [CommRing Λ] [Finite Λ]
    [IsLocalRing Λ] : ∃ N : ℕ, (IsLocalRing.maximalIdeal Λ) ^ N = ⊥ := by
  classical
  have := Fintype.ofFinite Λ
  have hnil : ∀ s : Finset Λ, (∀ x ∈ s, IsNilpotent x) → IsNilpotent (Ideal.span (s : Set Λ)) :=
    fun s ↦ Finset.induction_on s (fun _ ↦ ⟨1, by simp⟩) fun a t _ ih hs ↦ by
      rw [Finset.coe_insert, Set.insert_eq, Ideal.span_union, ← Ideal.add_eq_sup]
      obtain ⟨k, hk⟩ := hs a (Finset.mem_insert_self a t)
      exact (Commute.all _ _).isNilpotent_add
        ⟨k, by rw [Ideal.span_singleton_pow, hk, Ideal.span_singleton_eq_bot.mpr rfl]; rfl⟩
        (ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))
  let s : Finset Λ := Finset.univ.filter fun x ↦ x ∈ IsLocalRing.maximalIdeal Λ
  obtain ⟨N, hN⟩ := hnil s fun x hx ↦
    isNilpotent_of_mem_maximalIdeal_of_finite (by simpa [s] using hx)
  rw [show Ideal.span (s : Set Λ) = IsLocalRing.maximalIdeal Λ by
    rw [show (s : Set Λ) = (IsLocalRing.maximalIdeal Λ : Set Λ) by ext x; simp [s], Ideal.span_eq],
    Submodule.zero_eq_bot] at hN
  exact ⟨N, hN⟩

/-- The residue field of a finite commutative local ring has prime characteristic. -/
theorem exists_prime_charP_residueField_of_finite {Λ : Type*} [CommRing Λ] [Finite Λ]
    [IsLocalRing Λ] : ∃ p : ℕ, p.Prime ∧ CharP (IsLocalRing.ResidueField Λ) p := by
  have : Finite (IsLocalRing.ResidueField Λ) :=
    Finite.of_surjective _ IsLocalRing.residue_surjective
  refine ⟨ringChar (IsLocalRing.ResidueField Λ), ?_, ringChar.charP _⟩
  rcases CharP.char_is_prime_or_zero (IsLocalRing.ResidueField Λ)
      (ringChar (IsLocalRing.ResidueField Λ)) with hp | h0
  · exact hp
  · have : CharP (IsLocalRing.ResidueField Λ) 0 := h0 ▸ ringChar.charP _
    have : CharZero (IsLocalRing.ResidueField Λ) := CharP.charP_to_charZero _
    have : Infinite (IsLocalRing.ResidueField Λ) :=
      Infinite.of_injective (Nat.cast : ℕ → IsLocalRing.ResidueField Λ) Nat.cast_injective
    exact (not_finite (IsLocalRing.ResidueField Λ)).elim

/-- A finite indecomposable commutative ring is local and its residue field has prime
characteristic. -/
theorem exists_prime_charP_residueField_of_finite_of_isIndecomposableRing {Λ : Type*}
    [CommRing Λ] [Finite Λ] (h : IsIndecomposableRing Λ) :
    have := isLocalRing_of_finite_of_isIndecomposableRing h
    ∃ p : ℕ, p.Prime ∧ CharP (IsLocalRing.ResidueField Λ) p := by
  have := isLocalRing_of_finite_of_isIndecomposableRing h
  exact exists_prime_charP_residueField_of_finite

end LocalRingCriteria

section GaloisRingLift

private lemma exists_monic_lift_zmod {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    (f : Polynomial (ZMod p)) (hf : f.Monic) (hd : 0 < f.natDegree) :
    ∃ g : Polynomial (ZMod (p ^ n)), g.Monic ∧ g.natDegree = f.natDegree ∧
      g.map (ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)) = f := by
  have : Fact (1 < p ^ n) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne'⟩
  let ψ := ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)
  set d := f.natDegree
  let tail : Polynomial (ZMod (p ^ n)) :=
    ∑ i ∈ Finset.range d, Polynomial.C ((f.coeff i).val : ZMod (p ^ n)) * Polynomial.X ^ i
  have htail : tail.natDegree < d := by
    have hle : tail.natDegree ≤ d - 1 := Polynomial.natDegree_sum_le_of_forall_le (n := d - 1) _ _
      fun i hi ↦ Nat.le_pred_of_lt (lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _)
        (Finset.mem_range.mp hi))
    omega
  refine ⟨Polynomial.X ^ d + tail,
    (Polynomial.monic_X_pow d).add_of_left
      (Polynomial.degree_lt_degree (by simpa [Polynomial.natDegree_X_pow] using htail)),
    by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by simpa [Polynomial.natDegree_X_pow] using htail), Polynomial.natDegree_X_pow], ?_⟩
  have hsum : tail.map ψ = ∑ i ∈ Finset.range d, Polynomial.monomial i (f.coeff i) := by
    rw [Polynomial.map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_natCast,
        ZMod.natCast_zmod_val, Polynomial.C_mul_X_pow_eq_monomial]
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, hsum]
  conv_rhs => rw [Polynomial.as_sum_range' f (d + 1) (Nat.lt_succ_self d), Finset.sum_range_succ,
    hf.coeff_natDegree, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul, add_comm]

private lemma exists_galoisRing_lift_type {k : Type u} [Field k] [Finite k] {p : ℕ} [Fact p.Prime]
    [CharP k p] (n : ℕ) (hn : 0 < n) :
    ∃ (Λ' : Type) (_ : CommRing Λ') (_ : Finite Λ') (_ : IsLocalRing Λ') (_ : CharP Λ' (p ^ n))
      (π : Λ' →+* k), Function.Surjective π ∧ IsIndecomposableRing Λ' := by
  classical
  have : Fintype k := Fintype.ofFinite k
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  let : Algebra (ZMod p) k := (ZMod.castHom dvd_rfl k).toAlgebra
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := kˣ)
  let α : k := u
  have hα_int : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  let f : Polynomial (ZMod p) := minpoly (ZMod p) α
  have hf_pos : 0 < f.natDegree := minpoly.natDegree_pos hα_int
  let ψ : ZMod (p ^ n) →+* ZMod p := ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)
  obtain ⟨g, hg_monic, hg_deg, hg_map⟩ := exists_monic_lift_zmod hn f (minpoly.monic hα_int) hf_pos
  let Λ' := AdjoinRoot g
  let pb : PowerBasis (ZMod (p ^ n)) Λ' := AdjoinRoot.powerBasis' hg_monic
  have hdim : pb.dim = f.natDegree := by simpa [pb, AdjoinRoot.powerBasis'_dim] using hg_deg
  have hfin : Finite Λ' := Finite.of_equiv (Fin pb.dim → ZMod (p ^ n)) pb.basis.equivFun.symm
  have hinj : Function.Injective (algebraMap (ZMod (p ^ n)) Λ') := fun a b hab ↦ by
    have h0 : (a - b) • pb.basis ⟨0, hdim ▸ hf_pos⟩ = 0 := by
      simp [pb.basis_eq_pow, Algebra.smul_def, hab]
    have hc := congrArg (fun z ↦ pb.basis.repr z ⟨0, hdim ▸ hf_pos⟩) h0
    simp only [map_smul, map_zero, smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, zero_apply] at hc
    exact sub_eq_zero.mp hc
  have hchar : CharP Λ' (p ^ n) := charP_of_injective_ringHom hinj (p ^ n)
  let φ : ZMod (p ^ n) →+* k := (algebraMap (ZMod p) k).comp ψ
  let π : Λ' →+* k := AdjoinRoot.lift φ α (by
    rw [show Polynomial.eval₂ φ α g = Polynomial.aeval α (g.map ψ) by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map], hg_map, minpoly.aeval])
  have hπ_surj : Function.Surjective π := fun y ↦ by
    by_cases hy : y = 0
    · exact ⟨0, by rw [hy, map_zero]⟩
    · obtain ⟨m, hm⟩ := hu (Units.mk0 y hy)
      dsimp only at hm
      let t : ℕ := (m % (orderOf u : ℤ)).toNat
      have hu_t : u ^ t = Units.mk0 y hy := by
        have hpos : (0 : ℤ) < (orderOf u : ℤ) := Nat.cast_pos.mpr (orderOf_pos u)
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m hpos.ne'), ← hm,
          show u ^ m = u ^ ((orderOf u : ℤ) * (m / (orderOf u : ℤ)) + m % (orderOf u : ℤ)) by
            rw [Int.mul_ediv_add_emod],
          zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one u, one_zpow, one_mul]
      exact ⟨(AdjoinRoot.root g) ^ t,
        by rw [map_pow, AdjoinRoot.lift_root]; exact congrArg Units.val hu_t⟩
  have hker_nil : ∀ x : Λ', π x = 0 → IsNilpotent x := fun x hx ↦ by
    have hx_sum : x = ∑ i : Fin pb.dim, pb.basis.repr x i • pb.gen ^ i.val := by
      conv_lhs => rw [← pb.basis.sum_repr x]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [pb.basis_eq_pow]
    have hcz : ∀ i : Fin pb.dim, ψ (pb.basis.repr x i) = 0 := by
      let qx : Polynomial (ZMod p) :=
        ∑ i : Fin pb.dim, Polynomial.monomial i.val (ψ (pb.basis.repr x i))
      have hqx_eval : Polynomial.aeval α qx = 0 := by
        rw [← hx]; conv_rhs => rw [hx_sum]
        simp only [qx, map_sum, Polynomial.aeval_monomial, Algebra.smul_def, map_mul, map_pow]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [AdjoinRoot.powerBasis'_gen hg_monic, AdjoinRoot.lift_root, AdjoinRoot.algebraMap_eq,
          AdjoinRoot.lift_of]; rfl
      have hqx0 : qx = 0 := by
        by_contra hne
        have h1 : f.natDegree ≤ qx.natDegree :=
          Polynomial.natDegree_le_of_dvd (minpoly.dvd (ZMod p) α hqx_eval) hne
        have h2 : qx.natDegree ≤ f.natDegree - 1 :=
          Polynomial.natDegree_sum_le_of_forall_le (n := f.natDegree - 1) Finset.univ _
            fun i _ ↦ Nat.le_pred_of_lt (lt_of_le_of_lt (Polynomial.natDegree_monomial_le _)
              (hdim ▸ i.isLt))
        omega
      intro i
      have hci := congrArg (Polynomial.lcoeff (ZMod p) i.val) hqx0
      rw [map_sum, map_zero, Finset.sum_eq_single i] at hci
      · simpa [Polynomial.lcoeff_apply, Polynomial.coeff_monomial] using hci
      · intro j _ hji
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply, ite_eq_right_iff]
        exact fun h ↦ absurd (Fin.ext h.symm) hji
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have hmul_p : ∀ i : Fin pb.dim,
        ∃ a : ZMod (p ^ n), pb.basis.repr x i = (p : ZMod (p ^ n)) * a := fun i ↦ by
      have h0 : ((pb.basis.repr x i).val : ZMod p) = 0 := by
        have := hcz i; rwa [← ZMod.natCast_zmod_val (pb.basis.repr x i), map_natCast] at this
      obtain ⟨a, ha⟩ := (ZMod.natCast_eq_zero_iff _ p).mp h0
      exact ⟨(a : ZMod (p ^ n)), by rw [← Nat.cast_mul, ← ha, ZMod.natCast_zmod_val]⟩
    choose a ha using hmul_p
    have hfac : x = (p : Λ') * ∑ i : Fin pb.dim, a i • pb.gen ^ i.val := by
      rw [hx_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ha i, mul_smul, Algebra.smul_def, map_natCast]
    exact ⟨n, by rw [hfac, mul_pow, ← Nat.cast_pow, CharP.cast_eq_zero Λ' (p ^ n), zero_mul]⟩
  have : Nontrivial Λ' :=
    ⟨⟨0, 1, fun h01 ↦ zero_ne_one (α := k) (by simpa [map_zero, map_one] using congrArg π h01)⟩⟩
  have : IsLocalRing Λ' := isLocalRing_of_forall_not_isUnit_isNilpotent fun x hx ↦ by
    by_cases hπx : π x = 0
    · exact hker_nil x hπx
    · obtain ⟨z, hz⟩ := hπ_surj (π x)⁻¹
      have h1 : IsNilpotent (1 - x * z) :=
        hker_nil (1 - x * z) (by rw [map_sub, map_one, map_mul, hz, mul_inv_cancel₀ hπx, sub_self])
      have hu : IsUnit (x * z) := by simpa [sub_sub_cancel] using h1.isUnit_one_sub
      exact (hx (isUnit_of_mul_isUnit_left hu)).elim
  exact ⟨Λ', inferInstance, hfin, inferInstance, hchar, π, hπ_surj,
    IsLocalRing.isIndecomposableRing⟩

/-- Every finite field `k` of prime characteristic `p` admits a Galois-ring lift: for every
`n > 0`, there exists a finite commutative local (hence indecomposable) ring `Λ'` in the same
universe as `k` of characteristic `p ^ n` together with a surjective ring homomorphism
`π : Λ' →+* k`. -/
theorem exists_galoisRing_lift {k : Type u} [Field k] [Finite k] {p : ℕ} [Fact p.Prime]
    [CharP k p] (n : ℕ) (hn : 0 < n) :
    ∃ (Λ' : Type u) (_ : CommRing Λ') (_ : Finite Λ') (_ : IsLocalRing Λ') (_ : CharP Λ' (p ^ n))
      (π : Λ' →+* k), Function.Surjective π ∧ IsIndecomposableRing Λ' := by
  obtain ⟨Λ₀, hR, hFin, hLoc, hChar, π₀, hSurj, hInd⟩ := exists_galoisRing_lift_type (k := k) n hn
  let : CommRing Λ₀ := hR; have : Finite Λ₀ := hFin
  have : IsLocalRing Λ₀ := hLoc; have : CharP Λ₀ (p ^ n) := hChar
  let e : ULift.{u} Λ₀ ≃+* Λ₀ := ULift.ringEquiv
  exact ⟨ULift.{u} Λ₀, inferInstance, Finite.of_equiv Λ₀ e.symm.toEquiv,
    IsLocalRing.of_surjective' e.symm.toRingHom e.symm.surjective,
    charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective (p ^ n),
    π₀.comp e.toRingHom, hSurj.comp e.surjective, e.symm.isIndecomposableRing hInd⟩

end GaloisRingLift

namespace CategoryTheory

open Limits

section CategoricalBass

variable {C : Type u} [Category.{v} C] [Preadditive C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- If `X` is an indecomposable object of an idempotent-complete preadditive category with binary
biproducts and `End X` admits a nil-kernel homomorphism to a finite ring, then `End X` is local. -/
theorem isLocalRing_end_of_indecomposable_of_nil_ker_finite [HasBinaryBiproducts C]
    [IsIdempotentComplete C] {X : C} (hX : Indecomposable X) {S : Type*} [Ring S] [Finite S]
    (φ : End X →+* S) (hker : ∀ f : End X, φ f = 0 → IsNilpotent f) : IsLocalRing (End X) := by
  have : Nontrivial (End X) :=
    ⟨⟨1, 0, fun h ↦ hX.1 ((IsZero.iff_id_eq_zero X).mpr (congrArg End.asHom h))⟩⟩
  refine isLocalRing_of_idempotent_eq_zero_or_one_of_nil_ker_finite (fun e he ↦ ?_) φ hker
  rcases TauCeti.idempotent_eq_zero_or_id_of_indecomposable hX (congrArg End.asHom he.eq) with
    h0 | h1
  · exact Or.inl (End.ext h0)
  · exact Or.inr (End.ext h1)

private lemma exists_nil_ker_of_retract {X Y : C} (i : Y ⟶ X) (r : X ⟶ Y) (hir : i ≫ r = 𝟙 Y)
    {S : Type w} [Ring S] [Finite S] (φ : End X →+* S)
    (hker : ∀ f : End X, φ f = 0 → IsNilpotent f) :
    ∃ (S' : Type w) (_ : Ring S') (_ : Finite S') (ψ : End Y →+* S'),
      ∀ g : End Y, ψ g = 0 → IsNilpotent g := by
  let e : End X := End.of (r ≫ i)
  have he : IsIdempotentElem e := End.ext (by simp [e, reassoc_of% hir])
  let eEquiv : End Y ≃+* he.Corner := he.endRingEquivCorner i r hir rfl
  let cMap : he.Corner →+* (he.map φ).Corner := he.cornerMap (he.map φ) φ.toNonUnitalRingHom rfl
  have hFinC : Finite (he.map φ).Corner :=
    Finite.of_injective (fun c : (he.map φ).Corner ↦ c.val) fun _ _ h ↦ Subtype.ext h
  refine ⟨(he.map φ).Corner, inferInstance, hFinC, cMap.comp eEquiv.toRingHom, fun g hg ↦ ?_⟩
  obtain ⟨k, hk⟩ := hker (eEquiv g).val
    ((he.val_cornerMap (he.map φ) φ.toNonUnitalRingHom rfl (eEquiv g)).symm.trans
      (congrArg Subtype.val hg))
  refine ⟨k, eEquiv.injective (Subtype.ext ?_)⟩
  rw [map_pow, map_zero]; change ((eEquiv g) ^ k).val = 0
  rcases k with _ | k
  · simpa [pow_zero] using (show e = 0 by rw [← mul_one e, show (1 : End X) = 0 by simpa using hk,
      mul_zero])
  · have hval : ∀ m : ℕ, ∀ c : he.Corner, (c ^ (m + 1)).val = c.val ^ (m + 1) := fun m c ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_succ]; exact congrArg (· * c.val) ih
    rw [hval k, hk]

private lemma card_leftIdeal_lt_of_ortho_retract {X Y : C} {S : Type*} [Ring S] [Fintype S]
    [DecidableEq S] (φ : End X →+* S) (hker : ∀ f : End X, φ f = 0 → IsNilpotent f)
    {e : End X} {i : Y ⟶ X} {r : X ⟶ Y} (hir : i ≫ r = 𝟙 Y) (hri : r ≫ i = e.asHom)
    {v w : Y ⟶ Y} (hw : w ≫ w = w) (hwv : w ≫ v = 0) (hw0 : w ≠ 0) :
    (Finset.univ.image (fun s : S ↦ s * φ (End.of (r ≫ v ≫ i)))).card <
      (Finset.univ.image (fun s : S ↦ s * φ e)).card := by
  let ev : End X := End.of (r ≫ v ≫ i)
  let ew : End X := End.of (r ≫ w ≫ i)
  have hew : IsIdempotentElem ew := End.ext (by simp [ew, reassoc_of% hir, reassoc_of% hw])
  have hve : ev * e = ev := End.ext (by simp [ev, ← hri, reassoc_of% hir])
  have hew' : e * ew = ew := End.ext (by simp [ew, ← hri, reassoc_of% hir])
  have hvw : ev * ew = 0 := End.ext (by
    change (r ≫ w ≫ i) ≫ (r ≫ v ≫ i) = 0; simp [reassoc_of% hir, reassoc_of% hwv])
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun hEq ↦ ?_⟩)
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨s * φ ev, Finset.mem_univ _, by rw [mul_assoc, ← map_mul, hve]⟩
  · have hmem : φ e ∈ Finset.univ.image (fun s : S ↦ s * φ ev) := by
      rw [hEq]; exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_mul _⟩
    obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hmem
    obtain ⟨k, hk⟩ := hker ew
      (by rw [← hew', map_mul, ← hs, mul_assoc, ← map_mul, hvw, map_zero, mul_zero])
    have hew0 : ew = 0 := by
      rcases k with _ | k
      · rw [← mul_one ew, show (1 : End X) = 0 by simpa using hk, mul_zero]
      · rw [← hew.pow_eq (Nat.succ_ne_zero k), hk]
    have hw' := congrArg (fun f : End X ↦ i ≫ f.asHom ≫ r) hew0
    exact hw0 (by simpa [ew, reassoc_of% hir, hir] using hw')

private lemma exists_iso_biproduct_of_split [HasFiniteBiproducts C] [IsIdempotentComplete C]
    {X : C} {S : Type*} [Ring S] [Fintype S] [DecidableEq S] (φ : End X →+* S)
    (hker : ∀ f : End X, φ f = 0 → IsNilpotent f) :
    ∀ k : ℕ, ∀ {e : End X} {Y : C} (i : Y ⟶ X) (r : X ⟶ Y),
      i ≫ r = 𝟙 Y → r ≫ i = e.asHom → (Finset.univ.image (fun s : S ↦ s * φ e)).card ≤ k →
      ∃ (ι : Type) (_ : Fintype ι) (A : ι → C),
        (∀ j, Indecomposable (A j) ∧ IsLocalRing (End (A j))) ∧ Nonempty (Y ≅ ⨁ A) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro e Y i r hir hri hcard
    by_cases hY0 : IsZero Y
    · exact ⟨PEmpty, inferInstance, PEmpty.elim, fun j ↦ j.elim,
        ⟨hY0.iso (TauCeti.isZero_biproduct_of_isEmpty PEmpty.elim)⟩⟩
    by_cases hYind : Indecomposable Y
    · obtain ⟨S', hRS', hFinS', ψ, hker'⟩ := exists_nil_ker_of_retract i r hir φ hker
      let : Ring S' := hRS'; have : Finite S' := hFinS'
      exact ⟨PUnit, inferInstance, fun _ ↦ Y,
        fun _ ↦ ⟨hYind, isLocalRing_end_of_indecomposable_of_nil_ker_finite hYind ψ hker'⟩,
        ⟨⟨biproduct.lift fun _ ↦ 𝟙 Y, biproduct.π (fun _ : PUnit ↦ Y) PUnit.unit, by simp,
          by ext ⟨⟩; simp⟩⟩⟩
    · rw [TauCeti.indecomposable_iff_idempotent_eq_zero_or_id] at hYind
      push Not at hYind
      obtain ⟨u, hu, hu0, hu1⟩ := hYind hY0
      have hu2 : (𝟙 Y - u) ≫ (𝟙 Y - u) = 𝟙 Y - u := by
        simp [Preadditive.sub_comp, Preadditive.comp_sub, hu]
      obtain ⟨Y₁, i₁, r₁, hir₁, hri₁⟩ := IsIdempotentComplete.idempotents_split Y u hu
      obtain ⟨Y₂, i₂, r₂, hir₂, hri₂⟩ := IsIdempotentComplete.idempotents_split Y (𝟙 Y - u) hu2
      let isoY := TauCeti.isoBiprodOfRetracts i₁ r₁ i₂ r₂ hir₁ hir₂ (by rw [hri₁, hri₂]; abel)
      have hcard₁ := lt_of_lt_of_le (card_leftIdeal_lt_of_ortho_retract φ hker hir hri
        (v := u) hu2 (by simp [Preadditive.sub_comp, hu]) fun h ↦ hu1 (sub_eq_zero.mp h).symm) hcard
      have hcard₂ := lt_of_lt_of_le (card_leftIdeal_lt_of_ortho_retract φ hker hir hri
        (v := 𝟙 Y - u) hu (by simp [Preadditive.comp_sub, hu]) hu0) hcard
      obtain ⟨ι₁, hF₁, A₁, hA₁, ⟨iso₁⟩⟩ := ih _ hcard₁
        (i₁ ≫ i) (r ≫ r₁) (by simp [reassoc_of% hir, hir₁]) (by simp [reassoc_of% hri₁]) le_rfl
      obtain ⟨ι₂, hF₂, A₂, hA₂, ⟨iso₂⟩⟩ := ih _ hcard₂
        (i₂ ≫ i) (r ≫ r₂) (by simp [reassoc_of% hir, hir₂]) (by simp [reassoc_of% hri₂]) le_rfl
      let : Fintype ι₁ := hF₁; let : Fintype ι₂ := hF₂
      exact ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim A₁ A₂, Sum.rec hA₁ hA₂,
        ⟨isoY ≪≫ biprod.mapIso iso₁ iso₂ ≪≫ (TauCeti.biproductSumIso A₁ A₂).symm⟩⟩

/-- **Categorical Bass / Krull–Schmidt existence**: in an idempotent-complete preadditive category
with finite biproducts, any object `X` whose endomorphism ring admits a nil-kernel homomorphism to
a finite ring decomposes as a finite biproduct of indecomposable objects with local endomorphism
rings. -/
theorem exists_iso_biproduct_indecomposable_of_nil_ker_finite [HasFiniteBiproducts C]
    [IsIdempotentComplete C] {X : C} {S : Type*} [Ring S] [Finite S] (φ : End X →+* S)
    (hker : ∀ f : End X, φ f = 0 → IsNilpotent f) :
    ∃ (ι : Type) (_ : Fintype ι) (A : ι → C),
      (∀ i, Indecomposable (A i) ∧ IsLocalRing (End (A i))) ∧ Nonempty (X ≅ ⨁ A) := by
  classical
  have := Fintype.ofFinite S
  exact exists_iso_biproduct_of_split φ hker
    (Finset.univ.image (fun s : S ↦ s * φ 1)).card (𝟙 X) (𝟙 X)
    (Category.id_comp _) (Category.id_comp _) le_rfl

private lemma peel_local_summand [HasBinaryBiproducts C] [IsIdempotentComplete C]
    {P Y Z W : C} (f : Y ⊞ Z ≅ P ⊞ W)
    (hunit : IsUnit (End.of (biprod.inl ≫ f.inv ≫ biprod.fst ≫ biprod.inl ≫ f.hom ≫ biprod.fst))) :
    ∃ Y' : C, Nonempty (Y ≅ P ⊞ Y') ∧ Nonempty (Y' ⊞ Z ≅ W) := by
  let α : P ⟶ Y := biprod.inl ≫ f.inv ≫ biprod.fst
  let β : Y ⟶ P := biprod.inl ≫ f.hom ≫ biprod.fst
  have hαβ : IsIso (α ≫ β) := by
    simpa only [α, β, Category.assoc] using (isUnit_iff_isIso _).mp hunit
  let r₁ : Y ⟶ P := β ≫ inv (α ≫ β)
  have hir₁ : α ≫ r₁ = 𝟙 P := by simp [r₁, ← Category.assoc]
  let p : Y ⟶ Y := r₁ ≫ α
  have hp' : (𝟙 Y - p) ≫ (𝟙 Y - p) = 𝟙 Y - p := by
    have hp : p ≫ p = p := by simp [p, reassoc_of% hir₁]
    simp [Preadditive.sub_comp, Preadditive.comp_sub, hp]
  obtain ⟨Y', i₂, r₂, hir₂, hri₂⟩ := IsIdempotentComplete.idempotents_split Y (𝟙 Y - p) hp'
  let ψ := TauCeti.isoBiprodOfRetracts α r₁ i₂ r₂ hir₁ hir₂
    (by rw [hri₂]; change p + (𝟙 Y - p) = 𝟙 Y; abel)
  let g := (biprod.associator P Y' Z).symm ≪≫ biprod.mapIso ψ.symm (Iso.refl Z) ≪≫ f
  have h_assoc : biprod.inl ≫ (biprod.associator P Y' Z).inv = biprod.inl ≫ biprod.inl := by
    ext <;> simp [biprod.associator]
  have hg11 : biprod.inl ≫ g.hom ≫ biprod.fst = α ≫ β := by
    simp only [g, Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom, Iso.refl_hom, Category.assoc]
    rw [reassoc_of% h_assoc, biprod.inl_map_assoc, TauCeti.isoBiprodOfRetracts_inv,
      biprod.inl_desc_assoc]
  have : IsIso (biprod.inl ≫ g.hom ≫ biprod.fst) := hg11.symm ▸ hαβ
  exact ⟨Y', ⟨ψ⟩, ⟨Biprod.isoElim g⟩⟩

private lemma peel_pred_isos [HasFiniteBiproducts C] {ι : Type w} [Finite ι]
    (A : ι → C) (i₀ : ι) (P' : {i : ι // i ≠ i₀} → Prop) :
    let P : ι → Prop := fun i ↦ i = i₀ ∨ ∃ h : i ≠ i₀, P' ⟨i, h⟩
    Nonempty ((A i₀ ⊞ ⨁ fun j : {j // P' j} ↦ A j.val.val) ≅ ⨁ fun i : {i // P i} ↦ A i.val) ∧
    Nonempty ((⨁ fun j : {j // ¬ P' j} ↦ A j.val.val) ≅ ⨁ fun i : {i // ¬ P i} ↦ A i.val) := by
  classical
  intro P
  let eIn : Option {j : {i : ι // i ≠ i₀} // P' j} ≃ {i : ι // P i} :=
    { toFun := fun
        | none => ⟨i₀, Or.inl rfl⟩
        | some j => ⟨j.val.val, Or.inr ⟨j.val.property, j.property⟩⟩
      invFun := fun i ↦ if h : i.val = i₀ then none
        else some ⟨⟨i.val, h⟩, i.property.elim (fun h' ↦ absurd h' h) fun ⟨_, hp⟩ ↦ hp⟩
      left_inv := fun | none => by simp | some j => by simp [j.val.property]
      right_inv := fun i ↦ by by_cases h : i.val = i₀ <;> ext <;> simp [h] }
  let eOut : {j : {i : ι // i ≠ i₀} // ¬ P' j} ≃ {i : ι // ¬ P i} :=
    { toFun := fun j ↦ ⟨j.val.val, fun hp ↦ hp.elim j.val.property fun ⟨_, hp⟩ ↦ j.property hp⟩
      invFun := fun i ↦
        have hne : i.val ≠ i₀ := fun h ↦ i.property (Or.inl h)
        ⟨⟨i.val, hne⟩, fun hp ↦ i.property (Or.inr ⟨hne, hp⟩)⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  exact ⟨⟨(TauCeti.biproductOptionIso (fun o ↦ A (eIn o).val)).symm ≪≫
      biproduct.whiskerEquiv (g := fun i : {i : ι // P i} ↦ A i.val) eIn (fun _ ↦ Iso.refl _)⟩,
    ⟨biproduct.whiskerEquiv (g := fun i : {i : ι // ¬ P i} ↦ A i.val) eOut (fun _ ↦ Iso.refl _)⟩⟩

private lemma biproduct_refinement_aux [HasFiniteBiproducts C] [IsIdempotentComplete C] :
    ∀ n : ℕ, ∀ {ι : Type w} [Fintype ι] (A : ι → C), Fintype.card ι = n →
      (∀ i, IsLocalRing (End (A i))) → ∀ {Y Z : C}, (Y ⊞ Z ≅ ⨁ A) →
      ∃ P : ι → Prop, Nonempty (Y ≅ ⨁ fun i : {i // P i} ↦ A i.val) ∧
        Nonempty (Z ≅ ⨁ fun i : {i // ¬ P i} ↦ A i.val) := by
  classical
  intro n
  induction n with
  | zero =>
    intro ι _ A hn _ Y Z e
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    have hz : IsZero (Y ⊞ Z) := (TauCeti.isZero_biproduct_of_isEmpty A).of_iso e
    have hY0 : IsZero Y := (IsZero.iff_id_eq_zero Y).mpr
      (by rw [← biprod.inl_fst (X := Y) (Y := Z), hz.eq_of_tgt biprod.inl 0, zero_comp])
    have hZ0 : IsZero Z := (IsZero.iff_id_eq_zero Z).mpr
      (by rw [← biprod.inr_snd (X := Y) (Y := Z), hz.eq_of_tgt biprod.inr 0, zero_comp])
    exact ⟨fun _ ↦ False, ⟨hY0.iso (TauCeti.isZero_biproduct_of_isEmpty _)⟩,
      ⟨hZ0.iso (TauCeti.isZero_biproduct_of_isEmpty _)⟩⟩
  | succ n ih =>
    intro ι _ A hn hA Y Z e
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have : IsLocalRing (End (A i₀)) := hA i₀
    let f := e ≪≫ TauCeti.biproductSubtypeNeIso A i₀
    let a₁ : End (A i₀) :=
      End.of (biprod.inl ≫ f.inv ≫ biprod.fst ≫ biprod.inl ≫ f.hom ≫ biprod.fst)
    let a₂ : End (A i₀) :=
      End.of (biprod.inl ≫ f.inv ≫ biprod.snd ≫ biprod.inr ≫ f.hom ≫ biprod.fst)
    have hsum : a₁ + a₂ = 1 := by
      ext
      change biprod.inl ≫ f.inv ≫ biprod.fst ≫ biprod.inl ≫ f.hom ≫ biprod.fst +
          biprod.inl ≫ f.inv ≫ biprod.snd ≫ biprod.inr ≫ f.hom ≫ biprod.fst = 𝟙 (A i₀)
      calc _ = biprod.inl ≫ f.inv ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
              f.hom ≫ biprod.fst := by
            simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
        _ = 𝟙 (A i₀) := by rw [biprod.total, Category.id_comp, Iso.inv_hom_id_assoc, biprod.inl_fst]
    have hcard' : Fintype.card {i : ι // i ≠ i₀} = n := by simp [Fintype.card_subtype_compl, hn]
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with hu₁ | hu₂
    · obtain ⟨Y', ⟨ψY⟩, ⟨e'⟩⟩ := peel_local_summand f hu₁
      obtain ⟨P', ⟨isoY'⟩, ⟨isoZ⟩⟩ := ih (Subtype.restrict (· ≠ i₀) A) hcard' (fun j ↦ hA j.val) e'
      obtain ⟨⟨optIso⟩, ⟨outIso⟩⟩ := peel_pred_isos A i₀ P'
      exact ⟨_, ⟨ψY ≪≫ biprod.mapIso (Iso.refl (A i₀)) isoY' ≪≫ optIso⟩, ⟨isoZ ≪≫ outIso⟩⟩
    · let f' := biprod.braiding Z Y ≪≫ f
      have hu₂' : IsUnit (End.of (biprod.inl ≫ f'.inv ≫ biprod.fst ≫ biprod.inl ≫ f'.hom ≫
          biprod.fst)) := by
        convert hu₂ using 1; ext
        have hb : biprod.inl ≫ (biprod.braiding Z Y).hom = biprod.inr := by
          ext <;> simp [biprod.braiding]
        simp only [f', Iso.trans_inv, Iso.trans_hom, Category.assoc]
        rw [biprod.braiding_inv, biprod.lift_fst_assoc, reassoc_of% hb]
      obtain ⟨Z', ⟨ψZ⟩, ⟨e'⟩⟩ := peel_local_summand f' hu₂'
      obtain ⟨P', ⟨isoZ'⟩, ⟨isoY⟩⟩ := ih (Subtype.restrict (· ≠ i₀) A) hcard' (fun j ↦ hA j.val) e'
      obtain ⟨⟨optIso⟩, ⟨outIso⟩⟩ := peel_pred_isos A i₀ P'
      let Q : ι → Prop := fun i ↦ i = i₀ ∨ ∃ h : i ≠ i₀, P' ⟨i, h⟩
      exact ⟨fun i ↦ ¬ Q i, ⟨isoY ≪≫ outIso⟩,
        ⟨ψZ ≪≫ biprod.mapIso (Iso.refl (A i₀)) isoZ' ≪≫ optIso ≪≫ biproduct.whiskerEquiv
          (g := fun i : {i : ι // ¬ ¬ Q i} ↦ A i.val)
          (Equiv.subtypeEquivRight fun _ ↦ not_not.symm) (fun _ ↦ Iso.refl _)⟩⟩

/-- **Categorical Bass / Krull–Schmidt refinement**: if `X ≅ ⨁ A` is a finite biproduct of
objects with local endomorphism rings in an idempotent-complete preadditive category with finite
biproducts, then any binary decomposition `X ≅ Y ⊞ Z` is refined by a subset `s : Finset ι` such
that `Y ≅ ⨁_{i ∈ s} A i` and `Z ≅ ⨁_{i ∉ s} A i`. -/
theorem bass_krullSchmidt_refinement [HasFiniteBiproducts C] [IsIdempotentComplete C]
    {ι : Type w} [Finite ι] (A : ι → C) (hA : ∀ i, IsLocalRing (End (A i))) {X Y Z : C}
    (eA : X ≅ ⨁ A) (eYZ : X ≅ Y ⊞ Z) :
    ∃ s : Finset ι, Nonempty (Y ≅ ⨁ fun i : {i // i ∈ s} ↦ A i.val) ∧
      Nonempty (Z ≅ ⨁ fun i : {i // i ∉ s} ↦ A i.val) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨P, ⟨isoY⟩, ⟨isoZ⟩⟩ := biproduct_refinement_aux (Fintype.card ι) A rfl hA (eYZ.symm ≪≫ eA)
  let s : Finset ι := Finset.univ.filter P
  exact ⟨s,
    ⟨isoY ≪≫ biproduct.whiskerEquiv (g := fun i : {i // i ∈ s} ↦ A i.val)
      (Equiv.subtypeEquivRight fun _ ↦ by simp [s]) (fun _ ↦ Iso.refl _)⟩,
    ⟨isoZ ≪≫ biproduct.whiskerEquiv (g := fun i : {i // i ∉ s} ↦ A i.val)
      (Equiv.subtypeEquivRight fun _ ↦ by simp [s]) (fun _ ↦ Iso.refl _)⟩⟩

/-- Any indecomposable direct summand `Y` of a finite biproduct `⨁ A` of objects with local
endomorphism rings is isomorphic to `A i` for some `i`. -/
theorem exists_iso_of_indecomposable_of_iso_biprod_biproduct [HasFiniteBiproducts C]
    [IsIdempotentComplete C] {ι : Type w} [Finite ι] (A : ι → C)
    (hA : ∀ i, IsLocalRing (End (A i))) {Y Z : C} (hY : Indecomposable Y) (e : Y ⊞ Z ≅ ⨁ A) :
    ∃ i : ι, Nonempty (Y ≅ A i) := by
  classical
  obtain ⟨s, ⟨isoY⟩, -⟩ := bass_krullSchmidt_refinement A hA e (Iso.refl _)
  by_cases hs0 : s = ∅
  · have : IsEmpty {i : ι // i ∈ s} := ⟨fun x ↦ by simpa [hs0] using x.property⟩
    exact (hY.1 ((TauCeti.isZero_biproduct_of_isEmpty _).of_iso isoY)).elim
  obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.mp hs0
  let isoSplit := isoY ≪≫ TauCeti.biproductSubtypeNeIso (fun i : {i // i ∈ s} ↦ A i.val) ⟨i₀, hi₀⟩
  rcases hY.2 _ _ isoSplit with hA0 | hRest0
  · have : IsLocalRing (End (A i₀)) := hA i₀
    exact ((TauCeti.indecomposable_of_isLocalRing_end (X := A i₀)).1 hA0).elim
  · exact ⟨i₀, ⟨isoSplit ≪≫ ⟨biprod.fst, biprod.inl, by
      rw [eq_sub_of_add_eq biprod.total]; simp [hRest0.eq_of_tgt biprod.snd 0], biprod.inl_fst⟩⟩⟩

/-- **Categorical Bass / Krull–Schmidt uniqueness**: any two decompositions `X ≅ ⨁ A` and
`X ≅ ⨁ B` into finitely many objects with local endomorphism rings match up to a bijection of index
sets and pairwise isomorphisms of summands. -/
theorem bass_krullSchmidt_uniqueness [HasFiniteBiproducts C] {ι κ : Type*} [Finite ι] [Finite κ]
    (A : ι → C) (B : κ → C) (hA : ∀ i, IsLocalRing (End (A i)))
    (hB : ∀ j, IsLocalRing (End (B j))) {X : C} (eA : X ≅ ⨁ A) (eB : X ≅ ⨁ B) :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (A i ≅ B (σ i)) :=
  TauCeti.exists_equiv_iso_of_biproduct_iso_of_isLocalRing A B hA hB (eA.symm ≪≫ eB)

private lemma exists_iso_fin_biproduct_of_nil_ker_finite [HasFiniteBiproducts C]
    [IsIdempotentComplete C] {X : C}
    (hX : ∃ (S : Type w) (_ : Ring S) (_ : Finite S) (φ : End X →+* S),
      ∀ f : End X, φ f = 0 → IsNilpotent f) :
    ∃ (n : ℕ) (P : Fin n → C), (∀ i, IsLocalRing (End (P i))) ∧ Nonempty (X ≅ ⨁ P) := by
  obtain ⟨S, hRS, hFinS, φ, hker⟩ := hX
  let : Ring S := hRS; have : Finite S := hFinS
  obtain ⟨ι, hF, A, hA, ⟨e⟩⟩ := exists_iso_biproduct_indecomposable_of_nil_ker_finite φ hker
  let : Fintype ι := hF; let σ := (Fintype.equivFin ι).symm
  exact ⟨Fintype.card ι, fun i ↦ A (σ i), fun i ↦ (hA (σ i)).2,
    ⟨e ≪≫ (biproduct.whiskerEquiv σ (fun _ ↦ Iso.refl _)).symm⟩⟩

/-- An idempotent-complete preadditive category with finite biproducts in which every object admits
a nil-kernel endomorphism ring homomorphism into a finite ring is Krull–Schmidt. -/
theorem isKrullSchmidt_of_nil_ker_finite [HasFiniteBiproducts C] [IsIdempotentComplete C]
    (hC : ∀ X : C, ∃ (S : Type w) (_ : Ring S) (_ : Finite S) (φ : End X →+* S),
      ∀ f : End X, φ f = 0 → IsNilpotent f) : TauCeti.IsKrullSchmidt C where
  exists_iso_biproduct X := exists_iso_fin_biproduct_of_nil_ker_finite (hC X)

/-- If `P` is closed under finite products and retracts and every object satisfying `P` admits a
nil-kernel endomorphism ring homomorphism into a finite ring, then `P.FullSubcategory` is
Krull–Schmidt. -/
theorem isKrullSchmidt_fullSubcategory_of_nil_ker_finite [HasFiniteBiproducts C]
    [IsIdempotentComplete C] (P : ObjectProperty C) [P.IsClosedUnderFiniteProducts]
    [P.IsStableUnderRetracts]
    (hP : ∀ X : C, P X → ∃ (S : Type w) (_ : Ring S) (_ : Finite S) (φ : End X →+* S),
      ∀ f : End X, φ f = 0 → IsNilpotent f) :
    TauCeti.IsKrullSchmidt P.FullSubcategory :=
  P.isKrullSchmidt_fullSubcategory_of_exists_iso_biproduct fun X hX ↦
    exists_iso_fin_biproduct_of_nil_ker_finite (hP X hX)

end CategoricalBass

end CategoryTheory

section Examples

/-- The finite commutative ring `ZMod 4` is indecomposable (`IsIndecomposableRing (ZMod 4)`). -/
theorem isIndecomposableRing_zmod_four : IsIndecomposableRing (ZMod 4) := by
  rw [CommSemiring.isIndecomposableRing_iff]
  refine ⟨⟨⟨0, 1, by decide⟩⟩, fun e he ↦ ?_⟩
  rw [IsIdempotentElem] at he; revert e he; decide

/-- The finite commutative ring `ZMod 4` is a local ring (`IsLocalRing (ZMod 4)`). -/
theorem isLocalRing_zmod_four : IsLocalRing (ZMod 4) :=
  isLocalRing_of_finite_of_isIndecomposableRing isIndecomposableRing_zmod_four

/-- The finite field `ZMod 2` admits a finite local indecomposable characteristic-`4`
Galois-ring lift. -/
theorem exists_galoisRing_lift_zmod_two :
    ∃ (Λ' : Type) (_ : CommRing Λ') (_ : Finite Λ') (_ : IsLocalRing Λ') (_ : CharP Λ' (2 ^ 2))
      (π : Λ' →+* ZMod 2), Function.Surjective π ∧ IsIndecomposableRing Λ' :=
  exists_galoisRing_lift (k := ZMod 2) (p := 2) 2 (by norm_num)

/-- The finite commutative ring `ZMod 6` is not indecomposable (witnessed by `3 : ZMod 6`). -/
theorem not_isIndecomposableRing_zmod_six : ¬ IsIndecomposableRing (ZMod 6) := by
  rw [CommSemiring.isIndecomposableRing_iff]
  rintro ⟨_, h⟩
  rcases h 3 (by rw [IsIdempotentElem]; decide) with h0 | h1
  · exact absurd h0 (by decide)
  · exact absurd h1 (by decide)

/-- The finite commutative ring `ZMod 6` is not a local ring. -/
theorem not_isLocalRing_zmod_six : ¬ IsLocalRing (ZMod 6) := fun h ↦
  not_isIndecomposableRing_zmod_six (@IsLocalRing.isIndecomposableRing (ZMod 6) _ h)

end Examples
