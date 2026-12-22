module

public import PaperLib.NumberTheory.Diophantine.PosExistential
public import PaperLib.NumberTheory.Diophantine.Shlapentokh.HasseMinkowski
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.NumberField.Index.Basic

import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.DedekindDomain.FiniteApproximation
import TauCeti.NumberTheory.LocalField.Squares
import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
import TauCeti.NumberTheory.NumberField.Index.PowerBasis
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Positive-Existential Reduction from $S$-Integers to the Ring of Integers

This module proves that for any number field `K` and any finite set `S` of finite places of `K`,
the ring of integers `𝓞 K` is parameter-free positive-existentially definable in `S.integer K`
over `FirstOrder.Language.ring`, and consequently parameter-free positive-existential definability
of `ℤ` in `𝓞 K` transfers directly to `S.integer K`.

The proof proceeds in four self-contained stages under standard Lean axioms:

1. **Ring-language positive-existential combinators**: parameter-free definability of vanishing
   sets of `MvPolynomial α ℤ` and `Polynomial ℤ`, and relativization of positive-existential
   formulas from an injective subring to an ambient ring.
2. **Parameter-free nonzero definability in `S.integer K`**: choosing two distinct rational primes
   `p, q` outside all primes in `S`, we prove
   `z ≠ 0 ↔ ∃ R M : S.integer K, (p * R + 1) * (q * R + 1) = M * z`
   via finite approximation in Dedekind domains.
3. **Local square-class integrator**: for a uniformizer `π ∈ 𝓞 K` at distinct primes `v, v'` and
   depth `k ≥ max(v(2), v'(2)) + 1`, the polynomial `f(x) = π^(2k-1) + (π * x)^(2k)` is a
   nonsquare in `v.adicCompletion K` precisely when `v.valuation K x ≤ 1` (by odd valuation vs.
   the local deep-unit square theorem `TauCeti.unitFiltration_le_range_powMonoidHom_two`).
4. **Global Pfister integration and parameter elimination**: combining
   `exists_pfister_repr_iff_not_isSquare` over the `Aut(K)`-closure `S_full` of `S` with a
   primitive integer `θ ∈ 𝓞 K` eliminates all parameters by existentially quantifying a root `θ'`
   of `minpoly ℤ θ`.

## Main declarations

- `empty_posExistDefinable_mvPolynomial_eq`: vanishing set of an integer
  multivariate polynomial is parameter-free positive-existentially definable in `Language.ring`.
- `empty_posExistDefinable₁_subring_transfer`: positive-existential definability
  of a subset of `A` pushes forward along an injective ring homomorphism `f : A →+* B` whose
  range is positive-existentially definable in `B`.
- `NumberField.posExistDefinable₁_ne_zero_sInteger`: `{z : S.integer K | z ≠ 0}` is
  parameter-free positive-existentially definable in `S.integer K` for finite `S`.
- `NumberField.posExistDefinable₁_ringOfIntegers_in_sInteger`:
  `Set.range (algebraMap (𝓞 K) (S.integer K))` is parameter-free positive-existentially
  definable in `S.integer K` for finite `S`.
- `NumberField.posExistDefinable₁_int_sInteger_of_ringOfIntegers`: transfer of parameter-free
  positive-existential definability of `ℤ` from `𝓞 K` to `S.integer K`.

## References

* Natalia Hormazábal, Carlos Martínez-Ranero, *The Diophantine problem for addition and
  divisibility for rings of $S$-integers of quadratic imaginary extensions of $\mathbb{Q}$*,
  arXiv:2510.15758 (2025) (source licensed under CC BY 4.0).
-/

public section

open FirstOrder FirstOrder.Language

/-! ### 1. Ring-Language Positive-Existential Combinators -/

namespace PaperLib.Shlapentokh

section FirstOrderHelpers

open FirstOrder.Ring

open BoundedFormula

private lemma realize_term_map_ringHom {A B α : Type*} [NonAssocRing A] [NonAssocRing B]
    [CompatibleRing A] [CompatibleRing B] (f : A →+* B) (t : Language.ring.Term α)
    (v : α → A) : t.realize (f ∘ v) = f (t.realize v) := by
  induction t with
  | var a => rfl
  | func g ts ih =>
    cases g with
    | zero =>
      change Language.Structure.funMap (zeroFunc : Language.ring.Constants) _ =
        f (Language.Structure.funMap (zeroFunc : Language.ring.Constants) _)
      rw [CompatibleRing.funMap_zero, CompatibleRing.funMap_zero, map_zero]
    | one =>
      change Language.Structure.funMap (oneFunc : Language.ring.Constants) _ =
        f (Language.Structure.funMap (oneFunc : Language.ring.Constants) _)
      rw [CompatibleRing.funMap_one, CompatibleRing.funMap_one, map_one]
    | add =>
      change Language.Structure.funMap addFunc _ = f (Language.Structure.funMap addFunc _)
      rw [CompatibleRing.funMap_add, CompatibleRing.funMap_add, map_add, ih 0, ih 1]
    | mul =>
      change Language.Structure.funMap mulFunc _ = f (Language.Structure.funMap mulFunc _)
      rw [CompatibleRing.funMap_mul, CompatibleRing.funMap_mul, map_mul, ih 0, ih 1]
    | neg =>
      change Language.Structure.funMap negFunc _ = f (Language.Structure.funMap negFunc _)
      rw [CompatibleRing.funMap_neg, CompatibleRing.funMap_neg, map_neg, ih 0]

private lemma empty_posExistDefinable_freeCommRing_eq {R α : Type*} [CommRing R]
    [CompatibleRing R] (p : FreeCommRing α) :
    (∅ : Set R).PosExistDefinable Language.ring {v : α → R | FreeCommRing.lift v p = 0} := by
  rw [Set.empty_posExistDefinable_iff]
  refine ⟨Term.equal (termOfFreeCommRing p) 0, (IsAtomic.equal _ _).isPositiveExistential, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.realize_equal, realize_termOfFreeCommRing]
  change FreeCommRing.lift v p = 0 ↔
    FreeCommRing.lift v p = Language.Structure.funMap (zeroFunc : Language.ring.Constants) _
  rw [CompatibleRing.funMap_zero]

/-- The vanishing set of any integer multivariate polynomial `p : MvPolynomial α ℤ` is
parameter-free positive-existentially definable in any compatible commutative ring
`(R, Language.ring)`. -/
theorem empty_posExistDefinable_mvPolynomial_eq {R α : Type*} [CommRing R] [CompatibleRing R]
    (p : MvPolynomial α ℤ) :
    (∅ : Set R).PosExistDefinable Language.ring
      {v : α → R | MvPolynomial.eval₂ (Int.castRingHom R) v p = 0} := by
  let q : FreeCommRing α :=
    MvPolynomial.eval₂ (Int.castRingHom (FreeCommRing α)) FreeCommRing.of p
  refine (empty_posExistDefinable_freeCommRing_eq (R := R) q).congr ?_
  ext v
  simp only [Set.mem_ofPred_eq]
  have hcomp : FreeCommRing.lift v q = MvPolynomial.eval₂ (Int.castRingHom R) v p := by
    simp only [q]
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · ext; simp
    · ext a; simp
  rw [hcomp]

/-- The zero locus of any univariate integer polynomial `p : Polynomial ℤ` is parameter-free
positive-existentially definable in any compatible commutative ring `(R, Language.ring)`. -/
theorem empty_posExistDefinable₁_polynomial_eq {R : Type*} [CommRing R] [CompatibleRing R]
    (p : Polynomial ℤ) :
    (∅ : Set R).PosExistDefinable₁ Language.ring
      {x : R | Polynomial.eval₂ (Int.castRingHom R) x p = 0} := by
  let q : MvPolynomial (Fin 1) ℤ :=
    Polynomial.eval₂ (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 1) ℤ) (MvPolynomial.X 0) p
  refine (empty_posExistDefinable_mvPolynomial_eq (R := R) q).congr ?_
  ext v
  simp only [Set.mem_ofPred_eq]
  have hcomp : MvPolynomial.eval₂ (Int.castRingHom R) v q =
      Polynomial.eval₂ (Int.castRingHom R) (v 0) p := by
    change MvPolynomial.eval₂Hom (Int.castRingHom R) v
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) p) = _
    rw [Polynomial.hom_eval₂]
    congr 1
    · ext; simp
    · simp
  rw [hcomp]

private lemma empty_posExistDefinable_relativize {A B : Type*} [NonAssocRing A] [NonAssocRing B]
    [CompatibleRing A] [CompatibleRing B] {f : A →+* B} (hf : Function.Injective f)
    (hRange : (∅ : Set B).PosExistDefinable₁ Language.ring (Set.range f))
    {α : Type*} {n : ℕ} {φ : Language.ring.BoundedFormula α n}
    (hφ : φ.IsPositiveExistential) :
    ∃ S : Set ((α ⊕ Fin n) → B),
      (∅ : Set B).PosExistDefinable Language.ring S ∧
      ∀ v : (α ⊕ Fin n) → A,
        (f ∘ v ∈ S ↔ φ.Realize (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
  induction hφ with
  | bot =>
    exact ⟨∅, Set.posExistDefinable_empty, fun _ => by simp⟩
  | top =>
    exact ⟨Set.univ, Set.posExistDefinable_univ, fun _ => by simp⟩
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      refine ⟨{w : (α ⊕ Fin _) → B | t₁.realize w = t₂.realize w}, ?_, fun v => ?_⟩
      · rw [Set.empty_posExistDefinable_iff]
        refine ⟨Term.equal t₁ t₂, (IsAtomic.equal _ _).isPositiveExistential, ?_⟩
        ext w; simp [Formula.realize_equal]
      · simp only [Set.mem_ofPred_eq, realize_term_map_ringHom, BoundedFormula.realize_bdEqual]
        have hv : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
          ext x; cases x <;> rfl
        rw [hv, hf.eq_iff]
    | rel r _ => exact Empty.elim r
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨S₁, hS₁, h₁⟩ := ih₁
    obtain ⟨S₂, hS₂, h₂⟩ := ih₂
    exact ⟨S₁ ∩ S₂, hS₁.inter hS₂, fun v => by simp [h₁ v, h₂ v]⟩
  | sup _ _ ih₁ ih₂ =>
    obtain ⟨S₁, hS₁, h₁⟩ := ih₁
    obtain ⟨S₂, hS₂, h₂⟩ := ih₂
    exact ⟨S₁ ∪ S₂, hS₁.union hS₂, fun v => by simp [h₁ v, h₂ v]⟩
  | @ex m ψ _ ih =>
    obtain ⟨S₁, hS₁, h₁⟩ := ih
    let e : (α ⊕ Fin m) ⊕ Unit ≃ α ⊕ Fin (m + 1) :=
      { toFun := fun
          | .inl (.inl a) => .inl a
          | .inl (.inr i) => .inr i.castSucc
          | .inr () => .inr (Fin.last m)
        invFun := fun
          | .inl a => .inl (.inl a)
          | .inr j => Fin.lastCases (.inr ()) (fun i => .inl (.inr i)) j
        left_inv := fun x => by
          rcases x with (a | i) | u
          · rfl
          · simp [Fin.lastCases_castSucc]
          · cases u; simp [Fin.lastCases_last]
        right_inv := fun y => by
          rcases y with a | j
          · rfl
          · refine Fin.lastCases ?_ (fun i => ?_) j
            · simp [Fin.lastCases_last]
            · simp [Fin.lastCases_castSucc] }
    have hPre : (∅ : Set B).PosExistDefinable Language.ring
        ((fun g : ((α ⊕ Fin m) ⊕ Unit) → B => g ∘ e.symm) ⁻¹' S₁) :=
      hS₁.preimage_comp e.symm
    have hMem : (∅ : Set B).PosExistDefinable Language.ring
        {g : ((α ⊕ Fin m) ⊕ Unit) → B | g (.inr ()) ∈ Set.range f} := by
      let idx : Fin 1 → (α ⊕ Fin m) ⊕ Unit := fun _ => Sum.inr ()
      refine (hRange.preimage_comp idx).congr ?_
      ext g; simp [idx]
    refine ⟨{w : (α ⊕ Fin m) → B | ∃ u : Unit → B,
        Sum.elim w u ∈ ((fun g => g ∘ e.symm) ⁻¹' S₁) ∩
          {g : ((α ⊕ Fin m) ⊕ Unit) → B | g (.inr ()) ∈ Set.range f}},
      (hPre.inter hMem).exists_of_finite, fun v => ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Sum.elim_inr,
      BoundedFormula.realize_ex]
    constructor
    · rintro ⟨u, huS, ⟨a, ha⟩⟩
      refine ⟨a, ?_⟩
      let v' : (α ⊕ Fin (m + 1)) → A := Sum.elim v (fun _ => a) ∘ e.symm
      have hfv' : f ∘ v' = Sum.elim (f ∘ v) u ∘ e.symm := by
        ext x
        rcases x with a₀ | j
        · simp [v', e]
        · refine Fin.lastCases ?_ (fun i => ?_) j
          · simp [v', e, Fin.lastCases_last, ha]
          · simp [v', e, Fin.lastCases_castSucc]
      have hreal := (h₁ v').mp (hfv'.symm ▸ huS)
      have h1 : v' ∘ Sum.inl = v ∘ Sum.inl := by ext x; simp [v', e]
      have h2 : v' ∘ Sum.inr = Fin.snoc (v ∘ Sum.inr) a := by
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [v', e, Fin.lastCases_last]
        · simp [v', e, Fin.lastCases_castSucc]
      rwa [h1, h2] at hreal
    · rintro ⟨a, ha⟩
      refine ⟨fun _ => f a, ?_, ⟨a, rfl⟩⟩
      let v' : (α ⊕ Fin (m + 1)) → A := Sum.elim v (fun _ => a) ∘ e.symm
      have hfv' : f ∘ v' = Sum.elim (f ∘ v) (fun _ => f a) ∘ e.symm := by
        ext x
        rcases x with a₀ | j
        · simp [v', e]
        · refine Fin.lastCases ?_ (fun i => ?_) j
          · simp [v', e, Fin.lastCases_last]
          · simp [v', e, Fin.lastCases_castSucc]
      rw [← hfv', h₁ v']
      have h1 : v' ∘ Sum.inl = v ∘ Sum.inl := by ext x; simp [v', e]
      have h2 : v' ∘ Sum.inr = Fin.snoc (v ∘ Sum.inr) a := by
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [v', e, Fin.lastCases_last]
        · simp [v', e, Fin.lastCases_castSucc]
      rwa [h1, h2]

/-- **Positive-existential relativization along a definable subring**: if `f : A →+* B` is an
injective ring homomorphism whose range is parameter-free positive-existentially definable in
`(B, Language.ring)`, then the image `f '' s` of any parameter-free positive-existentially
definable unary subset `s ⊆ A` is parameter-free positive-existentially definable in `B`. -/
theorem empty_posExistDefinable₁_subring_transfer {A B : Type*} [NonAssocRing A] [NonAssocRing B]
    [CompatibleRing A] [CompatibleRing B] {f : A →+* B} (hf : Function.Injective f)
    (hRange : (∅ : Set B).PosExistDefinable₁ Language.ring (Set.range f))
    {s : Set A} (hs : (∅ : Set A).PosExistDefinable₁ Language.ring s) :
    (∅ : Set B).PosExistDefinable₁ Language.ring (f '' s) := by
  rw [Set.empty_posExistDefinable₁_iff] at hs
  obtain ⟨φ, hφ, hφ_iff⟩ := hs
  obtain ⟨S, hS, hS_iff⟩ := empty_posExistDefinable_relativize hf hRange hφ
  have hS1 : (∅ : Set B).PosExistDefinable₁ Language.ring
      {y : B | Sum.elim ![y] Fin.elim0 ∈ S} := by
    refine (hS.preimage_comp (Sum.elim id Fin.elim0 : Fin 1 ⊕ Fin 0 → Fin 1)).congr ?_
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hw : w ∘ Sum.elim id Fin.elim0 = Sum.elim ![w 0] Fin.elim0 := by
      ext x
      rcases x with i | j
      · fin_cases i; rfl
      · exact j.elim0
    rw [hw]
  refine (hRange.inter hS1).congr ?_
  ext y
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨⟨a, rfl⟩, hyS⟩
    refine ⟨a, ?_, rfl⟩
    rw [hφ_iff]
    have hcomp : f ∘ Sum.elim ![a] Fin.elim0 = Sum.elim ![f a] Fin.elim0 := by
      ext x
      rcases x with i | j
      · fin_cases i; rfl
      · exact j.elim0
    have hreal := (hS_iff (Sum.elim ![a] Fin.elim0)).mp (hcomp.symm ▸ hyS)
    have h1 : Sum.elim ![a] Fin.elim0 ∘ Sum.inl = ![a] := by ext i; fin_cases i; rfl
    have h2 : Sum.elim ![a] Fin.elim0 ∘ Sum.inr = Fin.elim0 := by ext j; exact j.elim0
    rw [h1, h2] at hreal
    exact hreal
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a, rfl⟩, ?_⟩
    have hcomp : f ∘ Sum.elim ![a] Fin.elim0 = Sum.elim ![f a] Fin.elim0 := by
      ext x
      rcases x with i | j
      · fin_cases i; rfl
      · exact j.elim0
    rw [← hcomp, hS_iff]
    have h1 : Sum.elim ![a] Fin.elim0 ∘ Sum.inl = ![a] := by ext i; fin_cases i; rfl
    have h2 : Sum.elim ![a] Fin.elim0 ∘ Sum.inr = Fin.elim0 := by ext j; exact j.elim0
    rw [h1, h2]
    exact (hφ_iff a).mp ha

end FirstOrderHelpers

/-! ### 2. Nonzero Definability in `S.integer K` -/

open NumberField

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

private lemma not_isUnit_natPrime_ringOfIntegers {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) : ¬ IsUnit ((p : 𝓞 K)) := by
  intro hu
  obtain ⟨u, hu_eq⟩ := hu
  have hinv_int : IsIntegral ℤ ((p : ℚ)⁻¹) := by
    let uinv : 𝓞 K := ↑(u⁻¹ : (𝓞 K)ˣ)
    have hK : IsIntegral ℤ (uinv : K) := uinv.property
    have hval : (uinv : K) = algebraMap ℚ K ((p : ℚ)⁻¹) := by
      have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hmul : (p : K) * (uinv : K) = 1 := by
        have h1 : ((u : 𝓞 K) * uinv : 𝓞 K) = 1 := Units.mul_inv u
        have h2 := congrArg (algebraMap (𝓞 K) K) h1
        simpa [hu_eq] using h2
      rw [map_inv₀, map_natCast]
      exact eq_inv_of_mul_eq_one_right hmul
    rw [hval] at hK
    exact isIntegral_algebraMap_iff.mp hK
  have hZ : IsLocalization.IsInteger ℤ ((p : ℚ)⁻¹) :=
    IsIntegrallyClosed.isIntegral_iff.mp hinv_int
  obtain ⟨z, hz⟩ := hZ
  have hpz : (p : ℚ) * (z : ℚ) = 1 := by
    have hz' : (z : ℚ) = (p : ℚ)⁻¹ := by simpa using hz
    rw [hz']
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hpz' : (p : ℤ) * z = 1 := by exact_mod_cast hpz
  have hdvd : (p : ℤ) ∣ 1 := ⟨z, hpz'.symm⟩
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)

private lemma exists_heightOneSpectrum_natPrime_mem {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal := by
  have hne : Ideal.span {(p : 𝓞 K)} ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨r, hr⟩
    exact not_isUnit_natPrime_ringOfIntegers hp (IsUnit.of_mul_eq_one r hr.symm)
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal _ hne
  have hmem : (p : 𝓞 K) ∈ 𝔪 := hle (Ideal.subset_span (Set.mem_singleton _))
  have hne_bot : 𝔪 ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hmem
    exact Nat.cast_ne_zero.mpr hp.ne_zero hmem
  exact ⟨⟨𝔪, hmax.isPrime, hne_bot⟩, hmem⟩

private lemma exists_natPrime_not_mem_finset {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∀ v ∈ S, (p : 𝓞 K) ∉ v.asIdeal := by
  classical
  let N : ℕ := ∏ v ∈ S, Nat.card (𝓞 K ⧸ v.asIdeal)
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max B N + 1)
  have hBp : B < p := lt_of_le_of_lt (le_max_left _ _) (Nat.lt_of_succ_le hp_ge)
  have hNp : N < p := lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_succ_le hp_ge)
  refine ⟨p, hp, hBp, fun v hv hpv => ?_⟩
  have hfin : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hcard_pos : 0 < Nat.card (𝓞 K ⧸ v.asIdeal) := Nat.card_pos
  have hcard_mem : (Nat.card (𝓞 K ⧸ v.asIdeal) : 𝓞 K) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← nsmul_one]
    obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard (1 : 𝓞 K ⧸ v.asIdeal)
    rw [hk, mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero, smul_zero]
  have hcard_le : Nat.card (𝓞 K ⧸ v.asIdeal) ≤ N := by
    have hprod_pos : 0 < ∏ w ∈ S.erase v, Nat.card (𝓞 K ⧸ w.asIdeal) :=
      Finset.prod_pos fun w _ => by
        let _ : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
        exact Nat.card_pos
    have hN : N = Nat.card (𝓞 K ⧸ v.asIdeal) *
        ∏ w ∈ S.erase v, Nat.card (𝓞 K ⧸ w.asIdeal) :=
      (Finset.mul_prod_erase S _ hv).symm
    rw [hN]
    exact Nat.le_mul_of_pos_right _ hprod_pos
  have hcop : Nat.Coprime p (Nat.card (𝓞 K ⧸ v.asIdeal)) :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hcard_pos (lt_of_le_of_lt hcard_le hNp))
  have hab := Nat.gcd_eq_gcd_ab p (Nat.card (𝓞 K ⧸ v.asIdeal))
  rw [hcop.gcd_eq_one] at hab
  have h1 : (1 : 𝓞 K) ∈ v.asIdeal := by
    have hcast : (1 : 𝓞 K) =
        (p.gcdA (Nat.card (𝓞 K ⧸ v.asIdeal)) : 𝓞 K) * (p : 𝓞 K) +
        (p.gcdB (Nat.card (𝓞 K ⧸ v.asIdeal)) : 𝓞 K) * (Nat.card (𝓞 K ⧸ v.asIdeal) : 𝓞 K) := by
      have := congrArg (Int.cast : ℤ → 𝓞 K) hab
      simpa [mul_comm] using this
    rw [hcast]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hpv) (v.asIdeal.mul_mem_left _ hcard_mem)
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

private lemma exists_heightOneSpectrum_not_mem_finset {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ v' : HeightOneSpectrum (𝓞 K), v' ∉ S := by
  obtain ⟨p, hp, _, hnot⟩ := exists_natPrime_not_mem_finset S 0
  obtain ⟨v', hv'⟩ := exists_heightOneSpectrum_natPrime_mem (K := K) hp
  exact ⟨v', fun hmem => hnot v' hmem hv'⟩

private lemma not_mem_asIdeal_of_coprime_prime {K : Type*} [Field K]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {v : HeightOneSpectrum (𝓞 K)} (hpv : (p : 𝓞 K) ∈ v.asIdeal) :
    (q : 𝓞 K) ∉ v.asIdeal := by
  intro hqmem
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hab := Nat.gcd_eq_gcd_ab p q
  rw [hcop.gcd_eq_one] at hab
  have h1 : (1 : 𝓞 K) ∈ v.asIdeal := by
    have hcast : (1 : 𝓞 K) =
        (p.gcdA q : 𝓞 K) * (p : 𝓞 K) + (p.gcdB q : 𝓞 K) * (q : 𝓞 K) := by
      have := congrArg (Int.cast : ℤ → 𝓞 K) hab
      simpa [mul_comm] using this
    rw [hcast]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hpv) (v.asIdeal.mul_mem_left _ hqmem)
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

private lemma ne_zero_iff_exists_two_primes_sInteger {K : Type*} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpS : ∀ v ∈ S, (p : 𝓞 K) ∉ v.asIdeal) (hqS : ∀ v ∈ S, (q : 𝓞 K) ∉ v.asIdeal)
    (z : S.integer K) :
    z ≠ 0 ↔ ∃ R M : S.integer K,
      ((p : S.integer K) * R + 1) * ((q : S.integer K) * R + 1) = M * z := by
  constructor
  · intro hz
    have hzK : (z : K) ≠ 0 := fun h0 => hz (Subtype.ext h0)
    obtain ⟨num, den, hden_mem, hden_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (z : K)
    have hnum_ne : num ≠ 0 := by
      intro h0
      apply hzK
      rw [← hden_eq, h0, map_zero, zero_div]
    classical
    let x : (v : HeightOneSpectrum (𝓞 K)) → Localization.AtPrime v.asIdeal := fun v =>
      if hpv : (p : 𝓞 K) ∈ v.asIdeal then
        -IsLocalization.mk' (Localization.AtPrime v.asIdeal) (1 : 𝓞 K)
          (⟨(q : 𝓞 K), not_mem_asIdeal_of_coprime_prime hp hq hpq hpv⟩ : v.asIdeal.primeCompl)
      else
        -IsLocalization.mk' (Localization.AtPrime v.asIdeal) (1 : 𝓞 K)
          (⟨(p : 𝓞 K), hpv⟩ : v.asIdeal.primeCompl)
    obtain ⟨R₀, hR₀⟩ :=
      TauCeti.DedekindDomain.exists_forall_sub_mem_span_singleton_localizationAtPrime hnum_ne x
    let prod₀ : 𝓞 K := ((p : 𝓞 K) * R₀ + 1) * ((q : 𝓞 K) * R₀ + 1)
    have hval_le : ∀ v : HeightOneSpectrum (𝓞 K),
        v.valuation K (algebraMap (𝓞 K) K prod₀ / (z : K)) ≤ 1 := by
      intro v
      let loc := Localization.AtPrime v.asIdeal
      have hloc := hR₀ v
      rw [Ideal.mem_span_singleton] at hloc
      obtain ⟨c, hc⟩ := hloc
      have hfactor : algebraMap (𝓞 K) loc prod₀ ∈
          Ideal.span {algebraMap (𝓞 K) loc num} := by
        rw [Ideal.mem_span_singleton]
        by_cases hpv : (p : 𝓞 K) ∈ v.asIdeal
        · let qs : v.asIdeal.primeCompl :=
            ⟨(q : 𝓞 K), not_mem_asIdeal_of_coprime_prime hp hq hpq hpv⟩
          have hx_def : x v = -IsLocalization.mk' loc (1 : 𝓞 K) qs := by
            simp [x, hpv, loc, qs]
          have hq_mul : algebraMap (𝓞 K) loc ((q : 𝓞 K) * R₀ + 1) =
              algebraMap (𝓞 K) loc (q : 𝓞 K) * (algebraMap (𝓞 K) loc R₀ - x v) := by
            rw [map_add, map_mul, mul_sub, hx_def, mul_neg, sub_neg_eq_add]
            congr 1
            exact (IsLocalization.mk'_spec' loc (1 : 𝓞 K) qs).symm
          refine ⟨algebraMap (𝓞 K) loc ((p : 𝓞 K) * R₀ + 1) *
            algebraMap (𝓞 K) loc (q : 𝓞 K) * c, ?_⟩
          simp only [prod₀, map_mul]
          rw [hq_mul, hc]
          ring
        · let ps : v.asIdeal.primeCompl := ⟨(p : 𝓞 K), hpv⟩
          have hx_def : x v = -IsLocalization.mk' loc (1 : 𝓞 K) ps := by
            simp [x, hpv, loc, ps]
          have hp_mul : algebraMap (𝓞 K) loc ((p : 𝓞 K) * R₀ + 1) =
              algebraMap (𝓞 K) loc (p : 𝓞 K) * (algebraMap (𝓞 K) loc R₀ - x v) := by
            rw [map_add, map_mul, mul_sub, hx_def, mul_neg, sub_neg_eq_add]
            congr 1
            exact (IsLocalization.mk'_spec' loc (1 : 𝓞 K) ps).symm
          refine ⟨algebraMap (𝓞 K) loc ((q : 𝓞 K) * R₀ + 1) *
            algebraMap (𝓞 K) loc (p : 𝓞 K) * c, ?_⟩
          simp only [prod₀, map_mul]
          rw [hp_mul, hc]
          ring
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hfactor
      obtain ⟨⟨r, s⟩, hd_eq⟩ := IsLocalization.mk'_surjective v.asIdeal.primeCompl d
      dsimp only at hd_eq
      have heq_loc : algebraMap (𝓞 K) loc (prod₀ * (s : 𝓞 K)) =
          algebraMap (𝓞 K) loc (num * r) := by
        rw [map_mul (algebraMap (𝓞 K) loc) prod₀, map_mul (algebraMap (𝓞 K) loc) num, hd, ← hd_eq,
          mul_assoc, mul_comm (IsLocalization.mk' loc r s), IsLocalization.mk'_spec']
      have heq_ring : prod₀ * (s : 𝓞 K) = num * r :=
        IsLocalization.injective loc (Ideal.primeCompl_le_nonZeroDivisors v.asIdeal) heq_loc
      have hval_prod : v.valuation K (algebraMap (𝓞 K) K prod₀) ≤
          v.valuation K (algebraMap (𝓞 K) K num) := by
        have hmul := congrArg (fun t => v.valuation K (algebraMap (𝓞 K) K t)) heq_ring
        simp only [map_mul] at hmul
        have hs1 : v.valuation K (algebraMap (𝓞 K) K (s : 𝓞 K)) = 1 := by
          rw [v.valuation_of_algebraMap, v.intValuation_eq_one_iff_mem_primeCompl]
          exact s.property
        rw [hs1, mul_one] at hmul
        rw [hmul]
        exact mul_le_of_le_one_right' (v.valuation_le_one r)
      have hnum_pos : v.valuation K (algebraMap (𝓞 K) K num) ≠ 0 := by
        rw [ne_eq, Valuation.zero_iff]
        exact (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mpr
          hnum_ne
      rw [← hden_eq, map_div₀, map_div₀, div_div_eq_mul_div,
        div_le_iff₀ (lt_of_le_of_ne zero_le hnum_pos.symm), one_mul]
      exact (mul_le_of_le_one_right' (v.valuation_le_one den)).trans hval_prod
    let R : S.integer K := algebraMap (𝓞 K) (S.integer K) R₀
    let M : S.integer K := ⟨algebraMap (𝓞 K) K prod₀ / (z : K), fun v _ => hval_le v⟩
    refine ⟨R, M, Subtype.ext ?_⟩
    change ((p : K) * algebraMap (𝓞 K) K R₀ + 1) * ((q : K) * algebraMap (𝓞 K) K R₀ + 1) =
      (algebraMap (𝓞 K) K prod₀ / (z : K)) * (z : K)
    rw [div_mul_cancel₀ _ hzK]
    simp [prod₀]
  · rintro ⟨R, M, hRM⟩ hz
    rw [hz, mul_zero] at hRM
    have hzero : (p : S.integer K) * R + 1 = 0 ∨ (q : S.integer K) * R + 1 = 0 :=
      mul_eq_zero.mp hRM
    rcases hzero with hpR | hqR
    · obtain ⟨v, hv⟩ := exists_heightOneSpectrum_natPrime_mem (K := K) hp
      have hvS : v ∉ S := fun hmem => hpS v hmem hv
      have hR_le : v.valuation K (R : K) ≤ 1 := R.property v hvS
      have hp_lt : v.valuation K (p : K) < 1 := by
        rw [← map_natCast (algebraMap (𝓞 K) K) p, v.valuation_of_algebraMap]
        exact (v.intValuation_lt_one_iff_mem (p : 𝓞 K)).mpr hv
      have hmul_lt : v.valuation K ((p : K) * (R : K)) < 1 := by
        rw [map_mul]
        exact (mul_le_of_le_one_right' hR_le).trans_lt hp_lt
      have hneg : (p : K) * (R : K) = -1 := by
        have hK := congrArg (Subtype.val : S.integer K → K) hpR
        simpa [add_eq_zero_iff_eq_neg] using hK
      rw [hneg, Valuation.map_neg, map_one] at hmul_lt
      exact lt_irrefl 1 hmul_lt
    · obtain ⟨v, hv⟩ := exists_heightOneSpectrum_natPrime_mem (K := K) hq
      have hvS : v ∉ S := fun hmem => hqS v hmem hv
      have hR_le : v.valuation K (R : K) ≤ 1 := R.property v hvS
      have hq_lt : v.valuation K (q : K) < 1 := by
        rw [← map_natCast (algebraMap (𝓞 K) K) q, v.valuation_of_algebraMap]
        exact (v.intValuation_lt_one_iff_mem (q : 𝓞 K)).mpr hv
      have hmul_lt : v.valuation K ((q : K) * (R : K)) < 1 := by
        rw [map_mul]
        exact (mul_le_of_le_one_right' hR_le).trans_lt hq_lt
      have hneg : (q : K) * (R : K) = -1 := by
        have hK := congrArg (Subtype.val : S.integer K → K) hqR
        simpa [add_eq_zero_iff_eq_neg] using hK
      rw [hneg, Valuation.map_neg, map_one] at hmul_lt
      exact lt_irrefl 1 hmul_lt

/-- For any number field `K` and any finite set `S` of finite places of `K`, the set of nonzero
elements `{z : S.integer K | z ≠ 0}` is parameter-free positive-existentially definable in
`(S.integer K, Language.ring)`. -/
theorem posExistDefinable₁_ne_zero_sInteger {K : Type*} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    [FirstOrder.Ring.CompatibleRing (S.integer K)] :
    (∅ : Set (S.integer K)).PosExistDefinable₁ Language.ring {z : S.integer K | z ≠ 0} := by
  obtain ⟨p, hp, _, hpS⟩ := exists_natPrime_not_mem_finset hS.toFinset 0
  obtain ⟨q, hq, hpq_lt, hqS⟩ := exists_natPrime_not_mem_finset hS.toFinset p
  have hpq : p ≠ q := ne_of_lt hpq_lt
  have hpS' : ∀ v ∈ S, (p : 𝓞 K) ∉ v.asIdeal := fun v hv => hpS v (hS.mem_toFinset.mpr hv)
  have hqS' : ∀ v ∈ S, (q : 𝓞 K) ∉ v.asIdeal := fun v hv => hqS v (hS.mem_toFinset.mpr hv)
  let poly : MvPolynomial (Fin 1 ⊕ Fin 2) ℤ :=
    ((p : MvPolynomial (Fin 1 ⊕ Fin 2) ℤ) * MvPolynomial.X (.inr 0) + 1) *
      ((q : MvPolynomial (Fin 1 ⊕ Fin 2) ℤ) * MvPolynomial.X (.inr 0) + 1) -
      MvPolynomial.X (.inr 1) * MvPolynomial.X (.inl 0)
  have hdef := (empty_posExistDefinable_mvPolynomial_eq
    (R := S.integer K) poly).exists_of_finite
  refine hdef.congr ?_
  ext v
  simp only [Set.mem_ofPred_eq]
  have heval : ∀ u : Fin 2 → S.integer K,
      MvPolynomial.eval₂ (Int.castRingHom (S.integer K)) (Sum.elim v u) poly = 0 ↔
        ((p : S.integer K) * u 0 + 1) * ((q : S.integer K) * u 0 + 1) = u 1 * v 0 := fun u => by
    change MvPolynomial.eval₂Hom (Int.castRingHom (S.integer K)) (Sum.elim v u) poly = 0 ↔ _
    simp only [poly, map_sub, map_mul, map_add, map_natCast, map_one,
      MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
  simp_rw [heval]
  rw [ne_zero_iff_exists_two_primes_sInteger hp hq hpq hpS' hqS']
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u 0, u 1, hu⟩
  · rintro ⟨R, M, hRM⟩
    exact ⟨![R, M], hRM⟩

/-! ### 3. Local Square-Class Integrator -/

private lemma exists_simultaneous_uniformizer {K : Type*} [Field K] [NumberField K]
    {v v' : HeightOneSpectrum (𝓞 K)} (hvv' : v ≠ v') :
    ∃ π : 𝓞 K,
      v.valuation K (algebraMap (𝓞 K) K π) = WithZero.exp (-1 : ℤ) ∧
      v'.valuation K (algebraMap (𝓞 K) K π) = WithZero.exp (-1 : ℤ) := by
  let I : Ideal (𝓞 K) := v.asIdeal ^ 2 * v'.asIdeal ^ 2
  have hI : I ≠ ⊥ := by
    have h1 : v.asIdeal ^ 2 ≠ ⊥ := pow_ne_zero 2 v.ne_bot
    have h2 : v'.asIdeal ^ 2 ≠ ⊥ := pow_ne_zero 2 v'.ne_bot
    exact mul_ne_zero h1 h2
  classical
  let _ := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) v.ne_bot
    (Localization.AtPrime v.asIdeal)
  let _ := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) v'.ne_bot
    (Localization.AtPrime v'.asIdeal)
  obtain ⟨ϖ, hϖ⟩ :=
    IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime v.asIdeal)
  obtain ⟨ϖ', hϖ'⟩ :=
    IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime v'.asIdeal)
  let x : (w : HeightOneSpectrum (𝓞 K)) → Localization.AtPrime w.asIdeal := fun w =>
    if hwv : w = v then hwv ▸ ϖ
    else if hwv' : w = v' then hwv' ▸ ϖ'
    else 0
  obtain ⟨π, hπ⟩ := TauCeti.DedekindDomain.exists_forall_sub_mem_map_localizationAtPrime hI x
  have hval_at : ∀ (w : HeightOneSpectrum (𝓞 K))
      (ϖw : Localization.AtPrime w.asIdeal),
      Irreducible ϖw →
      algebraMap (𝓞 K) (Localization.AtPrime w.asIdeal) π - ϖw ∈
        I.map (algebraMap (𝓞 K) (Localization.AtPrime w.asIdeal)) →
      I ≤ w.asIdeal ^ 2 →
      w.valuation K (algebraMap (𝓞 K) K π) = WithZero.exp (-1 : ℤ) := by
    intro w ϖw hϖw hsub hIle
    let _ := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) w.ne_bot
      (Localization.AtPrime w.asIdeal)
    let loc := Localization.AtPrime w.asIdeal
    have hmax : w.asIdeal.map (algebraMap (𝓞 K) loc) = IsLocalRing.maximalIdeal loc :=
      IsLocalization.AtPrime.map_eq_maximalIdeal w.asIdeal loc
    have hsub_sq : algebraMap (𝓞 K) loc π - ϖw ∈ IsLocalRing.maximalIdeal loc ^ 2 := by
      have h1 := Ideal.map_mono (f := algebraMap (𝓞 K) loc) hIle hsub
      rwa [Ideal.map_pow, hmax] at h1
    have hϖw_mem : ϖw ∈ IsLocalRing.maximalIdeal loc := by
      rw [hϖw.maximalIdeal_eq]; exact Ideal.subset_span (Set.mem_singleton _)
    have hϖw_not_sq : ϖw ∉ IsLocalRing.maximalIdeal loc ^ 2 := by
      rw [hϖw.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rintro ⟨u, hu⟩
      have h1 : ϖw * (1 - ϖw * u) = 0 := by
        rw [mul_sub, mul_one, ← mul_assoc, ← sq, ← hu, sub_self]
      have h2 : 1 - ϖw * u = 0 := (mul_eq_zero.mp h1).resolve_left hϖw.ne_zero
      exact hϖw.not_isUnit (IsUnit.of_mul_eq_one u (by linear_combination -h2))
    have hπ_mem_loc : algebraMap (𝓞 K) loc π ∈ IsLocalRing.maximalIdeal loc := by
      have := Ideal.add_mem _ (Ideal.pow_le_self two_ne_zero hsub_sq) hϖw_mem
      simpa using this
    have hπ_not_sq_loc : algebraMap (𝓞 K) loc π ∉ IsLocalRing.maximalIdeal loc ^ 2 := by
      intro hmem
      have := Ideal.sub_mem _ hmem hsub_sq
      exact hϖw_not_sq (by simpa using this)
    have hπ_mem : π ∈ w.asIdeal := by
      by_contra hnot
      have hu : IsUnit (algebraMap (𝓞 K) loc π) :=
        IsLocalization.map_units loc (⟨π, hnot⟩ : w.asIdeal.primeCompl)
      exact IsLocalRing.notMem_maximalIdeal.mpr hu hπ_mem_loc
    have hπ_not_sq : π ∉ w.asIdeal ^ 2 := by
      intro hmem
      apply hπ_not_sq_loc
      rw [← hmax, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hmem
    rw [w.valuation_of_algebraMap]
    exact w.intValuation_eq_exp_neg_one_of_mem_of_notMem_sq hπ_mem hπ_not_sq
  refine ⟨π, ?_, ?_⟩
  · exact hval_at v ϖ hϖ (by simpa [x] using hπ v) Ideal.mul_le_left
  · exact hval_at v' ϖ' hϖ' (by simpa [x, hvv'.symm] using hπ v') Ideal.mul_le_right

private lemma local_square_integrator {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {π : 𝓞 K}
    (hπ : v.valuation K (algebraMap (𝓞 K) K π) = WithZero.exp (-1 : ℤ))
    {k : ℕ}
    (hk :
      let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero + 1 ≤ k)
    (x : K) :
    let c : K := (algebraMap (𝓞 K) K π) ^ (2 * k - 1) + (algebraMap (𝓞 K) K π * x) ^ (2 * k)
    c ≠ 0 ∧ (¬ IsSquare (algebraMap K (v.adicCompletion K) c) ↔ v.valuation K x ≤ 1) := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  dsimp only at hk
  set πK : K := algebraMap (𝓞 K) K π
  set c : K := πK ^ (2 * k - 1) + (πK * x) ^ (2 * k)
  have hk_pos : 1 ≤ k := Nat.le_trans (Nat.le_add_left 1 _) hk
  have hπ_val : v.valuation K πK = WithZero.exp (-1 : ℤ) := hπ
  have h1_val : v.valuation K (πK ^ (2 * k - 1)) = WithZero.exp (-(2 * k - 1 : ℤ)) := by
    rw [map_pow, hπ_val, ← WithZero.exp_nsmul, nsmul_eq_mul]
    congr 1; omega
  by_cases hx : v.valuation K x ≤ 1
  · have h2_val : v.valuation K ((πK * x) ^ (2 * k)) < v.valuation K (πK ^ (2 * k - 1)) := by
      rw [map_pow, map_mul, hπ_val, h1_val]
      calc (WithZero.exp (-1 : ℤ) * v.valuation K x) ^ (2 * k)
          ≤ (WithZero.exp (-1 : ℤ) * 1) ^ (2 * k) := by gcongr
        _ = WithZero.exp (-(2 * k : ℤ)) := by
            rw [mul_one, ← WithZero.exp_nsmul, nsmul_eq_mul]; congr 1; omega
        _ < WithZero.exp (-(2 * k - 1 : ℤ)) := by
            rw [WithZero.exp_lt_exp]; omega
    have hc_val : v.valuation K c = WithZero.exp (-(2 * k - 1 : ℤ)) := by
      rw [show c = πK ^ (2 * k - 1) + (πK * x) ^ (2 * k) from rfl,
        Valuation.map_add_eq_of_lt_left _ h2_val, h1_val]
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hc_val
      exact WithZero.exp_ne_zero hc_val.symm
    have hodd : ¬ Even (-(2 * k - 1 : ℤ)) := by
      rw [even_neg, Int.not_even_iff_odd]
      refine ⟨(k : ℤ) - 1, ?_⟩
      omega
    have hnsq : ¬ IsSquare (algebraMap K (v.adicCompletion K) c) :=
      v.not_isSquare_adicCompletion_of_valuation_eq_exp_of_not_even c _ hodd hc_val
    exact ⟨hc_ne, by simp [hnsq, hx]⟩
  · push Not at hx
    have hx_ne : v.valuation K x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hx_ne
    have hm_exp : (m : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd m) := rfl
    have hm_pos : (1 : ℤ) ≤ Multiplicative.toAdd m := by
      have h1 : (WithZero.exp (0 : ℤ) : WithZero (Multiplicative ℤ)) <
          WithZero.exp (Multiplicative.toAdd m) := by
        rw [WithZero.exp_zero, ← hm_exp, hm]
        exact hx
      have h2 : (0 : ℤ) < Multiplicative.toAdd m := WithZero.exp_lt_exp.mp h1
      omega
    have hπx_ge : (1 : WithZero (Multiplicative ℤ)) ≤ v.valuation K (πK * x) := by
      rw [map_mul, hπ_val, ← hm, hm_exp, ← WithZero.exp_zero, ← WithZero.exp_add,
        WithZero.exp_le_exp]
      omega
    have h2_ge : (1 : WithZero (Multiplicative ℤ)) ≤ v.valuation K ((πK * x) ^ (2 * k)) := by
      rw [map_pow]; exact one_le_pow₀ hπx_ge
    have h1_lt : v.valuation K (πK ^ (2 * k - 1)) < 1 := by
      rw [h1_val, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    have h1_lt_2 : v.valuation K (πK ^ (2 * k - 1)) < v.valuation K ((πK * x) ^ (2 * k)) :=
      lt_of_lt_of_le h1_lt h2_ge
    have hc_val : v.valuation K c = v.valuation K ((πK * x) ^ (2 * k)) := by
      rw [show c = πK ^ (2 * k - 1) + (πK * x) ^ (2 * k) from rfl,
        Valuation.map_add_eq_of_lt_right _ h1_lt_2]
    have hπx_ne : πK * x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hπx_ge
      exact not_lt_of_ge hπx_ge zero_lt_one
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hc_val
      have : (1 : WithZero (Multiplicative ℤ)) ≤ 0 := hc_val ▸ h2_ge
      exact not_lt_of_ge this zero_lt_one
    have hsq : IsSquare (algebraMap K (v.adicCompletion K) c) := by
      set uK : K := c / (πK * x) ^ (2 * k)
      have huK_ne : uK ≠ 0 := div_ne_zero hc_ne (pow_ne_zero _ hπx_ne)
      have h2_pos : 0 < v.valuation K ((πK * x) ^ (2 * k)) := lt_of_lt_of_le zero_lt_one h2_ge
      have huK_val : v.valuation K uK = 1 := by
        simp only [uK, map_div₀, hc_val]
        exact div_self (ne_of_gt h2_pos)
      have huK_sub : uK - 1 = πK ^ (2 * k - 1) / (πK * x) ^ (2 * k) := by
        simp only [uK, c]
        field_simp [pow_ne_zero (2 * k) hπx_ne]
        ring
      set d2 : ℕ := TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero
      have huK_sub_val : v.valuation K (uK - 1) ≤ WithZero.exp (-(2 * d2 + 1 : ℤ)) := by
        rw [huK_sub, map_div₀, h1_val]
        have hdiv : WithZero.exp (-(2 * k - 1 : ℤ)) / v.valuation K ((πK * x) ^ (2 * k)) ≤
            WithZero.exp (-(2 * k - 1 : ℤ)) := by
          rw [div_le_iff₀ h2_pos]
          exact le_mul_of_one_le_right' h2_ge
        refine hdiv.trans ?_
        rw [WithZero.exp_le_exp]
        omega
      let u : (v.adicCompletion K)ˣ :=
        Units.mk0 (algebraMap K (v.adicCompletion K) uK)
          ((map_ne_zero (algebraMap K (v.adicCompletion K))).mpr huK_ne)
      have hu_mem : u ∈ TauCeti.unitFiltration (v.adicCompletion K) (2 * d2 + 1) := by
        rw [v.mem_unitFiltration_adicCompletion_iff]
        refine ⟨?_, ?_⟩
        · change Valued.v (algebraMap K (v.adicCompletion K) uK) = 1
          rw [v.algebraMap_adicCompletion (K := K), Function.comp_apply,
            v.valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply]
          exact huK_val
        · have hsub_eq : (u : v.adicCompletion K) - 1 =
              algebraMap K (v.adicCompletion K) (uK - 1) := by
            simp [u, map_sub, map_one]
          rw [hsub_eq, v.algebraMap_adicCompletion (K := K), Function.comp_apply,
            v.valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply]
          exact huK_sub_val
      have hu_sq_unit : u ∈ (powMonoidHom 2 :
          (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range :=
        TauCeti.unitFiltration_le_range_powMonoidHom_two
          (K := v.adicCompletion K) two_ne_zero hu_mem
      obtain ⟨w, hw⟩ := hu_sq_unit
      refine ⟨algebraMap K (v.adicCompletion K) ((πK * x) ^ k) * (w : v.adicCompletion K), ?_⟩
      have hw' : (w : v.adicCompletion K) * (w : v.adicCompletion K) =
          algebraMap K (v.adicCompletion K) uK := by
        have := congrArg Units.val hw
        simpa [powMonoidHom_apply, sq, u] using this
      have hc_eq : c = (πK * x) ^ (2 * k) * uK := by
        simp only [uK]; exact (mul_div_cancel₀ c (pow_ne_zero (2 * k) hπx_ne)).symm
      rw [hc_eq, map_mul, ← hw']
      have hpow : (πK * x) ^ (2 * k) = (πK * x) ^ k * (πK * x) ^ k := by
        rw [← pow_add, two_mul]
      rw [hpow, map_mul]
      ring
    exact ⟨hc_ne, by simp [hsq, not_le_of_gt hx]⟩

/-! ### 4. Primitive Integer Element, `Aut(K)`-Closure, and Parameter Elimination -/

/-- Given an integral primitive element `θ` of `K` and any `u ∈ 𝓞 K`, there exist a positive
integer `N : ℕ` and an integer polynomial `g : Polynomial ℤ` such that `N * u = g(θ)` in `K`. -/
theorem exists_nat_mul_eq_poly_eval {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) (u : 𝓞 K) :
    ∃ (N : ℕ) (g : Polynomial ℤ), 0 < N ∧
      (N : K) * (u : K) = Polynomial.eval₂ (Int.castRingHom K) (θ.val : K) g := by
  have hmem : (θ.index : 𝓞 K) * u ∈ θ.adjoin := by
    rw [← θ.nsmul_mkQ_eq_zero_iff, θ.index_def]
    obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard (θ.adjoin.toSubmodule.mkQ u : θ.Quotient)
    rw [hk, mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero, smul_zero]
  obtain ⟨g, hg⟩ := (θ.mem_adjoin_iff _).mp hmem
  refine ⟨θ.index, g, θ.index_pos, ?_⟩
  have hK := congrArg (algebraMap (𝓞 K) K) hg.symm
  rw [map_mul, map_natCast, Polynomial.aeval_def, Polynomial.hom_eval₂] at hK
  have hcomp : (algebraMap (𝓞 K) K).comp (algebraMap ℤ (𝓞 K)) = Int.castRingHom K :=
    RingHom.ext_int _ _
  rw [hcomp] at hK
  exact hK

/-- Any root `θ' ∈ K` of `minpoly ℤ θ.val` (where `θ` is an integral primitive element of `K`) is
the image `τ θ` under a `ℚ`-algebra automorphism `τ : K ≃ₐ[ℚ] K`. -/
theorem exists_algEquiv_of_minpoly_root {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K)
    {θ' : K} (hroot : Polynomial.eval₂ (Int.castRingHom K) θ' (minpoly ℤ θ.val) = 0) :
    ∃ τ : K ≃ₐ[ℚ] K, τ (θ.val : K) = θ' := by
  have hmin_eq : minpoly ℤ (θ.val : K) = minpoly ℤ θ.val :=
    minpoly.algebraMap_eq (IsFractionRing.injective (𝓞 K) K) θ.val
  have hmin : (minpoly ℤ θ.val).map (algebraMap ℤ ℚ) = minpoly ℚ (θ.val : K) := by
    rw [← hmin_eq]
    exact (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.val.property).symm
  have hroot_Q : Polynomial.aeval θ' (minpoly ℚ (θ.val : K)) = 0 := by
    rw [← hmin, Polynomial.aeval_map_algebraMap]
    simpa [Polynomial.aeval_def] using hroot
  have hroot_pb : Polynomial.aeval θ' (minpoly ℚ θ.powerBasis.gen) = 0 := by
    rwa [θ.powerBasis_gen]
  let f : K →ₐ[ℚ] K := θ.powerBasis.lift θ' hroot_pb
  have hbij : Function.Bijective f := by
    have hinj : Function.Injective f := f.injective
    exact ⟨hinj, LinearMap.surjective_of_injective (f := f.toLinearMap) hinj⟩
  refine ⟨AlgEquiv.ofBijective f hbij, ?_⟩
  change f (θ.val : K) = θ'
  rw [← θ.powerBasis_gen]
  exact θ.powerBasis.lift_gen θ' hroot_pb

private lemma pfister_sInteger_iff_field {K : Type*} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} {a b c : S.integer K} :
    (∃ y₁ y₂ y₃ t : S.integer K, t ≠ 0 ∧
        a * y₁ ^ 2 + b * y₂ ^ 2 - a * b * y₃ ^ 2 = c * t ^ 2) ↔
      ∃ y₁ y₂ y₃ : K,
        (a : K) * y₁ ^ 2 + (b : K) * y₂ ^ 2 - (a : K) * (b : K) * y₃ ^ 2 = (c : K) := by
  constructor
  · rintro ⟨y₁, y₂, y₃, t, ht, heq⟩
    have htK : (t : K) ≠ 0 := fun h0 => ht (Subtype.ext h0)
    have heqK : (a : K) * (y₁ : K) ^ 2 + (b : K) * (y₂ : K) ^ 2 -
        (a : K) * (b : K) * (y₃ : K) ^ 2 = (c : K) * (t : K) ^ 2 := by
      have := congrArg (Subtype.val : S.integer K → K) heq
      simpa using this
    refine ⟨(y₁ : K) / (t : K), (y₂ : K) / (t : K), (y₃ : K) / (t : K), ?_⟩
    field_simp [htK]
    linear_combination heqK
  · rintro ⟨y₁, y₂, y₃, heq⟩
    obtain ⟨r₁, s₁, hs₁, h₁⟩ := IsFractionRing.div_surjective (A := 𝓞 K) y₁
    obtain ⟨r₂, s₂, hs₂, h₂⟩ := IsFractionRing.div_surjective (A := 𝓞 K) y₂
    obtain ⟨r₃, s₃, hs₃, h₃⟩ := IsFractionRing.div_surjective (A := 𝓞 K) y₃
    let t₀ : 𝓞 K := s₁ * s₂ * s₃
    have ht₀_ne : t₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (nonZeroDivisors.ne_zero hs₁) (nonZeroDivisors.ne_zero hs₂))
        (nonZeroDivisors.ne_zero hs₃)
    have hs₁K : (s₁ : K) ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mpr
        (nonZeroDivisors.ne_zero hs₁)
    have hs₂K : (s₂ : K) ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mpr
        (nonZeroDivisors.ne_zero hs₂)
    have hs₃K : (s₃ : K) ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)).mpr
        (nonZeroDivisors.ne_zero hs₃)
    refine ⟨algebraMap (𝓞 K) (S.integer K) (r₁ * s₂ * s₃),
      algebraMap (𝓞 K) (S.integer K) (s₁ * r₂ * s₃),
      algebraMap (𝓞 K) (S.integer K) (s₁ * s₂ * r₃),
      algebraMap (𝓞 K) (S.integer K) t₀, ?_, Subtype.ext ?_⟩
    · intro h0
      apply ht₀_ne
      apply IsFractionRing.injective (𝓞 K) K
      have := congrArg (Subtype.val : S.integer K → K) h0
      simpa using this
    · change (a : K) * (algebraMap (𝓞 K) K (r₁ * s₂ * s₃)) ^ 2 +
        (b : K) * (algebraMap (𝓞 K) K (s₁ * r₂ * s₃)) ^ 2 -
        (a : K) * (b : K) * (algebraMap (𝓞 K) K (s₁ * s₂ * r₃)) ^ 2 =
        (c : K) * (algebraMap (𝓞 K) K (s₁ * s₂ * s₃)) ^ 2
      rw [← h₁, ← h₂, ← h₃] at heq
      simp only [map_mul]
      field_simp [hs₁K, hs₂K, hs₃K] at heq
      linear_combination heq

private noncomputable def algEquivInteger {K : Type*} [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) (τ : K ≃ₐ[ℚ] K) (θ : 𝓞 K) : S.integer K :=
  algebraMap (𝓞 K) (S.integer K) (RingOfIntegers.mapRingEquiv τ.toRingEquiv θ)

open scoped Pointwise in
/-- For any number field `K` and any finite set `S` of finite places of `K`, the subring of
integers `Set.range (algebraMap (𝓞 K) (S.integer K))` is parameter-free positive-existentially
definable in `(S.integer K, Language.ring)`. -/
theorem posExistDefinable₁_ringOfIntegers_in_sInteger {K : Type*} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    [FirstOrder.Ring.CompatibleRing (S.integer K)] :
    (∅ : Set (S.integer K)).PosExistDefinable₁ Language.ring
      (Set.range (algebraMap (𝓞 K) (S.integer K))) := by
  classical
  have hfin_aut : Finite (K ≃ₐ[ℚ] K) := Finite.of_injective AlgEquiv.toAlgHom fun _ _ h => by
    ext x; exact AlgHom.congr_fun h x
  let _ : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite (K ≃ₐ[ℚ] K)
  let S_full : Finset (HeightOneSpectrum (𝓞 K)) :=
    Finset.univ.biUnion fun σ : K ≃ₐ[ℚ] K => hS.toFinset.image (σ • ·)
  have hval_smul : ∀ (σ : K ≃ₐ[ℚ] K) (v : HeightOneSpectrum (𝓞 K)) (y : K),
      (σ • v).valuation K (σ y) = v.valuation K y := fun σ v y => by
    rw [← HeightOneSpectrum.equivOfRingEquiv_mapRingEquiv_toRingEquiv]
    exact σ.toRingEquiv.valuation_equivOfRingEquiv v y
  have hS_sub : ∀ v ∈ S, v ∈ S_full := fun v hv =>
    Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨v, hS.mem_toFinset.mpr hv, one_smul _ v⟩⟩
  have hS_full_inv : ∀ (σ : K ≃ₐ[ℚ] K) (v : HeightOneSpectrum (𝓞 K)),
      v ∈ S_full ↔ σ • v ∈ S_full := by
    have hact_mem : ∀ (σ : K ≃ₐ[ℚ] K) {v : HeightOneSpectrum (𝓞 K)},
        v ∈ S_full → σ • v ∈ S_full := by
      intro σ v hv
      obtain ⟨τ, _, hτ⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hτ
      exact Finset.mem_biUnion.mpr ⟨σ * τ, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨w, hw, mul_smul σ τ w⟩⟩
    intro σ v
    exact ⟨hact_mem σ, fun h => by simpa using hact_mem σ⁻¹ h⟩
  obtain ⟨v', hv'_not⟩ := exists_heightOneSpectrum_not_mem_finset S_full
  obtain ⟨θ⟩ := (inferInstance : Nonempty (TauCeti.NumberField.IntegralPrimitiveElement K))
  let ev (t : S.integer K) (p : Polynomial ℤ) : S.integer K :=
    Polynomial.eval₂ (Int.castRingHom (S.integer K)) t p
  have hval_ev : ∀ (t : S.integer K) (p : Polynomial ℤ),
      ((ev t p : S.integer K) : K) = Polynomial.eval₂ (Int.castRingHom K) (t : K) p := fun t p => by
    change (S.integer K).val.toRingHom (Polynomial.eval₂ (Int.castRingHom (S.integer K)) t p) = _
    rw [Polynomial.hom_eval₂]
    rfl
  have hdata : ∀ v : S_full,
      ∃ (ga gb gπ : Polynomial ℤ) (Nπ k : ℕ),
        ∀ (x : S.integer K) (τ : K ≃ₐ[ℚ] K),
          (∃ y₁ y₂ y₃ t : S.integer K, t ≠ 0 ∧
            ev (algEquivInteger S τ θ.val) ga * y₁ ^ 2 +
              ev (algEquivInteger S τ θ.val) gb * y₂ ^ 2 -
              ev (algEquivInteger S τ θ.val) ga * ev (algEquivInteger S τ θ.val) gb * y₃ ^ 2 =
            ((Nπ : S.integer K) * (ev (algEquivInteger S τ θ.val) gπ) ^ (2 * k - 1) +
              (ev (algEquivInteger S τ θ.val) gπ * x) ^ (2 * k)) * t ^ 2) ↔
            (τ • v.val).valuation K (x : K) ≤ 1 := by
    intro ⟨v, hv⟩
    have hvv' : v ≠ v' := fun h => hv'_not (h ▸ hv)
    obtain ⟨a, b, _, _, hpf⟩ := exists_pfister_repr_iff_not_isSquare hvv'
    obtain ⟨π, hπv, hπv'⟩ := exists_simultaneous_uniformizer hvv'
    obtain ⟨Na, ga₀, hNa_pos, hga₀⟩ := exists_nat_mul_eq_poly_eval θ a
    obtain ⟨Nb, gb₀, hNb_pos, hgb₀⟩ := exists_nat_mul_eq_poly_eval θ b
    obtain ⟨Nπ, gπ, hNπ_pos, hgπ⟩ := exists_nat_mul_eq_poly_eval θ π
    let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    let _ : Finite (𝓞 K ⧸ v'.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v'.ne_bot
    let k : ℕ := max (TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero)
      (TauCeti.natCastValuation (v'.adicCompletion K) 2 two_ne_zero) + 1
    let ga : Polynomial ℤ := Polynomial.C (Na : ℤ) * ga₀
    let gb : Polynomial ℤ := Polynomial.C (Nb : ℤ) * gb₀
    refine ⟨ga, gb, gπ, Nπ, k, fun x τ => ?_⟩
    rw [pfister_sInteger_iff_field]
    let θτ : S.integer K := algEquivInteger S τ θ.val
    have hθτ_val : (θτ : K) = τ (θ.val : K) := rfl
    have heval_poly : ∀ (p : Polynomial ℤ),
        ((ev θτ p : S.integer K) : K) =
          τ (Polynomial.eval₂ (Int.castRingHom K) (θ.val : K) p) := by
      intro p
      have h1 : ((ev θτ p : S.integer K) : K) =
          Polynomial.eval₂ (Int.castRingHom K) (τ (θ.val : K)) p := by
        rw [hval_ev, hθτ_val]
      have h2 : τ (Polynomial.eval₂ (Int.castRingHom K) (θ.val : K) p) =
          Polynomial.eval₂ (Int.castRingHom K) (τ (θ.val : K)) p := by
        change τ.toRingHom (Polynomial.eval₂ (Int.castRingHom K) (θ.val : K) p) = _
        rw [Polynomial.hom_eval₂]
        have hcomp : τ.toRingHom.comp (Int.castRingHom K) = Int.castRingHom K := by
          ext; simp
        rw [hcomp]
        rfl
      rw [h1, h2]
    have hga_val : Polynomial.eval₂ (Int.castRingHom K) (θ.val : K) ga =
        (Na : K) ^ 2 * (a : K) := by
      simp only [ga, Polynomial.eval₂_mul, Polynomial.eval₂_C]
      rw [eq_intCast, Int.cast_natCast, ← hga₀]
      ring
    have hgb_val : Polynomial.eval₂ (Int.castRingHom K) (θ.val : K) gb =
        (Nb : K) ^ 2 * (b : K) := by
      simp only [gb, Polynomial.eval₂_mul, Polynomial.eval₂_C]
      rw [eq_intCast, Int.cast_natCast, ← hgb₀]
      ring
    have hk_pos : 1 ≤ k := Nat.le_add_left 1 _
    set x' : K := τ.symm (x : K)
    set c₀ : K := (algebraMap (𝓞 K) K π) ^ (2 * k - 1) + (algebraMap (𝓞 K) K π * x') ^ (2 * k)
    have hc_scaled :
        (Nπ : K) * (Polynomial.eval₂ (Int.castRingHom K) (θ.val : K) gπ) ^ (2 * k - 1) +
          (Polynomial.eval₂ (Int.castRingHom K) (θ.val : K) gπ * x') ^ (2 * k) =
        (Nπ : K) ^ (2 * k) * c₀ := by
      rw [← hgπ]
      have hpow : (Nπ : K) * (Nπ : K) ^ (2 * k - 1) = (Nπ : K) ^ (2 * k) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h1 : ((Nπ : K) * (π : K)) ^ (2 * k - 1) =
          (Nπ : K) ^ (2 * k - 1) * (π : K) ^ (2 * k - 1) := mul_pow _ _ _
      have h2 : ((Nπ : K) * (π : K) * x') ^ (2 * k) =
          (Nπ : K) ^ (2 * k) * ((π : K) * x') ^ (2 * k) := by
        rw [mul_assoc, mul_pow]
      rw [h1, h2]
      calc (Nπ : K) * ((Nπ : K) ^ (2 * k - 1) * (π : K) ^ (2 * k - 1)) +
            (Nπ : K) ^ (2 * k) * ((π : K) * x') ^ (2 * k)
          = ((Nπ : K) * (Nπ : K) ^ (2 * k - 1)) * (π : K) ^ (2 * k - 1) +
            (Nπ : K) ^ (2 * k) * ((π : K) * x') ^ (2 * k) := by ring
        _ = (Nπ : K) ^ (2 * k) * ((π : K) ^ (2 * k - 1) + ((π : K) * x') ^ (2 * k)) := by
            rw [hpow]; ring
    have htransport :
        (∃ y₁ y₂ y₃ : K,
          ((ev θτ ga : S.integer K) : K) * y₁ ^ 2 + ((ev θτ gb : S.integer K) : K) * y₂ ^ 2 -
            ((ev θτ ga : S.integer K) : K) * ((ev θτ gb : S.integer K) : K) * y₃ ^ 2 =
          (((Nπ : S.integer K) * (ev θτ gπ) ^ (2 * k - 1) +
            (ev θτ gπ * x) ^ (2 * k) : S.integer K) : K)) ↔
        (∃ y₁ y₂ y₃ : K,
          (a : K) * y₁ ^ 2 + (b : K) * y₂ ^ 2 - (a : K) * (b : K) * y₃ ^ 2 = c₀) := by
      have hNaK : (Na : K) ≠ 0 := Nat.cast_ne_zero.mpr hNa_pos.ne'
      have hNbK : (Nb : K) ≠ 0 := Nat.cast_ne_zero.mpr hNb_pos.ne'
      have hNπK : (Nπ : K) ≠ 0 := Nat.cast_ne_zero.mpr hNπ_pos.ne'
      have hrhs_eq :
          (((Nπ : S.integer K) * (ev θτ gπ) ^ (2 * k - 1) +
            (ev θτ gπ * x) ^ (2 * k) : S.integer K) : K) =
          τ ((Nπ : K) ^ (2 * k) * c₀) := by
        have hτc := congrArg τ hc_scaled
        simp only [map_add, map_mul, map_pow, map_natCast] at hτc
        have hx'_app : τ x' = (x : K) := τ.apply_symm_apply (x : K)
        rw [hx'_app] at hτc
        change (S.integer K).val ((Nπ : S.integer K) * (ev θτ gπ) ^ (2 * k - 1) +
          (ev θτ gπ * x) ^ (2 * k)) = _
        simp only [map_add, map_mul, map_pow, map_natCast]
        change (Nπ : K) * ((ev θτ gπ : S.integer K) : K) ^ (2 * k - 1) +
          (((ev θτ gπ : S.integer K) : K) * (x : K)) ^ (2 * k) = _
        rw [heval_poly, hτc]
      simp only [heval_poly, hga_val, hgb_val, hrhs_eq]
      constructor
      · rintro ⟨y₁, y₂, y₃, hy⟩
        have hy' := congrArg τ.symm hy
        simp only [map_sub, map_add, map_mul, map_pow, AlgEquiv.symm_apply_apply] at hy'
        refine ⟨(Na : K) * τ.symm y₁ / (Nπ : K) ^ k, (Nb : K) * τ.symm y₂ / (Nπ : K) ^ k,
          (Na : K) * (Nb : K) * τ.symm y₃ / (Nπ : K) ^ k, ?_⟩
        have hpow : ((Nπ : K) ^ k) ^ 2 = (Nπ : K) ^ (2 * k) := by rw [← pow_mul, mul_comm]
        field_simp [pow_ne_zero k hNπK]
        rw [hpow]
        linear_combination hy'
      · rintro ⟨y₁, y₂, y₃, hy⟩
        refine ⟨τ ((Nπ : K) ^ k * y₁ / (Na : K)), τ ((Nπ : K) ^ k * y₂ / (Nb : K)),
          τ ((Nπ : K) ^ k * y₃ / ((Na : K) * (Nb : K))), ?_⟩
        have hpow : ((Nπ : K) ^ k) ^ 2 = (Nπ : K) ^ (2 * k) := by rw [← pow_mul, mul_comm]
        rw [← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
          ← map_add, ← map_sub]
        congr 1
        field_simp [hNaK, hNbK]
        rw [← hpow]
        linear_combination (Nπ : K) ^ k * (Nπ : K) ^ k * hy
    rw [htransport]
    have hkv : TauCeti.natCastValuation (v.adicCompletion K) 2 two_ne_zero + 1 ≤ k :=
      Nat.add_le_add_right (le_max_left _ _) 1
    have hkv' : TauCeti.natCastValuation (v'.adicCompletion K) 2 two_ne_zero + 1 ≤ k :=
      Nat.add_le_add_right (le_max_right _ _) 1
    have hloc_v := local_square_integrator v hπv hkv x'
    have hloc_v' := local_square_integrator v' hπv' hkv' x'
    rw [hpf hloc_v.1, hloc_v.2, hloc_v'.2]
    have hx'_v' : v'.valuation K x' ≤ 1 := by
      have hact_eq : v'.valuation K x' = (τ • v').valuation K (x : K) := by
        simpa [x'] using (hval_smul τ v' x').symm
      rw [hact_eq]
      have hv'_not_S : τ • v' ∉ S := fun hmem =>
        hv'_not ((hS_full_inv τ v').mpr (hS_sub _ hmem))
      exact x.property (τ • v') hv'_not_S
    have hx'_v : v.valuation K x' = (τ • v).valuation K (x : K) := by
      simpa [x'] using (hval_smul τ v x').symm
    rw [hx'_v]
    simp [hx'_v']
  choose ga gb gπ Nπ k hk_iff using hdata
  have hne0 := posExistDefinable₁_ne_zero_sInteger (K := K) hS
  have hmin_def : (∅ : Set (S.integer K)).PosExistDefinable Language.ring
      {w : (Fin 1 ⊕ Unit) → S.integer K | ev (w (.inr ())) (minpoly ℤ θ.val) = 0} :=
    (empty_posExistDefinable₁_polynomial_eq (R := S.integer K)
      (minpoly ℤ θ.val)).preimage_comp (fun _ : Fin 1 => Sum.inr ())
  have hclause_def : ∀ v : S_full,
      (∅ : Set (S.integer K)).PosExistDefinable Language.ring
        {w : (Fin 1 ⊕ Unit) → S.integer K |
          ∃ y₁ y₂ y₃ t : S.integer K, t ≠ 0 ∧
            ev (w (.inr ())) (ga v) * y₁ ^ 2 + ev (w (.inr ())) (gb v) * y₂ ^ 2 -
              ev (w (.inr ())) (ga v) * ev (w (.inr ())) (gb v) * y₃ ^ 2 =
            ((Nπ v : S.integer K) * (ev (w (.inr ())) (gπ v)) ^ (2 * k v - 1) +
              (ev (w (.inr ())) (gπ v) * w (.inl 0)) ^ (2 * k v)) * t ^ 2} := by
    intro v
    let Xθ : MvPolynomial ((Fin 1 ⊕ Unit) ⊕ Fin 4) ℤ := MvPolynomial.X (.inl (.inr ()))
    let Xx : MvPolynomial ((Fin 1 ⊕ Unit) ⊕ Fin 4) ℤ := MvPolynomial.X (.inl (.inl 0))
    let Xy₁ : MvPolynomial ((Fin 1 ⊕ Unit) ⊕ Fin 4) ℤ := MvPolynomial.X (.inr 0)
    let Xy₂ : MvPolynomial ((Fin 1 ⊕ Unit) ⊕ Fin 4) ℤ := MvPolynomial.X (.inr 1)
    let Xy₃ : MvPolynomial ((Fin 1 ⊕ Unit) ⊕ Fin 4) ℤ := MvPolynomial.X (.inr 2)
    let Xt : MvPolynomial ((Fin 1 ⊕ Unit) ⊕ Fin 4) ℤ := MvPolynomial.X (.inr 3)
    let pa := Polynomial.eval₂ MvPolynomial.C Xθ (ga v)
    let pb := Polynomial.eval₂ MvPolynomial.C Xθ (gb v)
    let pπ := Polynomial.eval₂ MvPolynomial.C Xθ (gπ v)
    let poly : MvPolynomial ((Fin 1 ⊕ Unit) ⊕ Fin 4) ℤ :=
      pa * Xy₁ ^ 2 + pb * Xy₂ ^ 2 - pa * pb * Xy₃ ^ 2 -
        ((Nπ v : MvPolynomial _ ℤ) * pπ ^ (2 * k v - 1) + (pπ * Xx) ^ (2 * k v)) * Xt ^ 2
    have heq_def := empty_posExistDefinable_mvPolynomial_eq
      (R := S.integer K) poly
    have ht_def : (∅ : Set (S.integer K)).PosExistDefinable Language.ring
        {u : ((Fin 1 ⊕ Unit) ⊕ Fin 4) → S.integer K | u (.inr 3) ≠ 0} :=
      hne0.preimage_comp (fun _ : Fin 1 => Sum.inr 3)
    refine ((ht_def.inter heq_def).exists_of_finite).congr ?_
    have heval_lift : ∀ (p : Polynomial ℤ) (u : ((Fin 1 ⊕ Unit) ⊕ Fin 4) → S.integer K),
        MvPolynomial.eval₂Hom (Int.castRingHom (S.integer K)) u
          (Polynomial.eval₂ MvPolynomial.C Xθ p) = ev (u (.inl (.inr ()))) p := by
      intro p u
      rw [Polynomial.hom_eval₂]
      congr 1
      · ext; simp
      · simp [Xθ]
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    have heval_poly : ∀ u : Fin 4 → S.integer K,
        MvPolynomial.eval₂ (Int.castRingHom (S.integer K)) (Sum.elim w u) poly = 0 ↔
          ev (w (.inr ())) (ga v) * u 0 ^ 2 + ev (w (.inr ())) (gb v) * u 1 ^ 2 -
            ev (w (.inr ())) (ga v) * ev (w (.inr ())) (gb v) * u 2 ^ 2 =
          ((Nπ v : S.integer K) * (ev (w (.inr ())) (gπ v)) ^ (2 * k v - 1) +
            (ev (w (.inr ())) (gπ v) * w (.inl 0)) ^ (2 * k v)) * u 3 ^ 2 := fun u => by
      change MvPolynomial.eval₂Hom (Int.castRingHom (S.integer K)) (Sum.elim w u) poly = 0 ↔ _
      simp only [poly, pa, pb, pπ, map_sub, map_add, map_mul, map_pow, map_natCast,
        heval_lift, Xx, Xy₁, Xy₂, Xy₃, Xt, MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr,
        sub_eq_zero]
    simp_rw [heval_poly, Sum.elim_inr]
    constructor
    · rintro ⟨u, hut, hueq⟩
      exact ⟨u 0, u 1, u 2, u 3, hut, hueq⟩
    · rintro ⟨y₁, y₂, y₃, t, ht, heq⟩
      exact ⟨![y₁, y₂, y₃, t], ht, heq⟩
  have hall_def := (hmin_def.inter
    (Set.posExistDefinable_biInter_finset (fun v : S_full => hclause_def v)
      Finset.univ)).exists_of_finite
  refine hall_def.congr ?_
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ, true_implies,
    Sum.elim_inl, Sum.elim_inr, Set.mem_range]
  set x : S.integer K := w 0
  constructor
  · rintro ⟨u, hroot, hclauses⟩
    have hrootK :
        Polynomial.eval₂ (Int.castRingHom K) ((u () : S.integer K) : K) (minpoly ℤ θ.val) = 0 := by
      have := congrArg (Subtype.val : S.integer K → K) hroot
      simpa [hval_ev] using this
    obtain ⟨τ, hτ⟩ := exists_algEquiv_of_minpoly_root θ hrootK
    have hu_eq : u () = algEquivInteger S τ θ.val := Subtype.ext hτ.symm
    have hval_all : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (x : K) ≤ 1 := by
      intro v
      by_cases hv : v ∈ S_full
      · let v₀ : HeightOneSpectrum (𝓞 K) := τ⁻¹ • v
        have hv₀ : v₀ ∈ S_full := (hS_full_inv τ v₀).mpr (by simpa [v₀] using hv)
        have hcl := hclauses ⟨v₀, hv₀⟩
        rw [hu_eq] at hcl
        have hle := (hk_iff ⟨v₀, hv₀⟩ x τ).mp hcl
        simpa [v₀] using hle
      · exact x.property v fun hmem => hv (hS_sub v hmem)
    have hx_int : (x : K) ∈ (⊥ : Subalgebra (𝓞 K) K) := by
      rw [← IsDedekindDomain.integer_empty (R := 𝓞 K) (K := K)]
      exact fun v _ => hval_all v
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hx_int
    exact ⟨r, Subtype.ext hr⟩
  · rintro ⟨r, hr⟩
    refine ⟨fun _ => algebraMap (𝓞 K) (S.integer K) θ.val, ?_, fun v => ?_⟩
    · apply Subtype.ext
      rw [hval_ev]
      have hmin0 : Polynomial.eval₂ (Int.castRingHom (𝓞 K)) θ.val (minpoly ℤ θ.val) = 0 :=
        minpoly.aeval ℤ θ.val
      have hmap0 := congrArg (algebraMap (𝓞 K) K) hmin0
      rw [Polynomial.hom_eval₂, map_zero] at hmap0
      have hcomp : (algebraMap (𝓞 K) K).comp (Int.castRingHom (𝓞 K)) = Int.castRingHom K := by
        ext; simp
      rw [hcomp] at hmap0
      exact hmap0
    · have hθ_eq : algebraMap (𝓞 K) (S.integer K) θ.val = algEquivInteger S 1 θ.val :=
        Subtype.ext rfl
      rw [hθ_eq, hk_iff v x 1]
      have hx_val : (x : K) = algebraMap (𝓞 K) K r := congrArg Subtype.val hr.symm
      rw [hx_val]
      exact (1 • v.val).valuation_le_one r

/-- **Transfer of integer definability from `𝓞 K` to `S.integer K`**: for any number field `K`
and any finite set `S` of finite places of `K`, if `ℤ` is parameter-free positive-existentially
definable in `𝓞 K`, then `ℤ` is parameter-free positive-existentially definable in
`S.integer K`. -/
theorem posExistDefinable₁_int_sInteger_of_ringOfIntegers {K : Type*} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    [FirstOrder.Ring.CompatibleRing (S.integer K)]
    (hO : let _ := FirstOrder.Ring.compatibleRingOfRing (𝓞 K)
      (∅ : Set (𝓞 K)).PosExistDefinable₁ Language.ring (Set.range (Int.cast : ℤ → 𝓞 K))) :
    (∅ : Set (S.integer K)).PosExistDefinable₁ Language.ring
      (Set.range (Int.cast : ℤ → S.integer K)) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing (𝓞 K)
  have hf_inj : Function.Injective (algebraMap (𝓞 K) (S.integer K)) := by
    intro a b hab
    apply IsFractionRing.injective (𝓞 K) K
    exact congrArg (Subtype.val : S.integer K → K) hab
  have htrans := empty_posExistDefinable₁_subring_transfer hf_inj
    (posExistDefinable₁_ringOfIntegers_in_sInteger hS) hO
  refine htrans.congr ?_
  ext x
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, map_intCast (algebraMap (𝓞 K) (S.integer K)) n⟩
  · rintro ⟨n, rfl⟩
    exact ⟨(n : 𝓞 K), ⟨n, rfl⟩, map_intCast (algebraMap (𝓞 K) (S.integer K)) n⟩

end PaperLib.Shlapentokh
