module

public import PaperLib.Combinatorics.Enumerative.QuasiPolynomial
public import Mathlib.Algebra.Ring.Periodic

import Mathlib.Data.Nat.Periodic

/-!
# Quasi-Polynomial Degree Theory

Degree-bounded and exact-degree quasi-polynomials and eventual quasi-polynomials over general
semirings, rings, and characteristic-zero integral domains, periodic-coefficient expansions, and the
rational polynomial sandwich criterion.

## Main declarations

- `Combinatorics.IsQuasiPolynomialOfPeriodAndDegreeLE`,
  `Combinatorics.IsQuasiPolynomialOfPeriodAndDegree`, `Combinatorics.IsQuasiPolynomialOfDegreeLE`,
  `Combinatorics.IsQuasiPolynomialOfDegree`.
- `Combinatorics.EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE`,
  `Combinatorics.EventuallyIsQuasiPolynomialOfPeriodAndDegree`,
  `Combinatorics.EventuallyIsQuasiPolynomialOfDegreeLE`,
  `Combinatorics.EventuallyIsQuasiPolynomialOfDegree`.
- `Combinatorics.EventuallyIsQuasiPolynomialOfDegree.eq`,
  `Combinatorics.IsQuasiPolynomialOfDegree.eq`,
  `Combinatorics.IsQuasiPolynomialOfPeriodAndDegree.of_period`,
  `Combinatorics.EventuallyIsQuasiPolynomialOfPeriodAndDegree.of_period`.
- `Combinatorics.isQuasiPolynomialOfDegree_iff_periodic_coeffs`,
  `Combinatorics.eventuallyIsQuasiPolynomialOfDegree_iff_periodic_coeffs`.
- `Combinatorics.EventuallyIsQuasiPolynomialOfDegreeLE.exact_of_lower_bound`,
  `Combinatorics.EventuallyIsQuasiPolynomialOfDegree.of_sandwich`.
- `Combinatorics.isQuasiPolynomialOfPeriodAndDegree_natDiv`,
  `Combinatorics.not_eventuallyIsQuasiPolynomialOfDegreeLE_zero_natDiv_two`.

## References

* Sogol Cyrusian, Nathan Kaplan, *Ordinarization numbers of numerical semigroups*,
  arXiv:2506.10222 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial

namespace Combinatorics

/-! ### Degree-bounded and exact-degree quasi-polynomials -/

section DegreeDefs
variable (R : Type*) [Semiring R]

/-- A sequence `f : ℕ → R` is a *quasi-polynomial of period `T` and degree at most `d`* if `0 < T`
and there exist constituent polynomials `P : Fin T → R[X]` with `(P r).degree ≤ d` for all `r` and
`f n = (P (n % T)).eval (n : R)` for all `n : ℕ`. -/
def IsQuasiPolynomialOfPeriodAndDegreeLE (T d : ℕ) (f : ℕ → R) : Prop :=
  ∃ hT : 0 < T, ∃ P : Fin T → R[X],
    (∀ r : Fin T, (P r).degree ≤ (d : WithBot ℕ)) ∧
    ∀ n : ℕ, f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R)

/-- A sequence `f : ℕ → R` is a *quasi-polynomial of period `T` and exact degree `d`* if `0 < T`
and there exist constituent polynomials `P : Fin T → R[X]` of degree at most `d`, at least one of
which has degree `d`, representing `f n` for all `n : ℕ`. -/
def IsQuasiPolynomialOfPeriodAndDegree (T d : ℕ) (f : ℕ → R) : Prop :=
  ∃ hT : 0 < T, ∃ P : Fin T → R[X],
    (∀ r : Fin T, (P r).degree ≤ (d : WithBot ℕ)) ∧
    (∃ r : Fin T, (P r).degree = (d : WithBot ℕ)) ∧
    ∀ n : ℕ, f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R)

/-- A sequence `f : ℕ → R` is a *quasi-polynomial of degree at most `d`* if it is a
quasi-polynomial of some period `T` and degree at most `d`. -/
def IsQuasiPolynomialOfDegreeLE (d : ℕ) (f : ℕ → R) : Prop :=
  ∃ T : ℕ, IsQuasiPolynomialOfPeriodAndDegreeLE R T d f

/-- A sequence `f : ℕ → R` is a *quasi-polynomial of degree `d`* if it is a quasi-polynomial of
some period `T` and exact degree `d`. -/
def IsQuasiPolynomialOfDegree (d : ℕ) (f : ℕ → R) : Prop :=
  ∃ T : ℕ, IsQuasiPolynomialOfPeriodAndDegree R T d f

/-- A sequence `f : ℕ → R` is *eventually a quasi-polynomial of period `T` and degree at most `d`*
if `0 < T` and there exist `N : ℕ` and `P : Fin T → R[X]` with `(P r).degree ≤ d` for all `r` and
`f n = (P (n % T)).eval (n : R)` for all `n ≥ N`. -/
def EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE (T d : ℕ) (f : ℕ → R) : Prop :=
  ∃ hT : 0 < T, ∃ N : ℕ, ∃ P : Fin T → R[X],
    (∀ r : Fin T, (P r).degree ≤ (d : WithBot ℕ)) ∧
    ∀ n ≥ N, f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R)

/-- A sequence `f : ℕ → R` is *eventually a quasi-polynomial of period `T` and exact degree `d`* if
`0 < T` and there exist `N : ℕ` and `P : Fin T → R[X]` of degree at most `d`, at least one of which
has degree `d`, representing `f n` for all `n ≥ N`. -/
def EventuallyIsQuasiPolynomialOfPeriodAndDegree (T d : ℕ) (f : ℕ → R) : Prop :=
  ∃ hT : 0 < T, ∃ N : ℕ, ∃ P : Fin T → R[X],
    (∀ r : Fin T, (P r).degree ≤ (d : WithBot ℕ)) ∧
    (∃ r : Fin T, (P r).degree = (d : WithBot ℕ)) ∧
    ∀ n ≥ N, f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R)

/-- A sequence `f : ℕ → R` is *eventually a quasi-polynomial of degree at most `d`* if it is
eventually quasi-polynomial of some period `T` and degree at most `d`. -/
def EventuallyIsQuasiPolynomialOfDegreeLE (d : ℕ) (f : ℕ → R) : Prop :=
  ∃ T : ℕ, EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d f

/-- A sequence `f : ℕ → R` is *eventually a quasi-polynomial of degree `d`* if it is eventually
quasi-polynomial of some period `T` and exact degree `d`. -/
def EventuallyIsQuasiPolynomialOfDegree (d : ℕ) (f : ℕ → R) : Prop :=
  ∃ T : ℕ, EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d f

variable {R} {T T' d d₁ d₂ : ℕ} {f g : ℕ → R}

/-- Unfolding definition of `IsQuasiPolynomialOfPeriodAndDegreeLE`. -/
theorem isQuasiPolynomialOfPeriodAndDegreeLE_def :
    IsQuasiPolynomialOfPeriodAndDegreeLE R T d f ↔
      ∃ hT : 0 < T, ∃ P : Fin T → R[X],
        (∀ r : Fin T, (P r).degree ≤ (d : WithBot ℕ)) ∧
        ∀ n : ℕ, f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R) := Iff.rfl

/-- Unfolding definition of `IsQuasiPolynomialOfPeriodAndDegree`. -/
theorem isQuasiPolynomialOfPeriodAndDegree_def :
    IsQuasiPolynomialOfPeriodAndDegree R T d f ↔
      ∃ hT : 0 < T, ∃ P : Fin T → R[X],
        (∀ r : Fin T, (P r).degree ≤ (d : WithBot ℕ)) ∧
        (∃ r : Fin T, (P r).degree = (d : WithBot ℕ)) ∧
        ∀ n : ℕ, f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R) := Iff.rfl

/-- Unfolding definition of `IsQuasiPolynomialOfDegreeLE`. -/
theorem isQuasiPolynomialOfDegreeLE_def :
    IsQuasiPolynomialOfDegreeLE R d f ↔
      ∃ T : ℕ, IsQuasiPolynomialOfPeriodAndDegreeLE R T d f := Iff.rfl

/-- Unfolding definition of `IsQuasiPolynomialOfDegree`. -/
theorem isQuasiPolynomialOfDegree_def :
    IsQuasiPolynomialOfDegree R d f ↔
      ∃ T : ℕ, IsQuasiPolynomialOfPeriodAndDegree R T d f := Iff.rfl

/-- Unfolding definition of `EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE`. -/
theorem eventuallyIsQuasiPolynomialOfPeriodAndDegreeLE_def :
    EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d f ↔
      ∃ hT : 0 < T, ∃ N : ℕ, ∃ P : Fin T → R[X],
        (∀ r : Fin T, (P r).degree ≤ (d : WithBot ℕ)) ∧
        ∀ n ≥ N, f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R) := Iff.rfl

/-- Unfolding definition of `EventuallyIsQuasiPolynomialOfPeriodAndDegree`. -/
theorem eventuallyIsQuasiPolynomialOfPeriodAndDegree_def :
    EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d f ↔
      ∃ hT : 0 < T, ∃ N : ℕ, ∃ P : Fin T → R[X],
        (∀ r : Fin T, (P r).degree ≤ (d : WithBot ℕ)) ∧
        (∃ r : Fin T, (P r).degree = (d : WithBot ℕ)) ∧
        ∀ n ≥ N, f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R) := Iff.rfl

/-- Unfolding definition of `EventuallyIsQuasiPolynomialOfDegreeLE`. -/
theorem eventuallyIsQuasiPolynomialOfDegreeLE_def :
    EventuallyIsQuasiPolynomialOfDegreeLE R d f ↔
      ∃ T : ℕ, EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d f := Iff.rfl

/-- Unfolding definition of `EventuallyIsQuasiPolynomialOfDegree`. -/
theorem eventuallyIsQuasiPolynomialOfDegree_def :
    EventuallyIsQuasiPolynomialOfDegree R d f ↔
      ∃ T : ℕ, EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d f := Iff.rfl

@[simp] theorem not_isQuasiPolynomialOfPeriodAndDegreeLE_zero (d : ℕ) (f : ℕ → R) :
    ¬ IsQuasiPolynomialOfPeriodAndDegreeLE R 0 d f := fun ⟨h, _⟩ ↦ lt_irrefl 0 h

@[simp] theorem not_isQuasiPolynomialOfPeriodAndDegree_zero (d : ℕ) (f : ℕ → R) :
    ¬ IsQuasiPolynomialOfPeriodAndDegree R 0 d f := fun ⟨h, _⟩ ↦ lt_irrefl 0 h

@[simp] theorem not_eventuallyIsQuasiPolynomialOfPeriodAndDegreeLE_zero (d : ℕ) (f : ℕ → R) :
    ¬ EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R 0 d f := fun ⟨h, _⟩ ↦ lt_irrefl 0 h

@[simp] theorem not_eventuallyIsQuasiPolynomialOfPeriodAndDegree_zero (d : ℕ) (f : ℕ → R) :
    ¬ EventuallyIsQuasiPolynomialOfPeriodAndDegree R 0 d f := fun ⟨h, _⟩ ↦ lt_irrefl 0 h

theorem IsQuasiPolynomialOfPeriodAndDegreeLE.pos
    (hf : IsQuasiPolynomialOfPeriodAndDegreeLE R T d f) : 0 < T := hf.1

theorem IsQuasiPolynomialOfPeriodAndDegree.pos
    (hf : IsQuasiPolynomialOfPeriodAndDegree R T d f) : 0 < T := hf.1

theorem EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE.pos
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d f) : 0 < T := hf.1

theorem EventuallyIsQuasiPolynomialOfPeriodAndDegree.pos
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d f) : 0 < T := hf.1

theorem IsQuasiPolynomialOfPeriodAndDegreeLE.toIsQuasiPolynomialOfPeriod
    (hf : IsQuasiPolynomialOfPeriodAndDegreeLE R T d f) : IsQuasiPolynomialOfPeriod R T f :=
  let ⟨hT, P, _, hP⟩ := hf; (isQuasiPolynomialOfPeriod_def R).mpr ⟨hT, P, hP⟩

theorem IsQuasiPolynomialOfPeriodAndDegree.toIsQuasiPolynomialOfPeriodAndDegreeLE
    (hf : IsQuasiPolynomialOfPeriodAndDegree R T d f) :
    IsQuasiPolynomialOfPeriodAndDegreeLE R T d f :=
  let ⟨hT, P, hle, _, hP⟩ := hf; ⟨hT, P, hle, hP⟩

theorem IsQuasiPolynomialOfPeriodAndDegree.toIsQuasiPolynomialOfPeriod
    (hf : IsQuasiPolynomialOfPeriodAndDegree R T d f) : IsQuasiPolynomialOfPeriod R T f :=
  hf.toIsQuasiPolynomialOfPeriodAndDegreeLE.toIsQuasiPolynomialOfPeriod

theorem IsQuasiPolynomialOfDegreeLE.toIsQuasiPolynomial
    (hf : IsQuasiPolynomialOfDegreeLE R d f) : IsQuasiPolynomial R f :=
  let ⟨T, hT⟩ := hf; (isQuasiPolynomial_def R).mpr ⟨T, hT.toIsQuasiPolynomialOfPeriod⟩

theorem IsQuasiPolynomialOfDegree.toIsQuasiPolynomialOfDegreeLE
    (hf : IsQuasiPolynomialOfDegree R d f) : IsQuasiPolynomialOfDegreeLE R d f :=
  let ⟨T, hT⟩ := hf; ⟨T, hT.toIsQuasiPolynomialOfPeriodAndDegreeLE⟩

theorem IsQuasiPolynomialOfDegree.toIsQuasiPolynomial
    (hf : IsQuasiPolynomialOfDegree R d f) : IsQuasiPolynomial R f :=
  hf.toIsQuasiPolynomialOfDegreeLE.toIsQuasiPolynomial

theorem EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE.toEventuallyIsQuasiPolynomialOfPeriod
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d f) :
    EventuallyIsQuasiPolynomialOfPeriod R T f :=
  let ⟨hT, N, P, _, hP⟩ := hf; (eventuallyIsQuasiPolynomialOfPeriod_def R).mpr ⟨hT, N, P, hP⟩

theorem
    EventuallyIsQuasiPolynomialOfPeriodAndDegree.toEventuallyIsQuasiPolynomialOfPeriodAndDegreeLE
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d f) :
    EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d f :=
  let ⟨hT, N, P, hle, _, hP⟩ := hf; ⟨hT, N, P, hle, hP⟩

theorem EventuallyIsQuasiPolynomialOfPeriodAndDegree.toEventuallyIsQuasiPolynomialOfPeriod
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d f) :
    EventuallyIsQuasiPolynomialOfPeriod R T f :=
  hf.toEventuallyIsQuasiPolynomialOfPeriodAndDegreeLE.toEventuallyIsQuasiPolynomialOfPeriod

theorem EventuallyIsQuasiPolynomialOfDegreeLE.toEventuallyIsQuasiPolynomial
    (hf : EventuallyIsQuasiPolynomialOfDegreeLE R d f) : EventuallyIsQuasiPolynomial R f :=
  let ⟨T, hT⟩ := hf
  (eventuallyIsQuasiPolynomial_def R).mpr ⟨T, hT.toEventuallyIsQuasiPolynomialOfPeriod⟩

theorem EventuallyIsQuasiPolynomialOfDegree.toEventuallyIsQuasiPolynomialOfDegreeLE
    (hf : EventuallyIsQuasiPolynomialOfDegree R d f) :
    EventuallyIsQuasiPolynomialOfDegreeLE R d f :=
  let ⟨T, hT⟩ := hf; ⟨T, hT.toEventuallyIsQuasiPolynomialOfPeriodAndDegreeLE⟩

theorem EventuallyIsQuasiPolynomialOfDegree.toEventuallyIsQuasiPolynomial
    (hf : EventuallyIsQuasiPolynomialOfDegree R d f) : EventuallyIsQuasiPolynomial R f :=
  hf.toEventuallyIsQuasiPolynomialOfDegreeLE.toEventuallyIsQuasiPolynomial

theorem IsQuasiPolynomialOfPeriodAndDegreeLE.eventually
    (hf : IsQuasiPolynomialOfPeriodAndDegreeLE R T d f) :
    EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d f :=
  let ⟨hT, P, hle, hP⟩ := hf; ⟨hT, 0, P, hle, fun n _ ↦ hP n⟩

theorem IsQuasiPolynomialOfPeriodAndDegree.eventually
    (hf : IsQuasiPolynomialOfPeriodAndDegree R T d f) :
    EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d f :=
  let ⟨hT, P, hle, hex, hP⟩ := hf; ⟨hT, 0, P, hle, hex, fun n _ ↦ hP n⟩

theorem IsQuasiPolynomialOfDegreeLE.eventually (hf : IsQuasiPolynomialOfDegreeLE R d f) :
    EventuallyIsQuasiPolynomialOfDegreeLE R d f :=
  let ⟨T, hT⟩ := hf; ⟨T, hT.eventually⟩

theorem IsQuasiPolynomialOfDegree.eventually (hf : IsQuasiPolynomialOfDegree R d f) :
    EventuallyIsQuasiPolynomialOfDegree R d f :=
  let ⟨T, hT⟩ := hf; ⟨T, hT.eventually⟩

theorem IsQuasiPolynomialOfPeriodAndDegreeLE.mono_degree
    (hf : IsQuasiPolynomialOfPeriodAndDegreeLE R T d₁ f) (hd : d₁ ≤ d₂) :
    IsQuasiPolynomialOfPeriodAndDegreeLE R T d₂ f :=
  let ⟨hT, P, hle, hP⟩ := hf; ⟨hT, P, fun r ↦ (hle r).trans (WithBot.coe_le_coe.mpr hd), hP⟩

theorem IsQuasiPolynomialOfDegreeLE.mono_degree
    (hf : IsQuasiPolynomialOfDegreeLE R d₁ f) (hd : d₁ ≤ d₂) :
    IsQuasiPolynomialOfDegreeLE R d₂ f :=
  let ⟨T, hT⟩ := hf; ⟨T, hT.mono_degree hd⟩

theorem EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE.mono_degree
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d₁ f) (hd : d₁ ≤ d₂) :
    EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d₂ f :=
  let ⟨hT, N, P, hle, hP⟩ := hf
  ⟨hT, N, P, fun r ↦ (hle r).trans (WithBot.coe_le_coe.mpr hd), hP⟩

theorem EventuallyIsQuasiPolynomialOfDegreeLE.mono_degree
    (hf : EventuallyIsQuasiPolynomialOfDegreeLE R d₁ f) (hd : d₁ ≤ d₂) :
    EventuallyIsQuasiPolynomialOfDegreeLE R d₂ f :=
  let ⟨T, hT⟩ := hf; ⟨T, hT.mono_degree hd⟩

theorem IsQuasiPolynomialOfPeriodAndDegreeLE.of_dvd
    (hf : IsQuasiPolynomialOfPeriodAndDegreeLE R T d f) (hdvd : T ∣ T') (hT' : 0 < T') :
    IsQuasiPolynomialOfPeriodAndDegreeLE R T' d f :=
  let ⟨hT, P, hle, hP⟩ := hf
  ⟨hT', fun r ↦ P ⟨r.val % T, Nat.mod_lt _ hT⟩, fun _ ↦ hle _,
    fun n ↦ by simpa [Nat.mod_mod_of_dvd n hdvd] using hP n⟩

theorem IsQuasiPolynomialOfPeriodAndDegree.of_dvd
    (hf : IsQuasiPolynomialOfPeriodAndDegree R T d f) (hdvd : T ∣ T') (hT' : 0 < T') :
    IsQuasiPolynomialOfPeriodAndDegree R T' d f :=
  let ⟨hT, P, hle, ⟨r₀, hr₀⟩, hP⟩ := hf
  ⟨hT', fun r ↦ P ⟨r.val % T, Nat.mod_lt _ hT⟩, fun _ ↦ hle _,
    ⟨⟨r₀.val, lt_of_lt_of_le r₀.isLt (Nat.le_of_dvd hT' hdvd)⟩,
      by simpa [Nat.mod_eq_of_lt r₀.isLt] using hr₀⟩,
    fun n ↦ by simpa [Nat.mod_mod_of_dvd n hdvd] using hP n⟩

theorem EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE.of_dvd
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d f) (hdvd : T ∣ T') (hT' : 0 < T') :
    EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T' d f :=
  let ⟨hT, N, P, hle, hP⟩ := hf
  ⟨hT', N, fun r ↦ P ⟨r.val % T, Nat.mod_lt _ hT⟩, fun _ ↦ hle _,
    fun n hn ↦ by simpa [Nat.mod_mod_of_dvd n hdvd] using hP n hn⟩

theorem EventuallyIsQuasiPolynomialOfPeriodAndDegree.of_dvd
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d f) (hdvd : T ∣ T') (hT' : 0 < T') :
    EventuallyIsQuasiPolynomialOfPeriodAndDegree R T' d f :=
  let ⟨hT, N, P, hle, ⟨r₀, hr₀⟩, hP⟩ := hf
  ⟨hT', N, fun r ↦ P ⟨r.val % T, Nat.mod_lt _ hT⟩, fun _ ↦ hle _,
    ⟨⟨r₀.val, lt_of_lt_of_le r₀.isLt (Nat.le_of_dvd hT' hdvd)⟩,
      by simpa [Nat.mod_eq_of_lt r₀.isLt] using hr₀⟩,
    fun n hn ↦ by simpa [Nat.mod_mod_of_dvd n hdvd] using hP n hn⟩

/-- Every constant sequence is a quasi-polynomial of period `1` and degree at most `d`. -/
theorem isQuasiPolynomialOfPeriodAndDegreeLE_const (c : R) (d : ℕ) :
    IsQuasiPolynomialOfPeriodAndDegreeLE R 1 d (fun _ : ℕ ↦ c) :=
  ⟨zero_lt_one, fun _ ↦ C c,
    fun _ ↦ degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le d)), fun _ ↦ eval_C.symm⟩

/-- Every polynomial `P : R[X]` of degree at most `d` defines a quasi-polynomial of period `1` and
degree at most `d`. -/
theorem isQuasiPolynomialOfPeriodAndDegreeLE_of_polynomial {P : R[X]} {d : ℕ}
    (hP : P.degree ≤ (d : WithBot ℕ)) :
    IsQuasiPolynomialOfPeriodAndDegreeLE R 1 d (fun n : ℕ ↦ P.eval (n : R)) :=
  ⟨zero_lt_one, fun _ ↦ P, fun _ ↦ hP, fun _ ↦ rfl⟩

theorem EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE.congr_eventually
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d f) {M : ℕ}
    (hfg : ∀ n ≥ M, f n = g n) : EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d g :=
  let ⟨hT, N, P, hle, hP⟩ := hf
  ⟨hT, max N M, P, hle, fun n hn ↦ by
    rw [← hfg n (le_of_max_le_right hn), hP n (le_of_max_le_left hn)]⟩

theorem EventuallyIsQuasiPolynomialOfPeriodAndDegree.congr_eventually
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d f) {M : ℕ}
    (hfg : ∀ n ≥ M, f n = g n) : EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d g :=
  let ⟨hT, N, P, hle, hex, hP⟩ := hf
  ⟨hT, max N M, P, hle, hex, fun n hn ↦ by
    rw [← hfg n (le_of_max_le_right hn), hP n (le_of_max_le_left hn)]⟩

theorem EventuallyIsQuasiPolynomialOfDegreeLE.congr_eventually
    (hf : EventuallyIsQuasiPolynomialOfDegreeLE R d f) {M : ℕ}
    (hfg : ∀ n ≥ M, f n = g n) : EventuallyIsQuasiPolynomialOfDegreeLE R d g :=
  let ⟨T, hT⟩ := hf; ⟨T, hT.congr_eventually hfg⟩

theorem EventuallyIsQuasiPolynomialOfDegree.congr_eventually
    (hf : EventuallyIsQuasiPolynomialOfDegree R d f) {M : ℕ}
    (hfg : ∀ n ≥ M, f n = g n) : EventuallyIsQuasiPolynomialOfDegree R d g :=
  let ⟨T, hT⟩ := hf; ⟨T, hT.congr_eventually hfg⟩

theorem IsQuasiPolynomialOfPeriodAndDegreeLE.add
    (hf : IsQuasiPolynomialOfPeriodAndDegreeLE R T d f)
    (hg : IsQuasiPolynomialOfPeriodAndDegreeLE R T d g) :
    IsQuasiPolynomialOfPeriodAndDegreeLE R T d (fun n ↦ f n + g n) :=
  let ⟨hT, P, hPle, hP⟩ := hf; let ⟨_, Q, hQle, hQ⟩ := hg
  ⟨hT, fun r ↦ P r + Q r, fun r ↦ (degree_add_le _ _).trans (max_le (hPle r) (hQle r)),
    fun n ↦ by simp [hP n, hQ n]⟩

theorem EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE.add
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d f)
    (hg : EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d g) :
    EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d (fun n ↦ f n + g n) :=
  let ⟨hT, N₁, P, hPle, hP⟩ := hf; let ⟨_, N₂, Q, hQle, hQ⟩ := hg
  ⟨hT, max N₁ N₂, fun r ↦ P r + Q r,
    fun r ↦ (degree_add_le _ _).trans (max_le (hPle r) (hQle r)),
    fun n hn ↦ by simp [hP n (le_of_max_le_left hn), hQ n (le_of_max_le_right hn)]⟩

theorem IsQuasiPolynomialOfDegreeLE.add
    (hf : IsQuasiPolynomialOfDegreeLE R d f) (hg : IsQuasiPolynomialOfDegreeLE R d g) :
    IsQuasiPolynomialOfDegreeLE R d (fun n ↦ f n + g n) :=
  let ⟨T₁, h₁⟩ := hf; let ⟨T₂, h₂⟩ := hg; have hp := Nat.mul_pos h₁.pos h₂.pos
  ⟨T₁ * T₂, (h₁.of_dvd (dvd_mul_right _ _) hp).add (h₂.of_dvd (dvd_mul_left _ _) hp)⟩

theorem EventuallyIsQuasiPolynomialOfDegreeLE.add
    (hf : EventuallyIsQuasiPolynomialOfDegreeLE R d f)
    (hg : EventuallyIsQuasiPolynomialOfDegreeLE R d g) :
    EventuallyIsQuasiPolynomialOfDegreeLE R d (fun n ↦ f n + g n) :=
  let ⟨T₁, h₁⟩ := hf; let ⟨T₂, h₂⟩ := hg; have hp := Nat.mul_pos h₁.pos h₂.pos
  ⟨T₁ * T₂, (h₁.of_dvd (dvd_mul_right _ _) hp).add (h₂.of_dvd (dvd_mul_left _ _) hp)⟩

/-- Helper bounding `(C c * p).degree` by `d` whenever `p.degree ≤ d`. -/
theorem degree_C_mul_le_of_le (c : R) {p : R[X]} {d : ℕ}
    (hp : p.degree ≤ (d : WithBot ℕ)) : (C c * p).degree ≤ (d : WithBot ℕ) :=
  (degree_mul_le (C c) p).trans (by simpa using add_le_add degree_C_le hp)

theorem IsQuasiPolynomialOfPeriodAndDegreeLE.smul (c : R)
    (hf : IsQuasiPolynomialOfPeriodAndDegreeLE R T d f) :
    IsQuasiPolynomialOfPeriodAndDegreeLE R T d (fun n ↦ c * f n) :=
  let ⟨hT, P, hPle, hP⟩ := hf
  ⟨hT, fun r ↦ C c * P r, fun r ↦ degree_C_mul_le_of_le c (hPle r), fun n ↦ by simp [hP n]⟩

theorem EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE.smul (c : R)
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d f) :
    EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d (fun n ↦ c * f n) :=
  let ⟨hT, N, P, hPle, hP⟩ := hf
  ⟨hT, N, fun r ↦ C c * P r, fun r ↦ degree_C_mul_le_of_le c (hPle r),
    fun n hn ↦ by simp [hP n hn]⟩

theorem IsQuasiPolynomialOfDegreeLE.smul (c : R) (hf : IsQuasiPolynomialOfDegreeLE R d f) :
    IsQuasiPolynomialOfDegreeLE R d (fun n ↦ c * f n) :=
  let ⟨T, hT⟩ := hf; ⟨T, hT.smul c⟩

theorem EventuallyIsQuasiPolynomialOfDegreeLE.smul (c : R)
    (hf : EventuallyIsQuasiPolynomialOfDegreeLE R d f) :
    EventuallyIsQuasiPolynomialOfDegreeLE R d (fun n ↦ c * f n) :=
  let ⟨T, hT⟩ := hf; ⟨T, hT.smul c⟩
end DegreeDefs

section DegreeCommSemiring
variable {R : Type*} [CommSemiring R] {T d₁ d₂ : ℕ} {f g : ℕ → R}

theorem IsQuasiPolynomialOfPeriodAndDegreeLE.mul
    (hf : IsQuasiPolynomialOfPeriodAndDegreeLE R T d₁ f)
    (hg : IsQuasiPolynomialOfPeriodAndDegreeLE R T d₂ g) :
    IsQuasiPolynomialOfPeriodAndDegreeLE R T (d₁ + d₂) (fun n ↦ f n * g n) :=
  let ⟨hT, P, hPle, hP⟩ := hf; let ⟨_, Q, hQle, hQ⟩ := hg
  ⟨hT, fun r ↦ P r * Q r,
    fun r ↦ (degree_mul_le _ _).trans (by exact_mod_cast add_le_add (hPle r) (hQle r)),
    fun n ↦ by simp [hP n, hQ n]⟩

theorem EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE.mul
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d₁ f)
    (hg : EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d₂ g) :
    EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T (d₁ + d₂) (fun n ↦ f n * g n) :=
  let ⟨hT, N₁, P, hPle, hP⟩ := hf; let ⟨_, N₂, Q, hQle, hQ⟩ := hg
  ⟨hT, max N₁ N₂, fun r ↦ P r * Q r,
    fun r ↦ (degree_mul_le _ _).trans (by exact_mod_cast add_le_add (hPle r) (hQle r)),
    fun n hn ↦ by simp [hP n (le_of_max_le_left hn), hQ n (le_of_max_le_right hn)]⟩

theorem IsQuasiPolynomialOfDegreeLE.mul
    (hf : IsQuasiPolynomialOfDegreeLE R d₁ f) (hg : IsQuasiPolynomialOfDegreeLE R d₂ g) :
    IsQuasiPolynomialOfDegreeLE R (d₁ + d₂) (fun n ↦ f n * g n) :=
  let ⟨T₁, h₁⟩ := hf; let ⟨T₂, h₂⟩ := hg; have hp := Nat.mul_pos h₁.pos h₂.pos
  ⟨T₁ * T₂, (h₁.of_dvd (dvd_mul_right _ _) hp).mul (h₂.of_dvd (dvd_mul_left _ _) hp)⟩

theorem EventuallyIsQuasiPolynomialOfDegreeLE.mul
    (hf : EventuallyIsQuasiPolynomialOfDegreeLE R d₁ f)
    (hg : EventuallyIsQuasiPolynomialOfDegreeLE R d₂ g) :
    EventuallyIsQuasiPolynomialOfDegreeLE R (d₁ + d₂) (fun n ↦ f n * g n) :=
  let ⟨T₁, h₁⟩ := hf; let ⟨T₂, h₂⟩ := hg; have hp := Nat.mul_pos h₁.pos h₂.pos
  ⟨T₁ * T₂, (h₁.of_dvd (dvd_mul_right _ _) hp).mul (h₂.of_dvd (dvd_mul_left _ _) hp)⟩
end DegreeCommSemiring

section DegreeRing
variable {R : Type*} [Ring R] {T d : ℕ} {f g : ℕ → R}

theorem IsQuasiPolynomialOfPeriodAndDegreeLE.neg
    (hf : IsQuasiPolynomialOfPeriodAndDegreeLE R T d f) :
    IsQuasiPolynomialOfPeriodAndDegreeLE R T d (fun n ↦ -f n) :=
  let ⟨hT, P, hPle, hP⟩ := hf
  ⟨hT, fun r ↦ -P r, fun r ↦ by simpa using hPle r, fun n ↦ by simp [hP n]⟩

theorem EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE.neg
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d f) :
    EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d (fun n ↦ -f n) :=
  let ⟨hT, N, P, hPle, hP⟩ := hf
  ⟨hT, N, fun r ↦ -P r, fun r ↦ by simpa using hPle r, fun n hn ↦ by simp [hP n hn]⟩

theorem IsQuasiPolynomialOfPeriodAndDegreeLE.sub
    (hf : IsQuasiPolynomialOfPeriodAndDegreeLE R T d f)
    (hg : IsQuasiPolynomialOfPeriodAndDegreeLE R T d g) :
    IsQuasiPolynomialOfPeriodAndDegreeLE R T d (fun n ↦ f n - g n) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE.sub
    (hf : EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d f)
    (hg : EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d g) :
    EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d (fun n ↦ f n - g n) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem IsQuasiPolynomialOfDegreeLE.neg (hf : IsQuasiPolynomialOfDegreeLE R d f) :
    IsQuasiPolynomialOfDegreeLE R d (fun n ↦ -f n) := let ⟨T, hT⟩ := hf; ⟨T, hT.neg⟩

theorem EventuallyIsQuasiPolynomialOfDegreeLE.neg
    (hf : EventuallyIsQuasiPolynomialOfDegreeLE R d f) :
    EventuallyIsQuasiPolynomialOfDegreeLE R d (fun n ↦ -f n) := let ⟨T, hT⟩ := hf; ⟨T, hT.neg⟩

theorem IsQuasiPolynomialOfDegreeLE.sub
    (hf : IsQuasiPolynomialOfDegreeLE R d f) (hg : IsQuasiPolynomialOfDegreeLE R d g) :
    IsQuasiPolynomialOfDegreeLE R d (fun n ↦ f n - g n) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem EventuallyIsQuasiPolynomialOfDegreeLE.sub
    (hf : EventuallyIsQuasiPolynomialOfDegreeLE R d f)
    (hg : EventuallyIsQuasiPolynomialOfDegreeLE R d g) :
    EventuallyIsQuasiPolynomialOfDegreeLE R d (fun n ↦ f n - g n) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg
end DegreeRing

/-! ### Uniqueness of degree, periodic-coefficient expansion, and sandwich criterion -/

section UniquenessOfDegree
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

private lemma constituents_lift_eq {T₁ T₂ N₁ N₂ : ℕ} {f : ℕ → R}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (P : Fin T₁ → R[X]) (Q : Fin T₂ → R[X])
    (hP : ∀ n ≥ N₁, f n = (P ⟨n % T₁, Nat.mod_lt n hT₁⟩).eval (n : R))
    (hQ : ∀ n ≥ N₂, f n = (Q ⟨n % T₂, Nat.mod_lt n hT₂⟩).eval (n : R))
    (u : Fin (T₁ * T₂)) :
    P ⟨u.val % T₁, Nat.mod_lt _ hT₁⟩ = Q ⟨u.val % T₂, Nat.mod_lt _ hT₂⟩ := by
  have hp := Nat.mul_pos hT₁ hT₂
  have heq := EventuallyIsQuasiPolynomialOfPeriod.unique_constituents hp
    (fun v : Fin (T₁ * T₂) ↦ P ⟨v.val % T₁, Nat.mod_lt _ hT₁⟩)
    (fun v : Fin (T₁ * T₂) ↦ Q ⟨v.val % T₂, Nat.mod_lt _ hT₂⟩)
    (fun n hn ↦ by simpa [Nat.mod_mod_of_dvd n (dvd_mul_right T₁ T₂)] using hP n hn)
    (fun n hn ↦ by simpa [Nat.mod_mod_of_dvd n (dvd_mul_left T₂ T₁)] using hQ n hn)
  exact congrFun heq u

private lemma lift_degree_le {T₁ T₂ N₁ N₂ d : ℕ} {f : ℕ → R}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (P : Fin T₁ → R[X]) (Q : Fin T₂ → R[X])
    (hQle : ∀ s : Fin T₂, (Q s).degree ≤ (d : WithBot ℕ))
    (hP : ∀ n ≥ N₁, f n = (P ⟨n % T₁, Nat.mod_lt n hT₁⟩).eval (n : R))
    (hQ : ∀ n ≥ N₂, f n = (Q ⟨n % T₂, Nat.mod_lt n hT₂⟩).eval (n : R))
    (r : Fin T₁) : (P r).degree ≤ (d : WithBot ℕ) := by
  have hp := Nat.mul_pos hT₁ hT₂
  let u : Fin (T₁ * T₂) := ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_dvd hp (dvd_mul_right _ _))⟩
  have hu := constituents_lift_eq hT₁ hT₂ P Q hP hQ u
  rw [show (⟨u.val % T₁, Nat.mod_lt _ hT₁⟩ : Fin T₁) = r from
    Fin.ext (Nat.mod_eq_of_lt r.isLt)] at hu
  exact hu ▸ hQle _

private lemma lift_exists_degree_eq {T₁ T₂ N₁ N₂ d : ℕ} {f : ℕ → R}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (P : Fin T₁ → R[X]) (Q : Fin T₂ → R[X])
    (s₀ : Fin T₂) (hs₀ : (Q s₀).degree = (d : WithBot ℕ))
    (hP : ∀ n ≥ N₁, f n = (P ⟨n % T₁, Nat.mod_lt n hT₁⟩).eval (n : R))
    (hQ : ∀ n ≥ N₂, f n = (Q ⟨n % T₂, Nat.mod_lt n hT₂⟩).eval (n : R)) :
    ∃ r : Fin T₁, (P r).degree = (d : WithBot ℕ) := by
  have hp := Nat.mul_pos hT₁ hT₂
  let u₀ : Fin (T₁ * T₂) := ⟨s₀.val, lt_of_lt_of_le s₀.isLt (Nat.le_of_dvd hp (dvd_mul_left _ _))⟩
  have hu₀ := constituents_lift_eq hT₁ hT₂ P Q hP hQ u₀
  rw [show (⟨u₀.val % T₂, Nat.mod_lt _ hT₂⟩ : Fin T₂) = s₀ from
    Fin.ext (Nat.mod_eq_of_lt s₀.isLt)] at hu₀
  exact ⟨⟨u₀.val % T₁, Nat.mod_lt _ hT₁⟩, (congrArg Polynomial.degree hu₀).trans hs₀⟩

/-- Over a characteristic-zero integral domain, if `f` has eventual exact degree `d₁` and eventual
degree at most `d₂`, then `d₁ ≤ d₂`. -/
theorem EventuallyIsQuasiPolynomialOfDegree.le_of_degreeLE {d₁ d₂ : ℕ} {f : ℕ → R}
    (h₁ : EventuallyIsQuasiPolynomialOfDegree R d₁ f)
    (h₂ : EventuallyIsQuasiPolynomialOfDegreeLE R d₂ f) : d₁ ≤ d₂ := by
  obtain ⟨T₁, hT₁, N₁, P, _, ⟨r₁, hr₁⟩, hP⟩ := h₁
  obtain ⟨T₂, hT₂, N₂, Q, hQle, hQ⟩ := h₂
  exact WithBot.coe_le_coe.mp (hr₁.symm.trans_le (lift_degree_le hT₁ hT₂ P Q hQle hP hQ r₁))

/-- **Uniqueness of eventual quasi-polynomial degree**: over a characteristic-zero integral domain,
an eventually quasi-polynomial sequence has at most one eventual exact degree. -/
theorem EventuallyIsQuasiPolynomialOfDegree.eq {d₁ d₂ : ℕ} {f : ℕ → R}
    (h₁ : EventuallyIsQuasiPolynomialOfDegree R d₁ f)
    (h₂ : EventuallyIsQuasiPolynomialOfDegree R d₂ f) : d₁ = d₂ :=
  le_antisymm (h₁.le_of_degreeLE h₂.toEventuallyIsQuasiPolynomialOfDegreeLE)
    (h₂.le_of_degreeLE h₁.toEventuallyIsQuasiPolynomialOfDegreeLE)

/-- **Uniqueness of quasi-polynomial degree**: over a characteristic-zero integral domain, a
quasi-polynomial sequence has at most one exact degree. -/
theorem IsQuasiPolynomialOfDegree.eq {d₁ d₂ : ℕ} {f : ℕ → R}
    (h₁ : IsQuasiPolynomialOfDegree R d₁ f) (h₂ : IsQuasiPolynomialOfDegree R d₂ f) : d₁ = d₂ :=
  h₁.eventually.eq h₂.eventually

/-- Over a characteristic-zero integral domain, combining eventual period `T` with eventual degree
at most `d` yields `EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d f`. -/
theorem EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE.of_period {T d : ℕ} {f : ℕ → R}
    (hT_qp : EventuallyIsQuasiPolynomialOfPeriod R T f)
    (hd_qp : EventuallyIsQuasiPolynomialOfDegreeLE R d f) :
    EventuallyIsQuasiPolynomialOfPeriodAndDegreeLE R T d f := by
  obtain ⟨hT, N₁, P, hP⟩ := (eventuallyIsQuasiPolynomialOfPeriod_def R).mp hT_qp
  obtain ⟨T', hT', N₂, Q, hQle, hQ⟩ := hd_qp
  exact ⟨hT, N₁, P, lift_degree_le hT hT' P Q hQle hP hQ, hP⟩

/-- Over a characteristic-zero integral domain, combining eventual period `T` with eventual exact
degree `d` yields `EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d f`. -/
theorem EventuallyIsQuasiPolynomialOfPeriodAndDegree.of_period {T d : ℕ} {f : ℕ → R}
    (hT_qp : EventuallyIsQuasiPolynomialOfPeriod R T f)
    (hd_qp : EventuallyIsQuasiPolynomialOfDegree R d f) :
    EventuallyIsQuasiPolynomialOfPeriodAndDegree R T d f := by
  obtain ⟨hT, N₁, P, hP⟩ := (eventuallyIsQuasiPolynomialOfPeriod_def R).mp hT_qp
  obtain ⟨T', hT', N₂, Q, hQle, ⟨s₀, hs₀⟩, hQ⟩ := hd_qp
  exact ⟨hT, N₁, P, lift_degree_le hT hT' P Q hQle hP hQ,
    lift_exists_degree_eq hT hT' P Q s₀ hs₀ hP hQ, hP⟩

/-- Over a characteristic-zero integral domain, combining period `T` with degree at most `d` yields
`IsQuasiPolynomialOfPeriodAndDegreeLE R T d f`. -/
theorem IsQuasiPolynomialOfPeriodAndDegreeLE.of_period {T d : ℕ} {f : ℕ → R}
    (hT_qp : IsQuasiPolynomialOfPeriod R T f)
    (hd_qp : IsQuasiPolynomialOfDegreeLE R d f) :
    IsQuasiPolynomialOfPeriodAndDegreeLE R T d f := by
  obtain ⟨hT, P, hP⟩ := (isQuasiPolynomialOfPeriod_def R).mp hT_qp
  obtain ⟨T', hT', Q, hQle, hQ⟩ := hd_qp
  exact ⟨hT, P, lift_degree_le (N₁ := 0) (N₂ := 0) hT hT' P Q hQle
    (fun n _ ↦ hP n) (fun n _ ↦ hQ n), hP⟩

/-- Over a characteristic-zero integral domain, combining period `T` with exact degree `d` yields
`IsQuasiPolynomialOfPeriodAndDegree R T d f`. -/
theorem IsQuasiPolynomialOfPeriodAndDegree.of_period {T d : ℕ} {f : ℕ → R}
    (hT_qp : IsQuasiPolynomialOfPeriod R T f)
    (hd_qp : IsQuasiPolynomialOfDegree R d f) :
    IsQuasiPolynomialOfPeriodAndDegree R T d f := by
  obtain ⟨hT, P, hP⟩ := (isQuasiPolynomialOfPeriod_def R).mp hT_qp
  obtain ⟨T', hT', Q, hQle, ⟨s₀, hs₀⟩, hQ⟩ := hd_qp
  exact ⟨hT, P, lift_degree_le (N₁ := 0) (N₂ := 0) hT hT' P Q hQle
    (fun n _ ↦ hP n) (fun n _ ↦ hQ n),
    lift_exists_degree_eq (N₁ := 0) (N₂ := 0) hT hT' P Q s₀ hs₀
      (fun n _ ↦ hP n) (fun n _ ↦ hQ n), hP⟩
end UniquenessOfDegree

section PeriodicCoeffs
variable {R : Type*} [Semiring R]

/-- Expands `p.eval x` as `∑ k : Fin (d + 1), p.coeff k * x ^ k` when `p.degree ≤ d`. -/
theorem eval_eq_sum_fin_of_degree_le {d : ℕ} {p : R[X]} (hp : p.degree ≤ (d : WithBot ℕ))
    (x : R) : p.eval x = ∑ k : Fin (d + 1), p.coeff k.val * x ^ (k : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ p.coeff i * x ^ i), eval_eq_sum, Polynomial.sum_def]
  refine Finset.sum_subset (fun k hk ↦ ?_) (fun k _ hnk ↦ ?_)
  · exact mem_range.mpr (Nat.lt_succ_of_le
      (WithBot.coe_le_coe.mp ((le_degree_of_mem_supp k hk).trans hp)))
  · rw [notMem_support_iff.mp hnk, zero_mul]

/-- **Periodic-coefficient characterization of exact-degree quasi-polynomials**: `f : ℕ → R` is a
quasi-polynomial of degree `d` if and only if there exist `T > 0` and `T`-periodic functions
`c : Fin (d + 1) → ℕ → R` with `c_d` not identically zero such that
`f n = ∑ k : Fin (d + 1), c k n * (n : R) ^ (k : ℕ)` for all `n : ℕ`. -/
theorem isQuasiPolynomialOfDegree_iff_periodic_coeffs {d : ℕ} {f : ℕ → R} :
    IsQuasiPolynomialOfDegree R d f ↔
      ∃ T > 0, ∃ c : Fin (d + 1) → ℕ → R,
        (∀ k : Fin (d + 1), Function.Periodic (c k) T) ∧
        (∃ n : ℕ, c ⟨d, Nat.lt_succ_self d⟩ n ≠ 0) ∧
        ∀ n : ℕ, f n = ∑ k : Fin (d + 1), c k n * (n : R) ^ (k : ℕ) := by
  constructor
  · rintro ⟨T, hT, P, hPle, ⟨r₀, hr₀⟩, hP⟩
    refine ⟨T, hT, fun k n ↦ (P ⟨n % T, Nat.mod_lt n hT⟩).coeff k.val,
      fun k n ↦ by simp [Nat.add_mod_right], ⟨r₀.val, ?_⟩,
      fun n ↦ (hP n).trans (eval_eq_sum_fin_of_degree_le (hPle _) _)⟩
    dsimp only
    rw [show (⟨r₀.val % T, Nat.mod_lt _ hT⟩ : Fin T) = r₀ from Fin.ext (Nat.mod_eq_of_lt r₀.isLt)]
    exact coeff_ne_zero_of_eq_degree hr₀
  · rintro ⟨T, hT, c, hper, ⟨n₀, hn₀⟩, hf⟩
    let P : Fin T → R[X] := fun r ↦ ∑ k : Fin (d + 1), monomial k.val (c k r.val)
    have hcoeff : ∀ (r : Fin T) (m : ℕ),
        (P r).coeff m = if hm : m < d + 1 then c ⟨m, hm⟩ r.val else 0 := fun r m ↦ by
      dsimp only [P]; rw [finsetSum_coeff]
      split_ifs with hm
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro k _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne' (fun hv ↦ hne (Fin.ext hv))]
        · intro hmem; exact absurd (mem_univ _) hmem
      · exact Finset.sum_eq_zero fun k _ ↦ by
          rw [coeff_monomial, Finsupp.single_eq_of_ne' (by have := k.isLt; omega)]
    have hdeg_le : ∀ r : Fin T, (P r).degree ≤ (d : WithBot ℕ) := fun r ↦
      (degree_le_iff_coeff_zero _ _).mpr fun m hm ↦ by
        have hnm : ¬ m < d + 1 := not_lt.mpr (Nat.succ_le_of_lt (WithBot.coe_lt_coe.mp hm))
        rw [hcoeff, dite_eq_right hnm]
    refine ⟨T, hT, P, hdeg_le, ?_, fun n ↦ ?_⟩
    · refine ⟨⟨n₀ % T, Nat.mod_lt n₀ hT⟩, le_antisymm (hdeg_le _) (le_degree_of_ne_zero ?_)⟩
      rw [hcoeff, dite_eq_left (Nat.lt_succ_self d)]; dsimp only
      rwa [(hper _).map_mod_nat n₀]
    · rw [hf n]; dsimp only [P]; rw [eval_finsetSum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_monomial, (hper k).map_mod_nat n]

/-- **Periodic-coefficient characterization of eventual exact-degree quasi-polynomials**:
`f : ℕ → R` is eventually a quasi-polynomial of degree `d` if and only if there exist `T > 0`,
`N : ℕ`, and `T`-periodic functions `c : Fin (d + 1) → ℕ → R` with `c_d` not identically zero such
that `f n = ∑ k : Fin (d + 1), c k n * (n : R) ^ (k : ℕ)` for all `n ≥ N`. -/
theorem eventuallyIsQuasiPolynomialOfDegree_iff_periodic_coeffs {d : ℕ} {f : ℕ → R} :
    EventuallyIsQuasiPolynomialOfDegree R d f ↔
      ∃ T > 0, ∃ N : ℕ, ∃ c : Fin (d + 1) → ℕ → R,
        (∀ k : Fin (d + 1), Function.Periodic (c k) T) ∧
        (∃ n : ℕ, c ⟨d, Nat.lt_succ_self d⟩ n ≠ 0) ∧
        ∀ n ≥ N, f n = ∑ k : Fin (d + 1), c k n * (n : R) ^ (k : ℕ) := by
  constructor
  · rintro ⟨T, hT, N, P, hPle, ⟨r₀, hr₀⟩, hP⟩
    refine ⟨T, hT, N, fun k n ↦ (P ⟨n % T, Nat.mod_lt n hT⟩).coeff k.val,
      fun k n ↦ by simp [Nat.add_mod_right], ⟨r₀.val, ?_⟩,
      fun n hn ↦ (hP n hn).trans (eval_eq_sum_fin_of_degree_le (hPle _) _)⟩
    dsimp only
    rw [show (⟨r₀.val % T, Nat.mod_lt _ hT⟩ : Fin T) = r₀ from Fin.ext (Nat.mod_eq_of_lt r₀.isLt)]
    exact coeff_ne_zero_of_eq_degree hr₀
  · rintro ⟨T, hT, N, c, hper, ⟨n₀, hn₀⟩, hf⟩
    obtain ⟨T', hT', P, hPle, hex, hP⟩ := isQuasiPolynomialOfDegree_iff_periodic_coeffs.mpr
      ⟨T, hT, c, hper, ⟨n₀, hn₀⟩, fun _ ↦ rfl⟩
    exact ⟨T', hT', N, P, hPle, hex, fun n hn ↦ (hf n hn).trans (hP n)⟩
end PeriodicCoeffs

section SandwichCriterion

private lemma exists_nat_gt_rat (q : ℚ) : ∃ m : ℕ, q < (m : ℚ) :=
  ⟨q.num.natAbs + 1, by
    have hnum : (q.num : ℚ) ≤ ((q.num.natAbs : ℤ) : ℚ) := Int.cast_le.mpr (by omega)
    have h1 : q ≤ (q.num.natAbs : ℚ) := by
      conv_lhs => rw [← q.num_div_den]
      exact (div_le_div_of_nonneg_right (by simpa using hnum) (Nat.cast_nonneg _)).trans
        (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast q.den_pos))
    exact h1.trans_lt (by exact_mod_cast Nat.lt_succ_self _)⟩

private lemma rat_poly_abs_bound_of_degree_le {D : ℕ} {p : ℚ[X]}
    (hp : p.degree ≤ (D : WithBot ℕ)) :
    ∃ M : ℚ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → |p.eval (n : ℚ)| ≤ M * (n : ℚ) ^ D := by
  refine ⟨∑ k : Fin (D + 1), |p.coeff k.val|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun n hn ↦ ?_⟩
  rw [eval_eq_sum_fin_of_degree_le hp, Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_pow, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hn) (Nat.le_of_lt_succ k.isLt)) (abs_nonneg _)

/-- **Lower-bound exact-degree criterion over `ℚ`**: if `f : ℕ → ℚ` is eventually a
quasi-polynomial of degree at most `d` and `c * (n : ℚ) ^ d ≤ f n` for some `c > 0` and all
sufficiently large `n`, then `f` has eventual exact degree `d`. -/
theorem EventuallyIsQuasiPolynomialOfDegreeLE.exact_of_lower_bound {d : ℕ} {f : ℕ → ℚ}
    (hf : EventuallyIsQuasiPolynomialOfDegreeLE ℚ d f) {c : ℚ} (hc : 0 < c) {N₀ : ℕ}
    (hlow : ∀ n ≥ N₀, c * (n : ℚ) ^ d ≤ f n) :
    EventuallyIsQuasiPolynomialOfDegree ℚ d f := by
  obtain ⟨T, hT, N, P, hPle, hP⟩ := hf
  refine ⟨T, hT, N, P, hPle, ⟨⟨0, hT⟩, le_antisymm (hPle ⟨0, hT⟩) ?_⟩, hP⟩
  by_contra hlt_not
  have hlt : (P ⟨0, hT⟩).degree < (d : WithBot ℕ) := lt_of_not_ge hlt_not
  rcases d with _ | k
  · have hp0 : P ⟨0, hT⟩ = 0 := by
      ext m; simp [(degree_lt_iff_coeff_zero (P ⟨0, hT⟩) 0).mp hlt m (Nat.zero_le m)]
    set n := (max N N₀ + 1) * T
    have hmul : max N N₀ + 1 ≤ n := Nat.le_mul_of_pos_right _ hT
    have hfn : f n = 0 := by
      have hp_eval := hP n (by omega)
      rwa [show (⟨n % T, Nat.mod_lt n hT⟩ : Fin T) = ⟨0, hT⟩ from Fin.ext (Nat.mul_mod_left _ _),
        hp0, eval_zero] at hp_eval
    have hle := hlow n (by omega); rw [pow_zero, mul_one, hfn] at hle; linarith
  · have hpk : (P ⟨0, hT⟩).degree ≤ (k : WithBot ℕ) :=
      (degree_le_iff_coeff_zero _ _).mpr fun m hm ↦
        (degree_lt_iff_coeff_zero _ (k + 1)).mp hlt m
          (Nat.succ_le_of_lt (WithBot.coe_lt_coe.mp hm))
    obtain ⟨M, _, hM⟩ := rat_poly_abs_bound_of_degree_le hpk
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt_rat (M / c)
    set m := max (max N N₀ + 1) (m₀ + 1); set n := m * T
    have hmn_le : m ≤ n := Nat.le_mul_of_pos_right m hT
    have hn1 : 1 ≤ n := by omega
    have hfn : f n = (P ⟨0, hT⟩).eval (n : ℚ) := by
      simpa [show (⟨n % T, Nat.mod_lt n hT⟩ : Fin T) = ⟨0, hT⟩ from
        Fin.ext (Nat.mul_mod_left _ _)] using hP n (by omega)
    have hmul : (c * (n : ℚ)) * (n : ℚ) ^ k ≤ M * (n : ℚ) ^ k := by
      have hlb : c * (n : ℚ) ^ (k + 1) ≤ f n := hlow n (by omega)
      have hub : f n ≤ M * (n : ℚ) ^ k := hfn ▸ (le_abs_self _).trans (hM n hn1)
      simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hlb.trans hub
    have hcn_le : c * (n : ℚ) ≤ M :=
      le_of_mul_le_mul_right hmul (pow_pos (by exact_mod_cast hn1) k)
    have hmn : (m₀ : ℚ) < (n : ℚ) := by exact_mod_cast (show m₀ < n by omega)
    have hdiv := (div_lt_iff₀ hc).mp (hm₀.trans hmn)
    linarith

/-- **Polynomial sandwich criterion over `ℚ`**: if `f : ℕ → ℚ` is eventually a quasi-polynomial
and satisfies `c₁ * (n : ℚ) ^ d ≤ f n ≤ c₂ * (n : ℚ) ^ d` for `n ≥ N₀` with `c₁ > 0`, then `f` has
eventual exact degree `d`. -/
theorem EventuallyIsQuasiPolynomialOfDegree.of_sandwich {d : ℕ} {f : ℕ → ℚ}
    (hf : EventuallyIsQuasiPolynomial ℚ f) {c₁ c₂ : ℚ} (hc₁ : 0 < c₁) {N₀ : ℕ}
    (h : ∀ n ≥ N₀, c₁ * (n : ℚ) ^ d ≤ f n ∧ f n ≤ c₂ * (n : ℚ) ^ d) :
    EventuallyIsQuasiPolynomialOfDegree ℚ d f := by
  obtain ⟨T, hTf⟩ := (eventuallyIsQuasiPolynomial_def ℚ).mp hf
  obtain ⟨hT, N, P, hP⟩ := (eventuallyIsQuasiPolynomialOfPeriod_def ℚ).mp hTf
  suffices hdeg : ∀ r : Fin T, (P r).degree ≤ (d : WithBot ℕ) from
    EventuallyIsQuasiPolynomialOfDegreeLE.exact_of_lower_bound ⟨T, hT, N, P, hdeg, hP⟩ hc₁
      (fun n hn ↦ (h n hn).1)
  intro r; by_contra hnot
  have hgt : (d : WithBot ℕ) < (P r).degree := lt_of_not_ge hnot
  rcases hdeg_eq : (P r).degree with _ | D
  · rw [hdeg_eq] at hgt; exact not_lt_bot hgt
  · have hdD : d < D := WithBot.coe_lt_coe.mp (by rwa [hdeg_eq] at hgt)
    set a : ℚ := (P r).coeff D
    have ha_pos : 0 < |a| := abs_pos.mpr (coeff_ne_zero_of_eq_degree hdeg_eq)
    let Q : ℚ[X] := P r - monomial D a
    have hQ_deg : Q.degree ≤ ((D - 1 : ℕ) : WithBot ℕ) :=
      (degree_le_iff_coeff_zero _ _).mpr fun m hm ↦ by
        have hmD : D ≤ m := by have hlt_m : D - 1 < m := WithBot.coe_lt_coe.mp hm; omega
        simp only [Q, coeff_sub, coeff_monomial]
        rcases eq_or_lt_of_le hmD with rfl | hlt_m
        · simp [a]
        · rw [Finsupp.single_eq_of_ne' hlt_m.ne, sub_zero]
          exact coeff_eq_zero_of_degree_lt (by rw [hdeg_eq]; exact WithBot.coe_lt_coe.mpr hlt_m)
    obtain ⟨M₁, _, hM₁⟩ := rat_poly_abs_bound_of_degree_le hQ_deg
    set C₀ : ℚ := max |c₁| |c₂| + M₁
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt_rat (C₀ / |a|)
    set m := max (max N N₀ + 1) (m₀ + 1); set n := m * T + r.val
    have hmT : m ≤ m * T := Nat.le_mul_of_pos_right m hT
    have hn1 : 1 ≤ n := by omega
    have hfn_eq : f n = a * (n : ℚ) ^ D + Q.eval (n : ℚ) := by
      have hp_eval := hP n (by omega)
      rw [show (⟨n % T, Nat.mod_lt n hT⟩ : Fin T) = r from Fin.ext <| by
        dsimp only [n]; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]]
        at hp_eval
      rw [hp_eval, show P r = monomial D a + Q by simp [Q], eval_add, eval_monomial]
    have hfn_abs : |f n| ≤ max |c₁| |c₂| * (n : ℚ) ^ (D - 1) := by
      have hbd := h n (by omega); have hn_nn : (0 : ℚ) ≤ (n : ℚ) ^ d := by positivity
      have hneg : -max |c₁| |c₂| ≤ c₁ := by linarith [neg_abs_le c₁, le_max_left |c₁| |c₂|]
      have habs_d : |f n| ≤ max |c₁| |c₂| * (n : ℚ) ^ d := abs_le.mpr
        ⟨by simpa only [neg_mul] using (mul_le_mul_of_nonneg_right hneg hn_nn).trans hbd.1,
         hbd.2.trans (mul_le_mul_of_nonneg_right
           ((le_abs_self c₂).trans (le_max_right |c₁| |c₂|)) hn_nn)⟩
      exact habs_d.trans <| mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by exact_mod_cast hn1) (by omega)) (by positivity)
    have hlead_abs : |a| * (n : ℚ) ^ D ≤ C₀ * (n : ℚ) ^ (D - 1) := by
      calc |a| * (n : ℚ) ^ D = |a * (n : ℚ) ^ D| := by rw [abs_mul, abs_pow, Nat.abs_cast]
        _ = |f n + -Q.eval (n : ℚ)| := by rw [show a * (n : ℚ) ^ D = f n + -Q.eval (n : ℚ) by
            linarith]
        _ ≤ |f n| + |Q.eval (n : ℚ)| := (abs_add_le _ _).trans_eq (by rw [abs_neg])
        _ ≤ C₀ * (n : ℚ) ^ (D - 1) := by
            simpa [C₀, add_mul] using add_le_add hfn_abs (hM₁ n hn1)
    have hmul : (|a| * (n : ℚ)) * (n : ℚ) ^ (D - 1) ≤ C₀ * (n : ℚ) ^ (D - 1) := by
      conv_lhs at hlead_abs => rw [show D = (D - 1) + 1 by omega, pow_succ']
      simpa [mul_assoc] using hlead_abs
    have han_le : |a| * (n : ℚ) ≤ C₀ :=
      le_of_mul_le_mul_right hmul (pow_pos (by exact_mod_cast hn1) _)
    have hmn : (m₀ : ℚ) < (n : ℚ) := by exact_mod_cast (show m₀ < n by omega)
    have hdiv := (div_lt_iff₀ ha_pos).mp (hm₀.trans hmn)
    linarith

end SandwichCriterion

/-! ### Exact-degree witnesses for Euclidean division -/

section NatDivWitnesses

/-- Over any field `K` of characteristic zero and `0 < d`, `n ↦ ((n / d : ℕ) : K)` is a
quasi-polynomial of period `d` and exact degree `1`. -/
theorem isQuasiPolynomialOfPeriodAndDegree_natDiv {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (hd : 0 < d) :
    IsQuasiPolynomialOfPeriodAndDegree K d 1 (fun n : ℕ ↦ ((n / d : ℕ) : K)) := by
  have hdiv : ∀ n : ℕ, ((n / d : ℕ) : K) =
      (C ((d : K)⁻¹) * (X - C ((n % d : ℕ) : K))).eval (n : K) := fun n ↦ by
    have hnd : (n : K) = (d : K) * ((n / d : ℕ) : K) + ((n % d : ℕ) : K) := by
      exact_mod_cast (Nat.div_add_mod n d).symm
    have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    simp only [eval_mul, eval_C, eval_sub, eval_X, hnd, add_sub_cancel_right]
    rw [← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
  have hd_inv : ((d : K)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
  have hdeg : ∀ r : Fin d, (C ((d : K)⁻¹) * (X - C (r.val : K))).degree = (1 : WithBot ℕ) :=
    fun r ↦ by
      rw [degree_mul, degree_C hd_inv, degree_X_sub_C, zero_add]
  exact ⟨hd, fun r ↦ C ((d : K)⁻¹) * (X - C (r.val : K)), fun r ↦ (hdeg r).le,
    ⟨⟨0, hd⟩, hdeg ⟨0, hd⟩⟩, hdiv⟩

/-- Over any field `K` of characteristic zero and `0 < d`, `n ↦ ((n / d : ℕ) : K)` has exact
quasi-polynomial degree `1`. -/
theorem isQuasiPolynomialOfDegree_natDiv {K : Type*} [Field K] [CharZero K] {d : ℕ} (hd : 0 < d) :
    IsQuasiPolynomialOfDegree K 1 (fun n : ℕ ↦ ((n / d : ℕ) : K)) :=
  ⟨d, isQuasiPolynomialOfPeriodAndDegree_natDiv hd⟩

/-- `n ↦ ((n / 2 : ℕ) : ℚ)` is a quasi-polynomial of period `2` and exact degree `1`. -/
theorem isQuasiPolynomialOfPeriodAndDegree_natDiv_two :
    IsQuasiPolynomialOfPeriodAndDegree ℚ 2 1 (fun n : ℕ ↦ ((n / 2 : ℕ) : ℚ)) :=
  isQuasiPolynomialOfPeriodAndDegree_natDiv (by norm_num)

/-- Negative witness: `n ↦ ((n / 2 : ℕ) : ℚ)` is not eventually a quasi-polynomial of degree `0`. -/
theorem not_eventuallyIsQuasiPolynomialOfDegreeLE_zero_natDiv_two :
    ¬ EventuallyIsQuasiPolynomialOfDegreeLE ℚ 0 (fun n : ℕ ↦ ((n / 2 : ℕ) : ℚ)) := fun h0 ↦ by
  have h1 : EventuallyIsQuasiPolynomialOfDegree ℚ 1 (fun n : ℕ ↦ ((n / 2 : ℕ) : ℚ)) :=
    ⟨2, isQuasiPolynomialOfPeriodAndDegree_natDiv_two.eventually⟩
  have hle := h1.le_of_degreeLE h0
  omega

end NatDivWitnesses

end Combinatorics

