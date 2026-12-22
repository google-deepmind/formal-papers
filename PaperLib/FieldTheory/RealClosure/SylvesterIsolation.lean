module

public import PaperLib.FieldTheory.RealClosure.BudanFourier
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Polynomial.Sturm.Sequence
public import Mathlib.Data.Dyadic.Basic

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.List.SignVariations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Eval.OneSided
import TauCeti.Algebra.Polynomial.Sturm.GCD
import TauCeti.Algebra.Polynomial.Sturm.Local
import TauCeti.Algebra.Polynomial.Sturm.OneSided
import TauCeti.Algebra.Polynomial.Sturm.Sequence
import TauCeti.Algebra.Polynomial.Sturm.SignedRemainders
import TauCeti.Algebra.Polynomial.Sturm.Signs
import TauCeti.Algebra.Polynomial.Sturm.Tarski

/-!
# Sylvester's Theorem, Thomas's Multiplicity Counting, and Dyadic Real Root Isolation

This module formalizes Sylvester's generalized root-counting theorem with arbitrary extended
endpoints, Thomas's recursive Sturm/Sylvester multiplicity counting, and explicit dyadic Sturm
bisection for real root isolation over ordered real closed fields:

1. **Sylvester and reduced Sturm sequences (`Polynomial.sylvesterSeq`,
   `Polynomial.reducedSturmSeq`, `Polynomial.reducedSylvesterSeq`)**:
   defines `sturmSeq f (f' * g)` and its coprime reduction by the terminal remainder (associated
   to `gcd`), proving nonvanishing, terminal normalization to `1`, the Euclidean division
   recurrence, and absence of common roots of consecutive entries.
2. **Sylvester's and Sturm's theorems (`Polynomial.signVariationsLeft_reducedSylvesterSeq`,
   `Polynomial.signVariationsRight_reducedSylvesterSeq`, `Polynomial.sylvester_theorem`,
   `Polynomial.sturm_theorem`, `Polynomial.sturmCountIoc`)**:
   proves the exact one-sided local variation jumps over any ordered field and deduces
   Sylvester's theorem on `(a, b]` (for `g > 0`) and `[a, b)` (for `g < 0`) for arbitrary
   `a < b` in `WithBot (WithTop R)`, with finite, `EReal`, and Sturm (`g = ±1`, `(⊥, ⊤]`)
   specializations.
3. **Thomas's recursive multiplicity counting (`Polynomial.sylvesterMultiplicityCount`,
   `Polynomial.sturmMultiplicityCount`, `Polynomial.sylvesterMultiplicityCount_eq`,
   `Polynomial.sturmMultiplicityCount_eq_countRootsIoc`)**:
   iterates Sylvester/Sturm counting along `f ↦ gcd f f'` to count roots with multiplicity.
4. **Dyadic real root isolation (`Polynomial.IsDyadicIsolatingList`, `Polynomial.dyadicMid`,
   `Polynomial.sturmBisect`, `Polynomial.isolateRealRoots`,
   `Polynomial.isDyadicIsolatingList_isolateRealRoots`,
   `Polynomial.isDyadicIsolatingList_of_sturmCount`)**:
   isolates all roots of a nonzero polynomial over an Archimedean ordered real closed field into
   sorted dyadic intervals of width `< ε`, plus a direct Sturm-count verification criterion.
5. **Non-vacuity and sharpness witnesses**:
   verifies half-open endpoint exactness, double-root multiplicity separation, and dyadic
   isolation of `±√2` over `ℝ`.

## Main declarations

- `Polynomial.sylvesterSeq`, `Polynomial.reducedSturmSeq`, `Polynomial.reducedSylvesterSeq`
- `Polynomial.map_mul_last_reducedSturmSeq`, `Polynomial.associated_getLast_sturmSeq_gcd`,
  `Polynomial.reducedSturmSeq_recurrence`, `Polynomial.reducedSturmSeq_consecutive_not_both_root`
- `Polynomial.signVariationsLeft_reducedSylvesterSeq`,
  `Polynomial.signVariationsRight_reducedSylvesterSeq`
- `Polynomial.sylvester_theorem`, `Polynomial.sylvester_theorem_ereal`,
  `Polynomial.sylvester_theorem_finite`
- `Polynomial.sturmCountIoc`, `Polynomial.sturm_theorem`, `Polynomial.sturm_theorem_int`,
  `Polynomial.sturm_theorem_ereal`, `Polynomial.sturm_theorem_Ioc`,
  `Polynomial.sturm_theorem_Ico`, `Polynomial.sturm_theorem_univ`
- `Polynomial.sylvesterMultiplicityCount`, `Polynomial.sturmMultiplicityCount`,
  `Polynomial.sylvesterMultiplicityCount_eq`,
  `Polynomial.sylvesterMultiplicityCount_one_eq_countRootsIoc`,
  `Polynomial.sturmMultiplicityCount_eq_countRootsIoc`
- `Polynomial.IsDyadicIsolatingList`, `Polynomial.dyadicMid`, `Polynomial.sturmBisect`,
  `Polynomial.exists_dyadic_root_bound`, `Polynomial.exists_sturmBisect_depth`,
  `Polynomial.isolateRealRoots`, `Polynomial.isDyadicIsolatingList_isolateRealRoots`,
  `Polynomial.exists_dyadic_isolating_intervals`, `Polynomial.isDyadicIsolatingList_of_sturmCount`

## References

* Jordy Lopez Garcia, Kelly Maluccio, Frank Sottile, Thomas Yahl, *Real solutions to systems of
  polynomial equations in Macaulay2*, arXiv:2208.05576 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

open SignType Set

/-! ### Sylvester sequence and reduced Sturm / Sylvester sequences -/

section Sequences

variable {K : Type*} [Field K] [DecidableEq K]

/-- The Sylvester signed remainder sequence `sturmSeq f (f.derivative * g)`. -/
@[expose] noncomputable def sylvesterSeq (f g : K[X]) : List K[X] :=
  sturmSeq f (f.derivative * g)

/-- Definitional unfolding of `Polynomial.sylvesterSeq`. -/
theorem sylvesterSeq_def (f g : K[X]) : sylvesterSeq f g = sturmSeq f (f.derivative * g) := rfl

@[simp]
theorem sylvesterSeq_zero_left (g : K[X]) : sylvesterSeq (0 : K[X]) g = [] := by
  simp [sylvesterSeq_def]

@[simp, grind =]
theorem sylvesterSeq_one_eq (f : K[X]) : sylvesterSeq f 1 = sturmSeq f f.derivative := by
  simp [sylvesterSeq_def]

@[simp]
theorem sylvesterSeq_zero_right (f : K[X]) :
    sylvesterSeq f 0 = if f = 0 then [] else [f] := by simp [sylvesterSeq_def]

@[simp]
theorem sylvesterSeq_eq_nil_iff {f g : K[X]} : sylvesterSeq f g = [] ↔ f = 0 :=
  sturmSeq_eq_nil_iff

/-- Every entry of `sylvesterSeq f g` is nonzero. -/
theorem sylvesterSeq_ne_zero {f g s : K[X]} (hs : s ∈ sylvesterSeq f g) : s ≠ 0 :=
  ne_zero_of_mem_sturmSeq hs

/-- The reduced Sturm sequence of `p` and `q`, dividing every entry of `sturmSeq p q` by its
final nonzero remainder so that the sequence ends at `1`. -/
@[expose] noncomputable def reducedSturmSeq (p q : K[X]) : List K[X] :=
  match (sturmSeq p q).getLast? with
  | some s => (sturmSeq p q).map (· / s)
  | none => []

/-- Definitional characterization of `Polynomial.reducedSturmSeq`. -/
theorem reducedSturmSeq_def (p q : K[X]) :
    reducedSturmSeq p q =
      match (sturmSeq p q).getLast? with
      | some s => (sturmSeq p q).map (· / s)
      | none => [] := rfl

@[simp]
theorem reducedSturmSeq_zero_left (q : K[X]) : reducedSturmSeq (0 : K[X]) q = [] := by
  simp [reducedSturmSeq_def]

/-- When `(sturmSeq p q).getLast? = some s`, `reducedSturmSeq p q` equals
`(sturmSeq p q).map (· / s)`. -/
theorem reducedSturmSeq_eq_map_div {p q s : K[X]} (hs : (sturmSeq p q).getLast? = some s) :
    reducedSturmSeq p q = (sturmSeq p q).map (· / s) := by simp [reducedSturmSeq_def, hs]

@[simp]
theorem reducedSturmSeq_eq_nil_iff {p q : K[X]} : reducedSturmSeq p q = [] ↔ p = 0 := by
  by_cases hp : p = 0
  · simp [hp]
  · obtain ⟨s, hs, _⟩ := TauCeti.exists_getLast?_sturmSeq_associated_gcd hp
    rw [reducedSturmSeq_eq_map_div hs, List.map_eq_nil_iff, sturmSeq_eq_nil_iff]

/-- Multiplying every entry of `reducedSturmSeq p q` by the final remainder `s` recovers
`sturmSeq p q`. -/
theorem map_mul_last_reducedSturmSeq {p q s : K[X]} (hs : (sturmSeq p q).getLast? = some s) :
    (reducedSturmSeq p q).map (s * ·) = sturmSeq p q := by
  have hs0 : s ≠ 0 := ne_zero_of_mem_sturmSeq (List.mem_of_getLast? hs)
  obtain ⟨hsp, hsq⟩ := TauCeti.getLast?_sturmSeq_dvd hs
  rw [reducedSturmSeq_eq_map_div hs, List.map_map]
  conv_rhs => rw [← List.map_id (sturmSeq p q)]
  exact List.map_congr_left fun r hr ↦
    EuclideanDomain.mul_div_cancel' hs0 (dvd_of_mem_sturmSeq hsp hsq hr)

/-- Every entry of `reducedSturmSeq p q` is nonzero. -/
theorem reducedSturmSeq_ne_zero {p q t : K[X]} (ht : t ∈ reducedSturmSeq p q) : t ≠ 0 := by
  by_cases hp : p = 0
  · simp [hp] at ht
  obtain ⟨s, hs, _⟩ := TauCeti.exists_getLast?_sturmSeq_associated_gcd hp
  have hmem : s * t ∈ sturmSeq p q :=
    map_mul_last_reducedSturmSeq hs ▸ List.mem_map.mpr ⟨t, ht, rfl⟩
  exact right_ne_zero_of_mul (ne_zero_of_mem_sturmSeq hmem)

/-- For `p ≠ 0`, the final entry of `reducedSturmSeq p q` is `1`. -/
theorem getLast?_reducedSturmSeq {p : K[X]} (hp : p ≠ 0) (q : K[X]) :
    (reducedSturmSeq p q).getLast? = some 1 := by
  obtain ⟨s, hs, _⟩ := TauCeti.exists_getLast?_sturmSeq_associated_gcd hp
  have hs0 : s ≠ 0 := ne_zero_of_mem_sturmSeq (List.mem_of_getLast? hs)
  rw [reducedSturmSeq_eq_map_div hs, List.getLast?_map, hs, Option.map_some,
    EuclideanDomain.div_self hs0]

/-- The final remainder of `sturmSeq p q` is associated to `EuclideanDomain.gcd p q`. -/
theorem associated_getLast_sturmSeq_gcd {p q s : K[X]} (hs : (sturmSeq p q).getLast? = some s) :
    Associated s (EuclideanDomain.gcd p q) := by
  obtain ⟨hsp, hsq⟩ := TauCeti.getLast?_sturmSeq_dvd hs
  exact associated_of_dvd_dvd (EuclideanDomain.dvd_gcd hsp hsq)
    (dvd_of_mem_sturmSeq (EuclideanDomain.gcd_dvd_left p q)
      (EuclideanDomain.gcd_dvd_right p q) (List.mem_of_getLast? hs))

/-- When `p ≠ 0`, `reducedSturmSeq p 0 = [1]`. -/
theorem reducedSturmSeq_zero_right {p : K[X]} (hp : p ≠ 0) : reducedSturmSeq p 0 = [1] := by
  rw [reducedSturmSeq_eq_map_div (by simp [hp] : (sturmSeq p 0).getLast? = some p)]; simp [hp]

/-- Consecutive entries of `reducedSturmSeq p q` satisfy `g₀ = u * g₁ - g₂` for some `u`. -/
theorem reducedSturmSeq_recurrence {p q g₀ g₁ g₂ : K[X]} {i : ℕ}
    (h0 : (reducedSturmSeq p q)[i]? = some g₀)
    (h1 : (reducedSturmSeq p q)[i + 1]? = some g₁)
    (h2 : (reducedSturmSeq p q)[i + 2]? = some g₂) :
    ∃ u : K[X], g₀ = u * g₁ - g₂ := by
  have hp : p ≠ 0 := by rintro rfl; simp at h0
  obtain ⟨s, hs, _⟩ := TauCeti.exists_getLast?_sturmSeq_associated_gcd hp
  have hs0 : s ≠ 0 := ne_zero_of_mem_sturmSeq (List.mem_of_getLast? hs)
  have hmap := map_mul_last_reducedSturmSeq hs
  have hmod : s * g₂ = -(s * g₀) % (s * g₁) := eq_neg_mod_of_getElem?_sturmSeq
    (by rw [← hmap, List.getElem?_map, h0]; rfl)
    (by rw [← hmap, List.getElem?_map, h1]; rfl)
    (by rw [← hmap, List.getElem?_map, h2]; rfl)
  refine ⟨(s * g₀) / (s * g₁), mul_left_cancel₀ hs0 ?_⟩
  have hdiv := EuclideanDomain.mod_add_div (s * g₀) (s * g₁)
  rw [neg_mod] at hmod
  linear_combination -hdiv + hmod

/-- Consecutive entries of `reducedSturmSeq p q` share no common root in `K`. -/
theorem reducedSturmSeq_consecutive_not_both_root {p q g₀ g₁ : K[X]} {i : ℕ}
    (h0 : (reducedSturmSeq p q)[i]? = some g₀)
    (h1 : (reducedSturmSeq p q)[i + 1]? = some g₁) {c : K} (hc0 : g₀.eval c = 0) :
    g₁.eval c ≠ 0 := by
  intro hc1
  have hp : p ≠ 0 := by rintro rfl; simp at h0
  set gs := reducedSturmSeq p q
  have hlen : i + 1 < gs.length := (List.getElem?_eq_some_iff.mp h1).1
  have hprop : ∀ k : ℕ, (hk : i + k < gs.length) → (gs[i + k]).eval c = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      match k with
      | 0 => exact (Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans h0)) ▸ hc0
      | 1 => exact (Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans h1)) ▸ hc1
      | m + 2 =>
        have hm0 : i + m < gs.length := by omega
        have hm1 : i + (m + 1) < gs.length := by omega
        obtain ⟨u, hu⟩ := reducedSturmSeq_recurrence (List.getElem?_eq_getElem hm0)
          (by simp [Nat.add_assoc, List.getElem?_eq_getElem hm1] :
            gs[(i + m) + 1]? = some gs[i + (m + 1)])
          (by simp [Nat.add_assoc, List.getElem?_eq_getElem hk] :
            gs[(i + m) + 2]? = some gs[i + (m + 2)])
        have hev := congrArg (eval c) hu
        simp only [eval_sub, eval_mul, ih m (by omega) hm0, ih (m + 1) (by omega) hm1,
          mul_zero, zero_sub] at hev
        exact neg_eq_zero.mp hev.symm
  have hlast_lt : gs.length - 1 < gs.length := Nat.sub_lt (by omega) one_pos
  have hlast_eval : (gs[gs.length - 1]).eval c = 0 := by
    simpa [show i + (gs.length - 1 - i) = gs.length - 1 by omega] using
      hprop (gs.length - 1 - i) (by omega)
  have hlast_eq : gs[gs.length - 1] = 1 := Option.some.inj <| by
    rw [← List.getElem?_eq_getElem hlast_lt, ← List.getLast?_eq_getElem?]
    exact getLast?_reducedSturmSeq hp q
  rw [hlast_eq, eval_one] at hlast_eval
  exact one_ne_zero hlast_eval

/-- The reduced Sylvester sequence `reducedSturmSeq f (f.derivative * g)`. -/
@[expose] noncomputable def reducedSylvesterSeq (f g : K[X]) : List K[X] :=
  reducedSturmSeq f (f.derivative * g)

/-- Definitional unfolding of `Polynomial.reducedSylvesterSeq`. -/
theorem reducedSylvesterSeq_def (f g : K[X]) :
    reducedSylvesterSeq f g = reducedSturmSeq f (f.derivative * g) := rfl

@[simp]
theorem reducedSylvesterSeq_zero_left (g : K[X]) : reducedSylvesterSeq (0 : K[X]) g = [] := by
  simp [reducedSylvesterSeq_def]

@[simp, grind =]
theorem reducedSylvesterSeq_one (f : K[X]) :
    reducedSylvesterSeq f 1 = reducedSturmSeq f f.derivative := by simp [reducedSylvesterSeq_def]

/-- For `f ≠ 0`, `reducedSylvesterSeq f 0 = [1]`. -/
theorem reducedSylvesterSeq_zero_right {f : K[X]} (hf : f ≠ 0) :
    reducedSylvesterSeq f 0 = [1] := by
  simpa [reducedSylvesterSeq_def] using reducedSturmSeq_zero_right hf

/-- Every entry of `reducedSylvesterSeq f g` is nonzero. -/
theorem reducedSylvesterSeq_ne_zero {f g t : K[X]} (ht : t ∈ reducedSylvesterSeq f g) : t ≠ 0 :=
  reducedSturmSeq_ne_zero ht

/-- For `f ≠ 0`, the final entry of `reducedSylvesterSeq f g` is `1`. -/
theorem getLast?_reducedSylvesterSeq {f : K[X]} (hf : f ≠ 0) (g : K[X]) :
    (reducedSylvesterSeq f g).getLast? = some 1 := getLast?_reducedSturmSeq hf _

/-- Multiplying every entry of `reducedSylvesterSeq f g` by the final remainder `s` recovers
`sylvesterSeq f g`. -/
theorem map_mul_last_reducedSylvesterSeq {f g s : K[X]}
    (hs : (sylvesterSeq f g).getLast? = some s) :
    (reducedSylvesterSeq f g).map (s * ·) = sylvesterSeq f g := map_mul_last_reducedSturmSeq hs

end Sequences

/-! ### Local one-sided jumps and Sylvester's theorem -/

section LocalSylvester

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma isAlternating_reducedSturmSeq (p q : R[X]) :
    TauCeti.Sturm.IsAlternating (reducedSturmSeq p q) := by
  have hsign : TauCeti.Sturm.IsSignedRemainderSeq (reducedSturmSeq p q) := by
    by_cases hp : p = 0
    · rw [hp, reducedSturmSeq_zero_left]; exact ⟨by simp, by simp, by simp⟩
    obtain ⟨s, hs, _⟩ := TauCeti.exists_getLast?_sturmSeq_associated_gcd hp
    refine TauCeti.Sturm.IsSignedRemainderSeq.cancel
      (ne_zero_of_mem_sturmSeq (List.mem_of_getLast? hs)) ?_
    rw [map_mul_last_reducedSturmSeq hs]
    exact TauCeti.Sturm.IsSignedRemainderSeq.sturmSeq p q
  refine hsign.isAlternating fun r hr x ↦ ?_
  by_cases hp : p = 0
  · simp [hp] at hr
  rw [getLast?_reducedSturmSeq hp q] at hr; cases hr; simp

private lemma isAlternating_signVariationsOneSided_eq_at {cs : List R[X]}
    (halt : TauCeti.Sturm.IsAlternating cs) {c : R}
    (hfront : ∀ q, cs.head? = some q → q.eval c ≠ 0) :
    TauCeti.Sturm.signVariationsLeft cs c = TauCeti.Sturm.signVariationsAt cs c ∧
      TauCeti.Sturm.signVariationsRight cs c = TauCeti.Sturm.signVariationsAt cs c := by
  constructor
  · obtain ⟨l, hlc, hl⟩ := cs.exists_signs_left c
    obtain ⟨x, hlx, hxc⟩ := exists_between hlc
    rw [← TauCeti.Sturm.signVariationsAt_eq_left fun q hq ↦ hl q hq x ⟨hlx, hxc⟩]
    exact halt.signVariationsAt_eq x c
      (fun q hq ↦ eval_ne_zero_of_sign_eq_derivSignLeft (halt.nonzero q hq) (hl q hq x ⟨hlx, hxc⟩))
      hfront fun q hq hqc ↦ by rw [hl q hq x ⟨hlx, hxc⟩, derivSignLeft_eq_sign_eval q hqc]
  · obtain ⟨u, hcu, hu⟩ := cs.exists_signs_right c
    obtain ⟨x, hcx, hxu⟩ := exists_between hcu
    rw [← TauCeti.Sturm.signVariationsAt_eq_right fun q hq ↦ hu q hq x ⟨hcx, hxu⟩]
    exact halt.signVariationsAt_eq x c
      (fun q hq ↦ eval_ne_zero_of_sign_eq_derivSignRight (halt.nonzero q hq) (hu q hq x ⟨hcx, hxu⟩))
      hfront fun q hq hqc ↦ by rw [hu q hq x ⟨hcx, hxu⟩, derivSignRight_eq_sign_eval q hqc]

private lemma signType_self_local (s : SignType) : SignType.sign s = s := by
  cases s <;> rfl

private lemma local_reducedSylvesterSeq_jumps {f : R[X]} (hf : f ≠ 0) (g : R[X]) (c : R) :
    TauCeti.Sturm.signVariationsLeft (reducedSylvesterSeq f g) c =
        TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f g) c +
          (if f.eval c = 0 ∧ 0 < g.eval c then 1 else 0) ∧
      TauCeti.Sturm.signVariationsRight (reducedSylvesterSeq f g) c =
        TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f g) c +
          (if f.eval c = 0 ∧ g.eval c < 0 then 1 else 0) := by
  set gs := reducedSylvesterSeq f g
  have halt : TauCeti.Sturm.IsAlternating gs := isAlternating_reducedSturmSeq f (f.derivative * g)
  obtain ⟨s, hs, _⟩ := TauCeti.exists_getLast?_sturmSeq_associated_gcd (q := f.derivative * g) hf
  have hs0 : s ≠ 0 := ne_zero_of_mem_sturmSeq (List.mem_of_getLast? hs)
  have hmap : gs.map (s * ·) = sturmSeq f (g * f.derivative) := by
    rw [mul_comm g f.derivative]; exact map_mul_last_reducedSylvesterSeq hs
  have hseed_raw : TauCeti.Sturm.IsTarskiSeed f g
      ((sturmSeq f (g * f.derivative)).tail.head?.getD 0) :=
    (TauCeti.Sturm.IsTarskiSeed.mul_derivative f g).sturmSeq
  cases hgs : gs with
  | nil =>
    have hnil : reducedSylvesterSeq f g = [] := hgs
    rw [reducedSylvesterSeq_def, reducedSturmSeq_eq_nil_iff] at hnil
    exact absurd hnil hf
  | cons g₀ rest =>
    cases rest with
    | nil =>
      rw [hgs] at hmap
      have hsturm : sturmSeq f (g * f.derivative) = [s * g₀] := by simpa using hmap.symm
      rw [hsturm] at hseed_raw
      simp only [List.tail_cons, List.head?_nil, Option.getD_none] at hseed_raw
      have hnotL : ¬ (f.eval c = 0 ∧ 0 < g.eval c) := fun ⟨hfc, hgc⟩ ↦
        hgc.ne' (hseed_raw.eval_eq_zero hf hfc)
      have hnotR : ¬ (f.eval c = 0 ∧ g.eval c < 0) := fun ⟨hfc, hgc⟩ ↦
        hgc.ne (hseed_raw.eval_eq_zero hf hfc)
      simp [hnotL, hnotR]
    | cons g₁ rest' =>
      rw [hgs] at hmap halt
      have hsturm : sturmSeq f (g * f.derivative) = (s * g₀) :: (s * g₁) :: rest'.map (s * ·) := by
        simpa using hmap.symm
      have hf_eq : f = s * g₀ := Option.some.inj <| by
        simpa [head?_sturmSeq hf] using congrArg List.head? hsturm
      have hseed : TauCeti.Sturm.IsTarskiSeed (s * g₀) g (s * g₁) := by
        rw [hsturm] at hseed_raw; simpa [hf_eq] using hseed_raw
      by_cases hg0 : g₀.eval c = 0
      · have hfc : f.eval c = 0 := by rw [hf_eq, eval_mul, hg0, mul_zero]
        have hg1 : g₁.eval c ≠ 0 := halt.second_eval_ne_zero hg0
        obtain ⟨htailL, htailR⟩ := isAlternating_signVariationsOneSided_eq_at halt.tail
          (fun q hq ↦ by cases hq; exact hg1)
        have hVat : TauCeti.Sturm.signVariationsAt (g₀ :: g₁ :: rest') c =
            TauCeti.Sturm.signVariationsAt (g₁ :: rest') c := by
          rw [TauCeti.Sturm.signVariationsAt_def, List.map_cons, hg0, List.signVariations_zero_cons,
            TauCeti.Sturm.signVariationsAt_def]
        have hg0' : g₀.derivative.eval c ≠ 0 := hseed.derivative_eval_ne_zero_of_mul hs0 hg0 hg1
        have hg0L : g₀.derivSignLeft c = -SignType.sign (g₀.derivative.eval c) := by
          have hd := derivSignLeft_derivative_of_isRoot hg0
          rw [derivSignLeft_eq_sign_eval _ hg0'] at hd
          rw [← neg_neg (g₀.derivSignLeft c), ← hd]
        have hg0R : g₀.derivSignRight c = SignType.sign (g₀.derivative.eval c) := by
          rw [← derivSignRight_derivative_of_isRoot hg0, derivSignRight_eq_sign_eval _ hg0']
        have hg1L : g₁.derivSignLeft c = SignType.sign (g₁.eval c) :=
          derivSignLeft_eq_sign_eval g₁ hg1
        have hg1R : g₁.derivSignRight c = SignType.sign (g₁.eval c) :=
          derivSignRight_eq_sign_eval g₁ hg1
        have hprodL : g₀.derivSignLeft c * g₁.derivSignLeft c = -SignType.sign (g.eval c) := by
          rw [hg0L, hg1L, neg_mul, ← sign_mul, hseed.sign_mul_eq_of_mul hs0 hg0 hg1]
        have hprodR : g₀.derivSignRight c * g₁.derivSignRight c = SignType.sign (g.eval c) := by
          rw [hg0R, hg1R, ← sign_mul, hseed.sign_mul_eq_of_mul hs0 hg0 hg1]
        have hcondL : (-SignType.sign (g.eval c) = -1) ↔ 0 < g.eval c := by
          rw [neg_inj, sign_eq_one_iff]
        have hcondR : (SignType.sign (g.eval c) = -1) ↔ g.eval c < 0 := sign_eq_neg_one_iff
        constructor
        · rw [TauCeti.Sturm.signVariationsLeft_def, List.map_cons, List.signVariations_cons,
            ← TauCeti.Sturm.signVariationsLeft_def, htailL, List.map_cons,
            List.firstSign_cons_of_ne_zero _ (by rw [hg1L]; simpa using hg1)]
          simp only [signType_self_local, hprodL, hVat, hfc, true_and, hcondL, Nat.add_comm]
        · rw [TauCeti.Sturm.signVariationsRight_def, List.map_cons, List.signVariations_cons,
            ← TauCeti.Sturm.signVariationsRight_def, htailR, List.map_cons,
            List.firstSign_cons_of_ne_zero _ (by rw [hg1R]; simpa using hg1)]
          simp only [signType_self_local, hprodR, hVat, hfc, true_and, hcondR, Nat.add_comm]
      · obtain ⟨hL, hR⟩ := isAlternating_signVariationsOneSided_eq_at halt
          (fun q hq ↦ by cases hq; exact hg0)
        have hgz : f.eval c = 0 → g.eval c = 0 := fun hfc ↦ by
          rw [hf_eq, eval_mul] at hfc
          exact hseed.eval_eq_zero_of_mul hs0 ((mul_eq_zero.mp hfc).resolve_right hg0) hg0
        have hnotL : ¬ (f.eval c = 0 ∧ 0 < g.eval c) := fun ⟨hfc, hgc⟩ ↦ hgc.ne' (hgz hfc)
        have hnotR : ¬ (f.eval c = 0 ∧ g.eval c < 0) := fun ⟨hfc, hgc⟩ ↦ hgc.ne (hgz hfc)
        simp [hL, hR, hnotL, hnotR]

/-- Local left-hand variation jump of `reducedSylvesterSeq f g` at `c : R`:
`V_L(c) = V(c) + [f(c) = 0 ∧ 0 < g(c)]`. -/
theorem signVariationsLeft_reducedSylvesterSeq {f : R[X]} (hf : f ≠ 0) (g : R[X]) (c : R) :
    TauCeti.Sturm.signVariationsLeft (reducedSylvesterSeq f g) c =
      TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f g) c +
        if f.eval c = 0 ∧ 0 < g.eval c then 1 else 0 :=
  (local_reducedSylvesterSeq_jumps hf g c).1

/-- Local right-hand variation jump of `reducedSylvesterSeq f g` at `c : R`:
`V_R(c) = V(c) + [f(c) = 0 ∧ g(c) < 0]`. -/
theorem signVariationsRight_reducedSylvesterSeq {f : R[X]} (hf : f ≠ 0) (g : R[X]) (c : R) :
    TauCeti.Sturm.signVariationsRight (reducedSylvesterSeq f g) c =
      TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f g) c +
        if f.eval c = 0 ∧ g.eval c < 0 then 1 else 0 :=
  (local_reducedSylvesterSeq_jumps hf g c).2

omit [IsStrictOrderedRing R] in
private lemma sum_sign_eq_card_pos_sub_neg (S : Finset R) (g : R[X]) :
    (∑ r ∈ S, (SignType.sign (g.eval r) : ℤ)) =
      ((S.filter fun r ↦ 0 < g.eval r).card : ℤ) -
        ((S.filter fun r ↦ g.eval r < 0).card : ℤ) := by
  have hpt (r : R) : (SignType.sign (g.eval r) : ℤ) =
      (if 0 < g.eval r then (1 : ℤ) else 0) - (if g.eval r < 0 then 1 else 0) := by
    rcases lt_trichotomy (g.eval r) 0 with hneg | hzero | hpos
    · simp [sign_neg hneg, hneg, hneg.not_gt]
    · simp [hzero]
    · simp [sign_pos hpos, hpos, hpos.not_gt]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_boole]

omit [Field R] [IsStrictOrderedRing R] in
private lemma card_filter_insert_endpoint {S : Finset R} {P Q T : R → Prop}
    [DecidablePred P] [DecidablePred Q] [DecidablePred T] {c : R} (hc_not : ¬ P c)
    (hiff : ∀ r ∈ S, Q r ↔ P r ∨ r = c) :
    ((S.filter fun r ↦ Q r ∧ T r).card : ℤ) =
      ((S.filter fun r ↦ P r ∧ T r).card : ℤ) + if c ∈ S ∧ T c then 1 else 0 := by
  by_cases hc : c ∈ S ∧ T c
  · have hmem : c ∉ S.filter fun r ↦ P r ∧ T r := fun h ↦ hc_not (Finset.mem_filter.mp h).2.1
    have heq : (S.filter fun r ↦ Q r ∧ T r) = insert c (S.filter fun r ↦ P r ∧ T r) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro ⟨hrS, hrQ, hrT⟩
        exact (hiff r hrS).mp hrQ |>.elim (fun hrP ↦ Or.inr ⟨hrS, hrP, hrT⟩) Or.inl
      · rintro (hr | ⟨hrS, hrP, hrT⟩)
        · subst hr; exact ⟨hc.1, (hiff r hc.1).mpr (Or.inr rfl), hc.2⟩
        · exact ⟨hrS, (hiff r hrS).mpr (Or.inl hrP), hrT⟩
    rw [heq, Finset.card_insert_of_notMem hmem]; simp [hc]
  · have heq : (S.filter fun r ↦ Q r ∧ T r) = (S.filter fun r ↦ P r ∧ T r) :=
      Finset.filter_congr fun r hrS ↦ by
        rw [hiff r hrS]
        exact ⟨fun ⟨h, hrT⟩ ↦ h.elim (fun hrP ↦ ⟨hrP, hrT⟩)
          (fun hrc ↦ absurd ⟨hrc ▸ hrS, hrc ▸ hrT⟩ hc), fun ⟨hrP, hrT⟩ ↦ ⟨Or.inl hrP, hrT⟩⟩
    simp [heq, hc]

private lemma reducedSylvesterSeq_variations_eq_sturmSeq {f : R[X]} (hf : f ≠ 0) (g : R[X]) :
    (∀ x : R, TauCeti.Sturm.signVariationsLeft (reducedSylvesterSeq f g) x =
        TauCeti.Sturm.signVariationsLeft (sturmSeq f (g * f.derivative)) x) ∧
    (∀ x : R, TauCeti.Sturm.signVariationsRight (reducedSylvesterSeq f g) x =
        TauCeti.Sturm.signVariationsRight (sturmSeq f (g * f.derivative)) x) ∧
    TauCeti.Sturm.signVariationsAtBot (reducedSylvesterSeq f g) =
        TauCeti.Sturm.signVariationsAtBot (sturmSeq f (g * f.derivative)) ∧
    TauCeti.Sturm.signVariationsAtTop (reducedSylvesterSeq f g) =
        TauCeti.Sturm.signVariationsAtTop (sturmSeq f (g * f.derivative)) := by
  obtain ⟨s, hs, _⟩ := TauCeti.exists_getLast?_sturmSeq_associated_gcd (q := f.derivative * g) hf
  have hs0 : s ≠ 0 := ne_zero_of_mem_sturmSeq (List.mem_of_getLast? hs)
  have hmap : (reducedSylvesterSeq f g).map (s * ·) = sturmSeq f (g * f.derivative) := by
    rw [mul_comm g f.derivative]; exact map_mul_last_reducedSylvesterSeq hs
  exact ⟨fun x ↦ by rw [← hmap, TauCeti.Sturm.signVariationsLeft_map_mul _ hs0],
    fun x ↦ by rw [← hmap, TauCeti.Sturm.signVariationsRight_map_mul _ hs0],
    by rw [← hmap, TauCeti.Sturm.signVariationsAtBot_map_mul _ hs0],
    by rw [← hmap, TauCeti.Sturm.signVariationsAtTop_map_mul _ hs0]⟩

end LocalSylvester

section SylvesterTheorem

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

private lemma eq_bot_or_top_or_extOf {α : Type*} (a : WithBot (WithTop α)) :
    a = ⊥ ∨ a = ⊤ ∨ ∃ x : α, a = extOf x := by
  rcases a with _ | (_ | x)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨x, rfl⟩)

/-- **Sylvester's Theorem (general extended endpoints)**: for `f ≠ 0`, `g : R[X]`, and `a < b`
in `WithBot (WithTop R)`, the drop in sign variations of `reducedSylvesterSeq f g` from `a` to
`b` equals the number of distinct roots of `f` in `(a, b]` with `g > 0` minus the number of
distinct roots of `f` in `[a, b)` with `g < 0`. -/
theorem sylvester_theorem {f : R[X]} (hf : f ≠ 0) (g : R[X])
    {a b : WithBot (WithTop R)} (hab : a < b) :
    (signVariationsAtExt (reducedSylvesterSeq f g) a : ℤ) -
        (signVariationsAtExt (reducedSylvesterSeq f g) b : ℤ) =
      ((f.roots.toFinset.filter fun r ↦ a < extOf r ∧ extOf r ≤ b ∧ 0 < g.eval r).card : ℤ) -
      ((f.roots.toFinset.filter fun r ↦ a ≤ extOf r ∧ extOf r < b ∧ g.eval r < 0).card : ℤ) := by
  obtain ⟨hVL, hVR, hVBot, hVTop⟩ := reducedSylvesterSeq_variations_eq_sturmSeq hf g
  have hmem_iff (x : R) : x ∈ f.roots.toFinset ↔ f.eval x = 0 := by
    rw [Multiset.mem_toFinset, mem_roots hf, IsRoot.def]
  have hLZ (y : R) : (TauCeti.Sturm.signVariationsLeft (reducedSylvesterSeq f g) y : ℤ) =
      (TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f g) y : ℤ) +
        if f.eval y = 0 ∧ 0 < g.eval y then 1 else 0 := by
    exact_mod_cast signVariationsLeft_reducedSylvesterSeq hf g y
  have hRZ (x : R) : (TauCeti.Sturm.signVariationsRight (reducedSylvesterSeq f g) x : ℤ) =
      (TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f g) x : ℤ) +
        if f.eval x = 0 ∧ g.eval x < 0 then 1 else 0 := by
    exact_mod_cast signVariationsRight_reducedSylvesterSeq hf g x
  rcases eq_bot_or_top_or_extOf a with rfl | rfl | ⟨x, rfl⟩ <;>
    rcases eq_bot_or_top_or_extOf b with rfl | rfl | ⟨y, rfl⟩
  · exact absurd hab (lt_irrefl _)
  · rw [signVariationsAtExt_bot, signVariationsAtExt_top, hVBot, hVTop,
      TauCeti.Sturm.sum_sign_sturmSeq_univ f g, sum_sign_eq_card_pos_sub_neg]
    simp
  · rw [signVariationsAtExt_bot, signVariationsAtExt_extOf]
    have hIio := TauCeti.Sturm.sum_sign_sturmSeq_Iio f g y
    rw [← hVBot, ← hVL y] at hIio
    have hsum := sum_sign_eq_card_pos_sub_neg (f.roots.toFinset.filter (· < y)) g
    rw [Finset.filter_filter, Finset.filter_filter] at hsum
    have hpos_end := card_filter_insert_endpoint (S := f.roots.toFinset) (c := y) (lt_irrefl y)
      (P := fun r ↦ r < y) (Q := fun r ↦ r ≤ y) (T := fun r ↦ 0 < g.eval r)
      (fun r _ ↦ le_iff_lt_or_eq)
    simp only [hmem_iff] at hpos_end
    have hfpos : (f.roots.toFinset.filter fun r ↦
        ⊥ < extOf r ∧ extOf r ≤ extOf y ∧ 0 < g.eval r) =
        f.roots.toFinset.filter fun r ↦ r ≤ y ∧ 0 < g.eval r :=
      Finset.filter_congr fun r _ ↦ by simp
    have hfneg : (f.roots.toFinset.filter fun r ↦
        ⊥ ≤ extOf r ∧ extOf r < extOf y ∧ g.eval r < 0) =
        f.roots.toFinset.filter fun r ↦ r < y ∧ g.eval r < 0 :=
      Finset.filter_congr fun r _ ↦ by simp
    rw [hfpos, hfneg, hpos_end]; linarith [hLZ y]
  · exact absurd hab (not_lt_of_ge le_top)
  · exact absurd hab (lt_irrefl _)
  · exact absurd hab (not_lt_of_ge le_top)
  · exact absurd hab (not_lt_of_ge bot_le)
  · rw [signVariationsAtExt_extOf, signVariationsAtExt_top]
    have hIoi := TauCeti.Sturm.sum_sign_sturmSeq_Ioi f g x
    rw [← hVR x, ← hVTop] at hIoi
    have hsum := sum_sign_eq_card_pos_sub_neg (f.roots.toFinset.filter (x < ·)) g
    rw [Finset.filter_filter, Finset.filter_filter] at hsum
    have hneg_end := card_filter_insert_endpoint (S := f.roots.toFinset) (c := x) (lt_irrefl x)
      (P := fun r ↦ x < r) (Q := fun r ↦ x ≤ r) (T := fun r ↦ g.eval r < 0)
      (fun r _ ↦ by rw [le_iff_lt_or_eq, eq_comm])
    simp only [hmem_iff] at hneg_end
    have hfpos : (f.roots.toFinset.filter fun r ↦
        extOf x < extOf r ∧ extOf r ≤ ⊤ ∧ 0 < g.eval r) =
        f.roots.toFinset.filter fun r ↦ x < r ∧ 0 < g.eval r :=
      Finset.filter_congr fun r _ ↦ by simp
    have hfneg : (f.roots.toFinset.filter fun r ↦
        extOf x ≤ extOf r ∧ extOf r < ⊤ ∧ g.eval r < 0) =
        f.roots.toFinset.filter fun r ↦ x ≤ r ∧ g.eval r < 0 :=
      Finset.filter_congr fun r _ ↦ by simp
    rw [hfpos, hfneg, hneg_end]; linarith [hRZ x]
  · have hxy : x < y := extOf_lt_extOf_iff.mp hab
    rw [signVariationsAtExt_extOf, signVariationsAtExt_extOf]
    have hIoo := TauCeti.Sturm.sum_sign_sturmSeq_Ioo f g hxy
    rw [← hVR x, ← hVL y] at hIoo
    have hsum := sum_sign_eq_card_pos_sub_neg
      (f.roots.toFinset.filter fun r ↦ x < r ∧ r < y) g
    rw [Finset.filter_filter, Finset.filter_filter] at hsum
    have hpos_end := card_filter_insert_endpoint (S := f.roots.toFinset) (c := y)
      (P := fun r ↦ x < r ∧ r < y) (Q := fun r ↦ x < r ∧ r ≤ y) (T := fun r ↦ 0 < g.eval r)
      (fun h ↦ lt_irrefl y h.2)
      (fun r _ ↦ ⟨fun ⟨hxr, hry⟩ ↦ (le_iff_lt_or_eq.mp hry).imp (fun h ↦ ⟨hxr, h⟩) id,
        by rintro (⟨hxr, hry⟩ | rfl); exacts [⟨hxr, hry.le⟩, ⟨hxy, le_rfl⟩]⟩)
    have hneg_end := card_filter_insert_endpoint (S := f.roots.toFinset) (c := x)
      (P := fun r ↦ x < r ∧ r < y) (Q := fun r ↦ x ≤ r ∧ r < y) (T := fun r ↦ g.eval r < 0)
      (fun h ↦ lt_irrefl x h.1)
      (fun r _ ↦ ⟨fun ⟨hxr, hry⟩ ↦ (le_iff_lt_or_eq.mp hxr).imp (fun h ↦ ⟨h, hry⟩) Eq.symm,
        by rintro (⟨hxr, hry⟩ | rfl); exacts [⟨hxr.le, hry⟩, ⟨le_rfl, hxy⟩]⟩)
    simp only [hmem_iff] at hpos_end hneg_end
    have hfpos : (f.roots.toFinset.filter fun r ↦
        extOf x < extOf r ∧ extOf r ≤ extOf y ∧ 0 < g.eval r) =
        f.roots.toFinset.filter fun r ↦ (x < r ∧ r ≤ y) ∧ 0 < g.eval r :=
      Finset.filter_congr fun r _ ↦ by simp [and_assoc]
    have hfneg : (f.roots.toFinset.filter fun r ↦
        extOf x ≤ extOf r ∧ extOf r < extOf y ∧ g.eval r < 0) =
        f.roots.toFinset.filter fun r ↦ (x ≤ r ∧ r < y) ∧ g.eval r < 0 :=
      Finset.filter_congr fun r _ ↦ by simp [and_assoc]
    rw [hfpos, hfneg, hpos_end, hneg_end]; linarith [hRZ x, hLZ y]

/-- **Sylvester's Theorem (finite endpoints)** for `a < b` in `R`. -/
theorem sylvester_theorem_finite {f : R[X]} (hf : f ≠ 0) (g : R[X]) {a b : R} (hab : a < b) :
    (TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f g) a : ℤ) -
        (TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f g) b : ℤ) =
      ((f.roots.toFinset.filter fun r ↦ a < r ∧ r ≤ b ∧ 0 < g.eval r).card : ℤ) -
      ((f.roots.toFinset.filter fun r ↦ a ≤ r ∧ r < b ∧ g.eval r < 0).card : ℤ) := by
  simpa [signVariationsAtExt_extOf] using sylvester_theorem hf g (extOf_lt_extOf_iff.mpr hab)

/-- **Sturm's Theorem (`ℤ` form, extended endpoints)** for `g = 1`. -/
theorem sturm_theorem_int {f : R[X]} (hf : f ≠ 0) {a b : WithBot (WithTop R)} (hab : a < b) :
    (signVariationsAtExt (reducedSylvesterSeq f 1) a : ℤ) -
        (signVariationsAtExt (reducedSylvesterSeq f 1) b : ℤ) =
      ((f.roots.toFinset.filter fun r ↦ a < extOf r ∧ extOf r ≤ b).card : ℤ) := by
  have h := sylvester_theorem hf 1 hab
  have hneg : (f.roots.toFinset.filter fun r ↦
      a ≤ extOf r ∧ extOf r < b ∧ (1 : R[X]).eval r < 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun r _ ↦ by simp [not_lt_of_ge zero_le_one]
  rw [hneg] at h; simpa [zero_lt_one] using h

/-- Monotonicity of Sturm sign variations along `a ≤ b`. -/
theorem signVariationsAtExt_reducedSylvesterSeq_one_antitone {f : R[X]} (hf : f ≠ 0)
    {a b : WithBot (WithTop R)} (hab : a ≤ b) :
    signVariationsAtExt (reducedSylvesterSeq f 1) b ≤
      signVariationsAtExt (reducedSylvesterSeq f 1) a := by
  rcases hab.lt_or_eq with hlt | rfl
  · have h := sturm_theorem_int hf hlt; omega
  · exact le_rfl

/-- **Sturm's Theorem (`ℕ` form, extended endpoints)** counting distinct roots in `(a, b]`. -/
theorem sturm_theorem {f : R[X]} (hf : f ≠ 0) {a b : WithBot (WithTop R)} (hab : a < b) :
    signVariationsAtExt (reducedSylvesterSeq f 1) a -
        signVariationsAtExt (reducedSylvesterSeq f 1) b =
      (f.roots.toFinset.filter fun r ↦ a < extOf r ∧ extOf r ≤ b).card := by
  have h := sturm_theorem_int hf hab; omega

/-- Sturm count `V(reducedSylvesterSeq f 1, a) - V(reducedSylvesterSeq f 1, b)` on `(a, b]`. -/
@[expose] noncomputable def sturmCountIoc {K : Type*} [Field K] [LinearOrder K]
    (f : K[X]) (a b : WithBot (WithTop K)) : ℕ :=
  signVariationsAtExt (reducedSylvesterSeq f 1) a -
    signVariationsAtExt (reducedSylvesterSeq f 1) b

/-- Definitional unfolding of `Polynomial.sturmCountIoc`. -/
theorem sturmCountIoc_def {K : Type*} [Field K] [LinearOrder K]
    (f : K[X]) (a b : WithBot (WithTop K)) :
    sturmCountIoc f a b =
      signVariationsAtExt (reducedSylvesterSeq f 1) a -
        signVariationsAtExt (reducedSylvesterSeq f 1) b := rfl

/-- For `f ≠ 0` and `a < b`, `sturmCountIoc f a b` counts distinct roots of `f` in `(a, b]`. -/
theorem sturmCountIoc_eq_card_roots {f : R[X]} (hf : f ≠ 0)
    {a b : WithBot (WithTop R)} (hab : a < b) :
    sturmCountIoc f a b =
      (f.roots.toFinset.filter fun r ↦ a < extOf r ∧ extOf r ≤ b).card := sturm_theorem hf hab

/-- Additivity of `sturmCountIoc` across `a ≤ m ≤ b`. -/
theorem sturmCountIoc_add {f : R[X]} (hf : f ≠ 0) {a m b : WithBot (WithTop R)}
    (ham : a ≤ m) (hmb : m ≤ b) :
    sturmCountIoc f a m + sturmCountIoc f m b = sturmCountIoc f a b := by
  have h1 := signVariationsAtExt_reducedSylvesterSeq_one_antitone hf ham
  have h2 := signVariationsAtExt_reducedSylvesterSeq_one_antitone hf hmb
  rw [sturmCountIoc_def, sturmCountIoc_def, sturmCountIoc_def]; omega

/-- **Sturm's Theorem on finite `(a, b]`**. -/
theorem sturm_theorem_Ioc {f : R[X]} (hf : f ≠ 0) {a b : R} (hab : a < b) :
    TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f 1) a -
        TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f 1) b =
      (f.roots.toFinset.filter fun r ↦ a < r ∧ r ≤ b).card := by
  simpa [signVariationsAtExt_extOf] using sturm_theorem hf (extOf_lt_extOf_iff.mpr hab)

/-- **Sturm's Theorem on `[a, b)`** via `g = -1`. -/
theorem sturm_theorem_Ico {f : R[X]} (hf : f ≠ 0) {a b : WithBot (WithTop R)} (hab : a < b) :
    (signVariationsAtExt (reducedSylvesterSeq f (-1)) b : ℤ) -
        (signVariationsAtExt (reducedSylvesterSeq f (-1)) a : ℤ) =
      ((f.roots.toFinset.filter fun r ↦ a ≤ extOf r ∧ extOf r < b).card : ℤ) := by
  have h := sylvester_theorem hf (-1) hab
  have hpos : (f.roots.toFinset.filter fun r ↦
      a < extOf r ∧ extOf r ≤ b ∧ 0 < (-1 : R[X]).eval r) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun r _ ↦ by simp [not_lt_of_ge (show (-1 : R) ≤ 0 by linarith)]
  have hneg : (f.roots.toFinset.filter fun r ↦
      a ≤ extOf r ∧ extOf r < b ∧ (-1 : R[X]).eval r < 0) =
      (f.roots.toFinset.filter fun r ↦ a ≤ extOf r ∧ extOf r < b) :=
    Finset.filter_congr fun r _ ↦ by simp [show (-1 : R) < 0 by linarith]
  rw [hpos, hneg] at h
  simp only [Finset.card_empty, Nat.cast_zero, zero_sub] at h; linarith

/-- **Sturm's Theorem on all of `R`**: counts all distinct roots of `f` in `R`. -/
theorem sturm_theorem_univ {f : R[X]} (hf : f ≠ 0) :
    signVariationsAtExt (reducedSylvesterSeq f 1) ⊥ -
        signVariationsAtExt (reducedSylvesterSeq f 1) ⊤ =
      f.roots.toFinset.card := by
  simpa [bot_lt_extOf, le_top] using sturm_theorem hf (bot_lt_top : (⊥ : WithBot (WithTop R)) < ⊤)

end SylvesterTheorem

/-- **Sylvester's Theorem on `EReal`** for `a < b : EReal`. -/
theorem sylvester_theorem_ereal {f : ℝ[X]} (hf : f ≠ 0) (g : ℝ[X])
    {a b : EReal} (hab : a < b) :
    (signVariationsAtExt (reducedSylvesterSeq f g) (erealEquivWithBotWithTop a) : ℤ) -
        (signVariationsAtExt (reducedSylvesterSeq f g) (erealEquivWithBotWithTop b) : ℤ) =
      ((f.roots.toFinset.filter fun r : ℝ ↦
          a < (r : EReal) ∧ (r : EReal) ≤ b ∧ 0 < g.eval r).card : ℤ) -
      ((f.roots.toFinset.filter fun r : ℝ ↦
          a ≤ (r : EReal) ∧ (r : EReal) < b ∧ g.eval r < 0).card : ℤ) := by
  simpa only [← erealEquivWithBotWithTop_coe, OrderIso.lt_iff_lt, OrderIso.le_iff_le] using
    sylvester_theorem hf g (erealEquivWithBotWithTop.strictMono hab)

/-- **Sturm's Theorem on `EReal`** counting distinct real roots of `f` in `(a, b]`. -/
theorem sturm_theorem_ereal {f : ℝ[X]} (hf : f ≠ 0) {a b : EReal} (hab : a < b) :
    signVariationsAtExt (reducedSylvesterSeq f 1) (erealEquivWithBotWithTop a) -
        signVariationsAtExt (reducedSylvesterSeq f 1) (erealEquivWithBotWithTop b) =
      (f.roots.toFinset.filter fun r : ℝ ↦ a < (r : EReal) ∧ (r : EReal) ≤ b).card := by
  simpa only [← erealEquivWithBotWithTop_coe, OrderIso.lt_iff_lt, OrderIso.le_iff_le] using
    sturm_theorem hf (erealEquivWithBotWithTop.strictMono hab)

/-! ### Thomas's recursive multiplicity counting -/

section ThomasMultiplicity

private lemma natDegree_gcd_derivative_lt {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {f : R[X]} (hf : f.natDegree ≠ 0) :
    (EuclideanDomain.gcd f f.derivative).natDegree < f.natDegree := by
  have hle : (EuclideanDomain.gcd f f.derivative).natDegree ≤ f.derivative.natDegree :=
    natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right f f.derivative) (derivative_ne_zero.mpr hf)
  rw [natDegree_derivative] at hle; omega

/-- Thomas's recursive Sylvester multiplicity counter along `f ↦ gcd f f'`. -/
noncomputable def sylvesterMultiplicityCount {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (f g : R[X]) (a b : WithBot (WithTop R)) : ℤ :=
  if f.natDegree = 0 then 0
  else
    ((signVariationsAtExt (reducedSylvesterSeq f g) a : ℤ) -
        (signVariationsAtExt (reducedSylvesterSeq f g) b : ℤ)) +
      sylvesterMultiplicityCount (EuclideanDomain.gcd f f.derivative) g a b
termination_by f.natDegree
decreasing_by exact natDegree_gcd_derivative_lt ‹_›

/-- Thomas's recursive Sturm multiplicity counter on `(a, b]`. -/
noncomputable def sturmMultiplicityCount {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (f : R[X]) (a b : WithBot (WithTop R)) : ℕ :=
  if f.natDegree = 0 then 0
  else sturmCountIoc f a b + sturmMultiplicityCount (EuclideanDomain.gcd f f.derivative) a b
termination_by f.natDegree
decreasing_by exact natDegree_gcd_derivative_lt ‹_›

/-- Constant-polynomial base case of `sylvesterMultiplicityCount`. -/
theorem sylvesterMultiplicityCount_of_natDegree_eq_zero {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {f : R[X]} (hf : f.natDegree = 0)
    (g : R[X]) (a b : WithBot (WithTop R)) :
    sylvesterMultiplicityCount f g a b = 0 := by rw [sylvesterMultiplicityCount, ite_eq_left hf]

/-- Recursive step of `sylvesterMultiplicityCount` for positive-degree polynomials. -/
theorem sylvesterMultiplicityCount_of_natDegree_pos {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {f : R[X]} (hf : 0 < f.natDegree)
    (g : R[X]) (a b : WithBot (WithTop R)) :
    sylvesterMultiplicityCount f g a b =
      ((signVariationsAtExt (reducedSylvesterSeq f g) a : ℤ) -
          (signVariationsAtExt (reducedSylvesterSeq f g) b : ℤ)) +
        sylvesterMultiplicityCount (EuclideanDomain.gcd f f.derivative) g a b := by
  rw [sylvesterMultiplicityCount, ite_eq_right hf.ne']

@[simp]
theorem sylvesterMultiplicityCount_zero {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (g : R[X]) (a b : WithBot (WithTop R)) :
    sylvesterMultiplicityCount (0 : R[X]) g a b = 0 :=
  sylvesterMultiplicityCount_of_natDegree_eq_zero natDegree_zero g a b

/-- Constant-polynomial base case of `sturmMultiplicityCount`. -/
theorem sturmMultiplicityCount_of_natDegree_eq_zero {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {f : R[X]} (hf : f.natDegree = 0) (a b : WithBot (WithTop R)) :
    sturmMultiplicityCount f a b = 0 := by rw [sturmMultiplicityCount, ite_eq_left hf]

/-- Recursive step of `sturmMultiplicityCount` for positive-degree polynomials. -/
theorem sturmMultiplicityCount_of_natDegree_pos {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {f : R[X]} (hf : 0 < f.natDegree) (a b : WithBot (WithTop R)) :
    sturmMultiplicityCount f a b =
      sturmCountIoc f a b + sturmMultiplicityCount (EuclideanDomain.gcd f f.derivative) a b := by
  rw [sturmMultiplicityCount, ite_eq_right hf.ne']

@[simp]
theorem sturmMultiplicityCount_zero {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (a b : WithBot (WithTop R)) :
    sturmMultiplicityCount (0 : R[X]) a b = 0 :=
  sturmMultiplicityCount_of_natDegree_eq_zero natDegree_zero a b

section Theorems

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

omit [IsRealClosed R] in
private lemma rootMultiplicity_gcd_derivative {f : R[X]} (hf : 0 < f.natDegree) (r : R) :
    (EuclideanDomain.gcd f f.derivative).rootMultiplicity r = f.rootMultiplicity r - 1 := by
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hf
  have hd0 : f.derivative ≠ 0 := derivative_ne_zero.mpr hf.ne'
  set h := EuclideanDomain.gcd f f.derivative
  have hh0 : h ≠ 0 := fun h0 ↦ hf0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  by_cases hr : f.eval r = 0
  · have hdm : f.derivative.rootMultiplicity r = f.rootMultiplicity r - 1 :=
      derivative_rootMultiplicity_of_root hr
    have hle1 : f.rootMultiplicity r - 1 ≤ h.rootMultiplicity r := by
      rw [le_rootMultiplicity_iff hh0]
      exact EuclideanDomain.dvd_gcd
        (dvd_trans (pow_dvd_pow _ (Nat.sub_le _ 1)) (pow_rootMultiplicity_dvd f r))
        (hdm ▸ pow_rootMultiplicity_dvd f.derivative r)
    have hle2 : h.rootMultiplicity r ≤ f.rootMultiplicity r - 1 :=
      hdm ▸ rootMultiplicity_le_rootMultiplicity_of_dvd hd0 (EuclideanDomain.gcd_dvd_right _ _) r
    exact le_antisymm hle2 hle1
  · have hhr : h.eval r ≠ 0 := fun h0 ↦
      hr (dvd_iff_isRoot.mp (dvd_trans (dvd_iff_isRoot.mpr h0) (EuclideanDomain.gcd_dvd_left _ _)))
    rw [rootMultiplicity_eq_zero hr, rootMultiplicity_eq_zero hhr]

omit [IsRealClosed R] in
private lemma sum_rootMultiplicity_gcd_eq {f : R[X]} (hf : 0 < f.natDegree)
    (P : R → Prop) [DecidablePred P] :
    (∑ r ∈ (EuclideanDomain.gcd f f.derivative).roots.toFinset.filter P,
        ((EuclideanDomain.gcd f f.derivative).rootMultiplicity r : ℤ)) =
      (∑ r ∈ f.roots.toFinset.filter P, (f.rootMultiplicity r : ℤ)) -
        ((f.roots.toFinset.filter P).card : ℤ) := by
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hf
  set h := EuclideanDomain.gcd f f.derivative
  have hh0 : h ≠ 0 := fun h0 ↦ hf0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hsub : h.roots.toFinset.filter P ⊆ f.roots.toFinset.filter P := fun r hr ↦ by
    obtain ⟨hrh, hrP⟩ := Finset.mem_filter.mp hr
    have hf_r : f.eval r = 0 := dvd_iff_isRoot.mp (dvd_trans
      (dvd_iff_isRoot.mpr ((mem_roots hh0).mp (Multiset.mem_toFinset.mp hrh)))
      (EuclideanDomain.gcd_dvd_left _ _))
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hf0).mpr hf_r), hrP⟩
  have hsum_sub : (∑ r ∈ h.roots.toFinset.filter P, (h.rootMultiplicity r : ℤ)) =
      ∑ r ∈ f.roots.toFinset.filter P, (h.rootMultiplicity r : ℤ) := by
    refine Finset.sum_subset hsub fun r hrf hrn ↦ ?_
    have hrnh : r ∉ h.roots.toFinset := fun hrh ↦
      hrn (Finset.mem_filter.mpr ⟨hrh, (Finset.mem_filter.mp hrf).2⟩)
    rw [Multiset.mem_toFinset, mem_roots hh0] at hrnh
    simp [rootMultiplicity_eq_zero hrnh]
  rw [hsum_sub, Finset.sum_congr rfl fun r hrf ↦ (by
    have hrm_pos : 1 ≤ f.rootMultiplicity r := Nat.succ_le_of_lt ((rootMultiplicity_pos hf0).mpr
      ((mem_roots hf0).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hrf).1)))
    rw [rootMultiplicity_gcd_derivative hf r]; omega :
      (h.rootMultiplicity r : ℤ) = (f.rootMultiplicity r : ℤ) - 1),
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Thomas's Sylvester Multiplicity Theorem**: for `f ≠ 0` and `a < b`,
`sylvesterMultiplicityCount f g a b` equals the multiplicity-weighted sum over roots in `(a, b]`
where `g > 0` minus that over roots in `[a, b)` where `g < 0`. -/
theorem sylvesterMultiplicityCount_eq {f : R[X]} (hf : f ≠ 0) (g : R[X])
    {a b : WithBot (WithTop R)} (hab : a < b) :
    sylvesterMultiplicityCount f g a b =
      (∑ r ∈ f.roots.toFinset.filter fun r ↦ a < extOf r ∧ extOf r ≤ b ∧ 0 < g.eval r,
        (f.rootMultiplicity r : ℤ)) -
      (∑ r ∈ f.roots.toFinset.filter fun r ↦ a ≤ extOf r ∧ extOf r < b ∧ g.eval r < 0,
        (f.rootMultiplicity r : ℤ)) := by
  generalize hd : f.natDegree = d
  induction d using Nat.strong_induction_on generalizing f with
  | _ d ih =>
    by_cases h0 : f.natDegree = 0
    · rw [sylvesterMultiplicityCount_of_natDegree_eq_zero h0]
      have hroots : f.roots = 0 := by rw [eq_C_of_natDegree_eq_zero h0, roots_C]
      simp [hroots]
    · have hpos : 0 < f.natDegree := Nat.pos_of_ne_zero h0
      set h := EuclideanDomain.gcd f f.derivative
      have hh0 : h ≠ 0 := fun hzero ↦ hf (EuclideanDomain.gcd_eq_zero_iff.mp hzero).1
      rw [sylvesterMultiplicityCount_of_natDegree_pos hpos, sylvester_theorem hf g hab,
        ih h.natDegree (hd ▸ natDegree_gcd_derivative_lt h0) hh0 rfl,
        sum_rootMultiplicity_gcd_eq hpos, sum_rootMultiplicity_gcd_eq hpos]
      ring

omit [IsStrictOrderedRing R] [IsRealClosed R] in
private lemma countRootsIoc_eq_sum_rootMultiplicity_ext (f : R[X])
    (a b : WithBot (WithTop R)) :
    countRootsIoc f a b =
      ∑ r ∈ f.roots.toFinset.filter fun r ↦ a < extOf r ∧ extOf r ≤ b, f.rootMultiplicity r := by
  rw [countRootsIoc_def]; symm
  rw [← Multiset.sum_count_eq_card
    (s := f.roots.toFinset.filter fun r ↦ a < extOf r ∧ extOf r ≤ b)
    (m := f.roots.filter fun r ↦ a < extOf r ∧ extOf r ≤ b)
    (fun r hr ↦ Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp hr).1,
       (Multiset.mem_filter.mp hr).2⟩)]
  exact Finset.sum_congr rfl fun r hr ↦ by
    rw [Multiset.count_filter, count_roots]; simp [(Finset.mem_filter.mp hr).2]

/-- Specializing `sylvesterMultiplicityCount` to `g = 1` recovers `countRootsIoc f a b`. -/
theorem sylvesterMultiplicityCount_one_eq_countRootsIoc {f : R[X]} (hf : f ≠ 0)
    {a b : WithBot (WithTop R)} (hab : a < b) :
    sylvesterMultiplicityCount f 1 a b = (countRootsIoc f a b : ℤ) := by
  rw [sylvesterMultiplicityCount_eq hf 1 hab, countRootsIoc_eq_sum_rootMultiplicity_ext]
  have hneg : (f.roots.toFinset.filter fun r ↦
      a ≤ extOf r ∧ extOf r < b ∧ (1 : R[X]).eval r < 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun r _ ↦ by simp [not_lt_of_ge zero_le_one]
  rw [hneg, Finset.sum_empty, sub_zero, Nat.cast_sum]
  exact Finset.sum_congr (Finset.filter_congr fun r _ ↦ by simp [zero_lt_one]) fun _ _ ↦ rfl

/-- **Thomas's Sturm Multiplicity Theorem**:
`sturmMultiplicityCount f a b = countRootsIoc f a b`. -/
theorem sturmMultiplicityCount_eq_countRootsIoc {f : R[X]} (hf : f ≠ 0)
    {a b : WithBot (WithTop R)} (hab : a < b) :
    sturmMultiplicityCount f a b = countRootsIoc f a b := by
  have hcast : (sturmMultiplicityCount f a b : ℤ) = sylvesterMultiplicityCount f 1 a b := by
    generalize hd : f.natDegree = d
    induction d using Nat.strong_induction_on generalizing f with
    | _ d ih =>
      by_cases h0 : f.natDegree = 0
      · rw [sturmMultiplicityCount_of_natDegree_eq_zero h0,
          sylvesterMultiplicityCount_of_natDegree_eq_zero h0, Nat.cast_zero]
      · have hpos : 0 < f.natDegree := Nat.pos_of_ne_zero h0
        have hh0 : EuclideanDomain.gcd f f.derivative ≠ 0 := fun hz ↦
          hf (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
        rw [sturmMultiplicityCount_of_natDegree_pos hpos,
          sylvesterMultiplicityCount_of_natDegree_pos hpos, Nat.cast_add,
          ih _ (hd ▸ natDegree_gcd_derivative_lt h0) hh0 rfl, sturmCountIoc_def,
          Nat.cast_sub (signVariationsAtExt_reducedSylvesterSeq_one_antitone hf hab.le)]
  exact Int.ofNat.inj (hcast.trans (sylvesterMultiplicityCount_one_eq_countRootsIoc hf hab))

end Theorems

end ThomasMultiplicity

/-! ### Dyadic real root isolation -/

section DyadicIsolation

/-- A sorted list of dyadic intervals `(p, q)` isolates all roots of `f : R[X]` to width `< ε`
when each interval has `p < q` and width `< ε`, adjacent intervals satisfy `I.2 ≤ J.1`, each
half-open interval `(p, q]` contains a unique root of `f`, and every root of `f` lies in some
interval in the list. -/
structure IsDyadicIsolatingList {R : Type*} [Field R] [LinearOrder R]
    (f : R[X]) (ε : R) (intervals : List (Dyadic × Dyadic)) : Prop where
  /-- Every interval is nonempty (`p < q`) and has width strictly less than `ε`. -/
  valid : ∀ I ∈ intervals, I.1 < I.2 ∧ (I.2.toRat : R) - (I.1.toRat : R) < ε
  /-- Intervals are ordered so that each right endpoint is at most every later left endpoint. -/
  pairwise_le : intervals.Pairwise fun I J ↦ I.2 ≤ J.1
  /-- Each half-open interval `(p, q]` contains a unique root of `f`. -/
  unique_root : ∀ I ∈ intervals,
    ∃! r : R, f.eval r = 0 ∧ (I.1.toRat : R) < r ∧ r ≤ (I.2.toRat : R)
  /-- Every root of `f` in `R` lies in `(p, q]` for some `(p, q) ∈ intervals`. -/
  complete : ∀ r : R, f.eval r = 0 →
    ∃ I ∈ intervals, (I.1.toRat : R) < r ∧ r ≤ (I.2.toRat : R)

/-- Unfolding characterization of `Polynomial.IsDyadicIsolatingList`. -/
@[grind =]
theorem isDyadicIsolatingList_iff {R : Type*} [Field R] [LinearOrder R]
    (f : R[X]) (ε : R) (intervals : List (Dyadic × Dyadic)) :
    IsDyadicIsolatingList f ε intervals ↔
      (∀ I ∈ intervals, I.1 < I.2 ∧ (I.2.toRat : R) - (I.1.toRat : R) < ε) ∧
      (intervals.Pairwise fun I J ↦ I.2 ≤ J.1) ∧
      (∀ I ∈ intervals, ∃! r : R, f.eval r = 0 ∧ (I.1.toRat : R) < r ∧ r ≤ (I.2.toRat : R)) ∧
      (∀ r : R, f.eval r = 0 → ∃ I ∈ intervals, (I.1.toRat : R) < r ∧ r ≤ (I.2.toRat : R)) :=
  ⟨fun h ↦ ⟨h.valid, h.pairwise_le, h.unique_root, h.complete⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Distinct entries of a dyadic isolating list have disjoint half-open intervals `(p, q]`. -/
theorem IsDyadicIsolatingList.disjoint_Ioc {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {f : R[X]} {ε : R} {intervals : List (Dyadic × Dyadic)}
    (h : IsDyadicIsolatingList f ε intervals) {i j : ℕ}
    (hi : i < intervals.length) (hj : j < intervals.length) (hij : i ≠ j) :
    Disjoint (Set.Ioc (intervals[i].1.toRat : R) (intervals[i].2.toRat : R))
      (Set.Ioc (intervals[j].1.toRat : R) (intervals[j].2.toRat : R)) := by
  have hpw := List.pairwise_iff_getElem.mp h.pairwise_le
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : (intervals[i].2.toRat : R) ≤ (intervals[j].1.toRat : R) := by
      exact_mod_cast Dyadic.toRat_le_toRat_iff.mpr (hpw i j hi hj hlt)
    linarith [hxi.2, hxj.1]
  · have hle : (intervals[j].2.toRat : R) ≤ (intervals[i].1.toRat : R) := by
      exact_mod_cast Dyadic.toRat_le_toRat_iff.mpr (hpw j i hj hi hgt)
    linarith [hxj.2, hxi.1]

/-- Exact dyadic midpoint `(p + q) / 2`. -/
@[expose] def dyadicMid (p q : Dyadic) : Dyadic := (p + q) * Dyadic.ofIntWithPrec 1 1

/-- Definitional unfolding of `Polynomial.dyadicMid`. -/
theorem dyadicMid_def (p q : Dyadic) : dyadicMid p q = (p + q) * Dyadic.ofIntWithPrec 1 1 := rfl

/-- Rational value of `dyadicMid p q`. -/
@[simp, grind =]
theorem toRat_dyadicMid (p q : Dyadic) :
    (dyadicMid p q).toRat = (p.toRat + q.toRat) / 2 := by
  rw [dyadicMid_def, Dyadic.toRat_mul, Dyadic.toRat_add, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  norm_num; ring

/-- For `p < q`, `dyadicMid p q` lies strictly between `p` and `q`. -/
theorem dyadicMid_between {p q : Dyadic} (hpq : p < q) :
    p < dyadicMid p q ∧ dyadicMid p q < q := by
  have hq : p.toRat < q.toRat := Dyadic.toRat_lt_toRat_iff.mpr hpq
  constructor <;> rw [← Dyadic.toRat_lt_toRat_iff, toRat_dyadicMid] <;> linarith

/-- Explicit Sturm bisection on `(p, q]` with recursion depth `fuel`. -/
@[expose] noncomputable def sturmBisect {R : Type*} [Field R] [LinearOrder R]
    (f : R[X]) (ε : R) : ℕ → Dyadic → Dyadic → List (Dyadic × Dyadic)
  | 0, p, q =>
    if sturmCountIoc f (extOf (p.toRat : R)) (extOf (q.toRat : R)) = 0 then [] else [(p, q)]
  | fuel + 1, p, q =>
    let c := sturmCountIoc f (extOf (p.toRat : R)) (extOf (q.toRat : R))
    if c = 0 then []
    else if c = 1 ∧ (q.toRat : R) - (p.toRat : R) < ε then [(p, q)]
    else sturmBisect f ε fuel p (dyadicMid p q) ++ sturmBisect f ε fuel (dyadicMid p q) q

section VerificationCriterion

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

private lemma existsUnique_root_iff_sturmCountIoc_eq_one {f : R[X]} (hf : f ≠ 0)
    {a b : R} (hab : a < b) :
    (∃! r : R, f.eval r = 0 ∧ a < r ∧ r ≤ b) ↔ sturmCountIoc f (extOf a) (extOf b) = 1 := by
  rw [sturmCountIoc_eq_card_roots hf (extOf_lt_extOf_iff.mpr hab),
    Finset.filter_congr (s := f.roots.toFinset)
      (q := fun r ↦ a < r ∧ r ≤ b) (fun r _ ↦ by simp), Finset.card_eq_one]
  constructor
  · rintro ⟨r, hr, huniq⟩
    refine ⟨r, by ext x; simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hf,
      IsRoot.def, Finset.mem_singleton]; exact ⟨fun hx ↦ huniq x hx, fun h ↦ h ▸ hr⟩⟩
  · rintro ⟨r, hr⟩
    obtain ⟨hrm, har, hrb⟩ := Finset.mem_filter.mp (hr ▸ Finset.mem_singleton_self r)
    refine ⟨r, ⟨(mem_roots hf).mp (Multiset.mem_toFinset.mp hrm), har, hrb⟩, fun x hx ↦ ?_⟩
    have hx_mem : x ∈ f.roots.toFinset.filter fun y ↦ a < y ∧ y ≤ b :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hf).mpr hx.1), hx.2⟩
    rwa [hr, Finset.mem_singleton] at hx_mem

/-- **Verification criterion for dyadic isolating lists**: any sorted list of dyadic intervals
of width `< ε`, each with Sturm count `1`, whose length equals the total Sturm root count of `f`,
satisfies `IsDyadicIsolatingList f ε intervals`. -/
theorem isDyadicIsolatingList_of_sturmCount {f : R[X]} (hf : f ≠ 0) {ε : R}
    {intervals : List (Dyadic × Dyadic)}
    (hvalid : ∀ I ∈ intervals, I.1 < I.2 ∧ (I.2.toRat : R) - (I.1.toRat : R) < ε ∧
      sturmCountIoc f (extOf (I.1.toRat : R)) (extOf (I.2.toRat : R)) = 1)
    (hpair : intervals.Pairwise fun I J ↦ I.2 ≤ J.1)
    (hlen : intervals.length =
      signVariationsAtExt (reducedSylvesterSeq f 1) ⊥ -
        signVariationsAtExt (reducedSylvesterSeq f 1) ⊤) :
    IsDyadicIsolatingList f ε intervals := by
  have huniq : ∀ I ∈ intervals,
      ∃! r : R, f.eval r = 0 ∧ (I.1.toRat : R) < r ∧ r ≤ (I.2.toRat : R) := fun I hI ↦ by
    obtain ⟨hlt, _, hcnt⟩ := hvalid I hI
    have hltR : (I.1.toRat : R) < (I.2.toRat : R) := by
      exact_mod_cast Dyadic.toRat_lt_toRat_iff.mpr hlt
    exact (existsUnique_root_iff_sturmCountIoc_eq_one hf hltR).mpr hcnt
  refine ⟨fun I hI ↦ ⟨(hvalid I hI).1, (hvalid I hI).2.1⟩, hpair, huniq, ?_⟩
  let rOf : Fin intervals.length → R :=
    fun i ↦ (huniq intervals[i] (List.getElem_mem i.isLt)).choose
  have hrOf_spec (i : Fin intervals.length) :
      f.eval (rOf i) = 0 ∧ (intervals[i].1.toRat : R) < rOf i ∧
        rOf i ≤ (intervals[i].2.toRat : R) :=
    (huniq intervals[i] (List.getElem_mem i.isLt)).choose_spec.1
  have hrOf_inj : Function.Injective rOf := by
    have hpw := List.pairwise_iff_getElem.mp hpair
    intro i j hij; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : (intervals[i].2.toRat : R) ≤ (intervals[j].1.toRat : R) := by
        exact_mod_cast Dyadic.toRat_le_toRat_iff.mpr (hpw i.val j.val i.isLt j.isLt hlt)
      linarith [(hrOf_spec i).2.2, (hrOf_spec j).2.1, hij]
    · have hle : (intervals[j].2.toRat : R) ≤ (intervals[i].1.toRat : R) := by
        exact_mod_cast Dyadic.toRat_le_toRat_iff.mpr (hpw j.val i.val j.isLt i.isLt hgt)
      linarith [(hrOf_spec j).2.2, (hrOf_spec i).2.1, hij]
  have himg_sub : Finset.univ.image rOf ⊆ f.roots.toFinset := fun r hr ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact Multiset.mem_toFinset.mpr ((mem_roots hf).mpr (hrOf_spec i).1)
  have himg_card : (Finset.univ.image rOf).card = f.roots.toFinset.card := by
    rw [Finset.card_image_of_injective _ hrOf_inj, Finset.card_univ, Fintype.card_fin, hlen,
      sturm_theorem_univ hf]
  intro r hr
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp
    ((Finset.eq_of_subset_of_card_le himg_sub himg_card.ge) ▸
      Multiset.mem_toFinset.mpr ((mem_roots hf).mpr hr))
  exact ⟨intervals[i], List.getElem_mem i.isLt, (hrOf_spec i).2⟩

end VerificationCriterion

section ArchimedeanIsolation

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma cauchy_abs_le {f : R[X]} (hf : f ≠ 0) {r : R} (hr : f.eval r = 0) :
    |r| ≤ 1 + (∑ i ∈ Finset.range f.natDegree, |f.coeff i|) / |f.leadingCoeff| := by
  by_cases h0 : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h0, eval_C] at hr
    exact absurd (by rw [eq_C_of_natDegree_eq_zero h0, hr, C_0]) hf
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  set S := ∑ i ∈ Finset.range f.natDegree, |f.coeff i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  by_contra hgt; push Not at hgt
  have hr1 : 1 < |r| := by linarith [div_nonneg hS (abs_nonneg f.leadingCoeff)]
  have hdom : S < |f.leadingCoeff| * |r| := by
    rw [mul_comm, ← div_lt_iff₀ (abs_pos.mpr hlc)]; linarith
  have hlt : |∑ i ∈ Finset.range f.natDegree, f.coeff i * r ^ i| <
      |f.leadingCoeff| * |r| ^ f.natDegree := calc
    |∑ i ∈ Finset.range f.natDegree, f.coeff i * r ^ i|
        ≤ ∑ i ∈ Finset.range f.natDegree, |f.coeff i| * |r| ^ (f.natDegree - 1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
          rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hr1.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)))
            (abs_nonneg _)
    _ = S * |r| ^ (f.natDegree - 1) := (Finset.sum_mul _ _ _).symm
    _ < |f.leadingCoeff| * |r| * |r| ^ (f.natDegree - 1) := by gcongr
    _ = |f.leadingCoeff| * |r| ^ f.natDegree := by
          rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)]
  rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree] at hr
  have habs := congrArg abs (show f.leadingCoeff * r ^ f.natDegree =
      -(∑ i ∈ Finset.range f.natDegree, f.coeff i * r ^ i) by linarith)
  rw [abs_mul, abs_pow, abs_neg] at habs; linarith

/-- Over any Archimedean ordered field `R`, every polynomial `f` admits a power-of-two dyadic
bound `2 ^ k` enclosing all roots of `f` inside `(-2 ^ k, 2 ^ k]`. -/
theorem exists_dyadic_root_bound [Archimedean R] (f : R[X]) :
    ∃ k : ℕ, ∀ r : R, f.eval r = 0 → f ≠ 0 →
      (-((2 : Dyadic) ^ k).toRat : R) < r ∧ r ≤ (((2 : Dyadic) ^ k).toRat : R) := by
  set M : R := 1 + (∑ i ∈ Finset.range f.natDegree, |f.coeff i|) / |f.leadingCoeff|
  obtain ⟨k, hk⟩ := exists_nat_gt M
  refine ⟨k, fun r hr hf ↦ ?_⟩
  have hlt : |r| < (2 : R) ^ k :=
    (cauchy_abs_le hf hr).trans_lt (hk.trans (by exact_mod_cast Nat.lt_two_pow_self (n := k)))
  have htoRat : (((2 : Dyadic) ^ k).toRat : R) = (2 : R) ^ k := by
    rw [Dyadic.toRat_pow, show (2 : Dyadic).toRat = 2 from Dyadic.toRat_natCast 2]
    push_cast; rfl
  rw [htoRat]; have habs := abs_lt.mp hlt; exact ⟨by linarith [habs.1], habs.2.le⟩

private lemma exists_root_separation (f : R[X]) {ε : R} (hε : 0 < ε) :
    ∃ δ : R, 0 < δ ∧ δ ≤ ε ∧
      ∀ r₁ r₂ : R, f.eval r₁ = 0 → f.eval r₂ = 0 → r₁ ≠ r₂ → f ≠ 0 → δ ≤ |r₁ - r₂| := by
  set D : Finset R := f.roots.toFinset.offDiag.image fun xy ↦ |xy.1 - xy.2|
  by_cases hD : D.Nonempty
  · set m := D.min' hD
    obtain ⟨xy, hxy, hmeq⟩ := Finset.mem_image.mp (Finset.min'_mem D hD)
    have hm_pos : 0 < m := by
      rw [show m = D.min' hD from rfl, ← hmeq]
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hxy).2.2)
    refine ⟨min ε m, lt_min hε hm_pos, min_le_left _ _, fun r₁ r₂ hr₁ hr₂ hne hf ↦ ?_⟩
    have hmem : |r₁ - r₂| ∈ D := Finset.mem_image.mpr ⟨(r₁, r₂), Finset.mem_offDiag.mpr
      ⟨Multiset.mem_toFinset.mpr ((mem_roots hf).mpr hr₁),
       Multiset.mem_toFinset.mpr ((mem_roots hf).mpr hr₂), hne⟩, rfl⟩
    exact (min_le_right _ _).trans (Finset.min'_le D _ hmem)
  · exact ⟨ε, hε, le_rfl, fun r₁ r₂ hr₁ hr₂ hne hf ↦ absurd ⟨|r₁ - r₂|,
      Finset.mem_image.mpr ⟨(r₁, r₂), Finset.mem_offDiag.mpr
        ⟨Multiset.mem_toFinset.mpr ((mem_roots hf).mpr hr₁),
         Multiset.mem_toFinset.mpr ((mem_roots hf).mpr hr₂), hne⟩, rfl⟩⟩ hD⟩

/-- Existence of a finite Sturm-bisection depth separating all roots of `f` to width `< ε`. -/
theorem exists_sturmBisect_depth [Archimedean R] (f : R[X]) {ε : R} (hε : 0 < ε) (k : ℕ) :
    ∃ fuel : ℕ, ∃ δ : R, 0 < δ ∧ δ ≤ ε ∧
      (∀ r₁ r₂ : R, f.eval r₁ = 0 → f.eval r₂ = 0 → r₁ ≠ r₂ → f ≠ 0 → δ ≤ |r₁ - r₂|) ∧
      (((((2 : Dyadic) ^ k).toRat : R) - ((-((2 : Dyadic) ^ k)).toRat : R)) /
        (2 : R) ^ fuel) < δ := by
  obtain ⟨δ, hδpos, hδε, hsep⟩ := exists_root_separation f hε
  set W : R := (((2 : Dyadic) ^ k).toRat : R) - ((-((2 : Dyadic) ^ k)).toRat : R)
  obtain ⟨fuel, hfuel⟩ := exists_nat_gt (W / δ)
  refine ⟨fuel, δ, hδpos, hδε, hsep, ?_⟩
  have h2pos : (0 : R) < (2 : R) ^ fuel := by positivity
  have hlt2 : (fuel : R) < (2 : R) ^ fuel := by exact_mod_cast Nat.lt_two_pow_self (n := fuel)
  have hW : W < (2 : R) ^ fuel * δ := by
    have := (div_lt_iff₀ hδpos).mp (hfuel.trans hlt2); linarith
  exact (div_lt_iff₀ h2pos).mpr (by linarith)

private lemma no_root_of_sturmCountIoc_eq_zero [IsRealClosed R] {f : R[X]} (hf : f ≠ 0)
    {p q : Dyadic} (hpq : p < q)
    (hc0 : sturmCountIoc f (extOf (p.toRat : R)) (extOf (q.toRat : R)) = 0)
    {r : R} (hr : f.eval r = 0) (hpr : (p.toRat : R) < r) (hrq : r ≤ (q.toRat : R)) : False := by
  have hltR : (p.toRat : R) < (q.toRat : R) := by exact_mod_cast Dyadic.toRat_lt_toRat_iff.mpr hpq
  have hcnt := sturmCountIoc_eq_card_roots hf (extOf_lt_extOf_iff.mpr hltR)
  rw [hc0] at hcnt
  have hmem : r ∈ f.roots.toFinset.filter fun x ↦ extOf (p.toRat : R) < extOf x ∧
      extOf x ≤ extOf (q.toRat : R) :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hf).mpr hr),
      extOf_lt_extOf_iff.mpr hpr, extOf_le_extOf_iff.mpr hrq⟩
  have hpos := Finset.card_pos.mpr ⟨r, hmem⟩; omega

private lemma sturmBisect_spec [IsRealClosed R] {f : R[X]} (hf : f ≠ 0) {ε δ : R} (hδε : δ ≤ ε)
    (hsep : ∀ r₁ r₂ : R, f.eval r₁ = 0 → f.eval r₂ = 0 → r₁ ≠ r₂ → δ ≤ |r₁ - r₂|) :
    ∀ (fuel : ℕ) (p q : Dyadic), p < q →
      (((q.toRat : R) - (p.toRat : R)) / (2 : R) ^ fuel < δ) →
      (∀ I ∈ sturmBisect f ε fuel p q,
        p ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ q ∧ (I.2.toRat : R) - (I.1.toRat : R) < ε ∧
          sturmCountIoc f (extOf (I.1.toRat : R)) (extOf (I.2.toRat : R)) = 1) ∧
      ((sturmBisect f ε fuel p q).Pairwise fun I J ↦ I.2 ≤ J.1) ∧
      (∀ r : R, f.eval r = 0 → (p.toRat : R) < r → r ≤ (q.toRat : R) →
        ∃ I ∈ sturmBisect f ε fuel p q, (I.1.toRat : R) < r ∧ r ≤ (I.2.toRat : R))
  | 0, p, q, hpq, hwidth => by
    have hltR : (p.toRat : R) < (q.toRat : R) := by exact_mod_cast Dyadic.toRat_lt_toRat_iff.mpr hpq
    have hwd : (q.toRat : R) - (p.toRat : R) < δ := by simpa using hwidth
    simp only [sturmBisect]
    split_ifs with hc0
    · exact ⟨by simp, List.Pairwise.nil,
        fun r hr hpr hrq ↦ (no_root_of_sturmCountIoc_eq_zero hf hpq hc0 hr hpr hrq).elim⟩
    · have hcnt_le : sturmCountIoc f (extOf (p.toRat : R)) (extOf (q.toRat : R)) ≤ 1 := by
        rw [sturmCountIoc_eq_card_roots hf (extOf_lt_extOf_iff.mpr hltR)]
        by_contra hgt; push Not at hgt
        obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := Finset.one_lt_card.mp hgt
        obtain ⟨hr₁m, hr₁p, hr₁q⟩ := Finset.mem_filter.mp hr₁
        obtain ⟨hr₂m, hr₂p, hr₂q⟩ := Finset.mem_filter.mp hr₂
        have hd := hsep r₁ r₂ ((mem_roots hf).mp (Multiset.mem_toFinset.mp hr₁m))
          ((mem_roots hf).mp (Multiset.mem_toFinset.mp hr₂m)) hne
        have h1p : (p.toRat : R) < r₁ := extOf_lt_extOf_iff.mp hr₁p
        have h1q : r₁ ≤ (q.toRat : R) := extOf_le_extOf_iff.mp hr₁q
        have h2p : (p.toRat : R) < r₂ := extOf_lt_extOf_iff.mp hr₂p
        have h2q : r₂ ≤ (q.toRat : R) := extOf_le_extOf_iff.mp hr₂q
        have habs : |r₁ - r₂| < (q.toRat : R) - (p.toRat : R) := by
          rw [abs_lt]; constructor <;> linarith
        linarith
      refine ⟨fun I hI ↦ ?_, List.pairwise_singleton _ _,
        fun r _ hpr hrq ↦ ⟨(p, q), by simp, hpr, hrq⟩⟩
      simp only [List.mem_singleton] at hI; subst hI
      exact ⟨le_rfl, hpq, le_rfl, hwd.trans_le hδε,
        Nat.le_antisymm hcnt_le (Nat.pos_of_ne_zero hc0)⟩
  | fuel + 1, p, q, hpq, hwidth => by
    simp only [sturmBisect]
    split_ifs with hc0 hc1
    · exact ⟨by simp, List.Pairwise.nil,
        fun r hr hpr hrq ↦ (no_root_of_sturmCountIoc_eq_zero hf hpq hc0 hr hpr hrq).elim⟩
    · refine ⟨fun I hI ↦ ?_, List.pairwise_singleton _ _,
        fun r _ hpr hrq ↦ ⟨(p, q), by simp, hpr, hrq⟩⟩
      simp only [List.mem_singleton] at hI; subst hI
      exact ⟨le_rfl, hpq, le_rfl, hc1.2, hc1.1⟩
    · set m := dyadicMid p q
      obtain ⟨hpm, hmq⟩ := dyadicMid_between hpq
      have hmR : (m.toRat : R) = ((p.toRat : R) + (q.toRat : R)) / 2 := by
        rw [toRat_dyadicMid]; push_cast; rfl
      have hwl : ((m.toRat : R) - (p.toRat : R)) / (2 : R) ^ fuel < δ := by
        rwa [show ((m.toRat : R) - (p.toRat : R)) / (2 : R) ^ fuel =
          ((q.toRat : R) - (p.toRat : R)) / (2 : R) ^ (fuel + 1) by rw [hmR, pow_succ]; ring]
      have hwr : ((q.toRat : R) - (m.toRat : R)) / (2 : R) ^ fuel < δ := by
        rwa [show ((q.toRat : R) - (m.toRat : R)) / (2 : R) ^ fuel =
          ((q.toRat : R) - (p.toRat : R)) / (2 : R) ^ (fuel + 1) by rw [hmR, pow_succ]; ring]
      obtain ⟨hL1, hL2, hL3⟩ := sturmBisect_spec hf hδε hsep fuel p m hpm hwl
      obtain ⟨hR1, hR2, hR3⟩ := sturmBisect_spec hf hδε hsep fuel m q hmq hwr
      refine ⟨fun I hI ↦ ?_, List.pairwise_append.mpr ⟨hL2, hR2,
        fun I hIL J hJR ↦ (hL1 I hIL).2.2.1.trans (hR1 J hJR).1⟩, fun r hr hpr hrq ↦ ?_⟩
      · rcases List.mem_append.mp hI with hIL | hIR
        · obtain ⟨h1, h2, h3, h4, h5⟩ := hL1 I hIL; exact ⟨h1, h2, h3.trans hmq.le, h4, h5⟩
        · obtain ⟨h1, h2, h3, h4, h5⟩ := hR1 I hIR; exact ⟨hpm.le.trans h1, h2, h3, h4, h5⟩
      · rcases le_or_gt r (m.toRat : R) with hrm | hmr
        · obtain ⟨I, hIL, hIr⟩ := hL3 r hr hpr hrm; exact ⟨I, List.mem_append_left _ hIL, hIr⟩
        · obtain ⟨I, hIR, hIr⟩ := hR3 r hr hmr hrq; exact ⟨I, List.mem_append_right _ hIR, hIr⟩

/-- Explicit Sturm-bisection real root isolator returning a sorted list of dyadic isolating
intervals of width `< ε` for all roots of `f` in `R`. -/
@[expose] noncomputable def isolateRealRoots [Archimedean R] (f : R[X]) (ε : R) :
    List (Dyadic × Dyadic) :=
  if _ : f ≠ 0 then
    if hε : 0 < ε then
      let k := (exists_dyadic_root_bound f).choose
      let B : Dyadic := (2 : Dyadic) ^ k
      let fuel := (exists_sturmBisect_depth f hε k).choose
      sturmBisect f ε fuel (-B) B
    else []
  else []

/-- **Correctness of Sturm-bisection dyadic root isolation**: for `f ≠ 0` and `ε > 0` over an
Archimedean ordered real closed field `R`, `isolateRealRoots f ε` isolates all roots of `f` into
pairwise disjoint dyadic intervals `(p, q]` of width `< ε`. -/
theorem isDyadicIsolatingList_isolateRealRoots [IsRealClosed R] [Archimedean R]
    {f : R[X]} (hf : f ≠ 0) {ε : R} (hε : 0 < ε) :
    IsDyadicIsolatingList f ε (isolateRealRoots f ε) := by
  rw [isolateRealRoots, dite_eq_left hf, dite_eq_left hε]
  let k := (exists_dyadic_root_bound f).choose
  let B : Dyadic := (2 : Dyadic) ^ k
  let fuel := (exists_sturmBisect_depth f hε k).choose
  have hk_spec : ∀ r : R, f.eval r = 0 → f ≠ 0 →
      (-(B.toRat : R)) < r ∧ r ≤ (B.toRat : R) := (exists_dyadic_root_bound f).choose_spec
  obtain ⟨δ, _, hδε, hsep, hwidth⟩ := (exists_sturmBisect_depth f hε k).choose_spec
  have hBpos : (0 : ℚ) < B.toRat := by
    dsimp [B]; rw [Dyadic.toRat_pow, show (2 : Dyadic).toRat = 2 from Dyadic.toRat_natCast 2]
    positivity
  have hnegB_lt : -B < B := by
    rw [← Dyadic.toRat_lt_toRat_iff, Dyadic.toRat_neg]; linarith
  obtain ⟨h1, h2, h3⟩ := sturmBisect_spec hf hδε (fun r₁ r₂ hr₁ hr₂ hne ↦ hsep r₁ r₂ hr₁ hr₂ hne hf)
    fuel (-B) B hnegB_lt hwidth
  refine ⟨fun I hI ↦ ⟨(h1 I hI).2.1, (h1 I hI).2.2.2.1⟩, h2, fun I hI ↦ ?_, fun r hr ↦ ?_⟩
  · have hltR : (I.1.toRat : R) < (I.2.toRat : R) := by
      exact_mod_cast Dyadic.toRat_lt_toRat_iff.mpr (h1 I hI).2.1
    exact (existsUnique_root_iff_sturmCountIoc_eq_one hf hltR).mpr (h1 I hI).2.2.2.2
  · obtain ⟨hlow, hhigh⟩ := hk_spec r hr hf
    exact h3 r hr (by rwa [Dyadic.toRat_neg, Rat.cast_neg]) hhigh

/-- Every nonzero polynomial over an Archimedean ordered real closed field admits a dyadic
isolating interval list of width `< ε` for every `ε > 0`. -/
theorem exists_dyadic_isolating_intervals [IsRealClosed R] [Archimedean R]
    {f : R[X]} (hf : f ≠ 0) {ε : R} (hε : 0 < ε) :
    ∃ intervals : List (Dyadic × Dyadic), IsDyadicIsolatingList f ε intervals :=
  ⟨isolateRealRoots f ε, isDyadicIsolatingList_isolateRealRoots hf hε⟩

end ArchimedeanIsolation

end DyadicIsolation

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma cubic_roots_witness :
    let f : ℝ[X] := (X + 1) ^ 2 * (X - 1)
    f ≠ 0 ∧ f.roots = {-1, -1, 1} ∧ f.roots.toFinset = {-1, 1} := by
  intro f
  have h1ne : (X + 1 : ℝ[X]) ≠ 0 := by
    rw [show (X + 1 : ℝ[X]) = X - C (-1) by simp [sub_eq_add_neg]]; exact X_sub_C_ne_zero _
  have h2ne : (X - 1 : ℝ[X]) ≠ 0 := by rw [← C_1]; exact X_sub_C_ne_zero 1
  have hf0 : f ≠ 0 := mul_ne_zero (pow_ne_zero 2 h1ne) h2ne
  have hroots : f.roots = {-1, -1, 1} := by
    rw [show f = (X + 1) ^ 2 * (X - 1) from rfl, roots_mul hf0, roots_pow,
      show (X + 1 : ℝ[X]) = X - C (-1) by simp [sub_eq_add_neg], roots_X_sub_C,
      ← C_1, roots_X_sub_C, two_nsmul]
    simp only [Multiset.singleton_add, Multiset.cons_add, Multiset.insert_eq_cons]
  exact ⟨hf0, hroots, by rw [hroots]; ext r; simp⟩

/-- Sharpness witness for Sylvester's half-open endpoint convention on `ℝ`:
`f = (X + 1) ^ 2 * (X - 1)` has a double root at `a = -1` with `g(-1) = -1 < 0` and a simple
root at `b = 1` with `g(1) = 1 > 0` (`g = X`). Across `(-1, 0)` the drop is `-1` (left endpoint
included for `g < 0`), across `(0, 1)` the drop is `1` (right endpoint included for `g > 0`),
and across `(-1, 1)` both endpoints contribute to give `1 - 1 = 0`. -/
private theorem sylvester_endpoint_sharpness_witness :
    let f : ℝ[X] := (X + 1) ^ 2 * (X - 1)
    let g : ℝ[X] := X
    f.rootMultiplicity (-1) = 2 ∧ f.eval (-1) = 0 ∧ g.eval (-1) < 0 ∧
      f.eval 1 = 0 ∧ 0 < g.eval 1 ∧
      (TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f g) (-1) : ℤ) -
        (TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f g) 0 : ℤ) = -1 ∧
      (TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f g) 0 : ℤ) -
        (TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f g) 1 : ℤ) = 1 ∧
      (TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f g) (-1) : ℤ) -
        (TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f g) 1 : ℤ) = 0 := by
  intro f g
  obtain ⟨hf0, hroots, hfin⟩ := cubic_roots_witness
  have hmult : f.rootMultiplicity (-1) = 2 := by
    rw [← count_roots, hroots]; simp [show (-1 : ℝ) ≠ 1 by norm_num]
  have h_neg1_0 : (TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f g) (-1) : ℤ) -
      (TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f g) 0 : ℤ) = -1 := by
    rw [sylvester_theorem_finite hf0 g (by norm_num : (-1 : ℝ) < 0), hfin]
    have hp : (({-1, 1} : Finset ℝ).filter fun r ↦ -1 < r ∧ r ≤ 0 ∧ 0 < g.eval r) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> dsimp [g] <;> norm_num
    have hn : (({-1, 1} : Finset ℝ).filter fun r ↦ -1 ≤ r ∧ r < 0 ∧ g.eval r < 0) = {-1} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨rfl | rfl, h⟩ <;> [rfl; (dsimp [g] at h; norm_num at h)],
        by rintro rfl; exact ⟨Or.inl rfl, by dsimp [g]; norm_num⟩⟩
    rw [hp, hn]; norm_num
  have h_0_1 : (TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f g) 0 : ℤ) -
      (TauCeti.Sturm.signVariationsAt (reducedSylvesterSeq f g) 1 : ℤ) = 1 := by
    rw [sylvester_theorem_finite hf0 g (by norm_num : (0 : ℝ) < 1), hfin]
    have hp : (({-1, 1} : Finset ℝ).filter fun r ↦ 0 < r ∧ r ≤ 1 ∧ 0 < g.eval r) = {1} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨rfl | rfl, h⟩ <;> [(dsimp [g] at h; norm_num at h); rfl],
        by rintro rfl; exact ⟨Or.inr rfl, by dsimp [g]; norm_num⟩⟩
    have hn : (({-1, 1} : Finset ℝ).filter fun r ↦ 0 ≤ r ∧ r < 1 ∧ g.eval r < 0) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> dsimp [g] <;> norm_num
    rw [hp, hn]; norm_num
  exact ⟨hmult, by dsimp [f]; norm_num, by dsimp [g]; norm_num, by dsimp [f]; norm_num,
    by dsimp [g]; norm_num, h_neg1_0, h_0_1, by linarith⟩

/-- Multiplicity witness on `ℝ`: for `f = (X + 1) ^ 2 * (X - 1)`, `sturmCountIoc` counts distinct
roots (`2` globally, `1` on `(-2, 0]`) while `sturmMultiplicityCount` counts with multiplicity
(`3` globally, `2` on `(-2, 0]`). -/
private theorem sturmMultiplicityCount_double_root_witness :
    let f : ℝ[X] := (X + 1) ^ 2 * (X - 1)
    sturmCountIoc f ⊥ ⊤ = 2 ∧ sturmMultiplicityCount f ⊥ ⊤ = 3 ∧
      sturmCountIoc f (extOf (-2)) (extOf 0) = 1 ∧
      sturmMultiplicityCount f (extOf (-2)) (extOf 0) = 2 := by
  intro f
  obtain ⟨hf0, hroots, hfin⟩ := cubic_roots_witness
  have h1 : sturmCountIoc f ⊥ ⊤ = 2 := by
    rw [sturmCountIoc_def, sturm_theorem_univ hf0, hfin,
      Finset.card_pair (by norm_num : (-1 : ℝ) ≠ 1)]
  have h2 : sturmMultiplicityCount f ⊥ ⊤ = 3 := by
    rw [sturmMultiplicityCount_eq_countRootsIoc hf0 bot_lt_top, countRootsIoc_bot_top, hroots]; simp
  have h3 : sturmCountIoc f (extOf (-2)) (extOf 0) = 1 := by
    rw [sturmCountIoc_eq_card_roots hf0 (extOf_lt_extOf_iff.mpr (by norm_num : (-2 : ℝ) < 0)), hfin]
    have hfilt : (({-1, 1} : Finset ℝ).filter fun r ↦
        extOf (-2) < extOf r ∧ extOf r ≤ extOf 0) = {-1} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        extOf_lt_extOf_iff, extOf_le_extOf_iff]
      exact ⟨by rintro ⟨rfl | rfl, h⟩ <;> [rfl; norm_num at h],
        by rintro rfl; exact ⟨Or.inl rfl, by norm_num⟩⟩
    rw [hfilt, Finset.card_singleton]
  have h4 : sturmMultiplicityCount f (extOf (-2)) (extOf 0) = 2 := by
    rw [sturmMultiplicityCount_eq_countRootsIoc hf0
      (extOf_lt_extOf_iff.mpr (by norm_num : (-2 : ℝ) < 0)), countRootsIoc_extOf, hroots,
      show ({-1, -1, 1} : Multiset ℝ) = ([-1, -1, 1] : List ℝ) from rfl,
      Multiset.filter_coe, Multiset.coe_card]
    simp [show (-2 : ℝ) < -1 ∧ (-1 : ℝ) ≤ 0 by norm_num,
      show ¬ ((-2 : ℝ) < 1 ∧ (1 : ℝ) ≤ 0) by norm_num]
  exact ⟨h1, h2, h3, h4⟩

/-- Concrete dyadic isolation witness on `ℝ` for `X ^ 2 - 2` (irrational roots `±√2`):
`[(-3/2, -5/4), (5/4, 3/2)]` isolates both roots to width `< 1/2`. -/
private theorem dyadic_isolation_sqrt_two_witness :
    let f : ℝ[X] := X ^ 2 - 2
    let I₁ : Dyadic × Dyadic := (Dyadic.ofIntWithPrec (-3) 1, Dyadic.ofIntWithPrec (-5) 2)
    let I₂ : Dyadic × Dyadic := (Dyadic.ofIntWithPrec 5 2, Dyadic.ofIntWithPrec 3 1)
    IsDyadicIsolatingList f (1 / 2) [I₁, I₂] := by
  intro f I₁ I₂
  obtain ⟨w, hw⟩ := IsRealClosed.nonneg_iff_isSquare.mp (by norm_num : (0 : ℝ) ≤ 2)
  set α : ℝ := |w|
  have hα2 : α ^ 2 = 2 := by dsimp [α]; rw [sq_abs]; linarith
  have hα_pos : 0 < α := lt_of_le_of_ne (abs_nonneg w) fun h ↦ by rw [← h] at hα2; norm_num at hα2
  have hα_gt : (5 / 4 : ℝ) < α := by by_contra hle; push Not at hle; nlinarith
  have hα_lt : α < 3 / 2 := by by_contra hge; push Not at hge; nlinarith
  have hfac : f = (X - C α) * (X - C (-α)) := by
    dsimp [f]; rw [show (2 : ℝ[X]) = C (α ^ 2) by rw [← C_ofNat 2, hα2], map_pow, map_neg]; ring
  have hf0 : f ≠ 0 := hfac ▸ mul_ne_zero (X_sub_C_ne_zero α) (X_sub_C_ne_zero (-α))
  have hroots : f.roots.toFinset = {α, -α} := by
    rw [hfac, roots_mul (mul_ne_zero (X_sub_C_ne_zero α) (X_sub_C_ne_zero (-α))),
      roots_X_sub_C, roots_X_sub_C]
    ext r; simp
  have hI1_1 : (I₁.1.toRat : ℝ) = -3 / 2 := by
    dsimp [I₁]; rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]; push_cast; norm_num
  have hI1_2 : (I₁.2.toRat : ℝ) = -5 / 4 := by
    dsimp [I₁]; rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]; push_cast; norm_num
  have hI2_1 : (I₂.1.toRat : ℝ) = 5 / 4 := by
    dsimp [I₂]; rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]; push_cast; norm_num
  have hI2_2 : (I₂.2.toRat : ℝ) = 3 / 2 := by
    dsimp [I₂]; rw [Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]; push_cast; norm_num
  refine isDyadicIsolatingList_of_sturmCount hf0 ?_ ?_ ?_
  · intro I hI
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl
    · refine ⟨by rw [← Dyadic.toRat_lt_toRat_iff, ← Rat.cast_lt (K := ℝ), hI1_1, hI1_2]; norm_num,
        by rw [hI1_1, hI1_2]; norm_num, ?_⟩
      rw [hI1_1, hI1_2, sturmCountIoc_eq_card_roots hf0
        (extOf_lt_extOf_iff.mpr (by norm_num : (-3 / 2 : ℝ) < -5 / 4)), hroots]
      have hfilt : (({α, -α} : Finset ℝ).filter fun r ↦
          extOf (-3 / 2) < extOf r ∧ extOf r ≤ extOf (-5 / 4)) = {-α} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          extOf_lt_extOf_iff, extOf_le_extOf_iff]
        exact ⟨by rintro ⟨rfl | rfl, h1, h2⟩ <;> [linarith; rfl],
          by rintro rfl; exact ⟨Or.inr rfl, by linarith, by linarith⟩⟩
      rw [hfilt, Finset.card_singleton]
    · refine ⟨by rw [← Dyadic.toRat_lt_toRat_iff, ← Rat.cast_lt (K := ℝ), hI2_1, hI2_2]; norm_num,
        by rw [hI2_1, hI2_2]; norm_num, ?_⟩
      rw [hI2_1, hI2_2, sturmCountIoc_eq_card_roots hf0
        (extOf_lt_extOf_iff.mpr (by norm_num : (5 / 4 : ℝ) < 3 / 2)), hroots]
      have hfilt : (({α, -α} : Finset ℝ).filter fun r ↦
          extOf (5 / 4) < extOf r ∧ extOf r ≤ extOf (3 / 2)) = {α} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          extOf_lt_extOf_iff, extOf_le_extOf_iff]
        exact ⟨by rintro ⟨rfl | rfl, h1, h2⟩ <;> [rfl; linarith],
          by rintro rfl; exact ⟨Or.inl rfl, by linarith, by linarith⟩⟩
      rw [hfilt, Finset.card_singleton]
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
    rw [← Dyadic.toRat_le_toRat_iff, ← Rat.cast_le (K := ℝ), hI1_2, hI2_1]; norm_num
  · rw [sturm_theorem_univ hf0, hroots, Finset.card_pair (by linarith : α ≠ -α)]; rfl

end Witnesses

end Polynomial
