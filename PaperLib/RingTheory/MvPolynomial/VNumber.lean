module

public import PaperLib.RingTheory.Ideal.SymbolicPower
public import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.Algebra.MvPolynomial.Content
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization

/-!
# v-Number of Homogeneous and Monomial Ideals and Symbolic Power Colons

Local and global `v`-numbers (`MvPolynomial.localVNumber`, `MvPolynomial.vNumber`), initial degree
(`MvPolynomial.alphaDeg`), coordinate-subset degree (`MvPolynomial.coordVarDeg`), monomial colon
reduction, and symbolic-power colon criteria for squarefree monomial ideals under standard Lean
axioms.

## Main declarations
- **Invariants & boundaries**: `vNumberSet`, `localVNumber`, `vNumber`, `alphaDeg`, `coordVarDeg`,
  `coordVarSet`, `localVNumber_bot`, `vNumber_bot`, `localVNumber_top`, `vNumber_top`,
  `alphaDeg_bot`, `alphaDeg_top`.
- **Homogeneous & monomial reduction**: `isHomogeneous_of_mem_associatedPrimes`,
  `exists_isHomogeneous_colon_eq_of_mem_associatedPrimes`, `vNumber_le_localVNumber`,
  `vNumber_eq_sInf_localVNumber`,
  `exists_monomial_colon_eq_of_isHomogeneous_colon_eq_coordVarIdeal`,
  `exists_monomial_colon_eq_of_mem_associatedPrimes`, `localVNumber_eq_sInf_monomial`,
  `vNumber_eq_sInf_monomial`, `IsMonomialIdeal.alphaDeg_sub_one_le_localVNumber`,
  `IsMonomialIdeal.alphaDeg_sub_one_le_vNumber`.
- **Symbolic powers, colons & witnesses**: `mem_coordVarIdeal_pow_iff`,
  `isPPrimary_coordVarIdeal_pow`, `coordVarIdeal_symbolicPow_eq_pow`,
  `Ideal.IsRadical.associatedPrimes_eq_minimalPrimes`,
  `IsSquarefreeMonomialIdeal.minimalSymbolicPow_eq_iInf_associatedPrimes`,
  `IsSquarefreeMonomialIdeal.mem_minimalSymbolicPow_iff_forall_coordVarDeg`,
  `IsSquarefreeMonomialIdeal.colon_monomial_eq_of_le_minimalSymbolicPow`,
  `IsSquarefreeMonomialIdeal.colon_minimalSymbolicPow_monomial_eq_iff`,
  `vNumber_squarefreePairIdeal`, `minimalSymbolicPow_two_squarefreePairIdeal_eq_pow`,
  `vNumber_minimalSymbolicPow_two_squarefreePairIdeal`, `vNumber_embIdeal`.

## References

* Wenjie Huo, Guangjun Zhu, Jiaxin Li, *The $\mathrm{v}$-number of powers of ideals associated
  with chessboard complexes*, arXiv:2609.37112 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Ideal

private lemma colon_singleton_eq_top_of_mem {R : Type*} [CommSemiring R] {I : Ideal R} {x : R}
    (hx : x ∈ I) : I.colon ({x} : Set R) = ⊤ :=
  eq_top_iff.mpr fun r _ ↦ Submodule.mem_colon_singleton.mpr (smul_eq_mul r x ▸ I.mul_mem_left r hx)
private lemma colon_singleton_one {R : Type*} [CommSemiring R] (I : Ideal R) :
    I.colon ({(1 : R)} : Set R) = I := by ext r; simp [Submodule.mem_colon_singleton]
private lemma le_colon_singleton {R : Type*} [CommSemiring R] {I : Ideal R} {x : R} :
    I ≤ I.colon ({x} : Set R) := fun r hr ↦
  Submodule.mem_colon_singleton.mpr (smul_eq_mul r x ▸ I.mul_mem_right x hr)

/-- Over a Noetherian commutative ring `R`, `J.associatedPrimes = J.minimalPrimes` for any radical
ideal `J`. -/
theorem IsRadical.associatedPrimes_eq_minimalPrimes {R : Type*} [CommRing R] [IsNoetherianRing R]
    {J : Ideal R} (hJ : J.IsRadical) : J.associatedPrimes = J.minimalPrimes := by
  refine Set.Subset.antisymm (fun P hP ↦ ?_) ?_
  · obtain ⟨hP_prime, x, hx⟩ := hP
    have hx_not : x ∉ J := fun hxJ ↦ hP_prime.ne_top <| by
      rw [hx, colon_singleton_eq_top_of_mem hxJ, radical_top]
    have hnot_all : ¬ ∀ Q ∈ J.minimalPrimes, x ∈ Q := fun hall ↦
      hx_not (by rw [← hJ.radical, ← sInf_minimalPrimes]; exact mem_sInf.mpr hall)
    push Not at hnot_all; obtain ⟨Q, hQmin, hxQ⟩ := hnot_all
    have hPQ : P ≤ Q := fun r hr ↦ by
      rw [hx, mem_radical_iff] at hr; obtain ⟨n, hn⟩ := hr
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hn
      exact hQmin.isPrime.mem_of_pow_mem n
        ((hQmin.isPrime.mul_mem_iff_mem_or_mem.mp (hQmin.le hn)).resolve_right hxQ)
    exact (hQmin.2 ⟨hP_prime, hx ▸ le_colon_singleton.trans le_radical⟩ hPQ).antisymm hPQ ▸ hQmin
  · rw [ideal_associatedPrimes_eq_quotient]
    have h := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R (R ⧸ J)
    rwa [annihilator_quotient] at h
end Ideal
namespace MvPolynomial
private lemma isHomogeneous_monomial_one {V R : Type*} [CommSemiring R] (m : V →₀ ℕ) :
    (monomial m (1 : R)).IsHomogeneous (m.sum fun _ e ↦ e) :=
  isHomogeneous_monomial 1 (by simp [Finsupp.degree_apply, Finsupp.sum])
/-! ### 1. Local and global v-numbers, initial degree, and coordinate-subset degrees -/
section Defs
variable {V R : Type*} [CommSemiring R]
/-- The set of degrees `d` of homogeneous polynomials `f` realizing `I.colon {f} = P`. -/
def vNumberSet (I P : Ideal (MvPolynomial V R)) : Set ℕ :=
  {d : ℕ | ∃ f : MvPolynomial V R, f.IsHomogeneous d ∧ I.colon ({f} : Set (MvPolynomial V R)) = P}
/-- Definitional unfolding of `MvPolynomial.vNumberSet`. -/
lemma vNumberSet_def (I P : Ideal (MvPolynomial V R)) : vNumberSet I P = {d : ℕ |
    ∃ f : MvPolynomial V R, f.IsHomogeneous d ∧ I.colon ({f} : Set (MvPolynomial V R)) = P} := rfl
/-- Membership characterization for `MvPolynomial.vNumberSet`. -/
@[simp, grind =] lemma mem_vNumberSet_iff {I P : Ideal (MvPolynomial V R)} {d : ℕ} :
    d ∈ vNumberSet I P ↔ ∃ f : MvPolynomial V R,
      f.IsHomogeneous d ∧ I.colon ({f} : Set (MvPolynomial V R)) = P := Iff.rfl
/-- Local `v`-number `v_P(I)` of `I` at `P`, defined as `sInf (vNumberSet I P)`. -/
noncomputable def localVNumber (I P : Ideal (MvPolynomial V R)) : ℕ := sInf (vNumberSet I P)
/-- Definitional unfolding of `MvPolynomial.localVNumber`. -/
lemma localVNumber_def (I P : Ideal (MvPolynomial V R)) :
    localVNumber I P = sInf (vNumberSet I P) := rfl
/-- Global `v`-number `v(I)` of `I`, the least degree of a homogeneous colon witness over
`P ∈ I.associatedPrimes`. -/
noncomputable def vNumber (I : Ideal (MvPolynomial V R)) : ℕ :=
  sInf {d : ℕ | ∃ P ∈ I.associatedPrimes, ∃ f : MvPolynomial V R,
    f.IsHomogeneous d ∧ I.colon ({f} : Set (MvPolynomial V R)) = P}
/-- Definitional unfolding of `MvPolynomial.vNumber`. -/
lemma vNumber_def (I : Ideal (MvPolynomial V R)) :
    vNumber I = sInf {d : ℕ | ∃ P ∈ I.associatedPrimes, ∃ f : MvPolynomial V R,
      f.IsHomogeneous d ∧ I.colon ({f} : Set (MvPolynomial V R)) = P} := rfl
/-- Initial degree `α(I)` of `I`, the least degree of a nonzero homogeneous element of `I`. -/
noncomputable def alphaDeg (I : Ideal (MvPolynomial V R)) : ℕ :=
  sInf {d : ℕ | ∃ f ∈ I, f ≠ 0 ∧ f.IsHomogeneous d}
/-- Definitional unfolding of `MvPolynomial.alphaDeg`. -/
lemma alphaDeg_def (I : Ideal (MvPolynomial V R)) :
    alphaDeg I = sInf {d : ℕ | ∃ f ∈ I, f ≠ 0 ∧ f.IsHomogeneous d} := rfl
/-- The set of variable indices `v` for which `X v ∈ P`. -/
def coordVarSet (P : Ideal (MvPolynomial V R)) : Set V := {v : V | X v ∈ P}
/-- Definitional unfolding of `MvPolynomial.coordVarSet`. -/
lemma coordVarSet_def (P : Ideal (MvPolynomial V R)) : coordVarSet P = {v : V | X v ∈ P} := rfl
/-- Membership characterization for `MvPolynomial.coordVarSet`. -/
@[simp, grind =] lemma mem_coordVarSet_iff {P : Ideal (MvPolynomial V R)} {v : V} :
    v ∈ coordVarSet P ↔ X v ∈ P := Iff.rfl
private lemma X_mem_coordVarIdeal_iff [Nontrivial R] {T : Set V} {v : V} :
    X v ∈ coordVarIdeal R T ↔ v ∈ T := by
  classical
  rw [mem_coordVarIdeal_iff, X, support_monomial, ite_eq_right one_ne_zero]
  simp only [Finset.mem_singleton, forall_eq]
  exact ⟨fun ⟨i, hi, hne⟩ ↦ (by_contra fun hne' ↦ hne (Finsupp.single_eq_of_ne hne') : i = v) ▸ hi,
    fun hv ↦ ⟨v, hv, by simp⟩⟩
/-- Over `[Nontrivial R]`, `coordVarSet (coordVarIdeal R T) = T`. -/
@[simp, grind =] lemma coordVarSet_coordVarIdeal [Nontrivial R] (T : Set V) :
    coordVarSet (coordVarIdeal R T) = T := Set.ext fun _ ↦ X_mem_coordVarIdeal_iff
private theorem coordVarIdeal_le_coordVarIdeal_iff [Nontrivial R] {S T : Set V} :
    coordVarIdeal R S ≤ coordVarIdeal R T ↔ S ⊆ T :=
  ⟨fun h _ hv ↦ X_mem_coordVarIdeal_iff.mp (h (X_mem_coordVarIdeal_iff.mpr hv)),
    fun h ↦ coordVarIdeal_mono R h⟩
private theorem coordVarIdeal_inj [Nontrivial R] {S T : Set V} :
    coordVarIdeal R S = coordVarIdeal R T ↔ S = T :=
  ⟨fun h ↦ Set.Subset.antisymm (coordVarIdeal_le_coordVarIdeal_iff.mp h.le)
    (coordVarIdeal_le_coordVarIdeal_iff.mp h.ge), fun h ↦ h ▸ rfl⟩
end Defs
section CoordVarDeg
variable {V : Type*}
/-- Coordinate-subset degree `∑ v ∈ m.support with v ∈ T, m v` of `m : V →₀ ℕ` on `T : Set V`. -/
noncomputable def coordVarDeg (T : Set V) (m : V →₀ ℕ) : ℕ := by
  classical exact ∑ v ∈ m.support with v ∈ T, m v
/-- Definitional unfolding of `MvPolynomial.coordVarDeg`. -/
lemma coordVarDeg_def (T : Set V) (m : V →₀ ℕ) :
    coordVarDeg T m = by classical exact ∑ v ∈ m.support with v ∈ T, m v := rfl
/-- Filtered-sum presentation of `coordVarDeg` for any `[DecidablePred (· ∈ T)]`. -/
lemma coordVarDeg_eq_sum_filter (T : Set V) [DecidablePred (· ∈ T)] (m : V →₀ ℕ) :
    coordVarDeg T m = ∑ v ∈ m.support with v ∈ T, m v := by
  rw [coordVarDeg_def]; congr 1; ext _; simp
/-- Over `[Fintype V]`, `coordVarDeg T m = ∑ v : V, if v ∈ T then m v else 0`. -/
lemma coordVarDeg_eq_sum_fintype [Fintype V] (T : Set V) [DecidablePred (· ∈ T)] (m : V →₀ ℕ) :
    coordVarDeg T m = ∑ v : V, if v ∈ T then m v else 0 := by
  rw [coordVarDeg_eq_sum_filter, Finset.sum_filter]
  exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ by
    rw [Finsupp.notMem_support_iff.mp hv, ite_self]
/-- Coordinate-subset degree of `0` is `0`. -/
@[simp, grind =] lemma coordVarDeg_zero (T : Set V) :
    coordVarDeg T (0 : V →₀ ℕ) = 0 := by rw [coordVarDeg_def]; simp
/-- Coordinate-subset degree on `∅` is `0`. -/
@[simp, grind =] lemma coordVarDeg_empty (m : V →₀ ℕ) :
    coordVarDeg (∅ : Set V) m = 0 := by rw [coordVarDeg_def]; simp
/-- Coordinate-subset degree on `Set.univ` equals `m.sum (fun _ e ↦ e)`. -/
@[simp, grind =] lemma coordVarDeg_univ (m : V →₀ ℕ) :
    coordVarDeg (Set.univ : Set V) m = m.sum (fun _ e ↦ e) := by
  rw [coordVarDeg_def, Finsupp.sum]; simp

/-- Coordinate-subset degree is additive under exponent addition. -/
@[simp, grind =] theorem coordVarDeg_add (T : Set V) (m₁ m₂ : V →₀ ℕ) :
    coordVarDeg T (m₁ + m₂) = coordVarDeg T m₁ + coordVarDeg T m₂ := by
  classical
  let s : Finset V := (m₁.support ∪ m₂.support).filter (· ∈ T)
  have hsub (a : V →₀ ℕ) (ha : a.support ⊆ m₁.support ∪ m₂.support) :
      coordVarDeg T a = ∑ v ∈ s, a v := by
    rw [coordVarDeg_eq_sum_filter]
    exact Finset.sum_subset (Finset.filter_subset_filter _ ha) fun v hvs hv ↦
      Finsupp.notMem_support_iff.mp fun hmem ↦
        hv (Finset.mem_filter.mpr ⟨hmem, (Finset.mem_filter.mp hvs).2⟩)
  rw [hsub (m₁ + m₂) Finsupp.support_add, hsub m₁ Finset.subset_union_left,
    hsub m₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ add_apply m₁ m₂ v

/-- Coordinate-subset degree of `Finsupp.single v n`. -/
lemma coordVarDeg_single (T : Set V) (v : V) [Decidable (v ∈ T)] (n : ℕ) :
    coordVarDeg T (Finsupp.single v n) = if v ∈ T then n else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · classical
    rw [coordVarDeg_eq_sum_filter, Finset.sum_filter, Finset.sum_eq_single v
      (fun a _ ha ↦ by simp [Finsupp.single_eq_of_ne ha])
      (fun hnot ↦ False.elim (hn (by simpa using hnot)))]
    by_cases hv : v ∈ T <;> simp [hv]
/-- When `v ∈ T`, `coordVarDeg T (Finsupp.single v n) = n`. -/
@[simp, grind =] lemma coordVarDeg_single_of_mem {T : Set V} {v : V} (hv : v ∈ T) (n : ℕ) :
    coordVarDeg T (Finsupp.single v n) = n := by classical rw [coordVarDeg_single, ite_eq_left hv]
/-- When `v ∉ T`, `coordVarDeg T (Finsupp.single v n) = 0`. -/
@[simp, grind =] lemma coordVarDeg_single_of_notMem {T : Set V} {v : V} (hv : v ∉ T) (n : ℕ) :
    coordVarDeg T (Finsupp.single v n) = 0 := by classical rw [coordVarDeg_single, ite_eq_right hv]

/-- Coordinate-subset degree scales multiplicatively under `c • m`. -/
@[simp, grind =] theorem coordVarDeg_smul (T : Set V) (c : ℕ) (m : V →₀ ℕ) :
    coordVarDeg T (c • m) = c * coordVarDeg T m := by
  induction c with | zero => simp | succ n ih => rw [succ_nsmul, coordVarDeg_add, ih]; ring
/-- Coordinate-subset degree preserves differences `m₁ - m₂` when `m₂ ≤ m₁`. -/
theorem coordVarDeg_tsub (T : Set V) {m₁ m₂ : V →₀ ℕ} (h : m₂ ≤ m₁) :
    coordVarDeg T (m₁ - m₂) = coordVarDeg T m₁ - coordVarDeg T m₂ := by
  have hadd := coordVarDeg_add T (m₁ - m₂) m₂; rw [tsub_add_cancel_of_le h] at hadd; omega
/-- Coordinate-subset degree is monotone in `T`. -/
theorem coordVarDeg_mono {S T : Set V} (h : S ⊆ T) (m : V →₀ ℕ) :
    coordVarDeg S m ≤ coordVarDeg T m := by
  classical
  rw [coordVarDeg_eq_sum_filter, coordVarDeg_eq_sum_filter]
  exact Finset.sum_le_sum_of_subset fun v hv ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, h (Finset.mem_filter.mp hv).2⟩
/-- Coordinate-subset degree is bounded above by `m.sum (fun _ e ↦ e)`. -/
theorem coordVarDeg_le_sum (T : Set V) (m : V →₀ ℕ) :
    coordVarDeg T m ≤ m.sum (fun _ e ↦ e) :=
  coordVarDeg_univ m ▸ coordVarDeg_mono (Set.subset_univ T) m
/-- Coordinate-subset degree is monotone in `m`. -/
theorem coordVarDeg_le_of_le (T : Set V) {m₁ m₂ : V →₀ ℕ} (h : m₁ ≤ m₂) :
    coordVarDeg T m₁ ≤ coordVarDeg T m₂ := by
  obtain ⟨δ, rfl⟩ := exists_add_of_le h; rw [coordVarDeg_add]; exact Nat.le_add_right _ _
/-- `coordVarDeg T m = 0` iff every `v ∈ T` has `m v = 0`. -/
theorem coordVarDeg_eq_zero_iff (T : Set V) (m : V →₀ ℕ) :
    coordVarDeg T m = 0 ↔ ∀ v ∈ T, m v = 0 := by
  classical
  rw [coordVarDeg_eq_sum_filter, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_filter, Finsupp.mem_support_iff, ne_eq, and_imp]
  exact ⟨fun h v hv ↦ by_contra fun hne ↦ hne (h v hne hv), fun h v hv hT ↦ h v hT⟩
/-- `1 ≤ coordVarDeg T m` iff there exists `v ∈ T` with `m v ≠ 0`. -/
theorem one_le_coordVarDeg_iff (T : Set V) (m : V →₀ ℕ) :
    1 ≤ coordVarDeg T m ↔ ∃ v ∈ T, m v ≠ 0 := by
  rw [← not_iff_not, not_le, Nat.lt_one_iff, coordVarDeg_eq_zero_iff]; push Not; rfl
end CoordVarDeg

section AlphaAndBoundary
variable {V R : Type*}

section Semiring
variable [CommSemiring R]

/-- A local `v`-number is bounded above by the degree of any homogeneous witness for `P`. -/
theorem localVNumber_le_of_isHomogeneous_colon_eq {I P : Ideal (MvPolynomial V R)}
    {f : MvPolynomial V R} {d : ℕ} (hf : f.IsHomogeneous d)
    (hcol : I.colon ({f} : Set (MvPolynomial V R)) = P) : localVNumber I P ≤ d :=
  Nat.sInf_le ⟨f, hf, hcol⟩
/-- Global `v`-number is bounded above by the degree of any homogeneous witness of `P ∈ Ass(I)`. -/
theorem vNumber_le_of_isHomogeneous_colon_eq {I P : Ideal (MvPolynomial V R)}
    (hP : P ∈ I.associatedPrimes) {f : MvPolynomial V R} {d : ℕ} (hf : f.IsHomogeneous d)
    (hcol : I.colon ({f} : Set (MvPolynomial V R)) = P) : vNumber I ≤ d :=
  Nat.sInf_le ⟨P, hP, f, hf, hcol⟩
/-- Whenever `vNumberSet I P` is nonempty for `P ∈ I.associatedPrimes`,
`vNumber I ≤ localVNumber I P`. -/
theorem vNumber_le_localVNumber_of_nonempty {I P : Ideal (MvPolynomial V R)}
    (hP : P ∈ I.associatedPrimes) (hne : (vNumberSet I P).Nonempty) :
    vNumber I ≤ localVNumber I P := by
  have hmem := Nat.sInf_mem hne; rw [Set.mem_ofPred_eq] at hmem
  obtain ⟨f, hf, hcol⟩ := hmem; exact vNumber_le_of_isHomogeneous_colon_eq hP hf hcol

/-- Whenever `vNumberSet I P` is nonempty for every `P ∈ I.associatedPrimes`,
`vNumber I = sInf (localVNumber I '' I.associatedPrimes)`. -/
theorem vNumber_eq_sInf_localVNumber_of_forall_nonempty {I : Ideal (MvPolynomial V R)}
    (h : ∀ P ∈ I.associatedPrimes, (vNumberSet I P).Nonempty) :
    vNumber I = sInf (localVNumber I '' I.associatedPrimes) := by
  by_cases hass : I.associatedPrimes.Nonempty
  · have hS : ({d : ℕ | ∃ P ∈ I.associatedPrimes, ∃ f : MvPolynomial V R,
        f.IsHomogeneous d ∧ I.colon ({f} : Set (MvPolynomial V R)) = P}).Nonempty :=
      let ⟨P, hP⟩ := hass; let ⟨d, hd⟩ := h P hP; ⟨d, P, hP, hd⟩
    refine le_antisymm (le_csInf (hass.image (localVNumber I)) fun _ ⟨P, hP, hEq⟩ ↦
      hEq ▸ vNumber_le_localVNumber_of_nonempty hP (h P hP)) ?_
    have hmem := Nat.sInf_mem hS; rw [Set.mem_ofPred_eq] at hmem
    obtain ⟨P, hP, f, hf, hcol⟩ := hmem
    exact (Nat.sInf_le (s := localVNumber I '' I.associatedPrimes) ⟨P, hP, rfl⟩).trans
      (localVNumber_le_of_isHomogeneous_colon_eq hf hcol)
  · rw [Set.not_nonempty_iff_eq_empty] at hass
    rw [hass, Set.image_empty, Nat.sInf_empty, vNumber_def, show {d : ℕ | ∃ P ∈ I.associatedPrimes,
      ∃ f : MvPolynomial V R, f.IsHomogeneous d ∧ I.colon ({f} : Set (MvPolynomial V R)) = P} = ∅
      from Set.eq_empty_of_forall_notMem fun d ⟨P, hP, _⟩ ↦ by simp [hass] at hP, Nat.sInf_empty]

/-- Over `[CommSemiring R] [NoZeroDivisors R]`, `localVNumber ⊥ P = 0` for every ideal `P`. -/
@[simp] theorem localVNumber_bot [NoZeroDivisors R] (P : Ideal (MvPolynomial V R)) :
    localVNumber (⊥ : Ideal (MvPolynomial V R)) P = 0 := by
  by_cases htop : P = ⊤
  · subst htop; exact Nat.eq_zero_of_le_zero (localVNumber_le_of_isHomogeneous_colon_eq
      (isHomogeneous_zero V R 0)
      (Ideal.colon_singleton_eq_top_of_mem (Submodule.zero_mem (⊥ : Ideal (MvPolynomial V R)))))
  · rcases subsingleton_or_nontrivial R with _ | _
    · exact absurd (Subsingleton.elim P ⊤) htop
    · by_cases hbot : P = ⊥
      · subst hbot; exact Nat.eq_zero_of_le_zero (localVNumber_le_of_isHomogeneous_colon_eq
          (isHomogeneous_one V R) (Ideal.colon_singleton_one ⊥))
      · rw [localVNumber_def, show vNumberSet (⊥ : Ideal (MvPolynomial V R)) P = ∅ from
          Set.eq_empty_of_forall_notMem fun d ⟨f, _, hcol⟩ ↦ by
            by_cases hf : f = 0
            · exact htop (hcol.symm.trans (hf ▸ Ideal.colon_singleton_eq_top_of_mem
                (Submodule.zero_mem (⊥ : Ideal (MvPolynomial V R)))))
            · refine hbot (hcol.symm.trans (eq_bot_iff.mpr fun r hr ↦ ?_))
              rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul, mul_eq_zero] at hr
              exact hr.resolve_right hf, Nat.sInf_empty]

/-- Over `[CommSemiring R] [NoZeroDivisors R]`, `vNumber ⊥ = 0`. -/
theorem vNumber_bot_of_noZeroDivisors [NoZeroDivisors R] :
    vNumber (⊥ : Ideal (MvPolynomial V R)) = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [vNumber_def, show ({d : ℕ | ∃ P ∈ (⊥ : Ideal (MvPolynomial V R)).associatedPrimes,
        ∃ f : MvPolynomial V R, f.IsHomogeneous d ∧
          (⊥ : Ideal (MvPolynomial V R)).colon ({f} : Set (MvPolynomial V R)) = P}) = ∅ from
      Set.eq_empty_of_forall_notMem fun d ⟨P, hP, _⟩ ↦
        hP.toIsPrime.ne_top (Subsingleton.elim P ⊤), Nat.sInf_empty]
  · have hbot_prime : (⊥ : Ideal (MvPolynomial V R)).IsPrime :=
      ⟨bot_ne_top, fun {a b} h ↦ by simpa [Ideal.mem_bot, mul_eq_zero] using h⟩
    exact Nat.eq_zero_of_le_zero (vNumber_le_of_isHomogeneous_colon_eq
      ⟨hbot_prime, 1, by rw [Ideal.colon_singleton_one, Ideal.radical_bot_of_isReduced]⟩
      (isHomogeneous_one V R) (Ideal.colon_singleton_one ⊥))

/-- For any ideal `P`, `localVNumber ⊤ P = 0`. -/
@[simp] theorem localVNumber_top (P : Ideal (MvPolynomial V R)) :
    localVNumber (⊤ : Ideal (MvPolynomial V R)) P = 0 := by
  by_cases htop : P = ⊤
  · subst htop; exact Nat.eq_zero_of_le_zero (localVNumber_le_of_isHomogeneous_colon_eq
      (isHomogeneous_one V R) (Ideal.colon_singleton_eq_top_of_mem Submodule.mem_top))
  · rw [localVNumber_def, show vNumberSet (⊤ : Ideal (MvPolynomial V R)) P = ∅ from
      Set.eq_empty_of_forall_notMem fun d ⟨f, _, hcol⟩ ↦
        htop (hcol.symm.trans (Ideal.colon_singleton_eq_top_of_mem Submodule.mem_top)),
      Nat.sInf_empty]
/-- For the unit ideal `⊤`, `vNumber ⊤ = 0`. -/
@[simp] theorem vNumber_top : vNumber (⊤ : Ideal (MvPolynomial V R)) = 0 := by
  rw [vNumber_def, show ({d : ℕ | ∃ P ∈ (⊤ : Ideal (MvPolynomial V R)).associatedPrimes,
      ∃ f : MvPolynomial V R, f.IsHomogeneous d ∧
        (⊤ : Ideal (MvPolynomial V R)).colon ({f} : Set (MvPolynomial V R)) = P}) = ∅ from
    Set.eq_empty_of_forall_notMem fun d ⟨P, ⟨hPp, x, hx⟩, _⟩ ↦
      hPp.ne_top (top_le_iff.mp (hx ▸ Ideal.le_colon_singleton.trans Ideal.le_radical)),
    Nat.sInf_empty]
/-- `alphaDeg ⊥ = 0`. -/
@[simp, grind =] theorem alphaDeg_bot : alphaDeg (⊥ : Ideal (MvPolynomial V R)) = 0 := by
  rw [alphaDeg_def,
    show {d : ℕ | ∃ f ∈ (⊥ : Ideal (MvPolynomial V R)), f ≠ 0 ∧ f.IsHomogeneous d} = ∅ from
      Set.eq_empty_of_forall_notMem (by simp), Nat.sInf_empty]
/-- Over `[Nontrivial R]`, `alphaDeg ⊤ = 0`. -/
@[simp, grind =] theorem alphaDeg_top [Nontrivial R] :
    alphaDeg (⊤ : Ideal (MvPolynomial V R)) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨1, Submodule.mem_top, one_ne_zero, isHomogeneous_one V R⟩)
/-- For a monomial ideal `I` over `[Nontrivial R]`, `alphaDeg I` equals the least exponent sum
among monic monomials `monomial m 1 ∈ I`. -/
theorem alphaDeg_eq_sInf_monomial [Nontrivial R] {I : Ideal (MvPolynomial V R)}
    (hI : IsMonomialIdeal I) : alphaDeg I =
      sInf {d : ℕ | ∃ m : V →₀ ℕ, monomial m (1 : R) ∈ I ∧ m.sum (fun _ e ↦ e) = d} := by
  rw [alphaDeg_def]; congr 1; ext d; constructor
  · rintro ⟨f, hfI, hf0, hfhom⟩; obtain ⟨m, hm_supp⟩ := support_nonempty.mpr hf0
    exact ⟨m, hI.mem_iff.mp hfI m hm_supp,
      by simpa [Finsupp.weight_apply, Finsupp.sum] using hfhom (mem_support_iff.mp hm_supp)⟩
  · rintro ⟨m, hmI, rfl⟩
    refine ⟨monomial m (1 : R), hmI, fun hz ↦ ?_, isHomogeneous_monomial_one m⟩
    have hc := congrArg (fun p : MvPolynomial V R ↦ p.coeff m) hz; classical
    rw [coeff_monomial, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, zero_apply] at hc
    exact one_ne_zero hc
end Semiring
section CommRingBot
variable [CommRing R]
/-- Over any commutative ring `R`, `vNumber (⊥ : Ideal (MvPolynomial V R)) = 0`. -/
@[simp] theorem vNumber_bot : vNumber (⊥ : Ideal (MvPolynomial V R)) = 0 := by
  classical
  by_cases hS : ({d : ℕ | ∃ P ∈ (⊥ : Ideal (MvPolynomial V R)).associatedPrimes,
      ∃ f : MvPolynomial V R, f.IsHomogeneous d ∧
        (⊥ : Ideal (MvPolynomial V R)).colon ({f} : Set (MvPolynomial V R)) = P}).Nonempty
  · obtain ⟨_, P, hP, f, _, hcol⟩ := hS; have hP_prime : P.IsPrime := hP.toIsPrime
    let p : Ideal R := P.comap C
    have hp_inf : f.support.inf (fun m ↦ (⊥ : Ideal R).colon {f.coeff m}) = p := by
      refine le_antisymm (fun r hr ↦ ?_) (Finset.le_inf fun m _ r hr ↦ ?_)
      · rw [Ideal.mem_comap, ← hcol, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul]
        ext m; simp only [coeff_C_mul, AddMonoidAlgebra.coeff_zero, zero_apply]
        by_cases hm : m ∈ f.support
        · have hrm := Submodule.mem_finsetInf.mp hr m hm
          rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at hrm
          simpa [mul_comm] using hrm
        · rw [notMem_support_iff.mp hm, mul_zero]
      · rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]
        rw [Ideal.mem_comap, ← hcol, Submodule.mem_colon_singleton, smul_eq_mul,
          Submodule.mem_bot] at hr
        have hc := congrArg (fun q : MvPolynomial V R ↦ q.coeff m) hr
        rw [coeff_C_mul, AddMonoidAlgebra.coeff_zero, zero_apply] at hc
        simpa [mul_comm] using hc
    obtain ⟨m₀, hm₀_supp, hm₀_le⟩ := (Ideal.IsPrime.inf_le' (hP_prime.comap C)).mp hp_inf.le
    have hm₀_eq : (⊥ : Ideal R).colon {f.coeff m₀} = p :=
      le_antisymm hm₀_le (hp_inf ▸ Finset.inf_le hm₀_supp)
    have hCc_col : (⊥ : Ideal (MvPolynomial V R)).colon {C (f.coeff m₀)} = P := by
      refine le_antisymm (fun g hg ↦ ?_) (fun g hg ↦ ?_)
      · rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at hg
        rw [g.as_sum]; refine P.sum_mem fun a _ ↦ ?_
        have hga : g.coeff a ∈ p := by
          rw [← hm₀_eq, Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]
          have hc := congrArg (fun q : MvPolynomial V R ↦ q.coeff a) hg
          rw [mul_comm, coeff_C_mul, AddMonoidAlgebra.coeff_zero, zero_apply] at hc
          simpa [mul_comm] using hc
        rw [← mul_one (g.coeff a), ← C_mul_monomial]; exact P.mul_mem_right _ hga
      · rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at hg
        obtain ⟨k, hk⟩ := exists_contentIdeal_pow_succ_mul_eq g f
        have hpow_bot : g.contentIdeal ^ (k + 1) * f.contentIdeal = ⊥ := by
          rw [hk, hg, contentIdeal_zero, Ideal.mul_bot]
        rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]
        ext a; rw [mul_comm]
        simp only [coeff_C_mul, AddMonoidAlgebra.coeff_zero, zero_apply]
        have hga_pow : (g.coeff a) ^ (k + 1) ∈ (⊥ : Ideal R).colon {f.coeff m₀} := by
          rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]
          have hmem : (g.coeff a) ^ (k + 1) * f.coeff m₀ ∈
              g.contentIdeal ^ (k + 1) * f.contentIdeal :=
            Ideal.mul_mem_mul (Ideal.pow_mem_pow (g.coeff_mem_contentIdeal a) (k + 1))
              (f.coeff_mem_contentIdeal m₀)
          rwa [hpow_bot, Submodule.mem_bot] at hmem
        have hga_p : g.coeff a ∈ p := (hP_prime.comap C).mem_of_pow_mem (k + 1) (by
          change g.coeff a ^ (k + 1) ∈ p; rwa [← hm₀_eq])
        rw [← hm₀_eq, Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot] at hga_p
        simpa [mul_comm] using hga_p
    exact Nat.eq_zero_of_le_zero
      (vNumber_le_of_isHomogeneous_colon_eq hP (isHomogeneous_C V (f.coeff m₀)) hCc_col)
  · rw [vNumber_def, Set.not_nonempty_iff_eq_empty.mp hS, Nat.sInf_empty]
end CommRingBot
end AlphaAndBoundary

/-! ### 2. Homogeneous initial degree and associated primes of homogeneous ideals -/

section HomogeneousAssocPrimes
attribute [local instance] MvPolynomial.gradedAlgebra

private lemma homogeneous_deg_set_eq_totalDegree {V R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial V R)} (hI : I.IsHomogeneous (homogeneousSubmodule V R)) :
    {d : ℕ | ∃ f ∈ I, f ≠ 0 ∧ f.IsHomogeneous d} =
      {d : ℕ | ∃ f ∈ I, f ≠ 0 ∧ f.totalDegree = d} := by
  ext d; constructor
  · rintro ⟨f, hI', h0, hh⟩; exact ⟨f, hI', h0, hh.totalDegree h0⟩
  · rintro ⟨f, hI', h0, rfl⟩
    obtain ⟨m, hm_s, hm_d⟩ := Finset.exists_mem_eq_sup f.support
      (support_nonempty.mpr h0) (fun s : V →₀ ℕ ↦ ∑ x ∈ s.support, s x)
    have hdeg_m : m.degree = f.totalDegree := hm_d.symm
    have hg0 : homogeneousComponent f.totalDegree f ≠ 0 := fun hz ↦ by
      have hc := congrArg (fun p : MvPolynomial V R ↦ p.coeff m) hz
      classical
      rw [coeff_homogeneousComponent, ite_eq_left hdeg_m, AddMonoidAlgebra.coeff_zero,
        zero_apply] at hc
      exact mem_support_iff.mp hm_s hc
    exact ⟨homogeneousComponent f.totalDegree f, homogeneousComponent_mem_of_mem hI hI' _,
      hg0, homogeneousComponent_isHomogeneous f.totalDegree f⟩

/-- For any homogeneous ideal `I`, `alphaDeg I = sInf {d | ∃ f ∈ I, f ≠ 0 ∧ f.totalDegree = d}`. -/
theorem alphaDeg_eq_sInf_totalDegree {V R : Type*} [CommSemiring R] {I : Ideal (MvPolynomial V R)}
    (hI : I.IsHomogeneous (homogeneousSubmodule V R)) :
    alphaDeg I = sInf {d : ℕ | ∃ f ∈ I, f ≠ 0 ∧ f.totalDegree = d} := by
  rw [alphaDeg_def, homogeneous_deg_set_eq_totalDegree hI]

/-- For a nonzero element `f` of a homogeneous ideal `I`, `alphaDeg I ≤ f.totalDegree`. -/
theorem alphaDeg_le_totalDegree_of_mem {V R : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial V R)} (hI : I.IsHomogeneous (homogeneousSubmodule V R))
    {f : MvPolynomial V R} (hfI : f ∈ I) (hf0 : f ≠ 0) : alphaDeg I ≤ f.totalDegree := by
  rw [alphaDeg_eq_sInf_totalDegree hI]; exact Nat.sInf_le ⟨f, hfI, hf0, rfl⟩

/-- Over `[Field k]`, any proper nonzero homogeneous ideal `I` satisfies `1 ≤ alphaDeg I`. -/
theorem one_le_alphaDeg_of_ne_bot_of_ne_top {V k : Type*} [Field k] {I : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule V k)) (hne_bot : I ≠ ⊥) (hne_top : I ≠ ⊤) :
    1 ≤ alphaDeg I := by
  obtain ⟨f, hfI, hf0⟩ := (Submodule.ne_bot_iff I).mp hne_bot
  have hne : {d : ℕ | ∃ g ∈ I, g ≠ 0 ∧ g.IsHomogeneous d}.Nonempty := by
    rw [homogeneous_deg_set_eq_totalDegree hI]; exact ⟨f.totalDegree, f, hfI, hf0, rfl⟩
  have hmem := Nat.sInf_mem hne; rw [Set.mem_ofPred_eq] at hmem
  obtain ⟨g, hgI, hg0, hghom⟩ := hmem; by_contra! hlt
  rw [show sInf {d : ℕ | ∃ g ∈ I, g ≠ 0 ∧ g.IsHomogeneous d} = 0 from
    Nat.lt_one_iff.mp (alphaDeg_def I ▸ hlt)] at hghom
  have hg_eq : g = C (g.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (hghom.totalDegree hg0)
  have hc0 : g.coeff 0 ≠ 0 := fun hc ↦ hg0 (by rw [hg_eq, hc, map_zero])
  exact hne_top (Ideal.eq_top_of_isUnit_mem I hgI (by rw [hg_eq]; exact (IsUnit.mk0 _ hc0).map C))

private lemma degree_add_eq {V : Type*} (a b : V →₀ ℕ) : (a + b).degree = a.degree + b.degree := by
  have h (x : V →₀ ℕ) : x.degree = coordVarDeg Set.univ x := by
    rw [Finsupp.degree_apply, coordVarDeg_eq_sum_filter]; simp
  rw [h, h, h, coordVarDeg_add]

private lemma homogeneousComponent_mul_eq_sum {V R : Type*} [CommSemiring R] (d : ℕ)
    (F G : MvPolynomial V R) : homogeneousComponent d (F * G) =
      ∑ a ∈ Finset.range (d + 1), homogeneousComponent a F * homogeneousComponent (d - a) G := by
  classical
  ext m; rw [coeff_homogeneousComponent, coeff_sum, Finset.sum_congr rfl fun a _ ↦ coeff_mul _ _ m,
    Finset.sum_comm, coeff_mul]
  by_cases hm : m.degree = d
  · rw [ite_eq_left hm]; refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hdeg : pq.1.degree + pq.2.degree = d := by
      rw [← degree_add_eq, Finset.mem_antidiagonal.mp hpq, hm]
    rw [Finset.sum_eq_single pq.1.degree (fun a _ hne ↦ by
        rw [coeff_homogeneousComponent, ite_eq_right (Ne.symm hne), zero_mul])
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega)))),
      coeff_homogeneousComponent, coeff_homogeneousComponent, ite_eq_left rfl,
      ite_eq_left (by omega)]
  · rw [ite_eq_right hm]
    refine (Finset.sum_eq_zero fun pq hpq ↦ Finset.sum_eq_zero fun a ha ↦ ?_).symm
    have hdeg : pq.1.degree + pq.2.degree = m.degree := by
      rw [← degree_add_eq, Finset.mem_antidiagonal.mp hpq]
    have ha_le : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with h1 h2 <;> [ (exfalso; apply hm; omega); exact mul_zero _; exact zero_mul _;
      exact zero_mul _ ]

private lemma top_homogeneousComponent_mem_of_colon {V R : Type*} [CommRing R]
    {I P : Ideal (MvPolynomial V R)} (hI : I.IsHomogeneous (homogeneousSubmodule V R))
    (hP_prime : P.IsPrime) {g : MvPolynomial V R} (hg : I.colon {g} = P)
    {h : MvPolynomial V R} (hhP : h ∈ P) : homogeneousComponent h.totalDegree h ∈ P := by
  let b := h.totalDegree; let d := g.totalDegree; let hb := homogeneousComponent b h
  have hkey : ∀ k ≤ d, hb ^ (k + 1) * homogeneousComponent (d - k) g ∈ I := by
    intro k hk; induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hhg : h * g ∈ I := by
        rw [← hg, Submodule.mem_colon_singleton, smul_eq_mul] at hhP; exact hhP
      have hcomp := homogeneousComponent_mem_of_mem hI hhg (b + d - k)
      rw [homogeneousComponent_mul_eq_sum] at hcomp
      have hmul_mem := I.mul_mem_left (hb ^ k) hcomp; rw [Finset.mul_sum] at hmul_mem
      have hmem_range : b ∈ Finset.range (b + d - k + 1) := by
        rw [Finset.mem_range]; dsimp only [b, d] at hk ⊢; omega
      have hsum_split := Finset.add_sum_erase (Finset.range (b + d - k + 1))
        (fun a ↦ hb ^ k * (homogeneousComponent a h * homogeneousComponent (b + d - k - a) g))
        hmem_range ▸ hmul_mem
      have hrest_mem : ∑ a ∈ (Finset.range (b + d - k + 1)).erase b,
          hb ^ k * (homogeneousComponent a h * homogeneousComponent (b + d - k - a) g) ∈ I := by
        refine I.sum_mem fun a ha ↦ ?_
        obtain ⟨hne, har⟩ := Finset.mem_erase.mp ha; rw [Finset.mem_range] at har
        by_cases hab : b < a
        · rw [homogeneousComponent_eq_zero a h hab, zero_mul, mul_zero]; exact I.zero_mem
        · have halt : a < b := lt_of_le_of_ne (not_lt.mp hab) hne
          by_cases hm : b + d - k - a ≤ d
          · have hk_pos : 0 < k := by
              by_contra! hk0; rw [Nat.le_zero.mp hk0] at hm; dsimp only [b, d] at hm halt; omega
            have hba_le : b - a ≤ k := by dsimp only [b, d] at hm; omega
            have him := ih (k - (b - a)) (by dsimp only [b]; omega) (by omega)
            rw [show d - (k - (b - a)) = b + d - k - a by dsimp only [b, d]; omega] at him
            rw [show hb ^ k * (homogeneousComponent a h * homogeneousComponent (b + d - k - a) g) =
              (hb ^ (k - (k - (b - a) + 1)) * homogeneousComponent a h) *
                (hb ^ (k - (b - a) + 1) * homogeneousComponent (b + d - k - a) g) by
              have hpe : hb ^ k = hb ^ (k - (k - (b - a) + 1)) * hb ^ (k - (b - a) + 1) := by
                rw [← pow_add, Nat.sub_add_cancel (by omega)]
              rw [hpe]; ring]
            exact I.mul_mem_left _ him
          · rw [homogeneousComponent_eq_zero _ g (not_le.mp hm), mul_zero, mul_zero]
            exact I.zero_mem
      have hterm := I.sub_mem hsum_split hrest_mem
      rw [add_sub_cancel_right, show b + d - k - b = d - k by dsimp only [b, d]; omega] at hterm
      rwa [show hb ^ (k + 1) * homogeneousComponent (d - k) g =
        hb ^ k * (hb * homogeneousComponent (d - k) g) by rw [pow_succ]; ring]
  refine hP_prime.mem_of_pow_mem (d + 1) ?_
  rw [← hg, Submodule.mem_colon_singleton, smul_eq_mul, ← sum_homogeneousComponent g,
    Finset.mul_sum]
  refine I.sum_mem fun j _ ↦ ?_
  by_cases hj : j ≤ d
  · have hk := hkey (d - j) (Nat.sub_le d j); rw [Nat.sub_sub_self hj] at hk
    rw [show hb ^ (d + 1) = hb ^ (d - (d - j)) * hb ^ (d - j + 1) by
      rw [← pow_add, show d - (d - j) + (d - j + 1) = d + 1 by omega], mul_assoc]
    exact I.mul_mem_left _ hk
  · rw [homogeneousComponent_eq_zero j g (not_le.mp hj), mul_zero]; exact I.zero_mem

private lemma forall_homogeneousComponent_mem_of_colon {V R : Type*} [CommRing R]
    {I P : Ideal (MvPolynomial V R)} (hI : I.IsHomogeneous (homogeneousSubmodule V R))
    (hP_prime : P.IsPrime) {g : MvPolynomial V R} (hg : I.colon {g} = P) :
    ∀ n : ℕ, ∀ h : MvPolynomial V R, h.totalDegree ≤ n → h ∈ P →
      ∀ k : ℕ, homogeneousComponent k h ∈ P := by
  intro n; induction n with
  | zero =>
    intro h hn hhP k
    have htop := top_homogeneousComponent_mem_of_colon hI hP_prime hg hhP
    rw [Nat.le_zero.mp hn] at htop
    by_cases hk : k = 0 <;> [ (subst hk; exact htop);
      (rw [homogeneousComponent_eq_zero k h (by omega)]; exact P.zero_mem) ]
  | succ n ih =>
    intro h hn hhP k; by_cases htop_le : h.totalDegree ≤ n
    · exact ih h htop_le hhP k
    · have hdeg : h.totalDegree = n + 1 := by omega
      have htop : homogeneousComponent (n + 1) h ∈ P := by
        simpa only [hdeg] using top_homogeneousComponent_mem_of_colon hI hP_prime hg hhP
      by_cases hk : k = n + 1
      · subst hk; exact htop
      · by_cases hk_gt : n + 1 < k
        · rw [homogeneousComponent_eq_zero k h (by omega)]; exact P.zero_mem
        · let h' := h - homogeneousComponent (n + 1) h
          have hh'_deg : h'.totalDegree ≤ n := Finset.sup_le fun m hm ↦ by
            have hnz : h'.coeff m ≠ 0 := mem_support_iff.mp hm
            have hm_le : m.degree ≤ n + 1 := by
              by_cases hc1 : h.coeff m = 0
              · have hc2 : (homogeneousComponent (n + 1) h).coeff m ≠ 0 := fun h0 ↦
                  hnz (by simp [h', hc1, h0])
                rw [coeff_homogeneousComponent] at hc2
                split_ifs at hc2 with hmd <;> [exact hmd.le; exact absurd rfl hc2]
              · exact hdeg ▸ le_totalDegree (mem_support_iff.mpr hc1)
            have hm_ne : m.degree ≠ n + 1 := fun heq ↦ hnz <| by
              simp [h', coeff_homogeneousComponent, heq]
            change m.degree ≤ n; omega
          have hcomp_eq : homogeneousComponent k h' = homogeneousComponent k h := by
            rw [map_sub, homogeneousComponent_of_mem
              (homogeneousComponent_isHomogeneous (n + 1) h), ite_eq_right hk, sub_zero]
          rw [← hcomp_eq]; exact ih h' hh'_deg (P.sub_mem hhP htop) k

/-- Over `[CommRing R] [IsNoetherianRing R] [Finite V]`, every associated prime of a homogeneous
ideal `I` is homogeneous. -/
theorem isHomogeneous_of_mem_associatedPrimes_of_isNoetherianRing {V R : Type*} [CommRing R]
    [IsNoetherianRing R] [Finite V] {I P : Ideal (MvPolynomial V R)}
    (hI : I.IsHomogeneous (homogeneousSubmodule V R)) (hP : P ∈ I.associatedPrimes) :
    P.IsHomogeneous (homogeneousSubmodule V R) := by
  have hnoeth : IsNoetherianRing (MvPolynomial V R) := MvPolynomial.isNoetherianRing
  obtain ⟨hP_prime, g, hg⟩ := (Submodule.isAssociatedPrime_iff (N := I) (I := P)).mp hP
  intro k h hhP; change (decomposition.decompose' h k : MvPolynomial V R) ∈ P
  rw [decomposition.decompose'_apply]
  exact forall_homogeneousComponent_mem_of_colon hI hP_prime hg.symm h.totalDegree h le_rfl hhP k

/-- Over `[Field k] [Finite V]`, every associated prime of a homogeneous ideal `I` is
homogeneous. -/
theorem isHomogeneous_of_mem_associatedPrimes {V k : Type*} [Field k] [Finite V]
    {I P : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (homogeneousSubmodule V k))
    (hP : P ∈ I.associatedPrimes) : P.IsHomogeneous (homogeneousSubmodule V k) :=
  isHomogeneous_of_mem_associatedPrimes_of_isNoetherianRing hI hP

/-- Over `[CommRing R] [IsNoetherianRing R] [Finite V]`, if `I` is homogeneous and
`P ∈ I.associatedPrimes`, then `P = I.colon {f}` for some homogeneous polynomial `f`. -/
theorem exists_isHomogeneous_colon_eq_of_mem_associatedPrimes_of_isNoetherianRing {V R : Type*}
    [CommRing R] [IsNoetherianRing R] [Finite V] {I P : Ideal (MvPolynomial V R)}
    (hI : I.IsHomogeneous (homogeneousSubmodule V R)) (hP : P ∈ I.associatedPrimes) :
    ∃ d : ℕ, ∃ f : MvPolynomial V R,
      f.IsHomogeneous d ∧ I.colon ({f} : Set (MvPolynomial V R)) = P := by
  have hP_hom := isHomogeneous_of_mem_associatedPrimes_of_isNoetherianRing hI hP
  have hnoeth : IsNoetherianRing (MvPolynomial V R) := MvPolynomial.isNoetherianRing
  obtain ⟨hP_prime, g, hg⟩ := (Submodule.isAssociatedPrime_iff (N := I) (I := P)).mp hP
  have hcol_inf : (Finset.range (g.totalDegree + 1)).inf
      (fun i ↦ I.colon ({homogeneousComponent i g} : Set (MvPolynomial V R))) = P := by
    refine le_antisymm (fun r hr ↦ ?_) (Finset.le_inf fun i _ r hr ↦ ?_)
    · rw [hg, Submodule.mem_colon_singleton, smul_eq_mul, ← sum_homogeneousComponent g,
        Finset.mul_sum]
      exact I.sum_mem fun i hi ↦ by
        simpa [Submodule.mem_colon_singleton, smul_eq_mul] using Submodule.mem_finsetInf.mp hr i hi
    · rw [Submodule.mem_colon_singleton, smul_eq_mul, ← sum_homogeneousComponent r, Finset.sum_mul]
      refine I.sum_mem fun e _ ↦ ?_
      have hreg : homogeneousComponent e r * g ∈ I := by
        have hreP := homogeneousComponent_mem_of_mem hP_hom hr e
        rw [hg, Submodule.mem_colon_singleton, smul_eq_mul] at hreP; exact hreP
      have hcomp := homogeneousComponent_mem_of_mem hI hreg (e + i)
      rw [homogeneousComponent_mul_eq_sum] at hcomp
      rwa [show ∑ a ∈ Finset.range (e + i + 1),
          homogeneousComponent a (homogeneousComponent e r) * homogeneousComponent (e + i - a) g =
          homogeneousComponent e r * homogeneousComponent i g by
        rw [Finset.sum_eq_single e (fun a _ hne ↦ by
            rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous e r),
              ite_eq_right hne, zero_mul])
          (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega)))),
          homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous e r),
          Nat.add_sub_cancel_left]] at hcomp
  obtain ⟨d, hd_mem, hd_le⟩ := (Ideal.IsPrime.inf_le' hP_prime).mp hcol_inf.le
  exact ⟨d, homogeneousComponent d g, homogeneousComponent_isHomogeneous d g,
    le_antisymm hd_le fun r hr ↦ Submodule.mem_finsetInf.mp (hcol_inf.symm ▸ hr) d hd_mem⟩
/-- Over `[Field k] [Finite V]`, if `I` is homogeneous and `P ∈ I.associatedPrimes`, then
`P = I.colon {f}` for some homogeneous polynomial `f`. -/
theorem exists_isHomogeneous_colon_eq_of_mem_associatedPrimes {V k : Type*} [Field k] [Finite V]
    {I P : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (homogeneousSubmodule V k))
    (hP : P ∈ I.associatedPrimes) : ∃ d : ℕ, ∃ f : MvPolynomial V k,
      f.IsHomogeneous d ∧ I.colon ({f} : Set (MvPolynomial V k)) = P :=
  exists_isHomogeneous_colon_eq_of_mem_associatedPrimes_of_isNoetherianRing hI hP
/-- Over `[Field k] [Finite V]`, `vNumberSet I P` is nonempty for `P ∈ I.associatedPrimes`. -/
theorem vNumberSet_nonempty_of_mem_associatedPrimes {V k : Type*} [Field k] [Finite V]
    {I P : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (homogeneousSubmodule V k))
    (hP : P ∈ I.associatedPrimes) : (vNumberSet I P).Nonempty :=
  let ⟨d, f, hf, hc⟩ := exists_isHomogeneous_colon_eq_of_mem_associatedPrimes hI hP; ⟨d, f, hf, hc⟩
/-- Over `[Field k] [Finite V]`, `vNumber I ≤ localVNumber I P` for `P ∈ I.associatedPrimes`. -/
theorem vNumber_le_localVNumber {V k : Type*} [Field k] [Finite V] {I P : Ideal (MvPolynomial V k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule V k)) (hP : P ∈ I.associatedPrimes) :
    vNumber I ≤ localVNumber I P :=
  vNumber_le_localVNumber_of_nonempty hP (vNumberSet_nonempty_of_mem_associatedPrimes hI hP)
/-- Over `[Field k] [Finite V]`, `vNumber I = sInf (localVNumber I '' I.associatedPrimes)` for any
homogeneous ideal `I`. -/
theorem vNumber_eq_sInf_localVNumber {V k : Type*} [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (homogeneousSubmodule V k)) :
    vNumber I = sInf (localVNumber I '' I.associatedPrimes) :=
  vNumber_eq_sInf_localVNumber_of_forall_nonempty
    fun _ hP ↦ vNumberSet_nonempty_of_mem_associatedPrimes hI hP
end HomogeneousAssocPrimes
/-! ### 3. Monomial reduction and initial-degree lower bound -/
section MonomialReduction
variable {V k : Type*} [Field k]
private noncomputable def dropIdealMonomials (I : Ideal (MvPolynomial V k))
    (f : MvPolynomial V k) : MvPolynomial V k := by
  classical exact ∑ m ∈ f.support with monomial m (1 : k) ∉ I, monomial m (f.coeff m)
private lemma sub_dropIdealMonomials_mem (I : Ideal (MvPolynomial V k)) (f : MvPolynomial V k) :
    f - dropIdealMonomials I f ∈ I := by
  classical
  have hf_split : f - dropIdealMonomials I f =
      ∑ m ∈ f.support with monomial m (1 : k) ∈ I, monomial m (f.coeff m) := by
    conv_lhs => arg 1; rw [f.as_sum]
    rw [dropIdealMonomials, ← Finset.sum_filter_add_sum_filter_not f.support
      (fun m ↦ monomial m (1 : k) ∈ I) (fun m ↦ monomial m (f.coeff m)), add_sub_cancel_right]
  rw [hf_split]; refine I.sum_mem fun m hm ↦ ?_
  rw [← mul_one (f.coeff m), ← C_mul_monomial]; exact I.mul_mem_left _ (Finset.mem_filter.mp hm).2

private lemma mem_support_dropIdealMonomials_iff (I : Ideal (MvPolynomial V k))
    (f : MvPolynomial V k) (m : V →₀ ℕ) :
    m ∈ (dropIdealMonomials I f).support ↔ m ∈ f.support ∧ monomial m (1 : k) ∉ I := by
  classical
  rw [mem_support_iff, dropIdealMonomials, coeff_sum]
  rw [show ∑ x ∈ f.support with monomial x (1 : k) ∉ I, (monomial x (f.coeff x)).coeff m =
      if m ∈ f.support ∧ monomial m (1 : k) ∉ I then f.coeff m else 0 by
    split_ifs with hm
    · rw [Finset.sum_eq_single m (fun x _ hxm ↦ by rw [coeff_monomial, ite_eq_right hxm.symm])
        (fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr hm))), coeff_monomial, ite_eq_left rfl]
    · exact Finset.sum_eq_zero fun x hx ↦ by
        rw [coeff_monomial]
        exact ite_eq_right fun heq : m = x ↦ hm (heq.symm ▸ Finset.mem_filter.mp hx)]
  split_ifs with hm
  · simp [hm, mem_support_iff.mp hm.1]
  · simp only [ne_eq, not_true_eq_false, false_iff]
    exact fun h ↦ hm ⟨mem_support_iff.mpr (by contrapose! h; simp [h]), h.2⟩

private lemma colon_dropIdealMonomials_eq (I : Ideal (MvPolynomial V k)) (f : MvPolynomial V k) :
    I.colon ({dropIdealMonomials I f} : Set (MvPolynomial V k)) =
      I.colon ({f} : Set (MvPolynomial V k)) := by
  ext r; simp only [Submodule.mem_colon_singleton, smul_eq_mul]
  have hdiff := I.mul_mem_left r (sub_dropIdealMonomials_mem I f); rw [mul_sub] at hdiff
  exact ⟨fun h ↦ by simpa using I.add_mem hdiff h, fun h ↦ by simpa using I.sub_mem h hdiff⟩

/-- **Monomial colon reduction.** If `I` is a monomial ideal, `P = coordVarIdeal k T`, `f` is
homogeneous of degree `d`, and `I.colon {f} = P`, then some `m ∈ f.support` satisfies
`I.colon {monomial m 1} = P` and `m.sum (fun _ e ↦ e) = d`. -/
theorem exists_monomial_colon_eq_of_isHomogeneous_colon_eq_coordVarIdeal
    {I P : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) {T : Set V}
    (hPT : P = coordVarIdeal k T) {f : MvPolynomial V k} {d : ℕ}
    (hf : f.IsHomogeneous d) (hcol : I.colon ({f} : Set (MvPolynomial V k)) = P) :
    ∃ m ∈ f.support,
      I.colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) = P ∧ m.sum (fun _ e ↦ e) = d := by
  classical
  let f' := dropIdealMonomials I f
  have hcol' : I.colon ({f'} : Set (MvPolynomial V k)) = P :=
    (colon_dropIdealMonomials_eq I f).trans hcol
  have hle_single (m : V →₀ ℕ) (hm : m ∈ f'.support) :
      P ≤ I.colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) := by
    rw [hPT, coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨v, hvT, rfl⟩
    have hvP : X v ∈ I.colon ({f'} : Set (MvPolynomial V k)) :=
      hcol'.symm ▸ hPT ▸ (coordVarIdeal_def k T ▸ Ideal.subset_span ⟨v, hvT, rfl⟩)
    rw [Submodule.mem_colon_singleton, smul_eq_mul, X] at hvP
    have hmonI := hI.mem_iff.mp hvP (Finsupp.single v 1 + m) (by
      rw [mem_support_iff, coeff_monomial_mul, one_mul]; exact mem_support_iff.mp hm)
    rwa [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
      one_mul]
  have hinf_le : f'.support.inf
      (fun m ↦ I.colon ({monomial m (1 : k)} : Set (MvPolynomial V k))) ≤ P := by
    intro r hr; rw [← hcol', Submodule.mem_colon_singleton, smul_eq_mul, f'.as_sum, Finset.mul_sum]
    refine I.sum_mem fun m hm ↦ ?_
    have hrm := Submodule.mem_finsetInf.mp hr m hm
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hrm
    rw [← mul_one (f'.coeff m), ← C_mul_monomial, ← mul_assoc, mul_comm r (C (f'.coeff m)),
      mul_assoc]
    exact I.mul_mem_left _ hrm
  obtain ⟨m, hm_supp, hm_le⟩ := (Ideal.IsPrime.inf_le' (hPT ▸ isPrime_coordVarIdeal k T)).mp hinf_le
  have hm_f : m ∈ f.support := ((mem_support_dropIdealMonomials_iff I f m).mp hm_supp).1
  exact ⟨m, hm_f, le_antisymm hm_le (hle_single m hm_supp),
    by simpa [Finsupp.weight_apply, Finsupp.sum] using hf (mem_support_iff.mp hm_f)⟩

/-- Dot-notation wrapper for
`MvPolynomial.exists_monomial_colon_eq_of_isHomogeneous_colon_eq_coordVarIdeal`. -/
theorem IsMonomialIdeal.exists_monomial_colon_eq_of_isHomogeneous_colon_eq_coordVarIdeal
    {I P : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) {T : Set V}
    (hPT : P = coordVarIdeal k T) {f : MvPolynomial V k} {d : ℕ}
    (hf : f.IsHomogeneous d) (hcol : I.colon ({f} : Set (MvPolynomial V k)) = P) :
    ∃ m ∈ f.support,
      I.colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) = P ∧ m.sum (fun _ e ↦ e) = d :=
  MvPolynomial.exists_monomial_colon_eq_of_isHomogeneous_colon_eq_coordVarIdeal hI hPT hf hcol

/-- For a monomial ideal `I` and `P = coordVarIdeal k T`, `vNumberSet I P` equals the set of
exponent sums of monomial colon witnesses for `P`. -/
theorem vNumberSet_eq_monomial_of_eq_coordVarIdeal {I P : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) {T : Set V} (hPT : P = coordVarIdeal k T) :
    vNumberSet I P = {d : ℕ | ∃ m : V →₀ ℕ, m.sum (fun _ e ↦ e) = d ∧
        I.colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) = P} := by
  ext d; constructor
  · rintro ⟨f, hf, hcol⟩
    obtain ⟨m, _, hm_col, hm_deg⟩ :=
      exists_monomial_colon_eq_of_isHomogeneous_colon_eq_coordVarIdeal hI hPT hf hcol
    exact ⟨m, hm_deg, hm_col⟩
  · rintro ⟨m, rfl, hc⟩; exact ⟨_, isHomogeneous_monomial_one m, hc⟩

/-- Monomial characterization of `localVNumber I (coordVarIdeal k T)` for a monomial ideal `I`. -/
theorem localVNumber_coordVarIdeal_eq_sInf_monomial {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (T : Set V) : localVNumber I (coordVarIdeal k T) =
      sInf {d : ℕ | ∃ m : V →₀ ℕ, m.sum (fun _ e ↦ e) = d ∧
        I.colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) = coordVarIdeal k T} := by
  rw [localVNumber_def, vNumberSet_eq_monomial_of_eq_coordVarIdeal hI rfl]

section FiniteVars
variable [Finite V]

/-- Monomial presentation of `vNumberSet I P` for `P ∈ I.associatedPrimes` over `[Field k]`. -/
theorem vNumberSet_eq_monomial_of_mem_associatedPrimes {I P : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (hP : P ∈ I.associatedPrimes) :
    vNumberSet I P = {d : ℕ | ∃ m : V →₀ ℕ, m.sum (fun _ e ↦ e) = d ∧
        I.colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) = P} :=
  vNumberSet_eq_monomial_of_eq_coordVarIdeal hI
    (hI.eq_coordVarIdeal_of_isAssociatedPrime (Ideal.ideal_associatedPrimes_eq_quotient I ▸ hP))

/-- Over `[Field k] [Finite V]`, `localVNumber I P` is attained by a monic monomial. -/
theorem exists_monomial_colon_eq_of_mem_associatedPrimes {I P : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (hP : P ∈ I.associatedPrimes) :
    ∃ m : V →₀ ℕ, m.sum (fun _ e ↦ e) = localVNumber I P ∧
      I.colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) = P := by
  have hmem := Nat.sInf_mem (vNumberSet_nonempty_of_mem_associatedPrimes hI.isHomogeneous hP)
  rwa [← localVNumber_def, vNumberSet_eq_monomial_of_mem_associatedPrimes hI hP,
    Set.mem_ofPred_eq] at hmem

/-- Monomial characterization of `localVNumber I P` for a monomial ideal `I`. -/
theorem localVNumber_eq_sInf_monomial {I P : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (hP : P ∈ I.associatedPrimes) :
    localVNumber I P = sInf {d : ℕ | ∃ m : V →₀ ℕ, m.sum (fun _ e ↦ e) = d ∧
        I.colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) = P} := by
  rw [localVNumber_def, vNumberSet_eq_monomial_of_mem_associatedPrimes hI hP]
/-- Monomial characterization of `vNumber I` for a monomial ideal `I` over `[Field k] [Finite V]`.
-/
theorem vNumber_eq_sInf_monomial {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) :
    vNumber I = sInf {d : ℕ | ∃ P ∈ I.associatedPrimes, ∃ m : V →₀ ℕ, m.sum (fun _ e ↦ e) = d ∧
        I.colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) = P} := by
  rw [vNumber_def]; congr 1; ext d; refine exists_congr fun P ↦ and_congr_right fun hP ↦ ?_
  have hP' := hI.eq_coordVarIdeal_of_isAssociatedPrime
    (Ideal.ideal_associatedPrimes_eq_quotient I ▸ hP)
  simpa [mem_vNumberSet_iff] using
    congrArg (d ∈ ·) (vNumberSet_eq_monomial_of_eq_coordVarIdeal hI hP')
/-- Alternative `coordVarIdeal` form of `vNumber_eq_sInf_monomial`. -/
theorem vNumber_eq_sInf_monomial_coordVarIdeal {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) :
    vNumber I = sInf {d : ℕ | ∃ T : Set V, ∃ m : V →₀ ℕ, m.sum (fun _ e ↦ e) = d ∧
        I.colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) = coordVarIdeal k T} := by
  rw [vNumber_eq_sInf_monomial hI]; congr 1; ext d; refine ⟨?_, ?_⟩
  · rintro ⟨P, hP, m, hdeg, hcol⟩
    exact ⟨coordVarSet P, m, hdeg, hcol.trans (hI.eq_coordVarIdeal_of_isAssociatedPrime
      (Ideal.ideal_associatedPrimes_eq_quotient I ▸ hP))⟩
  · rintro ⟨T, m, hdeg, hcol⟩
    exact ⟨coordVarIdeal k T, (hI.mem_associatedPrimes_iff_exists_monomial_colon T).mpr ⟨m, hcol⟩,
      m, hdeg, hcol⟩
/-- **Initial-degree lower bound for local `v`-numbers**: `alphaDeg I - 1 ≤ localVNumber I P`. -/
theorem IsMonomialIdeal.alphaDeg_sub_one_le_localVNumber {I P : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (hP : P ∈ I.associatedPrimes) :
    alphaDeg I - 1 ≤ localVNumber I P := by
  by_cases hbot : I = ⊥
  · subst hbot; simp
  · obtain ⟨m, hm_deg, hm_col⟩ :=
      MvPolynomial.exists_monomial_colon_eq_of_mem_associatedPrimes hI hP
    have hP_ne : P ≠ ⊥ := fun hPbot ↦
      hbot (le_bot_iff.mp <| by rw [← hPbot, ← hm_col]; exact Ideal.le_colon_singleton)
    have hP_eq := hI.eq_coordVarIdeal_of_isAssociatedPrime
      (Ideal.ideal_associatedPrimes_eq_quotient I ▸ hP)
    have hT_ne : ({v : V | X v ∈ P} : Set V).Nonempty := by
      by_contra hE; rw [Set.not_nonempty_iff_eq_empty.mp hE, coordVarIdeal_empty] at hP_eq
      exact hP_ne hP_eq
    obtain ⟨v, hv⟩ := hT_ne
    have hXv : monomial (Finsupp.single v 1 + m) (1 : k) ∈ I := by
      have hvP : X v ∈ I.colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) := hm_col ▸ hv
      rwa [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul] at hvP
    have hα_le : alphaDeg I ≤ 1 + localVNumber I P := by
      rw [alphaDeg_eq_sInf_monomial hI]; refine Nat.sInf_le ⟨Finsupp.single v 1 + m, hXv, ?_⟩
      rw [← coordVarDeg_univ, coordVarDeg_add, coordVarDeg_single_of_mem (Set.mem_univ _),
        coordVarDeg_univ, hm_deg]
    omega
/-- **Initial-degree lower bound for `vNumber`** when `I.associatedPrimes` is nonempty. -/
theorem IsMonomialIdeal.alphaDeg_sub_one_le_vNumber_of_nonempty {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (hne : I.associatedPrimes.Nonempty) : alphaDeg I - 1 ≤ vNumber I := by
  have hS : ({d : ℕ | ∃ P ∈ I.associatedPrimes, ∃ f : MvPolynomial V k,
      f.IsHomogeneous d ∧ I.colon ({f} : Set (MvPolynomial V k)) = P}).Nonempty :=
    let ⟨P, hP⟩ := hne
    (vNumberSet_nonempty_of_mem_associatedPrimes hI.isHomogeneous hP).imp fun d hd ↦ ⟨P, hP, hd⟩
  have hmem := Nat.sInf_mem hS; rw [Set.mem_ofPred_eq] at hmem
  obtain ⟨P, hP, f, hf, hcol⟩ := hmem
  exact (hI.alphaDeg_sub_one_le_localVNumber hP).trans
    (localVNumber_le_of_isHomogeneous_colon_eq hf hcol)
/-- **Initial-degree lower bound for the `v`-number**: `alphaDeg I - 1 ≤ vNumber I`. -/
theorem IsMonomialIdeal.alphaDeg_sub_one_le_vNumber {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) : alphaDeg I - 1 ≤ vNumber I := by
  by_cases htop : I = ⊤
  · subst htop; simp
  · have : Nontrivial (MvPolynomial V k ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr htop
    have : IsNoetherianRing (MvPolynomial V k) := MvPolynomial.isNoetherianRing
    exact hI.alphaDeg_sub_one_le_vNumber_of_nonempty <| by
      rw [Ideal.ideal_associatedPrimes_eq_quotient]
      exact associatedPrimes.nonempty (MvPolynomial V k) (MvPolynomial V k ⧸ I)
end FiniteVars
end MonomialReduction
/-! ### 4. Symbolic powers of squarefree monomial ideals and colon criteria -/
section SymbolicPowers
section SemiringCoordPow
variable {V R : Type*} [CommSemiring R]

/-- `f ∈ coordVarIdeal R T ^ t` iff `t ≤ coordVarDeg T m` for every `m ∈ f.support`. -/
theorem mem_coordVarIdeal_pow_iff {T : Set V} {t : ℕ} {f : MvPolynomial V R} :
    f ∈ coordVarIdeal R T ^ t ↔ ∀ m ∈ f.support, t ≤ coordVarDeg T m := by
  classical
  have hmon_mem : ∀ (t : ℕ) (m : V →₀ ℕ), t ≤ coordVarDeg T m →
      monomial m (1 : R) ∈ coordVarIdeal R T ^ t := by
    intro t; induction t with
    | zero => intro m _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ t ih =>
      intro m hm
      obtain ⟨v, hvT, hmv⟩ := (one_le_coordVarDeg_iff T m).mp
        (Nat.one_le_iff_ne_zero.mpr (by omega))
      have hle : Finsupp.single v 1 ≤ m :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hmv)
      rw [show monomial m (1 : R) = monomial (m - Finsupp.single v 1) 1 * X v by
        rw [X, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle], pow_succ]
      refine Ideal.mul_mem_mul (ih _ ?_) (coordVarIdeal_def R T ▸ Ideal.subset_span ⟨v, hvT, rfl⟩)
      rw [coordVarDeg_tsub T hle, coordVarDeg_single_of_mem hvT]; omega
  refine ⟨?_, fun hf ↦ ?_⟩
  · induction t generalizing f with
    | zero => intro _ _ _; exact Nat.zero_le _
    | succ t ih =>
      intro hf; rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb m hm ↦ ?_) fun a b ha hb m hm ↦ ?_
      · obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul a b hm)
        rw [mem_coordVarIdeal_iff] at hb; obtain ⟨v, hvT, hmv⟩ := hb m₂ hm₂
        have h1 : 1 ≤ coordVarDeg T m₂ := (one_le_coordVarDeg_iff T m₂).mpr ⟨v, hvT, hmv⟩
        have h2 : t ≤ coordVarDeg T m₁ := ih ha m₁ hm₁; rw [coordVarDeg_add]; omega
      · rcases Finset.mem_union.mp (support_add hm) with hm' | hm' <;>
          [exact ha m hm'; exact hb m hm']
  · rw [f.as_sum]; refine Submodule.sum_mem (coordVarIdeal R T ^ t) fun m hm ↦ ?_
    rw [← mul_one (f.coeff m), ← C_mul_monomial]
    exact Ideal.mul_mem_left _ _ (hmon_mem t m (hf m hm))

/-- Over `[Nontrivial R]`, `monomial m 1 ∈ coordVarIdeal R T ^ t ↔ t ≤ coordVarDeg T m`. -/
theorem monomial_mem_coordVarIdeal_pow_iff [Nontrivial R] {T : Set V} {t : ℕ} {m : V →₀ ℕ} :
    monomial m (1 : R) ∈ coordVarIdeal R T ^ t ↔ t ≤ coordVarDeg T m := by
  classical
  rw [mem_coordVarIdeal_pow_iff, support_monomial, ite_eq_right one_ne_zero]; simp
/-- Scoped `IsPrime` instance on `coordVarIdeal R T`. -/
scoped instance instIsPrimeCoordVarIdeal [Nontrivial R] [NoZeroDivisors R] (T : Set V) :
    (coordVarIdeal R T).IsPrime := isPrime_coordVarIdeal R T
end SemiringCoordPow

section DomainCoordPow
variable {V R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, `coordVarIdeal R T ^ t` is `coordVarIdeal R T`-primary
for `1 ≤ t`. -/
theorem isPPrimary_coordVarIdeal_pow (T : Set V) {t : ℕ} (ht : 1 ≤ t) :
    (coordVarIdeal R T ^ t).IsPPrimary (coordVarIdeal R T) := by
  classical
  have hrad : (coordVarIdeal R T ^ t).radical = coordVarIdeal R T :=
    (Ideal.radical_pow _ (by omega)).trans (isPrime_coordVarIdeal R T).radical
  have hne_top : coordVarIdeal R T ^ t ≠ ⊤ := fun htop ↦ by
    have h1 : monomial (0 : V →₀ ℕ) (1 : R) ∈ coordVarIdeal R T ^ t := by
      rw [monomial_zero', map_one]; exact htop ▸ Submodule.mem_top
    rw [monomial_mem_coordVarIdeal_pow_iff, coordVarDeg_zero] at h1; omega
  refine ⟨Ideal.isPrimary_iff.mpr ⟨hne_top, fun {a b} hab ↦ ?_⟩, hrad⟩
  rw [hrad, or_iff_not_imp_left]; intro ha; by_contra hb
  rw [mem_coordVarIdeal_pow_iff] at ha; push Not at ha; obtain ⟨m, hm_supp, hm_lt⟩ := ha
  obtain ⟨m₀, hm₀_mem, hm₀_min⟩ := Finset.exists_min_image
    (a.support.filter fun m ↦ coordVarDeg T m < t) (coordVarDeg T)
    ⟨m, Finset.mem_filter.mpr ⟨hm_supp, hm_lt⟩⟩
  let d₀ := coordVarDeg T m₀; have hd₀_lt : d₀ < t := (Finset.mem_filter.mp hm₀_mem).2
  have hSb_ne : (b.support.filter fun n ↦ coordVarDeg T n = 0).Nonempty := by
    by_contra hE; apply hb; rw [mem_coordVarIdeal_iff]; intro n hn; by_contra hnot; push Not at hnot
    exact Finset.notMem_empty n ((Finset.not_nonempty_iff_eq_empty.mp hE) ▸
      Finset.mem_filter.mpr ⟨hn, (coordVarDeg_eq_zero_iff T n).mpr hnot⟩)
  let a₀ := ∑ m ∈ a.support with coordVarDeg T m = d₀, monomial m (a.coeff m)
  let b₀ := ∑ n ∈ b.support with coordVarDeg T n = 0, monomial n (b.coeff n)
  have cf (p : MvPolynomial V R) (k : ℕ) (x : V →₀ ℕ) :
      (∑ m ∈ p.support with coordVarDeg T m = k, monomial m (p.coeff m)).coeff x =
        if coordVarDeg T x = k then p.coeff x else 0 := by
    rw [coeff_sum]; split_ifs with hkx
    · by_cases hx : x ∈ p.support
      · rw [Finset.sum_eq_single x (fun y _ hyx ↦ by rw [coeff_monomial, ite_eq_right hyx.symm])
          (fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨hx, hkx⟩))),
          coeff_monomial, ite_eq_left rfl]
      · rw [notMem_support_iff.mp hx]; exact Finset.sum_eq_zero fun y hy ↦ by
          rw [coeff_monomial]
          exact ite_eq_right fun heq : x = y ↦ hx (heq.symm ▸ (Finset.mem_filter.mp hy).1)
    · exact Finset.sum_eq_zero fun y hy ↦ by
        rw [coeff_monomial]
        exact ite_eq_right fun heq : x = y ↦ hkx (heq.symm ▸ (Finset.mem_filter.mp hy).2)
  have ha₀_ne : a₀ ≠ 0 := fun hz ↦ mem_support_iff.mp (Finset.mem_filter.mp hm₀_mem).1 <| by
    have hc := congrArg (fun p : MvPolynomial V R ↦ p.coeff m₀) hz
    rwa [cf a d₀ m₀, ite_eq_left rfl] at hc
  have hb₀_ne : b₀ ≠ 0 := fun hz ↦ by
    obtain ⟨n₀, hn₀⟩ := hSb_ne; have hc := congrArg (fun p : MvPolynomial V R ↦ p.coeff n₀) hz
    rw [cf b 0 n₀, ite_eq_left (Finset.mem_filter.mp hn₀).2] at hc
    exact mem_support_iff.mp (Finset.mem_filter.mp hn₀).1 (by simpa using hc)
  obtain ⟨c, hc_supp⟩ := support_nonempty.mpr (mul_ne_zero ha₀_ne hb₀_ne)
  have hc_deg : coordVarDeg T c = d₀ := by
    obtain ⟨m₁, hm₁, n₁, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul a₀ b₀ hc_supp)
    have h1 : coordVarDeg T m₁ = d₀ := by_contra fun hne ↦
      mem_support_iff.mp hm₁ (by rw [cf a d₀ m₁, ite_eq_right hne])
    have h2 : coordVarDeg T n₁ = 0 := by_contra fun hne ↦
      mem_support_iff.mp hm₂ (by rw [cf b 0 n₁, ite_eq_right hne])
    rw [coordVarDeg_add, h1, h2, add_zero]
  have hcoeff_eq : (a * b).coeff c = (a₀ * b₀).coeff c := by
    rw [coeff_mul, coeff_mul]; refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hpq_eq : pq.1 + pq.2 = c := Finset.mem_antidiagonal.mp hpq
    change a.coeff pq.1 * b.coeff pq.2 = a₀.coeff pq.1 * b₀.coeff pq.2
    rw [cf a d₀ pq.1, cf b 0 pq.2]
    by_cases hp0 : a.coeff pq.1 = 0
    · rw [hp0, zero_mul]; split_ifs <;> simp
    by_cases hq0 : b.coeff pq.2 = 0
    · rw [hq0, mul_zero]; split_ifs <;> simp
    have hsum_deg : coordVarDeg T pq.1 + coordVarDeg T pq.2 = d₀ := by
      rw [← coordVarDeg_add, hpq_eq, hc_deg]
    have hp_min := hm₀_min pq.1 (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hp0, by omega⟩)
    rw [ite_eq_left (le_antisymm (by omega) hp_min : coordVarDeg T pq.1 = d₀),
      ite_eq_left (by omega : coordVarDeg T pq.2 = 0)]
  have hc_ge := mem_coordVarIdeal_pow_iff.mp hab c
    (mem_support_iff.mpr (hcoeff_eq ▸ mem_support_iff.mp hc_supp)); omega

/-- Over an integral domain `R`, `coordVarIdeal R T ^ t` is primary for `1 ≤ t`. -/
theorem isPrimary_coordVarIdeal_pow (T : Set V) {t : ℕ} (ht : 1 ≤ t) :
    (coordVarIdeal R T ^ t).IsPrimary := (isPPrimary_coordVarIdeal_pow T ht).isPrimary
/-- Over an integral domain `R`, `(coordVarIdeal R T).symbolicPow t = coordVarIdeal R T ^ t`. -/
@[simp, grind =] theorem coordVarIdeal_symbolicPow_eq_pow (T : Set V) [(coordVarIdeal R T).IsPrime]
    (t : ℕ) : (coordVarIdeal R T).symbolicPow t = coordVarIdeal R T ^ t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [Ideal.symbolicPow_zero, pow_zero, Ideal.one_eq_top]
  · exact Ideal.symbolicPow_eq_pow_of_isPrimary
      (isPrimary_coordVarIdeal_pow T (Nat.one_le_iff_ne_zero.mpr ht))
end DomainCoordPow

section SquarefreeSymbolic
variable {V k : Type*} [Field k] [Finite V]

private lemma symbolicPow_eq_pow_of_mem_associatedPrimes {I P : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (hP : P ∈ I.associatedPrimes) [P.IsPrime] (t : ℕ) :
    P.symbolicPow t = P ^ t := by
  have hP_eq : P = coordVarIdeal k (coordVarSet P) :=
    hI.eq_coordVarIdeal_of_isAssociatedPrime (Ideal.ideal_associatedPrimes_eq_quotient I ▸ hP)
  have : (coordVarIdeal k (coordVarSet P)).IsPrime := hP_eq ▸ ‹P.IsPrime›
  have h := coordVarIdeal_symbolicPow_eq_pow (R := k) (coordVarSet P) t; convert h using 2

/-- Every minimal symbolic power `I.minimalSymbolicPow t` of a monomial ideal `I` over
`[Field k] [Finite V]` is a monomial ideal. -/
theorem IsMonomialIdeal.isMonomialIdeal_minimalSymbolicPow {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (t : ℕ) : IsMonomialIdeal (I.minimalSymbolicPow t) := by
  rw [Ideal.minimalSymbolicPow_def]; refine isMonomialIdeal_iInf fun p ↦ ?_
  have hp_ass : p.val ∈ I.associatedPrimes := by
    rw [Ideal.ideal_associatedPrimes_eq_quotient]
    have : IsNoetherianRing (MvPolynomial V k) := MvPolynomial.isNoetherianRing
    have h := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
      (MvPolynomial V k) (MvPolynomial V k ⧸ I)
    rw [Ideal.annihilator_quotient] at h; exact h p.property
  have hP_eq : p.val = coordVarIdeal k (coordVarSet p.val) :=
    hI.eq_coordVarIdeal_of_isAssociatedPrime (Ideal.ideal_associatedPrimes_eq_quotient I ▸ hp_ass)
  rw [symbolicPow_eq_pow_of_mem_associatedPrimes hI hp_ass t, hP_eq]
  exact (isMonomialIdeal_coordVarIdeal k _).pow t

/-- Over `[Field k] [Finite V]`, `J.minimalSymbolicPow t` of a squarefree monomial ideal `J`
is a monomial ideal. -/
theorem IsSquarefreeMonomialIdeal.isMonomialIdeal_minimalSymbolicPow {J : Ideal (MvPolynomial V k)}
    (hJ : IsSquarefreeMonomialIdeal J) (t : ℕ) : IsMonomialIdeal (J.minimalSymbolicPow t) :=
  hJ.isMonomialIdeal.isMonomialIdeal_minimalSymbolicPow t
/-- Over `[Field k] [Finite V]`, `J.associatedPrimes = J.minimalPrimes` for squarefree monomial
ideals `J`. -/
theorem IsSquarefreeMonomialIdeal.associatedPrimes_eq_minimalPrimes
    {J : Ideal (MvPolynomial V k)} (hJ : IsSquarefreeMonomialIdeal J) :
    J.associatedPrimes = J.minimalPrimes :=
  let _ : IsNoetherianRing (MvPolynomial V k) := MvPolynomial.isNoetherianRing
  hJ.isRadical.associatedPrimes_eq_minimalPrimes
/-- Over `[Field k] [Finite V]`, `J.minimalSymbolicPow t = ⨅ P ∈ J.associatedPrimes, P ^ t`
for any squarefree monomial ideal `J`. -/
theorem IsSquarefreeMonomialIdeal.minimalSymbolicPow_eq_iInf_associatedPrimes
    {J : Ideal (MvPolynomial V k)} (hJ : IsSquarefreeMonomialIdeal J) (t : ℕ) :
    J.minimalSymbolicPow t = ⨅ P ∈ J.associatedPrimes, P ^ t := by
  ext f; rw [Ideal.mem_minimalSymbolicPow_iff, Ideal.mem_iInf]; simp only [Ideal.mem_iInf]
  refine ⟨fun h P hP ↦ ?_, fun h p ↦ ?_⟩
  · have : P.IsPrime := hP.toIsPrime
    rw [← symbolicPow_eq_pow_of_mem_associatedPrimes hJ.isMonomialIdeal hP t]
    exact h ⟨P, hJ.associatedPrimes_eq_minimalPrimes ▸ hP⟩
  · have hp_ass : p.val ∈ J.associatedPrimes :=
      hJ.associatedPrimes_eq_minimalPrimes.symm ▸ p.property
    rw [symbolicPow_eq_pow_of_mem_associatedPrimes hJ.isMonomialIdeal hp_ass t]; exact h p.val
        hp_ass

/-- Polynomial membership criterion for `J.minimalSymbolicPow t` of a squarefree monomial ideal `J`
over `[Field k] [Finite V]`. -/
theorem IsSquarefreeMonomialIdeal.mem_minimalSymbolicPow_iff_forall_coordVarDeg
    {J : Ideal (MvPolynomial V k)} (hJ : IsSquarefreeMonomialIdeal J) {t : ℕ}
    {f : MvPolynomial V k} : f ∈ J.minimalSymbolicPow t ↔
      ∀ P ∈ J.associatedPrimes, ∀ m ∈ f.support, t ≤ coordVarDeg (coordVarSet P) m := by
  rw [hJ.minimalSymbolicPow_eq_iInf_associatedPrimes t]; simp only [Ideal.mem_iInf]
  refine ⟨fun h P hP ↦ ?_, fun h P hP ↦ ?_⟩ <;>
    (have hP_eq : P = coordVarIdeal k (coordVarSet P) :=
      hJ.isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime
        (Ideal.ideal_associatedPrimes_eq_quotient J ▸ hP))
  · exact mem_coordVarIdeal_pow_iff.mp (hP_eq ▸ h P hP)
  · rw [hP_eq, mem_coordVarIdeal_pow_iff]; exact h P hP

/-- Monomial membership criterion for `J.minimalSymbolicPow t` of a squarefree monomial ideal `J`
over `[Field k] [Finite V]`. -/
theorem IsSquarefreeMonomialIdeal.monomial_mem_minimalSymbolicPow_iff_forall_coordVarDeg
    {J : Ideal (MvPolynomial V k)} (hJ : IsSquarefreeMonomialIdeal J) {t : ℕ} {m : V →₀ ℕ} :
    monomial m (1 : k) ∈ J.minimalSymbolicPow t ↔
      ∀ P ∈ J.associatedPrimes, t ≤ coordVarDeg (coordVarSet P) m := by
  classical
  rw [hJ.mem_minimalSymbolicPow_iff_forall_coordVarDeg, support_monomial, ite_eq_right one_ne_zero]
  simp

/-- **Monomial colon equality for sandwiched ideals.** If `M ≤ J.minimalSymbolicPow t` (`1 ≤ t`),
`P = coordVarIdeal k T ∈ J.associatedPrimes`, `coordVarDeg T m = t - 1`, and
`P ≤ M.colon {monomial m 1}`, then `M.colon {monomial m 1} = P`. -/
theorem IsSquarefreeMonomialIdeal.colon_monomial_eq_of_le_minimalSymbolicPow
    {J M P : Ideal (MvPolynomial V k)} {T : Set V} {t : ℕ} {m : V →₀ ℕ}
    (ht : 1 ≤ t) (hJ : IsSquarefreeMonomialIdeal J) (hM : IsMonomialIdeal M)
    (hMJ : M ≤ J.minimalSymbolicPow t) (hP : P ∈ J.associatedPrimes)
    (hPT : P = coordVarIdeal k T) (hdeg : coordVarDeg T m = t - 1)
    (hsub : P ≤ M.colon ({monomial m (1 : k)} : Set (MvPolynomial V k))) :
    M.colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) = P := by
  refine le_antisymm (fun g hg ↦ ?_) hsub; rw [hPT, mem_coordVarIdeal_iff]; intro n hn
  have hn_col : monomial n (1 : k) ∈ M.colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) :=
    (hM.isMonomialIdeal_colon_singleton_monomial m).mem_iff.mp hg n hn
  rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul] at hn_col
  have hn_sym := hJ.monomial_mem_minimalSymbolicPow_iff_forall_coordVarDeg.mp (hMJ hn_col) P hP
  rw [show coordVarSet P = T by rw [hPT, coordVarSet_coordVarIdeal],
    coordVarDeg_add, hdeg] at hn_sym
  exact (one_le_coordVarDeg_iff T n).mp (by omega)

/-- **Symbolic-power monomial colon criterion** for `J ≠ ⊥` squarefree monomial and `1 ≤ t`. -/
theorem IsSquarefreeMonomialIdeal.colon_minimalSymbolicPow_monomial_eq_iff
    {J P : Ideal (MvPolynomial V k)} {t : ℕ} {m : V →₀ ℕ}
    (ht : 1 ≤ t) (hJ : IsSquarefreeMonomialIdeal J) (hJne : J ≠ ⊥) (hP : P ∈ J.associatedPrimes) :
    (J.minimalSymbolicPow t).colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) = P ↔
      coordVarDeg (coordVarSet P) m = t - 1 ∧
        ∀ Q ∈ J.associatedPrimes, Q ≠ P → t ≤ coordVarDeg (coordVarSet Q) m := by
  have hP_eq : P = coordVarIdeal k (coordVarSet P) :=
    hJ.isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime
      (Ideal.ideal_associatedPrimes_eq_quotient J ▸ hP)
  have hP_min : P ∈ J.minimalPrimes := hJ.associatedPrimes_eq_minimalPrimes ▸ hP
  constructor
  · intro hcol
    have hother : ∀ Q ∈ J.associatedPrimes, Q ≠ P → t ≤ coordVarDeg (coordVarSet Q) m := by
      intro Q hQ hQP
      have hQ_min : Q ∈ J.minimalPrimes := hJ.associatedPrimes_eq_minimalPrimes ▸ hQ
      have hnot_le : ¬ P ≤ Q := fun hPQ ↦ hQP ((hQ_min.2 hP_min.1 hPQ).antisymm hPQ)
      have hQ_eq : Q = coordVarIdeal k (coordVarSet Q) :=
        hJ.isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime
          (Ideal.ideal_associatedPrimes_eq_quotient J ▸ hQ)
      obtain ⟨v, hvP, hvQ⟩ := Set.not_subset.mp fun hsub ↦
        hnot_le (by rw [hP_eq, hQ_eq]; exact coordVarIdeal_mono k hsub)
      have hv_col : monomial (Finsupp.single v 1 + m) (1 : k) ∈ J.minimalSymbolicPow t := by
        have hv' : X v ∈ (J.minimalSymbolicPow t).colon
            ({monomial m (1 : k)} : Set (MvPolynomial V k)) := hcol ▸ hvP
        rwa [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul] at hv'
      have hdeg_Q := hJ.monomial_mem_minimalSymbolicPow_iff_forall_coordVarDeg.mp hv_col Q hQ
      rwa [coordVarDeg_add, coordVarDeg_single_of_notMem hvQ, zero_add] at hdeg_Q
    have hT_ne : (coordVarSet P).Nonempty := by
      by_contra hE; rw [Set.not_nonempty_iff_eq_empty.mp hE, coordVarIdeal_empty] at hP_eq
      exact (fun (hPbot : P = ⊥) ↦ hJne (le_bot_iff.mp (hPbot ▸ hP_min.le))) hP_eq
    obtain ⟨v₀, hv₀P⟩ := hT_ne
    have hv₀_col : monomial (Finsupp.single v₀ 1 + m) (1 : k) ∈ J.minimalSymbolicPow t := by
      have hv' : X v₀ ∈ (J.minimalSymbolicPow t).colon
          ({monomial m (1 : k)} : Set (MvPolynomial V k)) := hcol ▸ hv₀P
      rwa [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul] at hv'
    have hge_sub : t - 1 ≤ coordVarDeg (coordVarSet P) m := by
      have hdeg := hJ.monomial_mem_minimalSymbolicPow_iff_forall_coordVarDeg.mp hv₀_col P hP
      rw [coordVarDeg_add, coordVarDeg_single_of_mem hv₀P] at hdeg; omega
    have hlt : coordVarDeg (coordVarSet P) m < t := by
      by_contra! hge; exact hP.toIsPrime.ne_top (hcol ▸ Ideal.colon_singleton_eq_top_of_mem
        (hJ.monomial_mem_minimalSymbolicPow_iff_forall_coordVarDeg.mpr fun Q hQ ↦
          if hQP : Q = P then hQP ▸ hge else hother Q hQ hQP))
    exact ⟨by omega, hother⟩
  · rintro ⟨hdeg, hother⟩
    refine hJ.colon_monomial_eq_of_le_minimalSymbolicPow ht
      (hJ.isMonomialIdeal_minimalSymbolicPow t) le_rfl hP hP_eq hdeg ?_
    rw [hP_eq, coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨v, hvP, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
      one_mul, hJ.monomial_mem_minimalSymbolicPow_iff_forall_coordVarDeg]
    intro Q hQ; by_cases hQP : Q = P
    · rw [hQP, coordVarDeg_add, coordVarDeg_single_of_mem hvP, hdeg]; omega
    · exact (hother Q hQ hQP).trans (by rw [coordVarDeg_add]; exact Nat.le_add_left _ _)

/-- Explicit `P = coordVarIdeal k T` formulation of
`IsSquarefreeMonomialIdeal.colon_minimalSymbolicPow_monomial_eq_iff`. -/
theorem IsSquarefreeMonomialIdeal.colon_minimalSymbolicPow_monomial_eq_coordVarIdeal_iff
    {J P : Ideal (MvPolynomial V k)} {T : Set V} {t : ℕ} {m : V →₀ ℕ}
    (ht : 1 ≤ t) (hJ : IsSquarefreeMonomialIdeal J) (hJne : J ≠ ⊥)
    (hP : P ∈ J.associatedPrimes) (hPT : P = coordVarIdeal k T) :
    (J.minimalSymbolicPow t).colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) = P ↔
      coordVarDeg T m = t - 1 ∧ ∀ Q ∈ J.associatedPrimes, Q ≠ P →
        ∃ S : Set V, Q = coordVarIdeal k S ∧ t ≤ coordVarDeg S m := by
  rw [hJ.colon_minimalSymbolicPow_monomial_eq_iff ht hJne hP,
    show coordVarSet P = T by rw [hPT, coordVarSet_coordVarIdeal]]
  refine and_congr_right fun _ ↦ forall₂_congr fun Q hQ ↦ imp_congr_right fun _ ↦
    ⟨fun hle ↦ ⟨coordVarSet Q, hJ.isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime
      (Ideal.ideal_associatedPrimes_eq_quotient J ▸ hQ), hle⟩,
     fun ⟨S, hQS, hle⟩ ↦ by rwa [show coordVarSet Q = S by rw [hQS, coordVarSet_coordVarIdeal]]⟩
end SquarefreeSymbolic
end SymbolicPowers

/-! ### 5. Unconditional `Fin 2` witnesses over `ℚ` -/

section Witnesses

private lemma sum_fin_two (m : Fin 2 →₀ ℕ) : m.sum (fun _ e ↦ e) = m 0 + m 1 := by
  rw [← coordVarDeg_univ, coordVarDeg_eq_sum_fintype, Fin.sum_univ_two]; simp
private lemma coordVarDeg_fin_two_zero (m : Fin 2 →₀ ℕ) :
    coordVarDeg ({0} : Set (Fin 2)) m = m 0 := by
  rw [coordVarDeg_eq_sum_fintype, Fin.sum_univ_two]; simp
private lemma coordVarDeg_fin_two_one (m : Fin 2 →₀ ℕ) :
    coordVarDeg ({1} : Set (Fin 2)) m = m 1 := by
  rw [coordVarDeg_eq_sum_fintype, Fin.sum_univ_two]; simp
private lemma isHomogeneous_monomial_fin_two (m : Fin 2 →₀ ℕ) :
    (monomial m (1 : ℚ)).IsHomogeneous (m 0 + m 1) := by
  simpa [sum_fin_two] using isHomogeneous_monomial_one (V := Fin 2) (R := ℚ) m

/-- Squarefree monomial ideal `(X 0 * X 1)` in `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def squarefreePairIdeal : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0 * X 1}
/-- Definitional unfolding of `MvPolynomial.squarefreePairIdeal`. -/
lemma squarefreePairIdeal_def :
    squarefreePairIdeal = Ideal.span ({X (0 : Fin 2) * X 1} : Set (MvPolynomial (Fin 2) ℚ)) := rfl

/-- `squarefreePairIdeal` is a squarefree monomial ideal in `MvPolynomial (Fin 2) ℚ`. -/
theorem isSquarefreeMonomialIdeal_squarefreePairIdeal :
    IsSquarefreeMonomialIdeal squarefreePairIdeal :=
  isSquarefreeMonomialIdeal_iff.mpr ⟨{Finset.univ}, by
    rw [squarefreePairIdeal_def, Set.image_singleton, squarefreeMonomial_def, Fin.prod_univ_two]⟩

private lemma squarefreePairIdeal_eq_inf :
    squarefreePairIdeal = coordVarIdeal ℚ ({0} : Set (Fin 2)) ⊓
      coordVarIdeal ℚ ({1} : Set (Fin 2)) := by
  refine (isSquarefreeMonomialIdeal_squarefreePairIdeal.isMonomialIdeal.ext_iff
    ((isMonomialIdeal_coordVarIdeal ℚ _).inf (isMonomialIdeal_coordVarIdeal ℚ _))).mpr fun m ↦ ?_
  have heq : squarefreePairIdeal = Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
      {Finsupp.single 0 1 + Finsupp.single 1 1}) := by
    rw [squarefreePairIdeal_def, Set.image_singleton, X, X, monomial_mul_monomial, mul_one]
  rw [heq, mem_ideal_span_monomial_image, Submodule.mem_inf, mem_coordVarIdeal_iff,
    mem_coordVarIdeal_iff]
  classical
  simp only [Set.mem_singleton_iff, exists_eq_left, support_monomial, ite_eq_right one_ne_zero,
    Finset.mem_singleton, forall_eq, Finsupp.le_def, add_apply, Finsupp.single_apply]
  refine ⟨fun hm ↦ ⟨fun h ↦ by have := hm 0; simp [h] at this,
      fun h ↦ by have := hm 1; simp [h] at this⟩, fun ⟨hm0, hm1⟩ v ↦ ?_⟩
  fin_cases v <;> simp only [Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.reduceEq, add_zero] <;>
    exact Nat.one_le_iff_ne_zero.mpr ‹_›

/-- `squarefreePairIdeal` is nonzero. -/
theorem squarefreePairIdeal_ne_bot : squarefreePairIdeal ≠ ⊥ := fun hbot ↦ by
  have hmem : X (0 : Fin 2) * X 1 ∈ squarefreePairIdeal := Ideal.subset_span (Set.mem_singleton _)
  rw [hbot, Ideal.mem_bot] at hmem
  have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦
    p.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) hmem
  simp [X, monomial_mul_monomial] at hc

/-- The associated primes of `squarefreePairIdeal = (X 0 * X 1)` are `{(X 0), (X 1)}`. -/
theorem associatedPrimes_squarefreePairIdeal :
    squarefreePairIdeal.associatedPrimes =
      {coordVarIdeal ℚ ({0} : Set (Fin 2)), coordVarIdeal ℚ ({1} : Set (Fin 2))} := by
  rw [isSquarefreeMonomialIdeal_squarefreePairIdeal.associatedPrimes_eq_minimalPrimes]
  let P₀ := coordVarIdeal (R := ℚ) ({0} : Set (Fin 2))
  let P₁ := coordVarIdeal (R := ℚ) ({1} : Set (Fin 2))
  have hnot : ¬ P₀ ≤ P₁ ∧ ¬ P₁ ≤ P₀ := ⟨fun h ↦ by
      have := (coordVarIdeal_le_coordVarIdeal_iff.mp h) (rfl : (0 : Fin 2) ∈ ({0} : Set (Fin 2)))
      simp at this, fun h ↦ by
      have := (coordVarIdeal_le_coordVarIdeal_iff.mp h) (rfl : (1 : Fin 2) ∈ ({1} : Set (Fin 2)))
      simp at this⟩
  have hsub {R : Ideal (MvPolynomial (Fin 2) ℚ)} (i : Fin 2) (hi : X i ∈ R) :
      coordVarIdeal ℚ ({i} : Set (Fin 2)) ≤ R := by rw [coordVarIdeal_def, Ideal.span_le]; simpa
  ext Q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · intro hQ
    rcases hQ.isPrime.mul_mem_iff_mem_or_mem.mp
        (hQ.le (Ideal.subset_span (Set.mem_singleton _))) with h0 | h1
    · exact Or.inl ((hQ.2 ⟨isPrime_coordVarIdeal ℚ _,
        squarefreePairIdeal_eq_inf.trans_le inf_le_left⟩ (hsub 0 h0)).antisymm (hsub 0 h0))
    · exact Or.inr ((hQ.2 ⟨isPrime_coordVarIdeal ℚ _,
        squarefreePairIdeal_eq_inf.trans_le inf_le_right⟩ (hsub 1 h1)).antisymm (hsub 1 h1))
  · rintro (rfl | rfl) <;>
      refine ⟨⟨isPrime_coordVarIdeal ℚ _, squarefreePairIdeal_eq_inf.trans_le (by first
        | exact inf_le_left | exact inf_le_right)⟩, fun R ⟨hR, hJR⟩ hle ↦ ?_⟩ <;>
      rcases hR.mul_mem_iff_mem_or_mem.mp (hJR (Ideal.subset_span (Set.mem_singleton _))) with
        h0 | h1
    · exact hsub 0 h0
    · exact False.elim (hnot.2 ((hsub 1 h1).trans hle))
    · exact False.elim (hnot.1 ((hsub 0 h0).trans hle))
    · exact hsub 1 h1

/-- First `Fin 2` witness over `ℚ`: `alphaDeg squarefreePairIdeal = 2` and
`vNumber squarefreePairIdeal = 1`. -/
theorem vNumber_squarefreePairIdeal :
    alphaDeg squarefreePairIdeal = 2 ∧ vNumber squarefreePairIdeal = 1 := by
  have hsqf := isSquarefreeMonomialIdeal_squarefreePairIdeal; have hmon := hsqf.isMonomialIdeal
  have hα : alphaDeg squarefreePairIdeal = 2 := by
    have hle : alphaDeg squarefreePairIdeal ≤ 2 :=
      (alphaDeg_le_totalDegree_of_mem hmon.isHomogeneous
        (Ideal.subset_span (Set.mem_singleton _)) (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))).trans
        ((totalDegree_mul _ _).trans (by simp [totalDegree_X]))
    have hge : 2 ≤ alphaDeg squarefreePairIdeal := by
      rw [alphaDeg_eq_sInf_monomial hmon]
      refine le_csInf ⟨2, Finsupp.single 0 1 + Finsupp.single 1 1, by
          rw [← one_mul (1 : ℚ), ← monomial_mul_monomial, ← X, ← X]
          exact Ideal.subset_span (Set.mem_singleton _), by rw [sum_fin_two]; simp⟩
        fun d ⟨m, hmI, hmd⟩ ↦ ?_
      rw [squarefreePairIdeal_eq_inf, Submodule.mem_inf, mem_coordVarIdeal_iff,
        mem_coordVarIdeal_iff] at hmI
      classical simp only [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton,
        forall_eq, Set.mem_singleton_iff, exists_eq_left] at hmI
      have h0 : 1 ≤ m 0 := Nat.one_le_iff_ne_zero.mpr hmI.1
      have h1 : 1 ≤ m 1 := Nat.one_le_iff_ne_zero.mpr hmI.2
      rw [sum_fin_two] at hmd; omega
    omega
  have hP₀ : coordVarIdeal ℚ ({0} : Set (Fin 2)) ∈ squarefreePairIdeal.associatedPrimes := by
    rw [associatedPrimes_squarefreePairIdeal]; left; rfl
  have hcol0 : squarefreePairIdeal.colon ({monomial (Finsupp.single (1 : Fin 2) 1) (1 : ℚ)} :
        Set (MvPolynomial (Fin 2) ℚ)) = coordVarIdeal ℚ ({0} : Set (Fin 2)) := by
    have h1 := hsqf.colon_minimalSymbolicPow_monomial_eq_iff (t := 1) (m := Finsupp.single 1 1)
      le_rfl squarefreePairIdeal_ne_bot hP₀
    rw [Ideal.minimalSymbolicPow_one_eq_radical, hsqf.isRadical.radical] at h1
    refine h1.mpr ⟨by simp, fun Q hQ hQP ↦ ?_⟩
    rw [associatedPrimes_squarefreePairIdeal] at hQ; rcases hQ with rfl | rfl <;> simp_all
  have hv_le := vNumber_le_of_isHomogeneous_colon_eq hP₀
    (by simpa using isHomogeneous_monomial_fin_two (Finsupp.single 1 1)) hcol0
  have hv_ge := hmon.alphaDeg_sub_one_le_vNumber; exact ⟨hα, by omega⟩

/-- The symbolic square `squarefreePairIdeal.minimalSymbolicPow 2` equals
`squarefreePairIdeal ^ 2`. -/
theorem minimalSymbolicPow_two_squarefreePairIdeal_eq_pow :
    squarefreePairIdeal.minimalSymbolicPow 2 = squarefreePairIdeal ^ 2 := by
  have hsqf := isSquarefreeMonomialIdeal_squarefreePairIdeal
  rw [hsqf.minimalSymbolicPow_eq_iInf_associatedPrimes 2, associatedPrimes_squarefreePairIdeal]
  let P₀ := coordVarIdeal (R := ℚ) ({0} : Set (Fin 2))
  let P₁ := coordVarIdeal (R := ℚ) ({1} : Set (Fin 2))
  rw [show (⨅ P ∈ ({P₀, P₁} : Set (Ideal (MvPolynomial (Fin 2) ℚ))), P ^ 2) = P₀ ^ 2 ⊓ P₁ ^ 2 from
    le_antisymm (le_inf (iInf_le_of_le P₀ (iInf_le _ (Or.inl rfl)))
        (iInf_le_of_le P₁ (iInf_le _ (Or.inr rfl))))
      (le_iInf fun _ ↦ le_iInf fun hP ↦ hP.elim (· ▸ inf_le_left) (· ▸ inf_le_right))]
  refine (((((isMonomialIdeal_coordVarIdeal ℚ _).pow 2).inf
    ((isMonomialIdeal_coordVarIdeal ℚ _).pow 2))).ext_iff
      (hsqf.isMonomialIdeal.pow 2)).mpr fun m ↦ ?_
  have heq_mul : (X (0 : Fin 2) * X 1) * (X 0 * X 1) =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 2) (1 : ℚ) := by
    rw [X, X, monomial_mul_monomial, mul_one, monomial_mul_monomial, mul_one,
      show (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) +
        (Finsupp.single 0 1 + Finsupp.single 1 1) =
        Finsupp.single 0 2 + Finsupp.single 1 2 by ext i; fin_cases i <;> simp]
  rw [show squarefreePairIdeal ^ 2 = Ideal.span ((fun α : Fin 2 →₀ ℕ ↦
      monomial α (1 : ℚ)) '' {Finsupp.single 0 2 + Finsupp.single 1 2}) by
    rw [sq, squarefreePairIdeal_def, Ideal.span_singleton_mul_span_singleton, heq_mul,
      Set.image_singleton], mem_ideal_span_monomial_image, Submodule.mem_inf,
    monomial_mem_coordVarIdeal_pow_iff, monomial_mem_coordVarIdeal_pow_iff,
    coordVarDeg_fin_two_zero, coordVarDeg_fin_two_one]
  classical simp only [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton, forall_eq,
    Set.mem_singleton_iff, exists_eq_left, Finsupp.le_def, add_apply, Finsupp.single_apply]
  exact ⟨fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> simp <;> omega,
    fun hm ↦ ⟨by have := hm 0; simp at this; omega, by have := hm 1; simp at this; omega⟩⟩

/-- Second `Fin 2` witness over `ℚ`: `vNumber (squarefreePairIdeal.minimalSymbolicPow 2) = 3`. -/
theorem vNumber_minimalSymbolicPow_two_squarefreePairIdeal :
    vNumber (squarefreePairIdeal.minimalSymbolicPow 2) = 3 := by
  have hsqf := isSquarefreeMonomialIdeal_squarefreePairIdeal
  have hmon := hsqf.isMonomialIdeal_minimalSymbolicPow 2
  let P₀ := coordVarIdeal (R := ℚ) ({0} : Set (Fin 2))
  let P₁ := coordVarIdeal (R := ℚ) ({1} : Set (Fin 2))
  have hP₀ : P₀ ∈ squarefreePairIdeal.associatedPrimes := by
    rw [associatedPrimes_squarefreePairIdeal]; left; rfl
  have hP₁ : P₁ ∈ squarefreePairIdeal.associatedPrimes := by
    rw [associatedPrimes_squarefreePairIdeal]; right; rfl
  have hP01 : P₀ ≠ P₁ := fun heq ↦ by
    have := Set.ext_iff.mp (coordVarIdeal_inj.mp heq) 0; simp at this
  let m₃ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
  have hcol0 : (squarefreePairIdeal.minimalSymbolicPow 2).colon
      ({monomial m₃ (1 : ℚ)} : Set (MvPolynomial (Fin 2) ℚ)) = P₀ := by
    refine (hsqf.colon_minimalSymbolicPow_monomial_eq_iff (by norm_num)
      squarefreePairIdeal_ne_bot hP₀).mpr ⟨by simp [P₀, m₃], fun Q hQ hQP ↦ ?_⟩
    rw [associatedPrimes_squarefreePairIdeal] at hQ
    rcases hQ with rfl | rfl <;> [exact absurd rfl hQP; simp [m₃]]
  have hP₀_ass : P₀ ∈ (squarefreePairIdeal.minimalSymbolicPow 2).associatedPrimes :=
    (hmon.mem_associatedPrimes_iff_exists_monomial_colon {0}).mpr ⟨_, hcol0⟩
  have hle3 := vNumber_le_of_isHomogeneous_colon_eq hP₀_ass
    (by simpa [m₃] using isHomogeneous_monomial_fin_two m₃) hcol0
  have hge3 : 3 ≤ vNumber (squarefreePairIdeal.minimalSymbolicPow 2) := by
    rw [vNumber_eq_sInf_monomial hmon]
    refine le_csInf ⟨3, P₀, hP₀_ass, m₃, by rw [sum_fin_two]; simp [m₃], hcol0⟩ ?_
    rintro d ⟨Q, hQ, m, rfl, hcol⟩; rw [sum_fin_two]
    have hQ_eq : Q = coordVarIdeal ℚ (coordVarSet Q) := hmon.eq_coordVarIdeal_of_isAssociatedPrime
      (Ideal.ideal_associatedPrimes_eq_quotient (squarefreePairIdeal.minimalSymbolicPow 2) ▸ hQ)
    have hsq_mem : (X (0 : Fin 2) * X 1) ^ 2 ∈ Q :=
      (by obtain ⟨_, x, hx⟩ := hQ; rw [hx]; exact Ideal.le_colon_singleton.trans Ideal.le_radical :
        squarefreePairIdeal.minimalSymbolicPow 2 ≤ Q) (by
        rw [minimalSymbolicPow_two_squarefreePairIdeal_eq_pow]
        exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) 2)
    have h01 := hQ.toIsPrime.mul_mem_iff_mem_or_mem.mp (hQ.toIsPrime.mem_of_pow_mem 2 hsq_mem)
    by_cases hboth : (0 : Fin 2) ∈ coordVarSet Q ∧ (1 : Fin 2) ∈ coordVarSet Q
    · exfalso
      have h1not : monomial m (1 : ℚ) ∉ squarefreePairIdeal.minimalSymbolicPow 2 := fun hm ↦
        hQ.toIsPrime.ne_top (hcol ▸ Ideal.colon_singleton_eq_top_of_mem hm)
      rw [hsqf.monomial_mem_minimalSymbolicPow_iff_forall_coordVarDeg] at h1not
      push Not at h1not; obtain ⟨R, hR, hRm⟩ := h1not
      have hxi (i : Fin 2) (hi : i ∈ coordVarSet Q) :
          monomial (Finsupp.single i 1 + m) (1 : ℚ) ∈ squarefreePairIdeal.minimalSymbolicPow 2 := by
        rw [← one_mul (1 : ℚ), ← monomial_mul_monomial, ← X]
        have hxQ : X i ∈ (squarefreePairIdeal.minimalSymbolicPow 2).colon
            ({monomial m (1 : ℚ)} : Set (MvPolynomial (Fin 2) ℚ)) := hcol ▸ hi
        rwa [Submodule.mem_colon_singleton, smul_eq_mul] at hxQ
      rw [associatedPrimes_squarefreePairIdeal] at hR
      rcases hR with rfl | rfl <;>
        [have h := hsqf.monomial_mem_minimalSymbolicPow_iff_forall_coordVarDeg.mp
          (hxi 1 hboth.2) P₀ hP₀;
         have h := hsqf.monomial_mem_minimalSymbolicPow_iff_forall_coordVarDeg.mp
          (hxi 0 hboth.1) P₁ hP₁] <;>
        (rw [coordVarSet_coordVarIdeal] at hRm h
         rw [coordVarDeg_add, coordVarDeg_single_of_notMem (by simp)] at h; omega)
    · have h3 : coordVarDeg ({0} : Set (Fin 2)) m + coordVarDeg ({1} : Set (Fin 2)) m ≥ 3 := by
        rcases h01 with h0 | h1
        · have hS : coordVarSet Q = {0} := by
            ext i; fin_cases i <;> [exact ⟨fun _ ↦ rfl, fun _ ↦ h0⟩;
              exact ⟨fun h1' ↦ absurd ⟨h0, h1'⟩ hboth, by simp⟩]
          obtain ⟨h1', h2'⟩ := (hsqf.colon_minimalSymbolicPow_monomial_eq_iff (by norm_num)
            squarefreePairIdeal_ne_bot hP₀).mp ((by rw [hQ_eq, hS] : Q = P₀) ▸ hcol)
          have := h2' P₁ hP₁ hP01.symm; rw [coordVarSet_coordVarIdeal] at h1' this; omega
        · have hS : coordVarSet Q = {1} := by
            ext i; fin_cases i <;> [exact ⟨fun h0' ↦ absurd ⟨h0', h1⟩ hboth, by simp⟩;
              exact ⟨fun _ ↦ rfl, fun _ ↦ h1⟩]
          obtain ⟨h1', h2'⟩ := (hsqf.colon_minimalSymbolicPow_monomial_eq_iff (by norm_num)
            squarefreePairIdeal_ne_bot hP₁).mp ((by rw [hQ_eq, hS] : Q = P₁) ▸ hcol)
          have := h2' P₀ hP₀ hP01; rw [coordVarSet_coordVarIdeal] at h1' this; omega
      rw [coordVarDeg_fin_two_zero, coordVarDeg_fin_two_one] at h3; omega
  exact le_antisymm hle3 hge3

private lemma embIdeal_eq_span_monomial :
    Ideal.embIdeal = Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1}) := by
  rw [Ideal.embIdeal_def]; congr 1; ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
  rw [X_pow_eq_monomial, show (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
    rw [X, X, monomial_mul_monomial, mul_one]]
  exact ⟨fun h ↦ h.elim (fun hp ↦ hp ▸ ⟨_, Or.inl rfl, rfl⟩) (fun hp ↦ hp ▸ ⟨_, Or.inr rfl, rfl⟩),
    by rintro ⟨_, (rfl | rfl), rfl⟩ <;> simp⟩

private lemma isMonomialIdeal_embIdeal' : IsMonomialIdeal Ideal.embIdeal :=
  embIdeal_eq_span_monomial ▸ isMonomialIdeal_span_monomial_image _

/-- Third `Fin 2` witness over `ℚ`: for `Ideal.embIdeal = (X 0 ^ 2, X 0 * X 1)` (with isolated
prime `(X 0)` and embedded prime `(X 0, X 1)`), `alphaDeg = 2` and `vNumber = 1`. -/
theorem vNumber_embIdeal :
    alphaDeg Ideal.embIdeal = 2 ∧
      localVNumber Ideal.embIdeal (coordVarIdeal ℚ ({0} : Set (Fin 2))) = 1 ∧
      localVNumber Ideal.embIdeal (idealOfVars (Fin 2) ℚ) = 1 ∧ vNumber Ideal.embIdeal = 1 := by
  have hmon := isMonomialIdeal_embIdeal'
  have hα : alphaDeg Ideal.embIdeal = 2 := by
    rw [alphaDeg_eq_sInf_monomial hmon]
    refine le_antisymm (Nat.sInf_le ⟨Finsupp.single 0 2,
      by rw [← X_pow_eq_monomial]; exact Ideal.subset_span (Set.mem_insert _ _), by simp⟩)
      (le_csInf ⟨2, Finsupp.single 0 2,
        by rw [← X_pow_eq_monomial]; exact Ideal.subset_span (Set.mem_insert _ _), by simp⟩ ?_)
    rintro d ⟨m, hmI, rfl⟩; rw [embIdeal_eq_span_monomial, mem_ideal_span_monomial_image] at hmI
    obtain ⟨α, hα_mem, hα_le⟩ := hmI m (by
      classical rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self m)
    rw [sum_fin_two]; rcases hα_mem with rfl | rfl
    · have := hα_le 0; simp at this; omega
    · have h0 := hα_le 0; have h1 := hα_le 1; simp at h0 h1; omega
  have hcol0 : Ideal.embIdeal.colon ({monomial (Finsupp.single (1 : Fin 2) 1) (1 : ℚ)} :
        Set (MvPolynomial (Fin 2) ℚ)) = coordVarIdeal ℚ ({0} : Set (Fin 2)) := by
    refine (hmon.isMonomialIdeal_colon_singleton_monomial _ |>.ext_iff
      (isMonomialIdeal_coordVarIdeal ℚ _)).mpr fun m ↦ ?_
    rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, mul_one,
      embIdeal_eq_span_monomial, mem_ideal_span_monomial_image, mem_coordVarIdeal_iff]
    classical
    simp only [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton, forall_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
      Finsupp.le_def, add_apply, Finsupp.single_apply]
    refine ⟨fun h ↦ h.elim (fun h0 h ↦ by have := h0 0; simp [h] at this)
        (fun h1 h ↦ by have := h1 0; simp [h] at this), fun hm0 ↦ Or.inr fun j ↦ ?_⟩
    fin_cases j
    · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte]; exact Nat.one_le_iff_ne_zero.mpr hm0
    · simp
  have hP0_ass : coordVarIdeal ℚ ({0} : Set (Fin 2)) ∈ Ideal.embIdeal.associatedPrimes :=
    (hmon.mem_associatedPrimes_iff_exists_monomial_colon {0}).mpr ⟨_, hcol0⟩
  have hPm_ass : idealOfVars (Fin 2) ℚ ∈ Ideal.embIdeal.associatedPrimes := by
    rw [Ideal.ideal_associatedPrimes_eq_quotient]
    exact idealOfVars_mem_associatedPrimes_embIdeal_with_iDegree.2.2
  have hv0 := localVNumber_le_of_isHomogeneous_colon_eq
    (by simpa using isHomogeneous_monomial_fin_two (Finsupp.single 1 1)) hcol0
  have hvm := localVNumber_le_of_isHomogeneous_colon_eq
    (by simpa using isHomogeneous_monomial_fin_two (Finsupp.single 0 1))
    assocPrimeWitnessIdeal_colon_X_zero
  have hv := vNumber_le_of_isHomogeneous_colon_eq hP0_ass
    (by simpa using isHomogeneous_monomial_fin_two (Finsupp.single 1 1)) hcol0
  exact ⟨hα,
    Nat.le_antisymm hv0 (by simpa [hα] using hmon.alphaDeg_sub_one_le_localVNumber hP0_ass),
    Nat.le_antisymm hvm (by simpa [hα] using hmon.alphaDeg_sub_one_le_localVNumber hPm_ass),
    Nat.le_antisymm hv (by simpa [hα] using hmon.alphaDeg_sub_one_le_vNumber)⟩
end Witnesses

end MvPolynomial
end
