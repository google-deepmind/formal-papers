module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous

import PaperLib.Order.Partition.DistinctTuple
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basis

/-!
# Difference Graph Monomials, Square-Graph Cone, and `PST_{V, d}`

This module develops finite multigraph difference monomials, their symmetrizations, the
square-graph pointed cone, and the submodule `PST` of homogeneous symmetric
translation-invariant multivariate polynomials:

1. **Multigraph predicates and difference monomials**:
   `MvPolynomial.IsLoopless` (zero diagonal edge multiplicities) and
   `MvPolynomial.IsSquareGraph` (all edge multiplicities even), together with the unordered
   squared difference `MvPolynomial.diffSq`, linear-order oriented difference
   `MvPolynomial.edgeDiff`, graph monomial `MvPolynomial.graphMonomial`, orientation-free
   square-graph monomial `MvPolynomial.squareGraphMonomial`, and quadratic polarization
   (`MvPolynomial.two_mul_diff_mul_diff`, `MvPolynomial.diff_mul_diff_eq_half_sq_sub`).
2. **Symmetrizations, embedded sums, and the square-graph cone**:
   `MvPolynomial.symmGraphMonomial`, `MvPolynomial.symmSquareGraphMonomial`, the uniform embedded
   symmetrization `MvPolynomial.symmSquareGraphEmbed`, and the pointed cone
   `MvPolynomial.squareGraphCone` generated over nonnegative scalars by symmetrized loopless
   square-graph monomials.
3. **Translation invariance and the spanning theorem for `PST`**:
   `MvPolynomial.IsTranslationInvariant`, `MvPolynomial.translationInvariantSubmodule`, and
   `MvPolynomial.pstSubmodule`, culminating in `MvPolynomial.span_symmGraphMonomial_eq_pstSubmodule`
   showing that symmetrized loopless graph monomials of degree `d` span `pstSubmodule V R d` over
   any `ℚ`-algebra `R` via centered substitution and Reynolds averaging.
4. **Separating `n = 2` cone and `PST` witnesses**:
   `MvPolynomial.symmSquareGraphMonomial_two_mem_squareGraphCone`,
   `MvPolynomial.X_zero_sq_add_X_one_sq_not_mem_pstSubmodule`, and
   `MvPolynomial.neg_symmSquareGraphMonomial_not_mem_squareGraphCone`.

## Main declarations

* `MvPolynomial.IsLoopless`, `MvPolynomial.IsSquareGraph`
* `MvPolynomial.diffSq`, `MvPolynomial.edgeDiff`, `MvPolynomial.graphMonomial`,
  `MvPolynomial.squareGraphMonomial`, `MvPolynomial.two_mul_diff_mul_diff`,
  `MvPolynomial.diff_mul_diff_eq_half_sq_sub`
* `MvPolynomial.IsTranslationInvariant`, `MvPolynomial.translationInvariantSubmodule`,
  `MvPolynomial.pstSubmodule`
* `MvPolynomial.symmGraphMonomial`, `MvPolynomial.symmSquareGraphMonomial`,
  `MvPolynomial.symmSquareGraphEmbed`, `MvPolynomial.squareGraphCone`
* `MvPolynomial.span_symmGraphMonomial_eq_pstSubmodule`
* `MvPolynomial.symmSquareGraphMonomial_two_mem_squareGraphCone`,
  `MvPolynomial.X_zero_sq_add_X_one_sq_not_mem_pstSubmodule`,
  `MvPolynomial.neg_symmSquareGraphMonomial_not_mem_squareGraphCone`

## References

* Cordian Riener, Boris Shapiro, *Discriminants of derivatives: square graphs and sums of
  squares*, arXiv:2605.25743 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial

open Equiv (Perm)
open Finset

/-! ### 1. Loopless and square multigraphs -/

section Multigraphs

variable {V W : Type*}

/-- A finitely supported multigraph `G : Sym2 V →₀ ℕ` is loopless when every diagonal pair
`s(v, v)` has multiplicity `0`. -/
def IsLoopless (G : Sym2 V →₀ ℕ) : Prop :=
  ∀ v : V, G s(v, v) = 0

/-- Definitional unfolding of `MvPolynomial.IsLoopless`. -/
theorem isLoopless_def (G : Sym2 V →₀ ℕ) : IsLoopless G ↔ ∀ v : V, G s(v, v) = 0 :=
  Iff.rfl

@[simp]
theorem isLoopless_zero : IsLoopless (0 : Sym2 V →₀ ℕ) := fun _ ↦ rfl

/-- Characterization of looplessness on a single-edge multigraph `Finsupp.single s(i, j) m`. -/
theorem isLoopless_single_iff (i j : V) (m : ℕ) :
    IsLoopless (Finsupp.single s(i, j) m) ↔ m = 0 ∨ i ≠ j := by
  classical
  constructor
  · intro h
    by_cases hm : m = 0
    · exact Or.inl hm
    · right
      rintro rfl
      exact hm (by simpa [IsLoopless] using h i)
  · rintro (rfl | hij) v
    · simp
    · simp only [Finsupp.single_apply, ite_eq_right_iff]
      intro h
      exfalso
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hij rfl

/-- Looplessness is equivalent to having no diagonal edges in the support. -/
theorem isLoopless_iff_forall_mem_support (G : Sym2 V →₀ ℕ) :
    IsLoopless G ↔ ∀ e ∈ G.support, ¬ e.IsDiag := by
  constructor
  · intro h e he hdiag
    have hv : s(e.diagElem hdiag, e.diagElem hdiag) = e := Sym2.diag_diagElem hdiag
    exact Finsupp.mem_support_iff.mp he (hv ▸ h (e.diagElem hdiag))
  · intro h v
    by_contra hv
    exact h s(v, v) (Finsupp.mem_support_iff.mpr hv) (Sym2.diag_isDiag v)

theorem IsLoopless.add {G₁ G₂ : Sym2 V →₀ ℕ} (h₁ : IsLoopless G₁) (h₂ : IsLoopless G₂) :
    IsLoopless (G₁ + G₂) := fun v ↦ by
  simp only [isLoopless_def] at h₁ h₂ ⊢
  simp [h₁ v, h₂ v]

theorem IsLoopless.smul {G : Sym2 V →₀ ℕ} (c : ℕ) (hG : IsLoopless G) :
    IsLoopless (c • G) := fun v ↦ by
  simp only [smul_apply, smul_eq_mul, mul_eq_zero]
  exact Or.inr (hG v)

/-- Pushing forward a loopless multigraph along an embedding preserves looplessness. -/
theorem IsLoopless.mapDomain {G : Sym2 V →₀ ℕ} (ι : V ↪ W) (hG : IsLoopless G) :
    IsLoopless (G.mapDomain (Sym2.map ι)) := by
  classical
  rw [isLoopless_iff_forall_mem_support] at hG ⊢
  intro e he hdiag
  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support he)
  exact hG e₀ he₀ ((Sym2.isDiag_map ι.injective).mp hdiag)

/-- Pushing forward a multigraph along an equivalence preserves looplessness iff it was loopless.
-/
@[simp]
theorem isLoopless_mapDomain_equiv (e : V ≃ W) (G : Sym2 V →₀ ℕ) :
    IsLoopless (G.mapDomain (Sym2.map e)) ↔ IsLoopless G := by
  constructor
  · intro hG v
    have hv := hG (e v)
    change (G.mapDomain (Sym2.map e)) (Sym2.map e s(v, v)) = 0 at hv
    rw [Finsupp.mapDomain_apply_of_injective (Sym2.map.injective e.injective)] at hv
    exact hv
  · intro hG
    exact hG.mapDomain e.toEmbedding

/-- A finitely supported multigraph `G : Sym2 V →₀ ℕ` is a square graph if every edge multiplicity
is even. -/
def IsSquareGraph (G : Sym2 V →₀ ℕ) : Prop :=
  ∀ e : Sym2 V, Even (G e)

/-- Definitional unfolding of `MvPolynomial.IsSquareGraph`. -/
theorem isSquareGraph_def (G : Sym2 V →₀ ℕ) : IsSquareGraph G ↔ ∀ e : Sym2 V, Even (G e) :=
  Iff.rfl

@[simp]
theorem isSquareGraph_zero : IsSquareGraph (0 : Sym2 V →₀ ℕ) := fun _ ↦ Even.zero

theorem isSquareGraph_two_smul (H : Sym2 V →₀ ℕ) : IsSquareGraph (2 • H) := fun e ↦
  ⟨H e, by simp [two_smul]⟩

theorem IsSquareGraph.add {G₁ G₂ : Sym2 V →₀ ℕ} (h₁ : IsSquareGraph G₁) (h₂ : IsSquareGraph G₂) :
    IsSquareGraph (G₁ + G₂) := fun e ↦ (h₁ e).add (h₂ e)

/-- A multigraph is a square graph if and only if it is `2 • H` for some multigraph `H`. -/
theorem isSquareGraph_iff_exists_eq_two_smul (G : Sym2 V →₀ ℕ) :
    IsSquareGraph G ↔ ∃ H : Sym2 V →₀ ℕ, G = 2 • H := by
  constructor
  · intro hG
    refine ⟨G.mapRange (· / 2) (Nat.zero_div 2), ?_⟩
    ext e
    rcases hG e with ⟨k, hk⟩
    simp only [smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
    omega
  · rintro ⟨H, rfl⟩
    exact isSquareGraph_two_smul H

/-- Pushing forward a square multigraph along an embedding preserves squareness. -/
theorem IsSquareGraph.mapDomain {G : Sym2 V →₀ ℕ} (ι : V ↪ W) (hG : IsSquareGraph G) :
    IsSquareGraph (G.mapDomain (Sym2.map ι)) := by
  classical
  intro e
  by_cases he : e ∈ Set.range (Sym2.map ι)
  · obtain ⟨e₀, rfl⟩ := he
    rw [Finsupp.mapDomain_apply_of_injective (Sym2.map.injective ι.injective)]
    exact hG e₀
  · rw [Finsupp.mapDomain_of_notMem_range (f := Sym2.map ι) (x := G) (a := e) he]
    exact Even.zero

end Multigraphs

/-! ### 2. Translation invariance and difference edge polynomials -/

section TranslationAndDiff

variable {V W R : Type*} [CommRing R]

/-- A multivariate polynomial `p : MvPolynomial V R` is translation-invariant if substituting
`X i ↦ C (X i) + Polynomial.X` leaves it constant in `Polynomial.X`. -/
def IsTranslationInvariant (p : MvPolynomial V R) : Prop :=
  aeval (fun i : V ↦ Polynomial.C (X i : MvPolynomial V R) + Polynomial.X) p = Polynomial.C p

/-- Definitional unfolding of `MvPolynomial.IsTranslationInvariant`. -/
theorem isTranslationInvariant_def (p : MvPolynomial V R) :
    IsTranslationInvariant p ↔
      aeval (fun i : V ↦ Polynomial.C (X i : MvPolynomial V R) + Polynomial.X) p =
        Polynomial.C p :=
  Iff.rfl

variable (V R) in
/-- The `R`-linear map measuring translation defect `p(X + T) - p(X)` in
`(MvPolynomial V R)[X]`. -/
noncomputable def translationDefectLinearMap :
    MvPolynomial V R →ₗ[R] Polynomial (MvPolynomial V R) :=
  (aeval (fun i : V ↦ Polynomial.C (X i : MvPolynomial V R) + Polynomial.X)).toLinearMap -
    (Polynomial.CAlgHom (R := R) (A := MvPolynomial V R)).toLinearMap

variable (V R) in
/-- The `R`-submodule of translation-invariant polynomials in `MvPolynomial V R`. -/
noncomputable def translationInvariantSubmodule : Submodule R (MvPolynomial V R) :=
  LinearMap.ker (translationDefectLinearMap V R)

@[simp]
theorem mem_translationInvariantSubmodule_iff {p : MvPolynomial V R} :
    p ∈ translationInvariantSubmodule V R ↔ IsTranslationInvariant p := by
  simp [translationInvariantSubmodule, translationDefectLinearMap, IsTranslationInvariant,
    sub_eq_zero]

@[simp]
theorem isTranslationInvariant_zero : IsTranslationInvariant (0 : MvPolynomial V R) := by
  simp [IsTranslationInvariant]

@[simp]
theorem isTranslationInvariant_one : IsTranslationInvariant (1 : MvPolynomial V R) := by
  simp [IsTranslationInvariant]

@[simp]
theorem isTranslationInvariant_C (r : R) : IsTranslationInvariant (C r : MvPolynomial V R) := by
  rw [isTranslationInvariant_def, ← algebraMap_eq, AlgHom.commutes]
  rfl

theorem isTranslationInvariant_X_sub_X (i j : V) :
    IsTranslationInvariant (X i - X j : MvPolynomial V R) := by
  simp [IsTranslationInvariant]

theorem IsTranslationInvariant.add {p q : MvPolynomial V R}
    (hp : IsTranslationInvariant p) (hq : IsTranslationInvariant q) :
    IsTranslationInvariant (p + q) :=
  mem_translationInvariantSubmodule_iff.mp
    ((translationInvariantSubmodule V R).add_mem
      (mem_translationInvariantSubmodule_iff.mpr hp)
      (mem_translationInvariantSubmodule_iff.mpr hq))

theorem IsTranslationInvariant.neg {p : MvPolynomial V R} (hp : IsTranslationInvariant p) :
    IsTranslationInvariant (-p) :=
  mem_translationInvariantSubmodule_iff.mp
    ((translationInvariantSubmodule V R).neg_mem (mem_translationInvariantSubmodule_iff.mpr hp))

theorem IsTranslationInvariant.sub {p q : MvPolynomial V R}
    (hp : IsTranslationInvariant p) (hq : IsTranslationInvariant q) :
    IsTranslationInvariant (p - q) :=
  mem_translationInvariantSubmodule_iff.mp
    ((translationInvariantSubmodule V R).sub_mem
      (mem_translationInvariantSubmodule_iff.mpr hp)
      (mem_translationInvariantSubmodule_iff.mpr hq))

theorem IsTranslationInvariant.smul {p : MvPolynomial V R} (r : R)
    (hp : IsTranslationInvariant p) : IsTranslationInvariant (r • p) :=
  mem_translationInvariantSubmodule_iff.mp
    ((translationInvariantSubmodule V R).smul_mem r
      (mem_translationInvariantSubmodule_iff.mpr hp))

theorem IsTranslationInvariant.sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial V R)
    (hf : ∀ i ∈ s, IsTranslationInvariant (f i)) :
    IsTranslationInvariant (∑ i ∈ s, f i) :=
  mem_translationInvariantSubmodule_iff.mp
    ((translationInvariantSubmodule V R).sum_mem fun i hi ↦
      mem_translationInvariantSubmodule_iff.mpr (hf i hi))

theorem IsTranslationInvariant.mul {p q : MvPolynomial V R}
    (hp : IsTranslationInvariant p) (hq : IsTranslationInvariant q) :
    IsTranslationInvariant (p * q) := by
  rw [isTranslationInvariant_def, map_mul, hp, hq, Polynomial.C_mul]

theorem IsTranslationInvariant.pow {p : MvPolynomial V R} (hp : IsTranslationInvariant p)
    (k : ℕ) : IsTranslationInvariant (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => simpa [pow_succ] using ih.mul hp

theorem IsTranslationInvariant.prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial V R)
    (hf : ∀ i ∈ s, IsTranslationInvariant (f i)) :
    IsTranslationInvariant (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Variable renaming preserves translation invariance. -/
theorem IsTranslationInvariant.rename {p : MvPolynomial V R} (f : V → W)
    (hp : IsTranslationInvariant p) : IsTranslationInvariant (MvPolynomial.rename f p) := by
  rw [isTranslationInvariant_def] at hp ⊢
  let φ : Polynomial (MvPolynomial V R) →ₐ[R] Polynomial (MvPolynomial W R) :=
    Polynomial.mapAlgHom (MvPolynomial.rename f : MvPolynomial V R →ₐ[R] MvPolynomial W R)
  have h1 :
      aeval (fun w : W ↦ Polynomial.C (X w : MvPolynomial W R) + Polynomial.X)
        (MvPolynomial.rename f p) =
        φ (aeval (fun v : V ↦ Polynomial.C (X v : MvPolynomial V R) + Polynomial.X) p) := by
    rw [aeval_rename, comp_aeval_apply]
    refine congrArg (fun g ↦ aeval g p) (funext fun v ↦ ?_)
    simp [φ, Polynomial.coe_mapAlgHom]
  rw [h1, hp]
  simp [φ, Polynomial.coe_mapAlgHom]

/-- Evaluating a translation-invariant polynomial at shifted coordinates `a i + t` in any
commutative `R`-algebra gives `aeval a p`. -/
theorem IsTranslationInvariant.aeval_add_const {S : Type*} [CommRing S] [Algebra R S]
    {p : MvPolynomial V R} (hp : IsTranslationInvariant p) (a : V → S) (t : S) :
    aeval (fun i ↦ a i + t) p = aeval a p := by
  let ev : Polynomial (MvPolynomial V R) →ₐ[R] S :=
    { toRingHom := (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (aeval a).toRingHom)
      commutes' := fun r ↦ by
        simp [← algebraMap_eq, Polynomial.algebraMap_apply] }
  have hL : aeval (fun i ↦ a i + t) p =
      ev (aeval (fun i : V ↦ Polynomial.C (X i : MvPolynomial V R) + Polynomial.X) p) := by
    rw [comp_aeval_apply]
    refine congrArg (fun g ↦ aeval g p) (funext fun i ↦ ?_)
    simp [ev]
  have hR : ev (Polynomial.C p) = aeval a p := by
    change Polynomial.eval t ((Polynomial.C p).map (aeval a).toRingHom) = aeval a p
    rw [Polynomial.map_C, Polynomial.eval_C]
    rfl
  rw [hL, hp, hR]

/-- Shifting every variable by `-c` leaves a translation-invariant polynomial unchanged. -/
theorem IsTranslationInvariant.eq_aeval_sub_const {p : MvPolynomial V R}
    (hp : IsTranslationInvariant p) (c : MvPolynomial V R) :
    p = aeval (fun i ↦ X i - c) p := by
  have h := hp.aeval_add_const (fun i ↦ (X i : MvPolynomial V R)) (-c)
  simpa [sub_eq_add_neg, aeval_X_left] using h.symm

variable (V R) in
/-- Squared edge difference `(X i - X j) ^ 2` indexed by unordered pairs `s(i, j) : Sym2 V`. -/
noncomputable def diffSq (e : Sym2 V) : MvPolynomial V R :=
  Sym2.lift ⟨fun i j ↦ (X i - X j) ^ 2, fun i j ↦ by ring⟩ e

/-- Definitional unfolding of `MvPolynomial.diffSq`. -/
theorem diffSq_def (e : Sym2 V) :
    diffSq V R e = Sym2.lift ⟨fun i j ↦ (X i - X j) ^ 2, fun i j ↦ by ring⟩ e :=
  rfl

@[simp, grind =]
theorem diffSq_mk (i j : V) : diffSq V R s(i, j) = (X i - X j) ^ 2 :=
  rfl

theorem diffSq_self (i : V) : diffSq V R s(i, i) = 0 := by
  simp

@[simp]
theorem rename_diffSq (f : V → W) (e : Sym2 V) :
    rename f (diffSq V R e) = diffSq W R (Sym2.map f e) := by
  induction e using Sym2.ind with
  | mk i j => simp

theorem map_diffSq {S : Type*} [CommRing S] (φ : R →+* S) (e : Sym2 V) :
    map φ (diffSq V R e) = diffSq V S e := by
  induction e using Sym2.ind with
  | mk i j => simp

theorem isHomogeneous_diffSq (e : Sym2 V) : (diffSq V R e).IsHomogeneous 2 := by
  induction e using Sym2.ind with
  | mk i j =>
    rw [diffSq_mk]
    exact ((isHomogeneous_X R i).sub (isHomogeneous_X R j)).pow 2

theorem isTranslationInvariant_diffSq (e : Sym2 V) : IsTranslationInvariant (diffSq V R e) := by
  induction e using Sym2.ind with
  | mk i j =>
    rw [diffSq_mk]
    exact (isTranslationInvariant_X_sub_X i j).pow 2

/-- Quadratic polarization identity (division-free form):
`2 * ((X i - X j) * (X j - X k)) = diffSq V R s(i, k) - diffSq V R s(i, j) - diffSq V R s(j, k)`.
-/
theorem two_mul_diff_mul_diff (i j k : V) :
    2 * ((X i - X j : MvPolynomial V R) * (X j - X k)) =
      diffSq V R s(i, k) - diffSq V R s(i, j) - diffSq V R s(j, k) := by
  simp only [diffSq_mk]
  ring

/-- Quadratic polarization identity over characteristic-zero fields:
`(X i - X j) * (X j - X k) = (1 / 2) • (diffSq s(i, k) - diffSq s(i, j) - diffSq s(j, k))`. -/
theorem diff_mul_diff_eq_half_sq_sub {K : Type*} [Field K] [CharZero K] (i j k : V) :
    (X i - X j : MvPolynomial V K) * (X j - X k) =
      (1 / 2 : K) • (diffSq V K s(i, k) - diffSq V K s(i, j) - diffSq V K s(j, k)) := by
  simp only [diffSq_mk, smul_eq_C_mul]
  have h2eq : (C (1 / 2 : K) : MvPolynomial V K) * 2 = 1 := by
    rw [← map_ofNat C 2, ← C_mul]
    norm_num
  calc
    (X i - X j : MvPolynomial V K) * (X j - X k)
        = (C (1 / 2 : K) * 2) * ((X i - X j) * (X j - X k)) := by rw [h2eq, one_mul]
    _ = C (1 / 2 : K) * ((X i - X k) ^ 2 - (X i - X j) ^ 2 - (X j - X k) ^ 2) := by ring

variable (V R) in
/-- Oriented edge difference `X i - X j` (when `i ≤ j`) attached to an unordered pair `s(i, j)`
with respect to a linear order on `V`. -/
noncomputable def edgeDiff [LinearOrder V] (e : Sym2 V) : MvPolynomial V R :=
  Sym2.lift ⟨fun i j ↦ if i ≤ j then X i - X j else X j - X i, fun i j ↦ by
    by_cases hij : i ≤ j
    · by_cases hji : j ≤ i
      · have h : i = j := le_antisymm hij hji
        subst h
        simp
      · simp [hij, hji]
    · have hji : j ≤ i := (lt_of_not_ge hij).le
      simp [hij, hji]⟩ e

/-- Definitional unfolding of `MvPolynomial.edgeDiff`. -/
theorem edgeDiff_def [LinearOrder V] (e : Sym2 V) :
    edgeDiff V R e =
      Sym2.lift ⟨fun i j ↦ if i ≤ j then X i - X j else X j - X i, fun i j ↦ by
        by_cases hij : i ≤ j
        · by_cases hji : j ≤ i
          · have h : i = j := le_antisymm hij hji
            subst h
            simp
          · simp [hij, hji]
        · have hji : j ≤ i := (lt_of_not_ge hij).le
          simp [hij, hji]⟩ e :=
  rfl

theorem edgeDiff_mk_of_le [LinearOrder V] {i j : V} (hij : i ≤ j) :
    edgeDiff V R s(i, j) = X i - X j := by
  simp [edgeDiff_def, hij]

theorem edgeDiff_mk_of_lt [LinearOrder V] {i j : V} (hij : i < j) :
    edgeDiff V R s(i, j) = X i - X j :=
  edgeDiff_mk_of_le hij.le

theorem edgeDiff_mk_of_gt [LinearOrder V] {i j : V} (hij : j < i) :
    edgeDiff V R s(i, j) = X j - X i := by
  simp [edgeDiff_def, not_le.mpr hij]

@[simp]
theorem edgeDiff_sq [LinearOrder V] (e : Sym2 V) : edgeDiff V R e ^ 2 = diffSq V R e := by
  induction e using Sym2.ind with
  | mk i j =>
    by_cases hij : i ≤ j
    · rw [edgeDiff_mk_of_le hij, diffSq_mk]
    · have hji : j < i := lt_of_not_ge hij
      rw [edgeDiff_mk_of_gt hji, diffSq_mk]
      ring

theorem isHomogeneous_edgeDiff [LinearOrder V] (e : Sym2 V) : (edgeDiff V R e).IsHomogeneous 1 := by
  induction e using Sym2.ind with
  | mk i j =>
    by_cases hij : i ≤ j
    · rw [edgeDiff_mk_of_le hij]
      exact (isHomogeneous_X R i).sub (isHomogeneous_X R j)
    · rw [edgeDiff_mk_of_gt (lt_of_not_ge hij)]
      exact (isHomogeneous_X R j).sub (isHomogeneous_X R i)

theorem isTranslationInvariant_edgeDiff [LinearOrder V] (e : Sym2 V) :
    IsTranslationInvariant (edgeDiff V R e) := by
  induction e using Sym2.ind with
  | mk i j =>
    by_cases hij : i ≤ j
    · rw [edgeDiff_mk_of_le hij]
      exact isTranslationInvariant_X_sub_X i j
    · rw [edgeDiff_mk_of_gt (lt_of_not_ge hij)]
      exact isTranslationInvariant_X_sub_X j i

end TranslationAndDiff

/-! ### 3. Graph monomials, symmetrizations, and the square-graph cone -/

section GraphMonomials

variable {V R : Type*} [CommRing R]

variable (V R) in
/-- Graph monomial `M_G = ∏_{e} edgeDiff(e) ^ G(e)` associated to a multigraph `G : Sym2 V →₀ ℕ`
with respect to a linear order on `V`. -/
noncomputable def graphMonomial [LinearOrder V] (G : Sym2 V →₀ ℕ) : MvPolynomial V R :=
  G.prod fun e m ↦ edgeDiff V R e ^ m

/-- Definitional unfolding of `MvPolynomial.graphMonomial`. -/
theorem graphMonomial_def [LinearOrder V] (G : Sym2 V →₀ ℕ) :
    graphMonomial V R G = G.prod fun e m ↦ edgeDiff V R e ^ m :=
  rfl

@[simp]
theorem graphMonomial_zero [LinearOrder V] :
    graphMonomial V R (0 : Sym2 V →₀ ℕ) = 1 := by
  simp [graphMonomial_def]

theorem graphMonomial_single [LinearOrder V] (e : Sym2 V) (m : ℕ) :
    graphMonomial V R (Finsupp.single e m) = edgeDiff V R e ^ m := by
  classical
  rw [graphMonomial_def, Finsupp.prod_single_index (by simp)]

theorem graphMonomial_add [LinearOrder V] (G₁ G₂ : Sym2 V →₀ ℕ) :
    graphMonomial V R (G₁ + G₂) = graphMonomial V R G₁ * graphMonomial V R G₂ := by
  classical
  simp only [graphMonomial_def]
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

theorem isHomogeneous_graphMonomial [LinearOrder V] (G : Sym2 V →₀ ℕ) :
    (graphMonomial V R G).IsHomogeneous (G.sum fun _ m ↦ m) := by
  rw [graphMonomial_def, Finsupp.prod, Finsupp.sum]
  refine IsHomogeneous.prod _ _ (fun e ↦ G e) fun e _ ↦ ?_
  simpa only [one_mul] using (isHomogeneous_edgeDiff e).pow (G e)

theorem isTranslationInvariant_graphMonomial [LinearOrder V] (G : Sym2 V →₀ ℕ) :
    IsTranslationInvariant (graphMonomial V R G) := by
  rw [graphMonomial_def, Finsupp.prod]
  exact IsTranslationInvariant.prod _ _ fun e _ ↦ (isTranslationInvariant_edgeDiff e).pow _

variable (V R) in
/-- Square-graph monomial `∏_{e} diffSq(e) ^ H(e)` associated to a multigraph `H : Sym2 V →₀ ℕ`,
independent of any ordering on `V`. -/
noncomputable def squareGraphMonomial (H : Sym2 V →₀ ℕ) : MvPolynomial V R :=
  H.prod fun e m ↦ diffSq V R e ^ m

/-- Definitional unfolding of `MvPolynomial.squareGraphMonomial`. -/
theorem squareGraphMonomial_def (H : Sym2 V →₀ ℕ) :
    squareGraphMonomial V R H = H.prod fun e m ↦ diffSq V R e ^ m :=
  rfl

@[simp]
theorem squareGraphMonomial_zero : squareGraphMonomial V R (0 : Sym2 V →₀ ℕ) = 1 := by
  simp [squareGraphMonomial_def]

theorem squareGraphMonomial_single (e : Sym2 V) (m : ℕ) :
    squareGraphMonomial V R (Finsupp.single e m) = diffSq V R e ^ m := by
  classical
  rw [squareGraphMonomial_def, Finsupp.prod_single_index (by simp)]

theorem squareGraphMonomial_add (H₁ H₂ : Sym2 V →₀ ℕ) :
    squareGraphMonomial V R (H₁ + H₂) = squareGraphMonomial V R H₁ * squareGraphMonomial V R H₂ :=
  by
  classical
  simp only [squareGraphMonomial_def]
  exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

theorem graphMonomial_two_smul [LinearOrder V] (H : Sym2 V →₀ ℕ) :
    graphMonomial V R (2 • H) = squareGraphMonomial V R H := by
  rw [two_smul, graphMonomial_add, graphMonomial_def, squareGraphMonomial_def, Finsupp.prod,
    Finsupp.prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [← sq, ← pow_mul, mul_comm, pow_mul, edgeDiff_sq]

/-- Every square-graph monomial is a square in `MvPolynomial V R`. -/
theorem isSquare_squareGraphMonomial (H : Sym2 V →₀ ℕ) :
    IsSquare (squareGraphMonomial V R H) := by
  rw [squareGraphMonomial_def, Finsupp.prod]
  refine Finset.prod_induction _ _ (fun _ _ ha hb ↦ ha.mul hb) IsSquare.one fun e _ ↦ ?_
  refine IsSquare.pow _ ?_
  induction e using Sym2.ind with
  | mk i j =>
    rw [diffSq_mk, sq]
    exact IsSquare.mul_self _

/-- Over a linearly ordered commutative ring, every square-graph monomial evaluates nonnegatively.
-/
theorem eval_squareGraphMonomial_nonneg [LinearOrder R] [IsStrictOrderedRing R]
    (H : Sym2 V →₀ ℕ) (x : V → R) :
    0 ≤ eval x (squareGraphMonomial V R H) :=
  ((isSquare_squareGraphMonomial H).map (eval x)).nonneg

theorem isHomogeneous_squareGraphMonomial (H : Sym2 V →₀ ℕ) :
    (squareGraphMonomial V R H).IsHomogeneous (2 * H.sum fun _ m ↦ m) := by
  rw [squareGraphMonomial_def, Finsupp.prod, Finsupp.sum, Finset.mul_sum]
  refine IsHomogeneous.prod _ _ (fun e ↦ 2 * H e) fun e _ ↦ ?_
  simpa [mul_comm] using (isHomogeneous_diffSq e).pow (H e)

theorem isTranslationInvariant_squareGraphMonomial (H : Sym2 V →₀ ℕ) :
    IsTranslationInvariant (squareGraphMonomial V R H) := by
  rw [squareGraphMonomial_def, Finsupp.prod]
  exact IsTranslationInvariant.prod _ _ fun e _ ↦ (isTranslationInvariant_diffSq e).pow _

@[simp]
theorem rename_squareGraphMonomial {W : Type*} (e : V ≃ W) (H : Sym2 V →₀ ℕ) :
    rename e (squareGraphMonomial V R H) = squareGraphMonomial W R (H.mapDomain (Sym2.map e)) := by
  classical
  rw [squareGraphMonomial_def, squareGraphMonomial_def, map_finsuppProd]
  rw [Finsupp.prod_mapDomain_index_inj (Sym2.map.injective e.injective)]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  simp

theorem rename_squareGraphMonomial_embedding {W : Type*} (ι : V ↪ W) (H : Sym2 V →₀ ℕ) :
    rename ι (squareGraphMonomial V R H) = squareGraphMonomial W R (H.mapDomain (Sym2.map ι)) := by
  classical
  rw [squareGraphMonomial_def, squareGraphMonomial_def, map_finsuppProd]
  rw [Finsupp.prod_mapDomain_index_inj (Sym2.map.injective ι.injective)]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  simp

variable (V R) in
/-- Symmetrized graph monomial `∑_{σ ∈ Perm V} rename σ (graphMonomial V R G)`. -/
noncomputable def symmGraphMonomial [Fintype V] [LinearOrder V] (G : Sym2 V →₀ ℕ) :
    MvPolynomial V R :=
  ∑ σ : Perm V, rename σ (graphMonomial V R G)

/-- Definitional unfolding of `MvPolynomial.symmGraphMonomial`. -/
theorem symmGraphMonomial_def [Fintype V] [LinearOrder V] (G : Sym2 V →₀ ℕ) :
    symmGraphMonomial V R G = ∑ σ : Perm V, rename σ (graphMonomial V R G) :=
  rfl

variable (V R) in
/-- Symmetrized square-graph monomial `∑_{σ ∈ Perm V} rename σ (squareGraphMonomial V R H)`. -/
noncomputable def symmSquareGraphMonomial [Fintype V] [DecidableEq V] (H : Sym2 V →₀ ℕ) :
    MvPolynomial V R :=
  ∑ σ : Perm V, rename σ (squareGraphMonomial V R H)

/-- Definitional unfolding of `MvPolynomial.symmSquareGraphMonomial`. -/
theorem symmSquareGraphMonomial_def [Fintype V] [DecidableEq V] (H : Sym2 V →₀ ℕ) :
    symmSquareGraphMonomial V R H = ∑ σ : Perm V, rename σ (squareGraphMonomial V R H) :=
  rfl

theorem symmGraphMonomial_two_smul [Fintype V] [LinearOrder V] (H : Sym2 V →₀ ℕ) :
    symmGraphMonomial V R (2 • H) = symmSquareGraphMonomial V R H := by
  rw [symmGraphMonomial_def, symmSquareGraphMonomial_def]
  refine Fintype.sum_congr _ _ fun σ ↦ ?_
  rw [graphMonomial_two_smul]

theorem isSymmetric_symmGraphMonomial [Fintype V] [LinearOrder V] (G : Sym2 V →₀ ℕ) :
    (symmGraphMonomial V R G).IsSymmetric := by
  intro τ
  rw [symmGraphMonomial_def, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  simp [rename_rename, Equiv.Perm.coe_mul]

theorem isSymmetric_symmSquareGraphMonomial [Fintype V] [DecidableEq V] (H : Sym2 V →₀ ℕ) :
    (symmSquareGraphMonomial V R H).IsSymmetric := by
  intro τ
  rw [symmSquareGraphMonomial_def, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  simp only [rename_rename]
  rfl

theorem isHomogeneous_symmGraphMonomial [Fintype V] [LinearOrder V] (G : Sym2 V →₀ ℕ) :
    (symmGraphMonomial V R G).IsHomogeneous (G.sum fun _ m ↦ m) :=
  IsHomogeneous.sum _ _ _ fun _ _ ↦ (isHomogeneous_graphMonomial G).rename_isHomogeneous

theorem isHomogeneous_symmSquareGraphMonomial [Fintype V] [DecidableEq V] (H : Sym2 V →₀ ℕ) :
    (symmSquareGraphMonomial V R H).IsHomogeneous (2 * H.sum fun _ m ↦ m) :=
  IsHomogeneous.sum _ _ _ fun _ _ ↦ (isHomogeneous_squareGraphMonomial H).rename_isHomogeneous

theorem isTranslationInvariant_symmGraphMonomial [Fintype V] [LinearOrder V] (G : Sym2 V →₀ ℕ) :
    IsTranslationInvariant (symmGraphMonomial V R G) :=
  IsTranslationInvariant.sum _ _ fun σ _ ↦ (isTranslationInvariant_graphMonomial G).rename σ

theorem isTranslationInvariant_symmSquareGraphMonomial [Fintype V] [DecidableEq V]
    (H : Sym2 V →₀ ℕ) :
    IsTranslationInvariant (symmSquareGraphMonomial V R H) :=
  IsTranslationInvariant.sum _ _ fun σ _ ↦ (isTranslationInvariant_squareGraphMonomial H).rename σ

theorem eval_symmSquareGraphMonomial_nonneg [Fintype V] [DecidableEq V] [LinearOrder R]
    [IsStrictOrderedRing R] (H : Sym2 V →₀ ℕ) (x : V → R) :
    0 ≤ eval x (symmSquareGraphMonomial V R H) := by
  rw [symmSquareGraphMonomial_def, map_sum]
  refine Finset.sum_nonneg fun σ _ ↦ ?_
  rw [eval_rename]
  exact eval_squareGraphMonomial_nonneg H (x ∘ σ)

variable (R) in
/-- Uniform embedded symmetrized square-graph polynomial from `Fin v` into `Fin n`:
`(n - v)! • ∑ ι : Fin v ↪ Fin n, squareGraphMonomial (Fin n) R (H.mapDomain (Sym2.map ι))`.
It equals `symmSquareGraphMonomial` of the canonical pushforward for `v ≤ n` and vanishes when
`n < v`. -/
noncomputable def symmSquareGraphEmbed (v n : ℕ) (H : Sym2 (Fin v) →₀ ℕ) :
    MvPolynomial (Fin n) R :=
  (n - v).factorial • ∑ ι : Fin v ↪ Fin n, squareGraphMonomial (Fin n) R (H.mapDomain (Sym2.map ι))

/-- Definitional unfolding of `MvPolynomial.symmSquareGraphEmbed`. -/
theorem symmSquareGraphEmbed_def (v n : ℕ) (H : Sym2 (Fin v) →₀ ℕ) :
    symmSquareGraphEmbed R v n H =
      (n - v).factorial •
        ∑ ι : Fin v ↪ Fin n, squareGraphMonomial (Fin n) R (H.mapDomain (Sym2.map ι)) :=
  rfl

/-- When `n < v`, there are no embeddings `Fin v ↪ Fin n`, so `symmSquareGraphEmbed` vanishes. -/
theorem symmSquareGraphEmbed_eq_zero_of_lt {v n : ℕ} (hnv : n < v) (H : Sym2 (Fin v) →₀ ℕ) :
    symmSquareGraphEmbed R v n H = 0 := by
  rw [symmSquareGraphEmbed_def]
  have hempty : IsEmpty (Fin v ↪ Fin n) :=
    ⟨fun ι ↦ absurd (Fintype.card_le_of_embedding ι) (by simp; omega)⟩
  simp

/-- When `v ≤ n`, `symmSquareGraphEmbed` coincides with `symmSquareGraphMonomial` of the
canonical inclusion `Fin.castLEEmb`. -/
theorem symmSquareGraphEmbed_eq_symmSquareGraphMonomial {v n : ℕ} (hvn : v ≤ n)
    (H : Sym2 (Fin v) →₀ ℕ) :
    symmSquareGraphEmbed R v n H =
      symmSquareGraphMonomial (Fin n) R (H.mapDomain (Sym2.map (Fin.castLEEmb hvn))) := by
  rw [symmSquareGraphEmbed_def, symmSquareGraphMonomial_def,
    ← Finpartition.sum_perm_comp_castLE hvn
      (fun ι : Fin v ↪ Fin n ↦ squareGraphMonomial (Fin n) R (H.mapDomain (Sym2.map ι)))]
  refine Fintype.sum_congr _ _ fun σ ↦ ?_
  rw [← rename_squareGraphMonomial_embedding, ← rename_squareGraphMonomial_embedding,
    rename_rename]
  have hcomp :
      ⇑((Fin.castLEEmb hvn).trans σ.toEmbedding) = ⇑σ ∘ ⇑(Fin.castLEEmb hvn) := rfl
  rw [hcomp]

variable (V R) in
/-- The pointed square-graph cone `squareGraphCone V R` generated over nonnegative scalars by
symmetrized loopless square-graph monomials `symmSquareGraphMonomial V R H`. -/
noncomputable def squareGraphCone [Fintype V] [DecidableEq V] [PartialOrder R] [IsOrderedRing R] :
    PointedCone R (MvPolynomial V R) :=
  PointedCone.hull R {p | ∃ H : Sym2 V →₀ ℕ, IsLoopless H ∧ p = symmSquareGraphMonomial V R H}

/-- Definitional unfolding of `MvPolynomial.squareGraphCone`. -/
theorem squareGraphCone_def [Fintype V] [DecidableEq V] [PartialOrder R] [IsOrderedRing R] :
    squareGraphCone V R =
      PointedCone.hull R {p | ∃ H : Sym2 V →₀ ℕ, IsLoopless H ∧ p = symmSquareGraphMonomial V R H}
    :=
  rfl

theorem symmSquareGraphMonomial_mem_squareGraphCone [Fintype V] [DecidableEq V] [PartialOrder R]
    [IsOrderedRing R] {H : Sym2 V →₀ ℕ} (hH : IsLoopless H) :
    symmSquareGraphMonomial V R H ∈ squareGraphCone V R :=
  PointedCone.subset_hull ⟨H, hH, rfl⟩

theorem symmGraphMonomial_mem_squareGraphCone_of_isSquareGraph [Fintype V] [LinearOrder V]
    [PartialOrder R] [IsOrderedRing R] {G : Sym2 V →₀ ℕ} (hloop : IsLoopless G)
    (hsq : IsSquareGraph G) :
    symmGraphMonomial V R G ∈ squareGraphCone V R := by
  obtain ⟨H, rfl⟩ := (isSquareGraph_iff_exists_eq_two_smul G).mp hsq
  rw [symmGraphMonomial_two_smul]
  refine symmSquareGraphMonomial_mem_squareGraphCone fun v ↦ ?_
  have hv := hloop v
  simp only [smul_apply, smul_eq_mul, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hv
  exact hv

theorem symmSquareGraphEmbed_mem_squareGraphCone [PartialOrder R] [IsOrderedRing R]
    {v n : ℕ} {H : Sym2 (Fin v) →₀ ℕ} (hH : IsLoopless H) :
    symmSquareGraphEmbed R v n H ∈ squareGraphCone (Fin n) R := by
  rcases le_or_gt v n with hvn | hnv
  · rw [symmSquareGraphEmbed_eq_symmSquareGraphMonomial hvn]
    exact symmSquareGraphMonomial_mem_squareGraphCone (hH.mapDomain (Fin.castLEEmb hvn))
  · rw [symmSquareGraphEmbed_eq_zero_of_lt hnv]
    exact (squareGraphCone (Fin n) R).zero_mem

/-- Every element of `squareGraphCone V R` evaluates nonnegatively on `V → R`. -/
theorem eval_nonneg_of_mem_squareGraphCone [Fintype V] [DecidableEq V] [LinearOrder R]
    [IsStrictOrderedRing R] {p : MvPolynomial V R} (hp : p ∈ squareGraphCone V R) (x : V → R) :
    0 ≤ eval x p := by
  rw [squareGraphCone_def] at hp
  induction hp using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨H, _, rfl⟩
    exact eval_symmSquareGraphMonomial_nonneg H x
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_nonneg ha hb
  | smul c a _ ha =>
    rw [show (c : Nonneg R) • a = (c : R) • a from rfl, smul_eq_C_mul, map_mul, eval_C]
    exact mul_nonneg c.val_nonneg ha

theorem isSymmetric_of_mem_squareGraphCone [Fintype V] [DecidableEq V] [PartialOrder R]
    [IsOrderedRing R] {p : MvPolynomial V R} (hp : p ∈ squareGraphCone V R) : p.IsSymmetric := by
  rw [squareGraphCone_def] at hp
  induction hp using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨H, _, rfl⟩
    exact isSymmetric_symmSquareGraphMonomial H
  | zero => exact IsSymmetric.zero
  | add a b _ _ ha hb => exact ha.add hb
  | smul c a _ ha =>
    rw [show (c : Nonneg R) • a = (c : R) • a from rfl, smul_eq_C_mul]
    exact (IsSymmetric.C (c : R)).mul ha

theorem isTranslationInvariant_of_mem_squareGraphCone [Fintype V] [DecidableEq V] [PartialOrder R]
    [IsOrderedRing R] {p : MvPolynomial V R} (hp : p ∈ squareGraphCone V R) :
    IsTranslationInvariant p := by
  rw [squareGraphCone_def] at hp
  induction hp using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨H, _, rfl⟩
    exact isTranslationInvariant_symmSquareGraphMonomial H
  | zero => simp
  | add a b _ _ ha hb => exact ha.add hb
  | smul c a _ ha => exact ha.smul (c : R)

end GraphMonomials

/-! ### 4. The submodule `PST_{V, d}` and its graph-monomial spanning theorem -/

section PSTSpan

variable {V R : Type*} [CommRing R]

variable (V R) in
/-- The `R`-submodule `PST_{V, d}` of symmetric, homogeneous degree-`d`, translation-invariant
polynomials in `MvPolynomial V R`. -/
noncomputable def pstSubmodule (d : ℕ) : Submodule R (MvPolynomial V R) :=
  TauCeti.symmetricHomogeneousSubmodule V R d ⊓ translationInvariantSubmodule V R

/-- Definitional unfolding of `MvPolynomial.pstSubmodule`. -/
theorem pstSubmodule_def (d : ℕ) :
    pstSubmodule V R d =
      TauCeti.symmetricHomogeneousSubmodule V R d ⊓ translationInvariantSubmodule V R :=
  rfl

@[simp]
theorem mem_pstSubmodule_iff {d : ℕ} {p : MvPolynomial V R} :
    p ∈ pstSubmodule V R d ↔ p.IsSymmetric ∧ p.IsHomogeneous d ∧ IsTranslationInvariant p := by
  simp only [pstSubmodule_def, Submodule.mem_inf, TauCeti.mem_symmetricHomogeneousSubmodule,
    mem_translationInvariantSubmodule_iff, and_assoc]

theorem symmGraphMonomial_mem_pstSubmodule [Fintype V] [LinearOrder V]
    {G : Sym2 V →₀ ℕ} {d : ℕ} (hdeg : (G.sum fun _ m ↦ m) = d) :
    symmGraphMonomial V R G ∈ pstSubmodule V R d := by
  rw [mem_pstSubmodule_iff]
  refine ⟨isSymmetric_symmGraphMonomial G, ?_, isTranslationInvariant_symmGraphMonomial G⟩
  simpa [hdeg] using isHomogeneous_symmGraphMonomial (R := R) G

variable (V R) in
private noncomputable def graphMonomialSpan [LinearOrder V] (d : ℕ) :
    Submodule R (MvPolynomial V R) :=
  Submodule.span R {p | ∃ G : Sym2 V →₀ ℕ, IsLoopless G ∧ (G.sum fun _ m ↦ m) = d ∧
    p = graphMonomial V R G}

variable (V R) in
private lemma one_mem_graphMonomialSpan [LinearOrder V] :
    (1 : MvPolynomial V R) ∈ graphMonomialSpan V R 0 :=
  Submodule.subset_span ⟨0, isLoopless_zero, by simp, (graphMonomial_zero).symm⟩

private lemma mul_mem_graphMonomialSpan [LinearOrder V] {d₁ d₂ : ℕ}
    {p q : MvPolynomial V R} (hp : p ∈ graphMonomialSpan V R d₁)
    (hq : q ∈ graphMonomialSpan V R d₂) :
    p * q ∈ graphMonomialSpan V R (d₁ + d₂) := by
  induction hp using Submodule.span_induction with
  | mem a ha =>
    rcases ha with ⟨G₁, hG₁_loop, hG₁_deg, rfl⟩
    induction hq using Submodule.span_induction with
    | mem b hb =>
      rcases hb with ⟨G₂, hG₂_loop, hG₂_deg, rfl⟩
      refine Submodule.subset_span ⟨G₁ + G₂, hG₁_loop.add hG₂_loop, ?_, ?_⟩
      · classical
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hG₁_deg, hG₂_deg]
      · rw [graphMonomial_add]
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact (graphMonomialSpan V R (d₁ + d₂)).add_mem hx hy
    | smul c x _ hx =>
      rw [mul_smul_comm]
      exact (graphMonomialSpan V R (d₁ + d₂)).smul_mem c hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact (graphMonomialSpan V R (d₁ + d₂)).add_mem hx hy
  | smul c x _ hx =>
    rw [smul_mul_assoc]
    exact (graphMonomialSpan V R (d₁ + d₂)).smul_mem c hx

private lemma pow_mem_graphMonomialSpan [LinearOrder V] {p : MvPolynomial V R}
    (hp : p ∈ graphMonomialSpan V R 1) (k : ℕ) :
    p ^ k ∈ graphMonomialSpan V R k := by
  induction k with
  | zero => simpa using one_mem_graphMonomialSpan V R
  | succ k ih => exact mul_mem_graphMonomialSpan ih hp

private lemma X_sub_X_mem_graphMonomialSpan [LinearOrder V] (i j : V) :
    (X i - X j : MvPolynomial V R) ∈ graphMonomialSpan V R 1 := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · refine Submodule.subset_span
      ⟨Finsupp.single s(i, j) 1, (isLoopless_single_iff i j 1).mpr (Or.inr hij.ne), ?_, ?_⟩
    · simp
    · rw [graphMonomial_single, pow_one, edgeDiff_mk_of_lt hij]
  · simp
  · have hmem : (X j - X i : MvPolynomial V R) ∈ graphMonomialSpan V R 1 := by
      refine Submodule.subset_span
        ⟨Finsupp.single s(j, i) 1, (isLoopless_single_iff j i 1).mpr (Or.inr hij.ne), ?_, ?_⟩
      · simp
      · rw [graphMonomial_single, pow_one, edgeDiff_mk_of_lt hij]
    have hneg : -(X j - X i : MvPolynomial V R) ∈ graphMonomialSpan V R 1 :=
      (graphMonomialSpan V R 1).neg_mem hmem
    simpa [neg_sub] using hneg

variable (V R) in
private noncomputable def reynoldsAvg [Fintype V] [DecidableEq V] [Algebra ℚ R] :
    MvPolynomial V R →ₗ[R] MvPolynomial V R :=
  (algebraMap ℚ R ((Fintype.card V).factorial : ℚ)⁻¹) •
    ∑ σ : Perm V, (rename σ).toLinearMap

private lemma reynoldsAvg_of_isSymmetric [Fintype V] [DecidableEq V] [Algebra ℚ R]
    {p : MvPolynomial V R} (hp : p.IsSymmetric) : reynoldsAvg V R p = p := by
  rw [reynoldsAvg, LinearMap.smul_apply, LinearMap.sum_apply]
  have hsum : (∑ σ : Perm V, (rename σ).toLinearMap p) =
      ((Fintype.card V).factorial : R) • p := by
    simp only [AlgHom.toLinearMap_apply]
    have hcongr : ∀ σ ∈ (Finset.univ : Finset (Perm V)), rename σ p = p := fun σ _ ↦ hp σ
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul]
  have hfac : ((Fintype.card V).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [inv_mul_cancel₀ hfac, map_one, one_smul]

/-- **Spanning theorem for `PST_{V, d}`**: over any `ℚ`-algebra `R` and finite totally ordered
variable set `V`, `pstSubmodule V R d` equals the `R`-linear span of symmetrized loopless graph
monomials `symmGraphMonomial V R G` of edge degree `d`. -/
theorem span_symmGraphMonomial_eq_pstSubmodule [Fintype V] [LinearOrder V] [Algebra ℚ R]
    (d : ℕ) :
    Submodule.span R
        {p | ∃ G : Sym2 V →₀ ℕ, IsLoopless G ∧ (G.sum fun _ m ↦ m) = d ∧
          p = symmGraphMonomial V R G} =
      pstSubmodule V R d := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun p hp ↦ ?_
  · rintro _ ⟨G, _, hdeg, rfl⟩
    exact symmGraphMonomial_mem_pstSubmodule hdeg
  obtain ⟨hsym, hhom, htrans⟩ := mem_pstSubmodule_iff.mp hp
  by_cases hV : IsEmpty V
  · have hpC : p = C (p.coeff 0) := eq_C_of_isEmpty p
    rw [hpC] at hhom ⊢
    by_cases hd : d = 0
    · subst hd
      have h1 : (1 : MvPolynomial V R) = symmGraphMonomial V R 0 := by
        have hcard : Fintype.card (Perm V) = 1 := by
          rw [Fintype.card_perm, Fintype.card_eq_zero, Nat.factorial_zero]
        rw [symmGraphMonomial_def]
        simp [graphMonomial_zero]
      rw [show (C (p.coeff 0) : MvPolynomial V R) = p.coeff 0 • (1 : MvPolynomial V R) by
        simp [Algebra.smul_def]]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨0, isLoopless_zero, by simp, h1⟩
    · have hC0 : (C (p.coeff 0) : MvPolynomial V R) = 0 := by
        by_contra hne
        have hinj := (@isHomogeneous_C V R _ (p.coeff 0)).inj_right hhom hne
        exact hd hinj.symm
      rw [hC0]
      exact Submodule.zero_mem _
  have hnonempty : Nonempty V := not_isEmpty_iff.mp hV
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos
  let ninv : R := algebraMap ℚ R (Fintype.card V : ℚ)⁻¹
  let xbar : MvPolynomial V R := ninv • ∑ j : V, X j
  let z : V → MvPolynomial V R := fun i ↦ X i - xbar
  have hnz_eq : ∀ i : V, z i = ninv • ∑ j : V, (X i - X j : MvPolynomial V R) := by
    intro i
    have hmul_sum : (Fintype.card V : R) • xbar = ∑ j : V, X j := by
      simp only [xbar, ninv, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul]
      have hc : (Fintype.card V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      rw [mul_inv_cancel₀ hc, map_one, one_smul]
    have hns : (Fintype.card V : R) • z i = ∑ j : V, (X i - X j : MvPolynomial V R) := by
      simp only [z, smul_sub, hmul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Nat.cast_smul_eq_nsmul]
    calc
      z i = (ninv * (Fintype.card V : R)) • z i := by
        simp only [ninv]
        rw [← map_natCast (algebraMap ℚ R), ← map_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne'), map_one, one_smul]
      _ = ninv • ((Fintype.card V : R) • z i) := mul_smul _ _ _
      _ = ninv • ∑ j : V, (X i - X j : MvPolynomial V R) := by rw [hns]
  have hz_mem : ∀ i : V, z i ∈ graphMonomialSpan V R 1 := by
    intro i
    rw [hnz_eq i]
    exact (graphMonomialSpan V R 1).smul_mem ninv
      ((graphMonomialSpan V R 1).sum_mem fun j _ ↦ X_sub_X_mem_graphMonomialSpan i j)
  have hsymhom : p ∈ TauCeti.symmetricHomogeneousSubmodule V R d :=
    TauCeti.mem_symmetricHomogeneousSubmodule.mpr ⟨hsym, hhom⟩
  rw [← TauCeti.span_psumPart_eq_symmetricHomogeneousSubmodule V R d] at hsymhom
  have hpz : p = aeval z p := htrans.eq_aeval_sub_const xbar
  have haeval_mem : aeval z p ∈ graphMonomialSpan V R d := by
    rw [← AlgHom.toLinearMap_apply (aeval z)]
    have hmap : (aeval z).toLinearMap p ∈
        Submodule.map (aeval z).toLinearMap
          (Submodule.span R (Set.range (psumPart V R : d.Partition → MvPolynomial V R))) :=
      Submodule.mem_map_of_mem hsymhom
    rw [Submodule.map_span] at hmap
    refine Submodule.span_le.mpr ?_ hmap
    rintro _ ⟨_, ⟨μ, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, AlgHom.toLinearMap_apply, psumPart]
    clear hsymhom hpz hmap hp hsym hhom htrans p
    suffices hpart : ∀ (s : Multiset ℕ),
        aeval z ((s.map (psum V R)).prod) ∈ graphMonomialSpan V R s.sum by
      simpa only [μ.parts_sum] using hpart μ.parts
    intro s
    induction s using Multiset.induction_on with
    | empty => simpa using one_mem_graphMonomialSpan V R
    | cons k s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Multiset.sum_cons]
      refine mul_mem_graphMonomialSpan ?_ ih
      rw [psum, map_sum]
      exact (graphMonomialSpan V R k).sum_mem fun i _ ↦ by
        rw [map_pow, aeval_X]
        exact pow_mem_graphMonomialSpan (hz_mem i) k
  rw [← hpz] at haeval_mem
  have hrey : reynoldsAvg V R p = p := reynoldsAvg_of_isSymmetric hsym
  rw [← hrey]
  have hmap_rey : reynoldsAvg V R p ∈
      Submodule.map (reynoldsAvg V R) (graphMonomialSpan V R d) :=
    Submodule.mem_map_of_mem haeval_mem
  rw [graphMonomialSpan, Submodule.map_span] at hmap_rey
  refine Submodule.span_le.mpr ?_ hmap_rey
  rintro _ ⟨_, ⟨G, hG_loop, hG_deg, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, reynoldsAvg, LinearMap.smul_apply, LinearMap.sum_apply]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨G, hG_loop, hG_deg, ?_⟩)
  simp [symmGraphMonomial_def]

end PSTSpan

/-! ### 5. Positive and separating `n = 2` witnesses -/

section Witnesses

/-- Positive `n = 2` witness: the symmetrized single-edge square-graph monomial
`symmSquareGraphMonomial (Fin 2) ℝ (Finsupp.single s(0, 1) 1)` equals `2 * (X 0 - X 1) ^ 2`
and belongs to both `squareGraphCone (Fin 2) ℝ` and `pstSubmodule (Fin 2) ℝ 2`. -/
theorem symmSquareGraphMonomial_two_mem_squareGraphCone :
    let H₀ : Sym2 (Fin 2) →₀ ℕ := Finsupp.single s(0, 1) 1
    symmSquareGraphMonomial (Fin 2) ℝ H₀ = 2 * (X 0 - X 1 : MvPolynomial (Fin 2) ℝ) ^ 2 ∧
      symmSquareGraphMonomial (Fin 2) ℝ H₀ ∈ squareGraphCone (Fin 2) ℝ ∧
      symmSquareGraphMonomial (Fin 2) ℝ H₀ ∈ pstSubmodule (Fin 2) ℝ 2 := by
  let H₀ : Sym2 (Fin 2) →₀ ℕ := Finsupp.single s(0, 1) 1
  have hsymm : symmSquareGraphMonomial (Fin 2) ℝ H₀ =
      2 * (X 0 - X 1 : MvPolynomial (Fin 2) ℝ) ^ 2 := by
    rw [symmSquareGraphMonomial_def]
    have hperm : (Finset.univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [hperm, Finset.sum_pair (by decide)]
    simp only [H₀, Equiv.Perm.coe_one, rename_id, squareGraphMonomial_single, pow_one,
      diffSq_mk, map_pow, map_sub, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
    simp only [AlgHom.id_apply]
    ring
  have hloop : IsLoopless H₀ := (isLoopless_single_iff (0 : Fin 2) 1 1).mpr (Or.inr (by decide))
  have hcone : symmSquareGraphMonomial (Fin 2) ℝ H₀ ∈ squareGraphCone (Fin 2) ℝ :=
    symmSquareGraphMonomial_mem_squareGraphCone hloop
  have hpst : symmSquareGraphMonomial (Fin 2) ℝ H₀ ∈ pstSubmodule (Fin 2) ℝ 2 := by
    refine mem_pstSubmodule_iff.mpr
      ⟨isSymmetric_symmSquareGraphMonomial H₀, ?_,
        isTranslationInvariant_symmSquareGraphMonomial H₀⟩
    simpa [H₀] using isHomogeneous_symmSquareGraphMonomial (R := ℝ) H₀
  exact ⟨hsymm, hcone, hpst⟩

/-- Separating sharpness witness: `X 0 ^ 2 + X 1 ^ 2` is symmetric and homogeneous of degree `2`
in `Fin 2`, yet fails translation invariance and hence does not belong to
`pstSubmodule (Fin 2) ℚ 2`. -/
theorem X_zero_sq_add_X_one_sq_not_mem_pstSubmodule :
    let p : MvPolynomial (Fin 2) ℚ := X 0 ^ 2 + X 1 ^ 2
    p.IsSymmetric ∧ p.IsHomogeneous 2 ∧ p ∉ pstSubmodule (Fin 2) ℚ 2 := by
  let p : MvPolynomial (Fin 2) ℚ := X 0 ^ 2 + X 1 ^ 2
  have hsym : p.IsSymmetric := by
    intro σ
    have hperm : ∀ τ : Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
    rcases hperm σ with rfl | rfl
    · simp
    · simp only [p, map_add, map_pow, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
        add_comm]
  have hhom : p.IsHomogeneous 2 :=
    (isHomogeneous_X_pow (R := ℚ) 0 2).add (isHomogeneous_X_pow (R := ℚ) 1 2)
  have hnot : p ∉ pstSubmodule (Fin 2) ℚ 2 := by
    intro hp
    have htrans := (mem_pstSubmodule_iff.mp hp).2.2
    have hev := htrans.aeval_add_const (fun _ : Fin 2 ↦ (0 : ℚ)) (1 : ℚ)
    simp [p] at hev
  exact ⟨hsym, hhom, hnot⟩

/-- Separating non-cone witness: `-symmSquareGraphMonomial (Fin 2) ℝ (Finsupp.single s(0, 1) 1)`
lies in `pstSubmodule (Fin 2) ℝ 2` but evaluates to `-2 < 0` at `(0, 1)` and hence does not belong
to `squareGraphCone (Fin 2) ℝ`. -/
theorem neg_symmSquareGraphMonomial_not_mem_squareGraphCone :
    let H₀ : Sym2 (Fin 2) →₀ ℕ := Finsupp.single s(0, 1) 1
    (-symmSquareGraphMonomial (Fin 2) ℝ H₀) ∈ pstSubmodule (Fin 2) ℝ 2 ∧
      (-symmSquareGraphMonomial (Fin 2) ℝ H₀) ∉ squareGraphCone (Fin 2) ℝ := by
  let H₀ : Sym2 (Fin 2) →₀ ℕ := Finsupp.single s(0, 1) 1
  have hmem : (-symmSquareGraphMonomial (Fin 2) ℝ H₀) ∈ pstSubmodule (Fin 2) ℝ 2 :=
    (pstSubmodule (Fin 2) ℝ 2).neg_mem symmSquareGraphMonomial_two_mem_squareGraphCone.2.2
  have hnot : (-symmSquareGraphMonomial (Fin 2) ℝ H₀) ∉ squareGraphCone (Fin 2) ℝ := by
    intro hcone
    have hnonneg := eval_nonneg_of_mem_squareGraphCone hcone (fun i : Fin 2 ↦ (i : ℝ))
    rw [symmSquareGraphMonomial_two_mem_squareGraphCone.1] at hnonneg
    simp only [map_neg, map_mul, map_ofNat, map_pow, map_sub, eval_X] at hnonneg
    norm_num at hnonneg
  exact ⟨hmem, hnot⟩

end Witnesses

end MvPolynomial
