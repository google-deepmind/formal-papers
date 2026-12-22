module

public import PaperLib.Combinatorics.PermutationPattern.MeshPattern.Defs
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# Univariate and Joint Mesh Pattern Distributions and Generating Polynomials

Univariate and bivariate occurrence distributions (`meshCountDist`, `jointMeshCount`) of mesh
patterns across all symmetric groups `Equiv.Perm (Fin n)`, together with Wilf-equivalence
(`IsWilfEquivalent`), equidistribution (`IsEquidistributed`), joint equidistribution
(`IsJointEquidistributed`), pair joint-distribution equality (`SameJointDist`), their marginal
hierarchy, bijective and involutive transfer criteria, and the canonical bivariate and univariate
occurrence generating polynomials (`jointGenPoly`, `univarGenPoly`, `evalYOne`) in
`MvPolynomial (Fin 2) ℤ` and `Polynomial ℤ`.

## Main declarations

- `Combinatorics.MeshPattern.meshCountDist`, `Combinatorics.MeshPattern.jointMeshCount`,
  `Combinatorics.MeshPattern.sum_jointMeshCount_eq_meshCountDist`.
- `Combinatorics.MeshPattern.IsWilfEquivalent`, `Combinatorics.MeshPattern.IsEquidistributed`,
  `Combinatorics.MeshPattern.IsJointEquidistributed`, `Combinatorics.MeshPattern.SameJointDist`,
  `Combinatorics.MeshPattern.IsJointEquidistributed.isEquidistributed`,
  `Combinatorics.MeshPattern.IsEquidistributed.isWilfEquivalent`.
- `Combinatorics.MeshPattern.sameJointDist_of_equiv`,
  `Combinatorics.MeshPattern.isJointEquidistributed_of_equiv`,
  `Combinatorics.MeshPattern.isJointEquidistributed_of_involutive`,
  `Combinatorics.MeshPattern.isEquidistributed_of_equiv`,
  `Combinatorics.MeshPattern.isWilfEquivalent_of_equiv`.
- `Combinatorics.MeshPattern.jointGenPoly`, `Combinatorics.MeshPattern.univarGenPoly`,
  `Combinatorics.MeshPattern.evalYOne`, `Combinatorics.MeshPattern.coeff_jointGenPoly`,
  `Combinatorics.MeshPattern.coeff_univarGenPoly`,
  `Combinatorics.MeshPattern.jointGenPoly_eq_sum_range`,
  `Combinatorics.MeshPattern.univarGenPoly_eq_sum_range`,
  `Combinatorics.MeshPattern.evalYOne_jointGenPoly`.

## References

* Shuzhen Lv, Philip B. Zhang, *Joint equidistributions of mesh patterns 123 and 321 with
  symmetric and minus-antipodal shadings*, arXiv:2501.00357 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace Combinatorics.MeshPattern

/-! ### Univariate and joint mesh pattern distributions -/

section Distributions

/-- Number of permutations `ω ∈ S_n` containing `k` occurrences of `p`. -/
@[expose] def meshCountDist (n : ℕ) (p : MeshPattern) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.meshCount p = k).card

theorem meshCountDist_def (n : ℕ) (p : MeshPattern) (k : ℕ) :
    meshCountDist n p k =
      (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.meshCount p = k).card := rfl

/-- Number of permutations `ω ∈ S_n` with `k` occurrences of `p` and `ℓ` occurrences of `q`. -/
@[expose] def jointMeshCount (n : ℕ) (p q : MeshPattern) (k ℓ : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.meshCount p = k ∧ ω.meshCount q = ℓ).card

theorem jointMeshCount_def (n : ℕ) (p q : MeshPattern) (k ℓ : ℕ) :
    jointMeshCount n p q k ℓ =
      (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
        ω.meshCount p = k ∧ ω.meshCount q = ℓ).card := rfl

/-- At `k = 0`, `meshCountDist n p 0` counts the `p`-avoiding permutations in `S_n`. -/
@[simp, grind =] theorem meshCountDist_zero_eq_card_avoidsMesh (n : ℕ) (p : MeshPattern) :
    meshCountDist n p 0 =
      (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsMesh p).card := by
  simp only [meshCountDist_def, Equiv.Perm.meshCount_eq_zero_iff]

/-- Swapping both `(p, q)` and `(k, ℓ)` leaves `jointMeshCount` unchanged. -/
theorem jointMeshCount_swap (n : ℕ) (p q : MeshPattern) (k ℓ : ℕ) :
    jointMeshCount n p q k ℓ = jointMeshCount n q p ℓ k := by
  simp only [jointMeshCount_def, and_comm]

/-- Marginal summation over `0 ≤ ℓ ≤ B` (`n.choose q.pattern.size ≤ B`) recovers
`meshCountDist`. -/
theorem sum_jointMeshCount_eq_meshCountDist_of_le (n : ℕ) (p q : MeshPattern) (k : ℕ)
    {B : ℕ} (hB : n.choose q.pattern.size ≤ B) :
    ∑ ℓ ∈ Finset.range (B + 1), jointMeshCount n p q k ℓ = meshCountDist n p k := by
  let S : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.meshCount p = k
  have hS : S.card = ∑ ℓ ∈ Finset.range (B + 1), (S.filter fun ω ↦ ω.meshCount q = ℓ).card :=
    Finset.card_eq_sum_card_fiberwise fun ω _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((ω.meshCount_le_choose q).trans hB))
  rw [meshCountDist_def, show (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
    ω.meshCount p = k) = S from rfl, hS]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [jointMeshCount_def, Finset.filter_filter]

/-- Summing `jointMeshCount n p q k ℓ` over `0 ≤ ℓ ≤ n.choose q.pattern.size` gives
`meshCountDist n p k`. -/
theorem sum_jointMeshCount_eq_meshCountDist (n : ℕ) (p q : MeshPattern) (k : ℕ) :
    ∑ ℓ ∈ Finset.range (n.choose q.pattern.size + 1), jointMeshCount n p q k ℓ =
      meshCountDist n p k :=
  sum_jointMeshCount_eq_meshCountDist_of_le n p q k le_rfl

/-- Mesh patterns `p` and `q` are Wilf-equivalent (`p ~ q`) when `meshCountDist n p 0 =
meshCountDist n q 0` for all `n : ℕ`. -/
def IsWilfEquivalent (p q : MeshPattern) : Prop :=
  ∀ n : ℕ, meshCountDist n p 0 = meshCountDist n q 0

theorem isWilfEquivalent_def (p q : MeshPattern) :
    IsWilfEquivalent p q ↔ ∀ n : ℕ, meshCountDist n p 0 = meshCountDist n q 0 := Iff.rfl

/-- Mesh Wilf-equivalence holds iff `p` and `q` have equally many avoiding permutations in
`S_n`. -/
theorem isWilfEquivalent_iff_avoidsMesh (p q : MeshPattern) :
    IsWilfEquivalent p q ↔
      ∀ n : ℕ,
        (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsMesh p).card =
          (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsMesh q).card := by
  simp only [isWilfEquivalent_def, meshCountDist_zero_eq_card_avoidsMesh]

/-- Mesh Wilf-equivalence on `classical` patterns coincides with
`PatternPerm.IsWilfEquivalent`. -/
@[simp, grind =] theorem isWilfEquivalent_classical_iff (σ τ : PatternPerm) :
    IsWilfEquivalent (classical σ) (classical τ) ↔ σ.IsWilfEquivalent τ := by
  simp only [isWilfEquivalent_iff_avoidsMesh, PatternPerm.isWilfEquivalent_def,
    Equiv.Perm.avoidsMesh_classical_iff]

@[refl] theorem IsWilfEquivalent.refl (p : MeshPattern) : IsWilfEquivalent p p := fun _ ↦ rfl

@[symm] theorem IsWilfEquivalent.symm {p q : MeshPattern} (h : IsWilfEquivalent p q) :
    IsWilfEquivalent q p := fun n ↦ (h n).symm

@[trans] theorem IsWilfEquivalent.trans {p q r : MeshPattern} (h1 : IsWilfEquivalent p q)
    (h2 : IsWilfEquivalent q r) : IsWilfEquivalent p r := fun n ↦ (h1 n).trans (h2 n)

/-- Mesh patterns `p` and `q` are equidistributed (`p ~_d q`) when `meshCountDist n p k =
meshCountDist n q k` for all `n, k : ℕ`. -/
def IsEquidistributed (p q : MeshPattern) : Prop :=
  ∀ n k : ℕ, meshCountDist n p k = meshCountDist n q k

theorem isEquidistributed_def (p q : MeshPattern) :
    IsEquidistributed p q ↔ ∀ n k : ℕ, meshCountDist n p k = meshCountDist n q k := Iff.rfl

@[refl] theorem IsEquidistributed.refl (p : MeshPattern) : IsEquidistributed p p := fun _ _ ↦ rfl

@[symm] theorem IsEquidistributed.symm {p q : MeshPattern} (h : IsEquidistributed p q) :
    IsEquidistributed q p := fun n k ↦ (h n k).symm

@[trans] theorem IsEquidistributed.trans {p q r : MeshPattern} (h1 : IsEquidistributed p q)
    (h2 : IsEquidistributed q r) : IsEquidistributed p r := fun n k ↦ (h1 n k).trans (h2 n k)

/-- Equidistributed mesh patterns are Wilf-equivalent. -/
theorem IsEquidistributed.isWilfEquivalent {p q : MeshPattern} (h : IsEquidistributed p q) :
    IsWilfEquivalent p q := fun n ↦ h n 0

/-- Mesh patterns `p` and `q` are jointly equidistributed (`p ~_{jd} q`) when `(meshCount p,
meshCount q)` is symmetrically distributed on `S_n` for every `n : ℕ`. -/
def IsJointEquidistributed (p q : MeshPattern) : Prop :=
  ∀ n k ℓ : ℕ, jointMeshCount n p q k ℓ = jointMeshCount n p q ℓ k

theorem isJointEquidistributed_def (p q : MeshPattern) :
    IsJointEquidistributed p q ↔
      ∀ n k ℓ : ℕ, jointMeshCount n p q k ℓ = jointMeshCount n p q ℓ k := Iff.rfl

@[refl] theorem IsJointEquidistributed.refl (p : MeshPattern) : IsJointEquidistributed p p := by
  intro n k ℓ
  by_cases h : k = ℓ
  · subst h; rfl
  · have hemp₁ : (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
        ω.meshCount p = k ∧ ω.meshCount p = ℓ) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ ⟨h1, h2⟩ ↦ h (h1.symm.trans h2)
    have hemp₂ : (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
        ω.meshCount p = ℓ ∧ ω.meshCount p = k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ ⟨h1, h2⟩ ↦ h (h2.symm.trans h1)
    rw [jointMeshCount_def, jointMeshCount_def, hemp₁, hemp₂]

@[symm] theorem IsJointEquidistributed.symm {p q : MeshPattern} (h : IsJointEquidistributed p q) :
    IsJointEquidistributed q p := fun n k ℓ ↦ by
  rw [jointMeshCount_swap n q p k ℓ, h n ℓ k, jointMeshCount_swap n p q k ℓ]

/-- Jointly equidistributed mesh patterns are equidistributed. -/
theorem IsJointEquidistributed.isEquidistributed {p q : MeshPattern}
    (h : IsJointEquidistributed p q) : IsEquidistributed p q := fun n k ↦ by
  let B : ℕ := max (n.choose p.pattern.size) (n.choose q.pattern.size)
  rw [← sum_jointMeshCount_eq_meshCountDist_of_le n p q k (le_max_right _ _),
      ← sum_jointMeshCount_eq_meshCountDist_of_le n q p k (le_max_left _ _)]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [h n k ℓ, jointMeshCount_swap]

/-- Jointly equidistributed mesh patterns are Wilf-equivalent. -/
theorem IsJointEquidistributed.isWilfEquivalent {p q : MeshPattern}
    (h : IsJointEquidistributed p q) : IsWilfEquivalent p q :=
  h.isEquidistributed.isWilfEquivalent

/-- Ordered pairs `(p₁, p₂)` and `(q₁, q₂)` of mesh patterns have the same joint distribution on
`S_n` for every `n : ℕ`. -/
def SameJointDist (p₁ p₂ q₁ q₂ : MeshPattern) : Prop :=
  ∀ n k ℓ : ℕ, jointMeshCount n p₁ p₂ k ℓ = jointMeshCount n q₁ q₂ k ℓ

theorem sameJointDist_def (p₁ p₂ q₁ q₂ : MeshPattern) :
    SameJointDist p₁ p₂ q₁ q₂ ↔
      ∀ n k ℓ : ℕ, jointMeshCount n p₁ p₂ k ℓ = jointMeshCount n q₁ q₂ k ℓ := Iff.rfl

theorem SameJointDist.refl (p₁ p₂ : MeshPattern) : SameJointDist p₁ p₂ p₁ p₂ := fun _ _ _ ↦ rfl

theorem SameJointDist.symm {p₁ p₂ q₁ q₂ : MeshPattern} (h : SameJointDist p₁ p₂ q₁ q₂) :
    SameJointDist q₁ q₂ p₁ p₂ := fun n k ℓ ↦ (h n k ℓ).symm

theorem SameJointDist.trans {p₁ p₂ q₁ q₂ r₁ r₂ : MeshPattern} (h1 : SameJointDist p₁ p₂ q₁ q₂)
    (h2 : SameJointDist q₁ q₂ r₁ r₂) : SameJointDist p₁ p₂ r₁ r₂ :=
  fun n k ℓ ↦ (h1 n k ℓ).trans (h2 n k ℓ)

/-- Swapping both pairs preserves `SameJointDist`. -/
theorem SameJointDist.comm_both {p₁ p₂ q₁ q₂ : MeshPattern} (h : SameJointDist p₁ p₂ q₁ q₂) :
    SameJointDist p₂ p₁ q₂ q₁ := fun n k ℓ ↦ by
  rw [jointMeshCount_swap n p₂ p₁ k ℓ, jointMeshCount_swap n q₂ q₁ k ℓ]; exact h n ℓ k

/-- Pairs with the same joint distribution satisfy `IsJointEquidistributed` simultaneously. -/
theorem SameJointDist.isJointEquidistributed_iff {p₁ p₂ q₁ q₂ : MeshPattern}
    (h : SameJointDist p₁ p₂ q₁ q₂) :
    IsJointEquidistributed p₁ p₂ ↔ IsJointEquidistributed q₁ q₂ :=
  ⟨fun hp n k ℓ ↦ by rw [← h n k ℓ, hp n k ℓ, h n ℓ k],
   fun hq n k ℓ ↦ by rw [h n k ℓ, hq n k ℓ, ← h n ℓ k]⟩

/-- Equality of joint distributions implies equidistribution of the first components. -/
theorem SameJointDist.isEquidistributed_fst {p₁ p₂ q₁ q₂ : MeshPattern}
    (h : SameJointDist p₁ p₂ q₁ q₂) : IsEquidistributed p₁ q₁ := fun n k ↦ by
  let B : ℕ := max (n.choose p₂.pattern.size) (n.choose q₂.pattern.size)
  rw [← sum_jointMeshCount_eq_meshCountDist_of_le n p₁ p₂ k (le_max_left _ _),
      ← sum_jointMeshCount_eq_meshCountDist_of_le n q₁ q₂ k (le_max_right _ _)]
  exact Finset.sum_congr rfl fun ℓ _ ↦ h n k ℓ

/-- Equality of joint distributions implies equidistribution of the second components. -/
theorem SameJointDist.isEquidistributed_snd {p₁ p₂ q₁ q₂ : MeshPattern}
    (h : SameJointDist p₁ p₂ q₁ q₂) : IsEquidistributed p₂ q₂ := h.comm_both.isEquidistributed_fst

/-- Under `p₁ ~_{jd} p₂`, `SameJointDist p₁ p₂ q₁ q₂` implies `SameJointDist p₁ p₂ q₂ q₁`. -/
theorem SameJointDist.swap_of_isJointEquidistributed {p₁ p₂ q₁ q₂ : MeshPattern}
    (h : SameJointDist p₁ p₂ q₁ q₂) (hjd : IsJointEquidistributed p₁ p₂) :
    SameJointDist p₁ p₂ q₂ q₁ := fun n k ℓ ↦ by rw [hjd n k ℓ, h n ℓ k, jointMeshCount_swap]

/-- If `(p₁, p₂)` has the same joint distribution as `(p₂, p₁)`, then `p₁ ~_{jd} p₂`. -/
theorem isJointEquidistributed_of_sameJointDist_swap {p₁ p₂ : MeshPattern}
    (h : SameJointDist p₁ p₂ p₂ p₁) : IsJointEquidistributed p₁ p₂ := fun n k ℓ ↦ by
  rw [h n k ℓ, jointMeshCount_swap]

/-- `(p₁, p₂)` has the same joint distribution as `(p₂, p₁)` iff `p₁ ~_{jd} p₂`. -/
theorem sameJointDist_swap_iff_isJointEquidistributed {p₁ p₂ : MeshPattern} :
    SameJointDist p₁ p₂ p₂ p₁ ↔ IsJointEquidistributed p₁ p₂ :=
  ⟨isJointEquidistributed_of_sameJointDist_swap,
   fun h n k ℓ ↦ by rw [h n k ℓ, jointMeshCount_swap]⟩

/-- Bijective criterion for `SameJointDist` via levelwise bijections `e n : S_n ≃ S_n`. -/
theorem sameJointDist_of_equiv {p₁ p₂ q₁ q₂ : MeshPattern}
    (e : ∀ n : ℕ, Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n))
    (he₁ : ∀ (n : ℕ) (ω : Equiv.Perm (Fin n)), (e n ω).meshCount q₁ = ω.meshCount p₁)
    (he₂ : ∀ (n : ℕ) (ω : Equiv.Perm (Fin n)), (e n ω).meshCount q₂ = ω.meshCount p₂) :
    SameJointDist p₁ p₂ q₁ q₂ := fun n k ℓ ↦ by
  rw [jointMeshCount_def, jointMeshCount_def, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr ((e n).subtypeEquiv fun ω ↦ by rw [he₁ n ω, he₂ n ω])

/-- Bijective criterion for `IsJointEquidistributed` via levelwise bijections
`e n : S_n ≃ S_n`. -/
theorem isJointEquidistributed_of_equiv {p q : MeshPattern}
    (e : ∀ n : ℕ, Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n))
    (he₁ : ∀ (n : ℕ) (ω : Equiv.Perm (Fin n)), (e n ω).meshCount q = ω.meshCount p)
    (he₂ : ∀ (n : ℕ) (ω : Equiv.Perm (Fin n)), (e n ω).meshCount p = ω.meshCount q) :
    IsJointEquidistributed p q :=
  isJointEquidistributed_of_sameJointDist_swap (sameJointDist_of_equiv e he₁ he₂)

/-- Involution criterion for `IsJointEquidistributed`: involutions `f n : S_n → S_n` sending
`meshCount p` to `meshCount q` exchange both counts and witness `p ~_{jd} q`. -/
theorem isJointEquidistributed_of_involutive {p q : MeshPattern}
    (f : ∀ n : ℕ, Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
    (hinv : ∀ n : ℕ, Function.Involutive (f n))
    (hcount : ∀ (n : ℕ) (ω : Equiv.Perm (Fin n)), (f n ω).meshCount q = ω.meshCount p) :
    IsJointEquidistributed p q :=
  isJointEquidistributed_of_equiv (fun n ↦ (hinv n).toPerm) hcount fun n ω ↦ by
    have h := hcount n (f n ω); rw [hinv n ω] at h; exact h.symm

/-- Bijective criterion for `IsEquidistributed` via levelwise bijections `e n : S_n ≃ S_n`. -/
theorem isEquidistributed_of_equiv {p q : MeshPattern}
    (e : ∀ n : ℕ, Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n))
    (he : ∀ (n : ℕ) (ω : Equiv.Perm (Fin n)), (e n ω).meshCount q = ω.meshCount p) :
    IsEquidistributed p q := fun n k ↦ by
  rw [meshCountDist_def, meshCountDist_def, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr ((e n).subtypeEquiv fun ω ↦ by rw [he n ω])

/-- Bijective criterion for `IsWilfEquivalent` via avoiding-fiber bijections. -/
theorem isWilfEquivalent_of_equiv {p q : MeshPattern}
    (e : ∀ n : ℕ,
      {ω : Equiv.Perm (Fin n) // ω.AvoidsMesh p} ≃
        {ω : Equiv.Perm (Fin n) // ω.AvoidsMesh q}) :
    IsWilfEquivalent p q :=
  (isWilfEquivalent_iff_avoidsMesh p q).mpr fun n ↦ by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]; exact Fintype.card_congr (e n)

end Distributions

/-! ### Bivariate and univariate occurrence generating polynomials -/

section GeneratingPolynomials

/-- Bivariate occurrence generating polynomial `∑_{ω ∈ S_n} x^{occ_p(ω)} y^{occ_q(ω)}` in
`MvPolynomial (Fin 2) ℤ` (`X 0 = x`, `X 1 = y`). -/
noncomputable def jointGenPoly (p q : MeshPattern) (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ ω : Equiv.Perm (Fin n),
    MvPolynomial.X 0 ^ (ω.meshCount p) * MvPolynomial.X 1 ^ (ω.meshCount q)

theorem jointGenPoly_def (p q : MeshPattern) (n : ℕ) :
    jointGenPoly p q n =
      ∑ ω : Equiv.Perm (Fin n),
        MvPolynomial.X 0 ^ (ω.meshCount p) * MvPolynomial.X 1 ^ (ω.meshCount q) := by rfl

/-- Univariate occurrence generating polynomial `∑_{ω ∈ S_n} x^{occ_p(ω)}` in `Polynomial ℤ`. -/
noncomputable def univarGenPoly (p : MeshPattern) (n : ℕ) : Polynomial ℤ :=
  ∑ ω : Equiv.Perm (Fin n), Polynomial.X ^ (ω.meshCount p)

theorem univarGenPoly_def (p : MeshPattern) (n : ℕ) :
    univarGenPoly p n = ∑ ω : Equiv.Perm (Fin n), Polynomial.X ^ (ω.meshCount p) := by rfl

private lemma single_zero_add_single_one_eq_iff (k ℓ : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.single 0 k + Finsupp.single 1 ℓ = d ↔ k = d 0 ∧ ℓ = d 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hk, hℓ⟩ ↦ ?_⟩
  · subst h; simp
  · subst hk; subst hℓ; ext i; fin_cases i <;> simp

private lemma coeff_C_mul_X_pow_mul_X_pow (a : ℤ) (k ℓ : ℕ) (d : Fin 2 →₀ ℕ) :
    ((MvPolynomial.C a * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ ℓ :
      MvPolynomial (Fin 2) ℤ)).coeff d =
      if k = d 0 ∧ ℓ = d 1 then a else 0 := by
  rw [MvPolynomial.C_mul_X_pow_eq_monomial, ← MvPolynomial.monomial_add_single,
      MvPolynomial.coeff_monomial]
  simp only [eq_comm (a := d), single_zero_add_single_one_eq_iff]

private lemma coeff_X_pow_mul_X_pow (k ℓ : ℕ) (d : Fin 2 →₀ ℕ) :
    ((MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ ℓ : MvPolynomial (Fin 2) ℤ)).coeff d =
      if k = d 0 ∧ ℓ = d 1 then 1 else 0 := by
  simpa only [map_one, one_mul] using coeff_C_mul_X_pow_mul_X_pow 1 k ℓ d

/-- Exact coefficient extraction for `jointGenPoly`: the coefficient at bidegree `d` equals
`jointMeshCount n p q (d 0) (d 1)`. -/
@[simp, grind =] theorem coeff_jointGenPoly (p q : MeshPattern) (n : ℕ) (d : Fin 2 →₀ ℕ) :
    (jointGenPoly p q n).coeff d = (jointMeshCount n p q (d 0) (d 1) : ℤ) := by
  rw [jointGenPoly_def, MvPolynomial.coeff_sum]
  simp_rw [coeff_X_pow_mul_X_pow]
  rw [Finset.sum_boole, jointMeshCount_def]

/-- Coefficient of `x^k y^ℓ` (`Finsupp.single 0 k + Finsupp.single 1 ℓ`) in `jointGenPoly`. -/
@[grind =] theorem coeff_single_add_jointGenPoly (p q : MeshPattern) (n k ℓ : ℕ) :
    (jointGenPoly p q n).coeff (Finsupp.single 0 k + Finsupp.single 1 ℓ) =
      (jointMeshCount n p q k ℓ : ℤ) := by
  simp

/-- Exact coefficient extraction for `univarGenPoly`: the degree-`k` coefficient equals
`meshCountDist n p k`. -/
@[simp, grind =] theorem coeff_univarGenPoly (p : MeshPattern) (n k : ℕ) :
    (univarGenPoly p n).coeff k = (meshCountDist n p k : ℤ) := by
  rw [univarGenPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow, @eq_comm _ k]
  rw [Finset.sum_boole, meshCountDist_def]

/-- Support-bounded double-sum expansion of `jointGenPoly`: when every `ω ∈ S_n` satisfies
`ω.meshCount p < M ∧ ω.meshCount q < M`, `jointGenPoly` equals the `M × M` double sum weighted by
`jointMeshCount`. -/
theorem jointGenPoly_eq_sum_range (p q : MeshPattern) {n M : ℕ}
    (hM : ∀ ω : Equiv.Perm (Fin n), ω.meshCount p < M ∧ ω.meshCount q < M) :
    jointGenPoly p q n =
      ∑ k ∈ Finset.range M, ∑ ℓ ∈ Finset.range M,
        MvPolynomial.C (jointMeshCount n p q k ℓ : ℤ) *
          MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ ℓ := by
  ext d
  rw [coeff_jointGenPoly, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, coeff_C_mul_X_pow_mul_X_pow]
  have hinner : ∀ k : ℕ,
      (∑ ℓ ∈ Finset.range M,
        if k = d 0 ∧ ℓ = d 1 then (jointMeshCount n p q k ℓ : ℤ) else 0) =
      if k = d 0 then (if d 1 < M then (jointMeshCount n p q k (d 1) : ℤ) else 0) else 0 :=
    fun k ↦ by by_cases hk : k = d 0 <;> simp [hk, Finset.mem_range]
  simp_rw [hinner]
  by_cases hd0 : d 0 < M
  · by_cases hd1 : d 1 < M
    · simp [hd0, hd1, Finset.mem_range]
    · simp only [Finset.sum_ite_eq', Finset.mem_range, hd0, ↓reduceIte, hd1]
      have hemp : (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
          ω.meshCount p = d 0 ∧ ω.meshCount q = d 1) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun ω _ hω ↦ hd1 (hω.2 ▸ (hM ω).2)
      simp [jointMeshCount_def, hemp]
  · simp only [Finset.sum_ite_eq', Finset.mem_range, hd0, ↓reduceIte]
    have hemp : (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
        ω.meshCount p = d 0 ∧ ω.meshCount q = d 1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun ω _ hω ↦ hd0 (hω.1 ▸ (hM ω).1)
    simp [jointMeshCount_def, hemp]

/-- Support-bounded single-sum expansion of `univarGenPoly`: when every `ω ∈ S_n` satisfies
`ω.meshCount p < M`, `univarGenPoly` equals the sum over `k ∈ Finset.range M` weighted by
`meshCountDist`. -/
theorem univarGenPoly_eq_sum_range (p : MeshPattern) {n M : ℕ}
    (hM : ∀ ω : Equiv.Perm (Fin n), ω.meshCount p < M) :
    univarGenPoly p n =
      ∑ k ∈ Finset.range M, Polynomial.C (meshCountDist n p k : ℤ) * Polynomial.X ^ k := by
  ext k
  rw [coeff_univarGenPoly, Polynomial.finsetSum_coeff]
  by_cases hk : k < M
  · simp [hk, Finset.mem_range]
  · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range, hk, ↓reduceIte]
    have hemp : (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.meshCount p = k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun ω _ hω ↦ hk (hω ▸ hM ω)
    simp [meshCountDist_def, hemp]

/-- Ring homomorphism `ℤ[x, y] →+* ℤ[x]` specializing `x = X 0 ↦ X` and `y = X 1 ↦ 1`. -/
noncomputable def evalYOne : MvPolynomial (Fin 2) ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom Polynomial.C (Fin.cases Polynomial.X (fun _ ↦ 1))

theorem evalYOne_def :
    evalYOne = MvPolynomial.eval₂Hom Polynomial.C (Fin.cases Polynomial.X (fun _ ↦ 1)) := by rfl

@[grind =] theorem evalYOne_C (c : ℤ) : evalYOne (MvPolynomial.C c) = Polynomial.C c := by
  simp [evalYOne_def]

@[simp, grind =] theorem evalYOne_X_zero : evalYOne (MvPolynomial.X 0) = Polynomial.X := by
  simp [evalYOne_def]

@[simp, grind =] theorem evalYOne_X_one : evalYOne (MvPolynomial.X 1) = 1 := by
  simp only [evalYOne_def, MvPolynomial.eval₂Hom_X']; rfl

/-- Specializing `y = 1` in `jointGenPoly p q n` unconditionally recovers `univarGenPoly p n` for
all `p, q` and `n : ℕ`. -/
@[simp, grind =] theorem evalYOne_jointGenPoly (p q : MeshPattern) (n : ℕ) :
    evalYOne (jointGenPoly p q n) = univarGenPoly p n := by
  rw [jointGenPoly_def, univarGenPoly_def, map_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp

/-- Pairs `(p₁, p₂)` and `(q₁, q₂)` share `SameJointDist` iff their bivariate generating
polynomials agree for every `n : ℕ`. -/
theorem sameJointDist_iff_jointGenPoly_eq {p₁ p₂ q₁ q₂ : MeshPattern} :
    SameJointDist p₁ p₂ q₁ q₂ ↔ ∀ n : ℕ, jointGenPoly p₁ p₂ n = jointGenPoly q₁ q₂ n := by
  refine ⟨fun h n ↦ ?_, fun h n k ℓ ↦ ?_⟩
  · ext d; simp [h n (d 0) (d 1)]
  · have hc := congrArg (fun f : MvPolynomial (Fin 2) ℤ ↦
      f.coeff (Finsupp.single 0 k + Finsupp.single 1 ℓ)) (h n)
    rwa [coeff_single_add_jointGenPoly, coeff_single_add_jointGenPoly, Nat.cast_inj] at hc

/-- Pairs sharing `SameJointDist` have identical `jointGenPoly` for all `n : ℕ`. -/
theorem jointGenPoly_eq_of_sameJointDist {p₁ p₂ q₁ q₂ : MeshPattern}
    (h : SameJointDist p₁ p₂ q₁ q₂) (n : ℕ) :
    jointGenPoly p₁ p₂ n = jointGenPoly q₁ q₂ n :=
  sameJointDist_iff_jointGenPoly_eq.mp h n

/-- `p` and `q` are jointly equidistributed iff `jointGenPoly p q n = jointGenPoly q p n` for all
`n : ℕ`. -/
theorem isJointEquidistributed_iff_jointGenPoly_comm {p q : MeshPattern} :
    IsJointEquidistributed p q ↔ ∀ n : ℕ, jointGenPoly p q n = jointGenPoly q p n :=
  sameJointDist_swap_iff_isJointEquidistributed.symm.trans sameJointDist_iff_jointGenPoly_eq

/-- Under `IsJointEquidistributed p q`, `jointGenPoly p q n = jointGenPoly q p n`. -/
theorem jointGenPoly_comm_of_isJointEquidistributed {p q : MeshPattern}
    (h : IsJointEquidistributed p q) (n : ℕ) :
    jointGenPoly p q n = jointGenPoly q p n :=
  isJointEquidistributed_iff_jointGenPoly_comm.mp h n

/-- `p` and `q` are equidistributed iff `univarGenPoly p n = univarGenPoly q n` for all
`n : ℕ`. -/
theorem isEquidistributed_iff_univarGenPoly_eq {p q : MeshPattern} :
    IsEquidistributed p q ↔ ∀ n : ℕ, univarGenPoly p n = univarGenPoly q n := by
  refine ⟨fun h n ↦ ?_, fun h n k ↦ ?_⟩
  · ext k; simp [h n k]
  · simpa using congrArg (fun f ↦ f.coeff k) (h n)

/-- Equidistributed mesh patterns have identical `univarGenPoly` for all `n : ℕ`. -/
theorem univarGenPoly_eq_of_isEquidistributed {p q : MeshPattern}
    (h : IsEquidistributed p q) (n : ℕ) :
    univarGenPoly p n = univarGenPoly q n :=
  isEquidistributed_iff_univarGenPoly_eq.mp h n

/-- At `n = 0`, `jointGenPoly p q 0 = 1`. -/
@[simp, grind =] theorem jointGenPoly_zero (p q : MeshPattern) : jointGenPoly p q 0 = 1 := by
  rw [jointGenPoly_def, Finset.univ_unique, Finset.sum_singleton]
  simp

/-- At `n = 0`, `univarGenPoly p 0 = 1`. -/
@[simp, grind =] theorem univarGenPoly_zero (p : MeshPattern) : univarGenPoly p 0 = 1 := by
  rw [univarGenPoly_def, Finset.univ_unique, Finset.sum_singleton]
  simp

/-- At `n = 1`, `jointGenPoly p q 1` reduces to the single monomial of `1 : Perm (Fin 1)`. -/
theorem jointGenPoly_one (p q : MeshPattern) :
    jointGenPoly p q 1 =
      MvPolynomial.X 0 ^ ((1 : Equiv.Perm (Fin 1)).meshCount p) *
        MvPolynomial.X 1 ^ ((1 : Equiv.Perm (Fin 1)).meshCount q) := by
  rw [jointGenPoly_def, Finset.univ_unique, Finset.sum_singleton,
      Subsingleton.elim (default : Equiv.Perm (Fin 1)) 1]

/-- When `1 < p.pattern.size` and `1 < q.pattern.size`, `jointGenPoly p q 1 = 1`. -/
theorem jointGenPoly_one_of_lt {p q : MeshPattern} (hp : 1 < p.pattern.size)
    (hq : 1 < q.pattern.size) : jointGenPoly p q 1 = 1 := by
  rw [jointGenPoly_one, Equiv.Perm.meshCount_eq_zero_of_lt p _ hp,
      Equiv.Perm.meshCount_eq_zero_of_lt q _ hq, pow_zero, pow_zero, mul_one]

/-- When `1 < p.pattern.size`, `univarGenPoly p 1 = 1`. -/
theorem univarGenPoly_one_of_lt {p : MeshPattern} (hp : 1 < p.pattern.size) :
    univarGenPoly p 1 = 1 := by
  rw [← evalYOne_jointGenPoly p p 1, jointGenPoly_one_of_lt hp hp, map_one]

/-- For patterns `p, q` of size strictly exceeding `2`, both permutations in `S_2` avoid `p` and
`q`, so `jointMeshCount 2 p q 0 0 = 2`. -/
theorem jointMeshCount_two_zero_zero_of_lt {p q : MeshPattern} (hp : 2 < p.pattern.size)
    (hq : 2 < q.pattern.size) : jointMeshCount 2 p q 0 0 = 2 := by
  rw [jointMeshCount_def, Finset.filter_true_of_mem fun ω _ ↦
    ⟨ω.meshCount_eq_zero_of_lt p hp, ω.meshCount_eq_zero_of_lt q hq⟩]
  decide

/-- When `2 < p.pattern.size` and `2 < q.pattern.size`, `jointGenPoly p q 2 = 2`. -/
theorem jointGenPoly_two_of_lt {p q : MeshPattern} (hp : 2 < p.pattern.size)
    (hq : 2 < q.pattern.size) : jointGenPoly p q 2 = 2 := by
  rw [jointGenPoly_eq_sum_range p q (M := 1) fun ω ↦
    ⟨by simp [ω.meshCount_eq_zero_of_lt p hp], by simp [ω.meshCount_eq_zero_of_lt q hq]⟩]
  simp [jointMeshCount_two_zero_zero_of_lt hp hq]

/-- When `2 < p.pattern.size`, `univarGenPoly p 2 = 2`. -/
theorem univarGenPoly_two_of_lt {p : MeshPattern} (hp : 2 < p.pattern.size) :
    univarGenPoly p 2 = 2 := by
  rw [← evalYOne_jointGenPoly p p 2, jointGenPoly_two_of_lt hp hp, map_ofNat]

end GeneratingPolynomials

/-! ### Concrete distribution and generating-polynomial witnesses -/

section ConcreteWitnesses

/-- Small-`n` benchmark on `S_3` for `jointMeshCount` of `(123, ∅)` and `(321, ∅)`. -/
theorem jointMeshCount_classical_perm123_perm321_fin3 :
    jointMeshCount 3 (classical PatternPerm.perm123) (classical PatternPerm.perm321) 1 0 = 1 ∧
      jointMeshCount 3 (classical PatternPerm.perm123) (classical PatternPerm.perm321) 0 1 = 1 ∧
      jointMeshCount 3 (classical PatternPerm.perm123) (classical PatternPerm.perm321) 0 0 = 4 ∧
      jointMeshCount 3 (classical PatternPerm.perm123) (classical PatternPerm.perm321) 1 1 = 0 :=
  by decide

/-- Exact `S_3` bivariate generating polynomial `x + y + 4` for `((123, ∅), (321, ∅))`. -/
theorem jointGenPoly_classical_perm123_perm321_three :
    jointGenPoly (classical PatternPerm.perm123) (classical PatternPerm.perm321) 3 =
      MvPolynomial.X 0 + MvPolynomial.X 1 + 4 := by
  rcases jointMeshCount_classical_perm123_perm321_fin3 with ⟨h10, h01, h00, h11⟩
  have hlt : ∀ ω : Equiv.Perm (Fin 3),
      ω.meshCount (classical PatternPerm.perm123) < 2 ∧
        ω.meshCount (classical PatternPerm.perm321) < 2 := fun ω ↦
    ⟨Nat.lt_succ_of_le ((ω.meshCount_le_choose _).trans_eq (by decide)),
     Nat.lt_succ_of_le ((ω.meshCount_le_choose _).trans_eq (by decide))⟩
  rw [jointGenPoly_eq_sum_range _ _ hlt]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one, mul_one, h00, h10, h01, h11, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, map_zero,
    map_one, map_ofNat, zero_mul, one_mul, add_zero]
  ring

end ConcreteWitnesses

end Combinatorics.MeshPattern
