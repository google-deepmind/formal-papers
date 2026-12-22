module

public import PaperLib.RingTheory.Gorenstein.TracePairing
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.Matrix.Minor

import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Graded Macaulay Socle Ideals and Cramer Minor Kernel Extraction

This module develops graded Macaulay socle ideals (`MvPolynomial.gradedSoclePiece`,
`MvPolynomial.gradedSocleIdeal`) associated to a `K`-linear functional
`Λ : homogeneousSubmodule κ K D →ₗ[K] K`, bridges finite-variable socle quotients to
Gorenstein traces (`Algebra.IsGorensteinTrace`) and Gorenstein algebras (`Algebra.IsGorenstein`),
and provides explicit Cramer `2 × 2`-minor kernel extraction (`Matrix.minorKernelVecFst`,
`Matrix.minorKernelVecSnd`, expressed over `Matrix.pairMinor`) for rank-`2` matrices in
`Matrix (Fin 4) (Fin 4) K`.

## Main declarations

- `MvPolynomial.gradedSoclePiece`, `MvPolynomial.gradedSocleIdeal`,
  `MvPolynomial.isHomogeneous_gradedSocleIdeal`,
  `MvPolynomial.gradedSocleIdeal_inf_homogeneousSubmodule_eq`,
  `MvPolynomial.mem_gradedSocleIdeal_iff_of_homogeneous`,
  `MvPolynomial.mem_gradedSocleIdeal_self_iff`: graded Macaulay socle pieces and socle ideals.
- `MvPolynomial.gradedSocleTrace`, `MvPolynomial.nontrivial_quotient_gradedSocleIdeal_of_ne_zero`,
  `MvPolynomial.finite_quotient_gradedSocleIdeal`,
  `MvPolynomial.isGorensteinTrace_gradedSocleTrace`,
  `MvPolynomial.isGorenstein_quotient_gradedSocleIdeal`: Gorenstein trace and algebra bridges.
- `Matrix.minorKernelVecFst`, `Matrix.minorKernelVecSnd`,
  `Matrix.mem_ker_mulVecLin_minorKernelVecFst`, `Matrix.mem_ker_mulVecLin_minorKernelVecSnd`,
  `Matrix.linearIndependent_minorKernelVec`, `Matrix.span_minorKernelVec_eq_ker_mulVecLin`:
  `2 × 2`-minor Cramer kernel extraction for rank-`2` matrices of size `4 × 4`.
- `MvPolynomial.coeffVec`, `MvPolynomial.homogeneousOneEquiv`,
  `MvPolynomial.linearIndependent_coeffVec`, `MvPolynomial.quadraticGramMatrix`,
  `MvPolynomial.isSymm_quadraticGramMatrix`,
  `MvPolynomial.mem_ker_mulVecLin_quadraticGramMatrix_iff`:
  linear-form coefficient vectors and quadratic Gram matrix API.

## References

* Hossein Movasati, *Computing the lines of a smooth cubic surface*, arXiv:2210.13947 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix

/-! ### Part 1: Graded Macaulay Socle Ideals and Gorenstein Trace Bridge -/

namespace MvPolynomial

section GradedSocleIdeal

variable {K κ : Type*} [CommSemiring K] {D : ℕ}

private theorem mul_mem_hom_of_le {a : ℕ} (ha : a ≤ D) {P Q : MvPolynomial κ K}
    (hP : P ∈ homogeneousSubmodule κ K (D - a)) (hQ : Q ∈ homogeneousSubmodule κ K a) :
    P * Q ∈ homogeneousSubmodule κ K D := by
  rw [← Nat.sub_add_cancel ha]; exact IsHomogeneous.mul hP hQ

/-- The degree-`a` graded Macaulay socle piece of `Λ : homogeneousSubmodule κ K D →ₗ[K] K`:
for `a ≤ D`, `{Q ∈ V_a | ∀ P ∈ V_{D - a}, Λ(P * Q) = 0}`; for `D < a`, all of `V_a`. -/
noncomputable def gradedSoclePiece (Λ : homogeneousSubmodule κ K D →ₗ[K] K) (a : ℕ) :
    Submodule K (MvPolynomial κ K) :=
  if ha : a ≤ D then
    { carrier := {Q | Q ∈ homogeneousSubmodule κ K a ∧
        ∀ P ∈ homogeneousSubmodule κ K (D - a),
          ∀ hPQ : P * Q ∈ homogeneousSubmodule κ K D, Λ ⟨P * Q, hPQ⟩ = 0}
      add_mem' := fun {Q₁ Q₂} hQ₁ hQ₂ ↦
        ⟨(homogeneousSubmodule κ K a).add_mem hQ₁.1 hQ₂.1, fun P hP hPQ ↦ by
          have h1 := mul_mem_hom_of_le ha hP hQ₁.1
          have h2 := mul_mem_hom_of_le ha hP hQ₂.1
          have heq : (⟨P * (Q₁ + Q₂), hPQ⟩ : homogeneousSubmodule κ K D) =
              ⟨P * Q₁, h1⟩ + ⟨P * Q₂, h2⟩ := Subtype.ext (mul_add P Q₁ Q₂)
          rw [heq, map_add, hQ₁.2 P hP h1, hQ₂.2 P hP h2, add_zero]⟩
      zero_mem' := ⟨(homogeneousSubmodule κ K a).zero_mem, fun P _ hPQ ↦ by
        have hz : (⟨P * 0, hPQ⟩ : homogeneousSubmodule κ K D) = 0 := Subtype.ext (mul_zero P)
        rw [hz, map_zero]⟩
      smul_mem' := fun c {Q} hQ ↦
        ⟨(homogeneousSubmodule κ K a).smul_mem c hQ.1, fun P hP hPQ ↦ by
          have h1 := mul_mem_hom_of_le ha hP hQ.1
          have hsm : (⟨P * (c • Q), hPQ⟩ : homogeneousSubmodule κ K D) = c • ⟨P * Q, h1⟩ :=
            Subtype.ext (mul_smul_comm c P Q)
          rw [hsm, map_smul, hQ.2 P hP h1, smul_zero]⟩ }
  else homogeneousSubmodule κ K a

/-- Membership criterion for `gradedSoclePiece Λ a` when `a ≤ D`. -/
theorem mem_gradedSoclePiece_iff_of_le (Λ : homogeneousSubmodule κ K D →ₗ[K] K) {a : ℕ}
    (ha : a ≤ D) {Q : MvPolynomial κ K} :
    Q ∈ gradedSoclePiece Λ a ↔
      Q ∈ homogeneousSubmodule κ K a ∧
        ∀ P ∈ homogeneousSubmodule κ K (D - a),
          ∀ hPQ : P * Q ∈ homogeneousSubmodule κ K D, Λ ⟨P * Q, hPQ⟩ = 0 := by
  change Q ∈ (if ha' : a ≤ D then _ else _) ↔ _
  split_ifs
  rfl

/-- In degrees `a > D`, `gradedSoclePiece Λ a` equals `homogeneousSubmodule κ K a`. -/
@[simp, grind =]
theorem gradedSoclePiece_of_gt (Λ : homogeneousSubmodule κ K D →ₗ[K] K) {a : ℕ} (ha : D < a) :
    gradedSoclePiece Λ a = homogeneousSubmodule κ K a := by
  change (if ha' : a ≤ D then _ else _) = _
  split_ifs with h
  · omega
  · rfl

/-- Every graded socle piece lies in the corresponding homogeneous submodule. -/
theorem gradedSoclePiece_le_homogeneousSubmodule (Λ : homogeneousSubmodule κ K D →ₗ[K] K)
    (a : ℕ) : gradedSoclePiece Λ a ≤ homogeneousSubmodule κ K a := by
  by_cases ha : a ≤ D
  · intro Q hQ; exact ((mem_gradedSoclePiece_iff_of_le Λ ha).mp hQ).1
  · rw [gradedSoclePiece_of_gt Λ (Nat.lt_of_not_ge ha)]

/-- Membership criterion for `gradedSoclePiece Λ a` given `Q ∈ homogeneousSubmodule κ K a`. -/
theorem mem_gradedSoclePiece_iff_of_mem (Λ : homogeneousSubmodule κ K D →ₗ[K] K) {a : ℕ}
    (ha : a ≤ D) {Q : MvPolynomial κ K} (hQ : Q ∈ homogeneousSubmodule κ K a) :
    Q ∈ gradedSoclePiece Λ a ↔
      ∀ (P : MvPolynomial κ K) (hP : P ∈ homogeneousSubmodule κ K (D - a)),
        Λ ⟨P * Q, Nat.sub_add_cancel ha ▸ IsHomogeneous.mul hP hQ⟩ = 0 := by
  rw [mem_gradedSoclePiece_iff_of_le Λ ha, and_iff_right hQ]
  exact ⟨fun h P hP ↦ h P hP _, fun h P hP _ ↦ h P hP⟩

/-- In degree `D`, membership in `gradedSoclePiece Λ D` is equivalent to vanishing under `Λ`. -/
@[simp, grind =]
theorem mem_gradedSoclePiece_self_iff (Λ : homogeneousSubmodule κ K D →ₗ[K] K)
    {Q : MvPolynomial κ K} (hQ : Q ∈ homogeneousSubmodule κ K D) :
    Q ∈ gradedSoclePiece Λ D ↔ Λ ⟨Q, hQ⟩ = 0 := by
  rw [mem_gradedSoclePiece_iff_of_mem Λ le_rfl hQ]
  refine ⟨fun h ↦ ?_, fun h P hP ↦ ?_⟩
  · exact (congrArg Λ (Subtype.ext (one_mul Q))).symm.trans
      (h 1 (by rw [Nat.sub_self]; exact isHomogeneous_one κ K))
  rw [Nat.sub_self, homogeneousSubmodule_zero, Submodule.mem_one, algebraMap_eq] at hP
  obtain ⟨c, rfl⟩ := hP
  calc Λ ⟨C c * Q, _⟩
      = Λ (c • ⟨Q, hQ⟩) := congrArg Λ (Subtype.ext (smul_eq_C_mul Q c).symm)
    _ = 0 := by rw [map_smul, h, smul_zero]

/-- In degree `D`, pulling back `gradedSoclePiece Λ D` equals `LinearMap.ker Λ`. -/
theorem comap_gradedSoclePiece_self (Λ : homogeneousSubmodule κ K D →ₗ[K] K) :
    (gradedSoclePiece Λ D).comap (homogeneousSubmodule κ K D).subtype = LinearMap.ker Λ := by
  ext ⟨Q, hQ⟩
  exact mem_gradedSoclePiece_self_iff Λ hQ

/-- In degree `D`, `gradedSoclePiece Λ D` equals the image of `LinearMap.ker Λ`. -/
theorem gradedSoclePiece_self (Λ : homogeneousSubmodule κ K D →ₗ[K] K) :
    gradedSoclePiece Λ D = (LinearMap.ker Λ).map (homogeneousSubmodule κ K D).subtype := by
  ext Q
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists]
  exact ⟨fun hQ ↦ ⟨Q, gradedSoclePiece_le_homogeneousSubmodule Λ D hQ,
    (mem_gradedSoclePiece_self_iff Λ _).mp hQ, rfl⟩,
    fun ⟨_, hmem, hker, hEq⟩ ↦ hEq ▸ (mem_gradedSoclePiece_self_iff Λ hmem).mpr hker⟩

/-- Closure of `gradedSoclePiece Λ` under multiplication by homogeneous polynomials. -/
theorem homogeneous_mul_mem_gradedSoclePiece (Λ : homogeneousSubmodule κ K D →ₗ[K] K)
    {m b : ℕ} {H Q : MvPolynomial κ K} (hH : H ∈ homogeneousSubmodule κ K m)
    (hQ : Q ∈ gradedSoclePiece Λ b) : H * Q ∈ gradedSoclePiece Λ (m + b) := by
  have hQb := gradedSoclePiece_le_homogeneousSubmodule Λ b hQ
  have hHQ : H * Q ∈ homogeneousSubmodule κ K (m + b) := IsHomogeneous.mul hH hQb
  by_cases hmb : m + b ≤ D
  · have hb : b ≤ D := (Nat.le_add_left b m).trans hmb
    rw [mem_gradedSoclePiece_iff_of_mem Λ hmb hHQ]; intro P hP
    have hPH : P * H ∈ homogeneousSubmodule κ K (D - b) := by
      have hdeg : D - (m + b) + m = D - b := by omega
      rw [← hdeg]; exact IsHomogeneous.mul hP hH
    simpa only [mul_assoc] using (mem_gradedSoclePiece_iff_of_mem Λ hb hQb).mp hQ (P * H) hPH
  · rw [gradedSoclePiece_of_gt Λ (Nat.lt_of_not_ge hmb)]; exact hHQ

/-- The graded Macaulay socle ideal `gradedSocleIdeal Λ : Ideal (MvPolynomial κ K)` associated to
`Λ : homogeneousSubmodule κ K D →ₗ[K] K`, generated by all graded socle pieces. -/
noncomputable def gradedSocleIdeal (Λ : homogeneousSubmodule κ K D →ₗ[K] K) :
    Ideal (MvPolynomial κ K) :=
  Ideal.span (⋃ a : ℕ, (gradedSoclePiece Λ a : Set (MvPolynomial κ K)))

/-- Definitional unfolding of `MvPolynomial.gradedSocleIdeal`. -/
theorem gradedSocleIdeal_def (Λ : homogeneousSubmodule κ K D →ₗ[K] K) :
    gradedSocleIdeal Λ = Ideal.span (⋃ a : ℕ, (gradedSoclePiece Λ a : Set (MvPolynomial κ K))) :=
  rfl

/-- Every element of `gradedSoclePiece Λ a` belongs to `gradedSocleIdeal Λ`. -/
theorem gradedSoclePiece_le_gradedSocleIdeal (Λ : homogeneousSubmodule κ K D →ₗ[K] K) (a : ℕ) :
    gradedSoclePiece Λ a ≤ (gradedSocleIdeal Λ).restrictScalars K :=
  fun _ hQ ↦ Ideal.subset_span (Set.mem_iUnion.mpr ⟨a, hQ⟩)

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- `gradedSocleIdeal Λ` is a homogeneous ideal with respect to `homogeneousSubmodule κ K`. -/
theorem isHomogeneous_gradedSocleIdeal (Λ : homogeneousSubmodule κ K D →ₗ[K] K) :
    (gradedSocleIdeal Λ).IsHomogeneous (homogeneousSubmodule κ K) := by
  refine Ideal.homogeneous_span (homogeneousSubmodule κ K) _ fun Q hQ ↦ ?_
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hQ
  exact ⟨a, gradedSoclePiece_le_homogeneousSubmodule Λ a ha⟩

/-- Every homogeneous component of any element of `gradedSocleIdeal Λ` lies in
`gradedSoclePiece Λ a`. -/
theorem homogeneousComponent_mem_gradedSoclePiece_of_mem
    (Λ : homogeneousSubmodule κ K D →ₗ[K] K) {x : MvPolynomial κ K}
    (hx : x ∈ gradedSocleIdeal Λ) : ∀ a : ℕ, homogeneousComponent a x ∈ gradedSoclePiece Λ a := by
  classical
  rw [gradedSocleIdeal_def] at hx
  induction hx using Submodule.span_induction with
  | mem Q hQ =>
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hQ; intro a
    rw [homogeneousComponent_of_mem (gradedSoclePiece_le_homogeneousSubmodule Λ b hb)]
    split_ifs with hab
    · exact hab ▸ hb
    · exact (gradedSoclePiece Λ a).zero_mem
  | zero => intro a; simp
  | add x y _ _ ihx ihy =>
    intro a; rw [map_add]; exact (gradedSoclePiece Λ a).add_mem (ihx a) (ihy a)
  | smul r x _ ihx =>
    intro a; change homogeneousComponent a (r * x) ∈ gradedSoclePiece Λ a
    rw [← sum_homogeneousComponent r, Finset.sum_mul, map_sum]
    refine (gradedSoclePiece Λ a).sum_mem fun m _ ↦ ?_
    rw [mul_comm, (homogeneousComponent_isHomogeneous m r).homogeneousComponent_mul_right x a]
    split_ifs with hma
    · rw [mul_comm, ← Nat.sub_add_cancel hma]
      have hsub := homogeneous_mul_mem_gradedSoclePiece Λ
        (homogeneousComponent_mem m r) (ihx (a - m))
      simpa only [Nat.add_comm m (a - m), Nat.sub_add_cancel hma] using hsub
    · exact (gradedSoclePiece Λ a).zero_mem

/-- Membership in `gradedSocleIdeal Λ` is equivalent to each homogeneous component lying in
`gradedSoclePiece Λ a`. -/
theorem mem_gradedSocleIdeal_iff_forall_homogeneousComponent
    (Λ : homogeneousSubmodule κ K D →ₗ[K] K) {x : MvPolynomial κ K} :
    x ∈ gradedSocleIdeal Λ ↔ ∀ a : ℕ, homogeneousComponent a x ∈ gradedSoclePiece Λ a := by
  refine ⟨homogeneousComponent_mem_gradedSoclePiece_of_mem Λ, fun hx ↦ ?_⟩
  rw [← sum_homogeneousComponent x]
  exact Ideal.sum_mem _ fun a _ ↦ gradedSoclePiece_le_gradedSocleIdeal Λ a (hx a)

/-- Intersection of `gradedSocleIdeal Λ` with `homogeneousSubmodule κ K a` equals
`gradedSoclePiece Λ a`. -/
theorem gradedSocleIdeal_inf_homogeneousSubmodule_eq
    (Λ : homogeneousSubmodule κ K D →ₗ[K] K) (a : ℕ) :
    (gradedSocleIdeal Λ).restrictScalars K ⊓ homogeneousSubmodule κ K a = gradedSoclePiece Λ a := by
  refine le_antisymm ?_ (le_inf (gradedSoclePiece_le_gradedSocleIdeal Λ a)
    (gradedSoclePiece_le_homogeneousSubmodule Λ a))
  rintro Q ⟨hQI, hQa⟩
  have hcomp := homogeneousComponent_mem_gradedSoclePiece_of_mem Λ hQI a
  rwa [homogeneousComponent_eq_self hQa] at hcomp

/-- In degrees `a > D`, `homogeneousSubmodule κ K a` is contained in `gradedSocleIdeal Λ`. -/
theorem homogeneousSubmodule_le_gradedSocleIdeal_of_lt
    (Λ : homogeneousSubmodule κ K D →ₗ[K] K) {a : ℕ} (ha : D < a) :
    homogeneousSubmodule κ K a ≤ (gradedSocleIdeal Λ).restrictScalars K := by
  rw [← gradedSoclePiece_of_gt Λ ha]; exact gradedSoclePiece_le_gradedSocleIdeal Λ a

/-- Every homogeneous polynomial of degree `a > D` belongs to `gradedSocleIdeal Λ`. -/
theorem mem_gradedSocleIdeal_of_lt (Λ : homogeneousSubmodule κ K D →ₗ[K] K) {a : ℕ} (ha : D < a)
    {Q : MvPolynomial κ K} (hQ : Q ∈ homogeneousSubmodule κ K a) : Q ∈ gradedSocleIdeal Λ :=
  homogeneousSubmodule_le_gradedSocleIdeal_of_lt Λ ha hQ

/-- In degree `D`, pulling back `gradedSocleIdeal Λ` equals `LinearMap.ker Λ`. -/
theorem comap_gradedSocleIdeal_self (Λ : homogeneousSubmodule κ K D →ₗ[K] K) :
    ((gradedSocleIdeal Λ).restrictScalars K).comap (homogeneousSubmodule κ K D).subtype =
      LinearMap.ker Λ := by
  ext ⟨Q, hQ⟩
  change Q ∈ gradedSocleIdeal Λ ↔ Λ ⟨Q, hQ⟩ = 0
  rw [← mem_gradedSoclePiece_self_iff Λ hQ, ← gradedSocleIdeal_inf_homogeneousSubmodule_eq Λ D]
  exact ⟨fun h ↦ ⟨h, hQ⟩, fun h ↦ h.1⟩

/-- A homogeneous polynomial of degree `D` lies in `gradedSocleIdeal Λ` iff it lies in
`LinearMap.ker Λ`. -/
@[simp, grind =]
theorem mem_gradedSocleIdeal_self_iff (Λ : homogeneousSubmodule κ K D →ₗ[K] K)
    {Q : MvPolynomial κ K} (hQ : Q ∈ homogeneousSubmodule κ K D) :
    Q ∈ gradedSocleIdeal Λ ↔ Λ ⟨Q, hQ⟩ = 0 := by
  simpa using SetLike.ext_iff.mp (comap_gradedSocleIdeal_self Λ) ⟨Q, hQ⟩

/-- For `a ≤ D` and `Q ∈ homogeneousSubmodule κ K a`, `Q ∈ gradedSocleIdeal Λ` iff
`Λ ⟨P * Q, _⟩ = 0` for all `P ∈ homogeneousSubmodule κ K (D - a)`. -/
theorem mem_gradedSocleIdeal_iff_of_homogeneous (Λ : homogeneousSubmodule κ K D →ₗ[K] K)
    {a : ℕ} (ha : a ≤ D) {Q : MvPolynomial κ K} (hQ : Q ∈ homogeneousSubmodule κ K a) :
    Q ∈ gradedSocleIdeal Λ ↔
      ∀ (P : MvPolynomial κ K) (hP : P ∈ homogeneousSubmodule κ K (D - a)),
        Λ ⟨P * Q, Nat.sub_add_cancel ha ▸ IsHomogeneous.mul hP hQ⟩ = 0 := by
  rw [← mem_gradedSoclePiece_iff_of_mem Λ ha hQ, ← gradedSocleIdeal_inf_homogeneousSubmodule_eq Λ a]
  exact ⟨fun h ↦ ⟨h, hQ⟩, fun h ↦ h.1⟩

end GradedSocleIdeal

section GorensteinTraceBridge

variable {K κ : Type*} [CommRing K] {D : ℕ}

/-- Descended `K`-linear functional `(MvPolynomial κ K ⧸ gradedSocleIdeal Λ) →ₗ[K] K` sending
`Ideal.Quotient.mk _ f` to `Λ ⟨homogeneousComponent D f, _⟩`. -/
noncomputable def gradedSocleTrace (Λ : homogeneousSubmodule κ K D →ₗ[K] K) :
    (MvPolynomial κ K ⧸ gradedSocleIdeal Λ) →ₗ[K] K where
  toFun x := Quotient.liftOn' x
    (fun f ↦ Λ ⟨homogeneousComponent D f, homogeneousComponent_mem D f⟩)
    fun f g hfg ↦ by
      rw [Submodule.quotientRel_def] at hfg
      have hD := homogeneousComponent_mem_gradedSoclePiece_of_mem Λ hfg D
      rw [mem_gradedSoclePiece_self_iff Λ (homogeneousComponent_mem D (f - g))] at hD
      have heq : (⟨homogeneousComponent D (f - g), homogeneousComponent_mem D (f - g)⟩ :
          homogeneousSubmodule κ K D) =
          ⟨homogeneousComponent D f, homogeneousComponent_mem D f⟩ -
          ⟨homogeneousComponent D g, homogeneousComponent_mem D g⟩ :=
        Subtype.ext (map_sub (homogeneousComponent D) f g)
      rw [heq, map_sub, sub_eq_zero] at hD; exact hD
  map_add' := by
    rintro ⟨f⟩ ⟨g⟩
    have hadd : (⟨homogeneousComponent D (f + g), homogeneousComponent_mem D (f + g)⟩ :
        homogeneousSubmodule κ K D) =
        ⟨homogeneousComponent D f, homogeneousComponent_mem D f⟩ +
        ⟨homogeneousComponent D g, homogeneousComponent_mem D g⟩ :=
      Subtype.ext (map_add (homogeneousComponent D) f g)
    change Λ ⟨homogeneousComponent D (f + g), _⟩ =
      Λ ⟨homogeneousComponent D f, _⟩ + Λ ⟨homogeneousComponent D g, _⟩
    rw [hadd, map_add]
  map_smul' := by
    intro c; rintro ⟨f⟩
    have hsm : (⟨homogeneousComponent D (c • f), homogeneousComponent_mem D (c • f)⟩ :
        homogeneousSubmodule κ K D) =
        c • ⟨homogeneousComponent D f, homogeneousComponent_mem D f⟩ :=
      Subtype.ext (map_smul (homogeneousComponent D) c f)
    change Λ ⟨homogeneousComponent D (c • f), _⟩ = c • Λ ⟨homogeneousComponent D f, _⟩
    rw [hsm, map_smul]

/-- Evaluation of `gradedSocleTrace Λ` on a quotient class `Ideal.Quotient.mk _ f`. -/
@[simp, grind =]
theorem gradedSocleTrace_mk (Λ : homogeneousSubmodule κ K D →ₗ[K] K) (f : MvPolynomial κ K) :
    gradedSocleTrace Λ (Ideal.Quotient.mk (gradedSocleIdeal Λ) f) =
      Λ ⟨homogeneousComponent D f, homogeneousComponent_mem D f⟩ := rfl

/-- When `Λ ≠ 0`, `1 ∉ gradedSocleIdeal Λ`, so `MvPolynomial κ K ⧸ gradedSocleIdeal Λ` is
nontrivial. -/
theorem nontrivial_quotient_gradedSocleIdeal_of_ne_zero
    {Λ : homogeneousSubmodule κ K D →ₗ[K] K} (hΛ : Λ ≠ 0) :
    Nontrivial (MvPolynomial κ K ⧸ gradedSocleIdeal Λ) := by
  refine ⟨⟨1, 0, fun h10 ↦ hΛ (LinearMap.ext fun P ↦ ?_)⟩⟩
  have h1 : (1 : MvPolynomial κ K) ∈ gradedSocleIdeal Λ := by
    simpa [← Ideal.Quotient.eq_zero_iff_mem] using h10
  have hmem := (mem_gradedSocleIdeal_iff_of_homogeneous Λ (Nat.zero_le D)
    (isHomogeneous_one κ K)).mp h1 P.val (by simp [P.property])
  simpa [mul_one] using hmem

/-- For finite `κ`, `MvPolynomial κ K ⧸ gradedSocleIdeal Λ` is finitely generated over `K`. -/
theorem finite_quotient_gradedSocleIdeal [Finite κ] (Λ : homogeneousSubmodule κ K D →ₗ[K] K) :
    Module.Finite K (MvPolynomial κ K ⧸ gradedSocleIdeal Λ) := by
  classical
  let S : Submodule K (MvPolynomial κ K) := ⨆ a : Fin (D + 1), homogeneousSubmodule κ K a.val
  have hS : Module.Finite K S := Module.Finite.iff_fg.mpr
    (Submodule.fg_iSup _ fun a ↦ homogeneousSubmodule_fg κ K a.val)
  let π : S →ₗ[K] (MvPolynomial κ K ⧸ gradedSocleIdeal Λ) :=
    (Ideal.Quotient.mkₐ K (gradedSocleIdeal Λ)).toLinearMap.comp S.subtype
  refine Module.Finite.of_surjective π fun x ↦ ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  let fLow := ∑ a ∈ (Finset.range (f.totalDegree + 1)).filter (· ≤ D), homogeneousComponent a f
  refine ⟨⟨fLow, Submodule.sum_mem _ fun a ha ↦ Submodule.mem_iSup_of_mem
    ⟨a, Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2⟩ (homogeneousComponent_mem a f)⟩, ?_⟩
  change Ideal.Quotient.mk (gradedSocleIdeal Λ) fLow = Ideal.Quotient.mk (gradedSocleIdeal Λ) f
  rw [Ideal.Quotient.eq]
  have hf_split : f = fLow +
      ∑ a ∈ (Finset.range (f.totalDegree + 1)).filter (fun a ↦ ¬ a ≤ D),
        homogeneousComponent a f := by
    conv_lhs => rw [← sum_homogeneousComponent f]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hf_split, sub_add_cancel_left]
  refine (gradedSocleIdeal Λ).neg_mem ((gradedSocleIdeal Λ).sum_mem fun a ha ↦ ?_)
  exact mem_gradedSocleIdeal_of_lt Λ (Nat.lt_of_not_ge (Finset.mem_filter.mp ha).2)
    (homogeneousComponent_mem a f)

end GorensteinTraceBridge

section GorensteinFieldBridge

variable {K κ : Type*} [Finite κ] [Field K] {D : ℕ}

/-- Over a field `K` with finite `κ`, `gradedSocleTrace Λ` is a Gorenstein trace on
`MvPolynomial κ K ⧸ gradedSocleIdeal Λ`. -/
theorem isGorensteinTrace_gradedSocleTrace (Λ : homogeneousSubmodule κ K D →ₗ[K] K) :
    Algebra.IsGorensteinTrace (gradedSocleTrace Λ) := by
  have _ : FiniteDimensional K (MvPolynomial κ K ⧸ gradedSocleIdeal Λ) :=
    finite_quotient_gradedSocleIdeal Λ
  rw [Algebra.isGorensteinTrace_iff_bijective_gorensteinPairing]
  have hinj : Function.Injective (Algebra.gorensteinPairing (gradedSocleTrace Λ)) := by
    rw [injective_iff_map_eq_zero]; intro a ha
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_gradedSocleIdeal_iff_forall_homogeneousComponent]
    intro k; by_cases hk : k ≤ D
    · rw [mem_gradedSoclePiece_iff_of_mem Λ hk (homogeneousComponent_mem k f)]; intro Q hQ
      have haQ := DFunLike.congr_fun ha (Ideal.Quotient.mk (gradedSocleIdeal Λ) Q)
      rw [Algebra.gorensteinPairing_apply, ← map_mul, gradedSocleTrace_mk,
        LinearMap.zero_apply] at haQ
      have hmul : homogeneousComponent D (f * Q) = Q * homogeneousComponent k f := by
        rw [hQ.homogeneousComponent_mul_right f D]
        simp [Nat.sub_le D k, Nat.sub_sub_self hk, mul_comm]
      have hmemQ : Q * homogeneousComponent k f ∈ homogeneousSubmodule κ K D := by
        rw [← hmul]; exact homogeneousComponent_mem D (f * Q)
      have hsub : (⟨Q * homogeneousComponent k f, hmemQ⟩ : homogeneousSubmodule κ K D) =
          ⟨homogeneousComponent D (f * Q), homogeneousComponent_mem D (f * Q)⟩ :=
        Subtype.ext hmul.symm
      rw [hsub, haQ]
    · rw [gradedSoclePiece_of_gt Λ (Nat.lt_of_not_ge hk)]; exact homogeneousComponent_mem k f
  exact ⟨hinj, LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
    ((LinearMap.finrank_range_of_inj hinj).trans Subspace.dual_finrank_eq.symm))⟩

/-- Over a field `K` with finite `κ`, `MvPolynomial κ K ⧸ gradedSocleIdeal Λ` is a Gorenstein
`K`-algebra. -/
theorem isGorenstein_quotient_gradedSocleIdeal (Λ : homogeneousSubmodule κ K D →ₗ[K] K) :
    Algebra.IsGorenstein K (MvPolynomial κ K ⧸ gradedSocleIdeal Λ) := by
  have _ : Module.Finite K (MvPolynomial κ K ⧸ gradedSocleIdeal Λ) :=
    finite_quotient_gradedSocleIdeal Λ
  exact (isGorensteinTrace_gradedSocleTrace Λ).isGorenstein

end GorensteinFieldBridge

end MvPolynomial

/-! ### Part 2: Cramer / 2×2-Minor Kernel Extraction in `Matrix (Fin 4) (Fin 4) K` -/

namespace Matrix

section MinorAndCramerKernel

variable {R : Type*} [CommRing R]

/-- First Cramer `2 × 2`-minor kernel vector for a rank-`2` matrix
`A : Matrix (Fin 4) (Fin 4) R`. -/
def minorKernelVecFst (A : Matrix (Fin 4) (Fin 4) R) (r₀ r₁ r₂ : Fin 4) : Fin 4 → R :=
  fun j ↦ if j = r₀ then A.pairMinor (r₀, r₁) (r₂, r₁)
    else if j = r₁ then A.pairMinor (r₀, r₁) (r₀, r₂)
    else if j = r₂ then -A.pairMinor (r₀, r₁) (r₀, r₁) else 0

/-- Second Cramer `2 × 2`-minor kernel vector for a rank-`2` matrix
`A : Matrix (Fin 4) (Fin 4) R`. -/
def minorKernelVecSnd (A : Matrix (Fin 4) (Fin 4) R) (r₀ r₁ r₃ : Fin 4) : Fin 4 → R :=
  fun j ↦ if j = r₀ then A.pairMinor (r₀, r₁) (r₁, r₃)
    else if j = r₁ then -A.pairMinor (r₀, r₁) (r₀, r₃)
    else if j = r₃ then A.pairMinor (r₀, r₁) (r₀, r₁) else 0

/-- Definitional unfolding of `Matrix.minorKernelVecFst`. -/
theorem minorKernelVecFst_def (A : Matrix (Fin 4) (Fin 4) R) (r₀ r₁ r₂ : Fin 4) :
    A.minorKernelVecFst r₀ r₁ r₂ = fun j ↦ if j = r₀ then A.pairMinor (r₀, r₁) (r₂, r₁)
      else if j = r₁ then A.pairMinor (r₀, r₁) (r₀, r₂)
      else if j = r₂ then -A.pairMinor (r₀, r₁) (r₀, r₁) else 0 := rfl

/-- Definitional unfolding of `Matrix.minorKernelVecSnd`. -/
theorem minorKernelVecSnd_def (A : Matrix (Fin 4) (Fin 4) R) (r₀ r₁ r₃ : Fin 4) :
    A.minorKernelVecSnd r₀ r₁ r₃ = fun j ↦ if j = r₀ then A.pairMinor (r₀, r₁) (r₁, r₃)
      else if j = r₁ then -A.pairMinor (r₀, r₁) (r₀, r₃)
      else if j = r₃ then A.pairMinor (r₀, r₁) (r₀, r₁) else 0 := rfl

@[simp, grind =]
theorem minorKernelVecFst_fst (A : Matrix (Fin 4) (Fin 4) R) (r₀ r₁ r₂ : Fin 4) :
    A.minorKernelVecFst r₀ r₁ r₂ r₀ = A.pairMinor (r₀, r₁) (r₂, r₁) := by
  simp [minorKernelVecFst_def]

@[simp, grind =]
theorem minorKernelVecFst_snd (A : Matrix (Fin 4) (Fin 4) R) {r₀ r₁ : Fin 4} (h01 : r₀ ≠ r₁)
    (r₂ : Fin 4) : A.minorKernelVecFst r₀ r₁ r₂ r₁ = A.pairMinor (r₀, r₁) (r₀, r₂) := by
  simp [minorKernelVecFst_def, h01.symm]

@[simp, grind =]
theorem minorKernelVecFst_thd (A : Matrix (Fin 4) (Fin 4) R) {r₀ r₁ r₂ : Fin 4}
    (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂) :
    A.minorKernelVecFst r₀ r₁ r₂ r₂ = -A.pairMinor (r₀, r₁) (r₀, r₁) := by
  simp [minorKernelVecFst_def, h02.symm, h12.symm]

@[simp, grind =]
theorem minorKernelVecFst_of_ne (A : Matrix (Fin 4) (Fin 4) R) {r₀ r₁ r₂ j : Fin 4}
    (hj0 : j ≠ r₀) (hj1 : j ≠ r₁) (hj2 : j ≠ r₂) :
    A.minorKernelVecFst r₀ r₁ r₂ j = 0 := by
  simp [minorKernelVecFst_def, hj0, hj1, hj2]

/-- `minorKernelVecSnd A r₀ r₁ r₃` equals `-minorKernelVecFst A r₀ r₁ r₃`. -/
theorem minorKernelVecSnd_eq_neg_minorKernelVecFst (A : Matrix (Fin 4) (Fin 4) R)
    (r₀ r₁ r₃ : Fin 4) :
    A.minorKernelVecSnd r₀ r₁ r₃ = -A.minorKernelVecFst r₀ r₁ r₃ := by
  ext j; simp only [minorKernelVecSnd_def, minorKernelVecFst_def, Pi.neg_apply,
    pairMinor_swap_right A (r₀, r₁) r₃ r₁]
  split_ifs <;> ring

private theorem mulVec_minorKernelVecFst_eq_zero_of_mem (A : Matrix (Fin 4) (Fin 4) R)
    {r₀ r₁ r₂ : Fin 4} (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂) {i : Fin 4}
    (hi : i = r₀ ∨ i = r₁) : (A *ᵥ A.minorKernelVecFst r₀ r₁ r₂) i = 0 := by
  have hsub : ∑ j : Fin 4, A i j * A.minorKernelVecFst r₀ r₁ r₂ j =
      ∑ j ∈ ({r₀, r₁, r₂} : Finset (Fin 4)), A i j * A.minorKernelVecFst r₀ r₁ r₂ j := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [minorKernelVecFst_of_ne A hj.1 hj.2.1 hj.2.2, mul_zero]
  change ∑ j : Fin 4, A i j * A.minorKernelVecFst r₀ r₁ r₂ j = 0
  rw [hsub, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton, minorKernelVecFst_fst, minorKernelVecFst_snd A h01,
    minorKernelVecFst_thd A h02 h12, pairMinor_eq, pairMinor_eq, pairMinor_eq]
  rcases hi with rfl | rfl <;> ring

private theorem mulVec_eq_zero_of_rank_two {K : Type*} [Field K] {A : Matrix (Fin 4) (Fin 4) K}
    {r₀ r₁ : Fin 4} (hrank : Matrix.rank A = 2) (hm : A.pairMinor (r₀, r₁) (r₀, r₁) ≠ 0)
    {v : Fin 4 → K} (hv0 : (A *ᵥ v) r₀ = 0) (hv1 : (A *ᵥ v) r₁ = 0) :
    v ∈ LinearMap.ker A.mulVecLin := by
  have hli : LinearIndependent K ![A.row r₀, A.row r₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congrFun hc r₀; have h1 := congrFun hc r₁
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply] at h0 h1
    have hmul0 : c 0 * A.pairMinor (r₀, r₁) (r₀, r₁) = 0 := by
      rw [pairMinor_eq]; linear_combination A r₁ r₁ * h0 - A r₁ r₀ * h1
    have hmul1 : c 1 * A.pairMinor (r₀, r₁) (r₀, r₁) = 0 := by
      rw [pairMinor_eq]; linear_combination A r₀ r₀ * h1 - A r₀ r₁ * h0
    have hc0 := (mul_eq_zero.mp hmul0).resolve_right hm
    have hc1 := (mul_eq_zero.mp hmul1).resolve_right hm
    intro i; fin_cases i <;> assumption
  have heq := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; fin_cases i <;> exact ⟨_, rfl⟩) :
      Submodule.span K (Set.range ![A.row r₀, A.row r₁]) ≤ Submodule.span K (Set.range A.row))
    (by rw [finrank_span_eq_card hli, Fintype.card_fin, A.finrank_span_range_row, hrank])
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext i
  have hi : A.row i ∈ Submodule.span K {A.row r₀, A.row r₁} := by
    have hrng : Submodule.span K {A.row r₀, A.row r₁} =
        Submodule.span K (Set.range ![A.row r₀, A.row r₁]) := by
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union]
    rw [hrng, heq]; exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hi
  change A.row i ⬝ᵥ v = 0
  rw [← hab, add_dotProduct, smul_dotProduct, smul_dotProduct]
  have d0 : A.row r₀ ⬝ᵥ v = 0 := hv0; have d1 : A.row r₁ ⬝ᵥ v = 0 := hv1
  rw [d0, d1, smul_zero, smul_zero, add_zero]

private theorem nodup_four_ne {r₀ r₁ r₂ r₃ : Fin 4} (hnd : [r₀, r₁, r₂, r₃].Nodup) :
    r₀ ≠ r₁ ∧ r₀ ≠ r₂ ∧ r₀ ≠ r₃ ∧ r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  exact ⟨hnd.1.1, hnd.1.2.1, hnd.1.2.2, hnd.2.1.1, hnd.2.1.2, hnd.2.2⟩

/-- For a rank-`2` matrix `A : Matrix (Fin 4) (Fin 4) K` with nonzero minor
`A.pairMinor (r₀, r₁) (r₀, r₁)`, `A.minorKernelVecFst r₀ r₁ r₂` lies in
`LinearMap.ker A.mulVecLin`. -/
theorem mem_ker_mulVecLin_minorKernelVecFst {K : Type*} [Field K]
    {A : Matrix (Fin 4) (Fin 4) K} {r₀ r₁ r₂ : Fin 4}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂) (hrank : Matrix.rank A = 2)
    (hm : A.pairMinor (r₀, r₁) (r₀, r₁) ≠ 0) :
    A.minorKernelVecFst r₀ r₁ r₂ ∈ LinearMap.ker A.mulVecLin :=
  mulVec_eq_zero_of_rank_two hrank hm
    (mulVec_minorKernelVecFst_eq_zero_of_mem A h01 h02 h12 (Or.inl rfl))
    (mulVec_minorKernelVecFst_eq_zero_of_mem A h01 h02 h12 (Or.inr rfl))

/-- For a rank-`2` matrix `A : Matrix (Fin 4) (Fin 4) K` with nonzero minor
`A.pairMinor (r₀, r₁) (r₀, r₁)`, `A.minorKernelVecSnd r₀ r₁ r₃` lies in
`LinearMap.ker A.mulVecLin`. -/
theorem mem_ker_mulVecLin_minorKernelVecSnd {K : Type*} [Field K]
    {A : Matrix (Fin 4) (Fin 4) K} {r₀ r₁ r₃ : Fin 4}
    (h01 : r₀ ≠ r₁) (h03 : r₀ ≠ r₃) (h13 : r₁ ≠ r₃) (hrank : Matrix.rank A = 2)
    (hm : A.pairMinor (r₀, r₁) (r₀, r₁) ≠ 0) :
    A.minorKernelVecSnd r₀ r₁ r₃ ∈ LinearMap.ker A.mulVecLin := by
  rw [minorKernelVecSnd_eq_neg_minorKernelVecFst]
  exact (LinearMap.ker A.mulVecLin).neg_mem
    (mem_ker_mulVecLin_minorKernelVecFst h01 h03 h13 hrank hm)

/-- When `r₀, r₁, r₂, r₃ : Fin 4` are pairwise distinct and `A.pairMinor (r₀, r₁) (r₀, r₁) ≠ 0`,
`A.minorKernelVecFst r₀ r₁ r₂` and `A.minorKernelVecSnd r₀ r₁ r₃` are linearly independent. -/
theorem linearIndependent_minorKernelVec {K : Type*} [Field K]
    {A : Matrix (Fin 4) (Fin 4) K} {r₀ r₁ r₂ r₃ : Fin 4}
    (hnd : [r₀, r₁, r₂, r₃].Nodup) (hm : A.pairMinor (r₀, r₁) (r₀, r₁) ≠ 0) :
    LinearIndependent K ![A.minorKernelVecFst r₀ r₁ r₂, A.minorKernelVecSnd r₀ r₁ r₃] := by
  obtain ⟨_, h02, h03, h12, h13, h23⟩ := nodup_four_ne hnd
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hr2 := congrFun hc r₂; have hr3 := congrFun hc r₃
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, Pi.zero_apply, minorKernelVecSnd_eq_neg_minorKernelVecFst,
    Pi.neg_apply, minorKernelVecFst_thd A h02 h12, minorKernelVecFst_thd A h03 h13,
    minorKernelVecFst_of_ne A h02.symm h12.symm h23,
    minorKernelVecFst_of_ne A h03.symm h13.symm h23.symm,
    neg_zero, mul_zero, add_zero, zero_add] at hr2 hr3
  rw [neg_neg] at hr3
  have hc0 := (mul_eq_zero.mp hr2).resolve_right (neg_ne_zero.mpr hm)
  have hc1 := (mul_eq_zero.mp hr3).resolve_right hm
  intro i; fin_cases i <;> assumption

/-- For any rank-`2` matrix `A : Matrix (Fin 4) (Fin 4) K` and pairwise distinct `r₀, r₁, r₂, r₃`
with `A.pairMinor (r₀, r₁) (r₀, r₁) ≠ 0`, `LinearMap.ker A.mulVecLin` is spanned by
`A.minorKernelVecFst r₀ r₁ r₂` and `A.minorKernelVecSnd r₀ r₁ r₃`. -/
theorem span_minorKernelVec_eq_ker_mulVecLin {K : Type*} [Field K]
    {A : Matrix (Fin 4) (Fin 4) K} {r₀ r₁ r₂ r₃ : Fin 4}
    (hnd : [r₀, r₁, r₂, r₃].Nodup) (hrank : Matrix.rank A = 2)
    (hm : A.pairMinor (r₀, r₁) (r₀, r₁) ≠ 0) :
    Submodule.span K {A.minorKernelVecFst r₀ r₁ r₂, A.minorKernelVecSnd r₀ r₁ r₃} =
      LinearMap.ker A.mulVecLin := by
  obtain ⟨h01, h02, h03, h12, h13, _⟩ := nodup_four_ne hnd
  have hle : Submodule.span K {A.minorKernelVecFst r₀ r₁ r₂, A.minorKernelVecSnd r₀ r₁ r₃} ≤
      LinearMap.ker A.mulVecLin := by
    rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨mem_ker_mulVecLin_minorKernelVecFst h01 h02 h12 hrank hm,
      mem_ker_mulVecLin_minorKernelVecSnd h01 h03 h13 hrank hm⟩
  have hsp : Submodule.span K {A.minorKernelVecFst r₀ r₁ r₂, A.minorKernelVecSnd r₀ r₁ r₃} =
      Submodule.span K (Set.range ![A.minorKernelVecFst r₀ r₁ r₂,
        A.minorKernelVecSnd r₀ r₁ r₃]) := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  have hfr_span : Module.finrank K
      (Submodule.span K {A.minorKernelVecFst r₀ r₁ r₂, A.minorKernelVecSnd r₀ r₁ r₃}) = 2 := by
    rw [hsp, finrank_span_eq_card (linearIndependent_minorKernelVec hnd hm), Fintype.card_fin]
  have hfr_ker : Module.finrank K (LinearMap.ker A.mulVecLin) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin] at hrn; omega
  exact Submodule.eq_of_le_of_finrank_eq hle (hfr_span.trans hfr_ker.symm)

end MinorAndCramerKernel

end Matrix

/-! ### Part 3: Linear-Form Coefficient Vectors and Quadratic Gram Matrices -/

namespace MvPolynomial

section LinearFormsAndGramMatrix

/-- `K`-linear map extracting degree-`1` variable coefficients `(f.coeff (single i 1))_i`. -/
noncomputable def coeffVec {κ R : Type*} [CommSemiring R] : MvPolynomial κ R →ₗ[R] (κ → R) where
  toFun f i := f.coeff (Finsupp.single i 1)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

@[simp, grind =]
theorem coeffVec_apply {κ R : Type*} [CommSemiring R] (f : MvPolynomial κ R) (i : κ) :
    coeffVec f i = f.coeff (Finsupp.single i 1) := rfl

@[grind =]
theorem coeffVec_X {κ R : Type*} [CommSemiring R] [DecidableEq κ] (i j : κ) :
    coeffVec (X i : MvPolynomial κ R) j = if i = j then 1 else 0 := by
  simp only [coeffVec_apply, coeff_single_X, true_and, eq_comm]

theorem coeffVec_linearForm {κ R : Type*} [Fintype κ] [CommSemiring R] (v : κ → R) :
    coeffVec (∑ i : κ, C (v i) * X i) = v := by
  classical
  ext j; rw [coeffVec_apply, coeff_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [coeff_C_mul, coeff_single_X, hij.symm]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Degree-`1` homogeneous polynomials in finitely many variables expand via `coeffVec`. -/
theorem linearForm_coeffVec {κ R : Type*} [Fintype κ] [CommSemiring R]
    {f : MvPolynomial κ R} (hf : f.IsHomogeneous 1) : ∑ i : κ, C (coeffVec f i) * X i = f := by
  have h := homogeneousComponent_one_eq_sum f
  rw [homogeneousComponent_eq_self hf] at h
  simpa only [smul_eq_C_mul, coeffVec_apply] using h.symm

/-- Evaluation of a homogeneous linear form `f` at `x` equals `coeffVec f ⬝ᵥ x`. -/
theorem eval_eq_dotProduct_coeffVec {κ R : Type*} [Fintype κ] [CommSemiring R]
    {f : MvPolynomial κ R} (hf : f.IsHomogeneous 1) (x : κ → R) :
    eval x f = coeffVec f ⬝ᵥ x := by
  conv_lhs => rw [← linearForm_coeffVec hf]
  simp [dotProduct]

/-- Bundled `R`-linear equivalence `homogeneousSubmodule κ R 1 ≃ₗ[R] (κ → R)` via `coeffVec`. -/
noncomputable def homogeneousOneEquiv (κ R : Type*) [Fintype κ] [CommSemiring R] :
    homogeneousSubmodule κ R 1 ≃ₗ[R] (κ → R) where
  toFun f := coeffVec f.val
  map_add' _ _ := map_add coeffVec _ _
  map_smul' c f := map_smul coeffVec c f.val
  invFun v := ⟨∑ i : κ, C (v i) * X i,
    IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X (v i) i⟩
  left_inv f := Subtype.ext (linearForm_coeffVec f.property)
  right_inv v := coeffVec_linearForm v

@[simp, grind =]
theorem homogeneousOneEquiv_apply {κ R : Type*} [Fintype κ] [CommSemiring R]
    (f : homogeneousSubmodule κ R 1) : homogeneousOneEquiv κ R f = coeffVec f.val := rfl

@[simp, grind =]
theorem homogeneousOneEquiv_symm_apply {κ R : Type*} [Fintype κ] [CommSemiring R] (v : κ → R) :
    ((homogeneousOneEquiv κ R).symm v : MvPolynomial κ R) = ∑ i : κ, C (v i) * X i := rfl

/-- Linear independence of homogeneous linear forms `f₁, f₂` is equivalent to linear independence
of their coefficient vectors `coeffVec f₁, coeffVec f₂`. -/
theorem linearIndependent_coeffVec {K κ : Type*} [Field K] [Finite κ]
    {f₁ f₂ : MvPolynomial κ K} (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1)
    (hfli : LinearIndependent K ![f₁, f₂]) : LinearIndependent K ![coeffVec f₁, coeffVec f₂] := by
  let _ : Fintype κ := Fintype.ofFinite κ
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h1 : (c 0 • (homogeneousOneEquiv κ K).symm (coeffVec f₁) +
      c 1 • (homogeneousOneEquiv κ K).symm (coeffVec f₂) : homogeneousSubmodule κ K 1) = 0 := by
    apply (homogeneousOneEquiv κ K).injective
    simp only [map_add, map_smul, homogeneousOneEquiv_apply, map_zero]
    rw [show coeffVec ((homogeneousOneEquiv κ K).symm (coeffVec f₁) : MvPolynomial κ K) =
          coeffVec f₁ from coeffVec_linearForm _,
      show coeffVec ((homogeneousOneEquiv κ K).symm (coeffVec f₂) : MvPolynomial κ K) =
          coeffVec f₂ from coeffVec_linearForm _]
    simpa [Fin.sum_univ_two] using hc
  have hval := congrArg Subtype.val h1
  simp only [Submodule.coe_add, Submodule.coe_smul, ZeroMemClass.coe_zero,
    homogeneousOneEquiv_symm_apply] at hval
  rw [linearForm_coeffVec hf₁, linearForm_coeffVec hf₂] at hval
  exact Fintype.linearIndependent_iff.mp hfli c (by simpa [Fin.sum_univ_two] using hval)

/-- The symmetric `κ × κ` quadratic Gram matrix `(i, j) ↦ Λ ⟨X i * X j, _⟩`. -/
noncomputable def quadraticGramMatrix {K κ : Type*} [CommSemiring K]
    (Λ : homogeneousSubmodule κ K 2 →ₗ[K] K) : Matrix κ κ K :=
  Matrix.of fun i j ↦ Λ ⟨X i * X j, (isHomogeneous_X K i).mul (isHomogeneous_X K j)⟩

/-- Definitional unfolding of `MvPolynomial.quadraticGramMatrix`. -/
theorem quadraticGramMatrix_def {K κ : Type*} [CommSemiring K]
    (Λ : homogeneousSubmodule κ K 2 →ₗ[K] K) :
    quadraticGramMatrix Λ =
      Matrix.of fun i j ↦ Λ ⟨X i * X j, (isHomogeneous_X K i).mul (isHomogeneous_X K j)⟩ := rfl

@[simp, grind =]
theorem quadraticGramMatrix_apply {K κ : Type*} [CommSemiring K]
    (Λ : homogeneousSubmodule κ K 2 →ₗ[K] K) (i j : κ) :
    quadraticGramMatrix Λ i j =
      Λ ⟨X i * X j, (isHomogeneous_X K i).mul (isHomogeneous_X K j)⟩ := rfl

/-- `quadraticGramMatrix Λ` is symmetric. -/
theorem isSymm_quadraticGramMatrix {K κ : Type*} [CommSemiring K]
    (Λ : homogeneousSubmodule κ K 2 →ₗ[K] K) : (quadraticGramMatrix Λ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, quadraticGramMatrix_apply]
  congr 1; exact Subtype.ext (mul_comm (X j) (X i))

/-- For finite `κ`, `v ∈ LinearMap.ker (quadraticGramMatrix Λ).mulVecLin` iff
`∑ j, C (v j) * X j ∈ gradedSocleIdeal Λ`. -/
theorem mem_ker_mulVecLin_quadraticGramMatrix_iff {K κ : Type*} [CommRing K] [Fintype κ]
    (Λ : homogeneousSubmodule κ K 2 →ₗ[K] K) (v : κ → K) :
    v ∈ LinearMap.ker (quadraticGramMatrix Λ).mulVecLin ↔
      (∑ j : κ, C (v j) * X j) ∈ gradedSocleIdeal Λ := by
  let Q : MvPolynomial κ K := ∑ j : κ, C (v j) * X j
  have hQ : Q ∈ homogeneousSubmodule κ K 1 :=
    IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X (v j) j
  rw [mem_gradedSocleIdeal_iff_of_homogeneous Λ (by decide : 1 ≤ 2) hQ,
    LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hmul : ∀ i : κ, ((quadraticGramMatrix Λ) *ᵥ v) i =
      Λ ⟨X i * Q, (isHomogeneous_X K i).mul hQ⟩ := fun i ↦ by
    change ∑ j : κ, quadraticGramMatrix Λ i j * v j = _
    have hsum : (⟨X i * Q, (isHomogeneous_X K i).mul hQ⟩ : homogeneousSubmodule κ K 2) =
        ∑ j : κ, v j • ⟨X i * X j, (isHomogeneous_X K i).mul (isHomogeneous_X K j)⟩ := by
      apply Subtype.ext; simp only [Q, Finset.mul_sum, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul, smul_eq_C_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, smul_eq_mul, quadraticGramMatrix_apply, mul_comm]
  refine ⟨fun h P hP ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · have hsum : (⟨P * Q, Nat.sub_add_cancel (by decide : 1 ≤ 2) ▸
        IsHomogeneous.mul (show P.IsHomogeneous (2 - 1) from hP) hQ⟩ :
        homogeneousSubmodule κ K 2) =
        ∑ i : κ, coeffVec P i • ⟨X i * Q, (isHomogeneous_X K i).mul hQ⟩ := by
      apply Subtype.ext; dsimp only
      conv_lhs => rw [← linearForm_coeffVec (show P.IsHomogeneous 1 from hP)]
      simp only [Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, smul_eq_C_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
      have hi := congrFun h i; rw [Pi.zero_apply] at hi
      rw [map_smul, smul_eq_mul, ← hmul i, hi, mul_zero]
  · rw [hmul i]; exact h (X i) (by simpa using isHomogeneous_X K i)

end LinearFormsAndGramMatrix

end MvPolynomial

end
