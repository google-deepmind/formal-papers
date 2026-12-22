module

public import PaperLib.Combinatorics.Configuration.HermitianUnital
public import PaperLib.Combinatorics.Design.Resolvable

import PaperLib.Combinatorics.Configuration.AffinePlane
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Parallel-Class Resolutions of Classical Hermitian Unitals

This module constructs an explicit `1`-resolution (parallelism partition) of the classical
Hermitian unital $\mathcal{H}_q$ over any finite field $E$ with quadratic involution $\sigma$,
showing that $\mathcal{H}_q$ is a resolvable Steiner $2$-design $S(2, q + 1, q^3 + 1)$ whose
$q^2(q^2 - q + 1)$ secants partition into $q^2$ parallel classes of $q^2 - q + 1$ pairwise
disjoint secants indexed by the non-absolute points on a fixed tangent line.

## Main declarations

- `Configuration.hermitianTangentLine`: the unique absolute tangent line through a base point
  `p₀ : HermitianUnitalPoint σ`.
- `Configuration.hermitianPolarSecant`: the polar secant of a non-absolute point on
  `hermitianTangentLine σ p₀`.
- `Configuration.hermitianParallelClass`: the parallel class of secants indexed by a non-absolute
  point on `hermitianTangentLine σ p₀`.
- `Configuration.isResolutionClass_hermitianParallelClass`,
  `Configuration.card_hermitianParallelClass`: every parallel class is a `1`-resolution class of
  size `q ^ 2 - q + 1`.
- `Configuration.hermitianUnitalResolution`, `Configuration.card_parts_hermitianUnitalResolution`,
  `Configuration.isAlphaResolution_hermitianUnitalResolution`,
  `Configuration.isResolvable_hermitianUnital`: explicit `Finpartition` into `q ^ 2` parallel
  classes, `1`-resolution certificate, and resolvability of $\mathcal{H}_q$.
- `Configuration.exists_resolvable_hermitianUnital_of_isPrimePow`,
  `Configuration.hermitianUnital_galoisField_two_two_resolvable`: prime-power existence of
  resolvable Hermitian unitals and concrete `q = 2` witness on `GaloisField 2 2`.

## References

* Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon Lee, *Achieving the Exactly Optimal Privacy-Utility
  Trade-Off With Low Communication Cost via Shared Randomness*, arXiv:2307.03962 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace Configuration

open scoped LinearAlgebra.Projectivization

section TangentAndParallelClasses

variable {E : Type*} [Field E] [Finite E] (σ : E →+* E)
  [FiniteField.IsQuadraticInvolution σ]

/-- The unique absolute tangent line in `ℙ E (Fin 3 → E)` passing through `p₀`. -/
def hermitianTangentLine (p₀ : HermitianUnitalPoint σ) : ℙ E (Fin 3 → E) :=
  Dual.ofDual ((hermitianPolarity σ).pointEquiv p₀.val)

/-- Definitional unfolding of `Configuration.hermitianTangentLine`. -/
lemma hermitianTangentLine_def (p₀ : HermitianUnitalPoint σ) :
    hermitianTangentLine σ p₀ = Dual.ofDual ((hermitianPolarity σ).pointEquiv p₀.val) := by rfl

/-- The base point `p₀` lies on its tangent line `hermitianTangentLine σ p₀`. -/
lemma mem_hermitianTangentLine_self (p₀ : HermitianUnitalPoint σ) :
    p₀.val ∈ hermitianTangentLine σ p₀ := by
  rw [hermitianTangentLine_def]
  exact p₀.property

/-- The tangent line `hermitianTangentLine σ p₀` is an absolute line of `hermitianPolarity σ`. -/
lemma isAbsoluteLine_hermitianTangentLine (p₀ : HermitianUnitalPoint σ) :
    IsAbsoluteLine (hermitianPolarity σ) (hermitianTangentLine σ p₀) := by
  rw [hermitianTangentLine_def]
  exact (isPolarity_hermitianPolarity σ).isAbsoluteLine_pointEquiv_iff.mpr p₀.property

/-- No secant line of $\mathcal{H}_q$ coincides with `hermitianTangentLine σ p₀`. -/
lemma hermitianTangentLine_ne_secant (p₀ : HermitianUnitalPoint σ)
    (s : HermitianUnitalSecant σ) : s.val ≠ hermitianTangentLine σ p₀ :=
  fun h ↦ s.property (h ▸ isAbsoluteLine_hermitianTangentLine σ p₀)

/-- `p₀` is the unique absolute point on `hermitianTangentLine σ p₀`. -/
lemma eq_of_mem_hermitianTangentLine {p₀ p : HermitianUnitalPoint σ}
    (hp : p.val ∈ hermitianTangentLine σ p₀) : p = p₀ := by
  let _ := ofField.projectivePlane E
  let _ : PartialLinear (ℙ E (Fin 3 → E)) (ℙ E (Fin 3 → E)) := inferInstance
  obtain ⟨q, -, huniq⟩ := (isPolarity_hermitianPolarity σ).existsUnique_absolutePoint_mem
    (isAbsoluteLine_hermitianTangentLine σ p₀)
  exact Subtype.ext ((huniq p.val ⟨hp, p.property⟩).trans
    (huniq p₀.val ⟨mem_hermitianTangentLine_self σ p₀, p₀.property⟩).symm)

/-- Every point `x` on `hermitianTangentLine σ p₀` distinct from `p₀.1` is non-absolute for
`hermitianPolarity σ`. -/
lemma not_isAbsolutePoint_of_mem_hermitianTangentLine_ne (p₀ : HermitianUnitalPoint σ)
    {x : ℙ E (Fin 3 → E)} (hx : x ∈ hermitianTangentLine σ p₀) (hne : x ≠ p₀.val) :
    ¬ IsAbsolutePoint (hermitianPolarity σ) x :=
  fun hxabs ↦ hne (congrArg Subtype.val (eq_of_mem_hermitianTangentLine σ (p := ⟨x, hxabs⟩) hx))

/-- Polar secant line `Dual.ofDual ((hermitianPolarity σ).pointEquiv x.1)` attached to a
non-absolute point `x` on `hermitianTangentLine σ p₀`. -/
def hermitianPolarSecant (p₀ : HermitianUnitalPoint σ)
    (x : {x : ℙ E (Fin 3 → E) // x ∈ hermitianTangentLine σ p₀ ∧ x ≠ p₀.val}) :
    HermitianUnitalSecant σ :=
  ⟨Dual.ofDual ((hermitianPolarity σ).pointEquiv x.val),
    mt (isPolarity_hermitianPolarity σ).isAbsoluteLine_pointEquiv_iff.mp
      (not_isAbsolutePoint_of_mem_hermitianTangentLine_ne σ p₀ x.property.1 x.property.2)⟩

/-- Underlying projective line of `Configuration.hermitianPolarSecant`. -/
@[simp, grind =] lemma coe_hermitianPolarSecant (p₀ : HermitianUnitalPoint σ)
    (x : {x : ℙ E (Fin 3 → E) // x ∈ hermitianTangentLine σ p₀ ∧ x ≠ p₀.val}) :
    (hermitianPolarSecant σ p₀ x : ℙ E (Fin 3 → E)) =
      Dual.ofDual ((hermitianPolarity σ).pointEquiv x.val) := by rfl

/-- The assignment `x ↦ hermitianPolarSecant σ p₀ x` is injective. -/
lemma hermitianPolarSecant_injective (p₀ : HermitianUnitalPoint σ) :
    Function.Injective (hermitianPolarSecant σ p₀) := fun x y hxy ↦ by
  apply Subtype.ext
  have h1 : (hermitianPolarity σ).pointEquiv x.val = (hermitianPolarity σ).pointEquiv y.val := by
    apply Dual.ofDual.injective
    simpa [coe_hermitianPolarSecant] using congrArg Subtype.val hxy
  exact (hermitianPolarity σ).pointEquiv.injective h1

/-- The base point `p₀` lies on every polar secant `hermitianPolarSecant σ p₀ x`. -/
lemma mem_hermitianPolarSecant_base (p₀ : HermitianUnitalPoint σ)
    (x : {x : ℙ E (Fin 3 → E) // x ∈ hermitianTangentLine σ p₀ ∧ x ≠ p₀.val}) :
    p₀ ∈ hermitianPolarSecant σ p₀ x := by
  rw [mem_hermitianUnital_iff, coe_hermitianPolarSecant]
  exact (isPolarity_hermitianPolarity σ).mem_pointEquiv_comm.mp
    (hermitianTangentLine_def σ p₀ ▸ x.property.1)

/-- No non-absolute point `x` on `hermitianTangentLine σ p₀` lies on its own polar secant. -/
lemma notMem_hermitianPolarSecant_self (p₀ : HermitianUnitalPoint σ)
    (x : {x : ℙ E (Fin 3 → E) // x ∈ hermitianTangentLine σ p₀ ∧ x ≠ p₀.val}) :
    x.val ∉ (hermitianPolarSecant σ p₀ x).val := by
  rw [coe_hermitianPolarSecant]
  exact not_isAbsolutePoint_of_mem_hermitianTangentLine_ne σ p₀ x.property.1 x.property.2

/-- The parallel class of secants associated to a non-absolute point `x` on
`hermitianTangentLine σ p₀`: the polar secant `hermitianPolarSecant σ p₀ x` together with all
secants passing through `x`. -/
noncomputable def hermitianParallelClass [Fintype (HermitianUnitalSecant σ)]
    (p₀ : HermitianUnitalPoint σ)
    (x : {x : ℙ E (Fin 3 → E) // x ∈ hermitianTangentLine σ p₀ ∧ x ≠ p₀.val}) :
    Finset (HermitianUnitalSecant σ) := by
  classical
  exact Finset.univ.filter fun s ↦ s = hermitianPolarSecant σ p₀ x ∨ x.val ∈ s.val

end TangentAndParallelClasses

section ParallelClassAPI

variable {E : Type*} [Field E] [Finite E] {σ : E →+* E}
  [FiniteField.IsQuadraticInvolution σ]

/-- Membership characterization for `Configuration.hermitianParallelClass`. -/
@[simp, grind =] lemma mem_hermitianParallelClass_iff [Fintype (HermitianUnitalSecant σ)]
    {p₀ : HermitianUnitalPoint σ}
    {x : {x : ℙ E (Fin 3 → E) // x ∈ hermitianTangentLine σ p₀ ∧ x ≠ p₀.val}}
    {s : HermitianUnitalSecant σ} :
    s ∈ hermitianParallelClass σ p₀ x ↔ s = hermitianPolarSecant σ p₀ x ∨ x.val ∈ s.val := by
  classical
  simp [hermitianParallelClass]

end ParallelClassAPI

section ParallelClassBasic

variable {E : Type*} [Field E] [Finite E] (σ : E →+* E)
  [FiniteField.IsQuadraticInvolution σ]

/-- Every parallel class `hermitianParallelClass σ p₀ x` contains `hermitianPolarSecant σ p₀ x`. -/
lemma hermitianPolarSecant_mem_hermitianParallelClass [Fintype (HermitianUnitalSecant σ)]
    (p₀ : HermitianUnitalPoint σ)
    (x : {x : ℙ E (Fin 3 → E) // x ∈ hermitianTangentLine σ p₀ ∧ x ≠ p₀.val}) :
    hermitianPolarSecant σ p₀ x ∈ hermitianParallelClass σ p₀ x :=
  mem_hermitianParallelClass_iff.mpr (Or.inl rfl)

/-- Every parallel class `hermitianParallelClass σ p₀ x` is nonempty. -/
lemma nonempty_hermitianParallelClass [Fintype (HermitianUnitalSecant σ)]
    (p₀ : HermitianUnitalPoint σ)
    (x : {x : ℙ E (Fin 3 → E) // x ∈ hermitianTangentLine σ p₀ ∧ x ≠ p₀.val}) :
    (hermitianParallelClass σ p₀ x).Nonempty :=
  ⟨hermitianPolarSecant σ p₀ x, hermitianPolarSecant_mem_hermitianParallelClass σ p₀ x⟩

end ParallelClassBasic

section PartitionAndResolution

variable {E : Type*} [Field E] [Finite E] (σ : E →+* E)
  [FiniteField.IsQuadraticInvolution σ]

/-- Every secant line `s : HermitianUnitalSecant σ` lies in a unique parallel class
`hermitianParallelClass σ p₀ x`. -/
theorem existsUnique_mem_hermitianParallelClass [Fintype (HermitianUnitalSecant σ)]
    (p₀ : HermitianUnitalPoint σ) (s : HermitianUnitalSecant σ) :
    ∃! x : {x : ℙ E (Fin 3 → E) // x ∈ hermitianTangentLine σ p₀ ∧ x ≠ p₀.val},
      s ∈ hermitianParallelClass σ p₀ x := by
  let _ := ofField.projectivePlane E
  let _ : PartialLinear (ℙ E (Fin 3 → E)) (ℙ E (Fin 3 → E)) := inferInstance
  have hπ : IsPolarity (hermitianPolarity σ) := isPolarity_hermitianPolarity σ
  have hs_ne : s.val ≠ hermitianTangentLine σ p₀ := hermitianTangentLine_ne_secant σ p₀ s
  let y := HasPoints.mkPoint (P := ℙ E (Fin 3 → E)) hs_ne
  have hy : y ∈ s.val ∧ y ∈ hermitianTangentLine σ p₀ := HasPoints.mkPoint_ax hs_ne
  have hy_uniq : ∀ z : ℙ E (Fin 3 → E), z ∈ s.val → z ∈ hermitianTangentLine σ p₀ → z = y :=
    fun z hzs hzl ↦ PartialLinear.eq_of_ne_line hs_ne hzs hy.1 hzl hy.2
  by_cases hyp : y = p₀.val
  · let x₀ : ℙ E (Fin 3 → E) := Dual.ofDual ((hermitianPolarity σ).lineEquiv s.val)
    have hx₀_l₀ : x₀ ∈ hermitianTangentLine σ p₀ := by
      have hcomm := hπ.lineEquiv_mem_comm (l := s.val) (m := hermitianTangentLine σ p₀)
      have hpole : Dual.ofDual ((hermitianPolarity σ).lineEquiv (hermitianTangentLine σ p₀)) =
          p₀.val := by
        rw [hermitianTangentLine_def]
        exact hπ p₀.val
      rw [hpole] at hcomm
      exact hcomm.mpr (hyp ▸ hy.1)
    have hx₀_ne : x₀ ≠ p₀.val := fun heq ↦ hs_ne <| by
      have h1 := congrArg (fun p ↦ Dual.ofDual ((hermitianPolarity σ).pointEquiv p)) heq
      have h2 : Dual.ofDual ((hermitianPolarity σ).pointEquiv x₀) = s.val :=
        hπ.pointEquiv_lineEquiv s.val
      rwa [h2, ← hermitianTangentLine_def] at h1
    let x : {x : ℙ E (Fin 3 → E) // x ∈ hermitianTangentLine σ p₀ ∧ x ≠ p₀.val} :=
      ⟨x₀, hx₀_l₀, hx₀_ne⟩
    refine ⟨x, mem_hermitianParallelClass_iff.mpr (Or.inl ?_), ?_⟩
    · apply Subtype.ext
      rw [coe_hermitianPolarSecant]
      exact (hπ.pointEquiv_lineEquiv s.val).symm
    · intro z hz
      rcases mem_hermitianParallelClass_iff.mp hz with hpol | hmem
      · apply Subtype.ext
        have heq1 : Dual.ofDual ((hermitianPolarity σ).pointEquiv z.val) = s.val := by
          rw [← coe_hermitianPolarSecant σ p₀ z]
          exact (congrArg Subtype.val hpol).symm
        have heq2 : Dual.ofDual ((hermitianPolarity σ).lineEquiv s.val) = z.val := by
          rw [← heq1]
          exact hπ z.val
        exact heq2.symm
      · exact absurd ((hy_uniq z.val hmem z.property.1).trans hyp) z.property.2
  · let x : {x : ℙ E (Fin 3 → E) // x ∈ hermitianTangentLine σ p₀ ∧ x ≠ p₀.val} :=
      ⟨y, hy.2, hyp⟩
    refine ⟨x, mem_hermitianParallelClass_iff.mpr (Or.inr hy.1), ?_⟩
    intro z hz
    rcases mem_hermitianParallelClass_iff.mp hz with hpol | hmem
    · exfalso
      have hp₀s : p₀.val ∈ s.val := by
        rw [hpol]
        exact mem_hermitianPolarSecant_base σ p₀ z
      exact hyp (hy_uniq p₀.val hp₀s (mem_hermitianTangentLine_self σ p₀)).symm
    · exact Subtype.ext (hy_uniq z.val hmem z.property.1)

/-- Distinct indices give disjoint parallel classes. -/
lemma disjoint_hermitianParallelClass [Fintype (HermitianUnitalSecant σ)]
    (p₀ : HermitianUnitalPoint σ)
    {x y : {x : ℙ E (Fin 3 → E) // x ∈ hermitianTangentLine σ p₀ ∧ x ≠ p₀.val}} (hne : x ≠ y) :
    Disjoint (hermitianParallelClass σ p₀ x) (hermitianParallelClass σ p₀ y) :=
  Finset.disjoint_left.mpr fun s hsx hsy ↦
    hne ((existsUnique_mem_hermitianParallelClass σ p₀ s).unique hsx hsy)

/-- The indexing map `x ↦ hermitianParallelClass σ p₀ x` is injective. -/
lemma hermitianParallelClass_injective [Fintype (HermitianUnitalSecant σ)]
    (p₀ : HermitianUnitalPoint σ) :
    Function.Injective (hermitianParallelClass σ p₀) := fun x y heq ↦ by
  have hsx := hermitianPolarSecant_mem_hermitianParallelClass σ p₀ x
  have hsy : hermitianPolarSecant σ p₀ x ∈ hermitianParallelClass σ p₀ y := heq ▸ hsx
  exact (existsUnique_mem_hermitianParallelClass σ p₀ _).unique hsx hsy

/-- Every parallel class `hermitianParallelClass σ p₀ x` is a `1`-resolution class of
$\mathcal{H}_q$. -/
theorem isResolutionClass_hermitianParallelClass [Fintype (HermitianUnitalSecant σ)]
    (p₀ : HermitianUnitalPoint σ)
    (x : {x : ℙ E (Fin 3 → E) // x ∈ hermitianTangentLine σ p₀ ∧ x ≠ p₀.val}) :
    IsResolutionClass (HermitianUnitalPoint σ) (hermitianParallelClass σ p₀ x) 1 := by
  let _ := ofField.projectivePlane E
  let _ : PartialLinear (ℙ E (Fin 3 → E)) (ℙ E (Fin 3 → E)) := inferInstance
  have hπ : IsPolarity (hermitianPolarity σ) := isPolarity_hermitianPolarity σ
  rw [isResolutionClass_iff]
  refine ⟨nonempty_hermitianParallelClass σ p₀ x, Nat.one_pos, fun p ↦ ?_⟩
  rw [Nat.card_eq_one_iff_exists]
  by_cases hpp₀ : p = p₀
  · rw [hpp₀]
    refine ⟨⟨⟨hermitianPolarSecant σ p₀ x,
        hermitianPolarSecant_mem_hermitianParallelClass σ p₀ x⟩,
      mem_hermitianPolarSecant_base σ p₀ x⟩, ?_⟩
    rintro ⟨⟨s, hs⟩, hps⟩
    apply Subtype.ext; apply Subtype.ext
    rcases mem_hermitianParallelClass_iff.mp hs with rfl | hxs
    · rfl
    · exfalso
      have hs_eq : s.val = hermitianTangentLine σ p₀ :=
        PartialLinear.eq_of_ne_point x.property.2 hxs (mem_hermitianUnital_iff.mp hps)
          x.property.1 (mem_hermitianTangentLine_self σ p₀)
      exact hermitianTangentLine_ne_secant σ p₀ s hs_eq
  · have hpx : p.val ≠ x.val := fun heq ↦
      not_isAbsolutePoint_of_mem_hermitianTangentLine_ne σ p₀ x.property.1 x.property.2
          (heq ▸ p.property)
    let m := HasLines.mkLine (L := ℙ E (Fin 3 → E)) hpx
    have hm : p.val ∈ m ∧ x.val ∈ m := HasLines.mkLine_ax hpx
    have hm_uniq : ∀ l : ℙ E (Fin 3 → E), p.val ∈ l → x.val ∈ l → l = m :=
      fun l hpl hxl ↦ PartialLinear.eq_of_ne_point hpx hpl hxl hm.1 hm.2
    by_cases hp_pol : p ∈ hermitianPolarSecant σ p₀ x
    · refine ⟨⟨⟨hermitianPolarSecant σ p₀ x,
          hermitianPolarSecant_mem_hermitianParallelClass σ p₀ x⟩, hp_pol⟩, ?_⟩
      rintro ⟨⟨s, hs⟩, hps⟩
      apply Subtype.ext; apply Subtype.ext
      rcases mem_hermitianParallelClass_iff.mp hs with rfl | hxs
      · rfl
      · exfalso
        have hxp : x.val ∈ Dual.ofDual ((hermitianPolarity σ).pointEquiv p.val) :=
          hπ.mem_pointEquiv_comm.mp (by simpa [coe_hermitianPolarSecant] using hp_pol)
        have hpol_eq : Dual.ofDual ((hermitianPolarity σ).pointEquiv p.val) = m :=
          hm_uniq _ p.property hxp
        have hs_eq : s.val = m := hm_uniq s.val (mem_hermitianUnital_iff.mp hps) hxs
        have hm_abs : IsAbsoluteLine (hermitianPolarity σ) m := by
          rw [← hpol_eq]
          exact hπ.isAbsoluteLine_pointEquiv_iff.mpr p.property
        exact s.property (hs_eq ▸ hm_abs)
    · have hm_sec : ¬ IsAbsoluteLine (hermitianPolarity σ) m := fun hm_abs ↦ by
        obtain ⟨l, _, hl_uniq⟩ := hπ.existsUnique_absoluteLine_mem p.property
        have hm_eq : m = Dual.ofDual ((hermitianPolarity σ).pointEquiv p.val) :=
          (hl_uniq m ⟨hm.1, hm_abs⟩).trans
            (hl_uniq (Dual.ofDual ((hermitianPolarity σ).pointEquiv p.val))
              ⟨p.property, hπ.isAbsoluteLine_pointEquiv_iff.mpr p.property⟩).symm
        have hxp : x.val ∈ Dual.ofDual ((hermitianPolarity σ).pointEquiv p.val) := hm_eq ▸ hm.2
        exact hp_pol (by
          rw [mem_hermitianUnital_iff, coe_hermitianPolarSecant]
          exact hπ.mem_pointEquiv_comm.mp hxp)
      let sm : HermitianUnitalSecant σ := ⟨m, hm_sec⟩
      have hsm_mem : sm ∈ hermitianParallelClass σ p₀ x :=
        mem_hermitianParallelClass_iff.mpr (Or.inr hm.2)
      refine ⟨⟨⟨sm, hsm_mem⟩, hm.1⟩, ?_⟩
      rintro ⟨⟨s, hs⟩, hps⟩
      apply Subtype.ext; apply Subtype.ext
      rcases mem_hermitianParallelClass_iff.mp hs with hpol | hxs
      · exact absurd (hpol ▸ hps) hp_pol
      · exact Subtype.ext (hm_uniq s.val (mem_hermitianUnital_iff.mp hps) hxs)

/-- Every parallel class `hermitianParallelClass σ p₀ x` contains exactly `q ^ 2 - q + 1` secant
lines, where `q = Nat.card (σ.eqLocusField (RingHom.id E))`. -/
theorem card_hermitianParallelClass [Fintype (HermitianUnitalSecant σ)]
    (p₀ : HermitianUnitalPoint σ)
    (x : {x : ℙ E (Fin 3 → E) // x ∈ hermitianTangentLine σ p₀ ∧ x ≠ p₀.val}) :
    (hermitianParallelClass σ p₀ x).card =
      Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 -
        Nat.card (σ.eqLocusField (RingHom.id E)) + 1 := by
  let q := Nat.card (σ.eqLocusField (RingHom.id E))
  have hq : 1 < q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  let _ := Fintype.ofFinite (HermitianUnitalPoint σ)
  let _ := instIsSteinerTwoDesignHermitianUnital σ
  have hmul := (isResolutionClass_hermitianParallelClass σ p₀ x).card_mul_eq_card_mul_alpha
    (k := q + 1)
  rw [mul_one, ← Nat.card_eq_fintype_card, natCard_hermitianUnitalPoint σ] at hmul
  have hle : q ≤ q ^ 2 := by nlinarith
  have hfac : q ^ 3 + 1 = (q + 1) * (q ^ 2 - q + 1) := by
    zify [hle]; ring
  rw [hfac] at hmul
  exact Nat.mul_left_cancel (by omega) hmul

/-- Explicit `Finpartition` of `Finset.univ : Finset (HermitianUnitalSecant σ)` into the parallel
classes `hermitianParallelClass σ p₀ x`. -/
noncomputable def hermitianUnitalResolution
    [Fintype (HermitianUnitalSecant σ)] [DecidableEq (HermitianUnitalSecant σ)]
    (p₀ : HermitianUnitalPoint σ) :
    Finpartition (Finset.univ : Finset (HermitianUnitalSecant σ)) :=
  let _ := Fintype.ofFinite
    {x : ℙ E (Fin 3 → E) // x ∈ hermitianTangentLine σ p₀ ∧ x ≠ p₀.val}
  Finpartition.ofExistsUnique
    (Finset.univ.image (hermitianParallelClass σ p₀))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun s _ ↦ by
      obtain ⟨x, hx, huniq⟩ := existsUnique_mem_hermitianParallelClass σ p₀ s
      refine ⟨hermitianParallelClass σ p₀ x,
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hx⟩, ?_⟩
      rintro C ⟨hC, hsC⟩
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hC
      rw [huniq y hsC])
    (fun hmem ↦ by
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hmem
      obtain ⟨s, hs⟩ := nonempty_hermitianParallelClass σ p₀ x
      rw [hx] at hs
      exact Finset.notMem_empty s hs)

end PartitionAndResolution

section ResolutionAPI

variable {E : Type*} [Field E] [Finite E] {σ : E →+* E}
  [FiniteField.IsQuadraticInvolution σ]

/-- Characterization of the parts of `Configuration.hermitianUnitalResolution`. -/
lemma mem_parts_hermitianUnitalResolution_iff
    [Fintype (HermitianUnitalSecant σ)] [DecidableEq (HermitianUnitalSecant σ)]
    {p₀ : HermitianUnitalPoint σ} {C : Finset (HermitianUnitalSecant σ)} :
    C ∈ (hermitianUnitalResolution σ p₀).parts ↔
      ∃ x : {x : ℙ E (Fin 3 → E) // x ∈ hermitianTangentLine σ p₀ ∧ x ≠ p₀.val},
        hermitianParallelClass σ p₀ x = C := by
  rw [hermitianUnitalResolution, Finpartition.ofExistsUnique_parts, Finset.mem_image]
  exact exists_congr fun x ↦ by simp

end ResolutionAPI

section ResolutionTheorems

variable {E : Type*} [Field E] [Finite E] (σ : E →+* E)
  [FiniteField.IsQuadraticInvolution σ]

/-- `hermitianUnitalResolution σ p₀` is a `1`-resolution of $\mathcal{H}_q$. -/
theorem isAlphaResolution_hermitianUnitalResolution
    [Fintype (HermitianUnitalSecant σ)] [DecidableEq (HermitianUnitalSecant σ)]
    (p₀ : HermitianUnitalPoint σ) :
    IsAlphaResolution (HermitianUnitalPoint σ) (hermitianUnitalResolution σ p₀) 1 := by
  rw [isAlphaResolution_iff]
  intro C hC
  obtain ⟨x, rfl⟩ := mem_parts_hermitianUnitalResolution_iff.mp hC
  exact isResolutionClass_hermitianParallelClass σ p₀ x

/-- The number of parallel classes in `hermitianUnitalResolution σ p₀` is `q ^ 2`, where
`q = Nat.card (σ.eqLocusField (RingHom.id E))`. -/
theorem card_parts_hermitianUnitalResolution
    [Fintype (HermitianUnitalSecant σ)] [DecidableEq (HermitianUnitalSecant σ)]
    (p₀ : HermitianUnitalPoint σ) :
    (hermitianUnitalResolution σ p₀).parts.card =
      Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 := by
  have h1 := (isAlphaResolution_hermitianUnitalResolution σ p₀).lineCount_eq p₀
  rw [mul_one, lineCount_hermitianUnitalPoint σ p₀] at h1
  exact h1.symm

/-- Every tangent line `hermitianTangentLine σ p₀` contains exactly `q ^ 2` non-absolute points
other than `p₀`. -/
theorem natCard_hermitianTangentNonAbsolute (p₀ : HermitianUnitalPoint σ) :
    Nat.card {x : ℙ E (Fin 3 → E) // x ∈ hermitianTangentLine σ p₀ ∧ x ≠ p₀.val} =
      Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 := by
  classical
  let _ := Fintype.ofFinite (HermitianUnitalSecant σ)
  let _ := Fintype.ofFinite
    {x : ℙ E (Fin 3 → E) // x ∈ hermitianTangentLine σ p₀ ∧ x ≠ p₀.val}
  have himg : Finset.univ.image (hermitianParallelClass σ p₀) =
      (hermitianUnitalResolution σ p₀).parts := by
    ext C
    rw [mem_parts_hermitianUnitalResolution_iff, Finset.mem_image]
    exact exists_congr fun x ↦ by simp
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.card_image_of_injective _ (hermitianParallelClass_injective σ p₀), himg]
  exact card_parts_hermitianUnitalResolution σ p₀

/-- Every parallel class `C` in `hermitianUnitalResolution σ p₀` has cardinality
`q ^ 2 - q + 1`. -/
theorem card_eq_of_mem_parts_hermitianUnitalResolution
    [Fintype (HermitianUnitalSecant σ)] [DecidableEq (HermitianUnitalSecant σ)]
    {p₀ : HermitianUnitalPoint σ} {C : Finset (HermitianUnitalSecant σ)}
    (hC : C ∈ (hermitianUnitalResolution σ p₀).parts) :
    C.card = Nat.card (σ.eqLocusField (RingHom.id E)) ^ 2 -
      Nat.card (σ.eqLocusField (RingHom.id E)) + 1 := by
  obtain ⟨x, rfl⟩ := mem_parts_hermitianUnitalResolution_iff.mp hC
  exact card_hermitianParallelClass σ p₀ x

/-- Every classical Hermitian unital $\mathcal{H}_q$ is resolvable (`1`-resolvable). -/
theorem isResolvable_hermitianUnital
    [Fintype (HermitianUnitalSecant σ)] [DecidableEq (HermitianUnitalSecant σ)] :
    IsResolvable (HermitianUnitalPoint σ) (HermitianUnitalSecant σ) := by
  rw [isResolvable_iff, isAlphaResolvable_iff]
  obtain ⟨p₀⟩ := nonempty_hermitianUnitalPoint σ
  exact ⟨hermitianUnitalResolution σ p₀, isAlphaResolution_hermitianUnitalResolution σ p₀⟩

end ResolutionTheorems

section PrimePowerAndWitness

/-- For every prime power `q`, there exists a finite resolvable Steiner `2`-design realizing
$\mathcal{H}_q$ with parameters `(v, b, r, k, λ) = (q ^ 3 + 1, q ^ 2 * (q ^ 2 - q + 1), q ^ 2,
q + 1, 1)`. -/
theorem exists_resolvable_hermitianUnital_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L) (_ : DecidableEq L),
      IsBlockDesign P L (q + 1) 1 ∧ IsTactical P L (q ^ 2) (q + 1) ∧
      IsResolvable P L ∧ Nat.card P = q ^ 3 + 1 ∧ Nat.card L = q ^ 2 * (q ^ 2 - q + 1) := by
  classical
  obtain ⟨E, _, _, σ, _, hqcard⟩ := exists_quadraticInvolution_of_isPrimePow hq
  let _ := Fintype.ofFinite (HermitianUnitalPoint σ)
  let _ := Fintype.ofFinite (HermitianUnitalSecant σ)
  let _ : IsSteinerTwoDesign (HermitianUnitalPoint σ) (HermitianUnitalSecant σ) (q + 1) := by
    rw [← hqcard]
    exact instIsSteinerTwoDesignHermitianUnital σ
  have htac : IsTactical (HermitianUnitalPoint σ) (HermitianUnitalSecant σ)
      (q ^ 2) (q + 1) :=
    { finite_linesThrough := fun _ ↦ inferInstance
      lineCount_eq := fun p ↦ by rw [lineCount_hermitianUnitalPoint σ p, hqcard]
      finite_pointsOn := fun _ ↦ inferInstance
      pointCount_eq := IsLineRegular.pointCount_eq }
  refine ⟨HermitianUnitalPoint σ, HermitianUnitalSecant σ, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, htac, isResolvable_hermitianUnital σ, ?_, ?_⟩
  · rw [natCard_hermitianUnitalPoint σ, hqcard]
  · rw [natCard_hermitianUnitalSecant σ, hqcard]

private lemma natCard_eqLocusField_galoisField_two_two :
    Nat.card ((iterateFrobenius (GaloisField 2 2) 2 1).eqLocusField
      (RingHom.id (GaloisField 2 2))) = 2 := by
  have hsq : Nat.card ((iterateFrobenius (GaloisField 2 2) 2 1).eqLocusField
      (RingHom.id (GaloisField 2 2))) ^ 2 = 2 ^ 2 := by
    rw [← FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq
        (σ := iterateFrobenius (GaloisField 2 2) 2 1),
      GaloisField.card 2 2 two_ne_zero]
  exact Nat.pow_left_injective two_ne_zero hsq

/-- Concrete `q = 2` witness on `GaloisField 2 2`: $\mathcal{H}_2$ is a resolvable
`(9, 12, 4, 3, 1)`-block design whose resolution consists of `4` parallel classes of size `3`. -/
theorem hermitianUnital_galoisField_two_two_resolvable :
    let σ := iterateFrobenius (GaloisField 2 2) 2 1
    ∃ (_ : Fintype (HermitianUnitalSecant σ)) (_ : DecidableEq (HermitianUnitalSecant σ)),
      Nat.card (HermitianUnitalPoint σ) = 9 ∧
      Nat.card (HermitianUnitalSecant σ) = 12 ∧
      IsTactical (HermitianUnitalPoint σ) (HermitianUnitalSecant σ) 4 3 ∧
      IsBlockDesign (HermitianUnitalPoint σ) (HermitianUnitalSecant σ) 3 1 ∧
      IsResolvable (HermitianUnitalPoint σ) (HermitianUnitalSecant σ) ∧
      (∀ p₀ : HermitianUnitalPoint σ,
        (hermitianUnitalResolution σ p₀).parts.card = 4 ∧
        ∀ C ∈ (hermitianUnitalResolution σ p₀).parts, C.card = 3) := by
  classical
  let σ := iterateFrobenius (GaloisField 2 2) 2 1
  let _ := Fintype.ofFinite (HermitianUnitalSecant σ)
  have hq := natCard_eqLocusField_galoisField_two_two
  have hbd : IsBlockDesign (HermitianUnitalPoint σ) (HermitianUnitalSecant σ) 3 1 := by
    have hst := instIsSteinerTwoDesignHermitianUnital σ
    rw [hq] at hst
    exact hst.toIsBlockDesign
  have htac : IsTactical (HermitianUnitalPoint σ) (HermitianUnitalSecant σ) 4 3 :=
    { finite_linesThrough := fun _ ↦ inferInstance
      lineCount_eq := fun p ↦ by rw [lineCount_hermitianUnitalPoint σ p, hq]; norm_num
      finite_pointsOn := fun _ ↦ inferInstance
      pointCount_eq := IsLineRegular.pointCount_eq }
  refine ⟨inferInstance, inferInstance, ?_, ?_, htac, hbd,
    isResolvable_hermitianUnital σ, fun p₀ ↦ ⟨?_, fun C hC ↦ ?_⟩⟩
  · rw [natCard_hermitianUnitalPoint σ, hq]; norm_num
  · rw [natCard_hermitianUnitalSecant σ, hq]; norm_num
  · rw [card_parts_hermitianUnitalResolution σ p₀, hq]; norm_num
  · rw [card_eq_of_mem_parts_hermitianUnitalResolution σ hC, hq]; norm_num

end PrimePowerAndWitness

end Configuration
