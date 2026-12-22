module

public import Mathlib.FieldTheory.Finite.Trace
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic

/-!
# Subfield Subcodes, Trace Codes, Delsarte Duality, and Galois Invariance

Subfield subcodes `PaperLib.InformationTheory.subfieldSubcode`, trace codes
`PaperLib.InformationTheory.traceCode`, and Galois-closed codes
`PaperLib.InformationTheory.IsGaloisClosedCode` over extensions of rings and fields, proved under
standard Lean axioms together with Delsarte's subfield–trace duality theorem and the
Giorgetti–Previtali Galois invariance characterization:

1. Definition, membership, monotonicity, and lattice APIs for
   `PaperLib.InformationTheory.subfieldSubcode`, `PaperLib.InformationTheory.traceCode`, and
   `PaperLib.InformationTheory.IsGaloisClosedCode`, including closure of Galois-closed codes under
   `Submodule.euclideanDual`.
2. Delsarte's theorem (`PaperLib.InformationTheory.euclideanDual_traceCode`,
   `PaperLib.InformationTheory.euclideanDual_subfieldSubcode`) across finite separable field
   extensions, via nondegeneracy of `Algebra.traceForm` and double Euclidean duality, together
   with finite-field specializations.
3. Trace surjectivity (`PaperLib.InformationTheory.trace_surjective_of_finite`), the general
   inclusion `subfieldSubcode F C ≤ traceCode F C` when `Algebra.trace F E` is surjective, and the
   Giorgetti–Previtali theorem
   (`PaperLib.InformationTheory.traceCode_eq_subfieldSubcode_of_isGaloisClosedCode` and its dual
   and finite-field corollaries) equating `traceCode F C` and `subfieldSubcode F C` for
   Galois-closed codes.
4. Concrete `[Nontrivial]` positive and negative witnesses over `ZMod 2` and `GaloisField 2 2` on
   `Fin 3`.

## Main definitions

- `PaperLib.InformationTheory.subfieldSubcode`: subfield subcode of an `E`-linear code over `F`.
- `PaperLib.InformationTheory.traceCode`: coordinatewise trace code of an `E`-linear code over `F`.
- `PaperLib.InformationTheory.IsGaloisClosedCode`: predicate for codes invariant under all
  `F`-algebra automorphisms of `E`.

## Main results

- `PaperLib.InformationTheory.euclideanDual_traceCode`,
  `PaperLib.InformationTheory.euclideanDual_subfieldSubcode`,
  `PaperLib.InformationTheory.euclideanDual_traceCode_of_finite`,
  `PaperLib.InformationTheory.euclideanDual_subfieldSubcode_of_finite`: Delsarte's subfield–trace
  duality identities.
- `PaperLib.InformationTheory.trace_surjective_of_finite`,
  `PaperLib.InformationTheory.subfieldSubcode_le_traceCode_of_surjective`,
  `PaperLib.InformationTheory.traceCode_le_subfieldSubcode_of_isGaloisClosedCode`,
  `PaperLib.InformationTheory.traceCode_eq_subfieldSubcode_of_isGaloisClosedCode`,
  `PaperLib.InformationTheory.traceCode_euclideanDual_eq_subfieldSubcode_of_isGaloisClosedCode`,
  `PaperLib.InformationTheory.traceCode_eq_subfieldSubcode_of_finite`,
  `PaperLib.InformationTheory.traceCode_euclideanDual_eq_subfieldSubcode_of_finite`: trace
  surjectivity and Giorgetti–Previtali Galois invariance characterization.
- `PaperLib.InformationTheory.isGaloisClosedCode_singleParityCheckCode_galoisField`,
  `PaperLib.InformationTheory.traceCode_singleParityCheckCode_galoisField`,
  `PaperLib.InformationTheory.exists_span_singleton_not_isGaloisClosedCode`,
  `PaperLib.InformationTheory.exists_nontrivial_isGaloisClosedCode`,
  `PaperLib.InformationTheory.exists_nontrivial_not_isGaloisClosedCode`: concrete positive and
  negative witnesses over `ZMod 2` and `GaloisField 2 2` on `Fin 3`.

## References

- P. Delsarte, *On subfield subcodes of modified Reed–Solomon codes*, IEEE Trans. Inform. Theory
  **21** (1975), 575–576, doi:10.1109/tit.1975.1055435.
- M. Giorgetti and A. Previtali, *Galois invariance, trace codes and subfield subcodes*, Finite
  Fields Appl. **16** (2010), 96–99, doi:10.1016/j.ffa.2010.01.002.
- H. Stichtenoth and C. Voss, *Generalized Hamming weights of trace codes*, IEEE Trans. Inform.
  Theory **40** (1994), 554–558, doi:10.1109/18.312185.
- W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, Cambridge, 2003, ISBN 978-0-521-78280-7.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Math. Library **16**, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3.
* Qianqian Yan, Junling Zhou, *Infinite Families of Linear Codes Supporting More t-Designs*,
  arXiv:2106.10903 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.InformationTheory

open Finset Matrix Submodule TauCeti

section SubfieldSubcode

variable (F : Type*) [CommSemiring F] {E ι : Type*} [Semiring E] [Algebra F E]

/-- The *subfield subcode* `subfieldSubcode F C` of an `E`-linear code `C : Submodule E (ι → E)`,
consisting of all `F`-valued words whose coordinatewise image under `algebraMap F E` lies in `C`.
-/
@[expose] def subfieldSubcode (C : Submodule E (ι → E)) : Submodule F (ι → F) :=
  (C.restrictScalars F).comap ((Algebra.linearMap F E).compLeft ι)

/-- Definitional characterization of `PaperLib.InformationTheory.subfieldSubcode` as a
`Submodule.comap`. -/
theorem subfieldSubcode_def (C : Submodule E (ι → E)) :
    subfieldSubcode F C = (C.restrictScalars F).comap ((Algebra.linearMap F E).compLeft ι) := rfl

variable {F}

/-- A word `x : ι → F` belongs to `subfieldSubcode F C` iff `fun i ↦ algebraMap F E (x i)`
belongs to `C`. -/
@[simp, grind =]
theorem mem_subfieldSubcode {C : Submodule E (ι → E)} {x : ι → F} :
    x ∈ subfieldSubcode F C ↔ (fun i ↦ algebraMap F E (x i)) ∈ C := Iff.rfl

/-- Passing to subfield subcodes is monotone in the ambient code. -/
@[gcongr]
theorem subfieldSubcode_mono {C D : Submodule E (ι → E)} (hCD : C ≤ D) :
    subfieldSubcode F C ≤ subfieldSubcode F D :=
  fun _ hx ↦ hCD hx

/-- `subfieldSubcode F` is monotone on `Submodule E (ι → E)`. -/
theorem subfieldSubcode_monotone :
    Monotone (subfieldSubcode F (E := E) (ι := ι)) :=
  fun _ _ hCD ↦ subfieldSubcode_mono hCD

variable (F)

/-- The subfield subcode of the whole word space `⊤` is `⊤`. -/
@[simp]
theorem subfieldSubcode_top :
    subfieldSubcode F (⊤ : Submodule E (ι → E)) = ⊤ := by
  ext x; simp

/-- Under `FaithfulSMul F E`, the subfield subcode of `⊥` is `⊥`. -/
@[simp]
theorem subfieldSubcode_bot [FaithfulSMul F E] :
    subfieldSubcode F (⊥ : Submodule E (ι → E)) = ⊥ := by
  ext x
  simp only [mem_subfieldSubcode, mem_bot, funext_iff, Pi.zero_apply]
  refine ⟨fun h i ↦ (FaithfulSMul.algebraMap_injective F E) ((h i).trans (map_zero _).symm),
    fun h i ↦ by rw [h i, map_zero]⟩

/-- Subfield subcodes distribute over meets (`⊓`). -/
@[simp]
theorem subfieldSubcode_inf (C D : Submodule E (ι → E)) :
    subfieldSubcode F (C ⊓ D) = subfieldSubcode F C ⊓ subfieldSubcode F D := by
  ext x; simp

end SubfieldSubcode

section TraceCode

variable (F : Type*) [CommRing F] {E ι : Type*} [CommRing E] [Algebra F E]

/-- The *trace code* `traceCode F C` of an `E`-linear code `C : Submodule E (ι → E)`, obtained by
applying `Algebra.trace F E` coordinatewise to each codeword of `C`. -/
@[expose] noncomputable def traceCode (C : Submodule E (ι → E)) : Submodule F (ι → F) :=
  (C.restrictScalars F).map ((Algebra.trace F E).compLeft ι)

/-- Definitional characterization of `PaperLib.InformationTheory.traceCode` as a
`Submodule.map`. -/
theorem traceCode_def (C : Submodule E (ι → E)) :
    traceCode F C = (C.restrictScalars F).map ((Algebra.trace F E).compLeft ι) := rfl

variable {F}

/-- A word `x : ι → F` belongs to `traceCode F C` iff there exists `c ∈ C` with
`fun i ↦ Algebra.trace F E (c i) = x`. -/
@[simp, grind =]
theorem mem_traceCode {C : Submodule E (ι → E)} {x : ι → F} :
    x ∈ traceCode F C ↔ ∃ c ∈ C, (fun i ↦ Algebra.trace F E (c i)) = x := by
  rw [traceCode_def, Submodule.mem_map]; rfl

/-- Coordinatewise trace of any codeword `c ∈ C` belongs to `traceCode F C`. -/
theorem trace_mem_traceCode {C : Submodule E (ι → E)} {c : ι → E} (hc : c ∈ C) :
    (fun i ↦ Algebra.trace F E (c i)) ∈ traceCode F C :=
  mem_traceCode.mpr ⟨c, hc, rfl⟩

/-- Passing to trace codes is monotone in the ambient code. -/
@[gcongr]
theorem traceCode_mono {C D : Submodule E (ι → E)} (hCD : C ≤ D) :
    traceCode F C ≤ traceCode F D := by
  rintro _ hx
  obtain ⟨c, hc, rfl⟩ := mem_traceCode.mp hx
  exact trace_mem_traceCode (hCD hc)

/-- `traceCode F` is monotone on `Submodule E (ι → E)`. -/
theorem traceCode_monotone : Monotone (traceCode F (E := E) (ι := ι)) :=
  fun _ _ hCD ↦ traceCode_mono hCD

variable (F)

/-- The trace code of the zero code `⊥` is `⊥`. -/
@[simp]
theorem traceCode_bot : traceCode F (⊥ : Submodule E (ι → E)) = ⊥ := by
  rw [traceCode_def, restrictScalars_bot, Submodule.map_bot]

/-- Trace codes distribute over joins (`⊔`). -/
@[simp]
theorem traceCode_sup (C D : Submodule E (ι → E)) :
    traceCode F (C ⊔ D) = traceCode F C ⊔ traceCode F D := by
  rw [traceCode_def, restrictScalars_sup, Submodule.map_sup]; rfl

/-- When `Algebra.trace F E` is surjective, the trace code of `⊤` is `⊤`. -/
theorem traceCode_top_of_surjective (hsurj : Function.Surjective (Algebra.trace F E)) :
    traceCode F (⊤ : Submodule E (ι → E)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  choose g hg using fun i ↦ hsurj (x i)
  exact mem_traceCode.mpr ⟨g, mem_top, funext hg⟩

end TraceCode

section GaloisClosed

variable (F : Type*) {E ι : Type*} [CommSemiring F] [Semiring E] [Algebra F E]

/-- A code `C : Submodule E (ι → E)` is *Galois-closed* over `F` if it is stable under
coordinatewise application of every `F`-algebra automorphism `σ : E ≃ₐ[F] E`. -/
@[expose] def IsGaloisClosedCode (C : Submodule E (ι → E)) : Prop :=
  ∀ σ : E ≃ₐ[F] E, ∀ c ∈ C, (fun i ↦ σ (c i)) ∈ C

/-- Definitional unfolding of `PaperLib.InformationTheory.IsGaloisClosedCode`. -/
theorem isGaloisClosedCode_def (C : Submodule E (ι → E)) :
    IsGaloisClosedCode F C ↔ ∀ σ : E ≃ₐ[F] E, ∀ c ∈ C, (fun i ↦ σ (c i)) ∈ C := Iff.rfl

variable {F}

/-- Characterization of `PaperLib.InformationTheory.IsGaloisClosedCode`. -/
theorem isGaloisClosedCode_iff {C : Submodule E (ι → E)} :
    IsGaloisClosedCode F C ↔ ∀ σ : E ≃ₐ[F] E, ∀ c ∈ C, (fun i ↦ σ (c i)) ∈ C := Iff.rfl

variable (F) in
/-- The whole word space `⊤` is Galois-closed over `F`. -/
theorem isGaloisClosedCode_top : IsGaloisClosedCode F (⊤ : Submodule E (ι → E)) :=
  fun _ _ _ ↦ mem_top

variable (F) in
/-- The zero code `⊥` is Galois-closed over `F`. -/
theorem isGaloisClosedCode_bot : IsGaloisClosedCode F (⊥ : Submodule E (ι → E)) := by
  intro σ c hc
  rw [mem_bot] at hc ⊢
  ext i; simp [hc]

/-- The meet `C ⊓ D` of two Galois-closed codes over `F` is Galois-closed over `F`. -/
theorem IsGaloisClosedCode.inf {C D : Submodule E (ι → E)}
    (hC : IsGaloisClosedCode F C) (hD : IsGaloisClosedCode F D) :
    IsGaloisClosedCode F (C ⊓ D) :=
  fun σ c ⟨hcC, hcD⟩ ↦ ⟨hC σ c hcC, hD σ c hcD⟩

/-- The join `C ⊔ D` of two Galois-closed codes over `F` is Galois-closed over `F`. -/
theorem IsGaloisClosedCode.sup {C D : Submodule E (ι → E)}
    (hC : IsGaloisClosedCode F C) (hD : IsGaloisClosedCode F D) :
    IsGaloisClosedCode F (C ⊔ D) := by
  intro σ x hx
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_sup.mp hx
  have hsum : (fun i ↦ σ ((c + d) i)) = (fun i ↦ σ (c i)) + (fun i ↦ σ (d i)) := by
    ext i; simp [map_add]
  rw [hsum]
  exact add_mem_sup (hC σ c hc) (hD σ d hd)

end GaloisClosed

/-- If `C` is Galois-closed over `F` on a finite coordinate set `ι`, then its Euclidean dual
`C.euclideanDual` is also Galois-closed over `F`. -/
theorem IsGaloisClosedCode.euclideanDual {F E ι : Type*} [CommRing F] [CommRing E] [Algebra F E]
    [Fintype ι] {C : Submodule E (ι → E)} (hC : IsGaloisClosedCode F C) :
    IsGaloisClosedCode F C.euclideanDual := by
  intro σ y hy
  rw [mem_euclideanDual] at hy ⊢
  intro c hc
  have hmem : (fun i ↦ σ.symm (c i)) ∈ C := hC σ.symm c hc
  have hdot : (fun i ↦ σ.symm (c i)) ⬝ᵥ y = 0 := hy _ hmem
  have hmap := congrArg σ hdot
  rw [map_zero, dotProduct, map_sum] at hmap
  rw [dotProduct, ← hmap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, AlgEquiv.apply_symm_apply]

section DelsarteDuality

variable (F : Type*) [Field F] {E ι : Type*} [Field E] [Algebra F E] [Fintype ι]

/-- **Delsarte's subfield–trace duality theorem (first identity)**: for any finite separable field
extension `E / F` and linear code `C : LinearCode E ι`,
`(traceCode F C).euclideanDual = subfieldSubcode F C.euclideanDual`. -/
theorem euclideanDual_traceCode [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (C : LinearCode E ι) :
    (traceCode F C).euclideanDual = subfieldSubcode F C.euclideanDual := by
  ext x
  rw [mem_euclideanDual, mem_subfieldSubcode, mem_euclideanDual]
  have htrace_dot : ∀ c : ι → E,
      (fun i ↦ Algebra.trace F E (c i)) ⬝ᵥ x =
        Algebra.trace F E (c ⬝ᵥ fun i ↦ algebraMap F E (x i)) := by
    intro c
    simp only [dotProduct, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm (Algebra.trace F E (c i)) (x i), ← smul_eq_mul, ← LinearMap.map_smul,
      Algebra.smul_def, mul_comm (algebraMap F E (x i)) (c i)]
  constructor
  · intro hx c hc
    refine (traceForm_nondegenerate F E).2 (c ⬝ᵥ fun i ↦ algebraMap F E (x i)) fun a ↦ ?_
    rw [Algebra.traceForm_apply, ← smul_eq_mul, ← smul_dotProduct]
    have hac := hx _ (trace_mem_traceCode (C.smul_mem a hc))
    rwa [htrace_dot] at hac
  · intro hx y hy
    obtain ⟨c, hc, rfl⟩ := mem_traceCode.mp hy
    rw [htrace_dot, hx c hc, map_zero]

/-- **Delsarte's subfield–trace duality theorem (second identity)**: for any finite separable field
extension `E / F` and linear code `C : LinearCode E ι`,
`(subfieldSubcode F C).euclideanDual = traceCode F C.euclideanDual`. -/
theorem euclideanDual_subfieldSubcode [FiniteDimensional F E] [Algebra.IsSeparable F E]
    (C : LinearCode E ι) :
    (subfieldSubcode F C).euclideanDual = traceCode F C.euclideanDual := by
  rw [← Submodule.euclideanDual_euclideanDual (traceCode F C.euclideanDual),
    euclideanDual_traceCode, Submodule.euclideanDual_euclideanDual]

/-- Delsarte's first duality identity specialized to finite field extensions `E / F`. -/
theorem euclideanDual_traceCode_of_finite [Finite E] (C : LinearCode E ι) :
    (traceCode F C).euclideanDual = subfieldSubcode F C.euclideanDual := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  exact euclideanDual_traceCode F C

/-- Delsarte's second duality identity specialized to finite field extensions `E / F`. -/
theorem euclideanDual_subfieldSubcode_of_finite [Finite E] (C : LinearCode E ι) :
    (subfieldSubcode F C).euclideanDual = traceCode F C.euclideanDual := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  exact euclideanDual_subfieldSubcode F C

end DelsarteDuality

section GaloisInvariance

/-- Every extension of finite fields `E / F` has surjective trace `Algebra.trace F E : E → F`. -/
theorem trace_surjective_of_finite (F E : Type*) [Field F] [Field E] [Finite E] [Algebra F E] :
    Function.Surjective (Algebra.trace F E) := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  exact Algebra.trace_surjective F E

/-- Whenever `Algebra.trace F E` is surjective, `subfieldSubcode F C ≤ traceCode F C`. -/
theorem subfieldSubcode_le_traceCode_of_surjective {F E ι : Type*} [CommRing F] [CommRing E]
    [Algebra F E] (hsurj : Function.Surjective (Algebra.trace F E)) (C : Submodule E (ι → E)) :
    subfieldSubcode F C ≤ traceCode F C := by
  obtain ⟨α, hα⟩ := hsurj 1
  intro x hx
  rw [mem_subfieldSubcode] at hx
  refine mem_traceCode.mpr ⟨α • (fun i ↦ algebraMap F E (x i)), C.smul_mem α hx, ?_⟩
  ext i
  rw [Pi.smul_apply, smul_eq_mul, mul_comm α, ← Algebra.smul_def, LinearMap.map_smul,
    hα, smul_eq_mul, mul_one]

/-- For a finite Galois extension `E / F`, every Galois-closed code `C` satisfies
`traceCode F C ≤ subfieldSubcode F C`. -/
theorem traceCode_le_subfieldSubcode_of_isGaloisClosedCode {F E ι : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E] {C : LinearCode E ι}
    (hC : IsGaloisClosedCode F C) : traceCode F C ≤ subfieldSubcode F C := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := mem_traceCode.mp hx
  rw [mem_subfieldSubcode]
  have hsum : (fun i ↦ algebraMap F E (Algebra.trace F E (c i))) =
      ∑ σ : E ≃ₐ[F] E, (fun i ↦ σ (c i)) := by
    ext i
    rw [Finset.sum_apply, trace_eq_sum_automorphisms]
  rw [hsum]
  exact C.sum_mem fun σ _ ↦ hC σ c hc

/-- **Giorgetti–Previtali theorem**: over a finite Galois extension `E / F` with surjective trace,
every Galois-closed code `C` satisfies `traceCode F C = subfieldSubcode F C`. -/
theorem traceCode_eq_subfieldSubcode_of_isGaloisClosedCode {F E ι : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (hsurj : Function.Surjective (Algebra.trace F E)) {C : LinearCode E ι}
    (hC : IsGaloisClosedCode F C) : traceCode F C = subfieldSubcode F C :=
  le_antisymm (traceCode_le_subfieldSubcode_of_isGaloisClosedCode hC)
    (subfieldSubcode_le_traceCode_of_surjective hsurj C)

/-- Over a finite Galois extension `E / F` with surjective trace, the Euclidean dual of a
Galois-closed code `C` also satisfies `traceCode F C.euclideanDual = subfieldSubcode F
C.euclideanDual`. -/
theorem traceCode_euclideanDual_eq_subfieldSubcode_of_isGaloisClosedCode {F E ι : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] [Fintype ι]
    (hsurj : Function.Surjective (Algebra.trace F E)) {C : LinearCode E ι}
    (hC : IsGaloisClosedCode F C) :
    traceCode F C.euclideanDual = subfieldSubcode F C.euclideanDual :=
  traceCode_eq_subfieldSubcode_of_isGaloisClosedCode hsurj hC.euclideanDual

/-- Giorgetti–Previtali theorem for finite fields: for any extension of finite fields `E / F`,
every Galois-closed code `C` satisfies `traceCode F C = subfieldSubcode F C`. -/
theorem traceCode_eq_subfieldSubcode_of_finite {F E ι : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {C : LinearCode E ι} (hC : IsGaloisClosedCode F C) :
    traceCode F C = subfieldSubcode F C := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  exact traceCode_eq_subfieldSubcode_of_isGaloisClosedCode (trace_surjective_of_finite F E) hC

/-- For any extension of finite fields `E / F` and finite coordinate set `ι`, the Euclidean dual of
a Galois-closed code `C` satisfies `traceCode F C.euclideanDual = subfieldSubcode F
C.euclideanDual`. -/
theorem traceCode_euclideanDual_eq_subfieldSubcode_of_finite {F E ι : Type*} [Field F] [Field E]
    [Finite E] [Algebra F E] [Fintype ι] {C : LinearCode E ι} (hC : IsGaloisClosedCode F C) :
    traceCode F C.euclideanDual = subfieldSubcode F C.euclideanDual :=
  traceCode_eq_subfieldSubcode_of_finite hC.euclideanDual

end GaloisInvariance

section Witnesses

/-- Every single-parity-check code `singleParityCheckCode E ι` is Galois-closed over any
subalgebra base `F`. -/
theorem isGaloisClosedCode_singleParityCheckCode (F : Type*) {E ι : Type*} [CommSemiring F]
    [Semiring E] [Algebra F E] [Fintype ι] :
    IsGaloisClosedCode F (singleParityCheckCode E ι) := by
  intro σ c hc
  rw [mem_singleParityCheckCode] at hc ⊢
  rw [← map_sum, hc, map_zero]

/-- Every repetition code `repetitionCode E ι` is Galois-closed over any subalgebra base `F`. -/
theorem isGaloisClosedCode_repetitionCode (F : Type*) {E ι : Type*} [CommSemiring F]
    [Semiring E] [Algebra F E] : IsGaloisClosedCode F (repetitionCode E ι) := by
  intro σ c hc
  rw [mem_repetitionCode] at hc ⊢
  obtain ⟨a, rfl⟩ := hc
  exact ⟨σ a, rfl⟩

/-- Under `FaithfulSMul F E`, the subfield subcode of `singleParityCheckCode E ι` is
`singleParityCheckCode F ι`. -/
theorem subfieldSubcode_singleParityCheckCode (F : Type*) {E ι : Type*} [CommSemiring F]
    [Semiring E] [Algebra F E] [FaithfulSMul F E] [Fintype ι] :
    subfieldSubcode F (singleParityCheckCode E ι) = singleParityCheckCode F ι := by
  ext x
  rw [mem_subfieldSubcode, mem_singleParityCheckCode, mem_singleParityCheckCode, ← map_sum]
  exact ⟨fun h ↦ (FaithfulSMul.algebraMap_injective F E) (h.trans (map_zero _).symm),
    fun h ↦ by rw [h, map_zero]⟩

/-- Under `FaithfulSMul F E`, the subfield subcode of `repetitionCode E ι` is
`repetitionCode F ι`. -/
theorem subfieldSubcode_repetitionCode (F : Type*) {E ι : Type*} [CommSemiring F] [Semiring E]
    [Algebra F E] [FaithfulSMul F E] :
    subfieldSubcode F (repetitionCode E ι) = repetitionCode F ι := by
  ext x
  rw [mem_subfieldSubcode, mem_repetitionCode, mem_repetitionCode]
  constructor
  · rintro ⟨a, ha⟩
    cases isEmpty_or_nonempty ι with
    | inl hι =>
      refine ⟨0, funext fun i ↦ (IsEmpty.false i).elim⟩
    | inr hι =>
      obtain ⟨i₀⟩ := hι
      refine ⟨x i₀, funext fun i ↦ (FaithfulSMul.algebraMap_injective F E) ?_⟩
      have hi := congrFun ha i
      have hi₀ := congrFun ha i₀
      exact hi₀.symm.trans hi
  · rintro ⟨a, rfl⟩
    exact ⟨algebraMap F E a, rfl⟩

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Positive witness: `singleParityCheckCode (GaloisField 2 2) (Fin 3)` is Galois-closed over
`ZMod 2`. -/
theorem isGaloisClosedCode_singleParityCheckCode_galoisField :
    IsGaloisClosedCode (ZMod 2) (singleParityCheckCode (GaloisField 2 2) (Fin 3)) :=
  isGaloisClosedCode_singleParityCheckCode (ZMod 2)

/-- Positive witness: for `singleParityCheckCode (GaloisField 2 2) (Fin 3)`, the trace code and
subfield subcode over `ZMod 2` coincide (and equal `singleParityCheckCode (ZMod 2) (Fin 3)`). -/
theorem traceCode_singleParityCheckCode_galoisField :
    traceCode (ZMod 2) (singleParityCheckCode (GaloisField 2 2) (Fin 3)) =
      subfieldSubcode (ZMod 2) (singleParityCheckCode (GaloisField 2 2) (Fin 3)) :=
  traceCode_eq_subfieldSubcode_of_finite isGaloisClosedCode_singleParityCheckCode_galoisField

/-- Nontriviality of the parity-check witness on `GaloisField 2 2`: it is neither `⊥` nor `⊤`. -/
theorem singleParityCheckCode_galoisField_ne_bot_and_ne_top :
    singleParityCheckCode (GaloisField 2 2) (Fin 3) ≠ ⊥ ∧
      singleParityCheckCode (GaloisField 2 2) (Fin 3) ≠ ⊤ := by
  refine ⟨?_, ?_⟩
  · intro hbot
    have hmem : (![1, 1, 0] : Fin 3 → GaloisField 2 2) ∈
        singleParityCheckCode (GaloisField 2 2) (Fin 3) := by
      rw [mem_singleParityCheckCode]
      simp [Fin.sum_univ_three, CharTwo.add_self_eq_zero]
    rw [hbot, mem_bot] at hmem
    have h0 := congrFun hmem 0
    simp at h0
  · intro htop
    have hmem : (![1, 0, 0] : Fin 3 → GaloisField 2 2) ∈
        singleParityCheckCode (GaloisField 2 2) (Fin 3) := by
      rw [htop]; exact mem_top
    rw [mem_singleParityCheckCode] at hmem
    simp [Fin.sum_univ_three] at hmem

/-- Negative witness over `ZMod 2` and `GaloisField 2 2` on `Fin 3`: there exists a
`1`-dimensional linear code `Submodule.span (GaloisField 2 2) {v}` that is not Galois-closed over
`ZMod 2` and has `subfieldSubcode (ZMod 2) _ ≠ traceCode (ZMod 2) _`. -/
theorem exists_span_singleton_not_isGaloisClosedCode :
    ∃ v : Fin 3 → GaloisField 2 2,
      v ≠ 0 ∧
      Module.finrank (GaloisField 2 2) (Submodule.span (GaloisField 2 2) {v}) = 1 ∧
      ¬ IsGaloisClosedCode (ZMod 2) (Submodule.span (GaloisField 2 2) {v}) ∧
      subfieldSubcode (ZMod 2) (Submodule.span (GaloisField 2 2) {v}) ≠
        traceCode (ZMod 2) (Submodule.span (GaloisField 2 2) {v}) := by
  let E := GaloisField 2 2
  obtain ⟨α, hα⟩ := trace_surjective_of_finite (ZMod 2) E 1
  have hσ_exists : ∃ σ : E ≃ₐ[ZMod 2] E, σ α ≠ α := by
    by_contra! hfix
    have htr : algebraMap (ZMod 2) E (Algebra.trace (ZMod 2) E α) = 0 := by
      rw [trace_eq_sum_automorphisms]
      have hsum : ∑ σ : E ≃ₐ[ZMod 2] E, σ α =
          Fintype.card (E ≃ₐ[ZMod 2] E) • α := by
        simp_rw [hfix, Finset.sum_const, Finset.card_univ]
      rw [hsum, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
        GaloisField.finrank 2 (by decide), two_smul, CharTwo.add_self_eq_zero]
    rw [hα, map_one] at htr
    exact one_ne_zero htr
  obtain ⟨σ, hσα⟩ := hσ_exists
  let v : Fin 3 → E := ![α, 1, 0]
  have hv0 : v ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp [v] at h1
  refine ⟨v, hv0, finrank_span_singleton hv0, ?_, ?_⟩
  · intro hclosed
    have hmem : (fun i ↦ σ (v i)) ∈ Submodule.span E {v} :=
      hclosed σ v (Submodule.subset_span (Set.mem_singleton v))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 : c = 1 := by
      have h := congrFun hc 1
      simpa [v] using h
    have h0 := congrFun hc 0
    simp only [v, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, h1, one_mul] at h0
    exact hσα h0.symm
  · intro heq
    have htr_mem : (fun i ↦ Algebra.trace (ZMod 2) E (v i)) ∈
        traceCode (ZMod 2) (Submodule.span E {v}) :=
      trace_mem_traceCode (Submodule.subset_span (Set.mem_singleton v))
    rw [← heq, mem_subfieldSubcode] at htr_mem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp htr_mem
    have h1 : c = 0 := by
      have h := congrFun hc 1
      have htr1 : Algebra.trace (ZMod 2) E 1 = 0 := by
        rw [← (algebraMap (ZMod 2) E).map_one, Algebra.trace_algebraMap,
          GaloisField.finrank 2 (by decide), nsmul_eq_mul]
        have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
        rw [h2, zero_mul]
      simpa [v, htr1] using h
    have h0 := congrFun hc 0
    simp only [v, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, h1, zero_mul,
      hα, map_one] at h0
    exact zero_ne_one h0

/-- Positive `[Nontrivial]` non-vacuity witness for
`PaperLib.InformationTheory.IsGaloisClosedCode`. -/
theorem exists_nontrivial_isGaloisClosedCode :
    ∃ (F E ι : Type) (_ : Nontrivial F) (_ : Nontrivial E) (_ : Nontrivial ι)
      (_ : Field F) (_ : Field E) (_ : Algebra F E) (_ : Fintype ι)
      (C : LinearCode E ι), C ≠ ⊥ ∧ C ≠ ⊤ ∧ IsGaloisClosedCode F C :=
  ⟨ZMod 2, GaloisField 2 2, Fin 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    singleParityCheckCode (GaloisField 2 2) (Fin 3),
    singleParityCheckCode_galoisField_ne_bot_and_ne_top.1,
    singleParityCheckCode_galoisField_ne_bot_and_ne_top.2,
    isGaloisClosedCode_singleParityCheckCode_galoisField⟩

/-- Negative `[Nontrivial]` non-tautology witness for
`PaperLib.InformationTheory.IsGaloisClosedCode`. -/
theorem exists_nontrivial_not_isGaloisClosedCode :
    ∃ (F E ι : Type) (_ : Nontrivial F) (_ : Nontrivial E) (_ : Nontrivial ι)
      (_ : Field F) (_ : Field E) (_ : Algebra F E) (_ : Fintype ι)
      (C : LinearCode E ι), ¬ IsGaloisClosedCode F C ∧
        subfieldSubcode F C ≠ traceCode F C := by
  obtain ⟨v, _, _, hnot, hne⟩ := exists_span_singleton_not_isGaloisClosedCode
  exact ⟨ZMod 2, GaloisField 2 2, Fin 3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    Submodule.span (GaloisField 2 2) {v}, hnot, hne⟩

end Witnesses

end PaperLib.InformationTheory
