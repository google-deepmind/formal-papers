module

public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.RootSystem.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import TauCeti.LinearAlgebra.SymmetricAlgebra.DividedDifference
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri

/-!
# The Grassmannian Schubert Ring, Unimodular Duality, and the BGG–Chevalley Formula

The Grassmannian Schubert quotient ring over an arbitrary commutative ring, its free Schubert
basis and Borel quotient presentation, Giambelli's determinantal formula, Pieri's horizontal-strip
rule, Littlewood–Richardson multiplication, unimodular Poincaré intersection duality, and the
Bernstein–Gelfand–Gelfand divided-difference derivation of Chevalley's cap-product formula.

## Main declarations

- `MvPolynomial.hsymmSym`, `MvPolynomial.schurSym`, `MvPolynomial.schubertIdeal`,
  `MvPolynomial.SchubertRing`, `MvPolynomial.schubertClass`, `MvPolynomial.specialSchubertClass`,
  `MvPolynomial.schurSymBasis`, `MvPolynomial.schubertIdeal_restrictScalars_eq_span`,
  `MvPolynomial.schubertBasis`, `MvPolynomial.borelQuotientAlgEquiv`.
- `MvPolynomial.schubertClass_eq_det_specialSchubertClass`,
  `MvPolynomial.specialSchubertClass_mul_schubertClass`,
  `MvPolynomial.schubertClass_mul_schubertClass`, `MvPolynomial.schubertDegree`,
  `MvPolynomial.schubertDegree_mul_dual`, `MvPolynomial.nontrivial_schubertRing_one_one`.
- `RootPairing.rootDividedDifference`, `RootPairing.wordDividedDifference`,
  `RootPairing.wordReflection`, `RootPairing.wordDividedDifference_ι_mul`,
  `RootPairing.algebraMapInv_wordDividedDifference_ι_mul`.
-/

public section

namespace MvPolynomial

/-- Integer-indexed complete homogeneous symmetric polynomial `h_d ∈ Λ_k(R)`. -/
noncomputable def hsymmSym (R : Type*) [CommRing R] (k : ℕ) (d : ℤ) :
    symmetricSubalgebra (Fin k) R :=
  ⟨TauCeti.hsymmInt (Fin k) R d, by
    rcases le_or_gt 0 d with hd | hd
    · rw [mem_symmetricSubalgebra, TauCeti.hsymmInt_of_nonneg hd]
      exact hsymm_isSymmetric (Fin k) R d.toNat
    · rw [mem_symmetricSubalgebra, TauCeti.hsymmInt_of_neg hd]
      exact IsSymmetric.zero⟩

/-- Coercing `hsymmSym R k d` to `MvPolynomial (Fin k) R` yields
`TauCeti.hsymmInt (Fin k) R d`. -/
@[simp, grind =] theorem coe_hsymmSym (R : Type*) [CommRing R] (k : ℕ) (d : ℤ) :
    (hsymmSym R k d : MvPolynomial (Fin k) R) = TauCeti.hsymmInt (Fin k) R d := (rfl)

/-- The degree-`0` complete homogeneous symmetric polynomial `hsymmSym R k 0` equals `1`. -/
@[simp] theorem hsymmSym_zero (R : Type*) [CommRing R] (k : ℕ) : hsymmSym R k 0 = 1 :=
  Subtype.ext (by simp)

/-- For `d < 0`, `hsymmSym R k d` vanishes. -/
@[simp] theorem hsymmSym_of_neg {R : Type*} [CommRing R] (k : ℕ) {d : ℤ} (hd : d < 0) :
    hsymmSym R k d = 0 := Subtype.ext (by simp [TauCeti.hsymmInt_of_neg hd])

/-- Schur polynomial `s_μ ∈ Λ_k(R)` of a Young diagram `μ` in `k` variables. -/
noncomputable def schurSym (R : Type*) [CommRing R] (k : ℕ) (μ : YoungDiagram) :
    symmetricSubalgebra (Fin k) R :=
  ⟨TauCeti.diagramSchurPoly k R μ,
    (mem_symmetricSubalgebra _).mpr (TauCeti.isSymmetric_diagramSchurPoly k R μ)⟩

/-- Coercing `schurSym R k μ` to `MvPolynomial (Fin k) R` yields
`TauCeti.diagramSchurPoly k R μ`. -/
@[simp, grind =] theorem coe_schurSym (R : Type*) [CommRing R] (k : ℕ) (μ : YoungDiagram) :
    (schurSym R k μ : MvPolynomial (Fin k) R) = TauCeti.diagramSchurPoly k R μ := (rfl)

/-- The Schur polynomial `schurSym R k ⊥` of the empty Young diagram equals `1`. -/
@[simp] theorem schurSym_bot (R : Type*) [CommRing R] (k : ℕ) : schurSym R k ⊥ = 1 :=
  Subtype.ext (by simp)

/-- If `k < μ.colLen 0`, the Schur polynomial `schurSym R k μ` vanishes in `k` variables. -/
theorem schurSym_eq_zero_of_lt_colLen {R : Type*} [CommRing R] {k : ℕ} {μ : YoungDiagram}
    (h : k < μ.colLen 0) : schurSym R k μ = 0 :=
  Subtype.ext ((coe_schurSym R k μ).trans (TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen h))

/-- Jacobi–Trudi identity inside `MvPolynomial.symmetricSubalgebra (Fin k) R`. -/
theorem schurSym_eq_det_hsymmSym (R : Type*) [CommRing R] (k : ℕ) (μ : YoungDiagram) {r : ℕ}
    (hr : μ.colLen 0 ≤ r) : schurSym R k μ =
      (Matrix.of fun i j : Fin r ↦ hsymmSym R k ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  refine Subtype.ext ?_
  rw [coe_schurSym, TauCeti.diagramSchurPoly_eq_det_hsymmInt k μ hr, ← Subalgebra.val_apply,
    AlgHom.map_det]; rfl

/-- The Schubert ideal `I_{k, m}(R) = ⟨h_d : d > m⟩ ⊆ Λ_k(R)`. -/
noncomputable def schubertIdeal (R : Type*) [CommRing R] (k m : ℕ) :
    Ideal (symmetricSubalgebra (Fin k) R) :=
  Ideal.span {x | ∃ d : ℕ, m < d ∧ x = hsymmSym R k (d : ℤ)}

/-- Unfolds `MvPolynomial.schubertIdeal`. -/
theorem schubertIdeal_def (R : Type*) [CommRing R] (k m : ℕ) :
    schubertIdeal R k m = Ideal.span {x | ∃ d : ℕ, m < d ∧ x = hsymmSym R k (d : ℤ)} := (rfl)

/-- For `m < d`, `hsymmSym R k (d : ℤ)` belongs to `schubertIdeal R k m`. -/
theorem hsymmSym_mem_schubertIdeal {R : Type*} [CommRing R] {k m d : ℕ} (hd : m < d) :
    hsymmSym R k (d : ℤ) ∈ schubertIdeal R k m :=
  Ideal.subset_span ⟨d, hd, rfl⟩

/-- The Grassmannian Schubert ring `𝒮_{k, m}(R) = Λ_k(R) ⧸ I_{k, m}(R)`. -/
abbrev SchubertRing (R : Type*) [CommRing R] (k m : ℕ) : Type _ :=
  symmetricSubalgebra (Fin k) R ⧸ schubertIdeal R k m

/-- The Schubert class `σ_μ ∈ 𝒮_{k, m}(R)` of a Young diagram `μ`. -/
noncomputable def schubertClass (R : Type*) [CommRing R] (k m : ℕ) (μ : YoungDiagram) :
    SchubertRing R k m := Ideal.Quotient.mk (schubertIdeal R k m) (schurSym R k μ)

/-- Unfolds `MvPolynomial.schubertClass`. -/
theorem schubertClass_def (R : Type*) [CommRing R] (k m : ℕ) (μ : YoungDiagram) :
    schubertClass R k m μ = Ideal.Quotient.mk (schubertIdeal R k m) (schurSym R k μ) := (rfl)

/-- The Schubert class `σ_⊥` of the empty Young diagram equals `1`. -/
@[simp] theorem schubertClass_bot (R : Type*) [CommRing R] (k m : ℕ) :
    schubertClass R k m ⊥ = 1 := by simp [schubertClass_def]

/-- The special Schubert class `σ_d ∈ 𝒮_{k, m}(R)` for `d : ℤ`. -/
noncomputable def specialSchubertClass (R : Type*) [CommRing R] (k m : ℕ) (d : ℤ) :
    SchubertRing R k m := Ideal.Quotient.mk (schubertIdeal R k m) (hsymmSym R k d)

/-- Unfolds `MvPolynomial.specialSchubertClass`. -/
theorem specialSchubertClass_def (R : Type*) [CommRing R] (k m : ℕ) (d : ℤ) :
    specialSchubertClass R k m d = Ideal.Quotient.mk (schubertIdeal R k m) (hsymmSym R k d) :=
  (rfl)

/-- The degree-`0` special Schubert class `σ_0` equals `1`. -/
@[simp] theorem specialSchubertClass_zero (R : Type*) [CommRing R] (k m : ℕ) :
    specialSchubertClass R k m 0 = 1 := by simp [specialSchubertClass_def]

/-- For `d < 0`, the special Schubert class `σ_d` vanishes. -/
@[simp] theorem specialSchubertClass_of_neg {R : Type*} [CommRing R] (k m : ℕ) {d : ℤ}
    (hd : d < 0) : specialSchubertClass R k m d = 0 := by simp [specialSchubertClass_def, hd]

/-- For `m < d`, the special Schubert class `σ_d` vanishes in `SchubertRing R k m`. -/
theorem specialSchubertClass_of_gt {R : Type*} [CommRing R] {k m : ℕ} {d : ℤ} (hd : (m : ℤ) < d) :
    specialSchubertClass R k m d = 0 := by
  have hcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
  rw [specialSchubertClass_def, ← hcast, Ideal.Quotient.eq_zero_iff_mem]
  exact hsymmSym_mem_schubertIdeal (by omega)

/-- Every Schur polynomial with `m < μ.rowLen 0` lies in `schubertIdeal R k m`. -/
theorem schurSym_mem_schubertIdeal_of_lt_rowLen {R : Type*} [CommRing R] {k m : ℕ}
    {μ : YoungDiagram} (hrow : m < μ.rowLen 0) :
    schurSym R k μ ∈ schubertIdeal R k m := by
  by_cases hcol : μ.colLen 0 ≤ k
  · have hpos : 0 < k := lt_of_lt_of_le
      (YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.zero_lt_of_lt hrow))) hcol
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [schurSym_eq_det_hsymmSym R (k' + 1) μ hcol, Matrix.det_succ_row_zero]
    refine Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_)
    rw [Matrix.of_apply, Fin.val_zero, Nat.cast_zero, sub_zero]
    have hcast : ((μ.rowLen 0 : ℤ) + (j : ℕ)) = ((μ.rowLen 0 + j.val : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast]; exact hsymmSym_mem_schubertIdeal (by omega)
  · rw [schurSym_eq_zero_of_lt_colLen (not_le.mp hcol)]; exact Ideal.zero_mem _

/-- Every Schubert class `σ_μ` with `μ ∉ ℬ(k, m)` vanishes in `SchubertRing R k m`. -/
theorem schubertClass_eq_zero_of_not_fitsInBox {R : Type*} [CommRing R] {k m : ℕ}
    {μ : YoungDiagram} (hμ : ¬ μ.FitsInBox k m) :
    schubertClass R k m μ = 0 := by
  rw [YoungDiagram.fitsInBox_iff, not_and_or, not_le, not_le] at hμ
  rcases hμ with hcol | hrow
  · rw [schubertClass_def, schurSym_eq_zero_of_lt_colLen hcol, map_zero]
  · rw [schubertClass_def, Ideal.Quotient.eq_zero_iff_mem]
    exact schurSym_mem_schubertIdeal_of_lt_rowLen hrow

private theorem isSymmetric_homogeneousComponent {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} (hp : p.IsSymmetric) (n : ℕ) :
    (homogeneousComponent n p).IsSymmetric := fun e ↦ MvPolynomial.ext _ _ fun d ↦ by
  have hdeg : (Finsupp.mapDomain e.symm d).degree = d.degree := by
    change (Finsupp.mapDomain e.symm d).sum (fun _ m ↦ m) = d.sum (fun _ m ↦ m)
    exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hmap : Finsupp.mapDomain e (Finsupp.mapDomain e.symm d) = d := by
    rw [← Finsupp.mapDomain_comp]; simp
  conv_lhs => rw [← hmap, coeff_rename_mapDomain e e.injective]
  rw [coeff_homogeneousComponent, coeff_homogeneousComponent, hdeg]
  split_ifs with hn
  · conv_rhs => rw [← hp e, ← hmap, coeff_rename_mapDomain e e.injective]
  · rfl

private theorem linearIndependent_schurSym (R : Type*) [CommRing R] (k : ℕ) :
    LinearIndependent R (fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ k} ↦ schurSym R k μ.val) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc μ hμ
  have hval : ∑ ν ∈ s, c ν • TauCeti.diagramSchurPoly k R ν.val = 0 := by
    have h := congrArg (Subalgebra.val (symmetricSubalgebra (Fin k) R)) hc
    simpa only [map_sum, map_smul, map_zero, Subalgebra.val_apply, coe_schurSym] using h
  set n := μ.val.card
  have hhom : ∑ ν ∈ s.filter (fun ν ↦ ν.val.card = n),
      c ν • TauCeti.diagramSchurPoly k R ν.val = 0 := by
    have hcomp : ∀ ν ∈ s,
        homogeneousComponent n (c ν • TauCeti.diagramSchurPoly k R ν.val) =
          if ν.val.card = n then c ν • TauCeti.diagramSchurPoly k R ν.val else 0 := fun ν _ ↦ by
      have hisHom : (c ν • TauCeti.diagramSchurPoly k R ν.val).IsHomogeneous ν.val.card := by
        rw [← C_mul']
        simpa using (isHomogeneous_C (Fin k) (c ν)).mul TauCeti.isHomogeneous_diagramSchurPoly
      split_ifs with hcard
      · rw [← hcard]; exact homogeneousComponent_eq_self hisHom
      · ext d; rw [coeff_homogeneousComponent]
        split_ifs with hd
        · exact hisHom.coeff_eq_zero (hd.trans_ne (Ne.symm hcard))
        · simp
    rw [Finset.sum_filter, ← Finset.sum_congr rfl hcomp, ← map_sum, hval, map_zero]
  let P (l : n.Partition) : Prop :=
    ∃ h : (YoungDiagram.ofPartition l).colLen 0 ≤ k, ⟨YoungDiagram.ofPartition l, h⟩ ∈ s
  let cPart : n.Partition → R := fun l ↦
    if hl : P l then c ⟨YoungDiagram.ofPartition l, hl.choose⟩ else 0
  have hexp : ((0 : TauCeti.symmetricHomogeneousSubmodule (Fin k) R n) :
      MvPolynomial (Fin k) R) = ∑ l : n.Partition, cPart l • TauCeti.schurPoly (Fin k) R l := by
    rw [ZeroMemClass.coe_zero, ← hhom]
    symm
    simp_rw [cPart, TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
    have hzero : ∑ l ∈ Finset.univ.filter (fun l ↦ ¬ P l),
        (if hl : P l then c ⟨YoungDiagram.ofPartition l, hl.choose⟩ else 0) •
          TauCeti.diagramSchurPoly k R (YoungDiagram.ofPartition l) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        rw [dite_eq_right (Finset.mem_filter.mp hl).2, zero_smul]
    rw [hzero, add_zero]
    refine Finset.sum_bij
      (fun l hl ↦ ⟨YoungDiagram.ofPartition l, (Finset.mem_filter.mp hl).2.choose⟩)
      (fun l hl ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).2.choose_spec,
        YoungDiagram.card_ofPartition l⟩)
      (fun _ _ _ _ heq ↦ YoungDiagram.ofPartition_injective (congrArg Subtype.val heq))
      (fun ν hν ↦ ⟨ν.val.toPartition (Finset.mem_filter.mp hν).2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨by rw [YoungDiagram.ofPartition_toPartition]; exact ν.property,
           by simp only [YoungDiagram.ofPartition_toPartition]; exact (Finset.mem_filter.mp hν).1⟩⟩,
        Subtype.ext (YoungDiagram.ofPartition_toPartition _)⟩)
      (fun l hl ↦ by rw [dite_eq_left (Finset.mem_filter.mp hl).2])
  have hrepr := TauCeti.schurPolyBasis_repr_of_coe_eq_sum hexp
    ⟨μ.val.toPartition rfl, by
      rw [Fintype.card_fin, ← YoungDiagram.colLen_zero_ofPartition,
        YoungDiagram.ofPartition_toPartition]; exact μ.property⟩
  rw [map_zero, zero_apply] at hrepr
  dsimp only [cPart] at hrepr
  have hP : P (μ.val.toPartition rfl) :=
    ⟨by rw [YoungDiagram.ofPartition_toPartition]; exact μ.property,
     by simp only [YoungDiagram.ofPartition_toPartition]; exact hμ⟩
  rw [dite_eq_left hP] at hrepr
  simpa only [YoungDiagram.ofPartition_toPartition] using hrepr.symm

private theorem top_le_span_schurSym (R : Type*) [CommRing R] (k : ℕ) :
    ⊤ ≤ Submodule.span R
      (Set.range fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ k} ↦ schurSym R k μ.val) := by
  rintro ⟨p, hp⟩ -
  have hp_sym : p.IsSymmetric := (mem_symmetricSubalgebra p).mp hp
  have hdecomp : (⟨p, hp⟩ : symmetricSubalgebra (Fin k) R) =
      ∑ n ∈ Finset.range (p.totalDegree + 1),
        ⟨homogeneousComponent n p,
          (mem_symmetricSubalgebra _).mpr (isSymmetric_homogeneousComponent hp_sym n)⟩ := by
    apply Subtype.ext
    change p = (Subalgebra.val (symmetricSubalgebra (Fin k) R)) _
    rw [map_sum]; exact (sum_homogeneousComponent p).symm
  rw [hdecomp]
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  let q : TauCeti.symmetricHomogeneousSubmodule (Fin k) R n :=
    ⟨homogeneousComponent n p, TauCeti.mem_symmetricHomogeneousSubmodule.mpr
      ⟨isSymmetric_homogeneousComponent hp_sym n, homogeneousComponent_isHomogeneous n p⟩⟩
  have hq_val : homogeneousComponent n p =
      ∑ μ : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin k)},
        (TauCeti.schurPolyBasis (Fin k) R n).repr q μ •
          TauCeti.diagramSchurPoly k R (YoungDiagram.ofPartition μ.val) := by
    have h1 := congrArg Subtype.val ((TauCeti.schurPolyBasis (Fin k) R n).sum_repr q).symm
    rw [Submodule.coe_sum] at h1
    refine h1.trans (Finset.sum_congr rfl fun μ _ ↦ ?_)
    rw [SetLike.val_smul, TauCeti.coe_schurPolyBasis]; congr 1
    rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]
  have hq_sym : (⟨homogeneousComponent n p,
      (mem_symmetricSubalgebra _).mpr (isSymmetric_homogeneousComponent hp_sym n)⟩ :
        symmetricSubalgebra (Fin k) R) =
      ∑ μ : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin k)},
        (TauCeti.schurPolyBasis (Fin k) R n).repr q μ •
          schurSym R k (YoungDiagram.ofPartition μ.val) := by
    apply Subtype.ext
    change homogeneousComponent n p = (Subalgebra.val (symmetricSubalgebra (Fin k) R)) _
    rw [map_sum]
    refine hq_val.trans (Finset.sum_congr rfl fun μ _ ↦ ?_)
    rw [map_smul, Subalgebra.val_apply, coe_schurSym]
  rw [hq_sym]
  refine Submodule.sum_mem _ fun μ _ ↦ Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨⟨YoungDiagram.ofPartition μ.val, ?_⟩, rfl⟩
  rw [YoungDiagram.colLen_zero_ofPartition]; simpa only [Fintype.card_fin] using μ.property

/-- The Schur polynomials `{s_μ : μ.colLen 0 ≤ k}` form an `R`-module basis of
`MvPolynomial.symmetricSubalgebra (Fin k) R`. -/
noncomputable def schurSymBasis (R : Type*) [CommRing R] (k : ℕ) :
    Module.Basis {μ : YoungDiagram // μ.colLen 0 ≤ k} R (symmetricSubalgebra (Fin k) R) :=
  Module.Basis.mk (linearIndependent_schurSym R k) (top_le_span_schurSym R k)

/-- Evaluates `schurSymBasis R k` at a Young diagram with at most `k` rows. -/
@[simp] theorem schurSymBasis_apply (R : Type*) [CommRing R] (k : ℕ)
    (μ : {μ : YoungDiagram // μ.colLen 0 ≤ k}) :
    schurSymBasis R k μ = schurSym R k μ.val :=
  Module.Basis.mk_apply (linearIndependent_schurSym R k) (top_le_span_schurSym R k) μ

private theorem le_rowLen_zero_of_interlacedBy {μ ν : YoungDiagram} {d : ℕ}
    (hint : μ.InterlacedBy ν) (hcard : μ.card = ν.card + d) : d ≤ μ.rowLen 0 := by
  have hμ_sum := YoungDiagram.card_eq_sum_range_rowLen μ le_rfl
  have hν_sum := YoungDiagram.card_eq_sum_range_rowLen ν (YoungDiagram.colLen_le_of_le hint.le 0)
  rcases eq_or_ne (μ.colLen 0) 0 with h0 | hne
  · rw [h0] at hμ_sum hν_sum; simp only [Finset.range_zero, Finset.sum_empty] at hμ_sum hν_sum
    omega
  · obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [Nat.succ_eq_add_one] at hM
    rw [hM, Finset.sum_range_succ'] at hμ_sum; rw [hM] at hν_sum
    have hstep : ∑ i ∈ Finset.range M, μ.rowLen (i + 1) ≤ ∑ i ∈ Finset.range M, ν.rowLen i :=
      Finset.sum_le_sum fun i _ ↦ hint.rowLen_succ_le i
    have hle_ν : ∑ i ∈ Finset.range M, ν.rowLen i ≤ ∑ i ∈ Finset.range (M + 1), ν.rowLen i :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.le_succ M))
    omega

/-- The Schubert ideal `schubertIdeal R k m`, as an `R`-submodule of `Λ_k(R)`, equals the
`R`-submodule spanned by `{s_μ : μ^⊤_0 ≤ k ∧ m < μ_0}`. -/
theorem schubertIdeal_restrictScalars_eq_span (R : Type*) [CommRing R] (k m : ℕ) :
    (schubertIdeal R k m).restrictScalars R = Submodule.span R
      {x | ∃ μ : YoungDiagram, (μ.colLen 0 ≤ k ∧ m < μ.rowLen 0) ∧ x = schurSym R k μ} := by
  set Mgt : Submodule R (symmetricSubalgebra (Fin k) R) := Submodule.span R
    {x | ∃ μ : YoungDiagram, (μ.colLen 0 ≤ k ∧ m < μ.rowLen 0) ∧ x = schurSym R k μ}
  classical
  have hhsymm_mul_mem : ∀ (d : ℕ), m < d → ∀ (ν : YoungDiagram),
      hsymmSym R k (d : ℤ) * schurSym R k ν ∈ Mgt := fun d hd ν ↦ by
    have hpieri : hsymmSym R k (d : ℤ) * schurSym R k ν =
        ∑ μ ∈ Finset.univ.filter
            (fun μ : (ν.card + d).Partition ↦ (YoungDiagram.ofPartition μ).InterlacedBy ν),
          schurSym R k (YoungDiagram.ofPartition μ) := by
      apply Subtype.ext
      change TauCeti.hsymmInt (Fin k) R (d : ℤ) * TauCeti.diagramSchurPoly k R ν =
        (Subalgebra.val (symmetricSubalgebra (Fin k) R)) _
      rw [TauCeti.hsymmInt_natCast, map_sum]
      exact (TauCeti.hsymm_mul_diagramSchurPoly (N := k) (R := R) ν d).trans
        (Finset.sum_congr (by ext; simp) fun μ _ ↦ (coe_schurSym R k _).symm)
    rw [hpieri]
    refine Mgt.sum_mem fun μ hμ ↦ ?_
    have hrow : m < (YoungDiagram.ofPartition μ).rowLen 0 :=
      hd.trans_le (le_rowLen_zero_of_interlacedBy (Finset.mem_filter.mp hμ).2
        (YoungDiagram.card_ofPartition μ))
    by_cases hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ k
    · exact Submodule.subset_span ⟨YoungDiagram.ofPartition μ, ⟨hcol, hrow⟩, rfl⟩
    · rw [schurSym_eq_zero_of_lt_colLen (not_le.mp hcol)]; exact Mgt.zero_mem
  refine le_antisymm ?_ ?_
  · let K : Ideal (symmetricSubalgebra (Fin k) R) :=
      { carrier := {x | ∀ a : symmetricSubalgebra (Fin k) R, a * x ∈ Mgt}
        add_mem' := fun {x y} hx hy a ↦ by rw [mul_add]; exact Mgt.add_mem (hx a) (hy a)
        zero_mem' := fun a ↦ by rw [mul_zero]; exact Mgt.zero_mem
        smul_mem' := fun c {x} hx a ↦ by change a * (c * x) ∈ Mgt; rw [← mul_assoc]; exact hx _ }
    have hle : schubertIdeal R k m ≤ K := by
      rw [schubertIdeal, Ideal.span_le]
      rintro _ ⟨d, hd, rfl⟩ a
      rw [← (schurSymBasis R k).linearCombination_repr a, Finsupp.linearCombination_apply,
        Finsupp.sum, Finset.sum_mul]
      refine Mgt.sum_mem fun ν _ ↦ ?_
      rw [schurSymBasis_apply, smul_mul_assoc, mul_comm (schurSym R k ν.val)]
      exact Mgt.smul_mem _ (hhsymm_mul_mem d hd ν.val)
    exact fun x hx ↦ by simpa only [one_mul] using hle hx 1
  · rw [Submodule.span_le]
    rintro _ ⟨μ, ⟨_, hrow⟩, rfl⟩
    exact schurSym_mem_schubertIdeal_of_lt_rowLen hrow

private theorem linearIndependent_schubertClass (R : Type*) [CommRing R] (k m : ℕ) :
    LinearIndependent R
      (fun lam : YoungDiagram.BoxDiagram k m ↦ schubertClass R k m lam.val) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc lam hlam
  have hmem : ∑ ν ∈ s, c ν • schurSym R k ν.val ∈ (schubertIdeal R k m).restrictScalars R := by
    change ∑ ν ∈ s, c ν • schurSym R k ν.val ∈ schubertIdeal R k m
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk R, map_sum]
    simpa only [map_smul, Ideal.Quotient.mkₐ_eq_mk, schubertClass_def] using hc
  rw [schubertIdeal_restrictScalars_eq_span] at hmem
  let lamIdx : {μ : YoungDiagram // μ.colLen 0 ≤ k} := ⟨lam.val, lam.colLen_zero_le⟩
  have hkill : ∀ x ∈ Submodule.span R
      {x : symmetricSubalgebra (Fin k) R |
        ∃ μ : YoungDiagram, (μ.colLen 0 ≤ k ∧ m < μ.rowLen 0) ∧ x = schurSym R k μ},
      (schurSymBasis R k).repr x lamIdx = 0 := fun x hx ↦
    Submodule.span_induction (p := fun y _ ↦ (schurSymBasis R k).repr y lamIdx = 0)
      (by
        rintro _ ⟨μ, ⟨hμcol, hμrow⟩, rfl⟩
        rw [← schurSymBasis_apply R k ⟨μ, hμcol⟩, Module.Basis.repr_self, Finsupp.single_apply]
        refine ite_eq_right fun heq ↦ ?_
        have hμeq : μ = lam.val := (congrArg Subtype.val heq).symm
        subst hμeq; exact absurd (lam.rowLen_le 0) (not_le.mpr hμrow))
      (by simp)
      (fun _ _ _ _ hy hz ↦ by rw [map_add, add_apply, hy, hz, add_zero])
      (fun _ _ _ hy ↦ by rw [map_smul, smul_apply, hy, smul_zero]) hx
  have hlhs := hkill _ hmem
  have hsum_coord : (schurSymBasis R k).repr (∑ ν ∈ s, c ν • schurSym R k ν.val) lamIdx =
      ∑ ν ∈ s, c ν • (schurSymBasis R k).repr (schurSym R k ν.val) lamIdx := by
    change ((FunLike.evalLinearMap R (_ →₀ R) lamIdx).comp
      (schurSymBasis R k).repr.toLinearMap) (∑ ν ∈ s, c ν • schurSym R k ν.val) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_smul]; rfl
  rw [hsum_coord, Finset.sum_eq_single lam] at hlhs
  · rw [← schurSymBasis_apply R k lamIdx, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at hlhs
    exact hlhs
  · intro ν _ hne
    let νIdx : {μ : YoungDiagram // μ.colLen 0 ≤ k} := ⟨ν.val, ν.colLen_zero_le⟩
    have hne_idx : lamIdx ≠ νIdx := fun heq ↦ by
      have hval : lam.val = ν.val :=
        congrArg (Subtype.val (p := fun μ : YoungDiagram ↦ μ.colLen 0 ≤ k)) heq
      exact hne (Subtype.ext hval.symm)
    rw [← schurSymBasis_apply R k νIdx, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hne_idx, smul_zero]
  · intro hnot; exact False.elim (hnot hlam)

private theorem top_le_span_schubertClass (R : Type*) [CommRing R] (k m : ℕ) :
    ⊤ ≤ Submodule.span R
      (Set.range fun lam : YoungDiagram.BoxDiagram k m ↦ schubertClass R k m lam.val) := by
  intro q _
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← Ideal.Quotient.mkₐ_eq_mk R, ← (schurSymBasis R k).linearCombination_repr a,
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun μ _ ↦ ?_
  rw [schurSymBasis_apply, map_smul, Ideal.Quotient.mkₐ_eq_mk, ← schubertClass_def]
  by_cases hrow : μ.val.rowLen 0 ≤ m
  · exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨μ.val, YoungDiagram.fitsInBox_iff.mpr ⟨μ.property, hrow⟩⟩, rfl⟩)
  · rw [schubertClass_eq_zero_of_not_fitsInBox
      (fun h ↦ hrow (YoungDiagram.fitsInBox_iff.mp h).2), smul_zero]
    exact Submodule.zero_mem _

/-- The Schubert classes `{σ_λ}_{λ ∈ ℬ(k, m)}` form a free `R`-module basis of
`SchubertRing R k m` of rank `(k + m).choose k`. -/
noncomputable def schubertBasis (R : Type*) [CommRing R] (k m : ℕ) :
    Module.Basis (YoungDiagram.BoxDiagram k m) R (SchubertRing R k m) :=
  Module.Basis.mk (linearIndependent_schubertClass R k m) (top_le_span_schubertClass R k m)

/-- Evaluates `schubertBasis R k m` at `lam : YoungDiagram.BoxDiagram k m`. -/
@[simp] theorem schubertBasis_apply (R : Type*) [CommRing R] (k m : ℕ)
    (lam : YoungDiagram.BoxDiagram k m) :
    schubertBasis R k m lam = schubertClass R k m lam.val :=
  Module.Basis.mk_apply (linearIndependent_schubertClass R k m)
    (top_le_span_schubertClass R k m) lam

/-- The Borel presentation `R`-algebra isomorphism from the quotient of `R[Y_0, …, Y_{k - 1}]`
by the preimage of `schubertIdeal R k m` under `Y_p ↦ e_{p + 1}` onto `SchubertRing R k m`. -/
noncomputable def borelQuotientAlgEquiv (R : Type*) [CommRing R] (k m : ℕ) :
    (MvPolynomial (Fin k) R ⧸
      (schubertIdeal R k m).comap (esymmAlgHom (Fin k) R k).toRingHom) ≃ₐ[R] SchubertRing R k m :=
  Ideal.quotientEquivAlg _ (schubertIdeal R k m) (esymmAlgEquiv (Fin k) R (Fintype.card_fin k))
    (Ideal.map_comap_of_surjective (esymmAlgEquiv (Fin k) R (Fintype.card_fin k)).toRingHom
      (esymmAlgEquiv (Fin k) R (Fintype.card_fin k)).surjective (schubertIdeal R k m)).symm

/-- Evaluates `MvPolynomial.borelQuotientAlgEquiv` on a quotient class. -/
theorem borelQuotientAlgEquiv_mk (R : Type*) [CommRing R] (k m : ℕ)
    (p : MvPolynomial (Fin k) R) :
    borelQuotientAlgEquiv R k m
      (Ideal.Quotient.mk ((schubertIdeal R k m).comap (esymmAlgHom (Fin k) R k).toRingHom) p) =
      Ideal.Quotient.mk (schubertIdeal R k m) (esymmAlgHom (Fin k) R k p) := (rfl)

/-! ### Giambelli, Pieri, Littlewood–Richardson, and Unimodular Poincaré Duality -/

/-- **Giambelli's determinantal formula** in `SchubertRing R k m`: for `λ ∈ ℬ(k, m)`,
`σ_λ = det(σ_{λ_i - i + j})_{0 ≤ i, j < k}`. -/
theorem schubertClass_eq_det_specialSchubertClass (R : Type*) [CommRing R] {k m : ℕ}
    (lam : YoungDiagram.BoxDiagram k m) : schubertClass R k m lam.val =
      (Matrix.of fun i j : Fin k ↦
        specialSchubertClass R k m ((lam.val.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  rw [schubertClass_def, schurSym_eq_det_hsymmSym R k lam.val lam.colLen_zero_le]
  simp only [Matrix.det_apply', Matrix.of_apply, map_sum, map_mul, map_intCast, map_prod,
    specialSchubertClass_def]

/-- **Pieri's horizontal-strip rule** in `SchubertRing R k m`: for every `r : ℕ` (including all
`0 ≤ r ≤ m`) and `λ ∈ ℬ(k, m)`, multiplying `σ_λ` by the special Schubert class `σ_r` sums `σ_ν`
over all `ν ∈ ℬ(k, m)` of size `|λ| + r` interlacing `λ`. -/
theorem specialSchubertClass_mul_schubertClass (R : Type*) [CommRing R] {k m : ℕ} (r : ℕ)
    (lam : YoungDiagram.BoxDiagram k m) :
    specialSchubertClass R k m (r : ℤ) * schubertClass R k m lam.val =
      ∑ ν ∈ Finset.univ.filter
          (fun ν : YoungDiagram.BoxDiagram k m ↦
            ν.val.card = lam.val.card + r ∧ ν.val.InterlacedBy lam.val),
        schubertClass R k m ν.val := by
  classical
  rw [Finset.filter_congr_decidable]
  have hpieri : hsymmSym R k (r : ℤ) * schurSym R k lam.val =
      ∑ μ ∈ Finset.univ.filter
          (fun μ : (lam.val.card +
              r).Partition ↦ (YoungDiagram.ofPartition μ).InterlacedBy lam.val),
        schurSym R k (YoungDiagram.ofPartition μ) := by
    apply Subtype.ext
    change TauCeti.hsymmInt (Fin k) R (r : ℤ) * TauCeti.diagramSchurPoly k R lam.val =
      (Subalgebra.val (symmetricSubalgebra (Fin k) R)) _
    rw [TauCeti.hsymmInt_natCast, map_sum]
    exact (TauCeti.hsymm_mul_diagramSchurPoly (N := k) (R := R) lam.val r).trans
      (Finset.sum_congr (by ext; simp) fun μ _ ↦ (coe_schurSym R k _).symm)
  rw [specialSchubertClass_def, schubertClass_def, ← map_mul, hpieri, map_sum]
  simp only [← schubertClass_def]
  let S := Finset.univ.filter
    (fun μ : (lam.val.card + r).Partition ↦ (YoungDiagram.ofPartition μ).InterlacedBy lam.val)
  change ∑ μ ∈ S, schubertClass R k m (YoungDiagram.ofPartition μ) = _
  rw [← Finset.sum_filter_add_sum_filter_not S
    (fun μ : (lam.val.card + r).Partition ↦ (YoungDiagram.ofPartition μ).FitsInBox k m)]
  have hzero : ∑ μ ∈ S.filter (fun μ ↦ ¬ (YoungDiagram.ofPartition μ).FitsInBox k m),
      schubertClass R k m (YoungDiagram.ofPartition μ) = 0 :=
    Finset.sum_eq_zero fun μ hμ ↦
      schubertClass_eq_zero_of_not_fitsInBox (Finset.mem_filter.mp hμ).2
  rw [hzero, add_zero]
  refine Finset.sum_bij
    (fun μ hμ ↦ (⟨YoungDiagram.ofPartition μ, (Finset.mem_filter.mp hμ).2⟩ :
      YoungDiagram.BoxDiagram k m))
    (fun μ hμ ↦ by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, YoungDiagram.card_ofPartition μ,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hμ).1).2⟩)
    (fun _ _ _ _ heq ↦ YoungDiagram.ofPartition_injective (congrArg Subtype.val heq))
    (fun ν hν ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨-, hcard, hint⟩ := Finset.mem_filter.mp hν
  exact ⟨ν.val.toPartition hcard, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by rwa [YoungDiagram.ofPartition_toPartition]⟩,
    by rw [YoungDiagram.ofPartition_toPartition]; exact ν.property⟩,
    Subtype.ext (YoungDiagram.ofPartition_toPartition hcard)⟩

/-- **Littlewood–Richardson multiplication** in `SchubertRing R k m`: for all `λ, μ ∈ ℬ(k, m)`,
`σ_λ * σ_μ = ∑_{ν ∈ ℬ(k, m)} |LR(λ, ν, μ)| • σ_ν`. -/
theorem schubertClass_mul_schubertClass (R : Type*) [CommRing R] {k m : ℕ}
    (lam mu : YoungDiagram.BoxDiagram k m) :
    schubertClass R k m lam.val * schubertClass R k m mu.val =
      ∑ ν : YoungDiagram.BoxDiagram k m,
        (Nat.card (TauCeti.LRTableau lam.val ν.val mu.val) : R) • schubertClass R k m ν.val := by
  classical
  have hlr : schurSym R k lam.val * schurSym R k mu.val =
      ∑ p : (lam.val.card + mu.val.card).Partition,
        (Nat.card (TauCeti.LRTableau lam.val (YoungDiagram.ofPartition p) mu.val) : R) •
          schurSym R k (YoungDiagram.ofPartition p) := by
    apply Subtype.ext
    change TauCeti.diagramSchurPoly k R lam.val * TauCeti.diagramSchurPoly k R mu.val =
      (Subalgebra.val (symmetricSubalgebra (Fin k) R)) _
    rw [map_sum]
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).symm.trans
      (TauCeti.diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau
        (N := k) (R := R) lam.val mu.val).symm |>.symm
    rw [map_smul, Subalgebra.val_apply, coe_schurSym, Nat.cast_smul_eq_nsmul]
  rw [schubertClass_def, schubertClass_def, ← Ideal.Quotient.mkₐ_eq_mk R, ← map_mul, hlr, map_sum]
  simp only [map_smul, Ideal.Quotient.mkₐ_eq_mk, ← schubertClass_def]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : (lam.val.card + mu.val.card).Partition ↦ (YoungDiagram.ofPartition p).FitsInBox k m)]
  have hzero_out : ∑ p ∈ Finset.univ.filter
        (fun p : (lam.val.card + mu.val.card).Partition ↦
          ¬ (YoungDiagram.ofPartition p).FitsInBox k m),
      (Nat.card (TauCeti.LRTableau lam.val (YoungDiagram.ofPartition p) mu.val) : R) •
        schubertClass R k m (YoungDiagram.ofPartition p) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      rw [schubertClass_eq_zero_of_not_fitsInBox (Finset.mem_filter.mp hp).2, smul_zero]
  rw [hzero_out, add_zero]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ν : YoungDiagram.BoxDiagram k m ↦ ν.val.card = lam.val.card + mu.val.card)]
  have hzero_card : ∑ ν ∈ Finset.univ.filter
        (fun ν : YoungDiagram.BoxDiagram k m ↦ ¬ ν.val.card = lam.val.card + mu.val.card),
      (Nat.card (TauCeti.LRTableau lam.val ν.val mu.val) : R) • schubertClass R k m ν.val = 0 :=
    Finset.sum_eq_zero fun ν hν ↦ by
      have hempty := TauCeti.isEmpty_lrTableau_of_card_ne (Finset.mem_filter.mp hν).2
      rw [@Nat.card_of_isEmpty _ hempty, Nat.cast_zero, zero_smul]
  rw [hzero_card, add_zero]
  refine Finset.sum_bij
    (fun ν hν ↦ ν.val.toPartition (Finset.mem_filter.mp hν).2)
    (fun ν _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [YoungDiagram.ofPartition_toPartition]; exact ν.property⟩)
    (fun _ _ _ _ heq ↦ by
      have hdiag := congrArg YoungDiagram.ofPartition heq
      rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.ofPartition_toPartition] at hdiag
      exact Subtype.ext hdiag)
    (fun p hp ↦ ⟨⟨YoungDiagram.ofPartition p, (Finset.mem_filter.mp hp).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, YoungDiagram.card_ofPartition p⟩,
      YoungDiagram.ofPartition_injective (YoungDiagram.ofPartition_toPartition _)⟩)
    (fun _ _ ↦ by rw [YoungDiagram.ofPartition_toPartition])

/-- The top-degree linear functional `deg_{k, m} : SchubertRing R k m →ₗ[R] R` reading the
coordinate of the full rectangular class `σ_{□_{k, m}}` in `schubertBasis R k m`. -/
noncomputable def schubertDegree (R : Type*) [CommRing R] (k m : ℕ) :
    SchubertRing R k m →ₗ[R] R :=
  (schubertBasis R k m).coord (YoungDiagram.BoxDiagram.boxTop k m)

/-- Unfolds `MvPolynomial.schubertDegree`. -/
theorem schubertDegree_def (R : Type*) [CommRing R] (k m : ℕ) :
    schubertDegree R k m = (schubertBasis R k m).coord (YoungDiagram.BoxDiagram.boxTop k m) :=
  (rfl)

/-- Evaluates `schubertDegree R k m` on a basis Schubert class `σ_ν` as `δ_{ν, □_{k, m}}`. -/
@[simp] theorem schubertDegree_schubertClass_boxDiagram (R : Type*) [CommRing R] {k m : ℕ}
    (ν : YoungDiagram.BoxDiagram k m) :
    schubertDegree R k m (schubertClass R k m ν.val) =
      if ν = YoungDiagram.BoxDiagram.boxTop k m then 1 else 0 := by
  classical
  rw [schubertDegree_def, ← schubertBasis_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- **Unimodular Poincaré Intersection Duality** in `SchubertRing R k m`: for all
`λ, μ ∈ ℬ(k, m)`, `deg_{k, m}(σ_λ * σ_{μ^∨}) = δ_{λ, μ}`. -/
theorem schubertDegree_mul_dual (R : Type*) [CommRing R] {k m : ℕ}
    (lam mu : YoungDiagram.BoxDiagram k m) :
    schubertDegree R k m (schubertClass R k m lam.val * schubertClass R k m mu.dual.val) =
      if lam = mu then 1 else 0 := by
  rw [schubertClass_mul_schubertClass, map_sum,
    Finset.sum_eq_single (YoungDiagram.BoxDiagram.boxTop k m)]
  · rw [map_smul, schubertDegree_schubertClass_boxDiagram, ite_eq_left rfl, smul_eq_mul,
      mul_one, YoungDiagram.BoxDiagram.natCard_lrTableau_boxTop_dual]
    split_ifs <;> simp
  · intro ν _ hne
    rw [map_smul, schubertDegree_schubertClass_boxDiagram, ite_eq_right hne, smul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Concrete `[Nontrivial]` witness on the `1 × 1` Grassmannian Schubert ring `𝒮_{1, 1}(R)`:
the ring is nontrivial, the classes `σ_⊥` and `σ_{□_{1, 1}}` are nonzero, and top-degree
intersection satisfies `deg(σ_⊥ * σ_{□_{1, 1}}) = 1` and `deg(σ_⊥ * σ_⊥) = 0`. -/
theorem nontrivial_schubertRing_one_one (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (SchubertRing R 1 1) ∧
      schubertClass R 1 1 ⊥ ≠ 0 ∧
      schubertClass R 1 1 (YoungDiagram.BoxDiagram.boxTop 1 1).val ≠ 0 ∧
      schubertDegree R 1 1
          (schubertClass R 1 1 ⊥ *
            schubertClass R 1 1 (YoungDiagram.BoxDiagram.boxTop 1 1).val) = 1 ∧
      schubertDegree R 1 1 (schubertClass R 1 1 ⊥ * schubertClass R 1 1 ⊥) = 0 := by
  let lam0 : YoungDiagram.BoxDiagram 1 1 := ⟨⊥, YoungDiagram.fitsInBox_bot 1 1⟩
  let lam1 : YoungDiagram.BoxDiagram 1 1 := YoungDiagram.BoxDiagram.boxTop 1 1
  have hne : lam0 ≠ lam1 := fun h ↦ by
    have hrow := congrArg (fun d : YoungDiagram.BoxDiagram 1 1 ↦ d.val.rowLen 0) h
    simp [lam0, lam1] at hrow
  have hdeg1 : schubertDegree R 1 1
      (schubertClass R 1 1 ⊥ * schubertClass R 1 1 lam1.val) = 1 := by
    rw [schubertClass_bot, one_mul, schubertDegree_schubertClass_boxDiagram R lam1, ite_eq_left rfl]
  have hdeg0 : schubertDegree R 1 1 (schubertClass R 1 1 ⊥ * schubertClass R 1 1 ⊥) = 0 := by
    have hmul : schubertClass R 1 1 ⊥ * schubertClass R 1 1 ⊥ = schubertClass R 1 1 lam0.val := by
      simp [lam0]
    rw [hmul, schubertDegree_schubertClass_boxDiagram R lam0, ite_eq_right hne]
  have hbot : schubertClass R 1 1 ⊥ ≠ 0 := fun h ↦ by
    rw [h, zero_mul, map_zero] at hdeg1
    exact zero_ne_one hdeg1
  have htop : schubertClass R 1 1 lam1.val ≠ 0 := fun h ↦ by
    rw [h, mul_zero, map_zero] at hdeg1
    exact zero_ne_one hdeg1
  exact ⟨⟨⟨schubertClass R 1 1 ⊥, 0, hbot⟩⟩, hbot, htop, hdeg1, hdeg0⟩

end MvPolynomial

/-! ### BGG divided-difference Leibniz formula and Chevalley's cap-product rule -/

namespace RootPairing

section BGG

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- For every root index `i` and `x ∈ M`, `x - s_i(x) = ⟨x, α_i^∨⟩ α_i` belongs to `R ∙ α_i`. -/
theorem sub_reflection_mem_span_root (i : ι) (x : M) : x - P.reflection i x ∈ R ∙ P.root i := by
  rw [P.reflection_apply, sub_sub_cancel]
  exact Submodule.mem_span_singleton.mpr ⟨P.coroot' i x, rfl⟩

/-- The Bernstein–Gelfand–Gelfand reflection divided-difference operator
`δ_i : Sym_R(M) →ₗ[R] Sym_R(M)` attached to a root index `i` whose canonical image `ι_M(α_i)` is
a left-regular nonzerodivisor in `Sym_R(M)`. -/
noncomputable def rootDividedDifference (i : ι)
    (hi : IsLeftRegular (SymmetricAlgebra.ι R M (P.root i))) :
    SymmetricAlgebra R M →ₗ[R] SymmetricAlgebra R M :=
  SymmetricAlgebra.dividedDifference (P.reflection i).toLinearMap (P.root i)
    (P.sub_reflection_mem_span_root i) hi

/-- Unfolds `RootPairing.rootDividedDifference`. -/
theorem rootDividedDifference_def (i : ι)
    (hi : IsLeftRegular (SymmetricAlgebra.ι R M (P.root i))) :
    P.rootDividedDifference i hi =
      SymmetricAlgebra.dividedDifference (P.reflection i).toLinearMap (P.root i)
        (P.sub_reflection_mem_span_root i) hi := (rfl)

/-- Defining identity `ι(α_i) * δ_i(p) = p - s_i(p)` for `RootPairing.rootDividedDifference`. -/
@[simp] theorem ι_mul_rootDividedDifference (i : ι)
    (hi : IsLeftRegular (SymmetricAlgebra.ι R M (P.root i))) (p : SymmetricAlgebra R M) :
    SymmetricAlgebra.ι R M (P.root i) * P.rootDividedDifference i hi p =
      p - SymmetricAlgebra.map R (P.reflection i).toLinearMap p :=
  SymmetricAlgebra.ι_mul_dividedDifference p

/-- `RootPairing.rootDividedDifference` annihilates scalars `algebraMap R _ r`. -/
@[simp] theorem rootDividedDifference_algebraMap (i : ι)
    (hi : IsLeftRegular (SymmetricAlgebra.ι R M (P.root i))) (r : R) :
    P.rootDividedDifference i hi (algebraMap R (SymmetricAlgebra R M) r) = 0 :=
  SymmetricAlgebra.dividedDifference_algebraMap r

/-- On degree-`1` generators, `δ_i(ι(x)) = algebraMap R _ (⟨x, α_i^∨⟩)`. -/
@[simp] theorem rootDividedDifference_ι (i : ι)
    (hi : IsLeftRegular (SymmetricAlgebra.ι R M (P.root i))) (x : M) :
    P.rootDividedDifference i hi (SymmetricAlgebra.ι R M x) =
      algebraMap R (SymmetricAlgebra R M) (P.coroot' i x) :=
  SymmetricAlgebra.dividedDifference_ι (by
    change x - P.reflection i x = P.coroot' i x • P.root i
    rw [P.reflection_apply, sub_sub_cancel])

/-- Twisted Leibniz rule for `RootPairing.rootDividedDifference` on a product `ι(x) * f`. -/
theorem rootDividedDifference_ι_mul (i : ι)
    (hi : IsLeftRegular (SymmetricAlgebra.ι R M (P.root i))) (x : M) (f : SymmetricAlgebra R M) :
    P.rootDividedDifference i hi (SymmetricAlgebra.ι R M x * f) =
      P.coroot' i x • f +
        SymmetricAlgebra.ι R M (P.reflection i x) * P.rootDividedDifference i hi f := by
  rw [rootDividedDifference_def, SymmetricAlgebra.dividedDifference_mul,
    ← rootDividedDifference_def, rootDividedDifference_ι, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, SymmetricAlgebra.map_apply_ι]; rfl

/-- Composition `δ_{i_1} ∘ ⋯ ∘ δ_{i_m}` of reflection divided-difference operators along a word
`ω` of regular root indices. -/
noncomputable def wordDividedDifference
    (ω : List {i : ι // IsLeftRegular (SymmetricAlgebra.ι R M (P.root i))}) :
    SymmetricAlgebra R M →ₗ[R] SymmetricAlgebra R M :=
  ω.foldr (fun j acc ↦ (P.rootDividedDifference j.val j.property).comp acc) LinearMap.id

/-- Unfolds `RootPairing.wordDividedDifference`. -/
theorem wordDividedDifference_def
    (ω : List {i : ι // IsLeftRegular (SymmetricAlgebra.ι R M (P.root i))}) :
    P.wordDividedDifference ω =
      ω.foldr (fun j acc ↦ (P.rootDividedDifference j.val j.property).comp acc) LinearMap.id :=
          (rfl)

/-- The divided-difference operator along the empty word is the identity map. -/
@[simp] theorem wordDividedDifference_nil : P.wordDividedDifference [] = LinearMap.id := (rfl)

/-- Composition law for `RootPairing.wordDividedDifference` on a `cons` word `j :: ω`. -/
@[simp] theorem wordDividedDifference_cons
    (j : {i : ι // IsLeftRegular (SymmetricAlgebra.ι R M (P.root i))})
    (ω : List {i : ι // IsLeftRegular (SymmetricAlgebra.ι R M (P.root i))}) :
    P.wordDividedDifference (j :: ω) =
      (P.rootDividedDifference j.val j.property).comp (P.wordDividedDifference ω) := (rfl)

/-- Evaluates `RootPairing.wordDividedDifference` on a `cons` word `j :: ω`. -/
theorem wordDividedDifference_cons_apply
    (j : {i : ι // IsLeftRegular (SymmetricAlgebra.ι R M (P.root i))})
    (ω : List {i : ι // IsLeftRegular (SymmetricAlgebra.ι R M (P.root i))})
    (p : SymmetricAlgebra R M) :
    P.wordDividedDifference (j :: ω) p =
      P.rootDividedDifference j.val j.property (P.wordDividedDifference ω p) := (rfl)

/-- Product of reflections `s_{i_1} ⋯ s_{i_m} : M ≃ₗ[R] M` along a word of root indices. -/
def wordReflection (ω : List ι) : M ≃ₗ[R] M :=
  ω.foldr (fun i acc ↦ acc.trans (P.reflection i)) (LinearEquiv.refl R M)

/-- Unfolds `RootPairing.wordReflection`. -/
theorem wordReflection_def (ω : List ι) :
    P.wordReflection ω = ω.foldr (fun i acc ↦ acc.trans (P.reflection i)) (.refl R M) := (rfl)

/-- The reflection product along the empty word is the identity equivalence. -/
@[simp] theorem wordReflection_nil : P.wordReflection [] = LinearEquiv.refl R M := (rfl)

/-- Action of `RootPairing.wordReflection` on a `cons` word `i :: ω`. -/
@[simp] theorem wordReflection_cons (i : ι) (ω : List ι) (x : M) :
    P.wordReflection (i :: ω) x = P.reflection i (P.wordReflection ω x) := (rfl)

/-- Pairing equivariance `⟨w(x), y⟩ = ⟨x, w⁻¹(y)⟩` for reflection words `w = s_{i_1} ⋯ s_{i_m}`. -/
theorem toLinearMap_wordReflection_eq (ω : List ι) (x : M) (y : N) :
    P.toLinearMap (P.wordReflection ω x) y =
      P.toLinearMap x ((P.flip.wordReflection ω).symm y) := by
  induction ω generalizing x y with
  | nil => rfl
  | cons i ω ih =>
    rw [wordReflection_cons]
    have hstep : P.toLinearMap (P.reflection i (P.wordReflection ω x)) y =
        P.toLinearMap (P.wordReflection ω x) (P.flip.reflection i y) := by
      rw [P.reflection_apply, ← P.coreflection_eq_flip_reflection, P.coreflection_apply, map_sub,
        LinearMap.sub_apply, map_smul, LinearMap.smul_apply, map_sub, map_smul,
        LinearMap.flip_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    rw [hstep, ih]
    exact congrArg (P.toLinearMap x) (by
      change (P.flip.wordReflection ω).symm (P.flip.reflection i y) =
        ((P.flip.wordReflection ω).trans (P.flip.reflection i)).symm y
      rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply]
      exact congrArg (P.flip.wordReflection ω).symm
        ((LinearEquiv.symm_apply_eq (P.flip.reflection i)).mpr
          (P.flip.reflection_same i y).symm).symm)

/-- **Bernstein–Gelfand–Gelfand Divided-Difference Leibniz Formula**: expanding
`δ_ω(ι_M(λ) * f)` as `ι_M(s_{i_1} ⋯ s_{i_m}(λ)) * δ_ω(f)` plus the sum over `r` of
`⟨u_r(λ), α_{i_r}^∨⟩ δ_{ω^{(r)}}(f)`. -/
theorem wordDividedDifference_ι_mul
    (ω : List {i : ι // IsLeftRegular (SymmetricAlgebra.ι R M (P.root i))})
    (lam : M) (f : SymmetricAlgebra R M) :
    P.wordDividedDifference ω (SymmetricAlgebra.ι R M lam * f) =
      SymmetricAlgebra.ι R M (P.wordReflection (ω.map Subtype.val) lam) *
        P.wordDividedDifference ω f +
      ∑ r : Fin ω.length,
        P.coroot' (ω[r.val]).val
          (P.wordReflection ((ω.drop (r.val + 1)).map Subtype.val) lam) •
          P.wordDividedDifference (ω.eraseIdx r.val) f := by
  induction ω with
  | nil => simp
  | cons j ω ih =>
    rw [wordDividedDifference_cons_apply, ih, map_add, P.rootDividedDifference_ι_mul, map_sum,
      List.map_cons, wordReflection_cons]
    have hsum : ∑ r : Fin (j :: ω).length,
        P.coroot' ((j :: ω)[r.val]).val
          (P.wordReflection (((j :: ω).drop (r.val + 1)).map Subtype.val) lam) •
          P.wordDividedDifference ((j :: ω).eraseIdx r.val) f =
        P.coroot' j.val (P.wordReflection (ω.map Subtype.val) lam) •
          P.wordDividedDifference ω f +
        ∑ x : Fin ω.length,
          P.rootDividedDifference j.val j.property
            (P.coroot' (ω[x.val]).val
              (P.wordReflection ((ω.drop (x.val + 1)).map Subtype.val) lam) •
              P.wordDividedDifference (ω.eraseIdx x.val) f) := by
      let g : Fin (ω.length + 1) → SymmetricAlgebra R M := fun r ↦
        P.coroot' ((j :: ω)[r.val]).val
          (P.wordReflection (((j :: ω).drop (r.val + 1)).map Subtype.val) lam) •
          P.wordDividedDifference ((j :: ω).eraseIdx r.val) f
      change ∑ r : Fin (ω.length + 1), g r = _
      rw [Fin.sum_univ_succ]; congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_smul]; dsimp only [g]
      simp only [Fin.val_succ, List.getElem_cons_succ, List.drop_succ_cons,
        List.eraseIdx_cons_succ, wordDividedDifference_cons_apply]
    rw [hsum, wordDividedDifference_cons_apply]; abel

/-- **Chevalley's Cap-Product Formula**: applying the degree-`0` augmentation
`SymmetricAlgebra.algebraMapInv` to the BGG Leibniz identity gives
`ε(δ_ω(ι_M(λ) * f)) = ∑_{r = 0}^{m - 1} ⟨λ, u_r^{-1}(α_{i_r}^∨)⟩ ε(δ_{ω^{(r)}}(f))`. -/
theorem algebraMapInv_wordDividedDifference_ι_mul
    (ω : List {i : ι // IsLeftRegular (SymmetricAlgebra.ι R M (P.root i))})
    (lam : M) (f : SymmetricAlgebra R M) :
    SymmetricAlgebra.algebraMapInv
        (P.wordDividedDifference ω (SymmetricAlgebra.ι R M lam * f)) =
      ∑ r : Fin ω.length,
        P.toLinearMap lam
          ((P.flip.wordReflection ((ω.drop (r.val + 1)).map Subtype.val)).symm
            (P.coroot (ω[r.val]).val)) *
          SymmetricAlgebra.algebraMapInv
            (P.wordDividedDifference (ω.eraseIdx r.val) f) := by
  rw [P.wordDividedDifference_ι_mul, map_add, map_mul, SymmetricAlgebra.algebraMapInv_ι,
    zero_mul, zero_add, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, smul_eq_mul]; congr 1
  change P.toLinearMap (P.wordReflection ((ω.drop (r.val + 1)).map Subtype.val) lam)
    (P.coroot (ω[r.val]).val) = _
  exact P.toLinearMap_wordReflection_eq _ lam _

end BGG

end RootPairing
