module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.Topology.Instances.Matrix

import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import TauCeti.LinearAlgebra.FreeModule.PID
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Haar Measures on $p$-Adic Matrices and Linear Maps

Normalized probability Haar measures on compact additive topological groups, Haar measures of
$\mathbb{Z}_p$-submodules in finite-rank free modules, and exact surjectivity and singularity
probabilities for random $p$-adic matrices and linear maps:

1. **Compact matrices and normalized additive Haar measure**: `Matrix.instCompactSpaceHaarMatrix`,
   `Matrix.colAddEquivHaarMatrix`, `MeasureTheory.Measure.addHaarProb`, uniqueness,
     pushforward along
   continuous surjective additive maps (`AddMonoidHom.measurePreserving_addHaarProb`) and
   equivalences, product factorization (`addHaarProb_prod`, `addHaarProb_pi`, `addHaarProb_fun`),
   and normalized counting measure (`addHaarProb_eq_count_of_finite`).
2. **Submodules of finite-rank $\mathbb{Z}_p$-modules**: submodules of finitely generated Hausdorff
   topological $\mathbb{Z}_p$-modules are compact, closed, and measurable; finite-index submodules
   are finite free of full rank, with Haar measure $\lvert \mathbb{Z}_p^a \mathbin{/} S
   \rvert^{-1}$ (or $0$ if infinite), yielding `addHaarProb_range_mulVecLin_le`.
3. **Surjectivity probability via Nakayama**: over a finite field, row independence equals
   surjectivity (`Matrix.linearIndependent_rows_iff_surjective_mulVecLin`), giving
   `Matrix.natCard_surjective_mulVecLin_field`; over $\mathbb{Z}_p$, Nakayama reduces surjectivity
   to reduction mod $p$ (`Matrix.surjective_mulVecLin_iff_map_toZMod`), giving
   $\prod_{i=c-a+1}^c (1 - p^{-i})$ (`addHaarProb_surjective_mulVecLin`).
4. **Surjective composition and vanishing determinant**: for surjective $f : B \twoheadrightarrow A$
   between finite-rank free $\mathbb{Z}_p$-modules, composing $f$ with a random map $C \to B$ is
   surjective with probability $\prod_{i=c-a+1}^c (1 - p^{-i})$
   (`addHaarProb_surjective_comp_mulVecLin`, `addHaarProb_surjective_comp_constr`,
   `addHaarProb_surjective_comp_linearEquiv`, `addHaarProb_surjective_comp_addEquiv`), and
   $\{M \in M_n(\mathbb{Z}_p) : \det M = 0\}$ has measure $0$ (`addHaarProb_det_eq_zero`), plus
   $p = 2$ witnesses (`exists_padic_two_haarMatrix_witnesses`).

## Main declarations

- `Matrix.instCompactSpaceHaarMatrix`, `Matrix.colAddEquivHaarMatrix`,
  `Matrix.measurePreserving_colAddEquiv`,
  `Matrix.linearIndependent_rows_iff_surjective_mulVecLin`,
  `Matrix.natCard_surjective_mulVecLin_field`, `Matrix.surjective_mulVecLin_iff_map_toZMod`,
  `Matrix.measurableSet_surjective_mulVecLin`.
- `MeasureTheory.Measure.addHaarProb`,
  `MeasureTheory.Measure.addHaarProb_eq_of_isProbabilityMeasure`,
  `AddMonoidHom.measurePreserving_addHaarProb`, `AddEquiv.measurePreserving_addHaarProb`,
  `MeasureTheory.Measure.addHaarProb_prod`, `MeasureTheory.Measure.addHaarProb_pi`,
  `MeasureTheory.Measure.addHaarProb_fun`, `MeasureTheory.Measure.addHaarProb_eq_count_of_finite`.
- `PadicInt.isCompact_submodule_padicInt`, `PadicInt.isClosed_submodule_padicInt`,
  `PadicInt.measurableSet_submodule_padicInt`, `PadicInt.module_free_submodule_padicInt`,
  `PadicInt.module_finite_submodule_padicInt`, `PadicInt.finrank_submodule_eq_of_finite_quotient`,
  `PadicInt.finrank_submodule_pi_eq_of_finite_quotient`, `PadicInt.natCard_quotient_pPow_smul_top`.
- `MeasureTheory.Measure.addHaarProb_submodule_padicInt`,
  `MeasureTheory.Measure.addHaarProb_range_mulVecLin_le`,
  `MeasureTheory.Measure.addHaarProb_surjective_mulVecLin`,
  `MeasureTheory.Measure.addHaarProb_surjective_comp_mulVecLin`,
  `MeasureTheory.Measure.addHaarProb_surjective_comp_constr`,
  `MeasureTheory.Measure.addHaarProb_surjective_comp_linearEquiv`,
  `MeasureTheory.Measure.addHaarProb_surjective_comp_addEquiv`,
  `MeasureTheory.Measure.addHaarProb_det_eq_zero`,
  `MeasureTheory.Measure.exists_padic_two_haarMatrix_witnesses`.

## References

* Yifeng Huang, *Cokernels of random matrix products and flag Cohen--Lenstra heuristic*,
  arXiv:2403.09909 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Pointwise Topology

/-! ### 1. Compact Matrix Instances, Column Equivalence, and Normalized Probability Haar Measure -/

namespace Matrix

/-- A matrix space over a compact space with its entrywise product topology is compact. -/
scoped instance instCompactSpaceHaarMatrix {m n R : Type*}
    [TopologicalSpace R] [CompactSpace R] : CompactSpace (Matrix m n R) :=
  inferInstanceAs (CompactSpace (m → n → R))

/-- Additive equivalence identifying an `m × n` matrix with its `n`-tuple of columns. -/
def colAddEquivHaarMatrix (m n R : Type*) [Add R] : Matrix m n R ≃+ (n → m → R) where
  toFun M j i := M i j
  invFun v := Matrix.of fun i j ↦ v j i
  left_inv M := by ext i j; rfl
  right_inv v := by ext j i; rfl
  map_add' _ _ := rfl

/-- Definitional characterization of `Matrix.colAddEquivHaarMatrix`. -/
theorem colAddEquiv_def (m n R : Type*) [Add R] :
    ⇑(colAddEquivHaarMatrix m n R) = fun (M : Matrix m n R) (j : n) (i : m) ↦ M i j := rfl

@[simp, grind =] theorem colAddEquiv_apply {m n R : Type*} [Add R] (M : Matrix m n R) (j : n)
    (i : m) : colAddEquivHaarMatrix m n R M j i = M i j := rfl

@[simp, grind =] theorem colAddEquiv_symm_apply {m n R : Type*} [Add R] (v : n → m → R) (i : m)
    (j : n) : (colAddEquivHaarMatrix m n R).symm v i j = v j i := rfl

/-- Applying `Matrix.colAddEquivHaarMatrix` to a matrix extracts its `j`-th column vector. -/
theorem colAddEquiv_eq_col {m n R : Type*} [Add R] (M : Matrix m n R) (j : n) :
    colAddEquivHaarMatrix m n R M j = M.col j := rfl

/-- The column equivalence `Matrix.colAddEquivHaarMatrix` is continuous. -/
@[continuity, fun_prop] theorem continuous_colAddEquiv {m n R : Type*} [Add R]
    [TopologicalSpace R] : Continuous (colAddEquivHaarMatrix m n R) :=
  continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_id.matrix_elem _ _

/-- The inverse of `Matrix.colAddEquivHaarMatrix` is continuous. -/
@[continuity, fun_prop] theorem continuous_colAddEquiv_symm {m n R : Type*} [Add R]
    [TopologicalSpace R] : Continuous (colAddEquivHaarMatrix m n R).symm :=
  continuous_matrix fun i j ↦ (continuous_apply i).comp (continuous_apply j)

/-- A matrix map `M.mulVecLin` lands inside `S` iff every column of `M` lies in `S`. -/
theorem range_mulVecLin_le_iff_forall_col_mem {m n R : Type*} [CommSemiring R] [Fintype n]
    (M : Matrix m n R) (S : Submodule R (m → R)) :
    LinearMap.range M.mulVecLin ≤ S ↔ ∀ j : n, M.col j ∈ S := by
  rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff]; rfl

end Matrix

open scoped Matrix

namespace MeasureTheory.Measure

section AddHaarProb

variable (G : Type*) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
/-- Canonical normalized probability Haar measure on a compact Borel additive topological group. -/
noncomputable def addHaarProb : Measure G :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)

/-- Definitional unfolding of `MeasureTheory.Measure.addHaarProb`. -/
theorem addHaarProb_def :
    addHaarProb G = Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts G) := rfl

instance isProbabilityMeasure_addHaarProb : IsProbabilityMeasure (addHaarProb G) :=
  ⟨by rw [addHaarProb_def, ← TopologicalSpace.PositiveCompacts.coe_top]; exact addHaarMeasure_self⟩

instance isAddHaarMeasure_addHaarProb : (addHaarProb G).IsAddHaarMeasure :=
  isAddHaarMeasure_addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)

instance isAddRightInvariant_addHaarProb : (addHaarProb G).IsAddRightInvariant :=
  isAddRightInvariant_of_isAddHaarMeasure_of_isFiniteMeasure (addHaarProb G)

instance isNegInvariant_addHaarProb : (addHaarProb G).IsNegInvariant :=
  isNegInvariant_of_isAddHaarMeasure_of_isFiniteMeasure (addHaarProb G)

@[grind =] theorem addHaarProb_univ : addHaarProb G Set.univ = 1 := measure_univ

variable {G} in
/-- Uniqueness of normalized additive Haar probability measure on a compact Borel additive group. -/
theorem addHaarProb_eq_of_isProbabilityMeasure (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsAddHaarMeasure] : μ = addHaarProb G :=
  isAddHaarMeasure_eq_of_isProbabilityMeasure μ (addHaarProb G)

end AddHaarProb

end MeasureTheory.Measure

section HomAndEquivPushforward

variable {G H : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [CompactSpace H] [MeasurableSpace H] [BorelSpace H]

namespace AddMonoidHom

/-- Continuous surjective additive homomorphisms preserve `addHaarProb`. -/
theorem measurePreserving_addHaarProb {f : G →+ H} (hf : Continuous f)
    (hsurj : Function.Surjective f) :
    MeasurePreserving f (Measure.addHaarProb G) (Measure.addHaarProb H) :=
  f.measurePreserving hf hsurj (by simp)

end AddMonoidHom

namespace AddEquiv

/-- Continuous additive equivalences between compact Borel groups preserve `addHaarProb`. -/
theorem measurePreserving_addHaarProb (e : G ≃+ H) (he : Continuous e) :
    MeasurePreserving e (Measure.addHaarProb G) (Measure.addHaarProb H) :=
  e.toAddMonoidHom.measurePreserving_addHaarProb he e.surjective

/-- Bicontinuous additive equivalences preserve `addHaarProb` on arbitrary sets. -/
theorem addHaarProb_preimage (e : G ≃+ H) (he : Continuous e)
    (hesymm : Continuous e.symm) (s : Set H) :
    Measure.addHaarProb G (e ⁻¹' s) = Measure.addHaarProb H s := by
  let m : G ≃ᵐ H := Homeomorph.toMeasurableEquiv ⟨e, he, hesymm⟩
  have hmap : (Measure.addHaarProb G).map m = Measure.addHaarProb H :=
    (e.measurePreserving_addHaarProb he).map_eq
  rw [← show (⇑m ⁻¹' s) = (⇑e ⁻¹' s) from rfl, ← MeasurableEquiv.map_apply, hmap]

end AddEquiv

end HomAndEquivPushforward

namespace MeasureTheory.Measure

section PushforwardAndProduct

variable {G H : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [CompactSpace H] [MeasurableSpace H] [BorelSpace H]

/-- Pushforward of `addHaarProb G` along a continuous surjective additive homomorphism. -/
theorem addHaarProb_map_of_surjective {f : G →+ H} (hf : Continuous f)
    (hsurj : Function.Surjective f) : (addHaarProb G).map f = addHaarProb H :=
  (f.measurePreserving_addHaarProb hf hsurj).map_eq

/-- Preimage measure under a continuous surjective additive homomorphism. -/
theorem addHaarProb_preimage_of_surjective {f : G →+ H} (hf : Continuous f)
    (hsurj : Function.Surjective f) {s : Set H} (hs : MeasurableSet s) :
    addHaarProb G (f ⁻¹' s) = addHaarProb H s :=
  (f.measurePreserving_addHaarProb hf hsurj).measure_preimage hs.nullMeasurableSet

/-- Normalized Haar probability measure on a binary product factors as the product measure. -/
theorem addHaarProb_prod [SecondCountableTopology H] :
    addHaarProb (G × H) = (addHaarProb G).prod (addHaarProb H) :=
  let _ : IsProbabilityMeasure ((addHaarProb G).prod (addHaarProb H)) :=
    ⟨by rw [← Set.univ_prod_univ, Measure.prod_prod, addHaarProb_univ, addHaarProb_univ, one_mul]⟩
  (addHaarProb_eq_of_isProbabilityMeasure ((addHaarProb G).prod (addHaarProb H))).symm

/-- Normalized Haar probability measure on a finite product equals `Measure.pi`. -/
theorem addHaarProb_pi {ι : Type*} [Fintype ι] (K : ι → Type*) [∀ i, AddGroup (K i)]
    [∀ i, TopologicalSpace (K i)] [∀ i, IsTopologicalAddGroup (K i)] [∀ i, CompactSpace (K i)]
    [∀ i, SecondCountableTopology (K i)] [∀ i, MeasurableSpace (K i)] [∀ i, BorelSpace (K i)] :
    addHaarProb (∀ i, K i) = Measure.pi (fun i ↦ addHaarProb (K i)) :=
  let _ : IsProbabilityMeasure (Measure.pi (fun i ↦ addHaarProb (K i))) :=
    ⟨by rw [Measure.pi_univ]; simp⟩
  (addHaarProb_eq_of_isProbabilityMeasure (Measure.pi (fun i ↦ addHaarProb (K i)))).symm

/-- Normalized Haar probability measure on `Fin c → G` equals `Measure.pi`. -/
theorem addHaarProb_fun (c : ℕ) [SecondCountableTopology G] :
    addHaarProb (Fin c → G) = Measure.pi (fun _ ↦ addHaarProb G) :=
  addHaarProb_pi (fun _ : Fin c ↦ G)

end PushforwardAndProduct

section FiniteDiscrete

variable (H : Type*) [AddGroup H] [Finite H] [TopologicalSpace H] [DiscreteTopology H]
  [MeasurableSpace H] [BorelSpace H]

/-- On a finite discrete Borel additive group, `addHaarProb` is normalized counting measure. -/
theorem addHaarProb_eq_count_of_finite :
    addHaarProb H = (Nat.card H : ℝ≥0∞)⁻¹ • Measure.count := by
  let μ : Measure H := (Nat.card H : ℝ≥0∞)⁻¹ • Measure.count
  have hinv0 : (Nat.card H : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_natCard,
      ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (ENNReal.natCast_ne_top _)⟩
  have hhaar : μ.IsAddHaarMeasure :=
    { toIsOpenPosMeasure := ⟨fun U _ ⟨x, hx⟩ ↦ (ENNReal.mul_pos hinv0 (zero_lt_one.trans_le
        ((Measure.count_singleton x).symm.trans_le
          (measure_mono (Set.singleton_subset_iff.mpr hx)))).ne').ne'⟩
      toIsAddLeftInvariant := isAddLeftInvariant_smul _ }
  exact (addHaarProb_eq_of_isProbabilityMeasure μ).symm

/-- On a finite discrete Borel additive group, `addHaarProb H s = Nat.card s / Nat.card H`. -/
theorem addHaarProb_apply_of_finite (s : Set H) :
    addHaarProb H s = (Nat.card s : ℝ≥0∞) / (Nat.card H : ℝ≥0∞) := by
  have hs : MeasurableSet s := by
    rw [‹BorelSpace H›.measurable_eq, borel_eq_top_of_discrete]; trivial
  have hfin : s.Finite := Set.toFinite s
  rw [addHaarProb_eq_count_of_finite, smul_apply, smul_eq_mul, Measure.count_apply hs,
    hfin.encard_eq_coe_toFinset_card, Nat.card_coe_set_eq s, Set.ncard_def,
    hfin.encard_eq_coe_toFinset_card, ENat.toNat_natCast, ENat.toENNReal_coe, div_eq_mul_inv,
    mul_comm]

end FiniteDiscrete

end MeasureTheory.Measure

namespace Matrix

/-- The column equivalence `Matrix.colAddEquivHaarMatrix` preserves `addHaarProb`. -/
theorem measurePreserving_colAddEquiv {m n R : Type*} [Finite m] [Finite n] [AddGroup R]
    [TopologicalSpace R] [IsTopologicalAddGroup R] [CompactSpace R] [SecondCountableTopology R]
    [MeasurableSpace R] [BorelSpace R] : MeasurePreserving (colAddEquivHaarMatrix m n R)
      (Measure.addHaarProb (Matrix m n R)) (Measure.addHaarProb (n → m → R)) :=
  (colAddEquivHaarMatrix m n R).measurePreserving_addHaarProb continuous_colAddEquiv

end Matrix

/-! ### 2. Submodules of Finite-Rank $\mathbb{Z}_p$-Modules and Submodule Haar Measures -/

namespace PadicInt

section Submodules

variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]

/-- Every $\mathbb{Z}_p$-submodule of a free $\mathbb{Z}_p$-module is free. -/
theorem module_free_submodule_padicInt [Module.Free ℤ_[p] M] (S : Submodule ℤ_[p] M) :
    Module.Free ℤ_[p] S := Submodule.free_of_isPrincipalIdealRing S

private noncomputable def submoduleQuotientEquivAddSubgroup (S : Submodule ℤ_[p] M) :
    (M ⧸ S) ≃ (M ⧸ S.toAddSubgroup) := by
  let f : M →+ (M ⧸ S) := (Submodule.mkQ S).toAddMonoidHom
  have hker : f.ker = S.toAddSubgroup := by ext x; simp [f, AddMonoidHom.mem_ker]
  exact ((QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f (Submodule.mkQ_surjective S))).toEquiv.symm

/-- Quotient cardinality of `(p : ℤ_[p]) ^ k • ⊤` inside `Fin a → ℤ_[p]` equals `p ^ (k * a)`. -/
theorem natCard_quotient_pPow_smul_top (a k : ℕ) :
    Nat.card ((Fin a → ℤ_[p]) ⧸ ((p : ℤ_[p]) ^ k • (⊤ : Submodule ℤ_[p] (Fin a → ℤ_[p])))) =
      p ^ (k * a) := by
  let S : Submodule ℤ_[p] (Fin a → ℤ_[p]) := (p : ℤ_[p]) ^ k • ⊤
  let f : (Fin a → ℤ_[p]) →+ (Fin a → ZMod (p ^ k)) :=
    { toFun := fun v i ↦ toZModPow k (v i), map_zero' := by ext i; simp,
      map_add' := fun u v ↦ by ext i; exact map_add _ _ _ }
  have hsurj : Function.Surjective f := fun w ↦ by
    choose g hg using fun i ↦ ZMod.ringHom_surjective (toZModPow (p := p) k) (w i)
    exact ⟨g, funext hg⟩
  have hker : f.ker = S.toAddSubgroup := by
    ext v; simp only [AddMonoidHom.mem_ker, f, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Submodule.mem_toAddSubgroup, S]
    rw [funext_iff, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Pi.zero_apply, toZModPow_eq_zero_iff_dvd]; constructor
    · intro hv; choose u hu using hv; exact ⟨u, trivial, funext fun i ↦ by simp [hu i, mul_comm]⟩
    · rintro ⟨u, -, rfl⟩ i; exact ⟨u i, by simp [mul_comm]⟩
  let q := (submoduleQuotientEquivAddSubgroup S).trans ((QuotientAddGroup.quotientAddEquivOfEq
    hker.symm).trans (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj)).toEquiv
  rw [Nat.card_congr q, Nat.card_fun, Nat.card_zmod, Nat.card_fin, pow_mul]
variable [Module.Finite ℤ_[p] M]
/-- Every $\mathbb{Z}_p$-submodule of a finitely generated $\mathbb{Z}_p$-module is FG. -/
theorem module_finite_submodule_padicInt (S : Submodule ℤ_[p] M) : Module.Finite ℤ_[p] S :=
  Module.Finite.iff_fg.mpr (IsNoetherian.noetherian S)

/-- A finite-index $\mathbb{Z}_p$-submodule of a finite free $\mathbb{Z}_p$-module has full rank.
-/
theorem finrank_submodule_eq_of_finite_quotient [Module.Free ℤ_[p] M]
    {S : Submodule ℤ_[p] M} (hfin : Finite (M ⧸ S)) :
    Module.finrank ℤ_[p] S = Module.finrank ℤ_[p] M := by
  have : Module.Free ℤ_[p] S := module_free_submodule_padicInt S
  have : Module.Finite ℤ_[p] S := module_finite_submodule_padicInt S
  refine le_antisymm (Submodule.finrank_le S) ?_
  have : Finite (M ⧸ S.toAddSubgroup) := Finite.of_equiv _ (submoduleQuotientEquivAddSubgroup S)
  have hpos : 0 < S.toAddSubgroup.index := by rw [AddSubgroup.index_eq_card]; exact Nat.card_pos
  have hne : ((S.toAddSubgroup.index : ℕ) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  let f : M →ₗ[ℤ_[p]] S := (LinearMap.lsmul ℤ_[p] M (S.toAddSubgroup.index : ℤ_[p])).codRestrict S
    fun x ↦ by
      rw [LinearMap.lsmul_apply, Nat.cast_smul_eq_nsmul]
      exact AddSubgroup.nsmul_index_mem S.toAddSubgroup x
  have hinj : Function.Injective f := fun x y hxy ↦
    smul_right_injective M hne (by simpa [f] using congrArg Subtype.val hxy)
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- A submodule of a finite free $\mathbb{Z}_p$-module has finite quotient iff it has full rank. -/
theorem finite_quotient_iff_finrank_eq [Module.Free ℤ_[p] M] (S : Submodule ℤ_[p] M) :
    Finite (M ⧸ S) ↔ Module.finrank ℤ_[p] S = Module.finrank ℤ_[p] M := by
  refine ⟨finrank_submodule_eq_of_finite_quotient, fun h ↦ ?_⟩
  let b := Module.Free.chooseBasis ℤ_[p] M
  have : ∀ i, Finite (ℤ_[p] ⧸ Ideal.span {Submodule.smithNormalFormCoeffs b h i}) := fun i ↦
    PadicInt.finite_quotient_span (Submodule.smithNormalFormCoeffs_ne_zero b h i)
  exact Finite.of_equiv _ (S.quotientEquivPiSpan b h).symm.toEquiv

/-- A finite-index $\mathbb{Z}_p$-submodule of `Fin a → ℤ_[p]` has rank `a`. -/
theorem finrank_submodule_pi_eq_of_finite_quotient {a : ℕ}
    {S : Submodule ℤ_[p] (Fin a → ℤ_[p])} (hfin : Finite ((Fin a → ℤ_[p]) ⧸ S)) :
    Module.finrank ℤ_[p] S = a := by
  simpa [Module.finrank_fin_fun] using finrank_submodule_eq_of_finite_quotient hfin
section Topological
variable [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℤ_[p] M]
/-- Every $\mathbb{Z}_p$-submodule of a finitely generated topological $\mathbb{Z}_p$-module is
compact. -/
theorem isCompact_submodule_padicInt (S : Submodule ℤ_[p] M) : IsCompact (S : Set M) := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian S
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let f : (Fin s.card → ℤ_[p]) →ₗ[ℤ_[p]] M :=
    { toFun := fun c ↦ ∑ i : Fin s.card, c i • (e i : M),
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib],
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hcont : Continuous f :=
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).smul continuous_const
  have hrange : Set.range f = (S : Set M) := by
    ext x; simp only [Set.mem_range, LinearMap.coe_mk, AddHom.coe_mk, SetLike.mem_coe, f]
    rw [← hs, Submodule.mem_span_finset]; constructor
    · rintro ⟨c, rfl⟩
      let g : M → ℤ_[p] := fun y ↦ if hy : y ∈ s then c (e.symm ⟨y, hy⟩) else 0
      refine ⟨g, fun y hm ↦ by_contradiction fun hn ↦
        hm (dite_eq_right_iff.mpr fun h ↦ absurd h hn), ?_⟩
      rw [← Finset.sum_attach s (fun y ↦ g y • y)]
      exact (Fintype.sum_equiv e (fun i ↦ c i • (e i : M)) (fun y : s ↦ g y.val • y.val)
        (fun i ↦ by simp [g, (e i).property])).symm
    · rintro ⟨g, _, rfl⟩
      exact ⟨fun i ↦ g (e i), (Fintype.sum_equiv e (fun i ↦ g (e i) • (e i : M))
        (fun y ↦ g y.val • y.val) (fun _ ↦ rfl)).trans (Finset.sum_attach s (fun y ↦ g y • y))⟩
  rw [← hrange]; exact isCompact_range hcont

/-- Submodules of finitely generated topological $\mathbb{Z}_p$-modules are compact subspaces. -/
scoped instance instCompactSpaceSubmodulePadicInt (S : Submodule ℤ_[p] M) :
    CompactSpace S :=
  isCompact_iff_compactSpace.mp (isCompact_submodule_padicInt S)
variable [T2Space M]
/-- Submodules of finitely generated Hausdorff topological $\mathbb{Z}_p$-modules are closed. -/
theorem isClosed_submodule_padicInt (S : Submodule ℤ_[p] M) : IsClosed (S : Set M) :=
  (isCompact_submodule_padicInt S).isClosed

/-- Submodules of finitely generated Hausdorff Borel $\mathbb{Z}_p$-modules are measurable. -/
theorem measurableSet_submodule_padicInt [MeasurableSpace M] [BorelSpace M]
    (S : Submodule ℤ_[p] M) : MeasurableSet (S : Set M) :=
  (isClosed_submodule_padicInt S).measurableSet
end Topological
end Submodules
end PadicInt

open scoped PadicInt

namespace MeasureTheory.Measure
section SubmoduleHaarGeneral
variable {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
  [Module.Finite ℤ_[p] M] [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [IsTopologicalAddGroup M] [ContinuousSMul ℤ_[p] M] [MeasurableSpace M] [BorelSpace M]
/-- A finite-index $\mathbb{Z}_p$-submodule $S \le M$ has Haar probability measure
$\lvert M \mathbin{/} S \rvert^{-1}$. -/
theorem addHaarProb_submodule_of_finite_quotient
    (S : Submodule ℤ_[p] M) (hfin : Finite (M ⧸ S)) :
    addHaarProb M (S : Set M) = (Nat.card (M ⧸ S) : ℝ≥0∞)⁻¹ := by
  let q := PadicInt.submoduleQuotientEquivAddSubgroup S
  have : Finite (M ⧸ S.toAddSubgroup) := Finite.of_equiv (M ⧸ S) q
  have : S.toAddSubgroup.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  have hmul := AddSubgroup.index_mul_measure S.toAddSubgroup
    (PadicInt.measurableSet_submodule_padicInt S) (addHaarProb M)
  rw [addHaarProb_univ, AddSubgroup.index_eq_card, ← Nat.card_congr q] at hmul
  change (Nat.card (M ⧸ S) : ℝ≥0∞) * addHaarProb M (S : Set M) = 1 at hmul
  have hne0 : (Nat.card (M ⧸ S) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  calc
    addHaarProb M (S : Set M) = (Nat.card (M ⧸ S) : ℝ≥0∞)⁻¹ *
          ((Nat.card (M ⧸ S) : ℝ≥0∞) * addHaarProb M (S : Set M)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _), one_mul]
    _ = (Nat.card (M ⧸ S) : ℝ≥0∞)⁻¹ := by rw [hmul, mul_one]

/-- An infinite-index $\mathbb{Z}_p$-submodule $S \le M$ has Haar probability measure $0$. -/
theorem addHaarProb_submodule_of_infinite_quotient (S : Submodule ℤ_[p] M)
    (hinf : Infinite (M ⧸ S)) : addHaarProb M (S : Set M) = 0 := by
  let g : ℕ ↪ M ⧸ S := Infinite.natEmbedding (M ⧸ S)
  choose x hx using fun n : ℕ ↦ Submodule.Quotient.mk_surjective S (g n)
  have hdisj : Pairwise (fun m n ↦ Disjoint (x m +ᵥ (S : Set M)) (x n +ᵥ (S : Set M))) := by
    intro m n hmn; rw [Set.disjoint_left]; rintro z ⟨s₁, hs₁, hEq₁⟩ ⟨s₂, hs₂, hEq₂⟩
    apply hmn (g.injective ?_); rw [← hx m, ← hx n, Submodule.Quotient.eq]
    dsimp only at hEq₁ hEq₂; rw [vadd_eq_add] at hEq₁ hEq₂
    rw [show x m - x n = s₂ - s₁ by
      calc x m - x n = (x m + s₁ - s₁) - (x n + s₂ - s₂) := by abel
        _ = s₂ - s₁ := by rw [hEq₁, ← hEq₂]; abel]
    exact S.sub_mem hs₂ hs₁
  have hle : ∀ N : ℕ, (N : ℝ≥0∞) * addHaarProb M (S : Set M) ≤ 1 := fun N ↦ by
    calc (N : ℝ≥0∞) * addHaarProb M (S : Set M)
        = ∑ _i ∈ Finset.range N, addHaarProb M (S : Set M) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ i ∈ Finset.range N, addHaarProb M (x i +ᵥ (S : Set M)) :=
          Finset.sum_congr rfl fun i _ ↦ (measure_vadd _ _ _).symm
      _ = addHaarProb M (⋃ i ∈ Finset.range N, x i +ᵥ (S : Set M)) :=
          (measure_biUnion_finset (fun _ _ _ _ hij ↦ hdisj hij)
            (fun i _ ↦ (PadicInt.measurableSet_submodule_padicInt S).const_vadd (x i))).symm
      _ ≤ addHaarProb M Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := addHaarProb_univ M
  by_contra hne; obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hne ENNReal.one_ne_top
  exact (hle N).not_gt hN
end SubmoduleHaarGeneral
section SubmoduleHaarPi
variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
/-- Haar probability measure of any $\mathbb{Z}_p$-submodule $S \le \mathbb{Z}_p^a$. -/
theorem addHaarProb_submodule_padicInt {a : ℕ} (S : Submodule ℤ_[p] (Fin a → ℤ_[p])) :
    addHaarProb (Fin a → ℤ_[p]) (S : Set (Fin a → ℤ_[p])) =
      (ENat.card ((Fin a → ℤ_[p]) ⧸ S) : ℝ≥0∞)⁻¹ := by
  rcases finite_or_infinite ((Fin a → ℤ_[p]) ⧸ S) with hfin | hinf
  · rw [addHaarProb_submodule_of_finite_quotient S hfin, ENat.card_eq_coe_natCard,
      ENat.toENNReal_coe]
  · rw [addHaarProb_submodule_of_infinite_quotient S hinf, ENat.card_eq_top_of_infinite,
      ENat.toENNReal_top, ENNReal.inv_top]

/-- Real-valued Haar probability measure of a $\mathbb{Z}_p$-submodule $S \le \mathbb{Z}_p^a$. -/
theorem addHaarProb_real_submodule_padicInt {a : ℕ} (S : Submodule ℤ_[p] (Fin a → ℤ_[p])) :
    (addHaarProb (Fin a → ℤ_[p])).real (S : Set (Fin a → ℤ_[p])) =
      @ite _ (Finite ((Fin a → ℤ_[p]) ⧸ S)) (Classical.propDecidable _)
        (Nat.card ((Fin a → ℤ_[p]) ⧸ S) : ℝ)⁻¹ 0 := by
  classical
  rw [measureReal_def, addHaarProb_submodule_padicInt]
  rcases finite_or_infinite ((Fin a → ℤ_[p]) ⧸ S) with hfin | hinf
  · simp [hfin, ENat.card_eq_coe_natCard, ENNReal.toReal_inv]
  · simp [not_finite_iff_infinite.mpr hinf, ENat.card_eq_top_of_infinite]

/-- Probability that a Haar-random $a \times c$ matrix over $\mathbb{Z}_p$ has image contained in
$S \le \mathbb{Z}_p^a$, expressed via `ENat.card`. Note $c = 0$ gives $1$. -/
theorem addHaarProb_range_mulVecLin_le {a c : ℕ} (S : Submodule ℤ_[p] (Fin a → ℤ_[p])) :
    addHaarProb (Matrix (Fin a) (Fin c) ℤ_[p]) {M | LinearMap.range M.mulVecLin ≤ S} =
      (ENat.card ((Fin a → ℤ_[p]) ⧸ S) : ℝ≥0∞)⁻¹ ^ c := by
  have hpre : {M : Matrix (Fin a) (Fin c) ℤ_[p] | LinearMap.range M.mulVecLin ≤ S} =
      Matrix.colAddEquivHaarMatrix (Fin a) (Fin c) ℤ_[p] ⁻¹'
        Set.univ.pi (fun _ : Fin c ↦ (S : Set (Fin a → ℤ_[p]))) := by
    ext M; simp [Matrix.range_mulVecLin_le_iff_forall_col_mem, Matrix.colAddEquiv_eq_col]
  have hmeas : MeasurableSet (Set.univ.pi (fun _ : Fin c ↦ (S : Set (Fin a → ℤ_[p])))) :=
    MeasurableSet.univ_pi fun _ ↦ PadicInt.measurableSet_submodule_padicInt S
  rw [hpre, (Matrix.measurePreserving_colAddEquiv (m := Fin a) (n := Fin c)
    (R := ℤ_[p])).measure_preimage hmeas.nullMeasurableSet, addHaarProb_fun, Measure.pi_pi]
  simp [addHaarProb_submodule_padicInt]

/-- Finite-index specialization of `addHaarProb_range_mulVecLin_le`. -/
theorem addHaarProb_range_mulVecLin_le_of_finite {a c : ℕ} (S : Submodule ℤ_[p] (Fin a → ℤ_[p]))
    (hfin : Finite ((Fin a → ℤ_[p]) ⧸ S)) : addHaarProb (Matrix (Fin a) (Fin c) ℤ_[p])
      {M | LinearMap.range M.mulVecLin ≤ S} = (Nat.card ((Fin a → ℤ_[p]) ⧸ S) : ℝ≥0∞)⁻¹ ^ c := by
  rw [addHaarProb_range_mulVecLin_le, ENat.card_eq_coe_natCard, ENat.toENNReal_coe]

/-- Infinite-index specialization of `addHaarProb_range_mulVecLin_le`. -/
theorem addHaarProb_range_mulVecLin_le_of_infinite {a c : ℕ}
    (S : Submodule ℤ_[p] (Fin a → ℤ_[p])) (hinf : Infinite ((Fin a → ℤ_[p]) ⧸ S)) :
    addHaarProb (Matrix (Fin a) (Fin c) ℤ_[p]) {M | LinearMap.range M.mulVecLin ≤ S} =
      if c = 0 then 1 else 0 := by
  rw [addHaarProb_range_mulVecLin_le, ENat.card_eq_top_of_infinite, ENat.toENNReal_top,
    ENNReal.inv_top]
  rcases eq_or_ne c 0 with rfl | hc <;> simp [*]

/-- Case-split form of `addHaarProb_range_mulVecLin_le`. -/
theorem addHaarProb_range_mulVecLin_le_ite {a c : ℕ} (S : Submodule ℤ_[p] (Fin a → ℤ_[p])) :
    addHaarProb (Matrix (Fin a) (Fin c) ℤ_[p]) {M | LinearMap.range M.mulVecLin ≤ S} =
      @ite _ (Finite ((Fin a → ℤ_[p]) ⧸ S)) (Classical.propDecidable _)
        ((Nat.card ((Fin a → ℤ_[p]) ⧸ S) : ℝ≥0∞)⁻¹ ^ c) (if c = 0 then 1 else 0) := by
  classical
  rcases finite_or_infinite ((Fin a → ℤ_[p]) ⧸ S) with hfin | hinf
  · simp [hfin, addHaarProb_range_mulVecLin_le_of_finite S hfin]
  · simp [not_finite_iff_infinite.mpr hinf, addHaarProb_range_mulVecLin_le_of_infinite S hinf]

/-- Real-valued probability that a Haar-random $a \times c$ matrix over $\mathbb{Z}_p$ has image
contained in $S \le \mathbb{Z}_p^a$. -/
theorem addHaarProb_real_range_mulVecLin_le {a c : ℕ} (S : Submodule ℤ_[p] (Fin a → ℤ_[p])) :
    (addHaarProb (Matrix (Fin a) (Fin c) ℤ_[p])).real {M | LinearMap.range M.mulVecLin ≤ S} =
      @ite _ (Finite ((Fin a → ℤ_[p]) ⧸ S)) (Classical.propDecidable _)
        ((Nat.card ((Fin a → ℤ_[p]) ⧸ S) : ℝ)⁻¹ ^ c) (if c = 0 then 1 else 0) := by
  classical
  rw [measureReal_def, addHaarProb_range_mulVecLin_le_ite]
  rcases finite_or_infinite ((Fin a → ℤ_[p]) ⧸ S) with hfin | hinf
  · simp [hfin, ENNReal.toReal_pow, ENNReal.toReal_inv]
  · rcases eq_or_ne c 0 with rfl | hc <;> simp [not_finite_iff_infinite.mpr hinf, *]
end SubmoduleHaarPi
end MeasureTheory.Measure

/-! ### 3. Finite-Field Row Independence, Nakayama Criterion, and Surjectivity Probability -/

namespace Matrix
/-- Over any field, `A.mulVecLin` is surjective iff the rows of `A` are linearly independent. -/
theorem linearIndependent_rows_iff_surjective_mulVecLin {F m n : Type*} [Field F] [Finite m]
    [Fintype n] (A : Matrix m n F) :
    LinearIndependent F A.row ↔ Function.Surjective A.mulVecLin := by
  cases nonempty_fintype m
  rw [show Function.Surjective A.mulVecLin ↔ Function.Surjective A.mulVec from Iff.rfl,
    mulVec_surjective_iff_rank_eq_card, ← finrank_span_range_row,
    linearIndependent_iff_card_eq_finrank_span, eq_comm, Set.finrank]

/-- Over a finite field `F`, the number of `a × c` matrices with surjective `mulVecLin`. -/
theorem natCard_surjective_mulVecLin_field {F : Type*} [Field F] [Fintype F] (a c : ℕ) :
    Nat.card {A : Matrix (Fin a) (Fin c) F // Function.Surjective A.mulVecLin} =
      if a ≤ c then ∏ i : Fin a, (Fintype.card F ^ c - Fintype.card F ^ (i : ℕ)) else 0 := by
  let e : {A : Matrix (Fin a) (Fin c) F // Function.Surjective A.mulVecLin} ≃
      {s : Fin a → Fin c → F // LinearIndependent F s} :=
    { toFun := fun A ↦ ⟨A.val.row,
      (linearIndependent_rows_iff_surjective_mulVecLin A.val).mpr A.property⟩
      invFun := fun s ↦ ⟨Matrix.of s.val,
        (linearIndependent_rows_iff_surjective_mulVecLin (Matrix.of s.val)).mp s.property⟩
      left_inv := fun A ↦ Subtype.ext (by ext i j; rfl)
      right_inv := fun s ↦ Subtype.ext (by ext i j; rfl) }
  rw [Nat.card_congr e]; by_cases hac : a ≤ c
  · have hfin : a ≤ Module.finrank F (Fin c → F) := by simpa [Module.finrank_fin_fun] using hac
    simpa [hac, Module.finrank_fin_fun] using card_linearIndependent (K := F) (V := Fin c → F) hfin
  · have : IsEmpty {s : Fin a → Fin c → F // LinearIndependent F s} :=
      ⟨fun s ↦ hac (by simpa [Module.finrank_fin_fun] using s.property.fintype_card_le_finrank)⟩
    simp [hac]
section Nakayama
variable {p : ℕ} [Fact p.Prime]
/-- **Nakayama surjectivity criterion over $\mathbb{Z}_p$**: `M.mulVecLin` is surjective iff its
reduction modulo `p` is surjective. -/
theorem surjective_mulVecLin_iff_map_toZMod {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℤ_[p]) : Function.Surjective M.mulVecLin ↔
      Function.Surjective (M.map (PadicInt.toZMod (p := p))).mulVecLin := by
  cases nonempty_fintype m
  classical
  constructor
  · intro hsurj w
    choose y hy using fun i ↦ ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) (w i)
    obtain ⟨x, hx⟩ := hsurj y; refine ⟨PadicInt.toZMod ∘ x, funext fun i ↦ ?_⟩
    change (M.map PadicInt.toZMod).mulVec (PadicInt.toZMod ∘ x) i = w i
    rw [← RingHom.map_mulVec, show M.mulVec x = y from hx, hy i]
  · intro hsurj
    let I : Ideal ℤ_[p] := IsLocalRing.maximalIdeal ℤ_[p]
    have hI : I ≤ Ring.jacobson ℤ_[p] := by
      rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    refine LinearMap.surjective_of_surjective_comp_mkQ M.mulVecLin I hI fun q ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨u, hu⟩ := hsurj (PadicInt.toZMod ∘ y)
    choose x hx using fun j ↦ ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) (u j)
    refine ⟨x, ?_⟩; rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hmem : ∀ i : m, y i - M.mulVecLin x i ∈ I := fun i ↦ by
      change y i - M.mulVec x i ∈ IsLocalRing.maximalIdeal ℤ_[p]
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, sub_eq_zero]
      have hi := congr_fun hu i
      change (M.map PadicInt.toZMod).mulVec u i = PadicInt.toZMod (y i) at hi
      rw [show u = PadicInt.toZMod ∘ x from funext fun j ↦ (hx j).symm,
        ← RingHom.map_mulVec] at hi; exact hi.symm
    have hdecomp : M.mulVecLin x - y =
        ∑ i : m, (M.mulVecLin x i - y i) • (Pi.single i (1 : ℤ_[p]) : m → ℤ_[p]) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp]; exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem_smul (I.neg_mem (hmem i) |> fun h ↦ by simpa using h) trivial

/-- The set of matrices `M : Matrix m n ℤ_[p]` with surjective `M.mulVecLin` is measurable. -/
theorem measurableSet_surjective_mulVecLin {m n : Type*} [Finite m] [Fintype n]
    [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] :
    MeasurableSet {M : Matrix m n ℤ_[p] | Function.Surjective M.mulVecLin} := by
  have hpre : {M : Matrix m n ℤ_[p] | Function.Surjective M.mulVecLin} =
      (fun M : Matrix m n ℤ_[p] ↦ M.map (PadicInt.toZMod (p := p))) ⁻¹'
        {A : Matrix m n (ZMod p) | Function.Surjective A.mulVecLin} :=
    Set.ext fun M ↦ surjective_mulVecLin_iff_map_toZMod M
  rw [hpre]; exact (isOpen_discrete _).measurableSet.preimage
    (continuous_id.matrix_map PadicInt.continuous_toZMod).measurable
end Nakayama
end Matrix
namespace MeasureTheory.Measure
section SurjectivityHaar
variable {p : ℕ} [hp : Fact p.Prime]
omit hp in
private lemma prod_Icc_one_sub_prime_inv_eq_of_lt {a c : ℕ} (hca : c < a) :
    (∏ i ∈ Finset.Icc ((c : ℤ) - a + 1) (c : ℤ), (1 - (p : ℝ)⁻¹ ^ i)) = 0 := by
  have h0 : (0 : ℤ) ∈ Finset.Icc ((c : ℤ) - a + 1) (c : ℤ) := Finset.mem_Icc.mpr (by omega)
  exact Finset.prod_eq_zero h0 (by simp)

private lemma prod_Icc_one_sub_prime_inv_nonneg (a c : ℕ) :
    0 ≤ ∏ i ∈ Finset.Icc ((c : ℤ) - a + 1) (c : ℤ), (1 - (p : ℝ)⁻¹ ^ i) := by
  by_cases hac : a ≤ c
  · refine Finset.prod_nonneg fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi; have hi_pos : 0 ≤ i := by omega
    have hpow : (p : ℝ)⁻¹ ^ i ≤ 1 := by
      lift i to ℕ using hi_pos
      simpa using pow_le_one₀ (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le))
    linarith
  · rw [prod_Icc_one_sub_prime_inv_eq_of_lt (lt_of_not_ge hac)]

private lemma ofReal_prod_Icc_one_sub_prime_inv (a c : ℕ) :
    ENNReal.ofReal (∏ i ∈ Finset.Icc ((c : ℤ) - a + 1) (c : ℤ), (1 - (p : ℝ)⁻¹ ^ i)) =
      if a ≤ c then (∏ i : Fin a, (p ^ c - p ^ (i : ℕ)) : ℕ) / ((p ^ (c * a) : ℕ) : ℝ≥0∞)
      else 0 := by
  by_cases hac : a ≤ c
  · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hac))]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hfac : ∀ k : Fin a, (p ^ c - p ^ (k : ℕ) : ℕ) / (p ^ c : ℝ) =
        1 - (p : ℝ)⁻¹ ^ ((c : ℤ) - k) := fun k ↦ by
      rw [Nat.cast_sub (Nat.pow_le_pow_right hp.out.pos (le_trans k.isLt.le hac)), Nat.cast_pow,
        Nat.cast_pow, sub_div, div_self (pow_ne_zero c hp0), inv_zpow', neg_sub, zpow_sub₀ hp0,
        zpow_natCast, zpow_natCast]
    have hbij : ∏ i ∈ Finset.Icc ((c : ℤ) - a + 1) (c : ℤ), (1 - (p : ℝ)⁻¹ ^ i) =
        ∏ k : Fin a, (1 - (p : ℝ)⁻¹ ^ ((c : ℤ) - k)) := by
      refine (Finset.prod_bij (fun (k : Fin a) _ ↦ (c : ℤ) - k)
        (fun k _ ↦ by simp only [Finset.mem_Icc]; omega)
        (fun k₁ _ k₂ _ hk ↦ Fin.ext (by omega)) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)).symm
      simp only [Finset.mem_Icc] at hi
      have htoNat : (((c : ℤ) - i).toNat : ℤ) = (c : ℤ) - i := Int.toNat_of_nonneg (by omega)
      exact ⟨⟨((c : ℤ) - i).toNat, by omega⟩, Finset.mem_univ _, by simp only; omega⟩
    have hprod_real :
        ∏ i ∈ Finset.Icc ((c : ℤ) - a + 1) (c : ℤ), (1 - (p : ℝ)⁻¹ ^ i) =
          ((∏ i : Fin a, (p ^ c - p ^ (i : ℕ)) : ℕ) : ℝ) / ((p ^ (c * a) : ℕ) : ℝ) := by
      rw [hbij]; simp_rw [← hfac, Finset.prod_div_distrib]
      congr 1; · push_cast; rfl
      · push_cast; rw [Finset.prod_const, Finset.card_fin, ← pow_mul]
    rw [hprod_real, ENNReal.ofReal_div_of_pos (by exact_mod_cast pow_pos hp.out.pos (c * a)),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  · rw [ite_eq_right_iff.mpr (fun ha ↦ False.elim (hac ha)),
      prod_Icc_one_sub_prime_inv_eq_of_lt (lt_of_not_ge hac), ENNReal.ofReal_zero]
variable [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
/-- **Haar probability of surjectivity for $a \times c$ $p$-adic matrices**:
$\mathbb{P}_{M \in M_{a \times c}(\mathbb{Z}_p)}(M \text{ is surjective}) =
\prod_{i = c - a + 1}^{c} (1 - p^{-i})$. -/
theorem addHaarProb_surjective_mulVecLin (a c : ℕ) :
    addHaarProb (Matrix (Fin a) (Fin c) ℤ_[p]) {M | Function.Surjective M.mulVecLin} =
      ENNReal.ofReal (∏ i ∈ Finset.Icc ((c : ℤ) - a + 1) (c : ℤ), (1 - (p : ℝ)⁻¹ ^ i)) := by
  let red : Matrix (Fin a) (Fin c) ℤ_[p] →+ Matrix (Fin a) (Fin c) (ZMod p) :=
    { toFun := fun M ↦ M.map (PadicInt.toZMod (p := p)),
      map_zero' := by ext i j; simp, map_add' := fun M N ↦ by ext i j; simp }
  have hsurj : Function.Surjective red := fun A ↦ by
    choose g hg using fun i j ↦ ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) (A i j)
    exact ⟨Matrix.of g, by ext i j; exact hg i j⟩
  have hpre : {M : Matrix (Fin a) (Fin c) ℤ_[p] | Function.Surjective M.mulVecLin} =
      red ⁻¹' {A : Matrix (Fin a) (Fin c) (ZMod p) | Function.Surjective A.mulVecLin} :=
    Set.ext fun M ↦ Matrix.surjective_mulVecLin_iff_map_toZMod M
  rw [hpre, addHaarProb_preimage_of_surjective (continuous_id.matrix_map PadicInt.continuous_toZMod)
    hsurj (isOpen_discrete _).measurableSet, addHaarProb_apply_of_finite]
  have hcard_mat : Nat.card (Matrix (Fin a) (Fin c) (ZMod p)) = p ^ (c * a) := by
    rw [Matrix.card_matrix, Nat.card_zmod, Nat.card_fin, Nat.card_fin]
  have hcard_surj : Nat.card {A : Matrix (Fin a) (Fin c) (ZMod p) //
      Function.Surjective A.mulVecLin} =
        if a ≤ c then ∏ i : Fin a, (p ^ c - p ^ (i : ℕ)) else 0 := by
    simpa [Nat.card_zmod] using Matrix.natCard_surjective_mulVecLin_field (F := ZMod p) a c
  change (Nat.card {A : Matrix (Fin a) (Fin c) (ZMod p) // Function.Surjective A.mulVecLin} :
      ℝ≥0∞) / (Nat.card (Matrix (Fin a) (Fin c) (ZMod p)) : ℝ≥0∞) = _
  rw [hcard_mat, hcard_surj, ofReal_prod_Icc_one_sub_prime_inv]
  by_cases hac : a ≤ c <;> simp [hac]

/-- Real-valued Haar probability of surjectivity for $a \times c$ $p$-adic matrices. -/
theorem addHaarProb_real_surjective_mulVecLin (a c : ℕ) :
    (addHaarProb (Matrix (Fin a) (Fin c) ℤ_[p])).real {M | Function.Surjective M.mulVecLin} =
      ∏ i ∈ Finset.Icc ((c : ℤ) - a + 1) (c : ℤ), (1 - (p : ℝ)⁻¹ ^ i) := by
  rw [measureReal_def, addHaarProb_surjective_mulVecLin,
    ENNReal.toReal_ofReal (prod_Icc_one_sub_prime_inv_nonneg a c)]
end SurjectivityHaar

/-! ### 4. Surjective Linear Map Composition (`lem:needed`) -/

section SurjectiveComposition

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]

/-- **Matrix form of surjective linear map composition**: for surjective
$f : \mathbb{Z}_p^b \twoheadrightarrow \mathbb{Z}_p^a$, a Haar-random $b \times c$ matrix $M$
has $f \circ M$ surjective with probability $\prod_{i = c - a + 1}^{c} (1 - p^{-i})$. -/
theorem addHaarProb_surjective_comp_mulVecLin {a b c : ℕ}
    (f : (Fin b → ℤ_[p]) →ₗ[ℤ_[p]] (Fin a → ℤ_[p])) (hf : Function.Surjective f) :
    addHaarProb (Matrix (Fin b) (Fin c) ℤ_[p]) {M | Function.Surjective (f ∘ₗ M.mulVecLin)} =
      ENNReal.ofReal (∏ i ∈ Finset.Icc ((c : ℤ) - a + 1) (c : ℤ), (1 - (p : ℝ)⁻¹ ^ i)) := by
  let F := LinearMap.toMatrix' f; have hF : F.mulVecLin = f := LinearMap.mulVecLin_toMatrix' f
  choose v hv using fun i : Fin a ↦ hf (Pi.single i (1 : ℤ_[p]))
  let s := (Pi.basisFun ℤ_[p] (Fin a)).constr ℤ_[p] v
  have hfs : f ∘ₗ s = LinearMap.id := by
    apply (Pi.basisFun ℤ_[p] (Fin a)).ext; intro i; simp [s, hv]
  let S := LinearMap.toMatrix' s
  have hFS : F * S = 1 := Matrix.mulVecLin_injective <| by
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, hF]
    simpa [S, LinearMap.mulVecLin_toMatrix'] using hfs
  let leftMulF : Matrix (Fin b) (Fin c) ℤ_[p] →+ Matrix (Fin a) (Fin c) ℤ_[p] :=
    { toFun := fun M ↦ F * M, map_zero' := Matrix.mul_zero F, map_add' := Matrix.mul_add F }
  have hpre : {M : Matrix (Fin b) (Fin c) ℤ_[p] | Function.Surjective (f ∘ₗ M.mulVecLin)} =
      leftMulF ⁻¹' {N : Matrix (Fin a) (Fin c) ℤ_[p] | Function.Surjective N.mulVecLin} :=
    Set.ext fun M ↦ by simp [leftMulF, Matrix.mulVecLin_mul, hF]
  rw [hpre, addHaarProb_preimage_of_surjective (continuous_const.matrix_mul continuous_id)
    (fun N ↦ ⟨S * N, by simp [leftMulF, ← Matrix.mul_assoc, hFS]⟩)
    Matrix.measurableSet_surjective_mulVecLin, addHaarProb_surjective_mulVecLin]

/-- Real-valued version of `MeasureTheory.Measure.addHaarProb_surjective_comp_mulVecLin`. -/
theorem addHaarProb_real_surjective_comp_mulVecLin {a b c : ℕ}
    (f : (Fin b → ℤ_[p]) →ₗ[ℤ_[p]] (Fin a → ℤ_[p])) (hf : Function.Surjective f) :
    (addHaarProb (Matrix (Fin b) (Fin c) ℤ_[p])).real
        {M | Function.Surjective (f ∘ₗ M.mulVecLin)} =
      ∏ i ∈ Finset.Icc ((c : ℤ) - a + 1) (c : ℤ), (1 - (p : ℝ)⁻¹ ^ i) := by
  rw [measureReal_def, addHaarProb_surjective_comp_mulVecLin f hf,
    ENNReal.toReal_ofReal (prod_Icc_one_sub_prime_inv_nonneg a c)]

omit [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] in
private lemma continuous_linearMap_from_pi {B : Type*} [AddCommGroup B] [Module ℤ_[p] B]
    [TopologicalSpace B] [IsTopologicalAddGroup B] [ContinuousSMul ℤ_[p] B]
    {b : ℕ} (g : (Fin b → ℤ_[p]) →ₗ[ℤ_[p]] B) : Continuous g := by
  have hg : ⇑g = fun x : Fin b → ℤ_[p] ↦ ∑ j : Fin b, x j • g (Pi.single j 1) := by
    ext x; conv_lhs => rw [← (Pi.basisFun ℤ_[p] (Fin b)).sum_equivFun x]; simp [map_smul]
  rw [hg]
  exact continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).smul continuous_const

section ArbitraryModules
variable {A B : Type*}
  [AddCommGroup A] [Module ℤ_[p] A] [Module.Free ℤ_[p] A] [Module.Finite ℤ_[p] A]
  [AddCommGroup B] [Module ℤ_[p] B] [Module.Free ℤ_[p] B] [Module.Finite ℤ_[p] B]
  [TopologicalSpace B] [CompactSpace B] [T2Space B] [IsTopologicalAddGroup B]
  [ContinuousSMul ℤ_[p] B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
/-- **General surjective linear map composition over $\mathbb{Z}_p$**: for surjective
$f : B \twoheadrightarrow A$ between finite-rank free $\mathbb{Z}_p$-modules, composing $f$ with a
Haar-random linear map $\mathbb{Z}_p^c \to B$ is surjective with probability
$\prod_{i = c - \mathrm{rank}(A) + 1}^{c} (1 - p^{-i})$. -/
theorem addHaarProb_surjective_comp_constr (c : ℕ) (f : B →ₗ[ℤ_[p]] A)
    (hf : Function.Surjective f) : addHaarProb (Fin c → B)
        {v | Function.Surjective (f ∘ₗ (Pi.basisFun ℤ_[p] (Fin c)).constr ℤ_[p] v)} =
      ENNReal.ofReal (∏ i ∈ Finset.Icc ((c : ℤ) - Module.finrank ℤ_[p] A + 1) (c : ℤ),
        (1 - (p : ℝ)⁻¹ ^ i)) := by
  let a := Module.finrank ℤ_[p] A; let b := Module.finrank ℤ_[p] B
  let eA := (Module.finBasis ℤ_[p] A).equivFun
  let eB := (Module.finBasis ℤ_[p] B).equivFun.symm
  have heB : Continuous eB := continuous_linearMap_from_pi eB.toLinearMap
  let hB := heB.homeoOfEquivCompactToT2 (f := eB.toEquiv)
  let φ : Matrix (Fin b) (Fin c) ℤ_[p] ≃+ (Fin c → B) :=
    (Matrix.colAddEquivHaarMatrix (Fin b)
      (Fin c) ℤ_[p]).trans (AddEquiv.piCongrRight fun _ ↦ eB.toAddEquiv)
  have hφ : Continuous φ :=
    (continuous_pi fun j ↦ heB.comp (continuous_apply j)).comp Matrix.continuous_colAddEquiv
  have hφs : Continuous φ.symm := Matrix.continuous_colAddEquiv_symm.comp
    (continuous_pi fun j ↦ hB.symm.continuous.comp (continuous_apply j))
  let f' := eA.toLinearMap ∘ₗ f ∘ₗ eB.toLinearMap
  have heA (g : (Fin c → ℤ_[p]) →ₗ[ℤ_[p]] A) :
      Function.Surjective (eA.toLinearMap ∘ₗ g) ↔ Function.Surjective g :=
    ⟨fun hg y ↦ by obtain ⟨x, hx⟩ := hg (eA y); exact ⟨x, eA.injective hx⟩,
      fun hg ↦ eA.surjective.comp hg⟩
  have hpre : {M : Matrix (Fin b) (Fin c) ℤ_[p] | Function.Surjective (f' ∘ₗ M.mulVecLin)} =
      φ ⁻¹' {v : Fin c → B |
        Function.Surjective (f ∘ₗ (Pi.basisFun ℤ_[p] (Fin c)).constr ℤ_[p] v)} := by
    ext M; have hconstr : (Pi.basisFun ℤ_[p] (Fin c)).constr ℤ_[p] (φ M) =
        eB.toLinearMap ∘ₗ M.mulVecLin := by
      apply (Pi.basisFun ℤ_[p] (Fin c)).ext; intro j; simp [φ, Matrix.colAddEquiv_eq_col]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hconstr, f']
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, heA]
  rw [← φ.addHaarProb_preimage hφ hφs, ← hpre,
    addHaarProb_surjective_comp_mulVecLin f' (eA.surjective.comp (hf.comp eB.surjective))]

/-- Real-valued version of `MeasureTheory.Measure.addHaarProb_surjective_comp_constr`. -/
theorem addHaarProb_real_surjective_comp_constr (c : ℕ) (f : B →ₗ[ℤ_[p]] A)
    (hf : Function.Surjective f) : (addHaarProb (Fin c → B)).real
        {v | Function.Surjective (f ∘ₗ (Pi.basisFun ℤ_[p] (Fin c)).constr ℤ_[p] v)} =
      ∏ i ∈ Finset.Icc ((c : ℤ) - Module.finrank ℤ_[p] A + 1) (c : ℤ), (1 - (p : ℝ)⁻¹ ^ i) := by
  rw [measureReal_def, addHaarProb_surjective_comp_constr c f hf,
    ENNReal.toReal_ofReal (prod_Icc_one_sub_prime_inv_nonneg _ c)]

/-- Linear-equivalence variant of `addHaarProb_surjective_comp_constr`. -/
theorem addHaarProb_surjective_comp_linearEquiv {C : Type*} [AddCommGroup C] [Module ℤ_[p] C]
    (c : ℕ) (f : B →ₗ[ℤ_[p]] A) (hf : Function.Surjective f) (e : C ≃ₗ[ℤ_[p]] (Fin c → ℤ_[p])) :
    addHaarProb (Fin c → B) {v | Function.Surjective
        (f ∘ₗ ((Pi.basisFun ℤ_[p] (Fin c)).constr ℤ_[p] v ∘ₗ e.toLinearMap))} =
      ENNReal.ofReal (∏ i ∈ Finset.Icc ((c : ℤ) - Module.finrank ℤ_[p] A + 1) (c : ℤ),
        (1 - (p : ℝ)⁻¹ ^ i)) := by
  have hset : {v : Fin c → B | Function.Surjective (f ∘ₗ
        ((Pi.basisFun ℤ_[p] (Fin c)).constr ℤ_[p] v ∘ₗ e.toLinearMap))} =
      {v : Fin c → B | Function.Surjective (f ∘ₗ (Pi.basisFun ℤ_[p] (Fin c)).constr ℤ_[p] v)} :=
    Set.ext fun v ↦ e.toEquiv.surjective_comp (f ∘ₗ (Pi.basisFun ℤ_[p] (Fin c)).constr ℤ_[p] v)
  rw [hset]; exact addHaarProb_surjective_comp_constr c f hf

/-- Basis variant of `addHaarProb_surjective_comp_constr`. -/
theorem addHaarProb_surjective_comp_basis {C : Type*} [AddCommGroup C] [Module ℤ_[p] C]
    (c : ℕ) (f : B →ₗ[ℤ_[p]] A) (hf : Function.Surjective f) (bC : Module.Basis (Fin c) ℤ_[p] C) :
    addHaarProb (Fin c → B) {v | Function.Surjective (f ∘ₗ bC.constr ℤ_[p] v)} =
      ENNReal.ofReal (∏ i ∈ Finset.Icc ((c : ℤ) - Module.finrank ℤ_[p] A + 1) (c : ℤ),
        (1 - (p : ℝ)⁻¹ ^ i)) := by
  have hset : {v : Fin c → B | Function.Surjective (f ∘ₗ bC.constr ℤ_[p] v)} = {v : Fin c → B |
      Function.Surjective (f ∘ₗ ((Pi.basisFun ℤ_[p] (Fin c)).constr ℤ_[p] v ∘ₗ
        bC.equivFun.toLinearMap))} := by
    ext v; have hc : bC.constr ℤ_[p] v =
        (Pi.basisFun ℤ_[p] (Fin c)).constr ℤ_[p] v ∘ₗ bC.equivFun.toLinearMap := by
      apply bC.ext; intro j
      have heq : bC.equivFun (bC j) = Pi.basisFun ℤ_[p] (Fin c) j := by
        ext k; simp [Module.Basis.equivFun_self, Pi.basisFun_apply, Pi.single_apply, eq_comm]
      rw [Module.Basis.constr_basis, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, heq,
        Module.Basis.constr_basis]
    simp only [Set.mem_ofPred_eq, hc]
  rw [hset]; exact addHaarProb_surjective_comp_linearEquiv c f hf bC.equivFun

/-- Compact topological group model `H ≃+ (C →ₗ[ℤ_[p]] B)` variant of surjective composition. -/
theorem addHaarProb_surjective_comp_addEquiv {C H : Type*} [AddCommGroup C] [Module ℤ_[p] C]
    [Module.Free ℤ_[p] C] [Module.Finite ℤ_[p] C] [AddCommGroup H] [TopologicalSpace H]
    [CompactSpace H] [IsTopologicalAddGroup H] [MeasurableSpace H] [BorelSpace H]
    (f : B →ₗ[ℤ_[p]] A) (hf : Function.Surjective f) (ψ : H ≃+ (C →ₗ[ℤ_[p]] B))
    (hψ : ∀ x : C, Continuous fun h ↦ ψ h x) :
    addHaarProb H {h | Function.Surjective (f ∘ₗ ψ h)} = ENNReal.ofReal (∏ i ∈ Finset.Icc
      ((Module.finrank ℤ_[p] C : ℤ) - Module.finrank ℤ_[p] A + 1)
      (Module.finrank ℤ_[p] C : ℤ), (1 - (p : ℝ)⁻¹ ^ i)) := by
  let c := Module.finrank ℤ_[p] C; let bC := Module.finBasis ℤ_[p] C
  let e : H ≃+ (Fin c → B) :=
    { toFun := fun h j ↦ ψ h (bC j), invFun := fun v ↦ ψ.symm (bC.constr ℤ_[p] v),
      left_inv := fun h ↦ by apply ψ.injective; rw [ψ.apply_symm_apply]; apply bC.ext; simp
      right_inv := fun v ↦ by ext j; simp [ψ.apply_symm_apply]
      map_add' := fun h₁ h₂ ↦ by ext j; simp }
  have he : Continuous e := continuous_pi fun j ↦ hψ (bC j)
  have hes : Continuous e.symm := (he.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous
  have hpre : {h : H | Function.Surjective (f ∘ₗ ψ h)} =
      e ⁻¹' {v : Fin c → B | Function.Surjective (f ∘ₗ bC.constr ℤ_[p] v)} := by
    ext h; have hEq : ψ h = bC.constr ℤ_[p] (e h) := by apply bC.ext; intro j; simp [e]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]; rw [← hEq]
  rw [hpre, e.addHaarProb_preimage he hes]; exact addHaarProb_surjective_comp_basis c f hf bC
end ArbitraryModules
/-- Specialization of `addHaarProb_surjective_comp_constr` to a submodule $B \le \mathbb{Z}_p^m$.
-/
theorem addHaarProb_surjective_comp_submodule {A : Type*} (m c : ℕ) [AddCommGroup A]
    [Module ℤ_[p] A] [Module.Free ℤ_[p] A] [Module.Finite ℤ_[p] A]
    (B : Submodule ℤ_[p] (Fin m → ℤ_[p])) (f : B →ₗ[ℤ_[p]] A) (hf : Function.Surjective f) :
    addHaarProb (Fin c → B)
        {v | Function.Surjective (f ∘ₗ (Pi.basisFun ℤ_[p] (Fin c)).constr ℤ_[p] v)} =
      ENNReal.ofReal (∏ i ∈ Finset.Icc ((c : ℤ) - Module.finrank ℤ_[p] A + 1) (c : ℤ),
        (1 - (p : ℝ)⁻¹ ^ i)) := by
  have : Module.Free ℤ_[p] B := PadicInt.module_free_submodule_padicInt B
  have : Module.Finite ℤ_[p] B := PadicInt.module_finite_submodule_padicInt B
  exact addHaarProb_surjective_comp_constr c f hf
end SurjectiveComposition
/-! ### 5. Vanishing Determinant Null Set -/
section DeterminantZero
variable {p : ℕ} [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
/-- Every singleton in $\mathbb{Z}_p$ has Haar probability measure $0$. -/
theorem addHaarProb_singleton_padicInt (x : ℤ_[p]) : addHaarProb ℤ_[p] {x} = 0 := by
  have hle : ∀ k : ℕ, addHaarProb ℤ_[p] {0} ≤ (p ^ k : ℝ≥0∞)⁻¹ := fun k ↦ by
    let e : (Fin 1 → ℤ_[p]) ≃+ ℤ_[p] :=
      { toFun := fun v ↦ v 0, invFun := fun y _ ↦ y,
        left_inv := fun v ↦ by ext i; fin_cases i; rfl,
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    let S : Submodule ℤ_[p] (Fin 1 → ℤ_[p]) := (p : ℤ_[p]) ^ k • ⊤
    have hcard : Nat.card ((Fin 1 → ℤ_[p]) ⧸ S) = p ^ k := by
      simpa using PadicInt.natCard_quotient_pPow_smul_top (p := p) 1 k
    have hfin : Finite ((Fin 1 → ℤ_[p]) ⧸ S) :=
      (Nat.card_pos_iff.mp (by rw [hcard]; exact pow_pos hp.out.pos k)).2
    have himg : e '' (S : Set (Fin 1 → ℤ_[p])) = e.symm ⁻¹' (S : Set (Fin 1 → ℤ_[p])) :=
      Set.ext fun y ↦ ⟨fun ⟨_, hs, hEq⟩ ↦ by simpa [← hEq] using hs,
        fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
    calc addHaarProb ℤ_[p] {0} ≤ addHaarProb ℤ_[p] (e '' (S : Set (Fin 1 → ℤ_[p]))) :=
          measure_mono fun z hz ↦ ⟨0, S.zero_mem, by simp [Set.mem_singleton_iff.mp hz]⟩
      _ = addHaarProb (Fin 1 → ℤ_[p]) (S : Set (Fin 1 → ℤ_[p])) := by
          rw [himg]; exact e.symm.addHaarProb_preimage (continuous_pi fun _ ↦ continuous_id)
            (continuous_apply 0) _
      _ = (p ^ k : ℝ≥0∞)⁻¹ := by
          rw [addHaarProb_submodule_of_finite_quotient S hfin, hcard]; norm_cast
  have hzero : addHaarProb ℤ_[p] {0} = 0 := by
    rw [← nonpos_iff_eq_zero]; refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.mpr hε.ne')
    calc addHaarProb ℤ_[p] {0} ≤ (p ^ k : ℝ≥0∞)⁻¹ := hle k
      _ ≤ (k : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr (by
          exact_mod_cast (Nat.lt_pow_self hp.out.one_lt).le)
      _ ≤ 0 + ε := by rw [zero_add]; exact hk.le
  simpa [haar_singleton] using hzero

/-- For $n \ge 1$, the locus of singular $n \times n$ matrices over $\mathbb{Z}_p$ has Haar
probability measure $0$. -/
theorem addHaarProb_det_eq_zero :
    ∀ {n : ℕ}, 1 ≤ n → addHaarProb (Matrix (Fin n) (Fin n) ℤ_[p]) {M | M.det = 0} = 0
  | 0, hn => absurd hn (by decide)
  | n + 1, _ => by
    let Y := (Fin n → ℤ_[p]) × Matrix (Fin n) (Fin (n + 1)) ℤ_[p]
    let split : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ_[p] ≃+ (ℤ_[p] × Y) :=
      { toFun := fun M ↦ (M 0 0, (fun j ↦ M 0 j.succ, M.submatrix Fin.succ id))
        invFun := fun p ↦ Matrix.of (Fin.cons (Fin.cons p.1 p.2.1) p.2.2)
        left_inv := fun M ↦ by
          ext i j; refine Fin.cases (Fin.cases rfl (fun _ ↦ rfl) j) (fun _ ↦ rfl) i
        right_inv := fun p ↦ by rcases p with ⟨x, r', R⟩; ext <;> rfl
        map_add' := fun M N ↦ by ext <;> rfl }
    have hsc : Continuous split := (continuous_id.matrix_elem 0 0).prodMk
      ((continuous_pi fun j : Fin n ↦ continuous_id.matrix_elem 0 j.succ).prodMk
        (continuous_id.matrix_submatrix Fin.succ id))
    have hss : Continuous split.symm := continuous_matrix fun i j ↦ Fin.cases
      (Fin.cases continuous_fst (fun j' ↦ (continuous_apply j').comp (continuous_fst.comp
        continuous_snd)) j) (fun i' ↦ ((continuous_apply j).comp ((continuous_apply i').comp
        (continuous_snd.comp continuous_snd)))) i
    let projB : Y →+ Matrix (Fin n) (Fin n) ℤ_[p] :=
      { toFun := fun y ↦ y.2.submatrix id Fin.succ, map_zero' := by ext i j; rfl,
        map_add' := fun _ _ ↦ by ext i j; rfl }
    have hpc : Continuous projB := (continuous_id.matrix_submatrix id Fin.succ).comp continuous_snd
    have hps : Function.Surjective projB := fun B ↦
      ⟨(0, Matrix.of fun i j ↦ Fin.cases 0 (B i) j), by ext i j; rfl⟩
    have hB_ae : ∀ᵐ y ∂addHaarProb Y, (projB y).det ≠ 0 := by
      have hmeasB : MeasurableSet {B : Matrix (Fin n) (Fin n) ℤ_[p] | B.det = 0} :=
        (isClosed_eq continuous_id.matrix_det continuous_const).measurableSet
      have hnull : addHaarProb Y {y | (projB y).det = 0} = 0 := by
        rw [show {y : Y | (projB y).det = 0} = projB ⁻¹' {B | B.det = 0} from rfl,
          addHaarProb_preimage_of_surjective hpc hps hmeasB]
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [Matrix.det_fin_zero]
        · exact addHaarProb_det_eq_zero (Nat.one_le_iff_ne_zero.mpr hn0)
      exact ae_iff.mpr (by simpa [Set.compl_ofPred] using hnull)
    let S : Set (ℤ_[p] × Y) := split.symm ⁻¹' {M | M.det = 0}
    have hS : MeasurableSet S := (isClosed_eq hss.matrix_det continuous_const).measurableSet
    have hsp : addHaarProb (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ_[p]) {M | M.det = 0} =
        ((addHaarProb ℤ_[p]).prod (addHaarProb Y)) S := by
      rw [← addHaarProb_prod, ← split.symm.addHaarProb_preimage hss hsc]
    rw [hsp, Measure.prod_apply_symm hS, lintegral_eq_zero_iff' _]
    · filter_upwards [hB_ae] with y hy
      have hsub : Set.Subsingleton ((fun x ↦ (x, y)) ⁻¹' S) := fun x₁ hx₁ x₂ hx₂ ↦ by
        have hdet (x : ℤ_[p]) : (split.symm (x, y)).det = x * (projB y).det + ∑ k : Fin n,
            (-1) ^ (k.succ : ℕ) * y.1 k * (y.2.submatrix id k.succ.succAbove).det := by
          rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
          refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ ↦ ?_)
          · rw [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero,
              show (split.symm (x, y)) 0 0 = x from rfl,
              show (split.symm (x, y)).submatrix Fin.succ Fin.succ = projB y by ext i j; rfl]
          · rw [show (split.symm (x, y)) 0 k.succ = y.1 k from rfl,
              show (split.symm (x, y)).submatrix Fin.succ k.succ.succAbove =
                y.2.submatrix id k.succ.succAbove by ext i j; rfl]
        have h1 : (split.symm (x₁, y)).det = 0 := hx₁
        have h2 : (split.symm (x₂, y)).det = 0 := hx₂
        rw [hdet x₁] at h1; rw [hdet x₂] at h2
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h1 - h2)).resolve_right hy)
      rcases hsub.eq_empty_or_singleton with hemp | ⟨x₀, hx₀⟩
      · simp [hemp]
      · simp [hx₀, addHaarProb_singleton_padicInt]
    · exact (measurable_measure_prodMk_right hS).aemeasurable

/-- Almost every $n \times n$ matrix over $\mathbb{Z}_p$ ($n \ge 1$) has nonzero determinant. -/
theorem ae_det_ne_zero_addHaarProb {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ M ∂addHaarProb (Matrix (Fin n) (Fin n) ℤ_[p]), M.det ≠ 0 :=
  ae_iff.mpr (by simpa [Set.compl_ofPred] using addHaarProb_det_eq_zero (p := p) hn)

/-- Real-valued Haar probability of the vanishing-determinant locus ($n \ge 1$). -/
theorem addHaarProb_real_det_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    (addHaarProb (Matrix (Fin n) (Fin n) ℤ_[p])).real {M | M.det = 0} = 0 := by
  rw [measureReal_def, addHaarProb_det_eq_zero hn, ENNReal.toReal_zero]

end DeterminantZero

/-! ### 6. Concrete $p = 2$ Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete $p = 2$ non-vacuity and sharpness witnesses for $2$-adic Haar probabilities:
surjectivity probabilities at $(2, 1)$, $(1, 1)$, $(2, 2)$, surjective coordinate-projection
composition, finite-index submodule $2\mathbb{Z}_2^2 \le \mathbb{Z}_2^2$, and singular locus
$\det M = 0$ in $M_2(\mathbb{Z}_2)$. -/
theorem exists_padic_two_haarMatrix_witnesses :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℤ_[2] := borel ℤ_[2]
    have _ : BorelSpace ℤ_[2] := ⟨rfl⟩
    let S : Submodule ℤ_[2] (Fin 2 → ℤ_[2]) := (2 : ℤ_[2]) • ⊤
    let proj : (Fin 2 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 1 → ℤ_[2]) :=
      { toFun := fun v _ ↦ v 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    addHaarProb (Matrix (Fin 2) (Fin 1) ℤ_[2]) {M | Function.Surjective M.mulVecLin} = 0 ∧
      (addHaarProb (Matrix (Fin 1) (Fin 1) ℤ_[2])).real {M | Function.Surjective M.mulVecLin} =
        1 / 2 ∧ (addHaarProb (Matrix (Fin 2) (Fin 2) ℤ_[2])).real
          {M | Function.Surjective M.mulVecLin} = 3 / 8 ∧
      (addHaarProb (Matrix (Fin 2) (Fin 1) ℤ_[2])).real
          {M | Function.Surjective (proj ∘ₗ M.mulVecLin)} = 1 / 2 ∧
      Nat.card ((Fin 2 → ℤ_[2]) ⧸ S) = 4 ∧
      addHaarProb (Fin 2 → ℤ_[2]) (S : Set (Fin 2 → ℤ_[2])) = (4 : ℝ≥0∞)⁻¹ ∧
      addHaarProb (Matrix (Fin 2) (Fin 3) ℤ_[2]) {M | LinearMap.range M.mulVecLin ≤ S} =
        (4 : ℝ≥0∞)⁻¹ ^ 3 ∧ (0 : Matrix (Fin 2) (Fin 2) ℤ_[2]).det = 0 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]).det ≠ 0 ∧
      addHaarProb (Matrix (Fin 2) (Fin 2) ℤ_[2]) {M | M.det = 0} = 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; let _ : MeasurableSpace ℤ_[2] := borel ℤ_[2]
  have _ : BorelSpace ℤ_[2] := ⟨rfl⟩; dsimp only
  let S : Submodule ℤ_[2] (Fin 2 → ℤ_[2]) := (2 : ℤ_[2]) • ⊤
  let proj : (Fin 2 → ℤ_[2]) →ₗ[ℤ_[2]] (Fin 1 → ℤ_[2]) :=
    { toFun := fun v _ ↦ v 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hproj : Function.Surjective proj := fun w ↦ ⟨fun _ ↦ w 0, by ext i; fin_cases i; rfl⟩
  have hcard : Nat.card ((Fin 2 → ℤ_[2]) ⧸ S) = 4 := by
    simpa [S] using PadicInt.natCard_quotient_pPow_smul_top (p := 2) 2 1
  have hfin : Finite ((Fin 2 → ℤ_[2]) ⧸ S) := (Nat.card_pos_iff.mp (by rw [hcard]; decide)).2
  refine ⟨?_, ?_, ?_, ?_, hcard, ?_, ?_, by simp, by simp, addHaarProb_det_eq_zero (by decide)⟩
  · rw [addHaarProb_surjective_mulVecLin]; push_cast
    rw [show Finset.Icc (0 : ℤ) 1 = {0, 1} from by decide, Finset.prod_pair (by decide)]; norm_num
  · rw [addHaarProb_real_surjective_mulVecLin]; norm_num
  · rw [addHaarProb_real_surjective_mulVecLin]; push_cast
    rw [show Finset.Icc (1 : ℤ) 2 = {1, 2} from by decide, Finset.prod_pair (by decide)]; norm_num
  · rw [addHaarProb_real_surjective_comp_mulVecLin proj hproj]; norm_num
  · rw [addHaarProb_submodule_padicInt, ENat.card_eq_coe_natCard, hcard]; norm_cast
  · rw [addHaarProb_range_mulVecLin_le_of_finite S hfin, hcard]; norm_num

end Witnesses

end MeasureTheory.Measure
