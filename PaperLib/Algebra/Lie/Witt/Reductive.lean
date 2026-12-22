module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Lie.Solvable.Basic

import Mathlib.Algebra.Lie.LieTheorem
import TauCeti.Algebra.Lie.Reductive.Basic

/-!
# Reductivity, Scalar Actions, and Irreducible Lie Representations

Over an algebraically closed field `K` of characteristic zero, any Lie subalgebra
`L ≤ Module.End K V` (or faithful Lie algebra `L`) acting irreducibly on a finite-dimensional
`K`-vector space `V` is reductive (`LieAlgebra.HasCentralRadical K L`) with center of dimension at
most `1`, and splits as `center K L ⊕ ⁅L, L⁆` with `⁅L, L⁆` semisimple. Passing through the image
`LieModule.toEnd K L V` extends these consequences to arbitrary (possibly infinite-dimensional) Lie
algebras `L` acting irreducibly on a finite-dimensional `V`: the derived ideal `⁅L, L⁆` (and every
subalgebra containing it) still acts irreducibly on `V`, every ideal `I` of `L` whose image in
`(LieModule.toEnd K L V).range` is solvable acts on `V` by scalars, and if `I ≤ ⁅L, L⁆` as well
then `I` annihilates `V`. Finally, over any algebraically closed field `K` (of arbitrary
characteristic), every irreducible module `M` (not assumed finite-dimensional a priori) over a
one-dimensional Lie algebra `L` is automatically finite-dimensional of dimension `1`.

## Main declarations

* `LieAlgebra.hasCentralRadical_of_equiv` (re-exported from `TauCeti.Algebra.Lie.Solvable.Basic`):
  reductivity (`HasCentralRadical`) transfers along Lie algebra equivalences.
* `LieAlgebra.isCompl_center_derivedSeries_and_isSemisimple`: a finite-dimensional reductive Lie
  algebra in characteristic zero decomposes as `center K L ⊕ ⁅L, L⁆` with `⁅L, L⁆` semisimple.
* `LieSubalgebra.coe_mem_span_one_of_mem_center`: central elements of an irreducible linear Lie
  subalgebra over an algebraically closed field lie in `K ∙ (1 : Module.End K V)`.
* `LieSubalgebra.finrank_center_le_one_of_isIrreducible`: the center of an irreducible linear Lie
  subalgebra over an algebraically closed field has dimension at most `1`.
* `LieSubalgebra.hasCentralRadical_of_isIrreducible`: an irreducible linear Lie subalgebra over an
  algebraically closed field of characteristic zero has central radical.
* `LieSubalgebra.isReductive_and_finrank_center_le_one_of_isIrreducible`: combined reductivity and
  `finrank (center K L) ≤ 1` for irreducible linear Lie subalgebras.
* `LieModule.isIrreducible_range_toEnd`: an irreducible `L`-module is irreducible over
  `(LieModule.toEnd R L V).range`.
* `LieModule.finiteDimensional_of_injective_toEnd`,
  `LieModule.finrank_center_le_one_of_injective_toEnd`,
  `LieModule.hasCentralRadical_of_injective_toEnd`,
  `LieModule.isReductive_and_finrank_center_le_one_of_faithful_isIrreducible`: faithful
  irreducible finite-dimensional representations force `L` to be finite-dimensional and reductive
  with `finrank (center K L) ≤ 1`.
* `LieModule.isIrreducible_derivedSeries`, `LieModule.isIrreducible_of_derivedSeries_le`: for any
  (possibly infinite-dimensional) Lie algebra `L` acting irreducibly on a finite-dimensional `V`
  over an algebraically closed field of characteristic zero, `⁅L, L⁆` and every Lie subalgebra
  containing `⁅L, L⁆` act irreducibly on `V`.
* `LieModule.isSolvable_map_toEnd_of_derivedSeriesOfIdeal_ker`: if `derivedSeriesOfIdeal R L k I`
  lies in `LieModule.ker R L V` (`(LieModule.toEnd R L V).ker`), then
  `I.map (LieModule.toEnd R L V).rangeRestrict` is solvable.
* `LieModule.exists_smul_of_mem_of_isSolvable_map_toEnd`,
  `LieModule.exists_smul_of_mem_of_isSolvable`,
  `LieModule.exists_smul_of_mem_of_derivedSeriesOfIdeal_le_ker`: elements of an ideal `I` with
  solvable image on a finite-dimensional irreducible module act as scalars.
* `LieModule.lie_eq_zero_of_mem_le_derivedSeries_of_isSolvable_map_toEnd`,
  `LieModule.lie_eq_zero_of_mem_le_derivedSeries_of_derivedSeriesOfIdeal_le_ker`: if moreover
  `I ≤ ⁅L, L⁆`, then `I` acts trivially on `V`.
* `LieModule.exists_forall_lie_eq_smul_of_finrank_one`,
  `LieModule.finrank_eq_one_of_isIrreducible_of_finrank_one`,
  `LieModule.exists_forall_lie_eq_smul_base`,
  `LieModule.finrank_eq_one_of_isIrreducible_base`: over an algebraically closed field, any
  irreducible module (without assuming finite-dimensionality) over a one-dimensional Lie algebra
  (and in particular over `K` itself) has `FiniteDimensional K M` and `Module.finrank K M = 1`.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §6.4 and §19.1.
* Priyanshu Chakraborty, S. Eswara Rao, *Partial classification of irreducible modules for
  loop-Witt algebras*, arXiv:2105.03722 (2021) (source licensed under CC0 1.0).
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Reductive decomposition -/

namespace LieAlgebra

section Structure

/-- A finite-dimensional reductive Lie algebra over a field of characteristic zero is the direct
sum of its center and its derived ideal, and its derived ideal is semisimple. -/
theorem isCompl_center_derivedSeries_and_isSemisimple (K L : Type*) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [HasCentralRadical K L] :
    IsCompl (center K L) (derivedSeries K L 1) ∧ IsSemisimple K (derivedSeries K L 1) :=
  ⟨TauCeti.isCompl_center_derivedSeries K L, inferInstance⟩

end Structure

end LieAlgebra

/-! ### 2. Irreducible linear Lie subalgebras of `Module.End K V` -/

namespace LieSubalgebra

section Center

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Every central element of a Lie subalgebra `L ≤ Module.End K V` acting irreducibly on a
finite-dimensional vector space `V` over an algebraically closed field `K` is a scalar multiple of
`1 : Module.End K V`. -/
theorem coe_mem_span_one_of_mem_center (L : LieSubalgebra K (Module.End K V))
    [LieModule.IsIrreducible K L V] {z : L} (hz : z ∈ LieAlgebra.center K L) :
    (z : Module.End K V) ∈ K ∙ (1 : Module.End K V) := by
  obtain ⟨c, hc⟩ := TauCeti.exists_forall_lie_eq_smul K L V ⟨z, hz⟩
  refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
  ext v
  exact (hc v).symm

/-- Over an algebraically closed field `K`, the center of any Lie subalgebra `L ≤ Module.End K V`
acting irreducibly on a finite-dimensional vector space `V` has dimension at most `1`. -/
theorem finrank_center_le_one_of_isIrreducible (L : LieSubalgebra K (Module.End K V))
    [LieModule.IsIrreducible K L V] :
    Module.finrank K (LieAlgebra.center K L) ≤ 1 := by
  let φ : LieAlgebra.center K L →ₗ[K] (K ∙ (1 : Module.End K V)) :=
    LinearMap.codRestrict (K ∙ (1 : Module.End K V))
      (L.incl.toLinearMap.comp (LieAlgebra.center K L).incl.toLinearMap)
      fun z ↦ L.coe_mem_span_one_of_mem_center z.property
  have hφ : Function.Injective φ := fun z₁ z₂ h ↦ by
    have hval : ((z₁ : L) : Module.End K V) = ((z₂ : L) : Module.End K V) :=
      congrArg (fun u : ↥(K ∙ (1 : Module.End K V)) ↦ (u : Module.End K V)) h
    exact Subtype.ext (Subtype.ext hval)
  have hspan : Module.finrank K ↥(K ∙ (1 : Module.End K V)) ≤ 1 := by
    rw [finrank_le_one_iff]
    refine ⟨⟨1, Submodule.mem_span_singleton_self 1⟩, fun w ↦ ?_⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp w.property
    exact ⟨c, Subtype.ext hc⟩
  exact (LinearMap.finrank_le_finrank_of_injective hφ).trans hspan

end Center

section Reductive

variable {K V : Type*} [Field K] [CharZero K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Over an algebraically closed field `K` of characteristic zero, any Lie subalgebra
`L ≤ Module.End K V` acting irreducibly on a finite-dimensional vector space `V` is reductive
(`LieAlgebra.HasCentralRadical K L`). -/
theorem hasCentralRadical_of_isIrreducible (L : LieSubalgebra K (Module.End K V))
    [LieModule.IsIrreducible K L V] :
    LieAlgebra.HasCentralRadical K L := by
  have : Nontrivial V := LieModule.nontrivial_of_isIrreducible K L V
  obtain ⟨χ, hχ⟩ :=
    LieModule.exists_nontrivial_weightSpace_of_isSolvable K (LieAlgebra.radical K L) V
  let W : LieSubmodule K L V := LieModule.weightSpaceOfIsLieTower K V χ
  have : Nontrivial W := hχ
  have hW : W = ⊤ := W.eq_top_of_isIrreducible K L V
  refine LieAlgebra.hasCentralRadical_of_radical_le K L fun x hx ↦ ?_
  have hx_end : (x : Module.End K V) = χ ⟨x, hx⟩ • (1 : Module.End K V) := by
    ext v
    have hv : v ∈ LieModule.weightSpace V χ := by
      change v ∈ W
      rw [hW]
      exact LieSubmodule.mem_top v
    simpa using (LieModule.mem_weightSpace χ v).mp hv ⟨x, hx⟩
  refine (LieModule.mem_maxTrivSubmodule K L L x).mpr fun y ↦ Subtype.ext ?_
  change ⁅(y : Module.End K V), (x : Module.End K V)⁆ = 0
  rw [hx_end, lie_smul, Module.End.one_eq_id, (y : Module.End K V).commute_id_right.lie_eq,
    smul_zero]

/-- Over an algebraically closed field `K` of characteristic zero, any Lie subalgebra
`L ≤ Module.End K V` acting irreducibly on a finite-dimensional vector space `V` is reductive and
has center of dimension at most `1` (including the degenerate case `L = ⊥` when `dim_K V = 1`). -/
theorem isReductive_and_finrank_center_le_one_of_isIrreducible
    (L : LieSubalgebra K (Module.End K V)) [LieModule.IsIrreducible K L V] :
    LieAlgebra.HasCentralRadical K L ∧ Module.finrank K (LieAlgebra.center K L) ≤ 1 :=
  ⟨L.hasCentralRadical_of_isIrreducible, L.finrank_center_le_one_of_isIrreducible⟩

end Reductive

end LieSubalgebra

/-! ### 3. Faithful irreducible representations and infinite-dimensional actions -/

namespace LieModule

section RangeAndFaithful

private lemma exists_mem_of_mem_map_surjective {R L L' : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [LieRing L'] [LieAlgebra R L'] {f : L →ₗ⁅R⁆ L'} (hf : Function.Surjective f)
    {I : LieIdeal R L} {y : L'} (hy : y ∈ I.map f) : ∃ x ∈ I, f x = y := by
  let J₀ : LieIdeal R L' :=
    { __ := I.toSubmodule.map f.toLinearMap
      lie_mem := fun {w a} h ↦ by
        rcases h with ⟨z, hz, hfz⟩
        obtain ⟨x, rfl⟩ := hf w
        exact ⟨⁅x, z⁆, I.lie_mem hz, by rw [← hfz]; exact f.map_lie x z⟩ }
  have hle : I.map f ≤ J₀ :=
    (LieIdeal.map_le f I J₀).mpr fun _ ⟨z, hz, hfz⟩ ↦ ⟨z, hz, hfz⟩
  exact hle hy

/-- If `V` is an irreducible `L`-module, then `V` is also irreducible over the image Lie subalgebra
`(LieModule.toEnd R L V).range ≤ Module.End R V`. -/
theorem isIrreducible_range_toEnd (R L V : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
    [LieModule.IsIrreducible R L V] :
    LieModule.IsIrreducible R (LieModule.toEnd R L V).range V := by
  have : Nontrivial V := LieModule.nontrivial_of_isIrreducible R L V
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  let N' : LieSubmodule R L V :=
    { __ := N.toSubmodule
      lie_mem := fun {x m} hm ↦ N.lie_mem (x := (LieModule.toEnd R L V).rangeRestrict x) hm }
  have hN' : N' = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top N').resolve_left fun hbot ↦
    hN <| (LieSubmodule.toSubmodule_eq_bot N).mp (congrArg LieSubmodule.toSubmodule hbot)
  exact (LieSubmodule.toSubmodule_eq_top N).mp (congrArg LieSubmodule.toSubmodule hN')

/-- Any Lie algebra admitting an injective representation on a finite-dimensional vector space is
itself finite-dimensional. -/
theorem finiteDimensional_of_injective_toEnd {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [LieRingModule L V] [LieModule K L V]
    (hf : Function.Injective (LieModule.toEnd K L V)) :
    FiniteDimensional K L :=
  FiniteDimensional.of_injective (LieModule.toEnd K L V).toLinearMap hf

/-- Over an algebraically closed field `K`, a Lie algebra `L` with an injective irreducible
representation on a finite-dimensional `K`-vector space `V` has center of dimension at most `1`. -/
theorem finrank_center_le_one_of_injective_toEnd {K L V : Type*} [Field K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule L V] [LieModule K L V] [LieModule.IsIrreducible K L V]
    (hf : Function.Injective (LieModule.toEnd K L V)) :
    Module.finrank K (LieAlgebra.center K L) ≤ 1 := by
  have hinj : Function.Injective (TauCeti.centralWeight K L V) := fun z₁ z₂ hz ↦ by
    rw [← sub_eq_zero] at hz ⊢
    rw [← map_sub, TauCeti.centralWeight_eq_zero_iff, LieModule.mem_ker] at hz
    apply Subtype.ext
    refine hf ?_
    ext v
    simpa using hz v
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (Module.finrank_self K).le

/-- Over an algebraically closed field `K` of characteristic zero, a Lie algebra `L` with an
injective irreducible representation on a finite-dimensional `K`-vector space `V` is reductive. -/
theorem hasCentralRadical_of_injective_toEnd {K L V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule L V] [LieModule K L V] [LieModule.IsIrreducible K L V]
    (hf : Function.Injective (LieModule.toEnd K L V)) :
    LieAlgebra.HasCentralRadical K L := by
  have : LieModule.IsIrreducible K (LieModule.toEnd K L V).range V :=
    isIrreducible_range_toEnd K L V
  have : LieAlgebra.HasCentralRadical K (LieModule.toEnd K L V).range :=
    (LieModule.toEnd K L V).range.hasCentralRadical_of_isIrreducible
  exact LieAlgebra.hasCentralRadical_of_equiv (LieEquiv.ofInjective (LieModule.toEnd K L V) hf).symm

/-- Over an algebraically closed field `K` of characteristic zero, a Lie algebra `L` with an
injective irreducible representation on a finite-dimensional `K`-vector space `V` is reductive and
has center of dimension at most `1`. -/
theorem isReductive_and_finrank_center_le_one_of_faithful_isIrreducible {K L V : Type*} [Field K]
    [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [LieRingModule L V] [LieModule K L V] [LieModule.IsIrreducible K L V]
    (hf : Function.Injective (LieModule.toEnd K L V)) :
    LieAlgebra.HasCentralRadical K L ∧ Module.finrank K (LieAlgebra.center K L) ≤ 1 :=
  ⟨hasCentralRadical_of_injective_toEnd hf, finrank_center_le_one_of_injective_toEnd hf⟩

end RangeAndFaithful

section InfiniteDimSolvableIdeal

/-- If the `k`-th derived ideal `derivedSeriesOfIdeal R L k I` of a Lie ideal `I` acts trivially on
`V` (lies in `LieModule.ker R L V`, which is definitionally `(LieModule.toEnd R L V).ker`), then the
image of `I` in `(LieModule.toEnd R L V).range` is solvable. -/
theorem isSolvable_map_toEnd_of_derivedSeriesOfIdeal_ker {R L V : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
    {I : LieIdeal R L} {k : ℕ}
    (hk : LieAlgebra.derivedSeriesOfIdeal R L k I ≤ LieModule.ker R L V) :
    LieAlgebra.IsSolvable (I.map (LieModule.toEnd R L V).rangeRestrict) := by
  refine LieAlgebra.IsSolvable.mk (R := R) (k := k) ?_
  rw [LieIdeal.derivedSeries_eq_bot_iff,
    ← LieIdeal.derivedSeriesOfIdeal_map_eq _ I (LieModule.toEnd R L V).surjective_rangeRestrict,
    LieIdeal.map_eq_bot_iff]
  intro x hx
  have hx' : LieModule.toEnd R L V x = 0 := LieHom.mem_ker.mp (hk hx)
  exact LieHom.mem_ker.mpr (Subtype.ext hx')

section AlgClosedCharZero

variable {K L V : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [LieRingModule L V] [LieModule K L V]
  [LieModule.IsIrreducible K L V]

/-- Over an algebraically closed field `K` of characteristic zero, if a (not necessarily
finite-dimensional) Lie algebra `L` acts irreducibly on a finite-dimensional `K`-vector space `V`,
then any Lie subalgebra `L' ≤ L` containing `⁅L, L⁆` also acts irreducibly on `V`. -/
theorem isIrreducible_of_derivedSeries_le {L' : LieSubalgebra K L}
    (hL' : (LieAlgebra.derivedSeries K L 1).toLieSubalgebra ≤ L') :
    LieModule.IsIrreducible K L' V := by
  have : Nontrivial V := LieModule.nontrivial_of_isIrreducible K L V
  let imL := (LieModule.toEnd K L V).range
  have : LieModule.IsIrreducible K imL V := isIrreducible_range_toEnd K L V
  have : LieAlgebra.HasCentralRadical K imL := imL.hasCentralRadical_of_isIrreducible
  have : LieModule.IsIrreducible K (LieAlgebra.derivedSeries K imL 1) V :=
    TauCeti.isIrreducible_restrict_derivedSeries K imL V
  have hmap : (LieAlgebra.derivedSeries K L 1).map (LieModule.toEnd K L V).rangeRestrict =
      LieAlgebra.derivedSeries K imL 1 :=
    LieIdeal.derivedSeries_map_eq 1 (LieModule.toEnd K L V).surjective_rangeRestrict
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  let N_im : LieSubmodule K (LieAlgebra.derivedSeries K imL 1) V :=
    { __ := N.toSubmodule
      lie_mem := fun {d m} hm ↦ by
        have hd : (d : imL) ∈
            (LieAlgebra.derivedSeries K L 1).map (LieModule.toEnd K L V).rangeRestrict := by
          rw [hmap]
          exact d.property
        obtain ⟨z, hz, hfz⟩ := exists_mem_of_mem_map_surjective
          (LieModule.toEnd K L V).surjective_rangeRestrict hd
        have hz' : z ∈ L' := hL' hz
        have hfz' : (d.val : Module.End K V) = LieModule.toEnd K L V z :=
          congrArg Subtype.val hfz.symm
        have hact : ⁅d, m⁆ = ⁅(⟨z, hz'⟩ : L'), m⁆ := by
          change (d.val : Module.End K V) m = LieModule.toEnd K L V z m
          rw [hfz']
        rw [hact]
        exact N.lie_mem hm }
  have hNim : N_im = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top N_im).resolve_left fun hbot ↦
    hN <| (LieSubmodule.toSubmodule_eq_bot N).mp (congrArg LieSubmodule.toSubmodule hbot)
  exact (LieSubmodule.toSubmodule_eq_top N).mp (congrArg LieSubmodule.toSubmodule hNim)

/-- Over an algebraically closed field `K` of characteristic zero, if a (not necessarily
finite-dimensional) Lie algebra `L` acts irreducibly on a finite-dimensional `K`-vector space `V`,
then its derived ideal `⁅L, L⁆` acts irreducibly on `V`. -/
theorem isIrreducible_derivedSeries :
    LieModule.IsIrreducible K (LieAlgebra.derivedSeries K L 1) V :=
  isIrreducible_of_derivedSeries_le le_rfl

/-- Over an algebraically closed field `K` of characteristic zero, if `L` (not assumed
finite-dimensional) acts irreducibly on a finite-dimensional `V` and `I` is a Lie ideal of `L`
whose image in `(LieModule.toEnd K L V).range` is solvable, then every element of `I` acts on `V`
by a scalar. -/
theorem exists_smul_of_mem_of_isSolvable_map_toEnd {I : LieIdeal K L}
    (hI : LieAlgebra.IsSolvable (I.map (LieModule.toEnd K L V).rangeRestrict))
    {x : L} (hx : x ∈ I) :
    ∃ c : K, ∀ v : V, ⁅x, v⁆ = c • v := by
  let imL := (LieModule.toEnd K L V).range
  have : LieModule.IsIrreducible K imL V := isIrreducible_range_toEnd K L V
  have : LieAlgebra.HasCentralRadical K imL := imL.hasCentralRadical_of_isIrreducible
  have hrad : I.map (LieModule.toEnd K L V).rangeRestrict ≤ LieAlgebra.center K imL := by
    rw [← LieAlgebra.radical_eq_center]
    exact le_sSup hI
  have hz : (LieModule.toEnd K L V).rangeRestrict x ∈ LieAlgebra.center K imL :=
    hrad (LieIdeal.mem_map hx)
  exact TauCeti.exists_forall_lie_eq_smul K imL V ⟨_, hz⟩

/-- Over an algebraically closed field `K` of characteristic zero, every element of a solvable Lie
ideal `I` of a (not necessarily finite-dimensional) Lie algebra `L` acting irreducibly on a
finite-dimensional `V` acts by a scalar. -/
theorem exists_smul_of_mem_of_isSolvable {I : LieIdeal K L} [LieAlgebra.IsSolvable I]
    {x : L} (hx : x ∈ I) :
    ∃ c : K, ∀ v : V, ⁅x, v⁆ = c • v :=
  exists_smul_of_mem_of_isSolvable_map_toEnd
    (LieIdeal.isSolvable_map _ I (LieModule.toEnd K L V).surjective_rangeRestrict) hx

/-- Over an algebraically closed field `K` of characteristic zero, if `derivedSeriesOfIdeal K L k I`
acts trivially on a finite-dimensional irreducible `L`-module `V`, then every element of `I` acts
on `V` by a scalar. -/
theorem exists_smul_of_mem_of_derivedSeriesOfIdeal_le_ker {I : LieIdeal K L} {k : ℕ}
    (hk : LieAlgebra.derivedSeriesOfIdeal K L k I ≤ LieModule.ker K L V)
    {x : L} (hx : x ∈ I) :
    ∃ c : K, ∀ v : V, ⁅x, v⁆ = c • v :=
  exists_smul_of_mem_of_isSolvable_map_toEnd
    (isSolvable_map_toEnd_of_derivedSeriesOfIdeal_ker hk) hx

/-- Over an algebraically closed field `K` of characteristic zero, if `L` (not assumed
finite-dimensional) acts irreducibly on a finite-dimensional `V`, and `I ≤ ⁅L, L⁆` is a Lie ideal
of `L` whose image in `(LieModule.toEnd K L V).range` is solvable, then `I` acts trivially on `V`.
-/
theorem lie_eq_zero_of_mem_le_derivedSeries_of_isSolvable_map_toEnd {I : LieIdeal K L}
    (hId : I ≤ LieAlgebra.derivedSeries K L 1)
    (hI : LieAlgebra.IsSolvable (I.map (LieModule.toEnd K L V).rangeRestrict))
    {x : L} (hx : x ∈ I) (v : V) :
    ⁅x, v⁆ = 0 := by
  let imL := (LieModule.toEnd K L V).range
  have : LieModule.IsIrreducible K imL V := isIrreducible_range_toEnd K L V
  have : LieAlgebra.HasCentralRadical K imL := imL.hasCentralRadical_of_isIrreducible
  have hrad : I.map (LieModule.toEnd K L V).rangeRestrict ≤ LieAlgebra.center K imL := by
    rw [← LieAlgebra.radical_eq_center]
    exact le_sSup hI
  have hcenter : (LieModule.toEnd K L V).rangeRestrict x ∈ LieAlgebra.center K imL :=
    hrad (LieIdeal.mem_map hx)
  have hderiv : (LieModule.toEnd K L V).rangeRestrict x ∈ LieAlgebra.derivedSeries K imL 1 :=
    LieIdeal.derivedSeries_map_le 1 (LieIdeal.mem_map (hId hx))
  have hbot : (LieModule.toEnd K L V).rangeRestrict x ∈ (⊥ : LieIdeal K imL) := by
    rw [← TauCeti.center_inf_derivedSeries_eq_bot K imL]
    exact ⟨hcenter, hderiv⟩
  rw [LieSubmodule.mem_bot] at hbot
  change ((LieModule.toEnd K L V).rangeRestrict x : Module.End K V) v = 0
  rw [hbot]
  rfl

/-- Over an algebraically closed field `K` of characteristic zero, if `I ≤ ⁅L, L⁆` is a Lie ideal
of `L` such that `derivedSeriesOfIdeal K L k I` acts trivially on a finite-dimensional irreducible
`L`-module `V`, then `I` itself acts trivially on `V`. -/
theorem lie_eq_zero_of_mem_le_derivedSeries_of_derivedSeriesOfIdeal_le_ker {I : LieIdeal K L}
    (hId : I ≤ LieAlgebra.derivedSeries K L 1) {k : ℕ}
    (hk : LieAlgebra.derivedSeriesOfIdeal K L k I ≤ LieModule.ker K L V)
    {x : L} (hx : x ∈ I) (v : V) :
    ⁅x, v⁆ = 0 :=
  lie_eq_zero_of_mem_le_derivedSeries_of_isSolvable_map_toEnd hId
    (isSolvable_map_toEnd_of_derivedSeriesOfIdeal_ker hk) hx v

end AlgClosedCharZero

end InfiniteDimSolvableIdeal

/-! ### 4. Irreducible modules over one-dimensional Lie algebras -/

section OneDimIrreducible

private lemma end_eq_smul_id_of_invariant_eq_bot_or_top {K M : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup M] [Module K M] [Nontrivial M] (T : Module.End K M)
    (hinv : ∀ W : Submodule K M, (∀ m ∈ W, T m ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ c : K, T = c • (1 : Module.End K M) := by
  let ψ : Polynomial K →ₐ[K] Module.End K M := Polynomial.aeval T
  have hcomm (p : Polynomial K) : T * ψ p = ψ p * T := by
    have hT : T = ψ Polynomial.X := (Polynomial.aeval_X T).symm
    conv_lhs => rw [hT]
    conv_rhs => rw [hT]
    rw [← map_mul, ← map_mul, mul_comm]
  have hker (p : Polynomial K) (hp : ψ p ≠ 0) : LinearMap.ker (ψ p) = ⊥ := by
    refine (hinv (LinearMap.ker (ψ p)) fun m hm ↦ ?_).resolve_right fun htop ↦ hp ?_
    · rw [LinearMap.mem_ker] at hm ⊢
      have h := LinearMap.congr_fun (hcomm p).symm m
      simpa [mul_apply_eq_comp, hm] using h
    · exact LinearMap.ker_eq_top.mp htop
  have hrange (p : Polynomial K) (hp : ψ p ≠ 0) : LinearMap.range (ψ p) = ⊤ := by
    refine (hinv (LinearMap.range (ψ p)) fun m hm ↦ ?_).resolve_left fun hbot ↦ hp ?_
    · rcases hm with ⟨u, rfl⟩
      refine ⟨T u, ?_⟩
      simpa [mul_apply_eq_comp] using LinearMap.congr_fun (hcomm p).symm u
    · exact LinearMap.range_eq_bot.mp hbot
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  let ev : Polynomial K →ₗ[K] M := ψ.toLinearMap.flip m₀
  have hev_top : LinearMap.range ev = ⊤ := by
    refine (hinv (LinearMap.range ev) fun m hm ↦ ?_).resolve_left fun hbot ↦ hm₀ ?_
    · rcases hm with ⟨p, rfl⟩
      refine ⟨Polynomial.X * p, ?_⟩
      change ψ (Polynomial.X * p) m₀ = T (ψ p m₀)
      rw [map_mul, Polynomial.aeval_X, mul_apply_eq_comp]
    · have h1 : ev 1 ∈ LinearMap.range ev := LinearMap.mem_range_self ev 1
      rw [hbot, Submodule.mem_bot] at h1
      simpa [ev, ψ] using h1
  let I : Ideal (Polynomial K) := RingHom.ker ψ.toRingHom
  have hI_max : I.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 ↦ hm₀ ?_, fun J p hIJ hpI hpJ ↦ ?_⟩
    · have h0 : ψ 1 = 0 := RingHom.mem_ker.mp h1
      have h1' : (ψ 1) m₀ = 0 := by rw [h0]; rfl
      rw [map_one, one_apply_eq_self] at h1'
      exact h1'
    · have hp0 : ψ p ≠ 0 := fun h0 ↦ hpI (RingHom.mem_ker.mpr h0)
      obtain ⟨m₁, hm₁⟩ : ∃ m₁ : M, ψ p m₁ = m₀ := by
        rw [← LinearMap.mem_range, hrange p hp0]
        exact Submodule.mem_top
      obtain ⟨q, hq⟩ : ∃ q : Polynomial K, ψ q m₀ = m₁ := by
        have hm₁' : m₁ ∈ LinearMap.range ev := hev_top ▸ Submodule.mem_top
        exact hm₁'
      have hr0 : ψ (p * q - 1) = 0 := by
        by_contra hne
        have hm₀_ker : m₀ ∈ LinearMap.ker (ψ (p * q - 1)) := by
          rw [LinearMap.mem_ker, map_sub, map_mul, map_one, LinearMap.sub_apply,
            mul_apply_eq_comp, hq, hm₁, one_apply_eq_self, sub_self]
        rw [hker _ hne, Submodule.mem_bot] at hm₀_ker
        exact hm₀ hm₀_ker
      have hrJ : p * q - 1 ∈ J := hIJ (RingHom.mem_ker.mpr hr0)
      simpa only [sub_sub_cancel] using J.sub_mem (J.mul_mem_right q hpJ) hrJ
  obtain ⟨g, hg_span⟩ := Submodule.IsPrincipal.principal I
  have hmax_span : (Ideal.span {g}).IsMaximal := by
    rwa [Ideal.submodule_span_eq] at hg_span ▸ hI_max
  have hg_irr : Irreducible g :=
    (Ideal.irreducible_iff_isMaximal_span_singleton_of_not_isField
      (Polynomial.not_isField K)).mpr hmax_span
  have hdeg : g.degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible K hg_irr
  have hg_mem : g ∈ I := hg_span ▸ Submodule.subset_span (Set.mem_singleton g)
  have hg0 : ψ g = 0 := RingHom.mem_ker.mp hg_mem
  rw [Polynomial.eq_X_add_C_of_degree_eq_one hdeg, map_add, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hg0
  have hlead : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_irr.ne_zero
  refine ⟨-(g.leadingCoeff⁻¹ * g.coeff 0), ?_⟩
  have hsub : g.leadingCoeff • T = -(g.coeff 0 • (1 : Module.End K M)) :=
    eq_neg_of_add_eq_zero_left hg0
  calc
    T = g.leadingCoeff⁻¹ • (g.leadingCoeff • T) := by rw [inv_smul_smul₀ hlead]
    _ = -(g.leadingCoeff⁻¹ * g.coeff 0) • (1 : Module.End K M) := by
      rw [hsub, smul_neg, smul_smul, neg_smul]

/-- Over an algebraically closed field `K`, every element of a one-dimensional Lie algebra `L` acts
by a scalar on any irreducible `L`-module `M`, without assuming `FiniteDimensional K M`. -/
theorem exists_forall_lie_eq_smul_of_finrank_one {K L : Type*} (M : Type*) [Field K]
    [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [LieModule.IsIrreducible K L M]
    (hL : Module.finrank K L = 1) (x : L) :
    ∃ c : K, ∀ m : M, ⁅x, m⁆ = c • m := by
  have : Nontrivial M := LieModule.nontrivial_of_isIrreducible K L M
  obtain ⟨x₀, _, hspan⟩ := finrank_eq_one_iff'.mp hL
  obtain ⟨c₀, hc₀⟩ := end_eq_smul_id_of_invariant_eq_bot_or_top (LieModule.toEnd K L M x₀)
    fun W hW ↦ by
      let W' : LieSubmodule K L M :=
        { __ := W
          lie_mem := fun {y m} hm ↦ by
            obtain ⟨t, rfl⟩ := hspan y
            rw [smul_lie]
            exact W.smul_mem t (hW m hm) }
      rcases IsSimpleOrder.eq_bot_or_eq_top W' with hbot | htop
      · exact Or.inl (congrArg LieSubmodule.toSubmodule hbot)
      · exact Or.inr (congrArg LieSubmodule.toSubmodule htop)
  obtain ⟨t, rfl⟩ := hspan x
  refine ⟨t * c₀, fun m ↦ ?_⟩
  have hm := LinearMap.congr_fun hc₀ m
  rw [smul_lie, mul_smul]
  exact congrArg (t • ·) hm

/-- Over an algebraically closed field `K`, every irreducible module `M` over a one-dimensional Lie
algebra `L` (with no a priori finite-dimensionality assumption on `M` or `L`) is automatically
finite-dimensional and satisfies `Module.finrank K M = 1`. -/
theorem finrank_eq_one_of_isIrreducible_of_finrank_one {K L : Type*} (M : Type*) [Field K]
    [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [LieModule.IsIrreducible K L M]
    (hL : Module.finrank K L = 1) :
    FiniteDimensional K M ∧ Module.finrank K M = 1 := by
  have : Nontrivial M := LieModule.nontrivial_of_isIrreducible K L M
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  let N : LieSubmodule K L M :=
    { __ := K ∙ m₀
      lie_mem := fun {x m} hm ↦ by
        obtain ⟨c, hc⟩ := exists_forall_lie_eq_smul_of_finrank_one M hL x
        rw [hc m]
        exact (K ∙ m₀).smul_mem c hm }
  have hN : N = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top N).resolve_left fun hbot ↦ hm₀ <| by
    have hm₀_mem : m₀ ∈ (K ∙ m₀) := Submodule.mem_span_singleton_self m₀
    have hbot' : (K ∙ m₀) = ⊥ := congrArg LieSubmodule.toSubmodule hbot
    rwa [hbot', Submodule.mem_bot] at hm₀_mem
  have htop : (K ∙ m₀) = (⊤ : Submodule K M) := congrArg LieSubmodule.toSubmodule hN
  have hfin : FiniteDimensional K M :=
    Module.Finite.of_fg_top (htop ▸ Submodule.fg_span_singleton m₀)
  refine ⟨hfin, ?_⟩
  rw [← finrank_top, ← htop, finrank_span_singleton hm₀]

/-- Over an algebraically closed field `K` viewed as a one-dimensional abelian Lie algebra via
`LieRing.ofAssociativeRing`, `(1 : K)` acts by a scalar on every irreducible `K`-Lie module `M`
(without assuming `FiniteDimensional K M`). -/
theorem exists_forall_lie_eq_smul_base (K M : Type*) [Field K] [IsAlgClosed K]
    [AddCommGroup M] [Module K M] [LieRingModule K M] [LieModule K K M]
    [LieModule.IsIrreducible K K M] :
    ∃ c : K, ∀ m : M, ⁅(1 : K), m⁆ = c • m :=
  exists_forall_lie_eq_smul_of_finrank_one M (Module.finrank_self K) (1 : K)

/-- Over an algebraically closed field `K` viewed as a one-dimensional abelian Lie algebra via
`LieRing.ofAssociativeRing`, every irreducible `K`-Lie module `M` (without assuming
`FiniteDimensional K M`) is automatically finite-dimensional with `Module.finrank K M = 1`. -/
theorem finrank_eq_one_of_isIrreducible_base (K M : Type*) [Field K] [IsAlgClosed K]
    [AddCommGroup M] [Module K M] [LieRingModule K M] [LieModule K K M]
    [LieModule.IsIrreducible K K M] :
    FiniteDimensional K M ∧ Module.finrank K M = 1 :=
  finrank_eq_one_of_isIrreducible_of_finrank_one M (Module.finrank_self K)

end OneDimIrreducible

end LieModule
