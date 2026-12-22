module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.LinearAlgebra.SymmetricPower.Pairing
public import PaperLib.LinearAlgebra.SymmetricPower.Polarization
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot

import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import TauCeti.Analysis.InnerProductSpace.FunctionalCalculusComparison
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Hilbert Space Structure, Operator Modulus Commutation, and Schatten Quasinorms on `Sym[𝕜] ι E`

This module equips finite-arity symmetric tensor powers `Sym[𝕜] ι E` over any `RCLike` scalar field
`𝕜` and finite index type `ι` (including `Sym[𝕜]^k E = Sym[𝕜] (Fin k) E`) with their canonical
Hilbert-space inner product satisfying `⟪u^{⊙ι}, v^{⊙ι}⟫ = ⟪u, v⟫^{|ι|}`, constructs universe-
polymorphic monomial bases `SymmetricPower.basisOf` and orthonormal bases
`SymmetricPower.orthonormalBasisOf` and `SymmetricPower.orthonormalBasis`, proves commutation of
`SymmetricPower.map` with Hilbert adjoints, positivity, operator moduli `|\vee^k A| = \vee^k |A|`,
and real continuous functional calculus powers `\vee^k(B^α) = (\vee^k B)^α`, and develops the
finite-dimensional operator Schatten `p`-quasinorm `ContinuousLinearMap.schattenNorm` together with
its exact bridge `ContinuousLinearMap.schattenNorm_eq_tauCeti_schatten` to
`TauCeti.UnitarilyInvariantSeminorm.schatten`.

## Main declarations

* `Sym.ofFintype`, `SymmetricPower.tprodOfSymFintype`, `SymmetricPower.basisOf`,
  `SymmetricPower.basisOf_apply`, `SymmetricPower.basisOf_repr_tprod_apply`,
  `SymmetricPower.map_basisOf_of_apply`: universe-polymorphic monomial basis of `Sym[R] ι M`
  indexed by `Sym κ (Fintype.card ι)`.
* `SymmetricPower.symStdBasis`, `SymmetricPower.symWeight`, `SymmetricPower.symWeight_pos`,
  `SymmetricPower.symInner`, `SymmetricPower.instNormedAddCommGroup`,
  `SymmetricPower.instInnerProductSpace`, `SymmetricPower.instCompleteSpace`,
  `SymmetricPower.card_filter_ofFn_eq_mul_multiplicityFactorial`,
  `SymmetricPower.card_filter_ofFintype_eq_mul_multiplicityFactorial`,
  `SymmetricPower.inner_purePower_eq_inner_pow`: scoped canonical Hilbert-space structure on
  `Sym[𝕜] ι E` and pure-power inner-product identity `⟪u^{⊙ι}, v^{⊙ι}⟫ = ⟪u, v⟫^{|ι|}`.
* `SymmetricPower.orthonormalBasisOf`, `SymmetricPower.orthonormalBasisOf_apply`,
  `SymmetricPower.orthonormalBasis`, `SymmetricPower.orthonormalBasis_apply`: induced orthonormal
  bases on `Sym[𝕜] ι E`.
* `SymmetricPower.map_adjoint`, `SymmetricPower.isPositive_map`,
  `SymmetricPower.operatorAbs_map_eq_map_abs`, `SymmetricPower.abs_map_eq_map_abs`,
  `SymmetricPower.coe_abs_map_eq_map_abs`, `SymmetricPower.map_rpow_eq_rpow_map`,
  `SymmetricPower.coe_rpow_map_eq_map_rpow`: commutation of `SymmetricPower.map` with Hilbert
  adjoints, operator positivity, operator moduli, and real powers of positive semidefinite
  matrices.
* `ContinuousLinearMap.schattenNorm`, `ContinuousLinearMap.schattenNorm_def`,
  `ContinuousLinearMap.schattenNorm_nonneg`, `ContinuousLinearMap.schattenNorm_rpow_eq`,
  `ContinuousLinearMap.re_trace_rpow_le`, `ContinuousLinearMap.schattenNorm_le_schattenNorm_one`,
  `ContinuousLinearMap.schattenNorm_eq_tauCeti_schatten`,
  `ContinuousLinearMap.schattenNorm_add_le`: Schatten `p`-quasinorm on finite-dimensional
  `RCLike` Hilbert spaces, trace-power convexity, comparison with
  `TauCeti.UnitarilyInvariantSeminorm.schatten`, and the triangle inequality for `1 ≤ p`.

## References

* H. A. Issa, B. Mourad, H. Abbas, *New applications to combinatorics and invariant matrix norms
  of an integral representation of natural powers of the numerical values*, arXiv:2106.03810
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped TensorProduct InnerProductSpace Matrix ComplexOrder MatrixOrder ENNReal

universe u v w

/-! ### 1. Unordered Tuples from Arbitrary Finite Index Types -/

namespace Sym

/-- Views an indexed family `f : ι → κ` on a finite type `ι` as an unordered tuple in
`Sym κ (Fintype.card ι)` by mapping `Finset.univ.val` along `f`. -/
def ofFintype {ι : Type*} [Fintype ι] {κ : Type*} (f : ι → κ) : Sym κ (Fintype.card ι) :=
  ⟨Finset.univ.val.map f, by simp⟩

/-- Underlying multiset of `Sym.ofFintype f`. -/
@[simp]
theorem coe_ofFintype {ι : Type*} [Fintype ι] {κ : Type*} (f : ι → κ) :
    (ofFintype f : Multiset κ) = Finset.univ.val.map f := by rfl

/-- Any bijection `e : Fin n ≃ ι` identifies `Sym.ofFintype f` with `Sym.ofFn (f ∘ e)` up to the
cardinality equality `Fintype.card ι = n`. -/
theorem coe_ofFintype_eq_coe_ofFn {ι : Type*} [Fintype ι] {κ : Type*} {n : ℕ}
    (e : Fin n ≃ ι) (f : ι → κ) :
    (ofFintype f : Multiset κ) = (ofFn (f ∘ e) : Multiset κ) := by
  have huniv : (Finset.univ : Finset ι) = Finset.univ.map e.toEmbedding := by ext x; simp
  have hfin : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := rfl
  rw [coe_ofFintype, huniv, Finset.map_val, hfin, Multiset.map_coe, Multiset.map_coe,
    coe_ofFn, List.map_map, ← List.ofFn_eq_map]; rfl

/-- Specialization of `Sym.coe_ofFintype_eq_coe_ofFn` to `e : Fin (Fintype.card ι) ≃ ι`. -/
theorem ofFintype_eq_ofFn_comp {ι : Type*} [Fintype ι] {κ : Type*}
    (e : Fin (Fintype.card ι) ≃ ι) (f : ι → κ) :
    ofFintype f = ofFn (f ∘ e) :=
  Sym.coe_injective (coe_ofFintype_eq_coe_ofFn e f)

/-- Every unordered tuple in `Sym κ (Fintype.card ι)` arises as `Sym.ofFintype f` for some
`f : ι → κ`. -/
theorem ofFintype_surjective {ι : Type*} [Fintype ι] {κ : Type*} :
    Function.Surjective (ofFintype : (ι → κ) → Sym κ (Fintype.card ι)) := fun s ↦ by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨p, rfl⟩ := ofFn_surjective s
  refine ⟨p ∘ e.symm, ?_⟩
  rw [ofFintype_eq_ofFn_comp e]; congr 1; ext i; simp

/-- Precomposing `f : ι → κ` with a permutation `σ : Equiv.Perm ι` leaves `Sym.ofFintype`
unchanged. -/
theorem ofFintype_comp_perm {ι : Type*} [Fintype ι] {κ : Type*}
    (σ : Equiv.Perm ι) (f : ι → κ) :
    ofFintype (f ∘ σ) = ofFintype f := by
  apply Sym.coe_injective
  have huniv : (Finset.univ : Finset ι).map σ.toEmbedding = Finset.univ := by ext x; simp
  calc ((ofFintype (f ∘ σ) : Sym κ (Fintype.card ι)) : Multiset κ)
      = ((Finset.univ.map σ.toEmbedding).val).map f := by
          rw [coe_ofFintype, Finset.map_val, Multiset.map_map]; rfl
    _ = (ofFintype f : Multiset κ) := by rw [huniv, coe_ofFintype]

/-- Two indexed families `f, g : ι → κ` yield the same unordered tuple in `Sym κ (Fintype.card ι)`
if and only if they differ by a permutation of `ι`. -/
theorem ofFintype_eq_ofFintype_iff {ι : Type*} [Fintype ι] {κ : Type*} {f g : ι → κ} :
    ofFintype f = ofFintype g ↔ ∃ σ : Equiv.Perm ι, f ∘ σ = g := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ (ofFintype_comp_perm σ f).symm⟩
  let e := (Fintype.equivFin ι).symm
  rw [ofFintype_eq_ofFn_comp e f, ofFintype_eq_ofFn_comp e g, ofFn_eq_ofFn_iff] at h
  obtain ⟨τ, hτ⟩ := h
  exact ⟨e.symm.trans (τ.trans e), funext fun i ↦ by simpa using congrFun hτ (e.symm i)⟩

/-- Postcomposing `f : ι → κ` with `g : κ → κ'` commutes with `Sym.map`. -/
@[simp]
theorem map_ofFintype {ι : Type*} [Fintype ι] {κ κ' : Type*} (g : κ → κ') (f : ι → κ) :
    (ofFintype f).map g = ofFintype (g ∘ f) :=
  Sym.coe_injective (by simp [Sym.coe_map])

end Sym

/-! ### 2. Universe-Polymorphic Monomial Basis of `Sym[R] ι M` -/

namespace SymmetricPower

section BasisOf

private def orderOfSymFintype (ι : Type u) [Fintype ι] {κ : Type w}
    (s : Sym κ (Fintype.card ι)) : ι → κ :=
  Function.surjInv Sym.ofFintype_surjective s

private lemma ofFintype_orderOfSymFintype (ι : Type u) [Fintype ι] {κ : Type w}
    (s : Sym κ (Fintype.card ι)) :
    Sym.ofFintype (orderOfSymFintype ι s) = s :=
  Function.surjInv_eq Sym.ofFintype_surjective s

/-- Pure symmetric tensor in `Sym[R] ι M` whose factors are the members of `v : κ → M` listed with
multiplicity by `s : Sym κ (Fintype.card ι)`. -/
def tprodOfSymFintype (R ι : Type u) [CommSemiring R] [Fintype ι]
    {M : Type v} [AddCommMonoid M] [Module R M] {κ : Type w}
    (v : κ → M) (s : Sym κ (Fintype.card ι)) : Sym[R] ι M :=
  ⨂ₛ[R] i, v (orderOfSymFintype ι s i)

/-- Evaluating `SymmetricPower.tprodOfSymFintype` at `Sym.ofFintype f` recovers the pure symmetric
tensor `⨂ₛ[R] i, v (f i)`. -/
@[simp]
theorem tprodOfSymFintype_ofFintype {R ι : Type u} [CommSemiring R] [Fintype ι]
    {M : Type v} [AddCommMonoid M] [Module R M] {κ : Type w}
    (v : κ → M) (f : ι → κ) :
    tprodOfSymFintype R ι v (Sym.ofFintype f) = ⨂ₛ[R] i, v (f i) := by
  obtain ⟨σ, hσ⟩ := Sym.ofFintype_eq_ofFintype_iff.mp
    (ofFintype_orderOfSymFintype ι (Sym.ofFintype f))
  conv_rhs => rw [← hσ]
  exact (tprod_equiv (R := R) σ fun i ↦ v (orderOfSymFintype ι (Sym.ofFintype f) i)).symm

private def toFinsuppAuxFintype {R ι : Type u} [CommSemiring R] [Fintype ι]
    {M : Type v} [AddCommMonoid M] [Module R M] {κ : Type w}
    (b : Module.Basis κ R M) : (⨂[R] (_ : ι), M) →ₗ[R] (Sym κ (Fintype.card ι) →₀ R) :=
  (Basis.piTensorProduct fun _ : ι ↦ b).constr R
    fun f ↦ Finsupp.single (Sym.ofFintype f) 1

private lemma toFinsuppAuxFintype_tprod_basis {R ι : Type u} [CommSemiring R] [Fintype ι]
    {M : Type v} [AddCommMonoid M] [Module R M] {κ : Type w}
    (b : Module.Basis κ R M) (f : ι → κ) :
    toFinsuppAuxFintype (ι := ι) b (⨂ₜ[R] i, b (f i)) = Finsupp.single (Sym.ofFintype f) 1 := by
  rw [toFinsuppAuxFintype, ← Basis.piTensorProduct_apply, Module.Basis.constr_basis]

private lemma toFinsuppAuxFintype_reindex {R ι : Type u} [CommSemiring R] [Fintype ι]
    {M : Type v} [AddCommMonoid M] [Module R M] {κ : Type w}
    (b : Module.Basis κ R M) (e : Equiv.Perm ι) :
    toFinsuppAuxFintype (ι := ι) b ∘ₗ
        (PiTensorProduct.reindex R (fun _ : ι ↦ M) e).toLinearMap =
      toFinsuppAuxFintype (ι := ι) b := by
  refine (Basis.piTensorProduct fun _ : ι ↦ b).ext fun f ↦ ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Basis.piTensorProduct_apply,
    PiTensorProduct.reindex_tprod, toFinsuppAuxFintype_tprod_basis b fun i ↦ f (e.symm i),
    toFinsuppAuxFintype_tprod_basis b f]
  exact congrArg (Finsupp.single · (1 : R)) (Sym.ofFintype_comp_perm e.symm f)

private def toFinsuppMultilinearFintype {R ι : Type u} [CommSemiring R] [Fintype ι]
    {M : Type v} [AddCommMonoid M] [Module R M] {κ : Type w} (b : Module.Basis κ R M) :
    MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) (Sym κ (Fintype.card ι) →₀ R) :=
  (toFinsuppAuxFintype (ι := ι) b).compMultilinearMap (PiTensorProduct.tprod R)

private lemma toFinsuppMultilinearFintype_domDomCongr {R ι : Type u} [CommSemiring R] [Fintype ι]
    {M : Type v} [AddCommMonoid M] [Module R M] {κ : Type w}
    (b : Module.Basis κ R M) (e : Equiv.Perm ι) :
    (toFinsuppMultilinearFintype (ι := ι) b).domDomCongr e =
      toFinsuppMultilinearFintype (ι := ι) b := by
  refine MultilinearMap.ext fun m ↦ ?_
  have h := congrFun (congrArg DFunLike.coe (toFinsuppAuxFintype_reindex (ι := ι) b e.symm))
    (⨂ₜ[R] i, m i)
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod] at h
  simpa [toFinsuppMultilinearFintype] using h

private def toFinsuppFintype {R ι : Type u} [CommSemiring R] [Fintype ι]
    {M : Type v} [AddCommMonoid M] [Module R M] {κ : Type w}
    (b : Module.Basis κ R M) : Sym[R] ι M →ₗ[R] (Sym κ (Fintype.card ι) →₀ R) :=
  lift (toFinsuppMultilinearFintype (ι := ι) b) (toFinsuppMultilinearFintype_domDomCongr b)

private lemma toFinsuppFintype_tprod_basis {R ι : Type u} [CommSemiring R] [Fintype ι]
    {M : Type v} [AddCommMonoid M] [Module R M] {κ : Type w}
    (b : Module.Basis κ R M) (f : ι → κ) :
    toFinsuppFintype (ι := ι) b (⨂ₛ[R] i, b (f i)) = Finsupp.single (Sym.ofFintype f) 1 := by
  rw [toFinsuppFintype, lift_tprod, toFinsuppMultilinearFintype,
    LinearMap.compMultilinearMap_apply, toFinsuppAuxFintype_tprod_basis]

private def linearEquivFinsuppFintype {R ι : Type u} [CommSemiring R] [Fintype ι]
    {M : Type v} [AddCommMonoid M] [Module R M] {κ : Type w}
    (b : Module.Basis κ R M) : Sym[R] ι M ≃ₗ[R] (Sym κ (Fintype.card ι) →₀ R) :=
  LinearEquiv.ofLinearMap (toFinsuppFintype (ι := ι) b)
    (Finsupp.linearCombination R (tprodOfSymFintype R ι b))
    (by
      refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
      rw [Finsupp.linearCombination_single, one_smul, ← ofFintype_orderOfSymFintype ι s,
        tprodOfSymFintype_ofFintype, toFinsuppFintype_tprod_basis,
        ofFintype_orderOfSymFintype])
    (by
      apply (LinearMap.cancel_right (LinearMap.range_eq_top.1 (range_mk R ι M))).1
      refine (Basis.piTensorProduct fun _ : ι ↦ b).ext fun f ↦ ?_
      have hmk : mk R ι M (⨂ₜ[R] i, b (f i)) = ⨂ₛ[R] i, b (f i) := by
        rw [tprod, LinearMap.compMultilinearMap_apply]
      simp [hmk, toFinsuppFintype_tprod_basis, tprodOfSymFintype_ofFintype])

private lemma linearEquivFinsuppFintype_symm_single {R ι : Type u} [CommSemiring R] [Fintype ι]
    {M : Type v} [AddCommMonoid M] [Module R M] {κ : Type w}
    (b : Module.Basis κ R M) (s : Sym κ (Fintype.card ι)) :
    (linearEquivFinsuppFintype (ι := ι) b).symm (Finsupp.single s 1) =
      tprodOfSymFintype R ι b s := by
  rw [linearEquivFinsuppFintype, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    Finsupp.linearCombination_single, one_smul]

/-- Universe-polymorphic monomial basis of `Sym[R] ι M` induced by `b : Module.Basis κ R M` and
indexed by `Sym κ (Fintype.card ι)`. -/
def basisOf {R : Type u} [CommSemiring R] {M : Type v} [AddCommMonoid M] [Module R M]
    {κ : Type w} (b : Module.Basis κ R M) (ι : Type u) [Fintype ι] :
    Module.Basis (Sym κ (Fintype.card ι)) R (Sym[R] ι M) :=
  Module.Basis.ofRepr (linearEquivFinsuppFintype (ι := ι) b)

/-- Evaluation of `SymmetricPower.basisOf` at an unordered tuple `s : Sym κ (Fintype.card ι)`. -/
@[simp]
theorem basisOf_apply {R : Type u} [CommSemiring R] {M : Type v} [AddCommMonoid M] [Module R M]
    {κ : Type w} (b : Module.Basis κ R M) (ι : Type u) [Fintype ι]
    (s : Sym κ (Fintype.card ι)) :
    basisOf b ι s = tprodOfSymFintype R ι b s :=
  linearEquivFinsuppFintype_symm_single b s

private lemma basisOf_repr_tprod_smul_basis {R : Type u} [CommSemiring R] {M : Type v}
    [AddCommMonoid M] [Module R M] {κ : Type w} [DecidableEq κ]
    (b : Module.Basis κ R M) (ι : Type u) [Fintype ι]
    (c : ι → R) (p : ι → κ) (s : Sym κ (Fintype.card ι)) :
    (basisOf b ι).repr (⨂ₛ[R] i, c i • b (p i)) s =
      if Sym.ofFintype p = s then ∏ i, c i else 0 := by
  have hbasis : (tprod R fun i ↦ b (p i)) = basisOf b ι (Sym.ofFintype p) := by
    rw [basisOf_apply, tprodOfSymFintype_ofFintype]
  rw [(tprod R).map_smul_univ c fun i ↦ b (p i), hbasis, map_smul, Module.Basis.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
  simp only [RingHom.id_apply, eq_comm (a := s)]

/-- Coordinate formula for a pure symmetric tensor `⨂ₛ[R] i, v i` in
`SymmetricPower.basisOf b ι`. -/
theorem basisOf_repr_tprod_apply {R : Type u} [CommSemiring R] {M : Type v}
    [AddCommMonoid M] [Module R M] {κ : Type w}
    (b : Module.Basis κ R M) (ι : Type u) [Fintype ι]
    (v : ι → M) (s : Sym κ (Fintype.card ι)) :
    (basisOf b ι).repr (⨂ₛ[R] i, v i) s =
      ∑ᶠ p ∈ {p : ι → κ | Sym.ofFintype p = s}, ∏ i, b.repr (v i) (p i) := by
  classical
  have hv : (⨂ₛ[R] i, v i) =
      ⨂ₛ[R] i, ∑ j ∈ (b.repr (v i)).support, b.repr (v i) j • b j := by
    congr 1
    funext i
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using
      (b.linearCombination_repr (v i)).symm
  rw [hv, (tprod R).map_sum_finset (fun (i : ι) (j : κ) ↦ b.repr (v i) j • b j)
      fun i ↦ (b.repr (v i)).support, map_sum, sum_apply]
  simp_rw [basisOf_repr_tprod_smul_basis]
  rw [finsum_mem_def]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  symm
  apply finsum_eq_sum_of_support_subset
  intro p hp
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff] at hp
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finsupp.mem_support_iff]
  intro i
  by_contra hi
  exact hp fun _ ↦ Finset.prod_eq_zero (Finset.mem_univ i) hi

/-- An endomorphism diagonal in `b` acts diagonally on `SymmetricPower.basisOf b ι`, with
eigenvalue at `s` given by the multiset product of eigenvalues listed by `s`. -/
theorem map_basisOf_of_apply {R : Type u} [CommSemiring R] {M : Type v}
    [AddCommMonoid M] [Module R M] {κ : Type w}
    (b : Module.Basis κ R M) (ι : Type u) [Fintype ι]
    (f : M →ₗ[R] M) (a : κ → R) (hf : ∀ i, f (b i) = a i • b i)
    (s : Sym κ (Fintype.card ι)) :
    map (ι := ι) f (basisOf b ι s) = ((s : Multiset κ).map a).prod • basisOf b ι s := by
  obtain ⟨p, rfl⟩ := Sym.ofFintype_surjective s
  have hprod : (∏ i : ι, a (p i)) = ((Sym.ofFintype p : Multiset κ).map a).prod := by
    rw [Sym.coe_ofFintype, Multiset.map_map]
    rfl
  rw [basisOf_apply, tprodOfSymFintype_ofFintype, map_tprod]
  simp_rw [hf]
  rw [(tprod R).map_smul_univ]
  simp_rw [RingHom.id_apply]
  rw [hprod]

end BasisOf

/-! ### 3. Scoped Hilbert Space Structure on `Sym[𝕜] ι E` -/

/-- The algebraic basis on `Sym[𝕜] ι E` induced by `stdOrthonormalBasis 𝕜 E`. -/
def symStdBasis (𝕜 ι : Type u) [RCLike 𝕜] [Fintype ι] (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    Module.Basis (Sym (Fin (Module.finrank 𝕜 E)) (Fintype.card ι)) 𝕜 (Sym[𝕜] ι E) :=
  basisOf (stdOrthonormalBasis 𝕜 E).toBasis ι

/-- Normalization weight `s.multiplicityFactorial / k!` for the symmetric-power inner product. -/
def symWeight {α : Type*} {k : ℕ} (s : Sym α k) : ℝ :=
  (s.multiplicityFactorial : ℝ) / (Nat.factorial k : ℝ)

/-- Strict positivity of the combinatorial normalization weight `SymmetricPower.symWeight`. -/
theorem symWeight_pos {α : Type*} {k : ℕ} (s : Sym α k) : 0 < symWeight s :=
  div_pos (Nat.cast_pos.mpr s.multiplicityFactorial_pos) (Nat.cast_pos.mpr (Nat.factorial_pos k))

/-- Canonical weighted coordinate inner product on `Sym[𝕜] ι E`. -/
def symInner (𝕜 ι : Type u) [RCLike 𝕜] [Fintype ι] (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (x y : Sym[𝕜] ι E) : 𝕜 :=
  let B := symStdBasis 𝕜 ι E
  ∑ s : Sym (Fin (Module.finrank 𝕜 E)) (Fintype.card ι),
    (symWeight s : 𝕜) * starRingEnd 𝕜 (B.repr x s) * B.repr y s

private lemma symInner_conj_symm (𝕜 ι : Type u) [RCLike 𝕜] [Fintype ι] (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (x y : Sym[𝕜] ι E) :
    starRingEnd 𝕜 (symInner 𝕜 ι E y x) = symInner 𝕜 ι E x y := by
  simp only [symInner, map_sum, map_mul, RCLike.conj_ofReal, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

private lemma symInner_self_nonneg (𝕜 ι : Type u) [RCLike 𝕜] [Fintype ι] (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (x : Sym[𝕜] ι E) :
    0 ≤ RCLike.re (symInner 𝕜 ι E x x) := by
  simp only [symInner, map_sum]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  rw [mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  exact mul_nonneg (symWeight_pos s).le (sq_nonneg _)

private lemma symInner_add_left (𝕜 ι : Type u) [RCLike 𝕜] [Fintype ι] (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (x y z : Sym[𝕜] ι E) :
    symInner 𝕜 ι E (x + y) z = symInner 𝕜 ι E x z + symInner 𝕜 ι E y z := by
  simp only [symInner, map_add, FunLike.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

private lemma symInner_smul_left (𝕜 ι : Type u) [RCLike 𝕜] [Fintype ι] (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (x y : Sym[𝕜] ι E) (r : 𝕜) :
    symInner 𝕜 ι E (r • x) y = starRingEnd 𝕜 r * symInner 𝕜 ι E x y := by
  simp only [symInner, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

private lemma symInner_definite (𝕜 ι : Type u) [RCLike 𝕜] [Fintype ι] (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (x : Sym[𝕜] ι E) (hx : symInner 𝕜 ι E x x = 0) : x = 0 := by
  have hre : RCLike.re (symInner 𝕜 ι E x x) = 0 := by rw [hx, map_zero]
  simp only [symInner, map_sum] at hre
  have hterm : ∀ s : Sym (Fin (Module.finrank 𝕜 E)) (Fintype.card ι),
      RCLike.re ((symWeight s : 𝕜) * starRingEnd 𝕜 ((symStdBasis 𝕜 ι E).repr x s) *
        (symStdBasis 𝕜 ι E).repr x s) = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ ?_] at hre
    · exact fun s ↦ hre s (Finset.mem_univ s)
    · rw [mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
      exact mul_nonneg (symWeight_pos s).le (sq_nonneg _)
  refine (symStdBasis 𝕜 ι E).ext_elem fun s ↦ ?_
  have hs := hterm s
  rw [mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re] at hs
  rcases mul_eq_zero.mp hs with hw | hns
  · exact absurd hw (symWeight_pos s).ne'
  · simpa using hns

/-- Scoped canonical normed additive commutative group structure on `Sym[𝕜] ι E`, preserving the
existing `AddCommGroup` structure without diamonds. -/
scoped instance instNormedAddCommGroup {𝕜 ι : Type u} [RCLike 𝕜] [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    NormedAddCommGroup (Sym[𝕜] ι E) :=
  let c : InnerProductSpace.Core 𝕜 (Sym[𝕜] ι E) :=
    { inner := symInner 𝕜 ι E, conj_inner_symm := by exact symInner_conj_symm 𝕜 ι E
      re_inner_nonneg := by exact symInner_self_nonneg 𝕜 ι E
      add_left := by exact symInner_add_left 𝕜 ι E
      smul_left := by exact symInner_smul_left 𝕜 ι E
      definite := by exact symInner_definite 𝕜 ι E }
  let n := c.toNormedAddCommGroup
  { toAddCommGroup := inferInstance, norm := n.norm, dist := n.dist, dist_self := n.dist_self
    dist_comm := n.dist_comm, dist_triangle := n.dist_triangle, edist := n.edist
    edist_dist := n.edist_dist, toUniformSpace := n.toUniformSpace
    uniformity_dist := n.uniformity_dist, toBornology := n.toBornology
    cobounded_sets := n.cobounded_sets, eq_of_dist_eq_zero := n.eq_of_dist_eq_zero
    dist_eq := fun _ _ ↦ rfl }

/-- Scoped canonical inner product space structure on `Sym[𝕜] ι E` for any finite-dimensional
`RCLike` inner product space `E`, preserving the existing `Module 𝕜` structure. -/
scoped instance instInnerProductSpace {𝕜 ι : Type u} [RCLike 𝕜] [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    InnerProductSpace 𝕜 (Sym[𝕜] ι E) where
  toModule := inferInstance
  inner := symInner 𝕜 ι E
  norm_sq_eq_re_inner x := by exact Real.sq_sqrt (symInner_self_nonneg 𝕜 ι E x)
  conj_inner_symm := by exact symInner_conj_symm 𝕜 ι E
  add_left := by exact symInner_add_left 𝕜 ι E
  smul_left := by exact symInner_smul_left 𝕜 ι E
  norm_smul_le r x := by
    change √(RCLike.re (symInner 𝕜 ι E (r • x) (r • x))) ≤
      ‖r‖ * √(RCLike.re (symInner 𝕜 ι E x x))
    have h1 : symInner 𝕜 ι E (r • x) (r • x) =
        ((‖r‖ ^ 2 : ℝ) : 𝕜) * symInner 𝕜 ι E x x := by
      rw [symInner_smul_left, ← symInner_conj_symm 𝕜 ι E x (r • x), symInner_smul_left, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply, ← mul_assoc,
        mul_comm (starRingEnd 𝕜 r) r, RCLike.mul_conj, RCLike.ofReal_pow, symInner_conj_symm]
    rw [h1, RCLike.re_ofReal_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg r)]

/-- Scoped `CompleteSpace` instance on finite-dimensional symmetric tensor powers `Sym[𝕜] ι E`. -/
scoped instance instCompleteSpace {𝕜 ι : Type u} [RCLike 𝕜] [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    CompleteSpace (Sym[𝕜] ι E) :=
  let _ : FiniteDimensional 𝕜 (Sym[𝕜] ι E) :=
    Module.Basis.finiteDimensional_of_finite (symStdBasis 𝕜 ι E)
  FiniteDimensional.completeSpace 𝕜 (Sym[𝕜] ι E)

/-- Fiber count identity for `Sym.ofFn`: the number of ordered `k`-tuples with unordered image `s`
multiplied by `s.multiplicityFactorial` equals `k!`. -/
theorem card_filter_ofFn_eq_mul_multiplicityFactorial {κ : Type*} [Fintype κ]
    [DecidableEq κ] {k : ℕ} (s : Sym κ k) :
    (Finset.univ.filter fun p : Fin k → κ ↦ Sym.ofFn p = s).card * s.multiplicityFactorial =
      Nat.factorial k := by
  obtain ⟨p₀, rfl⟩ := Sym.ofFn_surjective s
  have hfac : Nat.factorial k = (Finset.univ : Finset (Equiv.Perm (Fin k))).card := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hfac, Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin k) ↦ p₀ ∘ σ)
    (t := Finset.univ.filter fun p : Fin k → κ ↦ Sym.ofFn p = Sym.ofFn p₀)
    (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym.ofFn_comp_perm σ p₀⟩)]
  have hfib : ∀ p ∈ Finset.univ.filter (fun p : Fin k → κ ↦ Sym.ofFn p = Sym.ofFn p₀),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ p₀ ∘ σ = p).card =
        (Sym.ofFn p₀).multiplicityFactorial := fun p hp ↦ by
    obtain ⟨τ, hτ⟩ := Sym.ofFn_eq_ofFn_iff.mp (Finset.mem_filter.mp hp).2.symm
    rw [← Sym.card_filter_stabilizer_ofFn p₀]
    refine Finset.card_bij (fun σ _ ↦ σ * τ⁻¹)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ by
        have h1 : p₀ (σ (τ⁻¹ i)) = p (τ⁻¹ i) := congrFun (Finset.mem_filter.mp hσ).2 (τ⁻¹ i)
        simpa using h1.trans (congrFun hτ (τ⁻¹ i)).symm⟩)
      (fun _ _ _ _ h ↦ mul_right_cancel h)
      (fun σ hσ ↦ ⟨σ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦
        (congrFun (Finset.mem_filter.mp hσ).2 (τ i)).trans (congrFun hτ i)⟩, by simp⟩)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- Fiber count identity for `Sym.ofFintype`: the number of indexed families `p : ι → κ` with
unordered image `s` multiplied by `s.multiplicityFactorial` equals `(Fintype.card ι)!`. -/
theorem card_filter_ofFintype_eq_mul_multiplicityFactorial {ι : Type*} [Fintype ι]
    [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ] (s : Sym κ (Fintype.card ι)) :
    (Finset.univ.filter fun p : ι → κ ↦ Sym.ofFintype p = s).card * s.multiplicityFactorial =
      Nat.factorial (Fintype.card ι) := by
  let e := (Fintype.equivFin ι).symm
  have hcard : (Finset.univ.filter fun p : ι → κ ↦ Sym.ofFintype p = s).card =
      (Finset.univ.filter fun q : Fin (Fintype.card ι) → κ ↦ Sym.ofFn q = s).card :=
    Finset.card_bij (fun p _ ↦ p ∘ e)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Sym.ofFintype_eq_ofFn_comp e] using (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ _ p₂ _ h12 ↦ funext fun i ↦ by simpa using congrFun h12 (e.symm i))
      (fun q hq ↦ ⟨q ∘ e.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Sym.ofFintype_eq_ofFn_comp e]
        convert (Finset.mem_filter.mp hq).2 using 2; ext i; simp⟩, by ext i; simp⟩)
  rw [hcard]
  exact card_filter_ofFn_eq_mul_multiplicityFactorial s

private lemma inner_purePower_eq_inner_pow_aux {𝕜 ι : Type u} [RCLike 𝕜] [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (u v : E) :
    symInner 𝕜 ι E (purePower 𝕜 ι E u) (purePower 𝕜 ι E v) = ⟪u, v⟫_𝕜 ^ Fintype.card ι := by
  classical
  let b0 := stdOrthonormalBasis 𝕜 E
  let b := b0.toBasis
  have hrepr : ∀ (w : E) (s : Sym (Fin (Module.finrank 𝕜 E)) (Fintype.card ι)),
      (symStdBasis 𝕜 ι E).repr (purePower 𝕜 ι E w) s =
        ∑ p ∈ Finset.univ.filter (fun p : ι → Fin (Module.finrank 𝕜 E) ↦ Sym.ofFintype p = s),
          ∏ i : ι, b.repr w (p i) := fun w s ↦ by
    rw [purePower_def, symStdBasis, basisOf_repr_tprod_apply]
    simp only [Set.mem_ofPred_eq]
    rw [finsum_cond_eq_sum_of_cond_iff _ (t := Finset.univ.filter
      (fun p : ι → Fin (Module.finrank 𝕜 E) ↦ Sym.ofFintype p = s))]
    intro p; simp
  have hconst_prod : ∀ (w : E) {p q : ι → Fin (Module.finrank 𝕜 E)},
      Sym.ofFintype p = Sym.ofFintype q →
        (∏ i : ι, b.repr w (p i)) = ∏ i : ι, b.repr w (q i) := fun w p q hpq ↦ by
    obtain ⟨σ, hσ⟩ := Sym.ofFintype_eq_ofFintype_iff.mp hpq
    rw [← hσ]; exact (Equiv.prod_comp σ (fun i ↦ b.repr w (p i))).symm
  simp only [symInner]
  have hterm : ∀ s : Sym (Fin (Module.finrank 𝕜 E)) (Fintype.card ι),
      (symWeight s : 𝕜) * starRingEnd 𝕜 ((symStdBasis 𝕜 ι E).repr (purePower 𝕜 ι E u) s) *
          (symStdBasis 𝕜 ι E).repr (purePower 𝕜 ι E v) s =
        ∑ p ∈ Finset.univ.filter (fun p : ι → Fin (Module.finrank 𝕜 E) ↦ Sym.ofFintype p = s),
          ∏ i : ι, ⟪u, b0 (p i)⟫_𝕜 * ⟪b0 (p i), v⟫_𝕜 := fun s ↦ by
    obtain ⟨p₀, hp₀⟩ := Sym.ofFintype_surjective s
    let F := Finset.univ.filter (fun p : ι → Fin (Module.finrank 𝕜 E) ↦ Sym.ofFintype p = s)
    have hru : (symStdBasis 𝕜 ι E).repr (purePower 𝕜 ι E u) s =
        (F.card : 𝕜) * ∏ i : ι, b.repr u (p₀ i) := by
      rw [hrepr u s, Finset.sum_congr rfl fun p hp ↦
        hconst_prod u ((Finset.mem_filter.mp hp).2.trans hp₀.symm),
        Finset.sum_const, nsmul_eq_mul]
    have hrv : (symStdBasis 𝕜 ι E).repr (purePower 𝕜 ι E v) s =
        (F.card : 𝕜) * ∏ i : ι, b.repr v (p₀ i) := by
      rw [hrepr v s, Finset.sum_congr rfl fun p hp ↦
        hconst_prod v ((Finset.mem_filter.mp hp).2.trans hp₀.symm),
        Finset.sum_const, nsmul_eq_mul]
    have hsum_rhs : (∑ p ∈ F, ∏ i : ι, ⟪u, b0 (p i)⟫_𝕜 * ⟪b0 (p i), v⟫_𝕜) =
        (F.card : 𝕜) * (starRingEnd 𝕜 (∏ i : ι, b.repr u (p₀ i)) * ∏ i : ι, b.repr v (p₀ i)) := by
      have hpt : ∀ p ∈ F, (∏ i : ι, ⟪u, b0 (p i)⟫_𝕜 * ⟪b0 (p i), v⟫_𝕜) =
          starRingEnd 𝕜 (∏ i : ι, b.repr u (p₀ i)) * ∏ i : ι, b.repr v (p₀ i) := fun p hp ↦ by
        have hpeq := (Finset.mem_filter.mp hp).2.trans hp₀.symm
        rw [← hconst_prod u hpeq, ← hconst_prod v hpeq, map_prod, Finset.prod_mul_distrib]
        congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          have h1 : (b0.toBasis.repr u) (p i) = ⟪b0 (p i), u⟫_𝕜 := b0.repr_apply_apply u (p i)
          dsimp only [b]; rw [h1, inner_conj_symm]
        · exact Finset.prod_congr rfl fun i _ ↦ (b0.repr_apply_apply v (p i)).symm
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    rw [hru, hrv, hsum_rhs, map_mul, map_natCast]
    have hcard_mul := card_filter_ofFintype_eq_mul_multiplicityFactorial (ι := ι) s
    have hweight_cancel : (symWeight s : 𝕜) * (F.card : 𝕜) = 1 := by
      have hfac_ne : (Nat.factorial (Fintype.card ι) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmulR : (s.multiplicityFactorial : ℝ) * (F.card : ℝ) =
          (Nat.factorial (Fintype.card ι) : ℝ) := by exact_mod_cast (mul_comm _ _).trans hcard_mul
      have hcast : ((s.multiplicityFactorial : ℝ) / (Nat.factorial (Fintype.card ι) : ℝ)) *
          (F.card : ℝ) = 1 := by rw [div_mul_eq_mul_div, hmulR, div_self hfac_ne]
      rw [symWeight]; exact_mod_cast hcast
    calc (symWeight s : 𝕜) * ((F.card : 𝕜) * starRingEnd 𝕜 (∏ i : ι, b.repr u (p₀ i))) *
          ((F.card : 𝕜) * ∏ i : ι, b.repr v (p₀ i))
        = ((symWeight s : 𝕜) * (F.card : 𝕜)) * ((F.card : 𝕜) *
            (starRingEnd 𝕜 (∏ i : ι, b.repr u (p₀ i)) * ∏ i : ι, b.repr v (p₀ i))) := by ring
      _ = (F.card : 𝕜) *
            (starRingEnd 𝕜 (∏ i : ι, b.repr u (p₀ i)) * ∏ i : ι, b.repr v (p₀ i)) := by
          rw [hweight_cancel, one_mul]
  simp_rw [hterm]
  rw [Finset.sum_fiberwise Finset.univ Sym.ofFintype
    (fun p : ι → Fin (Module.finrank 𝕜 E) ↦ ∏ i : ι, ⟪u, b0 (p i)⟫_𝕜 * ⟪b0 (p i), v⟫_𝕜),
    ← Fintype.prod_sum fun (_ : ι) (j : Fin (Module.finrank 𝕜 E)) ↦ ⟪u, b0 j⟫_𝕜 * ⟪b0 j, v⟫_𝕜,
    Finset.prod_const, Finset.card_univ, b0.sum_inner_mul_inner u v]

/-- **Inner product of pure symmetric powers.** For any finite index type `ι` and `u, v : E`,
`⟪purePower 𝕜 ι E u, purePower 𝕜 ι E v⟫_𝕜 = ⟪u, v⟫_𝕜 ^ Fintype.card ι`. -/
theorem inner_purePower_eq_inner_pow {𝕜 ι : Type u} [RCLike 𝕜] [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (u v : E) :
    ⟪purePower 𝕜 ι E u, purePower 𝕜 ι E v⟫_𝕜 = ⟪u, v⟫_𝕜 ^ Fintype.card ι :=
  inner_purePower_eq_inner_pow_aux u v

private lemma span_induction_purePower {𝕜 ι : Type u} [RCLike 𝕜] [Finite ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {P : Sym[𝕜] ι E → Prop} (hzero : P 0) (hpure : ∀ u : E, P (purePower 𝕜 ι E u))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (c : 𝕜) x, P x → P (c • x))
    (x : Sym[𝕜] ι E) : P x := by
  cases nonempty_fintype ι
  have hunit : IsUnit ((Fintype.card ι).factorial : 𝕜) :=
    IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hx : x ∈ Submodule.span 𝕜 (Set.range (purePower 𝕜 ι E)) := by
    rw [span_range_purePower_eq_top hunit]; exact Submodule.mem_top
  refine Submodule.span_induction (fun z hz ↦ ?_) hzero
    (fun z₁ z₂ _ _ hz₁ hz₂ ↦ hadd z₁ z₂ hz₁ hz₂) (fun c z _ hz ↦ hsmul c z hz) hx
  obtain ⟨u, rfl⟩ := hz; exact hpure u

private lemma inner_map_isometry {𝕜 ι : Type u} [RCLike 𝕜] [Fintype ι] {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (U : E →ₗᵢ[𝕜] F) (x y : Sym[𝕜] ι E) :
    ⟪map (ι := ι) U.toLinearMap x, map (ι := ι) U.toLinearMap y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  refine span_induction_purePower
    (P := fun a ↦ ⟪map (ι := ι) U.toLinearMap a, map (ι := ι) U.toLinearMap y⟫_𝕜 = ⟪a, y⟫_𝕜)
    (by simp) (fun u ↦ ?_) (fun _ _ hx₁ hx₂ ↦ by simp only [map_add, inner_add_left, hx₁, hx₂])
    (fun _ _ hx ↦ by simp only [map_smul, inner_smul_left, hx]) x
  refine span_induction_purePower
    (P := fun b ↦ ⟪map (ι := ι) U.toLinearMap (purePower 𝕜 ι E u),
      map (ι := ι) U.toLinearMap b⟫_𝕜 = ⟪purePower 𝕜 ι E u, b⟫_𝕜)
    (by simp) (fun v ↦ ?_) (fun _ _ hy₁ hy₂ ↦ by simp only [map_add, inner_add_right, hy₁, hy₂])
    (fun _ _ hy ↦ by simp only [map_smul, inner_smul_right, hy]) y
  rw [map_purePower, map_purePower, inner_purePower_eq_inner_pow, inner_purePower_eq_inner_pow]
  change ⟪U u, U v⟫_𝕜 ^ Fintype.card ι = ⟪u, v⟫_𝕜 ^ Fintype.card ι; rw [U.inner_map_map]

private lemma orthonormal_unitsSMul_aux {𝕜 ι : Type u} [RCLike 𝕜] [Fintype ι] {E κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [Fintype κ] (b0 : OrthonormalBasis κ 𝕜 E) :
    let B := basisOf b0.toBasis ι
    let c : Sym κ (Fintype.card ι) → ℝ :=
      fun s ↦ √((Nat.factorial (Fintype.card ι) : ℝ) / (s.multiplicityFactorial : ℝ))
    let u : Sym κ (Fintype.card ι) → Units 𝕜 :=
      fun s ↦ Units.mk0 (c s : 𝕜) (RCLike.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
          (Nat.cast_pos.mpr s.multiplicityFactorial_pos))).ne')
    Orthonormal 𝕜 (B.unitsSMul u) := by
  classical
  intro B c u
  let eqv : κ ≃ Fin (Module.finrank 𝕜 E) := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis b0.toBasis).symm.trans (Fintype.card_fin _).symm)
  let b1 := b0.reindex eqv
  let e0 := stdOrthonormalBasis 𝕜 E
  let Φ : E →ₗᵢ[𝕜] E := (b1.repr.trans e0.repr.symm).toLinearIsometry
  have hΦ_apply : ∀ i : κ, Φ (b0 i) = e0 (eqv i) := fun i ↦ by
    have hb1 : b0 i = b1 (eqv i) := by simp [b1]
    rw [hb1]; simp [Φ]
  have hΦ_sym : ∀ s : Sym κ (Fintype.card ι),
      map (ι := ι) Φ.toLinearMap (B s) = symStdBasis 𝕜 ι E (s.map eqv) := fun s ↦ by
    obtain ⟨p, rfl⟩ := Sym.ofFintype_surjective s
    dsimp only [B, symStdBasis]
    rw [basisOf_apply, tprodOfSymFintype_ofFintype, map_tprod,
      basisOf_apply, Sym.map_ofFintype, tprodOfSymFintype_ofFintype]
    exact congrArg _ (funext fun i ↦ hΦ_apply (p i))
  rw [orthonormal_iff_ite]; intro s t
  simp only [Module.Basis.unitsSMul_apply, Units.smul_def, u, Units.val_mk0,
    inner_smul_left, inner_smul_right]
  have hinner_B : ⟪B s, B t⟫_𝕜 = if s = t then (symWeight s : 𝕜) else 0 := by
    rw [← inner_map_isometry Φ (B s) (B t), hΦ_sym s, hΦ_sym t]
    change symInner 𝕜 ι E (symStdBasis 𝕜 ι E (s.map eqv)) (symStdBasis 𝕜 ι E (t.map eqv)) = _
    dsimp only [symInner]; simp only [Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hst : s = t
    · subst hst
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single (s.map eqv)]
      · simp [symWeight, Sym.multiplicityFactorial_map_of_injective eqv.injective]
      · intro r _ hrs; simp [hrs]
      · intro hr; exact absurd (Finset.mem_univ _) hr
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hst)]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hsr : r = s.map eqv
      · subst hsr
        have hne : s.map eqv ≠ t.map eqv :=
          fun h ↦ hst (Sym.map_injective eqv.injective _ h)
        simp [hne]
      · simp [hsr]
  rw [hinner_B]
  by_cases hst : s = t
  · subst hst
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), RCLike.conj_ofReal]
    have hsq : c s * c s = (Nat.factorial (Fintype.card ι) : ℝ) / (s.multiplicityFactorial : ℝ) :=
      Real.mul_self_sqrt (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Nat.cast_pos.mpr s.multiplicityFactorial_pos)).le
    have hmul : (c s * c s) * symWeight s = 1 := by
      rw [hsq, symWeight]
      have h1 : (s.multiplicityFactorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr s.multiplicityFactorial_ne_zero
      have h2 : (Nat.factorial (Fintype.card ι) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    rw [← mul_assoc]; exact_mod_cast hmul
  · simp [hst]

/-- Orthonormal basis of `Sym[𝕜] ι E` induced by any orthonormal basis `b0` of `E`. -/
def orthonormalBasisOf {𝕜 : Type u} [RCLike 𝕜] {E κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [Fintype κ] [DecidableEq κ] (b0 : OrthonormalBasis κ 𝕜 E) (ι : Type u) [Fintype ι] :
    OrthonormalBasis (Sym κ (Fintype.card ι)) 𝕜 (Sym[𝕜] ι E) :=
  ((basisOf b0.toBasis ι).unitsSMul fun s ↦ Units.mk0
    (√((Nat.factorial (Fintype.card ι) : ℝ) / (s.multiplicityFactorial : ℝ)) : 𝕜)
    (RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos
      (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_pos.mpr s.multiplicityFactorial_pos))).ne')).toOrthonormalBasis
    (orthonormal_unitsSMul_aux (ι := ι) b0)

/-- Evaluation of `SymmetricPower.orthonormalBasisOf` on `s : Sym κ (Fintype.card ι)`. -/
@[simp]
theorem orthonormalBasisOf_apply {𝕜 : Type u} [RCLike 𝕜] {E κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [Fintype κ] [DecidableEq κ] (b0 : OrthonormalBasis κ 𝕜 E) (ι : Type u) [Fintype ι]
    (s : Sym κ (Fintype.card ι)) :
    orthonormalBasisOf b0 ι s =
      (√((Nat.factorial (Fintype.card ι) : ℝ) / (s.multiplicityFactorial : ℝ)) : 𝕜) •
        tprodOfSymFintype 𝕜 ι b0.toBasis s := by
  simp [orthonormalBasisOf, Module.Basis.unitsSMul_apply]

/-- Canonical orthonormal basis of `Sym[𝕜] ι E` induced by `stdOrthonormalBasis 𝕜 E`. -/
def orthonormalBasis (𝕜 ι : Type u) [RCLike 𝕜] [Fintype ι] (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    OrthonormalBasis (Sym (Fin (Module.finrank 𝕜 E)) (Fintype.card ι)) 𝕜 (Sym[𝕜] ι E) :=
  orthonormalBasisOf (stdOrthonormalBasis 𝕜 E) ι

/-- Evaluation of `SymmetricPower.orthonormalBasis` on
`s : Sym (Fin (Module.finrank 𝕜 E)) (Fintype.card ι)`. -/
@[simp]
theorem orthonormalBasis_apply (𝕜 ι : Type u) [RCLike 𝕜] [Fintype ι] (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (s : Sym (Fin (Module.finrank 𝕜 E)) (Fintype.card ι)) :
    orthonormalBasis 𝕜 ι E s =
      (√((Nat.factorial (Fintype.card ι) : ℝ) / (s.multiplicityFactorial : ℝ)) : 𝕜) •
        tprodOfSymFintype 𝕜 ι (stdOrthonormalBasis 𝕜 E).toBasis s :=
  orthonormalBasisOf_apply (stdOrthonormalBasis 𝕜 E) ι s

/-! ### 4. Adjoint Functoriality, Positivity, and Operator Modulus / Power Commutation -/

/-- Functoriality of `SymmetricPower.map` with respect to Hilbert-space adjoints:
`(\vee^ι f)† = \vee^ι (f†)`. -/
theorem map_adjoint {𝕜 ι : Type u} [RCLike 𝕜] [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (f : E →ₗ[𝕜] E) :
    (map (ι := ι) f).adjoint = map (ι := ι) f.adjoint := by
  rw [eq_comm, LinearMap.eq_adjoint_iff]; intro x y
  refine span_induction_purePower
    (P := fun a ↦ ⟪map (ι := ι) f.adjoint a, y⟫_𝕜 = ⟪a, map (ι := ι) f y⟫_𝕜)
    (by simp) (fun u ↦ ?_) (fun _ _ hx₁ hx₂ ↦ by simp only [map_add, inner_add_left, hx₁, hx₂])
    (fun _ _ hx ↦ by simp only [map_smul, inner_smul_left, hx]) x
  refine span_induction_purePower
    (P := fun b ↦ ⟪map (ι := ι) f.adjoint (purePower 𝕜 ι E u), b⟫_𝕜 =
      ⟪purePower 𝕜 ι E u, map (ι := ι) f b⟫_𝕜)
    (by simp) (fun v ↦ ?_) (fun _ _ hy₁ hy₂ ↦ by simp only [map_add, inner_add_right, hy₁, hy₂])
    (fun _ _ hy ↦ by simp only [map_smul, inner_smul_right, hy]) y
  rw [map_purePower, map_purePower, inner_purePower_eq_inner_pow,
    inner_purePower_eq_inner_pow, LinearMap.adjoint_inner_left f]

/-- `SymmetricPower.map` preserves positivity of operators on finite-dimensional inner product
spaces. -/
theorem isPositive_map {𝕜 ι : Type u} [RCLike 𝕜] [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {f : E →ₗ[𝕜] E} (hf : 0 ≤ f) :
    0 ≤ map (ι := ι) f := by
  have hf_pos : f.IsPositive := LinearMap.nonneg_iff_isPositive.mp hf
  let g := hf_pos.sqrt
  have hcomp : map (ι := ι) f = (map (ι := ι) g).adjoint ∘ₗ map (ι := ι) g := by
    rw [map_adjoint g, hf_pos.sqrt_isSymmetric.adjoint_eq, ← map_comp, hf_pos.sqrt_sq]
  rw [hcomp]
  exact LinearMap.nonneg_iff_isPositive.mpr
    (LinearMap.isPositive_adjoint_comp_self (map (ι := ι) g))

/-- Commutation of `SymmetricPower.map` with `LinearMap.operatorAbs`: `|\vee^ι A| = \vee^ι |A|`. -/
theorem operatorAbs_map_eq_map_abs {𝕜 ι : Type u} [RCLike 𝕜] [Fintype ι]
    {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) :
    (map (ι := ι) A.toEuclideanLin).operatorAbs =
      map (ι := ι) (CFC.abs A).toEuclideanLin := by
  have _ : FiniteDimensional 𝕜 (Sym[𝕜] ι (EuclideanSpace 𝕜 n)) :=
    Module.Basis.finiteDimensional_of_finite (symStdBasis 𝕜 ι (EuclideanSpace 𝕜 n))
  symm
  refine LinearMap.IsPositive.eq_operatorAbs ?_ ?_
  · rw [← LinearMap.nonneg_iff_isPositive]
    exact isPositive_map (LinearMap.nonneg_iff_isPositive.mpr
      (Matrix.isPositive_toEuclideanLin_iff.mpr (Matrix.posSemidef_abs A)))
  · rw [map_adjoint, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← map_comp, ← map_comp]
    congr 1
    rw [← Matrix.toLpLin_mul_same (p := 2), ← Matrix.toLpLin_mul_same (p := 2),
      Matrix.abs_mul_self]

/-- Commutation of `SymmetricPower.map` with the bounded-operator modulus `CFC.abs`:
`|\vee^k A| = \vee^k |A|`. -/
theorem abs_map_eq_map_abs {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (k : ℕ) :
    CFC.abs (map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap =
      (map (ι := Fin k) (CFC.abs A).toEuclideanLin).toContinuousLinearMap := by
  have _ : FiniteDimensional ℂ (Sym[ℂ]^k (EuclideanSpace ℂ n)) :=
    Module.Basis.finiteDimensional_of_finite (symStdBasis ℂ (Fin k) (EuclideanSpace ℂ n))
  rw [← LinearMap.toContinuousLinearMap_operatorAbs_eq_cfcAbs, operatorAbs_map_eq_map_abs]

/-- `LinearMap` coercion form of `SymmetricPower.abs_map_eq_map_abs`. -/
theorem coe_abs_map_eq_map_abs {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (k : ℕ) :
    ((CFC.abs (map (ι := Fin k) A.toEuclideanLin).toContinuousLinearMap :
      Sym[ℂ]^k (EuclideanSpace ℂ n) →L[ℂ] Sym[ℂ]^k (EuclideanSpace ℂ n)) :
      Sym[ℂ]^k (EuclideanSpace ℂ n) →ₗ[ℂ] Sym[ℂ]^k (EuclideanSpace ℂ n)) =
      map (ι := Fin k) (CFC.abs A).toEuclideanLin := by
  rw [abs_map_eq_map_abs]; rfl

private lemma multiset_prod_rpow {α : Type*} (s : Multiset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (r : ℝ) :
    (s.map fun a ↦ f a ^ r).prod = (s.map f).prod ^ r := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      ih (fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb)),
      Real.mul_rpow (hf a (Multiset.mem_cons_self a s))
        (Multiset.prod_nonneg fun x hx ↦ by
          obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
          exact hf b (Multiset.mem_cons_of_mem hb))]

/-- Commutation of `SymmetricPower.map` with real continuous functional calculus powers of
positive semidefinite matrices: `\vee^k (B^α) = (\vee^k B)^α` for every `α : ℝ`. -/
theorem map_rpow_eq_rpow_map {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : 0 ≤ B) (k : ℕ) (α : ℝ) :
    (map (ι := Fin k) (B ^ α).toEuclideanLin).toContinuousLinearMap =
      (map (ι := Fin k) B.toEuclideanLin).toContinuousLinearMap ^ α := by
  have _ : FiniteDimensional ℂ (Sym[ℂ]^k (EuclideanSpace ℂ n)) :=
    Module.Basis.finiteDimensional_of_finite (symStdBasis ℂ (Fin k) (EuclideanSpace ℂ n))
  have hB_psd : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hB
  have hBh : B.IsHermitian := hB_psd.isHermitian
  let b := hBh.eigenvectorBasis.toBasis
  let B_sym := basisOf b (Fin k)
  let T := (map (ι := Fin k) B.toEuclideanLin).toContinuousLinearMap
  have hT_nonneg : 0 ≤ T := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive,
      LinearMap.isPositive_toContinuousLinearMap_iff (map (ι := Fin k) B.toEuclideanLin),
      ← LinearMap.nonneg_iff_isPositive]
    exact isPositive_map (LinearMap.nonneg_iff_isPositive.mpr
      (Matrix.isPositive_toEuclideanLin_iff.mpr hB_psd))
  have hB_rpow : B ^ α = cfc (fun x : ℝ ↦ x ^ α) B := CFC.rpow_eq_cfc_real hB
  have hT_rpow : T ^ α = cfc (fun x : ℝ ↦ x ^ α) T := CFC.rpow_eq_cfc_real hT_nonneg
  have hBeig : ∀ i : n, B.toEuclideanLin (b i) = (hBh.eigenvalues i : ℂ) • b i := fun i ↦ by
    change WithLp.toLp 2 (B *ᵥ (hBh.eigenvectorBasis i).ofLp) =
      (hBh.eigenvalues i : ℂ) • hBh.eigenvectorBasis i
    rw [hBh.mulVec_eigenvectorBasis i]
    ext j; simp [Complex.real_smul]
  have hBrpow_eig : ∀ i : n,
      (B ^ α).toEuclideanLin (b i) = ((hBh.eigenvalues i ^ α : ℝ) : ℂ) • b i := fun i ↦ by
    rw [hB_rpow]
    exact hBh.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ x ^ α) (hBeig i)
  apply ContinuousLinearMap.coe_inj.mp
  refine B_sym.ext fun s ↦ ?_
  have hT_apply : T (B_sym s) =
      (((s : Multiset n).map hBh.eigenvalues).prod : ℂ) • B_sym s := by
    change map (ι := Fin k) B.toEuclideanLin (B_sym s) = _
    rw [map_basisOf_of_apply b (Fin k) B.toEuclideanLin (fun i ↦ (hBh.eigenvalues i : ℂ)) hBeig s]
    congr 1
    simpa [Function.comp_def] using
      (map_multiset_prod (algebraMap ℝ ℂ) ((s : Multiset n).map hBh.eigenvalues)).symm
  have hTrpow_apply : (T ^ α) (B_sym s) =
      ((((s : Multiset n).map hBh.eigenvalues).prod ^ α : ℝ) : ℂ) • B_sym s := by
    rw [hT_rpow]
    exact ContinuousLinearMap.cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ x ^ α) hT_apply
  have hSrpow_apply : map (ι := Fin k) (B ^ α).toEuclideanLin (B_sym s) =
      (((s : Multiset n).map (fun i ↦ hBh.eigenvalues i ^ α)).prod : ℂ) • B_sym s := by
    rw [map_basisOf_of_apply b (Fin k) (B ^ α).toEuclideanLin
      (fun i ↦ ((hBh.eigenvalues i ^ α : ℝ) : ℂ)) hBrpow_eig s]
    congr 1
    simpa [Function.comp_def] using (map_multiset_prod (algebraMap ℝ ℂ)
      ((s : Multiset n).map fun i ↦ hBh.eigenvalues i ^ α)).symm
  change map (ι := Fin k) (B ^ α).toEuclideanLin (B_sym s) = (T ^ α) (B_sym s)
  rw [hSrpow_apply, hTrpow_apply,
    multiset_prod_rpow (s : Multiset n) hBh.eigenvalues
      (fun i _ ↦ hB_psd.eigenvalues_nonneg i) α]

/-- `LinearMap` coercion form of `SymmetricPower.map_rpow_eq_rpow_map`. -/
theorem coe_rpow_map_eq_map_rpow {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : 0 ≤ B) (k : ℕ) (α : ℝ) :
    (((map (ι := Fin k) B.toEuclideanLin).toContinuousLinearMap ^ α :
      Sym[ℂ]^k (EuclideanSpace ℂ n) →L[ℂ] Sym[ℂ]^k (EuclideanSpace ℂ n)) :
      Sym[ℂ]^k (EuclideanSpace ℂ n) →ₗ[ℂ] Sym[ℂ]^k (EuclideanSpace ℂ n)) =
      map (ι := Fin k) (B ^ α).toEuclideanLin := by
  rw [← map_rpow_eq_rpow_map hB k α]; rfl

end SymmetricPower

/-! ### 5. Finite-Dimensional Operator Schatten Quasinorms and TauCeti Bridge -/

namespace ContinuousLinearMap

section SchattenNorm

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [FiniteDimensional 𝕜 H]

private lemma eigenvalues_nonneg_of_nonneg {P : H →L[𝕜] H} (hP : 0 ≤ P)
    (i : Fin (Module.finrank 𝕜 H)) :
    0 ≤ (ContinuousLinearMap.nonneg_iff_isPositive.mp hP).isSymmetric.eigenvalues rfl i := by
  have hP_pos : P.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hP
  let hsym := hP_pos.isSymmetric
  let e := hsym.eigenvectorBasis rfl
  have heig : P (e i) = (hsym.eigenvalues rfl i : 𝕜) • e i := hsym.apply_eigenvectorBasis rfl i
  have hee : ⟪e i, e i⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; norm_num
  have h := hP_pos.re_inner_nonneg_left (e i)
  change 0 ≤ RCLike.re ⟪P (e i), e i⟫_𝕜 at h
  rwa [heig, inner_smul_left, RCLike.conj_ofReal, hee, mul_one, RCLike.ofReal_re] at h

variable [CompleteSpace H]

section Def
attribute [local instance] realAlgebra realIsScalarTower

/-- The Schatten `p`-quasinorm `‖T‖_p = (Re Tr(|T|^p))^{p⁻¹}` of a bounded linear endomorphism on a
finite-dimensional `RCLike` Hilbert space. -/
def schattenNorm (p : ℝ) (T : H →L[𝕜] H) : ℝ :=
  (RCLike.re (LinearMap.trace 𝕜 H (((CFC.abs T) ^ p : H →L[𝕜] H) : H →ₗ[𝕜] H))) ^ p⁻¹

end Def

private lemma re_trace_rpow_eq_sum_eigenvalues [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] {P : H →L[𝕜] H} (hP : 0 ≤ P) (p : ℝ) :
    let hsym := (ContinuousLinearMap.nonneg_iff_isPositive.mp hP).isSymmetric
    RCLike.re (LinearMap.trace 𝕜 H (((P ^ p : H →L[𝕜] H) : H →ₗ[𝕜] H))) =
      ∑ i : Fin (Module.finrank 𝕜 H), (hsym.eigenvalues rfl i) ^ p := by
  intro hsym
  let e := hsym.eigenvectorBasis rfl
  let μ := hsym.eigenvalues rfl
  have heig : ∀ i, P (e i) = (μ i : 𝕜) • e i := hsym.apply_eigenvectorBasis rfl
  have hee : ∀ i, ⟪e i, e i⟫_𝕜 = 1 := fun i ↦ by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; norm_num
  rw [LinearMap.trace_eq_sum_inner _ e, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change RCLike.re ⟪e i, ((P ^ p : H →L[𝕜] H)) (e i)⟫_𝕜 = μ i ^ p
  rw [CFC.rpow_eq_cfc_real hP,
    ContinuousLinearMap.cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ x ^ p) (heig i),
    inner_smul_right, hee i, mul_one, RCLike.ofReal_re]

private lemma re_trace_rpow_nonneg [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] {P : H →L[𝕜] H} (hP : 0 ≤ P) (p : ℝ) :
    0 ≤ RCLike.re (LinearMap.trace 𝕜 H (((P ^ p : H →L[𝕜] H) : H →ₗ[𝕜] H))) := by
  rw [re_trace_rpow_eq_sum_eigenvalues hP p]
  exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (eigenvalues_nonneg_of_nonneg hP i) p

private lemma re_trace_abs_rpow_eq_sum_operatorAbs [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] (p : ℝ) (T : H →L[𝕜] H) :
    RCLike.re (LinearMap.trace 𝕜 H (((CFC.abs T) ^ p : H →L[𝕜] H) : H →ₗ[𝕜] H)) =
      ∑ i : Fin (Module.finrank 𝕜 H),
        ((T : H →ₗ[𝕜] H).isSymmetric_operatorAbs.eigenvalues rfl i) ^ p := by
  let A : H →ₗ[𝕜] H := T
  have hAT : LinearMap.toContinuousLinearMap A = T := by ext x; rfl
  have habs : CFC.abs T = LinearMap.toContinuousLinearMap A.operatorAbs := by
    rw [← hAT, A.toContinuousLinearMap_operatorAbs_eq_cfcAbs]
  have habs_nonneg : 0 ≤ LinearMap.toContinuousLinearMap A.operatorAbs :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ((LinearMap.isPositive_toContinuousLinearMap_iff A.operatorAbs).mpr A.isPositive_operatorAbs)
  rw [habs, re_trace_rpow_eq_sum_eigenvalues habs_nonneg p]
  rfl

section DefSum
attribute [local instance] realAlgebra realIsScalarTower

private lemma schattenNorm_eq_sum_operatorAbs (p : ℝ) (T : H →L[𝕜] H) :
    schattenNorm p T =
      (∑ i : Fin (Module.finrank 𝕜 H),
        ((T : H →ₗ[𝕜] H).isSymmetric_operatorAbs.eigenvalues rfl i) ^ p) ^ p⁻¹ := by
  rw [schattenNorm, re_trace_abs_rpow_eq_sum_operatorAbs p T]

end DefSum

/-- Expansion of `ContinuousLinearMap.schattenNorm` in any real algebra structure on `H →L[𝕜] H`
compatible with the `𝕜`-action. -/
theorem schattenNorm_def [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    (p : ℝ) (T : H →L[𝕜] H) :
    schattenNorm p T =
      (RCLike.re (LinearMap.trace 𝕜 H (((CFC.abs T) ^ p : H →L[𝕜] H) : H →ₗ[𝕜] H))) ^ p⁻¹ := by
  rw [schattenNorm_eq_sum_operatorAbs, re_trace_abs_rpow_eq_sum_operatorAbs]

/-- Power identity `(ContinuousLinearMap.schattenNorm p T) ^ p = Re Tr(|T|^p)` for `p > 0`. -/
theorem schattenNorm_rpow_eq [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    {p : ℝ} (hp : 0 < p) (T : H →L[𝕜] H) :
    (schattenNorm p T) ^ p =
      RCLike.re (LinearMap.trace 𝕜 H (((CFC.abs T) ^ p : H →L[𝕜] H) : H →ₗ[𝕜] H)) := by
  rw [schattenNorm_def]
  exact Real.rpow_inv_rpow (re_trace_rpow_nonneg (CFC.abs_nonneg T) p) hp.ne'

private lemma sum_rpow_le_rpow_sum_univ {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i, f i ^ p ≤ (∑ i, f i) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set S : ℝ := ∑ i, f i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hf i
  rcases eq_or_lt_of_le hS with hS0 | hSpos
  · have hzero : ∀ i ∈ Finset.univ, f i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hf i).mp hS0.symm
    have hlhs : ∑ i, f i ^ p = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [hzero i hi, Real.zero_rpow hp0.ne']
    rw [hlhs, ← hS0, Real.zero_rpow hp0.ne']
  · have hdiv : ∀ i : ι, f i ^ p / S ^ p ≤ f i / S := fun i ↦ by
      rw [← Real.div_rpow (hf i) hS]
      exact Real.rpow_le_self_of_le_one (div_nonneg (hf i) hS)
        (div_le_one_of_le₀ (Finset.single_le_sum (fun j _ ↦ hf j) (Finset.mem_univ i)) hS) hp
    have hsum : (∑ i, f i ^ p) / S ^ p ≤ S / S := by
      rw [Finset.sum_div]
      refine (Finset.sum_le_sum fun i _ ↦ hdiv i).trans_eq ?_
      rw [← Finset.sum_div]
    rw [div_self hSpos.ne', div_le_one (Real.rpow_pos_of_pos hSpos p)] at hsum
    exact hsum

/-- **Trace-power superadditivity / convexity bound.** For any positive operator `0 ≤ P` on a
finite-dimensional `RCLike` Hilbert space and `1 ≤ p`, `Re Tr(P^p) ≤ (Re Tr(P))^p`. -/
theorem re_trace_rpow_le [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    {P : H →L[𝕜] H} (hP : 0 ≤ P) {p : ℝ} (hp : 1 ≤ p) :
    RCLike.re (LinearMap.trace 𝕜 H (((P ^ p : H →L[𝕜] H) : H →ₗ[𝕜] H))) ≤
      (RCLike.re (LinearMap.trace 𝕜 H (P : H →ₗ[𝕜] H))) ^ p := by
  have h1 := re_trace_rpow_eq_sum_eigenvalues hP 1
  rw [CFC.rpow_one P hP] at h1
  rw [re_trace_rpow_eq_sum_eigenvalues hP p, h1]
  simpa using sum_rpow_le_rpow_sum_univ (eigenvalues_nonneg_of_nonneg hP) hp

section RealAlgebraProps
attribute [local instance] realAlgebra realIsScalarTower

/-- Nonnegativity of `ContinuousLinearMap.schattenNorm` for every real exponent `p`. -/
theorem schattenNorm_nonneg (p : ℝ) (T : H →L[𝕜] H) : 0 ≤ schattenNorm p T := by
  rw [schattenNorm]
  exact Real.rpow_nonneg (re_trace_rpow_nonneg (CFC.abs_nonneg T) p) _

/-- **Schatten `p`-norm domination by Schatten `1`-norm.** For `1 ≤ p`,
`T.schattenNorm p ≤ T.schattenNorm 1`. -/
theorem schattenNorm_le_schattenNorm_one (T : H →L[𝕜] H) {p : ℝ} (hp : 1 ≤ p) :
    T.schattenNorm p ≤ T.schattenNorm 1 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set a := RCLike.re (LinearMap.trace 𝕜 H (((CFC.abs T) ^ p : H →L[𝕜] H) : H →ₗ[𝕜] H))
  set b := RCLike.re (LinearMap.trace 𝕜 H ((CFC.abs T : H →L[𝕜] H) : H →ₗ[𝕜] H))
  have ha : 0 ≤ a := re_trace_rpow_nonneg (CFC.abs_nonneg T) p
  have hb : 0 ≤ b := by
    have h1 := re_trace_rpow_nonneg (CFC.abs_nonneg T) 1
    rwa [CFC.rpow_one (CFC.abs T) (CFC.abs_nonneg T)] at h1
  have hrpow : a ^ p⁻¹ ≤ (b ^ p) ^ p⁻¹ :=
    Real.rpow_le_rpow ha (re_trace_rpow_le (CFC.abs_nonneg T) hp) (inv_pos.mpr hp_pos).le
  rw [← Real.rpow_mul hb, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at hrpow
  rw [schattenNorm, schattenNorm, inv_one, CFC.rpow_one (CFC.abs T) (CFC.abs_nonneg T),
    Real.rpow_one]
  exact hrpow

/-- **Bridge to `TauCeti.UnitarilyInvariantSeminorm.schatten`.** For `1 ≤ p < ∞`,
`T.schattenNorm p.toReal` agrees with `TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 H H p` on the
underlying linear map `(T : H →ₗ[𝕜] H)`. -/
theorem schattenNorm_eq_tauCeti_schatten {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (T : H →L[𝕜] H) :
    T.schattenNorm p.toReal =
      TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 H H p (T : H →ₗ[𝕜] H) := by
  let A : H →ₗ[𝕜] H := T
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
  rw [schattenNorm, re_trace_abs_rpow_eq_sum_operatorAbs p.toReal T,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply_of_ne_top p hp A, one_div]
  congr 1
  have hsym := A.isSymmetric_operatorAbs
  have hpos := A.isPositive_operatorAbs
  let e := hsym.eigenvectorBasis rfl
  let μ : Fin (Module.finrank 𝕜 H) → ℝ := hsym.eigenvalues rfl
  have heig : ∀ i, A.operatorAbs (e i) = (μ i : 𝕜) • e i := hsym.apply_eigenvectorBasis rfl
  have hee : ∀ i, ⟪e i, e i⟫_𝕜 = 1 := fun i ↦ by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; norm_num
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i ↦ by
    have h := hpos.re_inner_nonneg_left (e i)
    rwa [heig i, inner_smul_left, RCLike.conj_ofReal, hee i, mul_one, RCLike.ofReal_re] at h
  have hanti : Antitone fun i ↦ μ i ^ 2 := fun _ _ hij ↦
    pow_le_pow_left₀ (hμ_nonneg _) (hsym.eigenvalues_antitone rfl hij) 2
  have hgram : ∀ i, (LinearMap.adjoint A.operatorAbs ∘ₗ A.operatorAbs) (e i) =
      ((μ i ^ 2 : ℝ) : 𝕜) • e i := fun i ↦ by
    rw [LinearMap.comp_apply, heig i, map_smul, hpos.adjoint_eq, heig i, smul_smul,
      ← RCLike.ofReal_mul, sq]
  have hsing : ∀ i : Fin (Module.finrank 𝕜 H), A.singularValues i = μ i := fun i ↦ by
    have hsq := A.operatorAbs.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hanti hgram i
    rw [A.singularValues_operatorAbs] at hsq
    exact (sq_eq_sq₀ (A.singularValues_nonneg _) (hμ_nonneg i)).mp hsq
  rw [← A.sum_fin_singularValues (· ^ p.toReal) (Real.zero_rpow hp0.ne')]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hsing i]

end RealAlgebraProps

/-- Triangle inequality for `ContinuousLinearMap.schattenNorm` in the norm regime `1 ≤ p`. -/
theorem schattenNorm_add_le {p : ℝ} (hp : 1 ≤ p) (S T : H →L[𝕜] H) :
    (S + T).schattenNorm p ≤ S.schattenNorm p + T.schattenNorm p := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_le_one.trans hp)
  have h (X : H →L[𝕜] H) :=
    htoReal ▸ schattenNorm_eq_tauCeti_schatten (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top X
  rw [h (S + T), h S, h T, ContinuousLinearMap.toLinearMap_add]
  exact map_add_le_add _ _ _

end SchattenNorm
end ContinuousLinearMap
end
