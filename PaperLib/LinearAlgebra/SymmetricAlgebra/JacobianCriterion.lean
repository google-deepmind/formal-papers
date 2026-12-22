module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.Jacobian

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation

/-!
# Jacobian Criterion for Algebraic Independence in Symmetric Algebras

For `SymmetricAlgebra R M` over an integral domain `R`, this module develops product nonvanishing
and evaluation separation, the characteristic-zero Jacobian criterion for algebraic independence,
the transcendence-degree dimension bound, the passage from a nonvanishing Jacobian determinant to
linearly independent evaluated differentials, and concrete witnesses.

## Main declarations

* `SymmetricAlgebra.mul_ne_zero`, `SymmetricAlgebra.exists_lift_ne_zero_of_ne_zero`
* `SymmetricAlgebra.exists_pderiv_coord_matrix_det_ne_zero_of_algebraicIndependent`,
  `SymmetricAlgebra.exists_pderiv_matrix_det_ne_zero_of_algebraicIndependent`,
  `SymmetricAlgebra.card_le_finrank_of_algebraicIndependent`
* `SymmetricAlgebra.exists_lift_pderiv_matrix_det_ne_zero`,
  `SymmetricAlgebra.linearIndependent_eval_pderiv_of_lift_det_ne_zero`,
  `SymmetricAlgebra.linearIndependent_eval_diff_of_lift_det_ne_zero`,
  `SymmetricAlgebra.exists_lift_linearIndependent_eval_pderiv_of_det_ne_zero`,
  `SymmetricAlgebra.linearIndependent_dual_of_pderiv_det_ne_zero`,
  `SymmetricAlgebra.exists_lift_linearIndependent_of_algebraicIndependent`,
  `SymmetricAlgebra.algebraicIndependent_eval_iff`
* `SymmetricAlgebra.algebraicIndependent_piBasisFun_finTwo_rat`,
  `SymmetricAlgebra.jacobian_piBasisFun_finTwo_rat`,
  `SymmetricAlgebra.not_algebraicIndependent_depPair_finTwo_rat`,
  `SymmetricAlgebra.det_pderiv_depPair_finTwo_rat_eq_zero`,
  `SymmetricAlgebra.algebraicIndependent_sq_finOne_zmodTwo`,
  `SymmetricAlgebra.det_pderiv_sq_finOne_zmodTwo_eq_zero`

## References

* I. K. Kozlov, *A note on Jordan-Kronecker invariants of semi-direct sums of sl(n) with a
  commutative ideal*, arXiv:2409.04454 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SymmetricAlgebra

open TauCeti.SymmetricAlgebra

/-! ### 1. Domain product nonvanishing and evaluation separation -/

section DomainAndEval

/-- Over an integral domain `R` and a free `R`-module `M`, the product of two nonzero elements of
`SymmetricAlgebra R M` is nonzero. -/
theorem mul_ne_zero {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.Free R M] {p q : SymmetricAlgebra R M} (hp : p ≠ 0) (hq : q ≠ 0) :
    p * q ≠ 0 := by
  let e := equivMvPolynomial (Module.Free.chooseBasis R M)
  have hep : e p ≠ 0 := (map_ne_zero_iff e e.injective).2 hp
  have heq : e q ≠ 0 := (map_ne_zero_iff e e.injective).2 hq
  intro hpq
  exact _root_.mul_ne_zero hep heq (by rw [← map_mul, hpq, map_zero])

/-- Over an infinite integral domain `R` and a free `R`-module `M`, every nonzero element of
`SymmetricAlgebra R M` is nonzero after evaluating at some linear functional
`f : Module.Dual R M`. -/
theorem exists_lift_ne_zero_of_ne_zero {R M : Type*} [CommRing R] [IsDomain R] [Infinite R]
    [AddCommGroup M] [Module R M] [Module.Free R M] {p : SymmetricAlgebra R M} (hp : p ≠ 0) :
    ∃ f : Module.Dual R M, lift f p ≠ 0 := by
  by_contra! h
  exact hp <| TauCeti.SymmetricAlgebra.eq_of_forall_lift_apply_eq fun f ↦ by rw [h f, map_zero]

end DomainAndEval

/-! ### 2. The Jacobian criterion for algebraic independence in characteristic zero -/

section JacobianCriterion

private theorem algebra_isAlgebraic_adjoin_of_subset_range_X {K ι : Type*} [Field K]
    (s : Set (MvPolynomial ι K)) :
    Algebra.IsAlgebraic
      (Algebra.adjoin K (s ∪ Set.range (MvPolynomial.X (R := K) (σ := ι))))
      (MvPolynomial ι K) := by
  have htop :
      Algebra.adjoin K (s ∪ Set.range (MvPolynomial.X (R := K) (σ := ι))) = ⊤ := by
    rw [← top_le_iff, ← MvPolynomial.adjoin_range_X]
    exact Algebra.adjoin_mono Set.subset_union_right
  refine ⟨fun a ↦ ?_⟩
  have ha : a ∈ Algebra.adjoin K (s ∪ Set.range (MvPolynomial.X (R := K) (σ := ι))) := by
    rw [htop]
    trivial
  simpa using isAlgebraic_algebraMap (R := Algebra.adjoin K
    (s ∪ Set.range (MvPolynomial.X (R := K) (σ := ι)))) (A := MvPolynomial ι K) ⟨a, ha⟩

/-- **Jacobian criterion (coordinate form).** Over a field `K` of characteristic zero, if `b` is a
finite basis of `M` indexed by `ι` and `f : n → SymmetricAlgebra K M` is `K`-algebraically
independent, then there exists an injection `τ : n ↪ ι` such that the `n × n` Jacobian matrix
`(∂(f i)/∂(b (τ j)))` has nonzero determinant. -/
theorem exists_pderiv_coord_matrix_det_ne_zero_of_algebraicIndependent
    {K M ι n : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    [Finite ι] (b : Module.Basis ι K M) [Fintype n] [DecidableEq n]
    {f : n → SymmetricAlgebra K M} (hf : AlgebraicIndependent K f) :
    ∃ τ : n ↪ ι, (Matrix.of fun i j ↦ pderiv (b.coord (τ j)) (f i)).det ≠ 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : SymmetricAlgebra K M ≃ₐ[K] MvPolynomial ι K := equivMvPolynomial b
  let g : n → MvPolynomial ι K := e ∘ f
  have hg : AlgebraicIndependent K g := (e.toAlgHom.algebraicIndependent_iff e.injective).2 hf
  let s : Set (MvPolynomial ι K) := Set.range g
  let t : Set (MvPolynomial ι K) := s ∪ Set.range (MvPolynomial.X (R := K) (σ := ι))
  have : Algebra.IsAlgebraic (Algebra.adjoin K t) (MvPolynomial ι K) :=
    algebra_isAlgebraic_adjoin_of_subset_range_X s
  obtain ⟨u, hsu, hut, hu⟩ :=
    exists_isTranscendenceBasis_between (R := K) s t Set.subset_union_left hg.coe_range
  let J : Finset ι := Finset.univ.filter fun j : ι ↦ MvPolynomial.X (R := K) j ∈ u \ s
  have hX_inj : Function.Injective (MvPolynomial.X (R := K) (σ := ι)) := MvPolynomial.X_injective
  let he_n : n ≃ s := Equiv.ofInjective g hg.injective
  let he_J : ↥J ≃ ↥(u \ s) :=
    { toFun := fun j ↦ ⟨MvPolynomial.X j.val, (Finset.mem_filter.mp j.property).2⟩
      invFun := fun x ↦
        let hx_X : x.val ∈ Set.range (MvPolynomial.X (R := K) (σ := ι)) :=
          (hut x.property.1).resolve_left x.property.2
        ⟨Classical.choose hx_X,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose_spec hx_X).symm ▸ x.property⟩⟩
      left_inv := fun j ↦ Subtype.ext <| hX_inj <|
        Classical.choose_spec ((hut (Finset.mem_filter.mp j.property).2.1).resolve_left
          (Finset.mem_filter.mp j.property).2.2)
      right_inv := fun x ↦ Subtype.ext <|
        Classical.choose_spec ((hut x.property.1).resolve_left x.property.2) }
  let he_u : n ⊕ ↥J ≃ u :=
    { toFun := Sum.elim (fun i ↦ ⟨g i, hsu ⟨i, rfl⟩⟩) fun j ↦ ⟨(he_J j).val, (he_J j).property.1⟩
      invFun := fun x ↦
        if hx : x.val ∈ s then Sum.inl (he_n.symm ⟨x.val, hx⟩)
        else Sum.inr (he_J.symm ⟨x.val, x.property, hx⟩)
      left_inv := fun x ↦ by
        cases x with
        | inl i =>
          simp only [Sum.elim_inl, show g i ∈ s from ⟨i, rfl⟩, ↓reduceDIte]
          exact congrArg Sum.inl (he_n.symm_apply_apply i)
        | inr j =>
          simp only [Sum.elim_inr, (he_J j).property.2, ↓reduceDIte]
          exact congrArg Sum.inr (he_J.symm_apply_apply j)
      right_inv := fun x ↦ by
        by_cases hx : x.val ∈ s
        · apply Subtype.ext
          simp only [hx, ↓reduceDIte, Sum.elim_inl]
          exact congrArg Subtype.val (he_n.apply_symm_apply ⟨x.val, hx⟩)
        · exact Subtype.ext <| by simp [hx] }
  let : Fintype u := Fintype.ofEquiv (n ⊕ ↥J) he_u
  have hcard_u : Fintype.card u = Fintype.card ι := by
    simpa [Cardinal.mk_fintype, Cardinal.lift_natCast] using
      hu.lift_cardinalMk_eq (IsTranscendenceBasis.mvPolynomial ι K)
  have hcard_sum : Fintype.card n + J.card = Fintype.card ι := by
    rw [← Fintype.card_coe J, ← Fintype.card_sum, Fintype.card_congr he_u, hcard_u]
  let e_compl : n ≃ ↥(Jᶜ) := Fintype.equivOfCardEq <| by
    rw [Fintype.card_coe, Finset.card_compl]; omega
  let τ : n ↪ ι := ⟨fun i ↦ (e_compl i).val, fun _ _ h ↦ e_compl.injective (Subtype.ext h)⟩
  have hτ_mem : ∀ i, τ i ∉ J := fun i ↦ Finset.mem_compl.mp (e_compl i).property
  have hσ_inj : Function.Injective (Sum.elim τ (Subtype.val : ↥J → ι)) := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · exact congrArg Sum.inl (τ.injective h)
    · dsimp only [Sum.elim_inl, Sum.elim_inr] at h; exact absurd (h ▸ j₂.property) (hτ_mem i₁)
    · dsimp only [Sum.elim_inl, Sum.elim_inr] at h; exact absurd (h.symm ▸ j₁.property) (hτ_mem i₂)
    · exact congrArg Sum.inr (Subtype.ext h)
  let σ : n ⊕ ↥J ≃ ι := Equiv.ofBijective _ <|
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨hσ_inj, by rw [Fintype.card_sum, Fintype.card_coe, hcard_sum]⟩
  let h_fam : n ⊕ ↥J → SymmetricAlgebra K M := Sum.elim f fun j ↦ SymmetricAlgebra.ι K M (b j.val)
  have h_fam_eq : ∀ x, (e ∘ h_fam) x = (he_u x).val := fun x ↦ by
    cases x with | inl i => rfl | inr j => simp [h_fam, e, he_u, he_J]
  have h_range : Set.range (e ∘ h_fam) = Set.range ((↑) : u → MvPolynomial ι K) := by
    rw [Subtype.range_coe]
    exact Set.ext fun y ↦ ⟨fun ⟨x, hx⟩ ↦ hx ▸ h_fam_eq x ▸ (he_u x).property,
      fun hy ↦ ⟨he_u.symm ⟨y, hy⟩, by rw [h_fam_eq, he_u.apply_symm_apply]⟩⟩
  have halg_S : ∀ k : ι,
      IsAlgebraic (Algebra.adjoin K (Set.range h_fam)) (SymmetricAlgebra.ι K M (b k)) := by
    let S₁ := Algebra.adjoin K (Set.range h_fam)
    let S₂ := Algebra.adjoin K (Set.range (e ∘ h_fam))
    have hmap : S₂.map e.symm.toAlgHom = S₁ := by
      rw [AlgHom.map_adjoin, ← Set.range_comp]
      congr 1
      ext x
      simp [Function.comp_apply]
    have hmem : ∀ x : S₂, e.symm x.val ∈ S₁ := fun x ↦ hmap ▸ ⟨x.val, x.property, rfl⟩
    let ψ : S₂ →ₐ[K] S₁ := (e.symm.toAlgHom.comp S₂.val).codRestrict S₁ fun x ↦ hmem x
    have hψ_inj : Function.Injective ψ := fun x y hxy ↦
      Subtype.ext (e.symm.injective (congrArg Subtype.val hxy))
    intro k
    have hk2 : IsAlgebraic S₂ (MvPolynomial.X (R := K) k) := by
      have : Algebra.IsAlgebraic S₂ (MvPolynomial ι K) := by
        change Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (e ∘ h_fam))) (MvPolynomial ι K)
        rw [h_range]; exact hu.isAlgebraic
      exact this.isAlgebraic (MvPolynomial.X k)
    simpa [e] using hk2.ringHom_of_comp_eq ψ.toRingHom e.symm.toRingHom hψ_inj rfl
  have hjac : jacobian (b.reindex σ.symm) h_fam ≠ 0 :=
    jacobian_ne_zero (b.reindex σ.symm) fun x ↦ by
      simpa [Module.Basis.reindex_apply] using halg_S (σ x)
  have hcoord : ∀ y, (b.reindex σ.symm).coord y = b.coord (σ y) := fun y ↦ by ext x; simp
  have hmat : jacobianMatrix (b.reindex σ.symm) h_fam =
      Matrix.fromBlocks (Matrix.of fun i j ↦ pderiv (b.coord (τ j)) (f i))
        (Matrix.of fun i (j : ↥J) ↦ pderiv (b.coord j.val) (f i)) 0
        (1 : Matrix ↥J ↥J (SymmetricAlgebra K M)) := by
    ext row col
    rcases row with i | i <;> rcases col with j | j
    · rw [jacobianMatrix_apply, hcoord]; rfl
    · rw [jacobianMatrix_apply, hcoord]; rfl
    · have hne : τ j ≠ i.val := fun h ↦ hτ_mem j (h.symm ▸ i.property)
      rw [jacobianMatrix_apply, hcoord]; dsimp [h_fam, σ]
      rw [pderiv_ι, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hne, map_zero]
    · rw [jacobianMatrix_apply, hcoord]; dsimp [h_fam, σ]
      rw [pderiv_ι, b.coord_apply, b.repr_self]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : j.val ≠ i.val := fun h ↦ hij (Subtype.ext h.symm)
        simp [Finsupp.single_eq_of_ne hne, hij]
  rw [jacobian_def, hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at hjac
  exact ⟨τ, hjac⟩

/-- **Jacobian criterion (basis-free dual-functional form).** Over a finite-dimensional vector
space `M` over a field `K` of characteristic zero, any finite `K`-algebraically independent family
`f : n → SymmetricAlgebra K M` admits linear functionals `φ : n → Module.Dual K M` such that
`(Matrix.of fun i j ↦ pderiv (φ j) (f i)).det ≠ 0`. -/
theorem exists_pderiv_matrix_det_ne_zero_of_algebraicIndependent
    {K M n : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [Fintype n] [DecidableEq n]
    {f : n → SymmetricAlgebra K M} (hf : AlgebraicIndependent K f) :
    ∃ φ : n → Module.Dual K M, (Matrix.of fun i j ↦ pderiv (φ j) (f i)).det ≠ 0 := by
  let b := Module.finBasis K M
  obtain ⟨τ, hτ⟩ := exists_pderiv_coord_matrix_det_ne_zero_of_algebraicIndependent b hf
  exact ⟨fun j ↦ b.coord (τ j), hτ⟩

/-- **Transcendence-degree dimension bound.** Over any field `K` and finite-dimensional `K`-vector
space `M`, every finite `K`-algebraically independent family `f : n → SymmetricAlgebra K M` has
cardinality at most `Module.finrank K M`. -/
theorem card_le_finrank_of_algebraicIndependent
    {K M n : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [Fintype n]
    {f : n → SymmetricAlgebra K M} (hf : AlgebraicIndependent K f) :
    Fintype.card n ≤ Module.finrank K M := by
  let e := equivMvPolynomial (Module.finBasis K M)
  have h := ((e.toAlgHom.algebraicIndependent_iff e.injective).2 hf).lift_cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at h
  simpa [Cardinal.mk_fintype, Cardinal.lift_natCast] using h

end JacobianCriterion

/-! ### 3. Linear independence of evaluations from nonvanishing Jacobian determinant -/

section EvaluationLinearIndependence

/-- If the symbolic Jacobian matrix `(pderiv (φ j) (f i))` has nonzero determinant over an
infinite integral domain `R` and free `R`-module `M`, then there exists an evaluation functional
`ψ : Module.Dual R M` where the evaluated matrix `(lift ψ (pderiv (φ j) (f i)))` has nonzero
determinant. -/
theorem exists_lift_pderiv_matrix_det_ne_zero
    {R M n : Type*} [CommRing R] [IsDomain R] [Infinite R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Fintype n] [DecidableEq n]
    {φ : n → Module.Dual R M} {f : n → SymmetricAlgebra R M}
    (hdet : (Matrix.of fun i j ↦ pderiv (φ j) (f i)).det ≠ 0) :
    ∃ ψ : Module.Dual R M, (Matrix.of fun i j ↦ lift ψ (pderiv (φ j) (f i))).det ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := exists_lift_ne_zero_of_ne_zero hdet
  refine ⟨ψ, ?_⟩
  have hmap : (Matrix.of fun i j ↦ lift ψ (pderiv (φ j) (f i))).det =
      lift ψ (Matrix.of fun i j ↦ pderiv (φ j) (f i)).det := by
    rw [AlgHom.map_det]; rfl
  exact hmap ▸ hψ

/-- At an evaluation functional `ψ : Module.Dual R M` where the evaluated Jacobian matrix has
nonzero determinant, the rows `fun i j ↦ lift ψ (pderiv (φ j) (f i))` are `R`-linearly
independent. -/
theorem linearIndependent_eval_pderiv_of_lift_det_ne_zero
    {R M n : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Fintype n] [DecidableEq n]
    {φ : n → Module.Dual R M} {f : n → SymmetricAlgebra R M} {ψ : Module.Dual R M}
    (hdet : (Matrix.of fun i j ↦ lift ψ (pderiv (φ j) (f i))).det ≠ 0) :
    LinearIndependent R fun i (j : n) ↦ lift ψ (pderiv (φ j) (f i)) :=
  Matrix.linearIndependent_rows_of_det_ne_zero hdet

/-- At an evaluation functional `ψ : Module.Dual R M` where the evaluated Jacobian matrix has
nonzero determinant, the evaluated differentials `v ↦ lift ψ (pderiv v (f i))` are `R`-linearly
independent as functionals `Module.Dual R M → R`. -/
theorem linearIndependent_eval_diff_of_lift_det_ne_zero
    {R M n : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Fintype n] [DecidableEq n]
    {φ : n → Module.Dual R M} {f : n → SymmetricAlgebra R M} {ψ : Module.Dual R M}
    (hdet : (Matrix.of fun i j ↦ lift ψ (pderiv (φ j) (f i))).det ≠ 0) :
    LinearIndependent R fun i (v : Module.Dual R M) ↦ lift ψ (pderiv v (f i)) := by
  let ev : (Module.Dual R M → R) →ₗ[R] (n → R) :=
    { toFun := fun L j ↦ L (φ j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (linearIndependent_eval_pderiv_of_lift_det_ne_zero hdet).of_comp ev

/-- If `(Matrix.of fun i j ↦ pderiv (φ j) (f i)).det ≠ 0` over an infinite integral domain `R` and
free `R`-module `M`, there exists an evaluation functional `ψ : Module.Dual R M` at which the
evaluated Jacobian rows `fun i j ↦ lift ψ (pderiv (φ j) (f i))` are `R`-linearly independent. -/
theorem exists_lift_linearIndependent_eval_pderiv_of_det_ne_zero
    {R M n : Type*} [CommRing R] [IsDomain R] [Infinite R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Fintype n] [DecidableEq n]
    {φ : n → Module.Dual R M} {f : n → SymmetricAlgebra R M}
    (hdet : (Matrix.of fun i j ↦ pderiv (φ j) (f i)).det ≠ 0) :
    ∃ ψ : Module.Dual R M,
      LinearIndependent R fun i (j : n) ↦ lift ψ (pderiv (φ j) (f i)) := by
  obtain ⟨ψ, hψ⟩ := exists_lift_pderiv_matrix_det_ne_zero hdet
  exact ⟨ψ, linearIndependent_eval_pderiv_of_lift_det_ne_zero hψ⟩

/-- If `(Matrix.of fun i j ↦ pderiv (φ j) (f i)).det ≠ 0` over an integral domain `R` and free
`R`-module `M`, then the linear functionals `φ : n → Module.Dual R M` are `R`-linearly
independent. -/
theorem linearIndependent_dual_of_pderiv_det_ne_zero
    {R M n : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Fintype n] [DecidableEq n]
    {φ : n → Module.Dual R M} {f : n → SymmetricAlgebra R M}
    (hdet : (Matrix.of fun i j ↦ pderiv (φ j) (f i)).det ≠ 0) :
    LinearIndependent R φ := by
  let e := equivMvPolynomial (Module.Free.chooseBasis R M)
  have hedet : (e.toAlgHom.mapMatrix (Matrix.of fun i j ↦ pderiv (φ j) (f i))).det ≠ 0 := by
    rw [← AlgHom.map_det]
    exact (map_ne_zero_iff e e.injective).2 hdet
  have hinj : Function.Injective fun r : R ↦
      r • (1 : MvPolynomial (Module.Free.ChooseBasisIndex R M) R) := fun r₁ r₂ h ↦
    MvPolynomial.C_injective (σ := Module.Free.ChooseBasisIndex R M) (R := R)
      (by simpa [Algebra.algebraMap_eq_smul_one] using h)
  have hcols := (Matrix.linearIndependent_cols_of_det_ne_zero hedet).restrict_scalars hinj
  let Ψ : Module.Dual R M →ₗ[R] (n → MvPolynomial (Module.Free.ChooseBasisIndex R M) R) :=
    { toFun := fun v i ↦ e (pderiv v (f i))
      map_add' := fun u v ↦ by ext i; simp [map_add]
      map_smul' := fun r v ↦ by ext i; simp [map_smul] }
  exact hcols.of_comp Ψ

/-- Combining the Jacobian criterion with evaluation separation: for any finite `K`-algebraically
independent family `f : n → SymmetricAlgebra K M` on a finite-dimensional vector space `M` over a
characteristic-zero field `K`, there exists a point `ψ : Module.Dual K M` where the evaluated
differentials `v ↦ lift ψ (pderiv v (f i))` are `K`-linearly independent. -/
theorem exists_lift_linearIndependent_of_algebraicIndependent
    {K M n : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [Finite n]
    {f : n → SymmetricAlgebra K M} (hf : AlgebraicIndependent K f) :
    ∃ ψ : Module.Dual K M,
      LinearIndependent K fun i (v : Module.Dual K M) ↦ lift ψ (pderiv v (f i)) := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  obtain ⟨φ, hφ⟩ := exists_pderiv_matrix_det_ne_zero_of_algebraicIndependent hf
  obtain ⟨ψ, hψ⟩ := exists_lift_pderiv_matrix_det_ne_zero hφ
  exact ⟨ψ, linearIndependent_eval_diff_of_lift_det_ne_zero hψ⟩

/-- Over an infinite integral domain `R` and free `R`-module `M`, a family `f` in
`SymmetricAlgebra R M` is `R`-algebraically independent if and only if its polynomial evaluation
functions `ψ ↦ lift ψ (f i)` on `Module.Dual R M` are `R`-algebraically independent. -/
theorem algebraicIndependent_eval_iff
    {R M n : Type*} [CommRing R] [IsDomain R] [Infinite R] [AddCommGroup M] [Module R M]
    [Module.Free R M] {f : n → SymmetricAlgebra R M} :
    AlgebraicIndependent R (fun i (ψ : Module.Dual R M) ↦ lift ψ (f i)) ↔
      AlgebraicIndependent R f := by
  let ev : SymmetricAlgebra R M →ₐ[R] (Module.Dual R M → R) :=
    { toFun := fun p ψ ↦ lift ψ p
      map_one' := by ext ψ; simp
      map_mul' := fun p q ↦ by ext ψ; simp
      map_zero' := by ext ψ; simp
      map_add' := fun p q ↦ by ext ψ; simp
      commutes' := fun r ↦ by ext ψ; simp }
  have hev_inj : Function.Injective ev := fun p q h ↦
    TauCeti.SymmetricAlgebra.eq_of_forall_lift_apply_eq fun ψ ↦ congrFun h ψ
  exact ev.algebraicIndependent_iff hev_inj

end EvaluationLinearIndependence

/-! ### 4. Concrete benchmarks and sharpness witnesses -/

section Witnesses

/-- Standard basis generators `fun i ↦ ι ℚ (Fin 2 → ℚ) (Pi.single i 1)` are `ℚ`-algebraically
independent in `SymmetricAlgebra ℚ (Fin 2 → ℚ)`. -/
theorem algebraicIndependent_piBasisFun_finTwo_rat :
    AlgebraicIndependent ℚ fun i : Fin 2 ↦ SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single i 1) := by
  let b := Pi.basisFun ℚ (Fin 2)
  let e := equivMvPolynomial b
  have hcomp : (e.toAlgHom ∘ fun i : Fin 2 ↦ SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single i 1)) =
      MvPolynomial.X := funext fun i ↦ by
    change e (SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single i 1)) = MvPolynomial.X i
    rw [← Pi.basisFun_apply ℚ (Fin 2) i, equivMvPolynomial_ι_apply b i]
  exact (e.toAlgHom.algebraicIndependent_iff e.injective).mp
    (hcomp ▸ MvPolynomial.algebraicIndependent_X (Fin 2) ℚ)

/-- On `Fin 2 → ℚ`, the Jacobian of the standard basis generators equals `1`
(hence is nonzero). -/
theorem jacobian_piBasisFun_finTwo_rat :
    jacobian (Pi.basisFun ℚ (Fin 2))
      (fun i : Fin 2 ↦ SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single i 1)) = 1 ∧
    jacobian (Pi.basisFun ℚ (Fin 2))
      (fun i : Fin 2 ↦ SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single i 1)) ≠ 0 := by
  have hmat : jacobianMatrix (Pi.basisFun ℚ (Fin 2))
      (fun i : Fin 2 ↦ SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single i 1)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pderiv_ι, Module.Basis.coord_apply, Pi.basisFun_repr]
  rw [jacobian_def, hmat, Matrix.det_one]
  exact ⟨rfl, one_ne_zero⟩

/-- On `Fin 2 → ℚ`, the pair `![ι ℚ _ e₁, (ι ℚ _ e₁) ^ 2]` (where `e₁ = Pi.single 1 1`) is not
`ℚ`-algebraically independent. -/
theorem not_algebraicIndependent_depPair_finTwo_rat :
    ¬ AlgebraicIndependent ℚ
      ![SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single 1 1),
        (SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single 1 1)) ^ 2] := by
  let x₁ : SymmetricAlgebra ℚ (Fin 2 → ℚ) := SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single 1 1)
  let P : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1
  intro h
  have hP0 : MvPolynomial.aeval ![x₁, x₁ ^ 2] P = 0 := by simp [P, x₁]
  have hev := congrArg (MvPolynomial.eval ![0, 1]) ((algebraicIndependent_iff.mp h) P hP0)
  simp [P] at hev

/-- On `Fin 2 → ℚ`, the Jacobian determinant of the algebraically dependent pair `![x₁, x₁ ^ 2]`
vanishes for every pair of linear functionals `φ : Fin 2 → Module.Dual ℚ (Fin 2 → ℚ)`. -/
theorem det_pderiv_depPair_finTwo_rat_eq_zero (φ : Fin 2 → Module.Dual ℚ (Fin 2 → ℚ)) :
    (Matrix.of fun i j ↦ pderiv (φ j)
      (![SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single 1 1),
        (SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single 1 1)) ^ 2] i)).det = 0 := by
  rw [Matrix.det_fin_two]; simp [pderiv_ι, Derivation.leibniz_pow]; ring

/-- Characteristic-`2` sharpness witness: over `ZMod 2`, the singleton family `fun _ : Fin 1 ↦
(ι (ZMod 2) (Fin 1 → ZMod 2) (Pi.single 0 1)) ^ 2` is `(ZMod 2)`-algebraically independent. -/
theorem algebraicIndependent_sq_finOne_zmodTwo :
    AlgebraicIndependent (ZMod 2)
      fun _ : Fin 1 ↦ (SymmetricAlgebra.ι (ZMod 2) (Fin 1 → ZMod 2) (Pi.single 0 1)) ^ 2 := by
  have : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
  let b := Pi.basisFun (ZMod 2) (Fin 1)
  let e := equivMvPolynomial b
  have hcomp : (e.toAlgHom ∘ fun _ : Fin 1 ↦
      (SymmetricAlgebra.ι (ZMod 2) (Fin 1 → ZMod 2) (Pi.single 0 1)) ^ 2) =
      fun _ : Fin 1 ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2 := funext fun _ ↦ by
    change e ((SymmetricAlgebra.ι (ZMod 2) (Fin 1 → ZMod 2) (Pi.single 0 1)) ^ 2) = _
    rw [map_pow, ← Pi.basisFun_apply (ZMod 2) (Fin 1) 0, equivMvPolynomial_ι_apply b 0]
  refine (e.toAlgHom.algebraicIndependent_iff e.injective).mp ?_
  rw [hcomp, algebraicIndependent_iff]
  intro p hp
  let u := MvPolynomial.uniqueAlgEquiv (ZMod 2) (Fin 1)
  have hcomp_eval : (u.toAlgHom.comp (MvPolynomial.aeval
      (fun _ : Fin 1 ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2))) =
      (Polynomial.aeval (Polynomial.X ^ 2 : Polynomial (ZMod 2))).comp u.toAlgHom := by
    ext i; simp [u]
  have hp' : (u p).comp (Polynomial.X ^ 2 : Polynomial (ZMod 2)) = 0 := by
    rw [Polynomial.comp_eq_aeval]
    have hp_eq := congrArg u hp
    change (u.toAlgHom.comp (MvPolynomial.aeval
      (fun _ : Fin 1 ↦ (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2))) p = 0 at hp_eq
    rwa [hcomp_eval, AlgHom.comp_apply] at hp_eq
  rcases Polynomial.comp_eq_zero_iff.mp hp' with hup | ⟨_, hC⟩
  · exact u.injective (hup.trans (map_zero u).symm)
  · have hdeg := congrArg Polynomial.natDegree hC; simp at hdeg

/-- Characteristic-`2` sharpness witness: although `fun _ : Fin 1 ↦ (ι (ZMod 2) _ (Pi.single 0 1))
^ 2` is `(ZMod 2)`-algebraically independent, its Jacobian determinant vanishes for every
`φ : Fin 1 → Module.Dual (ZMod 2) (Fin 1 → ZMod 2)`. -/
theorem det_pderiv_sq_finOne_zmodTwo_eq_zero
    (φ : Fin 1 → Module.Dual (ZMod 2) (Fin 1 → ZMod 2)) :
    (Matrix.of fun i j ↦ pderiv (φ j)
      ((fun _ : Fin 1 ↦
        (SymmetricAlgebra.ι (ZMod 2) (Fin 1 → ZMod 2) (Pi.single 0 1)) ^ 2) i)).det = 0 := by
  rw [Matrix.det_unique]
  simp only [Matrix.of_apply, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_smul]

end Witnesses

end SymmetricAlgebra
