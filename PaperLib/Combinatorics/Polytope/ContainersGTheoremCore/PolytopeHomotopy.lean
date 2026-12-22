module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.PolytopeAlgebraFlips
import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Normal Perturbation and Homotopy Invariance for Polytope Algebras

This module establishes the general-position normal perturbation and homotopy-invariance machinery
needed for the McMullen (1993) / Timorin (1999) flip-connectivity proof of the Hard Lefschetz
theorem and Hodge--Riemann bilinear relations for compact simple $n$-polytopes, strictly under
standard Lean axioms.

## Main results

- `Convex.SimplePolytopeType.GenPosNormals`: general position of facet outer normals (every
  $n$-subset is linearly independent).
- `Convex.SimplePolytopeType.satisfiesHodgeRiemann_of_equiv`: invariance of the Hodge--Riemann
  relations under facet reindexing.
- `Convex.SimplePolytopeType.eventually_in_cone_of_normal_cont`: local stability of the chamber
  cone under continuous perturbations of the facet normals.
- `Convex.SimplePolytopeType.exists_normal_homotopy_to_genPos`: continuous normal homotopy from any
  compact simple $n$-polytope type ($n \ge 2$) to one with normals in general position.
- `Convex.SimplePolytopeType.satisfiesHodgeRiemann_iff_of_normal_homotopy`: signature-continuity
  invariance of the Hodge--Riemann relations along a normal homotopy with Hard Lefschetz.
-/

public section

open scoped RealInnerProductSpace Pointwise
open MeasureTheory

namespace PaperLib.Convex
open PaperLib _root_.Convex

namespace SimplePolytopeType
open _root_.Convex.SimplePolytopeType
/-! ### Section 1: General-Position Normals, Linear-Algebra Helpers, and Facet Reindexing -/

/-- A family of `N` outer normal vectors in `ℝⁿ` is in **general position** if every `n`-element
subfamily is linearly independent. -/
@[expose] def GenPosNormals {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ I : Finset (Fin N), I.card = n → LinearIndependent ℝ (fun i : I ↦ u i.val)

/-- Definitional unfolding lemma for `GenPosNormals`. -/
theorem genPosNormals_def {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n)) :
    GenPosNormals u =
      (∀ I : Finset (Fin N), I.card = n → LinearIndependent ℝ (fun i : I ↦ u i.val)) :=
  rfl

/-- Characterization of `GenPosNormals`. -/
theorem genPosNormals_iff {n N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin n)) :
    GenPosNormals u ↔
      ∀ I : Finset (Fin N), I.card = n → LinearIndependent ℝ (fun i : I ↦ u i.val) :=
  Iff.rfl

private lemma det_ne_zero_of_linIndep_rows {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hli : LinearIndependent ℝ (fun r : Fin n ↦ A r)) : A.det ≠ 0 := by
  have hinj : Function.Injective A.transpose.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hsum : ∑ r : Fin n, v r • A r = 0 := by
      ext c
      have hc := congr_fun (LinearMap.mem_ker.mp hv) c
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.zero_apply] at hc
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hc
    exact funext fun r ↦ (Fintype.linearIndependent_iff.mp hli v hsum) r
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofBijective A.transpose.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let B : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hmul : A.transpose * B = 1 := by
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext; intro x; ext c
    have h1 : (A.transpose.mulVecLin (e.symm x)) c = x c := congr_fun (e.apply_symm_apply x) c
    simpa [B, Matrix.mulVecLin_mul, Matrix.mulVecLin_one, Matrix.mulVecLin_apply,
      Matrix.mulVec_transpose] using h1
  have hdet1 : A.det * B.det = 1 := by
    rw [← Matrix.det_transpose, ← Matrix.det_mul, hmul, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet1

private lemma continuousAt_matrix_det {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {s₀ : ℝ}
    (hA : ∀ r c, ContinuousAt (fun s ↦ A s r c) s₀) :
    ContinuousAt (fun s ↦ (A s).det) s₀ := by
  have h : (fun s ↦ (A s).det) =
      fun s ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin n, A s (σ r) r := by
    ext s; simp [Matrix.det_apply']
  rw [h]; fun_prop

private lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) (F : ι → X → ℝ) (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun x ↦ s.sup' hs fun i ↦ F i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    by_cases hs' : s.Nonempty
    · have heq : (fun x ↦ (insert a s).sup' (Finset.insert_nonempty a s) fun i ↦ F i x) =
          fun x ↦ max (F a x) (s.sup' hs' fun i ↦ F i x) := by
        ext x; exact Finset.sup'_insert hs' _
      rw [heq]
      exact (hF a (Finset.mem_insert_self _ _)).max
        (ih hs' fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      subst hse; simpa using hF a (Finset.mem_insert_self _ _)

private lemma finiteDimensional_homogeneousSubmodule (N k : ℕ) :
    FiniteDimensional ℝ (MvPolynomial.homogeneousSubmodule (Fin N) ℝ k) := by
  have := finiteDimensional_gradedQuotient N (⊥ : Ideal (MvPolynomial (Fin N) ℝ)) k
  let K : Submodule ℝ (MvPolynomial.homogeneousSubmodule (Fin N) ℝ k) :=
    Submodule.comap (MvPolynomial.homogeneousSubmodule (Fin N) ℝ k).subtype
      (Submodule.restrictScalars ℝ (⊥ : Ideal (MvPolynomial (Fin N) ℝ)))
  have hK : K = ⊥ := by ext P; simp [K]
  exact Module.Finite.equiv (Submodule.quotEquivOfEqBot K hK)

private lemma exists_genPosNormals (n N : ℕ) :
    ∃ v : Fin N → EuclideanSpace ℝ (Fin n), GenPosNormals v := by
  let v : Fin N → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm (fun j ↦ ((i.val : ℝ) + 1) ^ j.val)
  refine ⟨v, fun I hI ↦ ?_⟩
  let e : Fin n ≃ I := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hI)).symm
  rw [← linearIndependent_equiv e]
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.vandermonde (fun r : Fin n ↦ (((e r).val.val : ℝ) + 1))
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro r₁ r₂ h
    exact e.injective (Subtype.ext (Fin.ext (Nat.cast_injective (add_right_cancel h))))
  have hcomp : ((fun i : I ↦ v i.val) ∘ e) =
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm ∘ (fun r : Fin n ↦ M r) := by
    ext r j; rfl
  rw [hcomp]
  exact (Matrix.linearIndependent_rows_of_det_ne_zero hdet).map' _ (LinearEquiv.ker _)

/-- Every nonempty open subset of a real normed space contains a point where finitely many
nonzero linear functionals all evaluate to nonzero values. -/
theorem exists_mem_open_forall_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    {ι : Type*} [Finite ι] (f : ι → (E →ₗ[ℝ] ℝ)) (hf : ∀ i, f i ≠ 0) :
    ∃ x ∈ U, ∀ i, f i x ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hstep : ∀ s : Finset ι, ∃ x ∈ U, ∀ i ∈ s, f i x ≠ 0 := by
    intro s
    induction s using Finset.induction with
    | empty => obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | @insert a s _ ih =>
      obtain ⟨x, hxU, hxs⟩ := ih
      by_cases hax : f a x ≠ 0
      · exact ⟨x, hxU, fun i hi ↦ (Finset.mem_insert.mp hi).elim (· ▸ hax) (hxs i)⟩
      · push Not at hax
        obtain ⟨d, hd⟩ : ∃ d : E, f a d ≠ 0 := by
          by_contra h; push Not at h; exact hf a (LinearMap.ext h)
        have hopen : IsOpen {t : ℝ | x + t • d ∈ U} :=
          hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
        obtain ⟨δ, hδpos, hδU⟩ := Metric.isOpen_iff.mp hopen 0 (by simpa using hxU)
        let bad : Finset ℝ := s.image (fun i ↦ -(f i x) / (f i d)) ∪ {0}
        obtain ⟨t, ht1, ht2⟩ := ((Set.Ioo_infinite hδpos).sdiff (Finset.finite_toSet bad)).nonempty
        refine ⟨x + t • d, hδU (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht1.1]; exact ht1.2),
          fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · rw [map_add, map_smul, hax, zero_add, smul_eq_mul]
          exact mul_ne_zero ht1.1.ne' hd
        · rw [map_add, map_smul, smul_eq_mul]; intro hzero
          by_cases hfd : f i d = 0
          · rw [hfd, mul_zero, add_zero] at hzero; exact hxs i his hzero
          · apply ht2; simp only [bad, Finset.coe_union, Finset.coe_image, Finset.coe_singleton,
              Set.mem_union, Set.mem_image, Finset.mem_coe, Set.mem_singleton_iff]
            exact Or.inl ⟨i, his, by field_simp [hfd]; linarith⟩
  obtain ⟨x, hxU, hx⟩ := hstep Finset.univ
  exact ⟨x, hxU, fun i ↦ hx i (Finset.mem_univ i)⟩

private lemma isHomogeneous_rename {M₁ M₂ k : ℕ} (f : Fin M₁ → Fin M₂)
    {P : MvPolynomial (Fin M₁) ℝ} (hP : P.IsHomogeneous k) :
    (MvPolynomial.rename f P).IsHomogeneous k := by
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  have hsum : d.sum (fun _ c ↦ c) = k := by
    simpa [Finsupp.weight_apply, smul_eq_mul, mul_one] using hP (MvPolynomial.mem_support_iff.mp hd)
  change (Finsupp.mapDomain f d).sum (fun _ c ↦ c) = k
  exact (Finsupp.sum_mapDomain_index_addMonoidHom (h := fun _ ↦ AddMonoidHom.id ℕ)).trans hsum

/-- Invariance of `SatisfiesHodgeRiemann` under a bijection reindexing the facets of a compact
simple $n$-polytope type ($n \ge 2$). -/
theorem satisfiesHodgeRiemann_of_equiv {n M₁ M₂ : ℕ}
    (T₁ : SimplePolytopeType n M₁) (T₂ : SimplePolytopeType n M₂)
    (σ : Fin M₁ ≃ Fin M₂) (hnorm : ∀ i : Fin M₁, T₂.normals (σ i) = T₁.normals i)
    (hvert : T₂.vertices = T₁.vertices.image (fun I ↦ I.image σ))
    {h₁ : Fin M₁ → ℝ} {h₂ : Fin M₂ → ℝ} (hh : ∀ i : Fin M₁, h₂ (σ i) = h₁ i)
    (hh₁ : h₁ ∈ T₁.cone) (hn : 2 ≤ n) :
    (SatisfiesHodgeRiemann T₁) h₁ ↔ (SatisfiesHodgeRiemann T₂) h₂ := by
  have hh₂_eq : h₂ ∘ σ = h₁ := funext hh
  have hvol_eq : MvPolynomial.rename σ (volumePoly T₁) = (volumePoly T₂) := by
    have hcone2 : ∀ h : Fin M₂ → ℝ, h ∘ σ ∈ T₁.cone → h ∈ T₂.cone := fun h hh' ↦ by
      rw [mem_cone_iff, isInCone_iff] at hh' ⊢
      have hvpt : ∀ I ∈ T₁.vertices,
          T₂.vertexPoint (I.image σ) h = T₁.vertexPoint I (h ∘ σ) := fun I hI ↦
        (T₂.eq_vertexPoint_of_inner_eq (hvert ▸ Finset.mem_image_of_mem _ hI) fun j hj ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          rw [hnorm i]; exact T₁.inner_vertexPoint_eq hI (h ∘ σ) hi).symm
      have hhp : halfspacePolytope T₂.normals h = halfspacePolytope T₁.normals (h ∘ σ) := by
        ext x; simp only [mem_halfspacePolytope_iff]
        exact ⟨fun hx i ↦ by simpa [hnorm i] using hx (σ i),
          fun hx j ↦ by simpa [← hnorm (σ.symm j)] using hx (σ.symm j)⟩
      refine ⟨fun J hJ j hj ↦ ?_, ?_, hhp ▸ hh'.2.2⟩
      · rw [hvert] at hJ; obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hJ
        rw [hvpt I hI]
        simpa [← hnorm (σ.symm j)] using hh'.1 I hI (σ.symm j)
          (fun hm ↦ hj (by simpa using Finset.mem_image_of_mem σ hm))
      · rw [hhp, hh'.2.1]; congr 1; ext x
        simp only [Set.mem_image, Finset.mem_coe, hvert, Finset.mem_image]
        exact ⟨by rintro ⟨I, hI, rfl⟩; exact ⟨I.image σ, ⟨I, hI, rfl⟩, hvpt I hI⟩,
          by rintro ⟨_, ⟨I, hI, rfl⟩, rfl⟩; exact ⟨I, hI, (hvpt I hI).symm⟩⟩
    have hopen : IsOpen {h : Fin M₂ → ℝ | h ∘ σ ∈ T₁.cone} :=
      T₁.isOpen_cone.preimage (continuous_pi fun i ↦ continuous_apply (σ i))
    have hne : {h : Fin M₂ → ℝ | h ∘ σ ∈ T₁.cone}.Nonempty :=
      ⟨h₂, show h₂ ∘ σ ∈ T₁.cone by rw [hh₂_eq]; exact hh₁⟩
    refine mvPolynomial_eq_of_eval_eq_on_open hopen hne fun h hh' ↦ ?_
    have hh'1 : h ∘ σ ∈ T₁.cone := hh'
    rw [← (ambientVolumePoly_def T₁), (eval_ambientVolumePoly T₁),
      (eval_volumePoly_eq_volume_real T₁) hn hh'1,
        (eval_volumePoly_eq_volume_real T₂) hn (hcone2 h hh'1)]
    congr 1; ext x; simp only [mem_halfspacePolytope_iff]
    exact ⟨fun hx j ↦ by simpa [← hnorm (σ.symm j)] using hx (σ.symm j),
      fun hx i ↦ by simpa [hnorm i] using hx (σ i)⟩
  let φ : MvPolynomial (Fin M₁) ℝ ≃ₐ[ℝ] MvPolynomial (Fin M₂) ℝ := MvPolynomial.renameEquiv ℝ σ
  have hpderiv : ∀ (i : Fin M₁) (F : MvPolynomial (Fin M₁) ℝ),
      MvPolynomial.pderiv (σ i) (φ F) = φ (MvPolynomial.pderiv i F) := fun i F ↦ by
    induction F using MvPolynomial.induction_on with
    | C a =>
      have hC : φ (MvPolynomial.C a) = MvPolynomial.C a := by simp [φ]
      rw [hC, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
    | add p q ihp ihq => simp only [map_add, ihp, ihq]
    | mul_X p j ihp =>
      have hX : φ (MvPolynomial.X j) = MvPolynomial.X (σ j) := by simp [φ]
      rw [map_mul, hX, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, ihp, hX, MvPolynomial.pderiv_X]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, σ.injective.ne hij]
  have hdiff : ∀ P Q : MvPolynomial (Fin M₁) ℝ, polyDiffOp (φ P) (φ Q) = φ (polyDiffOp P Q) := by
    intro P; induction P using MvPolynomial.induction_on with
    | C a =>
      intro Q
      have hC : φ (MvPolynomial.C a) = MvPolynomial.C a := by simp [φ]
      rw [hC, polyDiffOp_C, polyDiffOp_C]; simp
    | add p q ihp ihq => intro Q; simp only [map_add, LinearMap.add_apply, ihp, ihq]
    | mul_X p i ihp =>
      intro Q
      rw [map_mul, polyDiffOp_mul, polyDiffOp_mul, mul_apply_eq_comp, mul_apply_eq_comp,
        show φ (MvPolynomial.X i) = MvPolynomial.X (σ i) by simp [φ], polyDiffOp_X, polyDiffOp_X]
      change polyDiffOp (φ p) (MvPolynomial.pderiv (σ i) (φ Q)) =
        φ (polyDiffOp p (MvPolynomial.pderiv i Q))
      rw [hpderiv, ihp]
  have hmem : ∀ P, P ∈ (polytopeAnnIdeal T₁) ↔ φ P ∈ (polytopeAnnIdeal T₂) := fun P ↦ by
    rw [(mem_polytopeAnnIdeal_iff T₁), (mem_polytopeAnnIdeal_iff T₂), ← hvol_eq]
    change polyDiffOp P (volumePoly T₁) = 0 ↔ polyDiffOp (φ P) (φ (volumePoly T₁)) = 0
    rw [hdiff, map_eq_zero_iff φ φ.injective]
  have hL : φ (supportLinearFormN h₁) = supportLinearFormN h₂ := by
    simp only [supportLinearFormN_def, map_sum, map_smul]; rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [φ, hh i]
  let fwdHom : ∀ k, MvPolynomial.homogeneousSubmodule (Fin M₁) ℝ k →ₗ[ℝ]
      MvPolynomial.homogeneousSubmodule (Fin M₂) ℝ k := fun k ↦
    { toFun := fun P ↦ ⟨φ P.val, isHomogeneous_rename σ P.property⟩
      map_add' := fun P Q ↦ Subtype.ext (map_add φ P.val Q.val)
      map_smul' := fun a P ↦ Subtype.ext (map_smul φ a P.val) }
  let bwdHom : ∀ k, MvPolynomial.homogeneousSubmodule (Fin M₂) ℝ k →ₗ[ℝ]
      MvPolynomial.homogeneousSubmodule (Fin M₁) ℝ k := fun k ↦
    { toFun := fun Q ↦ ⟨φ.symm Q.val, isHomogeneous_rename σ.symm Q.property⟩
      map_add' := fun P Q ↦ Subtype.ext (map_add φ.symm P.val Q.val)
      map_smul' := fun a P ↦ Subtype.ext (map_smul φ.symm a P.val) }
  let e_k : ∀ k, gradedQuotient M₁ (polytopeAnnIdeal T₁) k ≃ₗ[ℝ]
      gradedQuotient M₂ (polytopeAnnIdeal T₂) k := fun k ↦
    LinearEquiv.ofLinearMap
      (Submodule.liftQ _ ((Submodule.mkQ _).comp (fwdHom k)) fun P hP ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]; exact (hmem P.val).mp hP)
      (Submodule.liftQ _ ((Submodule.mkQ _).comp (bwdHom k)) fun Q hQ ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        have hQ2 : φ (bwdHom k Q).val ∈ (polytopeAnnIdeal T₂) := by
          change φ (φ.symm Q.val) ∈ (polytopeAnnIdeal T₂); simpa using hQ
        exact (hmem (bwdHom k Q).val).mpr hQ2)
      (by ext Q; simp [fwdHom, bwdHom])
      (by ext P; simp [fwdHom, bwdHom])
  have hpow : ∀ k r x, e_k (k + r) ((lefschetzPowMap T₁) h₁ k r x) =
      (lefschetzPowMap T₂) h₂ k r (e_k k x) := fun k r x ↦ by
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp [e_k, fwdHom, lefschetzPowMap_apply, map_mul, map_pow, hL]
  have hbilin : ∀ k (hk : 2 * k ≤ n) x y,
      (lefschetzBilinForm T₂) h₂ k hk (e_k k x) (e_k k y) =
        (lefschetzBilinForm T₁) h₁ k hk x y := fun k hk x y ↦ by
    obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    simp only [e_k, fwdHom, LinearEquiv.coe_ofLinearMap, Submodule.liftQ_apply,
      LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.coe_mk, AddHom.coe_mk,
      lefschetzBilinForm_apply]
    congr 1; rw [← hvol_eq, ← hL, ← map_pow, ← map_mul, ← map_mul]
    change MvPolynomial.constantCoeff (polyDiffOp (φ _) (φ (volumePoly T₁))) = _
    rw [hdiff]; exact MvPolynomial.constantCoeff_rename σ _
  have hHL_iff : (SatisfiesHardLefschetz T₁) h₁ ↔ (SatisfiesHardLefschetz T₂) h₂ := by
    simp only [satisfiesHardLefschetz_iff]
    refine ⟨fun h k hk x y hxy ↦ (e_k k).symm.injective (h k hk ((e_k _).injective (by
        rw [hpow, hpow, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hxy]))),
      fun h k hk x y hxy ↦ (e_k k).injective (h k hk (by rw [← hpow, ← hpow, hxy]))⟩
  have hprim : ∀ k (hk : 2 * k ≤ n) x,
      x ∈ (primitiveSubspace T₁) h₁ k hk ↔ e_k k x ∈ (primitiveSubspace T₂) h₂ k hk :=
        fun k hk x ↦ by
    simp only [mem_primitiveSubspace_iff, ← hpow, map_eq_zero_iff _ (e_k _).injective]
  rw [satisfiesHodgeRiemann_iff, satisfiesHodgeRiemann_iff, hHL_iff]
  refine ⟨fun ⟨hHL, hHR⟩ ↦ ⟨hHL, fun k hk y hy hy0 ↦ ?_⟩,
    fun ⟨hHL, hHR⟩ ↦ ⟨hHL, fun k hk x hx hx0 ↦ ?_⟩⟩
  · have hx : (e_k k).symm y ∈ (primitiveSubspace T₁) h₁ k hk :=
      (hprim k hk ((e_k k).symm y)).mpr (by rwa [LinearEquiv.apply_symm_apply])
    have hx0 : (e_k k).symm y ≠ 0 := by simpa using hy0
    have hpos := hHR k hk _ hx hx0
    rwa [← hbilin, LinearEquiv.apply_symm_apply] at hpos
  · have hpos := hHR k hk _ ((hprim k hk x).mp hx) (by simpa using hx0)
    rwa [hbilin] at hpos

/-! ### Section 2: Normal Perturbation to General Position and Homotopy Invariance of HR -/

private lemma continuousAt_vertexSolve {n N : ℕ}
    {u : ℝ → Fin N → EuclideanSpace ℝ (Fin n)} {I : Finset (Fin N)} (hI : I.card = n)
    {s₀ : ℝ} (hcont : ContinuousAt u s₀)
    (hli : LinearIndependent ℝ (fun i : I ↦ u s₀ i.val)) (b : I → ℝ) :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin n), ContinuousAt f s₀ ∧
      ∀ᶠ s in nhds s₀, LinearIndependent ℝ (fun i : I ↦ u s i.val) ∧
        ∀ i : I, ⟪f s, u s i.val⟫ = b i := by
  let e : Fin n ≃ I := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hI)).symm
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s r c ↦ u s (e r).val c
  have hAentry : ∀ r c, ContinuousAt (fun s ↦ A s r c) s₀ := fun r c ↦
    ((EuclideanSpace.proj c).continuous.continuousAt).comp ((continuousAt_pi.mp hcont) (e r).val)
  have hdet0 : (A s₀).det ≠ 0 := det_ne_zero_of_linIndep_rows <| by
    have hcomp : (fun r : Fin n ↦ A s₀ r) =
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) ∘ (fun r : Fin n ↦ u s₀ (e r).val) := by ext r c; rfl
    rw [hcomp]; exact ((linearIndependent_equiv e).mpr hli).map' _ (LinearEquiv.ker _)
  have hdet_cont : ContinuousAt (fun s ↦ (A s).det) s₀ := continuousAt_matrix_det hAentry
  have hadj_entry : ∀ r c, ContinuousAt (fun s ↦ (A s).adjugate r c) s₀ := fun r c ↦ by
    simp only [Matrix.adjugate_apply]
    refine continuousAt_matrix_det fun p q ↦ ?_
    simp only [Matrix.updateRow_apply]; split_ifs
    · exact continuousAt_const
    · exact hAentry p q
  let f : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    (WithLp.equiv 2 (Fin n → ℝ)).symm ((A s).det⁻¹ • ((A s).adjugate.mulVec (fun r ↦ b (e r))))
  have hf_cont : ContinuousAt f s₀ := by
    have hmul_cont : ContinuousAt (fun s ↦ (A s).adjugate.mulVec (fun r ↦ b (e r))) s₀ := by
      rw [continuousAt_pi]; intro c
      have hsum : (fun s ↦ (A s).adjugate.mulVec (fun r ↦ b (e r)) c) =
          fun s ↦ ∑ r : Fin n, (A s).adjugate c r * b (e r) := by
        ext s; rfl
      rw [hsum]; fun_prop
    have hlin_cont : Continuous ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap) :=
      LinearMap.continuous_of_finiteDimensional _
    exact hlin_cont.continuousAt.comp ((hdet_cont.inv₀ hdet0).smul hmul_cont)
  refine ⟨f, hf_cont, ?_⟩
  filter_upwards [hdet_cont.eventually_ne hdet0] with s hs
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [← linearIndependent_equiv e]
    have hcomp : ((fun i : I ↦ u s i.val) ∘ e) =
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm ∘ (fun r : Fin n ↦ A s r) := by ext r c; rfl
    rw [hcomp]; exact (Matrix.linearIndependent_rows_of_det_ne_zero hs).map' _ (LinearEquiv.ker _)
  · have hmul : (A s).mulVec (WithLp.equiv 2 (Fin n → ℝ) (f s)) = fun r ↦ b (e r) := by
      change (A s).mulVec ((A s).det⁻¹ • ((A s).adjugate.mulVec (fun r ↦ b (e r)))) = _
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hs, one_smul]
    have hinner : ⟪f s, u s i.val⟫ = (A s).mulVec (WithLp.equiv 2 (Fin n →
        ℝ) (f s)) (e.symm i) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.mulVec, dotProduct,
        dotProduct]
      exact Finset.sum_congr rfl fun c _ ↦ by simp [A]
    rw [hinner, hmul]; exact congr_arg b (e.apply_symm_apply i)

/-- Every extreme point of a halfspace polytope in `ℝⁿ` has at least `n` active bounding
hyperplanes. -/
theorem card_active_ge_of_mem_extremePoints {n N : ℕ}
    {u : Fin N → EuclideanSpace ℝ (Fin n)} {h : Fin N → ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ (halfspacePolytope u h).extremePoints ℝ) :
    n ≤ (Finset.univ.filter fun i : Fin N ↦ ⟪w, u i⟫ = h i).card := by
  classical
  let A : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ ⟪w, u i⟫ = h i
  by_contra hlt; push Not at hlt
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (A.image u : Set _)
  have hfin : Module.finrank ℝ S < n :=
    lt_of_le_of_lt ((finrank_span_le_card _).trans (by
      simpa using Finset.card_image_le (f := u) (s := A))) hlt
  have horth_ne : Sᗮ ≠ ⊥ := fun hbot ↦ by
    have htop : S = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal S, hbot, Submodule.bot_orthogonal_eq_top]
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfin; exact lt_irrefl _ hfin
  obtain ⟨d, hd_mem, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  have hd_orth : ∀ i ∈ A, ⟪d, u i⟫ = 0 := fun i hi ↦ by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem u hi))) hd_mem
  have hev : ∀ᶠ t in nhds (0 : ℝ),
      w + t • d ∈ halfspacePolytope u h ∧ w - t • d ∈ halfspacePolytope u h := by
    have hall : ∀ i : Fin N, ∀ᶠ t in nhds (0 : ℝ),
        ⟪w + t • d, u i⟫ ≤ h i ∧ ⟪w - t • d, u i⟫ ≤ h i := fun i ↦ by
      by_cases hi : i ∈ A
      · exact Filter.Eventually.of_forall fun t ↦ by
          rw [inner_add_left, inner_sub_left, real_inner_smul_left, hd_orth i hi, mul_zero,
            add_zero, sub_zero]; exact ⟨hw.1 i, hw.1 i⟩
      · have hlti : ⟪w, u i⟫ < h i := lt_of_le_of_ne (hw.1 i) fun heq ↦
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
        have h1 : ContinuousAt (fun t : ℝ ↦ ⟪w + t • d, u i⟫) 0 :=
          (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).inner
            continuousAt_const
        have h2 : ContinuousAt (fun t : ℝ ↦ ⟪w - t • d, u i⟫) 0 :=
          (continuousAt_const.sub (continuousAt_id.smul continuousAt_const)).inner
            continuousAt_const
        filter_upwards [h1.eventually (gt_mem_nhds (by simpa using hlti)),
          h2.eventually (gt_mem_nhds (by simpa using hlti))] with t ht1 ht2 using ⟨ht1.le, ht2.le⟩
    filter_upwards [Filter.eventually_all.mpr hall] with t ht
    exact ⟨fun i ↦ (ht i).1, fun i ↦ (ht i).2⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨hplus, hminus⟩ := hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδpos)]; linarith : dist (δ / 2) 0 < δ)
  have hmid : w ∈ openSegment ℝ (w + (δ / 2) • d) (w - (δ / 2) • d) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have heq := hw.2 hplus hminus hmid
  have hdd : (δ / 2) • d = 0 := by simpa using sub_eq_zero.mpr heq
  exact hd_ne ((smul_eq_zero.mp hdd).resolve_left (half_pos hδpos).ne')

/-- Local stability of a compact simple $n$-polytope chamber cone ($n \ge 2$) under continuous
perturbations of the unit facet outer normals: for `s` sufficiently close to `s₀`, the perturbed
normals preserve vertex linear independence, uniform boundedness, and membership of `h` in the
chamber cone. -/
theorem eventually_in_cone_of_normal_cont {n N : ℕ} (T : SimplePolytopeType n N)
    (hn : 2 ≤ n) {h : Fin N → ℝ} (hh : h ∈ T.cone) (hh_pos : ∀ i : Fin N, 0 < h i)
    {u : ℝ → Fin N → EuclideanSpace ℝ (Fin n)} {s₀ : ℝ}
    (hu0 : u s₀ = T.normals) (hnorm : ∀ s i, ‖u s i‖ = 1) (hcont : ContinuousAt u s₀) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ s in nhds s₀,
      (∀ I ∈ T.vertices, LinearIndependent ℝ (fun i : I ↦ u s i.val)) ∧
      halfspacePolytope (u s) h ⊆ Metric.closedBall 0 R ∧
      ∀ (hli : ∀ I ∈ T.vertices, LinearIndependent ℝ (fun i : I ↦ u s i.val)),
        h ∈ ({ normals := u s, norm_normals := hnorm s, vertices := T.vertices,
               vertices_nonempty := T.vertices_nonempty, card_vertex := T.card_vertex,
               linIndep_vertex := hli, incident_facet := T.incident_facet } :
            SimplePolytopeType n N).cone := by
  classical
  have hNpos : 0 < N := by
    obtain ⟨I, hI⟩ := T.vertices_nonempty
    obtain ⟨i, _⟩ := Finset.card_pos.mp (by rw [T.card_vertex I hI]; omega : 0 < I.card)
    exact Fin.pos i
  let i0 : Fin N := ⟨0, hNpos⟩
  obtain ⟨R₀, hR₀⟩ := (T.isCompact_halfspacePolytope hh).isBounded.subset_closedBall 0
  have hsup_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦
      Finset.univ.sup' ⟨i0, Finset.mem_univ _⟩ (fun i ↦ ⟪z, T.normals i⟫)) :=
    continuous_finset_sup' _ _ fun i _ ↦ continuous_id.inner continuous_const
  obtain ⟨z_min, hz_min, hz_le⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩ hsup_cont.continuousOn
  set μ : ℝ := Finset.univ.sup' ⟨i0, Finset.mem_univ _⟩ (fun i ↦ ⟪z_min, T.normals i⟫)
  have hμ_pos : 0 < μ := by
    by_contra hle; push Not at hle
    have hmem : (max R₀ 0 + 1) • z_min ∈ halfspacePolytope T.normals h := fun i ↦ by
      rw [real_inner_smul_left]
      have h1 : ⟪z_min, T.normals i⟫ ≤ 0 :=
        (Finset.le_sup' (fun j ↦ ⟪z_min, T.normals j⟫) (Finset.mem_univ i)).trans hle
      linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ max R₀ 0 + 1) h1, hh_pos i]
    have hnorm_le : ‖(max R₀ 0 + 1) • z_min‖ ≤ R₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hmem
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mem_sphere_zero_iff_norm.mp hz_min,
      mul_one] at hnorm_le; linarith [le_max_left R₀ 0]
  set hmax : ℝ := Finset.univ.sup' ⟨i0, Finset.mem_univ _⟩ h
  have hhmax_pos : 0 < hmax := lt_of_lt_of_le (hh_pos i0) (Finset.le_sup' h (Finset.mem_univ i0))
  set R : ℝ := 2 * hmax / μ + 1
  have hR_pos : 0 < R := by positivity
  have hclose_u : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ s in nhds s₀, ∀ i : Fin N, ‖u s i - T.normals i‖ < ε :=
    fun {ε} hε ↦ Filter.eventually_all.mpr fun i ↦
      ((((continuousAt_pi.mp hcont) i).sub continuousAt_const).norm).eventually
        (gt_mem_nhds (show ‖u s₀ i - T.normals i‖ < ε by rw [hu0, sub_self, norm_zero]; exact hε))
  have hbdd_ev : ∀ᶠ s in nhds s₀, halfspacePolytope (u s) h ⊆ Metric.closedBall 0 R := by
    filter_upwards [hclose_u (half_pos hμ_pos)] with s hs x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero]; exact hR_pos.le
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let z : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
      have hz : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
      obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_sup' ⟨i0, Finset.mem_univ _⟩
        (fun i ↦ ⟪z, T.normals i⟫)
      have hdiff : |⟪z, u s i - T.normals i⟫| ≤ μ / 2 :=
        (abs_real_inner_le_norm _ _).trans (by
          rw [mem_sphere_zero_iff_norm.mp hz, one_mul]; exact (hs i).le)
      have hzu : μ / 2 ≤ ⟪z, u s i⟫ := by
        have h1 := (abs_le.mp hdiff).1; rw [inner_sub_right] at h1
        have h2 : μ ≤ ⟪z, T.normals i⟫ := by rw [← hi_eq]; exact hz_le hz
        linarith
      have hxu : ‖x‖ * (μ / 2) ≤ hmax := calc
        ‖x‖ * (μ / 2) ≤ ‖x‖ * ⟪z, u s i⟫ := mul_le_mul_of_nonneg_left hzu hnx.le
        _ = ⟪x, u s i⟫ := by
          dsimp only [z]; rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hnx.ne', one_mul]
        _ ≤ h i := hx i
        _ ≤ hmax := Finset.le_sup' h (Finset.mem_univ i)
      have : ‖x‖ ≤ 2 * hmax / μ := (le_div_iff₀ hμ_pos).mpr (by linarith)
      linarith
  have hv_all : ∀ᶠ s in nhds s₀, ∀ I ∈ T.vertices,
      LinearIndependent ℝ (fun i : I ↦ u s i.val) ∧
      ∃ x : EuclideanSpace ℝ (Fin n), (∀ i ∈ I, ⟪x, u s i⟫ = h i) ∧
        (∀ j : Fin N, j ∉ I → ⟪x, u s j⟫ < h j) := by
    rw [Filter.eventually_all]; intro I
    by_cases hI : I ∈ T.vertices
    · obtain ⟨f, hf_cont, hf_eq⟩ := continuousAt_vertexSolve (T.card_vertex I hI) hcont
        (by simpa [hu0] using T.linIndep_vertex I hI) (fun i : I ↦ h i.val)
      have hf0 : f s₀ = T.vertexPoint I h :=
        T.eq_vertexPoint_of_inner_eq hI fun i hi ↦ by
          have := (hf_eq.self_of_nhds).2 ⟨i, hi⟩; rwa [hu0] at this
      have hslack_all : ∀ᶠ s in nhds s₀, ∀ j : Fin N, j ∉ I → ⟪f s, u s j⟫ < h j := by
        rw [Filter.eventually_all]; intro j
        by_cases hj : j ∈ I
        · exact Filter.Eventually.of_forall fun _ hnot ↦ (hnot hj).elim
        · have hlt0 : ⟪f s₀, u s₀ j⟫ < h j := by
            rw [hf0, hu0]; exact ((isInCone_iff T).mp ((mem_cone_iff T).mp hh)).1 I hI j hj
          filter_upwards [(hf_cont.inner ((continuousAt_pi.mp hcont) j)).eventually
            (gt_mem_nhds hlt0)] with s hs _ using hs
      filter_upwards [hf_eq, hslack_all] with s ⟨hli_s, hfeq_s⟩ hslack_s _
      exact ⟨hli_s, f s, fun i hi ↦ hfeq_s ⟨i, hi⟩, hslack_s⟩
    · exact Filter.Eventually.of_forall fun _ hmem ↦ (hI hmem).elim
  have hbad_all : ∀ᶠ s in nhds s₀, ∀ J : Finset (Fin N), n ≤ J.card → J ∉ T.vertices →
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ¬ (x ∈ halfspacePolytope (u s) h ∧ ∀ i ∈ J, ⟪x, u s i⟫ = h i) := by
    rw [Filter.eventually_all]; intro J
    by_cases hJ : n ≤ J.card ∧ J ∉ T.vertices
    · have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
      let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
        max (Finset.univ.sup' ⟨i0, Finset.mem_univ _⟩ (fun i ↦ ⟪x, T.normals i⟫ - h i))
          (J.sup' hJne (fun i ↦ |⟪x, T.normals i⟫ - h i|))
      have hg_cont : Continuous g :=
        (continuous_finset_sup' _ _ fun i _ ↦ (continuous_id.inner continuous_const).sub
          continuous_const).max (continuous_finset_sup' _ _ fun i _ ↦
            ((continuous_id.inner continuous_const).sub continuous_const).abs)
      have hg_pos : ∀ x : EuclideanSpace ℝ (Fin n), 0 < g x := fun x ↦ by
        by_contra hle; push Not at hle
        have hx_mem : x ∈ halfspacePolytope T.normals h := fun i ↦ by
          have h1 : ⟪x, T.normals i⟫ - h i ≤ g x :=
            (Finset.le_sup' (fun j ↦ ⟪x, T.normals j⟫ - h j) (Finset.mem_univ i)).trans
              (le_max_left _ _)
          linarith
        have hx_eq : ∀ i ∈ J, ⟪x, T.normals i⟫ = h i := fun i hi ↦ by
          have h1 : |⟪x, T.normals i⟫ - h i| ≤ g x :=
            (Finset.le_sup' (fun j ↦ |⟪x, T.normals j⟫ - h j|) hi).trans (le_max_right _ _)
          have h0 : |⟪x, T.normals i⟫ - h i| = 0 := le_antisymm (le_trans h1 hle) (abs_nonneg _)
          linarith [abs_eq_zero.mp h0]
        have hx_hull : x ∈ convexHull ℝ ((T.vertices.image fun I ↦ T.vertexPoint I h :
            Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
          rw [Finset.coe_image, ← ((isInCone_iff T).mp ((mem_cone_iff T).mp hh)).2.1]
          exact hx_mem
        rw [Finset.convexHull_eq] at hx_hull
        obtain ⟨w, hw0, hw1, hcm⟩ := hx_hull
        set S_v := T.vertices.image fun I ↦ T.vertexPoint I h
        obtain ⟨z₀, hz₀, hwz₀⟩ : ∃ z ∈ S_v, 0 < w z := by
          by_contra hn; push Not at hn
          linarith [Finset.sum_eq_zero fun z hz ↦ le_antisymm (hn z hz) (hw0 z hz)]
        obtain ⟨I₀, hI₀, rfl⟩ := Finset.mem_image.mp hz₀
        have hJ_sub : J ⊆ I₀ := fun i hi ↦ by
          by_contra hiI₀
          have hsum_lt : ∑ z ∈ S_v, w z * ⟪z, T.normals i⟫ < ∑ z ∈ S_v, w z * h i :=
            Finset.sum_lt_sum
              (fun z hz ↦ by
                obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hz
                exact mul_le_mul_of_nonneg_left
                  (T.vertexPoint_mem_halfspacePolytope hh hI i) (hw0 _ hz))
              ⟨T.vertexPoint I₀ h, hz₀, mul_lt_mul_of_pos_left
                (((isInCone_iff T).mp ((mem_cone_iff T).mp hh)).1 I₀ hI₀ i hiI₀) hwz₀⟩
          have hL : ⟪x, T.normals i⟫ = ∑ z ∈ S_v, w z * ⟪z, T.normals i⟫ := by
            rw [← hcm, Finset.centerMass_eq_of_sum_1 _ id hw1, sum_inner]
            exact Finset.sum_congr rfl fun z _ ↦ real_inner_smul_left _ _ _
          rw [← Finset.sum_mul, hw1, one_mul] at hsum_lt; linarith [hx_eq i hi]
        exact hJ.2 ((Finset.eq_of_subset_of_card_le hJ_sub
          (by rw [T.card_vertex I₀ hI₀]; exact hJ.1)) ▸ hI₀)
      obtain ⟨x_min, _, hx_le⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn
        ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hg_cont.continuousOn
      filter_upwards [hclose_u (div_pos (hg_pos x_min) hR_pos)] with s hs _ _ x hx ⟨hxP, hxJ⟩
      have hnx : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hbound : ∀ i : Fin N, |⟪x, T.normals i - u s i⟫| < g x_min := fun i ↦ calc
        |⟪x, T.normals i - u s i⟫| ≤ ‖x‖ * ‖u s i - T.normals i‖ := by
          rw [norm_sub_rev]; exact abs_real_inner_le_norm _ _
        _ ≤ R * ‖u s i - T.normals i‖ := mul_le_mul_of_nonneg_right hnx (norm_nonneg _)
        _ < R * (g x_min / R) := mul_lt_mul_of_pos_left (hs i) hR_pos
        _ = g x_min := mul_div_cancel₀ _ hR_pos.ne'
      have hgx : g x < g x_min := max_lt
        ((Finset.sup'_lt_iff _).mpr fun i _ ↦ by
          have := (abs_lt.mp (hbound i)).2; rw [inner_sub_right] at this; linarith [hxP i])
        ((Finset.sup'_lt_iff _).mpr fun i hi ↦ by
          have := hbound i; rw [inner_sub_right, hxJ i hi] at this; exact this)
      have hmin_le : g x_min ≤ g x := hx_le hx
      linarith
    · exact Filter.Eventually.of_forall fun _ h1 h2 ↦ (hJ ⟨h1, h2⟩).elim
  refine ⟨R, hR_pos, ?_⟩
  filter_upwards [hbdd_ev, hv_all, hbad_all] with s hbdd hv hbad
  refine ⟨fun I hI ↦ (hv I hI).1, hbdd, fun hli ↦ ?_⟩
  let Ts : SimplePolytopeType n N :=
    { normals := u s, norm_normals := hnorm s, vertices := T.vertices,
      vertices_nonempty := T.vertices_nonempty, card_vertex := T.card_vertex,
      linIndep_vertex := hli, incident_facet := T.incident_facet }
  rw [mem_cone_iff, isInCone_iff]
  have hslack : ∀ I ∈ Ts.vertices, ∀ j : Fin N, j ∉ I → ⟪Ts.vertexPoint I h, Ts.normals j⟫ < h j :=
    fun I hI j hj ↦ by
      obtain ⟨_, x, hxI, hxout⟩ := hv I hI
      rw [← Ts.eq_vertexPoint_of_inner_eq hI hxI]; exact hxout j hj
  refine ⟨hslack, Set.Subset.antisymm ?_ (convexHull_min (by
      rintro _ ⟨I, hI, rfl⟩ j
      by_cases hj : j ∈ I
      · exact (Ts.inner_vertexPoint_eq hI h hj).le
      · exact (hslack I hI j hj).le) (convex_halfspacePolytope _ _)),
    ⟨0, (Ts.mem_interior_halfspacePolytope_iff).mpr fun i ↦ by simpa using hh_pos i⟩⟩
  have hcomp_s : IsCompact (halfspacePolytope (u s) h) :=
    (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_halfspacePolytope _ _) hbdd
  rw [← closure_convexHull_extremePoints hcomp_s (convex_halfspacePolytope _ _)]
  refine closure_minimal (convexHull_mono fun w hw ↦ ?_)
    ((T.vertices.finite_toSet.image _).isCompact_convexHull (𝕜 := ℝ)).isClosed
  let A : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ ⟪w, u s i⟫ = h i
  have hA_in : A ∈ T.vertices := by
    by_contra hAnot
    exact hbad A (card_active_ge_of_mem_extremePoints hw) hAnot w (hbdd hw.1)
      ⟨hw.1, fun i hi ↦ (Finset.mem_filter.mp hi).2⟩
  exact ⟨A, hA_in, (Ts.eq_vertexPoint_of_inner_eq hA_in fun i hi ↦
    (Finset.mem_filter.mp hi).2).symm⟩

/-- Every compact simple $n$-polytope type ($n \ge 2$) admits a continuous normal homotopy keeping
the combinatorial vertex set fixed and preserving membership of a strictly positive support vector
`h₀` in the chamber cone, ending at a polytope type whose facet normals are in general position. -/
theorem exists_normal_homotopy_to_genPos {n N : ℕ} (T : SimplePolytopeType n N)
    (hn : 2 ≤ n) {h₀ : Fin N → ℝ} (hh₀ : h₀ ∈ T.cone) (hh₀_pos : ∀ i : Fin N, 0 < h₀ i) :
    ∃ Ts : ℝ → SimplePolytopeType n N,
      (Ts 0).normals = T.normals ∧ (∀ s, (Ts s).vertices = T.vertices) ∧
      Continuous (fun s ↦ (Ts s).normals) ∧ (∀ s, h₀ ∈ (Ts s).cone) ∧
      GenPosNormals (Ts 1).normals := by
  classical
  obtain ⟨v, hv_gp⟩ := exists_genPosNormals n N
  let w : ℝ → Fin N → EuclideanSpace ℝ (Fin n) := fun t i ↦ (1 - t) • T.normals i + t • v i
  have hw_cont : Continuous w := continuous_pi fun i ↦
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hw_ne0 : ∀ᶠ t in nhds (0 : ℝ), ∀ i : Fin N, w t i ≠ 0 := Filter.eventually_all.mpr fun i ↦ by
    filter_upwards [(((continuous_apply i).comp hw_cont).norm.continuousAt).eventually
      (lt_mem_nhds (by simp [w, T.norm_normals] : (0 : ℝ) < ‖w 0 i‖))] with t ht
      using norm_pos_iff.mp ht
  obtain ⟨δ₀, hδ₀pos, hδ₀_ne⟩ := Metric.eventually_nhds_iff.mp hw_ne0
  let clamp0 : ℝ → ℝ := fun t ↦ max 0 (min (δ₀ / 2) t)
  have hclamp0_ne : ∀ t i, w (clamp0 t) i ≠ 0 := fun t i ↦ hδ₀_ne (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
    linarith [max_le (by linarith : (0 : ℝ) ≤ δ₀ / 2) (min_le_left (δ₀ / 2) t)]) i
  let u_raw : ℝ → Fin N → EuclideanSpace ℝ (Fin n) :=
    fun t i ↦ ‖w (clamp0 t) i‖⁻¹ • w (clamp0 t) i
  have hu_norm : ∀ t i, ‖u_raw t i‖ = 1 := fun t i ↦ by
    dsimp only [u_raw]; rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hclamp0_ne t i))]
  have hclamp0_cont : Continuous clamp0 := continuous_const.max (continuous_const.min continuous_id)
  have hu_cont : Continuous u_raw := continuous_pi fun i ↦
    ((((continuous_apply i).comp hw_cont).comp hclamp0_cont).norm.inv₀
      fun t ↦ norm_ne_zero_iff.mpr (hclamp0_ne t i)).smul
      (((continuous_apply i).comp hw_cont).comp hclamp0_cont)
  have hu0 : u_raw 0 = T.normals := by
    ext i j; simp [u_raw, clamp0, min_eq_right (by linarith : (0 : ℝ) ≤ δ₀ / 2), w, T.norm_normals]
  obtain ⟨_, _, hev⟩ :=
    eventually_in_cone_of_normal_cont T hn hh₀ hh₀_pos hu0 hu_norm hu_cont.continuousAt
  obtain ⟨δ₁, hδ₁pos, hδ₁_ev⟩ := Metric.eventually_nhds_iff.mp hev
  have hfin_bad : ({t : ℝ | ¬ GenPosNormals (w t)} : Set ℝ).Finite := by
    have hsub : {t : ℝ | ¬ GenPosNormals (w t)} ⊆
        ⋃ I ∈ (Finset.univ.filter fun I : Finset (Fin N) ↦ I.card = n),
          {t : ℝ | ¬ LinearIndependent ℝ (fun i : I ↦ w t i.val)} := fun t ht ↦ by
      simp only [GenPosNormals, not_forall] at ht; obtain ⟨I, hI, hnot⟩ := ht
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩) hnot
    refine (Set.Finite.biUnion (Finset.finite_toSet _) fun I hI ↦ ?_).subset hsub
    have hIcard : I.card = n := (Finset.mem_filter.mp hI).2
    let e : Fin n ≃ I := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hIcard)).symm
    let Mpoly : Matrix (Fin n) (Fin n) (Polynomial ℝ) := fun r c ↦
      (1 - Polynomial.X) * Polynomial.C (T.normals (e r).val c) +
        Polynomial.X * Polynomial.C (v (e r).val c)
    have hPeval : ∀ t : ℝ, Mpoly.det.eval t = (Matrix.of fun r c : Fin n ↦ w t (e r).val c).det :=
      fun t ↦ by
        change (Polynomial.evalRingHom t) Mpoly.det = _
        rw [RingHom.map_det]; congr 1; ext r c
        change (Polynomial.evalRingHom t) (Mpoly r c) = (w t (e r).val).ofLp c
        simp [Mpoly, w]; ring
    have hPne : Mpoly.det ≠ 0 := fun hP0 ↦ by
      have he1 : (Matrix.of fun r c : Fin n ↦ w 1 (e r).val c).det = 0 := by
        rw [← hPeval 1, hP0, Polynomial.eval_zero]
      have hcomp : (fun r : Fin n ↦ (Matrix.of fun r c : Fin n ↦ w 1 (e r).val c) r) =
          (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) ∘ (fun r : Fin n ↦ v (e r).val) := by
        ext r c; simp [w]
      exact det_ne_zero_of_linIndep_rows (hcomp ▸ ((linearIndependent_equiv e).mpr
        (hv_gp I hIcard)).map' _ (LinearEquiv.ker _)) he1
    exact (Polynomial.finite_setOfPred_isRoot hPne).subset fun t ht ↦ by
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hPeval t]; by_contra hdet; apply ht
      rw [← linearIndependent_equiv e]
      have hcomp : ((fun i : I ↦ w t i.val) ∘ e) = (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm ∘
          (fun r : Fin n ↦ (Matrix.of fun r c : Fin n ↦ w t (e r).val c) r) := by ext r c; rfl
      rw [hcomp]
      exact (Matrix.linearIndependent_rows_of_det_ne_zero hdet).map' _ (LinearEquiv.ker _)
  obtain ⟨t₁, ht₁_Ioo, ht₁_gp⟩ :=
    ((Set.Ioo_infinite (lt_min (half_pos hδ₀pos) (half_pos hδ₁pos))).sdiff hfin_bad).nonempty
  have ht₁_gp' : GenPosNormals (w t₁) := by simpa using ht₁_gp
  let τ : ℝ → ℝ := fun s ↦ max 0 (min 1 s) * t₁
  have hτ_mem : ∀ s : ℝ, dist (τ s) 0 < δ₁ := fun s ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (le_max_left _ _) ht₁_Ioo.1.le)]
    have h1 : τ s ≤ t₁ := by nlinarith [max_le zero_le_one (min_le_left (1 : ℝ) s), ht₁_Ioo.1]
    exact h1.trans_lt (ht₁_Ioo.2.trans_le (min_le_right _ _) |>.trans (by linarith))
  let Ts : ℝ → SimplePolytopeType n N := fun s ↦
    { normals := u_raw (τ s), norm_normals := hu_norm (τ s), vertices := T.vertices,
      vertices_nonempty := T.vertices_nonempty, card_vertex := T.card_vertex,
      linIndep_vertex := (hδ₁_ev (hτ_mem s)).1, incident_facet := T.incident_facet }
  refine ⟨Ts, by change u_raw (τ 0) = T.normals; simp [τ, hu0], fun _ ↦ rfl,
    hu_cont.comp ((continuous_const.max (continuous_const.min continuous_id)).mul continuous_const),
    fun s ↦ (hδ₁_ev (hτ_mem s)).2.2 (hδ₁_ev (hτ_mem s)).1, fun I hI ↦ ?_⟩
  change LinearIndependent ℝ (fun i : I ↦ u_raw (τ 1) i.val)
  have hc1 : clamp0 t₁ = t₁ := by
    dsimp only [clamp0]; rw [min_eq_right (ht₁_Ioo.2.le.trans (min_le_left _ _)),
      max_eq_right ht₁_Ioo.1.le]
  have hscale : (fun i : I ↦ u_raw (τ 1) i.val) =
      fun i : I ↦ (‖w t₁ i.val‖⁻¹ : ℝ) • w t₁ i.val := by
    ext i j; simp [τ, u_raw, hc1]
  rw [hscale]
  exact (ht₁_gp' I hI).units_smul fun i ↦ Units.mk0 _ (inv_ne_zero (norm_ne_zero_iff.mpr
    (by simpa [hc1] using hclamp0_ne t₁ i.val)))

private lemma continuousAt_volume_real_halfspacePolytope_normals {n N : ℕ}
    {u : ℝ → Fin N → EuclideanSpace ℝ (Fin n)} {h : Fin N → ℝ} (hh_pos : ∀ i : Fin N, 0 < h i)
    {s₀ R : ℝ} (hR : 0 < R) (hcont : ContinuousAt u s₀)
    (hbdd : ∀ᶠ s in nhds s₀, halfspacePolytope (u s) h ⊆ Metric.closedBall 0 R) :
    ContinuousAt (fun s ↦ volume.real (halfspacePolytope (u s) h)) s₀ := by
  classical
  by_cases hN : N = 0
  · subst hN
    have heq : ∀ s, halfspacePolytope (u s) h = Set.univ := fun s ↦ by
      ext x; simp [halfspacePolytope_def]
    simp_rw [heq]; exact continuousAt_const
  · let i0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
    set m : ℝ := Finset.univ.inf' ⟨i0, Finset.mem_univ _⟩ h
    have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hh_pos i
    set V0 : ℝ := volume.real (halfspacePolytope (u s₀) h)
    have hmeas_smul : ∀ (c : ℝ) (_ : 0 < c) (S : Set (EuclideanSpace ℝ (Fin n))),
        volume.real (c • S) = c ^ n * volume.real S := fun c hc S ↦ by
      rw [Measure.real_def, Measure.addHaar_smul_of_nonneg volume hc.le,
        finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hc.le n), ← Measure.real_def]
    rw [Metric.continuousAt_iff]; intro ε hε
    have htend1 : Filter.Tendsto (fun t : ℝ ↦ (1 - t) ^ n) (nhds 0) (nhds 1) := by
      have hc : ContinuousAt (fun t : ℝ ↦ (1 - t) ^ n) 0 := by fun_prop
      simpa using hc.tendsto
    have htend2 : Filter.Tendsto (fun t : ℝ ↦ ((1 - t)⁻¹) ^ n) (nhds 0) (nhds 1) := by
      have hc : ContinuousAt (fun t : ℝ ↦ ((1 - t)⁻¹) ^ n) 0 :=
        ((continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)).pow n
      simpa using hc.tendsto
    have h1 : ∀ᶠ t in nhds (0 : ℝ), |(1 - t) ^ n - 1| < ε / (V0 + 1) :=
      Metric.tendsto_nhds.mp htend1 _ (by positivity)
    have h2 : ∀ᶠ t in nhds (0 : ℝ), |((1 - t)⁻¹) ^ n - 1| < ε / (V0 + 1) :=
      Metric.tendsto_nhds.mp htend2 _ (by positivity)
    obtain ⟨ρ, hρpos, hρ⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
    set t : ℝ := min (ρ / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
    have h1mt_pos : 0 < 1 - t := by linarith [min_le_right (ρ / 2) (1 / 2 : ℝ)]
    have hρt : |(1 - t) ^ n - 1| < ε / (V0 + 1) ∧ |((1 - t)⁻¹) ^ n - 1| < ε / (V0 + 1) :=
      hρ (show dist t 0 < ρ by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact (min_le_left _ _).trans_lt (by linarith))
    obtain ⟨hp1, hp2⟩ := hρt
    have hclose_u : ∀ᶠ s in nhds s₀, ∀ i : Fin N, ‖u s i - u s₀ i‖ ≤ t * m / R :=
      Filter.eventually_all.mpr fun i ↦
        ((((continuousAt_pi.mp hcont) i).sub continuousAt_const).norm.eventually
          (gt_mem_nhds (show ‖u s₀ i -
            u s₀ i‖ < t * m / R by rw [sub_self, norm_zero]; positivity))).mono
          fun _ h ↦ h.le
    refine Metric.eventually_nhds_iff.mp ?_
    filter_upwards [hbdd, hclose_u] with s hbdd_s hu_s
    have hbdd0 : halfspacePolytope (u s₀) h ⊆ Metric.closedBall 0 R := hbdd.self_of_nhds
    have hsub1 : (1 - t) • halfspacePolytope (u s₀) h ⊆ halfspacePolytope (u s) h := by
      rintro _ ⟨y, hy, rfl⟩ i
      have hny : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hbdd0 hy
      rw [real_inner_smul_left]
      have hdiff : ⟪y, u s i⟫ - ⟪y, u s₀ i⟫ ≤ t * m := calc
        ⟪y, u s i⟫ - ⟪y, u s₀ i⟫ = ⟪y, u s i - u s₀ i⟫ := (inner_sub_right _ _ _).symm
        _ ≤ ‖y‖ * ‖u s i - u s₀ i‖ := real_inner_le_norm _ _
        _ ≤ R * (t * m / R) := mul_le_mul hny (hu_s i) (norm_nonneg _) hR.le
        _ = t * m := mul_div_cancel₀ _ hR.ne'
      have hmle : m ≤ h i := Finset.inf'_le h (Finset.mem_univ i)
      have h1 : ⟪y, u s i⟫ ≤ (1 + t) * h i := by nlinarith [hy i, hmle, ht_pos]
      calc (1 - t) * ⟪y, u s i⟫ ≤ (1 - t) * ((1 + t) * h i) :=
            mul_le_mul_of_nonneg_left h1 h1mt_pos.le
        _ = h i - t ^ 2 * h i := by ring
        _ ≤ h i := by nlinarith [sq_nonneg t, hh_pos i]
    have hsub2 : halfspacePolytope (u s) h ⊆ (1 - t)⁻¹ • halfspacePolytope (u s₀) h := by
      intro y hy
      refine ⟨(1 - t) • y, fun i ↦ ?_, by
        dsimp only; rw [smul_smul, inv_mul_cancel₀ h1mt_pos.ne', one_smul]⟩
      have hny : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hbdd_s hy
      rw [real_inner_smul_left]
      have hdiff : ⟪y, u s₀ i⟫ - ⟪y, u s i⟫ ≤ t * m := calc
        ⟪y, u s₀ i⟫ - ⟪y, u s i⟫ = ⟪y, u s₀ i - u s i⟫ := (inner_sub_right _ _ _).symm
        _ ≤ ‖y‖ * ‖u s i - u s₀ i‖ := by rw [← norm_sub_rev]; exact real_inner_le_norm _ _
        _ ≤ R * (t * m / R) := mul_le_mul hny (hu_s i) (norm_nonneg _) hR.le
        _ = t * m := mul_div_cancel₀ _ hR.ne'
      have hmle : m ≤ h i := Finset.inf'_le h (Finset.mem_univ i)
      have h1 : ⟪y, u s₀ i⟫ ≤ (1 + t) * h i := by nlinarith [hy i, hmle, ht_pos]
      calc (1 - t) * ⟪y, u s₀ i⟫ ≤ (1 - t) * ((1 + t) * h i) :=
            mul_le_mul_of_nonneg_left h1 h1mt_pos.le
        _ = h i - t ^ 2 * h i := by ring
        _ ≤ h i := by nlinarith [sq_nonneg t, hh_pos i]
    have hfin_s : volume (halfspacePolytope (u s) h) ≠ ⊤ :=
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).measure_lt_top.trans_le'
        (measure_mono hbdd_s)).ne
    have hfin0 : volume ((1 - t)⁻¹ • halfspacePolytope (u s₀) h) ≠ ⊤ :=
      (((isCompact_closedBall 0 R).of_isClosed_subset
        (isClosed_halfspacePolytope _ _) hbdd0).smul _).measure_lt_top.ne
    have hle1 : (1 - t) ^ n * V0 ≤ volume.real (halfspacePolytope (u s) h) := by
      rw [← hmeas_smul (1 - t) h1mt_pos]; exact measureReal_mono hsub1 hfin_s
    have hle2 : volume.real (halfspacePolytope (u s) h) ≤ ((1 - t)⁻¹) ^ n * V0 := by
      rw [← hmeas_smul (1 - t)⁻¹ (inv_pos.mpr h1mt_pos)]; exact measureReal_mono hsub2 hfin0
    have hV0_nn : 0 ≤ V0 := ENNReal.toReal_nonneg
    have hq1 : |(1 - t) ^ n - 1| * (V0 + 1) < ε := (lt_div_iff₀ (by positivity)).mp hp1
    have hq2 : |((1 - t)⁻¹) ^ n - 1| * (V0 + 1) < ε := (lt_div_iff₀ (by positivity)).mp hp2
    have hq1' : |(1 - t) ^ n - 1| * V0 < ε :=
      (mul_le_mul_of_nonneg_left (by linarith : V0 ≤ V0 + 1) (abs_nonneg _)).trans_lt hq1
    have hq2' : |((1 - t)⁻¹) ^ n - 1| * V0 < ε :=
      (mul_le_mul_of_nonneg_left (by linarith : V0 ≤ V0 + 1) (abs_nonneg _)).trans_lt hq2
    rw [Real.dist_eq, abs_lt]
    change -ε < volume.real (halfspacePolytope (u s) h) - V0 ∧
      volume.real (halfspacePolytope (u s) h) - V0 < ε
    constructor
    · nlinarith [neg_le_abs ((1 - t) ^ n - 1), hV0_nn, hle1, hq1']
    · nlinarith [le_abs_self (((1 - t)⁻¹) ^ n - 1), hV0_nn, hle2, hq2']

private lemma exists_finset_eval_injective {N k : ℕ} {U : Set (Fin N → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ F : Finset (Fin N → ℝ), (∀ h ∈ F, h ∈ U) ∧
      ∀ P ∈ MvPolynomial.homogeneousSubmodule (Fin N) ℝ k,
        (∀ h ∈ F, MvPolynomial.eval h P = 0) → P = 0 := by
  classical
  have := finiteDimensional_homogeneousSubmodule N k
  let V := MvPolynomial.homogeneousSubmodule (Fin N) ℝ k
  let K : Finset (Fin N → ℝ) → Submodule ℝ V := fun F ↦
    { carrier := {P : V | ∀ h ∈ F, MvPolynomial.eval h P.val = 0}
      zero_mem' := fun h _ ↦ by simp
      add_mem' := fun hP hQ h hh ↦ by simp [hP h hh, hQ h hh]
      smul_mem' := fun a P hP h hh ↦ by simp [hP h hh] }
  have hstep : ∀ d : ℕ, ∀ F : Finset (Fin N → ℝ), (∀ h ∈ F, h ∈ U) →
      Module.finrank ℝ (K F) ≤ d →
      ∃ F' : Finset (Fin N → ℝ), (∀ h ∈ F', h ∈ U) ∧ K F' = ⊥ := by
    intro d; induction d with
    | zero =>
      intro F hFU hle
      exact ⟨F, hFU, (Submodule.finrank_eq_zero).mp (Nat.eq_zero_of_le_zero hle)⟩
    | succ d ih =>
      intro F hFU hle
      by_cases hbot : K F = ⊥
      · exact ⟨F, hFU, hbot⟩
      · obtain ⟨P, hPK, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        obtain ⟨h, hhU, hhP⟩ : ∃ h ∈ U, MvPolynomial.eval h P.val ≠ 0 := by
          by_contra hall; push Not at hall
          exact hP0 (Subtype.ext (mvPolynomial_eq_zero_of_eval_eq_zero_on_open hU hne hall))
        have hlt : K (insert h F) < K F := lt_of_le_of_ne
          (fun Q hQ h' hh' ↦ hQ h' (Finset.mem_insert_of_mem hh'))
          (fun heq ↦ hhP ((heq ▸ hPK) h (Finset.mem_insert_self h F)))
        exact ih (insert h F) (fun h' hh' ↦ (Finset.mem_insert.mp hh').elim (· ▸ hhU) (hFU h'))
          (by have := Submodule.finrank_lt_finrank_of_lt hlt; omega)
  obtain ⟨F, hFU, hbot⟩ := hstep (Module.finrank ℝ (K ∅)) ∅ (by simp) le_rfl
  refine ⟨F, hFU, fun P hP hzero ↦ ?_⟩
  have hmem : (⟨P, hP⟩ : V) ∈ (⊥ : Submodule ℝ V) := hbot ▸ hzero
  exact congr_arg Subtype.val ((Submodule.mem_bot ℝ).mp hmem)

/-- Signature-continuity invariance of `SatisfiesHodgeRiemann` along a continuous normal homotopy
preserving the combinatorial vertex set, cone membership of a strictly positive support vector
`h₀`, and Hard Lefschetz at every parameter value. -/
theorem satisfiesHodgeRiemann_iff_of_normal_homotopy {n N : ℕ}
    (Ts : ℝ → SimplePolytopeType n N) (hn : 2 ≤ n) {h₀ : Fin N → ℝ}
    (hh₀_pos : ∀ i : Fin N, 0 < h₀ i)
    (hverts : ∀ s, (Ts s).vertices = (Ts 0).vertices)
    (hcont : Continuous fun s ↦ (Ts s).normals)
    (hcone : ∀ s, h₀ ∈ (Ts s).cone)
    (hHL : ∀ s, (SatisfiesHardLefschetz (Ts s)) h₀) :
    (SatisfiesHodgeRiemann (Ts 0)) h₀ ↔ (SatisfiesHodgeRiemann (Ts 1)) h₀ := by
  classical
  have hNpos : 0 < N := by
    obtain ⟨I, hI⟩ := (Ts 0).vertices_nonempty
    obtain ⟨i, _⟩ := Finset.card_pos.mp (by rw [(Ts 0).card_vertex I hI]; omega : 0 < I.card)
    exact Fin.pos i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
  have := finiteDimensional_homogeneousSubmodule (m + 1) n
  let Vn := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ n
  let bV := Module.finBasis ℝ Vn
  let vcoord : ℝ → Fin (Module.finrank ℝ Vn) → ℝ :=
    fun s ↦ bV.repr ⟨(volumePoly (Ts s)), (isHomogeneous_volumePoly (Ts s))⟩
  have hvcoord_cont : Continuous vcoord := by
    rw [continuous_iff_continuousAt]; intro s₀
    let U : Set (Fin (m + 1) → ℝ) := (Ts s₀).cone ∩ {h | ∀ i, 0 < h i}
    have hUopen : IsOpen U := (Ts s₀).isOpen_cone.inter (by
      have heq : {h : Fin (m + 1) → ℝ | ∀ i, 0 < h i} =
          ⋂ i : Fin (m + 1), (fun h : Fin (m + 1) → ℝ ↦ h i) ⁻¹' Set.Ioi 0 := by ext h; simp
      rw [heq]; exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i))
    obtain ⟨F, hFU, hFinj⟩ := exists_finset_eval_injective (k := n) hUopen ⟨h₀, hcone s₀, hh₀_pos⟩
    let E : (Fin (Module.finrank ℝ Vn) → ℝ) →ₗ[ℝ] (F → ℝ) :=
      { toFun := fun c h ↦ MvPolynomial.eval h.val (bV.equivFun.symm c).val
        map_add' := fun c₁ c₂ ↦ by ext h; rw [map_add, Submodule.coe_add, map_add]; rfl
        map_smul' := fun a c ↦ by
          ext h; rw [map_smul, SetLike.val_smul, MvPolynomial.smul_eq_C_mul, map_mul,
            MvPolynomial.eval_C]; rfl }
    have hE_ker : LinearMap.ker E = ⊥ := LinearMap.ker_eq_bot.mpr fun c₁ c₂ hEq ↦ by
      apply bV.equivFun.symm.injective; apply Subtype.ext; apply sub_eq_zero.mp
      exact hFinj _ (Submodule.sub_mem _ (bV.equivFun.symm c₁).property
          (bV.equivFun.symm c₂).property)
        fun h hh ↦ by
          have h1 : MvPolynomial.eval h (bV.equivFun.symm c₁).val =
              MvPolynomial.eval h (bV.equivFun.symm c₂).val := congr_fun hEq ⟨h, hh⟩
          rw [map_sub, h1, sub_self]
    obtain ⟨L, hLE⟩ := E.exists_leftInverse_of_injective hE_ker
    have hEv_cont : ContinuousAt (fun s ↦ E (vcoord s)) s₀ := by
      rw [continuousAt_pi]; intro ⟨h, hhF⟩
      obtain ⟨hh_cone, hh_pos⟩ := hFU h hhF
      obtain ⟨R, hRpos, hev⟩ := eventually_in_cone_of_normal_cont (Ts s₀) hn hh_cone hh_pos
        rfl (fun s ↦ (Ts s).norm_normals) hcont.continuousAt
      have hvol_cont := continuousAt_volume_real_halfspacePolytope_normals
        (u := fun s ↦ (Ts s).normals) hh_pos hRpos hcont.continuousAt (hev.mono fun s hs ↦ hs.2.1)
      refine hvol_cont.congr ?_
      filter_upwards [hev] with s ⟨hli_s, _, hcone_s⟩
      have hcone_Ts : h ∈ (Ts s).cone := by
        have hverts_eq : (Ts s).vertices = (Ts s₀).vertices := by rw [hverts s, hverts s₀]
        let T' : SimplePolytopeType n (m + 1) :=
          { normals := (Ts s).normals
            norm_normals := (Ts s).norm_normals
            vertices := (Ts s₀).vertices
            vertices_nonempty := (Ts s₀).vertices_nonempty
            card_vertex := (Ts s₀).card_vertex
            linIndep_vertex := hli_s
            incident_facet := (Ts s₀).incident_facet }
        have hTeq : Ts s = T' := by
          cases hTs : Ts s with
          | mk n1 n2 v1 v2 v3 v4 v5 =>
            dsimp only [T']
            simp only [hTs] at hverts_eq ⊢
            subst hverts_eq; rfl
        rw [hTeq]; exact hcone_s hli_s
      change volume.real (halfspacePolytope (Ts s).normals h) =
        MvPolynomial.eval h (bV.equivFun.symm (vcoord s)).val
      have hbv : bV.equivFun.symm (vcoord s) =
        ⟨(volumePoly (Ts s)), (isHomogeneous_volumePoly (Ts s))⟩ :=
        bV.equivFun.symm_apply_apply _
      rw [hbv, (eval_volumePoly_eq_volume_real (Ts s)) hn hcone_Ts]
    have hcomp : vcoord = fun s ↦ L (E (vcoord s)) :=
      funext fun s ↦ (LinearMap.congr_fun hLE (vcoord s)).symm
    rw [hcomp]; exact L.continuous_of_finiteDimensional.continuousAt.comp hEv_cont
  -- Step 2: `hilbertFun` is locally constant via `exists_isGenericFunctional`.
  have hhilb_lc : ∀ k : ℕ, IsLocallyConstant
      (fun s : ℝ ↦ MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal (Ts s)) k) := fun k ↦ by
    rw [IsLocallyConstant.iff_eventually_eq]; intro s₀
    obtain ⟨c, hc⟩ := (exists_isGenericFunctional (Ts s₀)) (hcone s₀)
    have hveq : ∀ s, (Ts s).vertices = (Ts s₀).vertices := fun s ↦ by rw [hverts s, hverts s₀]
    have hvpt_cont : ∀ I ∈ (Ts s₀).vertices,
        ContinuousAt (fun s ↦ (Ts s).vertexPoint I h₀) s₀ := fun I hI ↦ by
      obtain ⟨f, hf_cont, hf_eq⟩ := continuousAt_vertexSolve ((Ts s₀).card_vertex I hI)
        hcont.continuousAt ((Ts s₀).linIndep_vertex I hI) (fun i : I ↦ h₀ i.val)
      exact hf_cont.congr (hf_eq.mono fun s hs ↦ (Ts s).eq_vertexPoint_of_inner_eq
        ((hveq s).symm ▸ hI) fun i hi ↦ hs.2 ⟨i, hi⟩)
    have hdual_cont : ∀ (I : Finset (Fin (m + 1))) (hI : I ∈ (Ts s₀).vertices) (i : I),
        ContinuousAt (fun s ↦
          ((Ts s).vertexInnerEquiv ((hveq s).symm ▸ hI)).symm (Pi.single i (-1 : ℝ))) s₀ :=
      fun I hI i ↦ by
        obtain ⟨f, hf_cont, hf_eq⟩ := continuousAt_vertexSolve ((Ts s₀).card_vertex I hI)
          hcont.continuousAt ((Ts s₀).linIndep_vertex I hI) (Pi.single i (-1 : ℝ))
        refine hf_cont.congr (hf_eq.mono fun s hs ↦ ((Ts s).vertexInnerEquiv
          ((hveq s).symm ▸ hI)).injective ?_)
        ext j; rw [LinearEquiv.apply_symm_apply, vertexInnerEquiv_apply]; exact hs.2 j
    have hdist_ev : ∀ᶠ s in nhds s₀, ∀ I ∈ (Ts s₀).vertices, ∀ J ∈ (Ts s₀).vertices, I ≠ J →
        ⟪(Ts s).vertexPoint I h₀, c⟫ ≠ ⟪(Ts s).vertexPoint J h₀, c⟫ := by
      rw [Filter.eventually_all]; intro I; by_cases hI : I ∈ (Ts s₀).vertices
      · refine Filter.Eventually.mono (Filter.eventually_all.mpr fun J ↦ ?_) fun s hs _ ↦ hs
        by_cases hJ : J ∈ (Ts s₀).vertices
        · by_cases hne : I ≠ J
          · filter_upwards [(((hvpt_cont I hI).inner continuousAt_const).sub
              ((hvpt_cont J hJ).inner continuousAt_const)).eventually_ne
              (sub_ne_zero.mpr (((isGenericFunctional_iff _ _ _).mp hc).1 I hI J hJ hne))]
              with s hs _ _ using sub_ne_zero.mp hs
          · exact Filter.Eventually.of_forall fun _ _ h ↦ (hne h).elim
        · exact Filter.Eventually.of_forall fun _ hJ' _ ↦ (hJ hJ').elim
      · exact Filter.Eventually.of_forall fun _ hI' _ _ _ ↦ (hI hI').elim
    have hsign_ev : ∀ᶠ s in nhds s₀, ∀ (I : Finset (Fin (m + 1))) (hI : I ∈ (Ts s₀).vertices)
        (i : I), ⟪((Ts s).vertexInnerEquiv ((hveq s).symm ▸ hI)).symm (Pi.single i (-1)), c⟫ ≠ 0 ∧
        (⟪((Ts s).vertexInnerEquiv ((hveq s).symm ▸ hI)).symm (Pi.single i (-1)), c⟫ < 0 ↔
          ⟪((Ts s₀).vertexInnerEquiv hI).symm (Pi.single i (-1)), c⟫ < 0) := by
      rw [Filter.eventually_all]; intro I; by_cases hI : I ∈ (Ts s₀).vertices
      · have hall_i : ∀ᶠ s in nhds s₀, ∀ i : I,
            ⟪((Ts s).vertexInnerEquiv ((hveq s).symm ▸ hI)).symm (Pi.single i (-1)), c⟫ ≠ 0 ∧
            (⟪((Ts s).vertexInnerEquiv ((hveq s).symm ▸ hI)).symm (Pi.single i (-1)), c⟫ < 0 ↔
              ⟪((Ts s₀).vertexInnerEquiv hI).symm (Pi.single i (-1)), c⟫ < 0) := by
          rw [Filter.eventually_all]; intro i
          have hc_i : ContinuousAt (fun s ↦
              ⟪((Ts s).vertexInnerEquiv ((hveq s).symm ▸ hI)).symm (Pi.single i (-1 : ℝ)), c⟫) s₀ :=
            ContinuousAt.inner (𝕜 := ℝ) (hdual_cont I hI i) continuousAt_const
          have hne0 := ((isGenericFunctional_iff _ _ _).mp hc).2 I hI i.val i.property
          rcases lt_or_gt_of_ne hne0 with hlt | hgt
          · exact (hc_i.eventually (gt_mem_nhds hlt)).mono fun _ hs ↦
              ⟨hs.ne, ⟨fun _ ↦ hlt, fun _ ↦ hs⟩⟩
          · exact (hc_i.eventually (lt_mem_nhds hgt)).mono fun _ hs ↦
              ⟨hs.ne', ⟨fun h ↦ (not_lt.mpr hs.le h).elim, fun h ↦ (not_lt.mpr hgt.le h).elim⟩⟩
        exact hall_i.mono fun _ hs _ ↦ hs
      · exact Filter.Eventually.of_forall fun _ hI' _ ↦ (hI hI').elim
    filter_upwards [hdist_ev, hsign_ev] with s hdist hsign
    have hgen_s : (IsGenericFunctional (Ts s)) h₀ c := (isGenericFunctional_iff _ _ _).mpr
      ⟨fun I hI J hJ hne ↦ hdist I ((hveq s) ▸ hI) J ((hveq s) ▸ hJ) hne,
       fun I hI i hi ↦ (hsign I ((hveq s) ▸ hI) ⟨i, hi⟩).1⟩
    rw [(hilbertFun_polytopeAnnIdeal_eq_card_downFacets (Ts s)) hn (hcone s) hgen_s k,
      (hilbertFun_polytopeAnnIdeal_eq_card_downFacets (Ts s₀)) hn (hcone s₀) hc k]
    have hdown_eq : ∀ (I : Finset (Fin (m + 1))) (hI0 : I ∈ (Ts s₀).vertices)
        (hIs : I ∈ (Ts s).vertices), (downFacets (Ts s)) c hIs = (downFacets (Ts s₀)) c hI0 :=
      fun I hI0 hIs ↦ by
        ext i; rw [mem_downFacets_iff, mem_downFacets_iff]
        exact ⟨fun ⟨hi, hlt⟩ ↦ ⟨hi, (hsign I hI0 ⟨i, hi⟩).2.mp hlt⟩,
               fun ⟨hi, hlt⟩ ↦ ⟨hi, (hsign I hI0 ⟨i, hi⟩).2.mpr hlt⟩⟩
    refine Finset.card_bij (fun I _ ↦ (⟨I.val, (hveq s) ▸ I.property⟩ : ↥(Ts s₀).vertices)) ?_
      (fun I₁ _ I₂ _ h ↦ Subtype.ext (congr_arg (Subtype.val : ↥(Ts s₀).vertices → _) h)) ?_
    · intro I hI
      rw [Finset.mem_filter] at hI ⊢
      have hI0 : I.val ∈ (Ts s₀).vertices := (hveq s) ▸ I.property
      exact ⟨Finset.mem_attach _ _, by rw [← hdown_eq I.val hI0 I.property]; exact hI.2⟩
    · intro I hI
      rw [Finset.mem_filter] at hI
      have hIs : I.val ∈ (Ts s).vertices := (hveq s).symm ▸ I.property
      exact ⟨⟨I.val, hIs⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by rw [hdown_eq I.val I.property hIs]; exact
            hI.2⟩,
        rfl⟩
  -- Step 3: Pull back `lefschetzBilinForm` to `Fin d → ℝ` and apply `eventually_sigPos_le_of_cont`.
  have hsig_const : ∀ (k : ℕ) (hk : 2 * k ≤ n),
      _root_.sigPos ((lefschetzBilinForm (Ts 0)) h₀ k hk).toQuadraticMap =
        _root_.sigPos ((lefschetzBilinForm (Ts 1)) h₀ k hk).toQuadraticMap ∧
      _root_.sigNeg ((lefschetzBilinForm (Ts 0)) h₀ k hk).toQuadraticMap =
        _root_.sigNeg ((lefschetzBilinForm (Ts 1)) h₀ k hk).toQuadraticMap := fun k hk ↦ by
    have := finiteDimensional_homogeneousSubmodule (m + 1) k
    let Wk := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ k
    let bW := Module.finBasis ℝ Wk
    let d := Module.finrank ℝ Wk
    let Q : ℝ → _root_.QuadraticForm ℝ (Fin d → ℝ) := fun s ↦
      ((lefschetzBilinForm (Ts s)) h₀ k hk).toQuadraticMap.comp
        ((Submodule.mkQ _).comp bW.equivFun.symm.toLinearMap)
    have hQ_cont : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ Q p.1 p.2) := by
      let C : Fin d → Fin d → Fin (Module.finrank ℝ Vn) → ℝ := fun i j l ↦
        (-1 : ℝ) ^ k * MvPolynomial.constantCoeff
          (polyDiffOp ((supportLinearFormN h₀) ^ (n - 2 * k) * (bW i).val * (bW j).val) (bV l).val)
      have hform : (fun p : ℝ × (Fin d → ℝ) ↦ Q p.1 p.2) = fun p ↦
          ∑ l, ∑ j, ∑ i, p.2 i * p.2 j * vcoord p.1 l * C i j l := by
        ext ⟨s, v⟩
        change (lefschetzBilinForm (Ts s)) h₀ k hk (Submodule.Quotient.mk (bW.equivFun.symm v))
          (Submodule.Quotient.mk (bW.equivFun.symm v)) = _
        rw [(lefschetzBilinForm_apply (Ts s))]
        have hP : (bW.equivFun.symm v).val = ∑ i, v i • (bW i).val := by
          rw [bW.equivFun_symm_apply, Submodule.coe_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ rfl
        have hV : (volumePoly (Ts s)) = ∑ l, vcoord s l • (bV l).val := by
          have h1 := congr_arg Subtype.val
            (bV.sum_repr ⟨(volumePoly (Ts s)), (isHomogeneous_volumePoly (Ts s))⟩)
          rw [Submodule.coe_sum] at h1
          exact h1.symm
        have hcc_smul : ∀ (a : ℝ) (F : MvPolynomial (Fin (m + 1)) ℝ),
            MvPolynomial.constantCoeff (a • F) = a * MvPolynomial.constantCoeff F := fun a F ↦ by
          rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.constantCoeff_C]
        conv_lhs => rw [hP, hV]
        simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum,
          map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hcc_smul]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [C]; ring
      rw [hform]; fun_prop
    have hsurj : ∀ s, Function.Surjective
        ((Submodule.comap (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ k).subtype
          (Submodule.restrictScalars ℝ (polytopeAnnIdeal (Ts s)))).mkQ.comp
            bW.equivFun.symm.toLinearMap) := fun s ↦
      (Submodule.mkQ_surjective _).comp bW.equivFun.symm.surjective
    have hsigPos_eq : ∀ s, _root_.sigPos (Q s) =
        _root_.sigPos ((lefschetzBilinForm (Ts s)) h₀ k hk).toQuadraticMap := fun s ↦
      QuadraticForm.sigPos_comp_of_surjective _ (hsurj s)
    have hsigNeg_eq : ∀ s, _root_.sigNeg (Q s) =
        _root_.sigNeg ((lefschetzBilinForm (Ts s)) h₀ k hk).toQuadraticMap := fun s ↦
      QuadraticForm.sigNeg_comp_of_surjective _ (hsurj s)
    have hsum_eq : ∀ s, _root_.sigPos (Q s) + _root_.sigNeg (Q s) =
        MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal (Ts s)) k := fun s ↦ by
      rw [hsigPos_eq s, hsigNeg_eq s]
      have := finiteDimensional_gradedQuotient (m + 1) (polytopeAnnIdeal (Ts s)) k
      have hker_pol : LinearMap.ker
          ((lefschetzBilinForm (Ts s)) h₀ k hk).toQuadraticMap.polarBilin = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro x hx
        have hker : x ∈ ((lefschetzBilinForm (Ts s)) h₀ k hk).ker := by
          rw [LinearMap.mem_ker]
          apply LinearMap.ext; intro y
          have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
          rw [LinearMap.BilinMap.polarBilin_toQuadraticMap] at h0
          simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.zero_apply] at h0 ⊢
          have hsymm := ((isSymm_lefschetzBilinForm (Ts s)) h₀ k hk).eq y x
          linarith
        rw [(ker_lefschetzBilinForm_eq_ker_lefschetzPowMap (Ts s)),
          LinearMap.ker_eq_bot.mpr (((satisfiesHardLefschetz_iff _ _).mp (hHL s)) k hk),
          Submodule.mem_bot] at hker; exact hker
      have hnd : ((lefschetzBilinForm (Ts s)) h₀ k hk).toQuadraticMap.Nondegenerate :=
        ⟨le_bot_iff.mp fun x hx ↦ hker_pol ▸ QuadraticMap.radical_le_ker_polarBilin hx,
         by rw [hker_pol]; simp⟩
      exact QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hnd
    have hlc_both : IsLocallyConstant (fun s : ℝ ↦ _root_.sigPos (Q s)) ∧
        IsLocallyConstant (fun s : ℝ ↦ _root_.sigNeg (Q s)) := by
      constructor <;> rw [IsLocallyConstant.iff_eventually_eq] <;> intro s₀ <;>
        (have hneg : ∀ᶠ s in nhds s₀, _root_.sigNeg (Q s₀) ≤ _root_.sigNeg (Q s) := by
           simpa only [sigPos_neg] using eventually_sigPos_le_of_cont (Q := fun s ↦ -Q s)
             hQ_cont.neg s₀
         have hhilb_ev : ∀ᶠ s in nhds s₀,
             MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal (Ts s)) k =
               MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal (Ts s₀)) k :=
           ((IsLocallyConstant.iff_eventually_eq _).mp (hhilb_lc k)) s₀
         filter_upwards [eventually_sigPos_le_of_cont hQ_cont s₀, hneg, hhilb_ev] with s hp hn' hs
         have := hsum_eq s; have := hsum_eq s₀; omega)
    exact ⟨by rw [← hsigPos_eq 0, ← hsigPos_eq 1]
              exact hlc_both.1.apply_eq_of_isPreconnected isPreconnected_univ
                (Set.mem_univ 0) (Set.mem_univ 1),
           by rw [← hsigNeg_eq 0, ← hsigNeg_eq 1]
              exact hlc_both.2.apply_eq_of_isPreconnected isPreconnected_univ
                (Set.mem_univ 0) (Set.mem_univ 1)⟩
  rw [(satisfiesHodgeRiemann_iff_sig_of_hl (Ts 0)) (hHL 0),
    (satisfiesHodgeRiemann_iff_sig_of_hl (Ts 1)) (hHL 1)]
  exact ⟨fun ⟨h0, hstep⟩ ↦ ⟨fun hk0 ↦ by rw [← (hsig_const 0 hk0).2]; exact h0 hk0,
      fun k hk ↦ by rw [← (hsig_const (k + 1) hk).2, ← (hsig_const k (by omega)).1]
                    exact hstep k hk⟩,
    fun ⟨h0, hstep⟩ ↦ ⟨fun hk0 ↦ by rw [(hsig_const 0 hk0).2]; exact h0 hk0,
      fun k hk ↦ by rw [(hsig_const (k + 1) hk).2, (hsig_const k (by omega)).1]
                    exact hstep k hk⟩⟩

/-! ### Section 3: Non-Degenerate Witness -/

/-- Concrete non-degenerate witness: in `ℝ²`, there exists a 3-element normal family in general
position, and also a 3-element unit-normal family with antipodal normals failing general
position. -/
theorem genPosNormals_witness_two :
    (∃ u : Fin 3 → EuclideanSpace ℝ (Fin 2), GenPosNormals u) ∧
      ∃ u : Fin 3 → EuclideanSpace ℝ (Fin 2), (∀ i, ‖u i‖ = 1) ∧ ¬ GenPosNormals u := by
  refine ⟨exists_genPosNormals 2 3,
    fun i ↦ if i = 0 then EuclideanSpace.single 0 1
      else if i = 1 then -EuclideanSpace.single 0 1
      else EuclideanSpace.single 1 1,
    fun i ↦ by fin_cases i <;> simp, fun hgp ↦ ?_⟩
  have hli := hgp ({0, 1} : Finset (Fin 3)) (by decide)
  have h01 : ({0, 1} : Finset (Fin 3)).attach = {⟨0, by simp⟩, ⟨1, by simp⟩} := by decide
  have hsum : ∑ i : ({0, 1} : Finset (Fin 3)),
      (1 : ℝ) • (if i.val = 0 then EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
        else if i.val = 1 then -EuclideanSpace.single 0 1
        else EuclideanSpace.single 1 1) = 0 := by
    rw [Finset.univ_eq_attach, h01, Finset.sum_pair (by decide)]
    simp
  have h0 := (Fintype.linearIndependent_iff.mp hli (fun _ ↦ 1) hsum) ⟨0, by simp⟩
  norm_num at h0

end SimplePolytopeType

end PaperLib.Convex
