/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SemialgebraicLift
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SimplicialAttach
public import TauCeti.Geometry.RealAlgebraic.HermitianProjectorEmbedding
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology
public import TauCeti.Topology.Algebra.Projectivization.ZeroLocus

/-!
# Triangulation of Compact Semialgebraic Sets and Complex Projective Zero Loci

This module proves the compact semialgebraic triangulation theorem and its consequence for
complex projective space with finitely many projective algebraic zero loci. The proof proceeds by
induction on the ambient dimension `n`, lifting a base triangulation across a sheared adapted
cylindrical algebraic decomposition cell-piece by cell-piece in nondecreasing simplex dimension
using the radial cone maps of `SimplicialBand`, the attachment theorems of `SimplicialAttach`,
and the root-extension lemmas of `SemialgebraicLift`.

## Main declarations

* `AlgebraicGeometry.exists_triangulation_compact_semialgebraic`: every compact semialgebraic
  subset `S ⊆ ℝⁿ` together with finitely many closed semialgebraic subsets `T_j ⊆ S` admits a
  finite simplicial triangulation `Φ : Realization K ≃ₜ S` under which each `T_j` is realized by
  a subcomplex `P_j ≤ K`.
* `AlgebraicGeometry.exists_triangulation_complexProjectiveZeroLoci`: `ℙ^N(ℂ)` together with
  finitely many projective algebraic zero loci defined by finite families of homogeneous
  polynomials admits a finite simplicial triangulation realizing each zero locus as a subcomplex.
-/

public section

noncomputable section

open Set Topology MvPolynomial Polynomial TauCeti TauCeti.SetLike AbstractSimplicialComplex
open scoped LinearAlgebra.Projectivization

namespace AlgebraicGeometry

/-! ### Inductive step of the compact semialgebraic triangulation theorem -/

private theorem exists_triangulation_step_succ {n k : ℕ}
    (ih : ∀ {k' : ℕ} {S : Set (Fin n → ℝ)}, IsCompact S → IsSemialgebraic S →
      ∀ {T : Fin k' → Set (Fin n → ℝ)}, (∀ j, T j ⊆ S) → (∀ j, IsClosed (T j)) →
        (∀ j, IsSemialgebraic (T j)) →
        ∃ (m : ℕ) (K : AbstractSimplicialComplex (Fin m)) (Φ : Realization K ≃ₜ S)
          (P : Fin k' → PreAbstractSimplicialComplex (Fin m)),
          (∀ j, P j ≤ K.toPreAbstractSimplicialComplex) ∧
          ∀ j (x : Realization K), (Φ x : Fin n → ℝ) ∈ T j ↔ x.val.support ∈ P j)
    {S : Set (Fin (n + 1) → ℝ)} (hScomp : IsCompact S) (hSsa : IsSemialgebraic S)
    {T : Fin k → Set (Fin (n + 1) → ℝ)} (hTsub : ∀ j, T j ⊆ S) (hTclosed : ∀ j, IsClosed (T j))
    (hTsa : ∀ j, IsSemialgebraic (T j)) :
    ∃ (m : ℕ) (K : AbstractSimplicialComplex (Fin m)) (Φ : Realization K ≃ₜ S)
      (P : Fin k → PreAbstractSimplicialComplex (Fin m)),
      (∀ j, P j ≤ K.toPreAbstractSimplicialComplex) ∧
      ∀ j (x : Realization K), (Φ x : Fin (n + 1) → ℝ) ∈ T j ↔ x.val.support ∈ P j := by
  classical
  -- Step 0: handle empty `S`.
  by_cases hSne : S.Nonempty
  swap
  · have hSempty : S = ∅ := not_nonempty_iff_eq_empty.mp hSne
    subst hSempty
    obtain ⟨m, K, Φ, hno⟩ := exists_triangulation_empty (Y := Fin (n + 1) → ℝ)
    refine ⟨m, K, Φ, fun _ ↦ ⊥, fun _ ↦ bot_le, fun j x ↦ ?_⟩
    exact (hno _ (support_mem K x)).elim
  -- Step 1: collect defining polynomials for `S` and `T j`, shear to constant fiber degree,
  -- and add horizontal bounding-box hyperplanes `X 0 ± M`.
  obtain ⟨mS, pS, ΦS, hSeq⟩ := hSsa.exists_eq_setOf_sign_eval
  have hTform : ∀ j, ∃ (mT : ℕ) (pT : Fin mT → MvPolynomial (Fin (n + 1)) ℝ)
      (ΦT : (Fin mT → SignType) → Prop),
      T j = {y | ΦT fun i ↦ SignType.sign (MvPolynomial.eval y (pT i))} :=
    fun j ↦ (hTsa j).exists_eq_setOf_sign_eval
  choose mT pT ΦT hTeq using hTform
  let P₀ : Finset (MvPolynomial (Fin (n + 1)) ℝ) :=
    Finset.univ.image pS ∪ Finset.univ.biUnion fun j : Fin k ↦ Finset.univ.image (pT j)
  obtain ⟨v, hv⟩ := exists_shear_constant_degree P₀
  let S' : Set (Fin (n + 1) → ℝ) := shearHomeomorph v ⁻¹' S
  let T' : Fin k → Set (Fin (n + 1) → ℝ) := fun j ↦ shearHomeomorph v ⁻¹' (T j)
  have hS'comp : IsCompact S' := (shearHomeomorph v).isClosedEmbedding.isCompact_preimage hScomp
  have hS'closed : IsClosed S' := hS'comp.isClosed
  have hS'sa : IsSemialgebraic S' := isSemialgebraic_preimage_shearLinearEquiv v hSsa
  have hT'closed (j : Fin k) : IsClosed (T' j) :=
    (hTclosed j).preimage (shearHomeomorph v).continuous
  have hS'eq : S' = {y | ΦS fun i ↦ SignType.sign (MvPolynomial.eval y (shearPoly v (pS i)))} := by
    ext y; simp [S', hSeq, eval_shearPoly]
  have hT'eq (j : Fin k) :
      T' j = {y | ΦT j fun i ↦ SignType.sign (MvPolynomial.eval y (shearPoly v (pT j i)))} := by
    ext y; simp [T', hTeq j, eval_shearPoly]
  -- Choose `M > 0` strictly bounding `|y 0|` on `S'`.
  obtain ⟨M₀, hM₀⟩ :=
    (hS'comp.image (continuous_apply (0 : Fin (n + 1)))).isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max M₀ 0 + 1
  have hS'bound : ∀ y ∈ S', -M < y 0 ∧ y 0 < M := by
    intro y hy
    have hle : |y 0| ≤ M₀ := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hM₀ ⟨y, hy, rfl⟩
    have hM0le : M₀ < M := by dsimp only [M]; linarith [le_max_left M₀ 0]
    have habs := abs_le.mp hle
    exact ⟨by linarith, by linarith⟩
  let pLow : MvPolynomial (Fin (n + 1)) ℝ := MvPolynomial.X 0 + MvPolynomial.C M
  let pHigh : MvPolynomial (Fin (n + 1)) ℝ := MvPolynomial.X 0 - MvPolynomial.C M
  have hpLow_map (x : Fin n → ℝ) :
      (MvPolynomial.finSuccEquiv ℝ n pLow).map (MvPolynomial.eval x) =
        Polynomial.X + Polynomial.C M := by
    simp [pLow, map_add, MvPolynomial.finSuccEquiv_apply]
  have hpHigh_map (x : Fin n → ℝ) :
      (MvPolynomial.finSuccEquiv ℝ n pHigh).map (MvPolynomial.eval x) =
        Polynomial.X - Polynomial.C M := by
    simp [pHigh, map_sub, MvPolynomial.finSuccEquiv_apply]
  let F : Finset (MvPolynomial (Fin (n + 1)) ℝ) :=
    (P₀.filter (· ≠ 0)).image (shearPoly v) ∪ {pLow, pHigh}
  -- Every polynomial `q ∈ F` has constant fiber degree and is nonzero on every fiber.
  have hF_const_deg : ∀ q ∈ F, ∃ d : ℕ, ∀ x : Fin n → ℝ,
      ((MvPolynomial.finSuccEquiv ℝ n q).map (MvPolynomial.eval x)).degree = (d : WithBot ℕ) ∧
      (MvPolynomial.finSuccEquiv ℝ n q).map (MvPolynomial.eval x) ≠ 0 := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq1 | hq2
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq1
      obtain ⟨hpP₀, hpne⟩ := Finset.mem_filter.mp hp
      exact ⟨p.totalDegree, fun x ↦ hv p hpP₀ hpne x⟩
    · rcases Finset.mem_insert.mp hq2 with rfl | hq3
      · refine ⟨1, fun x ↦ ?_⟩
        rw [hpLow_map x]
        exact ⟨Polynomial.degree_X_add_C M, Polynomial.X_add_C_ne_zero M⟩
      · have hqH : q = pHigh := Finset.mem_singleton.mp hq3
        subst hqH
        refine ⟨1, fun x ↦ ?_⟩
        rw [hpHigh_map x]
        exact ⟨Polynomial.degree_X_sub_C M, Polynomial.X_sub_C_ne_zero M⟩
  -- Step 2: form Collins projection CAD `𝒟` of `ℝⁿ` and recurse on `S_base := Fin.tail '' S'`.
  let G : Finset (MvPolynomial (Fin n) ℝ)[X] := F.image (MvPolynomial.finSuccEquiv ℝ n)
  obtain ⟨𝒟, h𝒟, h𝒟_sign⟩ := exists_isCAD_signInvariant G.collinsProjection
  have hDel_ex : ∀ C (hC : C ∈ 𝒟),
      Nonempty (Delineation fun (g : G) (x : C) ↦ g.val.map (MvPolynomial.eval x.val)) := by
    intro C hC
    exact nonempty_delineation_of_signInvariant_collinsProjection (φ := RingHom.id ℝ)
      (h𝒟.isConnected hC).isPreconnected fun q hq ↦ by
        simpa only [MvPolynomial.eval₂_id] using h𝒟_sign q hq C hC
  let Dcell (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) :
      Delineation (fun (g : G) (x : C) ↦ g.val.map (MvPolynomial.eval x.val)) :=
    Classical.choice (hDel_ex C hC)
  -- Helper: every `pS i` (and `pT j i`) is sign-invariant on every stack cell of `Dcell C hC`.
  have hS'_cell_dich (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟)
      {E : Set (Fin (n + 1) → ℝ)} (hE : E ∈ stackCells C (Dcell C hC).root) :
      (E ⊆ S' ∨ Disjoint E S') ∧ ∀ j, E ⊆ T' j ∨ Disjoint E (T' j) := by
    have hsign_of_mem : ∀ p ∈ P₀,
        SignInvariant (fun y ↦ MvPolynomial.eval y (shearPoly v p)) E := by
      intro p hp
      by_cases hp0 : p = 0
      · subst hp0
        exact (TauCeti.signInvariant_const 0).congr fun _ _ ↦ by simp
      · have hqF : shearPoly v p ∈ F :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hp0⟩))
        have hqG : MvPolynomial.finSuccEquiv ℝ n (shearPoly v p) ∈ G :=
          Finset.mem_image_of_mem _ hqF
        simpa only [MvPolynomial.eval₂_id] using
          (Dcell C hC).signInvariant_eval₂_of_mem_stackCells (φ := RingHom.id ℝ) hqG hE
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [hS'eq]
      exact subset_or_disjoint_setOf_sign (fun i ↦ hsign_of_mem (pS i)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) ΦS
    · rw [hT'eq j]
      exact subset_or_disjoint_setOf_sign (fun i ↦ hsign_of_mem (pT j i)
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))) (ΦT j)
  -- Helper: on every cell `C ∈ 𝒟`, `-M` and `+M` are roots of `Dcell C hC`.
  have hDcell_bounds (C : Set (Fin n → ℝ)) (hC : C ∈ 𝒟) (x : C) :
      (∃ i : Fin (Dcell C hC).count, (Dcell C hC).root i x = -M) ∧
      (∃ i : Fin (Dcell C hC).count, (Dcell C hC).root i x = M) := by
    have hpLowF : pLow ∈ F := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have hpHighF : pHigh ∈ F :=
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    let gL : G := ⟨MvPolynomial.finSuccEquiv ℝ n pLow, Finset.mem_image_of_mem _ hpLowF⟩
    let gH : G := ⟨MvPolynomial.finSuccEquiv ℝ n pHigh, Finset.mem_image_of_mem _ hpHighF⟩
    constructor
    · exact (Dcell C hC).exists_root_eq gL x
        (by rw [hpLow_map x.val]; exact Polynomial.X_add_C_ne_zero M)
        (-M) (by rw [Polynomial.IsRoot, hpLow_map x.val]; simp)
    · exact (Dcell C hC).exists_root_eq gH x
        (by rw [hpHigh_map x.val]; exact Polynomial.X_sub_C_ne_zero M)
        M (by rw [Polynomial.IsRoot, hpHigh_map x.val]; simp)
  -- Base projection `S_base := Fin.tail '' S'`.
  let S_base : Set (Fin n → ℝ) := Fin.tail '' S'
  have htail_cont : Continuous (Fin.tail : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) :=
    continuous_pi fun i ↦ continuous_apply i.succ
  have hSbase_comp : IsCompact S_base := hS'comp.image htail_cont
  have hSbase_sa : IsSemialgebraic S_base :=
    HasSemialgebraicProjections.isSemialgebraic_image_tail hS'sa
  -- Enumerate `𝒟` and apply the induction hypothesis to `(S_base, closure C ∩ S_base)`.
  have : Fintype 𝒟 := h𝒟.finite.fintype
  let r : ℕ := Fintype.card 𝒟
  let e𝒟 : 𝒟 ≃ Fin r := Fintype.equivFin 𝒟
  let T_base : Fin r → Set (Fin n → ℝ) := fun a ↦ closure (e𝒟.symm a).val ∩ S_base
  obtain ⟨m₀, L, ψ, Q_base, hQ_base_le, hQ_base_iff⟩ := ih hSbase_comp hSbase_sa
    (T := T_base) (fun _ ↦ inter_subset_right)
    (fun _ ↦ isClosed_closure.inter hSbase_comp.isClosed)
    (fun a ↦ (h𝒟.isSemialgebraic (e𝒟.symm a).property).closure.inter hSbase_sa)
  -- Every simplex `σ ∈ L` maps its open simplex into a unique CAD cell `C_of σ ∈ 𝒟`.
  have hcell_ex (σ : Finset (Fin m₀)) (hσ : σ ∈ L) :
      ∃! C, C ∈ 𝒟 ∧ ∀ x : Realization L, x.val.support = σ → (ψ x : Fin n → ℝ) ∈ C := by
    refine exists_unique_cad_cell_of_closure_subcomplex h𝒟 ψ
      (fun C hC ↦ Q_base (e𝒟 ⟨C, hC⟩)) (fun C hC x ↦ ?_) hσ
    have hiff := hQ_base_iff (e𝒟 ⟨C, hC⟩) x
    have heq : (e𝒟.symm (e𝒟 ⟨C, hC⟩)).val = C := congrArg Subtype.val (e𝒟.symm_apply_apply ⟨C, hC⟩)
    simpa [T_base, heq, (ψ x).property] using hiff
  choose C_of hC_of using fun (σ : Face L) ↦ (hcell_ex σ.val σ.property).exists
  have hC_mem (σ : Face L) : C_of σ ∈ 𝒟 := (hC_of σ).1
  have hC_map (σ : Face L) {x : Realization L} (hx : x.val.support = σ.val) :
      (ψ x : Fin n → ℝ) ∈ C_of σ := (hC_of σ).2 x hx
  let D_of (σ : Face L) := Dcell (C_of σ) (hC_mem σ)
  -- Step 3: continuously extend every root function of `D_of σ` to `StandardSimplex σ.1`.
  have hrootExt_ex (σ : Face L) (i : Fin (D_of σ).count) :
      ∃ (gExt : StandardSimplex σ.val → ℝ) (g : G),
        Continuous gExt ∧
        (∀ t (ht : t.val.support = σ.val), gExt t = (D_of σ).root i
          ⟨(ψ (faceInclusion L σ t) : Fin n → ℝ),
            hC_map σ (by rw [faceInclusion_val]; exact ht)⟩) ∧
        (∀ t : StandardSimplex σ.val,
          (g.val.map (MvPolynomial.eval (ψ (faceInclusion L σ t) : Fin n →
              ℝ))).IsRoot (gExt t)) := by
    obtain ⟨g, hmult_pos⟩ := (D_of σ).exists_multiplicity_pos i
    obtain ⟨q, hqF, hqg⟩ := Finset.mem_image.mp g.property
    obtain ⟨d, hd⟩ := hF_const_deg q hqF
    let Q_g : StandardSimplex σ.val → ℝ[X] := fun t ↦
      g.val.map (MvPolynomial.eval (ψ (faceInclusion L σ t) : Fin n → ℝ))
    have hQ_deg (t : StandardSimplex σ.val) : (Q_g t).degree = (d : WithBot ℕ) := by
      dsimp only [Q_g]; rw [← hqg]; exact (hd _).1
    have hQ_coeff (j : ℕ) (_ : j ≤ d) :
        Continuous fun t : StandardSimplex σ.val ↦ (Q_g t).coeff j := by
      have heq : (fun t : StandardSimplex σ.val ↦ (Q_g t).coeff j) =
          fun t ↦ MvPolynomial.eval (ψ (faceInclusion L σ t) : Fin n → ℝ) (g.val.coeff j) := by
        ext t; simp [Q_g]
      rw [heq]
      exact (MvPolynomial.continuous_eval _).comp
        (continuous_subtypeVal.comp (ψ.continuous.comp (continuous_faceInclusion L σ)))
    let φ_int : {t : StandardSimplex σ.val // t.val.support = σ.val} → C_of σ := fun t ↦
      ⟨(ψ (faceInclusion L σ t.val) : Fin n →
          ℝ), hC_map σ (by rw [faceInclusion_val]; exact t.property)⟩
    have hφ_int_cont : Continuous φ_int :=
      (continuous_subtypeVal.comp (ψ.continuous.comp
        ((continuous_faceInclusion L σ).comp continuous_subtypeVal))).subtype_mk _
    let f_int : {t : StandardSimplex σ.val // t.val.support = σ.val} → ℝ :=
      fun t ↦ (D_of σ).root i (φ_int t)
    have hf_cont : Continuous f_int := ((D_of σ).continuous_root i).comp hφ_int_cont
    have hf_root : ∀ t : {t : StandardSimplex σ.val // t.val.support = σ.val},
        (Q_g t.val).IsRoot (f_int t) := by
      intro t
      have hrm : (Q_g t.val).rootMultiplicity (f_int t) = (D_of σ).multiplicity g i :=
        (D_of σ).rootMultiplicity_root g i (φ_int t)
      have hne0 : Q_g t.val ≠ 0 := by dsimp only [Q_g]; rw [← hqg]; exact (hd _).2
      exact (Polynomial.rootMultiplicity_pos hne0).mp (hrm.symm ▸ hmult_pos)
    obtain ⟨gExt, hgExt_cont, hgExt_eq, hgExt_root⟩ :=
      exists_continuous_extension_root_standardSimplex (L.isRelLowerSet_faces σ.property).1
        Q_g d hQ_deg hQ_coeff f_int hf_cont hf_root
    exact ⟨gExt, g, hgExt_cont, hgExt_eq, hgExt_root⟩
  choose rootExt rootPoly hrootExt_cont hrootExt_int hrootExt_poly using hrootExt_ex
  -- Monotonicity of `rootExt` across indices `i < j`.
  have hrootExt_lt_int (σ : Face L) {i j : Fin (D_of σ).count} (hij : i < j)
      (t : StandardSimplex σ.val) (ht : t.val.support = σ.val) :
      rootExt σ i t < rootExt σ j t := by
    rw [hrootExt_int σ i t ht, hrootExt_int σ j t ht]
    exact (D_of σ).strictMono_root _ hij
  have hrootExt_le (σ : Face L) {i j : Fin (D_of σ).count} (hij : i < j)
      (t : StandardSimplex σ.val) : rootExt σ i t ≤ rootExt σ j t :=
    le_of_lt_on_openInterior (L.isRelLowerSet_faces σ.property).1
      (hrootExt_cont σ i) (hrootExt_cont σ j) (hrootExt_lt_int σ hij) t
  -- On every nonempty face `τ ⊆ σ.1`, `rootExt σ i` agrees with a unique section of `D_of τ`.
  have hfaceIdx_ex (σ : Face L) (i : Fin (D_of σ).count)
      (τ : Face L) (hτσ : τ.val ⊆ σ.val) :
      ∃! a : Fin (D_of τ).count, ∀ t : StandardSimplex σ.val, (ht : t.val.support = τ.val) →
        rootExt σ i t = (D_of τ).root a
          ⟨(ψ (faceInclusion L σ t) : Fin n → ℝ),
            hC_map τ (by rw [faceInclusion_val]; exact ht)⟩ := by
    let g := rootPoly σ i
    obtain ⟨q, hqF, hqg⟩ := Finset.mem_image.mp g.property
    obtain ⟨_, hd⟩ := hF_const_deg q hqF
    let φ_face : {t : StandardSimplex σ.val // t.val.support = τ.val} → C_of τ := fun t ↦
      ⟨(ψ (faceInclusion L σ t.val) : Fin n →
          ℝ), hC_map τ (by rw [faceInclusion_val]; exact t.property)⟩
    have hφ_face_cont : Continuous φ_face :=
      (continuous_subtypeVal.comp (ψ.continuous.comp
        ((continuous_faceInclusion L σ).comp continuous_subtypeVal))).subtype_mk _
    obtain ⟨a, ha, huniq⟩ := exists_unique_delineation_index_on_openFace
      (L.isRelLowerSet_faces τ.property).1 hτσ (D_of τ) φ_face hφ_face_cont
      (rootExt σ i) (hrootExt_cont σ i) g
      (fun x ↦ by rw [← hqg]; exact (hd x.val).2)
      (fun t ↦ hrootExt_poly σ i t.val)
    exact ⟨a, fun t ht ↦ ha ⟨t, ht⟩, fun b hb ↦ huniq b fun t ↦ hb t.val t.property⟩
  choose faceIdx hfaceIdx_eq hfaceIdx_uniq using hfaceIdx_ex
  -- Step 4: non-dependent piece indexing `Finset (Fin m₀) × Bool × ℕ`.
  -- `(τ, false, i)` = open section; `(τ, true, i)` = open band.
  let secPhi (σ : Face L) (i : Fin (D_of σ).count) : StandardSimplex σ.val → (Fin (n + 1) → ℝ) :=
    fun t ↦ Fin.cons (rootExt σ i t) (ψ (faceInclusion L σ t) : Fin n → ℝ)
  let bandPhi (σ : Face L) : StandardSimplex σ.val × ℝ → (Fin (n + 1) → ℝ) :=
    fun p ↦ Fin.cons p.2 (ψ (faceInclusion L σ p.1) : Fin n → ℝ)
  have hsecPhi_cont (σ : Face L) (i : Fin (D_of σ).count) : Continuous (secPhi σ i) :=
    continuous_finCons.comp ((hrootExt_cont σ i).prodMk
      (continuous_subtypeVal.comp (ψ.continuous.comp (continuous_faceInclusion L σ))))
  have hsecPhi_inj (σ : Face L) (i : Fin (D_of σ).count) : Function.Injective (secPhi σ i) := by
    intro t₁ t₂ hEq
    have htail := congrArg Fin.tail hEq
    simp only [secPhi, Fin.tail_cons] at htail
    have hval := congrArg Subtype.val (ψ.injective (Subtype.ext htail))
    rw [faceInclusion_val, faceInclusion_val] at hval
    exact Subtype.ext hval
  have hbandPhi_cont (σ : Face L) : Continuous (bandPhi σ) :=
    continuous_finCons.comp (continuous_snd.prodMk
      (continuous_subtypeVal.comp (ψ.continuous.comp
        ((continuous_faceInclusion L σ).comp continuous_fst))))
  have hbandPhi_inj (σ : Face L) : Function.Injective (bandPhi σ) := by
    intro p₁ p₂ hEq
    have h0 : p₁.2 = p₂.2 := by simpa [bandPhi] using congrArg (fun f ↦ f 0) hEq
    have htail := congrArg Fin.tail hEq
    simp only [bandPhi, Fin.tail_cons] at htail
    have hval := congrArg Subtype.val (ψ.injective (Subtype.ext htail))
    rw [faceInclusion_val, faceInclusion_val] at hval
    exact Prod.ext (Subtype.ext hval) h0
  let pieceSet (p : Finset (Fin m₀) × Bool × ℕ) : Set (Fin (n + 1) → ℝ) :=
    if hσ : p.1 ∈ L then
      if p.2.1 = false then
        if hi : p.2.2 < (D_of ⟨p.1, hσ⟩).count then
          secPhi ⟨p.1, hσ⟩ ⟨p.2.2, hi⟩ '' {t : StandardSimplex p.1 | t.val.support = p.1}
        else ∅
      else
        if hi : p.2.2 + 1 < (D_of ⟨p.1, hσ⟩).count then
          bandPhi ⟨p.1, hσ⟩ '' {q : StandardSimplex p.1 × ℝ |
            q.1.val.support = p.1 ∧
            rootExt ⟨p.1, hσ⟩ ⟨p.2.2, Nat.lt_of_succ_lt hi⟩ q.1 < q.2 ∧
            q.2 < rootExt ⟨p.1, hσ⟩ ⟨p.2.2 + 1, hi⟩ q.1}
        else ∅
    else ∅
  have hpieceSet_sec (σ : Face L) (i : Fin (D_of σ).count) :
      pieceSet (σ.val, false, i.val) =
        secPhi σ i '' {t : StandardSimplex σ.val | t.val.support = σ.val} := by
    simp [pieceSet, σ.property, i.isLt]
  have hpieceSet_band (σ : Face L) (i : ℕ) (hi : i + 1 < (D_of σ).count) :
      pieceSet (σ.val, true, i) =
        bandPhi σ '' {q : StandardSimplex σ.val × ℝ |
          q.1.val.support = σ.val ∧
          rootExt σ ⟨i, Nat.lt_of_succ_lt hi⟩ q.1 < q.2 ∧
          q.2 < rootExt σ ⟨i + 1, hi⟩ q.1} := by
    simp [pieceSet, σ.property, hi]
  -- Exact membership characterizations for `bandPhi σ (t, y0)` in sections and bands over `σ`.
  have hbandPhi_mem_sec_iff (σ : Face L) (i : Fin (D_of σ).count)
      (t : StandardSimplex σ.val) (ht : t.val.support = σ.val) (y0 : ℝ) :
      bandPhi σ (t, y0) ∈ pieceSet (σ.val, false, i.val) ↔
        y0 = (D_of σ).root i ⟨(ψ (faceInclusion L σ t) : Fin n → ℝ),
          hC_map σ (by rw [faceInclusion_val]; exact ht)⟩ := by
    rw [hpieceSet_sec σ i]
    constructor
    · rintro ⟨u, hu, hEq⟩
      have hEq' : bandPhi σ (u, rootExt σ i u) = bandPhi σ (t, y0) := hEq
      obtain ⟨rfl, hy0⟩ := Prod.mk.inj (hbandPhi_inj σ hEq')
      rw [← hy0, hrootExt_int σ i u ht]
    · intro hy0
      refine ⟨t, ht, ?_⟩
      change bandPhi σ (t, rootExt σ i t) = bandPhi σ (t, y0)
      rw [hrootExt_int σ i t ht, hy0]
  have hbandPhi_mem_band_iff (σ : Face L) (i : ℕ) (hi : i + 1 < (D_of σ).count)
      (t : StandardSimplex σ.val) (ht : t.val.support = σ.val) (y0 : ℝ) :
      bandPhi σ (t, y0) ∈ pieceSet (σ.val, true, i) ↔
        (D_of σ).root ⟨i, Nat.lt_of_succ_lt hi⟩
          ⟨(ψ (faceInclusion L σ t) : Fin n → ℝ),
            hC_map σ (by rw [faceInclusion_val]; exact ht)⟩ < y0 ∧
        y0 < (D_of σ).root ⟨i + 1, hi⟩
          ⟨(ψ (faceInclusion L σ t) : Fin n → ℝ),
            hC_map σ (by rw [faceInclusion_val]; exact ht)⟩ := by
    rw [hpieceSet_band σ i hi]
    constructor
    · rintro ⟨q, ⟨hq, h1, h2⟩, hEq⟩
      obtain rfl := hbandPhi_inj σ hEq
      rw [hrootExt_int σ ⟨i, Nat.lt_of_succ_lt hi⟩ t ht] at h1
      rw [hrootExt_int σ ⟨i + 1, hi⟩ t ht] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨(t, y0), ⟨ht, ?_, ?_⟩, rfl⟩
      · rw [hrootExt_int σ ⟨i, Nat.lt_of_succ_lt hi⟩ t ht]; exact h1
      · rw [hrootExt_int σ ⟨i + 1, hi⟩ t ht]; exact h2
  -- Every valid piece lies inside a single stack cell of `D_of σ`.
  have hpiece_in_stackCell (p : Finset (Fin m₀) × Bool × ℕ) (hσ : p.1 ∈ L)
      (hvalid : (p.2.1 = false ∧ p.2.2 < (D_of ⟨p.1, hσ⟩).count) ∨
        (p.2.1 = true ∧ p.2.2 + 1 < (D_of ⟨p.1, hσ⟩).count)) :
      ∃ E ∈ stackCells (C_of ⟨p.1, hσ⟩) (D_of ⟨p.1, hσ⟩).root, pieceSet p ⊆ E := by
    rcases p with ⟨τ, isB, idx⟩
    dsimp only at hσ hvalid
    rcases hvalid with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
    · refine ⟨cylinder (C_of ⟨τ, hσ⟩) '' sectionSet (D_of ⟨τ, hσ⟩).root ⟨idx, hi⟩,
        mem_stackCells.mpr (Or.inl ⟨⟨idx, hi⟩, rfl⟩), ?_⟩
      rw [hpieceSet_sec ⟨τ, hσ⟩ ⟨idx, hi⟩]
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨(⟨(ψ (faceInclusion L ⟨τ, hσ⟩ t) : Fin n → ℝ),
          hC_map ⟨τ, hσ⟩ (by rw [faceInclusion_val]; exact ht)⟩,
        rootExt ⟨τ, hσ⟩ ⟨idx, hi⟩ t), ?_, cylinder_def _⟩
      simp only [mem_sectionSet]
      exact (hrootExt_int ⟨τ, hσ⟩ ⟨idx, hi⟩ t ht).symm
    · let jIdx : Fin ((D_of ⟨τ, hσ⟩).count + 1) := ⟨idx + 1, Nat.lt_succ_of_lt hi⟩
      refine ⟨cylinder (C_of ⟨τ, hσ⟩) '' sectorSet (D_of ⟨τ, hσ⟩).root jIdx,
        mem_stackCells.mpr (Or.inr ⟨jIdx, rfl⟩), ?_⟩
      rw [hpieceSet_band ⟨τ, hσ⟩ idx hi]
      rintro _ ⟨⟨t, y⟩, ⟨ht, h1, h2⟩, rfl⟩
      let xC : C_of ⟨τ, hσ⟩ := ⟨(ψ (faceInclusion L ⟨τ, hσ⟩ t) : Fin n → ℝ),
        hC_map ⟨τ, hσ⟩ (by rw [faceInclusion_val]; exact ht)⟩
      refine ⟨(xC, y), ?_, cylinder_def _⟩
      rw [mem_sectorSet_iff_of_monotone (fun x ↦ ((D_of ⟨τ, hσ⟩).strictMono_root x).monotone)]
      rw [hrootExt_int ⟨τ, hσ⟩ ⟨idx, Nat.lt_of_succ_lt hi⟩ t ht] at h1
      rw [hrootExt_int ⟨τ, hσ⟩ ⟨idx + 1, hi⟩ t ht] at h2
      refine ⟨fun i' hi' ↦ ?_, fun i' hi' ↦ ?_⟩
      · have heq : i' = ⟨idx, Nat.lt_of_succ_lt hi⟩ :=
          Fin.ext (by simpa [jIdx] using congrArg Fin.val hi')
        rw [heq]; exact h1
      · have heq : i' = ⟨idx + 1, hi⟩ :=
          Fin.ext (by simpa [jIdx] using congrArg Fin.val hi')
        rw [heq]; exact h2
  -- Finite universe `AllPieces` of valid pieces contained in `S'`.
  let Lfaces : Finset (Finset (Fin m₀)) := Finset.univ.filter (· ∈ L)
  let candPieces : Finset (Finset (Fin m₀) × Bool × ℕ) :=
    Lfaces.biUnion fun τ ↦
      if hτ : τ ∈ L then
        ((Finset.range (D_of ⟨τ, hτ⟩).count).image fun i ↦ (τ, false, i)) ∪
        ((Finset.range ((D_of ⟨τ, hτ⟩).count - 1)).image fun i ↦ (τ, true, i))
      else ∅
  let AllPieces : Finset (Finset (Fin m₀) × Bool × ℕ) :=
    candPieces.filter fun p ↦ pieceSet p ⊆ S'
  have hmem_AllPieces (p : Finset (Fin m₀) × Bool × ℕ) :
      p ∈ AllPieces ↔
        ∃ hσ : p.1 ∈ L,
          ((p.2.1 = false ∧ p.2.2 < (D_of ⟨p.1, hσ⟩).count) ∨
           (p.2.1 = true ∧ p.2.2 + 1 < (D_of ⟨p.1, hσ⟩).count)) ∧
          pieceSet p ⊆ S' := by
    rcases p with ⟨τ, isB, idx⟩
    simp only [AllPieces, candPieces, Lfaces, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨τ', hτ', hp'⟩, hsub⟩
      simp only [hτ', ↓reduceDIte, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hp'
      rcases hp' with ⟨i, hi, hEq⟩ | ⟨i, hi, hEq⟩
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (by simpa using hEq :
          (τ', (false, i)) = (τ, (isB, idx)))
        exact ⟨hτ', Or.inl ⟨rfl, hi⟩, hsub⟩
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (by simpa using hEq :
          (τ', (true, i)) = (τ, (isB, idx)))
        exact ⟨hτ', Or.inr ⟨rfl, by omega⟩, hsub⟩
    · rintro ⟨hτ, hvalid, hsub⟩
      refine ⟨⟨τ, hτ, ?_⟩, hsub⟩
      simp only [hτ, ↓reduceDIte, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      rcases hvalid with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
      · exact Or.inl ⟨idx, hi, rfl⟩
      · exact Or.inr ⟨idx, by omega, rfl⟩
  -- Every valid piece meeting `S'` is in `AllPieces` (by cell dichotomy).
  have hpiece_mem_AllPieces_of_inter (p : Finset (Fin m₀) × Bool × ℕ) (hσ : p.1 ∈ L)
      (hvalid : (p.2.1 = false ∧ p.2.2 < (D_of ⟨p.1, hσ⟩).count) ∨
        (p.2.1 = true ∧ p.2.2 + 1 < (D_of ⟨p.1, hσ⟩).count))
      {y : Fin (n + 1) → ℝ} (hyp : y ∈ pieceSet p) (hyS : y ∈ S') :
      p ∈ AllPieces := by
    rw [hmem_AllPieces]
    refine ⟨hσ, hvalid, ?_⟩
    obtain ⟨E, hE, hsubE⟩ := hpiece_in_stackCell p hσ hvalid
    rcases (hS'_cell_dich (C_of ⟨p.1, hσ⟩) (hC_mem ⟨p.1, hσ⟩) hE).1 with hES | hEdisj
    · exact hsubE.trans hES
    · exact (disjoint_left.mp hEdisj (hsubE hyp) hyS).elim
  -- Distinct pieces in `AllPieces` are pairwise disjoint.
  have hpiece_disj {p₁ p₂ : Finset (Fin m₀) × Bool × ℕ}
      (hp₁ : p₁ ∈ AllPieces) (hp₂ : p₂ ∈ AllPieces) (hne : p₁ ≠ p₂) :
      Disjoint (pieceSet p₁) (pieceSet p₂) := by
    obtain ⟨hσ₁, hv₁, _⟩ := (hmem_AllPieces p₁).mp hp₁
    obtain ⟨hσ₂, hv₂, _⟩ := (hmem_AllPieces p₂).mp hp₂
    refine disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_
    have htail_supp : ∀ p, (hσ : p.1 ∈ L) →
        ((p.2.1 = false ∧ p.2.2 < (D_of ⟨p.1, hσ⟩).count) ∨
         (p.2.1 = true ∧ p.2.2 + 1 < (D_of ⟨p.1, hσ⟩).count)) →
        y ∈ pieceSet p → ∃ t : StandardSimplex p.1, t.val.support = p.1 ∧
          y = bandPhi ⟨p.1, hσ⟩ (t, y 0) := by
      rintro ⟨τ, isB, idx⟩ hσ hv hy
      rcases hv with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
      · rw [hpieceSet_sec ⟨τ, hσ⟩ ⟨idx, hi⟩] at hy
        obtain ⟨t, ht, rfl⟩ := hy
        exact ⟨t, ht, rfl⟩
      · rw [hpieceSet_band ⟨τ, hσ⟩ idx hi] at hy
        obtain ⟨⟨t, y'⟩, ⟨ht, _, _⟩, rfl⟩ := hy
        exact ⟨t, ht, rfl⟩
    obtain ⟨t₁, ht₁, hyEq₁⟩ := htail_supp p₁ hσ₁ hv₁ hy₁
    obtain ⟨t₂, ht₂, hyEq₂⟩ := htail_supp p₂ hσ₂ hv₂ hy₂
    have htail_eq : (ψ (faceInclusion L ⟨p₁.1, hσ₁⟩ t₁) : Fin n → ℝ) =
        (ψ (faceInclusion L ⟨p₂.1, hσ₂⟩ t₂) : Fin n → ℝ) := by
      have := congrArg Fin.tail (hyEq₁.symm.trans hyEq₂)
      simpa [bandPhi] using this
    have hfi : faceInclusion L ⟨p₁.1, hσ₁⟩ t₁ = faceInclusion L ⟨p₂.1, hσ₂⟩ t₂ :=
      ψ.injective (Subtype.ext htail_eq)
    have hsupp_eq : p₁.1 = p₂.1 := by
      have h1 : (faceInclusion L ⟨p₁.1, hσ₁⟩ t₁).val.support = p₁.1 := by
        rw [faceInclusion_val]; exact ht₁
      have h2 : (faceInclusion L ⟨p₂.1, hσ₂⟩ t₂).val.support = p₂.1 := by
        rw [faceInclusion_val]; exact ht₂
      rw [← h1, ← h2, hfi]
    rcases p₁ with ⟨τ₁, b₁, i₁⟩
    rcases p₂ with ⟨τ₂, b₂, i₂⟩
    dsimp only at hσ₁ hσ₂ hv₁ hv₂ hsupp_eq hy₁ hy₂ hyEq₁
    subst hsupp_eq
    let σ : Face L := ⟨τ₁, hσ₁⟩
    rw [hyEq₁] at hy₁ hy₂
    rcases hv₁ with ⟨rfl, hi₁⟩ | ⟨rfl, hi₁⟩ <;> rcases hv₂ with ⟨rfl, hi₂⟩ | ⟨rfl, hi₂⟩
    · have h1 := (hbandPhi_mem_sec_iff σ ⟨i₁, hi₁⟩ t₁ ht₁ (y 0)).mp hy₁
      have h2 := (hbandPhi_mem_sec_iff σ ⟨i₂, hi₂⟩ t₁ ht₁ (y 0)).mp hy₂
      have heq := ((D_of σ).strictMono_root _).injective (h1.symm.trans h2)
      have : i₁ = i₂ := congrArg Fin.val heq
      subst this; rfl
    · exfalso
      have h1 := (hbandPhi_mem_sec_iff σ ⟨i₁, hi₁⟩ t₁ ht₁ (y 0)).mp hy₁
      obtain ⟨h2a, h2b⟩ := (hbandPhi_mem_band_iff σ i₂ hi₂ t₁ ht₁ (y 0)).mp hy₂
      rw [h1] at h2a h2b
      have ha := ((D_of σ).strictMono_root _).lt_iff_lt.mp h2a
      have hb := ((D_of σ).strictMono_root _).lt_iff_lt.mp h2b
      change i₂ < i₁ at ha; change i₁ < i₂ + 1 at hb; omega
    · exfalso
      obtain ⟨h1a, h1b⟩ := (hbandPhi_mem_band_iff σ i₁ hi₁ t₁ ht₁ (y 0)).mp hy₁
      have h2 := (hbandPhi_mem_sec_iff σ ⟨i₂, hi₂⟩ t₁ ht₁ (y 0)).mp hy₂
      rw [h2] at h1a h1b
      have ha := ((D_of σ).strictMono_root _).lt_iff_lt.mp h1a
      have hb := ((D_of σ).strictMono_root _).lt_iff_lt.mp h1b
      change i₁ < i₂ at ha; change i₂ < i₁ + 1 at hb; omega
    · obtain ⟨h1a, h1b⟩ := (hbandPhi_mem_band_iff σ i₁ hi₁ t₁ ht₁ (y 0)).mp hy₁
      obtain ⟨h2a, h2b⟩ := (hbandPhi_mem_band_iff σ i₂ hi₂ t₁ ht₁ (y 0)).mp hy₂
      have ha := ((D_of σ).strictMono_root _).lt_iff_lt.mp (h1a.trans h2b)
      have hb := ((D_of σ).strictMono_root _).lt_iff_lt.mp (h2a.trans h1b)
      change i₁ < i₂ + 1 at ha; change i₂ < i₁ + 1 at hb
      have : i₁ = i₂ := by omega
      subst this; rfl
  -- `AllPieces` covers `S'`.
  have hAllPieces_cover : (⋃ p ∈ AllPieces, pieceSet p) = S' := by
    refine Subset.antisymm (iUnion₂_subset fun p hp ↦ ((hmem_AllPieces p).mp hp).2.2) ?_
    intro y hyS
    have htail_mem : Fin.tail y ∈ S_base := ⟨y, hyS, rfl⟩
    let xL : Realization L := ψ.symm ⟨Fin.tail y, htail_mem⟩
    let σ : Face L := ⟨xL.val.support, support_mem L xL⟩
    have hxL_val : (ψ xL : Fin n → ℝ) = Fin.tail y :=
      congrArg Subtype.val (ψ.apply_symm_apply ⟨Fin.tail y, htail_mem⟩)
    let t : StandardSimplex σ.val :=
      mkStandardSimplex xL.val (Realization.nonneg L xL) (Realization.sum_eq_one L xL) Subset.rfl
    have ht_supp : t.val.support = σ.val := rfl
    have hfi_eq : faceInclusion L σ t = xL := by
      apply Subtype.ext; rw [faceInclusion_val]; rfl
    have hy_eq : y = bandPhi σ (t, y 0) := by
      ext k'
      refine Fin.cases (by simp [bandPhi]) (fun j ↦ ?_) k'
      simp only [bandPhi, Fin.cons_succ, hfi_eq, hxL_val]; rfl
    let xC : C_of σ := ⟨(ψ (faceInclusion L σ t) : Fin n → ℝ),
      hC_map σ (by rw [faceInclusion_val]; exact ht_supp)⟩
    have hbound := hS'bound y hyS
    obtain ⟨⟨iL, hiL⟩, ⟨iH, hiH⟩⟩ := hDcell_bounds (C_of σ) (hC_mem σ) xC
    by_cases hhit : ∃ i : Fin (D_of σ).count, (D_of σ).root i xC = y 0
    · obtain ⟨i, hi⟩ := hhit
      have hy_mem : y ∈ pieceSet (σ.val, false, i.val) := by
        rw [hy_eq, hbandPhi_mem_sec_iff σ i t ht_supp (y 0)]
        exact hi.symm
      exact mem_biUnion
        (hpiece_mem_AllPieces_of_inter (σ.val, false, i.val) σ.property
            (Or.inl ⟨rfl, i.isLt⟩) hy_mem hyS) hy_mem
    · push Not at hhit
      let below : Finset (Fin (D_of σ).count) :=
        Finset.univ.filter fun i ↦ (D_of σ).root i xC < y 0
      have hbelow_ne : below.Nonempty :=
        ⟨iL, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
      let iMax : Fin (D_of σ).count := below.max' hbelow_ne
      have hiMax_lt : (D_of σ).root iMax xC < y 0 :=
        (Finset.mem_filter.mp (Finset.max'_mem below hbelow_ne)).2
      have hiMax_lt_iH : iMax < iH :=
        ((D_of σ).strictMono_root xC).lt_iff_lt.mp (by linarith)
      have hsucc_lt : iMax.val + 1 < (D_of σ).count := lt_of_le_of_lt hiMax_lt_iH iH.isLt
      let iNext : Fin (D_of σ).count := ⟨iMax.val + 1, hsucc_lt⟩
      have hiNext_gt : y 0 < (D_of σ).root iNext xC := by
        have hnot_lt : ¬ (D_of σ).root iNext xC < y 0 := fun hlt ↦ by
          have hle := Finset.le_max' below iNext
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          exact Nat.not_succ_le_self iMax.val hle
        exact lt_of_le_of_ne (not_lt.mp hnot_lt) (Ne.symm (hhit iNext))
      have hy_mem : y ∈ pieceSet (σ.val, true, iMax.val) := by
        rw [hy_eq, hbandPhi_mem_band_iff σ iMax.val hsucc_lt t ht_supp (y 0)]
        exact ⟨hiMax_lt, hiNext_gt⟩
      exact mem_biUnion
        (hpiece_mem_AllPieces_of_inter (σ.val, true, iMax.val) σ.property
            (Or.inr ⟨rfl, hsucc_lt⟩) hy_mem hyS)
        hy_mem
  -- Step 5: skeleton-by-skeleton triangulation invariant over subsets `W ⊆ AllPieces`.
  let HasPieceTri (W : Finset (Finset (Fin m₀) × Bool × ℕ)) : Prop :=
    ∃ (m : ℕ) (K : AbstractSimplicialComplex (Fin m))
      (Φ : Realization K ≃ₜ ↥(⋃ p ∈ W, pieceSet p)),
      ∀ τ ∈ K, ∃ p ∈ W, ∀ x : Realization K, x.val.support = τ →
        (Φ x : Fin (n + 1) → ℝ) ∈ pieceSet p
  let fullPieces (c : ℕ) : Finset (Finset (Fin m₀) × Bool × ℕ) :=
    AllPieces.filter fun p ↦ p.1.card ≤ c
  let secPieces (c : ℕ) : Finset (Finset (Fin m₀) × Bool × ℕ) :=
    AllPieces.filter fun p ↦ p.1.card < c ∨ (p.1.card = c ∧ p.2.1 = false)
  let levelSecs (c : ℕ) : Finset (Finset (Fin m₀) × Bool × ℕ) :=
    AllPieces.filter fun p ↦ p.1.card = c ∧ p.2.1 = false
  let levelBands (c : ℕ) : Finset (Finset (Fin m₀) × Bool × ℕ) :=
    AllPieces.filter fun p ↦ p.1.card = c ∧ p.2.1 = true
  have hfull_tri : ∀ c : ℕ, HasPieceTri (fullPieces c) := by
    intro c
    induction c with
    | zero =>
      have hempty : fullPieces 0 = ∅ := by
        ext p
        simp only [fullPieces, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hp
        obtain ⟨hσ, _, _⟩ := (hmem_AllPieces p).mp hp
        have hpos : 0 < p.1.card := (L.isRelLowerSet_faces hσ).1.card_pos
        omega
      rw [hempty]
      obtain ⟨m, K, Φ, hno⟩ := exists_triangulation_empty (Y := Fin (n + 1) → ℝ)
      have hset : (⋃ p ∈ (∅ : Finset (Finset (Fin m₀) × Bool × ℕ)), pieceSet p) = ∅ := by simp
      exact ⟨m, K, Φ.trans (Homeomorph.setCongr hset.symm), fun τ hτ ↦ (hno τ hτ).elim⟩
    | succ c ihc =>
      -- Phase 1: attach every section piece at level `c + 1`.
      have hphase1 : ∀ U ⊆ levelSecs (c + 1), HasPieceTri (fullPieces c ∪ U) := by
        intro U
        induction U using Finset.induction_on with
        | empty =>
          intro _; simpa using ihc
        | insert p U hpU ihU =>
          intro hsub
          have hp_lvl : p ∈ levelSecs (c + 1) := hsub (Finset.mem_insert_self p U)
          have hU_sub : U ⊆ levelSecs (c + 1) := (Finset.subset_insert p U).trans hsub
          obtain ⟨hpAll, hcard, hfalse⟩ := Finset.mem_filter.mp hp_lvl
          obtain ⟨hσ, hvalid, hpS'⟩ := (hmem_AllPieces p).mp hpAll
          have hi : p.2.2 < (D_of ⟨p.1, hσ⟩).count := by
            rcases hvalid with ⟨_, hi⟩ | ⟨htrue, _⟩
            · exact hi
            · simp [hfalse] at htrue
          let σ : Face L := ⟨p.1, hσ⟩
          let idx : Fin (D_of σ).count := ⟨p.2.2, hi⟩
          have hp_eq : p = (σ.val, false, idx.val) := by
            rcases p with ⟨τ, b, k'⟩
            dsimp only [σ, idx] at hfalse ⊢
            subst hfalse; rfl
          let W := fullPieces c ∪ U
          have hW_sub : W ⊆ AllPieces :=
            Finset.union_subset (Finset.filter_subset _ _)
              (hU_sub.trans (Finset.filter_subset _ _))
          have hp_notW : p ∉ W := by
            intro hmem
            rcases Finset.mem_union.mp hmem with hfull | hU'
            · have := (Finset.mem_filter.mp hfull).2; omega
            · exact hpU hU'
          obtain ⟨m, K, Φ, hK_piece⟩ := ihU hU_sub
          let A : Set (Fin (n + 1) → ℝ) := ⋃ q ∈ W, pieceSet q
          let φ := secPhi σ idx
          have hp_set : pieceSet p = φ '' {t : StandardSimplex σ.val | t.val.support = σ.val} := by
            rw [hp_eq, hpieceSet_sec σ idx]
          have hdisj : Disjoint (φ '' {t : StandardSimplex σ.val | t.val.support = σ.val}) A := by
            rw [← hp_set]
            refine disjoint_iUnion₂_right.mpr fun q hq ↦ ?_
            exact hpiece_disj hpAll (hW_sub hq) fun hEq ↦ hp_notW (hEq ▸ hq)
          have hcl_sub_S' : ∀ t : StandardSimplex σ.val, φ t ∈ S' := by
            intro t
            let b := simplexBarycenter (L.isRelLowerSet_faces σ.property).1
            let γ : unitInterval → Fin (n + 1) → ℝ :=
              fun s ↦ φ (StandardSimplex.lineMap t b s)
            have hγ : Continuous γ := (hsecPhi_cont σ idx).comp (continuous_lineMap_simplex t b)
            have h0 := mem_closed_of_unitInterval_path hS'closed hγ fun s hs _ ↦ by
              apply hpS'
              rw [hp_set]
              exact ⟨_, support_lineMap_barycenter (L.isRelLowerSet_faces σ.property).1 t hs, rfl⟩
            simpa [γ, StandardSimplex.lineMap_zero] using h0
          let Bdry := φ '' {t : StandardSimplex σ.val | t.val.support ≠ σ.val}
          have hbdry_exact : ∀ z : Fin (n + 1) → ℝ, z ∈ Bdry ↔
              ∃ (τ : Face L) (hτσ : τ.val ⊆ σ.val), τ.val ≠ σ.val ∧
                z ∈ pieceSet (τ.val, false, (faceIdx σ idx τ hτσ).val) := by
            intro z
            constructor
            · rintro ⟨t, htne, rfl⟩
              have ht_sub : t.val.support ⊆ σ.val := StandardSimplex.support_subset t
              have ht_ne : t.val.support.Nonempty := by
                by_contra hem
                rw [Finset.not_nonempty_iff_eq_empty] at hem
                have hsum := StandardSimplex.sum_eq_one t
                rw [Finsupp.sum, hem, Finset.sum_empty] at hsum
                exact zero_ne_one hsum
              let τ : Face L := ⟨t.val.support, (L.isRelLowerSet_faces σ.property).2 ht_sub ht_ne⟩
              refine ⟨τ, ht_sub, htne, ?_⟩
              let u : StandardSimplex τ.val :=
                mkStandardSimplex t.val (StandardSimplex.nonneg t)
                  (StandardSimplex.sum_eq_one t) Subset.rfl
              have hfi : faceInclusion L τ u = faceInclusion L σ t := by
                apply Subtype.ext; rw [faceInclusion_val, faceInclusion_val]; rfl
              have hEq : φ t = bandPhi τ (u, rootExt σ idx t) := by
                simp only [φ, secPhi, bandPhi, hfi]
              rw [hEq, hbandPhi_mem_sec_iff τ (faceIdx σ idx τ ht_sub) u rfl]
              rw [hfaceIdx_eq σ idx τ ht_sub t rfl]
              congr 2; exact congrArg (fun x ↦ (ψ x : Fin n → ℝ)) hfi.symm
            · rintro ⟨τ, hτσ, hne, hz⟩
              rw [hpieceSet_sec τ (faceIdx σ idx τ hτσ)] at hz
              obtain ⟨u, hu, rfl⟩ := hz
              let t : StandardSimplex σ.val :=
                mkStandardSimplex u.val (StandardSimplex.nonneg u)
                  (StandardSimplex.sum_eq_one u) ((StandardSimplex.support_subset u).trans hτσ)
              have ht_supp : t.val.support = τ.val := hu
              have hfi : faceInclusion L τ u = faceInclusion L σ t := by
                apply Subtype.ext; rw [faceInclusion_val, faceInclusion_val]; rfl
              refine ⟨t, by change t.val.support ≠ σ.val; rw [ht_supp]; exact hne, ?_⟩
              have hroot : rootExt σ idx t = rootExt τ (faceIdx σ idx τ hτσ) u := by
                rw [hfaceIdx_eq σ idx τ hτσ t ht_supp,
                  hrootExt_int τ (faceIdx σ idx τ hτσ) u hu]
                congr 2; exact congrArg (fun x ↦ (ψ x : Fin n → ℝ)) hfi.symm
              simp only [φ, secPhi, hfi, hroot]
          have hbdry_sub_A : Bdry ⊆ A := by
            intro z hz
            obtain ⟨τ, hτσ, hne, hzτ⟩ := (hbdry_exact z).mp hz
            have hzS' : z ∈ S' := by obtain ⟨t, _, rfl⟩ := hz; exact hcl_sub_S' t
            have hqAll : (τ.val, false, (faceIdx σ idx τ hτσ).val) ∈ AllPieces :=
              hpiece_mem_AllPieces_of_inter (τ.val, false, (faceIdx σ idx τ hτσ).val)
                τ.property (Or.inl ⟨rfl, (faceIdx σ idx τ hτσ).isLt⟩) hzτ hzS'
            have hlt_card : τ.val.card ≤ c := by
              have hlt := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hτσ, hne⟩)
              dsimp only [σ] at hlt; omega
            have hqW : (τ.val, false, (faceIdx σ idx τ hτσ).val) ∈ W :=
              Finset.mem_union_left U (Finset.mem_filter.mpr ⟨hqAll, hlt_card⟩)
            exact mem_biUnion hqW hzτ
          have hBdry_closed : IsClosed ((Subtype.val : A → Fin (n + 1) → ℝ) ⁻¹' Bdry) := by
            have hrange_closed : IsClosed (range φ) :=
              (isCompact_range (hsecPhi_cont σ idx)).isClosed
            have hpre : (Subtype.val : A → Fin (n + 1) → ℝ) ⁻¹' Bdry =
                (Subtype.val : A → Fin (n + 1) → ℝ) ⁻¹' range φ := by
              ext ⟨z, hzA⟩
              simp only [mem_preimage]
              constructor
              · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
              · rintro ⟨t, rfl⟩
                by_cases ht : t.val.support = σ.val
                · exact (disjoint_left.mp hdisj ⟨t, ht, rfl⟩ hzA).elim
                · exact ⟨t, ht, rfl⟩
            rw [hpre]
            exact hrange_closed.preimage continuous_subtypeVal
          obtain ⟨Q, hQ_le, hQ_iff⟩ := exists_subcomplex_of_closed_dichotomy K Φ hBdry_closed
            fun τ hτ ↦ by
              obtain ⟨q, hqW, hq_map⟩ := hK_piece τ hτ
              by_cases hex : ∃ z ∈ pieceSet q, z ∈ Bdry
              · left
                obtain ⟨z, hzq, hzB⟩ := hex
                obtain ⟨ρ, hρσ, hρne, hzρ⟩ := (hbdry_exact z).mp hzB
                have hzS' : z ∈ S' := by obtain ⟨t, _, rfl⟩ := hzB; exact hcl_sub_S' t
                have hρAll : (ρ.val, false, (faceIdx σ idx ρ hρσ).val) ∈ AllPieces :=
                  hpiece_mem_AllPieces_of_inter _ ρ.property (Or.inl ⟨rfl,
                      (faceIdx σ idx ρ hρσ).isLt⟩)
                    hzρ hzS'
                have hqEq : q = (ρ.val, false, (faceIdx σ idx ρ hρσ).val) := by
                  by_contra hne
                  exact disjoint_left.mp (hpiece_disj (hW_sub hqW) hρAll hne) hzq hzρ
                intro x hx
                exact (hbdry_exact _).mpr ⟨ρ, hρσ, hρne, hqEq ▸ hq_map x hx⟩
              · right
                push Not at hex
                intro x hx
                exact hex _ (hq_map x hx)
          obtain ⟨Φ', hΦ'_old, hΦ'_new⟩ := exists_attach_section hQ_le Φ
            (L.isRelLowerSet_faces σ.property).1 φ (hsecPhi_cont σ idx) (hsecPhi_inj σ idx)
            hdisj hbdry_sub_A hQ_iff
          have hunion_eq : A ∪ φ '' {t : StandardSimplex σ.val | t.val.support = σ.val} =
              ⋃ q ∈ fullPieces c ∪ insert p U, pieceSet q := by
            rw [← hp_set]
            ext z
            simp only [A, W, mem_union, mem_iUnion, Finset.mem_union, Finset.mem_insert]
            constructor
            · rintro (⟨q, hq1 | hq2, hz⟩ | hz)
              · exact ⟨q, Or.inl hq1, hz⟩
              · exact ⟨q, Or.inr (Or.inr hq2), hz⟩
              · exact ⟨p, Or.inr (Or.inl rfl), hz⟩
            · rintro ⟨q, hq1 | rfl | hq2, hz⟩
              · exact Or.inl ⟨q, Or.inl hq1, hz⟩
              · exact Or.inr hz
              · exact Or.inl ⟨q, Or.inr hq2, hz⟩
          refine ⟨m + 1, attachCone K Q hQ_le, Φ'.trans (Homeomorph.setCongr hunion_eq),
            fun ρ hρ ↦ ?_⟩
          rcases (mem_attachCone_iff).mp hρ with ⟨τ, hτ, rfl⟩ | rfl | ⟨τ, hτ, rfl⟩
          · obtain ⟨q, hqW, hq_map⟩ := hK_piece τ hτ
            have hqW' : q ∈ fullPieces c ∪ insert p U := by
              rcases Finset.mem_union.mp hqW with h1 | h2
              · exact Finset.mem_union_left _ h1
              · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2)
            refine ⟨q, hqW', fun x hx ↦ ?_⟩
            obtain ⟨y, hy, hEq⟩ := hΦ'_old τ hτ x hx
            change (Φ' x : Fin (n + 1) → ℝ) ∈ pieceSet q
            rw [hEq]; exact hq_map y hy
          · refine ⟨p, Finset.mem_union_right _ (Finset.mem_insert_self p U), fun x hx ↦ ?_⟩
            rw [hp_set]
            exact hΦ'_new _ hρ (Finset.mem_singleton_self _) x hx
          · refine ⟨p, Finset.mem_union_right _ (Finset.mem_insert_self p U), fun x hx ↦ ?_⟩
            rw [hp_set]
            exact hΦ'_new _ hρ (Finset.mem_insert_self _ _) x hx
      have hsec_eq : fullPieces c ∪ levelSecs (c + 1) = secPieces (c + 1) := by
        ext p
        simp only [fullPieces, levelSecs, secPieces, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hp, hle⟩ | ⟨hp, heq, hf⟩)
          · exact ⟨hp, Or.inl (Nat.lt_succ_of_le hle)⟩
          · exact ⟨hp, Or.inr ⟨heq, hf⟩⟩
        · rintro ⟨hp, hlt | ⟨heq, hf⟩⟩
          · exact Or.inl ⟨hp, Nat.le_of_lt_succ hlt⟩
          · exact Or.inr ⟨hp, heq, hf⟩
      have hsec_tri : HasPieceTri (secPieces (c + 1)) :=
        hsec_eq ▸ hphase1 (levelSecs (c + 1)) Subset.rfl
      -- Phase 2: attach every band piece at level `c + 1`.
      have hphase2 : ∀ U ⊆ levelBands (c + 1), HasPieceTri (secPieces (c + 1) ∪ U) := by
        intro U
        induction U using Finset.induction_on with
        | empty =>
          intro _; simpa using hsec_tri
        | insert p U hpU ihU =>
          intro hsub
          have hp_lvl : p ∈ levelBands (c + 1) := hsub (Finset.mem_insert_self p U)
          have hU_sub : U ⊆ levelBands (c + 1) := (Finset.subset_insert p U).trans hsub
          obtain ⟨hpAll, hcard, htrue⟩ := Finset.mem_filter.mp hp_lvl
          obtain ⟨hσ, hvalid, hpS'⟩ := (hmem_AllPieces p).mp hpAll
          have hi : p.2.2 + 1 < (D_of ⟨p.1, hσ⟩).count := by
            rcases hvalid with ⟨hfalse, _⟩ | ⟨_, hi⟩
            · simp [htrue] at hfalse
            · exact hi
          let σ : Face L := ⟨p.1, hσ⟩
          let i₀ : Fin (D_of σ).count := ⟨p.2.2, Nat.lt_of_succ_lt hi⟩
          let i₁ : Fin (D_of σ).count := ⟨p.2.2 + 1, hi⟩
          have hi01 : i₀ < i₁ := Nat.lt_succ_self p.2.2
          have hp_eq : p = (σ.val, true, p.2.2) := by
            rcases p with ⟨τ, b, k'⟩
            dsimp only [σ] at htrue ⊢
            subst htrue; rfl
          let W := secPieces (c + 1) ∪ U
          have hW_sub : W ⊆ AllPieces :=
            Finset.union_subset (Finset.filter_subset _ _)
              (hU_sub.trans (Finset.filter_subset _ _))
          have hp_notW : p ∉ W := by
            intro hmem
            rcases Finset.mem_union.mp hmem with hsec | hU'
            · rcases (Finset.mem_filter.mp hsec).2 with hlt | ⟨_, hfalse⟩
              · omega
              · simp [htrue] at hfalse
            · exact hpU hU'
          obtain ⟨m, K, Φ, hK_piece⟩ := ihU hU_sub
          let A : Set (Fin (n + 1) → ℝ) := ⋃ q ∈ W, pieceSet q
          let g₀ := rootExt σ i₀
          let g₁ := rootExt σ i₁
          let φ := bandPhi σ
          have hp_set : pieceSet p = φ '' {q : StandardSimplex σ.val × ℝ |
              q.1.val.support = σ.val ∧ g₀ q.1 < q.2 ∧ q.2 < g₁ q.1} := by
            rw [hp_eq, hpieceSet_band σ p.2.2 hi]
          have hdisj : Disjoint (φ '' {q : StandardSimplex σ.val × ℝ |
              q.1.val.support = σ.val ∧ g₀ q.1 < q.2 ∧ q.2 < g₁ q.1}) A := by
            rw [← hp_set]
            refine disjoint_iUnion₂_right.mpr fun q hq ↦ ?_
            exact hpiece_disj hpAll (hW_sub hq) fun hEq ↦ hp_notW (hEq ▸ hq)
          have hcl_sub_S' : ∀ q : StandardSimplex σ.val × ℝ,
              g₀ q.1 ≤ q.2 → q.2 ≤ g₁ q.1 → φ q ∈ S' := by
            rintro ⟨t, y⟩ h1 h2
            let b := simplexBarycenter (L.isRelLowerSet_faces σ.property).1
            let tPath : unitInterval → StandardSimplex σ.val :=
              fun s ↦ StandardSimplex.lineMap t b s
            have htPath_cont : Continuous tPath := continuous_lineMap_simplex t b
            let yPath : unitInterval → ℝ := fun s ↦
              (1 - (s : ℝ)) * max (g₀ (tPath s)) (min (g₁ (tPath s)) y) +
                (s : ℝ) * ((g₀ (tPath s) + g₁ (tPath s)) / 2)
            have hyPath_cont : Continuous yPath := by
              have hg0p := (hrootExt_cont σ i₀).comp htPath_cont
              have hg1p := (hrootExt_cont σ i₁).comp htPath_cont
              have hcl := hg0p.max (hg1p.min (continuous_const (y := y)))
              have hmid := (hg0p.add hg1p).div_const 2
              exact ((continuous_const.sub continuous_subtypeVal).mul hcl).add
                (continuous_subtypeVal.mul hmid)
            let γ : unitInterval → Fin (n + 1) → ℝ := fun s ↦ φ (tPath s, yPath s)
            have hγ_cont : Continuous γ := (hbandPhi_cont σ).comp (htPath_cont.prodMk hyPath_cont)
            have h0 := mem_closed_of_unitInterval_path hS'closed hγ_cont fun s hs0 hs1 ↦ by
              apply hpS'
              rw [hp_set]
              have hsupp := support_lineMap_barycenter (L.isRelLowerSet_faces σ.property).1 t hs0
              have hlt := hrootExt_lt_int σ hi01 (tPath s) hsupp
              have hclamp_lo : g₀ (tPath s) ≤ max (g₀ (tPath s)) (min (g₁ (tPath s)) y) :=
                le_max_left _ _
              have hclamp_hi : max (g₀ (tPath s)) (min (g₁ (tPath s)) y) ≤ g₁ (tPath s) :=
                max_le hlt.le (min_le_left _ _)
              have h1s : 0 < 1 - (s : ℝ) := sub_pos.mpr hs1
              refine ⟨(tPath s, yPath s), ⟨hsupp, ?_, ?_⟩, rfl⟩
              · dsimp only [yPath]; nlinarith
              · dsimp only [yPath]; nlinarith
            have hγ0 : γ 0 = φ (t, y) := by
              have ht0 : tPath 0 = t := StandardSimplex.lineMap_zero t b
              have hy0 : yPath 0 = y := by
                simp only [yPath, ht0, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
                rw [min_eq_right h2, max_eq_right h1]
              simp only [γ, ht0, hy0]
            exact hγ0 ▸ h0
          obtain ⟨FZ, hFZ_sub, hFZ_down, hFZ_iff⟩ :=
            exists_coincidence_finset_of_face_indices g₀ g₁ (hrootExt_cont σ i₀)
              (hrootExt_cont σ i₁) (hrootExt_lt_int σ hi01) fun τ hτσ hτne ↦ by
                let τF : Face L := ⟨τ, (L.isRelLowerSet_faces σ.property).2 hτσ hτne⟩
                by_cases hEq : faceIdx σ i₀ τF hτσ = faceIdx σ i₁ τF hτσ
                · left
                  intro t ht
                  dsimp only [g₀, g₁]
                  rw [hfaceIdx_eq σ i₀ τF hτσ t ht, hfaceIdx_eq σ i₁ τF hτσ t ht, hEq]
                · right
                  intro t ht
                  dsimp only [g₀, g₁]
                  rw [hfaceIdx_eq σ i₀ τF hτσ t ht, hfaceIdx_eq σ i₁ τF hτσ t ht]
                  exact fun h ↦ hEq (((D_of τF).strictMono_root _).injective h)
          -- Exact piece decomposition of the band boundary `Bdry`.
          let B_dom : Set (StandardSimplex σ.val × ℝ) := {q | g₀ q.1 ≤ q.2 ∧ q.2 ≤ g₁ q.1}
          let Bdry_dom : Set (StandardSimplex σ.val × ℝ) :=
            {q | q ∈ B_dom ∧ (q.1.val.support ≠ σ.val ∨ q.2 = g₀ q.1 ∨ q.2 = g₁ q.1)}
          let Bdry : Set (Fin (n + 1) → ℝ) := φ '' Bdry_dom
          let IsBdryPiece (q : Finset (Fin m₀) × Bool × ℕ) : Prop :=
            q = (σ.val, false, i₀.val) ∨ q = (σ.val, false, i₁.val) ∨
            ∃ (τ : Face L) (hτσ : τ.val ⊆ σ.val), τ.val ≠ σ.val ∧
              ((∃ a : Fin (D_of τ).count,
                  faceIdx σ i₀ τ hτσ ≤ a ∧ a ≤ faceIdx σ i₁ τ hτσ ∧
                  q = (τ.val, false, a.val)) ∨
               (∃ (a : ℕ) (ha : a + 1 < (D_of τ).count),
                  (faceIdx σ i₀ τ hτσ).val ≤ a ∧ a < (faceIdx σ i₁ τ hτσ).val ∧
                  q = (τ.val, true, a)))
          have hbdry_exact : ∀ z : Fin (n + 1) → ℝ,
              z ∈ Bdry ↔ ∃ q, IsBdryPiece q ∧ z ∈ pieceSet q := by
            intro z
            constructor
            · rintro ⟨⟨t, y⟩, ⟨⟨hle0, hle1⟩, hcond⟩, rfl⟩
              by_cases ht : t.val.support = σ.val
              · have hy01 : y = g₀ t ∨ y = g₁ t := by
                  rcases hcond with hne | h0 | h1
                  · exact (hne ht).elim
                  · exact Or.inl h0
                  · exact Or.inr h1
                rcases hy01 with rfl | rfl
                · refine ⟨(σ.val, false, i₀.val), Or.inl rfl, ?_⟩
                  rw [hbandPhi_mem_sec_iff σ i₀ t ht]
                  exact hrootExt_int σ i₀ t ht
                · refine ⟨(σ.val, false, i₁.val), Or.inr (Or.inl rfl), ?_⟩
                  rw [hbandPhi_mem_sec_iff σ i₁ t ht]
                  exact hrootExt_int σ i₁ t ht
              · have ht_sub : t.val.support ⊆ σ.val := StandardSimplex.support_subset t
                have ht_ne : t.val.support.Nonempty := by
                  by_contra hem
                  rw [Finset.not_nonempty_iff_eq_empty] at hem
                  have hsum := StandardSimplex.sum_eq_one t
                  rw [Finsupp.sum, hem, Finset.sum_empty] at hsum
                  exact zero_ne_one hsum
                let τ : Face L := ⟨t.val.support, (L.isRelLowerSet_faces σ.property).2 ht_sub ht_ne⟩
                let u : StandardSimplex τ.val :=
                  mkStandardSimplex t.val (StandardSimplex.nonneg t)
                    (StandardSimplex.sum_eq_one t) Subset.rfl
                have hfi : faceInclusion L τ u = faceInclusion L σ t := by
                  apply Subtype.ext; rw [faceInclusion_val, faceInclusion_val]; rfl
                have hφ_eq : φ (t, y) = bandPhi τ (u, y) := by
                  simp only [φ, bandPhi, hfi]
                let xC : C_of τ := ⟨(ψ (faceInclusion L τ u) : Fin n → ℝ),
                  hC_map τ (by rw [faceInclusion_val]; rfl)⟩
                have hxC_eq : (⟨(ψ (faceInclusion L σ t) : Fin n → ℝ),
                    hC_map τ (by rw [faceInclusion_val])⟩ : C_of τ) = xC :=
                  Subtype.ext (congrArg (fun x ↦ (ψ x : Fin n → ℝ)) hfi.symm)
                let a₀ := faceIdx σ i₀ τ ht_sub
                let a₁ := faceIdx σ i₁ τ ht_sub
                have hg0_eq : g₀ t = (D_of τ).root a₀ xC := by
                  dsimp only [g₀]; rw [hfaceIdx_eq σ i₀ τ ht_sub t rfl, hxC_eq]
                have hg1_eq : g₁ t = (D_of τ).root a₁ xC := by
                  dsimp only [g₁]; rw [hfaceIdx_eq σ i₁ τ ht_sub t rfl, hxC_eq]
                by_cases hhit : ∃ a : Fin (D_of τ).count, (D_of τ).root a xC = y
                · obtain ⟨a, ha⟩ := hhit
                  have ha0 : a₀ ≤ a :=
                    ((D_of τ).strictMono_root xC).le_iff_le.mp (by rw [← hg0_eq, ha]; exact hle0)
                  have ha1 : a ≤ a₁ :=
                    ((D_of τ).strictMono_root xC).le_iff_le.mp (by rw [← hg1_eq, ha]; exact hle1)
                  refine ⟨(τ.val, false, a.val),
                    Or.inr (Or.inr ⟨τ, ht_sub, ht, Or.inl ⟨a, ha0, ha1, rfl⟩⟩), ?_⟩
                  rw [hφ_eq, hbandPhi_mem_sec_iff τ a u rfl]
                  exact ha.symm
                · push Not at hhit
                  have hlt0 : (D_of τ).root a₀ xC < y :=
                    lt_of_le_of_ne (hg0_eq ▸ hle0) (hhit a₀)
                  have hlt1 : y < (D_of τ).root a₁ xC :=
                    lt_of_le_of_ne (hg1_eq ▸ hle1) (Ne.symm (hhit a₁))
                  let below : Finset (Fin (D_of τ).count) :=
                    Finset.univ.filter fun a ↦ (D_of τ).root a xC < y
                  have hbelow_ne : below.Nonempty :=
                    ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt0⟩⟩
                  let aMax : Fin (D_of τ).count := below.max' hbelow_ne
                  have haMax_lt : (D_of τ).root aMax xC < y :=
                    (Finset.mem_filter.mp (Finset.max'_mem below hbelow_ne)).2
                  have ha0_le : a₀ ≤ aMax :=
                    Finset.le_max' below a₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt0⟩)
                  have haMax_lt_a1 : aMax < a₁ :=
                    ((D_of τ).strictMono_root xC).lt_iff_lt.mp (haMax_lt.trans hlt1)
                  have ha_succ : aMax.val + 1 < (D_of τ).count :=
                    lt_of_le_of_lt haMax_lt_a1 a₁.isLt
                  let aNext : Fin (D_of τ).count := ⟨aMax.val + 1, ha_succ⟩
                  have haNext_gt : y < (D_of τ).root aNext xC := by
                    have hnot : ¬ (D_of τ).root aNext xC < y := fun hlt ↦ by
                      have hle := Finset.le_max' below aNext
                        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
                      exact Nat.not_succ_le_self aMax.val hle
                    exact lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm (hhit aNext))
                  refine ⟨(τ.val, true, aMax.val),
                    Or.inr (Or.inr ⟨τ, ht_sub, ht,
                      Or.inr ⟨aMax.val, ha_succ, ha0_le, haMax_lt_a1, rfl⟩⟩), ?_⟩
                  rw [hφ_eq, hbandPhi_mem_band_iff τ aMax.val ha_succ u rfl]
                  exact ⟨haMax_lt, haNext_gt⟩
            · rintro ⟨q, hqB, hz⟩
              rcases hqB with rfl | rfl | ⟨τ, hτσ, hτne, hτq⟩
              · rw [hpieceSet_sec σ i₀] at hz
                obtain ⟨t, _, rfl⟩ := hz
                exact ⟨(t, g₀ t), ⟨⟨le_rfl, hrootExt_le σ hi01 t⟩, Or.inr (Or.inl rfl)⟩, rfl⟩
              · rw [hpieceSet_sec σ i₁] at hz
                obtain ⟨t, _, rfl⟩ := hz
                exact ⟨(t, g₁ t), ⟨⟨hrootExt_le σ hi01 t, le_rfl⟩, Or.inr (Or.inr rfl)⟩, rfl⟩
              · rcases hτq with ⟨a, ha0, ha1, rfl⟩ | ⟨a, ha, ha0, ha1, rfl⟩
                · rw [hpieceSet_sec τ a] at hz
                  obtain ⟨u, hu, rfl⟩ := hz
                  let t : StandardSimplex σ.val :=
                    mkStandardSimplex u.val (StandardSimplex.nonneg u)
                      (StandardSimplex.sum_eq_one u) ((StandardSimplex.support_subset u).trans hτσ)
                  have ht_supp : t.val.support = τ.val := hu
                  have hfi : faceInclusion L τ u = faceInclusion L σ t := by
                    apply Subtype.ext; rw [faceInclusion_val, faceInclusion_val]; rfl
                  let xC : C_of τ := ⟨(ψ (faceInclusion L σ t) : Fin n → ℝ),
                    hC_map τ (by rw [faceInclusion_val]; exact ht_supp)⟩
                  have hroot_u : rootExt τ a u = (D_of τ).root a xC := by
                    rw [hrootExt_int τ a u hu]
                    congr 1; exact Subtype.ext (congrArg (fun x ↦ (ψ x : Fin n → ℝ)) hfi)
                  refine ⟨(t, rootExt τ a u), ⟨⟨?_, ?_⟩, Or.inl (by rw [ht_supp]; exact hτne)⟩, ?_⟩
                  · dsimp only [g₀]; rw [hfaceIdx_eq σ i₀ τ hτσ t ht_supp, hroot_u]
                    exact ((D_of τ).strictMono_root xC).monotone ha0
                  · dsimp only [g₁]; rw [hfaceIdx_eq σ i₁ τ hτσ t ht_supp, hroot_u]
                    exact ((D_of τ).strictMono_root xC).monotone ha1
                  · simp only [φ, bandPhi, secPhi, hfi]
                · rw [hpieceSet_band τ a ha] at hz
                  obtain ⟨⟨u, y⟩, ⟨hu, h1, h2⟩, rfl⟩ := hz
                  let t : StandardSimplex σ.val :=
                    mkStandardSimplex u.val (StandardSimplex.nonneg u)
                      (StandardSimplex.sum_eq_one u) ((StandardSimplex.support_subset u).trans hτσ)
                  have ht_supp : t.val.support = τ.val := hu
                  have hfi : faceInclusion L τ u = faceInclusion L σ t := by
                    apply Subtype.ext; rw [faceInclusion_val, faceInclusion_val]; rfl
                  let xC : C_of τ := ⟨(ψ (faceInclusion L σ t) : Fin n → ℝ),
                    hC_map τ (by rw [faceInclusion_val]; exact ht_supp)⟩
                  have hlt_lo : (D_of τ).root ⟨a, Nat.lt_of_succ_lt ha⟩ xC < y := by
                    rw [hrootExt_int τ ⟨a, Nat.lt_of_succ_lt ha⟩ u hu] at h1
                    have heq : (⟨(ψ (faceInclusion L τ u) : Fin n → ℝ),
                        hC_map τ (by rw [faceInclusion_val]; exact hu)⟩ : C_of τ) = xC :=
                      Subtype.ext (congrArg (fun x ↦ (ψ x : Fin n → ℝ)) hfi)
                    exact heq ▸ h1
                  have hlt_hi : y < (D_of τ).root ⟨a + 1, ha⟩ xC := by
                    rw [hrootExt_int τ ⟨a + 1, ha⟩ u hu] at h2
                    have heq : (⟨(ψ (faceInclusion L τ u) : Fin n → ℝ),
                        hC_map τ (by rw [faceInclusion_val]; exact hu)⟩ : C_of τ) = xC :=
                      Subtype.ext (congrArg (fun x ↦ (ψ x : Fin n → ℝ)) hfi)
                    exact heq ▸ h2
                  refine ⟨(t, y), ⟨⟨?_, ?_⟩, Or.inl (by rw [ht_supp]; exact hτne)⟩, ?_⟩
                  · dsimp only [g₀]; rw [hfaceIdx_eq σ i₀ τ hτσ t ht_supp]
                    exact (((D_of τ).strictMono_root xC).monotone
                      (show faceIdx σ i₀ τ hτσ ≤ ⟨a, Nat.lt_of_succ_lt ha⟩ from ha0)).trans
                      hlt_lo.le
                  · dsimp only [g₁]; rw [hfaceIdx_eq σ i₁ τ hτσ t ht_supp]
                    exact hlt_hi.le.trans (((D_of τ).strictMono_root xC).monotone
                      (show ⟨a + 1, ha⟩ ≤ faceIdx σ i₁ τ hτσ from ha1))
                  · simp only [φ, bandPhi, hfi]
          -- Every boundary piece meeting `Bdry` belongs to `AllPieces` and `W`.
          have hBdryPiece_in_W {q : Finset (Fin m₀) × Bool × ℕ} (hqB : IsBdryPiece q)
              {z : Fin (n + 1) → ℝ} (hzq : z ∈ pieceSet q) (hzB : z ∈ Bdry) :
              q ∈ AllPieces ∧ q ∈ W := by
            have hzS' : z ∈ S' := by
              obtain ⟨r, ⟨hr, _⟩, rfl⟩ := hzB; exact hcl_sub_S' r hr.1 hr.2
            rcases hqB with rfl | rfl | ⟨τ, hτσ, hτne, hτq⟩
            · have hAll := hpiece_mem_AllPieces_of_inter (σ.val, false, i₀.val)
                σ.property (Or.inl ⟨rfl, i₀.isLt⟩) hzq hzS'
              exact ⟨hAll, Finset.mem_union_left U
                (Finset.mem_filter.mpr ⟨hAll, Or.inr ⟨hcard, rfl⟩⟩)⟩
            · have hAll := hpiece_mem_AllPieces_of_inter (σ.val, false, i₁.val)
                σ.property (Or.inl ⟨rfl, i₁.isLt⟩) hzq hzS'
              exact ⟨hAll, Finset.mem_union_left U
                (Finset.mem_filter.mpr ⟨hAll, Or.inr ⟨hcard, rfl⟩⟩)⟩
            · have hlt_card : τ.val.card < c + 1 := by
                have := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hτσ, hτne⟩)
                dsimp only [σ] at this; omega
              rcases hτq with ⟨a, _, _, rfl⟩ | ⟨a, ha, _, _, rfl⟩
              · have hAll := hpiece_mem_AllPieces_of_inter (τ.val, false, a.val)
                  τ.property (Or.inl ⟨rfl, a.isLt⟩) hzq hzS'
                exact ⟨hAll, Finset.mem_union_left U
                  (Finset.mem_filter.mpr ⟨hAll, Or.inl hlt_card⟩)⟩
              · have hAll := hpiece_mem_AllPieces_of_inter (τ.val, true, a)
                  τ.property (Or.inr ⟨rfl, ha⟩) hzq hzS'
                exact ⟨hAll, Finset.mem_union_left U
                  (Finset.mem_filter.mpr ⟨hAll, Or.inl hlt_card⟩)⟩
          have hbdry_sub_A : Bdry ⊆ A := by
            intro z hzB
            obtain ⟨q, hqB, hzq⟩ := (hbdry_exact z).mp hzB
            exact mem_biUnion (hBdryPiece_in_W hqB hzq hzB).2 hzq
          have hBdry_closed : IsClosed ((Subtype.val : A → Fin (n + 1) → ℝ) ⁻¹' Bdry) := by
            have hBdom_comp : IsCompact B_dom := by
              have hcl : IsClosed B_dom :=
                (isClosed_le ((hrootExt_cont σ i₀).comp continuous_fst) continuous_snd).inter
                  (isClosed_le continuous_snd ((hrootExt_cont σ i₁).comp continuous_fst))
              obtain ⟨M₁, hM₁⟩ := (isCompact_range (hrootExt_cont σ i₀)).isBounded.subset_closedBall
                (0 : ℝ)
              obtain ⟨M₂, hM₂⟩ := (isCompact_range (hrootExt_cont σ i₁)).isBounded.subset_closedBall
                (0 : ℝ)
              let M' : ℝ := max (max M₁ M₂) 0
              have hsub' : B_dom ⊆ (univ : Set (StandardSimplex σ.val)) ×ˢ Icc (-M') M' := by
                rintro ⟨t, y⟩ ⟨h1, h2⟩
                have ha1 : |g₀ t| ≤ M₁ := by
                  simpa [Metric.mem_closedBall, Real.dist_eq] using hM₁ ⟨t, rfl⟩
                have ha2 : |g₁ t| ≤ M₂ := by
                  simpa [Metric.mem_closedBall, Real.dist_eq] using hM₂ ⟨t, rfl⟩
                have hM1le : M₁ ≤ M' := (le_max_left M₁ M₂).trans (le_max_left _ 0)
                have hM2le : M₂ ≤ M' := (le_max_right M₁ M₂).trans (le_max_left _ 0)
                refine ⟨mem_univ t, ?_, ?_⟩
                · have := (abs_le.mp ha1).1; linarith
                · have := (abs_le.mp ha2).2; linarith
              exact (isCompact_univ.prod isCompact_Icc).of_isClosed_subset hcl hsub'
            have hB_closed : IsClosed (φ '' B_dom) := (hBdom_comp.image (hbandPhi_cont σ)).isClosed
            have hpre : (Subtype.val : A → Fin (n + 1) → ℝ) ⁻¹' Bdry =
                (Subtype.val : A → Fin (n + 1) → ℝ) ⁻¹' (φ '' B_dom) := by
              ext ⟨z, hzA⟩
              simp only [mem_preimage]
              constructor
              · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq.1, rfl⟩
              · rintro ⟨q, hq, rfl⟩
                by_cases hcond : q.1.val.support ≠ σ.val ∨ q.2 = g₀ q.1 ∨ q.2 = g₁ q.1
                · exact ⟨q, ⟨hq, hcond⟩, rfl⟩
                · push Not at hcond
                  exact (disjoint_left.mp hdisj
                    ⟨q, ⟨hcond.1, lt_of_le_of_ne hq.1 (Ne.symm hcond.2.1),
                      lt_of_le_of_ne hq.2 hcond.2.2⟩, rfl⟩ hzA).elim
            rw [hpre]
            exact hB_closed.preimage continuous_subtypeVal
          obtain ⟨Q, hQ_le, hQ_iff⟩ := exists_subcomplex_of_closed_dichotomy K Φ hBdry_closed
            fun τ hτ ↦ by
              obtain ⟨q, hqW, hq_map⟩ := hK_piece τ hτ
              by_cases hex : ∃ z ∈ pieceSet q, z ∈ Bdry
              · left
                obtain ⟨z, hzq, hzB⟩ := hex
                obtain ⟨q', hq'B, hzq'⟩ := (hbdry_exact z).mp hzB
                have hq'All := (hBdryPiece_in_W hq'B hzq' hzB).1
                have hqEq : q = q' := by
                  by_contra hne
                  exact disjoint_left.mp (hpiece_disj (hW_sub hqW) hq'All hne) hzq hzq'
                intro x hx
                exact (hbdry_exact _).mpr ⟨q', hq'B, hqEq ▸ hq_map x hx⟩
              · right
                push Not at hex
                intro x hx
                exact hex _ (hq_map x hx)
          obtain ⟨Φ', hΦ'_old, hΦ'_new⟩ := exists_attach_band hQ_le Φ
            (L.isRelLowerSet_faces σ.property).1 g₀ g₁ (hrootExt_cont σ i₀) (hrootExt_cont σ i₁)
            (hrootExt_le σ hi01) FZ hFZ_sub hFZ_down hFZ_iff
            φ (hbandPhi_cont σ) (hbandPhi_inj σ) hdisj hbdry_sub_A hQ_iff
          have hunion_eq : A ∪ φ '' {q : StandardSimplex σ.val × ℝ |
              q.1.val.support = σ.val ∧ g₀ q.1 < q.2 ∧ q.2 < g₁ q.1} =
              ⋃ q ∈ secPieces (c + 1) ∪ insert p U, pieceSet q := by
            rw [← hp_set]
            ext z
            simp only [A, W, mem_union, mem_iUnion, Finset.mem_union, Finset.mem_insert]
            constructor
            · rintro (⟨q, hq1 | hq2, hz⟩ | hz)
              · exact ⟨q, Or.inl hq1, hz⟩
              · exact ⟨q, Or.inr (Or.inr hq2), hz⟩
              · exact ⟨p, Or.inr (Or.inl rfl), hz⟩
            · rintro ⟨q, hq1 | rfl | hq2, hz⟩
              · exact Or.inl ⟨q, Or.inl hq1, hz⟩
              · exact Or.inr hz
              · exact Or.inl ⟨q, Or.inr hq2, hz⟩
          refine ⟨m + 1, attachCone K Q hQ_le, Φ'.trans (Homeomorph.setCongr hunion_eq),
            fun ρ hρ ↦ ?_⟩
          rcases (mem_attachCone_iff).mp hρ with ⟨τ, hτ, rfl⟩ | rfl | ⟨τ, hτ, rfl⟩
          · obtain ⟨q, hqW, hq_map⟩ := hK_piece τ hτ
            have hqW' : q ∈ secPieces (c + 1) ∪ insert p U := by
              rcases Finset.mem_union.mp hqW with h1 | h2
              · exact Finset.mem_union_left _ h1
              · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2)
            refine ⟨q, hqW', fun x hx ↦ ?_⟩
            obtain ⟨y, hy, hEq⟩ := hΦ'_old τ hτ x hx
            change (Φ' x : Fin (n + 1) → ℝ) ∈ pieceSet q
            rw [hEq]; exact hq_map y hy
          · refine ⟨p, Finset.mem_union_right _ (Finset.mem_insert_self p U), fun x hx ↦ ?_⟩
            rw [hp_set]
            exact hΦ'_new _ hρ (Finset.mem_singleton_self _) x hx
          · refine ⟨p, Finset.mem_union_right _ (Finset.mem_insert_self p U), fun x hx ↦ ?_⟩
            rw [hp_set]
            exact hΦ'_new _ hρ (Finset.mem_insert_self _ _) x hx
      have hfull_eq : secPieces (c + 1) ∪ levelBands (c + 1) = fullPieces (c + 1) := by
        ext p
        simp only [secPieces, levelBands, fullPieces, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hp, hlt | ⟨heq, _⟩⟩ | ⟨hp, heq, _⟩)
          · exact ⟨hp, hlt.le⟩
          · exact ⟨hp, heq.le⟩
          · exact ⟨hp, heq.le⟩
        · rintro ⟨hp, hle⟩
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl ⟨hp, Or.inl hlt⟩
          · cases hb : p.2.1
            · exact Or.inl ⟨hp, Or.inr ⟨heq, rfl⟩⟩
            · exact Or.inr ⟨hp, heq, rfl⟩
      exact hfull_eq ▸ hphase2 (levelBands (c + 1)) Subset.rfl
  -- Step 6: assemble the full triangulation of `S'`, extract subcomplexes `P j` for `T' j`,
  -- and pull back across the shear homeomorphism to `(S, T)`.
  have hfull_all : fullPieces m₀ = AllPieces := by
    ext p
    simp only [fullPieces, Finset.mem_filter, and_iff_left_iff_imp]
    intro _
    exact (Finset.card_le_univ p.1).trans (by simp)
  obtain ⟨m, K, Φ_all, hK_piece⟩ := hfull_all ▸ hfull_tri m₀
  let Φ' : Realization K ≃ₜ S' := Φ_all.trans (Homeomorph.setCongr hAllPieces_cover)
  have hP_ex (j : Fin k) : ∃ Pj : PreAbstractSimplicialComplex (Fin m),
      Pj ≤ K.toPreAbstractSimplicialComplex ∧
      ∀ x : Realization K, (Φ' x : Fin (n + 1) → ℝ) ∈ T' j ↔ x.val.support ∈ Pj := by
    refine exists_subcomplex_of_closed_dichotomy K Φ'
      ((hT'closed j).preimage continuous_subtypeVal) fun τ hτ ↦ ?_
    obtain ⟨p, hpAll, hp_map⟩ := hK_piece τ hτ
    obtain ⟨hσ, hvalid, _⟩ := (hmem_AllPieces p).mp hpAll
    obtain ⟨E, hE, hsubE⟩ := hpiece_in_stackCell p hσ hvalid
    rcases (hS'_cell_dich (C_of ⟨p.1, hσ⟩) (hC_mem ⟨p.1, hσ⟩) hE).2 j with hET | hEdisj
    · left
      intro x hx
      exact hET (hsubE (hp_map x hx))
    · right
      intro x hx
      exact disjoint_left.mp hEdisj (hsubE (hp_map x hx))
  choose P hP_le hP_iff using hP_ex
  have hinv_mem (y : S) : (shearHomeomorph v).symm y.val ∈ S' := by
    change shearHomeomorph v ((shearHomeomorph v).symm y.val) ∈ S
    rw [(shearHomeomorph v).apply_symm_apply]
    exact y.property
  let eS : S' ≃ₜ S := {
    toFun := fun y ↦ ⟨shearHomeomorph v y.val, y.property⟩
    invFun := fun y ↦ ⟨(shearHomeomorph v).symm y.val, hinv_mem y⟩
    left_inv := fun y ↦ Subtype.ext ((shearHomeomorph v).symm_apply_apply y.val)
    right_inv := fun y ↦ Subtype.ext ((shearHomeomorph v).apply_symm_apply y.val)
    continuous_toFun :=
      ((shearHomeomorph v).continuous.comp continuous_subtypeVal).subtype_mk (fun y ↦ y.property)
    continuous_invFun :=
      ((shearHomeomorph v).symm.continuous.comp continuous_subtypeVal).subtype_mk hinv_mem }
  refine ⟨m, K, Φ'.trans eS, P, hP_le, fun j x ↦ ?_⟩
  exact hP_iff j x

/-! ### Main triangulation theorems -/

/-- **Compact semialgebraic triangulation theorem**: every compact semialgebraic set `S ⊆ ℝⁿ`
together with finitely many closed semialgebraic subsets `T_j ⊆ S` admits a finite simplicial
triangulation realizing each `T_j` as a subcomplex. -/
theorem exists_triangulation_compact_semialgebraic {n k : ℕ}
    {S : Set (Fin n → ℝ)} (hScomp : IsCompact S) (hSsa : IsSemialgebraic S)
    {T : Fin k → Set (Fin n → ℝ)} (hTsub : ∀ j, T j ⊆ S) (hTclosed : ∀ j, IsClosed (T j))
    (hTsa : ∀ j, IsSemialgebraic (T j)) :
    ∃ (m : ℕ) (K : AbstractSimplicialComplex (Fin m)) (Φ : Realization K ≃ₜ S)
      (P : Fin k → PreAbstractSimplicialComplex (Fin m)),
      (∀ j, P j ≤ K.toPreAbstractSimplicialComplex) ∧
      ∀ j (x : Realization K), (Φ x : Fin n → ℝ) ∈ T j ↔ x.val.support ∈ P j := by
  induction n generalizing k with
  | zero =>
    exact exists_triangulation_zero
  | succ n ih =>
    exact exists_triangulation_step_succ (fun {_ _} h1 h2 {_} h3 h4 h5 ↦ ih h1 h2 h3 h4 h5)
      hScomp hSsa hTsub hTclosed hTsa

/-- **Simultaneous triangulation of complex projective zero loci**: `ℙ^N(ℂ)` together with
finitely many projective algebraic zero loci `complexProjectiveZeroLocus (F j)` defined by finite
families of homogeneous polynomials admits a finite simplicial triangulation realizing each zero
locus as a subcomplex. -/
theorem exists_triangulation_complexProjectiveZeroLoci {N k : ℕ}
    {c : Fin k → ℕ}
    {F : ∀ j : Fin k, Fin (c j) → MvPolynomial (Fin (N + 1)) ℂ}
    {deg : ∀ j : Fin k, Fin (c j) → ℕ}
    (hF : ∀ j i, (F j i).IsHomogeneous (deg j i)) :
    ∃ (m : ℕ) (K : AbstractSimplicialComplex (Fin m))
      (Φ : Realization K ≃ₜ ℙ ℂ (Fin (N + 1) → ℂ))
      (P : Fin k → PreAbstractSimplicialComplex (Fin m)),
      (∀ j, P j ≤ K.toPreAbstractSimplicialComplex) ∧
      ∀ j (x : Realization K),
        Φ x ∈ complexProjectiveZeroLocus (F j) ↔ x.val.support ∈ P j := by
  let idx := (Fin (N + 1) × Fin (N + 1)) ⊕ (Fin (N + 1) × Fin (N + 1))
  let d : ℕ := Fintype.card idx
  let eIdx : idx ≃ Fin d := Fintype.equivFin idx
  let matToPi : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ≃ₜ (Fin (N + 1) × Fin (N + 1) → ℂ) := {
    toFun := fun A p ↦ A p.1 p.2
    invFun := fun f ↦ Matrix.of fun i j ↦ f (i, j)
    left_inv := fun A ↦ by ext i j; rfl
    right_inv := fun f ↦ by ext ⟨i, j⟩; rfl
    continuous_toFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
    continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply (i, j) }
  let emb : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ ≃ₜ (Fin d → ℝ) :=
    (matToPi.trans (complexToRealPi (Fin (N + 1) × Fin (N + 1))).toHomeomorph).trans
      (Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) eIdx)
  have hemb_symm (x : Fin d → ℝ) :
      emb.symm x = Matrix.of (fun i j ↦
        (complexToRealPi (Fin (N + 1) × Fin (N + 1))).symm (x ∘ eIdx) (i, j)) := by
    have hpi : (Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) eIdx).symm x = x ∘ eIdx := by
      ext a
      exact Equiv.piCongrLeft_symm_apply (fun _ ↦ ℝ) eIdx x a
    ext i j
    change ((complexToRealPi (Fin (N + 1) × Fin (N + 1))).symm
      ((Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) eIdx).symm x)) (i, j) = _
    rw [hpi]
    rfl
  have hpre_img (A : Set (Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) :
      emb '' A = (fun x : Fin d → ℝ ↦ x ∘ eIdx) ⁻¹' {a : idx → ℝ |
        Matrix.of (fun i j ↦ (complexToRealPi (Fin (N + 1) × Fin (N + 1))).symm a (i, j)) ∈
          A} := by
    ext x
    constructor
    · rintro ⟨M, hM, rfl⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [← hemb_symm, emb.symm_apply_apply]
      exact hM
    · intro hx
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx
      exact ⟨emb.symm x, by rw [hemb_symm]; exact hx, emb.apply_symm_apply x⟩
  let embProj : ℙ ℂ (Fin (N + 1) → ℂ) → (Fin d → ℝ) :=
    fun p ↦ emb (Projectivization.hermitianProjector p)
  have hembProj_cl : IsClosedEmbedding embProj :=
    emb.isClosedEmbedding.comp Projectivization.isClosedEmbedding_hermitianProjector
  let S : Set (Fin d → ℝ) := range embProj
  have hS_eq : S = emb '' hermitianProjectorLocus (Fin (N + 1)) ℂ := by
    rw [← Projectivization.range_hermitianProjector, ← Set.range_comp]; rfl
  have hScomp : IsCompact S := by
    rw [hS_eq]; exact isCompact_hermitianProjectorLocus.image emb.continuous
  have hSsa : IsSemialgebraic S := by
    rw [hS_eq, hpre_img]
    exact isSemialgebraic_hermitianProjectorLocus.preimage_comp eIdx
  let T : Fin k → Set (Fin d → ℝ) := fun j ↦ embProj '' complexProjectiveZeroLocus (F j)
  have hTsub (j : Fin k) : T j ⊆ S := image_subset_range _ _
  have hTclosed (j : Fin k) : IsClosed (T j) :=
    hembProj_cl.isClosedMap _ (isClosed_complexProjectiveZeroLocus (F j))
  have hTsa (j : Fin k) : IsSemialgebraic (T j) := by
    have hT_eq : T j = emb '' (Projectivization.hermitianProjector ''
        complexProjectiveZeroLocus (F j)) := by
      simp [T, embProj, Set.image_image]
    rw [hT_eq, hpre_img]
    exact (isSemialgebraic_image_hermitianProjector_complexProjectiveZeroLocus (hF j)).preimage_comp
      eIdx
  obtain ⟨m, K, Φ_S, P, hP_le, hP_iff⟩ :=
    exists_triangulation_compact_semialgebraic hScomp hSsa hTsub hTclosed hTsa
  let eProj : ℙ ℂ (Fin (N + 1) → ℂ) ≃ₜ S := hembProj_cl.isEmbedding.toHomeomorph
  refine ⟨m, K, Φ_S.trans eProj.symm, P, hP_le, fun j x ↦ ?_⟩
  rw [← hP_iff j x]
  have hval : embProj (eProj.symm (Φ_S x)) = (Φ_S x : Fin d → ℝ) :=
    congrArg Subtype.val (eProj.apply_symm_apply (Φ_S x))
  change eProj.symm (Φ_S x) ∈ complexProjectiveZeroLocus (F j) ↔ (Φ_S x : Fin d → ℝ) ∈ T j
  rw [← hval]
  exact (hembProj_cl.injective.mem_set_image).symm

end AlgebraicGeometry

end
