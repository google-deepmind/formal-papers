module

public import PaperLib.Algebra.Category.StarAlgCat.Adjunction
public import PaperLib.Analysis.KasparovAssembly.GroupCStar
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic

/-!
# Isometric Subgroup Embeddings of Reduced Group $C^*$-Algebras

This module establishes the functorial isometric $*$-embedding $C^*_r(H) \hookrightarrow C^*_r(G)$
induced by an arbitrary injective group homomorphism $\iota : H \hookrightarrow G$, together with
the group $*$-algebra enhancement and norm-density of $\mathbb{C}[G] \hookrightarrow C^*_r(G)$ and
the coordinate isometry specialization to restricted direct products $\prod'_{j \in I} H_j$:

1. **Group $*$-algebra embedding and density**: under `open scoped GroupStarAlgebra`,
   `PaperLib.groupAlgebraToReducedGroupCStar` preserves `star`, upgrades to the faithful unital
   $\mathbb{C}$-$*$-algebra homomorphism
   `PaperLib.MonoidAlgebra.groupAlgebraToReducedGroupCStarStarAlgHom`, and has norm-dense range in
   $C^*_r(G)$ (`PaperLib.MonoidAlgebra.denseRange_groupAlgebraToReducedGroupCStar`).
2. **Right-coset Hilbert-space amplification and isometric subgroup functoriality**: for any
   injective group homomorphism $\iota : H \hookrightarrow G$, decomposing $G \simeq (H \backslash
   G) \times H$ via right cosets $g = \iota(h) r_c$ induces a unitary isomorphism
   $\ell^2(H \backslash G, \ell^2(H)) \simeq \ell^2(G)$ under which diagonal operator amplification
   intertwines $\lambda_H(h)$ with $\lambda_G(\iota(h))$. Restricting to $C^*_r(H)$ yields the
   unique continuous unital $*$-algebra homomorphism `PaperLib.ReducedGroupCStar.mapOfInjective`
   preserving left-regular generators, group-algebra pushforwards, the canonical tracial state
   `PaperLib.canonicalGroupTrace`, and operator norms (`‖mapOfInjective ι hι x‖ = ‖x‖`), whence
   `‖groupAlgebraToReducedGroupCStar G (MonoidAlgebra.mapDomain ι f)‖ =
   ‖groupAlgebraToReducedGroupCStar H f‖`.
3. **Restricted direct product specialization and sharpness**: each coordinate inclusion
   `RestrictedProduct.mulSingleMonoidHom _ i` into `Πʳ j, [H j, (⊥ : Subgroup (H j))]` admits
   `RestrictedProduct.evalMonoidHom H i` as a left inverse and therefore induces an isometric
   embedding on reduced group $C^*$-norms, whereas non-injective homomorphisms fail norm
   preservation even on $\mathbb{Z}/2\mathbb{Z} \to \{1\}$.

## Main definitions

* `PaperLib.MonoidAlgebra.groupAlgebraToReducedGroupCStarStarAlgHom`: canonical unital
  $\mathbb{C}$-$*$-algebra embedding $\mathbb{C}[G] \to C^*_r(G)$ extending the left regular
  representation.
* `PaperLib.ReducedGroupCStar.mapOfInjective`: canonical isometric unital $\mathbb{C}$-$*$-algebra
  embedding $C^*_r(H) \to C^*_r(G)$ induced by an injective group homomorphism
  $\iota : H \hookrightarrow G$.
* `PaperLib.ReducedGroupCStar.mapOfInjectiveLinearIsometry`: `mapOfInjective` bundled as a
  $\mathbb{C}$-linear isometry $C^*_r(H) \to_{\ell i} C^*_r(G)$.
* `PaperLib.ReducedGroupCStar.mapSubgroup`: canonical isometric $*$-embedding
  $C^*_r(S) \hookrightarrow C^*_r(G)$ for a subgroup $S \le G$.

## Main results

* `PaperLib.MonoidAlgebra.map_star_groupAlgebraToReducedGroupCStar`,
  `PaperLib.MonoidAlgebra.groupAlgebraToReducedGroupCStarStarAlgHom_def`,
  `PaperLib.MonoidAlgebra.groupAlgebraToReducedGroupCStarStarAlgHom_apply`,
  `PaperLib.MonoidAlgebra.groupAlgebraToReducedGroupCStarStarAlgHom_injective`,
  `PaperLib.MonoidAlgebra.denseRange_groupAlgebraToReducedGroupCStar`: $*$-preserving enhancement
  and norm-density of $\mathbb{C}[G] \hookrightarrow C^*_r(G)$.
* `PaperLib.ReducedGroupCStar.mapOfInjective_leftRegular`,
  `PaperLib.ReducedGroupCStar.mapOfInjective_groupAlgebraToReducedGroupCStar`,
  `PaperLib.ReducedGroupCStar.canonicalGroupTrace_mapOfInjective`,
  `PaperLib.ReducedGroupCStar.norm_mapOfInjective`,
  `PaperLib.ReducedGroupCStar.norm_coe_mapOfInjective`,
  `PaperLib.ReducedGroupCStar.isometry_mapOfInjective`,
  `PaperLib.ReducedGroupCStar.injective_mapOfInjective`,
  `PaperLib.ReducedGroupCStar.mapOfInjectiveLinearIsometry_def`,
  `PaperLib.ReducedGroupCStar.mapOfInjective_unique`,
  `PaperLib.ReducedGroupCStar.mapOfInjective_id`,
  `PaperLib.ReducedGroupCStar.mapOfInjective_comp`,
  `PaperLib.MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar_mapDomain_of_injective`,
  `PaperLib.MonoidAlgebra.norm_groupAlgebraToLeftRegular_mapDomain_of_injective`: isometric,
  trace-preserving subgroup $*$-embedding $C^*_r(H) \hookrightarrow C^*_r(G)$ and functoriality.
* `PaperLib.ReducedGroupCStar.mapSubgroup_def`,
  `PaperLib.ReducedGroupCStar.norm_mapSubgroup`,
  `PaperLib.ReducedGroupCStar.norm_coe_mapSubgroup`,
  `PaperLib.ReducedGroupCStar.canonicalGroupTrace_mapSubgroup`,
  `PaperLib.MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar_mapDomain_subtype`,
  `PaperLib.RestrictedProduct.leftInverse_evalMonoidHom_mulSingleMonoidHom`,
  `PaperLib.RestrictedProduct.mulSingleMonoidHom_bot_injective`,
  `PaperLib.MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar_restrictedProduct_mulSingle`,
  `PaperLib.MonoidAlgebra.exists_norm_groupAlgebraToReducedGroupCStar_mapDomain_ne`: subgroup,
  restricted direct product specializations, and sharpness witness for injectivity.

## References

* Paul Jolissaint, *Rapidly decreasing functions in reduced $C^*$-algebras of groups*,
  Transactions of the American Mathematical Society 317 (1990), no. 1, 167–196,
  `doi:10.2307/2001458`.
* Nathanial P. Brown and Narutaka Ozawa, *$C^*$-Algebras and Finite-Dimensional Approximations*,
  Graduate Studies in Mathematics, vol. 88, American Mathematical Society, Providence, RI, 2008,
  `doi:10.1090/gsm/088`.
* Isaac Goldbring, *Computable presentations of reduced group C*-algebras of groups with the
  rapid decay property*, arXiv:2610.05990 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace ENNReal GroupStarAlgebra RestrictedProduct

namespace PaperLib

/-! ### 1. Group $*$-Algebra Enhancement and Density of $\mathbb{C}[G] \hookrightarrow C^*_r(G)$ -/

section GroupAlgebraStarAlgHom

/-- The canonical algebra embedding $\mathbb{C}[G] \to C^*_r(G)$ intertwines the group
$*$-algebra involution on $\mathbb{C}[G]$ with the operator adjoint on $C^*_r(G)$. -/
@[simp, grind =]
theorem MonoidAlgebra.map_star_groupAlgebraToReducedGroupCStar {G : Type*} [Group G]
    (x : MonoidAlgebra ℂ G) :
    PaperLib.groupAlgebraToReducedGroupCStar G (star x) =
      star (PaperLib.groupAlgebraToReducedGroupCStar G x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [star_zero, map_zero]; exact (star_zero (PaperLib.ReducedGroupCStar G)).symm
  | add _ _ hx hy => rw [star_add, map_add, map_add, star_add, hx, hy]
  | single g c => simp [star_smul]

/-- Canonical unital $\mathbb{C}$-$*$-algebra embedding $\mathbb{C}[G] \to C^*_r(G)$ extending
the left regular representation (under `open scoped GroupStarAlgebra`). -/
noncomputable def MonoidAlgebra.groupAlgebraToReducedGroupCStarStarAlgHom (G : Type*) [Group G] :
    MonoidAlgebra ℂ G →⋆ₐ[ℂ] PaperLib.ReducedGroupCStar G :=
  { PaperLib.groupAlgebraToReducedGroupCStar G with
    map_star' := MonoidAlgebra.map_star_groupAlgebraToReducedGroupCStar }

/-- Underlying `AlgHom` of `MonoidAlgebra.groupAlgebraToReducedGroupCStarStarAlgHom G`. -/
theorem MonoidAlgebra.groupAlgebraToReducedGroupCStarStarAlgHom_def (G : Type*) [Group G] :
    (MonoidAlgebra.groupAlgebraToReducedGroupCStarStarAlgHom G).toAlgHom =
      PaperLib.groupAlgebraToReducedGroupCStar G := by
  rfl

@[simp, grind =]
theorem MonoidAlgebra.groupAlgebraToReducedGroupCStarStarAlgHom_apply {G : Type*} [Group G]
    (x : MonoidAlgebra ℂ G) :
    MonoidAlgebra.groupAlgebraToReducedGroupCStarStarAlgHom G x =
      PaperLib.groupAlgebraToReducedGroupCStar G x := by
  rfl

/-- The canonical $*$-algebra homomorphism $\mathbb{C}[G] \to C^*_r(G)$ is injective. -/
theorem MonoidAlgebra.groupAlgebraToReducedGroupCStarStarAlgHom_injective (G : Type*) [Group G] :
    Function.Injective (MonoidAlgebra.groupAlgebraToReducedGroupCStarStarAlgHom G) :=
  PaperLib.groupAlgebraToReducedGroupCStar_injective G

/-- The image of $\mathbb{C}[G]$ under `PaperLib.groupAlgebraToReducedGroupCStar G` is
operator-norm dense in $C^*_r(G)$. -/
theorem MonoidAlgebra.denseRange_groupAlgebraToReducedGroupCStar (G : Type*) [Group G] :
    DenseRange (PaperLib.groupAlgebraToReducedGroupCStar G) := by
  let S : StarSubalgebra ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
    ((PaperLib.reducedGroupCStarSubalgebra G).subtype.comp
      (MonoidAlgebra.groupAlgebraToReducedGroupCStarStarAlgHom G)).range
  have hadj : StarAlgebra.adjoin ℂ (Set.range (PaperLib.leftRegularCLM G)) ≤ S := by
    refine StarAlgebra.adjoin_le fun _ ⟨g, hg⟩ ↦ ?_
    subst hg
    refine ⟨MonoidAlgebra.single g 1, ?_⟩
    change ((PaperLib.groupAlgebraToReducedGroupCStar G (MonoidAlgebra.single g 1)) :
      lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) = PaperLib.leftRegularCLM G g
    simp
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx_cl : x.val ∈ closure (S : Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :=
    closure_mono hadj x.property
  obtain ⟨_, ⟨f, rfl⟩, hf_dist⟩ := Metric.mem_closure_iff.mp hx_cl ε hε
  exact ⟨PaperLib.groupAlgebraToReducedGroupCStar G f, ⟨f, rfl⟩, hf_dist⟩

end GroupAlgebraStarAlgHom

/-! ### 2. Diagonal Hilbert-Space Amplification and Right-Coset Unitary Equivalence -/

section DiagonalAmplification

private lemma memℓp_diagLpOp {C E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (f : lp (fun _ : C ↦ E) 2) :
    Memℓp (fun c ↦ T (f c)) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hf := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  rw [h2] at hf
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun c ↦ ?_) (hf.mul_left (‖T‖ ^ 2))
  calc ‖T (f c)‖ ^ (2 : ℝ) = ‖T (f c)‖ ^ (2 : ℕ) := Real.rpow_two _
    _ ≤ (‖T‖ * ‖f c‖) ^ (2 : ℕ) := by gcongr; exact T.le_opNorm (f c)
    _ = ‖T‖ ^ 2 * ‖f c‖ ^ (2 : ℝ) := by rw [mul_pow, Real.rpow_two]

private noncomputable def diagLpOp {C E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) : lp (fun _ : C ↦ E) 2 →L[ℂ] lp (fun _ : C ↦ E) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun c ↦ T (f c), memℓp_diagLpOp T f⟩
      map_add' := fun f g ↦ by ext c; exact map_add T (f c) (g c)
      map_smul' := fun r f ↦ by ext c; exact map_smul T r (f c) }
    ‖T‖ fun f ↦ by
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      let g : lp (fun _ : C ↦ E) 2 := ⟨fun c ↦ T (f c), memℓp_diagLpOp T f⟩
      change ‖g‖ ≤ ‖T‖ * ‖f‖
      have hg_sum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g
      have hf_sum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
      rw [h2] at hg_sum hf_sum
      have hgs : Summable fun c ↦ ‖g c‖ ^ (2 : ℝ) := by
        simpa [h2] using (lp.memℓp g).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      have hfs : Summable fun c ↦ ‖f c‖ ^ (2 : ℝ) := by
        simpa [h2] using (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      have hle : ∑' c, ‖g c‖ ^ (2 : ℝ) ≤ ∑' c, (‖T‖ ^ 2 * ‖f c‖ ^ (2 : ℝ)) :=
        hgs.tsum_le_tsum (fun c ↦ by
          calc ‖g c‖ ^ (2 : ℝ) = ‖T (f c)‖ ^ (2 : ℕ) := Real.rpow_two _
            _ ≤ (‖T‖ * ‖f c‖) ^ (2 : ℕ) := by gcongr; exact T.le_opNorm _
            _ = ‖T‖ ^ 2 * ‖f c‖ ^ (2 : ℝ) := by rw [mul_pow, Real.rpow_two])
          (hfs.mul_left _)
      rw [tsum_mul_left] at hle
      have hsq : ‖g‖ ^ 2 ≤ (‖T‖ * ‖f‖) ^ 2 := by
        calc ‖g‖ ^ (2 : ℕ) = ‖g‖ ^ (2 : ℝ) := (Real.rpow_two _).symm
          _ = ∑' c, ‖g c‖ ^ (2 : ℝ) := hg_sum
          _ ≤ ‖T‖ ^ 2 * ∑' c, ‖f c‖ ^ (2 : ℝ) := hle
          _ = ‖T‖ ^ 2 * ‖f‖ ^ (2 : ℝ) := by rw [hf_sum]
          _ = (‖T‖ * ‖f‖) ^ 2 := by rw [Real.rpow_two, mul_pow]
      nlinarith [norm_nonneg g, mul_nonneg (norm_nonneg T) (norm_nonneg f)]

private lemma diagLpOp_apply {C E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (f : lp (fun _ : C ↦ E) 2) (c : C) :
    diagLpOp T f c = T (f c) := rfl

private lemma norm_diagLpOp_le {C E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) : ‖diagLpOp (C := C) T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

private lemma diagLpOp_star {C E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) :
    star (diagLpOp (C := C) T) = diagLpOp (star T) := by
  ext1 f; apply ext_inner_left ℂ; intro g
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; funext c
  change ⟪T (g c), f c⟫_ℂ = ⟪g c, (star T) (f c)⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma memℓp_coordSingle {C E : Type*} [DecidableEq C] [NormedAddCommGroup E]
    (c : C) (x : E) : Memℓp (Pi.single c x : C → E) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  refine summable_of_ne_finset_zero (s := {c}) fun c' hc' ↦ ?_
  have hne : c' ≠ c := by simpa using hc'
  simp [Pi.single_eq_of_ne hne]

private noncomputable def coordIncl {C E : Type*} [DecidableEq C] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (c : C) : E →ₗᵢ[ℂ] lp (fun _ : C ↦ E) 2 where
  toFun x := ⟨Pi.single c x, memℓp_coordSingle c x⟩
  map_add' x y := lp.ext (funext fun c' ↦ by
    change (Pi.single c (x + y) : C → E) c' =
      (Pi.single c x : C → E) c' + (Pi.single c y : C → E) c'
    rw [Pi.single_add]; rfl)
  map_smul' r x := lp.ext (funext fun c' ↦ by
    change (Pi.single c (r • x) : C → E) c' = r • (Pi.single c x : C → E) c'
    rw [Pi.single_smul]; rfl)
  norm_map' x := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    let g : lp (fun _ : C ↦ E) 2 := ⟨Pi.single c x, memℓp_coordSingle c x⟩
    change ‖g‖ = ‖x‖
    have hg := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g
    rw [h2] at hg
    have htsum : ∑' c' : C, ‖g c'‖ ^ (2 : ℝ) = ‖x‖ ^ (2 : ℝ) := by
      rw [tsum_eq_single c]
      · change ‖(Pi.single c x : C → E) c‖ ^ (2 : ℝ) = _; simp
      · intro c' hne; change ‖(Pi.single c x : C → E) c'‖ ^ (2 : ℝ) = 0
        simp [Pi.single_eq_of_ne hne]
    have hsq : ‖g‖ ^ (2 : ℕ) = ‖x‖ ^ (2 : ℕ) := by
      rw [← Real.rpow_two, hg, htsum, Real.rpow_two]
    exact (sq_eq_sq₀ (norm_nonneg g) (norm_nonneg x)).mp hsq

private lemma coordIncl_apply {C E : Type*} [DecidableEq C] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (c : C) (x : E) (c' : C) :
    coordIncl c x c' = (Pi.single c x : C → E) c' := rfl

private lemma diagLpOp_coordIncl {C E : Type*} [DecidableEq C] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (c : C) (T : E →L[ℂ] E) (x : E) :
    diagLpOp (C := C) T (coordIncl c x) = coordIncl c (T x) := by
  refine lp.ext (funext fun c' ↦ ?_)
  rw [diagLpOp_apply, coordIncl_apply, coordIncl_apply]
  by_cases h : c' = c
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

private lemma norm_diagLpOp {C E : Type*} [Nonempty C] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →L[ℂ] E) :
    ‖diagLpOp (C := C) T‖ = ‖T‖ := by
  classical
  obtain ⟨c₀⟩ := ‹Nonempty C›
  refine le_antisymm (norm_diagLpOp_le T)
    (ContinuousLinearMap.opNorm_le_bound T (norm_nonneg (diagLpOp (C := C) T)) fun x ↦ ?_)
  calc ‖T x‖ = ‖coordIncl (C := C) c₀ (T x)‖ := ((coordIncl c₀).norm_map _).symm
    _ = ‖diagLpOp (C := C) T (coordIncl c₀ x)‖ := by rw [diagLpOp_coordIncl]
    _ ≤ ‖diagLpOp (C := C) T‖ * ‖coordIncl (C := C) c₀ x‖ := (diagLpOp T).le_opNorm _
    _ = ‖diagLpOp (C := C) T‖ * ‖x‖ := by rw [(coordIncl c₀).norm_map]

private noncomputable def ampStarAlgHom {C E K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K) : (E →L[ℂ] E) →⋆ₐ[ℂ] (K →L[ℂ] K) where
  toFun T :=
    (U.toLinearIsometry.toContinuousLinearMap.comp (diagLpOp (C := C) T)).comp
      U.symm.toLinearIsometry.toContinuousLinearMap
  map_one' := by
    ext1 ξ
    change U (diagLpOp (1 : E →L[ℂ] E) (U.symm ξ)) = ξ
    have h1 : diagLpOp (C := C) (1 : E →L[ℂ] E) (U.symm ξ) = U.symm ξ := by ext c; rfl
    rw [h1, U.apply_symm_apply]
  map_mul' T₁ T₂ := by
    ext1 ξ
    change U (diagLpOp (T₁ * T₂) (U.symm ξ)) =
      U (diagLpOp T₁ (U.symm (U (diagLpOp T₂ (U.symm ξ)))))
    rw [U.symm_apply_apply]; congr 1
  map_zero' := by
    ext1 ξ
    change U (diagLpOp (0 : E →L[ℂ] E) (U.symm ξ)) = 0
    have h0 : diagLpOp (C := C) (0 : E →L[ℂ] E) (U.symm ξ) = 0 := by ext c; rfl
    rw [h0, map_zero]
  map_add' T₁ T₂ := by
    ext1 ξ
    change U (diagLpOp (T₁ + T₂) (U.symm ξ)) =
      U (diagLpOp T₁ (U.symm ξ)) + U (diagLpOp T₂ (U.symm ξ))
    rw [← map_add]; congr 1
  commutes' r := by
    ext1 ξ
    change U (diagLpOp (algebraMap ℂ (E →L[ℂ] E) r) (U.symm ξ)) =
      algebraMap ℂ (K →L[ℂ] K) r ξ
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self]
    have hr : diagLpOp (C := C) (r • (1 : E →L[ℂ] E)) (U.symm ξ) = r • U.symm ξ := by
      ext c; rfl
    rw [hr, map_smul, U.apply_symm_apply]
  map_star' T := by
    let S := (U.toLinearIsometry.toContinuousLinearMap.comp (diagLpOp T)).comp
      U.symm.toLinearIsometry.toContinuousLinearMap
    ext1 ξ; apply ext_inner_left ℂ; intro η
    change ⟪η, U (diagLpOp (star T) (U.symm ξ))⟫_ℂ = ⟪η, (star S) ξ⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint S, ContinuousLinearMap.adjoint_inner_right]
    change ⟪η, U (diagLpOp (star T) (U.symm ξ))⟫_ℂ = ⟪U (diagLpOp T (U.symm η)), ξ⟫_ℂ
    rw [← U.symm.inner_map_map η, ← U.symm.inner_map_map _ ξ,
      U.symm_apply_apply, U.symm_apply_apply, ← diagLpOp_star,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma ampStarAlgHom_apply {C E K : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K) (T : E →L[ℂ] E) (ξ : K) :
    ampStarAlgHom U T ξ = U (diagLpOp T (U.symm ξ)) := rfl

private lemma norm_ampStarAlgHom {C E K : Type*} [Nonempty C]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K) (T : E →L[ℂ] E) :
    ‖ampStarAlgHom U T‖ = ‖T‖ := by
  rw [← norm_diagLpOp (C := C) T]
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun η ↦ ?_)
  · calc ‖ampStarAlgHom U T ξ‖ = ‖U (diagLpOp T (U.symm ξ))‖ := rfl
      _ = ‖diagLpOp T (U.symm ξ)‖ := U.norm_map _
      _ ≤ ‖diagLpOp T‖ * ‖U.symm ξ‖ := (diagLpOp T).le_opNorm _
      _ = ‖diagLpOp T‖ * ‖ξ‖ := by rw [U.symm.norm_map]
  · calc ‖diagLpOp T η‖ = ‖U (diagLpOp T (U.symm (U η)))‖ := by
          rw [U.symm_apply_apply, U.norm_map]
      _ = ‖ampStarAlgHom U T (U η)‖ := rfl
      _ ≤ ‖ampStarAlgHom U T‖ * ‖U η‖ := (ampStarAlgHom U T).le_opNorm _
      _ = ‖ampStarAlgHom U T‖ * ‖η‖ := by rw [U.norm_map]

private lemma isometry_ampStarAlgHom {C E K : Type*} [Nonempty C]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : lp (fun _ : C ↦ E) 2 ≃ₗᵢ[ℂ] K) :
    Isometry (ampStarAlgHom U) :=
  AddMonoidHomClass.isometry_of_norm (ampStarAlgHom U) (norm_ampStarAlgHom U)

end DiagonalAmplification

section CosetUnitary

private def cosetSetoid {H G : Type*} [Group H] [Group G] (ι : H →* G) : Setoid G where
  r g₁ g₂ := ∃ h : H, ι h * g₂ = g₁
  iseqv :=
    ⟨fun _ ↦ ⟨1, by rw [map_one, one_mul]⟩,
     fun ⟨h, hh⟩ ↦ ⟨h⁻¹, by
       rw [← hh, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩,
     fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₁ * h₂, by rw [map_mul, mul_assoc, hh₂, hh₁]⟩⟩

private instance instNonemptyCosetQuotient {H G : Type*} [Group H] [Group G] (ι : H →* G) :
    Nonempty (Quotient (cosetSetoid ι)) :=
  ⟨Quotient.mk (cosetSetoid ι) 1⟩

private noncomputable def cosetEquiv {H G : Type*} [Group H] [Group G]
    (ι : H →* G) (hι : Function.Injective ι) :
    Quotient (cosetSetoid ι) × H ≃ G :=
  let r := cosetSetoid ι
  { toFun := fun p ↦ ι p.2 * Quotient.out p.1
    invFun := fun g ↦
      let c := Quotient.mk r g
      have hrel : r.r g (Quotient.out c) := Quotient.exact (Quotient.out_eq c).symm
      (c, hrel.choose)
    left_inv := fun ⟨c, h⟩ ↦ by
      dsimp only
      have hmk : Quotient.mk r (ι h * Quotient.out c) = c := by
        calc Quotient.mk r (ι h * Quotient.out c)
            = Quotient.mk r (Quotient.out c) := Quotient.sound ⟨h, rfl⟩
          _ = c := Quotient.out_eq c
      refine Prod.ext hmk ?_
      have hrel : r.r (ι h * Quotient.out c)
          (Quotient.out (Quotient.mk r (ι h * Quotient.out c))) :=
        Quotient.exact (Quotient.out_eq _).symm
      let h' := hrel.choose
      have heq : ι h' * Quotient.out (Quotient.mk r (ι h * Quotient.out c)) =
          ι h * Quotient.out c := hrel.choose_spec
      rw [hmk] at heq
      exact hι (mul_right_cancel heq)
    right_inv := fun g ↦ by
      dsimp only
      have hrel : r.r g (Quotient.out (Quotient.mk r g)) :=
        Quotient.exact (Quotient.out_eq (Quotient.mk r g)).symm
      exact hrel.choose_spec }

private lemma cosetEquiv_mul {H G : Type*} [Group H] [Group G]
    (ι : H →* G) (hι : Function.Injective ι)
    (h₁ h₂ : H) (c : Quotient (cosetSetoid ι)) :
    cosetEquiv ι hι (c, h₁ * h₂) = ι h₁ * cosetEquiv ι hι (c, h₂) := by
  simp only [cosetEquiv, Equiv.coe_fn_mk, map_mul, mul_assoc]

private lemma memℓp_cosetUnitary_to {C H G : Type*} (e : C × H ≃ G)
    (f : lp (fun _ : C ↦ lp (fun _ : H ↦ ℂ) 2) 2) :
    Memℓp (fun g : G ↦ f (e.symm g).1 (e.symm g).2) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hprod : Summable (fun p : C × H ↦ ‖f p.1 p.2‖ ^ (2 : ℝ)) := by
    rw [summable_prod_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine ⟨fun c ↦ ?_, ?_⟩
    · simpa [h2] using (lp.memℓp (f c)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    · have hf := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      rw [h2] at hf
      convert hf using 1; funext c
      have hc := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (f c)
      rw [h2] at hc; exact hc.symm
  refine (e.summable_iff (f := fun g : G ↦ ‖f (e.symm g).1 (e.symm g).2‖ ^ (2 : ℝ))).mp ?_
  refine hprod.congr fun p ↦ ?_
  change ‖f p.1 p.2‖ ^ (2 : ℝ) = ‖f (e.symm (e p)).1 (e.symm (e p)).2‖ ^ (2 : ℝ)
  rw [e.symm_apply_apply]

private lemma memℓp_cosetUnitary_inv_row {C H G : Type*} (e : C × H ≃ G)
    (ξ : lp (fun _ : G ↦ ℂ) 2) (c : C) :
    Memℓp (fun h : H ↦ ξ (e (c, h))) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hξ : Summable (fun p : C × H ↦ ‖ξ (e p)‖ ^ (2 : ℝ)) := by
    have h0 := (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    rw [h2] at h0
    exact (e.summable_iff (f := fun g : G ↦ ‖ξ g‖ ^ (2 : ℝ))).mpr h0
  exact ((summable_prod_of_nonneg (fun _ : C × H ↦ Real.rpow_nonneg (norm_nonneg _) _)).mp hξ).1 c

private lemma memℓp_cosetUnitary_inv {C H G : Type*} (e : C × H ≃ G)
    (ξ : lp (fun _ : G ↦ ℂ) 2) :
    Memℓp (fun c : C ↦ (⟨fun h ↦ ξ (e (c, h)), memℓp_cosetUnitary_inv_row e ξ c⟩ :
      lp (fun _ : H ↦ ℂ) 2)) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hξ : Summable (fun p : C × H ↦ ‖ξ (e p)‖ ^ (2 : ℝ)) := by
    have h0 := (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    rw [h2] at h0
    exact (e.summable_iff (f := fun g : G ↦ ‖ξ g‖ ^ (2 : ℝ))).mpr h0
  have h2nd :=
    ((summable_prod_of_nonneg (fun _ : C × H ↦ Real.rpow_nonneg (norm_nonneg _) _)).mp hξ).2
  convert h2nd using 1; funext c
  have hc := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (⟨fun h ↦ ξ (e (c, h)), memℓp_cosetUnitary_inv_row e ξ c⟩ : lp (fun _ : H ↦ ℂ) 2)
  rw [h2] at hc; exact hc

private noncomputable def cosetUnitary {C H G : Type*} (e : C × H ≃ G) :
    lp (fun _ : C ↦ lp (fun _ : H ↦ ℂ) 2) 2 ≃ₗᵢ[ℂ] lp (fun _ : G ↦ ℂ) 2 where
  toFun f := ⟨fun g ↦ f (e.symm g).1 (e.symm g).2, memℓp_cosetUnitary_to e f⟩
  invFun ξ :=
    ⟨fun c ↦ ⟨fun h ↦ ξ (e (c, h)), memℓp_cosetUnitary_inv_row e ξ c⟩,
      memℓp_cosetUnitary_inv e ξ⟩
  left_inv f := lp.ext (funext fun c ↦ lp.ext (funext fun h ↦ by
    change f (e.symm (e (c, h))).1 (e.symm (e (c, h))).2 = f c h
    rw [e.symm_apply_apply]))
  right_inv ξ := lp.ext (funext fun g ↦ by
    change ξ (e ((e.symm g).1, (e.symm g).2)) = ξ g
    rw [Prod.mk.eta, e.apply_symm_apply])
  map_add' _ _ := lp.ext (funext fun _ ↦ rfl)
  map_smul' _ _ := lp.ext (funext fun _ ↦ rfl)
  norm_map' f := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    let g : lp (fun _ : G ↦ ℂ) 2 :=
      ⟨fun g ↦ f (e.symm g).1 (e.symm g).2, memℓp_cosetUnitary_to e f⟩
    change ‖g‖ = ‖f‖
    have hg_sum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g
    have hf_sum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
    rw [h2] at hg_sum hf_sum
    have hrow : ∀ c : C, Summable (fun h : H ↦ ‖f c h‖ ^ (2 : ℝ)) := fun c ↦ by
      simpa [h2] using (lp.memℓp (f c)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have htsum_eq : ∑' x : G, ‖g x‖ ^ (2 : ℝ) = ∑' c : C, ‖f c‖ ^ (2 : ℝ) := by
      rw [← e.tsum_eq]
      have hfun : (fun p : C × H ↦ ‖g (e p)‖ ^ (2 : ℝ)) =
          fun p : C × H ↦ ‖f p.1 p.2‖ ^ (2 : ℝ) := by
        funext p; change ‖f (e.symm (e p)).1 (e.symm (e p)).2‖ ^ (2 : ℝ) = _
        rw [e.symm_apply_apply]
      rw [hfun]
      have hsp : Summable (fun p : C × H ↦ ‖f p.1 p.2‖ ^ (2 : ℝ)) := by
        rw [summable_prod_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        refine ⟨hrow, ?_⟩
        have hf' := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        rw [h2] at hf'
        convert hf' using 1; funext c
        have hc := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (f c)
        rw [h2] at hc; exact hc.symm
      rw [hsp.tsum_prod' hrow]
      congr 1; funext c
      have hc := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (f c)
      rw [h2] at hc; exact hc.symm
    have hsq : ‖g‖ ^ (2 : ℕ) = ‖f‖ ^ (2 : ℕ) := by
      rw [← Real.rpow_two, hg_sum, htsum_eq, ← hf_sum, Real.rpow_two]
    exact (sq_eq_sq₀ (norm_nonneg g) (norm_nonneg f)).mp hsq

private lemma ampStarAlgHom_leftRegularCLM {H G : Type*} [Group H] [Group G]
    (ι : H →* G) (hι : Function.Injective ι) (h : H) :
    ampStarAlgHom (cosetUnitary (cosetEquiv ι hι)) (PaperLib.leftRegularCLM H h) =
      PaperLib.leftRegularCLM G (ι h) := by
  let e := cosetEquiv ι hι
  ext1 ξ
  refine lp.ext (funext fun g ↦ ?_)
  change (diagLpOp (PaperLib.leftRegularCLM H h) ((cosetUnitary e).symm ξ))
      (e.symm g).1 (e.symm g).2 = PaperLib.leftRegularCLM G (ι h) ξ g
  rw [diagLpOp_apply, PaperLib.leftRegularCLM_apply, PaperLib.leftRegularCLM_apply]
  let p := e.symm g
  have hgp : e p = g := e.apply_symm_apply g
  change ξ (e (p.1, h⁻¹ * p.2)) = ξ ((ι h)⁻¹ * g)
  rw [← hgp, show p = (p.1, p.2) from rfl, cosetEquiv_mul ι hι h⁻¹ p.2 p.1, map_inv]

private lemma cosetUnitary_symm_ell2Basis {C H G : Type*} [DecidableEq C]
    (e : C × H ≃ G) (g₀ : G) :
    (cosetUnitary e).symm (PaperLib.ell2Basis G g₀) =
      coordIncl (e.symm g₀).1 (PaperLib.ell2Basis H (e.symm g₀).2) := by
  refine lp.ext (funext fun c ↦ lp.ext (funext fun h ↦ ?_))
  change PaperLib.ell2Basis G g₀ (e (c, h)) =
    coordIncl (e.symm g₀).1 (PaperLib.ell2Basis H (e.symm g₀).2) c h
  rw [coordIncl_apply]
  by_cases hc : c = (e.symm g₀).1
  · subst hc
    rw [Pi.single_eq_same]
    by_cases hh : h = (e.symm g₀).2
    · subst hh
      have heg : e ((e.symm g₀).1, (e.symm g₀).2) = g₀ := by
        rw [Prod.mk.eta, e.apply_symm_apply]
      rw [heg, PaperLib.ell2Basis_apply_self, PaperLib.ell2Basis_apply_self]
    · have hne : e ((e.symm g₀).1, h) ≠ g₀ := fun heq ↦ hh <| by
        have hsym := congrArg e.symm heq
        rw [e.symm_apply_apply] at hsym
        exact congrArg Prod.snd hsym
      rw [PaperLib.ell2Basis_apply_of_ne hne, PaperLib.ell2Basis_apply_of_ne hh]
  · rw [Pi.single_eq_of_ne hc, FunLike.coe_zero, Pi.zero_apply]
    have hne : e (c, h) ≠ g₀ := fun heq ↦ hc <| by
      have hsym := congrArg e.symm heq
      rw [e.symm_apply_apply] at hsym
      exact congrArg Prod.fst hsym
    exact PaperLib.ell2Basis_apply_of_ne hne

private lemma ampStarAlgHom_mem_reducedGroupCStarSubalgebra {H G : Type*} [Group H] [Group G]
    (ι : H →* G) (hι : Function.Injective ι) (x : PaperLib.ReducedGroupCStar H) :
    ampStarAlgHom (cosetUnitary (cosetEquiv ι hι)) x.val ∈
      PaperLib.reducedGroupCStarSubalgebra G := by
  let Φ := ampStarAlgHom (cosetUnitary (cosetEquiv ι hι))
  have hcont : Continuous Φ := (isometry_ampStarAlgHom _).continuous
  have hcl : IsClosed (((PaperLib.reducedGroupCStarSubalgebra G).comap Φ :
      StarSubalgebra ℂ (lp (fun _ : H ↦ ℂ) 2 →L[ℂ] lp (fun _ : H ↦ ℂ) 2)) :
      Set (lp (fun _ : H ↦ ℂ) 2 →L[ℂ] lp (fun _ : H ↦ ℂ) 2)) :=
    (PaperLib.instIsClosedReducedGroupCStarSubalgebra G).preimage hcont
  have hadj : StarAlgebra.adjoin ℂ (Set.range (PaperLib.leftRegularCLM H)) ≤
      (PaperLib.reducedGroupCStarSubalgebra G).comap Φ := by
    refine StarAlgebra.adjoin_le fun _ ⟨h, hh⟩ ↦ ?_
    subst hh
    change Φ (PaperLib.leftRegularCLM H h) ∈ PaperLib.reducedGroupCStarSubalgebra G
    rw [ampStarAlgHom_leftRegularCLM ι hι h]
    exact PaperLib.leftRegularCLM_mem_reducedGroupCStarSubalgebra (ι h)
  exact closure_minimal hadj hcl x.property

end CosetUnitary

/-! ### 3. Isometric Subgroup Embedding `ReducedGroupCStar.mapOfInjective` -/

namespace ReducedGroupCStar

section SubgroupEmbedding

variable {H G : Type*} [Group H] [Group G] (ι : H →* G) (hι : Function.Injective ι)

/-- Canonical isometric unital $\mathbb{C}$-$*$-algebra embedding
$C^*_r(H) \to C^*_r(G)$ induced by an injective group homomorphism $\iota : H \hookrightarrow G$
via right-coset diagonal amplification on $\ell^2(G)$. -/
noncomputable def mapOfInjective :
    PaperLib.ReducedGroupCStar H →⋆ₐ[ℂ] PaperLib.ReducedGroupCStar G where
  toFun x :=
    ⟨ampStarAlgHom (cosetUnitary (cosetEquiv ι hι)) x.val,
      ampStarAlgHom_mem_reducedGroupCStarSubalgebra ι hι x⟩
  map_one' := Subtype.ext (map_one (ampStarAlgHom (cosetUnitary (cosetEquiv ι hι))))
  map_mul' x y := Subtype.ext (map_mul (ampStarAlgHom (cosetUnitary (cosetEquiv ι hι))) x.val y.val)
  map_zero' := Subtype.ext (map_zero (ampStarAlgHom (cosetUnitary (cosetEquiv ι hι))))
  map_add' x y := Subtype.ext (map_add (ampStarAlgHom (cosetUnitary (cosetEquiv ι hι))) x.val y.val)
  commutes' c := Subtype.ext ((ampStarAlgHom (cosetUnitary (cosetEquiv ι hι))).commutes c)
  map_star' x := Subtype.ext (map_star (ampStarAlgHom (cosetUnitary (cosetEquiv ι hι))) x.val)

/-- `ReducedGroupCStar.mapOfInjective ι hι` sends each left-regular unitary generator $\lambda_H(h)$
to $\lambda_G(\iota(h))$. -/
@[simp, grind =]
theorem mapOfInjective_leftRegular (h : H) :
    mapOfInjective ι hι (PaperLib.leftRegular H h) = PaperLib.leftRegular G (ι h) :=
  Subtype.ext (ampStarAlgHom_leftRegularCLM ι hι h)

/-- `ReducedGroupCStar.mapOfInjective ι hι` intertwines `PaperLib.groupAlgebraToReducedGroupCStar`
with `MonoidAlgebra.mapDomain ι`. -/
@[simp, grind =]
theorem mapOfInjective_groupAlgebraToReducedGroupCStar (f : MonoidAlgebra ℂ H) :
    mapOfInjective ι hι (PaperLib.groupAlgebraToReducedGroupCStar H f) =
      PaperLib.groupAlgebraToReducedGroupCStar G (MonoidAlgebra.mapDomain ι f) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, MonoidAlgebra.mapDomain_add, map_add]
  | single h c => simp

/-- `ReducedGroupCStar.mapOfInjective ι hι` preserves the canonical faithful tracial state
`PaperLib.canonicalGroupTrace`. -/
@[simp, grind =]
theorem canonicalGroupTrace_mapOfInjective (x : PaperLib.ReducedGroupCStar H) :
    PaperLib.canonicalGroupTrace G (mapOfInjective ι hι x) = PaperLib.canonicalGroupTrace H x := by
  classical
  let e := cosetEquiv ι hι
  let U := cosetUnitary e
  change ⟪PaperLib.ell2Basis G 1, ampStarAlgHom U x.val (PaperLib.ell2Basis G 1)⟫_ℂ =
    ⟪PaperLib.ell2Basis H 1, x.val (PaperLib.ell2Basis H 1)⟫_ℂ
  rw [ampStarAlgHom_apply, ← U.symm.inner_map_map (PaperLib.ell2Basis G 1), U.symm_apply_apply,
    cosetUnitary_symm_ell2Basis e 1, diagLpOp_coordIncl, LinearIsometry.inner_map_map]
  set h₀ := (e.symm 1).2
  have hr : PaperLib.rightRegularCLM H h₀⁻¹ (PaperLib.ell2Basis H 1) = PaperLib.ell2Basis H h₀ := by
    simp
  have hcomm : x.val (PaperLib.rightRegularCLM H h₀⁻¹ (PaperLib.ell2Basis H 1)) =
      PaperLib.rightRegularCLM H h₀⁻¹ (x.val (PaperLib.ell2Basis H 1)) := by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun
      (PaperLib.commute_reducedGroupCStar_rightRegularCLM x h₀⁻¹).eq (PaperLib.ell2Basis H 1)
  rw [← hr, hcomm, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, PaperLib.star_rightRegularCLM, inv_inv,
    ← mul_apply_eq_comp, ← PaperLib.rightRegularCLM_mul, mul_inv_cancel,
    PaperLib.rightRegularCLM_one, one_apply_eq_self]

/-- `ReducedGroupCStar.mapOfInjective ι hι` preserves the operator norm on $C^*_r(H)$. -/
@[grind =]
theorem norm_mapOfInjective (x : PaperLib.ReducedGroupCStar H) :
    ‖mapOfInjective ι hι x‖ = ‖x‖ :=
  norm_ampStarAlgHom (cosetUnitary (cosetEquiv ι hι)) x.val

@[simp, grind =]
theorem norm_coe_mapOfInjective (x : PaperLib.ReducedGroupCStar H) :
    ‖(mapOfInjective ι hι x : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)‖ =
      ‖(x : lp (fun _ : H ↦ ℂ) 2 →L[ℂ] lp (fun _ : H ↦ ℂ) 2)‖ :=
  norm_mapOfInjective ι hι x

/-- `ReducedGroupCStar.mapOfInjective ι hι` is an isometry from $C^*_r(H)$ into $C^*_r(G)$. -/
theorem isometry_mapOfInjective : Isometry (mapOfInjective ι hι) :=
  AddMonoidHomClass.isometry_of_norm (mapOfInjective ι hι) (norm_mapOfInjective ι hι)

/-- `ReducedGroupCStar.mapOfInjective ι hι` is injective. -/
theorem injective_mapOfInjective : Function.Injective (mapOfInjective ι hι) :=
  (isometry_mapOfInjective ι hι).injective

/-- `ReducedGroupCStar.mapOfInjective ι hι` bundled as a $\mathbb{C}$-linear isometry
$C^*_r(H) \to_{\ell i} C^*_r(G)$. -/
noncomputable def mapOfInjectiveLinearIsometry :
    PaperLib.ReducedGroupCStar H →ₗᵢ[ℂ] PaperLib.ReducedGroupCStar G where
  toLinearMap := (mapOfInjective ι hι).toAlgHom.toLinearMap
  norm_map' := norm_mapOfInjective ι hι

/-- Definitional underlying map of `ReducedGroupCStar.mapOfInjectiveLinearIsometry`. -/
theorem mapOfInjectiveLinearIsometry_def (x : PaperLib.ReducedGroupCStar H) :
    mapOfInjectiveLinearIsometry ι hι x = mapOfInjective ι hι x := by
  rfl

/-- Uniqueness of `ReducedGroupCStar.mapOfInjective`: any continuous unital $\mathbb{C}$-$*$-algebra
homomorphism $\Phi : C^*_r(H) \to C^*_r(G)$ sending $\lambda_H(h) \mapsto \lambda_G(\iota(h))$
for all $h \in H$ coincides with `mapOfInjective ι hι` (showing independence of coset
representatives). -/
theorem mapOfInjective_unique
    {Φ : PaperLib.ReducedGroupCStar H →⋆ₐ[ℂ] PaperLib.ReducedGroupCStar G}
    (hΦ_cont : Continuous Φ)
    (hΦ_gen : ∀ h : H, Φ (PaperLib.leftRegular H h) = PaperLib.leftRegular G (ι h)) :
    Φ = mapOfInjective ι hι := by
  have h_alg : Φ ∘ PaperLib.groupAlgebraToReducedGroupCStar H =
      mapOfInjective ι hι ∘ PaperLib.groupAlgebraToReducedGroupCStar H := by
    ext f : 1
    dsimp only [Function.comp_apply]
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
    | single h c => simp [hΦ_gen h]
  have h_eq := (MonoidAlgebra.denseRange_groupAlgebraToReducedGroupCStar H).equalizer
    hΦ_cont (isometry_mapOfInjective ι hι).continuous h_alg
  exact StarAlgHom.ext (congrFun h_eq)

end SubgroupEmbedding

section FunctorialityAndSubgroups

/-- Identity functoriality of `ReducedGroupCStar.mapOfInjective`. -/
@[simp, grind =]
theorem mapOfInjective_id (G : Type*) [Group G] :
    mapOfInjective (MonoidHom.id G) Function.injective_id =
      StarAlgHom.id ℂ (PaperLib.ReducedGroupCStar G) :=
  (mapOfInjective_unique (MonoidHom.id G) Function.injective_id
    continuous_id (fun _ ↦ rfl)).symm

/-- Composition functoriality of `ReducedGroupCStar.mapOfInjective` along composable injective
group homomorphisms. -/
theorem mapOfInjective_comp {K H G : Type*} [Group K] [Group H] [Group G]
    (ι₁ : K →* H) (hι₁ : Function.Injective ι₁)
    (ι₂ : H →* G) (hι₂ : Function.Injective ι₂) :
    mapOfInjective (ι₂.comp ι₁) (hι₂.comp hι₁) =
      (mapOfInjective ι₂ hι₂).comp (mapOfInjective ι₁ hι₁) :=
  (mapOfInjective_unique (ι₂.comp ι₁) (hι₂.comp hι₁)
    ((isometry_mapOfInjective ι₂ hι₂).continuous.comp
      (isometry_mapOfInjective ι₁ hι₁).continuous)
    (fun k ↦ by simp)).symm

/-- Canonical isometric $*$-embedding $C^*_r(S) \hookrightarrow C^*_r(G)$ for a subgroup
$S \le G$. -/
noncomputable def mapSubgroup {G : Type*} [Group G] (S : Subgroup G) :
    PaperLib.ReducedGroupCStar S →⋆ₐ[ℂ] PaperLib.ReducedGroupCStar G :=
  mapOfInjective S.subtype S.subtype_injective

/-- Definitional formula for `ReducedGroupCStar.mapSubgroup`. -/
theorem mapSubgroup_def {G : Type*} [Group G] (S : Subgroup G) :
    mapSubgroup S = mapOfInjective S.subtype S.subtype_injective := by
  rfl

/-- `ReducedGroupCStar.mapSubgroup S` preserves the operator norm on $C^*_r(S)$. -/
@[grind =]
theorem norm_mapSubgroup {G : Type*} [Group G] (S : Subgroup G) (x : PaperLib.ReducedGroupCStar S) :
    ‖mapSubgroup S x‖ = ‖x‖ :=
  norm_mapOfInjective S.subtype S.subtype_injective x

@[simp, grind =]
theorem norm_coe_mapSubgroup {G : Type*} [Group G] (S : Subgroup G)
    (x : PaperLib.ReducedGroupCStar S) :
    ‖(mapSubgroup S x : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)‖ =
      ‖(x : lp (fun _ : S ↦ ℂ) 2 →L[ℂ] lp (fun _ : S ↦ ℂ) 2)‖ :=
  norm_mapSubgroup S x

@[simp, grind =]
theorem canonicalGroupTrace_mapSubgroup {G : Type*} [Group G] (S : Subgroup G)
    (x : PaperLib.ReducedGroupCStar S) :
    PaperLib.canonicalGroupTrace G (mapSubgroup S x) = PaperLib.canonicalGroupTrace S x :=
  canonicalGroupTrace_mapOfInjective S.subtype S.subtype_injective x

end FunctorialityAndSubgroups

end ReducedGroupCStar

/-! ### 4. Group-Algebra Operator-Norm Preservation, Restricted Direct Products, and Sharpness -/

section NormPreservationAndRestrictedProduct

/-- Pushing forward a finitely supported element $f \in \mathbb{C}[H]$ along an injective group
homomorphism $\iota : H \hookrightarrow G$ preserves the reduced $C^*$-algebra norm on the nose. -/
@[grind =]
theorem MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar_mapDomain_of_injective
    {H G : Type*} [Group H] [Group G] (ι : H →* G) (hι : Function.Injective ι)
    (f : MonoidAlgebra ℂ H) :
    ‖PaperLib.groupAlgebraToReducedGroupCStar G (MonoidAlgebra.mapDomain ι f)‖ =
      ‖PaperLib.groupAlgebraToReducedGroupCStar H f‖ := by
  rw [← ReducedGroupCStar.mapOfInjective_groupAlgebraToReducedGroupCStar ι hι f,
    ReducedGroupCStar.norm_mapOfInjective]

/-- Left-regular `simp`-normal-form companion to
`MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar_mapDomain_of_injective`. -/
@[simp, grind =]
theorem MonoidAlgebra.norm_groupAlgebraToLeftRegular_mapDomain_of_injective
    {H G : Type*} [Group H] [Group G] (ι : H →* G) (hι : Function.Injective ι)
    (f : MonoidAlgebra ℂ H) :
    ‖PaperLib.groupAlgebraToLeftRegular G (MonoidAlgebra.mapDomain ι f)‖ =
      ‖PaperLib.groupAlgebraToLeftRegular H f‖ := by
  simpa only [← PaperLib.coe_groupAlgebraToReducedGroupCStar, ← AddSubgroupClass.coe_norm] using
    MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar_mapDomain_of_injective ι hι f

/-- Subgroup specialization: pushing forward $f \in \mathbb{C}[S]$ along `S.subtype : S →* G`
preserves the reduced $C^*$-algebra norm. -/
@[grind =]
theorem MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar_mapDomain_subtype
    {G : Type*} [Group G] (S : Subgroup G) (f : MonoidAlgebra ℂ S) :
    ‖PaperLib.groupAlgebraToReducedGroupCStar G (MonoidAlgebra.mapDomain S.subtype f)‖ =
      ‖PaperLib.groupAlgebraToReducedGroupCStar S f‖ :=
  MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar_mapDomain_of_injective
    S.subtype S.subtype_injective f

/-- For any indexed family of groups `H : I → Type*` and coordinate `i : I`, the coordinate
evaluation `RestrictedProduct.evalMonoidHom H i` is a left inverse to the single-coordinate
inclusion `RestrictedProduct.mulSingleMonoidHom (fun j ↦ (⊥ : Subgroup (H j))) i`. -/
theorem RestrictedProduct.leftInverse_evalMonoidHom_mulSingleMonoidHom
    {I : Type*} [DecidableEq I] (H : I → Type*) [∀ i, Group (H i)] (i : I) :
    Function.LeftInverse
      (RestrictedProduct.evalMonoidHom H i)
      (RestrictedProduct.mulSingleMonoidHom (fun j ↦ (⊥ : Subgroup (H j))) i) := fun x ↦ by
  rw [RestrictedProduct.evalMonoidHom_apply, RestrictedProduct.mulSingleMonoidHom_apply,
    RestrictedProduct.mulSingle_eq_same]

/-- For any indexed family of groups `H : I → Type*` and coordinate `i : I`, the single-coordinate
homomorphism `RestrictedProduct.mulSingleMonoidHom (fun j ↦ (⊥ : Subgroup (H j))) i` into the
restricted direct product `Πʳ j, [H j, (⊥ : Subgroup (H j))]` is injective. -/
theorem RestrictedProduct.mulSingleMonoidHom_bot_injective
    {I : Type*} [DecidableEq I] (H : I → Type*) [∀ i, Group (H i)] (i : I) :
    Function.Injective
      (RestrictedProduct.mulSingleMonoidHom (fun j ↦ (⊥ : Subgroup (H j))) i) :=
  (RestrictedProduct.leftInverse_evalMonoidHom_mulSingleMonoidHom H i).injective

/-- Embedding $f \in \mathbb{C}[H_i]$ into the $i$-th coordinate of the restricted direct product
$\prod'_{j \in I} H_j$ preserves the reduced group $C^*$-norm exactly. -/
@[grind =]
theorem MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar_restrictedProduct_mulSingle
    {I : Type*} [DecidableEq I] (H : I → Type*) [∀ i, Group (H i)] (i : I)
    (f : MonoidAlgebra ℂ (H i)) :
    ‖PaperLib.groupAlgebraToReducedGroupCStar (Πʳ j, [H j, (⊥ : Subgroup (H j))])
        (MonoidAlgebra.mapDomain
          (RestrictedProduct.mulSingleMonoidHom (fun j ↦ (⊥ : Subgroup (H j))) i) f)‖ =
      ‖PaperLib.groupAlgebraToReducedGroupCStar (H i) f‖ :=
  MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar_mapDomain_of_injective
    (RestrictedProduct.mulSingleMonoidHom (fun j ↦ (⊥ : Subgroup (H j))) i)
    (RestrictedProduct.mulSingleMonoidHom_bot_injective H i) f

/-- Sharpness of the injectivity hypothesis in
`MonoidAlgebra.norm_groupAlgebraToReducedGroupCStar_mapDomain_of_injective`: for the non-injective
trivial homomorphism $\pi : \mathbb{Z}/2\mathbb{Z} \to \{1\}$, there exists $f \in
\mathbb{C}[\mathbb{Z}/2\mathbb{Z}]$ whose pushforward has strictly different reduced $C^*$-norm.
-/
theorem MonoidAlgebra.exists_norm_groupAlgebraToReducedGroupCStar_mapDomain_ne :
    ∃ (π : Multiplicative (ZMod 2) →* Unit) (f : MonoidAlgebra ℂ (Multiplicative (ZMod 2))),
      ‖PaperLib.groupAlgebraToReducedGroupCStar Unit (MonoidAlgebra.mapDomain π f)‖ ≠
        ‖PaperLib.groupAlgebraToReducedGroupCStar (Multiplicative (ZMod 2)) f‖ := by
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let f : MonoidAlgebra ℂ (Multiplicative (ZMod 2)) :=
    MonoidAlgebra.single 1 1 + MonoidAlgebra.single g₁ (-1)
  refine ⟨1, f, ?_⟩
  have hmap : MonoidAlgebra.mapDomain (1 : Multiplicative (ZMod 2) →* Unit) f = 0 := by
    dsimp only [f]
    rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_single,
      MonoidAlgebra.mapDomain_single]
    change MonoidAlgebra.single (1 : Unit) (1 : ℂ) +
      MonoidAlgebra.single (1 : Unit) (-1 : ℂ) = 0
    rw [← MonoidAlgebra.single_add, add_neg_cancel, MonoidAlgebra.single_zero]
  rw [hmap, map_zero, norm_zero]
  have hf_ne : f ≠ 0 := by
    intro h0
    have hcoeff : f.coeff 1 = (0 : MonoidAlgebra ℂ (Multiplicative (ZMod 2))).coeff 1 :=
      congrArg (fun x ↦ x.coeff 1) h0
    have hg₁_ne : (1 : Multiplicative (ZMod 2)) ≠ g₁ := by decide
    simp [f, hg₁_ne] at hcoeff
  exact (norm_ne_zero_iff.mpr fun hx ↦
    hf_ne (PaperLib.groupAlgebraToReducedGroupCStar_injective _ (hx.trans (map_zero _).symm))).symm

end NormPreservationAndRestrictedProduct

end PaperLib

end
