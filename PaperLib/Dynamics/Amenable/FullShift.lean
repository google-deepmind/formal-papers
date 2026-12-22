module

public import PaperLib.Dynamics.Amenable.CubicalLowerBound

import PaperLib.Dynamics.Amenable.BanachDensity
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.DiscreteFoelner

/-!
# Functoriality of Mean Dimension and Full Shifts over Cubes

This module establishes functoriality of mean topological dimension, general projective and
cube-slice cover-dimension bounds for cube subshifts, and the exact mean topological dimension of
finite- and infinite-dimensional cube full shifts:

1. **Functoriality of mean dimension**: monotonicity of `MulAction.HasMeanDimLT` and
   `MulAction.meanDim` under closed $G$-invariant subspaces
   (`MulAction.meanDim_le_of_isClosed_invariant`), and invariance under $G$-equivariant
   homeomorphisms (`MulAction.meanDim_congr_equivariant`).
2. **Projective and cube-slice cover-dimension bounds**: thickened window cardinality estimates
   (`Dynamics.card_mul_finset_le`), covering dimension of finite cube products
   (`Dynamics.hasCoveringDimLE_pi_fin_cube`), and projective upper and cube-slice lower bounds for
   group-join covers on cube subshifts (`MulAction.coverDim_finsetCoverJoin_shift_cube_le`,
   `MulAction.coverDim_finsetCoverJoin_cube_ge_of_subset`).
3. **Exact mean dimension of cube and Hilbert-cube full shifts**: for every infinite group $G$
   and every $d \in \mathbb{N}$, $\mathrm{mdim}(G \curvearrowright ([0, 1]^d)^G) \le d$
   (`MulAction.meanDim_shift_cube_le`); when $G$ admits counting-measure Følner sets
   (`TauCeti.HasFoelnerSets G`), equality holds (`MulAction.meanDim_shift_cube`) and the
   Hilbert-cube full shift satisfies $\mathrm{mdim}(G \curvearrowright ([0, 1]^{\mathbb{N}})^G) =
   \infty$ (`MulAction.meanDim_shift_hilbertCube`), with concrete specializations to $\mathbb{Z}$
   and $\mathbb{Z}^k$ ($k \ge 1$).

## Main declarations

- `MulAction.invariantSubtypeAction`: canonical restriction of a left group action to a
  $G$-invariant subset.
- `MulAction.hasMeanDimLT_of_isClosed_invariant`, `MulAction.meanDim_le_of_isClosed_invariant`,
  `MulAction.hasMeanDimLT_congr_equivariant`, `MulAction.meanDim_congr_equivariant`: closed
  invariant subspace monotonicity and equivariant homeomorphism invariance.
- `Dynamics.card_mul_finset_le`, `Dynamics.hasCoveringDimLE_pi_fin_cube`,
  `MulAction.coverDim_finsetCoverJoin_shift_cube_le`,
  `MulAction.coverDim_finsetCoverJoin_cube_ge_of_subset`: thickened window cardinality, finite cube
  product covering dimension, and subshift group-join cover-dimension bounds.
- `MulAction.meanDim_shift_cube_le`, `MulAction.meanDim_shift_cube`,
  `MulAction.meanDim_shift_hilbertCube`, `MulAction.meanDim_shift_int_cube`,
  `MulAction.meanDim_shift_int_hilbertCube`, `MulAction.meanDim_shift_intPow_cube`: exact mean
  dimension of finite- and infinite-dimensional cube full shifts.

## References

* Sebastián Donoso, Lei Jin, Alejandro Maass, Yixiao Qiao, *Directional mean dimension and
  continuum-wise expansive $\mathbb{Z}^k$-actions*, arXiv:2108.06308 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators ENNReal Pointwise unitInterval

namespace Dynamics

private lemma exists_foelner_invariance_witness {G : Type*} [Group G]
    (hG : TauCeti.HasFoelnerSets G) (F : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset G, Group.IsFolnerInvariant F ε S :=
  (Group.exists_isFolnerInvariant_iff_exists_isFoelnerShape.mpr fun K δ hδ ↦ by
    classical
    obtain ⟨S, hSn, hS⟩ := (TauCeti.hasFoelnerSets_iff.mp hG) K δ hδ
    exact ⟨S, hSn, MulAction.isFoelnerShape_iff_card_symmDiff.mpr hS⟩) F ε hε

/-- For finite subsets `E, S ⊆ G` with `1 ∈ E` such that `|S \ e⁻¹ • S| ≤ ε |S|` for every
`e ∈ E`, the thickened window `⋃ s ∈ S, s⁻¹ E` has cardinality at most `(1 + |E| ε) |S|`. -/
theorem card_mul_finset_le {G : Type*} [Group G] [DecidableEq G]
    (E S : Finset G) {ε : ℝ} (h1 : (1 : G) ∈ E)
    (hdiff : ∀ e ∈ E, ((S \ (e⁻¹ • S)).card : ℝ) ≤ ε * (S.card : ℝ)) :
    ((S.biUnion fun s ↦ E.image fun e ↦ s⁻¹ * e).card : ℝ) ≤
      (1 + (E.card : ℝ) * ε) * (S.card : ℝ) := by
  let T : Finset G := S.biUnion fun s ↦ E.image fun e ↦ s⁻¹ * e
  let T' : Finset G := E.biUnion fun e ↦ (e⁻¹ • S)
  have hcard_eq : T.card = T'.card := Finset.card_bij (fun x _ ↦ x⁻¹)
    (fun x hx ↦ by
      obtain ⟨s, hs, hxe⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hxe
      exact Finset.mem_biUnion.mpr
        ⟨e, he, Finset.mem_smul_finset.mpr ⟨s, hs, by simp [mul_inv_rev]⟩⟩)
    (fun _ _ _ _ h ↦ inv_injective h)
    (fun y hy ↦ by
      obtain ⟨e, he, hye⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨s, hs, rfl⟩ := Finset.mem_smul_finset.mp hye
      exact ⟨s⁻¹ * e, Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩,
        by simp [mul_inv_rev]⟩)
  rw [hcard_eq]
  have hS_sub : S ⊆ T' := fun s hs ↦ Finset.mem_biUnion.mpr ⟨1, h1, by simpa using hs⟩
  have hsplit : (T'.card : ℝ) = (S.card : ℝ) + ((T' \ S).card : ℝ) := by
    have hadd := Finset.card_sdiff_add_card_eq_card hS_sub; exact_mod_cast (by omega : T'.card = _)
  have hdiff_le : ((T' \ S).card : ℝ) ≤ ∑ e ∈ E, (((e⁻¹ • S) \ S).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card fun y hy ↦ by
      obtain ⟨hyT, hyS⟩ := Finset.mem_sdiff.mp hy; obtain ⟨e, he, hye⟩ := Finset.mem_biUnion.mp hyT
      exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_sdiff.mpr ⟨hye, hyS⟩⟩).trans
      Finset.card_biUnion_le
  have hterm_le : ∀ e ∈ E, (((e⁻¹ • S) \ S).card : ℝ) ≤ ε * (S.card : ℝ) := fun e he ↦ by
    have hsymm : ((e⁻¹ • S) \ S).card = (S \ (e⁻¹ • S)).card := by
      have h1' := Finset.card_sdiff_add_card_inter (e⁻¹ • S) S
      have h2' := Finset.card_sdiff_add_card_inter S (e⁻¹ • S)
      have h3' := Finset.card_smul_finset e⁻¹ S
      rw [Finset.inter_comm] at h2'; omega
    rw [hsymm]; exact hdiff e he
  have hsum_le : ((T' \ S).card : ℝ) ≤ (E.card : ℝ) * (ε * (S.card : ℝ)) :=
    hdiff_le.trans ((Finset.sum_le_sum hterm_le).trans_eq (by simp))
  linarith

private lemma card_mul_finset_le_of_foelner {G : Type*} [Group G] [DecidableEq G]
    (E S : Finset G) {ε : ℝ} (h1 : (1 : G) ∈ E)
    (hinv : Group.IsFolnerInvariant (E.image (·⁻¹)) ε S) :
    ((S.biUnion fun s ↦ E.image fun e ↦ s⁻¹ * e).card : ℝ) ≤
      (1 + (E.card : ℝ) * ε) * (S.card : ℝ) :=
  card_mul_finset_le E S h1 fun e he ↦ by
    have hlt := hinv.ncard_sdiff_lt (Finset.mem_image.mpr ⟨1, h1, inv_one⟩)
      (Finset.mem_image.mpr ⟨e, he, rfl⟩)
    rw [← Finset.coe_smul_finset, ← Finset.coe_sdiff, Set.ncard_coe_finset] at hlt; exact hlt.le

private noncomputable def piCurryHomeomorph {α β γ : Type*} [TopologicalSpace γ] :
    (α → β → γ) ≃ₜ (α × β → γ) where
  toFun f p := f p.1 p.2; invFun g a b := g (a, b); left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
  continuous_invFun := continuous_pi fun a ↦ continuous_pi fun b ↦ continuous_apply (a, b)

private noncomputable def piCongrDomHomeomorph {α β γ : Type*} [TopologicalSpace γ] (e : α ≃ β) :
    (α → γ) ≃ₜ (β → γ) where
  toFun f b := f (e.symm b); invFun g a := g (e a)
  left_inv f := funext fun a ↦ by simp
  right_inv g := funext fun b ↦ by simp
  continuous_toFun := continuous_pi fun b ↦ continuous_apply (e.symm b)
  continuous_invFun := continuous_pi fun a ↦ continuous_apply (e a)

/-- Every finite product `α → Fin d → unitInterval` has Lebesgue covering dimension at most
`Fintype.card α * d`. -/
theorem hasCoveringDimLE_pi_fin_cube {α : Type*} [Fintype α] (d : ℕ) :
    HasCoveringDimLE (α → Fin d → I) (Fintype.card α * d) :=
  (((piCurryHomeomorph (α := α) (β := Fin d) (γ := I)).trans (piCongrDomHomeomorph
    ((Fintype.equivFin (α × Fin d)).trans
      (finCongr (by rw [Fintype.card_prod, Fintype.card_fin]))))).hasCoveringDimLE
    (Fintype.card α * d)).mpr (hasCoveringDimLE_pi_unitInterval (Fintype.card α * d))

end Dynamics

namespace MulAction

section Functoriality

/-- Canonical restriction of a left group action to a $G$-invariant subset. -/
@[instance_reducible]
def invariantSubtypeAction {G X : Type*} [Group G] [MulAction G X] {Y : Set X}
    (hY_inv : ∀ g : G, ∀ y ∈ Y, g • y ∈ Y) : MulAction G Y where
  smul g y := ⟨g • y.val, hY_inv g y.val y.property⟩
  one_smul y := Subtype.ext (one_smul G y.val)
  mul_smul g h y := Subtype.ext (mul_smul g h y.val)

/-- Monotonicity of `MulAction.HasMeanDimLT` under closed $G$-invariant subspaces. -/
theorem hasMeanDimLT_of_isClosed_invariant {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {Y : Set X} (hY_closed : IsClosed Y)
    (hY_inv : ∀ g : G, ∀ y ∈ Y, g • y ∈ Y) {M : ℝ} (hX : HasMeanDimLT G X M) :
    let _ : MulAction G Y := invariantSubtypeAction hY_inv
    HasMeanDimLT G Y M := by
  classical
  let _ : MulAction G Y := invariantSubtypeAction hY_inv
  rcases hX with ⟨hM0, γ, hγ, hspec⟩
  refine ⟨hM0, γ, hγ, fun 𝒰 h𝒰o h𝒰c ↦ ?_⟩
  rcases isEmpty_or_nonempty Y with hYemp | ⟨⟨y₀⟩⟩
  · obtain ⟨F, ε, hε, hF⟩ := hspec ({Set.univ} : Finset (Set X))
      (fun U hU ↦ (Finset.mem_singleton.mp hU) ▸ isOpen_univ) (by simp)
    refine ⟨F, ε, hε, fun S hSnemp hinv ↦ ?_⟩
    have : ContinuousConstSMul G Y :=
      ⟨fun g ↦ ((continuous_const_smul g).comp continuous_subtypeVal).subtype_mk _⟩
    have h0 : Dynamics.coverDim (Dynamics.finsetCoverJoin G S 𝒰) = 0 :=
      Nat.eq_zero_of_le_zero ((Dynamics.coverDim_le_coverOrder
        (fun _ hV ↦ Dynamics.isOpen_mem_finsetCoverJoin h𝒰o hV)
        (Dynamics.iUnion_finsetCoverJoin_eq_univ h𝒰c)).trans_eq (Dynamics.coverOrder_empty_space _))
    rw [h0, Nat.cast_zero]; exact (Nat.cast_nonneg _).trans_lt (hF S hSnemp hinv)
  · choose U' hU'_open hU'_pre using fun U : 𝒰 ↦ isOpen_induced_iff.mp (h𝒰o U.val U.property)
    obtain ⟨U₀, hU₀, _⟩ := Set.mem_iUnion₂.mp (h𝒰c ▸ Set.mem_univ y₀)
    let 𝒰' : Finset (Set X) := insert Yᶜ (Finset.univ.image U')
    have h𝒰'o : ∀ W ∈ 𝒰', IsOpen W := fun W hW ↦
      (Finset.mem_insert.mp hW).elim (fun h ↦ h ▸ hY_closed.isOpen_compl)
        fun h ↦ by obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp h; exact hU'_open U
    have h𝒰'c : (⋃ W ∈ 𝒰', W) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      by_cases hxY : x ∈ Y
      · obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (h𝒰c ▸ Set.mem_univ (⟨x, hxY⟩ : Y))
        refine Set.mem_iUnion₂.mpr ⟨U' ⟨U, hU⟩, Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem U' (Finset.mem_univ (⟨U, hU⟩ : 𝒰))), ?_⟩
        change (⟨x, hxY⟩ : Y) ∈ Subtype.val ⁻¹' U' ⟨U, hU⟩; rwa [hU'_pre ⟨U, hU⟩]
      · exact Set.mem_iUnion₂.mpr ⟨Yᶜ, Finset.mem_insert_self _ _, hxY⟩
    obtain ⟨F, ε, hε, hF⟩ := hspec 𝒰' h𝒰'o h𝒰'c
    refine ⟨F, ε, hε, fun S hSnemp hinv ↦ ?_⟩
    have hjoin'_open : ∀ V ∈ Dynamics.finsetCoverJoin G S 𝒰', IsOpen V :=
      fun _ hV ↦ Dynamics.isOpen_mem_finsetCoverJoin h𝒰'o hV
    have hjoin'_cov : (⋃ V ∈ Dynamics.finsetCoverJoin G S 𝒰', V) = Set.univ :=
      Dynamics.iUnion_finsetCoverJoin_eq_univ h𝒰'c
    have hpre_open : ∀ W ∈ (Dynamics.finsetCoverJoin G S 𝒰').image
        ((Subtype.val : Y → X) ⁻¹' ·), IsOpen W := fun W hW ↦ by
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
      exact (hjoin'_open V hV).preimage continuous_subtypeVal
    have hpre_cov : (⋃ W ∈ (Dynamics.finsetCoverJoin G S 𝒰').image
        ((Subtype.val : Y → X) ⁻¹' ·), W) = Set.univ := Set.eq_univ_of_forall fun y ↦ by
      obtain ⟨V, hV, hyV⟩ := Set.mem_iUnion₂.mp (hjoin'_cov ▸ Set.mem_univ y.val)
      exact Set.mem_iUnion₂.mpr ⟨Subtype.val ⁻¹' V, Finset.mem_image_of_mem _ hV, hyV⟩
    have hdim_le : Dynamics.coverDim (Dynamics.finsetCoverJoin G S 𝒰) ≤
        Dynamics.coverDim (Dynamics.finsetCoverJoin G S 𝒰') := by
      refine (Dynamics.coverDim_mono_refinement hpre_open hpre_cov fun W hW ↦ ?_).trans
        (Dynamics.coverDim_preimage_le (f := (Subtype.val : Y → X))
          continuous_subtypeVal hjoin'_open hjoin'_cov)
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
      obtain ⟨φ, hφ, rfl⟩ := Dynamics.mem_finsetCoverJoin_iff.mp hV
      by_cases hne : ((Subtype.val : Y → X) ⁻¹' ⋂ g : S, g.val⁻¹ • φ g).Nonempty
      · obtain ⟨y, hy⟩ := hne
        have hmem_img : ∀ g : S, ∃ U : 𝒰, U' U = φ g := fun g ↦ by
          rcases Finset.mem_insert.mp (hφ g) with hcompl | himg
          · exfalso
            have hy_g : g.val • y.val ∈ φ g := by
              have := Set.mem_iInter.mp hy g
              rwa [Set.mem_smul_set_iff_inv_smul_mem, inv_inv] at this
            exact (hcompl ▸ hy_g) (hY_inv g.val y.val y.property)
          · obtain ⟨U, _, hEq⟩ := Finset.mem_image.mp himg; exact ⟨U, hEq⟩
        choose ψ hψ using hmem_img
        refine ⟨⋂ g : S, g.val⁻¹ • (ψ g).val,
          Dynamics.mem_finsetCoverJoin_iff.mpr ⟨fun g ↦ (ψ g).val, fun g ↦ (ψ g).property, rfl⟩,
          fun z hz ↦ Set.mem_iInter.mpr fun g ↦ ?_⟩
        rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
        have hz_g : g.val • z.val ∈ φ g := by
          have := Set.mem_iInter.mp hz g; rwa [Set.mem_smul_set_iff_inv_smul_mem, inv_inv] at this
        rw [← hψ g] at hz_g; change g.val • z ∈ Subtype.val ⁻¹' U' (ψ g) at hz_g
        rwa [hU'_pre (ψ g)] at hz_g
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        exact ⟨⋂ g : S, g.val⁻¹ • U₀,
          Dynamics.mem_finsetCoverJoin_iff.mpr ⟨fun _ ↦ U₀, fun _ ↦ hU₀, rfl⟩, Set.empty_subset _⟩
    exact (Nat.cast_le.mpr hdim_le).trans_lt (hF S hSnemp hinv)

/-- Monotonicity of `MulAction.meanDim` under closed $G$-invariant subspaces. -/
theorem meanDim_le_of_isClosed_invariant {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {Y : Set X} (hY_closed : IsClosed Y)
    (hY_inv : ∀ g : G, ∀ y ∈ Y, g • y ∈ Y) :
    let _ : MulAction G Y := invariantSubtypeAction hY_inv
    meanDim G Y ≤ meanDim G X := by
  let _ : MulAction G Y := invariantSubtypeAction hY_inv
  exact sInf_le_sInf fun r ⟨M, hM0, hr, hX⟩ ↦
    ⟨M, hM0, hr, hasMeanDimLT_of_isClosed_invariant hY_closed hY_inv hX⟩

private lemma hasMeanDimLT_of_equivariant_homeomorph {G A B : Type*} [Group G]
    [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B]
    [ContinuousConstSMul G B] (f : A ≃ₜ B) (hf : ∀ g : G, ∀ a : A, f (g • a) = g • f a)
    {M : ℝ} (hB : HasMeanDimLT G B M) : HasMeanDimLT G A M := by
  classical
  rcases hB with ⟨hM0, γ, hγ, hspec⟩
  refine ⟨hM0, γ, hγ, fun 𝒰 h𝒰o h𝒰c ↦ ?_⟩
  let 𝒰' : Finset (Set B) := 𝒰.image (f.symm ⁻¹' ·)
  have h𝒰'o : ∀ V ∈ 𝒰', IsOpen V := fun V hV ↦ by
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hV; exact (h𝒰o U hU).preimage f.symm.continuous
  have h𝒰'c : (⋃ V ∈ 𝒰', V) = Set.univ := Set.eq_univ_of_forall fun b ↦ by
    obtain ⟨U, hU, hbU⟩ := Set.mem_iUnion₂.mp (h𝒰c ▸ Set.mem_univ (f.symm b))
    exact Set.mem_iUnion₂.mpr ⟨f.symm ⁻¹' U, Finset.mem_image_of_mem _ hU, hbU⟩
  obtain ⟨F, ε, hε, hF⟩ := hspec 𝒰' h𝒰'o h𝒰'c
  refine ⟨F, ε, hε, fun S hSnemp hinv ↦ ?_⟩
  have hjoin_eq : (Dynamics.finsetCoverJoin G S 𝒰').image (f ⁻¹' ·) =
      Dynamics.finsetCoverJoin G S 𝒰 := by
    rw [← Dynamics.finsetCoverJoin_preimage_eq (f := f) hf S 𝒰']
    congr 1; ext U; simp only [𝒰', Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩
      have hEq : f ⁻¹' (f.symm ⁻¹' W) = W := by ext a; simp
      rwa [hEq]
    · intro hU; exact ⟨f.symm ⁻¹' U, ⟨U, hU, rfl⟩, by ext a; simp⟩
  have hdim_le : Dynamics.coverDim (Dynamics.finsetCoverJoin G S 𝒰) ≤
      Dynamics.coverDim (Dynamics.finsetCoverJoin G S 𝒰') := by
    rw [← hjoin_eq]
    exact Dynamics.coverDim_preimage_le f.continuous
      (fun _ hV ↦ Dynamics.isOpen_mem_finsetCoverJoin h𝒰'o hV)
      (Dynamics.iUnion_finsetCoverJoin_eq_univ h𝒰'c)
  exact (Nat.cast_le.mpr hdim_le).trans_lt (hF S hSnemp hinv)

/-- Equivariant homeomorphisms preserve `MulAction.HasMeanDimLT`. -/
theorem hasMeanDimLT_congr_equivariant {G X Y : Type*} [Group G]
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (e : X ≃ₜ Y) (he : ∀ g : G, ∀ x : X, e (g • x) = g • e x) {M : ℝ} :
    HasMeanDimLT G X M ↔ HasMeanDimLT G Y M :=
  ⟨hasMeanDimLT_of_equivariant_homeomorph e.symm (fun g y ↦ by
      apply e.injective; rw [e.apply_symm_apply, he, e.apply_symm_apply]),
    hasMeanDimLT_of_equivariant_homeomorph e he⟩

/-- Equivariant homeomorphisms preserve `MulAction.meanDim`. -/
theorem meanDim_congr_equivariant {G X Y : Type*} [Group G]
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (e : X ≃ₜ Y) (he : ∀ g : G, ∀ x : X, e (g • x) = g • e x) :
    meanDim G X = meanDim G Y := by
  simp_rw [meanDim_def, hasMeanDimLT_congr_equivariant e he]

end Functoriality

section CubeFullShifts

/-- **Projective cover-dimension upper bound for compact cube subshifts**: for every compact
shift-invariant subset `Y ⊆ G → Fin d → unitInterval` and finite open cover `𝒰` of `Y`, there
exists a finite window `E ⊆ G` containing `1` such that `coverDim (finsetCoverJoin G S 𝒰) ≤ D + 1`
whenever the projection of `Y` onto `⋃ s ∈ S, s⁻¹ E` has covering dimension at most `D`. -/
theorem coverDim_finsetCoverJoin_shift_cube_le {G : Type*} [Group G] [DecidableEq G]
    (d : ℕ) {Y : Set (G → Fin d → I)} (hY_comp : IsCompact Y)
    (hY_inv : ∀ g : G, ∀ y ∈ Y, (Dynamics.shiftMulAction G (Fin d → I)).smul g y ∈ Y)
    {𝒰 : Finset (Set Y)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ) :
    ∃ E : Finset G, (1 : G) ∈ E ∧ ∀ (S : Finset G) (D : ℕ),
      let _ : MulAction G (G → Fin d → I) := Dynamics.shiftMulAction G (Fin d → I)
      let _ : MulAction G Y := invariantSubtypeAction hY_inv
      let T : Finset G := S.biUnion fun s ↦ E.image fun e ↦ s⁻¹ * e
      HasCoveringDimLE ((fun y : Y ↦ fun t : T ↦ y.val t.val) '' (Set.univ : Set Y)) D →
        Dynamics.coverDim (Dynamics.finsetCoverJoin G S 𝒰) ≤ D + 1 := by
  classical
  let _ : MulAction G (G → Fin d → I) := Dynamics.shiftMulAction G (Fin d → I)
  let _ : MulAction G Y := invariantSubtypeAction hY_inv
  obtain ⟨E₀, 𝒲, h𝒲o, h𝒲cov, h𝒲ref⟩ :=
    Dynamics.exists_finset_open_refinement_product hY_comp h𝒰o h𝒰c
  let E : Finset G := insert 1 E₀
  let projE : (E → Fin d → I) → (E₀ → Fin d → I) :=
      fun w e ↦ w ⟨e.val, Finset.mem_insert_of_mem e.property⟩
  have hprojE_cont : Continuous projE :=
    continuous_pi fun e ↦ continuous_apply (⟨e.val, Finset.mem_insert_of_mem e.property⟩ : E)
  let 𝒲' : Finset (Set (E → Fin d → I)) := 𝒲.image (projE ⁻¹' ·)
  have h𝒲'o : ∀ W ∈ 𝒲', IsOpen W := fun W hW ↦ by
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW; exact (h𝒲o V hV).preimage hprojE_cont
  have h𝒲'cov : ∀ y : Y, ∃ W ∈ 𝒲', (fun e : E ↦ y.val e.val) ∈ W := fun y ↦ by
    obtain ⟨V, hV, hyV⟩ := h𝒲cov y; exact ⟨projE ⁻¹' V, Finset.mem_image_of_mem _ hV, hyV⟩
  have h𝒲'ref : ∀ W ∈ 𝒲', ∃ U ∈ 𝒰, {y : Y | (fun e : E ↦ y.val e.val) ∈ W} ⊆ U := fun W hW ↦ by
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW; exact h𝒲ref V hV
  refine ⟨E, Finset.mem_insert_self 1 E₀, fun S D hdim ↦ ?_⟩
  let T : Finset G := S.biUnion fun s ↦ E.image fun e ↦ s⁻¹ * e
  let π : Y → (T → Fin d → I) := fun y t ↦ y.val t.val
  let K : Set (T → Fin d → I) := π '' (Set.univ : Set Y)
  let f : Y → K := fun y ↦ ⟨π y, ⟨y, Set.mem_univ y, rfl⟩⟩
  have hf_cont : Continuous f :=
    (continuous_pi fun t ↦ (continuous_apply t.val).comp continuous_subtypeVal).subtype_mk _
  let shiftCoord (s : S) : (T → Fin d → I) → (E → Fin d → I) := fun w e ↦
    w ⟨s.val⁻¹ * e.val, Finset.mem_biUnion.mpr ⟨s.val, s.property, Finset.mem_image.mpr ⟨e.val,
        e.property, rfl⟩⟩⟩
  have hshiftCoord_cont : ∀ s : S, Continuous (shiftCoord s) := fun s ↦
    continuous_pi fun e ↦ continuous_apply _
  let 𝒱 : Finset (Set K) := (Fintype.piFinset fun _ : S ↦ 𝒲').image fun φ ↦
    (Subtype.val : K → (T → Fin d → I)) ⁻¹' (⋂ s : S, shiftCoord s ⁻¹' φ s)
  have h𝒱o : ∀ V ∈ 𝒱, IsOpen V := fun V hV ↦ by
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hV
    exact (isOpen_iInter_of_finite fun s ↦
      (h𝒲'o _ (Fintype.mem_piFinset.mp hφ s)).preimage (hshiftCoord_cont s)).preimage
      continuous_subtypeVal
  have h𝒱c : (⋃ V ∈ 𝒱, V) = Set.univ := Set.eq_univ_of_forall fun k ↦ by
    obtain ⟨y, -, hyk⟩ := k.property; choose φ hφW hφmem using fun s : S ↦ h𝒲'cov (s.val • y)
    refine Set.mem_iUnion₂.mpr ⟨(Subtype.val : K → (T → Fin d → I)) ⁻¹'
        (⋂ s : S, shiftCoord s ⁻¹' φ s),
      Finset.mem_image.mpr ⟨φ, Fintype.mem_piFinset.mpr hφW, rfl⟩,
      Set.mem_iInter.mpr fun s ↦ ?_⟩
    have hEq : shiftCoord s k.val = fun e : E ↦ (s.val • y).val e.val :=
        funext fun _ ↦ by rw [← hyk]; rfl
    rw [Set.mem_preimage, hEq]; exact hφmem s
  refine Dynamics.coverDim_le_of_continuous_factor_dim hf_cont hdim h𝒱o h𝒱c fun V hV ↦ ?_
  obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hV
  choose ψ hψU hψsub using fun s : S ↦ h𝒲'ref (φ s) (Fintype.mem_piFinset.mp hφ s)
  refine ⟨⋂ s : S, s.val⁻¹ • ψ s,
    Dynamics.mem_finsetCoverJoin_iff.mpr ⟨ψ, hψU, rfl⟩, fun y hy ↦ Set.mem_iInter.mpr fun s ↦ ?_⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
  refine hψsub s ?_; have hys := Set.mem_iInter.mp hy s
  have hEq : shiftCoord s (π y) = fun e : E ↦ (s.val • y).val e.val := funext fun _ ↦ rfl
  simpa [f, hEq] using hys

private lemma meanDim_subshift_le_of_proj_bound {G : Type*} [Group G] [Infinite G] [DecidableEq G]
    (d : ℕ) {Y : Set (G → Fin d → I)} (hY_comp : IsCompact Y)
    (hY_inv : ∀ g : G, ∀ y ∈ Y, (Dynamics.shiftMulAction G (Fin d → I)).smul g y ∈ Y)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hproj : ∀ (E : Finset G), (1 : G) ∈ E → ∀ δ > 0,
      ∃ (K₀ : Finset G) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ (S : Finset G),
        Group.IsFolnerInvariant K₀ ε₀ S →
        ∃ D : ℕ, (D : ℝ) ≤ (ρ + δ) * (S.card : ℝ) ∧
          let T : Finset G := S.biUnion fun s ↦ E.image fun e ↦ s⁻¹ * e
          HasCoveringDimLE ((fun y : Y ↦ fun t : T ↦ y.val t.val) '' (Set.univ : Set Y)) D) :
    let _ : MulAction G (G → Fin d → I) := Dynamics.shiftMulAction G (Fin d → I)
    @meanDim G Y _ _ (invariantSubtypeAction hY_inv) ≤ ENNReal.ofReal ρ := by
  classical
  let _ : MulAction G (G → Fin d → I) := Dynamics.shiftMulAction G (Fin d → I)
  let _ : MulAction G Y := invariantSubtypeAction hY_inv
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδ_pos : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
  have hM_pos : 0 < ρ + (δ : ℝ) := by linarith
  have hlt : HasMeanDimLT G Y (ρ + (δ : ℝ)) := by
    refine ⟨hM_pos.le, (δ : ℝ) / 2, half_pos hδ_pos, fun 𝒰 h𝒰o h𝒰c ↦ ?_⟩
    obtain ⟨E, h1E, hbound⟩ := coverDim_finsetCoverJoin_shift_cube_le d hY_comp hY_inv h𝒰o h𝒰c
    obtain ⟨K₀, ε₀, hε₀, hD_spec⟩ := hproj E h1E ((δ : ℝ) / 4) (by positivity)
    obtain ⟨F, -, ε', hε'_pos, _, hF_big⟩ :=
      Group.exists_isFolnerInvariant_card_gt K₀ hε₀ (4 / (δ : ℝ))
    refine ⟨F, ε', hε'_pos, fun S hSnemp hinv ↦ ?_⟩
    have hS_pair := hF_big (Group.isFolnerInvariant_iff.mpr ⟨hSnemp, hinv⟩)
    obtain ⟨D, hD_le, hD_dim⟩ := hD_spec S hS_pair.1
    have hcov : (Dynamics.coverDim (Dynamics.finsetCoverJoin G S 𝒰) : ℝ) ≤ (D : ℝ) + 1 := by
      exact_mod_cast hbound S D hD_dim
    have h1_lt : (1 : ℝ) < ((δ : ℝ) / 4) * (S.card : ℝ) := by
      have := (div_lt_iff₀ hδ_pos).mp hS_pair.2; linarith
    linarith
  calc meanDim G Y ≤ ENNReal.ofReal (ρ + (δ : ℝ)) :=
        ((meanDim_lt_ofReal_iff_of_pos hM_pos).mpr hlt).le
    _ = ENNReal.ofReal ρ + (δ : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add hρ0 hδ_pos.le, ENNReal.ofReal_coe_nnreal]

/-- Upper bound for the full shift on $([0, 1]^d)^G$:
$\mathrm{mdim}(G \curvearrowright ([0, 1]^d)^G) \le d$ for every infinite group $G$ and every
$d \in \mathbb{N}$. -/
theorem meanDim_shift_cube_le (G : Type*) [Group G] [Infinite G] (d : ℕ) :
    @meanDim G (G → Fin d → I) _ _ (Dynamics.shiftMulAction G (Fin d → I)) ≤ (d : ℝ≥0∞) := by
  classical
  let _ : MulAction G (G → Fin d → I) := Dynamics.shiftMulAction G (Fin d → I)
  let _ : ContinuousConstSMul G (G → Fin d → I) :=
    Dynamics.continuousConstSMul_shiftMulAction G (Fin d → I)
  let _ : MulAction G (Set.univ : Set (G → Fin d → I)) :=
    invariantSubtypeAction (Y := Set.univ) (fun _ _ _ ↦ trivial)
  let _ : ContinuousConstSMul G (Set.univ : Set (G → Fin d → I)) :=
    ⟨fun g ↦ ((continuous_const_smul g).comp continuous_subtypeVal).subtype_mk _⟩
  rw [meanDim_congr_equivariant (Homeomorph.Set.univ (G → Fin d → I)).symm (fun _ _ ↦ rfl),
    ← ENNReal.ofReal_natCast]
  refine meanDim_subshift_le_of_proj_bound d isCompact_univ (fun _ _ _ ↦ trivial)
    (Nat.cast_nonneg d) fun E h1E δ hδ ↦ ?_
  let ε₀ : ℝ := δ / (((d : ℝ) + 1) * ((E.card : ℝ) + 1))
  refine ⟨E.image (·⁻¹), ε₀, by positivity, fun S hS_inv ↦ ?_⟩
  let T : Finset G := S.biUnion fun s ↦ E.image fun e ↦ s⁻¹ * e
  have hT_card := Dynamics.card_mul_finset_le_of_foelner E S h1E hS_inv
  have hden : (0 : ℝ) < ((d : ℝ) + 1) * ((E.card : ℝ) + 1) := by positivity
  have hprod : (d : ℝ) * (E.card : ℝ) ≤ ((d : ℝ) + 1) * ((E.card : ℝ) + 1) := by nlinarith
  have hε_bound : (d : ℝ) * ((E.card : ℝ) * ε₀) ≤ δ :=
    calc (d : ℝ) * ((E.card : ℝ) * ε₀)
        = ((d : ℝ) * (E.card : ℝ)) * (δ / (((d : ℝ) + 1) * ((E.card : ℝ) + 1))) := by
          dsimp [ε₀]; ring
      _ ≤ (((d : ℝ) + 1) * ((E.card : ℝ) + 1)) *
            (δ / (((d : ℝ) + 1) * ((E.card : ℝ) + 1))) := by gcongr
      _ = δ := by field_simp [hden.ne']
  refine ⟨T.card * d, ?_, ?_⟩
  · push_cast
    calc (T.card : ℝ) * (d : ℝ) ≤ ((1 + (E.card : ℝ) * ε₀) * (S.card : ℝ)) * (d : ℝ) := by gcongr
      _ = ((d : ℝ) + (d : ℝ) * ((E.card : ℝ) * ε₀)) * (S.card : ℝ) := by ring
      _ ≤ ((d : ℝ) + δ) * (S.card : ℝ) := by gcongr
  · have hclosed : IsClosed
        ((fun y : (Set.univ : Set (G → Fin d → I)) ↦ fun t : T ↦ y.val t.val) ''
          (Set.univ : Set (Set.univ : Set (G → Fin d → I)))) :=
      ((isCompact_iff_compactSpace.mp isCompact_univ).isCompact_univ.image (continuous_pi
        fun (t : T) ↦ (continuous_apply t.val).comp continuous_subtypeVal)).isClosed
    exact hclosed.hasCoveringDimLE
      (by simpa only [Fintype.card_coe] using Dynamics.hasCoveringDimLE_pi_fin_cube (α := T) d)

/-- **Cube-slice cover-dimension lower bound for subshifts**: if `A ⊆ S` are finite subsets of `G`
and a shift-invariant subset `Y ⊆ G → Fin d → unitInterval` contains every configuration supported
on `A⁻¹`, then the group-join along `S` of the coordinate-`1` pullback of
`Dynamics.unitCubeCover d` has cover dimension at least `A.card * d + 1`. -/
theorem coverDim_finsetCoverJoin_cube_ge_of_subset {G : Type*} [Group G] [DecidableEq G]
    (d : ℕ) {Y : Set (G → Fin d → I)} [DecidableEq (Set Y)]
    (hY_inv : ∀ g : G, ∀ y ∈ Y, (Dynamics.shiftMulAction G (Fin d → I)).smul g y ∈ Y)
    (S A : Finset G) (hAS : A ⊆ S)
    (hcube : ∀ w : A → Fin d → I,
      (fun g j ↦ if hg : g⁻¹ ∈ A then w ⟨g⁻¹, hg⟩ j else 0) ∈ Y) :
    let _ : MulAction G (G → Fin d → I) := Dynamics.shiftMulAction G (Fin d → I)
    let _ : MulAction G Y := invariantSubtypeAction hY_inv
    A.card * d + 1 ≤ Dynamics.coverDim
      (Dynamics.finsetCoverJoin G S
        ((Dynamics.unitCubeCover d).image fun U ↦ {y : Y | y.val 1 ∈ U})) := by
  let _ : DecidableEq (Set (Fin (A.card * d) → I)) := Classical.decEq _
  let _ : MulAction G (G → Fin d → I) := Dynamics.shiftMulAction G (Fin d → I)
  let _ : ContinuousConstSMul G (G → Fin d → I) :=
    Dynamics.continuousConstSMul_shiftMulAction G (Fin d → I)
  let _ : MulAction G Y := invariantSubtypeAction hY_inv
  let _ : ContinuousConstSMul G Y :=
    ⟨fun g ↦ ((continuous_const_smul g).comp continuous_subtypeVal).subtype_mk _⟩
  let 𝒰₀ : Finset (Set Y) := (Dynamics.unitCubeCover d).image fun U ↦ {y : Y | y.val 1 ∈ U}
  let eA : Fin (A.card * d) ≃ A × Fin d :=
    ((finCongr (by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin])).symm.trans
      (Fintype.equivFin (A × Fin d)).symm)
  let ι : (Fin (A.card * d) → I) → Y := fun w ↦
    ⟨fun g j ↦ if hg : g⁻¹ ∈ A then w (eA.symm (⟨g⁻¹, hg⟩, j)) else 0,
      hcube fun a j ↦ w (eA.symm (a, j))⟩
  have hι_cont : Continuous ι := (continuous_pi fun g ↦ continuous_pi fun j ↦ by
    by_cases hg : g⁻¹ ∈ A
    · simp only [hg, ↓reduceDIte]; exact continuous_apply _
    · simp only [hg, ↓reduceDIte]; exact continuous_const).subtype_mk _
  have h𝒰₀o : ∀ U ∈ 𝒰₀, IsOpen U := fun U hU ↦ by
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hU
    exact (Dynamics.isOpen_mem_unitCubeCover hW).preimage
      ((continuous_apply 1).comp continuous_subtypeVal)
  have h𝒰₀c : (⋃ U ∈ 𝒰₀, U) = Set.univ := Set.eq_univ_of_forall fun y ↦ by
    obtain ⟨W, hW, hyW⟩ := Set.mem_iUnion₂.mp
      (Dynamics.iUnion_unitCubeCover_eq_univ d ▸ Set.mem_univ (y.val 1))
    exact Set.mem_iUnion₂.mpr ⟨{z | z.val 1 ∈ W}, Finset.mem_image_of_mem _ hW, hyW⟩
  have hjoin_open : ∀ V ∈ Dynamics.finsetCoverJoin G S 𝒰₀, IsOpen V :=
    fun _ hV ↦ Dynamics.isOpen_mem_finsetCoverJoin h𝒰₀o hV
  have hjoin_cov : (⋃ V ∈ Dynamics.finsetCoverJoin G S 𝒰₀, V) = Set.univ :=
    Dynamics.iUnion_finsetCoverJoin_eq_univ h𝒰₀c
  have hpre_open : ∀ W ∈ (Dynamics.finsetCoverJoin G S 𝒰₀).image (ι ⁻¹' ·), IsOpen W :=
    fun W hW ↦ by
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW; exact (hjoin_open V hV).preimage hι_cont
  have hpre_cov : (⋃ W ∈ (Dynamics.finsetCoverJoin G S 𝒰₀).image (ι ⁻¹' ·), W) = Set.univ :=
    Set.eq_univ_of_forall fun w ↦ by
      obtain ⟨V, hV, hwV⟩ := Set.mem_iUnion₂.mp (hjoin_cov ▸ Set.mem_univ (ι w))
      exact Set.mem_iUnion₂.mpr ⟨ι ⁻¹' V, Finset.mem_image_of_mem _ hV, hwV⟩
  have href : ∀ W ∈ (Dynamics.finsetCoverJoin G S 𝒰₀).image (ι ⁻¹' ·),
      ∃ U ∈ Dynamics.unitCubeCover (A.card * d), W ⊆ U := fun W hW ↦ by
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨φ, hφ, rfl⟩ := Dynamics.mem_finsetCoverJoin_iff.mp hV
    choose Uf hUf hUfeq using fun s : S ↦ Finset.mem_image.mp (hφ s)
    choose bf hbf using fun s : S ↦ Dynamics.mem_unitCubeCover_iff.mp (hUf s)
    let toS : A → S := fun a ↦ ⟨a.val, hAS a.property⟩
    let b : Fin (A.card * d) → Bool := fun k ↦ bf (toS (eA k).1) (eA k).2
    refine ⟨{w : Fin (A.card * d) → I | ∀ k,
        if b k then (w k : ℝ) < 2 / 3 else (1 / 3 : ℝ) < w k},
      Dynamics.mem_unitCubeCover_iff.mpr ⟨b, rfl⟩, fun w hw k ↦ ?_⟩
    set a : A := (eA k).1; set j : Fin d := (eA k).2
    have hws : (toS a).val • ι w ∈ φ (toS a) := by
      have := Set.mem_iInter.mp hw (toS a); rwa [Set.mem_smul_set_iff_inv_smul_mem, inv_inv] at this
    rw [← hUfeq (toS a)] at hws
    have hcoord : ((toS a).val • ι w).val 1 = fun i : Fin d ↦ w (eA.symm (a, i)) :=
        funext fun i ↦ by
      change (ι w).val (a.val⁻¹ * 1) i = _; simp only [mul_one, ι, inv_inv, a.property, ↓reduceDIte]
    have hmem : (fun i : Fin d ↦ w (eA.symm (a, i))) ∈ Uf (toS a) := hcoord ▸ hws
    rw [hbf (toS a)] at hmem
    have heA_eq : eA.symm (a, j) = k := by simp [a, j]
    simpa only [b, a, j, heA_eq] using hmem j
  calc A.card * d + 1 = Dynamics.coverDim (Dynamics.unitCubeCover (A.card * d)) :=
        (Dynamics.coverDim_unitCubeCover (A.card * d)).symm
    _ ≤ Dynamics.coverDim ((Dynamics.finsetCoverJoin G S 𝒰₀).image (ι ⁻¹' ·)) :=
        Dynamics.coverDim_mono_refinement hpre_open hpre_cov href
    _ ≤ Dynamics.coverDim (Dynamics.finsetCoverJoin G S 𝒰₀) :=
        Dynamics.coverDim_preimage_le hι_cont hjoin_open hjoin_cov

private lemma meanDim_subshift_ge_of_cube_slices {G : Type*} [Group G]
    (hG : TauCeti.HasFoelnerSets G) (d : ℕ) {Y : Set (G → Fin d → I)}
    (hY_inv : ∀ g : G, ∀ y ∈ Y, (Dynamics.shiftMulAction G (Fin d → I)).smul g y ∈ Y)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hslice : ∀ (F : Finset G) (ε γ : ℝ), 0 < ε → 0 < γ →
      ∃ (S A : Finset G), Group.IsFolnerInvariant F ε S ∧ A ⊆ S ∧
        (ρ - γ) * (S.card : ℝ) < (A.card : ℝ) * (d : ℝ) + 1 ∧
        ∀ w : A → Fin d → I,
          (fun g j ↦ let := Classical.decEq G
            if hg : g⁻¹ ∈ A then w ⟨g⁻¹, hg⟩ j else 0) ∈ Y) :
    let _ : MulAction G (G → Fin d → I) := Dynamics.shiftMulAction G (Fin d → I)
    ENNReal.ofReal ρ ≤ @meanDim G Y _ _ (invariantSubtypeAction hY_inv) := by
  classical
  let _ : MulAction G (G → Fin d → I) := Dynamics.shiftMulAction G (Fin d → I)
  let _ : MulAction G Y := invariantSubtypeAction hY_inv
  by_contra hlt; rw [not_le] at hlt
  obtain ⟨_, γ, hγ, hspec⟩ := (meanDim_lt_ofReal_iff hG hρ0).mp hlt
  let 𝒰₀ : Finset (Set Y) := (Dynamics.unitCubeCover d).image fun U ↦ {y : Y | y.val 1 ∈ U}
  have h𝒰₀o : ∀ U ∈ 𝒰₀, IsOpen U := fun U hU ↦ by
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hU
    exact (Dynamics.isOpen_mem_unitCubeCover hW).preimage
      ((continuous_apply 1).comp continuous_subtypeVal)
  have h𝒰₀c : (⋃ U ∈ 𝒰₀, U) = Set.univ := Set.eq_univ_of_forall fun y ↦ by
    obtain ⟨W, hW, hyW⟩ := Set.mem_iUnion₂.mp
      (Dynamics.iUnion_unitCubeCover_eq_univ d ▸ Set.mem_univ (y.val 1))
    exact Set.mem_iUnion₂.mpr ⟨{z | z.val 1 ∈ W}, Finset.mem_image_of_mem _ hW, hyW⟩
  obtain ⟨F, ε, hε, hF⟩ := hspec 𝒰₀ h𝒰₀o h𝒰₀c
  obtain ⟨S, A, hS_inv, hAS, hcard_lt, hcube⟩ := hslice F ε γ hε hγ
  obtain ⟨hSnemp, hinv⟩ := Group.isFolnerInvariant_iff.mp hS_inv
  have hlt_S := hF S hSnemp hinv
  have hge_S : (A.card : ℝ) * (d : ℝ) + 1 ≤
      (Dynamics.coverDim (Dynamics.finsetCoverJoin G S 𝒰₀) : ℝ) := by
    exact_mod_cast coverDim_finsetCoverJoin_cube_ge_of_subset d hY_inv S A hAS hcube
  linarith

/-- **Exact mean dimension of finite-dimensional cube full shifts**: for every infinite group $G$
admitting counting-measure Følner sets and every $d \in \mathbb{N}$,
$\mathrm{mdim}(G \curvearrowright ([0, 1]^d)^G) = d$. -/
theorem meanDim_shift_cube (G : Type*) [Group G] [Infinite G] (hG : TauCeti.HasFoelnerSets G)
    (d : ℕ) :
    @meanDim G (G → Fin d → I) _ _ (Dynamics.shiftMulAction G (Fin d → I)) = (d : ℝ≥0∞) := by
  classical
  let _ : MulAction G (G → Fin d → I) := Dynamics.shiftMulAction G (Fin d → I)
  let _ : ContinuousConstSMul G (G → Fin d → I) :=
    Dynamics.continuousConstSMul_shiftMulAction G (Fin d → I)
  refine le_antisymm (meanDim_shift_cube_le G d) ?_
  let _ : MulAction G (Set.univ : Set (G → Fin d → I)) :=
    invariantSubtypeAction (Y := Set.univ) (fun _ _ _ ↦ trivial)
  let _ : ContinuousConstSMul G (Set.univ : Set (G → Fin d → I)) :=
    ⟨fun g ↦ ((continuous_const_smul g).comp continuous_subtypeVal).subtype_mk _⟩
  rw [meanDim_congr_equivariant (Homeomorph.Set.univ (G → Fin d → I)).symm (fun _ _ ↦ rfl),
    ← ENNReal.ofReal_natCast]
  refine meanDim_subshift_ge_of_cube_slices hG d (fun _ _ _ ↦ trivial) (Nat.cast_nonneg d)
    fun F ε γ hε hγ ↦ ?_
  obtain ⟨S, hS_inv⟩ := Dynamics.exists_foelner_invariance_witness hG F hε
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_inv.nonempty.card_pos
  exact ⟨S, S, hS_inv, Subset.rfl, by nlinarith, fun _ ↦ trivial⟩

/-- **Exact mean dimension of the Hilbert-cube full shift**: for every infinite group $G$
admitting counting-measure Følner sets,
$\mathrm{mdim}(G \curvearrowright ([0, 1]^{\mathbb{N}})^G) = \infty$. -/
theorem meanDim_shift_hilbertCube (G : Type*) [Group G] [Infinite G]
    (hG : TauCeti.HasFoelnerSets G) :
    @meanDim G (G → ℕ → I) _ _ (Dynamics.shiftMulAction G (ℕ → I)) = ⊤ := by
  let _ : MulAction G (G → ℕ → I) := Dynamics.shiftMulAction G (ℕ → I)
  let _ : ContinuousConstSMul G (G → ℕ → I) :=
    Dynamics.continuousConstSMul_shiftMulAction G (ℕ → I)
  refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_)
  obtain ⟨d, hd⟩ := exists_nat_gt r.toReal
  have hr_le_d : r ≤ (d : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hr.ne, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hd.le
  refine hr_le_d.trans ?_
  let Y : Set (G → ℕ → I) := {x | ∀ g : G, ∀ n : ℕ, d ≤ n → x g n = 0}
  have hY_closed : IsClosed Y := by
    rw [show Y = ⋂ g : G, ⋂ n : ℕ, ⋂ _ : d ≤ n, {x : G → ℕ → I | x g n = 0} by ext x; simp [Y]]
    exact isClosed_iInter fun g ↦ isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      isClosed_eq ((continuous_apply n).comp (continuous_apply g)) continuous_const
  have hY_inv : ∀ g : G, ∀ y ∈ Y, g • y ∈ Y := fun g y hy h n hn ↦ hy (g⁻¹ * h) n hn
  let _ : MulAction G (G → Fin d → I) := Dynamics.shiftMulAction G (Fin d → I)
  let _ : ContinuousConstSMul G (G → Fin d → I) :=
    Dynamics.continuousConstSMul_shiftMulAction G (Fin d → I)
  let _ : MulAction G Y := invariantSubtypeAction hY_inv
  let _ : ContinuousConstSMul G Y :=
    ⟨fun g ↦ ((continuous_const_smul g).comp continuous_subtypeVal).subtype_mk _⟩
  let e : (G → Fin d → I) ≃ₜ Y :=
    { toFun := fun x ↦ ⟨fun g n ↦ if hn : n < d then x g ⟨n, hn⟩ else 0,
        fun g n hn ↦ dite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr hn hlt).elim⟩
      invFun := fun y g j ↦ y.val g j.val
      left_inv := fun x ↦ funext fun g ↦ funext fun j ↦ by simp [j.isLt]
      right_inv := fun y ↦ Subtype.ext <| funext fun g ↦ funext fun n ↦ by
        by_cases hn : n < d
        · simp [hn]
        · simp only [hn, ↓reduceDIte]; exact (y.property g n (not_lt.mp hn)).symm
      continuous_toFun := (continuous_pi fun g ↦ continuous_pi fun n ↦ by
        by_cases hn : n < d
        · simp only [hn, ↓reduceDIte]
          exact (continuous_apply (⟨n, hn⟩ : Fin d)).comp (continuous_apply g)
        · simp only [hn, ↓reduceDIte]; exact continuous_const).subtype_mk _
      continuous_invFun := continuous_pi fun g ↦ continuous_pi fun j ↦
        (continuous_apply j.val).comp ((continuous_apply g).comp continuous_subtypeVal) }
  have he : ∀ g : G, ∀ x : G → Fin d → I, e (g • x) = g • e x := fun _ _ ↦
    Subtype.ext <| funext fun _ ↦ funext fun _ ↦ rfl
  calc (d : ℝ≥0∞) = @meanDim G (G → Fin d → I) _ _ (Dynamics.shiftMulAction G (Fin d → I)) :=
        (meanDim_shift_cube G hG d).symm
    _ = meanDim G Y := meanDim_congr_equivariant e he
    _ ≤ meanDim G (G → ℕ → I) := meanDim_le_of_isClosed_invariant hY_closed hY_inv

private lemma hasFoelnerSets_multiplicative_intPow (k : ℕ) :
    TauCeti.HasFoelnerSets (Multiplicative (Fin k → ℤ)) := by
  let _ : TopologicalSpace (Multiplicative (Fin k → ℤ)) := ⊥
  have : DiscreteTopology (Multiplicative (Fin k → ℤ)) := ⟨rfl⟩
  have : IsTopologicalGroup (Multiplicative (Fin k → ℤ)) := ⟨⟩
  exact TauCeti.Amenable.hasFoelnerSets

/-- Exact mean dimension of the $\mathbb{Z}$-full shift on $([0, 1]^d)^{\mathbb{Z}}$. -/
theorem meanDim_shift_int_cube (d : ℕ) :
    @meanDim (Multiplicative ℤ) (Multiplicative ℤ → Fin d → I) _ _
      (Dynamics.shiftMulAction (Multiplicative ℤ) (Fin d → I)) = (d : ℝ≥0∞) :=
  meanDim_shift_cube (Multiplicative ℤ) TauCeti.hasFoelnerSets_multiplicative_int d

/-- Exact mean dimension of the $\mathbb{Z}$-full shift on $([0, 1]^{\mathbb{N}})^{\mathbb{Z}}$. -/
theorem meanDim_shift_int_hilbertCube :
    @meanDim (Multiplicative ℤ) (Multiplicative ℤ → ℕ → I) _ _
      (Dynamics.shiftMulAction (Multiplicative ℤ) (ℕ → I)) = ⊤ :=
  meanDim_shift_hilbertCube (Multiplicative ℤ) TauCeti.hasFoelnerSets_multiplicative_int

/-- Exact mean dimension of the $\mathbb{Z}^k$-full shift on $([0, 1]^d)^{\mathbb{Z}^k}$ for
every $k \ge 1$ and $d \in \mathbb{N}$. -/
theorem meanDim_shift_intPow_cube {k : ℕ} (hk : 0 < k) (d : ℕ) :
    @meanDim (Multiplicative (Fin k → ℤ)) (Multiplicative (Fin k → ℤ) → Fin d → I) _ _
      (Dynamics.shiftMulAction (Multiplicative (Fin k → ℤ)) (Fin d → I)) = (d : ℝ≥0∞) := by
  have : Infinite (Multiplicative (Fin k → ℤ)) :=
    Infinite.of_injective (fun z : ℤ ↦ Multiplicative.ofAdd (fun _ : Fin k ↦ z))
      fun _ _ h ↦ congr_fun (Multiplicative.ofAdd.injective h) ⟨0, hk⟩
  exact meanDim_shift_cube (Multiplicative (Fin k → ℤ))
    (hasFoelnerSets_multiplicative_intPow k) d

end CubeFullShifts

end MulAction
