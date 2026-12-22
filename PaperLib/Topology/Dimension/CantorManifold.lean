module

public import PaperLib.Topology.Dimension.NowhereDense

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.SphereExtension
import PaperLib.Topology.Dimension.TotallyNormal
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Geometry.Euclidean.Inversion
import TauCeti.Geometry.Manifold.Connected

/-!
# Cantor-Manifold Non-Separation and Frontier Multiplicity

Mazurkiewicz–Urysohn–Hurewicz–Wallman non-separation for $\mathbb{R}^n$, Euclidean balls, and
Hausdorff topological $n$-manifolds, plus frontier dichotomy, infinite frontier preimage
multiplicity, codimension-one manifold slices, and codimension sharpness witnesses.

## Main declarations

- `not_hasCoveringDimLT_frontier_of_isBounded_isOpen`,
  `isPathConnected_compl_of_isClosed_hasCoveringDimLT`,
  `isPathConnected_ball_diff_of_countable_isClosed`.
- `ChartedSpace.isPathConnected_open_diff_of_countable_isCompact`,
  `ChartedSpace.isPathConnected_open_diff_of_isClosed_hasCoveringDimLT`,
  `ChartedSpace.eq_empty_or_diff_closure_eq_empty_of_frontier_subset`,
  `ChartedSpace.infinite_preimage_frontier`,
  `ChartedSpace.exists_seq_isCompact_hasCoveringDimLT_of_codim_slices`,
  `ChartedSpace.exists_seq_isCompact_hasCoveringDimLT_of_codim_one_slices`,
  `ChartedSpace.isPathConnected_open_diff_of_codim_one_slices`,
  `ChartedSpace.eq_empty_or_diff_closure_eq_empty_of_codim_one_slices`,
  `coordLineTwo`, `coordLineThree`, `not_hasCoveringDimLT_unitSquare`.
-/

public section
open Function Set Filter Metric Topology TopologicalSpace
section PrivateHelpers
private def preimageHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (S : Set Y) : ↥(e ⁻¹' S) ≃ₜ S where
  toFun x := ⟨e x.val, x.property⟩; invFun y := ⟨e.symm y.val, by simp [y.property]⟩
  left_inv x := Subtype.ext (e.left_inv x.val); right_inv y := Subtype.ext (e.right_inv y.val)
  continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _

private lemma hasCoveringDimLT_of_isClosed_subset_countable_isClosed {X : Type*}
    [TopologicalSpace X] [NormalSpace X] {S : Set X} (hS : IsClosed S) {ι : Type*} [Countable ι]
    {F : ι → Set X} (hF_closed : ∀ i, IsClosed (F i)) {m : ℕ}
    (hF_dim : ∀ i, HasCoveringDimLT (F i) m) (hsub : S ⊆ ⋃ i, F i) : HasCoveringDimLT S m :=
  let _ : NormalSpace S := hS.isClosedEmbedding_subtypeVal.normalSpace
  hasCoveringDimLT_of_countable_isClosed_cover (F := fun i ↦ (Subtype.val : S → X) ⁻¹' F i)
    (fun i ↦ (hF_closed i).preimage continuous_subtypeVal)
    (eq_univ_of_forall fun x ↦ by
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hsub x.property)
      exact mem_iUnion.mpr ⟨i, hxi⟩)
    fun i ↦ ((Set.subtypeInterHomeomorph S (F i)).hasCoveringDimLT m).mpr
      ((hS.inter (hF_closed i)).hasCoveringDimLT_of_subset inter_subset_right (hF_dim i))

private noncomputable def homeomorphBall {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) : EuclideanSpace ℝ (Fin n) ≃ₜ ball x₀ r :=
  Homeomorph.unitBall.trans
    { toFun := fun u ↦ ⟨x₀ + r • u.val, by
        rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp u.property)⟩
      invFun := fun y ↦ ⟨r⁻¹ • (y.val - x₀), by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          ← dist_eq_norm]; exact (inv_mul_lt_iff₀ hr).mpr (by linarith [mem_ball.mp y.property])⟩
      left_inv := fun u ↦ Subtype.ext <| by
        dsimp only; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      right_inv := fun y ↦ Subtype.ext <| by
        dsimp only; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
      continuous_toFun := (continuous_const.add (continuous_subtypeVal.const_smul r)).subtype_mk _
      continuous_invFun :=
        ((continuous_subtypeVal.sub continuous_const).const_smul r⁻¹).subtype_mk _ }

private lemma inter_frontier_nonempty_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {t s : Set X} (ht : IsPreconnected t) (h₁ : (t ∩ s).Nonempty) (h₂ : (t ∩ sᶜ).Nonempty) :
    (t ∩ frontier s).Nonempty := by
  by_contra h
  have hnot : ∀ x ∈ t, x ∉ frontier s := fun x hxt hxf ↦ h ⟨x, hxt, hxf⟩
  obtain ⟨x, hxt, hxs⟩ := h₁
  obtain ⟨y, hyt, hyns⟩ := h₂
  have hx_int : x ∈ interior s :=
    Classical.byContradiction fun hxni ↦ hnot x hxt ⟨subset_closure hxs, hxni⟩
  have hy_ncl : y ∈ (closure s)ᶜ :=
    fun hycl ↦ hnot y hyt ⟨hycl, fun hyi ↦ hyns (interior_subset hyi)⟩
  have hcov : t ⊆ interior s ∪ (closure s)ᶜ := fun z hzt ↦
    (em (z ∈ closure s)).imp
      (fun hz ↦ Classical.byContradiction fun hzni ↦ hnot z hzt ⟨hz, hzni⟩) id
  obtain ⟨z, -, hz_int, hz_ncl⟩ := ht (interior s) (closure s)ᶜ isOpen_interior
    isClosed_closure.isOpen_compl hcov ⟨x, hxt, hx_int⟩ ⟨y, hyt, hy_ncl⟩
  exact hz_ncl (subset_closure (interior_subset hz_int))
end PrivateHelpers
section BoundedOpenFrontierObstruction
private lemma unitNormalize_mem_sphere {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ‖v‖⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- **Bounded open frontier dimension obstruction**: for $1 \le n$, the frontier $\partial V$ of
every nonempty bounded open subset $V \subseteq \mathbb{R}^n$ does not satisfy
`HasCoveringDimLT (frontier V) (n - 1)`. -/
theorem not_hasCoveringDimLT_frontier_of_isBounded_isOpen {n : ℕ} (hn : 1 ≤ n)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV_ne : V.Nonempty) (hV_bdd : Bornology.IsBounded V)
    (hV_open : IsOpen V) : ¬ HasCoveringDimLT (frontier V) (n - 1) := fun hdim ↦ by
  classical
  obtain ⟨p, hpV⟩ := hV_ne
  have hfr_notV {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier V) : x ∉ V :=
    (hV_open.frontier_eq ▸ hx : x ∈ closure V \ V).2
  have hne_p {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ V) : x - p ≠ 0 :=
    sub_ne_zero.mpr fun hxp ↦ hx (hxp ▸ hpV)
  have hfr_comp := Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (hV_bdd.closure.subset frontier_subset_closure)
  let f : frontier V → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun x ↦
    ⟨‖x.val - p‖⁻¹ • (x.val - p), unitNormalize_mem_sphere (hne_p (hfr_notV x.property))⟩
  have hf_cont : Continuous f := ((((continuous_subtypeVal.sub continuous_const).norm.inv₀ fun x ↦
    norm_ne_zero_iff.mpr (hne_p (hfr_notV x.property))).smul
    (continuous_subtypeVal.sub continuous_const)).subtype_mk _)
  obtain ⟨g, hg_cont, hg_eq⟩ := hdim.exists_continuous_sphere_extension_of_isCompact
    isClosed_frontier hfr_comp (Nat.sub_lt hn zero_lt_one) hf_cont
  let G : EuclideanSpace ℝ (Fin n) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun x ↦
    if hx : x ∈ V then g x else ⟨‖x - p‖⁻¹ • (x - p), unitNormalize_mem_sphere (hne_p hx)⟩
  have hG_cl : ContinuousOn G (closure V) := hg_cont.continuousOn.congr fun x hx ↦
    if hxV : x ∈ V then dite_eq_left hxV else
      (dite_eq_right hxV).trans (hg_eq ⟨x, hV_open.frontier_eq.symm ▸ ⟨hx, hxV⟩⟩).symm
  have hρ_sub : Continuous fun x : (Vᶜ : Set (EuclideanSpace ℝ (Fin n))) ↦
      (⟨‖x.val - p‖⁻¹ • (x.val - p), unitNormalize_mem_sphere (hne_p x.property)⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ((((continuous_subtypeVal.sub continuous_const).norm.inv₀ fun x ↦
      norm_ne_zero_iff.mpr (hne_p x.property)).smul
      (continuous_subtypeVal.sub continuous_const)).subtype_mk _)
  have hG_compl : ContinuousOn G Vᶜ := continuousOn_iff_continuous_domRestrict.mpr <|
    hρ_sub.congr fun x ↦ (dite_eq_right (t := fun _ : x.val ∈ V ↦ g x.val)
      (e := fun h ↦ ⟨‖x.val - p‖⁻¹ • (x.val -
          p), unitNormalize_mem_sphere (hne_p h)⟩) x.property).symm
  have huniv_eq : (univ : Set (EuclideanSpace ℝ (Fin n))) = closure V ∪ Vᶜ :=
    (eq_univ_of_forall fun x ↦ (em (x ∈ V)).imp (fun h ↦ subset_closure h) id).symm
  have hG_cont : Continuous G := continuousOn_univ.mp <|
    huniv_eq ▸ hG_cl.union_of_isClosed hG_compl isClosed_closure hV_open.isClosed_compl
  obtain ⟨R₀, hR₀⟩ := hV_bdd.closure.subset_ball p
  let R : ℝ := max R₀ 1; have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  refine not_exists_continuous_retraction_closedBall_sphere n
    ⟨fun u ↦ G (p + R • u), (hG_cont.comp (continuous_const.add
      (continuous_id.const_smul R))).continuousOn, fun u ↦ ?_⟩
  have hu_norm : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hnotV : p + R • u.val ∉ V := fun hmem ↦ by
    have hlt := (mem_ball.mp (hR₀ (subset_closure hmem))).trans_le (le_max_left R₀ 1)
    rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hR_pos.le, hu_norm, mul_one] at hlt
    exact lt_irrefl R hlt
  dsimp only [G]; rw [dite_eq_right hnotV]; exact Subtype.ext <| by
    dsimp only; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR_pos.le, hu_norm, mul_one,
      smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]

/-- Guard-free `m + 1` form of `not_hasCoveringDimLT_frontier_of_isBounded_isOpen`. -/
theorem not_hasCoveringDimLT_frontier_of_isBounded_isOpen_succ {m : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hV_ne : V.Nonempty)
    (hV_bdd : Bornology.IsBounded V) (hV_open : IsOpen V) : ¬ HasCoveringDimLT (frontier V) m :=
  not_hasCoveringDimLT_frontier_of_isBounded_isOpen (Nat.le_add_left 1 m) hV_ne hV_bdd hV_open
end BoundedOpenFrontierObstruction
section EuclideanNonSeparation
private def invPull {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ hz : z ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
    (TauCeti.inversionHomeomorph (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero ⟨z, hz⟩ :
      EuclideanSpace ℝ (Fin n)) ∈ S}

private lemma isOpen_invPull {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S) :
    IsOpen (invPull S) := by
  let ι := TauCeti.inversionHomeomorph (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero
  have heq : invPull S = (Subtype.val : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) → _) ''
      (ι ⁻¹' (Subtype.val ⁻¹' S)) :=
    Set.ext fun z ↦ ⟨fun ⟨hz, hmem⟩ ↦ ⟨⟨z, hz⟩, hmem, rfl⟩,
      fun ⟨⟨_, hy⟩, hmem, hyz⟩ ↦ hyz ▸ ⟨hy, hmem⟩⟩
  exact heq ▸ isClosed_singleton.isOpen_compl.isOpenMap_subtypeVal _
    ((hS.preimage continuous_subtypeVal).preimage ι.continuous)

/-- **Mazurkiewicz–Hurewicz–Wallman non-separation on $\mathbb{R}^n$** (path-connectedness): for
every $n \in \mathbb{N}$ and closed $C \subseteq \mathbb{R}^n$ with `HasCoveringDimLT C (n - 1)`
($n - 1 = 0$ for $n \le 1$), $\mathbb{R}^n \setminus C$ is path-connected. -/
theorem isPathConnected_compl_of_isClosed_hasCoveringDimLT {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsClosed C) (hdim : HasCoveringDimLT C (n - 1)) :
    IsPathConnected (Cᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
  rcases le_or_gt n 1 with hn | hn
  · have hEmpty : IsEmpty C := hasCoveringDimLT_zero_iff.mp ((by omega : n - 1 = 0) ▸ hdim)
    rw [eq_empty_iff_forall_notMem.mpr fun x hx ↦ hEmpty.false ⟨x, hx⟩, compl_empty]
    exact isPathConnected_univ
  · refine hC.isOpen_compl.isConnected_iff_isPathConnected.mp ⟨?_, ?_⟩
    · have hint : interior C = ∅ := interior_eq_empty_of_hasCoveringDimLT (hdim.mono (by omega))
      exact nonempty_compl.mpr fun hCu ↦
        univ_nonempty.ne_empty (by rwa [hCu, interior_univ] at hint)
    · intro U₁ U₂ hU₁ hU₂ hcov hne₁ hne₂; by_contra hnot
      have hdisj_eq : Cᶜ ∩ (U₁ ∩ U₂) = ∅ := not_nonempty_iff_eq_empty.mp hnot
      let W₁ := Cᶜ ∩ U₁; let W₂ := Cᶜ ∩ U₂
      have hW₁_open : IsOpen W₁ := hC.isOpen_compl.inter hU₁
      have hW₂_open : IsOpen W₂ := hC.isOpen_compl.inter hU₂
      have hW_disj : Disjoint W₁ W₂ := Set.disjoint_iff_inter_eq_empty.mpr <|
        eq_empty_of_forall_notMem fun x ⟨⟨hxC, hx₁⟩, ⟨_, hx₂⟩⟩ ↦
          (hdisj_eq ▸ ⟨hxC, hx₁, hx₂⟩ : x ∈ (∅ : Set _))
      obtain ⟨x₂, hx₂⟩ := hne₂; obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW₂_open x₂ hx₂
      let a : ℝ := δ / 3; have ha_pos : 0 < a := by dsimp [a]; positivity
      let τ := (Homeomorph.smulOfNeZero a ha_pos.ne').trans (Homeomorph.addLeft x₂)
      let C' := τ ⁻¹' C; let W₁' := τ ⁻¹' W₁; let W₂' := τ ⁻¹' W₂
      have hC' : IsClosed C' := hC.preimage τ.continuous
      have hC'_dim : HasCoveringDimLT C' (n - 1) :=
        ((preimageHomeomorph τ C).hasCoveringDimLT (n - 1)).mpr hdim
      have hW'disj : Disjoint W₁' W₂' := hW_disj.preimage τ
      have hball_W₂' : closedBall (0 : EuclideanSpace ℝ (Fin n)) 2 ⊆ W₂' := fun y hy ↦ by
        refine hδ_sub (mem_ball.mpr ?_); change dist (x₂ + a • y) x₂ < δ
        rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg ha_pos.le]
        have hmul := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) ha_pos.le
        dsimp [a] at hmul ⊢; linarith
      have h0_W₂' : (0 : EuclideanSpace ℝ (Fin n)) ∈ W₂' :=
        hball_W₂' (mem_closedBall_self (by norm_num))
      let ι := TauCeti.inversionHomeomorph (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero
      have hι_inv (x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) : ι (ι x) = x := by
        apply Subtype.ext
        rw [TauCeti.coe_inversionHomeomorph_apply, TauCeti.coe_inversionHomeomorph_apply]
        exact EuclideanGeometry.inversion_inversion 0 one_ne_zero x.val
      have hι_norm (x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) :
          ‖(ι x : EuclideanSpace ℝ (Fin n))‖ = ‖(x : EuclideanSpace ℝ (Fin n))‖⁻¹ := by
        rw [TauCeti.coe_inversionHomeomorph_apply, ← dist_zero_right,
          EuclideanGeometry.dist_inversion_center, dist_zero_right, one_pow, one_div]
      let V : Set (EuclideanSpace ℝ (Fin n)) := invPull W₁'
      have hV_open : IsOpen V := isOpen_invPull (hW₁_open.preimage τ.continuous)
      obtain ⟨x₁, hx₁⟩ := hne₁
      have hx₁_W₁' : τ.symm x₁ ∈ W₁' := by change τ (τ.symm x₁) ∈ W₁; rwa [τ.apply_symm_apply]
      have hx₁_ne0 : τ.symm x₁ ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
        mem_compl_singleton_iff.mpr fun h0 ↦ Set.disjoint_left.mp hW'disj hx₁_W₁' (h0 ▸ h0_W₂')
      have hV_ne : V.Nonempty := by
        let q := ι ⟨τ.symm x₁, hx₁_ne0⟩
        exact ⟨q.val, q.property, by rw [Subtype.coe_eta, hι_inv]; exact hx₁_W₁'⟩
      have hV_bdd : Bornology.IsBounded V := isBounded_ball.subset fun z ⟨hz0, hz₁⟩ ↦ by
        have hgt : 2 < ‖(ι ⟨z, hz0⟩ : EuclideanSpace ℝ (Fin n))‖ :=
          not_le.mp <| mem_closedBall_zero_iff.not.mp fun hmem ↦
            Set.disjoint_left.mp hW'disj hz₁ (hball_W₂' hmem)
        rw [hι_norm] at hgt
        exact mem_ball_zero_iff.mpr
          ((lt_inv_comm₀ (norm_pos_iff.mpr (mem_compl_singleton_iff.mp hz0)) zero_lt_two).mpr hgt)
      have hfr_sub : frontier V ⊆ {0} ∪ invPull C' := fun x hx ↦
        if hx0 : x = 0 then Or.inl hx0 else Or.inr ⟨mem_compl_singleton_iff.mpr hx0, by
          by_contra hyC'; rcases hcov hyC' with hyU₁ | hyU₂
          · exact (hV_open.frontier_eq ▸ hx : x ∈ closure V \ V).2
              ⟨mem_compl_singleton_iff.mpr hx0, hyC', hyU₁⟩
          · obtain ⟨_, ⟨_, hz₂⟩, ⟨_, hz₁⟩⟩ := mem_closure_iff.mp hx.1 (invPull W₂')
              (isOpen_invPull (hW₂_open.preimage τ.continuous))
              ⟨mem_compl_singleton_iff.mpr hx0, hyC', hyU₂⟩
            exact Set.disjoint_left.mp hW'disj hz₁ hz₂⟩
      let A (N : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := C' ∩ closedBall 0 ((N : ℝ) + 1)
      let B (N : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := invPull (A N)
      have hB_prop (N : ℕ) : IsClosed (B N) ∧ HasCoveringDimLT (B N) (n - 1) := by
        have hAN_closed : IsClosed (A N) := hC'.inter isClosed_closedBall
        have : CompactSpace (A N) :=
          isCompact_iff_compactSpace.mp ((isCompact_closedBall _ _).inter_left hC')
        have hAN_ne0 (y : A N) : y.val ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
          mem_compl_singleton_iff.mpr fun h0 ↦ h0_W₂'.1 (h0 ▸ y.property.1)
        let φ : A N → EuclideanSpace ℝ (Fin n) := fun y ↦
          (ι ⟨y.val, hAN_ne0 y⟩ : EuclideanSpace ℝ (Fin n))
        have hφ_emb : IsClosedEmbedding φ :=
          (continuous_subtypeVal.comp (ι.continuous.comp
            (continuous_subtypeVal.subtype_mk hAN_ne0))).isClosedEmbedding fun _ _ heq ↦
              Subtype.ext (Subtype.mk.inj (ι.injective (Subtype.ext heq)))
        have hrange : range φ = B N := Set.ext fun z ↦
          ⟨fun ⟨y, hyz⟩ ↦ hyz ▸ ⟨(ι ⟨y.val, hAN_ne0 y⟩).property, by
              rw [Subtype.coe_eta, hι_inv]; exact y.property⟩,
            fun ⟨hz0, hzA⟩ ↦ ⟨⟨(ι ⟨z, hz0⟩).val, hzA⟩, by
              dsimp only [φ]; rw [Subtype.coe_eta]
              exact congr_arg Subtype.val (hι_inv ⟨z, hz0⟩)⟩⟩
        exact hrange ▸ ⟨hφ_emb.isClosed_range,
          (hφ_emb.isEmbedding.toHomeomorph.hasCoveringDimLT (n - 1)).mp
            (hAN_closed.hasCoveringDimLT_of_subset inter_subset_left hC'_dim)⟩
      have h0_dim : HasCoveringDimLT ({0} : Set (EuclideanSpace ℝ (Fin n))) (n - 1) :=
        HasCoveringDimLT.mono (by omega)
          (hasCoveringDimLE_zero_of_subsingleton ({0} : Set (EuclideanSpace ℝ (Fin n))))
      exact not_hasCoveringDimLT_frontier_of_isBounded_isOpen (by omega) hV_ne hV_bdd hV_open <|
        hasCoveringDimLT_of_isClosed_subset_countable_isClosed isClosed_frontier
          (F := Option.elim' {0} B) (Option.forall.mpr ⟨isClosed_singleton, fun N ↦ (hB_prop N).1⟩)
          (Option.forall.mpr ⟨h0_dim, fun N ↦ (hB_prop N).2⟩) fun x hx ↦ by
            rcases hfr_sub hx with rfl | ⟨hx0, hxC'⟩
            · exact mem_iUnion.mpr ⟨none, rfl⟩
            · obtain ⟨N, hN⟩ := exists_nat_gt ‖(ι ⟨x, hx0⟩ : EuclideanSpace ℝ (Fin n))‖
              exact mem_iUnion.mpr ⟨some N, hx0, hxC', mem_closedBall_zero_iff.mpr
                (hN.le.trans (by linarith))⟩

/-- **Mazurkiewicz–Hurewicz–Wallman non-separation on $\mathbb{R}^n$** (connectedness). -/
theorem isConnected_compl_of_isClosed_hasCoveringDimLT {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsClosed C) (hdim : HasCoveringDimLT C (n - 1)) :
    IsConnected (Cᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
  (isPathConnected_compl_of_isClosed_hasCoveringDimLT hC hdim).isConnected

/-- **Mazurkiewicz–Hurewicz–Wallman non-separation on $\mathbb{R}^n$** (nonemptiness). -/
theorem nonempty_compl_of_isClosed_hasCoveringDimLT {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsClosed C) (hdim : HasCoveringDimLT C (n - 1)) :
    (Cᶜ : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
  (isPathConnected_compl_of_isClosed_hasCoveringDimLT hC hdim).nonempty

/-- Guard-free `m + 1` form of `isPathConnected_compl_of_isClosed_hasCoveringDimLT`. -/
theorem isPathConnected_compl_of_isClosed_hasCoveringDimLT_succ {m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hC : IsClosed C) (hdim : HasCoveringDimLT C m) :
    IsPathConnected (Cᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
  isPathConnected_compl_of_isClosed_hasCoveringDimLT hC hdim

/-- **Euclidean ball Cantor-manifold non-separation** (path-connectedness): for $x_0 \in
\mathbb{R}^n$, $r > 0$, and $C \subseteq \mathbb{R}^n$ relatively closed in $B(x_0, r)$ with
$B(x_0, r) \cap C \subseteq \bigcup_i K_i$ for countably many closed $K_i$ satisfying
`HasCoveringDimLT (K i) (n - 1)`, $B(x_0, r) \setminus C$ is path-connected. -/
theorem isPathConnected_ball_diff_of_countable_isClosed {n : ℕ} {ι : Type*} [Countable ι]
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_rel : IsClosed ((Subtype.val : ball x₀ r → EuclideanSpace ℝ (Fin n)) ⁻¹' C))
    {K : ι → Set (EuclideanSpace ℝ (Fin n))} (hK_closed : ∀ i, IsClosed (K i))
    (hK_dim : ∀ i, HasCoveringDimLT (K i) (n - 1)) (hcov : ball x₀ r ∩ C ⊆ ⋃ i, K i) :
    IsPathConnected (ball x₀ r \ C) := by
  let e := homeomorphBall x₀ hr; obtain ⟨F, hF_closed, hFC⟩ := isClosed_induced_iff.mp hC_rel
  let C' := e ⁻¹' ((Subtype.val : ball x₀ r → EuclideanSpace ℝ (Fin n)) ⁻¹' C)
  have hC'_closed : IsClosed C' := hC_rel.preimage e.continuous
  let rN (N : ℕ) : ℝ := (1 - ((N : ℝ) + 2)⁻¹) * r
  have hrN_lt (N : ℕ) : rN N < r :=
    mul_lt_of_lt_one_left hr (sub_lt_self 1 (inv_pos.mpr (by positivity)))
  let M (q : ℕ × ι) : Set (EuclideanSpace ℝ (Fin n)) := (closedBall x₀ (rN q.1) ∩ F) ∩ K q.2
  have hM_closed (q : ℕ × ι) : IsClosed (M q) :=
    (isClosed_closedBall.inter hF_closed).inter (hK_closed q.2)
  let P (q : ℕ × ι) := e ⁻¹' ((Subtype.val : ball x₀ r → EuclideanSpace ℝ (Fin n)) ⁻¹' M q)
  have hP_closed (q : ℕ × ι) : IsClosed (P q) :=
    ((hM_closed q).preimage continuous_subtypeVal).preimage e.continuous
  have hP_dim (q : ℕ × ι) : HasCoveringDimLT (P q) (n - 1) := by
    have heq : ball x₀ r ∩ M q = M q := inter_eq_self_of_subset_right
      fun _ hy ↦ closedBall_subset_ball (hrN_lt q.1) hy.1.1
    let φ : ↥(P q) ≃ₜ ↥(M q) := (preimageHomeomorph e _).trans
      ((Set.subtypeInterHomeomorph (ball x₀ r) (M q)).trans (Homeomorph.setCongr heq))
    exact (φ.hasCoveringDimLT (n - 1)).mpr
      ((hM_closed q).hasCoveringDimLT_of_subset inter_subset_right (hK_dim q.2))
  have hC'_dim : HasCoveringDimLT C' (n - 1) :=
    hasCoveringDimLT_of_isClosed_subset_countable_isClosed hC'_closed hP_closed hP_dim fun u hu ↦ by
      have huF : (e u).val ∈ F := (Set.ext_iff.mp hFC (e u)).mpr hu
      obtain ⟨i, hui⟩ := mem_iUnion.mp (hcov ⟨(e u).property, hu⟩)
      have hpos : 0 < 1 - dist (e u).val x₀ / r :=
        sub_pos.mpr ((div_lt_one hr).mpr (mem_ball.mp (e u).property))
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - dist (e u).val x₀ / r))
      have hgt : (1 - dist (e u).val x₀ / r)⁻¹ < (N : ℝ) + 2 := by rw [← one_div]; linarith
      have hN2 := ((inv_lt_comm₀ hpos (by positivity)).mp hgt).le
      have hdist : dist (e u).val x₀ ≤ rN N := by
        have := mul_le_mul_of_nonneg_right hN2 hr.le
        have hdiv : (1 - dist (e u).val x₀ / r) * r = r - dist (e u).val x₀ := by
          rw [sub_mul, one_mul, div_mul_cancel₀ _ hr.ne']
        dsimp [rN]; linarith
      exact mem_iUnion.mpr ⟨(N, i), ⟨mem_closedBall.mpr hdist, huF⟩, hui⟩
  have himg : ball x₀ r \ C = (fun u ↦ (e u : EuclideanSpace ℝ (Fin n))) '' C'ᶜ := Set.ext fun y ↦
    ⟨fun ⟨hy_b, hyC⟩ ↦ ⟨e.symm ⟨y, hy_b⟩,
      by change (e (e.symm ⟨y, hy_b⟩)).val ∉ C; rwa [e.apply_symm_apply],
      by change (e (e.symm ⟨y, hy_b⟩)).val = y; rw [e.apply_symm_apply]⟩,
    fun ⟨u, huC', huy⟩ ↦ huy ▸ ⟨(e u).property, huC'⟩⟩
  exact himg ▸ (isPathConnected_compl_of_isClosed_hasCoveringDimLT hC'_closed hC'_dim).image
    (continuous_subtypeVal.comp e.continuous)

/-- **Euclidean ball Cantor-manifold non-separation** (connectedness). -/
theorem isConnected_ball_diff_of_countable_isClosed {n : ℕ} {ι : Type*} [Countable ι]
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_rel : IsClosed ((Subtype.val : ball x₀ r → EuclideanSpace ℝ (Fin n)) ⁻¹' C))
    {K : ι → Set (EuclideanSpace ℝ (Fin n))} (hK_closed : ∀ i, IsClosed (K i))
    (hK_dim : ∀ i, HasCoveringDimLT (K i) (n - 1)) (hcov : ball x₀ r ∩ C ⊆ ⋃ i, K i) :
    IsConnected (ball x₀ r \ C) :=
  (isPathConnected_ball_diff_of_countable_isClosed x₀ hr hC_rel hK_closed hK_dim hcov).isConnected

/-- **Euclidean ball Cantor-manifold non-separation** (nonemptiness). -/
theorem nonempty_ball_diff_of_countable_isClosed {n : ℕ} {ι : Type*} [Countable ι]
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_rel : IsClosed ((Subtype.val : ball x₀ r → EuclideanSpace ℝ (Fin n)) ⁻¹' C))
    {K : ι → Set (EuclideanSpace ℝ (Fin n))} (hK_closed : ∀ i, IsClosed (K i))
    (hK_dim : ∀ i, HasCoveringDimLT (K i) (n - 1)) (hcov : ball x₀ r ∩ C ⊆ ⋃ i, K i) :
    (ball x₀ r \ C).Nonempty :=
  (isPathConnected_ball_diff_of_countable_isClosed x₀ hr hC_rel hK_closed hK_dim hcov).nonempty
end EuclideanNonSeparation
section ManifoldCantorAndFrontier
namespace ChartedSpace
section HausdorffManifold
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
/-- **Manifold Cantor-manifold non-separation** (path-connectedness, countable compact cover form):
for connected open $U \subseteq M$ on a Hausdorff $n$-manifold and $C$ relatively closed in $U$ with
$U \cap C \subseteq \bigcup_i K_i$ for countably many compact $K_i$ satisfying
`HasCoveringDimLT (K i) (n - 1)`, $U \setminus C$ is path-connected. -/
theorem isPathConnected_open_diff_of_countable_isCompact {ι : Type*} [Countable ι] {U C : Set M}
    (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hC_rel : IsClosed ((Subtype.val : U → M) ⁻¹' C)) {K : ι → Set M}
    (hK_comp : ∀ i, IsCompact (K i)) (hK_dim : ∀ i, HasCoveringDimLT (K i) (n - 1))
    (hcov : U ∩ C ⊆ ⋃ i, K i) : IsPathConnected (U \ C) := by
  obtain ⟨F, hF_closed, hFC⟩ := isClosed_induced_iff.mp hC_rel
  have hloc : ∀ {W : Set M}, IsOpen W → W ⊆ U → ∀ x ∈ W,
      ∃ B : Set M, IsOpen B ∧ x ∈ B ∧ B ⊆ W ∧ IsPathConnected (B \ C) :=
    fun {W} hWo hWU x hxW ↦ by
      let e := chartAt (EuclideanSpace ℝ (Fin n)) x
      obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp
        (e.isOpen_inter_preimage_symm hWo) (e x)
        ⟨mem_chart_target _ x, by simpa [e, e.left_inv (mem_chart_source _ x)] using hxW⟩
      let r : ℝ := R / 2; have hr_pos : 0 < r := half_pos hR_pos
      have hBcl : closedBall (e x) r ⊆ e.target ∩ e.symm ⁻¹' W :=
        (closedBall_subset_ball (half_lt_self hR_pos)).trans hR_sub
      have hBcl_tgt : closedBall (e x) r ⊆ e.target := fun z hz ↦ (hBcl hz).1
      have hrel_chart : IsClosed
          ((Subtype.val : ball (e x) r → EuclideanSpace ℝ (Fin n)) ⁻¹' (e.symm ⁻¹' C)) := by
        have heq : (Subtype.val : ball (e x) r → EuclideanSpace ℝ (Fin n)) ⁻¹' (e.symm ⁻¹' C) =
            (fun z : ball (e x) r ↦ e.symm z.val) ⁻¹' F := Set.ext fun z ↦
          (Set.ext_iff.mp hFC ⟨e.symm z.val, hWU (hBcl (ball_subset_closedBall z.property)).2⟩).symm
        exact heq ▸ hF_closed.preimage (e.continuousOn_symm.comp_continuous continuous_subtypeVal
          fun z ↦ hBcl_tgt (ball_subset_closedBall z.property))
      let L (i : ι) : Set (EuclideanSpace ℝ (Fin n)) := closedBall (e x) r ∩ e.symm ⁻¹' K i
      have hL_closed (i : ι) : IsClosed (L i) :=
        (e.isCompact_inter_symm_preimage (isCompact_closedBall _ _) hBcl_tgt
          (hK_comp i).isClosed).isClosed
      have hL_dim (i : ι) : HasCoveringDimLT (L i) (n - 1) :=
        ((e.restrictPreimageHomeomorph hBcl_tgt (K i)).hasCoveringDimLT (n - 1)).mp
          ((e.isCompact_inter_source_inter_preimage (isCompact_closedBall _ _) hBcl_tgt
            (hK_comp i).isClosed).isClosed.hasCoveringDimLT_of_subset inter_subset_left (hK_dim i))
      have hpc_ball := isPathConnected_ball_diff_of_countable_isClosed (e x) hr_pos hrel_chart
        hL_closed hL_dim fun z ⟨hz_b, hzC⟩ ↦
          let ⟨i, hzi⟩ := mem_iUnion.mp (hcov ⟨hWU (hBcl (ball_subset_closedBall hz_b)).2, hzC⟩)
          mem_iUnion.mpr ⟨i, ball_subset_closedBall hz_b, hzi⟩
      let B : Set M := e.source ∩ e ⁻¹' ball (e x) r
      have hB_eq : B \ C = e.symm '' (ball (e x) r \ e.symm ⁻¹' C) := Set.ext fun y ↦
        ⟨fun ⟨⟨hy_src, hy_b⟩, hyC⟩ ↦ ⟨e y, ⟨hy_b, fun h ↦ hyC (by
            change e.symm (e y) ∈ C at h; rwa [e.left_inv hy_src] at h)⟩, e.left_inv hy_src⟩,
        fun ⟨z, ⟨hz_b, hzC⟩, hzy⟩ ↦ hzy ▸ by
          have hz_t : z ∈ e.target := hBcl_tgt (ball_subset_closedBall hz_b)
          exact ⟨⟨e.map_target hz_t, by rw [mem_preimage, e.right_inv hz_t]; exact hz_b⟩, hzC⟩⟩
      refine ⟨B, e.isOpen_inter_preimage isOpen_ball, ⟨mem_chart_source _ x, mem_ball_self hr_pos⟩,
        fun y ⟨hy_src, hy_b⟩ ↦ ?_, hB_eq ▸ hpc_ball.image'
          (e.continuousOn_symm.mono (sdiff_subset.trans (ball_subset_closedBall.trans hBcl_tgt)))⟩
      have := (hBcl (ball_subset_closedBall hy_b)).2
      change e.symm (e y) ∈ W at this; rwa [e.left_inv hy_src] at this
  choose B hB_open hxB hBU hB_pc using fun (x : U) ↦ hloc hU_open Subset.rfl x.val x.property
  obtain ⟨x₀, hx₀⟩ := hU_conn.nonempty; obtain ⟨p₀, hp₀⟩ := (hB_pc ⟨x₀, hx₀⟩).nonempty
  have hp₀_UC : p₀ ∈ U \ C := ⟨hBU ⟨x₀, hx₀⟩ hp₀.1, hp₀.2⟩
  let P (x : U) : Prop := ∃ q ∈ B x \ C, JoinedIn (U \ C) p₀ q
  let U₁ : Set M := ⋃ (x : U) (_ : P x), B x; let U₂ : Set M := ⋃ (x : U) (_ : ¬ P x), B x
  have hU_cov : U ⊆ U₁ ∪ U₂ := fun x hx ↦
    (em (P ⟨x, hx⟩)).elim (fun hp ↦ Or.inl (mem_iUnion₂.mpr ⟨⟨x, hx⟩, hp, hxB ⟨x, hx⟩⟩))
      (fun hnp ↦ Or.inr (mem_iUnion₂.mpr ⟨⟨x, hx⟩, hnp, hxB ⟨x, hx⟩⟩))
  have hx₀_U₁ : x₀ ∈ U₁ :=
    mem_iUnion₂.mpr ⟨⟨x₀, hx₀⟩, ⟨p₀, hp₀, JoinedIn.refl hp₀_UC⟩, hxB ⟨x₀, hx₀⟩⟩
  have hP_all (x : U) : P x := by
    by_contra hnp
    obtain ⟨z, -, hz₁, hz₂⟩ := hU_conn.isPreconnected U₁ U₂
      (isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ hB_open x)
      (isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ hB_open x) hU_cov
      ⟨x₀, hx₀, hx₀_U₁⟩ ⟨x.val, x.property, mem_iUnion₂.mpr ⟨x, hnp, hxB x⟩⟩
    obtain ⟨x₁, ⟨q₁, hq₁, hj₁⟩, hz_Bx₁⟩ := mem_iUnion₂.mp hz₁
    obtain ⟨x₂, hnp₂, hz_Bx₂⟩ := mem_iUnion₂.mp hz₂
    obtain ⟨B', -, -, hB'_sub, hB'_pc⟩ :=
      hloc ((hB_open x₁).inter (hB_open x₂)) (inter_subset_left.trans (hBU x₁)) z ⟨hz_Bx₁, hz_Bx₂⟩
    obtain ⟨w, hwB', hwC⟩ := hB'_pc.nonempty
    exact hnp₂ ⟨w, ⟨(hB'_sub hwB').2, hwC⟩, hj₁.trans
      (((hB_pc x₁).joinedIn q₁ hq₁ w ⟨(hB'_sub hwB').1, hwC⟩).mono
        (sdiff_subset_sdiff_left (hBU x₁)))⟩
  exact ⟨p₀, hp₀_UC, fun {y} hy ↦ let ⟨q, hq, hj⟩ := hP_all ⟨y, hy.1⟩
    hj.trans (((hB_pc ⟨y, hy.1⟩).joinedIn q hq y ⟨hxB ⟨y, hy.1⟩, hy.2⟩).mono
      (sdiff_subset_sdiff_left (hBU ⟨y, hy.1⟩)))⟩

/-- **Manifold Cantor-manifold non-separation** (connectedness, countable compact cover form). -/
theorem isConnected_open_diff_of_countable_isCompact {ι : Type*} [Countable ι] {U C : Set M}
    (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hC_rel : IsClosed ((Subtype.val : U → M) ⁻¹' C)) {K : ι → Set M}
    (hK_comp : ∀ i, IsCompact (K i)) (hK_dim : ∀ i, HasCoveringDimLT (K i) (n - 1))
    (hcov : U ∩ C ⊆ ⋃ i, K i) : IsConnected (U \ C) :=
  (isPathConnected_open_diff_of_countable_isCompact hU_open hU_conn hC_rel hK_comp hK_dim
    hcov).isConnected

/-- **Manifold Cantor-manifold non-separation** (nonemptiness, countable compact cover form). -/
theorem nonempty_open_diff_of_countable_isCompact {ι : Type*} [Countable ι] {U C : Set M}
    (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hC_rel : IsClosed ((Subtype.val : U → M) ⁻¹' C)) {K : ι → Set M}
    (hK_comp : ∀ i, IsCompact (K i)) (hK_dim : ∀ i, HasCoveringDimLT (K i) (n - 1))
    (hcov : U ∩ C ⊆ ⋃ i, K i) : (U \ C).Nonempty :=
  (isPathConnected_open_diff_of_countable_isCompact hU_open hU_conn hC_rel hK_comp hK_dim
    hcov).nonempty

/-- **Manifold frontier dichotomy**: if $U \subseteq M$ is connected and open in a Hausdorff
$n$-manifold and $U \cap \partial S \subseteq \bigcup_i K_i$ for countably many compact $K_i$ with
`HasCoveringDimLT (K i) (n - 1)`, then $U \cap \mathrm{int}(S) = \emptyset$ or
$U \setminus \overline{S} = \emptyset$. -/
theorem eq_empty_or_diff_closure_eq_empty_of_frontier_subset {ι : Type*} [Countable ι]
    {U S : Set M} (hU_open : IsOpen U) (hU_conn : IsConnected U) {K : ι → Set M}
    (hK_comp : ∀ i, IsCompact (K i)) (hK_dim : ∀ i, HasCoveringDimLT (K i) (n - 1))
    (hcov : U ∩ frontier S ⊆ ⋃ i, K i) : U ∩ interior S = ∅ ∨ U \ closure S = ∅ := by
  by_contra! hboth; obtain ⟨x, hxU, hx_int⟩ := hboth.1; obtain ⟨y, hyU, hy_ncl⟩ := hboth.2
  have hconn := isConnected_open_diff_of_countable_isCompact hU_open hU_conn
    (isClosed_frontier.preimage continuous_subtypeVal) hK_comp hK_dim hcov
  obtain ⟨_, ⟨-, hz_nfr⟩, hz_fr⟩ :=
    inter_frontier_nonempty_of_isPreconnected hconn.isPreconnected
      ⟨x, ⟨hxU, fun hfr ↦ hfr.2 hx_int⟩, interior_subset hx_int⟩
      ⟨y, ⟨hyU, fun hfr ↦ hy_ncl hfr.1⟩, fun hyS ↦ hy_ncl (subset_closure hyS)⟩
  exact hz_nfr hz_fr
end HausdorffManifold
section SecondCountableManifold
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
/-- **Manifold Cantor-manifold non-separation** (second-countable closed subset form,
path-connectedness): on a second-countable Hausdorff $n$-manifold $M$, if $U \subseteq M$ is
connected and open and $C \subseteq M$ is closed with `HasCoveringDimLT C (n - 1)`, then
$U \setminus C$ is path-connected. -/
theorem isPathConnected_open_diff_of_isClosed_hasCoveringDimLT {U C : Set M}
    (hU_open : IsOpen U) (hU_conn : IsConnected U) (hC : IsClosed C)
    (hdim : HasCoveringDimLT C (n - 1)) : IsPathConnected (U \ C) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let K (r : ℕ) : Set M := C ∩ compactCovering M r
  have hK_comp (r : ℕ) : IsCompact (K r) := (isCompact_compactCovering M r).inter_left hC
  exact isPathConnected_open_diff_of_countable_isCompact hU_open hU_conn
    (hC.preimage continuous_subtypeVal) hK_comp
    (fun r ↦ (hK_comp r).isClosed.hasCoveringDimLT_of_subset inter_subset_left hdim)
    fun x ⟨_, hxC⟩ ↦ let ⟨r, hxr⟩ := mem_iUnion.mp (iUnion_compactCovering M ▸ mem_univ x)
      mem_iUnion.mpr ⟨r, hxC, hxr⟩

/-- **Manifold Cantor-manifold non-separation** (second-countable closed subset, connectedness). -/
theorem isConnected_open_diff_of_isClosed_hasCoveringDimLT {U C : Set M}
    (hU_open : IsOpen U) (hU_conn : IsConnected U) (hC : IsClosed C)
    (hdim : HasCoveringDimLT C (n - 1)) : IsConnected (U \ C) :=
  (isPathConnected_open_diff_of_isClosed_hasCoveringDimLT hU_open hU_conn hC hdim).isConnected

/-- **Manifold Cantor-manifold non-separation** (second-countable closed subset, nonemptiness). -/
theorem nonempty_open_diff_of_isClosed_hasCoveringDimLT {U C : Set M}
    (hU_open : IsOpen U) (hU_conn : IsConnected U) (hC : IsClosed C)
    (hdim : HasCoveringDimLT C (n - 1)) : (U \ C).Nonempty :=
  (isPathConnected_open_diff_of_isClosed_hasCoveringDimLT hU_open hU_conn hC hdim).nonempty

/-- Whole-manifold specialization on a connected second-countable Hausdorff $n$-manifold $M$. -/
theorem isPathConnected_compl_of_isClosed_hasCoveringDimLT [ConnectedSpace M] {C : Set M}
    (hC : IsClosed C) (hdim : HasCoveringDimLT C (n - 1)) : IsPathConnected (Cᶜ : Set M) :=
  compl_eq_univ_sdiff C ▸
    isPathConnected_open_diff_of_isClosed_hasCoveringDimLT isOpen_univ isConnected_univ hC hdim
end SecondCountableManifold
section InfiniteFrontierPreimage
/-- **Infinite frontier preimage multiplicity**: on any connected topological $m$-manifold $W$ with
$2 \le m$, if $g : W \to X$ is continuous and $g(w_1) \in S \setminus \partial S$ while
$g(w_2) \notin S \cup \partial S$, then $\{w \in W \mid g(w) \in \partial S\}$ is infinite. -/
theorem infinite_preimage_frontier {m : ℕ} {W : Type*} [TopologicalSpace W] [ConnectedSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) W] (hm : 2 ≤ m) {X : Type*} [TopologicalSpace X]
    {g : W → X} (hg : Continuous g) {S : Set X} {w₁ w₂ : W}
    (hw₁ : g w₁ ∈ S \ frontier S) (hw₂ : g w₂ ∉ S ∪ frontier S) :
    {w : W | g w ∈ frontier S}.Infinite := fun hfin ↦ by
  let F : Set W := {w : W | g w ∈ frontier S}
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < m)
  have hpc : IsPathConnected Fᶜ :=
    TauCeti.isPathConnected_compl_of_finite_of_one_lt_rank hrank hfin
  have himg : IsPreconnected (g '' Fᶜ) :=
    hpc.isConnected.isPreconnected.image g hg.continuousOn
  obtain ⟨_, ⟨w, hwF, rfl⟩, hw_fr⟩ :=
    inter_frontier_nonempty_of_isPreconnected himg
      ⟨g w₁, ⟨w₁, hw₁.2, rfl⟩, hw₁.1⟩
      ⟨g w₂, ⟨w₂, fun h ↦ hw₂ (Or.inr h), rfl⟩, fun hS ↦ hw₂ (Or.inl hS)⟩
  exact hwF hw_fr
end InfiniteFrontierPreimage
section CodimensionOneSlices
/-- **Manifold slice covering**: in a second-countable Hausdorff space $M$, if $(F_i)_{i \in \iota}$
is a countable family of subspaces carrying $d$-manifold structures and each $A_i \cap F_i$ is open
and dense in $F_i$, then $\bigcup_i (F_i \setminus A_i)$ is covered by a sequence of compact sets
$K_r \subseteq M$ satisfying `HasCoveringDimLT (K r) d`. -/
theorem exists_seq_isCompact_hasCoveringDimLT_of_codim_slices {d : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {ι : Type*} [Countable ι]
    {F A : ι → Set M} (hF_chart : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin d)) (F i))
    (hA_open : ∀ i, IsOpen ((Subtype.val : F i → M) ⁻¹' A i))
    (hA_dense : ∀ i, Dense ((Subtype.val : F i → M) ⁻¹' A i)) :
    ∃ K : ℕ → Set M, (∀ r, IsCompact (K r)) ∧ (∀ r, HasCoveringDimLT (K r) d) ∧
      (⋃ i, F i \ A i) ⊆ ⋃ r, K r := by
  rcases isEmpty_or_nonempty ι with hEmpty | hne
  · exact ⟨fun _ ↦ ∅, fun _ ↦ isCompact_empty, fun _ ↦ hasCoveringDimLT_of_isEmpty _ d,
      fun _ hx ↦ let ⟨i, _⟩ := mem_iUnion.mp hx; hEmpty.elim i⟩
  · have h_each (i : ι) : ∃ L : ℕ → Set M, (∀ r, IsCompact (L r)) ∧
        (∀ r, HasCoveringDimLT (L r) d) ∧ F i \ A i ⊆ ⋃ r, L r := by
      let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) (F i) := hF_chart i
      have : LocallyCompactSpace (F i) :=
        ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) (F i)
      let D : Set (F i) := ((Subtype.val : F i → M) ⁻¹' A i)ᶜ
      have hD_int : interior D = ∅ := by
        dsimp [D]; rw [interior_compl, (hA_dense i).closure_eq, compl_univ]
      let E (r : ℕ) : Set (F i) := D ∩ compactCovering (F i) r
      have hE_comp (r : ℕ) : IsCompact (E r) :=
        (isCompact_compactCovering (F i) r).inter_left (hA_open i).isClosed_compl
      have hE_dim (r : ℕ) : HasCoveringDimLT (E r) d :=
        ChartedSpace.hasCoveringDimLT_of_isCompact_of_interior_eq_empty (hE_comp r)
          (eq_empty_of_subset (interior_mono inter_subset_left) hD_int)
      exact ⟨fun r ↦ (Subtype.val : F i → M) '' E r,
        fun r ↦ (hE_comp r).image continuous_subtypeVal,
        fun r ↦ ((Set.subtypeImageHomeomorph (E r)).hasCoveringDimLT d).mp (hE_dim r),
        fun x ⟨hxF, hxA⟩ ↦
          let ⟨r, hxr⟩ := mem_iUnion.mp (iUnion_compactCovering (F i) ▸ mem_univ (⟨x, hxF⟩ : F i))
          mem_iUnion.mpr ⟨r, ⟨x, hxF⟩, ⟨hxA, hxr⟩, rfl⟩⟩
    choose L hL_comp hL_dim hL_cov using h_each
    have : Nonempty (ι × ℕ) := ⟨(hne.some, 0)⟩; obtain ⟨g, hg⟩ := exists_surjective_nat (ι × ℕ)
    refine ⟨fun k ↦ L (g k).1 (g k).2, fun k ↦ hL_comp _ _, fun k ↦ hL_dim _ _,
      iUnion_subset fun i x hx ↦ ?_⟩
    obtain ⟨r, hxr⟩ := mem_iUnion.mp (hL_cov i hx); obtain ⟨k, hk⟩ := hg (i, r)
    exact mem_iUnion.mpr ⟨k, by simpa [hk] using hxr⟩
section AmbientManifoldSlices
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
/-- **Codimension-one manifold slice covering**: on a second-countable Hausdorff $n$-manifold $M$
($1 \le n$), if $(F_i)_{i \in \iota}$ is a countable family of subspaces carrying $(n - 1)$-manifold
structures and each $A_i \cap F_i$ is open and dense in $F_i$, then $\bigcup_i (F_i \setminus A_i)$
is covered by a sequence of compact sets $K_r \subseteq M$ with `HasCoveringDimLT (K r) (n - 1)`. -/
theorem exists_seq_isCompact_hasCoveringDimLT_of_codim_one_slices (hn : 1 ≤ n)
    {ι : Type*} [Countable ι] {F A : ι → Set M}
    (hF_chart : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) (F i))
    (hA_open : ∀ i, IsOpen ((Subtype.val : F i → M) ⁻¹' A i))
    (hA_dense : ∀ i, Dense ((Subtype.val : F i → M) ⁻¹' A i)) :
    ∃ K : ℕ → Set M, (∀ r, IsCompact (K r)) ∧ (∀ r, HasCoveringDimLT (K r) (n - 1)) ∧
      (⋃ i, F i \ A i) ⊆ ⋃ r, K r := by
  rcases n with _ | d
  · exact (Nat.not_succ_le_zero 0 hn).elim
  · exact exists_seq_isCompact_hasCoveringDimLT_of_codim_slices hF_chart hA_open hA_dense

/-- **Codimension-one slice non-separation** (path-connectedness): on a second-countable Hausdorff
$n$-manifold $M$ ($1 \le n$), if $U \subseteq M$ is connected and open, $C$ is relatively closed in
$U$, and $U \cap C \subseteq \bigcup_i (F_i \setminus A_i)$ for countably many $(n - 1)$-manifold
slices $F_i$ with open dense subsets $A_i \cap F_i$, then $U \setminus C$ is path-connected. -/
theorem isPathConnected_open_diff_of_codim_one_slices (hn : 1 ≤ n) {ι : Type*} [Countable ι]
    {F A : ι → Set M} (hF_chart : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) (F i))
    (hA_open : ∀ i, IsOpen ((Subtype.val : F i → M) ⁻¹' A i))
    (hA_dense : ∀ i, Dense ((Subtype.val : F i → M) ⁻¹' A i))
    {U C : Set M} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hC_rel : IsClosed ((Subtype.val : U → M) ⁻¹' C)) (hcov : U ∩ C ⊆ ⋃ i, F i \ A i) :
    IsPathConnected (U \ C) :=
  let ⟨_, hK_comp, hK_dim, hK_sub⟩ :=
    exists_seq_isCompact_hasCoveringDimLT_of_codim_one_slices hn hF_chart hA_open hA_dense
  isPathConnected_open_diff_of_countable_isCompact hU_open hU_conn hC_rel hK_comp hK_dim
    (hcov.trans hK_sub)

/-- **Codimension-one slice non-separation** (connectedness). -/
theorem isConnected_open_diff_of_codim_one_slices (hn : 1 ≤ n) {ι : Type*} [Countable ι]
    {F A : ι → Set M} (hF_chart : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) (F i))
    (hA_open : ∀ i, IsOpen ((Subtype.val : F i → M) ⁻¹' A i))
    (hA_dense : ∀ i, Dense ((Subtype.val : F i → M) ⁻¹' A i))
    {U C : Set M} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hC_rel : IsClosed ((Subtype.val : U → M) ⁻¹' C)) (hcov : U ∩ C ⊆ ⋃ i, F i \ A i) :
    IsConnected (U \ C) :=
  (isPathConnected_open_diff_of_codim_one_slices hn hF_chart hA_open hA_dense hU_open hU_conn
    hC_rel hcov).isConnected

/-- **Codimension-one slice frontier dichotomy**: on a second-countable Hausdorff $n$-manifold $M$
($1 \le n$), if $U \subseteq M$ is connected and open and $U \cap \partial S \subseteq \bigcup_i
(F_i \setminus A_i)$ for countably many $(n - 1)$-manifold slices $F_i$ with open dense subsets
$A_i \cap F_i$, then $U \cap \mathrm{int}(S) = \emptyset$ or $U \setminus \overline{S} =
\emptyset$. -/
theorem eq_empty_or_diff_closure_eq_empty_of_codim_one_slices (hn : 1 ≤ n) {ι : Type*}
    [Countable ι] {F A : ι → Set M}
    (hF_chart : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) (F i))
    (hA_open : ∀ i, IsOpen ((Subtype.val : F i → M) ⁻¹' A i))
    (hA_dense : ∀ i, Dense ((Subtype.val : F i → M) ⁻¹' A i))
    {U S : Set M} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hcov : U ∩ frontier S ⊆ ⋃ i, F i \ A i) : U ∩ interior S = ∅ ∨ U \ closure S = ∅ :=
  let ⟨_, hK_comp, hK_dim, hK_sub⟩ :=
    exists_seq_isCompact_hasCoveringDimLT_of_codim_one_slices hn hF_chart hA_open hA_dense
  eq_empty_or_diff_closure_eq_empty_of_frontier_subset hU_open hU_conn hK_comp hK_dim
    (hcov.trans hK_sub)
end AmbientManifoldSlices
end CodimensionOneSlices

end ChartedSpace
end ManifoldCantorAndFrontier
section CodimensionSharpnessWitnesses
/-- The vertical coordinate line $L_2 = \{x \in \mathbb{R}^2 \mid x_0 = 0\}$ separating
$\mathbb{R}^2$ at codimension $1$. -/
@[expose] def coordLineTwo : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}

/-- Definitional formula for `coordLineTwo`. -/
theorem coordLineTwo_def : coordLineTwo = {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0} := rfl

/-- Membership characterization of `coordLineTwo`. -/
@[simp, grind =] theorem mem_coordLineTwo_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ coordLineTwo ↔ x 0 = 0 := Iff.rfl

/-- `coordLineTwo` is a nontrivial subspace of $\mathbb{R}^2$. -/
theorem nontrivial_coordLineTwo : Nontrivial coordLineTwo :=
  ⟨⟨⟨0, rfl⟩, ⟨PiLp.single 2 (1 : Fin 2) 1, by simp⟩, fun h ↦ by
    have h1 := congr_arg (fun z : coordLineTwo ↦ z.val 1) h; simp at h1⟩⟩

/-- `coordLineTwo` is closed in $\mathbb{R}^2$. -/
theorem isClosed_coordLineTwo : IsClosed coordLineTwo :=
  isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const

/-- `coordLineTwo` has empty interior in $\mathbb{R}^2$. -/
theorem interior_coordLineTwo : interior coordLineTwo = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let y : EuclideanSpace ℝ (Fin 2) := x + (r / 2) • PiLp.single 2 (0 : Fin 2) (1 : ℝ)
    have hy_ball : y ∈ ball x r := by
      rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (half_pos hr_pos).le,
        PiLp.norm_single, norm_one, mul_one]; exact half_lt_self hr_pos
    have hy_mem : y 0 = 0 := interior_subset (hr_sub hy_ball)
    have hx0 : x 0 = 0 := interior_subset hx
    dsimp [y] at hy_mem; simp [hx0, hr_pos.ne'] at hy_mem

/-- `coordLineTwo` satisfies `HasCoveringDimLT coordLineTwo 2`. -/
theorem hasCoveringDimLT_coordLineTwo : HasCoveringDimLT coordLineTwo 2 :=
  isClosed_coordLineTwo.hasCoveringDimLT_iff_interior_eq_empty.mpr interior_coordLineTwo

/-- The complement $\mathbb{R}^2 \setminus L_2$ is not preconnected. -/
theorem not_isPreconnected_compl_coordLineTwo :
    ¬ IsPreconnected (coordLineTwoᶜ : Set (EuclideanSpace ℝ (Fin 2))) := fun hpc ↦ by
  let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0}
  let U₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 < 0}
  have hcov : coordLineTwoᶜ ⊆ U₁ ∪ U₂ := fun x hx ↦
    (ne_iff_lt_or_gt.mp (mem_coordLineTwo_iff.not.mp hx)).symm
  obtain ⟨z, -, hz₁, hz₂⟩ := hpc U₁ U₂
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
    (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const) hcov
    ⟨PiLp.single 2 (0 : Fin 2) 1, by simp [U₁]⟩ ⟨-PiLp.single 2 (0 : Fin 2) 1, by simp [U₂]⟩
  exact lt_asymm (show 0 < z 0 from hz₁) (show z 0 < 0 from hz₂)

/-- The complement $\mathbb{R}^2 \setminus L_2$ is disconnected. -/
theorem not_isConnected_compl_coordLineTwo :
    ¬ IsConnected (coordLineTwoᶜ : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun h ↦ not_isPreconnected_compl_coordLineTwo h.isPreconnected

/-- The vertical coordinate line $L_3 = \{x \in \mathbb{R}^3 \mid x_0 = 0 \wedge x_1 = 0\}$ at
codimension $2$ in $\mathbb{R}^3$. -/
@[expose] def coordLineThree : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 0 = 0 ∧ x 1 = 0}

/-- Definitional formula for `coordLineThree`. -/
theorem coordLineThree_def :
    coordLineThree = {x : EuclideanSpace ℝ (Fin 3) | x 0 = 0 ∧ x 1 = 0} := rfl

/-- Membership characterization of `coordLineThree`. -/
@[simp, grind =] theorem mem_coordLineThree_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ coordLineThree ↔ x 0 = 0 ∧ x 1 = 0 := Iff.rfl

/-- `coordLineThree` is a nontrivial subspace of $\mathbb{R}^3$. -/
theorem nontrivial_coordLineThree : Nontrivial coordLineThree :=
  ⟨⟨⟨0, rfl, rfl⟩, ⟨PiLp.single 2 (2 : Fin 3) 1, by simp⟩, fun h ↦ by
    have h2 := congr_arg (fun z : coordLineThree ↦ z.val 2) h; simp at h2⟩⟩

/-- `coordLineThree` is closed in $\mathbb{R}^3$. -/
theorem isClosed_coordLineThree : IsClosed coordLineThree :=
  (isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).inter
    (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const)

private lemma toLp_ite_two_mem_coordLineThree (t : ℝ) :
    (WithLp.toLp 2 fun i : Fin 3 ↦ if i = 2 then t else 0) ∈ coordLineThree := by simp

private noncomputable def coordLineThreeHomeomorphReal : coordLineThree ≃ₜ ℝ where
  toFun x := x.val 2
  invFun t := ⟨WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 2 then t else 0),
    toLp_ite_two_mem_coordLineThree t⟩
  left_inv x := Subtype.ext <| PiLp.ext fun i ↦ by
    change (if i = 2 then x.val 2 else 0) = x.val i
    fin_cases i <;> [exact x.property.1.symm; exact x.property.2.symm; rfl]
  right_inv _ := rfl
  continuous_toFun := (PiLp.continuous_apply 2 _ 2).comp continuous_subtypeVal
  continuous_invFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    split_ifs <;> [exact continuous_id; exact continuous_const])).subtype_mk
    toLp_ite_two_mem_coordLineThree

/-- `coordLineThree` satisfies `HasCoveringDimLT coordLineThree 2` ($\dim L_3 < 3 - 1$). -/
theorem hasCoveringDimLT_coordLineThree : HasCoveringDimLT coordLineThree 2 :=
  (coordLineThreeHomeomorphReal.hasCoveringDimLT 2).mpr
    (((Homeomorph.funUnique (Fin 1) ℝ).hasCoveringDimLE 1).mp (hasCoveringDimLE_pi_real 1))

/-- The complement $\mathbb{R}^3 \setminus L_3$ is path-connected. -/
theorem isPathConnected_compl_coordLineThree :
    IsPathConnected (coordLineThreeᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
  isPathConnected_compl_of_isClosed_hasCoveringDimLT isClosed_coordLineThree
    hasCoveringDimLT_coordLineThree

/-- The unit square $[0, 1]^2 \subseteq \mathbb{R}^2$ has nonempty interior. -/
theorem nonempty_interior_unitSquare : (interior (euclideanBox (0 : EuclideanSpace ℝ (Fin 2))
    (WithLp.toLp 2 fun _ ↦ 1))).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ)), interior_maximal (euclideanOpenBox_subset_euclideanBox _ _)
    (isOpen_euclideanOpenBox _ _) fun _ ↦ by change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1; norm_num⟩

/-- The unit square $[0, 1]^2 \subseteq \mathbb{R}^2$ does not satisfy `HasCoveringDimLT _ 2`. -/
theorem not_hasCoveringDimLT_unitSquare : ¬ HasCoveringDimLT
    (euclideanBox (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 fun _ ↦ 1)) 2 :=
  fun hdim ↦ nonempty_interior_unitSquare.ne_empty (interior_eq_empty_of_hasCoveringDimLT hdim)
end CodimensionSharpnessWitnesses
