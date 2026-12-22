module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.LocalLie
public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.UltraModel
public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.Yamabe

/-!
# Connected Lie Models, Internal Sandwiches, and Continuous-Function Transfer

This module bridges the locally compact ultraproduct model `Group.ApproxSeq.Model`
(`UltraModel.lean`) with the Gleason–Yamabe approximation (`Yamabe.lean`) and local Lie theory
(`LocalLie.lean`):

* `Group.LieQuotient`: a connected locally compact Hausdorff first-countable Lie quotient `L` of an
  open subgroup `G₀ ≤ seq.Model` with compact kernel `q.ker` and a bundled `GleasonFrame L`.
* `Group.ApproxSeq.exists_lieModel_of_yamabe`: applies `Yamabe` to `interior (seq.nbhd 2)` and
  passes to `Subgroup.connectedComponentOfOne` to produce a `LieQuotient seq` whose kernel lies
  inside `interior (seq.nbhd 2)`.
* `Group.LieQuotient.exists_internal_nhd_sandwich`: exact kernel-saturated internal sandwiching
  between any compact `C` and open `V` with `C ⊆ V` in `M.L`.
* `Group.LieSandwich` & `Group.LieQuotient.exists_lieSandwich`: symmetric finite internal
  approximations `B n` with uniform doubling and bounded-translate covering of `A n` (and
  `B n ⊆ A n ^ 4` a.e. when `q.ker ⊆ interior (seq.nbhd 2)`).
* `Group.LieQuotient.exists_internal_transfer`: transfers any continuous compactly-supported
  `[0, 1]`-valued function `h_L : M.L → ℝ` via diagonalized level-set sandwiches to bounded
  internal functions `h n : seq.G n → ℝ` that are uniformly right-equicontinuous along `M.L` and
  converge pointwise on `M.liftSubgroup` to `h_L ∘ M.projL`.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Pointwise Topology BigOperators

namespace Group

/-! ### Connected Lie Quotient Model -/

section LieQuotientDefs

/-- A connected Lie quotient model of an approximate-subgroup sequence `seq`: an open subgroup
`G₀ ≤ seq.Model` with a continuous open surjective homomorphism `q : G₀ →* L` onto a connected
locally compact Hausdorff first-countable group `L` with compact kernel and a `GleasonFrame L`. -/
structure LieQuotient (seq : ApproxSeq) where
  /-- Open subgroup of `seq.Model`. -/
  G₀ : OpenSubgroup seq.Model
  /-- Connected Lie quotient group. -/
  L : Type 0
  /-- Group instance on `L`. -/
  instGroupL : Group L
  /-- Topology on `L`. -/
  instTopL : TopologicalSpace L
  /-- Topological group instance on `L`. -/
  instTopGroupL : @IsTopologicalGroup L instTopL instGroupL
  /-- Hausdorff instance on `L`. -/
  instT2L : @T2Space L instTopL
  /-- Local compactness instance on `L`. -/
  instLCL : @LocallyCompactSpace L instTopL
  /-- First-countability instance on `L`. -/
  instFCL : @FirstCountableTopology L instTopL
  /-- Connectedness instance on `L`. -/
  instConnL : @ConnectedSpace L instTopL
  /-- Quotient homomorphism `G₀ →* L`. -/
  q : @MonoidHom G₀ L _ instGroupL.toMulOne
  /-- Continuity of `q`. -/
  continuous_q : @Continuous G₀ L _ instTopL q
  /-- Openness of `q`. -/
  isOpenMap_q : @IsOpenMap G₀ L _ instTopL q
  /-- Surjectivity of `q`. -/
  surjective_q : Function.Surjective q
  /-- Compactness of `ker q` inside `G₀`. -/
  isCompact_ker_q : IsCompact (@MonoidHom.ker G₀ _ L instGroupL.toMulOneClass q : Set G₀)
  /-- Gleason frame witnessing local Lie structure on `L`. -/
  D : @GleasonFrame L instGroupL instTopL

namespace LieQuotient

variable {seq : ApproxSeq} (M : LieQuotient seq)

instance instGroup : Group M.L := M.instGroupL

instance instTop : TopologicalSpace M.L := M.instTopL

instance instTopGroup : IsTopologicalGroup M.L := M.instTopGroupL

instance instT2 : T2Space M.L := M.instT2L

instance instLC : LocallyCompactSpace M.L := M.instLCL

instance instFC : FirstCountableTopology M.L := M.instFCL

instance instConn : ConnectedSpace M.L := M.instConnL

/-- Preimage of the open subgroup `M.G₀ ≤ seq.Model` inside `seq.boundedSubgroup`. -/
def liftSubgroup : Subgroup seq.boundedSubgroup :=
  M.G₀.toSubgroup.comap seq.proj

/-- Definitional unfolding of `Group.LieQuotient.liftSubgroup`. -/
theorem liftSubgroup_def : M.liftSubgroup = M.G₀.toSubgroup.comap seq.proj := rfl

/-- Membership characterization for `Group.LieQuotient.liftSubgroup`. -/
@[simp] theorem mem_liftSubgroup_iff {g : seq.boundedSubgroup} :
    g ∈ M.liftSubgroup ↔ seq.proj g ∈ M.G₀ := Iff.rfl

/-- Composite surjective homomorphism `projL : M.liftSubgroup →* M.L`. -/
def projL : M.liftSubgroup →* M.L :=
  M.q.comp ((seq.proj.comp M.liftSubgroup.subtype).codRestrict M.G₀.toSubgroup (fun g ↦ g.property))

/-- Evaluation of `Group.LieQuotient.projL` via `M.q` and `seq.proj`. -/
theorem projL_apply (g : M.liftSubgroup) :
    M.projL g = M.q ⟨seq.proj g.val, g.property⟩ := rfl

/-- Surjectivity of `Group.LieQuotient.projL`. -/
theorem projL_surjective : Function.Surjective M.projL := fun y ↦ by
  obtain ⟨x, rfl⟩ := M.surjective_q y
  obtain ⟨g, hg⟩ := seq.proj_surjective x.val
  have hg_mem : g ∈ M.liftSubgroup := by
    change seq.proj g ∈ M.G₀
    rw [hg]
    exact x.property
  refine ⟨⟨g, hg_mem⟩, ?_⟩
  rw [projL_apply]
  congr 1
  exact Subtype.ext hg

/-- Kernel of `M.q` pushed into `seq.Model`. -/
def kerModel : Subgroup seq.Model :=
  M.q.ker.map M.G₀.toSubgroup.subtype

/-- Properness of `M.q`: preimages of compact subsets of `M.L` are compact in `M.G₀`. -/
theorem isCompact_preimage_q {K : Set M.L} (hK : IsCompact K) :
    IsCompact (M.q ⁻¹' K) := by
  refine isCompact_iff_finite_subcover.mpr fun U hUo hKcov ↦ ?_
  have hfiber : ∀ y ∈ K, ∃ (s : Finset _) (V : Set M.G₀),
      IsOpen V ∧ (1 : M.G₀) ∈ V ∧ ∃ x : M.G₀, M.q x = y ∧
      (x • (V * (M.q.ker : Set M.G₀))) ⊆ ⋃ i ∈ s, U i := fun y hy ↦ by
    obtain ⟨x, rfl⟩ := M.surjective_q y
    have hxc : IsCompact (x • (M.q.ker : Set M.G₀)) :=
      M.isCompact_ker_q.image (continuous_const_mul x)
    have hxcov : x • (M.q.ker : Set M.G₀) ⊆ ⋃ i, U i := fun z hz ↦ by
      rcases Set.mem_smul_set.mp hz with ⟨k, hk, rfl⟩
      refine hKcov ?_
      change M.q (x * k) ∈ K
      rw [map_mul, MonoidHom.mem_ker.mp hk, mul_one]
      exact hy
    obtain ⟨s, hs⟩ := hxc.elim_finite_subcover U hUo hxcov
    let O : Set M.G₀ := ⋃ i ∈ s, U i
    have hOo : IsOpen O := isOpen_biUnion fun i _ ↦ hUo i
    have hsub : ({1} : Set M.G₀) ×ˢ (M.q.ker : Set M.G₀) ⊆
        (fun p : M.G₀ × M.G₀ ↦ x * (p.1 * p.2)) ⁻¹' O := by
      rintro ⟨u, k⟩ ⟨hu, hk⟩
      obtain rfl : u = 1 := hu
      have : x * (1 * k) = x * k := by simp
      rw [Set.mem_preimage, this]
      exact hs ⟨k, hk, rfl⟩
    have hcont : Continuous (fun p : M.G₀ × M.G₀ ↦ x * (p.1 * p.2)) :=
      continuous_const.mul (continuous_fst.mul continuous_snd)
    obtain ⟨V, W, hVo, _, h1V, hKW, hVW⟩ :=
      generalized_tube_lemma isCompact_singleton M.isCompact_ker_q (hOo.preimage hcont) hsub
    refine ⟨s, V, hVo, h1V rfl, x, rfl, ?_⟩
    rintro _ ⟨_, ⟨v, hv, k, hk, rfl⟩, rfl⟩
    exact @hVW (v, k) ⟨hv, hKW hk⟩
  choose s V hVo h1V x hxq hsub using fun y : K ↦ hfiber y.val y.property
  have hqopen : ∀ y : K, IsOpen (M.q '' (x y • V y)) := fun y ↦
    M.isOpenMap_q _ ((Homeomorph.mulLeft (x y)).isOpenMap (V y) (hVo y))
  have hKcov' : K ⊆ ⋃ y : K, M.q '' (x y • V y) := fun z hz ↦ by
    refine Set.mem_iUnion.mpr ⟨⟨z, hz⟩, x ⟨z, hz⟩ * 1, ⟨1, h1V ⟨z, hz⟩, rfl⟩, ?_⟩
    rw [mul_one, hxq ⟨z, hz⟩]
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : K ↦ M.q '' (x y • V y)) hqopen hKcov'
  classical
  refine ⟨t.biUnion s, fun z hz ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (ht hz) with ⟨y, hyt, w, ⟨v, hv, rfl⟩, hqw⟩
  have hqw' : M.q (x y * v) = M.q z := hqw
  have hker : (x y * v)⁻¹ * z ∈ M.q.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hqw', inv_mul_cancel]
  have hz_eq : z = x y * (v * ((x y * v)⁻¹ * z)) := by group
  have hmem : z ∈ ⋃ i ∈ s y, U i := by
    rw [hz_eq]
    exact hsub y ⟨v * ((x y * v)⁻¹ * z), Set.mul_mem_mul hv hker, rfl⟩
  rcases Set.mem_iUnion₂.mp hmem with ⟨i, his, hzi⟩
  exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨y, hyt, his⟩, hzi⟩

/-- Image of `M.q ⁻¹' S` in `seq.Model` is open whenever `S` is open in `M.L`. -/
theorem isOpen_coe_preimage_q {S : Set M.L} (hS : IsOpen S) :
    IsOpen ((Subtype.val : M.G₀ → seq.Model) '' (M.q ⁻¹' S)) :=
  M.G₀.isOpen.isOpenMap_subtypeVal _ (hS.preimage M.continuous_q)

/-- Image of `M.q ⁻¹' K` in `seq.Model` is compact whenever `K` is compact in `M.L`. -/
theorem isCompact_coe_preimage_q {K : Set M.L} (hK : IsCompact K) :
    IsCompact ((Subtype.val : M.G₀ → seq.Model) '' (M.q ⁻¹' K)) :=
  (M.isCompact_preimage_q hK).image continuous_subtypeVal

/-- Any open set `W ⊆ seq.Model` containing `M.kerModel` contains `M.q ⁻¹' U` for an open identity
neighborhood `U` in `M.L`. -/
theorem exists_open_nhds_one_preimage_subset {W : Set seq.Model} (hWo : IsOpen W)
    (hkerW : (M.kerModel : Set seq.Model) ⊆ W) :
    ∃ U : Set M.L, IsOpen U ∧ (1 : M.L) ∈ U ∧
      (Subtype.val : M.G₀ → seq.Model) '' (M.q ⁻¹' U) ⊆ W := by
  let V_W : Set M.G₀ := Subtype.val ⁻¹' W
  have hV_Wo : IsOpen V_W := hWo.preimage continuous_subtypeVal
  obtain ⟨K_L, hK_Lc, hK_Lnhds, -, -⟩ :=
    exists_compact_symm_nhds_one_subset (Filter.univ_mem : (Set.univ : Set M.L) ∈ 𝓝 (1 : M.L))
  let E : Set M.G₀ := (M.q ⁻¹' K_L) \ V_W
  have hEc : IsCompact E := (M.isCompact_preimage_q hK_Lc).diff hV_Wo
  have hqE_closed : IsClosed (M.q '' E) := (hEc.image M.continuous_q).isClosed
  have h1notE : (1 : M.L) ∉ M.q '' E := by
    rintro ⟨x, ⟨-, hxnot⟩, hqx⟩
    exact hxnot (hkerW ⟨x, hqx, rfl⟩)
  let U : Set M.L := interior K_L \ (M.q '' E)
  refine ⟨U, isOpen_interior.sdiff hqE_closed,
    ⟨mem_interior_iff_mem_nhds.mpr hK_Lnhds, h1notE⟩, ?_⟩
  rintro _ ⟨x, hxU, rfl⟩
  by_contra hxnot
  exact hxU.2 ⟨x, ⟨show M.q x ∈ K_L from interior_subset hxU.1, hxnot⟩, rfl⟩

end LieQuotient

end LieQuotientDefs

/-! ### Existence of Connected Lie Model via Yamabe's Theorem -/

section ExistsLieQuotient

/-- **Yamabe Connected Lie Model**: every approximate-subgroup sequence `seq` admits a connected
Lie quotient model `M : LieQuotient seq` whose kernel lies inside `interior (seq.nbhd 2)`. -/
theorem ApproxSeq.exists_lieModel_of_yamabe (seq : ApproxSeq) :
    ∃ M : LieQuotient seq, (M.kerModel : Set seq.Model) ⊆ interior (seq.nbhd 2) := by
  have hU_nhds : interior (seq.nbhd 2) ∈ 𝓝 (1 : seq.Model) :=
    interior_mem_nhds.mpr (seq.nbhd_mem_nhds_one 2)
  obtain ⟨G', N', hN'_norm, hN'_comp, hN'_sub, hNSS⟩ :=
    Yamabe.exists_openSubgroup_compact_normal_hasNoSmallSubgroups hU_nhds
  let _ : N'.Normal := hN'_norm
  let _ : FirstCountableTopology G' :=
    Topology.IsInducing.subtypeVal.firstCountableTopology
  let _ : T2Space (G' ⧸ N') := t2Space_quotient_of_isClosed N' hN'_comp.isClosed
  let _ : LocallyCompactSpace (G' ⧸ N') := locallyCompactSpace_quotient N'
  let _ : FirstCountableTopology (G' ⧸ N') := firstCountableTopology_quotient N'
  obtain ⟨D'⟩ := exists_gleasonFrame hNSS
  let C : Subgroup (G' ⧸ N') := Subgroup.connectedComponentOfOne (G' ⧸ N')
  have hCo : IsOpen (C : Set (G' ⧸ N')) := LieSpace.isOpen_connectedComponentOfOne D'
  let _ : LocallyCompactSpace C := hCo.locallyCompactSpace
  let _ : FirstCountableTopology C :=
    Topology.IsInducing.subtypeVal.firstCountableTopology
  let _ : ConnectedSpace C := Subtype.connectedSpace isConnected_connectedComponent
  have hNSS_C : TopologicalGroup.HasNoSmallSubgroups C := by
    obtain ⟨U, hU_nhds, hUnss⟩ := hNSS
    refine ⟨(Subtype.val : C → G' ⧸ N') ⁻¹' U,
      continuous_subtypeVal.continuousAt.preimage_mem_nhds (by simpa using hU_nhds),
      fun H hHU ↦ ?_⟩
    have hmap : (H.map C.subtype : Set (G' ⧸ N')) ⊆ U := by
      rintro _ ⟨x, hxH, rfl⟩
      exact hHU hxH
    have hbot := hUnss (H.map C.subtype) hmap
    rw [Subgroup.eq_bot_iff_forall]
    intro x hxH
    have h1 : (x : G' ⧸ N') ∈ (⊥ : Subgroup (G' ⧸ N')) := hbot ▸ ⟨x, hxH, rfl⟩
    exact Subtype.ext (Subgroup.mem_bot.mp h1)
  obtain ⟨D_C⟩ := exists_gleasonFrame hNSS_C
  let G₀_in_G' : Subgroup G' := C.comap (QuotientGroup.mk' N')
  have hG₀_in_G'_open : IsOpen (G₀_in_G' : Set G') :=
    hCo.preimage QuotientGroup.continuous_mk
  let G₀_sub : Subgroup seq.Model := G₀_in_G'.map G'.toSubgroup.subtype
  have hG₀_open : IsOpen (G₀_sub : Set seq.Model) :=
    G'.isOpen.isOpenMap_subtypeVal _ hG₀_in_G'_open
  let G₀ : OpenSubgroup seq.Model := ⟨G₀_sub, hG₀_open⟩
  have hG₀_le_G' : G₀.toSubgroup ≤ G'.toSubgroup := by
    rintro x ⟨y, -, rfl⟩
    exact y.property
  have hG₀_mem_C : ∀ x : G₀, QuotientGroup.mk' N' ⟨x.val, hG₀_le_G' x.property⟩ ∈ C := fun x ↦ by
    rcases x.property with ⟨y, hy, hyx⟩
    have heq : (⟨x.val, hG₀_le_G' x.property⟩ : G') = y := Subtype.ext hyx.symm
    rw [heq]
    exact hy
  let incl : G₀ →* G' := Subgroup.inclusion hG₀_le_G'
  let q : G₀ →* C := ((QuotientGroup.mk' N').comp incl).codRestrict C hG₀_mem_C
  have hq_cont : Continuous q := by
    refine Continuous.subtype_mk ?_ hG₀_mem_C
    exact QuotientGroup.continuous_mk.comp
      (continuous_subtypeVal.subtype_mk fun x ↦ hG₀_le_G' x.property)
  have hq_surj : Function.Surjective q := fun y ↦ by
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective N' y.val
    have hxG₀ : (x : seq.Model) ∈ G₀ :=
      ⟨x, by change QuotientGroup.mk' N' x ∈ C; rw [hx]; exact y.property, rfl⟩
    refine ⟨⟨x.val, hxG₀⟩, Subtype.ext ?_⟩
    change QuotientGroup.mk' N' x = y.val
    exact hx
  have hq_open : IsOpenMap q := by
    intro U hUo
    have hU_model : IsOpen ((Subtype.val : G₀ → seq.Model) '' U) :=
      G₀.isOpen.isOpenMap_subtypeVal U hUo
    have hU_G' : IsOpen ((incl : G₀ → G') '' U) := by
      have heq : (incl : G₀ → G') '' U =
          (Subtype.val : G' → seq.Model) ⁻¹' ((Subtype.val : G₀ → seq.Model) '' U) := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨x, hxU, rfl⟩; exact ⟨x, hxU, rfl⟩
        · rintro ⟨x, hxU, hxy⟩; exact ⟨x, hxU, Subtype.ext hxy⟩
      rw [heq]
      exact hU_model.preimage continuous_subtypeVal
    have hmk_open : IsOpen ((QuotientGroup.mk' N') '' ((incl : G₀ → G') '' U)) :=
      QuotientGroup.isOpenMap_coe _ hU_G'
    have hq_eq : q '' U =
        (Subtype.val : C → G' ⧸ N') ⁻¹' ((QuotientGroup.mk' N') '' ((incl : G₀ → G') '' U)) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hxU, rfl⟩; exact ⟨incl x, ⟨x, hxU, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hxU, rfl⟩, hxy⟩; exact ⟨x, hxU, Subtype.ext hxy⟩
    rw [hq_eq]
    exact hmk_open.preimage continuous_subtypeVal
  have hker_eq : (q.ker.map G₀.toSubgroup.subtype : Set seq.Model) =
      (N'.map G'.toSubgroup.subtype : Set seq.Model) := by
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype]
    constructor
    · rintro ⟨y, hyk, rfl⟩
      have h1 : QuotientGroup.mk' N' (incl y) = 1 := congrArg Subtype.val hyk
      exact ⟨incl y, (QuotientGroup.eq_one_iff (incl y)).mp h1, rfl⟩
    · rintro ⟨y, hyN', rfl⟩
      have hyG₀ : (y : seq.Model) ∈ G₀ :=
        ⟨y, by change (y : G' ⧸ N') ∈ C
               rw [(QuotientGroup.eq_one_iff y).mpr hyN']; exact C.one_mem, rfl⟩
      refine ⟨⟨y.val, hyG₀⟩, Subtype.ext ?_, rfl⟩
      change (y : G' ⧸ N') = 1
      exact (QuotientGroup.eq_one_iff y).mpr hyN'
  have hker_comp : IsCompact (q.ker : Set G₀) := by
    have hind : Topology.IsInducing (Subtype.val : G₀ → seq.Model) := Topology.IsInducing.subtypeVal
    rw [hind.isCompact_iff]
    have himg : (Subtype.val : G₀ → seq.Model) '' (q.ker : Set G₀) =
        (q.ker.map G₀.toSubgroup.subtype : Set seq.Model) := by
      ext x; simp
    rw [himg, hker_eq]
    have himg' : (N'.map G'.toSubgroup.subtype : Set seq.Model) =
        (Subtype.val : G' → seq.Model) '' (N' : Set G') := by
      ext x; simp
    rw [himg']
    exact hN'_comp.image continuous_subtypeVal
  refine ⟨⟨G₀, C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, q, hq_cont, hq_open, hq_surj, hker_comp, D_C⟩, ?_⟩
  change (q.ker.map G₀.toSubgroup.subtype : Set seq.Model) ⊆ interior (seq.nbhd 2)
  rw [hker_eq]
  exact hN'_sub

end ExistsLieQuotient

/-! ### Exact Kernel-Saturated Internal Sandwiches -/

section InternalSandwich

variable {seq : ApproxSeq} (M : LieQuotient seq)

/-- **Kernel-Saturated Internal Sandwiching**: for any compact `C` and open `V` in `M.L` with
`C ⊆ V`, there exists a bounded internal sequence `E n ⊆ A n ^ m` whose ultraproduct `ultraSet E`
lies inside `M.liftSubgroup` and satisfies `M.projL ⁻¹' C ⊆ E* ⊆ M.projL ⁻¹' V`. -/
theorem LieQuotient.exists_internal_nhd_sandwich {C V : Set M.L} (hC : IsCompact C) (hV : IsOpen V)
    (hCV : C ⊆ V) :
    ∃ E : ∀ n, Set (seq.G n),
      (∃ m : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ), E n ⊆ seq.A n ^ m) ∧
      (∀ g : M.liftSubgroup, M.projL g ∈ C → g.val.val ∈ ultraSet E) ∧
      (∀ g : UltraGroup seq.G, g ∈ ultraSet E →
        ∃ (hg_bd : g ∈ seq.boundedSubgroup) (hg_G₀ : seq.proj ⟨g, hg_bd⟩ ∈ M.G₀),
          M.projL ⟨⟨g, hg_bd⟩, hg_G₀⟩ ∈ V) := by
  let C_M : Set seq.Model := Subtype.val '' (M.q ⁻¹' C)
  let V_M : Set seq.Model := Subtype.val '' (M.q ⁻¹' V)
  have hC_M : IsCompact C_M := M.isCompact_coe_preimage_q hC
  have hV_M : IsOpen V_M := M.isOpen_coe_preimage_q hV
  have hsub_mul : C_M ×ˢ ({1} : Set seq.Model) ⊆ (fun p : seq.Model × seq.Model ↦ p.1 * p.2) ⁻¹'
      V_M := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain rfl : y = 1 := hy
    rcases hx with ⟨x', hx', rfl⟩
    simpa only [Set.mem_preimage, mul_one] using ⟨x', hCV hx', rfl⟩
  obtain ⟨W_M, O, hW_Mo, hOo, hCW_M, h1O, hWO⟩ :=
    generalized_tube_lemma hC_M isCompact_singleton (hV_M.preimage continuous_mul) hsub_mul
  obtain ⟨i, -, hiO⟩ := seq.nhds_one_hasBasis_nbhd.mem_iff.mp (hOo.mem_nhds (h1O rfl))
  obtain ⟨B₀, ⟨m₀, hm₀⟩, hC_B₀, hB₀_W⟩ := seq.exists_internal_sandwich hC_M hW_Mo hCW_M
  let E : ∀ n, Set (seq.G n) := fun n ↦ B₀ n * seq.S i n
  refine ⟨E, ⟨m₀ + 4, ?_⟩, ?_, ?_⟩
  · refine hm₀.mono fun n hn ↦ ?_
    rw [pow_add]
    exact Set.mul_subset_mul hn (seq.hSprops i n).2.2.2
  · intro g hgC
    have hprojC : seq.proj g.val ∈ C_M := ⟨⟨seq.proj g.val, g.property⟩, hgC, rfl⟩
    rcases hC_B₀ hprojC with ⟨b, hb, hbp⟩
    have hker : b⁻¹ * g.val ∈ seq.kernelSubgroup := by
      rw [← seq.proj_eq_one_iff, map_mul, map_inv, hbp, inv_mul_cancel]
    have hgEq : g.val.val = b.val * (b⁻¹ * g.val).val := by
      change g.val.val = b.val * (b.val⁻¹ * g.val.val); group
    rw [hgEq, ultraSet_mul]
    exact Set.mul_mem_mul hb (hker i)
  · intro g hg
    rw [ultraSet_mul] at hg
    rcases Set.mem_mul.mp hg with ⟨b, hb, s, hs, rfl⟩
    have hb_bd : b ∈ seq.boundedSubgroup := by
      refine seq.mem_boundedSubgroup_iff.mpr ⟨m₀, ?_⟩
      rw [← ultraSet_pow]
      exact ultraSet_subset_of_eventually hm₀ hb
    have hs_bd : s ∈ seq.boundedSubgroup := seq.mem_boundedSubgroup_of_mem_ultraSet_S hs
    have hbs_bd : b * s ∈ seq.boundedSubgroup := seq.boundedSubgroup.mul_mem hb_bd hs_bd
    have hproj_V : seq.proj ⟨b * s, hbs_bd⟩ ∈ V_M := by
      have hmul : (⟨b * s, hbs_bd⟩ : seq.boundedSubgroup) = ⟨b, hb_bd⟩ * ⟨s, hs_bd⟩ := rfl
      rw [hmul, map_mul]
      exact @hWO (seq.proj ⟨b, hb_bd⟩, seq.proj ⟨s, hs_bd⟩)
        ⟨hB₀_W hb, hiO ⟨⟨s, hs_bd⟩, hs, rfl⟩⟩
    rcases hproj_V with ⟨x, hxV, hxeq⟩
    have hG₀ : seq.proj ⟨b * s, hbs_bd⟩ ∈ M.G₀ := hxeq ▸ x.property
    refine ⟨hbs_bd, hG₀, ?_⟩
    rw [M.projL_apply]
    have hxEq : (⟨seq.proj ⟨b * s, hbs_bd⟩, hG₀⟩ : M.G₀) = x := Subtype.ext hxeq.symm
    rw [hxEq]
    exact hxV

/-- Bundled symmetric finite internal neighborhood `B n` of a connected Lie model `M`, with
exact two-sided containment between compact/open symmetric neighborhoods `Uin ⊆ Uout` in `M.L`
(`Uout ^ 8 ⊆ M.D.U₀`), uniform doubling, and bounded-translate covering of `A n`. -/
structure LieSandwich (M : LieQuotient seq) where
  /-- Sequence of finite symmetric subsets `B n ⊆ G n`. -/
  B : ∀ n, Set (seq.G n)
  /-- Power bound `B n ⊆ A n ^ mB` a.e. -/
  mB : ℕ
  /-- Inner compact symmetric neighborhood of `1` in `M.L`. -/
  Uin : Set M.L
  /-- Outer compact symmetric neighborhood of `1` in `M.L`. -/
  Uout : Set M.L
  /-- Compactness of `Uin`. -/
  isCompact_Uin : IsCompact Uin
  /-- `Uin ∈ 𝓝 1`. -/
  Uin_mem_nhds : Uin ∈ 𝓝 (1 : M.L)
  /-- Symmetry of `Uin`. -/
  inv_Uin : Uin⁻¹ = Uin
  /-- Compactness of `Uout`. -/
  isCompact_Uout : IsCompact Uout
  /-- `Uout ∈ 𝓝 1`. -/
  Uout_mem_nhds : Uout ∈ 𝓝 (1 : M.L)
  /-- Symmetry of `Uout`. -/
  inv_Uout : Uout⁻¹ = Uout
  /-- `Uout ^ 8 ⊆ M.D.U₀`. -/
  Uout_pow_eight_subset : Uout ^ 8 ⊆ M.D.U₀
  /-- `B n ⊆ A n ^ mB` a.e. -/
  B_subset_pow : ∀ᶠ n in (ultraFilter : Filter ℕ), B n ⊆ seq.A n ^ mB
  /-- `B n` is finite, unital, and symmetric a.e. -/
  B_props : ∀ᶠ n in (ultraFilter : Filter ℕ),
    (B n).Finite ∧ (1 : seq.G n) ∈ B n ∧ (B n)⁻¹ = B n
  /-- Lower sandwich: `M.projL g ∈ Uin → g ∈ B*`. -/
  mem_ultraSet_B_of_mem_Uin : ∀ g : M.liftSubgroup, M.projL g ∈ Uin → g.val.val ∈ ultraSet B
  /-- Upper sandwich: `g ∈ B* → g ∈ M.liftSubgroup ∧ M.projL g ∈ Uout`. -/
  mem_Uout_of_mem_ultraSet_B : ∀ g : UltraGroup seq.G, g ∈ ultraSet B →
    ∃ (hg_bd : g ∈ seq.boundedSubgroup) (hg_G₀ : seq.proj ⟨g, hg_bd⟩ ∈ M.G₀),
      M.projL ⟨⟨g, hg_bd⟩, hg_G₀⟩ ∈ Uout
  /-- Uniform doubling of `B n`. -/
  doubling : ∀ k : ℕ, ∃ Ck : ℝ, 0 < Ck ∧
    ∀ᶠ n in (ultraFilter : Filter ℕ), ((B n ^ k).ncard : ℝ) ≤ Ck * ((B n).ncard : ℝ)
  /-- Bounded-translate covering of `A n` by `B n` with translates in `A n`. -/
  cover_A : ∃ M_cov : ℝ, 0 < M_cov ∧ ∀ᶠ n in (ultraFilter : Filter ℕ),
    ∃ X : Set (seq.G n), X.Finite ∧ X ⊆ seq.A n ∧ (X.ncard : ℝ) ≤ M_cov ∧ seq.A n ⊆ X * B n

/-- Helper: finite-set covering of `ultraSet E` by translates of `ultraSet B` implies a uniform
cardinality bound `|E n| ≤ C * |B n|` a.e. -/
theorem LieQuotient.exists_ncard_le_of_finset_cover {E B : ∀ n, Set (seq.G n)}
    {F : Finset seq.boundedSubgroup}
    (hEfin : ∀ᶠ n in (ultraFilter : Filter ℕ), (E n).Finite)
    (hBfin : ∀ᶠ n in (ultraFilter : Filter ℕ), (B n).Finite)
    (hcov : ultraSet E ⊆ ⋃ x ∈ F, x.val • ultraSet B) :
    ∀ᶠ n in (ultraFilter : Filter ℕ),
      ((E n).ncard : ℝ) ≤ ((F.card : ℝ) + 1) * ((B n).ncard : ℝ) := by
  classical
  let rep : seq.boundedSubgroup → ∀ n, seq.G n :=
    fun x ↦ Classical.choose (UltraGroup.mk_surjective x.val)
  have hrep : ∀ x, UltraGroup.mk (rep x) = x.val :=
    fun x ↦ Classical.choose_spec (UltraGroup.mk_surjective x.val)
  have hcov_u : ultraSet E ⊆ ultraSet (fun n ↦ ⋃ x ∈ F, rep x n • B n) := by
    rw [ultraSet_iUnion_finset]
    refine hcov.trans ?_
    refine Set.iUnion₂_mono fun x _ ↦ ?_
    rw [ultraSet_smul, hrep x]
  have hcov_ae : ∀ᶠ n in (ultraFilter : Filter ℕ), E n ⊆ ⋃ x ∈ F, rep x n • B n :=
    ultraSet_subset_iff.mp hcov_u
  refine (hEfin.and (hBfin.and hcov_ae)).mono fun n ⟨_, hBn, hsub⟩ ↦ ?_
  let FB : Finset (seq.G n) := hBn.toFinset
  have hFB : (FB : Set (seq.G n)) = B n := hBn.coe_toFinset
  have hUfin : (⋃ x ∈ F, rep x n • B n).Finite :=
    F.finite_toSet.biUnion fun x _ ↦ hBn.image (fun b ↦ rep x n * b)
  have h1 : (E n).ncard ≤ (⋃ x ∈ F, rep x n • B n).ncard := Set.ncard_le_ncard hsub hUfin
  have h2 : (⋃ x ∈ F, rep x n • B n).ncard ≤ F.card * (B n).ncard := by
    let U : Finset (seq.G n) := F.biUnion fun x ↦ FB.image (fun b ↦ rep x n * b)
    have hUeq : (U : Set (seq.G n)) = ⋃ x ∈ F, rep x n • B n := by
      ext g
      simp only [U, Finset.coe_biUnion, Finset.coe_image, hFB, Set.mem_iUnion,
        Set.mem_image, Set.mem_smul_set, smul_eq_mul, Finset.mem_coe]
    rw [← hUeq, Set.ncard_coe_finset]
    calc U.card ≤ ∑ x ∈ F, (FB.image (fun b ↦ rep x n * b)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ F, FB.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = F.card * FB.card := by simp
      _ = F.card * (B n).ncard := by rw [← Set.ncard_coe_finset FB, hFB]
  have h3 : ((E n).ncard : ℝ) ≤ (F.card : ℝ) * ((B n).ncard : ℝ) := by
    exact_mod_cast h1.trans h2
  have hnn : (0 : ℝ) ≤ ((B n).ncard : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Construction of a `LieSandwich M` inside any open neighborhood `W ⊆ seq.Model` of `M.kerModel`
(for `W = interior (seq.nbhd 2)`, we obtain `B n ⊆ seq.A n ^ 4` a.e.). -/
theorem LieQuotient.exists_lieSandwich {W : Set seq.Model} (hWo : IsOpen W)
    (hkerW : (M.kerModel : Set seq.Model) ⊆ W) :
    ∃ S : LieSandwich M,
      ∀ g : UltraGroup seq.G, g ∈ ultraSet S.B →
        ∃ hg : g ∈ seq.boundedSubgroup, seq.proj ⟨g, hg⟩ ∈ W := by
  obtain ⟨U_W, hU_Wo, h1U_W, hU_W_sub⟩ := M.exists_open_nhds_one_preimage_subset hWo hkerW
  have hU₀W : M.D.U₀ ∩ U_W ∈ 𝓝 (1 : M.L) :=
    Filter.inter_mem M.D.mem_nhds_U₀ (hU_Wo.mem_nhds h1U_W)
  obtain ⟨V8, hV8o, h1V8, hV8inv, hV8pow⟩ := exists_open_symm_nhds_one_pow_subset hU₀W 8
  obtain ⟨U_out, hU_out_c, hU_out_nhds, hU_out_inv, hU_out_sub⟩ :=
    exists_compact_symm_nhds_one_subset (hV8o.mem_nhds h1V8)
  have hU_out_pow8 : U_out ^ 8 ⊆ M.D.U₀ :=
    (Set.pow_subset_pow_left hU_out_sub).trans (hV8pow.trans Set.inter_subset_left)
  have hU_out_W : (Subtype.val : M.G₀ → seq.Model) '' (M.q ⁻¹' U_out) ⊆ W :=
    (Set.image_mono (Set.preimage_mono
      (hU_out_sub.trans ((Set.subset_pow h1V8 (by decide : 8 ≠ 0)).trans
        (hV8pow.trans Set.inter_subset_right))))).trans hU_W_sub
  obtain ⟨U_mid, hU_mido, h1U_mid, hU_mid_inv, hU_mid_sub⟩ :=
    exists_open_symm_nhds_one_pow_subset (interior_mem_nhds.mpr hU_out_nhds) 3
  obtain ⟨U_in, hU_in_c, hU_in_nhds, hU_in_inv, hU_in_sub⟩ :=
    exists_compact_symm_nhds_one_subset (hU_mido.mem_nhds h1U_mid)
  obtain ⟨E₀, ⟨m₀, hm₀⟩, hE₀_in, hE₀_out⟩ :=
    M.exists_internal_nhd_sandwich hU_in_c hU_mido hU_in_sub
  let B : ∀ n, Set (seq.G n) := fun n ↦ E₀ n ∪ (E₀ n)⁻¹
  have hB_pow : ∀ᶠ n in (ultraFilter : Filter ℕ), B n ⊆ seq.A n ^ m₀ :=
    hm₀.mono fun n hn ↦ by
      refine Set.union_subset hn ?_
      intro x hx
      have hinv : x⁻¹ ∈ seq.A n ^ m₀ := hn (Set.mem_inv.mp hx)
      have hApow_inv : (seq.A n ^ m₀)⁻¹ = seq.A n ^ m₀ := by
        rw [← inv_pow, (seq.hA n).inv_eq_self]
      rwa [← hApow_inv, Set.mem_inv]
  have hB_u : ultraSet B = ultraSet E₀ ∪ (ultraSet E₀)⁻¹ := by
    rw [ultraSet_union, ultraSet_inv]
  have hB_props : ∀ᶠ n in (ultraFilter : Filter ℕ),
      (B n).Finite ∧ (1 : seq.G n) ∈ B n ∧ (B n)⁻¹ = B n := by
    have h1B : ∀ᶠ n in (ultraFilter : Filter ℕ), (1 : seq.G n) ∈ B n := by
      have h1_u : (1 : UltraGroup seq.G) ∈ ultraSet B := by
        rw [hB_u]
        exact Or.inl (hE₀_in 1 (by rw [map_one]; exact mem_of_mem_nhds hU_in_nhds))
      exact h1_u
    refine (hB_pow.and h1B).mono fun n ⟨hsub, h1n⟩ ↦ ?_
    have hfin : (seq.A n ^ m₀).Finite := by
      rw [← cayleyBall_def]; exact finite_cayleyBall (seq.hAfin n) m₀
    refine ⟨hfin.subset hsub, h1n, ?_⟩
    ext x
    simp only [B, Set.mem_inv, Set.mem_union, inv_inv, or_comm]
  have hB_in : ∀ g : M.liftSubgroup, M.projL g ∈ U_in → g.val.val ∈ ultraSet B := fun g hg ↦ by
    rw [hB_u]
    exact Or.inl (hE₀_in g hg)
  have hB_out : ∀ g : UltraGroup seq.G, g ∈ ultraSet B →
      ∃ (hg_bd : g ∈ seq.boundedSubgroup) (hg_G₀ : seq.proj ⟨g, hg_bd⟩ ∈ M.G₀),
        M.projL ⟨⟨g, hg_bd⟩, hg_G₀⟩ ∈ U_out := fun g hg ↦ by
    rw [hB_u] at hg
    have hU_mid_out : U_mid ⊆ U_out :=
      (Set.subset_pow h1U_mid (by decide : 3 ≠ 0)).trans (hU_mid_sub.trans interior_subset)
    rcases hg with h1 | h2
    · obtain ⟨hbd, hG₀, hmem⟩ := hE₀_out g h1
      exact ⟨hbd, hG₀, hU_mid_out hmem⟩
    · obtain ⟨hbd, hG₀, hmem⟩ := hE₀_out g⁻¹ h2
      have hbd' : g ∈ seq.boundedSubgroup := by
        simpa using seq.boundedSubgroup.inv_mem hbd
      have hG₀' : seq.proj ⟨g, hbd'⟩ ∈ M.G₀ := by
        have heq : (⟨g, hbd'⟩ : seq.boundedSubgroup) = (⟨g⁻¹, hbd⟩ : seq.boundedSubgroup)⁻¹ :=
          Subtype.ext (inv_inv g).symm
        rw [heq, map_inv]
        exact M.G₀.inv_mem hG₀
      refine ⟨hbd', hG₀', ?_⟩
      have heq : (⟨⟨g, hbd'⟩, hG₀'⟩ : M.liftSubgroup) = (⟨⟨g⁻¹, hbd⟩, hG₀⟩ : M.liftSubgroup)⁻¹ :=
        Subtype.ext (Subtype.ext (inv_inv g).symm)
      rw [heq, map_inv]
      have hmem_inv : (M.projL ⟨⟨g⁻¹, hbd⟩, hG₀⟩)⁻¹ ∈ U_mid := by
        rw [← hU_mid_inv]; exact Set.inv_mem_inv.mpr hmem
      exact hU_mid_out hmem_inv
  -- Uniform doubling: pick S i ⊆ B* via interior U_in
  have hV_in_nhds : (Subtype.val : M.G₀ → seq.Model) '' (M.q ⁻¹' interior U_in) ∈
      𝓝 (1 : seq.Model) :=
    (M.isOpen_coe_preimage_q isOpen_interior).mem_nhds
      ⟨1, by change M.q 1 ∈ interior U_in; rw [map_one]
             exact mem_interior_iff_mem_nhds.mpr hU_in_nhds, rfl⟩
  obtain ⟨i_in, -, hi_in⟩ := seq.nhds_one_hasBasis_nbhd.mem_iff.mp hV_in_nhds
  have hS_sub_B : ultraSet (seq.S i_in) ⊆ ultraSet B := fun g hg ↦ by
    have hbd : g ∈ seq.boundedSubgroup := seq.mem_boundedSubgroup_of_mem_ultraSet_S hg
    have hmem : seq.proj ⟨g, hbd⟩ ∈ (Subtype.val : M.G₀ → seq.Model) '' (M.q ⁻¹' interior U_in) :=
      hi_in ⟨⟨g, hbd⟩, hg, rfl⟩
    rcases hmem with ⟨x, hx, hxeq⟩
    have hG₀ : seq.proj ⟨g, hbd⟩ ∈ M.G₀ := hxeq ▸ x.property
    refine hB_in ⟨⟨g, hbd⟩, hG₀⟩ ?_
    rw [M.projL_apply]
    have hxEq : (⟨seq.proj ⟨g, hbd⟩, hG₀⟩ : M.G₀) = x := Subtype.ext hxeq.symm
    rw [hxEq]
    exact interior_subset hx
  have hdoubling : ∀ k : ℕ, ∃ Ck : ℝ, 0 < Ck ∧
      ∀ᶠ n in (ultraFilter : Filter ℕ), ((B n ^ k).ncard : ℝ) ≤ Ck * ((B n).ncard : ℝ) := fun k ↦ by
    obtain ⟨Fk, hFk⟩ := seq.exists_finset_cover_pow (k * m₀) i_in
    refine ⟨(Fk.card : ℝ) + 1, by positivity, ?_⟩
    have hEfin : ∀ᶠ n in (ultraFilter : Filter ℕ), (B n ^ k).Finite :=
      hB_props.mono fun n hn ↦ by rw [← cayleyBall_def]; exact finite_cayleyBall hn.1 k
    have hcov_u : ultraSet (fun n ↦ B n ^ k) ⊆ ⋃ x ∈ Fk, x.val • ultraSet B := by
      rw [ultraSet_pow]
      have hpow_A : (ultraSet B) ^ k ⊆ (ultraSet seq.A) ^ (k * m₀) := by
        rw [mul_comm, pow_mul]
        refine Set.pow_subset_pow_left ?_
        rw [← ultraSet_pow]
        exact ultraSet_subset_of_eventually hB_pow
      refine hpow_A.trans (hFk.trans ?_)
      exact Set.iUnion₂_mono fun x _ ↦ Set.smul_set_mono hS_sub_B
    exact LieQuotient.exists_ncard_le_of_finset_cover hEfin (hB_props.mono fun _ h ↦ h.1) hcov_u
  -- Covering of A n by O(1) left translates of B n with translates in A n
  have hcover_A : ∃ M_cov : ℝ, 0 < M_cov ∧ ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∃ X : Set (seq.G n), X.Finite ∧ X ⊆ seq.A n ∧ (X.ncard : ℝ) ≤ M_cov ∧
        seq.A n ⊆ X * B n := by
    classical
    obtain ⟨FX, hFXA, hFXcov⟩ := seq.exists_finset_cover_ultraSet_A hV_in_nhds
    let rep : seq.boundedSubgroup → ∀ n, seq.G n :=
      fun x ↦ Classical.choose (UltraGroup.mk_surjective x.val)
    have hrep : ∀ x, UltraGroup.mk (rep x) = x.val :=
      fun x ↦ Classical.choose_spec (UltraGroup.mk_surjective x.val)
    have hrepA : ∀ x ∈ FX, ∀ᶠ n in (ultraFilter : Filter ℕ), rep x n ∈ seq.A n := fun x hx ↦ by
      have h := hFXA x hx
      rwa [← hrep x, mem_ultraSet_mk] at h
    have hAcov_u : ultraSet seq.A ⊆ ultraSet (fun n ↦ ⋃ x ∈ FX, rep x n • B n) := by
      rw [ultraSet_iUnion_finset]
      intro a ha
      have ha_bd : a ∈ seq.boundedSubgroup :=
        seq.mem_boundedSubgroup_iff.mpr ⟨1, by simpa using ha⟩
      rcases Set.mem_iUnion₂.mp (hFXcov ⟨⟨a, ha_bd⟩, ha, rfl⟩) with ⟨x, hxFX, v, hv, hEq⟩
      rcases hv with ⟨y, hy, rfl⟩
      have hdiff_proj : seq.proj (x⁻¹ * ⟨a, ha_bd⟩) = (y : seq.Model) := by
        rw [map_mul, map_inv]
        have hEq' : seq.proj x * (y : seq.Model) = seq.proj ⟨a, ha_bd⟩ := hEq
        rw [← hEq', inv_mul_cancel_left]
      have hdiff_G₀ : seq.proj (x⁻¹ * ⟨a, ha_bd⟩) ∈ M.G₀ := hdiff_proj ▸ y.property
      have hdiff_B : (x⁻¹ * ⟨a, ha_bd⟩).val ∈ ultraSet B := by
        refine hB_in ⟨x⁻¹ * ⟨a, ha_bd⟩, hdiff_G₀⟩ ?_
        rw [M.projL_apply]
        have hyEq : (⟨seq.proj (x⁻¹ * ⟨a, ha_bd⟩), hdiff_G₀⟩ : M.G₀) = y :=
          Subtype.ext hdiff_proj
        rw [hyEq]
        exact interior_subset hy
      refine Set.mem_iUnion₂.mpr ⟨x, hxFX, ?_⟩
      rw [ultraSet_smul, hrep x]
      refine ⟨(x⁻¹ * ⟨a, ha_bd⟩).val, hdiff_B, ?_⟩
      change x.val * (x.val⁻¹ * a) = a
      group
    have hAcov_ae : ∀ᶠ n in (ultraFilter : Filter ℕ), seq.A n ⊆ ⋃ x ∈ FX, rep x n • B n :=
      ultraSet_subset_iff.mp hAcov_u
    have hallA : ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x ∈ FX, rep x n ∈ seq.A n :=
      Filter.eventually_all_finset FX |>.mpr hrepA
    refine ⟨(FX.card : ℝ) + 1, by positivity, (hAcov_ae.and hallA).mono fun n ⟨hcov, hmemA⟩ ↦ ?_⟩
    let X : Finset (seq.G n) := FX.image (fun x ↦ rep x n)
    refine ⟨(X : Set (seq.G n)), X.finite_toSet, ?_, ?_, ?_⟩
    · rintro _ hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x, hxFX, rfl⟩
      exact hmemA x hxFX
    · rw [Set.ncard_coe_finset]
      have hle : (X.card : ℝ) ≤ (FX.card : ℝ) := by exact_mod_cast Finset.card_image_le
      linarith
    · intro a ha
      rcases Set.mem_iUnion₂.mp (hcov ha) with ⟨x, hxFX, b, hb, rfl⟩
      exact ⟨rep x n, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxFX), b, hb, rfl⟩
  refine ⟨⟨B, m₀, U_in, U_out, hU_in_c, hU_in_nhds, hU_in_inv, hU_out_c, hU_out_nhds, hU_out_inv,
    hU_out_pow8, hB_pow, hB_props, hB_in, hB_out, hdoubling, hcover_A⟩, fun g hg ↦ ?_⟩
  obtain ⟨hbd, hG₀, hmem⟩ := hB_out g hg
  exact ⟨hbd, hU_out_W ⟨⟨seq.proj ⟨g, hbd⟩, hG₀⟩, hmem, rfl⟩⟩

/-- When `M.kerModel ⊆ interior (seq.nbhd 2)`, the symmetric sandwich satisfies `B n ⊆ A n ^ 4`
for `ultraFilter`-a.e. `n`. -/
theorem LieQuotient.exists_lieSandwich_subset_pow_four
    (hker : (M.kerModel : Set seq.Model) ⊆ interior (seq.nbhd 2)) :
    ∃ S : LieSandwich M, ∀ᶠ n in (ultraFilter : Filter ℕ), S.B n ⊆ seq.A n ^ 4 := by
  obtain ⟨S, hSW⟩ := M.exists_lieSandwich isOpen_interior hker
  refine ⟨S, ?_⟩
  rw [← ultraSet_subset_iff]
  intro g hg
  obtain ⟨hbd, hnb2⟩ := hSW g hg
  rcases interior_subset hnb2 with ⟨s, hs, hseq⟩
  have hker_g : s⁻¹ * ⟨g, hbd⟩ ∈ seq.kernelSubgroup := by
    rw [← seq.proj_eq_one_iff, map_mul, map_inv, hseq, inv_mul_cancel]
  have hgEq : g = s.val * (s⁻¹ * ⟨g, hbd⟩).val := by
    change g = s.val * (s.val⁻¹ * g); group
  have hS1 : g ∈ ultraSet (seq.S 1) := by
    rw [hgEq]
    exact seq.ultraSet_S_sq_subset 1 (by rw [sq]; exact Set.mul_mem_mul hs (hker_g 2))
  have hS0 : g ∈ ultraSet (seq.S 0) := seq.ultraSet_S_antitone (by decide : 0 ≤ 1) hS1
  have hS0_eq : ultraSet (seq.S 0) = ultraSet (fun n ↦ seq.A n ^ 4) := by
    congr 1; funext n; exact seq.hS0 n
  rwa [← hS0_eq]

end InternalSandwich

/-! ### Continuous-Function Transfer from `M.L` to `seq.G n` -/

section ContinuousTransfer

variable {seq : ApproxSeq} (M : LieQuotient seq)

/-- Level-set approximation of a continuous `[0, 1]`-valued function `h_L : M.L → ℝ` vanishing
outside a compact set `K_h` at resolution `N ≥ 1`. -/
private theorem exists_level_step_approx {K_h : Set M.L} (hKc : IsCompact K_h) {h_L : M.L → ℝ}
    (hhc : Continuous h_L)
    (hh_supp : ∀ y, y ∉ K_h → h_L y = 0) (N : ℕ) (hN : 1 ≤ N) :
    ∃ (E : Fin N → ∀ n, Set (seq.G n)) (m_E : ℕ),
      (∀ j : Fin N, ∀ᶠ n in (ultraFilter : Filter ℕ), E j n ⊆ seq.A n ^ m_E) ∧
      (∀ (j : Fin N) (g : M.liftSubgroup),
        (((j.val : ℝ) + 1) / (N : ℝ) ≤ h_L (M.projL g) → g.val.val ∈ ultraSet (E j))) ∧
      (∀ (j : Fin N) (g : UltraGroup seq.G), g ∈ ultraSet (E j) →
        ∃ (hg_bd : g ∈ seq.boundedSubgroup) (hg_G₀ : seq.proj ⟨g, hg_bd⟩ ∈ M.G₀),
          (j.val : ℝ) / (N : ℝ) < h_L (M.projL ⟨⟨g, hg_bd⟩, hg_G₀⟩)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hstep : ∀ j : Fin N, ∃ (Ej : ∀ n, Set (seq.G n)) (mj : ℕ),
      (∀ᶠ n in (ultraFilter : Filter ℕ), Ej n ⊆ seq.A n ^ mj) ∧
      (∀ g : M.liftSubgroup,
        ((j.val : ℝ) + 1) / (N : ℝ) ≤ h_L (M.projL g) → g.val.val ∈ ultraSet Ej) ∧
      (∀ g : UltraGroup seq.G, g ∈ ultraSet Ej →
        ∃ (hg_bd : g ∈ seq.boundedSubgroup) (hg_G₀ : seq.proj ⟨g, hg_bd⟩ ∈ M.G₀),
          (j.val : ℝ) / (N : ℝ) < h_L (M.projL ⟨⟨g, hg_bd⟩, hg_G₀⟩)) := fun j ↦ by
    let Cj : Set M.L := {y : M.L | ((j.val : ℝ) + 1) / (N : ℝ) ≤ h_L y}
    let Vj : Set M.L := {y : M.L | (j.val : ℝ) / (N : ℝ) < h_L y}
    have hCj_sub_K : Cj ⊆ K_h := fun y hy ↦ by
      by_contra hnot
      have h0 : h_L y = 0 := hh_supp y hnot
      have hpos : (0 : ℝ) < ((j.val : ℝ) + 1) / (N : ℝ) := by positivity
      linarith [show ((j.val : ℝ) + 1) / (N : ℝ) ≤ 0 from h0 ▸ hy]
    have hCj_closed : IsClosed Cj := isClosed_Ici.preimage hhc
    have hCj_comp : IsCompact Cj := hKc.of_isClosed_subset hCj_closed hCj_sub_K
    have hVj_open : IsOpen Vj := isOpen_Ioi.preimage hhc
    have hCV : Cj ⊆ Vj := fun y hy ↦ by
      have hlt : (j.val : ℝ) / (N : ℝ) < ((j.val : ℝ) + 1) / (N : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hNpos
      exact lt_of_lt_of_le hlt hy
    obtain ⟨Ej, ⟨mj, hmj⟩, hCin, hVout⟩ := M.exists_internal_nhd_sandwich hCj_comp hVj_open hCV
    exact ⟨Ej, mj, hmj, hCin, hVout⟩
  choose E m hEm hEin hEout using hstep
  let m_E : ℕ := Finset.univ.sup m
  refine ⟨E, m_E, fun j ↦ (hEm j).mono fun n hn ↦ hn.trans
    (Set.pow_subset_pow_right (seq.hA n).one_mem (Finset.le_sup (Finset.mem_univ j))),
    hEin, hEout⟩

/-- **Continuous-Function Transfer**: every continuous `[0, 1]`-valued function `h_L : M.L → ℝ`
vanishing outside a compact set `K_h ⊆ V_h` (`V_h` open) transfers to a sequence
`h n : seq.G n → [0, 1]` supported in a bounded internal set `E_base n` with
`E_base* ⊆ M.projL ⁻¹' V_h`, uniformly right-equicontinuous along `M.L`, and converging pointwise
along `ultraFilter` on `M.liftSubgroup` to `h_L ∘ M.projL`. -/
theorem LieQuotient.exists_internal_transfer {K_h V_h : Set M.L} (hKc : IsCompact K_h)
    (hVo : IsOpen V_h) (hKV : K_h ⊆ V_h) {h_L : M.L → ℝ}
    (hhc : Continuous h_L) (hh01 : ∀ y, 0 ≤ h_L y ∧ h_L y ≤ 1)
    (hh_supp : ∀ y, y ∉ K_h → h_L y = 0) :
    ∃ (h : ∀ n, seq.G n → ℝ) (E_base : ∀ n, Set (seq.G n)) (m_base : ℕ),
      (∀ᶠ n in (ultraFilter : Filter ℕ), E_base n ⊆ seq.A n ^ m_base) ∧
      (∀ g : UltraGroup seq.G, g ∈ ultraSet E_base →
        ∃ (hg_bd : g ∈ seq.boundedSubgroup) (hg_G₀ : seq.proj ⟨g, hg_bd⟩ ∈ M.G₀),
          M.projL ⟨⟨g, hg_bd⟩, hg_G₀⟩ ∈ V_h) ∧
      (∀ n x, 0 ≤ h n x ∧ h n x ≤ 1) ∧
      (∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x, x ∉ E_base n → h n x = 0) ∧
      (∀ g : M.liftSubgroup, ∀ x_g : ∀ n, seq.G n, UltraGroup.mk x_g = g.val.val →
        Tendsto (fun n ↦ h n (x_g n)) (ultraFilter : Filter ℕ) (𝓝 (h_L (M.projL g)))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ (W : Set M.L) (Z : ∀ n, Set (seq.G n)) (mZ : ℕ),
        W ∈ 𝓝 (1 : M.L) ∧
        (∀ᶠ n in (ultraFilter : Filter ℕ), Z n ⊆ seq.A n ^ mZ) ∧
        (∀ g : M.liftSubgroup, M.projL g ∈ W → g.val.val ∈ ultraSet Z) ∧
        (∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : seq.G n, ∀ z ∈ Z n,
          |h n (x * z) - h n x| ≤ ε)) := by
  classical
  -- Fixed ambient internal support E_base covering K_h inside V_h
  obtain ⟨E_base, ⟨m_base, hm_base⟩, hE_base_in, hE_base_out⟩ :=
    M.exists_internal_nhd_sandwich hKc hVo hKV
  -- Level-set step functions for each N = k + 1 (k : ℕ)
  have hlevel : ∀ k : ℕ, ∃ (E : Fin (k + 1) → ∀ n, Set (seq.G n)) (m_E : ℕ),
      (∀ j : Fin (k + 1), ∀ᶠ n in (ultraFilter : Filter ℕ), E j n ⊆ seq.A n ^ m_E) ∧
      (∀ (j : Fin (k + 1)) (g : M.liftSubgroup),
        (((j.val : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) ≤ h_L (M.projL g) → g.val.val ∈ ultraSet (E j))) ∧
      (∀ (j : Fin (k + 1)) (g : UltraGroup seq.G), g ∈ ultraSet (E j) →
        ∃ (hg_bd : g ∈ seq.boundedSubgroup) (hg_G₀ : seq.proj ⟨g, hg_bd⟩ ∈ M.G₀),
          (j.val : ℝ) / ((k + 1 : ℕ) : ℝ) < h_L (M.projL ⟨⟨g, hg_bd⟩, hg_G₀⟩)) := fun k ↦
    exists_level_step_approx M hKc hhc hh_supp (k + 1) (Nat.succ_pos k)
  choose E_lvl m_lvl hE_lvl_pow hE_lvl_in hE_lvl_out using hlevel
  let hStep : ℕ → ∀ n, seq.G n → ℝ := fun k n x ↦
    (1 / ((k + 1 : ℕ) : ℝ)) * ∑ j : Fin (k + 1), if x ∈ E_lvl k j n then (1 : ℝ) else 0
  have hhStep_01 : ∀ k n x, 0 ≤ hStep k n x ∧ hStep k n x ≤ 1 := fun k n x ↦ by
    have hNpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    constructor
    · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
      split_ifs <;> norm_num
    · have hsum_le : (∑ j : Fin (k + 1), if x ∈ E_lvl k j n then (1 : ℝ) else 0) ≤
          ((k + 1 : ℕ) : ℝ) := by
        calc _ ≤ ∑ _j : Fin (k + 1), (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
          _ = ((k + 1 : ℕ) : ℝ) := by simp
      calc hStep k n x ≤ (1 / ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 := one_div_mul_cancel (ne_of_gt hNpos)
  -- Each E_lvl k j is contained in E_base a.e.
  have hE_lvl_sub_base : ∀ k : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ j : Fin (k + 1), E_lvl k j n ⊆ E_base n := fun k ↦ by
    rw [Filter.eventually_all]
    intro j
    rw [← ultraSet_subset_iff]
    intro g hg
    obtain ⟨hbd, hG₀, hlt⟩ := hE_lvl_out k j g hg
    have hyK : M.projL ⟨⟨g, hbd⟩, hG₀⟩ ∈ K_h := by
      by_contra hnot
      have h0 : h_L (M.projL ⟨⟨g, hbd⟩, hG₀⟩) = 0 := hh_supp _ hnot
      have hnn : (0 : ℝ) ≤ (j.val : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
    exact hE_base_in ⟨⟨g, hbd⟩, hG₀⟩ hyK
  -- Pointwise accuracy of hStep k on M.liftSubgroup: |hStep k n (x n) - h_L y| ≤ 1 / (k + 1) a.e.
  have hStep_acc : ∀ (k : ℕ) (g : M.liftSubgroup) (xg : ∀ n, seq.G n),
      UltraGroup.mk xg = g.val.val →
      ∀ᶠ n in (ultraFilter : Filter ℕ),
        |hStep k n (xg n) - h_L (M.projL g)| ≤ 1 / ((k + 1 : ℕ) : ℝ) := fun k g xg hxg ↦ by
    set N : ℕ := k + 1
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    set t : ℝ := h_L (M.projL g)
    have ht01 : 0 ≤ t ∧ t ≤ 1 := hh01 (M.projL g)
    have hlow_ev : ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ j : Fin N, ((j.val : ℝ) + 1) / (N : ℝ) ≤ t → xg n ∈ E_lvl k j n := by
      rw [Filter.eventually_all]
      intro j
      by_cases hle : ((j.val : ℝ) + 1) / (N : ℝ) ≤ t
      · have hmem : UltraGroup.mk xg ∈ ultraSet (E_lvl k j) :=
          hxg.symm ▸ hE_lvl_in k j g hle
        exact hmem.mono fun n hn _ ↦ hn
      · exact Filter.Eventually.of_forall fun _ h ↦ (hle h).elim
    have hhigh_ev : ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ j : Fin N, t ≤ (j.val : ℝ) / (N : ℝ) → xg n ∉ E_lvl k j n := by
      rw [Filter.eventually_all]
      intro j
      by_cases hle : t ≤ (j.val : ℝ) / (N : ℝ)
      · have hnot : UltraGroup.mk xg ∉ ultraSet (E_lvl k j) := fun hmem ↦ by
          obtain ⟨hbd, hG₀, hlt⟩ := hE_lvl_out k j g.val.val (hxg ▸ hmem)
          have heq : (⟨⟨g.val.val, hbd⟩, hG₀⟩ : M.liftSubgroup) = g := Subtype.ext (Subtype.ext rfl)
          rw [heq] at hlt
          linarith
        have hev : ∀ᶠ n in (ultraFilter : Filter ℕ), xg n ∉ E_lvl k j n :=
          Ultrafilter.eventually_not.mpr hnot
        exact hev.mono fun n hn _ ↦ hn
      · exact Filter.Eventually.of_forall fun _ h ↦ (hle h).elim
    refine (hlow_ev.and hhigh_ev).mono fun n ⟨hlow, hhigh⟩ ↦ ?_
    let S_on : Finset (Fin N) := Finset.univ.filter fun j ↦ xg n ∈ E_lvl k j n
    have hval : hStep k n (xg n) = (S_on.card : ℝ) / (N : ℝ) := by
      simp only [hStep, S_on, N, Finset.sum_boole, one_div, inv_mul_eq_div]
    rw [hval, abs_le]
    let m : ℕ := Nat.floor ((N : ℝ) * t)
    have hNt_nn : 0 ≤ (N : ℝ) * t := mul_nonneg (Nat.cast_nonneg N) ht01.1
    have hm_le : (m : ℝ) ≤ (N : ℝ) * t := Nat.floor_le hNt_nn
    have hm_le_N : m ≤ N := by
      have hNt_le : (N : ℝ) * t ≤ (N : ℝ) := by nlinarith [ht01.2]
      exact_mod_cast hm_le.trans hNt_le
    have hlow_sub : (Finset.univ.filter fun j : Fin N ↦ j.val < m) ⊆ S_on := fun j hj ↦ by
      have hjm : j.val < m := (Finset.mem_filter.mp hj).2
      have hle : ((j.val : ℝ) + 1) / (N : ℝ) ≤ t := by
        rw [div_le_iff₀ hNpos]
        have h1 : (j.val + 1 : ℕ) ≤ m := hjm
        have h2 : ((j.val : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast h1
        linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlow j hle⟩
    have hcard_low : m ≤ S_on.card := by
      have h1 : (Finset.univ.filter fun j : Fin N ↦ j.val < m).card = m := by
        have hbij : (Finset.univ.filter fun j : Fin N ↦ j.val < m).card = (Finset.range m).card :=
          Finset.card_bij (fun j _ ↦ j.val)
            (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun a ha ↦ ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hm_le_N⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      exact h1 ▸ Finset.card_le_card hlow_sub
    have hhigh_sub : S_on ⊆ Finset.univ.filter fun j : Fin N ↦ j.val < m + 1 := fun j hj ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      by_contra hge
      have hlt : (N : ℝ) * t < (m : ℝ) + 1 := Nat.lt_floor_add_one ((N : ℝ) * t)
      have hjm : (m : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.le_of_not_lt hge
      have hle : t ≤ (j.val : ℝ) / (N : ℝ) := by
        rw [le_div_iff₀ hNpos]; linarith
      exact hhigh j hle (Finset.mem_filter.mp hj).2
    have hcard_high : S_on.card ≤ m + 1 := by
      calc S_on.card ≤ (Finset.univ.filter fun j : Fin N ↦ j.val < m + 1).card :=
            Finset.card_le_card hhigh_sub
        _ ≤ (Finset.range (m + 1)).card := by
            refine Finset.card_le_card_of_injOn (fun j : Fin N ↦ j.val)
              (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
        _ = m + 1 := Finset.card_range (m + 1)
    have hm_gt : (N : ℝ) * t - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one ((N : ℝ) * t)]
    have hS_ge : (m : ℝ) ≤ (S_on.card : ℝ) := by exact_mod_cast hcard_low
    have hS_le : (S_on.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hcard_high
    constructor
    · have h1 : t * (N : ℝ) ≤ (S_on.card : ℝ) + 1 := by linarith
      have h2 : t ≤ ((S_on.card : ℝ) + 1) / (N : ℝ) := (le_div_iff₀ hNpos).mpr h1
      rw [add_div] at h2
      linarith
    · have h1 : (S_on.card : ℝ) ≤ t * (N : ℝ) + 1 := by linarith
      have h2 : (S_on.card : ℝ) / (N : ℝ) ≤ (t * (N : ℝ) + 1) / (N : ℝ) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hNpos)
      rw [add_div, mul_div_cancel_right₀ t (ne_of_gt hNpos)] at h2
      linarith
  -- Right-equicontinuity neighborhoods Z_eq k for each resolution k
  have hequi_data : ∀ k : ℕ, ∃ (W : Set M.L) (Z : ∀ n, Set (seq.G n)) (mZ : ℕ),
      W ∈ 𝓝 (1 : M.L) ∧
      (∀ᶠ n in (ultraFilter : Filter ℕ), Z n ⊆ seq.A n ^ mZ) ∧
      (∀ g : M.liftSubgroup, M.projL g ∈ W → g.val.val ∈ ultraSet Z) ∧
      (∀ g : UltraGroup seq.G, g ∈ ultraSet Z →
        ∃ (hg_bd : g ∈ seq.boundedSubgroup) (hg_G₀ : seq.proj ⟨g, hg_bd⟩ ∈ M.G₀),
          ∀ y : M.L, |h_L (y * M.projL ⟨⟨g, hg_bd⟩, hg_G₀⟩) - h_L y| <
            1 / (2 * ((k + 1 : ℕ) : ℝ))) := fun k ↦ by
    have hε : (0 : ℝ) < 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by positivity
    obtain ⟨W₀, hW₀, hW₀bd⟩ := exists_nhds_one_right_unif_cont hKc hhc hh_supp hε
    obtain ⟨V_o, hV_o_sub, hV_o_open, h1V_o⟩ := mem_nhds_iff.mp hW₀
    obtain ⟨C_W, hC_Wc, hC_Wnhds, -, hC_Wsub⟩ :=
      exists_compact_symm_nhds_one_subset (hV_o_open.mem_nhds h1V_o)
    obtain ⟨Z, ⟨mZ, hmZ⟩, hZin, hZout⟩ :=
      M.exists_internal_nhd_sandwich hC_Wc hV_o_open hC_Wsub
    refine ⟨C_W, Z, mZ, hC_Wnhds, hmZ, hZin, fun g hg ↦ ?_⟩
    obtain ⟨hbd, hG₀, hmem⟩ := hZout g hg
    exact ⟨hbd, hG₀, fun y ↦ hW₀bd y _ (hV_o_sub hmem)⟩
  choose W_eq Z_eq mZ_eq hW_eq_nhds hZ_eq_pow hZ_eq_in hZ_eq_bd using hequi_data
  -- Uniform right-equicontinuity of hStep k along Z_eq j for j ≤ k
  have hStep_equi : ∀ j k : ℕ, j ≤ k → ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ x : seq.G n, ∀ z ∈ Z_eq j n, |hStep k n (x * z) - hStep k n x| ≤ 3 / ((j + 1 : ℕ) : ℝ) := by
    intro j k hjk
    by_contra hnot
    have hneg : ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∃ x : seq.G n, ∃ z ∈ Z_eq j n, 3 / ((j + 1 : ℕ) : ℝ) < |hStep k n (x * z) - hStep k n x| :=
      (Ultrafilter.eventually_not.mpr hnot).mono fun n hn ↦ by push Not at hn; exact hn
    let xn : ∀ n, seq.G n := fun n ↦
      if h : ∃ x : seq.G n, ∃ z ∈ Z_eq j n,
          3 / ((j + 1 : ℕ) : ℝ) < |hStep k n (x * z) - hStep k n x| then h.choose else 1
    let zn : ∀ n, seq.G n := fun n ↦
      if h : ∃ x : seq.G n, ∃ z ∈ Z_eq j n,
          3 / ((j + 1 : ℕ) : ℝ) < |hStep k n (x * z) - hStep k n x|
      then h.choose_spec.choose else 1
    have hzn_Z : UltraGroup.mk zn ∈ ultraSet (Z_eq j) := hneg.mono fun n h ↦ by
      simp only [zn, dite_eq_left h]
      exact h.choose_spec.choose_spec.1
    have hgt : ∀ᶠ n in (ultraFilter : Filter ℕ),
        3 / ((j + 1 : ℕ) : ℝ) < |hStep k n (xn n * zn n) - hStep k n (xn n)| :=
      hneg.mono fun n h ↦ by
        simp only [xn, zn, dite_eq_left h]
        exact h.choose_spec.choose_spec.2
    obtain ⟨hz_bd, hz_G₀, hz_Lip⟩ := hZ_eq_bd j (UltraGroup.mk zn) hzn_Z
    -- Either xn ∈ E_base or xn * zn ∈ E_base a.e.
    have hx_or : ∀ᶠ n in (ultraFilter : Filter ℕ),
        xn n ∈ E_base n ∨ xn n * zn n ∈ E_base n := by
      refine (hgt.and (hE_lvl_sub_base k)).mono fun n ⟨hgt_n, hsub_n⟩ ↦ ?_
      by_contra hboth
      push Not at hboth
      have h0 : ∀ u : seq.G n, u ∉ E_base n → hStep k n u = 0 := fun u hu ↦ by
        have hsum0 : (∑ i : Fin (k + 1), if u ∈ E_lvl k i n then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hmem ↦ (hu (hsub_n i hmem)).elim
        dsimp only [hStep]
        rw [hsum0, mul_zero]
      rw [h0 (xn n) hboth.1, h0 (xn n * zn n) hboth.2, sub_self, abs_zero] at hgt_n
      have hpos : (0 : ℝ) < 3 / ((j + 1 : ℕ) : ℝ) := by positivity
      linarith
    have hx_lift : ∃ gx : M.liftSubgroup, UltraGroup.mk xn = gx.val.val := by
      rcases Ultrafilter.eventually_or.mp hx_or with hxE | hxzE
      · obtain ⟨hbd, hG₀, -⟩ := hE_base_out (UltraGroup.mk xn) hxE
        exact ⟨⟨⟨UltraGroup.mk xn, hbd⟩, hG₀⟩, rfl⟩
      · obtain ⟨hbd, hG₀, -⟩ := hE_base_out (UltraGroup.mk (fun n ↦ xn n * zn n)) hxzE
        have hmul_eq : UltraGroup.mk (fun n ↦ xn n * zn n) =
            UltraGroup.mk xn * UltraGroup.mk zn := rfl
        have hxeq : UltraGroup.mk xn =
            UltraGroup.mk (fun n ↦ xn n * zn n) * (UltraGroup.mk zn)⁻¹ := by
          rw [hmul_eq]; group
        let gxz : M.liftSubgroup := ⟨⟨UltraGroup.mk (fun n ↦ xn n * zn n), hbd⟩, hG₀⟩
        let gz : M.liftSubgroup := ⟨⟨UltraGroup.mk zn, hz_bd⟩, hz_G₀⟩
        exact ⟨gxz * gz⁻¹, hxeq⟩
    obtain ⟨gx, hgx⟩ := hx_lift
    let gz : M.liftSubgroup := ⟨⟨UltraGroup.mk zn, hz_bd⟩, hz_G₀⟩
    have hacc1 := hStep_acc k gx xn hgx
    have hacc2 := hStep_acc k (gx * gz) (fun n ↦ xn n * zn n)
      (by change UltraGroup.mk xn * UltraGroup.mk zn = gx.val.val * gz.val.val; rw [hgx])
    have hbot : ∀ᶠ n in (ultraFilter : Filter ℕ), False :=
      (hgt.and (hacc1.and hacc2)).mono fun n ⟨hgt_n, h1, h2⟩ ↦ by
        have hLip := hz_Lip (M.projL gx)
        rw [map_mul] at h2
        have hkj : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 / ((j + 1 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hjk)
        have htri : |hStep k n (xn n * zn n) - hStep k n (xn n)| ≤
            |hStep k n (xn n * zn n) - h_L (M.projL gx * M.projL gz)| +
            |h_L (M.projL gx * M.projL gz) - h_L (M.projL gx)| +
            |hStep k n (xn n) - h_L (M.projL gx)| := by
          have h1' := abs_sub_le (hStep k n (xn n * zn n)) (h_L (M.projL gx * M.projL gz))
            (hStep k n (xn n))
          have h2' := abs_sub_le (h_L (M.projL gx * M.projL gz)) (h_L (M.projL gx))
            (hStep k n (xn n))
          rw [abs_sub_comm (h_L (M.projL gx)) (hStep k n (xn n))] at h2'
          linarith
        have hhalf : 1 / (2 * ((j + 1 : ℕ) : ℝ)) = (1 / 2) * (1 / ((j + 1 : ℕ) : ℝ)) := by ring
        have h3 : 3 / ((j + 1 : ℕ) : ℝ) = 3 * (1 / ((j + 1 : ℕ) : ℝ)) := by ring
        have hpos : (0 : ℝ) < 1 / ((j + 1 : ℕ) : ℝ) := by positivity
        linarith
    exact (hbot.exists).elim fun _ hf ↦ hf
  -- Uniform comparison between hStep k and hStep j for j ≤ k
  have hStep_diff : ∀ j k : ℕ, j ≤ k → ∀ᶠ n in (ultraFilter : Filter ℕ),
      ∀ x : seq.G n, |hStep k n x - hStep j n x| ≤ 3 / ((j + 1 : ℕ) : ℝ) := by
    intro j k hjk
    by_contra hnot
    have hneg : ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∃ x : seq.G n, 3 / ((j + 1 : ℕ) : ℝ) < |hStep k n x - hStep j n x| :=
      (Ultrafilter.eventually_not.mpr hnot).mono fun n hn ↦ by push Not at hn; exact hn
    let xn : ∀ n, seq.G n := fun n ↦
      if h : ∃ x : seq.G n, 3 / ((j + 1 : ℕ) : ℝ) < |hStep k n x - hStep j n x|
      then h.choose else 1
    have hgt : ∀ᶠ n in (ultraFilter : Filter ℕ),
        3 / ((j + 1 : ℕ) : ℝ) < |hStep k n (xn n) - hStep j n (xn n)| :=
      hneg.mono fun n h ↦ by simp only [xn, dite_eq_left h]; exact h.choose_spec
    have hxE : UltraGroup.mk xn ∈ ultraSet E_base := by
      refine (hgt.and ((hE_lvl_sub_base k).and (hE_lvl_sub_base j))).mono
        fun n ⟨hgt_n, hsubk, hsubj⟩ ↦ ?_
      by_contra hnotE
      have hk0 : hStep k n (xn n) = 0 := by
        have hsum0 : (∑ i : Fin (k + 1), if xn n ∈ E_lvl k i n then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hm ↦ (hnotE (hsubk i hm)).elim
        dsimp only [hStep]
        rw [hsum0, mul_zero]
      have hj0 : hStep j n (xn n) = 0 := by
        have hsum0 : (∑ i : Fin (j + 1), if xn n ∈ E_lvl j i n then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hm ↦ (hnotE (hsubj i hm)).elim
        dsimp only [hStep]
        rw [hsum0, mul_zero]
      rw [hk0, hj0, sub_self, abs_zero] at hgt_n
      have hpos : (0 : ℝ) < 3 / ((j + 1 : ℕ) : ℝ) := by positivity
      linarith
    obtain ⟨hbd, hG₀, -⟩ := hE_base_out (UltraGroup.mk xn) hxE
    let gx : M.liftSubgroup := ⟨⟨UltraGroup.mk xn, hbd⟩, hG₀⟩
    have hacc_k := hStep_acc k gx xn rfl
    have hacc_j := hStep_acc j gx xn rfl
    have hbot : ∀ᶠ n in (ultraFilter : Filter ℕ), False :=
      (hgt.and (hacc_k.and hacc_j)).mono fun n ⟨hgt_n, h1, h2⟩ ↦ by
        have hkj : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 / ((j + 1 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hjk)
        have htri : |hStep k n (xn n) - hStep j n (xn n)| ≤
            |hStep k n (xn n) - h_L (M.projL gx)| + |hStep j n (xn n) - h_L (M.projL gx)| := by
          have := abs_sub_le (hStep k n (xn n)) (h_L (M.projL gx)) (hStep j n (xn n))
          rw [abs_sub_comm (h_L (M.projL gx)) (hStep j n (xn n))] at this
          exact this
        have h3 : 3 / ((j + 1 : ℕ) : ℝ) = 3 * (1 / ((j + 1 : ℕ) : ℝ)) := by ring
        have hpos : (0 : ℝ) < 1 / ((j + 1 : ℕ) : ℝ) := by positivity
        linarith
    exact (hbot.exists).elim fun _ hf ↦ hf
  -- Diagonalize along ultraFilter via decreasing nested sets B_diag k ∈ ultraFilter
  let goodSet : ℕ → Set ℕ := fun k ↦
    {n : ℕ | k ≤ n ∧
      (∀ i : Fin (k + 1), E_lvl k i n ⊆ E_base n) ∧
      (∀ j ≤ k, ∀ x : seq.G n, ∀ z ∈ Z_eq j n,
        |hStep k n (x * z) - hStep k n x| ≤ 3 / ((j + 1 : ℕ) : ℝ)) ∧
      (∀ j ≤ k, ∀ x : seq.G n, |hStep k n x - hStep j n x| ≤ 3 / ((j + 1 : ℕ) : ℝ))}
  have hgood_mem : ∀ k : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ), n ∈ goodSet k := fun k ↦ by
    have hge : ∀ᶠ n in (ultraFilter : Filter ℕ), k ≤ n :=
      (Filter.hyperfilter_le_cofinite : (ultraFilter : Filter ℕ) ≤ Filter.cofinite)
        (by
          change {n : ℕ | ¬ k ≤ n}.Finite
          exact (Set.finite_lt_nat k).subset fun n hn ↦ Nat.lt_of_not_ge hn)
    have h1 : ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ j ≤ k, ∀ x : seq.G n, ∀ z ∈ Z_eq j n,
          |hStep k n (x * z) - hStep k n x| ≤ 3 / ((j + 1 : ℕ) : ℝ) := by
      have hfin : ∀ᶠ n in (ultraFilter : Filter ℕ),
          ∀ j ∈ Finset.range (k + 1), ∀ x : seq.G n, ∀ z ∈ Z_eq j n,
            |hStep k n (x * z) - hStep k n x| ≤ 3 / ((j + 1 : ℕ) : ℝ) :=
        (Filter.eventually_all_finset (Finset.range (k + 1))).mpr fun j hj ↦
          hStep_equi j k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      exact hfin.mono fun n hn j hjk ↦ hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))
    have h2 : ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ j ≤ k, ∀ x : seq.G n, |hStep k n x - hStep j n x| ≤ 3 / ((j + 1 : ℕ) : ℝ) := by
      have hfin : ∀ᶠ n in (ultraFilter : Filter ℕ),
          ∀ j ∈ Finset.range (k + 1), ∀ x : seq.G n,
            |hStep k n x - hStep j n x| ≤ 3 / ((j + 1 : ℕ) : ℝ) :=
        (Filter.eventually_all_finset (Finset.range (k + 1))).mpr fun j hj ↦
          hStep_diff j k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      exact hfin.mono fun n hn j hjk ↦ hn j (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))
    exact (hge.and ((hE_lvl_sub_base k).and (h1.and h2)))
  let diagIdx : ℕ → ℕ := fun n ↦
    let S := (Finset.range (n + 1)).filter fun k ↦ n ∈ goodSet k
    if hne : S.Nonempty then S.max' hne else 0
  have hdiag_prop : ∀ j : ℕ, ∀ᶠ n in (ultraFilter : Filter ℕ),
      j ≤ diagIdx n ∧ n ∈ goodSet (diagIdx n) := fun j ↦
    (hgood_mem j).mono fun n hn ↦ by
      let S := (Finset.range (n + 1)).filter fun k ↦ n ∈ goodSet k
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn.1), hn⟩
      have hne : S.Nonempty := ⟨j, hjS⟩
      have heq : diagIdx n = S.max' hne := by simp only [diagIdx, S, dite_eq_left hne]
      rw [heq]
      exact ⟨Finset.le_max' S j hjS, (Finset.mem_filter.mp (Finset.max'_mem S hne)).2⟩
  let h : ∀ n, seq.G n → ℝ := fun n ↦ hStep (diagIdx n) n
  refine ⟨h, E_base, m_base, hm_base, hE_base_out, fun n x ↦ hhStep_01 (diagIdx n) n x, ?_, ?_, ?_⟩
  · refine (hdiag_prop 0).mono fun n ⟨_, hgood⟩ x hxnot ↦ ?_
    have hsum0 : (∑ i : Fin (diagIdx n + 1),
        if x ∈ E_lvl (diagIdx n) i n then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hm ↦ (hxnot (hgood.2.1 i hm)).elim
    dsimp only [h, hStep]
    rw [hsum0, mul_zero]
  · intro g xg hxg
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_gt (4 / ε)
    have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have h4ε : 4 / ((j + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ hj_pos]
      have h1 : 4 < ε * (j : ℝ) := by
        have := (div_lt_iff₀ hε).mp hj
        linarith
      have h2 : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
      nlinarith
    refine ((hdiag_prop j).and (hStep_acc j g xg hxg)).mono fun n ⟨⟨hjle, hgood⟩, hacc⟩ ↦ ?_
    rw [Real.dist_eq]
    have hdiff := hgood.2.2.2 j hjle (xg n)
    have htri := abs_sub_le (h n (xg n)) (hStep j n (xg n)) (h_L (M.projL g))
    have hsum : 3 / ((j + 1 : ℕ) : ℝ) + 1 / ((j + 1 : ℕ) : ℝ) = 4 / ((j + 1 : ℕ) : ℝ) := by ring
    linarith
  · intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_gt (3 / ε)
    have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have h3ε : 3 / ((j + 1 : ℕ) : ℝ) ≤ ε := by
      rw [div_le_iff₀ hj_pos]
      have h1 : 3 < ε * (j : ℝ) := by
        have := (div_lt_iff₀ hε).mp hj
        linarith
      have h2 : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
      nlinarith
    refine ⟨W_eq j, Z_eq j, mZ_eq j, hW_eq_nhds j, hZ_eq_pow j, hZ_eq_in j, ?_⟩
    exact (hdiag_prop j).mono fun n ⟨hjle, hgood⟩ x z hz ↦
      (hgood.2.2.1 j hjle x z hz).trans h3ε

end ContinuousTransfer

end Group
