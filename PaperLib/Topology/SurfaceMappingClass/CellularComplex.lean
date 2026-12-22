module

public import PaperLib.Topology.SurfaceMappingClass.CellularSurface
public import PaperLib.Topology.SurfaceMappingClass.SurfaceClassification
import PaperLib.Topology.SurfaceMappingClass.FaceBoundary
import PaperLib.Topology.SurfaceMappingClass.ConnectedCubicGraph
import PaperLib.Topology.SurfaceMappingClass.RegularPolygonEquiv
import PaperLib.Topology.JordanCurve.Enclosure

/-!
# Polygonal Cellular Complex of Closed Topological Surfaces

Constructs a finite polygonal cellular decomposition (`TopologicalSpace.CellularSurfaceComplex S`)
on every closed connected topological 2-manifold `S`, and combines it with
`TopologicalSpace.closed_orientable_cellular_surface_classification` to prove the complete
**Classification of Closed Orientable Topological Surfaces** under standard Lean axioms.

## Main results

- `TopologicalSpace.exists_cellularSurfaceComplex`: every compact connected Hausdorff topological
  2-manifold `S` admits a `CellularSurfaceComplex S`.
- `TopologicalSpace.closed_orientable_surface_classification`: every compact connected Hausdorff
  orientable topological 2-manifold `S` is homeomorphic to the unit 2-sphere `S²`, the 2-torus
  `Circle × Circle`, or a closed hyperbolic surface `HyperbolicSurface g hg` of genus `g ≥ 2`.
-/

@[expose] public section

noncomputable section

open Set Metric Topology Filter unitInterval TauCeti

namespace TopologicalSpace

section CellularComplex

private lemma unitMidpoint_mem_Ioo_cc : unitMidpoint ∈ Ioo (0 : I) 1 :=
  ⟨show (0 : ℝ) < (1 / 2 : ℝ) by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- Given a planar Jordan curve `Γ ⊆ ℂ` whose image under `φ : ℂ → S` is the union of `k ≥ 3`
cyclically linked edges `e : Fin k → Fin G.numEdges` meeting at pairwise distinct vertices,
constructs a homeomorphism `regularPolygon k ≃ₜ filledHull Γ` matching each boundary side
`regularPolyParam k r t` with the preimage of `G.edge (e r) (orientParam (dir r) t)`. -/
private lemma exists_regularPolygon_homeomorph_filledHull
    {S : Type*} [TopologicalSpace S]
    (G : EmbeddedSurfaceGraph S) {φ : ℂ → S} (hφ : IsOpenEmbedding φ)
    {k : ℕ} (hk : 3 ≤ k) [NeZero k]
    {e : Fin k → Fin G.numEdges} (he_inj : Function.Injective e)
    {dir : Fin k → Bool}
    (hcyc : ∀ r : Fin k,
      G.edge (e r) (orientParam (dir r) 1) =
      G.edge (e (r + 1)) (orientParam (dir (r + 1)) 0))
    (hvinj : Function.Injective (fun r : Fin k ↦ G.edge (e r) (orientParam (dir r) 0)))
    {Γ : Set ℂ} (hΓ : IsJordanCurve Γ)
    (hφΓ : φ '' Γ = ⋃ r : Fin k, range (G.edge (e r))) :
    ∃ h : regularPolygon k ≃ₜ filledHull Γ,
      ∀ (r : Fin k) (t : I),
        φ (h ⟨regularPolyParam k r t, regularPolyParam_mem_regularPolygon k r t⟩).val =
          G.edge (e r) (orientParam (dir r) t) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: lift each oriented edge continuously into `ℂ`.
  have hlift : ∀ r : Fin k, ∃ α : C(I, ℂ),
      ∀ t : I, φ (α t) = G.edge (e r) (orientParam (dir r) t) := by
    intro r
    have hcont_ori : Continuous (fun t : I ↦ orientParam (dir r) t) := by
      cases hdir : dir r
      · simp only [orientParam_false]; exact unitInterval.continuous_symm
      · simp only [orientParam_true]; exact continuous_id
    have hex : ∀ t : I, ∃ z : ℂ, φ z = G.edge (e r) (orientParam (dir r) t) := fun t ↦ by
      have hmem : G.edge (e r) (orientParam (dir r) t) ∈ φ '' Γ :=
        hφΓ.symm ▸ mem_iUnion.mpr ⟨r, mem_range_self _⟩
      obtain ⟨z, -, hz⟩ := hmem
      exact ⟨z, hz⟩
    let αf : I → ℂ := fun t ↦ (hex t).choose
    have hαf : ∀ t : I, φ (αf t) = G.edge (e r) (orientParam (dir r) t) :=
      fun t ↦ (hex t).choose_spec
    have hαf_cont : Continuous αf := by
      rw [hφ.isInducing.continuous_iff]
      have hfun : φ ∘ αf = fun t ↦ G.edge (e r) (orientParam (dir r) t) := funext hαf
      rw [hfun]; exact (G.edge (e r)).continuous.comp hcont_ori
    exact ⟨⟨αf, hαf_cont⟩, hαf⟩
  choose α hφα using hlift
  have hα_cyc : ∀ r : Fin k, α r 1 = α (r + 1) 0 := fun r ↦
    hφ.injective ((hφα r 1).trans ((hcyc r).trans (hφα (r + 1) 0).symm))
  have hfin_add_one : ∀ (m : ℕ) (hm : m < k),
      (⟨m, hm⟩ + 1 : Fin k) = if h : m + 1 < k then ⟨m + 1, h⟩ else ⟨0, by omega⟩ := by
    intro m hm; apply Fin.ext
    change (m + 1 % k) % k = _
    rw [Nat.mod_eq_of_lt (by omega : 1 < k)]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : m + 1 = k := by omega
      rw [this, Nat.mod_self]
  let clampI (u : ℝ) : I :=
    ⟨max 0 (min 1 u), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_eq : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (clampI u : ℝ) = u := fun u h0 h1 ↦ by
    change max 0 (min 1 u) = u
    rw [min_eq_right h1, max_eq_right h0]
  -- Step 2: continuous loop `γ : ℝ → ℂ` on `[0, k]` tracing `Γ`.
  let γ : ℝ → ℂ := fun x ↦
    if hx : 0 ≤ x ∧ x < (k : ℝ) then
      α ⟨Nat.floor x, (Nat.floor_lt hx.1).mpr hx.2⟩ (clampI (x - (Nat.floor x : ℝ)))
    else α ⟨0, by omega⟩ 0
  have hγ_seg : ∀ (m : ℕ) (hm : m < k) (x : ℝ),
      x ∈ Icc (m : ℝ) ((m : ℝ) + 1) →
      γ x = α ⟨m, hm⟩ (clampI (x - (m : ℝ))) := by
    intro m hm x ⟨hxm, hxm1⟩
    by_cases hlt : x < (m : ℝ) + 1
    · have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg m) hxm
      have hxk : x < (k : ℝ) := lt_of_lt_of_le hlt (by exact_mod_cast hm)
      have hfl : Nat.floor x = m := Nat.floor_eq_iff hx0 |>.mpr ⟨hxm, hlt⟩
      dsimp only [γ]; split_ifs with h
      · have hr : (⟨Nat.floor x, (Nat.floor_lt h.1).mpr h.2⟩ : Fin k) = ⟨m, hm⟩ :=
          Fin.ext hfl
        have ht : clampI (x - (Nat.floor x : ℝ)) = clampI (x - (m : ℝ)) :=
          Subtype.ext (by simp [clampI, hfl])
        exact congr (congrArg (fun r : Fin k ↦ (α r : I → ℂ)) hr) ht
      · exact (h ⟨hx0, hxk⟩).elim
    · have hxeq : x = (m : ℝ) + 1 := le_antisymm hxm1 (not_lt.mp hlt)
      have hcl1 : clampI (x - (m : ℝ)) = 1 := Subtype.ext (by
        rw [hxeq, add_sub_cancel_left]; exact hclamp_eq 1 (by norm_num) le_rfl)
      rw [hcl1, hα_cyc ⟨m, hm⟩, hfin_add_one m hm]
      by_cases hm1 : m + 1 < k
      · have hx0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hxk : x < (k : ℝ) := by rw [hxeq]; exact_mod_cast hm1
        have hfl : Nat.floor x = m + 1 := by
          rw [hxeq, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
        dsimp only [γ]; split_ifs with h1
        · have hr : (⟨Nat.floor x, (Nat.floor_lt h1.1).mpr h1.2⟩ : Fin k) = ⟨m + 1, hm1⟩ :=
            Fin.ext hfl
          have ht : clampI (x - (Nat.floor x : ℝ)) = 0 := Subtype.ext (by
            rw [hfl, hxeq]; push_cast; rw [sub_self]; exact hclamp_eq 0 le_rfl (by norm_num))
          exact congr (congrArg (fun r : Fin k ↦ (α r : I → ℂ)) hr) ht
        · exact (h1 ⟨hx0, hxk⟩).elim
      · have hxk : ¬ x < (k : ℝ) := by
          have : m + 1 = k := by omega
          rw [hxeq, show (m : ℝ) + 1 = (k : ℝ) by exact_mod_cast this]; exact lt_irrefl _
        dsimp only [γ]; split_ifs with h1
        · exact (hxk h1.2).elim
        · rfl
  have hcont_seg : ∀ (m : ℕ) (hm : m < k), ContinuousOn γ (Icc (m : ℝ) ((m : ℝ) + 1)) := by
    intro m hm
    have hcont : Continuous (fun x : ℝ ↦ α ⟨m, hm⟩ (clampI (x - (m : ℝ)))) := by
      refine (α ⟨m, hm⟩).continuous.comp (Continuous.subtype_mk ?_ _)
      exact continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))
    exact hcont.continuousOn.congr (fun x hx ↦ hγ_seg m hm x hx)
  have hcont_prefix : ∀ n : ℕ, n ≤ k → ContinuousOn γ (Icc (0 : ℝ) (n : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro _; rw [Nat.cast_zero, Icc_self]; exact continuousOn_singleton _ _
    | succ m ih =>
      intro hmk
      have hU : Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) =
          Icc (0 : ℝ) (m : ℝ) ∪ Icc (m : ℝ) ((m : ℝ) + 1) := by
        rw [Nat.cast_succ, Icc_union_Icc_eq_Icc (Nat.cast_nonneg m) (by linarith)]
      rw [hU]
      exact (ih (by omega)).union_of_isClosed (hcont_seg m (by omega)) isClosed_Icc isClosed_Icc
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) (k : ℝ)) := hcont_prefix k le_rfl
  have hγ_closed : γ 0 = γ (k : ℝ) := by
    have h0 : γ 0 = α ⟨0, by omega⟩ 0 := by
      have := hγ_seg 0 (by omega) 0 ⟨by norm_num, by norm_num⟩
      simpa [clampI] using this
    have hk_eq : γ (k : ℝ) = α ⟨0, by omega⟩ 0 := by simp [γ]
    exact h0.trans hk_eq.symm
  have hγ_inj : InjOn γ (Ico (0 : ℝ) (k : ℝ)) := by
    intro x hx y hy hxy
    let rx : Fin k := ⟨Nat.floor x, (Nat.floor_lt hx.1).mpr hx.2⟩
    let ry : Fin k := ⟨Nat.floor y, (Nat.floor_lt hy.1).mpr hy.2⟩
    let tx : I := clampI (x - (Nat.floor x : ℝ))
    let ty : I := clampI (y - (Nat.floor y : ℝ))
    have htx_val : (tx : ℝ) = x - (Nat.floor x : ℝ) :=
      hclamp_eq _ (sub_nonneg.mpr (Nat.floor_le hx.1)) (by linarith [Nat.lt_floor_add_one x])
    have hty_val : (ty : ℝ) = y - (Nat.floor y : ℝ) :=
      hclamp_eq _ (sub_nonneg.mpr (Nat.floor_le hy.1)) (by linarith [Nat.lt_floor_add_one y])
    have htx_lt1 : tx < 1 := by
      change (tx : ℝ) < 1; rw [htx_val]; linarith [Nat.lt_floor_add_one x]
    have hty_lt1 : ty < 1 := by
      change (ty : ℝ) < 1; rw [hty_val]; linarith [Nat.lt_floor_add_one y]
    have hγx : γ x = α rx tx := by simp [γ, hx.1, hx.2, rx, tx]
    have hγy : γ y = α ry ty := by simp [γ, hy.1, hy.2, ry, ty]
    have hφeq : G.edge (e rx) (orientParam (dir rx) tx) =
        G.edge (e ry) (orientParam (dir ry) ty) := by
      rw [← hφα rx tx, ← hφα ry ty, ← hγx, ← hγy, hxy]
    have hori_Ioo : ∀ (b : Bool) (t : I),
        (0 : I) < t → t < 1 → orientParam b t ∈ Ioo (0 : I) 1 := by
      intro b t ht0 ht1; cases b
      · simp only [orientParam_false]
        exact ⟨show (0 : ℝ) < 1 - (t : ℝ) by linarith [show (t : ℝ) < 1 from ht1],
          show 1 - (t : ℝ) < 1 by linarith [show (0 : ℝ) < (t : ℝ) from ht0]⟩
      · exact ⟨ht0, ht1⟩
    by_cases hrx_ry : rx = ry
    · have hfl_eq : Nat.floor x = Nat.floor y := congrArg Fin.val hrx_ry
      rw [hrx_ry] at hφeq
      have ht_eq : orientParam (dir ry) tx = orientParam (dir ry) ty :=
        (G.edge_injective (e ry)) hφeq
      have htx_ty : tx = ty := by
        cases h : dir ry <;> simp only [h, orientParam_true, orientParam_false] at ht_eq
        · exact unitInterval.symm_involutive.injective ht_eq
        · exact ht_eq
      have hv_eq := congrArg Subtype.val htx_ty
      rw [htx_val, hty_val, hfl_eq] at hv_eq; linarith
    · have hene : e rx ≠ e ry := fun h ↦ hrx_ry (he_inj h)
      by_cases htx0 : tx = 0
      · by_cases hty0 : ty = 0
        · rw [htx0, hty0] at hφeq; exact (hrx_ry (hvinj hφeq)).elim
        · have hty_pos : (0 : I) < ty := lt_of_le_of_ne ty.property.1 (Ne.symm hty0)
          exact (G.edge_open_disjoint_edge (e ry) (e rx) hene.symm
            (orientParam (dir ry) ty) (hori_Ioo _ _ hty_pos hty_lt1)
            (orientParam (dir rx) tx) hφeq.symm).elim
      · have htx_pos : (0 : I) < tx := lt_of_le_of_ne tx.property.1 (Ne.symm htx0)
        exact (G.edge_open_disjoint_edge (e rx) (e ry) hene
          (orientParam (dir rx) tx) (hori_Ioo _ _ htx_pos htx_lt1)
          (orientParam (dir ry) ty) hφeq).elim
  have hγ_img : γ '' Icc (0 : ℝ) (k : ℝ) = Γ := by
    ext z; constructor
    · rintro ⟨x, -, rfl⟩
      have hmem : φ (γ x) ∈ φ '' Γ := by
        rw [hφΓ]; dsimp only [γ]; split_ifs with hlt
        · let r : Fin k := ⟨Nat.floor x, (Nat.floor_lt hlt.1).mpr hlt.2⟩
          rw [hφα r _]; exact mem_iUnion.mpr ⟨r, mem_range_self _⟩
        · rw [hφα ⟨0, by omega⟩ 0]
          exact mem_iUnion.mpr ⟨⟨0, by omega⟩, mem_range_self _⟩
      obtain ⟨w, hwΓ, hweq⟩ := hmem
      exact hφ.injective hweq ▸ hwΓ
    · intro hzΓ
      have hmem : φ z ∈ ⋃ r : Fin k, range (G.edge (e r)) := hφΓ ▸ ⟨z, hzΓ, rfl⟩
      obtain ⟨r, t, ht⟩ := mem_iUnion.mp hmem
      let s : I := orientParam (dir r) t
      let x : ℝ := (r.val : ℝ) + (s : ℝ)
      have hx_seg : x ∈ Icc (r.val : ℝ) ((r.val : ℝ) + 1) :=
        ⟨by linarith [s.property.1], by linarith [s.property.2]⟩
      have hx_Icc : x ∈ Icc (0 : ℝ) (k : ℝ) := by
        have hrk : (r.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast r.isLt
        exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) r.val, s.property.1],
          by linarith [s.property.2]⟩
      refine ⟨x, hx_Icc, hφ.injective ?_⟩
      rw [hγ_seg r.val r.isLt x hx_seg]
      have hcl : clampI (x - (r.val : ℝ)) = s := Subtype.ext (by
        rw [show x - (r.val : ℝ) = (s : ℝ) by ring]
        exact hclamp_eq s.val s.property.1 s.property.2)
      rw [hcl, hφα r s, orientParam_orientParam, ht]
  -- Step 3: Schoenflies ambient homeomorphism `Ψ : ℂ ≃ₜ ℂ` sending `sphere 0 1 ↦ Γ`.
  obtain ⟨p₀, hp₀⟩ := hΓ.isConnected_jordanInside.nonempty
  obtain ⟨Ψ, -, hΨS, -, -⟩ :=
    hΓ.exists_homeomorph_image_sphere_of_mem (mem_jordanInside_iff.mp hp₀)
  have hΨ_fill : Ψ '' closedBall (0 : ℂ) 1 = filledHull Γ := by
    have hfs : filledHull (sphere (0 : ℂ) 1) = closedBall (0 : ℂ) 1 := by
      rw [← (isJordanCurve_sphere (0 : ℂ) zero_lt_one).closure_jordanInside,
        jordanInside_sphere (0 : ℂ) zero_le_one, closure_ball (0 : ℂ) one_ne_zero]
    rw [← hfs, image_filledHull_homeomorph, hΨS]
  have hΨ_symm_Γ : ∀ z ∈ Γ, Ψ.symm z ∈ sphere (0 : ℂ) 1 := fun z hz ↦ by
    obtain ⟨w, hwS, rfl⟩ := hΨS.symm.subset hz
    simpa using hwS
  -- Step 4: polar map `targetPolar : I × I → closedBall 0 1` matching `diskPolarMap` fibers.
  let g : I → ℂ := fun u ↦ Ψ.symm (γ ((k : ℝ) * (u : ℝ)))
  have hg_cont : Continuous g := by
    refine Ψ.symm.continuous.comp ?_
    have hmul : Continuous (fun u : I ↦ (k : ℝ) * (u : ℝ)) :=
      continuous_const.mul continuous_subtypeVal
    refine hγ_cont.comp_continuous hmul fun u ↦ ⟨mul_nonneg hk_pos.le u.property.1, ?_⟩
    nlinarith [u.property.2]
  have hg_sphere : ∀ u : I, g u ∈ sphere (0 : ℂ) 1 := fun u ↦
    hΨ_symm_Γ _ (hγ_img ▸ ⟨(k : ℝ) * (u : ℝ),
      ⟨mul_nonneg hk_pos.le u.property.1, by nlinarith [u.property.2]⟩, rfl⟩)
  have hg_norm : ∀ u : I, ‖g u‖ = 1 := fun u ↦ by
    simpa [Metric.mem_sphere, dist_zero_right] using hg_sphere u
  have hg_surj : ∀ w ∈ sphere (0 : ℂ) 1, ∃ u : I, g u = w := fun w hw ↦ by
    have hΨw : Ψ w ∈ Γ := hΨS ▸ ⟨w, hw, rfl⟩
    obtain ⟨x, ⟨hx0, hxk⟩, hxeq⟩ := hγ_img.symm.subset hΨw
    refine ⟨⟨x / (k : ℝ), div_nonneg hx0 hk_pos.le, (div_le_one hk_pos).mpr hxk⟩, ?_⟩
    dsimp only [g]
    rw [mul_div_cancel₀ x hk_pos.ne', hxeq, Ψ.symm_apply_apply]
  have hg_eq_iff : ∀ u v : I,
      g u = g v ↔ u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
    intro u v; constructor
    · intro heq
      have hγeq : γ ((k : ℝ) * (u : ℝ)) = γ ((k : ℝ) * (v : ℝ)) := Ψ.symm.injective heq
      by_cases hu1 : u = 1
      · by_cases hv1 : v = 1
        · exact Or.inl (hu1.trans hv1.symm)
        · right; right; refine ⟨hu1, ?_⟩
          have hv_lt : (k : ℝ) * (v : ℝ) < (k : ℝ) := by
            have hv_lt1 : (v : ℝ) < 1 := lt_of_le_of_ne v.property.2 (fun h ↦ hv1 (Subtype.ext h))
            nlinarith
          have h0 : γ 0 = γ ((k : ℝ) * (v : ℝ)) := by
            rw [hγ_closed, ← mul_one (k : ℝ)]; simpa [hu1] using hγeq
          have hkv0 : (0 : ℝ) = (k : ℝ) * (v : ℝ) :=
            hγ_inj ⟨le_rfl, hk_pos⟩ ⟨mul_nonneg hk_pos.le v.property.1, hv_lt⟩ h0
          exact Subtype.ext ((mul_eq_zero.mp hkv0.symm).resolve_left hk_pos.ne')
      · by_cases hv1 : v = 1
        · right; left; refine ⟨?_, hv1⟩
          have hu_lt : (k : ℝ) * (u : ℝ) < (k : ℝ) := by
            have hu_lt1 : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 (fun h ↦ hu1 (Subtype.ext h))
            nlinarith
          have h0 : γ ((k : ℝ) * (u : ℝ)) = γ 0 := by
            rw [hγ_closed, ← mul_one (k : ℝ)]; simpa [hv1] using hγeq
          have hku0 : (k : ℝ) * (u : ℝ) = 0 :=
            hγ_inj ⟨mul_nonneg hk_pos.le u.property.1, hu_lt⟩ ⟨le_rfl, hk_pos⟩ h0
          exact Subtype.ext ((mul_eq_zero.mp hku0).resolve_left hk_pos.ne')
        · left
          have hu_lt : (k : ℝ) * (u : ℝ) < (k : ℝ) := by
            have : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 (fun h ↦ hu1 (Subtype.ext h))
            nlinarith
          have hv_lt : (k : ℝ) * (v : ℝ) < (k : ℝ) := by
            have : (v : ℝ) < 1 := lt_of_le_of_ne v.property.2 (fun h ↦ hv1 (Subtype.ext h))
            nlinarith
          have hkuv : (k : ℝ) * (u : ℝ) = (k : ℝ) * (v : ℝ) :=
            hγ_inj ⟨mul_nonneg hk_pos.le u.property.1, hu_lt⟩
              ⟨mul_nonneg hk_pos.le v.property.1, hv_lt⟩ hγeq
          exact Subtype.ext (mul_left_cancel₀ hk_pos.ne' hkuv)
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · dsimp only [g]; rw [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one, hγ_closed]
      · dsimp only [g]; rw [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one, hγ_closed]
  let targetPolar : I × I → Metric.closedBall (0 : ℂ) 1 := fun ru ↦
    ⟨(ru.1 : ℝ) • g ru.2, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg ru.1.property.1, hg_norm, mul_one]
      exact ru.1.property.2⟩
  have htp_cont : Continuous targetPolar :=
    Continuous.subtype_mk ((continuous_subtypeVal.comp continuous_fst).smul
      (hg_cont.comp continuous_snd)) _
  have htp_surj : Function.Surjective targetPolar := by
    intro z
    by_cases hz0 : z.val = 0
    · refine ⟨(0, 0), Subtype.ext ?_⟩
      change (0 : ℝ) • g 0 = z.val; rw [zero_smul, hz0]
    · have hnorm_pos : 0 < ‖z.val‖ := norm_pos_iff.mpr hz0
      have hnorm_le : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
      have hunit : (‖z.val‖⁻¹ : ℝ) • z.val ∈ sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
          (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
      obtain ⟨u, hu⟩ := hg_surj _ hunit
      refine ⟨(⟨‖z.val‖, hnorm_pos.le, hnorm_le⟩, u), Subtype.ext ?_⟩
      change ‖z.val‖ • g u = z.val
      rw [hu, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
  have htp_quot : Topology.IsQuotientMap targetPolar := by
    have _ : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    exact Topology.IsQuotientMap.of_surjective_continuous htp_surj htp_cont
  have htp_eq : ∀ a b : I × I,
      diskPolarMap a = diskPolarMap b ↔ targetPolar a = targetPolar b := by
    intro a b
    rw [diskPolarMap_eq_iff, Subtype.ext_iff (a1 := targetPolar a)]
    change _ ↔ (a.1 : ℝ) • g a.2 = (b.1 : ℝ) • g b.2
    constructor
    · rintro (⟨ha, hb⟩ | ⟨hr, h2⟩)
      · simp [ha, hb]
      · rw [hr, (hg_eq_iff a.2 b.2).mpr h2]
    · intro h
      have hnorm := congrArg norm h
      simp only [norm_smul, Real.norm_of_nonneg a.1.property.1,
        Real.norm_of_nonneg b.1.property.1, hg_norm, mul_one] at hnorm
      have hr : a.1 = b.1 := Subtype.ext hnorm
      by_cases ha0 : (a.1 : ℝ) = 0
      · exact Or.inl ⟨Subtype.ext ha0, hr ▸ Subtype.ext ha0⟩
      · right; refine ⟨hr, ?_⟩
        rw [hr] at h
        have hba0 : (b.1 : ℝ) ≠ 0 := hr ▸ ha0
        have hgeq : g a.2 = g b.2 := by simpa [Complex.real_smul, hba0] using h
        exact (hg_eq_iff a.2 b.2).mp hgeq
  let H : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
    homeomorphOfIsQuotientMap diskPolarMap_isQuotientMap htp_quot htp_eq
  let Ψ_disk : Metric.closedBall (0 : ℂ) 1 ≃ₜ filledHull Γ :=
    { toFun := fun z ↦ ⟨Ψ z.val, hΨ_fill ▸ ⟨z.val, z.property, rfl⟩⟩
      invFun := fun w ↦ ⟨Ψ.symm w.val, by
        obtain ⟨z, hz, hzeq⟩ := hΨ_fill.symm.subset w.property
        simpa [← hzeq] using hz⟩
      left_inv := fun z ↦ Subtype.ext (Ψ.symm_apply_apply z.val)
      right_inv := fun w ↦ Subtype.ext (Ψ.apply_symm_apply w.val)
      continuous_toFun := Continuous.subtype_mk (Ψ.continuous.comp continuous_subtypeVal) _
      continuous_invFun := by
        exact (Ψ.symm.continuous.comp continuous_subtypeVal).subtype_mk fun w ↦ by
          obtain ⟨z, hz, hzeq⟩ := hΨ_fill.symm.subset w.property
          simpa [← hzeq] using hz }
  let h : regularPolygon k ≃ₜ filledHull Γ :=
    ((diskToRegularPolygon k hk).symm.trans H).trans Ψ_disk
  refine ⟨h, fun r t ↦ ?_⟩
  let u : I := ⟨((r.val : ℝ) + (t : ℝ)) / (k : ℝ),
    div_nonneg (add_nonneg (Nat.cast_nonneg _) t.property.1) hk_pos.le,
    (div_le_one hk_pos).mpr (by
      have : (r.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast r.isLt
      linarith [t.property.2])⟩
  have hdp : diskPolarMap (1, u) = ⟨diskArc k r t, diskArc_mem_closedBall k r t⟩ := by
    apply Subtype.ext
    change (diskPolarMap (1, u)).val = diskArc k r t
    rw [diskPolarMap_val, diskArc_def]
    simp only [Set.Icc.coe_one, one_smul, u]
    congr 1; push_cast; ring
  have hreg : (diskToRegularPolygon k hk).symm
      ⟨regularPolyParam k r t, regularPolyParam_mem_regularPolygon k r t⟩ =
      diskPolarMap (1, u) := by
    rw [hdp]
    have hda : diskToRegularPolygon k hk ⟨diskArc k r t, diskArc_mem_closedBall k r t⟩ =
        ⟨regularPolyParam k r t, regularPolyParam_mem_regularPolygon k r t⟩ :=
      Subtype.ext (diskToRegularPolygon_diskArc k hk r t)
    rw [← hda, Homeomorph.symm_apply_apply]
  have hH : H (diskPolarMap (1, u)) = targetPolar (1, u) :=
    homeomorphOfIsQuotientMap_apply diskPolarMap_isQuotientMap htp_quot htp_eq (1, u)
  have hval : (h ⟨regularPolyParam k r t, regularPolyParam_mem_regularPolygon k r t⟩).val =
      γ ((r.val : ℝ) + (t : ℝ)) := by
    change Ψ (H ((diskToRegularPolygon k hk).symm _)).val = _
    rw [hreg, hH]
    change Ψ (((1 : I) : ℝ) • g u) = _
    rw [Set.Icc.coe_one, one_smul]
    dsimp only [g, u]
    rw [mul_div_cancel₀ _ hk_pos.ne', Ψ.apply_symm_apply]
  rw [hval, hγ_seg r.val r.isLt ((r.val : ℝ) + (t : ℝ))
    ⟨by linarith [t.property.1], by linarith [t.property.2]⟩]
  have hcl : clampI ((r.val : ℝ) + (t : ℝ) - (r.val : ℝ)) = t := Subtype.ext (by
    rw [add_sub_cancel_left]; exact hclamp_eq t.val t.property.1 t.property.2)
  rw [hcl, hφα r t]

/-- Packaged polygonal chart and boundary cycle for a single complementary face `F`. -/
private structure FacePolyCell {S : Type} [TopologicalSpace S]
    {N : ℕ} (φ : Fin N → ℂ → S) (G : EmbeddedSurfaceGraph S) (F : Set S) where
  chart : Fin N
  sides : ℕ
  sides_ge : 3 ≤ sides
  edgeSeq : Fin sides → Fin G.numEdges
  dirSeq : Fin sides → Bool
  curve : Set ℂ
  closure_eq : closure F = φ chart '' filledHull curve
  frontier_eq : frontier F = φ chart '' curve
  image_curve : φ chart '' curve = ⋃ r : Fin sides, range (G.edge (edgeSeq r))
  mem_faceEdges_iff : ∀ e : Fin G.numEdges,
    G.edge e unitMidpoint ∈ frontier F ↔ e ∈ range edgeSeq
  edgeSeq_inj : Function.Injective edgeSeq
  polyHomeo : regularPolygon sides ≃ₜ filledHull curve
  poly_edge : ∀ (r : Fin sides) (t : I),
    have _ : NeZero sides := ⟨by have := sides_ge; omega⟩
    φ chart (polyHomeo ⟨regularPolyParam sides r t,
      regularPolyParam_mem_regularPolygon sides r t⟩).val =
      G.edge (edgeSeq r) (orientParam (dirSeq r) t)

private lemma exists_facePolyCell
    {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [DecidableEq S]
    {N : ℕ} {φ : Fin N → ℂ → S}
    (hφ_open : ∀ i, IsOpenEmbedding (φ i)) (hφ_cov : ⋃ i, φ i '' ball (0 : ℂ) 1 = univ)
    (G : EmbeddedSurfaceGraph S) (hconn : IsConnected G.carrier)
    (hcc : G.CycleCover) (hfid : G.FaceInDisks φ) (hesc : G.ChartEscape φ)
    (hdeg : ∀ v ∈ G.verts, 2 ≤ (G.incEdges v).card ∧ (G.incEdges v).card ≤ 3)
    (hsimple : ∀ i j : Fin G.numEdges, i ≠ j →
      ({G.edge i 0, G.edge i 1} : Set S) ≠ {G.edge j 0, G.edge j 1})
    {F : Set S} (hF : ∃ x ∈ G.carrierᶜ, F = connectedComponentIn G.carrierᶜ x) :
    Nonempty (FacePolyCell φ G F) := by
  classical
  obtain ⟨x₀, hx₀, rfl⟩ := hF
  obtain ⟨i, k, hk, e, dir, Γ, hΓ_J, -, -, hcl_eq, hfr_eq, hφΓ, hFE_eq,
    he_inj, hcyc, hvinj⟩ :=
    exists_face_boundary_cycle hφ_open hφ_cov G hconn hcc hfid hesc hdeg hsimple hx₀
  have _ : NeZero k := ⟨by omega⟩
  obtain ⟨h, hh⟩ :=
    exists_regularPolygon_homeomorph_filledHull G (hφ_open i) hk he_inj hcyc hvinj hΓ_J hφΓ
  refine ⟨⟨i, k, hk, e, dir, Γ, hcl_eq, hfr_eq, hφΓ, fun e' ↦ ?_, he_inj, h, hh⟩⟩
  rw [← mem_faceEdges_iff G (connectedComponentIn G.carrierᶜ x₀) e', hFE_eq]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_range, eq_comm]

/-- Assemble a `CellularSurfaceComplex S` from a simple connected cubic embedded surface graph. -/
private lemma exists_cellularSurfaceComplex_of_graph
    {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [DecidableEq S]
    {N : ℕ} {φ : Fin N → ℂ → S}
    (hφ_open : ∀ i, IsOpenEmbedding (φ i)) (hφ_cov : ⋃ i, φ i '' ball (0 : ℂ) 1 = univ)
    (G : EmbeddedSurfaceGraph S) (hconn : IsConnected G.carrier)
    (hcc : G.CycleCover) (hfid : G.FaceInDisks φ) (hesc : G.ChartEscape φ)
    (hdeg : ∀ v ∈ G.verts, 2 ≤ (G.incEdges v).card ∧ (G.incEdges v).card ≤ 3)
    (hsimple : ∀ i j : Fin G.numEdges, i ≠ j →
      ({G.edge i 0, G.edge i 1} : Set S) ≠ {G.edge j 0, G.edge j 1}) :
    Nonempty (CellularSurfaceComplex S) := by
  classical
  let Face : Type := {F : Set S // ∃ x ∈ G.carrierᶜ, F = connectedComponentIn G.carrierᶜ x}
  let cell (f : Face) : FacePolyCell φ G f.val :=
    (exists_facePolyCell hφ_open hφ_cov G hconn hcc hfid hesc hdeg hsimple f.property).some
  let sides (f : Face) : ℕ := (cell f).sides
  have hsides_ge : ∀ f : Face, 3 ≤ sides f := fun f ↦ (cell f).sides_ge
  have hNZ : ∀ f : Face, NeZero (sides f) := fun f ↦ ⟨by have := hsides_ge f; omega⟩
  have hedge_faces : ∀ e : Fin G.numEdges,
      ∃ y₁ y₂ : S, y₁ ∈ G.carrierᶜ ∧ y₂ ∈ G.carrierᶜ ∧
        connectedComponentIn G.carrierᶜ y₁ ≠ connectedComponentIn G.carrierᶜ y₂ ∧
        (∀ x ∈ G.carrierᶜ,
          G.edge e unitMidpoint ∈ frontier (connectedComponentIn G.carrierᶜ x) ↔
            connectedComponentIn G.carrierᶜ x = connectedComponentIn G.carrierᶜ y₁ ∨
            connectedComponentIn G.carrierᶜ x = connectedComponentIn G.carrierᶜ y₂) := by
    intro e
    obtain ⟨y₁, y₂, hy₁, hy₂, hne, hiff, hfr⟩ :=
      exists_unique_two_faces_of_edge hφ_open hφ_cov G hcc hfid e
    refine ⟨y₁, y₂, hy₁, hy₂, hne, fun x hx ↦ ⟨fun hmid ↦
      (hiff unitMidpoint unitMidpoint_mem_Ioo_cc x hx).mp (frontier_subset_closure hmid), ?_⟩⟩
    rintro (h1 | h2)
    · rw [h1]; exact (hfr (mem_range_self unitMidpoint)).1
    · rw [h2]; exact (hfr (mem_range_self unitMidpoint)).2
  have hFace_finite : Finite Face := by
    let fPair : Face → Fin G.numEdges × Bool := fun f ↦
      let e0 := (cell f).edgeSeq ⟨0, by have := (cell f).sides_ge; omega⟩
      (e0, decide (f.val = connectedComponentIn G.carrierᶜ (hedge_faces e0).choose))
    refine Finite.of_injective fPair fun f g hfg ↦ ?_
    have he_eq : (cell f).edgeSeq ⟨0, by have := (cell f).sides_ge; omega⟩ =
        (cell g).edgeSeq ⟨0, by have := (cell g).sides_ge; omega⟩ := congrArg Prod.fst hfg
    set e0 := (cell f).edgeSeq ⟨0, by have := (cell f).sides_ge; omega⟩
    have hb_eq : decide (f.val = connectedComponentIn G.carrierᶜ (hedge_faces e0).choose) =
        decide (g.val = connectedComponentIn G.carrierᶜ (hedge_faces e0).choose) := by
      have h2 := congrArg Prod.snd hfg; dsimp only [fPair] at h2; rwa [← he_eq] at h2
    have hf_fr : G.edge e0 unitMidpoint ∈ frontier f.val :=
      ((cell f).mem_faceEdges_iff e0).mpr ⟨⟨0, by have := (cell f).sides_ge; omega⟩, rfl⟩
    have hg_fr : G.edge e0 unitMidpoint ∈ frontier g.val :=
      ((cell g).mem_faceEdges_iff e0).mpr ⟨⟨0, by have := (cell g).sides_ge; omega⟩, he_eq.symm⟩
    obtain ⟨xf, hxf, hf_cc⟩ := f.property; obtain ⟨xg, hxg, hg_cc⟩ := g.property
    have hf_or := ((hedge_faces e0).choose_spec.choose_spec.2.2.2 xf hxf).mp (hf_cc ▸ hf_fr)
    have hg_or := ((hedge_faces e0).choose_spec.choose_spec.2.2.2 xg hxg).mp (hg_cc ▸ hg_fr)
    rw [← hf_cc] at hf_or; rw [← hg_cc] at hg_or
    apply Subtype.ext
    by_cases h1 : f.val = connectedComponentIn G.carrierᶜ (hedge_faces e0).choose
    · rw [decide_eq_true h1] at hb_eq
      exact h1.trans (of_decide_eq_true hb_eq.symm).symm
    · rw [decide_eq_false h1] at hb_eq
      have h2 : g.val ≠ connectedComponentIn G.carrierᶜ (hedge_faces e0).choose :=
        of_decide_eq_false hb_eq.symm
      exact (hf_or.resolve_left h1).trans (hg_or.resolve_left h2).symm
  have hFace_nonempty : Nonempty Face := by
    obtain ⟨x_any⟩ := (inferInstance : Nonempty S)
    obtain ⟨i₀, -, -, -⟩ := mem_iUnion.mp (hφ_cov.symm ▸ mem_univ x_any)
    obtain ⟨C, hC_car, hC_J, -⟩ := hesc i₀
    obtain ⟨xC, hxC⟩ := hC_J.nonempty
    have he_ex : ∃ e : Fin G.numEdges, True := by
      rcases (G.mem_carrier_iff xC).mp (hC_car hxC) with hxV | ⟨e, -, -⟩
      · have hpos : 0 < (G.incEdges xC).card := by have := (hdeg xC hxV).1; omega
        obtain ⟨e, -⟩ := Finset.card_pos.mp hpos
        exact ⟨e, trivial⟩
      · exact ⟨e, trivial⟩
    obtain ⟨e₀, -⟩ := he_ex
    obtain ⟨y₁, -, hy₁, -, -, -⟩ := hedge_faces e₀
    exact ⟨⟨connectedComponentIn G.carrierᶜ y₁, y₁, hy₁, rfl⟩⟩
  let Dart : Type := Σ f : Face, Fin (sides f)
  let dartEdge (d : Dart) : Fin G.numEdges := (cell d.1).edgeSeq d.2
  let dartDir (d : Dart) : Bool := (cell d.1).dirSeq d.2
  have hopp_ex : ∀ d : Dart, ∃! d' : Dart, d' ≠ d ∧ dartEdge d' = dartEdge d := by
    intro d; set e := dartEdge d
    obtain ⟨y₁, y₂, hy₁, hy₂, hne12, hiff⟩ := hedge_faces e
    let f₁ : Face := ⟨connectedComponentIn G.carrierᶜ y₁, y₁, hy₁, rfl⟩
    let f₂ : Face := ⟨connectedComponentIn G.carrierᶜ y₂, y₂, hy₂, rfl⟩
    have hf12 : f₁ ≠ f₂ := fun h ↦ hne12 (congrArg Subtype.val h)
    have hmem_face : ∀ f : Face,
        e ∈ range (cell f).edgeSeq ↔ f = f₁ ∨ f = f₂ := fun f ↦ by
      rw [← (cell f).mem_faceEdges_iff e]
      obtain ⟨x, hx, hf⟩ := f.property; rw [hf, hiff x hx]
      exact ⟨fun h ↦ h.imp (fun h1 ↦ Subtype.ext (hf.trans h1))
          (fun h2 ↦ Subtype.ext (hf.trans h2)),
        fun h ↦ h.imp (fun h1 ↦ (congrArg Subtype.val h1).symm.trans hf |>.symm)
          (fun h2 ↦ (congrArg Subtype.val h2).symm.trans hf |>.symm)⟩
    have hd_or : d.1 = f₁ ∨ d.1 = f₂ := (hmem_face d.1).mp ⟨d.2, rfl⟩
    have hf'_ex : ∃ f' : Face, f' ≠ d.1 ∧ e ∈ range (cell f').edgeSeq := by
      rcases hd_or with h1 | h2
      · exact ⟨f₂, fun h ↦ hf12 (h1.symm.trans h.symm), (hmem_face f₂).mpr (Or.inr rfl)⟩
      · exact ⟨f₁, fun h ↦ hf12 (h.trans h2), (hmem_face f₁).mpr (Or.inl rfl)⟩
    obtain ⟨f', hf'_ne, r', hr'_eq⟩ := hf'_ex
    refine ⟨⟨f', r'⟩, ⟨fun h ↦ hf'_ne (congrArg Sigma.fst h), hr'_eq⟩, ?_⟩
    rintro ⟨f'', r''⟩ ⟨hne'', heq''⟩
    have hf''_or : f'' = f₁ ∨ f'' = f₂ := (hmem_face f'').mp ⟨r'', heq''⟩
    have hf'_or : f' = f₁ ∨ f' = f₂ := (hmem_face f').mp ⟨r', hr'_eq⟩
    have hf''_eq : f'' = f' := by
      by_contra hne_f
      have hfd : f'' = d.1 := by
        rcases hd_or with hd1 | hd2 <;> rcases hf'_or with hf'1 | hf'2 <;>
          rcases hf''_or with hf''1 | hf''2
        · exact (hf'_ne (hf'1.trans hd1.symm)).elim
        · exact (hf'_ne (hf'1.trans hd1.symm)).elim
        · exact hf''1.trans hd1.symm
        · exact (hne_f (hf''2.trans hf'2.symm)).elim
        · exact (hne_f (hf''1.trans hf'1.symm)).elim
        · exact hf''2.trans hd2.symm
        · exact (hf'_ne (hf'2.trans hd2.symm)).elim
        · exact (hf'_ne (hf'2.trans hd2.symm)).elim
      rcases d with ⟨fd, rd⟩; dsimp only at hfd heq'' hne''
      subst hfd
      exact hne'' (Sigma.ext rfl (heq_of_eq ((cell f'').edgeSeq_inj heq'')))
    subst hf''_eq
    exact Sigma.ext rfl (heq_of_eq ((cell f'').edgeSeq_inj (heq''.trans hr'_eq.symm)))
  let oppFun (d : Dart) : Dart := (hopp_ex d).choose
  have hopp_ne : ∀ d : Dart, oppFun d ≠ d := fun d ↦ (hopp_ex d).choose_spec.1.1
  have hopp_edge : ∀ d : Dart, dartEdge (oppFun d) = dartEdge d :=
    fun d ↦ (hopp_ex d).choose_spec.1.2
  have hopp_invol : Function.Involutive oppFun := fun d ↦
    ((hopp_ex (oppFun d)).choose_spec.2 d ⟨(hopp_ne d).symm, (hopp_edge d).symm⟩).symm
  let opp : Equiv.Perm Dart := hopp_invol.toPerm
  let sideSign (d : Dart) : Bool := decide (dartDir d = dartDir (opp d))
  have hsideSign_opp : ∀ d : Dart, sideSign (opp d) = sideSign d := fun d ↦ by
    change decide (dartDir (oppFun d) = dartDir (oppFun (oppFun d))) =
      decide (dartDir d = dartDir (oppFun d))
    rw [hopp_invol d]; exact decide_eq_decide.mpr eq_comm
  have horient_opp : ∀ (d : Dart) (s : I),
      orientParam (dartDir (opp d)) (orientParam (sideSign d) s) = orientParam (dartDir d) s := by
    intro d s; dsimp only [sideSign]
    cases h1 : dartDir d <;> cases h2 : dartDir (opp d) <;> simp
  let faceMap (f : Face) (z : regularPolygon (sides f)) : S :=
    φ (cell f).chart ((cell f).polyHomeo z).val
  have hmap_cont : ∀ f : Face, Continuous (faceMap f) := fun f ↦
    (hφ_open (cell f).chart).continuous.comp
      (continuous_subtypeVal.comp (cell f).polyHomeo.continuous)
  have hmap_inj : ∀ f : Face, Function.Injective (faceMap f) := fun f ↦
    (hφ_open (cell f).chart).injective.comp
      (Subtype.val_injective.comp (cell f).polyHomeo.injective)
  have hmap_range : ∀ f : Face, range (faceMap f) = closure f.val := fun f ↦ by
    rw [(cell f).closure_eq]; ext x; constructor
    · rintro ⟨z, rfl⟩; exact ⟨((cell f).polyHomeo z).val, ((cell f).polyHomeo z).property, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨(cell f).polyHomeo.symm ⟨w, hw⟩, by simp [faceMap]⟩
  have hmap_surj : ∀ x : S, ∃ (f : Face) (z : regularPolygon (sides f)), faceMap f z = x := by
    intro x
    by_cases hxC : x ∈ G.carrierᶜ
    · let f : Face := ⟨connectedComponentIn G.carrierᶜ x, x, hxC, rfl⟩
      obtain ⟨z, hz⟩ :=
        (hmap_range f).symm.subset (subset_closure (mem_connectedComponentIn hxC))
      exact ⟨f, z, hz⟩
    · have hxG : x ∈ G.carrier := by by_contra h; exact hxC h
      have he_x : ∃ e : Fin G.numEdges, x ∈ range (G.edge e) := by
        rcases (G.mem_carrier_iff x).mp hxG with hxV | ⟨e, t, ht⟩
        · have hpos : 0 < (G.incEdges x).card := by have := (hdeg x hxV).1; omega
          obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
          rcases (G.mem_incEdges_iff x e).mp he with h0 | h1
          · exact ⟨e, 0, h0⟩
          · exact ⟨e, 1, h1⟩
        · exact ⟨e, t, ht⟩
      obtain ⟨e, hx_rng⟩ := he_x
      obtain ⟨y₁, _, hy₁, _, _, _, hfr⟩ :=
        exists_unique_two_faces_of_edge hφ_open hφ_cov G hcc hfid e
      let f : Face := ⟨connectedComponentIn G.carrierᶜ y₁, y₁, hy₁, rfl⟩
      obtain ⟨z, hz⟩ := (hmap_range f).symm.subset (frontier_subset_closure (hfr hx_rng).1)
      exact ⟨f, z, hz⟩
  have hmap_side : ∀ (d : Dart) (s : I),
      have _ : NeZero (sides d.1) := hNZ d.1
      faceMap d.1 ⟨regularPolyParam (sides d.1) d.2 s,
        regularPolyParam_mem_regularPolygon (sides d.1) d.2 s⟩ =
        G.edge (dartEdge d) (orientParam (dartDir d) s) :=
    fun d s ↦ (cell d.1).poly_edge d.2 s
  have hmap_eq_iff : ∀ p q : (Σ f : Face, regularPolygon (sides f)),
      faceMap p.1 p.2 = faceMap q.1 q.2 ↔
        Relation.EqvGen (cellularSideRel sides hsides_ge opp sideSign) p q := by
    intro p q; constructor
    · intro heq
      by_cases hfg : p.1 = q.1
      · rcases p with ⟨fp, zp⟩; rcases q with ⟨fq, zq⟩
        dsimp only at hfg heq; subst hfg
        rw [hmap_inj fp heq]; exact Relation.EqvGen.refl _
      · set x := faceMap p.1 p.2
        have hx_clp : x ∈ closure p.1.val := hmap_range p.1 ▸ ⟨p.2, rfl⟩
        have hx_clq : x ∈ closure q.1.val := hmap_range q.1 ▸ ⟨q.2, heq.symm⟩
        have hxG : x ∈ G.carrier := by
          by_contra hxC
          obtain ⟨xp, -, hfp⟩ := p.1.property; obtain ⟨xq, -, hfq⟩ := q.1.property
          have hnot_frp : x ∉ frontier p.1.val := fun h ↦
            hxC (frontier_face_subset_carrier hφ_open hφ_cov G xp (hfp ▸ h))
          have hnot_frq : x ∉ frontier q.1.val := fun h ↦
            hxC (frontier_face_subset_carrier hφ_open hφ_cov G xq (hfq ▸ h))
          have hxp : x ∈ connectedComponentIn G.carrierᶜ xp := by
            have hop := isOpen_face_of_atlas hφ_open hφ_cov G xp
            rw [← hop.interior_eq, ← hfp]
            by_contra hnot; exact hnot_frp ⟨hx_clp, hnot⟩
          have hxq : x ∈ connectedComponentIn G.carrierᶜ xq := by
            have hop := isOpen_face_of_atlas hφ_open hφ_cov G xq
            rw [← hop.interior_eq, ← hfq]
            by_contra hnot; exact hnot_frq ⟨hx_clq, hnot⟩
          exact hfg (Subtype.ext (hfp.trans
            ((connectedComponentIn_eq hxp).trans (connectedComponentIn_eq hxq).symm |>.trans
              hfq.symm)))
        have hx_frp : x ∈ frontier p.1.val := ⟨hx_clp, fun hint ↦ by
          obtain ⟨xp, -, hfp⟩ := p.1.property
          exact connectedComponentIn_subset G.carrierᶜ xp (hfp ▸ interior_subset hint) hxG⟩
        have hx_frq : x ∈ frontier q.1.val := ⟨hx_clq, fun hint ↦ by
          obtain ⟨xq, -, hfq⟩ := q.1.property
          exact connectedComponentIn_subset G.carrierᶜ xq (hfq ▸ interior_subset hint) hxG⟩
        have hshared : ∃ (e : Fin G.numEdges) (r₁ : Fin (sides p.1)) (r₂ : Fin (sides q.1))
            (t : I), (cell p.1).edgeSeq r₁ = e ∧
              (cell q.1).edgeSeq r₂ = e ∧ G.edge e t = x := by
          by_cases hxV : x ∈ G.verts
          · obtain ⟨xp, hxp, hfp⟩ := p.1.property; obtain ⟨xq, hxq, hfq⟩ := q.1.property
            have hcp : (faceEdges G p.1.val ∩ G.incEdges x).card = 2 := by
              rw [hfp] at hx_frp ⊢
              exact card_faceEdges_inter_incEdges_eq_two hφ_open hφ_cov G hcc hfid hdeg
                hxp hxV hx_frp
            have hcq : (faceEdges G q.1.val ∩ G.incEdges x).card = 2 := by
              rw [hfq] at hx_frq ⊢
              exact card_faceEdges_inter_incEdges_eq_two hφ_open hφ_cov G hcc hfid hdeg
                hxq hxV hx_frq
            have hunion : ((faceEdges G p.1.val ∩ G.incEdges x) ∪
                (faceEdges G q.1.val ∩ G.incEdges x)).card ≤ 3 :=
              (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
                Finset.inter_subset_right)).trans (hdeg x hxV).2
            have hinter_pos : 0 < ((faceEdges G p.1.val ∩ G.incEdges x) ∩
                (faceEdges G q.1.val ∩ G.incEdges x)).card := by
              have hsum := Finset.card_inter_add_card_union
                (faceEdges G p.1.val ∩ G.incEdges x) (faceEdges G q.1.val ∩ G.incEdges x)
              omega
            obtain ⟨e, he⟩ := Finset.card_pos.mp hinter_pos
            obtain ⟨hep, heq'⟩ := Finset.mem_inter.mp he
            obtain ⟨hep_fe, he_inc⟩ := Finset.mem_inter.mp hep
            obtain ⟨heq_fe, -⟩ := Finset.mem_inter.mp heq'
            obtain ⟨r₁, hr₁⟩ := ((cell p.1).mem_faceEdges_iff e).mp
              ((mem_faceEdges_iff G p.1.val e).mp hep_fe)
            obtain ⟨r₂, hr₂⟩ := ((cell q.1).mem_faceEdges_iff e).mp
              ((mem_faceEdges_iff G q.1.val e).mp heq_fe)
            rcases (G.mem_incEdges_iff x e).mp he_inc with h0 | h1
            · exact ⟨e, r₁, r₂, 0, hr₁, hr₂, h0⟩
            · exact ⟨e, r₁, r₂, 1, hr₁, hr₂, h1⟩
          · have hx_ed : ∃ e : Fin G.numEdges, ∃ t ∈ Ioo (0 : I) 1, G.edge e t = x := by
              rcases (G.mem_carrier_iff x).mp hxG with hv | ⟨e, t, ht⟩
              · exact (hxV hv).elim
              · have ht0 : t ≠ 0 := fun h0 ↦ hxV (ht ▸ h0 ▸ (G.edge_endpoints e).1)
                have ht1 : t ≠ 1 := fun h1 ↦ hxV (ht ▸ h1 ▸ (G.edge_endpoints e).2)
                exact ⟨e, t, ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0),
                  lt_of_le_of_ne t.property.2 ht1⟩, ht⟩
            obtain ⟨e, t, ht_Ioo, htx⟩ := hx_ed
            have hfind : ∀ f : Face, x ∈ frontier f.val →
                ∃ r : Fin (sides f), (cell f).edgeSeq r = e := by
              intro f hfrf; rw [(cell f).frontier_eq, (cell f).image_curve] at hfrf
              obtain ⟨r, u, hu⟩ := mem_iUnion.mp hfrf
              refine ⟨r, ?_⟩
              by_contra hne
              exact G.edge_open_disjoint_edge e ((cell f).edgeSeq r) (Ne.symm hne) t ht_Ioo u
                (htx.trans hu.symm)
            obtain ⟨r₁, hr₁⟩ := hfind p.1 hx_frp
            obtain ⟨r₂, hr₂⟩ := hfind q.1 hx_frq
            exact ⟨e, r₁, r₂, t, hr₁, hr₂, htx⟩
        obtain ⟨e, r₁, r₂, t, hr₁, hr₂, htx⟩ := hshared
        let d₁ : Dart := ⟨p.1, r₁⟩
        let d₂ : Dart := ⟨q.1, r₂⟩
        have hd2_eq : opp d₁ = d₂ :=
          ((hopp_ex d₁).choose_spec.2 d₂
            ⟨fun h ↦ hfg (congrArg Sigma.fst h).symm, hr₂.trans hr₁.symm⟩).symm
        let s : I := orientParam (dartDir d₁) t
        have _ : NeZero (sides d₁.1) := hNZ d₁.1
        have _ : NeZero (sides (opp d₁).1) := hNZ (opp d₁).1
        have hp2 : p.2.val = regularPolyParam (sides d₁.1) d₁.2 s := by
          have hmap1 : faceMap p.1
              ⟨regularPolyParam (sides d₁.1) d₁.2 s,
                regularPolyParam_mem_regularPolygon (sides d₁.1) d₁.2 s⟩ =
              faceMap p.1 p.2 := by
            rw [hmap_side d₁ s, orientParam_orientParam]
            change G.edge ((cell p.1).edgeSeq r₁) t = faceMap p.1 p.2
            rw [hr₁]; exact htx
          exact (congrArg Subtype.val (hmap_inj p.1 hmap1)).symm
        have hq2 : q.2.val = regularPolyParam (sides (opp d₁).1) (opp d₁).2
            (orientParam (sideSign d₁) s) := by
          have hmap2 : faceMap (opp d₁).1
              ⟨regularPolyParam (sides (opp d₁).1) (opp d₁).2 (orientParam (sideSign d₁) s),
                regularPolyParam_mem_regularPolygon (sides (opp d₁).1) (opp d₁).2 _⟩ =
              faceMap q.1 q.2 := by
            rw [hmap_side (opp d₁) (orientParam (sideSign d₁) s),
              show dartEdge (opp d₁) = dartEdge d₁ from hopp_edge d₁,
              horient_opp d₁ s, orientParam_orientParam]
            change G.edge ((cell p.1).edgeSeq r₁) t = faceMap q.1 q.2
            rw [hr₁]; exact htx.trans heq
          have hq_fst : q.1 = (opp d₁).1 := (congrArg Sigma.fst hd2_eq).symm
          rcases q with ⟨fq, zq⟩; dsimp only at hq_fst hmap2 ⊢; subst hq_fst
          exact (congrArg Subtype.val (hmap_inj (opp d₁).1 hmap2)).symm
        exact Relation.EqvGen.rel p q
          ⟨d₁, s, rfl, hp2, (congrArg Sigma.fst hd2_eq).symm, hq2⟩
    · intro hrel
      induction hrel with
      | rel a b hab =>
        rcases hab with ⟨d, s, ha1, ha2, hb1, hb2⟩
        have _ : NeZero (sides d.1) := hNZ d.1
        have _ : NeZero (sides (opp d).1) := hNZ (opp d).1
        rcases a with ⟨fa, za⟩; rcases b with ⟨fb, zb⟩
        dsimp only at ha1 ha2 hb1 hb2 ⊢; subst ha1; subst hb1
        have hza : za = ⟨regularPolyParam (sides d.1) d.2 s,
            regularPolyParam_mem_regularPolygon (sides d.1) d.2 s⟩ := Subtype.ext ha2
        have hzb : zb = ⟨regularPolyParam (sides (opp d).1) (opp d).2
            (orientParam (sideSign d) s),
            regularPolyParam_mem_regularPolygon (sides (opp d).1) (opp d).2 _⟩ :=
          Subtype.ext hb2
        rw [hza, hzb, hmap_side d s, hmap_side (opp d) (orientParam (sideSign d) s),
          show dartEdge (opp d) = dartEdge d from hopp_edge d, horient_opp d s]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact ⟨{
    face := Face
    finite_face := hFace_finite
    nonempty_face := hFace_nonempty
    sides := sides
    sides_ge := hsides_ge
    opp := opp
    opp_invol := hopp_invol
    opp_ne := hopp_ne
    sideSign := sideSign
    sideSign_opp := hsideSign_opp
    map := faceMap
    map_continuous := hmap_cont
    map_surjective := hmap_surj
    map_eq_iff := hmap_eq_iff }⟩

/-- **Existence of a finite polygonal cellular decomposition**: every compact connected Hausdorff
topological 2-manifold `S` admits a `CellularSurfaceComplex S`. -/
theorem exists_cellularSurfaceComplex
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2) :
    Nonempty (CellularSurfaceComplex S) := by
  classical
  obtain ⟨_, φ, G, hφ_open, hφ_cov, hconn, hcc, hfid, hesc, hdeg, hsimple, -⟩ :=
    exists_simple_connected_cubic_surfaceGraph (S := S) (E := E) hE
  exact exists_cellularSurfaceComplex_of_graph
    hφ_open hφ_cov G hconn hcc hfid hesc hdeg hsimple

/-- **Classification of Closed Orientable Topological Surfaces**: every compact connected Hausdorff
orientable topological 2-manifold `S` is homeomorphic to the unit 2-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, the 2-torus `Circle × Circle`, or a closed
hyperbolic surface `HyperbolicSurface g hg` of genus `g ≥ 2`. -/
theorem closed_orientable_surface_classification
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (hO : Nonempty (TauCeti.HomologicalOrientation S E 2)) :
    Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    Nonempty (S ≃ₜ Circle × Circle) ∨
    ∃ (g : ℕ) (hg : 2 ≤ g), Nonempty (S ≃ₜ HyperbolicSurface g hg) := by
  obtain ⟨C⟩ := exists_cellularSurfaceComplex (S := S) (E := E) hE
  exact closed_orientable_cellular_surface_classification hE hO C

end CellularComplex

end TopologicalSpace
