module

public import PaperLib.Topology.PL.Gluing
public import PaperLib.Topology.PL.Interval

import PaperLib.Topology.PL.Lattice

/-!
# Max–Min Representation of Real-Valued Piecewise-Affine Maps

On a nonempty convex subset `V` of any real topological vector space `E`, every real-valued map
`f : E → ℝ` admitting a finite polyhedral piecewise-affine cover can be written globally on `V` as
a finite maximum of finite minima (and dually as a finite minimum of finite maxima) of continuous
affine functionals chosen directly from the original cover (Ovchinnikov, *Beiträge zur Algebra und
Geometrie* 43(1), 2002, 297–302). Because every constituent functional comes from the given cover,
its continuous linear part (and, in one dimension, its slope) lies in the set of linear parts of
the pieces in the cover.

Combining this representation with the lattice closure of `TauCeti.IsPiecewiseAffineOn` yields an
exact equivalence on nonempty convex domains between `TauCeti.IsPiecewiseAffineOn f V` and finite
max–min representability by continuous affine functionals, under standard Lean axioms. On `ℝ`, the
continuous piecewise-linear ramp `TauCeti.natSlopeRamp` shows that locally finite infinite covers
do not admit finite max–min affine representations.

## Main declarations

* `ContinuousAffineMap.exists_max_min_of_polyhedral_cover`,
  `ContinuousAffineMap.exists_min_max_of_polyhedral_cover`: Ovchinnikov's max–min and min–max
  normal-form representations on nonempty convex sets `V ⊆ E`, selecting indices directly from a
  finite polyhedral cover.
* `ContinuousAffineMap.isPiecewiseAffineOn_of_max_min_affine`,
  `ContinuousAffineMap.exists_max_min_affine_eqOn_of_isPiecewiseAffineOn`,
  `ContinuousAffineMap.isPiecewiseAffineOn_iff_exists_max_min_affine`,
  `ContinuousAffineMap.isPiecewiseAffineOn_univ_iff_exists_max_min_affine`: characterization of
  `TauCeti.IsPiecewiseAffineOn` on nonempty convex subsets of `E` (and on `Set.univ`) via finite
  max–min combinations of continuous affine functionals.
* `ContinuousAffineMap.exists_max_min_real_of_polyhedral_cover`,
  `ContinuousAffineMap.exists_max_min_real_with_slopes_of_intervalSubdivision`,
  `ContinuousAffineMap.exists_max_min_real_eqOn_of_isPiecewiseAffineOn`: one-dimensional real
  max–min representations preserving constituent slopes on nonempty convex subsets of `ℝ` and on
  subdivided compact intervals `[p, q]`.
* `ContinuousAffineMap.continuous_natSlopeRamp`,
  `ContinuousAffineMap.not_exists_max_min_affine_natSlopeRamp`,
  `ContinuousAffineMap.not_exists_max_min_real_natSlopeRamp`,
  `ContinuousAffineMap.exists_isPLOn_continuous_not_max_min_affine`: sharpness witnesses on `ℝ`.

## References

* Alex Massucco, Davide Murari, Carola-Bibiane Schönlieb, *Deep Network Trainability via
  Persistent Subspace Orthogonality*, arXiv:2508.02882 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology TauCeti

namespace ContinuousAffineMap

section GeneralTVS

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private lemma isConvexPolyhedron_preimage_lineMap {P : Set E} (hP : IsConvexPolyhedron P)
    (x y : E) : IsConvexPolyhedron {t : ℝ | AffineMap.lineMap x y t ∈ P} := by
  obtain ⟨n, g, rfl⟩ := isConvexPolyhedron_iff.mp hP
  have hset : {t : ℝ | AffineMap.lineMap x y t ∈ {z : E | ∀ i, g i z ≤ 0}} =
      {t : ℝ | ∀ i : Fin n, (ContinuousAffineMap.lineMap (g i x) (g i y) : ℝ →ᴬ[ℝ] ℝ) t ≤ 0} := by
    ext t
    simp only [mem_ofPred_eq, ContinuousAffineMap.apply_lineMap,
      ContinuousAffineMap.coe_lineMap_eq]
  rw [hset]
  exact isConvexPolyhedron_setOf_forall fun i ↦ ContinuousAffineMap.lineMap (g i x) (g i y)

private lemma exists_right_interval_subset_of_cover {m : ℕ} {P : Fin m → Set ℝ}
    (hP : ∀ r, IsConvexPolyhedron (P r)) (hcov : Icc (0 : ℝ) 1 ⊆ ⋃ r, P r)
    {t₀ : ℝ} (ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1) (ht₀_lt : t₀ < 1) :
    ∃ r : Fin m, ∃ t₁ ∈ Ioo t₀ 1, Icc t₀ t₁ ⊆ P r := by
  by_contra! hno
  have hioo : Ioo t₀ 1 ∈ 𝓝[>] t₀ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio 1, Iio_mem_nhds ht₀_lt, fun t ht ↦ ⟨ht.2, ht.1⟩⟩
  have hcompl (r : Fin m) : (P r)ᶜ ∈ 𝓝[>] t₀ := by
    by_cases htr : t₀ ∈ P r
    · refine Filter.mem_of_superset hioo fun t₁ ht₁ ht₁P ↦
        hno r t₁ ht₁ ((convex_iff_ordConnected.mp (hP r).convex).out htr ht₁P)
    · exact nhdsWithin_le_nhds ((hP r).isClosed.isOpen_compl.mem_nhds htr)
  have hinter : Ioo t₀ 1 ∩ (⋂ r : Fin m, (P r)ᶜ) ∈ 𝓝[>] t₀ :=
    Filter.inter_mem hioo (Filter.iInter_mem.mpr hcompl)
  obtain ⟨t_mid, ht_ioo, ht_compl⟩ := (nhdsWithin_Ioi_neBot le_rfl).nonempty_of_mem hinter
  obtain ⟨r, hr⟩ := mem_iUnion.mp (hcov ⟨ht₀_mem.1.trans ht_ioo.1.le, ht_ioo.2.le⟩)
  exact mem_iInter.mp ht_compl r hr

private lemma apply_zero_nonpos_of_lt_apply_pos (d : ℝ →ᴬ[ℝ] ℝ) {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (hd₀ : d t₀ ≤ 0) (hd₁ : 0 < d t₁) : d 0 ≤ 0 := by
  have ht₁_pos : 0 < t₁ := ht₀.trans_lt hlt
  let θ : ℝ := t₀ / t₁
  have hθ_nonneg : 0 ≤ θ := div_nonneg ht₀ ht₁_pos.le
  have hθ_lt_one : θ < 1 := (div_lt_one ht₁_pos).mpr hlt
  have hline : AffineMap.lineMap (0 : ℝ) t₁ θ = t₀ := by
    simp [AffineMap.lineMap_apply_ring, θ, div_mul_cancel₀ _ ht₁_pos.ne']
  have hd_eq : d t₀ = (1 - θ) * d 0 + θ * d t₁ := by
    rw [← hline, d.apply_lineMap]; simp [AffineMap.lineMap_apply_ring]
  by_contra! hd_zero_pos
  linarith [mul_pos (sub_pos.mpr hθ_lt_one) hd_zero_pos, mul_nonneg hθ_nonneg hd₁.le]

private lemma exists_mem_filter_le_real {g : ℝ → ℝ} {m : ℕ} {P : Fin m → Set ℝ}
    {α : Fin m → (ℝ →ᴬ[ℝ] ℝ)} (hP : ∀ r, IsConvexPolyhedron (P r))
    (hcov : Icc (0 : ℝ) 1 ⊆ ⋃ r, P r) (heq : ∀ r, EqOn g (α r) (Icc (0 : ℝ) 1 ∩ P r))
    {S : Finset (Fin m)} (hS : ∀ r, r ∈ S ↔ g 0 ≤ α r 0) :
    ∃ r ∈ S, α r 1 ≤ g 1 := by
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    (isPiecewiseAffineOn_of_finite hP hcov heq).continuousOn
  let E₀ : Set ℝ := ⋃ r ∈ S, Icc (0 : ℝ) 1 ∩ (fun t ↦ α r t - g t) ⁻¹' Iic 0
  have hE₀_closed : IsClosed E₀ := S.finite_toSet.isClosed_biUnion fun r _ ↦
    ((α r).continuous.continuousOn.sub hg_cont).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hE₀_cpt : IsCompact E₀ :=
    isCompact_Icc.of_isClosed_subset hE₀_closed (iUnion₂_subset fun r _ ↦ inter_subset_left)
  have h0_icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨r₀, hr₀⟩ := mem_iUnion.mp (hcov h0_icc)
  have hg0 : g 0 = α r₀ 0 := heq r₀ ⟨h0_icc, hr₀⟩
  have h0_mem : (0 : ℝ) ∈ E₀ := mem_biUnion ((hS r₀).mpr hg0.le) ⟨h0_icc, by simp [hg0]⟩
  let tStar : ℝ := sSup E₀
  have htStar_mem : tStar ∈ E₀ := hE₀_cpt.sSup_mem ⟨0, h0_mem⟩
  obtain ⟨r₁, hr₁S, htStar_icc, hr₁_le⟩ := mem_iUnion₂.mp htStar_mem
  have hr₁_le' : α r₁ tStar ≤ g tStar := sub_nonpos.mp hr₁_le
  have htStar_eq : tStar = 1 := by
    by_contra ht_ne
    obtain ⟨r₂, t₁, ht₁_ioo, hsub_r₂⟩ := exists_right_interval_subset_of_cover hP hcov
      htStar_icc (lt_of_le_of_ne htStar_icc.2 ht_ne)
    have ht₁_icc : t₁ ∈ Icc (0 : ℝ) 1 := ⟨htStar_icc.1.trans ht₁_ioo.1.le, ht₁_ioo.2.le⟩
    have hg_tStar : g tStar = α r₂ tStar :=
      heq r₂ ⟨htStar_icc, hsub_r₂ (left_mem_Icc.mpr ht₁_ioo.1.le)⟩
    have hg_t₁ : g t₁ = α r₂ t₁ :=
      heq r₂ ⟨ht₁_icc, hsub_r₂ (right_mem_Icc.mpr ht₁_ioo.1.le)⟩
    have ht₁_not_mem : t₁ ∉ E₀ := fun ht₁E ↦
      ht₁_ioo.1.not_ge (le_csSup hE₀_cpt.bddAbove ht₁E)
    have hr₁_gt : g t₁ < α r₁ t₁ := by
      by_contra! hle
      exact ht₁_not_mem (mem_biUnion hr₁S ⟨ht₁_icc, sub_nonpos.mpr hle⟩)
    have hd_zero : (α r₁ - α r₂) 0 ≤ 0 :=
      apply_zero_nonpos_of_lt_apply_pos (α r₁ - α r₂) htStar_icc.1 ht₁_ioo.1
        (sub_nonpos.mpr (hr₁_le'.trans_eq hg_tStar)) (sub_pos.mpr (hg_t₁.symm.trans_lt hr₁_gt))
    have hr₂S : r₂ ∈ S := (hS r₂).mpr (((hS r₁).mp hr₁S).trans (sub_nonpos.mp hd_zero))
    exact ht₁_not_mem (mem_biUnion hr₂S ⟨ht₁_icc, by simp [hg_t₁]⟩)
  rw [htStar_eq] at hr₁_le'
  exact ⟨r₁, hr₁S, hr₁_le'⟩

private lemma exists_mem_filter_le_of_segment {f : E → ℝ} {V : Set E} (hVconv : Convex ℝ V)
    {m : ℕ} {C : Fin m → Set E} {A : Fin m → (E →ᴬ[ℝ] ℝ)}
    (hC : ∀ r, IsConvexPolyhedron (C r)) (hcov : V ⊆ ⋃ r, C r)
    (heq : ∀ r, EqOn f (A r) (V ∩ C r)) {x y : E} (hx : x ∈ V) (hy : y ∈ V)
    {S : Finset (Fin m)} (hS : ∀ r, r ∈ S ↔ f x ≤ A r x) :
    ∃ r ∈ S, A r y ≤ f y := by
  let γ : ℝ → E := AffineMap.lineMap x y
  let P : Fin m → Set ℝ := fun r ↦ {t : ℝ | γ t ∈ C r}
  let α : Fin m → (ℝ →ᴬ[ℝ] ℝ) := fun r ↦ ContinuousAffineMap.lineMap (A r x) (A r y)
  have hP : ∀ r, IsConvexPolyhedron (P r) := fun r ↦
    isConvexPolyhedron_preimage_lineMap (hC r) x y
  have hcov_seg : Icc (0 : ℝ) 1 ⊆ ⋃ r, P r := fun t ht ↦ by
    obtain ⟨r, hr⟩ := mem_iUnion.mp (hcov (hVconv.lineMap_mem hx hy ht))
    exact mem_iUnion.mpr ⟨r, hr⟩
  have heq_seg : ∀ r, EqOn (f ∘ γ) (α r) (Icc (0 : ℝ) 1 ∩ P r) := fun r t ht ↦ by
    change f (AffineMap.lineMap x y t) =
      (ContinuousAffineMap.lineMap (A r x) (A r y) : ℝ →ᴬ[ℝ] ℝ) t
    rw [heq r ⟨hVconv.lineMap_mem hx hy ht.1, ht.2⟩, (A r).apply_lineMap,
      ContinuousAffineMap.coe_lineMap_eq]
  have hS_seg : ∀ r, r ∈ S ↔ (f ∘ γ) 0 ≤ α r 0 := fun r ↦ by
    simpa [γ, α, ContinuousAffineMap.coe_lineMap_eq] using hS r
  obtain ⟨r, hrS, hry⟩ := exists_mem_filter_le_real hP hcov_seg heq_seg hS_seg
  exact ⟨r, hrS, by simpa [γ, α, ContinuousAffineMap.coe_lineMap_eq] using hry⟩

/-- Ovchinnikov's max–min representation theorem for a finite polyhedral cover: if a real-valued
map `f : E → ℝ` on a nonempty convex subset `V` of a real topological vector space `E` agrees on
each cell `V ∩ C r` of a finite polyhedral cover `C : Fin m → Set E` of `V` with a continuous
affine functional `A r`, then `f` equals a nonempty finite supremum of nonempty finite infima of
functionals drawn directly from `A` across `V`. -/
theorem exists_max_min_of_polyhedral_cover {f : E → ℝ} {V : Set E}
    (hVconv : Convex ℝ V) (hVne : V.Nonempty)
    {m : ℕ} {C : Fin m → Set E} {A : Fin m → (E →ᴬ[ℝ] ℝ)}
    (hC : ∀ r, IsConvexPolyhedron (C r)) (hcov : V ⊆ ⋃ r, C r)
    (heq : ∀ r, EqOn f (A r) (V ∩ C r)) :
    ∃ (k : ℕ) (hk : 0 < k) (ℓ : Fin k → ℕ) (hℓ : ∀ i, 0 < ℓ i)
      (idx : ∀ i : Fin k, Fin (ℓ i) → Fin m),
      ∀ x ∈ V,
        f x = (Finset.univ : Finset (Fin k)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
          fun i ↦ (Finset.univ : Finset (Fin (ℓ i))).inf'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) fun j ↦ A (idx i j) x := by
  classical
  let S : V → Finset (Fin m) := fun x ↦ Finset.univ.filter fun r ↦ f x.val ≤ A r x.val
  have hS_mem (x : V) (r : Fin m) : r ∈ S x ↔ f x.val ≤ A r x.val := by simp [S]
  have hS_attains (x : V) : ∃ r₀ ∈ S x, A r₀ x.val = f x.val := by
    obtain ⟨r₀, hr₀⟩ := mem_iUnion.mp (hcov x.property)
    have heq₀ : f x.val = A r₀ x.val := heq r₀ ⟨x.property, hr₀⟩
    exact ⟨r₀, (hS_mem x r₀).mpr heq₀.le, heq₀.symm⟩
  have hS_ne (x : V) : (S x).Nonempty :=
    let ⟨r₀, hr₀, _⟩ := hS_attains x; ⟨r₀, hr₀⟩
  have hS_eq (x : V) : (S x).inf' (hS_ne x) (fun r ↦ A r x.val) = f x.val := by
    obtain ⟨r₀, hr₀, hr₀_eq⟩ := hS_attains x
    exact le_antisymm ((Finset.inf'_le (fun r ↦ A r x.val) hr₀).trans hr₀_eq.le)
      (Finset.le_inf' (hS_ne x) _ fun r hr ↦ (hS_mem x r).mp hr)
  have hS_le (x y : V) : (S x).inf' (hS_ne x) (fun r ↦ A r y.val) ≤ f y.val := by
    obtain ⟨r, hrS, hry⟩ :=
      exists_mem_filter_le_of_segment hVconv hC hcov heq x.property y.property (hS_mem x)
    exact (Finset.inf'_le (fun r ↦ A r y.val) hrS).trans hry
  let Fset : Finset (Finset (Fin m)) := (Set.range S).toFinset
  have hF_ne : Fset.Nonempty :=
    let ⟨x₀, hx₀⟩ := hVne; ⟨S ⟨x₀, hx₀⟩, Set.mem_toFinset.mpr ⟨⟨x₀, hx₀⟩, rfl⟩⟩
  let k : ℕ := Fset.card
  have hk : 0 < k := Finset.card_pos.mpr hF_ne
  let eF : Fin k ≃ Fset := Fset.equivFin.symm
  have hI_src (i : Fin k) : ∃ x : V, (eF i).val = S x := by
    obtain ⟨x, hx⟩ := Set.mem_toFinset.mp (eF i).property; exact ⟨x, hx.symm⟩
  let ℓ : Fin k → ℕ := fun i ↦ (eF i).val.card
  have hI_ne (i : Fin k) : (eF i).val.Nonempty :=
    let ⟨x, hx⟩ := hI_src i; hx ▸ hS_ne x
  have hℓ (i : Fin k) : 0 < ℓ i := Finset.card_pos.mpr (hI_ne i)
  let eI : ∀ i : Fin k, Fin (ℓ i) ≃ (eF i).val := fun i ↦ (eF i).val.equivFin.symm
  let idx : ∀ i : Fin k, Fin (ℓ i) → Fin m := fun i j ↦ (eI i j).val
  have hinf_eq (i : Fin k) (y : E) :
      (Finset.univ : Finset (Fin (ℓ i))).inf'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) (fun j ↦ A (idx i j) y) =
        (eF i).val.inf' (hI_ne i) (fun r ↦ A r y) := by
    refine le_antisymm (Finset.le_inf' (hI_ne i) _ fun r hr ↦ ?_)
      (Finset.le_inf' _ _ fun j _ ↦ Finset.inf'_le (fun r ↦ A r y) (eI i j).property)
    let j : Fin (ℓ i) := (eI i).symm ⟨r, hr⟩
    have hj : idx i j = r := congrArg Subtype.val ((eI i).apply_symm_apply ⟨r, hr⟩)
    exact hj ▸ Finset.inf'_le (fun j ↦ A (idx i j) y) (Finset.mem_univ j)
  refine ⟨k, hk, ℓ, hℓ, idx, fun y hy ↦ le_antisymm ?_ ?_⟩
  · let yV : V := ⟨y, hy⟩
    have hyF : S yV ∈ Fset := Set.mem_toFinset.mpr ⟨yV, rfl⟩
    let i₀ : Fin k := eF.symm ⟨S yV, hyF⟩
    have hi₀ : (eF i₀).val = S yV := congrArg Subtype.val (eF.apply_symm_apply ⟨S yV, hyF⟩)
    calc
      f y = (S yV).inf' (hS_ne yV) (fun r ↦ A r y) := (hS_eq yV).symm
      _ = (eF i₀).val.inf' (hI_ne i₀) (fun r ↦ A r y) := by simp [hi₀]
      _ = (Finset.univ : Finset (Fin (ℓ i₀))).inf'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i₀⟩⟩) (fun j ↦ A (idx i₀ j) y) :=
          (hinf_eq i₀ y).symm
      _ ≤ _ := Finset.le_sup'
          (fun i ↦ (Finset.univ : Finset (Fin (ℓ i))).inf'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) fun j ↦ A (idx i j) y)
          (Finset.mem_univ i₀)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [hinf_eq i y]
    obtain ⟨x, hx⟩ := hI_src i
    exact (by simp [hx] : (eF i).val.inf' (hI_ne i) (fun r ↦ A r y) =
      (S x).inf' (hS_ne x) (fun r ↦ A r y)).trans_le (hS_le x ⟨y, hy⟩)

private lemma neg_finset_inf'_eq_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ) :
    -s.inf' hs g = s.sup' hs (fun i ↦ -g i) := by
  refine le_antisymm ?_ (s.sup'_le hs _ fun i hi ↦ neg_le_neg (s.inf'_le g hi))
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := s.exists_mem_eq_inf' hs g
  rw [hi₀_eq]; exact s.le_sup' (fun i ↦ -g i) hi₀

private lemma neg_finset_sup'_eq_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ) :
    -s.sup' hs g = s.inf' hs (fun i ↦ -g i) := by
  refine le_antisymm (s.le_inf' hs _ fun i hi ↦ neg_le_neg (s.le_sup' g hi)) ?_
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := s.exists_mem_eq_sup' hs g
  rw [hi₀_eq]; exact s.inf'_le (fun i ↦ -g i) hi₀

/-- Dual Ovchinnikov min–max representation theorem for a finite polyhedral cover: on a nonempty
convex subset `V ⊆ E`, `f` also equals a nonempty finite infimum of nonempty finite suprema of
continuous affine functionals drawn directly from `A`. -/
theorem exists_min_max_of_polyhedral_cover {f : E → ℝ} {V : Set E}
    (hVconv : Convex ℝ V) (hVne : V.Nonempty)
    {m : ℕ} {C : Fin m → Set E} {A : Fin m → (E →ᴬ[ℝ] ℝ)}
    (hC : ∀ r, IsConvexPolyhedron (C r)) (hcov : V ⊆ ⋃ r, C r)
    (heq : ∀ r, EqOn f (A r) (V ∩ C r)) :
    ∃ (k : ℕ) (hk : 0 < k) (ℓ : Fin k → ℕ) (hℓ : ∀ i, 0 < ℓ i)
      (idx : ∀ i : Fin k, Fin (ℓ i) → Fin m), ∀ x ∈ V,
        f x = (Finset.univ : Finset (Fin k)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
          fun i ↦ (Finset.univ : Finset (Fin (ℓ i))).sup'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) fun j ↦ A (idx i j) x := by
  obtain ⟨k, hk, ℓ, hℓ, idx, hrep⟩ := exists_max_min_of_polyhedral_cover hVconv hVne hC hcov
    (f := fun x ↦ -f x) (A := fun r ↦ -A r) (fun r x hx ↦ congrArg Neg.neg (heq r hx))
  refine ⟨k, hk, ℓ, hℓ, idx, fun x hx ↦ ?_⟩
  have hneg := congrArg Neg.neg (hrep x hx)
  rw [neg_neg, neg_finset_sup'_eq_inf'] at hneg
  refine hneg.trans (Finset.inf'_congr (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) rfl fun i _ ↦ ?_)
  rw [neg_finset_inf'_eq_sup']
  exact Finset.sup'_congr (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) rfl fun j _ ↦ by simp

/-- Every nonempty finite max–min combination of continuous affine functionals `E →ᴬ[ℝ] ℝ` is
piecewise affine on every subset `V ⊆ E`. -/
theorem isPiecewiseAffineOn_of_max_min_affine {V : Set E} {k : ℕ} (hk : 0 < k)
    {ℓ : Fin k → ℕ} (hℓ : ∀ i, 0 < ℓ i) (B : ∀ i : Fin k, Fin (ℓ i) → (E →ᴬ[ℝ] ℝ)) :
    IsPiecewiseAffineOn
      (fun x ↦ (Finset.univ : Finset (Fin k)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
        fun i ↦ (Finset.univ : Finset (Fin (ℓ i))).inf'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) fun j ↦ B i j x) V :=
  IsPiecewiseAffineOn.finsetSup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun i _ ↦
    IsPiecewiseAffineOn.finsetInf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) fun j _ ↦
      isPiecewiseAffineOn_continuousAffineMap (B i j) V

/-- Every real-valued map `f : E → ℝ` that is piecewise affine on a nonempty convex subset
`V ⊆ E` admits a finite max–min representation by continuous affine functionals on `V`. -/
theorem exists_max_min_affine_eqOn_of_isPiecewiseAffineOn {f : E → ℝ} {V : Set E}
    (hVconv : Convex ℝ V) (hVne : V.Nonempty) (hf : IsPiecewiseAffineOn f V) :
    ∃ (k : ℕ) (hk : 0 < k) (ℓ : Fin k → ℕ) (hℓ : ∀ i, 0 < ℓ i)
      (B : ∀ i : Fin k, Fin (ℓ i) → (E →ᴬ[ℝ] ℝ)), ∀ x ∈ V,
        f x = (Finset.univ : Finset (Fin k)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
          fun i ↦ (Finset.univ : Finset (Fin (ℓ i))).inf'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) fun j ↦ B i j x := by
  obtain ⟨m, C, A, hC, hcov, heq⟩ := isPiecewiseAffineOn_iff.mp hf
  obtain ⟨k, hk, ℓ, hℓ, idx, hrep⟩ := exists_max_min_of_polyhedral_cover hVconv hVne hC hcov heq
  exact ⟨k, hk, ℓ, hℓ, fun i j ↦ A (idx i j), hrep⟩

/-- On a nonempty convex subset `V` of a real topological vector space `E`, a map `f : E → ℝ` is
piecewise affine on `V` if and only if it agrees on `V` with a nonempty finite max–min combination
of continuous affine functionals. -/
theorem isPiecewiseAffineOn_iff_exists_max_min_affine {f : E → ℝ} {V : Set E}
    (hVconv : Convex ℝ V) (hVne : V.Nonempty) :
    IsPiecewiseAffineOn f V ↔
      ∃ (k : ℕ) (hk : 0 < k) (ℓ : Fin k → ℕ) (hℓ : ∀ i, 0 < ℓ i)
        (B : ∀ i : Fin k, Fin (ℓ i) → (E →ᴬ[ℝ] ℝ)), ∀ x ∈ V,
          f x = (Finset.univ : Finset (Fin k)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
            fun i ↦ (Finset.univ : Finset (Fin (ℓ i))).inf'
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) fun j ↦ B i j x := by
  refine ⟨exists_max_min_affine_eqOn_of_isPiecewiseAffineOn hVconv hVne, ?_⟩
  rintro ⟨k, hk, ℓ, hℓ, B, hrep⟩
  exact (isPiecewiseAffineOn_of_max_min_affine hk hℓ B).congr hrep

/-- Global max–min characterization of real-valued piecewise-affine maps on `Set.univ`. -/
theorem isPiecewiseAffineOn_univ_iff_exists_max_min_affine {f : E → ℝ} :
    IsPiecewiseAffineOn f (univ : Set E) ↔
      ∃ (k : ℕ) (hk : 0 < k) (ℓ : Fin k → ℕ) (hℓ : ∀ i, 0 < ℓ i)
        (B : ∀ i : Fin k, Fin (ℓ i) → (E →ᴬ[ℝ] ℝ)), ∀ x : E,
          f x = (Finset.univ : Finset (Fin k)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
            fun i ↦ (Finset.univ : Finset (Fin (ℓ i))).inf'
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) fun j ↦ B i j x := by
  rw [isPiecewiseAffineOn_iff_exists_max_min_affine convex_univ ⟨0, mem_univ 0⟩]; simp

end GeneralTVS

section OneDimensional

private def scalarAffine (a b : ℝ) : ℝ →ᴬ[ℝ] ℝ :=
  a • ContinuousAffineMap.id ℝ ℝ + ContinuousAffineMap.const ℝ ℝ b

private lemma scalarAffine_apply (a b x : ℝ) : scalarAffine a b x = a * x + b := by
  simp [scalarAffine]

/-- One-dimensional max–min representation on a nonempty convex subset `V ⊆ ℝ` covered by convex
polyhedra on which `f : ℝ → ℝ` agrees with `x ↦ s r * x + c r`, preserving `Set.range s`. -/
theorem exists_max_min_real_of_polyhedral_cover {f : ℝ → ℝ} {V : Set ℝ}
    (hVconv : Convex ℝ V) (hVne : V.Nonempty) {m : ℕ} {C : Fin m → Set ℝ} {s c : Fin m → ℝ}
    (hC : ∀ r, IsConvexPolyhedron (C r)) (hcov : V ⊆ ⋃ r, C r)
    (heq : ∀ r, EqOn f (fun x ↦ s r * x + c r) (V ∩ C r)) :
    ∃ (k : ℕ) (hk : 0 < k) (ℓ : Fin k → ℕ) (hℓ : ∀ i, 0 < ℓ i)
      (a b : ∀ i : Fin k, Fin (ℓ i) → ℝ), (∀ i j, a i j ∈ Set.range s) ∧ ∀ x ∈ V,
        f x = (Finset.univ : Finset (Fin k)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
          fun i ↦ (Finset.univ : Finset (Fin (ℓ i))).inf'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) fun j ↦ a i j * x + b i j := by
  let A : Fin m → (ℝ →ᴬ[ℝ] ℝ) := fun r ↦ scalarAffine (s r) (c r)
  have heqA : ∀ r, EqOn f (A r) (V ∩ C r) := fun r x hx ↦ by
    simpa [A, scalarAffine_apply] using heq r hx
  obtain ⟨k, hk, ℓ, hℓ, idx, hrep⟩ := exists_max_min_of_polyhedral_cover hVconv hVne hC hcov heqA
  exact ⟨k, hk, ℓ, hℓ, fun i j ↦ s (idx i j), fun i j ↦ c (idx i j),
    fun i j ↦ ⟨idx i j, rfl⟩, fun x hx ↦ by simpa [A, scalarAffine_apply] using hrep x hx⟩

/-- One-dimensional max–min representation on a compact interval `[p, q]` equipped with a finite
interval subdivision `Order.IsIntervalSubdivision nodes p q` on whose subintervals `f` agrees with
scalar affine pieces `x ↦ s r * x + c r`, preserving the slope set `Set.range s`. -/
theorem exists_max_min_real_with_slopes_of_intervalSubdivision {f : ℝ → ℝ} {p q : ℝ}
    {N : ℕ} {nodes : Fin (N + 2) → ℝ} {s c : Fin (N + 1) → ℝ}
    (hsub : Order.IsIntervalSubdivision nodes p q)
    (heq : ∀ r : Fin (N + 1),
      EqOn f (fun x ↦ s r * x + c r) (Icc (nodes r.castSucc) (nodes r.succ))) :
    ∃ (k : ℕ) (hk : 0 < k) (ℓ : Fin k → ℕ) (hℓ : ∀ i, 0 < ℓ i)
      (a b : ∀ i : Fin k, Fin (ℓ i) → ℝ), (∀ i j, a i j ∈ Set.range s) ∧ ∀ x ∈ Icc p q,
        f x = (Finset.univ : Finset (Fin k)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
          fun i ↦ (Finset.univ : Finset (Fin (ℓ i))).inf'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) fun j ↦ a i j * x + b i j := by
  have hcov : Icc p q ⊆ ⋃ r : Fin (N + 1), Icc (nodes r.castSucc) (nodes r.succ) := by
    rw [hsub.iUnion_Icc_castSucc_succ (Nat.succ_pos N)]
  exact exists_max_min_real_of_polyhedral_cover (convex_Icc p q) (nonempty_Icc.mpr hsub.le)
    (fun r ↦ isConvexPolyhedron_Icc (nodes r.castSucc) (nodes r.succ)) hcov
    (fun r ↦ (heq r).mono inter_subset_right)

/-- Every map `f : ℝ → ℝ` that is piecewise affine on a nonempty convex subset `V ⊆ ℝ` admits a
finite scalar max–min representation `x ↦ sup'_i inf'_j (a i j * x + b i j)` across `V`. -/
theorem exists_max_min_real_eqOn_of_isPiecewiseAffineOn {f : ℝ → ℝ} {V : Set ℝ}
    (hVconv : Convex ℝ V) (hVne : V.Nonempty) (hf : IsPiecewiseAffineOn f V) :
    ∃ (k : ℕ) (hk : 0 < k) (ℓ : Fin k → ℕ) (hℓ : ∀ i, 0 < ℓ i)
      (a b : ∀ i : Fin k, Fin (ℓ i) → ℝ), ∀ x ∈ V,
        f x = (Finset.univ : Finset (Fin k)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
          fun i ↦ (Finset.univ : Finset (Fin (ℓ i))).inf'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) fun j ↦ a i j * x + b i j := by
  obtain ⟨k, hk, ℓ, hℓ, B, hrep⟩ :=
    exists_max_min_affine_eqOn_of_isPiecewiseAffineOn hVconv hVne hf
  refine ⟨k, hk, ℓ, hℓ, fun i j ↦ (B i j).contLinear 1, fun i j ↦ B i j 0, fun x hx ↦ ?_⟩
  have hB (i : Fin k) (j : Fin (ℓ i)) : B i j x = (B i j).contLinear 1 * x + B i j 0 := by
    have hlin := (B i j).contLinear_apply_vsub x 0
    have hsmul : (B i j).contLinear (x - 0) = x * (B i j).contLinear 1 := by
      simpa using (B i j).contLinear.map_smul x (1 : ℝ)
    rw [vsub_eq_sub, vsub_eq_sub, hsmul] at hlin; linarith
  simpa only [hB] using hrep x hx

/-- The piecewise-linear ramp `TauCeti.natSlopeRamp` is globally continuous on `ℝ`. -/
theorem continuous_natSlopeRamp : Continuous natSlopeRamp :=
  continuousOn_univ.mp isPLOn_natSlopeRamp_univ.continuousOn

/-- Although `TauCeti.natSlopeRamp` is globally piecewise linear and continuous on `ℝ`, it admits
no finite max–min representation by continuous affine functionals `ℝ →ᴬ[ℝ] ℝ` on `ℝ`. -/
theorem not_exists_max_min_affine_natSlopeRamp :
    ¬ ∃ (k : ℕ) (hk : 0 < k) (ℓ : Fin k → ℕ) (hℓ : ∀ i, 0 < ℓ i)
      (B : ∀ i : Fin k, Fin (ℓ i) → (ℝ →ᴬ[ℝ] ℝ)), ∀ x : ℝ,
        natSlopeRamp x = (Finset.univ : Finset (Fin k)).sup'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun i ↦ (Finset.univ : Finset (Fin (ℓ i))).inf'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) fun j ↦ B i j x := fun hrep ↦
  not_isPiecewiseAffineOn_natSlopeRamp_univ
    (isPiecewiseAffineOn_univ_iff_exists_max_min_affine.mpr hrep)

/-- Scalar-coefficient form of `not_exists_max_min_affine_natSlopeRamp`: `TauCeti.natSlopeRamp`
admits no finite max–min representation `x ↦ sup'_i inf'_j (a i j * x + b i j)` on `ℝ`. -/
theorem not_exists_max_min_real_natSlopeRamp :
    ¬ ∃ (k : ℕ) (hk : 0 < k) (ℓ : Fin k → ℕ) (hℓ : ∀ i, 0 < ℓ i)
      (a b : ∀ i : Fin k, Fin (ℓ i) → ℝ), ∀ x : ℝ,
        natSlopeRamp x = (Finset.univ : Finset (Fin k)).sup'
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun i ↦ (Finset.univ : Finset (Fin (ℓ i))).inf'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) fun j ↦ a i j * x + b i j := by
  rintro ⟨k, hk, ℓ, hℓ, a, b, hrep⟩
  refine not_exists_max_min_affine_natSlopeRamp
    ⟨k, hk, ℓ, hℓ, fun i j ↦ scalarAffine (a i j) (b i j), fun x ↦ ?_⟩
  simpa [scalarAffine_apply] using hrep x

/-- Sharpness witness for finiteness in Ovchinnikov's max–min theorem: there exists a map
`ℝ → ℝ` that is globally piecewise linear and continuous on `ℝ` yet admits no finite max–min
representation by continuous affine functionals on `ℝ`. -/
theorem exists_isPLOn_continuous_not_max_min_affine :
    ∃ g : ℝ → ℝ, IsPLOn g univ ∧ Continuous g ∧
      ¬ ∃ (k : ℕ) (hk : 0 < k) (ℓ : Fin k → ℕ) (hℓ : ∀ i, 0 < ℓ i)
        (B : ∀ i : Fin k, Fin (ℓ i) → (ℝ →ᴬ[ℝ] ℝ)), ∀ x : ℝ,
          g x = (Finset.univ : Finset (Fin k)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
            fun i ↦ (Finset.univ : Finset (Fin (ℓ i))).inf'
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ i⟩⟩) fun j ↦ B i j x :=
  ⟨natSlopeRamp, isPLOn_natSlopeRamp_univ, continuous_natSlopeRamp,
    not_exists_max_min_affine_natSlopeRamp⟩

end OneDimensional

end ContinuousAffineMap
