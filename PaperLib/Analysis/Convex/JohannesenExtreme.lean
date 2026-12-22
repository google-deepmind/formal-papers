module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.KreinMilman

/-!
# Choquet Slice Separation and Johannesen's Extreme Point Theorem

This module proves two fundamental results on extreme points of compact convex subsets in
locally convex Hausdorff real topological vector spaces:

* `Convex.choquet_slice_of_mem_extremePoints`: Every open neighborhood of an extreme point of a
  compact convex set $L$ contains a closed half-space slice $\{x \in L \mid \alpha \le g(x)\}$
  for some continuous linear functional $g$ and scalar $\alpha < g(e)$.
* `IsExtreme.exists_mem_extremePoints_of_diff_subset_iUnion` (Johannesen's theorem; A. Lima,
  *Intersection properties of balls in spaces of compact operators*, Ann. Inst. Fourier 28 (1978),
  Theorem 5.8): If $K$ is a compact convex set, $E_0 \subseteq K$ is a nonempty extreme subset,
  and $(C_n)_{n \in \mathbb{N}}$ is a sequence of closed convex sets disjoint from $E_0$ whose
  union covers $K \setminus E_0$, then $E_0$ contains an extreme point of $K$.

## References

* Taduri Srinivasa Siva Rama Krishna Rao, *Orthogonality for biadjoints of operators*,
  arXiv:2212.05109 (2022) (source licensed under CC BY 4.0).
-/

public section

open Set

private lemma isCompact_and_convex_join {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {A B : Set E} (hA_comp : IsCompact A) (hA_conv : Convex ℝ A) (hA_ne : A.Nonempty)
    (hB_comp : IsCompact B) (hB_conv : Convex ℝ B) (hB_ne : B.Nonempty) :
    ∃ J : Set E, IsCompact J ∧ Convex ℝ J ∧ A ⊆ J ∧ B ⊆ J ∧
      ∀ x ∈ J, ∃ a ∈ A, ∃ b ∈ B, ∃ t ∈ Set.Icc (0 : ℝ) 1, x = t • a + (1 - t) • b := by
  let f : E × E × ℝ → E := fun p ↦ p.2.2 • p.1 + (1 - p.2.2) • p.2.1
  let J : Set E := f '' (A ×ˢ (B ×ˢ Set.Icc (0 : ℝ) 1))
  have hf_cont : Continuous f :=
    (continuous_snd.snd.smul continuous_fst).add
      ((continuous_const.sub continuous_snd.snd).smul continuous_snd.fst)
  have hJ_comp : IsCompact J :=
    (hA_comp.prod (hB_comp.prod isCompact_Icc)).image hf_cont
  have hA_sub : A ⊆ J := by
    intro a ha
    obtain ⟨b₀, hb₀⟩ := hB_ne
    refine ⟨(a, b₀, 1), ⟨ha, hb₀, right_mem_Icc.mpr zero_le_one⟩, ?_⟩
    simp [f]
  have hB_sub : B ⊆ J := by
    intro b hb
    obtain ⟨a₀, ha₀⟩ := hA_ne
    refine ⟨(a₀, b, 0), ⟨ha₀, hb, left_mem_Icc.mpr zero_le_one⟩, ?_⟩
    simp [f]
  have hJ_conv : Convex ℝ J := by
    rintro _ ⟨⟨a₁, b₁, t₁⟩, ⟨ha₁, hb₁, ht₁⟩, rfl⟩
      _ ⟨⟨a₂, b₂, t₂⟩, ⟨ha₂, hb₂, ht₂⟩, rfl⟩ α β hα hβ hαβ
    let t : ℝ := α * t₁ + β * t₂
    have ht0 : 0 ≤ t := add_nonneg (mul_nonneg hα ht₁.1) (mul_nonneg hβ ht₂.1)
    have ht1 : t ≤ 1 := by nlinarith [ht₁.2, ht₂.2]
    have h1t_eq : 1 - t = α * (1 - t₁) + β * (1 - t₂) := by
      dsimp only [t]
      linarith [hαβ]
    rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
    · obtain ⟨a₀, ha₀⟩ := hA_ne
      have hat1 : α * t₁ = 0 := by nlinarith [mul_nonneg hα ht₁.1, mul_nonneg hβ ht₂.1]
      have hbt2 : β * t₂ = 0 := by nlinarith [mul_nonneg hα ht₁.1, mul_nonneg hβ ht₂.1]
      have hc1 : α * (1 - t₁) = α := by linarith
      have hc2 : β * (1 - t₂) = β := by linarith
      refine ⟨(a₀, α • b₁ + β • b₂, 0),
        ⟨ha₀, hB_conv hb₁ hb₂ hα hβ hαβ, left_mem_Icc.mpr zero_le_one⟩, ?_⟩
      have hrhs : α • (t₁ • a₁ + (1 - t₁) • b₁) + β • (t₂ • a₂ + (1 - t₂) • b₂) =
          (α * t₁) • a₁ + (α * (1 - t₁)) • b₁ + ((β * t₂) • a₂ + (β * (1 - t₂)) • b₂) := by
        simp only [smul_add, smul_smul]
      simp only [f, zero_smul, sub_zero, zero_add, one_smul]
      rw [hrhs, hat1, hbt2, hc1, hc2, zero_smul, zero_smul]
      abel
    · rcases eq_or_lt_of_le ht1 with ht_one | ht_lt1
      · obtain ⟨b₀, hb₀⟩ := hB_ne
        have ha1t1 : α * (1 - t₁) = 0 := by
          nlinarith [mul_nonneg hα (sub_nonneg.mpr ht₁.2), mul_nonneg hβ (sub_nonneg.mpr ht₂.2)]
        have hb1t2 : β * (1 - t₂) = 0 := by
          nlinarith [mul_nonneg hα (sub_nonneg.mpr ht₁.2), mul_nonneg hβ (sub_nonneg.mpr ht₂.2)]
        have hc1 : α * t₁ = α := by linarith
        have hc2 : β * t₂ = β := by linarith
        refine ⟨(α • a₁ + β • a₂, b₀, 1),
          ⟨hA_conv ha₁ ha₂ hα hβ hαβ, hb₀, right_mem_Icc.mpr zero_le_one⟩, ?_⟩
        have hrhs : α • (t₁ • a₁ + (1 - t₁) • b₁) + β • (t₂ • a₂ + (1 - t₂) • b₂) =
            (α * t₁) • a₁ + (α * (1 - t₁)) • b₁ + ((β * t₂) • a₂ + (β * (1 - t₂)) • b₂) := by
          simp only [smul_add, smul_smul]
        simp only [f, one_smul, sub_self, zero_smul, add_zero]
        rw [hrhs, ha1t1, hb1t2, hc1, hc2, zero_smul, zero_smul]
        abel
      · have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
        let a' : E := (α * t₁ / t) • a₁ + (β * t₂ / t) • a₂
        let b' : E := (α * (1 - t₁) / (1 - t)) • b₁ + (β * (1 - t₂) / (1 - t)) • b₂
        have ha'_mem : a' ∈ A :=
          hA_conv ha₁ ha₂ (div_nonneg (mul_nonneg hα ht₁.1) ht_pos.le)
            (div_nonneg (mul_nonneg hβ ht₂.1) ht_pos.le)
            (by rw [← add_div, div_self ht_pos.ne'])
        have hb'_mem : b' ∈ B :=
          hB_conv hb₁ hb₂ (div_nonneg (mul_nonneg hα (sub_nonneg.mpr ht₁.2)) h1t_pos.le)
            (div_nonneg (mul_nonneg hβ (sub_nonneg.mpr ht₂.2)) h1t_pos.le)
            (by rw [← add_div, ← h1t_eq, div_self h1t_pos.ne'])
        refine ⟨(a', b', t), ⟨ha'_mem, hb'_mem, ht0, ht1⟩, ?_⟩
        have hlhs : t • a' + (1 - t) • b' =
            (t * (α * t₁ / t)) • a₁ + (t * (β * t₂ / t)) • a₂ +
              ((1 - t) * (α * (1 - t₁) / (1 - t))) • b₁ +
              ((1 - t) * (β * (1 - t₂) / (1 - t))) • b₂ := by
          simp only [a', b', smul_add, smul_smul, add_assoc]
        have hrhs : α • (t₁ • a₁ + (1 - t₁) • b₁) + β • (t₂ • a₂ + (1 - t₂) • b₂) =
            (α * t₁) • a₁ + (β * t₂) • a₂ +
              ((α * (1 - t₁)) • b₁ + (β * (1 - t₂)) • b₂) := by
          simp only [smul_add, smul_smul]
          abel
        change t • a' + (1 - t) • b' =
          α • (t₁ • a₁ + (1 - t₁) • b₁) + β • (t₂ • a₂ + (1 - t₂) • b₂)
        rw [hlhs, hrhs, mul_div_cancel₀ _ ht_pos.ne', mul_div_cancel₀ _ ht_pos.ne',
          mul_div_cancel₀ _ h1t_pos.ne', mul_div_cancel₀ _ h1t_pos.ne', add_assoc]
  refine ⟨J, hJ_comp, hJ_conv, hA_sub, hB_sub, ?_⟩
  rintro _ ⟨⟨a, b, t⟩, ⟨ha, hb, ht⟩, rfl⟩
  exact ⟨a, ha, b, hb, t, ht, rfl⟩

private lemma not_mem_closure_convexHull_biUnion_of_extreme {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {L : Set E} (hL_comp : IsCompact L) (hL_conv : Convex ℝ L)
    {e : E} (he : e ∈ L.extremePoints ℝ)
    {ι : Type*} (t : Finset ι) (C : ι → Set E)
    (hC_sub : ∀ i ∈ t, C i ⊆ L)
    (hC_comp : ∀ i ∈ t, IsCompact (C i))
    (hC_conv : ∀ i ∈ t, Convex ℝ (C i))
    (hC_not_mem : ∀ i ∈ t, e ∉ C i) :
    e ∉ closure (convexHull ℝ (⋃ i ∈ t, C i)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hC_sub_s : ∀ i ∈ s, C i ⊆ L := fun i hi ↦ hC_sub i (Finset.mem_insert_of_mem hi)
    have hC_comp_s : ∀ i ∈ s, IsCompact (C i) := fun i hi ↦ hC_comp i (Finset.mem_insert_of_mem hi)
    have hC_conv_s : ∀ i ∈ s, Convex ℝ (C i) := fun i hi ↦ hC_conv i (Finset.mem_insert_of_mem hi)
    have hC_not_s : ∀ i ∈ s, e ∉ C i := fun i hi ↦ hC_not_mem i (Finset.mem_insert_of_mem hi)
    have he_not_B := ih hC_sub_s hC_comp_s hC_conv_s hC_not_s
    let A : Set E := C a
    let B : Set E := closure (convexHull ℝ (⋃ i ∈ s, C i))
    have hA_sub : A ⊆ L := hC_sub a (Finset.mem_insert_self a s)
    have hA_comp : IsCompact A := hC_comp a (Finset.mem_insert_self a s)
    have hA_conv : Convex ℝ A := hC_conv a (Finset.mem_insert_self a s)
    have he_not_A : e ∉ A := hC_not_mem a (Finset.mem_insert_self a s)
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    rcases A.eq_empty_or_nonempty with hA_emp | hA_ne
    · simpa [A, hA_emp] using he_not_B
    · rcases (⋃ i ∈ s, C i).eq_empty_or_nonempty with hUs_emp | hUs_ne
      · have hclA : closure (convexHull ℝ A) = A := by
          rw [hA_conv.convexHull_eq]
          exact hA_comp.isClosed.closure_eq
        simpa [A, hUs_emp, hclA] using he_not_A
      · have hUs_sub_L : (⋃ i ∈ s, C i) ⊆ L := iUnion₂_subset fun i hi ↦ hC_sub_s i hi
        have hB_sub_L : B ⊆ L :=
          hL_comp.isClosed.closure_subset_iff.mpr (convexHull_min hUs_sub_L hL_conv)
        have hB_comp : IsCompact B := hL_comp.of_isClosed_subset isClosed_closure hB_sub_L
        have hB_conv : Convex ℝ B := (convex_convexHull ℝ _).closure
        have hB_ne : B.Nonempty := hUs_ne.mono ((subset_convexHull ℝ _).trans subset_closure)
        obtain ⟨J, hJ_comp, hJ_conv, hA_J, hB_J, hJ_mem⟩ :=
          isCompact_and_convex_join hA_comp hA_conv hA_ne hB_comp hB_conv hB_ne
        have hsub_J : A ∪ ⋃ i ∈ s, C i ⊆ J :=
          union_subset hA_J (((subset_convexHull ℝ _).trans subset_closure).trans hB_J)
        have hcl_J : closure (convexHull ℝ (A ∪ ⋃ i ∈ s, C i)) ⊆ J :=
          hJ_comp.isClosed.closure_subset_iff.mpr (convexHull_min hsub_J hJ_conv)
        intro he_cl
        obtain ⟨a', ha', b', hb', r, hr, he_eq⟩ := hJ_mem e (hcl_J he_cl)
        rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
        · simp only [zero_smul, sub_zero, one_smul, zero_add] at he_eq
          exact he_not_B (he_eq ▸ hb')
        · rcases eq_or_lt_of_le hr.2 with rfl | hr_lt1
          · simp only [one_smul, sub_self, zero_smul, add_zero] at he_eq
            exact he_not_A (he_eq ▸ ha')
          · have hopen : e ∈ openSegment ℝ a' b' :=
              ⟨r, 1 - r, hr_pos, sub_pos.mpr hr_lt1, add_sub_cancel r 1, he_eq.symm⟩
            have ha'_eq : a' = e := he.2 (hA_sub ha') (hB_sub_L hb') hopen
            exact he_not_A (ha'_eq ▸ ha')

/-- Choquet slice separation at an extreme point: every open neighborhood of an extreme point `e`
of a compact convex subset `L` of a locally convex Hausdorff real topological vector space contains
a closed half-space slice `{x ∈ L | α ≤ g x}` for some continuous linear functional `g` and
scalar `α < g e`. -/
theorem Convex.choquet_slice_of_mem_extremePoints {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {L : Set E} (hL_comp : IsCompact L) (hL_conv : Convex ℝ L)
    {e : E} (he : e ∈ L.extremePoints ℝ)
    {U : Set E} (hU_open : IsOpen U) (heU : e ∈ U) :
    ∃ (g : StrongDual ℝ E) (α : ℝ), α < g e ∧ ∀ x ∈ L, α ≤ g x → x ∈ U := by
  let D : Set E := L \ U
  have hD_comp : IsCompact D := hL_comp.diff hU_open
  have he_not_D : e ∉ D := fun h ↦ h.2 heU
  have hsep : ∀ d : D, ∃ l : StrongDual ℝ E, l d.val < l e := fun ⟨d, hd⟩ ↦
    geometric_hahn_banach_point_point (fun h ↦ he_not_D (h ▸ hd))
  choose l hl using hsep
  let u : D → ℝ := fun d ↦ (l d d.val + l d e) / 2
  have hcover : D ⊆ ⋃ d : D, { w : E | l d w < u d } := fun w hw ↦
    mem_iUnion.mpr ⟨⟨w, hw⟩, by dsimp [u]; linarith [hl ⟨w, hw⟩]⟩
  obtain ⟨t, ht⟩ := hD_comp.elim_finite_subcover (fun d : D ↦ { w : E | l d w < u d })
    (fun d ↦ isOpen_lt (l d).continuous continuous_const) hcover
  let H : D → Set E := fun d ↦ L ∩ { w : E | l d w ≤ u d }
  let J : Set E := closure (convexHull ℝ (⋃ d ∈ t, H d))
  have hJ_conv : Convex ℝ J := (convex_convexHull ℝ _).closure
  have he_not_J : e ∉ J := not_mem_closure_convexHull_biUnion_of_extreme hL_comp hL_conv he t H
    (fun _ _ ↦ inter_subset_left)
    (fun d _ ↦ hL_comp.inter_right (isClosed_le (l d).continuous continuous_const))
    (fun d _ ↦ hL_conv.inter (convex_halfSpace_le (l d).toLinearMap.isLinear (u d)))
    (fun d _ hmem ↦ by
      have hle : l d e ≤ u d := hmem.2
      dsimp [u] at hle
      linarith [hl d])
  obtain ⟨g, α, hJ_lt, hα_lt⟩ :=
    geometric_hahn_banach_closed_point hJ_conv isClosed_closure he_not_J
  refine ⟨g, α, hα_lt, fun x hxL hgx ↦ ?_⟩
  by_contra hxU
  have hx_cov := ht ⟨hxL, hxU⟩
  simp only [mem_iUnion, exists_prop] at hx_cov
  obtain ⟨d, hdt, hlt⟩ := hx_cov
  have hxH : x ∈ H d := ⟨hxL, show (l d) x ≤ u d from le_of_lt hlt⟩
  have hxJ : x ∈ J := subset_closure (subset_convexHull ℝ _ (mem_biUnion hdt hxH))
  linarith [hJ_lt x hxJ]

private lemma dense_extremePoints_sdiff_closed_convex {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {G : Set E} (hG_comp : IsCompact G) (hG_conv : Convex ℝ G)
    {E₀ : Set E} (hE₀_ne : E₀.Nonempty) (hE₀_ext : IsExtreme ℝ G E₀)
    (hG_eq : G = closure (convexHull ℝ E₀))
    {C : Set E} (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (hdisj : Disjoint E₀ C)
    {U : Set E} (hU_open : IsOpen U) (hGU_ne : (G.extremePoints ℝ ∩ U).Nonempty) :
    ((G.extremePoints ℝ ∩ U) \ C).Nonempty := by
  by_contra hGU_C
  have hsub : G.extremePoints ℝ ∩ U ⊆ C := fun x hx ↦ by
    by_contra hxC
    exact hGU_C ⟨x, hx, hxC⟩
  obtain ⟨e, heG, heU⟩ := hGU_ne
  let M : Set E := closure (G.extremePoints ℝ)
  have hM_sub : M ⊆ G := hG_comp.isClosed.closure_subset_iff.mpr extremePoints_subset
  have hM_comp : IsCompact M := hG_comp.of_isClosed_subset isClosed_closure hM_sub
  have hMU_comp : IsCompact (M \ U) := hM_comp.diff hU_open
  have he_not_MU : e ∉ M \ U := fun h ↦ h.2 heU
  have hsep : ∀ d : ↑(M \ U), ∃ l : StrongDual ℝ E, l d.val < l e := fun d ↦
    geometric_hahn_banach_point_point (fun h ↦ he_not_MU (h ▸ d.property))
  choose l hl using hsep
  let u : ↑(M \ U) → ℝ := fun d ↦ (l d d.val + l d e) / 2
  have hcover : M \ U ⊆ ⋃ d : ↑(M \ U), { w : E | l d w < u d } := fun w hw ↦
    mem_iUnion.mpr ⟨⟨w, hw⟩, by dsimp [u]; linarith [hl ⟨w, hw⟩]⟩
  obtain ⟨t, ht⟩ := hMU_comp.elim_finite_subcover (fun d : ↑(M \ U) ↦ { w : E | l d w < u d })
    (fun d ↦ isOpen_lt (l d).continuous continuous_const) hcover
  let H : ↑(M \ U) → Set E := fun d ↦ G ∩ { w : E | l d w ≤ u d }
  let B : Set E := closure (convexHull ℝ (⋃ d ∈ t, H d))
  have he_not_B : e ∉ B := not_mem_closure_convexHull_biUnion_of_extreme hG_comp hG_conv heG t H
    (fun _ _ ↦ inter_subset_left)
    (fun d _ ↦ hG_comp.inter_right (isClosed_le (l d).continuous continuous_const))
    (fun d _ ↦ hG_conv.inter (convex_halfSpace_le (l d).toLinearMap.isLinear (u d)))
    (fun d _ hmem ↦ by
      have hle : l d e ≤ u d := hmem.2
      dsimp [u] at hle
      linarith [hl d])
  have hGC_comp : IsCompact (G ∩ C) := hG_comp.inter_right hC_comp.isClosed
  have hGC_conv : Convex ℝ (G ∩ C) := hG_conv.inter hC_conv
  have hGC_ne : (G ∩ C).Nonempty := ⟨e, heG.1, hsub ⟨heG, heU⟩⟩
  have hB_sub : B ⊆ G :=
    hG_comp.isClosed.closure_subset_iff.mpr
      (convexHull_min (iUnion₂_subset fun _ _ ↦ inter_subset_left) hG_conv)
  have hB_comp : IsCompact B := hG_comp.of_isClosed_subset isClosed_closure hB_sub
  have hB_conv : Convex ℝ B := (convex_convexHull ℝ _).closure
  have hext_sub : G.extremePoints ℝ ⊆ (G ∩ C) ∪ B := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact Or.inl ⟨hx.1, hsub ⟨hx, hxU⟩⟩
    · have hx_cov := ht ⟨subset_closure hx, hxU⟩
      simp only [mem_iUnion, exists_prop] at hx_cov
      obtain ⟨d, hdt, hlt⟩ := hx_cov
      have hxH : x ∈ H d := ⟨hx.1, show (l d) x ≤ u d from le_of_lt hlt⟩
      exact Or.inr (subset_closure (subset_convexHull ℝ _ (mem_biUnion hdt hxH)))
  have hG_sub_union : G ⊆ closure (convexHull ℝ ((G ∩ C) ∪ B)) := by
    conv_lhs => rw [← closure_convexHull_extremePoints hG_comp hG_conv]
    exact closure_mono (convexHull_mono hext_sub)
  rcases B.eq_empty_or_nonempty with hB_emp | hB_ne
  · have hclGC : closure (convexHull ℝ (G ∩ C)) = G ∩ C := by
      rw [hGC_conv.convexHull_eq]
      exact hGC_comp.isClosed.closure_eq
    obtain ⟨x₀, hx₀⟩ := hE₀_ne
    have hx₀_C : x₀ ∈ C := by
      have hmem : x₀ ∈ G ∩ C := by
        simpa [hB_emp, hclGC] using hG_sub_union (hE₀_ext.subset hx₀)
      exact hmem.2
    exact Set.disjoint_left.mp hdisj hx₀ hx₀_C
  · obtain ⟨J, hJ_comp, hJ_conv, hGC_J, hB_J, hJ_mem⟩ :=
      isCompact_and_convex_join hGC_comp hGC_conv hGC_ne hB_comp hB_conv hB_ne
    have hsub_J : (G ∩ C) ∪ B ⊆ J := union_subset hGC_J hB_J
    have hG_J : G ⊆ J :=
      hG_sub_union.trans (hJ_comp.isClosed.closure_subset_iff.mpr (convexHull_min hsub_J hJ_conv))
    have hE₀_B : E₀ ⊆ B := by
      intro x hx
      obtain ⟨a, ha, b, hb, r, hr, hx_eq⟩ := hJ_mem x (hG_J (hE₀_ext.subset hx))
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · simp only [zero_smul, sub_zero, one_smul, zero_add] at hx_eq
        exact hx_eq ▸ hb
      · rcases eq_or_lt_of_le hr.2 with rfl | hr_lt1
        · simp only [one_smul, sub_self, zero_smul, add_zero] at hx_eq
          exact False.elim (Set.disjoint_left.mp hdisj (hx_eq ▸ hx) ha.2)
        · have hopen : x ∈ openSegment ℝ a b :=
            ⟨r, 1 - r, hr_pos, sub_pos.mpr hr_lt1, add_sub_cancel r 1, hx_eq.symm⟩
          have ha_E₀ : a ∈ E₀ := hE₀_ext.left_mem_of_mem_openSegment ha.1 (hB_sub hb) hx hopen
          exact False.elim (Set.disjoint_left.mp hdisj ha_E₀ ha.2)
    have hGB : G ⊆ B := by
      rw [hG_eq]
      exact hB_comp.isClosed.closure_subset_iff.mpr (convexHull_min hE₀_B hB_conv)
    exact he_not_B (hGB heG.1)

private lemma exists_extremePoint_natFun_of_extreme {K : Set (ℕ → ℝ)}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {E₀ : Set (ℕ → ℝ)} (hE₀_ne : E₀.Nonempty) (hE₀_ext : IsExtreme ℝ K E₀)
    {C : ℕ → Set (ℕ → ℝ)} (hC_comp : ∀ n, IsCompact (C n))
    (hC_conv : ∀ n, Convex ℝ (C n))
    (hdiff : K \ E₀ ⊆ ⋃ n, C n) (hdisj : ∀ n, Disjoint E₀ (C n)) :
    ∃ z ∈ K.extremePoints ℝ, ∀ n, z ∉ C n := by
  let G : Set (ℕ → ℝ) := closure (convexHull ℝ E₀)
  have hG_sub : G ⊆ K :=
    hK_comp.isClosed.closure_subset_iff.mpr (convexHull_min hE₀_ext.subset hK_conv)
  have hG_comp : IsCompact G := hK_comp.of_isClosed_subset isClosed_closure hG_sub
  have hG_conv : Convex ℝ G := (convex_convexHull ℝ E₀).closure
  have hE₀_G : E₀ ⊆ G := (subset_convexHull ℝ E₀).trans subset_closure
  have hG_ne : G.Nonempty := hE₀_ne.mono hE₀_G
  have hE₀_ext_G : IsExtreme ℝ G E₀ := hE₀_ext.mono hG_sub hE₀_G
  let Bopen : (ℕ → ℝ) → ℕ → Set (ℕ → ℝ) := fun e n ↦
    { w : ℕ → ℝ | ∀ k ≤ n, |w k - e k| < 1 / (2 * ((n : ℝ) + 1)) }
  have hBopen_open : ∀ e n, IsOpen (Bopen e n) := by
    intro e n
    have heq : Bopen e n =
        ⋂ k ∈ Finset.Iic n, { w : ℕ → ℝ | |w k - e k| < 1 / (2 * ((n : ℝ) + 1)) } := by
      ext w
      simp [Bopen]
    rw [heq]
    refine isOpen_biInter_finset fun k _ ↦ isOpen_lt ?_ continuous_const
    exact continuous_abs.comp ((continuous_apply k).sub continuous_const)
  have he_Bopen : ∀ e n, e ∈ Bopen e n := by
    intro e n k _
    simp only [sub_self, abs_zero]
    positivity
  let Step (n : ℕ) :=
    { p : (ℕ → ℝ) × StrongDual ℝ (ℕ → ℝ) × ℝ //
      p.1 ∈ G.extremePoints ℝ ∧ p.2.2 < p.2.1 p.1 ∧
      { x ∈ G | p.2.2 ≤ p.2.1 x } ⊆ Bopen p.1 n ∩ (univ \ C n) }
  have hstep0 : Nonempty (Step 0) := by
    have hGU : (G.extremePoints ℝ ∩ univ).Nonempty := by
      simpa using hG_comp.extremePoints_nonempty hG_ne
    obtain ⟨e₀, ⟨he₀, _⟩, he₀_not_C⟩ := dense_extremePoints_sdiff_closed_convex
      hG_comp hG_conv hE₀_ne hE₀_ext_G rfl (hC_comp 0) (hC_conv 0) (hdisj 0) isOpen_univ hGU
    let U₀ : Set (ℕ → ℝ) := Bopen e₀ 0 ∩ (univ \ C 0)
    have hU₀_open : IsOpen U₀ := (hBopen_open e₀ 0).inter (isOpen_univ.sdiff (hC_comp 0).isClosed)
    obtain ⟨g₀, α₀, hα₀, hslice₀⟩ :=
      hG_conv.choquet_slice_of_mem_extremePoints hG_comp he₀ hU₀_open
        ⟨he_Bopen e₀ 0, trivial, he₀_not_C⟩
    exact ⟨⟨(e₀, g₀, α₀), he₀, hα₀, fun x ⟨hxG, hgx⟩ ↦ hslice₀ x hxG hgx⟩⟩
  have hstep_full : ∀ n (s : Step n),
      ∃ s' : Step (n + 1),
        { x ∈ G | s'.val.2.2 ≤ s'.val.2.1 x } ⊆ { x ∈ G | s.val.2.2 ≤ s.val.2.1 x } := by
    intro n ⟨(eₙ, gₙ, αₙ), heₙ, hαₙ, _⟩
    let Vₙ : Set (ℕ → ℝ) := { x : ℕ → ℝ | αₙ < gₙ x }
    have hVₙ_open : IsOpen Vₙ := isOpen_lt continuous_const gₙ.continuous
    obtain ⟨e', ⟨he', he'V⟩, he'_not_C⟩ := dense_extremePoints_sdiff_closed_convex
      hG_comp hG_conv hE₀_ne hE₀_ext_G rfl (hC_comp (n + 1)) (hC_conv (n + 1)) (hdisj (n + 1))
      hVₙ_open ⟨eₙ, heₙ, hαₙ⟩
    let U' : Set (ℕ → ℝ) := Vₙ ∩ (Bopen e' (n + 1) ∩ (univ \ C (n + 1)))
    have hU'_open : IsOpen U' :=
      hVₙ_open.inter ((hBopen_open e' (n + 1)).inter (isOpen_univ.sdiff (hC_comp (n + 1)).isClosed))
    obtain ⟨g', α', hα', hslice'⟩ := hG_conv.choquet_slice_of_mem_extremePoints hG_comp he' hU'_open
      ⟨he'V, he_Bopen e' (n + 1), trivial, he'_not_C⟩
    refine ⟨⟨(e', g', α'), he', hα', fun x ⟨hxG, hgx⟩ ↦ (hslice' x hxG hgx).2⟩, ?_⟩
    intro x ⟨hxG, hgx⟩
    exact ⟨hxG, le_of_lt (hslice' x hxG hgx).1⟩
  let seq' : ∀ n, Step n :=
    Nat.rec (Classical.choice hstep0) fun n s ↦ Classical.choose (hstep_full n s)
  let S' : ℕ → Set (ℕ → ℝ) := fun n ↦ { x ∈ G | (seq' n).val.2.2 ≤ (seq' n).val.2.1 x }
  have hS'_ne : ∀ n, (S' n).Nonempty := fun n ↦
    ⟨(seq' n).val.1, (seq' n).property.1.1, le_of_lt (seq' n).property.2.1⟩
  have hS'_comp : ∀ n, IsCompact (S' n) := fun n ↦
    hG_comp.inter_right (isClosed_le continuous_const (seq' n).val.2.1.continuous)
  obtain ⟨z, hz_mem⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S' (fun n ↦ Classical.choose_spec (hstep_full n (seq' n))) hS'_ne (hS'_comp 0)
    (fun n ↦ (hS'_comp n).isClosed)
  rw [mem_iInter] at hz_mem
  have hzG : z ∈ G := (hz_mem 0).1
  have hz_ext_G : z ∈ G.extremePoints ℝ := by
    refine ⟨hzG, fun y hy w hw ⟨a, b, ha, hb, hab, hyw⟩ ↦ ?_⟩
    have h_or : ∀ n, y ∈ S' n ∨ w ∈ S' n := by
      intro n
      have hα : (seq' n).val.2.2 ≤ (seq' n).val.2.1 z := (hz_mem n).2
      rw [← hyw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hα
      by_contra! hnot
      have hy_lt : (seq' n).val.2.1 y < (seq' n).val.2.2 := lt_of_not_ge fun h ↦ hnot.1 ⟨hy, h⟩
      have hw_lt : (seq' n).val.2.1 w < (seq' n).val.2.2 := lt_of_not_ge fun h ↦ hnot.2 ⟨hw, h⟩
      have h1 : a * (seq' n).val.2.1 y < a * (seq' n).val.2.2 := mul_lt_mul_of_pos_left hy_lt ha
      have h2 : b * (seq' n).val.2.1 w < b * (seq' n).val.2.2 := mul_lt_mul_of_pos_left hw_lt hb
      have hsum_eq : a * (seq' n).val.2.2 + b * (seq' n).val.2.2 = (seq' n).val.2.2 := by
        linear_combination (seq' n).val.2.2 * hab
      linarith
    have h_eq_of_inf : ∀ u ∈ G, (∀ N : ℕ, ∃ n ≥ N, u ∈ S' n) → u = z := by
      intro u _ hinf
      ext k
      have hdiff : |u k - z k| ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        obtain ⟨n, hnN, hun⟩ := hinf (max N k)
        have hnk : k ≤ n := le_trans (le_max_right N k) hnN
        have hnN' : N ≤ n := le_trans (le_max_left N k) hnN
        have huB := ((seq' n).property.2.2 hun).1 k hnk
        have hzB := ((seq' n).property.2.2 (hz_mem n)).1 k hnk
        have h1div : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
        have hhalf : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
          field_simp
          ring
        have htri : |u k - z k| ≤ |u k - (seq' n).val.1 k| + |(seq' n).val.1 k - z k| := by
          simpa [sub_add_sub_cancel] using abs_add_le (u k - (seq' n).val.1 k) ((seq' n).val.1 k -
            z k)
        have hsymm : |(seq' n).val.1 k - z k| = |z k - (seq' n).val.1 k| := abs_sub_comm _ _
        rw [hsymm] at htri
        linarith
      have habs0 : |u k - z k| = 0 := le_antisymm hdiff (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
    by_cases hy_inf : ∀ N : ℕ, ∃ n ≥ N, y ∈ S' n
    · exact h_eq_of_inf y hy hy_inf
    · push Not at hy_inf
      obtain ⟨N₀, hN₀⟩ := hy_inf
      have hw_inf : ∀ N : ℕ, ∃ n ≥ N, w ∈ S' n := by
        intro N
        refine ⟨max N N₀, le_max_left N N₀, ?_⟩
        exact (h_or (max N N₀)).resolve_left (hN₀ _ (le_max_right N N₀))
      have hw_eq : w = z := h_eq_of_inf w hw hw_inf
      rw [hw_eq] at hyw
      have ha_eq : a • y = a • z := by
        have h1 : a • y + b • z = (a + b) • z := by rw [hab, one_smul]; exact hyw
        rw [add_smul] at h1
        exact add_right_cancel h1
      exact smul_right_injective (ℕ → ℝ) ha.ne' ha_eq
  have hz_not_C : ∀ n, z ∉ C n := fun n ↦ ((seq' n).property.2.2 (hz_mem n)).2.2
  have hz_E₀ : z ∈ E₀ := by
    by_contra hz_not_E₀
    obtain ⟨n, hzn⟩ := mem_iUnion.mp (hdiff ⟨hG_sub hzG, hz_not_E₀⟩)
    exact hz_not_C n hzn
  have hz_E₀_ext : z ∈ E₀.extremePoints ℝ := by
    rw [IsExtreme.extremePoints_eq hE₀_ext_G]
    exact ⟨hz_E₀, hz_ext_G⟩
  exact ⟨z, hE₀_ext.extremePoints_subset_extremePoints hz_E₀_ext, hz_not_C⟩

/-- Johannesen's extreme point theorem: if `K` is a compact convex subset of a locally convex
Hausdorff real topological vector space, `E₀ ⊆ K` is a nonempty extreme subset, and `C` is a
countable family of closed convex sets disjoint from `E₀` such that `K \ E₀ ⊆ ⋃ n, C n`, then
`E₀` contains an extreme point of `K`. -/
theorem IsExtreme.exists_mem_extremePoints_of_diff_subset_iUnion {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {E₀ : Set E} (hE₀_ne : E₀.Nonempty) (hE₀_ext : IsExtreme ℝ K E₀)
    {C : ℕ → Set E} (hC_closed : ∀ n, IsClosed (C n))
    (hC_conv : ∀ n, Convex ℝ (C n))
    (hdiff : K \ E₀ ⊆ ⋃ n, C n) (hdisj : ∀ n, Disjoint E₀ (C n)) :
    ∃ e ∈ K.extremePoints ℝ, e ∈ E₀ := by
  obtain ⟨x₀, hx₀⟩ := hE₀_ne
  have hsep : ∀ n : ℕ, ∃ (f : StrongDual ℝ E) (u : ℝ),
      (∀ y ∈ C n, f y < u) ∧ u < f x₀ := by
    intro n
    have hx₀_not_C : x₀ ∉ C n := Set.disjoint_left.mp (hdisj n) hx₀
    exact geometric_hahn_banach_closed_point (hC_conv n) (hC_closed n) hx₀_not_C
  choose f u hfu_lt hu_lt using hsep
  let Φ : E →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun x n ↦ f n x
      map_add' := fun x y ↦ by ext n; exact (f n).map_add x y
      map_smul' := fun r x ↦ by ext n; exact (f n).map_smul r x }
  have hΦ_cont : Continuous Φ := continuous_pi fun n ↦ (f n).continuous
  let K' : Set (ℕ → ℝ) := Φ '' K
  have hK'_comp : IsCompact K' := hK_comp.image hΦ_cont
  have hK'_conv : Convex ℝ K' := hK_conv.linear_image Φ
  let C' : ℕ → Set (ℕ → ℝ) := fun n ↦ Φ '' (K ∩ C n)
  have hC'_comp : ∀ n, IsCompact (C' n) := fun n ↦
    (hK_comp.inter_right (hC_closed n)).image hΦ_cont
  have hC'_conv : ∀ n, Convex ℝ (C' n) := fun n ↦
    (hK_conv.inter (hC_conv n)).linear_image Φ
  let E' : Set (ℕ → ℝ) := { z ∈ K' | ∀ x ∈ K, Φ x = z → x ∈ E₀ }
  have hE'_ne : E'.Nonempty := by
    refine ⟨Φ x₀, mem_image_of_mem Φ (hE₀_ext.subset hx₀), fun x hxK hΦx ↦ ?_⟩
    by_contra hx_not_E₀
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hdiff ⟨hxK, hx_not_E₀⟩)
    have hfn_eq : f n x = f n x₀ := congrFun hΦx n
    linarith [hfu_lt n x hxn, hu_lt n]
  have hE'_ext : IsExtreme ℝ K' E' := by
    refine ⟨fun _ hz ↦ hz.1, ?_⟩
    rintro z₁ ⟨x₁, hx₁K, rfl⟩ z₂ ⟨x₂, hx₂K, rfl⟩ z hzE' ⟨a, b, ha, hb, hab, hz_eq⟩
    refine ⟨mem_image_of_mem Φ hx₁K, fun y₁ hy₁K hΦy₁ ↦ ?_⟩
    let y : E := a • y₁ + b • x₂
    have hyK : y ∈ K := hK_conv hy₁K hx₂K ha.le hb.le hab
    have hΦy : Φ y = z := by simp only [y, map_add, map_smul, hΦy₁, hz_eq]
    have hyE₀ : y ∈ E₀ := hzE'.2 y hyK hΦy
    exact hE₀_ext.left_mem_of_mem_openSegment hy₁K hx₂K hyE₀ ⟨a, b, ha, hb, hab, rfl⟩
  have hdiff' : K' \ E' ⊆ ⋃ n, C' n := by
    rintro z ⟨⟨x, hxK, rfl⟩, hz_not_E'⟩
    have hall : ¬ ∀ y ∈ K, Φ y = Φ x → y ∈ E₀ := fun h ↦
      hz_not_E' ⟨mem_image_of_mem Φ hxK, h⟩
    push Not at hall
    obtain ⟨y, hyK, hΦy, hy_not_E₀⟩ := hall
    obtain ⟨n, hyn⟩ := mem_iUnion.mp (hdiff ⟨hyK, hy_not_E₀⟩)
    exact mem_iUnion.mpr ⟨n, y, ⟨hyK, hyn⟩, hΦy⟩
  have hdisj' : ∀ n, Disjoint E' (C' n) := by
    intro n
    rw [Set.disjoint_left]
    rintro z hzE' ⟨x, ⟨hxK, hxC⟩, rfl⟩
    exact Set.disjoint_left.mp (hdisj n) (hzE'.2 x hxK rfl) hxC
  obtain ⟨z, hz_ext, hz_not_C'⟩ := exists_extremePoint_natFun_of_extreme
    hK'_comp hK'_conv hE'_ne hE'_ext hC'_comp hC'_conv hdiff' hdisj'
  have hzE' : z ∈ E' := by
    refine ⟨hz_ext.1, fun x hxK hΦx ↦ ?_⟩
    by_contra hx_not_E₀
    obtain ⟨n, hxn⟩ := mem_iUnion.mp (hdiff ⟨hxK, hx_not_E₀⟩)
    exact hz_not_C' n ⟨x, ⟨hxK, hxn⟩, hΦx⟩
  let F : Set E := K ∩ { x : E | Φ x = z }
  obtain ⟨xz, hxzK, hΦxz⟩ := hz_ext.1
  have hF_ne : F.Nonempty := ⟨xz, hxzK, hΦxz⟩
  have hF_comp : IsCompact F := hK_comp.inter_right (isClosed_singleton.preimage hΦ_cont)
  have hF_ext : IsExtreme ℝ K F := by
    refine ⟨inter_subset_left, ?_⟩
    rintro y₁ hy₁K y₂ hy₂K y ⟨_, hΦy⟩ ⟨a, b, ha, hb, hab, hy_eq⟩
    refine ⟨hy₁K, ?_⟩
    have hopen' : z ∈ openSegment ℝ (Φ y₁) (Φ y₂) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      calc
        a • Φ y₁ + b • Φ y₂ = Φ (a • y₁ + b • y₂) := by simp
        _ = Φ y := by rw [hy_eq]
        _ = z := hΦy
    exact hz_ext.2 (mem_image_of_mem Φ hy₁K) (mem_image_of_mem Φ hy₂K) hopen'
  obtain ⟨e, heF⟩ := hF_comp.extremePoints_nonempty hF_ne
  exact ⟨e, hF_ext.extremePoints_subset_extremePoints heF, hzE'.2 e heF.1.1 heF.1.2⟩

end
