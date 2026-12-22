module

public import PaperLib.Topology.Baire.Pseudocomplete
public import PaperLib.Topology.Compactification.Basic

import PaperLib.Topology.Baire.BanachCategory
import PaperLib.Topology.Compactification.StoneCechChar

/-!
# Čech-Complete Spaces

This module develops Čech-complete topological spaces (`TopologicalSpace.IsCechCompleteSpace`) on
canonical `Mathlib` and `PaperLib` carriers:

1. **Definition and basic invariance**: Čech-completeness as $T_{3\frac{1}{2}}$ spaces whose
   canonical Stone--Čech image `Set.range (stoneCechUnit : X → StoneCech X)` is a $G_\delta$
   subset of `StoneCech X`, together with `@[simp, grind =] isCechCompleteSpace_iff`,
   `IsCechCompleteSpace.t35Space`, `instIsCechCompleteSpaceOfIsEmpty`, and homeomorphism invariance
   via `stoneCechCongr`.
2. **Characterization in arbitrary Hausdorff compactifications (Engelking, Thm. 3.9.2)**: a space is
   Čech-complete if and only if its image is $G_\delta$ in some (equivalently, every) Hausdorff
   compactification, established across universes using the Stone--Čech comparison quotient map
   `IsHausdorffCompactification.stoneCechExtensionMap`.
3. **Pseudocompleteness and the Baire property (Aarts--Lutzer 1973; Engelking, Thm. 3.9.3)**:
   every Čech-complete space is pseudocomplete (`IsCechCompleteSpace.toIsPseudocompleteSpace`) and
   hence a Baire space (`IsCechCompleteSpace.toBaireSpace`).
4. **Fundamental classes and subspace permanence**: compact Hausdorff, weakly locally compact
   Hausdorff, locally compact Hausdorff, and completely metrizable spaces are Čech-complete;
   closed, open, and $G_\delta$ subspaces, finite products, and countable products of
   Čech-complete spaces remain Čech-complete.
5. **Positive and negative witnesses**: $\mathbb{R}$, $[0, 1]$, and $(0, 1)$ are Čech-complete,
   whereas $\mathbb{Q}$ and indiscrete `Fin 2` are not Čech-complete.

## Main declarations

- `TopologicalSpace.IsCechCompleteSpace`, `TopologicalSpace.isCechCompleteSpace_iff`,
  `TopologicalSpace.IsCechCompleteSpace.t35Space`,
  `TopologicalSpace.instIsCechCompleteSpaceOfIsEmpty`,
  `Homeomorph.isCechCompleteSpace`, `Homeomorph.isCechCompleteSpace_iff`: Čech-complete spaces,
  empty-space instance, and homeomorphism invariance.
- `TopologicalSpace.IsCechCompleteSpace.isGδ_range_of_isHausdorffCompactification`,
  `TopologicalSpace.IsCechCompleteSpace.of_isHausdorffCompactification_isGδ`,
  `TopologicalSpace.isCechCompleteSpace_tfae`,
  `TopologicalSpace.isCechCompleteSpace_iff_forall_isHausdorffCompactification_isGδ`,
  `TopologicalSpace.isCechCompleteSpace_iff_exists_isHausdorffCompactification_isGδ`:
  characterization in arbitrary Hausdorff compactifications.
- `TopologicalSpace.IsCechCompleteSpace.toIsPseudocompleteSpace`,
  `TopologicalSpace.IsCechCompleteSpace.toBaireSpace`: Aarts--Lutzer pseudocompleteness and Baire
  category theorems.
- `TopologicalSpace.IsCechCompleteSpace.of_t2Space_weaklyLocallyCompactSpace`,
  `TopologicalSpace.IsCechCompleteSpace.of_t2Space_locallyCompactSpace`,
  `TopologicalSpace.IsCechCompleteSpace.of_compactSpace`,
  `TopologicalSpace.IsCechCompleteSpace.of_completelyMetrizableSpace`: fundamental Čech-complete
  classes.
- `IsClosed.isCechCompleteSpace`, `IsGδ.isCechCompleteSpace`, `IsOpen.isCechCompleteSpace`,
  `TopologicalSpace.IsCechCompleteSpace.prod`,
  `TopologicalSpace.IsCechCompleteSpace.pi_countable`: subspace and product permanence.
- `TopologicalSpace.isCechCompleteSpace_real`, `TopologicalSpace.isCechCompleteSpace_unitInterval`,
  `TopologicalSpace.isCechCompleteSpace_Ioo_zero_one_real`,
  `TopologicalSpace.not_isCechCompleteSpace_rat`,
  `TopologicalSpace.not_isCechCompleteSpace_indiscrete_fin_two`: positive and negative witnesses.

## References

* Francisco Javier García Pacheco, Álvaro García Zambrano, Fernando Rambla Barreno, *The Baire
  property in uniform spaces: a survey*, arXiv:2605.18225 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology

universe u v

namespace TopologicalSpace

/-! ### 1. Definition and basic invariance -/

section Definition

/-- A topological space $X$ is *Čech-complete* if it is Tychonoff ($T_{3\frac{1}{2}}$) and its
canonical image `Set.range (stoneCechUnit : X → StoneCech X)` is a $G_\delta$ subset of
`StoneCech X`. -/
class IsCechCompleteSpace (X : Type*) [TopologicalSpace X] : Prop extends T35Space X where
  /-- The canonical image `Set.range (stoneCechUnit : X → StoneCech X)` is a $G_\delta$ subset
  of `StoneCech X`. -/
  isGδ_range_stoneCechUnit : IsGδ (Set.range (stoneCechUnit : X → StoneCech X))

variable {X : Type*} [TopologicalSpace X]

/-- Equivalence characterization of `TopologicalSpace.IsCechCompleteSpace`. -/
@[simp, grind =]
theorem isCechCompleteSpace_iff :
    IsCechCompleteSpace X ↔
      T35Space X ∧ IsGδ (Set.range (stoneCechUnit : X → StoneCech X)) :=
  ⟨fun h ↦ ⟨h.toT35Space, h.isGδ_range_stoneCechUnit⟩,
   fun ⟨hT, hG⟩ ↦ @IsCechCompleteSpace.mk X _ hT hG⟩

/-- Every Čech-complete topological space is Tychonoff ($T_{3\frac{1}{2}}$). -/
theorem IsCechCompleteSpace.t35Space [h : IsCechCompleteSpace X] : T35Space X :=
  h.toT35Space

/-- Every empty topological space is vacuously Čech-complete. -/
instance instIsCechCompleteSpaceOfIsEmpty [IsEmpty X] : IsCechCompleteSpace X := by
  have hT : T35Space X :=
    { toT0Space := ⟨fun x ↦ isEmptyElim x⟩
      toCompletelyRegularSpace := ⟨fun x ↦ isEmptyElim x⟩ }
  refine @IsCechCompleteSpace.mk X _ hT ?_
  rw [Set.range_eq_empty]
  exact IsGδ.empty

end Definition

end TopologicalSpace

namespace Homeomorph

open TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Transfer of `TopologicalSpace.IsCechCompleteSpace` along a homeomorphism $e : X \simeq_t Y$. -/
theorem isCechCompleteSpace (e : X ≃ₜ Y) [IsCechCompleteSpace X] : IsCechCompleteSpace Y := by
  have hT : T35Space Y := e.symm.isEmbedding.t35Space
  refine @IsCechCompleteSpace.mk Y _ hT ?_
  rw [← stoneCechCongr_image_range_stoneCechUnit e, (stoneCechCongr e).image_eq_preimage_symm]
  exact IsCechCompleteSpace.isGδ_range_stoneCechUnit.preimage
    (stoneCechCongr e).symm.continuous

/-- Homeomorphism invariance of `TopologicalSpace.IsCechCompleteSpace`. -/
theorem isCechCompleteSpace_iff (e : X ≃ₜ Y) :
    IsCechCompleteSpace X ↔ IsCechCompleteSpace Y :=
  ⟨fun _ ↦ e.isCechCompleteSpace, fun _ ↦ e.symm.isCechCompleteSpace⟩

end Homeomorph

namespace TopologicalSpace

/-! ### 2. Characterization in arbitrary Hausdorff compactifications (Engelking, Thm. 3.9.2) -/

section CompactificationCharacterization

/-- If $X$ is Čech-complete, then for every Hausdorff compactification $\iota : X \to Y$ across any
universe, $\iota(X)$ is a $G_\delta$ subset of $Y$. -/
theorem IsCechCompleteSpace.isGδ_range_of_isHausdorffCompactification
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y] {ι : X → Y}
    (hι : IsHausdorffCompactification ι) [IsCechCompleteSpace X] :
    IsGδ (Set.range ι) := by
  have := hι.compactSpace
  have := hι.t2Space
  obtain ⟨W, hWo, hW⟩ :=
    IsGδ.eq_iInter_nat (IsCechCompleteSpace.isGδ_range_stoneCechUnit (X := X))
  let q := hι.stoneCechExtensionMap
  have hq_surj : Function.Surjective q := hι.isQuotientMap_stoneCechExtensionMap.surjective
  have hq_pre : q ⁻¹' Set.range ι = Set.range (stoneCechUnit : X → StoneCech X) :=
    Set.ext fun _ ↦ hι.stoneCechExtensionMap_mem_range_iff
  have hcompl : (Set.range ι)ᶜ = ⋃ n : ℕ, q '' (W n)ᶜ := by
    calc
      (Set.range ι)ᶜ = q '' (q ⁻¹' (Set.range ι)ᶜ) := (hq_surj.image_preimage _).symm
      _ = q '' (q ⁻¹' Set.range ι)ᶜ := by rw [Set.preimage_compl]
      _ = q '' (Set.range (stoneCechUnit : X → StoneCech X))ᶜ := by rw [hq_pre]
      _ = q '' (⋃ n : ℕ, (W n)ᶜ) := by rw [hW, Set.compl_iInter]
      _ = ⋃ n : ℕ, q '' (W n)ᶜ := Set.image_iUnion
  have hrange : Set.range ι = ⋂ n : ℕ, (q '' (W n)ᶜ)ᶜ := by
    rw [← compl_compl (Set.range ι), hcompl, Set.compl_iUnion]
  rw [hrange]
  refine IsGδ.iInter_of_isOpen fun n ↦ ?_
  exact (((hWo n).isClosed_compl.isCompact).image q.continuous).isClosed.isOpen_compl

/-- If $X$ admits a Hausdorff compactification $\iota : X \to Y$ across any universe whose image
`Set.range ι` is a $G_\delta$ subset of $Y$, then $X$ is Čech-complete. -/
theorem IsCechCompleteSpace.of_isHausdorffCompactification_isGδ
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y] {ι : X → Y}
    (hι : IsHausdorffCompactification ι) (hG : IsGδ (Set.range ι)) :
    IsCechCompleteSpace X := by
  have hT : T35Space X := hι.t35Space
  refine @IsCechCompleteSpace.mk X _ hT ?_
  have hpre : hι.stoneCechExtensionMap ⁻¹' Set.range ι =
      Set.range (stoneCechUnit : X → StoneCech X) :=
    Set.ext fun _ ↦ hι.stoneCechExtensionMap_mem_range_iff
  rw [← hpre]
  exact hG.preimage hι.stoneCechExtensionMap.continuous

/-- **Characterization of Čech-completeness in Hausdorff compactifications** (Engelking,
Thm. 3.9.2): for a Tychonoff ($T_{3\frac{1}{2}}$) space $X : \mathrm{Type}\ u$, the following are
equivalent:
1. $X$ is Čech-complete;
2. `Set.range (stoneCechUnit : X → StoneCech X)` is a $G_\delta$ subset of `StoneCech X`;
3. `Set.range ι` is $G_\delta$ in $Y$ for every Hausdorff compactification $\iota : X \to Y$ in
   `Type u`;
4. `Set.range ι` is $G_\delta$ in $Y$ for some Hausdorff compactification $\iota : X \to Y$ in
   `Type u`;
5. `Set.range C.emb` is $G_\delta$ in $C$ for every bundled `C : HausdorffCompactification X`;
6. `Set.range C.emb` is $G_\delta$ in $C$ for some bundled `C : HausdorffCompactification X`. -/
theorem isCechCompleteSpace_tfae (X : Type u) [TopologicalSpace X] [T35Space X] :
    List.TFAE [
      IsCechCompleteSpace X,
      IsGδ (Set.range (stoneCechUnit : X → StoneCech X)),
      ∀ (Y : Type u) [TopologicalSpace Y] (ι : X → Y),
        IsHausdorffCompactification ι → IsGδ (Set.range ι),
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (ι : X → Y),
        IsHausdorffCompactification ι ∧ IsGδ (Set.range ι),
      ∀ C : HausdorffCompactification X, IsGδ (Set.range C.emb),
      ∃ C : HausdorffCompactification X, IsGδ (Set.range C.emb)
    ] := by
  tfae_have 1 → 2 := fun h ↦ h.isGδ_range_stoneCechUnit
  tfae_have 2 → 1 := fun h ↦ ⟨h⟩
  tfae_have 1 → 3 := fun _ _ _ _ hι ↦
    IsCechCompleteSpace.isGδ_range_of_isHausdorffCompactification hι
  tfae_have 3 → 5 := fun h C ↦ h C C.emb C.isHausdorffCompactification_emb
  tfae_have 5 → 6 := fun h ↦ ⟨.stoneCech X, h (.stoneCech X)⟩
  tfae_have 6 → 4 := fun ⟨C, hC⟩ ↦
    ⟨C, inferInstance, C.emb, C.isHausdorffCompactification_emb, hC⟩
  tfae_have 4 → 1 := fun ⟨_, _, _, hι, hG⟩ ↦
    IsCechCompleteSpace.of_isHausdorffCompactification_isGδ hι hG
  tfae_finish

/-- A Tychonoff space $X$ is Čech-complete if and only if its image is $G_\delta$ in every
Hausdorff compactification of $X$ in the same universe. -/
theorem isCechCompleteSpace_iff_forall_isHausdorffCompactification_isGδ
    {X : Type u} [TopologicalSpace X] [T35Space X] :
    IsCechCompleteSpace X ↔
      ∀ (Y : Type u) [TopologicalSpace Y] (ι : X → Y),
        IsHausdorffCompactification ι → IsGδ (Set.range ι) :=
  (isCechCompleteSpace_tfae X).out 1 3

/-- A Tychonoff space $X$ is Čech-complete if and only if its image is $G_\delta$ in some Hausdorff
compactification of $X$ in the same universe. -/
theorem isCechCompleteSpace_iff_exists_isHausdorffCompactification_isGδ
    {X : Type u} [TopologicalSpace X] [T35Space X] :
    IsCechCompleteSpace X ↔
      ∃ (Y : Type u) (_ : TopologicalSpace Y) (ι : X → Y),
        IsHausdorffCompactification ι ∧ IsGδ (Set.range ι) :=
  (isCechCompleteSpace_tfae X).out 1 4

end CompactificationCharacterization

/-! ### 3. Pseudocompleteness and the Baire property (Aarts--Lutzer 1973; Engelking, Thm. 3.9.3) -/

section PseudocompleteAndBaire

variable {X : Type*} [TopologicalSpace X]

/-- **Aarts--Lutzer theorem**: every Čech-complete topological space is pseudocomplete. -/
theorem IsCechCompleteSpace.toIsPseudocompleteSpace [IsCechCompleteSpace X] :
    IsPseudocompleteSpace X := by
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  have hqr : IsQuasiregularSpace (StoneCech X) := IsQuasiregularSpace.of_regularSpace
  let B : Set (Set (StoneCech X)) := {U : Set (StoneCech X) | IsOpen U ∧ U.Nonempty}
  have hB : IsPiBase B := isPiBase_setOf_isOpen_and_nonempty
  have hBcc : ∀ V ∈ B, IsCountablyCompact (closure V) :=
    fun _ _ ↦ isClosed_closure.isCompact.isCountablyCompact
  have hps_range : IsPseudocompleteSpace (Set.range (stoneCechUnit : X → StoneCech X)) :=
    IsPseudocompleteSpace.of_isGδ_of_dense_of_countablyCompact hqr hB hBcc
      denseRange_stoneCechUnit IsCechCompleteSpace.isGδ_range_stoneCechUnit
  exact isEmbedding_stoneCechUnit.toHomeomorph.symm.isPseudocompleteSpace

/-- **Čech--Baire theorem** (Engelking, Thm. 3.9.3): every Čech-complete topological space is a
Baire space. -/
instance (priority := 100) IsCechCompleteSpace.toBaireSpace [IsCechCompleteSpace X] :
    BaireSpace X :=
  have := IsCechCompleteSpace.toIsPseudocompleteSpace (X := X)
  IsPseudocompleteSpace.toBaireSpace

end PseudocompleteAndBaire

/-! ### 4. Fundamental Čech-complete classes -/

section FundamentalClasses

variable {X : Type*} [TopologicalSpace X]

/-- Every weakly locally compact Hausdorff space is Čech-complete. -/
theorem IsCechCompleteSpace.of_t2Space_weaklyLocallyCompactSpace
    [T2Space X] [WeaklyLocallyCompactSpace X] : IsCechCompleteSpace X := by
  have hT : T35Space X := OnePoint.isOpenEmbedding_coe.isEmbedding.t35Space
  refine @IsCechCompleteSpace.mk X _ hT ?_
  have hopen : IsOpen (Set.range (stoneCechUnit : X → StoneCech X)) :=
    isHausdorffCompactification_stoneCechUnit.isOpen_range_of_weaklyLocallyCompactSpace
  exact hopen.isGδ

/-- Every locally compact Hausdorff space is Čech-complete. -/
theorem IsCechCompleteSpace.of_t2Space_locallyCompactSpace
    [T2Space X] [LocallyCompactSpace X] : IsCechCompleteSpace X :=
  IsCechCompleteSpace.of_t2Space_weaklyLocallyCompactSpace

/-- Every compact Hausdorff space is Čech-complete. -/
theorem IsCechCompleteSpace.of_compactSpace [CompactSpace X] [T2Space X] :
    IsCechCompleteSpace X :=
  IsCechCompleteSpace.of_t2Space_locallyCompactSpace

/-- Every completely metrizable topological space is Čech-complete. -/
theorem IsCechCompleteSpace.of_completelyMetrizableSpace [IsCompletelyMetrizableSpace X] :
    IsCechCompleteSpace X := by
  classical
  let _ := upgradeIsCompletelyMetrizable X
  have hT : T35Space X := inferInstance
  refine @IsCechCompleteSpace.mk X _ hT ?_
  let ι : X → StoneCech X := stoneCechUnit
  let G : ℕ → Set (StoneCech X) := fun n ↦
    ⋃₀ {V : Set (StoneCech X) |
      IsOpen V ∧ ∃ x : X, ι ⁻¹' V ⊆ Metric.ball x (1 / ((n : ℝ) + 1))}
  have hGo : ∀ n, IsOpen (G n) := fun n ↦ isOpen_sUnion fun _ hV ↦ hV.1
  have hrange_eq : Set.range ι = ⋂ n, G n := by
    refine Subset.antisymm (fun _ hx ↦ mem_iInter.mpr fun n ↦ ?_) fun z hz ↦ ?_
    · rcases hx with ⟨x, rfl⟩
      obtain ⟨V, hVo, hVpre⟩ :=
        isEmbedding_stoneCechUnit.isInducing.isOpen_iff.mp (Metric.isOpen_ball (x := x)
          (ε := 1 / ((n : ℝ) + 1)))
      have hxV : ι x ∈ V := by
        change x ∈ ι ⁻¹' V
        rw [hVpre]
        exact Metric.mem_ball_self (by positivity)
      exact mem_sUnion.mpr ⟨V, ⟨hVo, x, hVpre.le⟩, hxV⟩
    · have hex : ∀ n : ℕ, ∃ (V : Set (StoneCech X)) (x : X),
          IsOpen V ∧ z ∈ V ∧ ι ⁻¹' V ⊆ Metric.ball x (1 / ((n : ℝ) + 1)) := fun n ↦ by
        obtain ⟨V, ⟨hVo, x, hVsub⟩, hzV⟩ := mem_sUnion.mp (mem_iInter.mp hz n)
        exact ⟨V, x, hVo, hzV, hVsub⟩
      choose V x hVo hzV hVsub using hex
      let W : ℕ → Set (StoneCech X) := Nat.rec (V 0) (fun n prev ↦ prev ∩ V (n + 1))
      have hWo : ∀ n, IsOpen (W n) :=
        Nat.rec (hVo 0) fun n ih ↦ ih.inter (hVo (n + 1))
      have hzW : ∀ n, z ∈ W n :=
        Nat.rec (hzV 0) fun n ih ↦ ⟨ih, hzV (n + 1)⟩
      have hW_anti : Antitone W := antitone_nat_of_succ_le fun n ↦ inter_subset_left
      have hW_sub_V : ∀ ⦃k m : ℕ⦄, k ≤ m → W m ⊆ V k := fun k m hkm ↦ by
        refine (hW_anti hkm).trans ?_
        cases k with
        | zero => exact Subset.rfl
        | succ j => exact inter_subset_right
      have hy_ex : ∀ n : ℕ, ∃ y : X, ι y ∈ W n := fun n ↦ by
        obtain ⟨_, hyW, y, rfl⟩ :=
          denseRange_stoneCechUnit.inter_open_nonempty (W n) (hWo n) ⟨z, hzW n⟩
        exact ⟨y, hyW⟩
      choose y hyW using hy_ex
      have hy_cauchy : CauchySeq y := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
        refine ⟨N, fun m hm k hk ↦ ?_⟩
        have hym : dist (y m) (x N) < 1 / ((N : ℝ) + 1) :=
          hVsub N (hW_sub_V hm (hyW m))
        have hyk : dist (y k) (x N) < 1 / ((N : ℝ) + 1) :=
          hVsub N (hW_sub_V hk (hyW k))
        calc
          dist (y m) (y k) ≤ dist (y m) (x N) + dist (x N) (y k) := dist_triangle _ _ _
          _ = dist (y m) (x N) + dist (y k) (x N) := by rw [dist_comm (x N) (y k)]
          _ < 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := add_lt_add hym hyk
          _ < ε := by linarith
      obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete hy_cauchy
      have hz_eq : z = ι y₀ := by
        by_contra hne
        obtain ⟨Oz, Oy, hOz, hOy, hzOz, hyOy, hdisj⟩ := t2_separation hne
        have hw_ex : ∀ n : ℕ, ∃ w : X, ι w ∈ Oz ∧ ι w ∈ W n := fun n ↦ by
          obtain ⟨_, ⟨hwOz, hwW⟩, w, rfl⟩ :=
            denseRange_stoneCechUnit.inter_open_nonempty (Oz ∩ W n) (hOz.inter (hWo n))
              ⟨z, hzOz, hzW n⟩
          exact ⟨w, hwOz, hwW⟩
        choose w hwOz hwW using hw_ex
        have hw_dist : ∀ n : ℕ, dist (w n) y₀ ≤ 2 / ((n : ℝ) + 1) := fun n ↦ by
          have hle_m : ∀ m ≥ n, dist (w n) (y m) ≤ 2 / ((n : ℝ) + 1) := fun m hm ↦ by
            have hwn : dist (w n) (x n) < 1 / ((n : ℝ) + 1) :=
              hVsub n (hW_sub_V le_rfl (hwW n))
            have hym : dist (y m) (x n) < 1 / ((n : ℝ) + 1) :=
              hVsub n (hW_sub_V hm (hyW m))
            have hlt : dist (w n) (y m) < 2 / ((n : ℝ) + 1) := calc
              dist (w n) (y m) ≤ dist (w n) (x n) + dist (x n) (y m) := dist_triangle _ _ _
              _ = dist (w n) (x n) + dist (y m) (x n) := by rw [dist_comm (x n) (y m)]
              _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add hwn hym
              _ = 2 / ((n : ℝ) + 1) := by ring
            exact hlt.le
          have htend : Tendsto (fun m ↦ dist (w n) (y m)) atTop (𝓝 (dist (w n) y₀)) :=
            tendsto_const_nhds.dist hy₀
          exact le_of_tendsto htend ((eventually_ge_atTop n).mono hle_m)
        have hw_tend : Tendsto w atTop (𝓝 y₀) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
          refine ⟨N, fun n hn ↦ ?_⟩
          have hle1 : (2 : ℝ) / ((n : ℝ) + 1) ≤ 2 / ((N : ℝ) + 1) := by
            have hle_nat : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hle_nat
          have hlt2 : (2 : ℝ) / ((N : ℝ) + 1) < ε := by
            have : (2 : ℝ) / ((N : ℝ) + 1) = 2 * (1 / ((N : ℝ) + 1)) := by ring
            linarith
          exact (hw_dist n).trans_lt (hle1.trans_lt hlt2)
        have hιw_tend : Tendsto (fun n ↦ ι (w n)) atTop (𝓝 (ι y₀)) :=
          (continuous_stoneCechUnit.tendsto y₀).comp hw_tend
        obtain ⟨n, hnOy⟩ := ((hιw_tend.eventually (hOy.mem_nhds hyOy)).and
          (Eventually.of_forall fun _ ↦ trivial)).exists
        exact Set.disjoint_left.mp hdisj (hwOz n) hnOy.1
      exact ⟨y₀, hz_eq.symm⟩
  rw [hrange_eq]
  exact IsGδ.iInter_of_isOpen hGo

end FundamentalClasses

end TopologicalSpace

/-! ### 5. Subspace and product permanence -/

section SubspacesAndProducts

open TopologicalSpace

/-- Every closed subset of a Čech-complete space is Čech-complete in the subspace topology. -/
theorem IsClosed.isCechCompleteSpace {X : Type u} [TopologicalSpace X] [IsCechCompleteSpace X]
    {s : Set X} (hs : IsClosed s) : IsCechCompleteSpace s := by
  have hι := isHausdorffCompactification_stoneCechSubspaceInclusion s
  refine IsCechCompleteSpace.of_isHausdorffCompactification_isGδ hι ?_
  have hpre : Subtype.val ⁻¹' Set.range (stoneCechUnit : X → StoneCech X) =
      Set.range (stoneCechSubspaceInclusion s) := by
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨x, hx⟩
      have hx_cl : x ∈ closure s := by
        rw [isEmbedding_stoneCechUnit.isInducing.closure_eq_preimage_closure_image]
        change stoneCechUnit x ∈ closure (stoneCechUnit '' s)
        exact hx.symm ▸ hz
      have hxs : x ∈ s := hs.closure_eq ▸ hx_cl
      exact ⟨⟨x, hxs⟩, Subtype.ext hx⟩
    · rintro ⟨⟨x, hxs⟩, hEq⟩
      exact ⟨x, congrArg Subtype.val hEq⟩
  rw [← hpre]
  exact IsCechCompleteSpace.isGδ_range_stoneCechUnit.preimage continuous_subtypeVal

/-- Every $G_\delta$ subset of a Čech-complete space is Čech-complete in the subspace topology. -/
theorem IsGδ.isCechCompleteSpace {X : Type u} [TopologicalSpace X] [IsCechCompleteSpace X]
    {s : Set X} (hs : IsGδ s) : IsCechCompleteSpace s := by
  have hι := isHausdorffCompactification_stoneCechSubspaceInclusion s
  refine IsCechCompleteSpace.of_isHausdorffCompactification_isGδ hι ?_
  obtain ⟨U, hUo, hs_eq⟩ := hs.eq_iInter_nat
  have hO_ex : ∀ n : ℕ, ∃ O : Set (StoneCech X), IsOpen O ∧ stoneCechUnit ⁻¹' O = U n :=
    fun n ↦ isEmbedding_stoneCechUnit.isInducing.isOpen_iff.mp (hUo n)
  choose O hOo hOU using hO_ex
  have hG : IsGδ (Set.range (stoneCechUnit : X → StoneCech X) ∩ ⋂ n : ℕ, O n) :=
    IsCechCompleteSpace.isGδ_range_stoneCechUnit.inter (IsGδ.iInter_of_isOpen hOo)
  have hpre : Subtype.val ⁻¹' (Set.range (stoneCechUnit : X → StoneCech X) ∩ ⋂ n : ℕ, O n) =
      Set.range (stoneCechSubspaceInclusion s) := by
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨⟨x, hx⟩, hzO⟩
      have hxs : x ∈ s := by
        rw [hs_eq]
        refine mem_iInter.mpr fun n ↦ ?_
        rw [← hOU n]
        change stoneCechUnit x ∈ O n
        exact hx.symm ▸ mem_iInter.mp hzO n
      exact ⟨⟨x, hxs⟩, Subtype.ext hx⟩
    · rintro ⟨⟨x, hxs⟩, hEq⟩
      have hx : stoneCechUnit x = z := congrArg Subtype.val hEq
      refine ⟨⟨x, hx⟩, mem_iInter.mpr fun n ↦ ?_⟩
      change z ∈ O n
      rw [← hx]
      have hxU : x ∈ U n := mem_iInter.mp (hs_eq ▸ hxs) n
      rwa [← hOU n] at hxU
  rw [← hpre]
  exact hG.preimage continuous_subtypeVal

/-- Every open subset of a Čech-complete space is Čech-complete in the subspace topology. -/
theorem IsOpen.isCechCompleteSpace {X : Type u} [TopologicalSpace X] [IsCechCompleteSpace X]
    {s : Set X} (hs : IsOpen s) : IsCechCompleteSpace s :=
  hs.isGδ.isCechCompleteSpace

end SubspacesAndProducts

namespace TopologicalSpace

section Products

/-- The finite product of two Čech-complete spaces is Čech-complete. -/
theorem IsCechCompleteSpace.prod {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [IsCechCompleteSpace X] [IsCechCompleteSpace Y] :
    IsCechCompleteSpace (X × Y) := by
  let ι : X × Y → StoneCech X × StoneCech Y :=
    Prod.map (stoneCechUnit : X → StoneCech X) (stoneCechUnit : Y → StoneCech Y)
  have hι : IsHausdorffCompactification ι :=
    ⟨inferInstance, inferInstance,
      isDenseEmbedding_stoneCechUnit.prodMap isDenseEmbedding_stoneCechUnit⟩
  refine IsCechCompleteSpace.of_isHausdorffCompactification_isGδ hι ?_
  have hrange : Set.range ι =
      (Prod.fst ⁻¹' Set.range (stoneCechUnit : X → StoneCech X)) ∩
        (Prod.snd ⁻¹' Set.range (stoneCechUnit : Y → StoneCech Y)) := by
    rw [Set.range_prodMap, Set.prod_eq]
  rw [hrange]
  exact (IsCechCompleteSpace.isGδ_range_stoneCechUnit.preimage continuous_fst).inter
    (IsCechCompleteSpace.isGδ_range_stoneCechUnit.preimage continuous_snd)

/-- A countable Cartesian product of Čech-complete spaces is Čech-complete. -/
theorem IsCechCompleteSpace.pi_countable {ι : Type v} [Countable ι] {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, IsCechCompleteSpace (X i)] :
    IsCechCompleteSpace (∀ i, X i) := by
  let emb : (∀ i, X i) → (∀ i, StoneCech (X i)) :=
    Pi.map fun i ↦ (stoneCechUnit : X i → StoneCech (X i))
  have hemb_de : IsDenseEmbedding emb :=
    { IsEmbedding.piMap fun _ ↦ isEmbedding_stoneCechUnit with
      dense := DenseRange.piMap fun _ ↦ denseRange_stoneCechUnit }
  have hι : IsHausdorffCompactification emb := ⟨inferInstance, inferInstance, hemb_de⟩
  refine IsCechCompleteSpace.of_isHausdorffCompactification_isGδ hι ?_
  have hrange : Set.range emb =
      ⋂ i : ι, (fun z : ∀ j, StoneCech (X j) ↦ z i) ⁻¹'
        Set.range (stoneCechUnit : X i → StoneCech (X i)) := by
    rw [Set.range_piMap, Set.univ_pi_eq_iInter]
  rw [hrange]
  exact IsGδ.iInter fun i ↦
    IsCechCompleteSpace.isGδ_range_stoneCechUnit.preimage (continuous_apply i)

end Products

/-! ### 6. Positive and negative witnesses -/

section Witnesses

/-- Positive witness: the real line $\mathbb{R}$ is Čech-complete. -/
theorem isCechCompleteSpace_real : IsCechCompleteSpace ℝ :=
  IsCechCompleteSpace.of_completelyMetrizableSpace

/-- Positive witness: the compact unit interval `unitInterval` is Čech-complete. -/
theorem isCechCompleteSpace_unitInterval : IsCechCompleteSpace unitInterval :=
  IsCechCompleteSpace.of_compactSpace

/-- Positive witness: the open unit interval $(0, 1) \subseteq \mathbb{R}$ is Čech-complete. -/
theorem isCechCompleteSpace_Ioo_zero_one_real : IsCechCompleteSpace (Set.Ioo (0 : ℝ) 1) :=
  have : IsCechCompleteSpace ℝ := isCechCompleteSpace_real
  isOpen_Ioo.isCechCompleteSpace

/-- Negative witness: the rational space $\mathbb{Q}$ is not Čech-complete because it is not a
Baire space. -/
theorem not_isCechCompleteSpace_rat : ¬ IsCechCompleteSpace ℚ := fun _ ↦
  not_baireSpace_rat IsCechCompleteSpace.toBaireSpace

/-- Negative witness: indiscrete `Fin 2` (`WithTopology (Fin 2) ⊤`) is not Čech-complete because
it is not Tychonoff ($T_{3\frac{1}{2}}$). -/
theorem not_isCechCompleteSpace_indiscrete_fin_two :
    ¬ IsCechCompleteSpace (WithTopology (Fin 2) ⊤) := fun h ↦
  not_t35Space_indiscrete_fin_two h.t35Space

end Witnesses

end TopologicalSpace
