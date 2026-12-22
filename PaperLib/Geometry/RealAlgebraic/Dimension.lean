module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Geometry.RealAlgebraic.CAD.Projection
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Closure
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Fiber.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Fiber.Formula
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Strata

/-!
# Boundary Dimension Drop, Fiber-Dimension Stratification, and Semialgebraic Distance Functions

On $\mathbb{R}^n$ (`Fin n → ℝ`), `TauCeti.semialgebraicDim s` takes values in `WithBot ℕ∞`,
assigning `⊥` to `∅` and $d \in \{0, \dots, n\}$ to every nonempty subset. While closure preserves
dimension (`TauCeti.IsSemialgebraic.semialgebraicDim_closure`), passing to $\overline{s} \setminus
s$ strictly drops dimension. This module proves zero-dimensional finiteness, strict boundary
dimension drop $\dim(\overline{s} \setminus s) < \dim(s)$, ambient frontier bounds and sharpness
witnesses, the exact stratified fiber-dimension formula $\dim(s) = \max_{0 \le d \le n} (\dim(Y_d)
+ d) = \sup_{d \in \mathbb{N}} (\dim(Y_d) + d)$, global semialgebraicity and attainment of
Euclidean and supremum-norm distance functions, and semialgebraic curve selection on
$\mathbb{R}^1$.

## Main declarations

- `TauCeti.IsSemialgebraic.finite_iff_semialgebraicDim_le_zero`,
  `TauCeti.IsSemialgebraic.semialgebraicDim_closure_sdiff_lt`,
  `TauCeti.IsSemialgebraic.semialgebraicDim_frontier_lt_natCast`
- `TauCeti.IsSemialgebraicOn.semialgebraicDim_eq_iSup_fiber`,
  `TauCeti.IsSemialgebraicOn.semialgebraicDim_eq_sup_range_fiber`,
  `TauCeti.IsSemialgebraicOn.semialgebraicDim_le_image_add`,
  `TauCeti.IsSemialgebraicOn.semialgebraicDim_eq_image_add`
- `TauCeti.euclidInfDist`, `TauCeti.IsSemialgebraic.isSemialgebraicMap_infDist`,
  `TauCeti.IsSemialgebraic.isSemialgebraicMap_euclidInfDist`,
  `TauCeti.IsSemialgebraic.exists_curve_selection_fin_one`

## References

* Wenqiang Yang, Wenyuan Wu, Greg Reid, *Index Reduction for Degenerated Differential-Algebraic
  Equations by Embedding*, arXiv:2210.16707 (2022) (source licensed under CC BY 4.0).
-/

public section

open Function MvPolynomial Set Topology

namespace TauCeti

/-! ### Zero-dimensional finiteness and strict boundary dimension drop -/

section BoundaryDimensionDrop

variable {n : ℕ}

/-- Every singleton in `Fin n → ℝ` has semialgebraic dimension `0`. -/
@[simp]
theorem semialgebraicDim_singleton (x : Fin n → ℝ) :
    semialgebraicDim ({x} : Set (Fin n → ℝ)) = 0 := by
  simpa using semialgebraicDim_eq_of_isOpenEmbedding (singleton_nonempty x)
    (Homeomorph.homeomorphOfUnique ({x} : Set (Fin n → ℝ)) (Fin 0 → ℝ)).isOpenEmbedding

/-- Any finite subset of `Fin n → ℝ` has semialgebraic dimension at most `0`. -/
theorem semialgebraicDim_le_zero_of_finite {s : Set (Fin n → ℝ)} (hs : s.Finite) :
    semialgebraicDim s ≤ 0 := by
  have := hs.to_subtype
  rw [show s = ⋃ x : s, ({x.val} : Set (Fin n → ℝ)) by ext; simp,
    semialgebraicDim_iUnion_of_isLocallyClosed fun _ ↦ isClosed_singleton.isLocallyClosed]
  exact iSup_le fun x ↦ (semialgebraicDim_singleton x.val).le

/-- Any nonempty finite subset of `Fin n → ℝ` has semialgebraic dimension `0`. -/
theorem semialgebraicDim_eq_zero_of_finite {s : Set (Fin n → ℝ)} (hne : s.Nonempty)
    (hs : s.Finite) : semialgebraicDim s = 0 :=
  let ⟨x, hx⟩ := hne
  le_antisymm (semialgebraicDim_le_zero_of_finite hs)
    (by simpa using semialgebraicDim_mono (singleton_subset_iff.2 hx))

/-- Every nonempty subset of `Fin n → ℝ` has natural-number semialgebraic dimension `d ≤ n`. -/
theorem exists_natCast_eq_semialgebraicDim {s : Set (Fin n → ℝ)} (hne : s.Nonempty) :
    ∃ d ≤ n, semialgebraicDim s = d := by
  have hle := semialgebraicDim_le s
  cases hdim : semialgebraicDim s using WithBot.recBotCoe with
  | bot => exact (semialgebraicDim_eq_bot_iff.not.2 hne.ne_empty hdim).elim
  | coe a =>
    obtain ⟨d, rfl, hdn⟩ := ENat.le_natCast_iff.1 (by exact_mod_cast hdim ▸ hle : a ≤ (n : ℕ∞))
    exact ⟨d, hdn, rfl⟩

/-- A semialgebraic subset of `Fin n → ℝ` is finite if and only if its dimension is at most `0`. -/
theorem IsSemialgebraic.finite_iff_semialgebraicDim_le_zero {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic s) : s.Finite ↔ semialgebraicDim s ≤ 0 := by
  refine ⟨semialgebraicDim_le_zero_of_finite, fun h ↦ ?_⟩
  obtain ⟨𝒞, h𝒞, hsub⟩ := hs.exists_isCAD_subset_or_disjoint
  rw [← h𝒞.sUnion_sep_subset hsub]
  refine (h𝒞.finite.subset (sep_subset _ _)).sUnion fun E hE ↦ ?_
  obtain ⟨d, hdim, f, hf⟩ := h𝒞.exists_semialgebraicDim_eq hE.1
  obtain rfl : d = 0 := by
    exact_mod_cast le_antisymm (hdim ▸ (semialgebraicDim_mono hE.2).trans h) (Nat.cast_nonneg d)
  exact Set.Subsingleton.finite fun x hx y hy ↦
    congrArg Subtype.val (hf.injective (Subsingleton.elim (f ⟨x, hx⟩) (f ⟨y, hy⟩)))

/-- A semialgebraic subset of `Fin n → ℝ` is infinite if and only if its dimension is `≥ 1`. -/
theorem IsSemialgebraic.infinite_iff_one_le_semialgebraicDim {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic s) : s.Infinite ↔ (1 : WithBot ℕ∞) ≤ semialgebraicDim s := by
  rw [Set.Infinite, hs.finite_iff_semialgebraicDim_le_zero]
  rcases s.eq_empty_or_nonempty with rfl | hne; · simp
  obtain ⟨d, _, hd⟩ := exists_natCast_eq_semialgebraicDim hne
  rw [hd]; rcases eq_or_ne d 0 with rfl | hd0; · simp
  exact ⟨fun _ ↦ by exact_mod_cast Nat.pos_of_ne_zero hd0,
    fun _ hle ↦ hd0 (Nat.eq_zero_of_le_zero (by exact_mod_cast hle))⟩

/-- A semialgebraic subset of `Fin n → ℝ` is nonempty and finite iff its dimension is `0`. -/
theorem IsSemialgebraic.nonempty_and_finite_iff_semialgebraicDim_eq_zero {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic s) : (s.Nonempty ∧ s.Finite) ↔ semialgebraicDim s = 0 := by
  rw [hs.finite_iff_semialgebraicDim_le_zero]
  rcases s.eq_empty_or_nonempty with rfl | hne; · simp
  obtain ⟨d, _, hd⟩ := exists_natCast_eq_semialgebraicDim hne
  rw [hd]; simp only [hne, true_and]; rcases eq_or_ne d 0 with rfl | hd0; · simp
  exact ⟨fun hle ↦ (hd0 (Nat.eq_zero_of_le_zero (by exact_mod_cast hle))).elim,
    fun heq ↦ (hd0 (by exact_mod_cast heq)).elim⟩

private def coordEquivHomeomorph {m k : ℕ} (e : Fin m ≃ Fin k) : (Fin m → ℝ) ≃ₜ (Fin k → ℝ) :=
  { toFun := (· ∘ e.symm), invFun := (· ∘ e),
    left_inv := fun x ↦ by ext i; simp, right_inv := fun y ↦ by ext i; simp }

private lemma closure_inter_preimage_addNat_subset :
    ∀ {d k : ℕ} {𝒞 : Set (Set (Fin (d + k) → ℝ))}, IsCAD (d + k) 𝒞 →
      ∀ {F : Set (Fin (d + k) → ℝ)}, F ∈ 𝒞 →
      semialgebraicDim F ≤
        semialgebraicDim ((fun y : Fin (d + k) → ℝ ↦ y ∘ fun i : Fin d ↦ i.addNat k) '' F) →
      _root_.closure F ∩ (fun y : Fin (d + k) → ℝ ↦ y ∘ fun i : Fin d ↦ i.addNat k) ⁻¹'
        ((fun y : Fin (d + k) → ℝ ↦ y ∘ fun i : Fin d ↦ i.addNat k) '' F) ⊆ F
  | d, 0, _, _, _, _, _ => by
    rw [show (fun y : Fin (d + 0) → ℝ ↦ y ∘ fun i : Fin d ↦ i.addNat 0) = id by funext _ _; rfl,
      image_id, preimage_id]
    exact inter_subset_right
  | d, k + 1, 𝒞, h𝒞, F, hF, hdim => by
    have himg : (fun y : Fin (d + (k + 1)) → ℝ ↦ y ∘ fun i : Fin d ↦ i.addNat (k + 1)) '' F =
        (fun u : Fin (d + k) → ℝ ↦ u ∘ fun i : Fin d ↦ i.addNat k) '' (Fin.tail '' F) := by
      rw [← image_comp]; exact image_congr fun y _ ↦ funext fun i ↦
        congrArg y (Fin.ext (by simp [Nat.add_assoc]))
    have hF'mem : Fin.tail '' F ∈ image Fin.tail '' 𝒞 := mem_image_of_mem _ hF
    have hle₁ := (h𝒞.image_tail.isSemialgebraic hF'mem).semialgebraicDim_image_comp_le
      (fun i : Fin d ↦ i.addNat k)
    have hle₂ := (h𝒞.isSemialgebraic hF).semialgebraicDim_image_tail_le
    have hfin : ∀ x, {t : ℝ | Fin.cons t x ∈ F}.Finite := by
      rcases h𝒞.semialgebraicDim_eq_image_tail_or_eq_image_tail_add_one hF with ⟨_, hf⟩ | ⟨hs, _⟩
      · exact hf
      · obtain ⟨d₀, hd₀, _, _⟩ := h𝒞.image_tail.exists_semialgebraicDim_eq hF'mem
        have hFF' := le_antisymm (hdim.trans (himg ▸ hle₁)) hle₂
        rw [hFF', hd₀] at hs; have : d₀ = d₀ + 1 := by exact_mod_cast hs
        omega
    obtain ⟨g, hg, hgF⟩ := h𝒞.exists_continuous_cons_mem hF
    rintro z ⟨hzcl, hzπ⟩
    have hzF' : Fin.tail z ∈ Fin.tail '' F :=
      closure_inter_preimage_addNat_subset h𝒞.image_tail hF'mem (hle₂.trans (himg ▸ hdim))
        ⟨image_closure_subset_closure_image (by fun_prop) (mem_image_of_mem Fin.tail hzcl),
          himg ▸ hzπ⟩
    let z' : {w : Fin (d + (k + 1)) → ℝ // Fin.tail w ∈ Fin.tail '' F} := ⟨z, hzF'⟩
    have hz_sub : z' ∈ _root_.closure (Subtype.val ⁻¹' F) := mem_closure_iff.2 fun U hU hzU ↦ by
      obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.1 hU
      obtain ⟨y, hyV, hyF⟩ := mem_closure_iff.1 hzcl V hVo hzU
      exact ⟨⟨y, mem_image_of_mem Fin.tail hyF⟩, hyV, hyF⟩
    have h0 : z 0 = g ⟨Fin.tail z, hzF'⟩ := by
      refine ((isClosed_eq ((continuous_apply 0).comp continuous_subtypeVal)
        (hg.comp (((continuous_pi fun l : Fin (d + k) ↦ continuous_apply l.succ).comp
          continuous_subtypeVal).subtype_mk fun w ↦ w.property))).closure_subset_iff.2 ?_) hz_sub
      exact fun w hw ↦ congrArg (· 0) (h𝒞.injOn_tail_of_finite hF hfin hw
        (hgF ⟨Fin.tail w.val, w.property⟩) (Fin.tail_cons (α := fun _ ↦ ℝ) _ _).symm)
    rw [← Fin.cons_self_tail z, h0]; exact hgF ⟨Fin.tail z, hzF'⟩

/-- **Strict boundary dimension drop.** For any nonempty semialgebraic subset `s ⊆ Fin n → ℝ`,
the closure difference `closure s \ s` has strictly smaller semialgebraic dimension than `s`. -/
theorem IsSemialgebraic.semialgebraicDim_closure_sdiff_lt {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic s) (hne : s.Nonempty) :
    semialgebraicDim (_root_.closure s \ s) < semialgebraicDim s := by
  classical
  obtain ⟨d, hdn, hd⟩ := exists_natCast_eq_semialgebraicDim hne
  refine lt_of_le_of_ne ((semialgebraicDim_mono sdiff_subset).trans_eq hs.semialgebraicDim_closure)
    fun heq ↦ ?_
  obtain ⟨ι, hι, hint⟩ := (hs.closure.sdiff hs).natCast_le_semialgebraicDim_iff.1 (heq ▸ hd.ge)
  let k := n - d
  have ⟨e, he⟩ : ∃ e : Fin (d + k) ≃ Fin n, ∀ i : Fin d, e (i.addNat k) = ι i := by
    let p : Fin (d + k) → Prop := (· ∈ range fun i : Fin d ↦ i.addNat k)
    let q : Fin n → Prop := (· ∈ range ι)
    let eA := Equiv.ofInjective (fun i : Fin d ↦ i.addNat k) fun _ _ h ↦
      Fin.ext (by simpa using congrArg Fin.val h)
    let e₁ : {a // p a} ≃ {b // q b} := eA.symm.trans (Equiv.ofInjective ι hι)
    have hcard : Fintype.card {a // ¬ p a} = Fintype.card {b // ¬ q b} := by
      have hc₁ := Fintype.card_subtype_compl p; have hc₂ := Fintype.card_subtype_compl q
      have he₁ := Fintype.card_congr e₁; simp only [Fintype.card_fin] at hc₁ hc₂
      have := Nat.add_sub_of_le hdn; omega
    refine ⟨(Equiv.sumCompl p).symm.trans
        ((Equiv.sumCongr e₁ (Fintype.equivOfCardEq hcard)).trans (Equiv.sumCompl q)), fun i ↦ ?_⟩
    have hp : p (i.addNat k) := mem_range_self i
    simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hp, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl, e₁, show eA.symm ⟨i.addNat k, hp⟩ = i from
        eA.symm_apply_eq.2 rfl]
    exact congrArg Subtype.val (Equiv.ofInjective_apply ι hι i)
  let Φ := coordEquivHomeomorph e
  let s' : Set (Fin (d + k) → ℝ) := Φ ⁻¹' s
  have hs' : IsSemialgebraic s' := hs.preimage_comp e.symm
  have hs'dim : semialgebraicDim s' = d := by
    rw [← semialgebraicDim_image_comp_of_surjective e.symm.surjective s',
      show (fun y : Fin (d + k) → ℝ ↦ y ∘ e.symm) '' s' = s from Φ.surjective.image_preimage s, hd]
  let π : (Fin (d + k) → ℝ) → Fin d → ℝ := fun y ↦ y ∘ fun i : Fin d ↦ i.addNat k
  have hπ_img : π '' (_root_.closure s' \ s') =
      (fun x : Fin n → ℝ ↦ x ∘ ι) '' (_root_.closure s \ s) := by
    dsimp only [s']; rw [← Φ.preimage_closure, ← preimage_sdiff]; ext z
    exact ⟨fun ⟨y, hy, hzy⟩ ↦ ⟨Φ y, hy, hzy ▸ funext fun i ↦ by
        change y (e.symm (ι i)) = _; rw [← he i, e.symm_apply_apply]; rfl⟩,
      fun ⟨x, hx, hxz⟩ ↦ ⟨Φ.symm x, by simpa using hx, hxz ▸ funext fun i ↦ congrArg x (he i)⟩⟩
  obtain ⟨m₁, p₁, Ψ₁, hs'_eq⟩ := hs'.exists_eq_setOf_sign_eval
  obtain ⟨m₂, p₂, Ψ₂, hb'_eq⟩ := (hs'.closure.sdiff hs').exists_eq_setOf_sign_eval
  obtain ⟨𝒞, h𝒞, hp⟩ := exists_isCAD_signInvariant (Finset.univ.image p₁ ∪ Finset.univ.image p₂)
  have hadapt_s : ∀ E ∈ 𝒞, E ⊆ s' ∨ Disjoint E s' := fun E hE ↦ hs'_eq ▸
    subset_or_disjoint_setOf_sign (f := fun i x ↦ eval x (p₁ i))
      (fun i ↦ hp _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) E hE)
      Ψ₁
  have hadapt_b : ∀ E ∈ 𝒞, E ⊆ _root_.closure s' \ s' ∨ Disjoint E (_root_.closure s' \ s') :=
    fun E hE ↦ hb'_eq ▸ subset_or_disjoint_setOf_sign (f := fun i x ↦ eval x (p₂ i))
      (fun i ↦ hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) E hE)
      Ψ₂
  have h𝒟 : IsCAD d (image π '' 𝒞) := h𝒞.image_comp_addNat
  have hπb_dim : (d : WithBot ℕ∞) ≤ semialgebraicDim (π '' (_root_.closure s' \ s')) :=
    (isOpen_interior.semialgebraicDim_eq (hπ_img.symm ▸ hint)).symm.trans_le
      (semialgebraicDim_mono interior_subset)
  let Bcells := {E ∈ 𝒞 | E ⊆ _root_.closure s' \ s'}
  have hBfin : Bcells.Finite := h𝒞.finite.subset (sep_subset _ _)
  have hπb_sup : semialgebraicDim (π '' (_root_.closure s' \ s')) =
      ⨆ E ∈ Bcells, semialgebraicDim (π '' E) := by
    rw [← h𝒞.sUnion_sep_subset hadapt_b, image_sUnion,
      semialgebraicDim_sUnion_of_isLocallyClosed (hBfin.image _)]
    · simp only [iSup_image]
    · rintro _ ⟨E, hE, rfl⟩; exact h𝒟.isLocallyClosed (mem_image_of_mem _ hE.1)
  obtain ⟨E₀, hE₀, hmax⟩ := exists_max_image Bcells (fun E ↦ semialgebraicDim (π '' E)) hBfin
    (ne_empty_iff_nonempty.1 fun h0 ↦ by rw [hπb_sup, h0] at hπb_dim; simp at hπb_dim)
  let C := π '' E₀
  have hCdim : semialgebraicDim C = d :=
    le_antisymm (semialgebraicDim_le C) (hπb_dim.trans (hπb_sup ▸ iSup₂_le hmax))
  have hCopen : IsOpen C := by
    obtain ⟨d', κ, hκ, hf⟩ := h𝒟.exists_injective_isOpenEmbedding_comp (mem_image_of_mem _ hE₀.1)
    obtain rfl : d' = d := by
      exact_mod_cast (semialgebraicDim_eq_of_isOpenEmbedding
        (h𝒟.isConnected (mem_image_of_mem _ hE₀.1)).nonempty hf).symm.trans hCdim
    let eκ := Equiv.ofBijective κ (Finite.injective_iff_bijective.1 hκ)
    simpa using ((show (coordEquivHomeomorph eκ) ∘ (fun x : C ↦ x.val ∘ κ) = Subtype.val from
      funext fun x ↦ funext fun i ↦ congrArg x.val (eκ.apply_symm_apply i)) ▸
      (coordEquivHomeomorph eκ).isOpenEmbedding.comp hf :
      IsOpenEmbedding (Subtype.val : C → Fin d' → ℝ)).isOpen_range
  obtain ⟨x₀, hx₀E⟩ := (h𝒞.isConnected hE₀.1).nonempty
  have hx₀b : x₀ ∈ _root_.closure s' \ s' := hE₀.2 hx₀E
  have hx₀C : x₀ ∈ π ⁻¹' C := mem_image_of_mem π hx₀E
  let Scells := {F ∈ 𝒞 | F ⊆ s' ∧ π '' F = C}
  have hx₀_cl : x₀ ∈ _root_.closure (⋃ F ∈ Scells, F) := by
    have hs_inter : s' ∩ π ⁻¹' C = ⋃ F ∈ Scells, F := by
      ext y; refine ⟨fun ⟨hys, hyC⟩ ↦ ?_, fun hy ↦ ?_⟩
      · obtain ⟨F, ⟨hF𝒞, hFs⟩, hyF⟩ := mem_sUnion.1 ((h𝒞.sUnion_sep_subset hadapt_s).symm ▸ hys)
        exact mem_iUnion₂.2 ⟨F, ⟨hF𝒞, hFs,
          (h𝒞.image_comp_addNat_eq_or_disjoint hF𝒞 hE₀.1).resolve_right
            (not_disjoint_iff.2 ⟨π y, mem_image_of_mem π hyF, hyC⟩)⟩, hyF⟩
      · obtain ⟨F, ⟨_, hFs, hFC⟩, hyF⟩ := mem_iUnion₂.1 hy
        exact ⟨hFs hyF, hFC ▸ mem_image_of_mem π hyF⟩
    rw [← hs_inter]; exact mem_closure_iff.2 fun U hUo hx₀U ↦
      let ⟨y, hyUV, hys⟩ := mem_closure_iff.1 hx₀b.1 (U ∩ π ⁻¹' C)
        (hUo.inter (hCopen.preimage (by fun_prop))) ⟨hx₀U, hx₀C⟩
      ⟨y, hyUV.1, hys, hyUV.2⟩
  rw [(h𝒞.finite.subset fun (_ : Set (Fin (d + k) → ℝ)) (hF : _ ∈ Scells) ↦ hF.1).closure_biUnion]
    at hx₀_cl
  obtain ⟨F, ⟨hF𝒞, hFs, hFC⟩, hx₀clF⟩ := mem_iUnion₂.1 hx₀_cl
  exact hx₀b.2 (hFs (closure_inter_preimage_addNat_subset h𝒞 hF𝒞
    (by rw [hFC, hCdim, ← hs'dim]; exact semialgebraicDim_mono hFs) ⟨hx₀clF, hFC.symm ▸ hx₀C⟩))

/-- For any nonempty open semialgebraic `s ⊆ Fin n → ℝ`, `dim (frontier s) < dim s`. -/
theorem IsSemialgebraic.semialgebraicDim_frontier_lt_of_isOpen {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic s) (ho : IsOpen s) (hne : s.Nonempty) :
    semialgebraicDim (_root_.frontier s) < semialgebraicDim s :=
  ho.frontier_eq ▸ hs.semialgebraicDim_closure_sdiff_lt hne

/-! ### Ambient frontier dimension bounds and lower-dimensional sharpness -/

/-- Every semialgebraic subset `s ⊆ Fin n → ℝ` has frontier with empty interior. -/
theorem IsSemialgebraic.interior_frontier_eq_empty {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic s) : _root_.interior (_root_.frontier s) = ∅ := by
  let V := _root_.interior (_root_.frontier s)
  have hVo : IsOpen V := isOpen_interior
  have hVsub_cl : V ⊆ _root_.closure s :=
    interior_subset.trans (sdiff_subset (s := _root_.closure s) (t := _root_.interior s))
  have hsV_nd : IsNowhereDense (s ∩ V) := (hs.inter hs.frontier.interior).isNowhereDense_iff.2
    (by rw [interior_inter, hVo.interior_eq]
        exact (Disjoint.eq_bot (disjoint_left.2 fun _ hx hs' ↦ (interior_subset hs').2 hx)))
  exact subset_empty_iff.1 (hsV_nd ▸ hVo.subset_interior_iff.2 fun x hxV ↦
    mem_closure_iff.2 fun U hUo hxU ↦
      let ⟨y, hyUV, hys⟩ := mem_closure_iff.1 (hVsub_cl hxV) (U ∩ V) (hUo.inter hVo) ⟨hxU, hxV⟩
      ⟨y, hyUV.1, hys, hyUV.2⟩)

/-- A semialgebraic subset of `Fin n → ℝ` has top dimension `n` iff its interior is nonempty. -/
theorem IsSemialgebraic.semialgebraicDim_eq_natCast_iff_interior_nonempty {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic s) : semialgebraicDim s = n ↔ (_root_.interior s).Nonempty := by
  refine ⟨fun h ↦ ?_, fun hint ↦ le_antisymm (semialgebraicDim_le s)
    ((isOpen_interior.semialgebraicDim_eq hint).symm.trans_le
      (semialgebraicDim_mono interior_subset))⟩
  obtain ⟨ι, hι, hint⟩ := hs.natCast_le_semialgebraicDim_iff.1 h.ge
  let H := coordEquivHomeomorph (Equiv.ofBijective ι (Finite.injective_iff_bijective.1 hι)).symm
  rw [show (fun x : Fin n → ℝ ↦ x ∘ ι) '' s = H '' s from rfl, ← H.image_interior] at hint
  exact hint.of_image

/-- In dimension `0`, every subset of `Fin 0 → ℝ` has empty frontier. -/
theorem frontier_eq_empty_fin_zero (s : Set (Fin 0 → ℝ)) : _root_.frontier s = ∅ := by simp

/-- For every semialgebraic `s ⊆ Fin n → ℝ`, `semialgebraicDim (frontier s) < n` (in particular
when `0 < n`, and `frontier s = ∅` when `n = 0`). -/
theorem IsSemialgebraic.semialgebraicDim_frontier_lt_natCast {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic s) : semialgebraicDim (_root_.frontier s) < n :=
  lt_of_le_of_ne (semialgebraicDim_le _) fun heq ↦
    (hs.frontier.semialgebraicDim_eq_natCast_iff_interior_nonempty.1 heq).ne_empty
      hs.interior_frontier_eq_empty

/-- For `n ≥ 1`, the frontier of any semialgebraic `s ⊆ Fin n → ℝ` has dimension `≤ n - 1`. -/
theorem IsSemialgebraic.semialgebraicDim_frontier_le_pred {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic s) (hn : 0 < n) :
    semialgebraicDim (_root_.frontier s) ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
  rcases (_root_.frontier s).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · obtain ⟨d, _, hd⟩ := exists_natCast_eq_semialgebraicDim hne
    have hdn : d < n := by exact_mod_cast hd ▸ hs.semialgebraicDim_frontier_lt_natCast
    have := Nat.sub_add_cancel hn; rw [hd]; exact_mod_cast (by omega : d ≤ n - 1)

/-- If `s ⊆ Fin n → ℝ` is semialgebraic of top dimension `n`, `dim (frontier s) < dim s`. -/
theorem IsSemialgebraic.semialgebraicDim_frontier_lt_of_semialgebraicDim_eq {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic s) (htop : semialgebraicDim s = n) :
    semialgebraicDim (_root_.frontier s) < semialgebraicDim s :=
  htop ▸ hs.semialgebraicDim_frontier_lt_natCast

/-- Sharpness counterexample in `Fin 1 → ℝ`: for `{0}`, `frontier {0} = {0}` has dimension `0`. -/
theorem semialgebraicDim_frontier_singleton_zero_fin_one :
    IsSemialgebraic ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) ∧
      _root_.frontier ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) = {(0 : Fin 1 → ℝ)} ∧
      semialgebraicDim (_root_.frontier ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ))) =
        semialgebraicDim ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) := by
  have hsemi : IsSemialgebraic ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) := by
    convert isSemialgebraic_eval_eq_zero (X 0 : MvPolynomial (Fin 1) ℝ) using 1
    ext x; simp [funext_iff]
  have hint : _root_.interior ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) = ∅ := by
    by_contra! hne
    have hdim := hsemi.semialgebraicDim_eq_natCast_iff_interior_nonempty.2 hne
    rw [semialgebraicDim_singleton] at hdim; norm_num at hdim
  have hfr : _root_.frontier ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) = {(0 : Fin 1 → ℝ)} := by
    rw [frontier, isClosed_singleton.closure_eq, hint, sdiff_empty]
  exact ⟨hsemi, hfr, congrArg semialgebraicDim hfr⟩

/-- Sharpness counterexample in `Fin 2 → ℝ`: for `L = {x | x 1 = 0}`, `frontier L = L` has
dimension `1 = semialgebraicDim L`. -/
theorem semialgebraicDim_frontier_line_fin_two :
    let L : Set (Fin 2 → ℝ) := {x | x 1 = 0}
    IsSemialgebraic L ∧ _root_.frontier L = L ∧ semialgebraicDim L = (1 : ℕ) ∧
      semialgebraicDim (_root_.frontier L) = semialgebraicDim L := by
  intro L
  have hL : IsSemialgebraic L := by
    convert isSemialgebraic_eval_eq_zero (X 1 : MvPolynomial (Fin 2) ℝ) using 1; ext x; simp [L]
  let e : (Fin 1 → ℝ) → Fin 2 → ℝ := fun t ↦ ![t 0, 0]
  have he_emb : IsEmbedding e :=
    .of_comp (by fun_prop) (g := fun x : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦ x 0) (by fun_prop) <| by
      convert (Homeomorph.refl (Fin 1 → ℝ)).isEmbedding using 1; ext t i; fin_cases i; simp [e]
  have hdim : semialgebraicDim L = (1 : ℕ) := by
    rw [← show e '' univ = L from Set.ext fun x ↦ ⟨fun ⟨_, _, ht⟩ ↦ ht ▸ rfl,
      fun hx ↦ ⟨fun _ ↦ x 0, mem_univ _, by ext i; fin_cases i <;> [rfl; exact hx.symm]⟩⟩,
      semialgebraicDim_image_of_isEmbedding he_emb, semialgebraicDim_univ]
  have hint : _root_.interior L = ∅ := eq_empty_iff_forall_notMem.2 fun x hx ↦ by
    have : (1 : ℕ) = 2 := by
      exact_mod_cast hdim ▸ hL.semialgebraicDim_eq_natCast_iff_interior_nonempty.2 ⟨x, hx⟩
    omega
  have hfr : _root_.frontier L = L := by
    rw [frontier, (isClosed_eq (continuous_apply 1) continuous_const).closure_eq, hint, sdiff_empty]
  exact ⟨hL, hfr, hdim, congrArg semialgebraicDim hfr⟩

end BoundaryDimensionDrop

/-! ### Exact stratified fiber-dimension formula -/

section FiberDimensionFormula

variable {n m : ℕ}

private lemma eq_natCast_of_add_one_eq {x : WithBot ℕ∞} {e : ℕ}
    (h : x + 1 = (e : WithBot ℕ∞)) : ∃ d : ℕ, e = d + 1 ∧ x = d := by
  cases x using WithBot.recBotCoe with
  | bot => exact (WithBot.bot_ne_coe (h : (⊥ : WithBot ℕ∞) = (e : WithBot ℕ∞))).elim
  | coe a => cases a using ENat.recTopCoe with
    | top => exact (ENat.top_ne_natCast e (top_add (1 : ℕ∞) ▸ WithBot.coe_inj.1 h)).elim
    | coe d => exact ⟨d, (by exact_mod_cast h : d + 1 = e).symm, rfl⟩

/-- For `d > n`, `{y | semialgebraicDim (s ∩ f ⁻¹' {y}) = d}` is empty. -/
theorem setOf_semialgebraicDim_fiber_eq_empty_of_lt {β : Type*} (s : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → β) {d : ℕ} (hd : n < d) :
    {y : β | semialgebraicDim (s ∩ f ⁻¹' {y}) = d} = ∅ := by
  ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hy
  have hle : (d : WithBot ℕ∞) ≤ n := hy ▸ semialgebraicDim_le (s ∩ f ⁻¹' {y})
  have : d ≤ n := by exact_mod_cast hle
  omega

/-- Distinct fiber-dimension strata `{y | semialgebraicDim (s ∩ f ⁻¹' {y}) = d}` are disjoint. -/
theorem pairwiseDisjoint_setOf_semialgebraicDim_fiber_eq {β : Type*} (s : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → β) :
    (univ : Set ℕ).PairwiseDisjoint
      (fun d : ℕ ↦ {y : β | semialgebraicDim (s ∩ f ⁻¹' {y}) = d}) :=
  fun _ _ _ _ hne ↦ disjoint_left.2 fun _ hy₁ hy₂ ↦ hne (by exact_mod_cast hy₁.symm.trans hy₂)

/-- The image `f '' s` of `s ⊆ Fin n → ℝ` decomposes into fiber-dimension strata for `0 ≤ d ≤ n`. -/
theorem image_eq_biUnion_range_setOf_semialgebraicDim_fiber_eq {β : Type*} (s : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → β) :
    f '' s = ⋃ d ∈ Finset.range (n + 1), {y : β | semialgebraicDim (s ∩ f ⁻¹' {y}) = d} := by
  ext y; simp only [mem_image, mem_iUnion, Finset.mem_range, mem_ofPred_eq]
  refine ⟨fun ⟨x, hxs, hfx⟩ ↦ ?_, fun ⟨d, _, hd⟩ ↦ ?_⟩
  · subst hfx
    obtain ⟨d, hdn, hd⟩ := exists_natCast_eq_semialgebraicDim (s := s ∩ f ⁻¹' {f x}) ⟨x, hxs, rfl⟩
    exact ⟨d, Nat.lt_succ_of_le hdn, hd⟩
  · obtain ⟨x, hxs, hfx⟩ : (s ∩ f ⁻¹' {y}).Nonempty := ne_empty_iff_nonempty.1 fun h0 ↦
      WithBot.bot_ne_coe ((semialgebraicDim_empty (n := n)).symm.trans (h0 ▸ hd))
    exact ⟨x, hxs, hfx⟩

/-- The image `f '' s` of `s ⊆ Fin n → ℝ` equals the union of all natural-number fiber strata. -/
theorem image_eq_iUnion_setOf_semialgebraicDim_fiber_eq {β : Type*} (s : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → β) :
    f '' s = ⋃ d : ℕ, {y : β | semialgebraicDim (s ∩ f ⁻¹' {y}) = d} := by
  rw [image_eq_biUnion_range_setOf_semialgebraicDim_fiber_eq]
  ext y; simp only [mem_iUnion, Finset.mem_range]
  refine ⟨fun ⟨d, _, hy⟩ ↦ ⟨d, hy⟩, fun ⟨d, hy⟩ ↦ ⟨d, ?_, hy⟩⟩
  by_contra! hle
  rw [setOf_semialgebraicDim_fiber_eq_empty_of_lt s f (d := d) (by omega)] at hy; exact hy

private lemma iSup_fiber_eq_sup_range {s : Set (Fin n → ℝ)} (f : (Fin n → ℝ) → Fin m → ℝ) :
    (⨆ d : ℕ, (semialgebraicDim {y : Fin m → ℝ | semialgebraicDim (s ∩ f ⁻¹' {y}) = d} + d)) =
      (Finset.range (n + 1)).sup
        (fun d ↦ semialgebraicDim {y : Fin m → ℝ | semialgebraicDim (s ∩ f ⁻¹' {y}) = d} + d) := by
  let g (d : ℕ) := semialgebraicDim {y : Fin m → ℝ | semialgebraicDim (s ∩ f ⁻¹' {y}) = d} + d
  refine le_antisymm (iSup_le fun d ↦ ?_) (Finset.sup_le fun d _ ↦ le_iSup g d)
  by_cases hd : d < n + 1
  · exact Finset.le_sup (f := g) (Finset.mem_range.2 hd)
  · simp [setOf_semialgebraicDim_fiber_eq_empty_of_lt s f (show n < d by omega)]

private lemma isSemialgebraicOn_comp {σ τ : Type*} [Finite τ] (g : τ → σ) {s : Set (σ → ℝ)}
    (hs : IsSemialgebraic s) : IsSemialgebraicOn (fun x : σ → ℝ ↦ x ∘ g) s := by
  convert isSemialgebraicOn_eval (fun i : τ ↦ X (g i)) hs using 1; funext x i; simp

private lemma isSemialgebraic_singleton_fin {k : ℕ} (y : Fin k → ℝ) :
    IsSemialgebraic ({y} : Set (Fin k → ℝ)) := by
  convert IsSemialgebraic.iInter fun j : Fin k ↦ isSemialgebraic_eval_eq (X j) (C (y j)) using 1
  ext w; simp [funext_iff]

private lemma semialgebraicDim_eq_iSup_of_const_comp {k : ℕ} {U : Set (Fin k → ℝ)}
    (hU : IsSemialgebraic U) (κ : Fin m → Fin k)
    (hconst : ∀ {P : Set (Fin k → ℝ)}, IsSemialgebraic P → ∀ e : ℕ,
      (∀ y ∈ (fun u : Fin k → ℝ ↦ u ∘ κ) '' P,
        semialgebraicDim (P ∩ (fun u : Fin k → ℝ ↦ u ∘ κ) ⁻¹' {y}) = e) →
      semialgebraicDim P = semialgebraicDim ((fun u : Fin k → ℝ ↦ u ∘ κ) '' P) + e) :
    semialgebraicDim U = ⨆ e : ℕ,
      (semialgebraicDim {y : Fin m → ℝ |
        semialgebraicDim (U ∩ (fun u : Fin k → ℝ ↦ u ∘ κ) ⁻¹' {y}) = e} + e) := by
  classical
  let π : (Fin k → ℝ) → Fin m → ℝ := fun u ↦ u ∘ κ
  have hπ_on : IsSemialgebraicOn π U := isSemialgebraicOn_comp κ hU
  let B (e : ℕ) : Set (Fin m → ℝ) := {y | semialgebraicDim (U ∩ π ⁻¹' {y}) = e}
  let P (e : ℕ) : Set (Fin k → ℝ) := U ∩ π ⁻¹' B e
  have hP_semi (e : ℕ) : IsSemialgebraic (P e) :=
    hπ_on.isSemialgebraic_inter_preimage (hπ_on.setOf_semialgebraicDim_fiber_eq e)
  have hU_union : U = ⋃ e ∈ Finset.range (k + 1), P e := by
    ext z; simp only [P, mem_iUnion, Finset.mem_range, mem_inter_iff, mem_preimage]
    refine ⟨fun hz ↦ ?_, fun ⟨_, _, hz, _⟩ ↦ hz⟩
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.1
      ((image_eq_biUnion_range_setOf_semialgebraicDim_fiber_eq U π) ▸ mem_image_of_mem π hz)
    exact ⟨e, Finset.mem_range.1 he, hz, hze⟩
  have hP_img (e : ℕ) : π '' P e = B e := by
    ext y; simp only [P, mem_image, mem_inter_iff, mem_preimage]
    refine ⟨fun ⟨_, ⟨_, hy⟩, hzy⟩ ↦ hzy ▸ hy, fun hy ↦ ?_⟩
    obtain ⟨z, hz, hzy⟩ : y ∈ π '' U :=
      (image_eq_iUnion_setOf_semialgebraicDim_fiber_eq U π).symm ▸ mem_iUnion.2 ⟨e, hy⟩
    exact ⟨z, ⟨hz, hzy.symm ▸ hy⟩, hzy⟩
  have hsup_union (F : Finset ℕ) :
      semialgebraicDim (⋃ e ∈ F, P e) = F.sup fun e ↦ semialgebraicDim (P e) := by
    induction F using Finset.induction with
    | empty => simp
    | insert a F _ ih =>
      rw [Finset.set_biUnion_insert, Finset.sup_insert]
      exact ((hP_semi a).semialgebraicDim_union (⋃ b ∈ F, P b)).trans (congrArg _ ih)
  rw [iSup_fiber_eq_sup_range π]
  conv_lhs => rw [hU_union, hsup_union]
  refine Finset.sup_congr rfl fun e _ ↦ ?_
  rw [hconst (hP_semi e) e ?_, hP_img]
  rw [hP_img]; intro y hy
  have heq : P e ∩ π ⁻¹' {y} = U ∩ π ⁻¹' {y} := by
    ext z; simp only [P, mem_inter_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨⟨hz, _⟩, hzy⟩ ↦ ⟨hz, hzy⟩, fun ⟨hz, hzy⟩ ↦ ⟨⟨hz, hzy.symm ▸ hy⟩, hzy⟩⟩
  exact heq ▸ hy

private lemma semialgebraicDim_le_of_iSup_fiber_eq {k : ℕ} {U : Set (Fin k → ℝ)}
    {π : (Fin k → ℝ) → Fin m → ℝ} {Y : Set (Fin m → ℝ)} {c : ℕ}
    (hU : semialgebraicDim U =
      ⨆ e : ℕ, (semialgebraicDim {y : Fin m → ℝ | semialgebraicDim (U ∩ π ⁻¹' {y}) = e} + e))
    (hUY : π '' U ⊆ Y) (hbound : ∀ y ∈ π '' U, semialgebraicDim (U ∩ π ⁻¹' {y}) ≤ c) :
    semialgebraicDim U ≤ semialgebraicDim Y + c := by
  rw [hU]; refine iSup_le fun e ↦ ?_
  let Be := {y : Fin m → ℝ | semialgebraicDim (U ∩ π ⁻¹' {y}) = e}
  change semialgebraicDim Be + e ≤ semialgebraicDim Y + c
  rcases Be.eq_empty_or_nonempty with hemp | ⟨y₀, hy₀⟩
  · simp [hemp]
  · have hBeU : Be ⊆ π '' U := fun y hy ↦
      (image_eq_iUnion_setOf_semialgebraicDim_fiber_eq U π).symm ▸ mem_iUnion.2 ⟨e, hy⟩
    exact add_le_add (semialgebraicDim_mono (hBeU.trans hUY))
      ((hy₀ : semialgebraicDim (U ∩ π ⁻¹' {y₀}) = e) ▸ hbound y₀ (hBeU hy₀))

private lemma semialgebraicDim_eq_image_add_of_surjective {k : ℕ} {s : Set (Fin k → ℝ)}
    {ι : Fin m → Fin k} (hsurj : Surjective ι) {d : ℕ}
    (hfib : ∀ y ∈ (fun x : Fin k → ℝ ↦ x ∘ ι) '' s,
      semialgebraicDim (s ∩ (fun x : Fin k → ℝ ↦ x ∘ ι) ⁻¹' {y}) = d) :
    semialgebraicDim s = semialgebraicDim ((fun x : Fin k → ℝ ↦ x ∘ ι) '' s) + d := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩; · simp
  have hinter : s ∩ (fun x : Fin k → ℝ ↦ x ∘ ι) ⁻¹' {x₀ ∘ ι} = {x₀} := Set.ext fun z ↦
    ⟨fun ⟨_, hz⟩ ↦ mem_singleton_iff.2 ((hsurj.isEmbedding_comp ι).injective hz),
      fun hz ↦ (mem_singleton_iff.1 hz).symm ▸ ⟨hx₀, rfl⟩⟩
  obtain rfl : d = 0 := by
    have h0 : (0 : WithBot ℕ∞) = d := by simpa [hinter] using hfib _ (mem_image_of_mem _ hx₀)
    exact_mod_cast h0.symm
  simp [semialgebraicDim_image_comp_of_surjective hsurj]

private lemma semialgebraicDim_eq_image_add_comp :
    ∀ {n m : ℕ} {s : Set (Fin n → ℝ)}, IsSemialgebraic s → (ι : Fin m → Fin n) → (d : ℕ) →
      (∀ y ∈ (fun x : Fin n → ℝ ↦ x ∘ ι) '' s,
        semialgebraicDim (s ∩ (fun x : Fin n → ℝ ↦ x ∘ ι) ⁻¹' {y}) = d) →
      semialgebraicDim s = semialgebraicDim ((fun x : Fin n → ℝ ↦ x ∘ ι) '' s) + d
  | 0, _, _, _, _, _, hfib => semialgebraicDim_eq_image_add_of_surjective (·.elim0) hfib
  | k + 1, m, s, hs, ι, d, hfib => by
    by_cases hsurj : Surjective ι
    · exact semialgebraicDim_eq_image_add_of_surjective hsurj hfib
    obtain ⟨j₀, hj₀⟩ := not_forall.1 hsurj
    let σ := Equiv.swap (0 : Fin (k + 1)) j₀
    have hne (i : Fin m) : σ (ι i) ≠ 0 := fun h ↦
      hj₀ ⟨i, by simpa [σ, Equiv.swap_apply_eq_iff] using h⟩
    let ι' : Fin m → Fin k := fun i ↦ (σ (ι i)).pred (hne i)
    let S : Set (Fin (k + 1) → ℝ) := (fun x ↦ x ∘ σ) '' s
    have hS : IsSemialgebraic S := hs.image_comp σ
    let π₁ : (Fin (k + 1) → ℝ) → Fin m → ℝ := fun z ↦ Fin.tail z ∘ ι'
    let π₀ : (Fin k → ℝ) → Fin m → ℝ := fun u ↦ u ∘ ι'
    have hcomp (x : Fin (k + 1) → ℝ) : π₁ (x ∘ σ) = x ∘ ι := by funext i; simp [π₁, ι', Fin.tail, σ]
    have hY_eq : π₁ '' S = (fun x : Fin (k + 1) → ℝ ↦ x ∘ ι) '' s := Set.ext fun y ↦
      ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, (hcomp x).symm.trans hy⟩,
        fun ⟨x, hx, hy⟩ ↦ ⟨x ∘ σ, mem_image_of_mem _ hx, (hcomp x).trans hy⟩⟩
    have hS_fib : ∀ y ∈ π₁ '' S, semialgebraicDim (S ∩ π₁ ⁻¹' {y}) = d := fun y hy ↦ by
      have himg : (fun x : Fin (k + 1) → ℝ ↦ x ∘ σ) ''
          (s ∩ (fun x : Fin (k + 1) → ℝ ↦ x ∘ ι) ⁻¹' {y}) = S ∩ π₁ ⁻¹' {y} := by
        ext z; refine ⟨?_, ?_⟩
        · rintro ⟨x, ⟨hxs, hxy⟩, rfl⟩; exact ⟨mem_image_of_mem _ hxs, by rwa [mem_preimage, hcomp]⟩
        · rintro ⟨⟨x, hxs, rfl⟩, hzy⟩; exact ⟨x, ⟨hxs, by rwa [mem_preimage, ← hcomp]⟩, rfl⟩
      rw [← himg, semialgebraicDim_image_comp_of_surjective σ.surjective]
      exact hfib y (hY_eq ▸ hy)
    rw [← semialgebraicDim_image_comp_of_surjective σ.surjective s, ← hY_eq]
    change semialgebraicDim S = semialgebraicDim (π₁ '' S) + d
    let Y := π₁ '' S
    let S' : Set (Fin k → ℝ) := Fin.tail '' S
    have hS' : IsSemialgebraic S' := HasSemialgebraicProjections.isSemialgebraic_image_tail hS
    let I : Set (Fin k → ℝ) := {u : Fin k → ℝ | {t : ℝ | Fin.cons t u ∈ S}.Infinite}
    have hI : IsSemialgebraic I := by
      obtain ⟨𝒞, h𝒞, hadapt⟩ := hS.exists_isCAD_subset_or_disjoint
      dsimp only [I]; rw [h𝒞.setOf_infinite_setOf_cons_mem_eq_biUnion_image_tail hadapt]
      exact IsSemialgebraic.biUnion
        (h𝒞.finite.subset fun E (hE : E ∈ {E ∈ {E ∈ 𝒞 | E ⊆ S} | _}) ↦ hE.1.1) fun E hE ↦
        h𝒞.image_tail.isSemialgebraic (mem_image_of_mem _ hE.1.1)
    have hIS' : I ⊆ S' := fun u hu ↦
      let ⟨t, ht⟩ := hu.nonempty; ⟨Fin.cons t u, ht, Fin.tail_cons (α := fun _ ↦ ℝ) t u⟩
    have hY_S' : π₀ '' S' = Y := (image_comp π₀ Fin.tail S).symm
    have hπ₁_on : IsSemialgebraicOn π₁ S := isSemialgebraicOn_comp (Fin.succ ∘ ι') hS
    have hfib_max : ∀ y ∈ Y, (d : WithBot ℕ∞) =
        max (semialgebraicDim (S' ∩ π₀ ⁻¹' {y})) (semialgebraicDim (I ∩ π₀ ⁻¹' {y}) + 1) := by
      intro y hy
      have hy_semi := hπ₁_on.isSemialgebraic_inter_preimage (isSemialgebraic_singleton_fin y)
      have htail_fib : Fin.tail '' (S ∩ π₁ ⁻¹' {y}) = S' ∩ π₀ ⁻¹' {y} :=
        image_inter_preimage Fin.tail S (π₀ ⁻¹' {y})
      rw [← hS_fib y hy, hy_semi.semialgebraicDim_eq_max_image_tail_infinite_setOf_cons_mem,
        htail_fib]
      refine congrArg (fun Z ↦ max (semialgebraicDim (S' ∩ π₀ ⁻¹' {y})) (semialgebraicDim Z + 1)) ?_
      ext u; by_cases hu : π₀ u = y <;> simp [I, π₁, π₀, hu]
    have ihS' := semialgebraicDim_eq_iSup_of_const_comp hS' ι' fun hP e hPe ↦
      semialgebraicDim_eq_image_add_comp hP ι' e hPe
    have ihI := semialgebraicDim_eq_iSup_of_const_comp hI ι' fun hP e hPe ↦
      semialgebraicDim_eq_image_add_comp hP ι' e hPe
    rw [hS.semialgebraicDim_eq_max_image_tail_infinite_setOf_cons_mem]
    change max (semialgebraicDim S') (semialgebraicDim I + 1) = semialgebraicDim Y + d
    refine le_antisymm (max_le ?_ ?_) ?_
    · exact semialgebraicDim_le_of_iSup_fiber_eq ihS' hY_S'.le fun y hy ↦
        hfib_max y (hY_S' ▸ hy) ▸ le_max_left _ _
    · rcases d with _ | d'
      · have hempI : I = ∅ := eq_empty_iff_forall_notMem.2 fun u hu ↦ by
          have hle := hfib_max (π₀ u) (hY_S' ▸ mem_image_of_mem π₀ (hIS' hu)) ▸
            le_max_right (semialgebraicDim (S' ∩ π₀ ⁻¹' {π₀ u}))
              (semialgebraicDim (I ∩ π₀ ⁻¹' {π₀ u}) + 1)
          obtain ⟨c, _, hc⟩ :=
            exists_natCast_eq_semialgebraicDim (s := I ∩ π₀ ⁻¹' {π₀ u}) ⟨u, hu, rfl⟩
          rw [hc] at hle; have : c + 1 ≤ 0 := by exact_mod_cast hle
          omega
        simp [hempI]
      · rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
        refine add_le_add (semialgebraicDim_le_of_iSup_fiber_eq ihI
          ((image_mono hIS').trans hY_S'.le) fun y hy ↦ ?_) le_rfl
        have hle := hfib_max y (hY_S' ▸ image_mono hIS' hy) ▸
          le_max_right (semialgebraicDim (S' ∩ π₀ ⁻¹' {y})) (semialgebraicDim (I ∩ π₀ ⁻¹' {y}) + 1)
        obtain ⟨u, huI, rfl⟩ := hy
        obtain ⟨c, _, hc⟩ :=
          exists_natCast_eq_semialgebraicDim (s := I ∩ π₀ ⁻¹' {π₀ u}) ⟨u, huI, rfl⟩
        rw [hc] at hle ⊢; have : c + 1 ≤ d' + 1 := by exact_mod_cast hle
        exact_mod_cast Nat.le_of_succ_le_succ this
    · rcases d with _ | d'
      · have hYsub : Y ⊆ {y | semialgebraicDim (S' ∩ π₀ ⁻¹' {y}) = (0 : ℕ)} := fun y hy ↦
          (max_choice (semialgebraicDim (S' ∩ π₀ ⁻¹' {y}))
            (semialgebraicDim (I ∩ π₀ ⁻¹' {y}) + 1)).elim
            (fun h1 ↦ h1.symm.trans (hfib_max y hy).symm) fun h2 ↦
              let ⟨_, hd, _⟩ := eq_natCast_of_add_one_eq (h2.symm.trans (hfib_max y hy).symm)
              by omega
        exact (add_le_add (semialgebraicDim_mono hYsub) le_rfl).trans <|
          (ihS'.symm ▸ le_iSup (fun e : ℕ ↦
            semialgebraicDim {y | semialgebraicDim (S' ∩ π₀ ⁻¹' {y}) = e} + e) 0).trans
            (le_max_left _ _)
      · let BS' := {y : Fin m → ℝ | semialgebraicDim (S' ∩ π₀ ⁻¹' {y}) = (d' + 1 : ℕ)}
        let BI := {y : Fin m → ℝ | semialgebraicDim (I ∩ π₀ ⁻¹' {y}) = d'}
        have hBS' := (isSemialgebraicOn_comp ι' hS').setOf_semialgebraicDim_fiber_eq (d' + 1)
        have hYle : semialgebraicDim Y ≤ max (semialgebraicDim BS') (semialgebraicDim BI) :=
          (semialgebraicDim_mono fun y hy ↦
            (max_choice (semialgebraicDim (S' ∩ π₀ ⁻¹' {y}))
              (semialgebraicDim (I ∩ π₀ ⁻¹' {y}) + 1)).elim
              (fun h1 ↦ Or.inl (h1.symm.trans (hfib_max y hy).symm)) fun h2 ↦ by
                obtain ⟨c, hd, hc⟩ := eq_natCast_of_add_one_eq (h2.symm.trans (hfib_max y hy).symm)
                obtain rfl : c = d' := (Nat.succ.inj hd).symm
                exact Or.inr hc)
            |>.trans_eq (hBS'.semialgebraicDim_union BI)
        have h1 : semialgebraicDim BS' + ((d' + 1 : ℕ) : WithBot ℕ∞) ≤ semialgebraicDim S' :=
          ihS'.symm ▸ le_iSup (fun e : ℕ ↦
            semialgebraicDim {y | semialgebraicDim (S' ∩ π₀ ⁻¹' {y}) = e} + e) (d' + 1)
        have h2 : semialgebraicDim BI + ((d' + 1 : ℕ) : WithBot ℕ∞) ≤ semialgebraicDim I + 1 := by
          rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ihI]
          exact add_le_add (le_iSup (fun e : ℕ ↦
            semialgebraicDim {y | semialgebraicDim (I ∩ π₀ ⁻¹' {y}) = e} + e) d') le_rfl
        refine (add_le_add hYle le_rfl).trans ?_
        rcases le_total (semialgebraicDim BS') (semialgebraicDim BI) with h | h
        · rw [max_eq_right h]; exact h2.trans (le_max_right _ _)
        · rw [max_eq_left h]; exact h1.trans (le_max_left _ _)

/-- **Stratified fiber-dimension formula for coordinate projections (`iSup` form).** -/
theorem IsSemialgebraic.semialgebraicDim_eq_iSup_fiber_comp {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic s) (ι : Fin m → Fin n) :
    semialgebraicDim s = ⨆ d : ℕ,
      (semialgebraicDim {y : Fin m → ℝ |
        semialgebraicDim (s ∩ (fun x : Fin n → ℝ ↦ x ∘ ι) ⁻¹' {y}) = d} + d) :=
  semialgebraicDim_eq_iSup_of_const_comp hs ι fun hP e hPe ↦
    semialgebraicDim_eq_image_add_comp hP ι e hPe

/-- **Stratified fiber-dimension formula for coordinate projections (`Finset.sup` form).** -/
theorem IsSemialgebraic.semialgebraicDim_eq_sup_range_fiber_comp {s : Set (Fin n → ℝ)}
    (hs : IsSemialgebraic s) (ι : Fin m → Fin n) :
    semialgebraicDim s = (Finset.range (n + 1)).sup
      (fun d ↦ semialgebraicDim {y : Fin m → ℝ |
        semialgebraicDim (s ∩ (fun x : Fin n → ℝ ↦ x ∘ ι) ⁻¹' {y}) = d} + d) :=
  (hs.semialgebraicDim_eq_iSup_fiber_comp ι).trans (iSup_fiber_eq_sup_range _)

/-- **Stratified fiber-dimension formula (`iSup` form).** For `f : (Fin n → ℝ) → Fin m → ℝ`
semialgebraic on `s`, `dim s = ⨆ d : ℕ, (dim {y | dim (s ∩ f ⁻¹' {y}) = d} + d)`. -/
theorem IsSemialgebraicOn.semialgebraicDim_eq_iSup_fiber {s : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin m → ℝ} (hf : IsSemialgebraicOn f s) :
    semialgebraicDim s = ⨆ d : ℕ,
      (semialgebraicDim {y : Fin m → ℝ | semialgebraicDim (s ∩ f ⁻¹' {y}) = d} + d) := by
  let G : Set (Fin (n + m) → ℝ) := Fin.appendEquiv n m '' s.graphOn f
  have hmem (z : Fin (n + m) → ℝ) : z ∈ G ↔
      (z ∘ Fin.castAdd m) ∈ s ∧ f (z ∘ Fin.castAdd m) = z ∘ Fin.natAdd n := by
    simp [G, Equiv.image_eq_preimage_symm, mem_graphOn, comp_def]
  have hG : IsSemialgebraic G := by
    convert hf.graph.preimage_comp (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)) using 1
    ext z; rw [hmem, mem_preimage, mem_preimage_sumArrowEquivProdArrow_graphOn]; rfl
  have hsingle (x : Fin n → ℝ) : {z ∈ G | z ∘ Fin.castAdd m = x}.Finite :=
    (finite_singleton (Fin.append x (f x))).subset fun z ⟨hz, hzx⟩ ↦
      (Fin.append_castAdd_natAdd (f := z)).symm.trans
        (congrArg₂ Fin.append hzx (((hmem z).1 hz).2.symm.trans (congrArg f hzx)))
  have hfib_dim (y : Fin m → ℝ) :
      semialgebraicDim (G ∩ (fun z : Fin (n + m) → ℝ ↦ z ∘ Fin.natAdd n) ⁻¹' {y}) =
        semialgebraicDim (s ∩ f ⁻¹' {y}) := by
    have hGF := (isSemialgebraicOn_comp (Fin.natAdd n) hG).isSemialgebraic_inter_preimage
      (isSemialgebraic_singleton_fin y)
    have himg : (fun z : Fin (n + m) → ℝ ↦ z ∘ Fin.castAdd m) ''
        (G ∩ (fun z : Fin (n + m) → ℝ ↦ z ∘ Fin.natAdd n) ⁻¹' {y}) = s ∩ f ⁻¹' {y} := by
      ext x; refine ⟨fun ⟨z, ⟨hzG, hzy⟩, hzx⟩ ↦
          hzx ▸ ⟨((hmem z).1 hzG).1, ((hmem z).1 hzG).2.trans hzy⟩,
        fun ⟨hxs, hfxy⟩ ↦ ⟨Fin.append x y, ⟨?_, by simp [comp_def]⟩, by simp [comp_def]⟩⟩
      rw [hmem]; simp [comp_def, hxs, mem_singleton_iff.1 hfxy]
    rw [← himg]
    exact (hGF.semialgebraicDim_image_comp_of_finite (Fin.castAdd m) fun x ↦
      (hsingle x).subset fun z hz ↦ ⟨hz.1.1, hz.2⟩).symm
  rw [show semialgebraicDim s = semialgebraicDim G by
      rw [← show (fun z : Fin (n + m) → ℝ ↦ z ∘ Fin.castAdd m) '' G = s by
        simp [G, image_image, comp_def]]
      exact hG.semialgebraicDim_image_comp_of_finite (Fin.castAdd m) hsingle,
    hG.semialgebraicDim_eq_iSup_fiber_comp (Fin.natAdd n)]
  exact iSup_congr fun d ↦ congrArg (fun u ↦ semialgebraicDim u + d)
    (Set.ext fun y ↦ by rw [mem_ofPred_eq, mem_ofPred_eq, hfib_dim y])

/-- **Stratified fiber-dimension formula (`Finset.sup` form).** For `f : (Fin n → ℝ) → Fin m → ℝ`
semialgebraic on `s`, `dim s = max_{0 ≤ d ≤ n} (dim {y | dim (s ∩ f ⁻¹' {y}) = d} + d)`. -/
theorem IsSemialgebraicOn.semialgebraicDim_eq_sup_range_fiber {s : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin m → ℝ} (hf : IsSemialgebraicOn f s) :
    semialgebraicDim s = (Finset.range (n + 1)).sup
      (fun d ↦ semialgebraicDim {y : Fin m → ℝ | semialgebraicDim (s ∩ f ⁻¹' {y}) = d} + d) :=
  hf.semialgebraicDim_eq_iSup_fiber.trans (iSup_fiber_eq_sup_range f)

/-- **Fiber-dimension upper bound.** If all fibers of `f` over `f '' s` have dimension `≤ k`, then
`semialgebraicDim s ≤ semialgebraicDim (f '' s) + k`. -/
theorem IsSemialgebraicOn.semialgebraicDim_le_image_add {s : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin m → ℝ} (hf : IsSemialgebraicOn f s) {k : ℕ}
    (hfib : ∀ y ∈ f '' s, semialgebraicDim (s ∩ f ⁻¹' {y}) ≤ k) :
    semialgebraicDim s ≤ semialgebraicDim (f '' s) + k :=
  semialgebraicDim_le_of_iSup_fiber_eq hf.semialgebraicDim_eq_iSup_fiber subset_rfl hfib

/-- **Constant-fiber-dimension equality.** If all fibers of `f` over `f '' s` have dimension `k`,
then `semialgebraicDim s = semialgebraicDim (f '' s) + k` (including `s = ∅`). -/
theorem IsSemialgebraicOn.semialgebraicDim_eq_image_add {s : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin m → ℝ} (hf : IsSemialgebraicOn f s) {k : ℕ}
    (hfib : ∀ y ∈ f '' s, semialgebraicDim (s ∩ f ⁻¹' {y}) = k) :
    semialgebraicDim s = semialgebraicDim (f '' s) + k := by
  refine le_antisymm (hf.semialgebraicDim_le_image_add fun y hy ↦ (hfib y hy).le) ?_
  rw [hf.semialgebraicDim_eq_iSup_fiber]
  exact (add_le_add (semialgebraicDim_mono (fun y hy ↦ hfib y hy)) le_rfl).trans
    (le_iSup (fun d : ℕ ↦
      semialgebraicDim {y : Fin m → ℝ | semialgebraicDim (s ∩ f ⁻¹' {y}) = d} + d) k)

end FiberDimensionFormula

/-! ### Semialgebraic distance functions and one-dimensional curve selection -/

section DistanceAndCurveSelection

variable {σ : Type*}

/-- The point-to-set Euclidean $L^2$ distance from `x : σ → ℝ` to `s ⊆ σ → ℝ` via
`EuclideanSpace ℝ σ` (`WithLp.toLp 2 '' s`), with `euclidInfDist ∅ x = 0`. -/
noncomputable def euclidInfDist [Fintype σ] (s : Set (σ → ℝ)) (x : σ → ℝ) : ℝ :=
  Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' s)

/-- Definitional expansion of `TauCeti.euclidInfDist`. -/
theorem euclidInfDist_def [Fintype σ] (s : Set (σ → ℝ)) (x : σ → ℝ) :
    euclidInfDist s x = Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' s) := by rfl

/-- The Euclidean point-to-set distance to `∅` is totalized to `0`. -/
@[simp, grind =] theorem euclidInfDist_empty [Fintype σ] (x : σ → ℝ) :
    euclidInfDist (∅ : Set (σ → ℝ)) x = 0 := by simp [euclidInfDist]

/-- The Euclidean distance to a singleton `{y}` equals the Euclidean distance to `y`. -/
@[simp, grind =] theorem euclidInfDist_singleton [Fintype σ] (y x : σ → ℝ) :
    euclidInfDist ({y} : Set (σ → ℝ)) x = dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  simp [euclidInfDist]

/-- The Euclidean point-to-set distance is everywhere nonnegative. -/
theorem euclidInfDist_nonneg [Fintype σ] (s : Set (σ → ℝ)) (x : σ → ℝ) :
    0 ≤ euclidInfDist s x := Metric.infDist_nonneg

/-- At any point `x ∈ s`, the Euclidean point-to-set distance to `s` vanishes. -/
theorem euclidInfDist_eq_zero_of_mem [Fintype σ] {s : Set (σ → ℝ)} {x : σ → ℝ} (hx : x ∈ s) :
    euclidInfDist s x = 0 := Metric.infDist_zero_of_mem (mem_image_of_mem (WithLp.toLp 2) hx)

private lemma image_toLp_closure (s : Set (σ → ℝ)) :
    (WithLp.toLp 2 : (σ → ℝ) → EuclideanSpace ℝ σ) '' _root_.closure s =
      _root_.closure (WithLp.toLp 2 '' s) :=
  (PiLp.homeomorph 2 (fun _ : σ ↦ ℝ)).symm.image_closure s

/-- Taking topological closure in `σ → ℝ` preserves `TauCeti.euclidInfDist`. -/
@[simp, grind =] theorem euclidInfDist_closure [Fintype σ] (s : Set (σ → ℝ)) (x : σ → ℝ) :
    euclidInfDist (_root_.closure s) x = euclidInfDist s x := by
  rw [euclidInfDist_def, image_toLp_closure s, Metric.infDist_closure, ← euclidInfDist_def]

/-- For every subset `s ⊆ σ → ℝ` on `[Fintype σ]`, `x ↦ Metric.infDist x s` is continuous. -/
theorem continuous_infDist [Fintype σ] (s : Set (σ → ℝ)) :
    Continuous fun x : σ → ℝ ↦ Metric.infDist x s := Metric.continuous_infDist_pt s

/-- For every subset `s ⊆ σ → ℝ` on `[Fintype σ]`, `euclidInfDist s` is continuous. -/
theorem continuous_euclidInfDist [Fintype σ] (s : Set (σ → ℝ)) : Continuous (euclidInfDist s) :=
  (Metric.continuous_infDist_pt _).comp (PiLp.continuous_toLp 2 fun _ : σ ↦ ℝ)

private lemma isSemialgebraicMap_of_inf_spec [Finite σ] {s : Set (σ → ℝ)}
    (hs : IsSemialgebraic s) {f : (σ → ℝ) → ℝ} (hemp : s = ∅ → f = 0)
    (R : (σ → ℝ) → (σ → ℝ) → ℝ → Prop)
    (hR₁ : IsSemialgebraic {w : (σ ⊕ Unit) ⊕ σ → ℝ |
      R (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr) (w (Sum.inl (Sum.inr ())))})
    (hR₂ : IsSemialgebraic {w : ((σ ⊕ Unit) ⊕ Unit) ⊕ σ → ℝ |
      R (w ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr)
        (w (Sum.inl (Sum.inl (Sum.inr ()))) + w (Sum.inl (Sum.inr ())))})
    (hspec : s.Nonempty → ∀ x r, f x = r ↔
      0 ≤ r ∧ (∀ y ∈ s, ¬ R x y r) ∧ ∀ ε : ℝ, 0 < ε → ∃ y ∈ s, R x y (r + ε)) :
    IsSemialgebraicMap fun (x : σ → ℝ) (_ : Unit) ↦ f x := by
  have := Fintype.ofFinite σ
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [hemp rfl]; simp
  · rw [isSemialgebraicMap_def]
    let hC₁ := isSemialgebraic_eval_nonneg (X (Sum.inr ()) : MvPolynomial (σ ⊕ Unit) ℝ)
    let hD₂ := ((hs.preimage_comp Sum.inr).inter hR₁).compl
    let hD₃ := (isSemialgebraic_eval_nonpos (X (Sum.inr ()) : MvPolynomial ((σ ⊕ Unit) ⊕ Unit) ℝ))
      |>.union ((hs.preimage_comp Sum.inr).inter hR₂).setOf_exists_sumElim
    convert (hC₁.inter hD₂.setOf_forall_sumElim).inter hD₃.setOf_forall_sumElim using 1
    ext z; rw [mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
    simp only [mem_univ, true_and, hspec hne, mem_inter_iff, mem_ofPred_eq, mem_compl_iff,
      mem_preimage, mem_union, eval_X, Sum.elim_comp_inr]
    refine ⟨fun ⟨hr, hle, hlt⟩ ↦ ⟨⟨hr, fun y ⟨hys, hd⟩ ↦ hle y hys hd⟩, fun e ↦ ?_⟩,
      fun ⟨⟨hr, hle⟩, hlt⟩ ↦ ⟨hr, fun y hys hd ↦ hle y ⟨hys, hd⟩, fun ε hε ↦ ?_⟩⟩
    · exact if he : 0 < e () then let ⟨y, hys, hy⟩ := hlt (e ()) he; Or.inr ⟨y, hys, hy⟩
        else Or.inl (not_lt.1 he)
    · exact (hlt (fun _ ↦ ε)).resolve_left (by simp [hε.not_ge])

/-- **Semialgebraicity of the supremum-norm distance function.** For any semialgebraic subset
`s ⊆ σ → ℝ` on `[Fintype σ]`, `x ↦ Metric.infDist x s` defines a global semialgebraic map. -/
theorem IsSemialgebraic.isSemialgebraicMap_infDist [Fintype σ] {s : Set (σ → ℝ)}
    (hs : IsSemialgebraic s) :
    IsSemialgebraicMap fun (x : σ → ℝ) (_ : Unit) ↦ Metric.infDist x s := by
  refine isSemialgebraicMap_of_inf_spec hs (fun h ↦ by subst h; ext; simp)
    (fun x y r ↦ dist x y < r) ?_ ?_ fun hne x r ↦ ?_
  · convert isSemialgebraic_setOf_dist_eval_lt (fun i : σ ↦ X (Sum.inl (Sum.inl i)))
      (fun i : σ ↦ X (Sum.inr i)) (X (Sum.inl (Sum.inr ()))) using 1
    ext w; simp [comp_def]
  · convert isSemialgebraic_setOf_dist_eval_lt (fun i : σ ↦ X (Sum.inl (Sum.inl (Sum.inl i))))
      (fun i : σ ↦ X (Sum.inr i))
      (X (Sum.inl (Sum.inl (Sum.inr ()))) + X (Sum.inl (Sum.inr ()))) using 1
    ext w; simp [comp_def]
  · simp only [not_lt]
    exact ⟨fun h ↦ h ▸ ⟨Metric.infDist_nonneg, fun _ hy ↦ Metric.infDist_le_dist_of_mem hy,
      fun _ hε ↦ (Metric.infDist_lt_iff hne).1 (lt_add_of_pos_right _ hε)⟩,
     fun ⟨_, hle, hlt⟩ ↦ le_antisymm
      (le_of_forall_pos_lt_add fun ε hε ↦ let ⟨_, hys, hy⟩ := hlt ε hε
        (Metric.infDist_le_dist_of_mem hys).trans_lt hy)
      ((Metric.le_infDist hne).2 fun y hy ↦ hle y hy)⟩

/-- **Semialgebraicity of the Euclidean $L^2$ distance function.** For any semialgebraic subset
`s ⊆ σ → ℝ` on `[Fintype σ]`, `euclidInfDist s` defines a global semialgebraic map. -/
theorem IsSemialgebraic.isSemialgebraicMap_euclidInfDist [Fintype σ] {s : Set (σ → ℝ)}
    (hs : IsSemialgebraic s) :
    IsSemialgebraicMap fun (x : σ → ℝ) (_ : Unit) ↦ euclidInfDist s x := by
  refine isSemialgebraicMap_of_inf_spec hs (fun h ↦ by subst h; ext; simp)
    (fun x y r ↦ 0 < r ∧ ∑ i : σ, (x i - y i) ^ 2 < r ^ 2) ?_ ?_ fun hne x r ↦ ?_
  · convert (isSemialgebraic_eval_pos (X (Sum.inl (Sum.inr ())) : MvPolynomial ((σ ⊕ Unit) ⊕ σ) ℝ))
      |>.inter (isSemialgebraic_eval_lt
        (∑ i : σ, (X (Sum.inl (Sum.inl i)) - X (Sum.inr i)) ^ 2 : MvPolynomial ((σ ⊕ Unit) ⊕ σ) ℝ)
        (X (Sum.inl (Sum.inr ())) ^ 2)) using 1
    ext w; simp [comp_def]
  · let rP : MvPolynomial (((σ ⊕ Unit) ⊕ Unit) ⊕ σ) ℝ :=
      X (Sum.inl (Sum.inl (Sum.inr ()))) + X (Sum.inl (Sum.inr ()))
    convert (isSemialgebraic_eval_pos rP).inter
      (isSemialgebraic_eval_lt
        (∑ i : σ, (X (Sum.inl (Sum.inl (Sum.inl i))) - X (Sum.inr i)) ^ 2) (rP ^ 2)) using 1
    ext w; simp [rP, comp_def]
  · have hlt_iff {y : σ → ℝ} {t : ℝ} :
        dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) < t ↔
          0 < t ∧ ∑ i : σ, (x i - y i) ^ 2 < t ^ 2 := by
      rw [EuclideanSpace.dist_eq]; simp only [Real.dist_eq, sq_abs]
      exact ⟨fun h ↦ let ht := (Real.sqrt_nonneg _).trans_lt h; ⟨ht, (Real.sqrt_lt' ht).1 h⟩,
        fun ⟨ht, h⟩ ↦ (Real.sqrt_lt' ht).2 h⟩
    have hne' := hne.image (WithLp.toLp 2)
    rw [euclidInfDist_def]
    refine ⟨fun h ↦ h ▸ ⟨Metric.infDist_nonneg, fun y hy ↦ mt hlt_iff.2 (not_lt.2
        (Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hy))), fun ε hε ↦ ?_⟩, ?_⟩
    · obtain ⟨_, ⟨y, hy, rfl⟩, hd⟩ := (Metric.infDist_lt_iff hne').1 (lt_add_of_pos_right _ hε)
      exact ⟨y, hy, hlt_iff.1 hd⟩
    · rintro ⟨_, hle, hlt⟩
      refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) ((Metric.le_infDist hne').2 ?_)
      · obtain ⟨y, hys, hy⟩ := hlt ε hε
        exact (Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hys)).trans_lt (hlt_iff.2 hy)
      · rintro _ ⟨y, hy, rfl⟩; exact not_lt.1 (mt hlt_iff.1 (hle y hy))

/-- For nonempty `s ⊆ σ → ℝ` on `[Fintype σ]`, `Metric.infDist x s` is attained on `closure s`. -/
theorem exists_mem_closure_infDist_eq_dist [Fintype σ] {s : Set (σ → ℝ)} (hs : s.Nonempty)
    (x : σ → ℝ) : ∃ y ∈ _root_.closure s, Metric.infDist x s = dist x y :=
  let ⟨y, hy, hdist⟩ := isClosed_closure.exists_infDist_eq_dist hs.closure x
  ⟨y, hy, Metric.infDist_closure.symm.trans hdist⟩

/-- For nonempty closed `s ⊆ σ → ℝ` on `[Fintype σ]`, `Metric.infDist x s` is attained on `s`. -/
theorem exists_mem_infDist_eq_dist_of_isClosed [Fintype σ] {s : Set (σ → ℝ)} (hs : s.Nonempty)
    (hcl : IsClosed s) (x : σ → ℝ) : ∃ y ∈ s, Metric.infDist x s = dist x y :=
  hcl.exists_infDist_eq_dist hs x

/-- For nonempty `s ⊆ σ → ℝ` on `[Fintype σ]`, `euclidInfDist s x` is attained on `closure s`. -/
theorem exists_mem_closure_euclidInfDist_eq_dist [Fintype σ] {s : Set (σ → ℝ)} (hs : s.Nonempty)
    (x : σ → ℝ) :
    ∃ y ∈ _root_.closure s, euclidInfDist s x = dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  obtain ⟨z, hz, hdist⟩ :=
    isClosed_closure.exists_infDist_eq_dist (hs.image (WithLp.toLp 2)).closure (WithLp.toLp 2 x)
  obtain ⟨y, hy, rfl⟩ := image_toLp_closure s ▸ hz
  exact ⟨y, hy, Metric.infDist_closure.symm.trans hdist⟩

/-- For nonempty closed `s ⊆ σ → ℝ` on `[Fintype σ]`, `euclidInfDist s x` is attained on `s`. -/
theorem exists_mem_euclidInfDist_eq_dist_of_isClosed [Fintype σ] {s : Set (σ → ℝ)}
    (hs : s.Nonempty) (hcl : IsClosed s) (x : σ → ℝ) :
    ∃ y ∈ s, euclidInfDist s x = dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) :=
  let ⟨y, hy, hdist⟩ := exists_mem_closure_euclidInfDist_eq_dist hs x
  ⟨y, hcl.closure_eq ▸ hy, hdist⟩

/-- **One-dimensional semialgebraic boundary interval selection.** If `s ⊆ Fin 1 → ℝ` is
semialgebraic and `a ∈ closure s \ s`, there exists `ε > 0` such that either
`{x | a 0 < x 0 ∧ x 0 < a 0 + ε} ⊆ s` or `{x | a 0 - ε < x 0 ∧ x 0 < a 0} ⊆ s`. -/
theorem IsSemialgebraic.exists_open_interval_subset_of_mem_closure_sdiff
    {s : Set (Fin 1 → ℝ)} (hs : IsSemialgebraic s) {a : Fin 1 → ℝ}
    (ha : a ∈ _root_.closure s \ s) :
    ∃ ε > 0, ({x : Fin 1 → ℝ | a 0 < x 0 ∧ x 0 < a 0 + ε} ⊆ s) ∨
      ({x : Fin 1 → ℝ | a 0 - ε < x 0 ∧ x 0 < a 0} ⊆ s) := by
  obtain ⟨𝒞, h𝒞, hsub⟩ := hs.exists_isCAD_subset_or_disjoint
  have hacl : a ∈ ⋃ E ∈ {E ∈ 𝒞 | E ⊆ s}, _root_.closure E := by
    rw [← (h𝒞.finite.subset (sep_subset _ _)).closure_biUnion, ← sUnion_eq_biUnion,
      h𝒞.sUnion_sep_subset hsub]
    exact ha.1
  obtain ⟨E, ⟨hE𝒞, hEs⟩, haE⟩ := mem_iUnion₂.1 hacl
  obtain ⟨y, hyE⟩ := (h𝒞.isConnected hE𝒞).nonempty
  have heq (w : Fin 1 → ℝ) : (fun _ : Fin 1 ↦ w 0) = w := by ext i; fin_cases i; rfl
  have hconn : {t : ℝ | (fun _ : Fin 1 ↦ t) ∈ E}.OrdConnected := by
    convert ((h𝒞.isConnected hE𝒞).isPreconnected.image _
      (continuous_apply 0).continuousOn).ordConnected using 1
    ext t; exact ⟨fun ht ↦ ⟨fun _ ↦ t, ht, rfl⟩, fun ⟨x, hx, hxt⟩ ↦ hxt ▸ (heq x).symm ▸ hx⟩
  rcases lt_or_gt_of_ne (fun h0 : y 0 = a 0 ↦ ha.2 (hEs
      ((heq y).symm.trans ((congrArg (fun t _ ↦ t) h0).trans (heq a)) ▸ hyE))) with hlt | hgt
  · refine ⟨a 0 - y 0, sub_pos.2 hlt, Or.inr fun x ⟨hx1, hx2⟩ ↦ hEs ?_⟩
    obtain ⟨z, hzU, hzE⟩ :=
      mem_closure_iff.1 haE {z | x 0 < z 0} (isOpen_lt continuous_const (continuous_apply 0)) hx2
    have hx_mem := hconn.out (by rw [mem_ofPred_eq, heq y]; exact hyE)
      (by rw [mem_ofPred_eq, heq z]; exact hzE) ⟨by linarith, le_of_lt hzU⟩
    rwa [mem_ofPred_eq, heq x] at hx_mem
  · refine ⟨y 0 - a 0, sub_pos.2 hgt, Or.inl fun x ⟨hx1, hx2⟩ ↦ hEs ?_⟩
    obtain ⟨z, hzU, hzE⟩ :=
      mem_closure_iff.1 haE {z | z 0 < x 0} (isOpen_lt (continuous_apply 0) continuous_const) hx1
    have hx_mem := hconn.out (by rw [mem_ofPred_eq, heq z]; exact hzE)
      (by rw [mem_ofPred_eq, heq y]; exact hyE) ⟨le_of_lt hzU, by linarith⟩
    rwa [mem_ofPred_eq, heq x] at hx_mem

/-- **One-dimensional semialgebraic curve selection.** For any semialgebraic subset `s ⊆ Fin 1 → ℝ`
and boundary point `a ∈ closure s \ s`, there exists a continuous global semialgebraic map
`γ : (Fin 1 → ℝ) → (Fin 1 → ℝ)` with `γ 0 = a` and `γ t ∈ s` for all `t` with `0 < t 0 ≤ 1`. -/
theorem IsSemialgebraic.exists_curve_selection_fin_one
    {s : Set (Fin 1 → ℝ)} (hs : IsSemialgebraic s) {a : Fin 1 → ℝ}
    (ha : a ∈ _root_.closure s \ s) :
    ∃ γ : (Fin 1 → ℝ) → (Fin 1 → ℝ), IsSemialgebraicMap γ ∧ Continuous γ ∧ γ 0 = a ∧
      ∀ t : Fin 1 → ℝ, 0 < t 0 → t 0 ≤ 1 → γ t ∈ s := by
  obtain ⟨ε, hε, hdir⟩ := hs.exists_open_interval_subset_of_mem_closure_sdiff ha
  have hex (c : ℝ)
      (hsub : ∀ t : Fin 1 → ℝ, 0 < t 0 → t 0 ≤ 1 → (fun _ : Fin 1 ↦ a 0 + c * t 0) ∈ s) :
      ∃ γ : (Fin 1 → ℝ) → (Fin 1 → ℝ), IsSemialgebraicMap γ ∧ Continuous γ ∧ γ 0 = a ∧
        ∀ t : Fin 1 → ℝ, 0 < t 0 → t 0 ≤ 1 → γ t ∈ s := by
    let p : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ C (a 0) + C c * X 0
    exact ⟨fun t i ↦ eval t (p i), isSemialgebraicMap_eval p,
      continuous_pi fun i ↦ continuous_eval (p i), by ext i; fin_cases i; simp [p],
      fun t ht0 ht1 ↦ by simpa [p] using hsub t ht0 ht1⟩
  rcases hdir with hright | hleft
  · exact hex (ε / 2) fun t ht0 ht1 ↦ hright ⟨by nlinarith, by nlinarith⟩
  · exact hex (-ε / 2) fun t ht0 ht1 ↦ hleft ⟨by nlinarith, by nlinarith⟩

end DistanceAndCurveSelection

end TauCeti
