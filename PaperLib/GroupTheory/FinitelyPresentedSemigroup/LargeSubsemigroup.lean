module

public import PaperLib.GroupTheory.FinitelyPresentedSemigroup.Basic

import Mathlib.Basic.Finite.Sum

/-!
# Large Subsemigroups and Ruškuc's Finite Presentability Theorem

Theory of large (cofinite) subsemigroups of semigroups and Ruškuc's theorem establishing that a
subsemigroup `T` of a semigroup `S` whose set-theoretic complement `(T : Set S)ᶜ` is finite is
finitely generated (respectively, finitely presented) if and only if `S` is finitely generated
(respectively, finitely presented). Both directions handle all degenerate and boundary regimes
uniformly, including empty semigroups, `T = ⊥`, and `T = ⊤`.

## Main declarations

- `Subsemigroup.FG.isMulFG_of_compl_finite`, `Subsemigroup.fg_of_isMulFG_of_compl_finite`,
  `Subsemigroup.isMulFG_iff_fg_of_compl_finite`, `Subsemigroup.fg_iff_isMulFG_of_compl_finite`,
  `Subsemigroup.fg_iff_of_le_of_sdiff_finite`: preservation and reflection of finite generation
  across cofinite subsemigroups and relative subsemigroup pairs.
- `Semigroup.IsFinitelyPresented.of_subsemigroup_of_compl_finite`,
  `Semigroup.IsFinitelyPresented.subsemigroup_of_compl_finite`,
  `Subsemigroup.isFinitelyPresented_iff_of_compl_finite`,
  `Semigroup.isFinitelyPresented_iff_subsemigroup_of_compl_finite`,
  `Subsemigroup.isFinitelyPresented_iff_of_le_of_sdiff_finite`: Ruškuc's finite presentability
  theorem for cofinite subsemigroups (via word rewriting and the associative extension `Q ⊕ F`) and
  relative subsemigroup pairs.
- `FreeSemigroup.wordsLengthGeTwo`, `FreeSemigroup.compl_wordsLengthGeTwo_eq_range_of`,
  `FreeSemigroup.finite_compl_wordsLengthGeTwo`, `FreeSemigroup.fg_wordsLengthGeTwo`,
  `FreeSemigroup.isFinitelyPresented_wordsLengthGeTwo`,
  `Semigroup.nontrivial_infinite_noncomm_large_subsemigroup_witness`,
  `FreeSemigroup.lastLetterFalseSubsemigroup`,
  `FreeSemigroup.not_fg_lastLetterFalseSubsemigroup`,
  `Semigroup.exists_subsemigroup_not_fg_not_isFinitelyPresented_of_isFinitelyPresented`: concrete
  `[Nontrivial]`, infinite, non-commutative large-subsemigroup witness in `FreeSemigroup Bool` and
  sharpness counterexample showing that dropping finiteness of `(T : Set S)ᶜ` fails.

## Source correspondence

- N. Ruškuc (1998), *On large subsemigroups and finiteness conditions of semigroups*,
  Proc. London Math. Soc. 76, 383–407.

## References

* Jung Won Cho, Nik Ruskuc, *On Finite Presentability of Subsemigroups of the Monogenic Free
  Inverse Semigroup*, arXiv:2404.05244 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
universe u

/-! ### 1. Finite Generation of Large Subsemigroups -/

namespace Subsemigroup
section FiniteGeneration
variable {S : Type u} [Semigroup S]

private def foldMul : S → List S → S
  | x, [] => x
  | x, y :: ys => x * foldMul y ys

private lemma foldMul_mul (x y : S) : ∀ zs : List S, foldMul (x * y) zs = x * foldMul y zs
  | [] => rfl
  | z :: zs => mul_assoc x y (foldMul z zs)

private lemma foldMul_append_cons (x : S) (xs : List S) (y : S) (ys : List S) :
    foldMul x (xs ++ y :: ys) = foldMul x xs * foldMul y ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih =>
    change x * foldMul a (xs ++ y :: ys) = (x * foldMul a xs) * foldMul y ys
    rw [ih a, mul_assoc]

private lemma exists_foldMul_of_mem_closure {A : Set S} {s : S} (hs : s ∈ Subsemigroup.closure A) :
    ∃ a ∈ A, ∃ as : List S, (∀ z ∈ as, z ∈ A) ∧ foldMul a as = s := by
  refine Subsemigroup.closure_induction (fun a ha ↦ ⟨a, ha, [], nofun, rfl⟩) ?_ hs
  rintro _ _ _ _ ⟨a₁, ha₁, as₁, has₁, rfl⟩ ⟨a₂, ha₂, as₂, has₂, rfl⟩
  refine ⟨a₁, ha₁, as₁ ++ a₂ :: as₂, ?_, foldMul_append_cons a₁ as₁ a₂ as₂⟩
  intro z hz
  rcases List.mem_append.mp hz with hz₁ | hz₂
  · exact has₁ z hz₁
  · rcases List.mem_cons.mp hz₂ with rfl | hz₂'
    · exact ha₂
    · exact has₂ z hz₂'

/-- If a subsemigroup `T` of `S` is finitely generated and has finite complement `(T : Set S)ᶜ`,
then `S` is finitely generated (`IsMulFG S`). -/
theorem FG.isMulFG_of_compl_finite {T : Subsemigroup S} (hT : T.FG)
    (hFin : ((T : Set S)ᶜ).Finite) : IsMulFG S := by
  obtain ⟨B, hB_cl, hB_fin⟩ := Subsemigroup.fg_iff.mp hT
  refine Semigroup.isMulFG_iff_finite.mpr
    ⟨B ∪ (T : Set S)ᶜ, hB_fin.union hFin, eq_top_iff.mpr fun s _ ↦ ?_⟩
  by_cases hs : s ∈ T
  · have hsB : s ∈ Subsemigroup.closure B := hB_cl.symm ▸ hs
    exact Subsemigroup.closure_mono Set.subset_union_left hsB
  · exact Subsemigroup.subset_closure (Or.inr hs)

/-- **Ruškuc's large-subsemigroup finite-generation theorem (downward direction)**: if `S` is a
finitely generated semigroup and `T : Subsemigroup S` has finite complement `(T : Set S)ᶜ`, then `T`
is finitely generated (`T.FG`). -/
theorem fg_of_isMulFG_of_compl_finite [IsMulFG S] {T : Subsemigroup S}
    (hFin : ((T : Set S)ᶜ).Finite) : T.FG := by
  obtain ⟨A, hA_fin, hA_top⟩ := Semigroup.isMulFG_iff_finite.mp ‹IsMulFG S›
  let F : Set S := (T : Set S)ᶜ
  let B₀ : Set S := A ∩ T
  let B₁ : Set S := B₀ ∪ ((fun p : S × S ↦ p.1 * p.2) '' (F ×ˢ F) ∩ T)
  let G_FB : Set S := (fun p : S × S ↦ p.1 * p.2) '' (F ×ˢ B₁) ∩ T
  let G_BF : Set S := (fun p : S × S ↦ p.1 * p.2) '' (B₁ ×ˢ F) ∩ T
  let G_FBF : Set S := (fun p : S × S × S ↦ p.1 * p.2.1 * p.2.2) '' (F ×ˢ B₁ ×ˢ F) ∩ T
  let G_T : Set S := B₁ ∪ G_FB ∪ G_BF ∪ G_FBF
  have hB₁_fin : B₁.Finite :=
    (hA_fin.inter_of_left _).union (((hFin.prod hFin).image _).inter_of_left _)
  have hGT_fin : G_T.Finite :=
    ((hB₁_fin.union (((hFin.prod hB₁_fin).image _).inter_of_left _)).union
      (((hB₁_fin.prod hFin).image _).inter_of_left _)).union
      (((hFin.prod (hB₁_fin.prod hFin)).image _).inter_of_left _)
  have hGT_sub : G_T ⊆ T := by
    rintro x (((((hx | hx) | hx) | hx)) | hx) <;> exact hx.2
  have hred : ∀ (n : ℕ) (x : S) (xs : List S), xs.length = n →
      x ∈ B₁ ∪ F → (∀ w ∈ xs, w ∈ B₁ ∪ F) → foldMul x xs ∈ T →
      foldMul x xs ∈ Subsemigroup.closure G_T := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x xs hlen hx hxs hprod
      rcases xs with _ | ⟨y, ys⟩
      · exact hx.elim (fun hxB ↦ Subsemigroup.subset_closure (Or.inl (Or.inl (Or.inl hxB))))
          fun hxF ↦ (hxF hprod).elim
      · simp only [List.length_cons] at hlen
        have hy : y ∈ B₁ ∪ F := hxs y List.mem_cons_self
        have hys : ∀ w ∈ ys, w ∈ B₁ ∪ F := fun w hw ↦ hxs w (List.mem_cons_of_mem y hw)
        rcases hx with hxB | hxF
        · by_cases hyr : foldMul y ys ∈ T
          · exact (Subsemigroup.closure G_T).mul_mem
              (Subsemigroup.subset_closure (Or.inl (Or.inl (Or.inl hxB))))
              (ih ys.length (by omega) y ys rfl hy hys hyr)
          · exact Subsemigroup.subset_closure
              (Or.inl (Or.inr ⟨⟨(x, foldMul y ys), ⟨hxB, hyr⟩, rfl⟩, hprod⟩))
        · rcases hy with hyB | hyF
          · rcases ys with _ | ⟨z, zs⟩
            · exact Subsemigroup.subset_closure
                (Or.inl (Or.inl (Or.inr ⟨⟨(x, y), ⟨hxF, hyB⟩, rfl⟩, hprod⟩)))
            · simp only [List.length_cons] at hlen
              have hz : z ∈ B₁ ∪ F := hys z List.mem_cons_self
              have hzs : ∀ w ∈ zs, w ∈ B₁ ∪ F := fun w hw ↦ hys w (List.mem_cons_of_mem z hw)
              by_cases hxyT : x * y ∈ T
              · have hxyG : x * y ∈ Subsemigroup.closure G_T :=
                  Subsemigroup.subset_closure
                    (Or.inl (Or.inl (Or.inr ⟨⟨(x, y), ⟨hxF, hyB⟩, rfl⟩, hxyT⟩)))
                have heq : foldMul x (y :: z :: zs) = x * y * foldMul z zs :=
                  (mul_assoc x y (foldMul z zs)).symm
                by_cases hzr : foldMul z zs ∈ T
                · rw [heq]
                  exact (Subsemigroup.closure G_T).mul_mem hxyG
                    (ih zs.length (by omega) z zs rfl hz hzs hzr)
                · rw [heq] at hprod ⊢
                  exact Subsemigroup.subset_closure
                    (Or.inr ⟨⟨(x, y, foldMul z zs), ⟨hxF, hyB, hzr⟩, rfl⟩, hprod⟩)
              · have hxy_fold : foldMul (x * y) (z :: zs) = foldMul x (y :: z :: zs) :=
                  foldMul_mul x y (z :: zs)
                rw [← hxy_fold]
                exact ih (zs.length + 1) (by omega) (x * y) (z :: zs) rfl (Or.inr hxyT) hys
                  (hxy_fold.symm ▸ hprod)
          · have hxy_mem : x * y ∈ B₁ ∪ F := by
              by_cases hxyT : x * y ∈ T
              · exact Or.inl (Or.inr ⟨⟨(x, y), ⟨hxF, hyF⟩, rfl⟩, hxyT⟩)
              · exact Or.inr hxyT
            have hxy_fold : foldMul (x * y) ys = foldMul x (y :: ys) := foldMul_mul x y ys
            rw [← hxy_fold]
            exact ih ys.length (by omega) (x * y) ys rfl hxy_mem hys (hxy_fold.symm ▸ hprod)
  have hA_sub : A ⊆ B₁ ∪ F := fun a ha ↦ by
    by_cases haT : a ∈ T
    · exact Or.inl (Or.inl ⟨ha, haT⟩)
    · exact Or.inr haT
  refine Subsemigroup.fg_iff.mpr ⟨G_T, le_antisymm (Subsemigroup.closure_le.mpr hGT_sub) ?_,
    hGT_fin⟩
  intro t ht
  obtain ⟨a, ha, as, has, rfl⟩ :=
    exists_foldMul_of_mem_closure (hA_top.symm ▸ Subsemigroup.mem_top t)
  exact hred as.length a as rfl (hA_sub ha) (fun w hw ↦ hA_sub (has w hw)) ht

/-- **Ruškuc's large-subsemigroup theorem for finite generation**: if `T` is a subsemigroup of `S`
with finite complement `(T : Set S)ᶜ`, then `S` is finitely generated if and only if `T` is finitely
generated. -/
theorem isMulFG_iff_fg_of_compl_finite {T : Subsemigroup S} (hFin : ((T : Set S)ᶜ).Finite) :
    IsMulFG S ↔ T.FG :=
  ⟨fun hS ↦ @fg_of_isMulFG_of_compl_finite S _ hS T hFin, fun hT ↦ hT.isMulFG_of_compl_finite hFin⟩

/-- Symmetric form of `Subsemigroup.isMulFG_iff_fg_of_compl_finite`: a cofinite subsemigroup `T` of
`S` satisfies `T.FG` if and only if `IsMulFG S`. -/
theorem fg_iff_isMulFG_of_compl_finite {T : Subsemigroup S} (hFin : ((T : Set S)ᶜ).Finite) :
    T.FG ↔ IsMulFG S :=
  (isMulFG_iff_fg_of_compl_finite hFin).symm

end FiniteGeneration
end Subsemigroup

/-! ### 2. Finite Presentability of Ambient Semigroups from Large Subsemigroups -/

namespace Semigroup
section UpwardFP
variable {S : Type u} [Semigroup S]

/-- **Ruškuc's large-subsemigroup theorem (upward direction)**: if `T : Subsemigroup S` is finitely
presented as a semigroup and has finite complement `(T : Set S)ᶜ`, then `S` is finitely
presented. -/
theorem IsFinitelyPresented.of_subsemigroup_of_compl_finite {T : Subsemigroup S}
    (hT : IsFinitelyPresented T) (hFin : ((T : Set S)ᶜ).Finite) : IsFinitelyPresented S := by
  classical
  obtain ⟨B, hfinB, R_T, θ_T, hRT_fin, hDefT⟩ :=
    isFinitelyPresented_iff_exists_isDefinedByPresentation.{u, 0}.mp hT
  let F := {x : S // x ∉ T}
  have : Finite B := hfinB
  have : Finite F := hFin.to_subtype
  let θ : B ⊕ F → S | .inl b => (θ_T b).val | .inr f => f.val
  let ιB : FreeSemigroup B →ₙ* FreeSemigroup (B ⊕ F) := FreeSemigroup.map Sum.inl
  have hlift_ιB : ∀ u : FreeSemigroup B,
      FreeSemigroup.lift θ (ιB u) = (FreeSemigroup.lift θ_T u).val := fun u ↦
    DFunLike.congr_fun
      (FreeSemigroup.hom_ext rfl :
        (FreeSemigroup.lift θ).comp ιB =
          (MulMemClass.subtype T).comp (FreeSemigroup.lift θ_T)) u
  have hsurj : Function.Surjective (FreeSemigroup.lift θ) := fun s ↦
    if hs : s ∈ T then
      let ⟨u, hu⟩ := hDefT.surjective_lift ⟨s, hs⟩
      ⟨ιB u, (hlift_ιB u).trans (congrArg Subtype.val hu)⟩
    else ⟨FreeSemigroup.of (.inr ⟨s, hs⟩), rfl⟩
  let toWord : S → FreeSemigroup B ⊕ F := fun s ↦
    if hs : s ∈ T then .inl (hDefT.surjective_lift ⟨s, hs⟩).choose else .inr ⟨s, hs⟩
  let embBF : FreeSemigroup B ⊕ F → FreeSemigroup (B ⊕ F)
    | .inl u => ιB u | .inr f => FreeSemigroup.of (.inr f)
  have hlift_emb_toWord : ∀ s : S, FreeSemigroup.lift θ (embBF (toWord s)) = s := fun s ↦ by
    dsimp only [toWord]; split_ifs with hs
    · exact (hlift_ιB _).trans (congrArg Subtype.val (hDefT.surjective_lift ⟨s, hs⟩).choose_spec)
    · rfl
  let relBF : B × F → FreeSemigroup (B ⊕ F) × FreeSemigroup (B ⊕ F) := fun p ↦
    (FreeSemigroup.of (.inl p.1) * FreeSemigroup.of (.inr p.2),
      embBF (toWord (θ (.inl p.1) * θ (.inr p.2))))
  let relFB : F × B → FreeSemigroup (B ⊕ F) × FreeSemigroup (B ⊕ F) := fun p ↦
    (FreeSemigroup.of (.inr p.1) * FreeSemigroup.of (.inl p.2),
      embBF (toWord (θ (.inr p.1) * θ (.inl p.2))))
  let relFF : F × F → FreeSemigroup (B ⊕ F) × FreeSemigroup (B ⊕ F) := fun p ↦
    (FreeSemigroup.of (.inr p.1) * FreeSemigroup.of (.inr p.2),
      embBF (toWord (θ (.inr p.1) * θ (.inr p.2))))
  let R_S : Set (FreeSemigroup (B ⊕ F) × FreeSemigroup (B ⊕ F)) :=
    SemigroupPresentation.mapRels Sum.inl R_T ∪ Set.range relBF ∪ Set.range relFB ∪ Set.range relFF
  have hRS_fin : R_S.Finite :=
    (((SemigroupPresentation.finite_mapRels Sum.inl hRT_fin).union (Set.finite_range relBF)).union
      (Set.finite_range relFB)).union (Set.finite_range relFF)
  have hsound : ∀ U V, (U, V) ∈ R_S → FreeSemigroup.lift θ U = FreeSemigroup.lift θ V := by
    rintro U V (((hT_rel | ⟨⟨b, f⟩, hEq⟩) | ⟨⟨f, b⟩, hEq⟩) | ⟨⟨f₁, f₂⟩, hEq⟩)
    · rcases SemigroupPresentation.mem_mapRels_iff.mp hT_rel with ⟨⟨r, s⟩, hrs, rfl, rfl⟩
      change FreeSemigroup.lift θ (ιB r) = FreeSemigroup.lift θ (ιB s)
      rw [hlift_ιB, hlift_ιB, hDefT.lift_eq_of_mem hrs]
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, hlift_emb_toWord]
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, hlift_emb_toWord]
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, hlift_emb_toWord]
  let c := SemigroupPresentation.con R_S
  have hc_sound : ∀ {U V}, c U V → FreeSemigroup.lift θ U = FreeSemigroup.lift θ V :=
    fun h ↦ (Con.conGen_le (c := Con.ker (FreeSemigroup.lift θ))).mpr hsound h
  have hFB : ∀ (u : FreeSemigroup B) (f : F),
      ∃ z : FreeSemigroup B ⊕ F, c (FreeSemigroup.of (.inr f) * ιB u) (embBF z) := by
    intro u
    induction u using FreeSemigroup.recOnMul with
    | ih1 b =>
      exact fun f ↦ ⟨toWord (θ (.inr f) * θ (.inl b)),
        SemigroupPresentation.con_of_mem (Or.inl (Or.inr ⟨(f, b), rfl⟩))⟩
    | ih2 b u' _ ihu' =>
      intro f
      have hstep : c (FreeSemigroup.of (.inr f) * ιB (FreeSemigroup.of b * u'))
          (embBF (toWord (θ (.inr f) * θ (.inl b))) * ιB u') := by
        rw [map_mul ιB, ← mul_assoc]
        exact c.mul (SemigroupPresentation.con_of_mem (Or.inl (Or.inr ⟨(f, b), rfl⟩)))
          (c.refl (ιB u'))
      rcases htw : toWord (θ (.inr f) * θ (.inl b)) with u₀ | f₀
      · rw [htw] at hstep
        exact ⟨.inl (u₀ * u'), by simpa only [embBF, map_mul ιB] using hstep⟩
      · obtain ⟨z, hz⟩ := ihu' f₀
        rw [htw] at hstep
        exact ⟨z, c.trans hstep hz⟩
  have hRed : ∀ W : FreeSemigroup (B ⊕ F), ∃ z : FreeSemigroup B ⊕ F, c W (embBF z) := by
    intro W
    induction W using FreeSemigroup.recOnMul with
    | ih1 a =>
      rcases a with b | f
      · exact ⟨.inl (FreeSemigroup.of b), c.refl _⟩
      · exact ⟨.inr f, c.refl _⟩
    | ih2 a W' _ ihW' =>
      obtain ⟨z', hz'⟩ := ihW'
      have hmul : c (FreeSemigroup.of a * W') (FreeSemigroup.of a * embBF z') :=
        c.mul (c.refl _) hz'
      rcases a with b | f <;> rcases z' with u' | f'
      · exact ⟨.inl (FreeSemigroup.of b * u'), by
          dsimp only [embBF, ιB] at hmul ⊢
          rwa [map_mul (FreeSemigroup.map Sum.inl), FreeSemigroup.map_of]⟩
      · exact ⟨toWord (θ (.inl b) * θ (.inr f')),
          c.trans hmul (SemigroupPresentation.con_of_mem (Or.inl (Or.inl (Or.inr ⟨(b, f'), rfl⟩))))⟩
      · obtain ⟨z, hz⟩ := hFB u' f
        exact ⟨z, c.trans hmul hz⟩
      · exact ⟨toWord (θ (.inr f) * θ (.inr f')),
          c.trans hmul (SemigroupPresentation.con_of_mem (Or.inr ⟨(f, f'), rfl⟩))⟩
  have hpush_T : SemigroupPresentation.con R_T ≤ Con.comap ιB (map_mul ιB) c :=
    Con.conGen_le.mpr fun r s hrs ↦
      SemigroupPresentation.con_of_mem (Or.inl (Or.inl (Or.inl ⟨(r, s), hrs, rfl⟩)))
  refine (isDefinedByPresentation_iff_surjective_and_forall.mpr ⟨hsurj, hsound, ?_⟩ :
      IsDefinedByPresentation S R_S θ).isFinitelyPresented hRS_fin
  intro U V hUV
  obtain ⟨z₁, hz₁⟩ := hRed U
  obtain ⟨z₂, hz₂⟩ := hRed V
  have heq : FreeSemigroup.lift θ (embBF z₁) = FreeSemigroup.lift θ (embBF z₂) :=
    (hc_sound hz₁).symm.trans (hUV.trans (hc_sound hz₂))
  have hz_con : c (embBF z₁) (embBF z₂) := by
    rcases z₁ with u₁ | f₁ <;> rcases z₂ with u₂ | f₂ <;> dsimp only [embBF] at heq
    · rw [hlift_ιB, hlift_ιB] at heq
      exact hpush_T (hDefT.lift_eq_iff.mp (Subtype.ext heq))
    · rw [hlift_ιB, FreeSemigroup.lift_of] at heq; dsimp only [θ] at heq
      exact (f₂.property (heq ▸ (FreeSemigroup.lift θ_T u₁).property)).elim
    · rw [FreeSemigroup.lift_of, hlift_ιB] at heq; dsimp only [θ] at heq
      exact (f₁.property (heq.symm ▸ (FreeSemigroup.lift θ_T u₂).property)).elim
    · rw [FreeSemigroup.lift_of, FreeSemigroup.lift_of] at heq; dsimp only [θ] at heq
      cases Subtype.ext heq; exact c.refl _
  exact c.trans hz₁ (c.trans hz_con (c.symm hz₂))

end UpwardFP

/-! ### 3. Finite Presentability of Large Subsemigroups via Associative Extension `Q ⊕ F` -/

section RuskucExtension
variable {B F : Type*}
  (mulFF : F → F → FreeSemigroup B ⊕ F)
  (mulFB : F → B → FreeSemigroup B ⊕ F)
  (mulBF : B → F → FreeSemigroup B ⊕ F)

private def actLList (f : F) (b : B) : List B → FreeSemigroup B ⊕ F
  | [] => mulFB f b
  | b' :: bs =>
    match mulFB f b with
    | .inl u => .inl (u * ⟨b', bs⟩)
    | .inr f' => actLList f' b' bs

private def actL (f : F) (w : FreeSemigroup B) : FreeSemigroup B ⊕ F :=
  actLList mulFB f w.head w.tail

private def actRList (b : B) : List B → F → FreeSemigroup B ⊕ F
  | [], f => mulBF b f
  | b' :: bs, f =>
    match actRList b' bs f with
    | .inl v => .inl (FreeSemigroup.of b * v)
    | .inr f' => mulBF b f'

private def actR (w : FreeSemigroup B) (f : F) : FreeSemigroup B ⊕ F :=
  actRList mulBF w.head w.tail f

private lemma actL_of_mul (f : F) (b : B) (w : FreeSemigroup B) :
    actL mulFB f (FreeSemigroup.of b * w) =
      match mulFB f b with | .inl u => .inl (u * w) | .inr f' => actL mulFB f' w := by
  rcases w with ⟨b', bs⟩; rfl

private lemma actR_of_mul (b : B) (w : FreeSemigroup B) (f : F) :
    actR mulBF (FreeSemigroup.of b * w) f =
      match actR mulBF w f with
      | .inl v => .inl (FreeSemigroup.of b * v) | .inr f' => mulBF b f' := by
  rcases w with ⟨b', bs⟩; rfl

private lemma actL_mul (f : F) (w₁ w₂ : FreeSemigroup B) :
    actL mulFB f (w₁ * w₂) =
      match actL mulFB f w₁ with | .inl u => .inl (u * w₂) | .inr f' => actL mulFB f' w₂ := by
  induction w₁ using FreeSemigroup.recOnMul generalizing f with
  | ih1 b => exact actL_of_mul mulFB f b w₂
  | ih2 b w₁' _ ih =>
    rw [mul_assoc, actL_of_mul, actL_of_mul]
    rcases mulFB f b with u | f'
    · simp only [mul_assoc]
    · exact ih f'

private lemma actR_mul (w₁ w₂ : FreeSemigroup B) (f : F) :
    actR mulBF (w₁ * w₂) f =
      match actR mulBF w₂ f with | .inl v => .inl (w₁ * v) | .inr f' => actR mulBF w₁ f' := by
  induction w₁ using FreeSemigroup.recOnMul with
  | ih1 b => exact actR_of_mul mulBF b w₂ f
  | ih2 b w₁' _ ih =>
    rw [mul_assoc, actR_of_mul, ih]
    rcases actR mulBF w₂ f with v | f'
    · simp only [mul_assoc]
    · exact (actR_of_mul mulBF b w₁' f').symm

private def rawMul : FreeSemigroup B ⊕ F → FreeSemigroup B ⊕ F → FreeSemigroup B ⊕ F
  | .inl w₁, .inl w₂ => .inl (w₁ * w₂)
  | .inl w, .inr f => actR mulBF w f
  | .inr f, .inl w => actL mulFB f w
  | .inr f₁, .inr f₂ => mulFF f₁ f₂

local infixl:70 " ⊙ " => rawMul mulFF mulFB mulBF

private lemma rawMul_inl_mul_left (w₁ w₂ : FreeSemigroup B) (z : FreeSemigroup B ⊕ F) :
    (.inl (w₁ * w₂)) ⊙ z = (.inl w₁) ⊙ ((.inl w₂) ⊙ z) := by
  rcases z with w₃ | f
  · exact congrArg Sum.inl (mul_assoc w₁ w₂ w₃)
  · simp only [rawMul, actR_mul]
    rcases actR mulBF w₂ f with v | f' <;> rfl

private lemma rawMul_inl_mul_right (x : FreeSemigroup B ⊕ F) (w₁ w₂ : FreeSemigroup B) :
    x ⊙ (.inl (w₁ * w₂)) = (x ⊙ (.inl w₁)) ⊙ (.inl w₂) := by
  rcases x with w₀ | f
  · exact congrArg Sum.inl (mul_assoc w₀ w₁ w₂).symm
  · simp only [rawMul, actL_mul]
    rcases actL mulFB f w₁ with u | f' <;> rfl

private def genEmb : B ⊕ F → FreeSemigroup B ⊕ F
  | .inl b => .inl (FreeSemigroup.of b)
  | .inr f => .inr f

private def evalRawList : B ⊕ F → List (B ⊕ F) → FreeSemigroup B ⊕ F
  | a, [] => genEmb a
  | a, a' :: as => genEmb a ⊙ evalRawList a' as

private def evalRaw (U : FreeSemigroup (B ⊕ F)) : FreeSemigroup B ⊕ F :=
  evalRawList mulFF mulFB mulBF U.head U.tail

private lemma evalRaw_of_mul (a : B ⊕ F) (U : FreeSemigroup (B ⊕ F)) :
    evalRaw mulFF mulFB mulBF (FreeSemigroup.of a * U) =
      genEmb a ⊙ evalRaw mulFF mulFB mulBF U := by
  rcases U with ⟨a', as⟩; rfl

private def extRel (c : Con (FreeSemigroup B)) :
    FreeSemigroup B ⊕ F → FreeSemigroup B ⊕ F → Prop
  | .inl w₁, .inl w₂ => c w₁ w₂
  | .inr f₁, .inr f₂ => f₁ = f₂
  | _, _ => False

private lemma extRel_refl (c : Con (FreeSemigroup B)) :
    ∀ x : FreeSemigroup B ⊕ F, extRel c x x
  | .inl w => c.refl w
  | .inr _ => rfl

private lemma extRel_symm {c : Con (FreeSemigroup B)} {x y : FreeSemigroup B ⊕ F}
    (h : extRel c x y) : extRel c y x := by
  rcases x with w₁ | f₁ <;> rcases y with w₂ | f₂
  · exact c.symm h
  · exact h.elim
  · exact h.elim
  · exact h.symm

private lemma extRel_trans {c : Con (FreeSemigroup B)} {x y z : FreeSemigroup B ⊕ F}
    (h₁ : extRel c x y) (h₂ : extRel c y z) : extRel c x z := by
  rcases x with w₁ | f₁ <;> rcases y with w₂ | f₂ <;> rcases z with w₃ | f₃
  · exact c.trans h₁ h₂
  · exact h₂.elim
  · exact h₁.elim
  · exact h₁.elim
  · exact h₁.elim
  · exact h₁.elim
  · exact h₂.elim
  · exact h₁.trans h₂

private lemma extRel_rawMul_inl_left {c : Con (FreeSemigroup B)} (w : FreeSemigroup B)
    {x y : FreeSemigroup B ⊕ F} (h : extRel c x y) :
    extRel c ((.inl w) ⊙ x) ((.inl w) ⊙ y) := by
  rcases x with u₁ | f₁ <;> rcases y with u₂ | f₂
  · exact c.mul (c.refl w) h
  · exact h.elim
  · exact h.elim
  · subst h; exact extRel_refl c _

private lemma extRel_rawMul_inl_right {c : Con (FreeSemigroup B)} {x y : FreeSemigroup B ⊕ F}
    (h : extRel c x y) (w : FreeSemigroup B) :
    extRel c (x ⊙ (.inl w)) (y ⊙ (.inl w)) := by
  rcases x with u₁ | f₁ <;> rcases y with u₂ | f₂
  · exact c.mul h (c.refl w)
  · exact h.elim
  · exact h.elim
  · subst h; exact extRel_refl c _

private def relPair :
    FreeSemigroup B ⊕ F → FreeSemigroup B ⊕ F → Set (FreeSemigroup B × FreeSemigroup B)
  | .inl w₁, .inl w₂ => {(w₁, w₂)}
  | _, _ => ∅

private lemma finite_relPair : ∀ x y : FreeSemigroup B ⊕ F, (relPair x y).Finite
  | .inl w₁, .inl w₂ => Set.finite_singleton (w₁, w₂)
  | .inl _, .inr _ | .inr _, .inl _ | .inr _, .inr _ => Set.finite_empty

private lemma eq_inl_of_mem_relPair {x y : FreeSemigroup B ⊕ F} {u v : FreeSemigroup B}
    (h : (u, v) ∈ relPair x y) : x = .inl u ∧ y = .inl v := by
  rcases x with w₁ | _ <;> rcases y with w₂ | _
  · rcases Prod.mk.inj (Set.mem_singleton_iff.mp h) with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · exact h.elim
  · exact h.elim
  · exact h.elim

private def BaseAssoc (c : Con (FreeSemigroup B)) : Prop :=
  ∀ a₁ a₂ a₃ : B ⊕ F,
    extRel c ((genEmb a₁ ⊙ genEmb a₂) ⊙ genEmb a₃) (genEmb a₁ ⊙ (genEmb a₂ ⊙ genEmb a₃))

private lemma extRel_assoc_QFF {c : Con (FreeSemigroup B)}
    (hbase : BaseAssoc mulFF mulFB mulBF c) (w : FreeSemigroup B) (f₁ f₂ : F) :
    extRel c (((.inl w) ⊙ (.inr f₁)) ⊙ (.inr f₂)) ((.inl w) ⊙ ((.inr f₁) ⊙ (.inr f₂))) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 b => exact hbase (.inl b) (.inr f₁) (.inr f₂)
  | ih2 b w' _ ih =>
    rw [rawMul_inl_mul_left, rawMul_inl_mul_left]
    have hstep := extRel_rawMul_inl_left mulFF mulFB mulBF (FreeSemigroup.of b) (extRel_symm ih)
    refine extRel_symm (extRel_trans hstep ?_)
    rcases (.inl w') ⊙ (.inr f₁) with v | f₁'
    · rw [show (.inl (FreeSemigroup.of b)) ⊙ (.inl v) = .inl (FreeSemigroup.of b * v) from rfl,
        rawMul_inl_mul_left]
      exact extRel_refl c _
    · exact extRel_symm (hbase (.inl b) (.inr f₁') (.inr f₂))

private lemma extRel_assoc_FFQ {c : Con (FreeSemigroup B)}
    (hbase : BaseAssoc mulFF mulFB mulBF c) (f₁ f₂ : F) (w : FreeSemigroup B) :
    extRel c (((.inr f₁) ⊙ (.inr f₂)) ⊙ (.inl w)) ((.inr f₁) ⊙ ((.inr f₂) ⊙ (.inl w))) := by
  induction w using FreeSemigroup.recOnMul generalizing f₁ f₂ with
  | ih1 b => exact hbase (.inr f₁) (.inr f₂) (.inl b)
  | ih2 b w' _ ih =>
    rw [rawMul_inl_mul_right, rawMul_inl_mul_right (x := .inr f₂)]
    have hstep := extRel_rawMul_inl_right mulFF mulFB mulBF (hbase (.inr f₁) (.inr f₂) (.inl b)) w'
    dsimp only [genEmb] at hstep
    refine extRel_trans hstep ?_
    rcases (.inr f₂) ⊙ (.inl (FreeSemigroup.of b)) with u | f₂'
    · rw [← rawMul_inl_mul_right]; exact extRel_refl c _
    · exact ih f₁ f₂'

private lemma extRel_assoc_FQF {c : Con (FreeSemigroup B)}
    (hbase : BaseAssoc mulFF mulFB mulBF c) (f₁ : F) (w : FreeSemigroup B) (f₂ : F) :
    extRel c (((.inr f₁) ⊙ (.inl w)) ⊙ (.inr f₂)) ((.inr f₁) ⊙ ((.inl w) ⊙ (.inr f₂))) := by
  induction w using FreeSemigroup.recOnMul generalizing f₁ with
  | ih1 b => exact hbase (.inr f₁) (.inl b) (.inr f₂)
  | ih2 b w' _ ih =>
    rw [rawMul_inl_mul_right, rawMul_inl_mul_left]
    rcases hx : (.inr f₁) ⊙ (.inl (FreeSemigroup.of b)) with u | f₁'
    · rw [show (.inl u) ⊙ (.inl w') = .inl (u * w') from rfl, rawMul_inl_mul_left, ← hx]
      rcases (.inl w') ⊙ (.inr f₂) with v | f₂'
      · rw [← rawMul_inl_mul_right]; exact extRel_refl c _
      · exact hbase (.inr f₁) (.inl b) (.inr f₂')
    · refine extRel_trans (ih f₁') ?_
      rw [← hx]
      rcases (.inl w') ⊙ (.inr f₂) with v | f₂'
      · rw [← rawMul_inl_mul_right]; exact extRel_refl c _
      · exact hbase (.inr f₁) (.inl b) (.inr f₂')

private lemma extRel_assoc_BFQ {c : Con (FreeSemigroup B)}
    (hbase : BaseAssoc mulFF mulFB mulBF c) (b₁ : B) (f : F) (w₂ : FreeSemigroup B) :
    extRel c (((.inl (FreeSemigroup.of b₁)) ⊙ (.inr f)) ⊙ (.inl w₂))
      ((.inl (FreeSemigroup.of b₁)) ⊙ ((.inr f) ⊙ (.inl w₂))) := by
  induction w₂ using FreeSemigroup.recOnMul generalizing f with
  | ih1 b₂ => exact hbase (.inl b₁) (.inr f) (.inl b₂)
  | ih2 b₂ w₂' _ ih =>
    rw [rawMul_inl_mul_right, rawMul_inl_mul_right (x := .inr f)]
    have hstep :=
      extRel_rawMul_inl_right mulFF mulFB mulBF (hbase (.inl b₁) (.inr f) (.inl b₂)) w₂'
    dsimp only [genEmb] at hstep
    refine extRel_trans hstep ?_
    rcases (.inr f) ⊙ (.inl (FreeSemigroup.of b₂)) with u | f'
    · change extRel c (.inl ((FreeSemigroup.of b₁ * u) * w₂'))
        (.inl (FreeSemigroup.of b₁ * (u * w₂')))
      rw [mul_assoc]; exact extRel_refl c _
    · exact ih f'

private lemma extRel_assoc_QFQ {c : Con (FreeSemigroup B)}
    (hbase : BaseAssoc mulFF mulFB mulBF c) (w₁ : FreeSemigroup B) (f : F) (w₂ : FreeSemigroup B) :
    extRel c (((.inl w₁) ⊙ (.inr f)) ⊙ (.inl w₂)) ((.inl w₁) ⊙ ((.inr f) ⊙ (.inl w₂))) := by
  induction w₁ using FreeSemigroup.recOnMul with
  | ih1 b₁ => exact extRel_assoc_BFQ mulFF mulFB mulBF hbase b₁ f w₂
  | ih2 b₁ w₁' _ ih =>
    rw [rawMul_inl_mul_left, rawMul_inl_mul_left]
    have htail := extRel_rawMul_inl_left mulFF mulFB mulBF (FreeSemigroup.of b₁) ih
    refine extRel_trans ?_ htail
    rcases (.inl w₁') ⊙ (.inr f) with v | f'
    · change extRel c (.inl ((FreeSemigroup.of b₁ * v) * w₂))
        (.inl (FreeSemigroup.of b₁ * (v * w₂)))
      rw [mul_assoc]; exact extRel_refl c _
    · exact extRel_assoc_BFQ mulFF mulFB mulBF hbase b₁ f' w₂

private lemma extRel_F_of_mul_X {c : Con (FreeSemigroup B)}
    (hbase : BaseAssoc mulFF mulFB mulBF c) (f₁ : F) (b : B) (X : FreeSemigroup B ⊕ F) :
    extRel c ((.inr f₁) ⊙ ((.inl (FreeSemigroup.of b)) ⊙ X))
      (((.inr f₁) ⊙ (.inl (FreeSemigroup.of b))) ⊙ X) := by
  rcases X with u | f'
  · rw [show (.inl (FreeSemigroup.of b)) ⊙ (.inl u) = .inl (FreeSemigroup.of b * u) from rfl,
      rawMul_inl_mul_right]
    exact extRel_refl c _
  · exact extRel_symm (hbase (.inr f₁) (.inl b) (.inr f'))

private lemma extRel_F_assoc_QFF {c : Con (FreeSemigroup B)}
    (hbase : BaseAssoc mulFF mulFB mulBF c)
    (hbaseL : ∀ (f₁ f₂ f₃ : F) (b : B),
      extRel c ((.inr f₁) ⊙ (((.inl (FreeSemigroup.of b)) ⊙ (.inr f₂)) ⊙ (.inr f₃)))
        ((.inr f₁) ⊙ ((.inl (FreeSemigroup.of b)) ⊙ ((.inr f₂) ⊙ (.inr f₃)))))
    (f₁ f₂ f₃ : F) (w : FreeSemigroup B) :
    extRel c ((.inr f₁) ⊙ (((.inl w) ⊙ (.inr f₂)) ⊙ (.inr f₃)))
      ((.inr f₁) ⊙ ((.inl w) ⊙ ((.inr f₂) ⊙ (.inr f₃)))) := by
  induction w using FreeSemigroup.recOnMul generalizing f₁ with
  | ih1 b => exact hbaseL f₁ f₂ f₃ b
  | ih2 b w' _ ih =>
    rw [rawMul_inl_mul_left, rawMul_inl_mul_left]
    have hL : extRel c
        ((.inr f₁) ⊙ (((.inl (FreeSemigroup.of b)) ⊙ ((.inl w') ⊙ (.inr f₂))) ⊙ (.inr f₃)))
        (((.inr f₁) ⊙ (.inl (FreeSemigroup.of b))) ⊙ (((.inl w') ⊙ (.inr f₂)) ⊙ (.inr f₃))) := by
      rcases (.inl w') ⊙ (.inr f₂) with v | f₂'
      · rw [show (.inl (FreeSemigroup.of b)) ⊙ (.inl v) = .inl (FreeSemigroup.of b * v) from rfl,
          rawMul_inl_mul_left]
        exact extRel_F_of_mul_X mulFF mulFB mulBF hbase f₁ b _
      · exact extRel_trans (hbaseL f₁ f₂' f₃ b) (extRel_F_of_mul_X mulFF mulFB mulBF hbase f₁ b _)
    have hR : extRel c
        ((.inr f₁) ⊙ ((.inl (FreeSemigroup.of b)) ⊙ ((.inl w') ⊙ ((.inr f₂) ⊙ (.inr f₃)))))
        (((.inr f₁) ⊙ (.inl (FreeSemigroup.of b))) ⊙ ((.inl w') ⊙ ((.inr f₂) ⊙ (.inr f₃)))) :=
      extRel_F_of_mul_X mulFF mulFB mulBF hbase f₁ b _
    refine extRel_trans hL (extRel_trans ?_ (extRel_symm hR))
    rcases (.inr f₁) ⊙ (.inl (FreeSemigroup.of b)) with u | f₁'
    · exact extRel_rawMul_inl_left mulFF mulFB mulBF u
        (extRel_assoc_QFF mulFF mulFB mulBF hbase w' f₂ f₃)
    · exact ih f₁'

private def closeRels (R_base : Set (FreeSemigroup B × FreeSemigroup B)) :
    Set (FreeSemigroup B × FreeSemigroup B) :=
  R_base ∪
    (⋃ p ∈ R_base, ⋃ f : F, relPair ((.inr f) ⊙ (.inl p.1)) ((.inr f) ⊙ (.inl p.2))) ∪
    (⋃ p ∈ R_base, ⋃ f : F, relPair ((.inl p.1) ⊙ (.inr f)) ((.inl p.2) ⊙ (.inr f))) ∪
    (⋃ p ∈ R_base, ⋃ (f₁ : F) (f₂ : F),
      relPair ((.inr f₁) ⊙ ((.inl p.1) ⊙ (.inr f₂))) ((.inr f₁) ⊙ ((.inl p.2) ⊙ (.inr f₂))))

private lemma finite_closeRels [Finite F] {R_base : Set (FreeSemigroup B × FreeSemigroup B)}
    (hfin : R_base.Finite) : (closeRels mulFF mulFB mulBF R_base).Finite :=
  (((hfin.union (hfin.biUnion fun _ _ ↦ Set.finite_iUnion fun _ ↦ finite_relPair _ _)).union
    (hfin.biUnion fun _ _ ↦ Set.finite_iUnion fun _ ↦ finite_relPair _ _)).union
    (hfin.biUnion fun _ _ ↦
      Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ finite_relPair _ _))

private def compatCon (c_T : Con (FreeSemigroup B)) : Con (FreeSemigroup B) where
  r u v := c_T u v ∧
    (∀ f : F, extRel c_T ((.inr f) ⊙ (.inl u)) ((.inr f) ⊙ (.inl v))) ∧
    (∀ f : F, extRel c_T ((.inl u) ⊙ (.inr f)) ((.inl v) ⊙ (.inr f)))
  iseqv :=
    ⟨fun u ↦ ⟨c_T.refl u, fun _ ↦ extRel_refl c_T _, fun _ ↦ extRel_refl c_T _⟩,
     fun ⟨h, hL, hR⟩ ↦ ⟨c_T.symm h, fun f ↦ extRel_symm (hL f), fun f ↦ extRel_symm (hR f)⟩,
     fun ⟨h₁, hL₁, hR₁⟩ ⟨h₂, hL₂, hR₂⟩ ↦
       ⟨c_T.trans h₁ h₂, fun f ↦ extRel_trans (hL₁ f) (hL₂ f),
         fun f ↦ extRel_trans (hR₁ f) (hR₂ f)⟩⟩
  mul' := fun {u₁ v₁ u₂ v₂} ⟨h₁, hL₁, hR₁⟩ ⟨h₂, hL₂, hR₂⟩ ↦ by
    refine ⟨c_T.mul h₁ h₂, fun f ↦ ?_, fun f ↦ ?_⟩
    · have hA : extRel c_T ((.inr f) ⊙ (.inl (u₁ * u₂))) ((.inr f) ⊙ (.inl (v₁ * u₂))) := by
        rw [rawMul_inl_mul_right, rawMul_inl_mul_right]
        exact extRel_rawMul_inl_right mulFF mulFB mulBF (hL₁ f) u₂
      have hB : extRel c_T ((.inr f) ⊙ (.inl (v₁ * u₂))) ((.inr f) ⊙ (.inl (v₁ * v₂))) := by
        rw [rawMul_inl_mul_right, rawMul_inl_mul_right]
        rcases (.inr f) ⊙ (.inl v₁) with w' | f'
        · exact c_T.mul (c_T.refl w') h₂
        · exact hL₂ f'
      exact extRel_trans hA hB
    · have hA : extRel c_T ((.inl (u₁ * u₂)) ⊙ (.inr f)) ((.inl (v₁ * u₂)) ⊙ (.inr f)) := by
        rw [rawMul_inl_mul_left, rawMul_inl_mul_left]
        rcases (.inl u₂) ⊙ (.inr f) with w' | f'
        · exact c_T.mul h₁ (c_T.refl w')
        · exact hR₁ f'
      have hB : extRel c_T ((.inl (v₁ * u₂)) ⊙ (.inr f)) ((.inl (v₁ * v₂)) ⊙ (.inr f)) := by
        rw [rawMul_inl_mul_left, rawMul_inl_mul_left]
        exact extRel_rawMul_inl_left mulFF mulFB mulBF v₁ (hR₂ f)
      exact extRel_trans hA hB

private lemma con_closeRels_le_compatCon {R_base : Set (FreeSemigroup B × FreeSemigroup B)}
    (hbase : BaseAssoc mulFF mulFB mulBF
      (SemigroupPresentation.con (closeRels mulFF mulFB mulBF R_base)))
    (hbaseL : ∀ (f₁ f₂ f₃ : F) (b : B),
      extRel (SemigroupPresentation.con (closeRels mulFF mulFB mulBF R_base))
        ((.inr f₁) ⊙ (((.inl (FreeSemigroup.of b)) ⊙ (.inr f₂)) ⊙ (.inr f₃)))
        ((.inr f₁) ⊙ ((.inl (FreeSemigroup.of b)) ⊙ ((.inr f₂) ⊙ (.inr f₃)))))
    (hRL : ∀ {r s}, (r, s) ∈ R_base → ∀ f : F,
      extRel (SemigroupPresentation.con (closeRels mulFF mulFB mulBF R_base))
        ((.inr f) ⊙ (.inl r)) ((.inr f) ⊙ (.inl s)))
    (hRR : ∀ {r s}, (r, s) ∈ R_base → ∀ f : F,
      extRel (SemigroupPresentation.con (closeRels mulFF mulFB mulBF R_base))
        ((.inl r) ⊙ (.inr f)) ((.inl s) ⊙ (.inr f)))
    (hRLR : ∀ {r s}, (r, s) ∈ R_base → ∀ f₁ f₂ : F,
      extRel (SemigroupPresentation.con (closeRels mulFF mulFB mulBF R_base))
        ((.inr f₁) ⊙ ((.inl r) ⊙ (.inr f₂))) ((.inr f₁) ⊙ ((.inl s) ⊙ (.inr f₂)))) :
    let c_T := SemigroupPresentation.con (closeRels mulFF mulFB mulBF R_base)
    c_T ≤ compatCon mulFF mulFB mulBF c_T := by
  intro c_T
  refine Con.conGen_le.mpr fun u v huv ↦ ⟨SemigroupPresentation.con_of_mem huv, ?_⟩
  rcases huv with (((hrs | hm) | hm) | hm)
  · exact ⟨hRL hrs, hRR hrs⟩
  · rcases Set.mem_iUnion₂.mp hm with ⟨⟨r, s⟩, hrs, hm⟩
    rcases Set.mem_iUnion.mp hm with ⟨f₁, hm⟩
    obtain ⟨hr, hs⟩ := eq_inl_of_mem_relPair hm
    refine ⟨fun f ↦ ?_, fun f ↦ ?_⟩
    · rw [← hr, ← hs]
      refine extRel_trans (extRel_symm (extRel_assoc_FFQ mulFF mulFB mulBF hbase f f₁ r))
        (extRel_trans ?_ (extRel_assoc_FFQ mulFF mulFB mulBF hbase f f₁ s))
      rcases (.inr f) ⊙ (.inr f₁) with w | f'
      · exact c_T.mul (c_T.refl w) (SemigroupPresentation.con_of_mem (Or.inl (Or.inl (Or.inl hrs))))
      · exact hRL hrs f'
    · rw [← hr, ← hs]
      exact extRel_trans (extRel_assoc_FQF mulFF mulFB mulBF hbase f₁ r f)
        (extRel_trans (hRLR hrs f₁ f)
          (extRel_symm (extRel_assoc_FQF mulFF mulFB mulBF hbase f₁ s f)))
  · rcases Set.mem_iUnion₂.mp hm with ⟨⟨r, s⟩, hrs, hm⟩
    rcases Set.mem_iUnion.mp hm with ⟨f₂, hm⟩
    obtain ⟨hr, hs⟩ := eq_inl_of_mem_relPair hm
    refine ⟨fun f ↦ ?_, fun f ↦ ?_⟩
    · rw [← hr, ← hs]; exact hRLR hrs f f₂
    · rw [← hr, ← hs]
      refine extRel_trans (extRel_assoc_QFF mulFF mulFB mulBF hbase r f₂ f)
        (extRel_trans ?_ (extRel_symm (extRel_assoc_QFF mulFF mulFB mulBF hbase s f₂ f)))
      rcases (.inr f₂) ⊙ (.inr f) with w | f'
      · exact c_T.mul (SemigroupPresentation.con_of_mem (Or.inl (Or.inl (Or.inl hrs)))) (c_T.refl w)
      · exact hRR hrs f'
  · rcases Set.mem_iUnion₂.mp hm with ⟨⟨r, s⟩, hrs, hm⟩
    rcases Set.mem_iUnion.mp hm with ⟨f₁, hm⟩
    rcases Set.mem_iUnion.mp hm with ⟨f₂, hm⟩
    obtain ⟨hr₁, hs₁⟩ := eq_inl_of_mem_relPair hm
    have hrs_f₂ : extRel c_T ((.inl r) ⊙ (.inr f₂)) ((.inl s) ⊙ (.inr f₂)) := hRR hrs f₂
    rcases hr₂ : (.inl r) ⊙ (.inr f₂) with r' | g₁ <;>
    rcases hs₂ : (.inl s) ⊙ (.inr f₂) with s' | g₂
    · rw [hr₂] at hr₁; rw [hs₂] at hs₁; rw [hr₂, hs₂] at hrs_f₂
      refine ⟨fun f ↦ ?_, fun f ↦ ?_⟩
      · rw [← hr₁, ← hs₁]
        refine extRel_trans (extRel_symm (extRel_assoc_FFQ mulFF mulFB mulBF hbase f f₁ r'))
          (extRel_trans ?_ (extRel_assoc_FFQ mulFF mulFB mulBF hbase f f₁ s'))
        rcases (.inr f) ⊙ (.inr f₁) with w | f''
        · exact c_T.mul (c_T.refl w) hrs_f₂
        · rw [← hr₂, ← hs₂]; exact hRLR hrs f'' f₂
      · rw [← hr₁, ← hs₁]
        have hstep_r : extRel c_T (((.inr f₁) ⊙ (.inl r')) ⊙ (.inr f))
            ((.inr f₁) ⊙ ((.inl r) ⊙ ((.inr f₂) ⊙ (.inr f)))) := by
          refine extRel_trans (extRel_assoc_FQF mulFF mulFB mulBF hbase f₁ r' f) ?_
          rw [← hr₂]; exact extRel_F_assoc_QFF mulFF mulFB mulBF hbase hbaseL f₁ f₂ f r
        have hstep_s : extRel c_T (((.inr f₁) ⊙ (.inl s')) ⊙ (.inr f))
            ((.inr f₁) ⊙ ((.inl s) ⊙ ((.inr f₂) ⊙ (.inr f)))) := by
          refine extRel_trans (extRel_assoc_FQF mulFF mulFB mulBF hbase f₁ s' f) ?_
          rw [← hs₂]; exact extRel_F_assoc_QFF mulFF mulFB mulBF hbase hbaseL f₁ f₂ f s
        refine extRel_trans hstep_r (extRel_trans ?_ (extRel_symm hstep_s))
        rcases (.inr f₂) ⊙ (.inr f) with w | f''
        · change extRel c_T ((.inr f₁) ⊙ (.inl (r * w))) ((.inr f₁) ⊙ (.inl (s * w)))
          rw [rawMul_inl_mul_right, rawMul_inl_mul_right]
          exact extRel_rawMul_inl_right mulFF mulFB mulBF (hRL hrs f₁) w
        · exact hRLR hrs f₁ f''
    · rw [hr₂, hs₂] at hrs_f₂; exact hrs_f₂.elim
    · rw [hr₂, hs₂] at hrs_f₂; exact hrs_f₂.elim
    · rw [hr₂, hs₂] at hrs_f₂; subst hrs_f₂; rw [hr₂] at hr₁; rw [hs₂] at hs₁
      cases Sum.inl.inj (hr₁.symm.trans hs₁)
      exact ⟨fun _ ↦ extRel_refl c_T _, fun _ ↦ extRel_refl c_T _⟩

private inductive ExtCarrier (Q F : Type*) : Type _
  | inl (q : Q)
  | inr (f : F)

private def extProj (R : Set (FreeSemigroup B × FreeSemigroup B)) :
    FreeSemigroup B ⊕ F → ExtCarrier (PresentedSemigroup R) F
  | .inl w => .inl (PresentedSemigroup.mk R w)
  | .inr f => .inr f

private lemma extProj_surjective (R : Set (FreeSemigroup B × FreeSemigroup B)) :
    Function.Surjective (extProj R : FreeSemigroup B ⊕ F → ExtCarrier (PresentedSemigroup R) F)
  | .inl q => by
    induction q using PresentedSemigroup.inductionOn with
    | h w => exact ⟨.inl w, rfl⟩
  | .inr f => ⟨.inr f, rfl⟩

private lemma extProj_eq_iff (R : Set (FreeSemigroup B × FreeSemigroup B))
    {x y : FreeSemigroup B ⊕ F} :
    extProj R x = extProj R y ↔ extRel (SemigroupPresentation.con R) x y := by
  rcases x with w₁ | f₁ <;> rcases y with w₂ | f₂ <;>
    simp [extProj, extRel, PresentedSemigroup.mk_eq_mk_iff]

private def extMul {R : Set (FreeSemigroup B × FreeSemigroup B)}
    (hcompat : SemigroupPresentation.con R ≤
      compatCon mulFF mulFB mulBF (SemigroupPresentation.con R)) :
    ExtCarrier (PresentedSemigroup R) F → ExtCarrier (PresentedSemigroup R) F →
      ExtCarrier (PresentedSemigroup R) F
  | .inl q₁, .inl q₂ => .inl (q₁ * q₂)
  | .inl q, .inr f =>
    Con.liftOn q (fun w ↦ extProj R ((.inl w) ⊙ (.inr f)))
      fun _ _ hw ↦ (extProj_eq_iff R).mpr ((hcompat hw).2.2 f)
  | .inr f, .inl q =>
    Con.liftOn q (fun w ↦ extProj R ((.inr f) ⊙ (.inl w)))
      fun _ _ hw ↦ (extProj_eq_iff R).mpr ((hcompat hw).2.1 f)
  | .inr f₁, .inr f₂ => extProj R ((.inr f₁) ⊙ (.inr f₂))

private lemma extMul_extProj {R : Set (FreeSemigroup B × FreeSemigroup B)}
    (hcompat : SemigroupPresentation.con R ≤
      compatCon mulFF mulFB mulBF (SemigroupPresentation.con R))
    (x y : FreeSemigroup B ⊕ F) :
    extMul mulFF mulFB mulBF hcompat (extProj R x) (extProj R y) = extProj R (x ⊙ y) := by
  rcases x with w₁ | _ <;> rcases y with w₂ | _
  · exact congrArg ExtCarrier.inl (map_mul (PresentedSemigroup.mk R) w₁ w₂).symm
  · rfl
  · rfl
  · rfl

private lemma extMul_assoc {R : Set (FreeSemigroup B × FreeSemigroup B)}
    (hbase : BaseAssoc mulFF mulFB mulBF (SemigroupPresentation.con R))
    (hcompat : SemigroupPresentation.con R ≤
      compatCon mulFF mulFB mulBF (SemigroupPresentation.con R))
    (e₁ e₂ e₃ : ExtCarrier (PresentedSemigroup R) F) :
    extMul mulFF mulFB mulBF hcompat
        (extMul mulFF mulFB mulBF hcompat e₁ e₂) e₃ =
      extMul mulFF mulFB mulBF hcompat
        e₁ (extMul mulFF mulFB mulBF hcompat e₂ e₃) := by
  obtain ⟨x₁, rfl⟩ := extProj_surjective R e₁
  obtain ⟨x₂, rfl⟩ := extProj_surjective R e₂
  obtain ⟨x₃, rfl⟩ := extProj_surjective R e₃
  rw [extMul_extProj, extMul_extProj, extMul_extProj, extMul_extProj, extProj_eq_iff]
  rcases x₁ with w₁ | f₁ <;> rcases x₂ with w₂ | f₂ <;> rcases x₃ with w₃ | f₃
  · change SemigroupPresentation.con R ((w₁ * w₂) * w₃) (w₁ * (w₂ * w₃))
    rw [mul_assoc]; exact (SemigroupPresentation.con R).refl _
  · rw [← rawMul_inl_mul_left]; exact extRel_refl _ _
  · exact extRel_assoc_QFQ mulFF mulFB mulBF hbase w₁ f₂ w₃
  · exact extRel_assoc_QFF mulFF mulFB mulBF hbase w₁ f₂ f₃
  · rw [← rawMul_inl_mul_right]; exact extRel_refl _ _
  · exact extRel_assoc_FQF mulFF mulFB mulBF hbase f₁ w₂ f₃
  · exact extRel_assoc_FFQ mulFF mulFB mulBF hbase f₁ f₂ w₃
  · exact hbase (.inr f₁) (.inr f₂) (.inr f₃)

end RuskucExtension

section DownwardFP
variable {S : Type u} [Semigroup S]

private def evalExt {T : Subsemigroup S} {B : Type u} (ψ₀ : B → T) :
    FreeSemigroup B ⊕ {x : S // x ∉ T} → S
  | .inl w => (FreeSemigroup.lift ψ₀ w).val
  | .inr f => f.val

private lemma evalExt_rawMul {T : Subsemigroup S} {B : Type u} (ψ₀ : B → T)
    (mulFF : {x : S // x ∉ T} → {x : S // x ∉ T} → FreeSemigroup B ⊕ {x : S // x ∉ T})
    (mulFB : {x : S // x ∉ T} → B → FreeSemigroup B ⊕ {x : S // x ∉ T})
    (mulBF : B → {x : S // x ∉ T} → FreeSemigroup B ⊕ {x : S // x ∉ T})
    (hFF : ∀ f₁ f₂, evalExt ψ₀ (mulFF f₁ f₂) = f₁.val * f₂.val)
    (hFB : ∀ f b, evalExt ψ₀ (mulFB f b) = f.val * (ψ₀ b).val)
    (hBF : ∀ b f, evalExt ψ₀ (mulBF b f) = (ψ₀ b).val * f.val)
    (x y : FreeSemigroup B ⊕ {x : S // x ∉ T}) :
    evalExt ψ₀ (rawMul mulFF mulFB mulBF x y) = evalExt ψ₀ x * evalExt ψ₀ y := by
  rcases x with w₁ | f₁ <;> rcases y with w₂ | f₂
  · exact congrArg Subtype.val (map_mul (FreeSemigroup.lift ψ₀) w₁ w₂)
  · change evalExt ψ₀ (actR mulBF w₁ f₂) = (FreeSemigroup.lift ψ₀ w₁).val * f₂.val
    induction w₁ using FreeSemigroup.recOnMul with
    | ih1 b => exact hBF b f₂
    | ih2 b w' _ ih =>
      rw [actR_of_mul]
      rcases h : actR mulBF w' f₂ with v | f'
      · rw [h] at ih; dsimp only [evalExt] at ih ⊢
        rw [map_mul (FreeSemigroup.lift ψ₀), FreeSemigroup.lift_of, MulMemClass.coe_mul, ih,
          map_mul (FreeSemigroup.lift ψ₀), FreeSemigroup.lift_of, MulMemClass.coe_mul, mul_assoc]
      · rw [h] at ih; dsimp only [evalExt] at ih
        rw [hBF b f', ih, map_mul (FreeSemigroup.lift ψ₀), FreeSemigroup.lift_of,
          MulMemClass.coe_mul, mul_assoc]
  · change evalExt ψ₀ (actL mulFB f₁ w₂) = f₁.val * (FreeSemigroup.lift ψ₀ w₂).val
    induction w₂ using FreeSemigroup.recOnMul generalizing f₁ with
    | ih1 b => exact hFB f₁ b
    | ih2 b w' _ ih =>
      rw [actL_of_mul]; have hfb := hFB f₁ b
      rcases h : mulFB f₁ b with u | f'
      · rw [h] at hfb; dsimp only [evalExt] at hfb ⊢
        rw [map_mul (FreeSemigroup.lift ψ₀), MulMemClass.coe_mul, hfb,
          map_mul (FreeSemigroup.lift ψ₀), FreeSemigroup.lift_of, MulMemClass.coe_mul, mul_assoc]
      · rw [h] at hfb; dsimp only [evalExt] at hfb
        rw [ih f', hfb, map_mul (FreeSemigroup.lift ψ₀), FreeSemigroup.lift_of,
          MulMemClass.coe_mul, mul_assoc]
  · exact hFF f₁ f₂

private lemma relPair_sound_of_evalExt {T : Subsemigroup S} {B : Type u} {ψ₀ : B → T}
    {x y : FreeSemigroup B ⊕ {x : S // x ∉ T}} (heq : evalExt ψ₀ x = evalExt ψ₀ y)
    {u v : FreeSemigroup B} (huv : (u, v) ∈ relPair x y) :
    FreeSemigroup.lift ψ₀ u = FreeSemigroup.lift ψ₀ v := by
  obtain ⟨rfl, rfl⟩ := eq_inl_of_mem_relPair huv
  exact Subtype.ext heq

private lemma extRel_of_evalExt_eq {T : Subsemigroup S} {B : Type u} (ψ₀ : B → T)
    {R : Set (FreeSemigroup B × FreeSemigroup B)}
    {x y : FreeSemigroup B ⊕ {x : S // x ∉ T}} (heq : evalExt ψ₀ x = evalExt ψ₀ y)
    (hsub : relPair x y ⊆ R) : extRel (SemigroupPresentation.con R) x y := by
  rcases x with w₁ | f₁ <;> rcases y with w₂ | f₂ <;> dsimp only [evalExt] at heq
  · exact SemigroupPresentation.con_of_mem (hsub (Set.mem_singleton (w₁, w₂)))
  · exact (f₂.property (heq ▸ (FreeSemigroup.lift ψ₀ w₁).property)).elim
  · exact (f₁.property (heq.symm ▸ (FreeSemigroup.lift ψ₀ w₂).property)).elim
  · exact Subtype.ext heq

/-- **Ruškuc's large-subsemigroup theorem (downward direction)**: if `S` is a finitely presented
semigroup and `T : Subsemigroup S` has finite complement `(T : Set S)ᶜ`, then `T` is finitely
presented as a semigroup. -/
theorem IsFinitelyPresented.subsemigroup_of_compl_finite {T : Subsemigroup S}
    (hS : IsFinitelyPresented S) (hFin : ((T : Set S)ᶜ).Finite) : IsFinitelyPresented T := by
  classical
  have : IsMulFG S := hS.isMulFG
  obtain ⟨B_set, hB_fin, hB_top⟩ :=
    isMulFG_iff_finite.mp (Subsemigroup.fg_of_isMulFG_of_compl_finite hFin)
  let B := ↥B_set
  let F := {x : S // x ∉ T}
  have : Finite B := hB_fin.to_subtype
  have : Finite F := hFin.to_subtype
  let ψ₀ : B → T := Subtype.val
  have hψ₀_surj : Function.Surjective (FreeSemigroup.lift ψ₀) := fun t ↦
    let U : Subsemigroup T :=
      { carrier := Set.range (FreeSemigroup.lift ψ₀)
        mul_mem' := by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u * v, map_mul _ u v⟩ }
    (Subsemigroup.closure_le (S := U)).mpr (fun x hx ↦ ⟨FreeSemigroup.of ⟨x, hx⟩, rfl⟩)
      (hB_top.symm ▸ Subsemigroup.mem_top t)
  let θ : B ⊕ F → S | .inl b => (ψ₀ b).val | .inr f => f.val
  have hθ_surj : Function.Surjective (FreeSemigroup.lift θ) := fun s ↦
    if hs : s ∈ T then
      let ⟨w, hw⟩ := hψ₀_surj ⟨s, hs⟩
      have hmap :
          FreeSemigroup.lift θ (FreeSemigroup.map Sum.inl w) = (FreeSemigroup.lift ψ₀ w).val :=
        DFunLike.congr_fun
          (FreeSemigroup.hom_ext rfl :
            (FreeSemigroup.lift θ).comp (FreeSemigroup.map Sum.inl) =
              (MulMemClass.subtype T).comp (FreeSemigroup.lift ψ₀)) w
      ⟨FreeSemigroup.map Sum.inl w, hmap.trans (congrArg Subtype.val hw)⟩
    else ⟨FreeSemigroup.of (.inr ⟨s, hs⟩), rfl⟩
  obtain ⟨R_S, hRS_fin, hDefS⟩ := hS.exists_finite_rels_of_surjective θ hθ_surj
  let toRep : S → FreeSemigroup B ⊕ F := fun s ↦
    if hs : s ∈ T then .inl (hψ₀_surj ⟨s, hs⟩).choose else .inr ⟨s, hs⟩
  have heval_toRep : ∀ s : S, evalExt ψ₀ (toRep s) = s := fun s ↦ by
    dsimp only [toRep]; split_ifs with hs
    · exact congrArg Subtype.val (hψ₀_surj ⟨s, hs⟩).choose_spec
    · rfl
  let mulFF : F → F → FreeSemigroup B ⊕ F := fun f₁ f₂ ↦ toRep (f₁.val * f₂.val)
  let mulFB : F → B → FreeSemigroup B ⊕ F := fun f b ↦ toRep (f.val * (ψ₀ b).val)
  let mulBF : B → F → FreeSemigroup B ⊕ F := fun b f ↦ toRep ((ψ₀ b).val * f.val)
  have heval_rawMul : ∀ x y : FreeSemigroup B ⊕ F,
      evalExt ψ₀ (rawMul mulFF mulFB mulBF x y) = evalExt ψ₀ x * evalExt ψ₀ y :=
    evalExt_rawMul ψ₀ mulFF mulFB mulBF (fun _ _ ↦ heval_toRep _)
      (fun _ _ ↦ heval_toRep _) (fun _ _ ↦ heval_toRep _)
  have heval_evalRaw : ∀ U : FreeSemigroup (B ⊕ F),
      evalExt ψ₀ (evalRaw mulFF mulFB mulBF U) = FreeSemigroup.lift θ U := fun U ↦ by
    induction U using FreeSemigroup.recOnMul with
    | ih1 a => rcases a with _ | _ <;> rfl
    | ih2 a U' _ ih =>
      rw [evalRaw_of_mul, heval_rawMul, ih, map_mul, FreeSemigroup.lift_of]
      rcases a with _ | _ <;> rfl
  let R_assoc : Set (FreeSemigroup B × FreeSemigroup B) :=
    ⋃ (a₁ : B ⊕ F) (a₂ : B ⊕ F) (a₃ : B ⊕ F),
      relPair
        (rawMul mulFF mulFB mulBF (rawMul mulFF mulFB mulBF (genEmb a₁) (genEmb a₂)) (genEmb a₃))
        (rawMul mulFF mulFB mulBF (genEmb a₁) (rawMul mulFF mulFB mulBF (genEmb a₂) (genEmb a₃)))
  let R_pres : Set (FreeSemigroup B × FreeSemigroup B) :=
    ⋃ p ∈ R_S, relPair (evalRaw mulFF mulFB mulBF p.1) (evalRaw mulFF mulFB mulBF p.2)
  let R_base : Set (FreeSemigroup B × FreeSemigroup B) := R_assoc ∪ R_pres
  let R_T : Set (FreeSemigroup B × FreeSemigroup B) := closeRels mulFF mulFB mulBF R_base
  have hRT_fin : R_T.Finite := finite_closeRels mulFF mulFB mulBF <|
    (Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦
      Set.finite_iUnion fun _ ↦ finite_relPair _ _).union
      (hRS_fin.biUnion fun _ _ ↦ finite_relPair _ _)
  have hRbase_sound : ∀ {u v : FreeSemigroup B}, (u, v) ∈ R_base →
      FreeSemigroup.lift ψ₀ u = FreeSemigroup.lift ψ₀ v := by
    rintro u v (hm | hm)
    · rcases Set.mem_iUnion.mp hm with ⟨a₁, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨a₂, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨a₃, hm⟩
      exact relPair_sound_of_evalExt (by simp only [heval_rawMul, mul_assoc]) hm
    · rcases Set.mem_iUnion₂.mp hm with ⟨⟨U, V⟩, hUV, hm⟩
      exact relPair_sound_of_evalExt
        (by rw [heval_evalRaw, heval_evalRaw, hDefS.lift_eq_of_mem hUV]) hm
  have hRbase_eval : ∀ {r s : FreeSemigroup B}, (r, s) ∈ R_base →
      evalExt ψ₀ (.inl r) = evalExt ψ₀ (.inl s) :=
    fun hrs ↦ congrArg Subtype.val (hRbase_sound hrs)
  have hRT_sound : ∀ u v : FreeSemigroup B, (u, v) ∈ R_T →
      FreeSemigroup.lift ψ₀ u = FreeSemigroup.lift ψ₀ v := by
    rintro u v (((hm | hm) | hm) | hm)
    · exact hRbase_sound hm
    · rcases Set.mem_iUnion₂.mp hm with ⟨⟨r, s⟩, hrs, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨f, hm⟩
      exact relPair_sound_of_evalExt (by simp only [heval_rawMul, hRbase_eval hrs]) hm
    · rcases Set.mem_iUnion₂.mp hm with ⟨⟨r, s⟩, hrs, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨f, hm⟩
      exact relPair_sound_of_evalExt (by simp only [heval_rawMul, hRbase_eval hrs]) hm
    · rcases Set.mem_iUnion₂.mp hm with ⟨⟨r, s⟩, hrs, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨f₁, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨f₂, hm⟩
      exact relPair_sound_of_evalExt (by simp only [heval_rawMul, hRbase_eval hrs]) hm
  let c_T := SemigroupPresentation.con R_T
  have hbase_cT : BaseAssoc mulFF mulFB mulBF c_T :=
    fun a₁ a₂ a₃ ↦ extRel_of_evalExt_eq ψ₀ (by simp only [heval_rawMul, mul_assoc]) fun z hz ↦
      Or.inl (Or.inl (Or.inl (Or.inl
        (Set.mem_iUnion.mpr ⟨a₁, Set.mem_iUnion.mpr ⟨a₂, Set.mem_iUnion.mpr ⟨a₃, hz⟩⟩⟩))))
  have hRL_cT : ∀ {r s : FreeSemigroup B}, (r, s) ∈ R_base → ∀ f : F,
      extRel c_T (rawMul mulFF mulFB mulBF (.inr f) (.inl r))
        (rawMul mulFF mulFB mulBF (.inr f) (.inl s)) := fun {r s} hrs f ↦
    extRel_of_evalExt_eq ψ₀ (by simp only [heval_rawMul, hRbase_eval hrs]) fun z hz ↦
      Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨(r, s), hrs, Set.mem_iUnion.mpr ⟨f, hz⟩⟩)))
  have hRR_cT : ∀ {r s : FreeSemigroup B}, (r, s) ∈ R_base → ∀ f : F,
      extRel c_T (rawMul mulFF mulFB mulBF (.inl r) (.inr f))
        (rawMul mulFF mulFB mulBF (.inl s) (.inr f)) := fun {r s} hrs f ↦
    extRel_of_evalExt_eq ψ₀ (by simp only [heval_rawMul, hRbase_eval hrs]) fun z hz ↦
      Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨(r, s), hrs, Set.mem_iUnion.mpr ⟨f, hz⟩⟩))
  have hRLR_cT : ∀ {r s : FreeSemigroup B}, (r, s) ∈ R_base → ∀ f₁ f₂ : F,
      extRel c_T
        (rawMul mulFF mulFB mulBF (.inr f₁) (rawMul mulFF mulFB mulBF (.inl r) (.inr f₂)))
        (rawMul mulFF mulFB mulBF (.inr f₁) (rawMul mulFF mulFB mulBF (.inl s) (.inr f₂))) :=
    fun {r s} hrs f₁ f₂ ↦ extRel_of_evalExt_eq ψ₀ (by simp only [heval_rawMul, hRbase_eval hrs])
      fun z hz ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨(r, s), hrs,
        Set.mem_iUnion.mpr ⟨f₁, Set.mem_iUnion.mpr ⟨f₂, hz⟩⟩⟩)
  have hbaseL_cT : ∀ (f₁ f₂ f₃ : F) (b : B),
      extRel c_T
        (rawMul mulFF mulFB mulBF (.inr f₁)
          (rawMul mulFF mulFB mulBF
            (rawMul mulFF mulFB mulBF (.inl (FreeSemigroup.of b)) (.inr f₂)) (.inr f₃)))
        (rawMul mulFF mulFB mulBF (.inr f₁)
          (rawMul mulFF mulFB mulBF
            (.inl (FreeSemigroup.of b)) (rawMul mulFF mulFB mulBF (.inr f₂) (.inr f₃)))) := by
    intro f₁ f₂ f₃ b
    have heq_in : evalExt ψ₀ (rawMul mulFF mulFB mulBF
          (rawMul mulFF mulFB mulBF (.inl (FreeSemigroup.of b)) (.inr f₂)) (.inr f₃)) =
        evalExt ψ₀ (rawMul mulFF mulFB mulBF
          (.inl (FreeSemigroup.of b)) (rawMul mulFF mulFB mulBF (.inr f₂) (.inr f₃))) := by
      simp only [heval_rawMul, mul_assoc]
    rcases h1 : rawMul mulFF mulFB mulBF
        (rawMul mulFF mulFB mulBF (.inl (FreeSemigroup.of b)) (.inr f₂)) (.inr f₃) with p₁ | g₁ <;>
    rcases h2 : rawMul mulFF mulFB mulBF
        (.inl (FreeSemigroup.of b)) (rawMul mulFF mulFB mulBF (.inr f₂) (.inr f₃)) with p₂ | g₂
    · exact hRL_cT (Or.inl (Set.mem_iUnion.mpr ⟨.inl b, Set.mem_iUnion.mpr ⟨.inr f₂,
        Set.mem_iUnion.mpr ⟨.inr f₃, by
          rw [show genEmb (.inl b) = .inl (FreeSemigroup.of b) from rfl,
            show genEmb (.inr f₂) = .inr f₂ from rfl,
            show genEmb (.inr f₃) = .inr f₃ from rfl, h1, h2]
          exact Set.mem_singleton _⟩⟩⟩)) f₁
    · rw [h1, h2] at heq_in; dsimp only [evalExt] at heq_in
      exact (g₂.property (heq_in ▸ (FreeSemigroup.lift ψ₀ p₁).property)).elim
    · rw [h1, h2] at heq_in; dsimp only [evalExt] at heq_in
      exact (g₁.property (heq_in.symm ▸ (FreeSemigroup.lift ψ₀ p₂).property)).elim
    · rw [h1, h2] at heq_in; dsimp only [evalExt] at heq_in
      cases Subtype.ext heq_in; exact extRel_refl c_T _
  have hcT_le_good :=
    con_closeRels_le_compatCon mulFF mulFB mulBF hbase_cT hbaseL_cT hRL_cT hRR_cT hRLR_cT
  let Q := PresentedSemigroup R_T
  let instExtSemigroup : Semigroup (ExtCarrier Q F) :=
    { mul := extMul mulFF mulFB mulBF hcT_le_good
      mul_assoc := extMul_assoc mulFF mulFB mulBF hbase_cT hcT_le_good }
  let ψ : B ⊕ F → ExtCarrier Q F := fun a ↦ extProj R_T (genEmb a)
  have hlift_ψ : ∀ U : FreeSemigroup (B ⊕ F),
      FreeSemigroup.lift ψ U = extProj R_T (evalRaw mulFF mulFB mulBF U) := fun U ↦ by
    induction U using FreeSemigroup.recOnMul with
    | ih1 a => rfl
    | ih2 a U' _ ih =>
      rw [map_mul, FreeSemigroup.lift_of, ih, evalRaw_of_mul]
      exact extMul_extProj mulFF mulFB mulBF hcT_le_good (genEmb a) (evalRaw mulFF mulFB mulBF U')
  have hψ_rel : ∀ U V, (U, V) ∈ R_S → FreeSemigroup.lift ψ U = FreeSemigroup.lift ψ V := by
    intro U V hUV
    rw [hlift_ψ, hlift_ψ, extProj_eq_iff]
    exact extRel_of_evalExt_eq ψ₀ (by rw [heval_evalRaw, heval_evalRaw, hDefS.lift_eq_of_mem hUV])
      fun z hz ↦ Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨(U, V), hUV, hz⟩))))
  let Ψ : S →ₙ* ExtCarrier Q F := hDefS.desc ψ hψ_rel
  let φ_Q : Q →ₙ* T := PresentedSemigroup.lift ψ₀ hRT_sound
  let inlHom : Q →ₙ* ExtCarrier Q F := ⟨ExtCarrier.inl, fun _ _ ↦ rfl⟩
  have hcomp_eq : Ψ.comp ((MulMemClass.subtype T).comp φ_Q) = inlHom :=
    PresentedSemigroup.ext fun b ↦ by
      change Ψ ((φ_Q (PresentedSemigroup.of R_T b)).val) = .inl (PresentedSemigroup.of R_T b)
      rw [PresentedSemigroup.lift_of]
      exact hDefS.desc_apply_theta ψ hψ_rel (.inl b)
  have hφ_inj : Function.Injective φ_Q := fun q₁ q₂ hq ↦
    ExtCarrier.inl.inj (show inlHom q₁ = inlHom q₂ by
      rw [← hcomp_eq]; exact congrArg Ψ (congrArg Subtype.val hq))
  exact (isFinitelyPresented_presentedSemigroup hRT_fin).of_mulEquiv
    (MulEquiv.ofBijective φ_Q ⟨hφ_inj, fun t ↦ let ⟨w, hw⟩ := hψ₀_surj t
      ⟨PresentedSemigroup.mk R_T w, hw⟩⟩)

/-- **Ruškuc's large-subsemigroup theorem for finite presentability (`Semigroup` form)**: if
`T : Subsemigroup S` has finite complement `(T : Set S)ᶜ`, then `S` is finitely presented if and
only if `T` is finitely presented. -/
theorem isFinitelyPresented_iff_subsemigroup_of_compl_finite {T : Subsemigroup S}
    (hFin : ((T : Set S)ᶜ).Finite) : IsFinitelyPresented S ↔ IsFinitelyPresented T :=
  ⟨fun hS ↦ hS.subsemigroup_of_compl_finite hFin,
   fun hT ↦ hT.of_subsemigroup_of_compl_finite hFin⟩

end DownwardFP
end Semigroup

namespace Subsemigroup
section LargeSubsemigroupEquiv
variable {S : Type u} [Semigroup S]

/-- **Ruškuc's large-subsemigroup theorem for finite presentability (`Subsemigroup` form)**: a
subsemigroup `T : Subsemigroup S` with finite complement `(T : Set S)ᶜ` is finitely presented as a
semigroup if and only if `S` is finitely presented. -/
theorem isFinitelyPresented_iff_of_compl_finite {T : Subsemigroup S}
    (hFin : ((T : Set S)ᶜ).Finite) :
    Semigroup.IsFinitelyPresented T ↔ Semigroup.IsFinitelyPresented S :=
  (Semigroup.isFinitelyPresented_iff_subsemigroup_of_compl_finite hFin).symm

/-! ### 4. Relative Cofinite Subsemigroup Pairs (`U ≤ V` with `(V \ U).Finite`) -/

private def comapSubtypeMulEquiv {U V : Subsemigroup S} (hUV : U ≤ V) :
    U.comap (MulMemClass.subtype V) ≃* U where
  toFun x := ⟨x.val.val, x.property⟩
  invFun y := ⟨⟨y.val, hUV y.property⟩, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma finite_compl_comap_of_sdiff_finite {U V : Subsemigroup S}
    (hFin : ((V : Set S) \ (U : Set S)).Finite) :
    (((U.comap (MulMemClass.subtype V) : Subsemigroup V) : Set V)ᶜ).Finite := by
  have : Finite ↥((V : Set S) \ (U : Set S)) := hFin.to_subtype
  let f : ↥(((U.comap (MulMemClass.subtype V) : Subsemigroup V) : Set V)ᶜ) →
      ↥((V : Set S) \ (U : Set S)) := fun x ↦ ⟨x.val.val, ⟨x.val.property, x.property⟩⟩
  have hf_inj : Function.Injective f := fun x₁ x₂ h ↦ by
    dsimp only [f] at h
    exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  have : Finite ↥(((U.comap (MulMemClass.subtype V) : Subsemigroup V) : Set V)ᶜ) :=
    Finite.of_injective f hf_inj
  exact Set.toFinite _

/-- Relative Ruškuc finite-generation theorem: if `U ≤ V` are subsemigroups of `S` such that
`((V : Set S) \ (U : Set S)).Finite`, then `U.FG ↔ V.FG`. -/
theorem fg_iff_of_le_of_sdiff_finite {U V : Subsemigroup S} (hUV : U ≤ V)
    (hFin : ((V : Set S) \ (U : Set S)).Finite) : U.FG ↔ V.FG := by
  rw [fg_def, fg_def, ← isMulFG_congr (comapSubtypeMulEquiv hUV)]
  exact fg_iff_isMulFG_of_compl_finite (finite_compl_comap_of_sdiff_finite hFin)

/-- Relative Ruškuc finite-presentability theorem: if `U ≤ V` are subsemigroups of `S` such that
`((V : Set S) \ (U : Set S)).Finite`, then
`Semigroup.IsFinitelyPresented U ↔ Semigroup.IsFinitelyPresented V`. -/
theorem isFinitelyPresented_iff_of_le_of_sdiff_finite {U V : Subsemigroup S} (hUV : U ≤ V)
    (hFin : ((V : Set S) \ (U : Set S)).Finite) :
    Semigroup.IsFinitelyPresented U ↔ Semigroup.IsFinitelyPresented V := by
  rw [← Semigroup.mulEquiv_isFinitelyPresented_iff (comapSubtypeMulEquiv hUV)]
  exact isFinitelyPresented_iff_of_compl_finite (finite_compl_comap_of_sdiff_finite hFin)

end LargeSubsemigroupEquiv
end Subsemigroup

/-! ### 5. Concrete Non-Commutative Witness and Hypothesis Sharpness (`FreeSemigroup Bool`) -/

namespace FreeSemigroup
section Witnesses

/-- The cofinite subsemigroup `{w : FreeSemigroup A | 2 ≤ w.length}` of words of length at least `2`
in `FreeSemigroup A`. -/
def wordsLengthGeTwo (A : Type u) : Subsemigroup (FreeSemigroup A) where
  carrier := {w : FreeSemigroup A | 2 ≤ w.length}
  mul_mem' {u v} (hu : 2 ≤ u.length) (hv : 2 ≤ v.length) := by
    change 2 ≤ (u * v).length; rw [FreeSemigroup.length_mul]; omega

lemma wordsLengthGeTwo_def (A : Type u) :
    (wordsLengthGeTwo A).carrier = {w : FreeSemigroup A | 2 ≤ w.length} := rfl

@[simp, grind =] theorem mem_wordsLengthGeTwo_iff {A : Type u} {w : FreeSemigroup A} :
    w ∈ wordsLengthGeTwo A ↔ 2 ≤ w.length := Iff.rfl

/-- The set-theoretic complement of `FreeSemigroup.wordsLengthGeTwo A` consists precisely of the
single-letter words `Set.range FreeSemigroup.of`. -/
theorem compl_wordsLengthGeTwo_eq_range_of (A : Type u) :
    ((wordsLengthGeTwo A : Set (FreeSemigroup A))ᶜ) = Set.range FreeSemigroup.of := by
  ext w
  simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_wordsLengthGeTwo_iff, Set.mem_range]
  rcases w with ⟨a, _ | ⟨b, tl⟩⟩
  · refine ⟨fun _ ↦ ⟨a, rfl⟩, fun _ h ↦ ?_⟩
    change 2 ≤ 1 at h; omega
  · refine ⟨fun h ↦ (h ?_).elim, fun ⟨c, hc⟩ ↦ ?_⟩
    · change 2 ≤ tl.length + 2; omega
    · have htl := congrArg FreeSemigroup.tail hc
      simp only at htl; cases htl

/-- When `A` is finite, `FreeSemigroup.wordsLengthGeTwo A` has finite complement in
`FreeSemigroup A`. -/
theorem finite_compl_wordsLengthGeTwo (A : Type u) [Finite A] :
    ((wordsLengthGeTwo A : Set (FreeSemigroup A))ᶜ).Finite := by
  rw [compl_wordsLengthGeTwo_eq_range_of]
  exact Set.finite_range FreeSemigroup.of

/-- For every finite alphabet `A`, the subsemigroup `FreeSemigroup.wordsLengthGeTwo A` is finitely
generated. -/
theorem fg_wordsLengthGeTwo (A : Type u) [Finite A] : (wordsLengthGeTwo A).FG := by
  have : IsMulFG (FreeSemigroup A) := (Semigroup.isFinitelyPresented_freeSemigroup A).isMulFG
  exact Subsemigroup.fg_of_isMulFG_of_compl_finite (finite_compl_wordsLengthGeTwo A)

/-- For every finite alphabet `A`, the subsemigroup `FreeSemigroup.wordsLengthGeTwo A` is finitely
presented as a semigroup. -/
theorem isFinitelyPresented_wordsLengthGeTwo (A : Type u) [Finite A] :
    Semigroup.IsFinitelyPresented (wordsLengthGeTwo A) :=
  (Subsemigroup.isFinitelyPresented_iff_of_compl_finite (finite_compl_wordsLengthGeTwo A)).mpr
    (Semigroup.isFinitelyPresented_freeSemigroup A)

/-- The subsemigroup `{w : FreeSemigroup Bool | w.lastLetter = false}` of words in
`FreeSemigroup Bool` ending in `false`. -/
def lastLetterFalseSubsemigroup : Subsemigroup (FreeSemigroup Bool) where
  carrier := {w : FreeSemigroup Bool | w.lastLetter = false}
  mul_mem' {u v} _ (hv : v.lastLetter = false) := by
    change (u * v).lastLetter = false; rw [FreeSemigroup.lastLetter_mul]; exact hv

lemma lastLetterFalseSubsemigroup_def :
    lastLetterFalseSubsemigroup.carrier = {w : FreeSemigroup Bool | w.lastLetter = false} := rfl

@[simp, grind =] theorem mem_lastLetterFalseSubsemigroup_iff {w : FreeSemigroup Bool} :
    w ∈ lastLetterFalseSubsemigroup ↔ w.lastLetter = false := Iff.rfl

private lemma false_mem_toList_of_lastLetter_false {u : FreeSemigroup Bool}
    (hu : u.lastLetter = false) : false ∈ u.toList := by
  rw [← hu, FreeSemigroup.lastLetter_eq_toList_getLast]
  exact List.getLast_mem u.toList_ne_nil

private def truePow : ℕ → FreeSemigroup Bool
  | 0 => FreeSemigroup.of true
  | n + 1 => FreeSemigroup.of true * truePow n

private lemma length_truePow : ∀ n : ℕ, (truePow n).length = n + 1
  | 0 => rfl
  | n + 1 => by
    change (FreeSemigroup.of true * truePow n).length = n + 2
    rw [FreeSemigroup.length_mul, FreeSemigroup.length_of, length_truePow n]
    omega

private lemma toList_truePow : ∀ n : ℕ, (truePow n).toList = List.replicate (n + 1) true
  | 0 => rfl
  | n + 1 => by
    change (FreeSemigroup.of true * truePow n).toList = List.replicate (n + 2) true
    rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, toList_truePow n, List.replicate_succ]
    rfl

/-- `FreeSemigroup.lastLetterFalseSubsemigroup` is not finitely generated, because words of the form
`(of true)^(M+1) * of false` have no prefix in `lastLetterFalseSubsemigroup` of length `≤ M`. -/
theorem not_fg_lastLetterFalseSubsemigroup : ¬ lastLetterFalseSubsemigroup.FG := by
  intro hfg
  obtain ⟨X, hX_cl, hX_fin⟩ := Subsemigroup.fg_iff.mp hfg
  obtain ⟨B, hB⟩ := (hX_fin.image FreeSemigroup.length).bddAbove
  let V : Subsemigroup (FreeSemigroup Bool) :=
    { carrier := {w | ∃ u ∈ lastLetterFalseSubsemigroup, u.length ≤ B ∧
        (w = u ∨ ∃ v : FreeSemigroup Bool, w = u * v)}
      mul_mem' {w₁ w₂} hw₁ _ := by
        rcases hw₁ with ⟨u, huU, huB, hEq | ⟨v, rfl⟩⟩
        · subst hEq; exact ⟨w₁, huU, huB, Or.inr ⟨w₂, rfl⟩⟩
        · exact ⟨u, huU, huB, Or.inr ⟨v * w₂, mul_assoc u v w₂⟩⟩ }
  have hXV : X ⊆ (V : Set (FreeSemigroup Bool)) := fun x hx ↦
    ⟨x, hX_cl ▸ Subsemigroup.subset_closure hx, hB ⟨x, hx, rfl⟩, Or.inl rfl⟩
  let wB : FreeSemigroup Bool := truePow B * FreeSemigroup.of false
  have hwB_len : wB.length = B + 2 := by
    change (truePow B * FreeSemigroup.of false).length = B + 2
    rw [FreeSemigroup.length_mul, length_truePow B, FreeSemigroup.length_of]
  have hwB_mem : wB ∈ lastLetterFalseSubsemigroup := by
    rw [mem_lastLetterFalseSubsemigroup_iff]
    change (truePow B * FreeSemigroup.of false).lastLetter = false
    rw [FreeSemigroup.lastLetter_mul, FreeSemigroup.lastLetter_of]
  obtain ⟨u, huU, huB, hEq | ⟨v, hEq⟩⟩ :=
    (Subsemigroup.closure_le (S := V)).mpr hXV (hX_cl.symm ▸ hwB_mem)
  · rw [← hEq, hwB_len] at huB; omega
  · have hfalse : false ∈ u.toList := false_mem_toList_of_lastLetter_false huU
    have hlist : List.replicate (B + 1) true ++ [false] = u.toList ++ v.toList := by
      have := congrArg FreeSemigroup.toList hEq
      rwa [FreeSemigroup.toList_mul, FreeSemigroup.toList_mul, toList_truePow,
        FreeSemigroup.toList_of] at this
    have hu_len : u.toList.length ≤ (List.replicate (B + 1) true).length := by
      rw [List.length_replicate, FreeSemigroup.length_toList]; omega
    have htake : u.toList = (List.replicate (B + 1) true).take u.toList.length := by
      have ht := congrArg (List.take u.toList.length) hlist
      rw [List.take_append_of_le_length hu_len, List.take_left] at ht
      exact ht.symm
    rw [htake, List.take_replicate] at hfalse
    simp at hfalse

end Witnesses
end FreeSemigroup

namespace Semigroup
section Benchmarks

/-- Concrete `[Nontrivial]`, infinite, non-commutative large subsemigroup witness in
`FreeSemigroup Bool`: `FreeSemigroup.wordsLengthGeTwo Bool` has complement
`{of true, of false}` of cardinality `2`, and is both finitely generated and finitely presented by
`Subsemigroup.isFinitelyPresented_iff_of_compl_finite`. -/
theorem nontrivial_infinite_noncomm_large_subsemigroup_witness :
    let T := FreeSemigroup.wordsLengthGeTwo Bool
    Nontrivial T ∧ Infinite T ∧ (∃ x y : T, x * y ≠ y * x) ∧
      ((T : Set (FreeSemigroup Bool))ᶜ).Finite ∧
      ((T : Set (FreeSemigroup Bool))ᶜ).ncard = 2 ∧
      T.FG ∧ IsFinitelyPresented T := by
  intro T
  let x : T := ⟨FreeSemigroup.of true * FreeSemigroup.of false, by
    rw [FreeSemigroup.mem_wordsLengthGeTwo_iff, FreeSemigroup.length_mul]; decide⟩
  let y : T := ⟨FreeSemigroup.of true * FreeSemigroup.of true, by
    rw [FreeSemigroup.mem_wordsLengthGeTwo_iff, FreeSemigroup.length_mul]; decide⟩
  have hnc : x * y ≠ y * x := fun h ↦ by
    have hlist : (x.val * y.val).toList = (y.val * x.val).toList :=
        congrArg (fun z : T ↦ z.val.toList) h
    simp only [x, y, FreeSemigroup.toList_mul, FreeSemigroup.toList_of] at hlist
    cases hlist
  have hnontriv : Nontrivial T := ⟨⟨x, y, fun h ↦ by
    have hlist : x.val.toList = y.val.toList := congrArg (fun z : T ↦ z.val.toList) h
    simp only [x, y, FreeSemigroup.toList_mul, FreeSemigroup.toList_of] at hlist
    cases hlist⟩⟩
  have hinf : Infinite T :=
    Infinite.of_injective
      (fun n : ℕ ↦ (⟨⟨true, List.replicate (n + 1) true⟩, by
        rw [FreeSemigroup.mem_wordsLengthGeTwo_iff, ← FreeSemigroup.length_toList,
          FreeSemigroup.toList_def, List.length_cons, List.length_replicate]; omega⟩ : T))
      fun m n h ↦ by
        have hlen := congrArg (fun z : T ↦ z.val.toList.length) h
        simp only [FreeSemigroup.toList_def, List.length_cons, List.length_replicate] at hlen
        omega
  have hcard : ((T : Set (FreeSemigroup Bool))ᶜ).ncard = 2 := by
    rw [FreeSemigroup.compl_wordsLengthGeTwo_eq_range_of,
      Set.ncard_range_of_injective (fun _ _ h ↦ by
        have hlist := congrArg FreeSemigroup.toList h
        simpa only [FreeSemigroup.toList_of, List.cons.injEq, and_true] using hlist),
      Nat.card_eq_fintype_card, Fintype.card_bool]
  exact ⟨hnontriv, hinf, ⟨x, y, hnc⟩, FreeSemigroup.finite_compl_wordsLengthGeTwo Bool, hcard,
    FreeSemigroup.fg_wordsLengthGeTwo Bool,
    FreeSemigroup.isFinitelyPresented_wordsLengthGeTwo Bool⟩

/-- Sharpness of the cofinite-complement hypothesis `((T : Set S)ᶜ).Finite`: the finitely presented
semigroup `FreeSemigroup Bool` contains a subsemigroup (`FreeSemigroup.lastLetterFalseSubsemigroup`)
that is neither finitely generated nor finitely presented. -/
theorem exists_subsemigroup_not_fg_not_isFinitelyPresented_of_isFinitelyPresented :
    ∃ (S : Type) (_ : Semigroup S) (T : Subsemigroup S),
      IsFinitelyPresented S ∧ ¬ T.FG ∧ ¬ IsFinitelyPresented T :=
  ⟨FreeSemigroup Bool, inferInstance, FreeSemigroup.lastLetterFalseSubsemigroup,
    isFinitelyPresented_freeSemigroup Bool,
    FreeSemigroup.not_fg_lastLetterFalseSubsemigroup,
    fun hfp ↦ FreeSemigroup.not_fg_lastLetterFalseSubsemigroup hfp.subsemigroup_fg⟩

end Benchmarks
end Semigroup
