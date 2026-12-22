module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticOMinimal

import PaperLib.Analysis.AnalyticOMinimality.AnalyticSelectBox
import PaperLib.Analysis.AnalyticOMinimality.AnalyticQE
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Piecewise `L^*`-Term Selection for `ℝ_{an, D, inv, (·)^{1/k}}`

Proves real-analytic witness selection over compact coordinate boxes
(`FirstOrder.Language.exists_fin_termMap_select_compactBox`) and deduces that every definable
function `f : (Fin k → ℝ) → ℝ` in `Real.anDivOMinimalStructure` is piecewise given by finitely
many `Real.anDivRootFamily`-term functions (`exists_fin_termFun_of_definableFun_anDiv`).

## Main declarations

- `FirstOrder.Language.exists_fin_termMap_select_compactBox`: finite `L^*`-term witness selection
  for basic analytic equality/inequality systems over compact boxes.
- `FirstOrder.Language.exists_fin_termFun_of_definableFun_anDiv`: every definable function in
  `Real.anDivOMinimalStructure` agrees pointwise on its domain with one of finitely many
  `Real.anDivRootFamily`-term functions.
-/

@[expose] public section

open Filter Topology

namespace FirstOrder.Language

private lemma selectHyp_face {m k p q : ℕ}
    (ih : SelectHyp m)
    {aX bX : Fin k → ℝ} {aY bY : Fin (m + 1) → ℝ}
    {f : Fin p → (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
    {g : Fin q → (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY))
    (hg : ∀ j, AnalyticOnNhd ℝ (g j) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY))
    (r : Fin (m + 1)) (c : ℝ) :
    ∃ (R : ℕ) (τ : Fin R → (Fin k → ℝ) → (Fin (m + 1) → ℝ)),
      (∀ idx j, IsTermFun Real.anDivRootFamily (fun x ↦ τ idx x j)) ∧
      ∀ x ∈ Real.compactBox aX bX,
        (∃ y ∈ Real.compactBox aY bY, y r = c ∧ (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))) →
        ∃ idx : Fin R, τ idx x ∈ Real.compactBox aY bY ∧
          (∀ i, f i (x, τ idx x) = 0) ∧ (∀ j, 0 < g j (x, τ idx x)) := by
  by_cases hc : aY r ≤ c ∧ c ≤ bY r
  · let aY' : Fin m → ℝ := fun i ↦ aY (r.succAbove i)
    let bY' : Fin m → ℝ := fun i ↦ bY (r.succAbove i)
    let ins : (Fin m → ℝ) → (Fin (m + 1) → ℝ) := r.insertNth (α := fun _ ↦ ℝ) c
    have hins_maps : Set.MapsTo ins (Real.compactBox aY' bY') (Real.compactBox aY bY) := by
      intro u hu
      rw [Real.mem_compactBox_iff]
      intro i
      by_cases hi : i = r
      · subst hi; simpa [ins] using hc
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simpa [ins, aY', bY'] using (Real.mem_compactBox_iff.mp hu) j
    have hins_snd : ∀ (x : Fin k → ℝ) (u : Fin m → ℝ),
        AnalyticAt ℝ
          (fun pt : (Fin k → ℝ) × (Fin m → ℝ) ↦ ins pt.2) (x, u) := fun x u ↦
      analyticAt_pi_iff.mpr fun i ↦ by
        by_cases hi : i = r
        · subst hi; simpa [ins] using analyticAt_const
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          convert ((ContinuousLinearMap.proj (R := ℝ) j).comp
            (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin m → ℝ))).analyticAt (x, u) using 1
          ext pt; simp
    let f' : Fin p → (Fin k → ℝ) × (Fin m → ℝ) → ℝ := fun i pt ↦ f i (pt.1, ins pt.2)
    let g' : Fin q → (Fin k → ℝ) × (Fin m → ℝ) → ℝ := fun j pt ↦ g j (pt.1, ins pt.2)
    have hf' : ∀ i, AnalyticOnNhd ℝ (f' i)
        (Real.compactBox aX bX ×ˢ Real.compactBox aY' bY') := fun i ⟨x, u⟩ ⟨hx, hu⟩ ↦
      (hf i (x, ins u) ⟨hx, hins_maps hu⟩).comp
        (f := fun pt : (Fin k → ℝ) × (Fin m → ℝ) ↦ (pt.1, ins pt.2))
        (analyticAt_fst.prod (hins_snd x u))
    have hg' : ∀ j, AnalyticOnNhd ℝ (g' j)
        (Real.compactBox aX bX ×ˢ Real.compactBox aY' bY') := fun j ⟨x, u⟩ ⟨hx, hu⟩ ↦
      (hg j (x, ins u) ⟨hx, hins_maps hu⟩).comp
        (f := fun pt : (Fin k → ℝ) × (Fin m → ℝ) ↦ (pt.1, ins pt.2))
        (analyticAt_fst.prod (hins_snd x u))
    obtain ⟨R, τ', hτ'_term, hτ'_cov⟩ := ih k p q aX bX aY' bY' f' g' hf' hg'
    refine ⟨R, fun idx x ↦ ins (τ' idx x), fun idx i ↦ ?_, ?_⟩
    · by_cases hi : i = r
      · subst hi; simpa [ins] using IsTermFun.const c
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simpa [ins] using hτ'_term idx j
    · rintro x hx ⟨y, hy, hyr, hfy, hgy⟩
      have hyeq : ins (r.removeNth y) = y := by
        dsimp only [ins]; rw [← hyr, Fin.insertNth_self_removeNth]
      have hrem_mem : r.removeNth y ∈ Real.compactBox aY' bY' :=
        Real.mem_compactBox_iff.mpr fun j ↦ by
          simpa [aY', bY', Fin.removeNth] using (Real.mem_compactBox_iff.mp hy) (r.succAbove j)
      obtain ⟨idx, hidx_mem, hidx_f, hidx_g⟩ := hτ'_cov x hx
        ⟨r.removeNth y, hrem_mem, fun i ↦ by simpa [f', hyeq] using hfy i,
          fun j ↦ by simpa [g', hyeq] using hgy j⟩
      exact ⟨idx, hins_maps hidx_mem, hidx_f, hidx_g⟩
  · refine ⟨0, Fin.elim0, fun idx ↦ Fin.elim0 idx, fun _ _ ⟨y, hy, hyr, _, _⟩ ↦ ?_⟩
    exact (hc (hyr ▸ (Real.mem_compactBox_iff.mp hy) r)).elim

/-- **Step `p = 0`**: witness selection for a pure strict inequality system `∀ j, 0 < g_j(x, y)`. -/
private lemma selectHyp_step_zero_eq {m k q : ℕ}
    (ih : SelectHyp m)
    {aX bX : Fin k → ℝ} {aY bY : Fin (m + 1) → ℝ}
    {g : Fin q → (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
    (hg : ∀ j, AnalyticOnNhd ℝ (g j) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY)) :
    ∃ (R : ℕ) (τ : Fin R → (Fin k → ℝ) → (Fin (m + 1) → ℝ)),
      (∀ r j, IsTermFun Real.anDivRootFamily (fun x ↦ τ r x j)) ∧
      ∀ x ∈ Real.compactBox aX bX,
        (∃ y ∈ Real.compactBox aY bY, ∀ j : Fin q, 0 < g j (x, y)) →
        ∃ r : Fin R, τ r x ∈ Real.compactBox aY bY ∧ ∀ j : Fin q, 0 < g j (x, τ r x) := by
  let X := Real.compactBox aX bX
  let Y := Real.compactBox aY bY
  let G : (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ := fun pt ↦ ∏ j : Fin q, g j pt
  have hG_an : AnalyticOnNhd ℝ G (X ×ˢ Y) := fun pt hpt ↦
    Finset.analyticAt_fun_prod Finset.univ fun j _ ↦ hg j pt hpt
  let v0 : (Fin k → ℝ) × (Fin (m + 1) → ℝ) := (0, Pi.single (0 : Fin (m + 1)) (1 : ℝ))
  let F : (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ := fun pt ↦ fderiv ℝ G pt v0
  have hF_an : AnalyticOnNhd ℝ F (X ×ˢ Y) := fun pt hpt ↦
    ((ContinuousLinearMap.apply ℝ ℝ v0).analyticAt _).comp (hG_an pt hpt).fderiv
  have hderiv_G : ∀ (x : Fin k → ℝ) (y : Fin (m + 1) → ℝ) (t : ℝ),
      (x, Function.update y 0 t) ∈ X ×ˢ Y →
      HasDerivAt (fun s : ℝ ↦ G (x, Function.update y 0 s))
        (F (x, Function.update y 0 t)) t := by
    intro x y t hmem
    have hupd : HasDerivAt (fun s : ℝ ↦ (x, Function.update y 0 s)) v0 t := by
      have heq : (fun s : ℝ ↦ (x, Function.update y 0 s)) =
          fun s : ℝ ↦ (x, Function.update y 0 0) + s • v0 := by
        ext s i
        · simp [v0]
        · by_cases hi : i = 0
          · subst hi; simp [v0]
          · simp [v0, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
      rw [heq]
      simpa using ((hasDerivAt_id t).smul_const v0).const_add (x, Function.update y 0 0)
    exact (hG_an _ hmem).differentiableAt.hasFDerivAt.comp_hasDerivAt t hupd
  let f0 : Fin 0 → (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ := Fin.elim0
  have hf0 : ∀ i : Fin 0, AnalyticOnNhd ℝ (f0 i) (X ×ˢ Y) := fun i ↦ Fin.elim0 i
  choose Ux Uy aX₁ bX₁ aY₁ bY₁ M A Rnz τnz hUx hUy hxU hyU hX₁sub hY₁sub hUxsub hUysub
    hAzero hτnz_term hτnz_cov using fun pt : X ×ˢ Y ↦
      exists_local_noetherian_select ih hF_an hf0 hg pt.property.1 pt.property.2
  have hcomp : IsCompact (X ×ˢ Y) :=
    (isCompact_compactBox aX bX).prod (isCompact_compactBox aY bY)
  obtain ⟨Sfin, hSfin⟩ := hcomp.elim_finite_subcover
    (fun pt : X ×ˢ Y ↦ Ux pt ×ˢ Uy pt) (fun pt ↦ (hUx pt).prod (hUy pt))
    (fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨hxU ⟨p, hp⟩, hyU ⟨p, hp⟩⟩⟩)
  let Qtarget : (Fin k → ℝ) → (Fin (m + 1) → ℝ) → Prop :=
    fun x y ↦ y ∈ Y ∧ ∀ j : Fin q, 0 < g j (x, y)
  have hBdry : ∃ (R : ℕ) (τ : Fin R → (Fin k → ℝ) → (Fin (m + 1) → ℝ)),
      (∀ r j, IsTermFun Real.anDivRootFamily (fun x ↦ τ r x j)) ∧
      ∀ x, (∃ r : Fin (m + 1),
          (x ∈ X ∧ ∃ y ∈ Y, y r = aY r ∧ ∀ j, 0 < g j (x, y)) ∨
          (x ∈ X ∧ ∃ y ∈ Y, y r = bY r ∧ ∀ j, 0 < g j (x, y))) →
        ∃ idx, Qtarget x (τ idx x) :=
    exists_fin_termMap_iUnion fun r ↦
      exists_fin_termMap_concat
        (by
          obtain ⟨R, τ, hτt, hτc⟩ := selectHyp_face ih hf0 hg r (aY r)
          exact ⟨R, τ, hτt, fun x ⟨hx, y, hy, hyr, hgy⟩ ↦
            let ⟨idx, h1, _, h3⟩ := hτc x hx ⟨y, hy, hyr, fun i ↦ Fin.elim0 i, hgy⟩
            ⟨idx, h1, h3⟩⟩)
        (by
          obtain ⟨R, τ, hτt, hτc⟩ := selectHyp_face ih hf0 hg r (bY r)
          exact ⟨R, τ, hτt, fun x ⟨hx, y, hy, hyr, hgy⟩ ↦
            let ⟨idx, h1, _, h3⟩ := hτc x hx ⟨y, hy, hyr, fun i ↦ Fin.elim0 i, hgy⟩
            ⟨idx, h1, h3⟩⟩)
  have hNz : ∃ (R : ℕ) (τ : Fin R → (Fin k → ℝ) → (Fin (m + 1) → ℝ)),
      (∀ r j, IsTermFun Real.anDivRootFamily (fun x ↦ τ r x j)) ∧
      ∀ x, (∃ pt ∈ Sfin, x ∈ Real.compactBox (aX₁ pt) (bX₁ pt) ∧
          (∃ α : Fin (M pt), A pt α x ≠ 0) ∧
          ∃ y ∈ Real.compactBox (aY₁ pt) (bY₁ pt), F (x, y) = 0 ∧ ∀ j, 0 < g j (x, y)) →
        ∃ idx, Qtarget x (τ idx x) :=
    exists_fin_termMap_biUnion Sfin fun pt _ ↦
      ⟨Rnz pt, τnz pt, hτnz_term pt, fun x ⟨hx₁, hAnz, y, hy₁, hF0, hgy⟩ ↦
        let ⟨idx, h1, _, _, h4⟩ := hτnz_cov pt x hx₁ hAnz
          ⟨y, hy₁, hF0, fun i ↦ Fin.elim0 i, hgy⟩
        ⟨idx, hY₁sub pt h1, h4⟩⟩
  have hFace : ∃ (R : ℕ) (τ : Fin R → (Fin k → ℝ) → (Fin (m + 1) → ℝ)),
      (∀ r j, IsTermFun Real.anDivRootFamily (fun x ↦ τ r x j)) ∧
      ∀ x, (∃ pt ∈ Sfin, x ∈ Real.compactBox (aX₁ pt) (bX₁ pt) ∧
          ∃ y ∈ Real.compactBox (aY₁ pt) (bY₁ pt),
            y 0 = aY₁ pt 0 ∧ ∀ j, 0 < g j (x, y)) →
        ∃ idx, Qtarget x (τ idx x) :=
    exists_fin_termMap_biUnion Sfin fun pt _ ↦ by
      obtain ⟨R, τ, hτt, hτc⟩ := selectHyp_face ih (f := f0) (fun i ↦ Fin.elim0 i)
        (fun j ↦ (hg j).mono (Set.prod_mono (hX₁sub pt) (hY₁sub pt))) 0 (aY₁ pt 0)
      exact ⟨R, τ, hτt, fun x ⟨hx₁, y, hy₁, hy0, hgy⟩ ↦
        let ⟨idx, h1, _, h3⟩ := hτc x hx₁ ⟨y, hy₁, hy0, fun i ↦ Fin.elim0 i, hgy⟩
        ⟨idx, hY₁sub pt h1, h3⟩⟩
  obtain ⟨R, τ, hτ_term, hτ_cov⟩ :=
    exists_fin_termMap_concat (exists_fin_termMap_concat hBdry hNz) hFace
  refine ⟨R, τ, hτ_term, fun x hx ⟨y₁, hy₁, hgy₁⟩ ↦ hτ_cov x ?_⟩
  let K : Set (Fin (m + 1) → ℝ) := {y ∈ Y | ∀ j : Fin q, 0 ≤ g j (x, y)}
  have hK_closed : IsClosed K := by
    have hY_cl : IsClosed Y := (isCompact_compactBox aY bY).isClosed
    by_cases hq0 : q = 0
    · subst hq0
      have hKY : K = Y := by ext y; simp [K]
      exact hKY ▸ hY_cl
    · have hcont_g : ∀ j : Fin q, ContinuousOn (fun y ↦ g j (x, y)) Y := fun j y hy ↦
        ((hg j (x, y) ⟨hx, hy⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt
          |>.continuousWithinAt
      have heq : K = ⋂ j : Fin q, (Y ∩ (fun y ↦ g j (x, y)) ⁻¹' Set.Ici 0) := by
        ext y
        simp only [K, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff,
          Set.mem_preimage, Set.mem_Ici]
        let j0 : Fin q := ⟨0, Nat.pos_of_ne_zero hq0⟩
        exact ⟨fun ⟨hy, h⟩ j ↦ ⟨hy, h j⟩, fun h ↦ ⟨(h j0).1, fun j ↦ (h j).2⟩⟩
      rw [heq]
      exact isClosed_iInter fun j ↦
        (hcont_g j).preimage_isClosed_of_isClosed hY_cl isClosed_Ici
  have hK_comp : IsCompact K :=
    (isCompact_compactBox aY bY).of_isClosed_subset hK_closed fun _ hy ↦ hy.1
  have hy₁K : y₁ ∈ K := ⟨hy₁, fun j ↦ (hgy₁ j).le⟩
  have hG_cont : ContinuousOn (fun y ↦ G (x, y)) K := fun y hy ↦
    ((hG_an (x, y) ⟨hx, hy.1⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt
      |>.continuousWithinAt
  obtain ⟨y', hy'K, hy'max⟩ := hK_comp.exists_isMaxOn ⟨y₁, hy₁K⟩ hG_cont
  have hG_pos : 0 < G (x, y') :=
    lt_of_lt_of_le (Finset.prod_pos fun j _ ↦ hgy₁ j) (hy'max hy₁K)
  have hgy'_pos : ∀ j : Fin q, 0 < g j (x, y') := fun j ↦ by
    refine lt_of_le_of_ne (hy'K.2 j) fun h0 ↦ ?_
    have hG0 : G (x, y') = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0.symm
    linarith
  by_cases hbdry : ∃ r : Fin (m + 1), y' r = aY r ∨ y' r = bY r
  · rcases hbdry with ⟨r, hr | hr⟩
    · exact Or.inl (Or.inl ⟨r, Or.inl ⟨hx, y', hy'K.1, hr, hgy'_pos⟩⟩)
    · exact Or.inl (Or.inl ⟨r, Or.inr ⟨hx, y', hy'K.1, hr, hgy'_pos⟩⟩)
  · push Not at hbdry
    have hy'_int : ∀ r : Fin (m + 1), aY r < y' r ∧ y' r < bY r := fun r ↦
      ⟨lt_of_le_of_ne ((Real.mem_compactBox_iff.mp hy'K.1) r).1 (hbdry r).1.symm,
       lt_of_le_of_ne ((Real.mem_compactBox_iff.mp hy'K.1) r).2 (hbdry r).2⟩
    have hK_nhds : K ∈ 𝓝 y' := by
      have hY_nhds : Y ∈ 𝓝 y' :=
        Filter.mem_of_superset
          ((isOpen_wOpenBox aY bY).mem_nhds fun r _ ↦ hy'_int r)
          (openBox_subset_compactBox aY bY)
      have hg_nhds : ∀ᶠ y in 𝓝 y', ∀ j : Fin q, 0 < g j (x, y) :=
        eventually_all.mpr fun j ↦
          Filter.Tendsto.eventually
            ((hg j (x, y') ⟨hx, hy'K.1⟩).comp
              (analyticAt_const.prod analyticAt_id)).continuousAt
            (Ioi_mem_nhds (hgy'_pos j))
      filter_upwards [hY_nhds, hg_nhds] with y hyY hgy
      exact ⟨hyY, fun j ↦ (hgy j).le⟩
    have hlocmax : IsLocalMax (fun t : ℝ ↦ G (x, Function.update y' 0 t)) (y' 0) := by
      have hcont_upd : ContinuousAt (fun t : ℝ ↦ Function.update y' 0 t) (y' 0) := by
        have heq : (fun t : ℝ ↦ Function.update y' 0 t) =
            fun t : ℝ ↦
              Function.update y' 0 0 + t • Pi.single (0 : Fin (m + 1)) (1 : ℝ) := by
          ext t i
          by_cases hi : i = 0
          · subst hi; simp
          · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
        rw [heq]; fun_prop
      have hmem_nhds : ∀ᶠ t in 𝓝 (y' 0), Function.update y' 0 t ∈ K := by
        have h0 : Function.update y' 0 (y' 0) = y' := Function.update_eq_self 0 y'
        exact hcont_upd.preimage_mem_nhds (h0.symm ▸ hK_nhds)
      filter_upwards [hmem_nhds] with t ht
      simpa [Function.update_eq_self] using hy'max ht
    have hF_zero : F (x, y') = 0 := by
      have hd0 := hderiv_G x y' (y' 0) (by simpa [Function.update_eq_self] using ⟨hx, hy'K.1⟩)
      have hEq0 : Function.update y' 0 (y' 0) = y' := Function.update_eq_self 0 y'
      rw [hEq0] at hd0
      rw [← hd0.deriv, hlocmax.deriv_eq_zero]
    have hcov := hSfin (show (x, y') ∈ X ×ˢ Y from ⟨hx, hy'K.1⟩)
    simp only [Set.mem_iUnion] at hcov
    rcases hcov with ⟨pt, hptS, hxyU⟩
    have hx₁ : x ∈ Real.compactBox (aX₁ pt) (bX₁ pt) := hUxsub pt ⟨hxyU.1, hx⟩
    have hy₁' : y' ∈ Real.compactBox (aY₁ pt) (bY₁ pt) := hUysub pt ⟨hxyU.2, hy'K.1⟩
    by_cases hAnz : ∃ α : Fin (M pt), A pt α x ≠ 0
    · exact Or.inl (Or.inr ⟨pt, hptS, hx₁, hAnz, y', hy₁', hF_zero, hgy'_pos⟩)
    · push Not at hAnz
      let a0 := aY₁ pt 0
      have ha0_le : a0 ≤ y' 0 := ((Real.mem_compactBox_iff.mp hy₁') 0).1
      have hseg_mem : ∀ t ∈ Set.Icc a0 (y' 0),
          Function.update y' 0 t ∈ Real.compactBox (aY₁ pt) (bY₁ pt) := by
        intro t ht
        rw [Real.mem_compactBox_iff]
        intro r
        by_cases hr : r = 0
        · subst hr
          simp only [Function.update_self]
          exact ⟨ht.1, ht.2.trans ((Real.mem_compactBox_iff.mp hy₁') 0).2⟩
        · rw [Function.update_of_ne hr]
          exact (Real.mem_compactBox_iff.mp hy₁') r
      have hG_const : ∀ t ∈ Set.Icc a0 (y' 0),
          G (x, Function.update y' 0 t) = G (x, y') := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · simp [Function.update_eq_self]
        · have hcont_seg : ContinuousOn (fun s ↦ G (x, Function.update y' 0 s))
              (Set.Icc t (y' 0)) := fun s hs ↦
            (hderiv_G x y' s
              ⟨hx, hY₁sub pt (hseg_mem s ⟨ht.1.trans hs.1, hs.2⟩)⟩).continuousAt
              |>.continuousWithinAt
          have hdiff_seg : DifferentiableOn ℝ (fun s ↦ G (x, Function.update y' 0 s))
              (Set.Ioo t (y' 0)) := fun s hs ↦
            (hderiv_G x y' s
              ⟨hx, hY₁sub pt
                (hseg_mem s ⟨ht.1.trans hs.1.le, hs.2.le⟩)⟩).differentiableAt
              |>.differentiableWithinAt
          obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope _ hlt hcont_seg hdiff_seg
          have hmem_c := hseg_mem c ⟨ht.1.trans hc.1.le, hc.2.le⟩
          have hderiv_c : deriv (fun s ↦ G (x, Function.update y' 0 s)) c = 0 := by
            rw [(hderiv_G x y' c ⟨hx, hY₁sub pt hmem_c⟩).deriv]
            exact hAzero pt x hx₁ hAnz _ hmem_c
          rw [hderiv_c] at hslope
          have hnum : G (x, Function.update y' 0 (y' 0)) -
              G (x, Function.update y' 0 t) = 0 :=
            (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
          rw [Function.update_eq_self] at hnum
          linarith
      have hga0_pos : ∀ j : Fin q, 0 < g j (x, Function.update y' 0 a0) := by
        intro j
        by_contra hle
        push Not at hle
        have hcont_gj : ContinuousOn (fun s ↦ g j (x, Function.update y' 0 s))
            (Set.Icc a0 (y' 0)) := fun s hs ↦ by
          have hmem := hY₁sub pt (hseg_mem s hs)
          have hupd_c : ContinuousAt (fun r : ℝ ↦ (x, Function.update y' 0 r)) s := by
            have heq : (fun r : ℝ ↦ (x, Function.update y' 0 r)) =
                fun r : ℝ ↦ (x, Function.update y' 0 0) + r • v0 := by
              ext r i
              · simp [v0]
              · by_cases hi : i = 0
                · subst hi; simp [v0]
                · simp [v0, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
            rw [heq]; fun_prop
          exact ((hg j _ ⟨hx, hmem⟩).continuousAt.comp hupd_c).continuousWithinAt
        have h0_mem : (0 : ℝ) ∈ Set.Icc (g j (x, Function.update y' 0 a0))
            (g j (x, Function.update y' 0 (y' 0))) := by
          rw [Function.update_eq_self]; exact ⟨hle, (hgy'_pos j).le⟩
        obtain ⟨t₀, ht₀, hgt₀⟩ := intermediate_value_Icc ha0_le hcont_gj h0_mem
        have hG0 : G (x, Function.update y' 0 t₀) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) hgt₀
        linarith [hG_const t₀ ht₀]
      exact Or.inr ⟨pt, hptS, hx₁, Function.update y' 0 a0,
        hseg_mem a0 ⟨le_rfl, ha0_le⟩, Function.update_self 0 a0 y', hga0_pos⟩

private theorem selectHyp_all : ∀ m : ℕ, SelectHyp m
  | 0 => selectHyp_zero
  | m + 1 => by
    have ih := selectHyp_all m
    intro k p q aX bX aY bY f g hf hg
    let X := Real.compactBox aX bX
    let Y := Real.compactBox aY bY
    let F : (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ := fun pt ↦ ∑ i : Fin p, (f i pt) ^ 2
    have hF_an : AnalyticOnNhd ℝ F (X ×ˢ Y) := fun pt hpt ↦
      Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ (hf i pt hpt).pow 2
    have hF_iff : ∀ x y, F (x, y) = 0 ↔ ∀ i : Fin p, f i (x, y) = 0 := fun x y ↦ by
      dsimp only [F]
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
      simp
    let f0 : Fin 0 → (Fin k → ℝ) × (Fin (m + 1) → ℝ) → ℝ := Fin.elim0
    have hf0 : ∀ i : Fin 0, AnalyticOnNhd ℝ (f0 i) (X ×ˢ Y) := fun i ↦ Fin.elim0 i
    choose Ux Uy aX₁ bX₁ aY₁ bY₁ M A Rnz τnz hUx hUy hxU hyU hX₁sub hY₁sub hUxsub hUysub
      hAzero hτnz_term hτnz_cov using fun pt : X ×ˢ Y ↦
        exists_local_noetherian_select ih hF_an hf0 hg pt.property.1 pt.property.2
    have hcomp : IsCompact (X ×ˢ Y) :=
      (isCompact_compactBox aX bX).prod (isCompact_compactBox aY bY)
    obtain ⟨Sfin, hSfin⟩ := hcomp.elim_finite_subcover
      (fun pt : X ×ˢ Y ↦ Ux pt ×ˢ Uy pt) (fun pt ↦ (hUx pt).prod (hUy pt))
      (fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨hxU ⟨p, hp⟩, hyU ⟨p, hp⟩⟩⟩)
    let Qtarget : (Fin k → ℝ) → (Fin (m + 1) → ℝ) → Prop :=
      fun x y ↦ y ∈ Y ∧ (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))
    have hNz : ∃ (R : ℕ) (τ : Fin R → (Fin k → ℝ) → (Fin (m + 1) → ℝ)),
        (∀ r j, IsTermFun Real.anDivRootFamily (fun x ↦ τ r x j)) ∧
        ∀ x, (∃ pt ∈ Sfin, x ∈ Real.compactBox (aX₁ pt) (bX₁ pt) ∧
            (∃ α : Fin (M pt), A pt α x ≠ 0) ∧
            ∃ y ∈ Real.compactBox (aY₁ pt) (bY₁ pt), F (x, y) = 0 ∧ ∀ j, 0 < g j (x, y)) →
          ∃ idx, Qtarget x (τ idx x) :=
      exists_fin_termMap_biUnion Sfin fun pt _ ↦
        ⟨Rnz pt, τnz pt, hτnz_term pt, fun x ⟨hx₁, hAnz, y, hy₁, hF0, hgy⟩ ↦
          let ⟨idx, h1, h2, _, h4⟩ := hτnz_cov pt x hx₁ hAnz
            ⟨y, hy₁, hF0, fun i ↦ Fin.elim0 i, hgy⟩
          ⟨idx, hY₁sub pt h1, (hF_iff x _).mp h2, h4⟩⟩
    have hZero : ∃ (R : ℕ) (τ : Fin R → (Fin k → ℝ) → (Fin (m + 1) → ℝ)),
        (∀ r j, IsTermFun Real.anDivRootFamily (fun x ↦ τ r x j)) ∧
        ∀ x, (∃ pt ∈ Sfin, x ∈ Real.compactBox (aX₁ pt) (bX₁ pt) ∧
            (∀ α : Fin (M pt), A pt α x = 0) ∧
            ∃ y ∈ Real.compactBox (aY₁ pt) (bY₁ pt), ∀ j, 0 < g j (x, y)) →
          ∃ idx, Qtarget x (τ idx x) :=
      exists_fin_termMap_biUnion Sfin fun pt _ ↦ by
        obtain ⟨R, τ, hτt, hτc⟩ := selectHyp_step_zero_eq ih
          (fun j ↦ (hg j).mono (Set.prod_mono (hX₁sub pt) (hY₁sub pt)))
        exact ⟨R, τ, hτt, fun x ⟨hx₁, hA0, hy⟩ ↦
          let ⟨idx, h1, h2⟩ := hτc x hx₁ hy
          ⟨idx, hY₁sub pt h1, (hF_iff x _).mp (hAzero pt x hx₁ hA0 _ h1), h2⟩⟩
    obtain ⟨R, τ, hτ_term, hτ_cov⟩ := exists_fin_termMap_concat hNz hZero
    refine ⟨R, τ, hτ_term, fun x hx ⟨y, hy, hfy, hgy⟩ ↦ hτ_cov x ?_⟩
    have hcov := hSfin (show (x, y) ∈ X ×ˢ Y from ⟨hx, hy⟩)
    simp only [Set.mem_iUnion] at hcov
    rcases hcov with ⟨pt, hptS, hxyU⟩
    have hx₁ : x ∈ Real.compactBox (aX₁ pt) (bX₁ pt) := hUxsub pt ⟨hxyU.1, hx⟩
    have hy₁ : y ∈ Real.compactBox (aY₁ pt) (bY₁ pt) := hUysub pt ⟨hxyU.2, hy⟩
    by_cases hAnz : ∃ α : Fin (M pt), A pt α x ≠ 0
    · exact Or.inl ⟨pt, hptS, hx₁, hAnz, y, hy₁, (hF_iff x y).mpr hfy, hgy⟩
    · push Not at hAnz
      exact Or.inr ⟨pt, hptS, hx₁, hAnz, y, hy₁, hgy⟩

/-- **Analytic Witness Selection Over Compact Boxes**: every basic real-analytic equality and
strict-inequality system over `X ×ˢ Y` admits a finite family of `Real.anDivRootFamily`-term maps
selecting a valid witness `y ∈ Y` whenever one exists. -/
theorem exists_fin_termMap_select_compactBox {k m p q : ℕ}
    {aX bX : Fin k → ℝ} {aY bY : Fin m → ℝ}
    {f : Fin p → (Fin k → ℝ) × (Fin m → ℝ) → ℝ}
    {g : Fin q → (Fin k → ℝ) × (Fin m → ℝ) → ℝ}
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY))
    (hg : ∀ j, AnalyticOnNhd ℝ (g j) (Real.compactBox aX bX ×ˢ Real.compactBox aY bY)) :
    ∃ (R : ℕ) (τ : Fin R → (Fin k → ℝ) → (Fin m → ℝ)),
      (∀ r j, IsTermFun Real.anDivRootFamily (fun x ↦ τ r x j)) ∧
      ∀ x ∈ Real.compactBox aX bX,
        (∃ y ∈ Real.compactBox aY bY, (∀ i, f i (x, y) = 0) ∧ (∀ j, 0 < g j (x, y))) →
        ∃ r : Fin R, τ r x ∈ Real.compactBox aY bY ∧
          (∀ i, f i (x, τ r x) = 0) ∧ (∀ j, 0 < g j (x, τ r x)) :=
  selectHyp_all m k p q aX bX aY bY f g hf hg

/-! ### 3. Piecewise `L^*`-Term Representation of Definable Functions -/

/-- **Piecewise `L^*`-Term Theorem for `ℝ_{an, D, inv, (·)^{1/k}}`**: every function definable in
`Real.anDivOMinimalStructure` agrees at every point of its domain with one of finitely many
`Real.anDivRootFamily`-term functions. -/
theorem exists_fin_termFun_of_definableFun_anDiv {k : ℕ} {U : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → ℝ} (hf : Real.anDivOMinimalStructure.IsDefinableFun U f) :
    ∃ (R : ℕ) (τ : Fin R → (Fin k → ℝ) → ℝ),
      (∀ r, IsTermFun Real.anDivRootFamily (τ r)) ∧
      ∀ x ∈ U, ∃ r : Fin R, f x = τ r x := by
  let G : Set (Fin (k + 1) → ℝ) :=
    {z : Fin (k + 1) → ℝ | Fin.init z ∈ U ∧ z (Fin.last k) = f (Fin.init z)}
  have hG_qf : IsQFDefinableIn Real.anDivFamily G :=
    Real.anDivOMinimalStructure_isDefinable_iff_isQFDefinableIn_anDivFamily.mp
      (Real.OMinimalStructure.isDefinableFun_iff.mp hf)
  obtain ⟨L, p, q, f₁, f₂, g₁, g₂, hf_term, hg_term, hG_eq⟩ :=
    exists_basicQFForm_union_of_isQFDefinableIn hG_qf
  -- Helper: select `t` from a single basic QF disjunct `C l ⊆ G`.
  have hDisj : ∀ l : Fin L,
      ∃ (Rl : ℕ) (τl : Fin Rl → (Fin k → ℝ) → (Fin 1 → ℝ)),
        (∀ r j, IsTermFun Real.anDivRootFamily (fun x ↦ τl r x j)) ∧
        ∀ x, (x ∈ U ∧
            (∀ i : Fin (p l), f₁ l i (Fin.snoc x (f x)) = f₂ l i (Fin.snoc x (f x))) ∧
            (∀ j : Fin (q l), g₁ l j (Fin.snoc x (f x)) < g₂ l j (Fin.snoc x (f x)))) →
          ∃ r : Fin Rl, τl r x 0 = f x := by
    intro l
    let τall : Fin ((p l + p l) + (q l + q l)) → (Fin (k + 1) → ℝ) → ℝ :=
      Fin.append (Fin.append (f₁ l) (f₂ l)) (Fin.append (g₁ l) (g₂ l))
    have hτall : ∀ idx, ProjRep (n := k) (m := 1) (τall idx) := fun idx ↦ by
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
      · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a
        · simp only [τall, Fin.append_left]
          exact projRep_of_isTermFun_anDivRootFamily
            ((hf_term l i).1.mono Real.anDivFamily_subset_anDivRootFamily)
        · simp only [τall, Fin.append_left, Fin.append_right]
          exact projRep_of_isTermFun_anDivRootFamily
            ((hf_term l i).2.mono Real.anDivFamily_subset_anDivRootFamily)
      · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b
        · simp only [τall, Fin.append_right, Fin.append_left]
          exact projRep_of_isTermFun_anDivRootFamily
            ((hg_term l j).1.mono Real.anDivFamily_subset_anDivRootFamily)
        · simp only [τall, Fin.append_right]
          exact projRep_of_isTermFun_anDivRootFamily
            ((hg_term l j).2.mono Real.anDivFamily_subset_anDivRootFamily)
    rcases tupleProjRep_of_forall hτall with
      ⟨B, K, pF, qG, F, Gp, P, Q, hF, hGp, hP, hQ, hsound, hcomp⟩
    let iF₁ : Fin (p l) → Fin ((p l + p l) + (q l + q l)) :=
      fun i ↦ Fin.castAdd (q l + q l) (Fin.castAdd (p l) i)
    let iF₂ : Fin (p l) → Fin ((p l + p l) + (q l + q l)) :=
      fun i ↦ Fin.castAdd (q l + q l) (Fin.natAdd (p l) i)
    let iG₁ : Fin (q l) → Fin ((p l + p l) + (q l + q l)) :=
      fun j ↦ Fin.natAdd (p l + p l) (Fin.castAdd (q l) j)
    let iG₂ : Fin (q l) → Fin ((p l + p l) + (q l + q l)) :=
      fun j ↦ Fin.natAdd (p l + p l) (Fin.natAdd (q l) j)
    let enc : (Fin k → Bool) → Fin (k + k) → (Fin k → ℝ) → ℝ := fun σ ↦
      Fin.addCases
        (fun i x ↦ if σ i then x i else 1)
        (fun i x ↦ if σ i then 1 else Real.wResDivFun ![1, x i])
    have henc_term : ∀ σ u, IsTermFun Real.anDivRootFamily (enc σ u) := fun σ u ↦ by
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) u
      · simp only [enc, Fin.addCases_left]
        cases hσ : σ i
        · simpa using IsTermFun.const 1
        · simpa using IsTermFun.proj i
      · simp only [enc, Fin.addCases_right]
        cases hσ : σ i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine IsTermFun.apply Real.wResDivFun Real.restrictedDivFun_mem_anDivRootFamily
            (fun idx x ↦ (![(1 : ℝ), x i] : Fin 2 → ℝ) idx) fun idx ↦ ?_
          fin_cases idx
          · exact (IsTermFun.const 1).of_eq (by ext; rfl)
          · exact (IsTermFun.proj i).of_eq (by ext; rfl)
        · simpa using IsTermFun.const 1
    have hsnoc_eq_append : ∀ (x : Fin k → ℝ) (t : ℝ),
        Fin.snoc x t = Fin.append x ![t] := by
      intro x t
      ext u
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
      · rw [Fin.append_left, show Fin.castAdd 1 i = i.castSucc from rfl, Fin.snoc_castSucc]
      · fin_cases j
        dsimp only
        rw [Fin.append_right, show Fin.natAdd k ⟨0, Nat.zero_lt_one⟩ = Fin.last k from
          Fin.ext (by simp), Fin.snoc_last]
        rfl
    have hBranch : ∀ idx : Fin B × (Fin k → Bool),
        ∃ (Rb : ℕ) (τb : Fin Rb → (Fin k → ℝ) → (Fin 1 → ℝ)),
          (∀ r j, IsTermFun Real.anDivRootFamily (fun x ↦ τb r x j)) ∧
          ∀ x, (x ∈ U ∧
              (fun u ↦ enc idx.2 u x) ∈ Real.unitCube (k + k) ∧
              (∀ i : Fin k, enc idx.2 (Fin.natAdd k i) x ≠ 0) ∧
              decodeParam (fun u ↦ enc idx.2 u x) = x ∧
              ∃ rsw ∈ Real.unitCube ((1 + 1) + K idx.1),
                ((∀ u : Fin (pF idx.1), F idx.1 u (fun u ↦ enc idx.2 u x, rsw) = 0) ∧
                  (∀ i : Fin (p l),
                    P idx.1 (iF₁ i) (fun u ↦ enc idx.2 u x, rsw) *
                      Q idx.1 (iF₂ i) (fun u ↦ enc idx.2 u x, rsw) -
                    P idx.1 (iF₂ i) (fun u ↦ enc idx.2 u x, rsw) *
                      Q idx.1 (iF₁ i) (fun u ↦ enc idx.2 u x, rsw) = 0)) ∧
                ((∀ v : Fin (qG idx.1), 0 < Gp idx.1 v (fun u ↦ enc idx.2 u x, rsw)) ∧
                  (∀ j : Fin 1, 0 < rsw (Fin.castAdd (K idx.1) (Fin.natAdd 1 j))) ∧
                  (∀ j : Fin (q l),
                    0 < (P idx.1 (iG₂ j) (fun u ↦ enc idx.2 u x, rsw) *
                        Q idx.1 (iG₁ j) (fun u ↦ enc idx.2 u x, rsw) -
                      P idx.1 (iG₁ j) (fun u ↦ enc idx.2 u x, rsw) *
                        Q idx.1 (iG₂ j) (fun u ↦ enc idx.2 u x, rsw)) *
                      (Q idx.1 (iG₁ j) (fun u ↦ enc idx.2 u x, rsw) *
                        Q idx.1 (iG₂ j) (fun u ↦ enc idx.2 u x, rsw))))) →
            ∃ r : Fin Rb, τb r x 0 = f x := by
      rintro ⟨b, σ⟩
      let Ftot : Fin (pF b + p l) → (Fin (k + k) → ℝ) × (Fin ((1 + 1) + K b) → ℝ) → ℝ :=
        Fin.addCases (F b) fun i pt ↦
          P b (iF₁ i) pt * Q b (iF₂ i) pt - P b (iF₂ i) pt * Q b (iF₁ i) pt
      let Gtot : Fin ((qG b + 1) + q l) →
          (Fin (k + k) → ℝ) × (Fin ((1 + 1) + K b) → ℝ) → ℝ :=
        Fin.addCases
          (Fin.addCases (Gp b) fun j pt ↦ pt.2 (Fin.castAdd (K b) (Fin.natAdd 1 j)))
          fun j pt ↦ (P b (iG₂ j) pt * Q b (iG₁ j) pt - P b (iG₁ j) pt * Q b (iG₂ j) pt) *
            (Q b (iG₁ j) pt * Q b (iG₂ j) pt)
      have hFtot : ∀ u, AnalyticOnNhd ℝ (Ftot u)
          (Real.compactBox (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) ×ˢ
            Real.compactBox (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))) := by
        intro u pt hpt
        have hpt' : pt ∈ Real.unitCube (k + k) ×ˢ Real.unitCube ((1 + 1) + K b) :=
          ⟨Real.mem_unitCube_iff.mpr (Real.mem_compactBox_iff.mp hpt.1),
           Real.mem_unitCube_iff.mpr (Real.mem_compactBox_iff.mp hpt.2)⟩
        refine Fin.addCases (fun u₀ ↦ ?_) (fun i ↦ ?_) u
        · simp only [Ftot, Fin.addCases_left]; exact hF b u₀ pt hpt'
        · simp only [Ftot, Fin.addCases_right]
          exact ((hP b (iF₁ i) pt hpt').mul (hQ b (iF₂ i) pt hpt')).sub
            ((hP b (iF₂ i) pt hpt').mul (hQ b (iF₁ i) pt hpt'))
      have hGtot : ∀ v, AnalyticOnNhd ℝ (Gtot v)
          (Real.compactBox (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) ×ˢ
            Real.compactBox (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))) := by
        intro v pt hpt
        have hpt' : pt ∈ Real.unitCube (k + k) ×ˢ Real.unitCube ((1 + 1) + K b) :=
          ⟨Real.mem_unitCube_iff.mpr (Real.mem_compactBox_iff.mp hpt.1),
           Real.mem_unitCube_iff.mpr (Real.mem_compactBox_iff.mp hpt.2)⟩
        refine Fin.addCases (fun v₁ ↦ ?_) (fun j ↦ ?_) v
        · refine Fin.addCases (fun v₀ ↦ ?_) (fun j ↦ ?_) v₁
          · simp only [Gtot, Fin.addCases_left]; exact hGp b v₀ pt hpt'
          · simp only [Gtot, Fin.addCases_left, Fin.addCases_right]
            exact analyticAt_coord_snd _ pt
        · simp only [Gtot, Fin.addCases_right]
          exact (((hP b (iG₂ j) pt hpt').mul (hQ b (iG₁ j) pt hpt')).sub
            ((hP b (iG₁ j) pt hpt').mul (hQ b (iG₂ j) pt hpt'))).mul
            ((hQ b (iG₁ j) pt hpt').mul (hQ b (iG₂ j) pt hpt'))
      obtain ⟨Rb, rswSel, hrsw_term, hrsw_cov⟩ :=
        exists_fin_termMap_select_compactBox hFtot hGtot
      let numIdx : Fin ((1 + 1) + K b) := Fin.castAdd (K b) (Fin.castAdd 1 0)
      let denIdx : Fin ((1 + 1) + K b) := Fin.castAdd (K b) (Fin.natAdd 1 0)
      let tSel : Fin Rb → (Fin k → ℝ) → (Fin 1 → ℝ) := fun r x _ ↦
        rswSel r (fun u ↦ enc σ u x) numIdx *
          Real.wInvFun ![rswSel r (fun u ↦ enc σ u x) denIdx]
      have htSel_term : ∀ r j, IsTermFun Real.anDivRootFamily (fun x ↦ tSel r x j) := fun r _ ↦ by
        have hnum : IsTermFun Real.anDivRootFamily
            (fun x ↦ rswSel r (fun u ↦ enc σ u x) numIdx) :=
          (hrsw_term r numIdx).comp (enc σ) (henc_term σ)
        have hden : IsTermFun Real.anDivRootFamily
            (fun x ↦ rswSel r (fun u ↦ enc σ u x) denIdx) :=
          (hrsw_term r denIdx).comp (enc σ) (henc_term σ)
        have hinv : IsTermFun Real.anDivRootFamily
            (fun x ↦ Real.wInvFun ![rswSel r (fun u ↦ enc σ u x) denIdx]) :=
          IsTermFun.apply Real.wInvFun Real.invUnaryFun_mem_anDivRootFamily
            (fun idx x ↦ (![rswSel r (fun u ↦ enc σ u x) denIdx] : Fin 1 → ℝ) idx)
            (fun idx ↦ by fin_cases idx; exact hden.of_eq (by ext; rfl))
        exact hnum.mul hinv
      refine ⟨Rb, tSel, htSel_term, ?_⟩
      rintro x ⟨hxU, hcube, hq, hdec, rsw, hrsw_cube, ⟨hF0, heq0⟩, ⟨hG0, hspos, hlt0⟩⟩
      let pq : Fin (k + k) → ℝ := fun u ↦ enc σ u x
      have hpq_box : pq ∈ Real.compactBox (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
        Real.mem_compactBox_iff.mpr (Real.mem_unitCube_iff.mp hcube)
      have hrsw_box : rsw ∈ Real.compactBox (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
        Real.mem_compactBox_iff.mpr (Real.mem_unitCube_iff.mp hrsw_cube)
      have hEx : ∃ y ∈ Real.compactBox (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)),
          (∀ u, Ftot u (pq, y) = 0) ∧ (∀ v, 0 < Gtot v (pq, y)) := by
        refine ⟨rsw, hrsw_box, fun u ↦ ?_, fun v ↦ ?_⟩
        · refine Fin.addCases (fun u₀ ↦ ?_) (fun i ↦ ?_) u
          · simpa [Ftot] using hF0 u₀
          · simpa [Ftot] using heq0 i
        · refine Fin.addCases (fun v₁ ↦ ?_) (fun j ↦ ?_) v
          · refine Fin.addCases (fun v₀ ↦ ?_) (fun j ↦ ?_) v₁
            · simpa [Gtot] using hG0 v₀
            · simpa [Gtot] using hspos j
          · simpa [Gtot] using hlt0 j
      obtain ⟨r, hr_box, hrF, hrG⟩ := hrsw_cov pq hpq_box hEx
      set rsw' := rswSel r pq
      have hrsw'_cube : rsw' ∈ Real.unitCube ((1 + 1) + K b) :=
        Real.mem_unitCube_iff.mpr (Real.mem_compactBox_iff.mp hr_box)
      have hF'0 : ∀ u, F b u (pq, rsw') = 0 := fun u ↦ by
        simpa [Ftot] using hrF (Fin.castAdd (p l) u)
      have heq'0 : ∀ i : Fin (p l),
          P b (iF₁ i) (pq, rsw') * Q b (iF₂ i) (pq, rsw') -
            P b (iF₂ i) (pq, rsw') * Q b (iF₁ i) (pq, rsw') = 0 := fun i ↦ by
        simpa [Ftot] using hrF (Fin.natAdd (pF b) i)
      have hG'0 : ∀ v, 0 < Gp b v (pq, rsw') := fun v ↦ by
        simpa [Gtot] using hrG (Fin.castAdd (q l) (Fin.castAdd 1 v))
      have hs'pos : ∀ j : Fin 1, 0 < rsw' (Fin.castAdd (K b) (Fin.natAdd 1 j)) := fun j ↦ by
        simpa [Gtot] using hrG (Fin.castAdd (q l) (Fin.natAdd (qG b) j))
      have hlt'0 : ∀ j : Fin (q l),
          0 < (P b (iG₂ j) (pq, rsw') * Q b (iG₁ j) (pq, rsw') -
              P b (iG₁ j) (pq, rsw') * Q b (iG₂ j) (pq, rsw')) *
            (Q b (iG₁ j) (pq, rsw') * Q b (iG₂ j) (pq, rsw')) := fun j ↦ by
        simpa [Gtot] using hrG (Fin.natAdd (qG b + 1) j)
      let y' : Fin 1 → ℝ := decodeWit (rsw' ∘ Fin.castAdd (K b))
      have hy'_eq : Fin.snoc x (y' 0) = Fin.append (decodeParam pq) y' := by
        rw [hdec, hsnoc_eq_append]
        congr 1; ext j; fin_cases j; rfl
      have hmem_Cl : Fin.snoc x (y' 0) ∈
          {z : Fin (k + 1) → ℝ |
            (∀ i, f₁ l i z = f₂ l i z) ∧ (∀ j, g₁ l j z < g₂ l j z)} := by
        rw [hy'_eq]
        refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · obtain ⟨hQ1, hv1⟩ := hsound b pq rsw' hcube hrsw'_cube hq hs'pos hF'0 hG'0 (iF₁ i)
          obtain ⟨hQ2, hv2⟩ := hsound b pq rsw' hcube hrsw'_cube hq hs'pos hF'0 hG'0 (iF₂ i)
          have h1 : f₁ l i (Fin.append (decodeParam pq) y') =
              P b (iF₁ i) (pq, rsw') / Q b (iF₁ i) (pq, rsw') := by
            simp only [τall, iF₁, Fin.append_left] at hv1; exact hv1
          have h2 : f₂ l i (Fin.append (decodeParam pq) y') =
              P b (iF₂ i) (pq, rsw') / Q b (iF₂ i) (pq, rsw') := by
            simp only [τall, iF₂, Fin.append_left, Fin.append_right] at hv2; exact hv2
          rw [h1, h2, div_eq_div_iff hQ1 hQ2]; linarith [heq'0 i]
        · obtain ⟨hQ1, hv1⟩ := hsound b pq rsw' hcube hrsw'_cube hq hs'pos hF'0 hG'0 (iG₁ j)
          obtain ⟨hQ2, hv2⟩ := hsound b pq rsw' hcube hrsw'_cube hq hs'pos hF'0 hG'0 (iG₂ j)
          have h1 : g₁ l j (Fin.append (decodeParam pq) y') =
              P b (iG₁ j) (pq, rsw') / Q b (iG₁ j) (pq, rsw') := by
            simp only [τall, iG₁, Fin.append_right, Fin.append_left] at hv1; exact hv1
          have h2 : g₂ l j (Fin.append (decodeParam pq) y') =
              P b (iG₂ j) (pq, rsw') / Q b (iG₂ j) (pq, rsw') := by
            simp only [τall, iG₂, Fin.append_right] at hv2; exact hv2
          rw [h1, h2, ← sub_pos]
          have hdiff : P b (iG₂ j) (pq, rsw') / Q b (iG₂ j) (pq, rsw') -
              P b (iG₁ j) (pq, rsw') / Q b (iG₁ j) (pq, rsw') =
              ((P b (iG₂ j) (pq, rsw') * Q b (iG₁ j) (pq, rsw') -
                P b (iG₁ j) (pq, rsw') * Q b (iG₂ j) (pq, rsw')) *
                (Q b (iG₁ j) (pq, rsw') * Q b (iG₂ j) (pq, rsw'))) /
              (Q b (iG₁ j) (pq, rsw') * Q b (iG₂ j) (pq, rsw')) ^ 2 := by
            field_simp [hQ1, hQ2]
          rw [hdiff]
          exact div_pos (hlt'0 j) (sq_pos_of_ne_zero (mul_ne_zero hQ1 hQ2))
      have hmem_G : Fin.snoc x (y' 0) ∈ G := by
        rw [hG_eq]; exact Set.mem_iUnion.mpr ⟨l, hmem_Cl⟩
      have hy'0_eq : y' 0 = f x := by
        have h2 := hmem_G.2
        simpa only [Fin.snoc_last, Fin.init_snoc] using h2
      refine ⟨r, ?_⟩
      have hden_ne : rsw' denIdx ≠ 0 := ne_of_gt (hs'pos 0)
      have htSel_eq : tSel r x 0 = y' 0 := by
        change rsw' numIdx * Real.wInvFun ![rsw' denIdx] =
          decodeWit (rsw' ∘ Fin.castAdd (K b)) 0
        rw [Real.invUnaryFun_of_ne_zero (x := ![rsw' denIdx]) hden_ne,
          decodeWit_apply, ← div_eq_mul_inv]
        rfl
      rw [htSel_eq, hy'0_eq]
    obtain ⟨Rl, τl, hτl_term, hτl_cov⟩ :=
      exists_fin_termMap_iUnion (Q := fun x y ↦ y 0 = f x) hBranch
    refine ⟨Rl, τl, hτl_term, fun x ⟨hxU, hfeq, hglt⟩ ↦ ?_⟩
    let σ : Fin k → Bool := fun i ↦ decide ((x i) ^ 2 ≤ 1)
    let pq : Fin (k + k) → ℝ := fun u ↦ enc σ u x
    have hpq_props : pq ∈ Real.unitCube (k + k) ∧
        (∀ i : Fin k, pq (Fin.natAdd k i) ≠ 0) ∧ decodeParam pq = x := by
      refine ⟨Real.mem_unitCube_iff.mpr fun u ↦ ?_, fun i ↦ ?_, ?_⟩
      · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) u
        · simp only [pq, enc, Fin.addCases_left, σ]
          by_cases hle : (x i) ^ 2 ≤ 1
          · simp only [decide_eq_true hle, ↓reduceIte]
            exact abs_le.mp (by simpa using hle)
          · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
            constructor <;> norm_num
        · simp only [pq, enc, Fin.addCases_right, σ]
          by_cases hle : (x i) ^ 2 ≤ 1
          · simp only [decide_eq_true hle, ↓reduceIte]; constructor <;> norm_num
          · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
            have hgt : 1 < |x i| := by simpa using not_le.mp hle
            have hne : x i ≠ 0 := by intro h0; rw [h0, abs_zero] at hgt; linarith
            rw [Real.restrictedDivFun_of_le_ne (x := ![1, x i]) (by simpa using hgt.le) hne]
            have hdiv : |(1 : ℝ) / x i| ≤ 1 := by
              rw [abs_div, abs_one, div_le_one (abs_pos.mpr hne)]; exact hgt.le
            exact abs_le.mp hdiv
      · simp only [pq, enc, Fin.addCases_right, σ]
        by_cases hle : (x i) ^ 2 ≤ 1
        · simp [hle]
        · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
          have hgt : 1 < |x i| := by simpa using not_le.mp hle
          have hne : x i ≠ 0 := by intro h0; rw [h0, abs_zero] at hgt; linarith
          rw [Real.restrictedDivFun_of_le_ne (x := ![1, x i]) (by simpa using hgt.le) hne]
          exact div_ne_zero one_ne_zero hne
      · ext i
        simp only [decodeParam_apply, pq, enc, Fin.addCases_left, Fin.addCases_right, σ]
        by_cases hle : (x i) ^ 2 ≤ 1
        · simp [hle]
        · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
          have hgt : 1 < |x i| := by simpa using not_le.mp hle
          have hne : x i ≠ 0 := by intro h0; rw [h0, abs_zero] at hgt; linarith
          rw [Real.restrictedDivFun_of_le_ne (x := ![1, x i]) (by simpa using hgt.le) hne]
          simp [one_div]
    let y : Fin 1 → ℝ := ![f x]
    let r : Fin 1 → ℝ := fun j ↦ if |y j| ≤ 1 then y j else if 0 ≤ y j then 1 else -1
    let s : Fin 1 → ℝ := fun j ↦ if |y j| ≤ 1 then 1 else |y j|⁻¹
    let rs : Fin (1 + 1) → ℝ := Fin.append r s
    have hrs_cube : rs ∈ Real.unitCube (1 + 1) :=
      mem_unitCube_append (Real.mem_unitCube_iff.mpr fun j ↦ by
        dsimp only [r]; split_ifs with h1 h2
        · exact abs_le.mp h1
        · constructor <;> norm_num
        · constructor <;> norm_num)
        (Real.mem_unitCube_iff.mpr fun j ↦ by
          dsimp only [s]; split_ifs with h1
          · constructor <;> norm_num
          · have hgt : 1 < |y j| := not_le.mp h1
            have hpos : 0 < |y j|⁻¹ := inv_pos.mpr (by linarith)
            have hle1 : |y j|⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hgt.le
            exact ⟨by linarith, hle1⟩)
    have hs_pos : ∀ j : Fin 1, 0 < rs (Fin.natAdd 1 j) := fun j ↦ by
      simp only [rs, Fin.append_right, s]
      split_ifs with h1
      · norm_num
      · exact inv_pos.mpr (lt_trans zero_lt_one (not_le.mp h1))
    have hdec_y : decodeWit rs = y := by
      ext j
      simp only [decodeWit_apply, rs, Fin.append_left, Fin.append_right, r, s]
      split_ifs with h1 h2
      · exact div_one (y j)
      · rw [div_inv_eq_mul, one_mul, abs_of_nonneg h2]
      · rw [div_inv_eq_mul, abs_of_neg (not_le.mp h2)]; ring
    obtain ⟨b, w, hw, hF0, hG0⟩ := hcomp pq rs hpq_props.1 hrs_cube hpq_props.2.1 hs_pos
    let rsw := Fin.append rs w
    have hrsw_cube : rsw ∈ Real.unitCube ((1 + 1) + K b) := mem_unitCube_append hrs_cube hw
    have hrsw_s : ∀ j : Fin 1, 0 < rsw (Fin.castAdd (K b) (Fin.natAdd 1 j)) := fun j ↦ by
      simpa [rsw] using hs_pos j
    have hdec_rsw : decodeWit (rsw ∘ Fin.castAdd (K b)) = y := by
      have hcomp_eq : rsw ∘ Fin.castAdd (K b) = rs := funext (Fin.append_left rs w)
      rw [hcomp_eq, hdec_y]
    have hsnoc_app : Fin.append (decodeParam pq) y = Fin.snoc x (f x) := by
      rw [hpq_props.2.2, hsnoc_eq_append]
    refine hτl_cov x ⟨(b, σ), hxU, hpq_props.1, hpq_props.2.1, hpq_props.2.2,
      rsw, hrsw_cube, ⟨hF0, fun i ↦ ?_⟩, ⟨hG0, hrsw_s, fun j ↦ ?_⟩⟩
    · obtain ⟨hQ1, hv1⟩ := hsound b pq rsw hpq_props.1 hrsw_cube hpq_props.2.1 hrsw_s hF0 hG0
        (iF₁ i)
      obtain ⟨hQ2, hv2⟩ := hsound b pq rsw hpq_props.1 hrsw_cube hpq_props.2.1 hrsw_s hF0 hG0
        (iF₂ i)
      rw [hdec_rsw, hsnoc_app] at hv1 hv2
      have h1 : f₁ l i (Fin.snoc x (f x)) = P b (iF₁ i) (pq, rsw) / Q b (iF₁ i) (pq, rsw) := by
        simp only [τall, iF₁, Fin.append_left] at hv1; exact hv1
      have h2 : f₂ l i (Fin.snoc x (f x)) = P b (iF₂ i) (pq, rsw) / Q b (iF₂ i) (pq, rsw) := by
        simp only [τall, iF₂, Fin.append_left, Fin.append_right] at hv2; exact hv2
      have hdiv : P b (iF₁ i) (pq, rsw) / Q b (iF₁ i) (pq, rsw) =
          P b (iF₂ i) (pq, rsw) / Q b (iF₂ i) (pq, rsw) := by
        rw [← h1, ← h2, hfeq i]
      rw [div_eq_div_iff hQ1 hQ2] at hdiv; linarith
    · obtain ⟨hQ1, hv1⟩ := hsound b pq rsw hpq_props.1 hrsw_cube hpq_props.2.1 hrsw_s hF0 hG0
        (iG₁ j)
      obtain ⟨hQ2, hv2⟩ := hsound b pq rsw hpq_props.1 hrsw_cube hpq_props.2.1 hrsw_s hF0 hG0
        (iG₂ j)
      rw [hdec_rsw, hsnoc_app] at hv1 hv2
      have h1 : g₁ l j (Fin.snoc x (f x)) = P b (iG₁ j) (pq, rsw) / Q b (iG₁ j) (pq, rsw) := by
        simp only [τall, iG₁, Fin.append_right, Fin.append_left] at hv1; exact hv1
      have h2 : g₂ l j (Fin.snoc x (f x)) = P b (iG₂ j) (pq, rsw) / Q b (iG₂ j) (pq, rsw) := by
        simp only [τall, iG₂, Fin.append_right] at hv2; exact hv2
      have hpos : 0 < P b (iG₂ j) (pq, rsw) / Q b (iG₂ j) (pq, rsw) -
          P b (iG₁ j) (pq, rsw) / Q b (iG₁ j) (pq, rsw) := by
        rw [← h1, ← h2]; exact sub_pos.mpr (hglt j)
      have hsq : 0 < (Q b (iG₁ j) (pq, rsw) * Q b (iG₂ j) (pq, rsw)) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero hQ1 hQ2)
      have hmul := mul_pos hpos hsq
      have halg : (P b (iG₂ j) (pq, rsw) / Q b (iG₂ j) (pq, rsw) -
          P b (iG₁ j) (pq, rsw) / Q b (iG₁ j) (pq, rsw)) *
          (Q b (iG₁ j) (pq, rsw) * Q b (iG₂ j) (pq, rsw)) ^ 2 =
          (P b (iG₂ j) (pq, rsw) * Q b (iG₁ j) (pq, rsw) -
            P b (iG₁ j) (pq, rsw) * Q b (iG₂ j) (pq, rsw)) *
            (Q b (iG₁ j) (pq, rsw) * Q b (iG₂ j) (pq, rsw)) := by
        field_simp [hQ1, hQ2]
      rwa [halg] at hmul
  obtain ⟨R, τ, hτ_term, hτ_cov⟩ :=
    exists_fin_termMap_iUnion (Q := fun x y ↦ y 0 = f x) hDisj
  refine ⟨R, fun r x ↦ τ r x 0, fun r ↦ hτ_term r 0, fun x hxU ↦ ?_⟩
  have hmemG : Fin.snoc x (f x) ∈ G := by
    simp only [G, Set.mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
    exact ⟨hxU, trivial⟩
  rw [hG_eq] at hmemG
  rcases Set.mem_iUnion.mp hmemG with ⟨l, hl⟩
  obtain ⟨r, hr⟩ := hτ_cov x ⟨l, hxU, hl.1, hl.2⟩
  exact ⟨r, hr.symm⟩

end FirstOrder.Language
