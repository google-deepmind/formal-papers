module

public import PaperLib.Combinatorics.SimpleGraph.SubspaceGraph.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import PaperLib.LinearAlgebra.BilinearForm.NullPolarity

/-!
# Null Polarities of Finite Projective Spaces

Over an arbitrary field $K$ and finite-dimensional space $W$ ($\dim_K W \ge 2$), any map
$X \mapsto H(X)$ assigning a hyperplane $H(X) \le W$ to each $1$-subspace $X$ with $X \le H(X)$
and $X \le H(Y) \iff Y \le H(X)$ forces $\dim_K W$ to be even and arises as
$H(X) = X^{\perp_B}$ for a nondegenerate alternating bilinear form $B$ on $W$ (including in
characteristic $2$), proved by extending $H$ to `LinearMap.BilinForm.IsNullPolarity` on all
subspaces and applying `LinearMap.BilinForm.exists_isAlt_nondegenerate_of_isNullPolarity`.

## Main results

- `PaperLib.SubspaceGraph.exists_alternating_nondegenerate_of_nullPolarity`.

## References

- A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press, 2022.
  DOI: `10.1017/9781009057226`.
- Z. Tang and Z.-X. Wan, *Symplectic graphs and their automorphisms*, European J. Combin. 27 (2006),
  no. 1, 38–50. DOI: `10.1016/j.ejc.2004.08.002`.
* Dean Crnković, Maarten De Boeck, Francesco Pavese, Andrea Švob, *q-Analogs of divisible design
  graphs and Deza graphs*, arXiv:2405.13230 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SubspaceGraph

section NullPolarity

private noncomputable def hline {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (H : Vertex K W → Submodule K W) (x : W) : Submodule K W := by
  classical exact if hx : x = 0 then ⊤ else H (lineVertex K hx)

private lemma hline_of_ne_zero {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (H : Vertex K W → Submodule K W) {x : W} (hx : x ≠ 0) :
    hline H x = H (lineVertex K hx) := by classical simp [hline, hx]

private lemma hline_zero {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (H : Vertex K W → Submodule K W) : hline H 0 = ⊤ := by classical simp [hline]

private lemma hline_smul {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (H : Vertex K W → Submodule K W) {c : K} (hc : c ≠ 0) (x : W) :
    hline H (c • x) = hline H x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [hline_of_ne_zero H (smul_ne_zero hc hx), hline_of_ne_zero H hx]
    congr 1; apply Subtype.ext
    rw [coe_lineVertex, coe_lineVertex]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) x

private lemma self_mem_hline {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {H : Vertex K W → Submodule K W} (hself : ∀ X, X.val ≤ H X) (x : W) : x ∈ hline H x := by
  by_cases hx : x = 0
  · subst hx; simp [hline_zero]
  · rw [hline_of_ne_zero H hx]
    exact hself _ (by rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self x)

private lemma mem_hline_comm {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {H : Vertex K W → Submodule K W} (hsymm : ∀ X Y, X.val ≤ H Y ↔ Y.val ≤ H X) (x y : W) :
    y ∈ hline H x ↔ x ∈ hline H y := by
  by_cases hx : x = 0
  · subst hx; simp [hline_zero]
  · by_cases hy : y = 0
    · subst hy; simp [hline_zero]
    · rw [hline_of_ne_zero H hx, hline_of_ne_zero H hy]
      have h1 : y ∈ H (lineVertex K hx) ↔ (lineVertex K hy).val ≤ H (lineVertex K hx) := by
        rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      have h2 : x ∈ H (lineVertex K hy) ↔ (lineVertex K hx).val ≤ H (lineVertex K hy) := by
        rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      rw [h1, h2, hsymm]

private lemma finrank_hline {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {H : Vertex K W → Submodule K W} (hdim : ∀ X, Module.finrank K (H X) = Module.finrank K W - 1)
    {x : W} (hx : x ≠ 0) : Module.finrank K (hline H x) = Module.finrank K W - 1 := by
  rw [hline_of_ne_zero H hx]; exact hdim (lineVertex K hx)

private lemma hline_add_eq {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (hv : 2 ≤ Module.finrank K W) {H : Vertex K W → Submodule K W}
    (hdim : ∀ X, Module.finrank K (H X) = Module.finrank K W - 1)
    (hself : ∀ X, X.val ≤ H X) (hsymm : ∀ X Y, X.val ≤ H Y ↔ Y.val ≤ H X)
    {e f : W} (he : e ≠ 0) (hf_not : f ∉ hline H e) :
    (K ∙ (e + f)) ⊔ (hline H e ⊓ hline H f) = hline H (e + f) := by
  have hef : e + f ≠ 0 := fun h0 ↦ hf_not ((show f = -e by rw [← eq_neg_of_add_eq_zero_right h0]) ▸
    (hline H e).neg_mem (self_mem_hline hself e))
  let U := hline H e ⊓ hline H f
  have hU_fin : Module.finrank K U = Module.finrank K W - 2 := by
    have hsup_top : hline H e ⊔ hline H f = ⊤ := by
      have hlt : hline H e < hline H e ⊔ hline H f := lt_of_le_of_ne le_sup_left fun heq ↦
        hf_not (heq ▸ Submodule.mem_sup_right (self_mem_hline hself f))
      have hgt := Submodule.finrank_lt_finrank_of_lt hlt
      have hle := Submodule.finrank_le (hline H e ⊔ hline H f)
      rw [finrank_hline hdim he] at hgt
      exact Submodule.eq_top_of_finrank_eq (by omega)
    have hf0 : f ≠ 0 := fun h0 ↦ hf_not (h0 ▸ Submodule.zero_mem _)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (hline H e) (hline H f)
    change _ + Module.finrank K U = _ at h
    rw [hsup_top, finrank_top, finrank_hline hdim he, finrank_hline hdim hf0] at h
    omega
  have hS_le : (K ∙ (e + f)) ⊔ U ≤ hline H (e + f) := sup_le (Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr (self_mem_hline hself _))) fun u hu ↦ by
    rw [mem_hline_comm hsymm]
    exact (hline H u).add_mem ((mem_hline_comm hsymm _ _).mp hu.1)
      ((mem_hline_comm hsymm _ _).mp hu.2)
  have hS_disj : (K ∙ (e + f)) ⊓ U = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro z hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz.1
    by_cases ha : a = 0
    · simp [ha]
    · have haf : a • f ∈ hline H e := (show a • f = a • (e + f) - a • e by rw [smul_add]; abel) ▸
        (hline H e).sub_mem hz.2.1 ((hline H e).smul_mem a (self_mem_hline hself e))
      exact (hf_not ((Submodule.smul_mem_iff _ ha).mp haf)).elim
  have hS_fin : Module.finrank K ↥((K ∙ (e + f)) ⊔ U) = Module.finrank K W - 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ (e + f)) U
    rw [hS_disj, finrank_bot, add_zero, finrank_span_singleton hef, hU_fin] at h
    omega
  exact Submodule.eq_of_le_of_finrank_eq hS_le (hS_fin.trans (finrank_hline hdim hef).symm)

private noncomputable def liftNullPolarity {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (H : Vertex K W → Submodule K W) (X : Submodule K W) : Submodule K W := by
  classical exact if hX : Module.finrank K X = 1 then H ⟨X, hX⟩ else ⊤

private lemma liftNullPolarity_apply_of_finrank_eq_one {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] (H : Vertex K W → Submodule K W) {X : Submodule K W}
    (hX : Module.finrank K X = 1) :
    liftNullPolarity H X = H ⟨X, hX⟩ := by
  classical simp only [liftNullPolarity, hX, ↓reduceDIte]

private lemma isNullPolarity_liftNullPolarity {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (hv : 2 ≤ Module.finrank K W) (H : Vertex K W → Submodule K W)
    (hdim : ∀ X, Module.finrank K (H X) = Module.finrank K W - 1)
    (hself : ∀ X, X.val ≤ H X) (hsymm : ∀ X Y, X.val ≤ H Y ↔ Y.val ≤ H X) :
    LinearMap.BilinForm.IsNullPolarity (liftNullPolarity H) := by
  rw [LinearMap.BilinForm.isNullPolarity_iff]
  refine ⟨fun X hX ↦ ?_, fun X hX ↦ ?_, fun X Y hX hY ↦ ?_, fun X Y hX hY hXY ↦ ?_⟩
  · rw [liftNullPolarity_apply_of_finrank_eq_one H hX, hdim ⟨X, hX⟩]; omega
  · rw [liftNullPolarity_apply_of_finrank_eq_one H hX]; exact hself ⟨X, hX⟩
  · rw [liftNullPolarity_apply_of_finrank_eq_one H hX,
      liftNullPolarity_apply_of_finrank_eq_one H hY]
    exact hsymm ⟨Y, hY⟩ ⟨X, hX⟩
  · classical
    rw [liftNullPolarity_apply_of_finrank_eq_one H hX,
      liftNullPolarity_apply_of_finrank_eq_one H hY] at hXY
    let X₀ : Vertex K W := ⟨X, hX⟩
    let Y₀ : Vertex K W := ⟨Y, hY⟩
    by_contra hXY_ne
    have hXY'_ne : X₀ ≠ Y₀ := fun h ↦ hXY_ne (congrArg Subtype.val h)
    obtain ⟨e₁, he₁, hspan₁⟩ := exists_span_singleton_eq X₀
    obtain ⟨e₂₀, he₂₀, hspan₂₀⟩ := exists_span_singleton_eq Y₀
    have hHe₁ : hline H e₁ = H X₀ := by
      rw [hline_of_ne_zero H he₁]; congr 1; exact Subtype.ext (by rw [coe_lineVertex, hspan₁])
    have hHe₂₀ : hline H e₂₀ = H Y₀ := by
      rw [hline_of_ne_zero H he₂₀]; congr 1; exact Subtype.ext (by rw [coe_lineVertex, hspan₂₀])
    have hHeq₀ : hline H e₁ = hline H e₂₀ := hHe₁.trans (hXY.trans hHe₂₀.symm)
    have hHe₁_ne_top : hline H e₁ ≠ ⊤ := fun htop ↦ by
      have hd := finrank_hline hdim he₁; rw [htop, finrank_top] at hd; omega
    obtain ⟨f₁, -, hf₁_not⟩ := not_le_iff_exists_mem_notMem.mp
      (show ¬ (⊤ : Submodule K W) ≤ hline H e₁ from fun h ↦ hHe₁_ne_top (top_le_iff.mp h))
    have hf₁ : f₁ ≠ 0 := fun h ↦ hf₁_not (h ▸ Submodule.zero_mem _)
    have he₁_not_f : e₁ ∉ hline H f₁ := fun h ↦ hf₁_not ((mem_hline_comm hsymm f₁ e₁).mp h)
    have he₂₀_not_f : e₂₀ ∉ hline H f₁ := fun h ↦
      hf₁_not (hHeq₀ ▸ (mem_hline_comm hsymm f₁ e₂₀).mp h)
    have hsup_f : (K ∙ e₂₀) ⊔ hline H f₁ = ⊤ := by
      have hlt : hline H f₁ < (K ∙ e₂₀) ⊔ hline H f₁ := lt_of_le_of_ne le_sup_right fun heq ↦
        he₂₀_not_f (heq ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self e₂₀))
      have hgt := Submodule.finrank_lt_finrank_of_lt hlt
      have hle := Submodule.finrank_le ((K ∙ e₂₀) ⊔ hline H f₁)
      rw [finrank_hline hdim hf₁] at hgt
      exact Submodule.eq_top_of_finrank_eq (by omega)
    obtain ⟨p, hp, h_f, hf_mem, hpe₁⟩ := Submodule.mem_sup.mp (hsup_f ▸ Submodule.mem_top : e₁ ∈ _)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hp
    have hc : c ≠ 0 := fun h0 ↦ he₁_not_f (by simpa [h0, ← hpe₁] using hf_mem)
    let e₂ := c • e₂₀
    have he₂ : e₂ ≠ 0 := smul_ne_zero hc he₂₀
    have hspan₂ : K ∙ e₂ = Y₀.val :=
      (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) e₂₀).trans hspan₂₀
    have hHeq : hline H e₁ = hline H e₂ := by
      rw [hline_smul H hc e₂₀]; exact hHeq₀
    have he₁₂_ne : e₁ ≠ e₂ := fun heq ↦
      hXY'_ne (Subtype.ext (hspan₁.symm.trans (heq ▸ hspan₂)))
    let u₀ := e₁ - e₂
    have hu₀ : u₀ ≠ 0 := sub_ne_zero.mpr he₁₂_ne
    let U := hline H e₁ ⊓ hline H f₁
    have hu₀_mem_U : u₀ ∈ U := ⟨(hline H e₁).sub_mem (self_mem_hline hself e₁)
      (hHeq ▸ self_mem_hline hself e₂), (show u₀ = h_f by
        dsimp only [u₀, e₂]; rw [← hpe₁]; abel) ▸ hf_mem⟩
    have hnot_sub_U : ¬ U ≤ hline H u₀ := by
      intro hU_sub
      have hPU_top : ((K ∙ e₁) ⊔ (K ∙ f₁)) ⊔ U = ⊤ := by
        have hdisj1 : (K ∙ e₁) ⊓ (K ∙ f₁) = ⊥ := by
          rw [Submodule.eq_bot_iff]; intro z hz
          obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz.2
          by_cases hb : b = 0
          · simp [hb]
          · exact (hf₁_not ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
              (self_mem_hline hself e₁))) ((Submodule.smul_mem_iff (K ∙ e₁) hb).mp hz.1))).elim
        have hP2 : Module.finrank K ↥((K ∙ e₁) ⊔ (K ∙ f₁)) = 2 := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ e₁) (K ∙ f₁)
          rwa [hdisj1, finrank_bot, add_zero, finrank_span_singleton he₁,
            finrank_span_singleton hf₁] at h
        have hPU_disj : ((K ∙ e₁) ⊔ (K ∙ f₁)) ⊓ U = ⊥ := by
          rw [Submodule.eq_bot_iff]; intro z hz
          obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := Submodule.mem_sup.mp hz.1
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hp₁
          obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hp₂
          have hb : b = 0 := by
            by_contra hb0
            exact hf₁_not ((Submodule.smul_mem_iff _ hb0).mp (by
              simpa using (hline H e₁).sub_mem hz.2.1
                ((hline H e₁).smul_mem a (self_mem_hline hself e₁))))
          have ha : a = 0 := by
            by_contra ha0
            exact he₁_not_f ((Submodule.smul_mem_iff _ ha0).mp (by
              simpa using (hline H f₁).sub_mem hz.2.2
                ((hline H f₁).smul_mem b (self_mem_hline hself f₁))))
          simp [ha, hb]
        have hU2 : Module.finrank K U = Module.finrank K W - 2 := by
          have hsup1 : hline H e₁ ⊔ hline H f₁ = ⊤ := by
            have hlt : hline H e₁ < hline H e₁ ⊔ hline H f₁ := lt_of_le_of_ne le_sup_left fun heq ↦
              hf₁_not (heq ▸ Submodule.mem_sup_right (self_mem_hline hself f₁))
            have hgt := Submodule.finrank_lt_finrank_of_lt hlt
            have hle := Submodule.finrank_le (hline H e₁ ⊔ hline H f₁)
            rw [finrank_hline hdim he₁] at hgt
            exact Submodule.eq_top_of_finrank_eq (by omega)
          have h := Submodule.finrank_sup_add_finrank_inf_eq (hline H e₁) (hline H f₁)
          change _ + Module.finrank K U = _ at h
          rw [hsup1, finrank_top, finrank_hline hdim he₁, finrank_hline hdim hf₁] at h; omega
        have h := Submodule.finrank_sup_add_finrank_inf_eq ((K ∙ e₁) ⊔ (K ∙ f₁)) U
        rw [hPU_disj, finrank_bot, add_zero, hP2, hU2] at h
        exact Submodule.eq_top_of_finrank_eq (by omega)
      have htop_le : (⊤ : Submodule K W) ≤ hline H u₀ := by
        rw [← hPU_top]
        exact sup_le (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          ((mem_hline_comm hsymm e₁ u₀).mp hu₀_mem_U.1)))
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
            ((mem_hline_comm hsymm f₁ u₀).mp hu₀_mem_U.2)))) hU_sub
      have hd := finrank_hline hdim hu₀
      rw [top_le_iff.mp htop_le, finrank_top] at hd; omega
    obtain ⟨u, hu_mem_U, hu₀_not⟩ := not_le_iff_exists_mem_notMem.mp hnot_sub_U
    have hline_e1f1 := hline_add_eq hv hdim hself hsymm he₁ hf₁_not
    have hline_e2f1 := hline_add_eq hv hdim hself hsymm he₂ (hHeq ▸ hf₁_not)
    let f'₁ := f₁ + u
    have hf'₁_not : f'₁ ∉ hline H e₁ := fun hmem ↦ hf₁_not (by
      simpa [f'₁] using (hline H e₁).sub_mem hmem hu_mem_U.1)
    have hline_e2f'1 := hline_add_eq hv hdim hself hsymm he₂ (hHeq ▸ hf'₁_not)
    have he1f1_in_e2f1 : e₁ + f₁ ∈ hline H (e₂ + f₁) := by
      rw [← hline_e2f1, ← hHeq]
      have heq : e₁ + f₁ = (e₂ + f₁) + u₀ := by dsimp only [u₀]; abel
      exact heq ▸ Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_right hu₀_mem_U)
    have he2f'1_in_e1f1 : e₂ + f'₁ ∈ hline H (e₁ + f₁) := by
      have he2f1_in : e₂ + f₁ ∈ hline H (e₁ + f₁) := (mem_hline_comm hsymm _ _).mp he1f1_in_e2f1
      have hu_in : u ∈ hline H (e₁ + f₁) := by
        rw [← hline_e1f1]; exact Submodule.mem_sup_right hu_mem_U
      simpa [f'₁, add_assoc] using (hline H (e₁ + f₁)).add_mem he2f1_in hu_in
    have he1f1_in_e2f'1 : e₁ + f₁ ∈ hline H (e₂ + f'₁) :=
      (mem_hline_comm hsymm _ _).mp he2f'1_in_e1f1
    rw [← hline_e2f'1] at he1f1_in_e2f'1
    obtain ⟨p', hp', u', hu', hp'u'⟩ := Submodule.mem_sup.mp he1f1_in_e2f'1
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hp'
    have ha1 : a = 1 := by
      have h1a : (1 - a) • f₁ ∈ hline H e₁ := by
        have hsub : (1 - a) • f₁ = u' - e₁ + a • e₂ + a • u := by
          have h0 : a • (e₂ + (f₁ + u)) + u' = e₁ + f₁ := hp'u'
          rw [smul_add, smul_add] at h0
          rw [sub_smul, one_smul]
          calc f₁ - a • f₁ = (e₁ + f₁) - e₁ - a • f₁ := by abel
            _ = (a • e₂ + (a • f₁ + a • u) + u') - e₁ - a • f₁ := by rw [← h0]
            _ = u' - e₁ + a • e₂ + a • u := by abel
        rw [hsub]
        exact (hline H e₁).add_mem ((hline H e₁).add_mem ((hline H e₁).sub_mem
          (hHeq ▸ hu'.1) (self_mem_hline hself e₁)) ((hline H e₁).smul_mem a
            (hHeq ▸ self_mem_hline hself e₂))) ((hline H e₁).smul_mem a hu_mem_U.1)
      by_contra ha_ne
      exact hf₁_not ((Submodule.smul_mem_iff _ (sub_ne_zero.mpr (Ne.symm ha_ne))).mp h1a)
    have hu'_eq : u' = u₀ - u := by
      have h0 : (1 : K) • (e₂ + (f₁ + u)) + u' = e₁ + f₁ := ha1 ▸ hp'u'
      rw [one_smul] at h0
      calc u' = (e₂ + (f₁ + u) + u') - e₂ - f₁ - u := by abel
        _ = (e₁ + f₁) - e₂ - f₁ - u := by rw [h0]
        _ = u₀ - u := by dsimp only [u₀]; abel
    have hmem_f'1 : u₀ - u ∈ hline H (f₁ + u) := hu'_eq ▸ hu'.2
    have hmem_u0u_1 : f₁ + u ∈ hline H (u₀ - u) := (mem_hline_comm hsymm _ _).mp hmem_f'1
    have hmem_u0u_2 : f₁ ∈ hline H (u₀ - u) :=
      (mem_hline_comm hsymm _ _).mp ((hline H f₁).sub_mem hu₀_mem_U.2 hu_mem_U.2)
    have hu_in_diff : u ∈ hline H (u₀ - u) := by
      simpa using (hline H (u₀ - u)).sub_mem hmem_u0u_1 hmem_u0u_2
    have hdiff_in_u : u₀ - u ∈ hline H u := (mem_hline_comm hsymm _ _).mp hu_in_diff
    exact hu₀_not ((mem_hline_comm hsymm u u₀).mp (by
      have hsum : u₀ = (u₀ - u) + u := by abel
      exact hsum ▸ (hline H u).add_mem hdiff_in_u (self_mem_hline hself u)))

/-- **Null Polarity Lemma**: over an arbitrary field $K$ and finite-dimensional space $W$ of
dimension $v \ge 2$, every map $X \mapsto H(X)$ assigning a hyperplane $H(X) \le W$ to each
$1$-subspace $X$ with $X \le H(X)$ and $X \le H(Y) \iff Y \le H(X)$ forces $v$ to be even and
satisfies $H(X) = X^{\perp_B}$ for a nondegenerate alternating bilinear form $B$ on $W$. -/
theorem exists_alternating_nondegenerate_of_nullPolarity {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (hv : 2 ≤ Module.finrank K W)
    (H : Vertex K W → Submodule K W)
    (hdim : ∀ X, Module.finrank K (H X) = Module.finrank K W - 1)
    (hself : ∀ X, X.val ≤ H X) (hsymm : ∀ X Y, X.val ≤ H Y ↔ Y.val ≤ H X) :
    Even (Module.finrank K W) ∧
      ∃ B : LinearMap.BilinForm K W,
        B.IsAlt ∧ B.Nondegenerate ∧ ∀ X : Vertex K W, H X = B.orthogonal X.val := by
  have hNP : LinearMap.BilinForm.IsNullPolarity (liftNullPolarity H) :=
    isNullPolarity_liftNullPolarity hv H hdim hself hsymm
  obtain ⟨B, hAlt, hNd, hEq⟩ :=
    LinearMap.BilinForm.exists_isAlt_nondegenerate_of_isNullPolarity hNP
  refine ⟨hNP.even_finrank, B, hAlt, hNd, fun X ↦ ?_⟩
  have hX1 : Module.finrank K X.val = 1 := X.property
  have hEq' := hEq X.val hX1
  rwa [liftNullPolarity_apply_of_finrank_eq_one H hX1] at hEq'

end NullPolarity

end PaperLib.SubspaceGraph
