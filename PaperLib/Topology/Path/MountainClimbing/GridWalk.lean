module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Topology.Path.MountainClimbing.PiecewiseMono

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cell-Graph Parity and Path Reparametrization for Mountain Climbing
(`PaperLib.Topology.Path.MountainClimbing.GridWalk`)

This module provides the elementary-interval graph and path-reparametrization machinery used in
the proof of Whittaker's (1966) mountain climbing theorem: finite preimage bounds on piecewise
strictly monotone functions, homeomorphism inversion of monotone pieces, simultaneous
linear-in-height reparametrization of matching cells, parity-based walk existence
(`exists_walk_of_endpoints_odd_other_even`), and concatenation of continuous path segments.

## Main declarations

- `MountainClimbing.finite_preimage_piecewise`
- `MountainClimbing.cell_image_eq_Icc`
- `MountainClimbing.exists_unique_fin_of_strictMono`
- `MountainClimbing.homeomorph_Icc_of_strictMonoOn`
- `MountainClimbing.homeomorph_Icc_of_strictMonoOrAntiOn`
- `MountainClimbing.exists_continuous_reparam_Icc`
- `MountainClimbing.exists_walk_of_endpoints_odd_other_even`
- `MountainClimbing.concat_continuousOn_paths`
- `MountainClimbing.gridDirStep_symm`
- `MountainClimbing.gridCell_pair`
- `MountainClimbing.gridCell_unique`
- `MountainClimbing.gridDegree_eq_card_filter_and_zero`

## References

* Julián López-Gómez, Eduardo Muñoz-Hernández, Fabio Zanolin, *Global multiplicity results in a
  Moore–Nehari type problem with a spectral parameter*, arXiv:2505.00431 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MountainClimbing

/-- A piecewise strictly monotone function `f` on `[a, b]` takes values in any finite set `V`
only finitely many times on `[a, b]`. -/
lemma finite_preimage_piecewise {f : ℝ → ℝ} {a b : ℝ}
    (hf : IsPiecewiseStrictMonoOn f a b) (V : Finset ℝ) :
    {x ∈ Icc a b | f x ∈ V}.Finite := by
  rcases hf with ⟨_, _, n, hn, t, ht0, htn, ht, hpiece⟩
  have hcover : {x ∈ Icc a b | f x ∈ V} ⊆
      ⋃ i : Fin n, {x ∈ Icc (t i.castSucc) (t i.succ) | f x ∈ V} := by
    intro x ⟨hx, hfx⟩
    obtain ⟨i, hi⟩ :=
      IsPiecewiseStrictMonoOn.exists_subinterval_mem_Icc hn ht (ht0 ▸ hx.1) (htn ▸ hx.2)
    exact mem_iUnion.mpr ⟨i, hi, hfx⟩
  refine Set.Finite.subset (Set.finite_iUnion fun i ↦ ?_) hcover
  have hinj : InjOn f (Icc (t i.castSucc) (t i.succ)) := by
    rcases hpiece i with hm | ha
    · exact hm.injOn
    · exact ha.injOn
  have hfin_sub : ((fun x : Icc (t i.castSucc) (t i.succ) ↦ f x.val) ⁻¹' (V : Set ℝ)).Finite :=
    V.finite_toSet.preimage fun x _ y _ hxy ↦ Subtype.ext (hinj x.property y.property hxy)
  have hfin : (Icc (t i.castSucc) (t i.succ) ∩ f ⁻¹' (V : Set ℝ)).Finite := by
    refine (hfin_sub.image Subtype.val).subset ?_
    rintro x ⟨hx1, hx2⟩
    exact ⟨⟨x, hx1⟩, hx2, rfl⟩
  exact hfin.subset fun _ hx ↦ hx

/-- If `f` is continuous and strictly monotone on `[c, d]` with `c < d`, maps `{c, d}` into a
strictly increasing level grid `z : Fin (M + 1) → ℝ`, and avoids all levels `z k` on `(c, d)`,
then `{f c, f d}` equals `{z k.castSucc, z k.succ}` for some adjacent cell index `k : Fin M`. -/
lemma cell_image_eq_Icc {f : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hcont : ContinuousOn f (Icc c d))
    (hmono : StrictMonoOn f (Icc c d) ∨ StrictAntiOn f (Icc c d))
    {M : ℕ} {z : Fin (M + 1) → ℝ} (hz : StrictMono z)
    (hfc : ∃ i, f c = z i) (hfd : ∃ j, f d = z j)
    (hno : ∀ x ∈ Ioo c d, ∀ k, f x ≠ z k) :
    ∃ k : Fin M, (f c = z k.castSucc ∧ f d = z k.succ) ∨
      (f c = z k.succ ∧ f d = z k.castSucc) := by
  rcases hfc with ⟨i, hi⟩
  rcases hfd with ⟨j, hj⟩
  have hij : i ≠ j := by
    rintro rfl
    have hcd_eq : f c = f d := hi.trans hj.symm
    rcases hmono with hm | ha
    · exact (hm (left_mem_Icc.mpr hcd.le) (right_mem_Icc.mpr hcd.le) hcd).ne hcd_eq
    · exact (ha (left_mem_Icc.mpr hcd.le) (right_mem_Icc.mpr hcd.le) hcd).ne' hcd_eq
  rcases lt_or_gt_of_ne hij with hij_lt | hij_gt
  · have hij_succ : (i : ℕ) + 1 = (j : ℕ) := by
      by_contra hne
      have hk_lt : (i : ℕ) + 1 < (j : ℕ) := by omega
      let k : Fin (M + 1) := ⟨(i : ℕ) + 1, by omega⟩
      have hik : i < k := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
      have hkj : k < j := Fin.mk_lt_mk.mpr hk_lt
      have hzk : z k ∈ Icc (f c) (f d) := by
        rw [hi, hj]
        exact ⟨(hz hik).le, (hz hkj).le⟩
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hcd.le hcont hzk
      have hxc : x ≠ c := by rintro rfl; exact (hz hik).ne (hi.symm.trans hfx)
      have hxd : x ≠ d := by rintro rfl; exact (hz hkj).ne (hfx.symm.trans hj)
      exact hno x ⟨lt_of_le_of_ne hx.1 hxc.symm, lt_of_le_of_ne hx.2 hxd⟩ k hfx
    have hi_lt : (i : ℕ) < M := by omega
    let k : Fin M := ⟨i, hi_lt⟩
    have hj_eq : j = k.succ := by ext; simp [k, hij_succ]
    refine ⟨k, Or.inl ⟨hi, hj_eq ▸ hj⟩⟩
  · have hji_succ : (j : ℕ) + 1 = (i : ℕ) := by
      by_contra hne
      have hk_lt : (j : ℕ) + 1 < (i : ℕ) := by omega
      let k : Fin (M + 1) := ⟨(j : ℕ) + 1, by omega⟩
      have hjk : j < k := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
      have hki : k < i := Fin.mk_lt_mk.mpr hk_lt
      have hzk : z k ∈ Icc (f d) (f c) := by
        rw [hi, hj]
        exact ⟨(hz hjk).le, (hz hki).le⟩
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hcd.le hcont hzk
      have hxc : x ≠ c := by rintro rfl; exact (hz hki).ne (hfx.symm.trans hi)
      have hxd : x ≠ d := by rintro rfl; exact (hz hjk).ne (hj.symm.trans hfx)
      exact hno x ⟨lt_of_le_of_ne hx.1 hxc.symm, lt_of_le_of_ne hx.2 hxd⟩ k hfx
    have hj_lt : (j : ℕ) < M := by omega
    let k : Fin M := ⟨j, hj_lt⟩
    have hi_eq : i = k.succ := by ext; simp [k, hji_succ]
    refine ⟨k, Or.inr ⟨hi_eq ▸ hi, hj⟩⟩

/-- Any altitude value in the range of a strictly increasing grid `z : Fin (M + 1) → ℝ`
determines its index `k` uniquely. -/
lemma exists_unique_fin_of_strictMono {M : ℕ} {z : Fin (M + 1) → ℝ} (hz : StrictMono z)
    {y : ℝ} (hy : ∃ k, y = z k) : ∃! k, y = z k := by
  rcases hy with ⟨k, rfl⟩
  exact ⟨k, rfl, fun j hj ↦ (hz.injective hj).symm⟩

/-- Continuous right inverse `g : [α, β] → [c, d]` of a continuous strictly increasing map
`f` on `[c, d]` sending `c ↦ α` and `d ↦ β`. -/
lemma homeomorph_Icc_of_strictMonoOn {f : ℝ → ℝ} {c d α β : ℝ} (hcd : c ≤ d)
    (hcont : ContinuousOn f (Icc c d)) (hmono : StrictMonoOn f (Icc c d))
    (hfc : f c = α) (hfd : f d = β) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc α β) ∧
      (∀ y ∈ Icc α β, g y ∈ Icc c d ∧ f (g y) = y) ∧
      (∀ y ∈ Ioo α β, g y ∈ Ioo c d) ∧
      g α = c ∧ g β = d := by
  have him : f '' Icc c d = Icc α β := by
    rw [← hfc, ← hfd]
    exact hcont.image_Icc_of_monotoneOn hcd hmono.monotoneOn
  let e_img := hmono.injOn.bijOn_image.equiv f
  let e0 : Icc c d ≃ Icc α β :=
    { toFun := fun x ↦ ⟨f x.val, him ▸ mem_image_of_mem f x.property⟩
      invFun := fun y ↦ e_img.symm ⟨y.val, him.symm ▸ y.property⟩
      left_inv := fun x ↦ e_img.left_inv x
      right_inv := fun y ↦ by
        have h := congrArg Subtype.val (e_img.right_inv ⟨y.val, him.symm ▸ y.property⟩)
        exact Subtype.ext h }
  have he0_val : ∀ x : Icc c d, (e0 x).val = f x.val := fun _ ↦ rfl
  have he0_cont : Continuous e0 :=
    (continuousOn_iff_continuous_domRestrict.mp hcont).subtype_mk _
  have : CompactSpace (Icc c d) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Icc c d ≃ₜ Icc α β := he0_cont.homeoOfEquivCompactToT2
  have he_val : ∀ x : Icc c d, (e x).val = f x.val := fun _ ↦ rfl
  have hαβ : α ≤ β :=
    hfc ▸ hfd ▸ hmono.monotoneOn (left_mem_Icc.mpr hcd) (right_mem_Icc.mpr hcd) hcd
  refine ⟨fun y ↦ if hy : y ∈ Icc α β then (e.symm ⟨y, hy⟩).val else c, ?_, ?_, ?_, ?_, ?_⟩
  · have hc_sub : Continuous (fun y : Icc α β ↦ (e.symm y).val) :=
      continuous_subtypeVal.comp e.symm.continuous
    refine continuousOn_iff_continuous_domRestrict.mpr (hc_sub.congr fun y ↦ ?_)
    exact (dite_eq_left_iff.mpr fun h ↦ absurd y.property h).symm
  · intro y hy
    simp only [hy, ↓reduceDIte]
    refine ⟨(e.symm ⟨y, hy⟩).property, ?_⟩
    have hinv := e.apply_symm_apply ⟨y, hy⟩
    have hval := congrArg Subtype.val hinv
    rwa [he_val] at hval
  · intro y hy
    have hy' : y ∈ Icc α β := ⟨hy.1.le, hy.2.le⟩
    simp only [hy', ↓reduceDIte]
    have hmem : (e.symm ⟨y, hy'⟩).val ∈ Icc c d := (e.symm ⟨y, hy'⟩).property
    have hfy : f (e.symm ⟨y, hy'⟩).val = y := by
      have hinv := e.apply_symm_apply ⟨y, hy'⟩
      have hval := congrArg Subtype.val hinv
      rwa [he_val] at hval
    refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
    · intro heq; rw [← heq, hfc] at hfy; exact hy.1.ne hfy
    · intro heq; rw [heq, hfd] at hfy; exact hy.2.ne' hfy
  · have hα : α ∈ Icc α β := left_mem_Icc.mpr hαβ
    simp only [hα, ↓reduceDIte]
    have hleft : e ⟨c, left_mem_Icc.mpr hcd⟩ = ⟨α, hα⟩ := Subtype.ext (by simp [he_val, hfc])
    have := congrArg (fun z ↦ (e.symm z).val) hleft
    simpa using this.symm
  · have hβ : β ∈ Icc α β := right_mem_Icc.mpr hαβ
    simp only [hβ, ↓reduceDIte]
    have hright : e ⟨d, right_mem_Icc.mpr hcd⟩ = ⟨β, hβ⟩ := Subtype.ext (by simp [he_val, hfd])
    have := congrArg (fun z ↦ (e.symm z).val) hright
    simpa using this.symm

/-- Continuous right inverse `g : [α, β] → [c, d]` of a continuous strictly monotone (increasing
or decreasing) map `f` on `[c, d]` sending `{c, d}` to `{α, β}` with `c < d` and `α < β`. -/
lemma homeomorph_Icc_of_strictMonoOrAntiOn {f : ℝ → ℝ} {c d α β : ℝ} (hcd : c < d)
    (hcont : ContinuousOn f (Icc c d))
    (hmono : StrictMonoOn f (Icc c d) ∨ StrictAntiOn f (Icc c d))
    (hf_end : (f c = α ∧ f d = β) ∨ (f c = β ∧ f d = α)) (hαβ : α < β) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc α β) ∧
      (∀ y ∈ Icc α β, g y ∈ Icc c d ∧ f (g y) = y) ∧
      (∀ y ∈ Ioo α β, g y ∈ Ioo c d) ∧
      ((f c = α ∧ f d = β ∧ g α = c ∧ g β = d) ∨
        (f c = β ∧ f d = α ∧ g α = d ∧ g β = c)) := by
  rcases hmono with hm | ha
  · rcases hf_end with ⟨hfc, hfd⟩ | ⟨hfc, hfd⟩
    · obtain ⟨g, hg_cont, hg_mem, hg_ioo, hgα, hgβ⟩ :=
        homeomorph_Icc_of_strictMonoOn hcd.le hcont hm hfc hfd
      exact ⟨g, hg_cont, hg_mem, hg_ioo, Or.inl ⟨hfc, hfd, hgα, hgβ⟩⟩
    · exfalso
      have hlt : f c < f d := hm (left_mem_Icc.mpr hcd.le) (right_mem_Icc.mpr hcd.le) hcd
      linarith
  · rcases hf_end with ⟨hfc, hfd⟩ | ⟨hfc, hfd⟩
    · exfalso
      have hlt : f d < f c := ha (left_mem_Icc.mpr hcd.le) (right_mem_Icc.mpr hcd.le) hcd
      linarith
    · let f' : ℝ → ℝ := fun x ↦ f (c + d - x)
      have hcont' : ContinuousOn f' (Icc c d) :=
        hcont.comp (continuousOn_const.sub continuousOn_id) fun x hx ↦
          ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hm' : StrictMonoOn f' (Icc c d) := fun x hx y hy hxy ↦
        ha ⟨by linarith [hy.2], by linarith [hy.1]⟩
          ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
      have hf'c : f' c = α := by simp [f', hfd]
      have hf'd : f' d = β := by simp [f', hfc]
      obtain ⟨g', hg'_cont, hg'_mem, hg'_ioo, hg'α, hg'β⟩ :=
        homeomorph_Icc_of_strictMonoOn hcd.le hcont' hm' hf'c hf'd
      refine ⟨fun y ↦ c + d - g' y, continuousOn_const.sub hg'_cont,
        ?_, ?_, Or.inr ⟨hfc, hfd, ?_, ?_⟩⟩
      · intro y hy
        obtain ⟨hmem, heq⟩ := hg'_mem y hy
        exact ⟨⟨by linarith [hmem.2], by linarith [hmem.1]⟩, by simpa [f'] using heq⟩
      · intro y hy
        have hmem := hg'_ioo y hy
        exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      · simp [hg'α]
      · simp [hg'β]

/-- Simultaneous continuous equal-altitude reparametrization `γ₁, γ₂ : [0, 1] → ℝ` across a pair
of matching strictly monotone cells `[c₁, d₁]` and `[c₂, d₂]` sharing altitude image `[α, β]`. -/
lemma exists_continuous_reparam_Icc {f₁ f₂ : ℝ → ℝ} {c₁ d₁ c₂ d₂ α β : ℝ}
    (hcd₁ : c₁ < d₁) (hcd₂ : c₂ < d₂) (hαβ : α < β)
    (hc₁ : ContinuousOn f₁ (Icc c₁ d₁)) (hc₂ : ContinuousOn f₂ (Icc c₂ d₂))
    (hm₁ : StrictMonoOn f₁ (Icc c₁ d₁) ∨ StrictAntiOn f₁ (Icc c₁ d₁))
    (hm₂ : StrictMonoOn f₂ (Icc c₂ d₂) ∨ StrictAntiOn f₂ (Icc c₂ d₂))
    (hf₁_end : (f₁ c₁ = α ∧ f₁ d₁ = β) ∨ (f₁ c₁ = β ∧ f₁ d₁ = α))
    (hf₂_end : (f₂ c₂ = α ∧ f₂ d₂ = β) ∨ (f₂ c₂ = β ∧ f₂ d₂ = α))
    {x₀ x₁ : ℝ} (hx_end : (x₀ = c₁ ∧ x₁ = d₁) ∨ (x₀ = d₁ ∧ x₁ = c₁))
    {y₀ y₁ : ℝ} (hy_end : (y₀ = c₂ ∧ y₁ = d₂) ∨ (y₀ = d₂ ∧ y₁ = c₂))
    (hmatch₀ : f₁ x₀ = f₂ y₀) (hmatch₁ : f₁ x₁ = f₂ y₁) :
    ∃ γ₁ γ₂ : ℝ → ℝ, ContinuousOn γ₁ (Icc 0 1) ∧ ContinuousOn γ₂ (Icc 0 1) ∧
      γ₁ 0 = x₀ ∧ γ₁ 1 = x₁ ∧ γ₂ 0 = y₀ ∧ γ₂ 1 = y₁ ∧
      (∀ s ∈ Icc 0 1, γ₁ s ∈ Icc c₁ d₁ ∧ γ₂ s ∈ Icc c₂ d₂) ∧
      (∀ s ∈ Ioo 0 1, γ₁ s ∈ Ioo c₁ d₁ ∧ γ₂ s ∈ Ioo c₂ d₂) ∧
      (∀ s ∈ Icc 0 1, f₁ (γ₁ s) = f₂ (γ₂ s)) := by
  obtain ⟨g₁, hg₁_cont, hg₁_mem, hg₁_ioo, hg₁_end⟩ :=
    homeomorph_Icc_of_strictMonoOrAntiOn hcd₁ hc₁ hm₁ hf₁_end hαβ
  obtain ⟨g₂, hg₂_cont, hg₂_mem, hg₂_ioo, hg₂_end⟩ :=
    homeomorph_Icc_of_strictMonoOrAntiOn hcd₂ hc₂ hm₂ hf₂_end hαβ
  have h_ends : (f₁ x₀ = α ∧ f₁ x₁ = β) ∨ (f₁ x₀ = β ∧ f₁ x₁ = α) := by
    rcases hx_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hf₁_end
    · exact hf₁_end.symm.imp (fun h ↦ ⟨h.2, h.1⟩) (fun h ↦ ⟨h.2, h.1⟩)
  let σ : ℝ → ℝ := fun s ↦ (1 - s) * f₁ x₀ + s * f₁ x₁
  have hσ_cont : ContinuousOn σ (Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
      (continuousOn_id.mul continuousOn_const)
  have hσ0 : σ 0 = f₁ x₀ := by simp [σ]
  have hσ1 : σ 1 = f₁ x₁ := by simp [σ]
  have hσ_maps : MapsTo σ (Icc 0 1) (Icc α β) := by
    intro s hs
    rcases h_ends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · dsimp only [σ]; rw [h0, h1]
      exact ⟨by nlinarith [hs.1, hs.2, hαβ], by nlinarith [hs.1, hs.2, hαβ]⟩
    · dsimp only [σ]; rw [h0, h1]
      exact ⟨by nlinarith [hs.1, hs.2, hαβ], by nlinarith [hs.1, hs.2, hαβ]⟩
  have hσ_ioo : ∀ s ∈ Ioo 0 1, σ s ∈ Ioo α β := by
    intro s hs
    rcases h_ends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · dsimp only [σ]; rw [h0, h1]
      exact ⟨by nlinarith [hs.1, hs.2, hαβ], by nlinarith [hs.1, hs.2, hαβ]⟩
    · dsimp only [σ]; rw [h0, h1]
      exact ⟨by nlinarith [hs.1, hs.2, hαβ], by nlinarith [hs.1, hs.2, hαβ]⟩
  have hx₀_eq : g₁ (f₁ x₀) = x₀ := by
    rcases hx_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hg₁_end with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> simp [h1, h2, h3, h4]
  have hx₁_eq : g₁ (f₁ x₁) = x₁ := by
    rcases hx_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hg₁_end with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> simp [h1, h2, h3, h4]
  have hy₀_eq : g₂ (f₂ y₀) = y₀ := by
    rcases hy_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hg₂_end with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> simp [h1, h2, h3, h4]
  have hy₁_eq : g₂ (f₂ y₁) = y₁ := by
    rcases hy_end with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hg₂_end with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> simp [h1, h2, h3, h4]
  refine ⟨g₁ ∘ σ, g₂ ∘ σ, hg₁_cont.comp hσ_cont hσ_maps, hg₂_cont.comp hσ_cont hσ_maps,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.comp_apply, hσ0, hx₀_eq]
  · simp [Function.comp_apply, hσ1, hx₁_eq]
  · simp [Function.comp_apply, hσ0, hmatch₀, hy₀_eq]
  · simp [Function.comp_apply, hσ1, hmatch₁, hy₁_eq]
  · intro s hs
    exact ⟨(hg₁_mem (σ s) (hσ_maps hs)).1, (hg₂_mem (σ s) (hσ_maps hs)).1⟩
  · intro s hs
    exact ⟨hg₁_ioo (σ s) (hσ_ioo s hs), hg₂_ioo (σ s) (hσ_ioo s hs)⟩
  · intro s hs
    exact ((hg₁_mem (σ s) (hσ_maps hs)).2).trans ((hg₂_mem (σ s) (hσ_maps hs)).2).symm

/-- Handshaking-parity walk existence on a finite simple graph: if `v₀` has odd degree and
every vertex outside `{v₀, v₁}` has even degree, then `v₁` is reachable from `v₀`. -/
lemma exists_walk_of_endpoints_odd_other_even {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₀ v₁ : V}
    (hodd₀ : Odd (G.degree v₀)) (heven : ∀ v : V, v ≠ v₀ → v ≠ v₁ → Even (G.degree v)) :
    G.Reachable v₀ v₁ := by
  classical
  let C := G.connectedComponentMk v₀
  have hv₀C : v₀ ∈ C.supp := rfl
  let H := G.induce C.supp
  have hdeg_eq : ∀ v : C.supp, H.degree v = G.degree v.val := fun v ↦ by
    refine SimpleGraph.degree_induce_of_neighborSet_subset ?_
    intro w hw
    exact C.mem_supp_of_adj_mem_supp v.property hw
  have hodd_H : Odd (H.degree ⟨v₀, hv₀C⟩) := by rwa [hdeg_eq]
  obtain ⟨w, hwne, hwodd⟩ := H.exists_ne_odd_degree_of_exists_odd_degree ⟨v₀, hv₀C⟩ hodd_H
  have hw_eq : w.val = v₁ := by
    by_contra hnot
    have hw0 : w.val ≠ v₀ := fun h ↦ hwne (Subtype.ext h)
    have hweven : Even (G.degree w.val) := heven w.val hw0 hnot
    rw [← hdeg_eq w] at hweven
    exact (Nat.not_even_iff_odd.mpr hwodd) hweven
  have hreach_H : H.Reachable ⟨v₀, hv₀C⟩ w := by
    have hconn : H.Preconnected := (C.connected_toSimpleGraph).preconnected
    exact hconn ⟨v₀, hv₀C⟩ w
  have hreach_G : G.Reachable v₀ w.val :=
    hreach_H.map (SimpleGraph.Embedding.induce C.supp).toHom
  rwa [hw_eq] at hreach_G

/-- Concatenates `n` (`0 < n`) glued continuous equal-altitude path pairs on `[0, 1]` into a
single continuous equal-altitude path pair `(Γ₁, Γ₂)` on `[0, 1]`. -/
lemma concat_continuousOn_paths {n : ℕ} (hn : 0 < n)
    (γ₁ γ₂ : Fin n → ℝ → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hcont₁ : ∀ i : Fin n, ContinuousOn (γ₁ i) (Icc 0 1))
    (hcont₂ : ∀ i : Fin n, ContinuousOn (γ₂ i) (Icc 0 1))
    (hglue₁ : ∀ i : Fin (n - 1),
      γ₁ ⟨i, by omega⟩ 1 = γ₁ ⟨i + 1, by omega⟩ 0)
    (hglue₂ : ∀ i : Fin (n - 1),
      γ₂ ⟨i, by omega⟩ 1 = γ₂ ⟨i + 1, by omega⟩ 0)
    (heq : ∀ i : Fin n, ∀ s ∈ Icc 0 1, f₁ (γ₁ i s) = f₂ (γ₂ i s)) :
    ∃ Γ₁ Γ₂ : ℝ → ℝ, ContinuousOn Γ₁ (Icc 0 1) ∧ ContinuousOn Γ₂ (Icc 0 1) ∧
      Γ₁ 0 = γ₁ ⟨0, hn⟩ 0 ∧ Γ₂ 0 = γ₂ ⟨0, hn⟩ 0 ∧
      Γ₁ 1 = γ₁ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1 ∧
      Γ₂ 1 = γ₂ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ 1 ∧
      (∀ s ∈ Ioo 0 1, ∃ i : Fin n, ∃ t ∈ Icc (0 : ℝ) 1,
        ((t = 0 → 0 < (i : ℕ)) ∧ (t = 1 → (i : ℕ) + 1 < n)) ∧
        Γ₁ s = γ₁ i t ∧ Γ₂ s = γ₂ i t) ∧
      (∀ s ∈ Icc 0 1, f₁ (Γ₁ s) = f₂ (Γ₂ s)) := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m ih =>
    rcases m with _ | m
    · refine ⟨γ₁ 0, γ₂ 0, hcont₁ 0, hcont₂ 0, rfl, rfl, rfl, rfl, ?_, heq 0⟩
      intro s hs
      exact ⟨0, s, ⟨hs.1.le, hs.2.le⟩, ⟨fun h ↦ absurd h hs.1.ne', fun h ↦ absurd h hs.2.ne⟩,
        rfl, rfl⟩
    · have hm : 0 < m + 1 := Nat.succ_pos m
      let γ₁' : Fin (m + 1) → ℝ → ℝ := fun i ↦ γ₁ i.castSucc
      let γ₂' : Fin (m + 1) → ℝ → ℝ := fun i ↦ γ₂ i.castSucc
      have hglue₁' : ∀ i : Fin m, γ₁' ⟨i, by omega⟩ 1 = γ₁' ⟨i + 1, by omega⟩ 0 :=
        fun i ↦ hglue₁ ⟨i, by omega⟩
      have hglue₂' : ∀ i : Fin m, γ₂' ⟨i, by omega⟩ 1 = γ₂' ⟨i + 1, by omega⟩ 0 :=
        fun i ↦ hglue₂ ⟨i, by omega⟩
      obtain ⟨P₁, P₂, hcP₁, hcP₂, hP₁0, hP₂0, hP₁1, hP₂1, hPmem, hPeq⟩ :=
        ih hm γ₁' γ₂' (fun i ↦ hcont₁ i.castSucc) (fun i ↦ hcont₂ i.castSucc)
          hglue₁' hglue₂' (fun i ↦ heq i.castSucc)
      let i_last : Fin (m + 2) := Fin.last (m + 1)
      let Γ₁ : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then P₁ (2 * s) else γ₁ i_last (2 * s - 1)
      let Γ₂ : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then P₂ (2 * s) else γ₂ i_last (2 * s - 1)
      have hjoin₁ : P₁ 1 = γ₁ i_last 0 := by
        simpa [γ₁', i_last, Fin.last] using hP₁1.trans (hglue₁ (Fin.last m))
      have hjoin₂ : P₂ 1 = γ₂ i_last 0 := by
        simpa [γ₂', i_last, Fin.last] using hP₂1.trans (hglue₂ (Fin.last m))
      have hcont_seg : ∀ {P Q : ℝ → ℝ}, ContinuousOn P (Icc 0 1) → ContinuousOn Q (Icc 0 1) →
          P 1 = Q 0 → ContinuousOn (fun s ↦ if s ≤ 1 / 2 then P (2 * s) else Q (2 * s - 1))
            (Icc 0 1) := by
        intro P Q hcP hcQ hPQ
        have hcL : ContinuousOn (fun s ↦ if s ≤ 1 / 2 then P (2 * s) else Q (2 * s - 1))
            (Icc 0 (1 / 2)) := by
          have hmul : ContinuousOn (fun s : ℝ ↦ 2 * s) (Icc 0 (1 / 2)) :=
            continuousOn_const.mul continuousOn_id
          refine (hcP.comp hmul (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)).congr
            fun s hs ↦ ?_
          dsimp only [Function.comp_apply]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h]
        have hcR : ContinuousOn (fun s ↦ if s ≤ 1 / 2 then P (2 * s) else Q (2 * s - 1))
            (Icc (1 / 2) 1) := by
          have hlin : ContinuousOn (fun s : ℝ ↦ 2 * s - 1) (Icc (1 / 2) 1) :=
            (continuousOn_const.mul continuousOn_id).sub continuousOn_const
          refine (hcQ.comp hlin (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)).congr
            fun s hs ↦ ?_
          rcases eq_or_lt_of_le hs.1 with rfl | hlt
          · simp [hPQ]
          · dsimp only [Function.comp_apply]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hlt)]
        rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
        exact hcL.union_of_isClosed hcR isClosed_Icc isClosed_Icc
      refine ⟨Γ₁, Γ₂, hcont_seg hcP₁ (hcont₁ i_last) hjoin₁, hcont_seg hcP₂ (hcont₂ i_last) hjoin₂,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Γ₁, hP₁0, γ₁']
      · simp [Γ₂, hP₂0, γ₂']
      · dsimp only [Γ₁]
        rw [ite_eq_right_iff.mpr (by norm_num)]
        norm_num [i_last, Fin.last]
      · dsimp only [Γ₂]
        rw [ite_eq_right_iff.mpr (by norm_num)]
        norm_num [i_last, Fin.last]
      · intro s hs
        rcases lt_trichotomy s (1 / 2) with hs_lt | rfl | hs_gt
        · obtain ⟨i, t, ht, ⟨ht0, ht1⟩, h1, h2⟩ := hPmem (2 * s) ⟨by linarith [hs.1], by linarith⟩
          refine ⟨i.castSucc, t, ht, ⟨fun h ↦ ht0 h, fun _ ↦ by dsimp; omega⟩, ?_, ?_⟩
          · dsimp only [Γ₁]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_lt.le h]; exact h1
          · dsimp only [Γ₂]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_lt.le h]; exact h2
        · refine ⟨⟨m, by omega⟩, 1, right_mem_Icc.mpr zero_le_one,
            ⟨fun h ↦ by norm_num at h, fun _ ↦ by dsimp; omega⟩, ?_, ?_⟩
          · simp [Γ₁, hP₁1, γ₁']
          · simp [Γ₂, hP₂1, γ₂']
        · refine ⟨i_last, 2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩,
            ⟨fun _ ↦ by dsimp [i_last]; omega, fun h ↦ absurd h (by linarith [hs.2])⟩, ?_, ?_⟩
          · dsimp only [Γ₁]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs_gt)]
          · dsimp only [Γ₂]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hs_gt)]
      · intro s hs
        by_cases hhalf : s ≤ 1 / 2
        · dsimp only [Γ₁, Γ₂]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hhalf h,
            ite_eq_left_iff.mpr fun h ↦ absurd hhalf h]
          exact hPeq (2 * s) ⟨by linarith [hs.1], by linarith⟩
        · push Not at hhalf
          dsimp only [Γ₁, Γ₂]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hhalf),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hhalf)]
          exact heq i_last (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩

/-- Directed adjacency relation on grid vertices `(r₀, s₀) : Fin (M + 1) × Fin (N + 1)` induced by
matching value-intervals `k₁ r = k₂ s` of two level-indexed partitions. -/
def GridDirStep {M N K : ℕ} (u : Fin (M + 1) → ℝ) (v : Fin (N + 1) → ℝ)
    (f₁ f₂ : ℝ → ℝ) (k₁ : Fin M → Fin K) (k₂ : Fin N → Fin K)
    (p q : Fin (M + 1) × Fin (N + 1)) : Prop :=
  ∃ (r : Fin M) (s : Fin N), k₁ r = k₂ s ∧
    f₁ (u p.1) = f₂ (v p.2) ∧ f₁ (u q.1) = f₂ (v q.2) ∧ p ≠ q ∧
    (p.1 = r.castSucc ∨ p.1 = r.succ) ∧ (q.1 = r.castSucc ∨ q.1 = r.succ) ∧
    (p.2 = s.castSucc ∨ p.2 = s.succ) ∧ (q.2 = s.castSucc ∨ q.2 = s.succ)

/-- Symmetry of the matching-cell adjacency relation `GridDirStep`. -/
lemma gridDirStep_symm {M N K : ℕ} {u : Fin (M + 1) → ℝ} {v : Fin (N + 1) → ℝ}
    {f₁ f₂ : ℝ → ℝ} {k₁ : Fin M → Fin K} {k₂ : Fin N → Fin K}
    {p q : Fin (M + 1) × Fin (N + 1)}
    (h : GridDirStep u v f₁ f₂ k₁ k₂ p q) : GridDirStep u v f₁ f₂ k₁ k₂ q p := by
  rcases h with ⟨r, s, hks, hp, hq, hpq, hp1, hq1, hp2, hq2⟩
  exact ⟨r, s, hks, hq, hp, hpq.symm, hq1, hp1, hq2, hp2⟩

/-- In any matching cell `(r, s)` with a matching corner `p`, there exists a unique distinct
matching corner `q ≠ p` of the cell rectangle `{r, r + 1} × {s, s + 1}`. -/
lemma gridCell_pair {M N K : ℕ} {u : Fin (M + 1) → ℝ} {v : Fin (N + 1) → ℝ}
    {z : Fin (K + 1) → ℝ} (hz : StrictMono z)
    {f₁ f₂ : ℝ → ℝ} {k₁ : Fin M → Fin K} {k₂ : Fin N → Fin K}
    (hk₁ : ∀ r, (f₁ (u r.castSucc) = z (k₁ r).castSucc ∧ f₁ (u r.succ) = z (k₁ r).succ) ∨
      (f₁ (u r.castSucc) = z (k₁ r).succ ∧ f₁ (u r.succ) = z (k₁ r).castSucc))
    (hk₂ : ∀ s, (f₂ (v s.castSucc) = z (k₂ s).castSucc ∧ f₂ (v s.succ) = z (k₂ s).succ) ∨
      (f₂ (v s.castSucc) = z (k₂ s).succ ∧ f₂ (v s.succ) = z (k₂ s).castSucc))
    (r : Fin M) (s : Fin N) (p : Fin (M + 1) × Fin (N + 1))
    (hks : k₁ r = k₂ s) (hp : f₁ (u p.1) = f₂ (v p.2))
    (hr0 : p.1 = r.castSucc ∨ p.1 = r.succ) (hs0 : p.2 = s.castSucc ∨ p.2 = s.succ) :
    ∃! q : Fin (M + 1) × Fin (N + 1), q ≠ p ∧
      (q.1 = r.castSucc ∨ q.1 = r.succ) ∧ (q.2 = s.castSucc ∨ q.2 = s.succ) ∧
      f₁ (u q.1) = f₂ (v q.2) := by
  rcases p with ⟨r0, s0⟩
  let r' : Fin (M + 1) := if r0 = r.castSucc then r.succ else r.castSucc
  let s' : Fin (N + 1) := if s0 = s.castSucc then s.succ else s.castSucc
  have h1 := hk₁ r
  have h2 : (f₂ (v s.castSucc) = z (k₁ r).castSucc ∧ f₂ (v s.succ) = z (k₁ r).succ) ∨
      (f₂ (v s.castSucc) = z (k₁ r).succ ∧ f₂ (v s.succ) = z (k₁ r).castSucc) :=
    hks ▸ hk₂ s
  have hne_z : z (k₁ r).castSucc ≠ z (k₁ r).succ :=
    (hz (Fin.castSucc_lt_succ)).ne
  have hval1 : f₁ (u r') ≠ f₁ (u r0) := by
    rcases hr0 with rfl | rfl
    · have hr' : r' = r.succ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [hr']
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; exact hne_z.symm
      · rw [ha, hb]; exact hne_z
    · have hr' : r' = r.castSucc := ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_lt_succ).ne'
      rw [hr']
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; exact hne_z
      · rw [ha, hb]; exact hne_z.symm
  have hval2 : f₂ (v s') ≠ f₂ (v s0) := by
    rcases hs0 with rfl | rfl
    · have hs' : s' = s.succ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [hs']
      rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; exact hne_z.symm
      · rw [ha, hb]; exact hne_z
    · have hs' : s' = s.castSucc := ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_lt_succ).ne'
      rw [hs']
      rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; exact hne_z
      · rw [ha, hb]; exact hne_z.symm
  have hmatch' : f₁ (u r') = f₂ (v s') := by
    classical
    have hz_pair : ∀ w ∈ ({z (k₁ r).castSucc, z (k₁ r).succ} : Finset ℝ),
        w ≠ f₁ (u r0) → w = f₁ (u r') := by
      intro w hw hne
      rcases hr0 with rfl | rfl
      · have hr' : r' = r.succ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        rw [hr']
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact absurd ha.symm hne
          · rw [Finset.mem_singleton.mp hw, hb]
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · rw [hb]
          · exact absurd ((Finset.mem_singleton.mp hw).trans ha.symm) hne
      · have hr' : r' = r.castSucc :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_lt_succ).ne'
        rw [hr']
        rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · rw [ha]
          · exact absurd ((Finset.mem_singleton.mp hw).trans hb.symm) hne
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact absurd hb.symm hne
          · rw [Finset.mem_singleton.mp hw, ha]
    have hvs'_mem : f₂ (v s') ∈ ({z (k₁ r).castSucc, z (k₁ r).succ} : Finset ℝ) := by
      rcases hs0 with rfl | rfl
      · have hs' : s' = s.succ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        rw [hs']
        rcases h2 with ⟨_, hb⟩ | ⟨_, hb⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hb)
        · exact Finset.mem_insert.mpr (Or.inl hb)
      · have hs' : s' = s.castSucc :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_lt_succ).ne'
        rw [hs']
        rcases h2 with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact Finset.mem_insert.mpr (Or.inl ha)
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ha)
    exact (hz_pair _ hvs'_mem (fun heq ↦ hval2 (heq.trans hp))).symm
  refine ⟨(r', s'), ⟨?_, ?_, ?_, hmatch'⟩, fun ⟨rq, sq⟩ ⟨hqne, hrq, hsq, hfq⟩ ↦ ?_⟩
  · intro heq
    have hr_eq : r' = r0 := congrArg Prod.fst heq
    exact hval1 (congrArg (fun x ↦ f₁ (u x)) hr_eq)
  · rcases hr0 with rfl | rfl
    · exact Or.inr (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
    · exact Or.inl (ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_lt_succ).ne')
  · rcases hs0 with rfl | rfl
    · exact Or.inr (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
    · exact Or.inl (ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_lt_succ).ne')
  · have hq1_ne : rq ≠ r0 := by
      intro hrq0
      have hsq_ne : sq ≠ s0 := fun hsq0 ↦ hqne (Prod.ext hrq0 hsq0)
      have hfq2 : f₂ (v sq) ≠ f₂ (v s0) := by
        rcases hs0 with rfl | rfl <;> rcases hsq with rfl | rfl
        · exact absurd rfl hsq_ne
        · rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb]; rw [ha, hb]] <;>
            [exact hne_z.symm; exact hne_z]
        · rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb]; rw [ha, hb]] <;>
            [exact hne_z; exact hne_z.symm]
        · exact absurd rfl hsq_ne
      exact hfq2 (hfq.symm.trans (congrArg (fun x ↦ f₁ (u x)) hrq0 ▸ hp))
    have hq2_ne : sq ≠ s0 := by
      intro hsq0
      have hfq1 : f₁ (u rq) ≠ f₁ (u r0) := by
        rcases hr0 with rfl | rfl <;> rcases hrq with rfl | rfl
        · exact absurd rfl hq1_ne
        · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb]; rw [ha, hb]] <;>
            [exact hne_z.symm; exact hne_z]
        · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb]; rw [ha, hb]] <;>
            [exact hne_z; exact hne_z.symm]
        · exact absurd rfl hq1_ne
      exact hfq1 (hfq.trans (congrArg (fun y ↦ f₂ (v y)) hsq0 ▸ hp.symm))
    have hrq_eq : rq = r' := by
      dsimp [r']
      split_ifs with h
      · exact hrq.resolve_left (h ▸ hq1_ne)
      · exact hrq.resolve_right (hr0.resolve_left h ▸ hq1_ne)
    have hsq_eq : sq = s' := by
      dsimp [s']
      split_ifs with h
      · exact hsq.resolve_left (h ▸ hq2_ne)
      · exact hsq.resolve_right (hs0.resolve_left h ▸ hq2_ne)
    exact Prod.ext hrq_eq hsq_eq

/-- Any pair of distinct matching corners `{p, q}` determines the enclosing cell `(r, s)`
uniquely. -/
lemma gridCell_unique {M N K : ℕ} {u : Fin (M + 1) → ℝ} {v : Fin (N + 1) → ℝ}
    {z : Fin (K + 1) → ℝ} (hz : StrictMono z)
    {f₁ f₂ : ℝ → ℝ} {k₁ : Fin M → Fin K} {k₂ : Fin N → Fin K}
    (hk₁ : ∀ r, (f₁ (u r.castSucc) = z (k₁ r).castSucc ∧ f₁ (u r.succ) = z (k₁ r).succ) ∨
      (f₁ (u r.castSucc) = z (k₁ r).succ ∧ f₁ (u r.succ) = z (k₁ r).castSucc))
    (hk₂ : ∀ s, (f₂ (v s.castSucc) = z (k₂ s).castSucc ∧ f₂ (v s.succ) = z (k₂ s).succ) ∨
      (f₂ (v s.castSucc) = z (k₂ s).succ ∧ f₂ (v s.succ) = z (k₂ s).castSucc))
    {p q : Fin (M + 1) × Fin (N + 1)} {r r' : Fin M} {s s' : Fin N}
    (hpq : p ≠ q) (hp : f₁ (u p.1) = f₂ (v p.2)) (hq : f₁ (u q.1) = f₂ (v q.2))
    (hp1 : p.1 = r.castSucc ∨ p.1 = r.succ) (hq1 : q.1 = r.castSucc ∨ q.1 = r.succ)
    (hp2 : p.2 = s.castSucc ∨ p.2 = s.succ) (hq2 : q.2 = s.castSucc ∨ q.2 = s.succ)
    (hp1' : p.1 = r'.castSucc ∨ p.1 = r'.succ) (hq1' : q.1 = r'.castSucc ∨ q.1 = r'.succ)
    (hp2' : p.2 = s'.castSucc ∨ p.2 = s'.succ) (hq2' : q.2 = s'.castSucc ∨ q.2 = s'.succ) :
    r = r' ∧ s = s' := by
  have hq1_ne : q.1 ≠ p.1 := by
    intro heq
    have hq2_eq : q.2 ≠ p.2 := fun heq2 ↦ hpq (Prod.ext heq.symm heq2.symm)
    have h2 := hk₂ s
    have hne_z : z (k₂ s).castSucc ≠ z (k₂ s).succ := (hz (Fin.castSucc_lt_succ)).ne
    have hfq2 : f₂ (v q.2) ≠ f₂ (v p.2) := by
      rcases hp2 with h2p | h2p <;> rcases hq2 with h2q | h2q
      · exact absurd (h2q.trans h2p.symm) hq2_eq
      · rw [h2p, h2q]; rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb]; rw [ha, hb]] <;>
          [exact hne_z.symm; exact hne_z]
      · rw [h2p, h2q]; rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb]; rw [ha, hb]] <;>
          [exact hne_z; exact hne_z.symm]
      · exact absurd (h2q.trans h2p.symm) hq2_eq
    exact hfq2 (hq.symm.trans (congrArg (fun x ↦ f₁ (u x)) heq ▸ hp))
  have hq2_ne : q.2 ≠ p.2 := by
    intro heq
    have h1 := hk₁ r
    have hne_z : z (k₁ r).castSucc ≠ z (k₁ r).succ := (hz (Fin.castSucc_lt_succ)).ne
    have hfq1 : f₁ (u q.1) ≠ f₁ (u p.1) := by
      rcases hp1 with h1p | h1p <;> rcases hq1 with h1q | h1q
      · exact absurd (h1q.trans h1p.symm) hq1_ne
      · rw [h1p, h1q]; rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb]; rw [ha, hb]] <;>
          [exact hne_z.symm; exact hne_z]
      · rw [h1p, h1q]; rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb]; rw [ha, hb]] <;>
          [exact hne_z; exact hne_z.symm]
      · exact absurd (h1q.trans h1p.symm) hq1_ne
    exact hfq1 (hq.trans (congrArg (fun y ↦ f₂ (v y)) heq ▸ hp.symm))
  have hr_eq : r = r' := by
    rcases hp1 with h1p | h1p <;> rcases hq1 with h1q | h1q <;>
      rcases hp1' with h1p' | h1p' <;> rcases hq1' with h1q' | h1q'
    · exact absurd (h1q.trans h1p.symm) hq1_ne
    · exact absurd (h1q.trans h1p.symm) hq1_ne
    · exact absurd (h1q.trans h1p.symm) hq1_ne
    · exact absurd (h1q.trans h1p.symm) hq1_ne
    · exact absurd (h1q'.trans h1p'.symm) hq1_ne
    · ext; have := h1p.symm.trans h1p'; simpa using congrArg Fin.val this
    · have h_1 := congrArg Fin.val (h1p.symm.trans h1p')
      have h_2 := congrArg Fin.val (h1q.symm.trans h1q')
      dsimp at h_1 h_2; ext; omega
    · exact absurd (h1p'.trans h1q'.symm) hq1_ne.symm
    · exact absurd (h1q'.trans h1p'.symm) hq1_ne
    · have h_1 := congrArg Fin.val (h1p.symm.trans h1p')
      have h_2 := congrArg Fin.val (h1q.symm.trans h1q')
      dsimp at h_1 h_2; ext; omega
    · ext; have := h1q.symm.trans h1q'; simpa using congrArg Fin.val this
    · exact absurd (h1p'.trans h1q'.symm) hq1_ne.symm
    · exact absurd (h1p.trans h1q.symm) hq1_ne.symm
    · exact absurd (h1p.trans h1q.symm) hq1_ne.symm
    · exact absurd (h1p.trans h1q.symm) hq1_ne.symm
    · exact absurd (h1p.trans h1q.symm) hq1_ne.symm
  have hs_eq : s = s' := by
    rcases hp2 with h2p | h2p <;> rcases hq2 with h2q | h2q <;>
      rcases hp2' with h2p' | h2p' <;> rcases hq2' with h2q' | h2q'
    · exact absurd (h2q.trans h2p.symm) hq2_ne
    · exact absurd (h2q.trans h2p.symm) hq2_ne
    · exact absurd (h2q.trans h2p.symm) hq2_ne
    · exact absurd (h2q.trans h2p.symm) hq2_ne
    · exact absurd (h2q'.trans h2p'.symm) hq2_ne
    · ext; have := h2p.symm.trans h2p'; simpa using congrArg Fin.val this
    · have h_1 := congrArg Fin.val (h2p.symm.trans h2p')
      have h_2 := congrArg Fin.val (h2q.symm.trans h2q')
      dsimp at h_1 h_2; ext; omega
    · exact absurd (h2p'.trans h2q'.symm) hq2_ne.symm
    · exact absurd (h2q'.trans h2p'.symm) hq2_ne
    · have h_1 := congrArg Fin.val (h2p.symm.trans h2p')
      have h_2 := congrArg Fin.val (h2q.symm.trans h2q')
      dsimp at h_1 h_2; ext; omega
    · ext; have := h2q.symm.trans h2q'; simpa using congrArg Fin.val this
    · exact absurd (h2p'.trans h2q'.symm) hq2_ne.symm
    · exact absurd (h2p.trans h2q.symm) hq2_ne.symm
    · exact absurd (h2p.trans h2q.symm) hq2_ne.symm
    · exact absurd (h2p.trans h2q.symm) hq2_ne.symm
    · exact absurd (h2p.trans h2q.symm) hq2_ne.symm
  exact ⟨hr_eq, hs_eq⟩

/-- Exact vertex-degree formula in the matching-cell graph: non-matching grid vertices have
degree `0`, while matching grid vertices have degree equal to the number of incident matching
cells `(r, s)`. -/
lemma gridDegree_eq_card_filter_and_zero {M N K : ℕ} {u : Fin (M + 1) → ℝ} {v : Fin (N + 1) → ℝ}
    {z : Fin (K + 1) → ℝ} (hz : StrictMono z)
    {f₁ f₂ : ℝ → ℝ} {k₁ : Fin M → Fin K} {k₂ : Fin N → Fin K}
    (hk₁ : ∀ r, (f₁ (u r.castSucc) = z (k₁ r).castSucc ∧ f₁ (u r.succ) = z (k₁ r).succ) ∨
      (f₁ (u r.castSucc) = z (k₁ r).succ ∧ f₁ (u r.succ) = z (k₁ r).castSucc))
    (hk₂ : ∀ s, (f₂ (v s.castSucc) = z (k₂ s).castSucc ∧ f₂ (v s.succ) = z (k₂ s).succ) ∨
      (f₂ (v s.castSucc) = z (k₂ s).succ ∧ f₂ (v s.succ) = z (k₂ s).castSucc))
    (G : SimpleGraph (Fin (M + 1) × Fin (N + 1))) [DecidableRel G.Adj]
    (hG : G = SimpleGraph.fromRel (GridDirStep u v f₁ f₂ k₁ k₂)) :
    ∀ p : Fin (M + 1) × Fin (N + 1),
      (f₁ (u p.1) = f₂ (v p.2) →
        G.degree p = (Finset.univ.filter fun rs : Fin M × Fin N ↦
          k₁ rs.1 = k₂ rs.2 ∧ (p.1 = rs.1.castSucc ∨ p.1 = rs.1.succ) ∧
            (p.2 = rs.2.castSucc ∨ p.2 = rs.2.succ)).card) ∧
      (f₁ (u p.1) ≠ f₂ (v p.2) → G.degree p = 0) := by
  subst hG
  intro p
  have hadj_iff : ∀ a b, (SimpleGraph.fromRel (GridDirStep u v f₁ f₂ k₁ k₂)).Adj a b ↔
      GridDirStep u v f₁ f₂ k₁ k₂ a b := fun a b ↦ by
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h1 | h2⟩
      · exact h1
      · exact gridDirStep_symm h2
    · intro h
      rcases h with ⟨r, s, hks, ha, hb, hab, ha1, hb1, ha2, hb2⟩
      exact ⟨hab, Or.inl ⟨r, s, hks, ha, hb, hab, ha1, hb1, ha2, hb2⟩⟩
  constructor
  · intro hp
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun q hq ↦
        let h := (hadj_iff p q).mp ((SimpleGraph.mem_neighborFinset _ p q).mp hq)
        (Classical.choose h, Classical.choose (Classical.choose_spec h)))
      (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun rs hrs ↦ ?_)
    · dsimp only
      have h := (hadj_iff p q).mp ((SimpleGraph.mem_neighborFinset _ p q).mp hq)
      have hs := Classical.choose_spec (Classical.choose_spec h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1, hs.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩
    · dsimp only at heq
      have h₁ := (hadj_iff p q₁).mp ((SimpleGraph.mem_neighborFinset _ p q₁).mp hq₁)
      have hs₁ := Classical.choose_spec (Classical.choose_spec h₁)
      have h₂ := (hadj_iff p q₂).mp ((SimpleGraph.mem_neighborFinset _ p q₂).mp hq₂)
      have hs₂ := Classical.choose_spec (Classical.choose_spec h₂)
      have hr_eq : Classical.choose h₁ = Classical.choose h₂ := congrArg Prod.fst heq
      have hs_eq : Classical.choose (Classical.choose_spec h₁) =
          Classical.choose (Classical.choose_spec h₂) := congrArg Prod.snd heq
      obtain ⟨_, _, huniq⟩ := gridCell_pair hz hk₁ hk₂ (Classical.choose h₁)
        (Classical.choose (Classical.choose_spec h₁)) p hs₁.1 hp
        hs₁.2.2.2.2.1 hs₁.2.2.2.2.2.2.1
      have eq1 := huniq q₁ ⟨hs₁.2.2.2.1.symm, hs₁.2.2.2.2.2.1, hs₁.2.2.2.2.2.2.2, hs₁.2.2.1⟩
      have eq2 := huniq q₂ ⟨hs₂.2.2.2.1.symm, hr_eq ▸ hs₂.2.2.2.2.2.1,
        hs_eq ▸ hs₂.2.2.2.2.2.2.2, hs₂.2.2.1⟩
      exact eq1.trans eq2.symm
    · rcases Finset.mem_filter.mp hrs with ⟨-, hks, hp1, hp2⟩
      obtain ⟨q, ⟨hqne, hq1, hq2, hfq⟩, -⟩ :=
        gridCell_pair hz hk₁ hk₂ rs.1 rs.2 p hks hp hp1 hp2
      have hadj : (SimpleGraph.fromRel (GridDirStep u v f₁ f₂ k₁ k₂)).Adj p q := (hadj_iff p q).mpr
        ⟨rs.1, rs.2, hks, hp, hfq, hqne.symm, hp1, hq1, hp2, hq2⟩
      refine ⟨q, (SimpleGraph.mem_neighborFinset _ p q).mpr hadj, ?_⟩
      have h := (hadj_iff p q).mp hadj
      have hs := Classical.choose_spec (Classical.choose_spec h)
      obtain ⟨hr_eq, hs_eq⟩ := gridCell_unique hz hk₁ hk₂ hqne.symm hp hfq hs.2.2.2.2.1
        hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2 hp1 hq1 hp2 hq2
      exact Prod.ext hr_eq hs_eq
  · intro hne
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro q hq
    have h := (hadj_iff p q).mp ((SimpleGraph.mem_neighborFinset _ p q).mp hq)
    rcases h with ⟨_, _, _, hp, -⟩
    exact hne hp

end MountainClimbing

end
