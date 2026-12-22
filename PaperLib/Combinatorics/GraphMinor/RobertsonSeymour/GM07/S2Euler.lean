/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S2EulerPart1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S2Base
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.DrawingOps
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialBasics
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.CapCoh
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Classification
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.Cuffs
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.SideCut
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.SurfacePull

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S2Euler`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S2EulerPart1`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM07
open Set Topology Metric Filter PaperLib.GraphMinor.Surface
universe u
variable {S : Type u} [TopologicalSpace S]
namespace Net
local notation "K" => ZMod 2

/-- If a local cocycle `ψ : S → S → K` has a primitive `d : N.D → K` of `pbk N.φ ψ` on `univ : Set
N.D`
that satisfies `d (N.f i t) = d (N.g i t)` for all `i, t`, then `CohRel ψ 0`. -/
private theorem cohRel_of_prim_fib [T2Space S] (N : Net S) {ψ : S → S → K} (hψ : IsCoc ψ)
    {d : N.D → K} (hd : Prim (pbk N.φ ψ) univ d)
    (hfg : ∀ (i : Fin N.r) (t : unitInterval), d (N.f i t) = d (N.g i t)) :
    CohRel ψ 0 := by
  have : CompactSpace N.D := N.isSurface_D.1
  let R : N.D → N.D → Prop := fun a b =>
    ∃ (j : Fin N.r) (s : unitInterval), a = N.f j s ∧ b = N.g j s
  have hrel_eq : ∀ x y : N.D, Relation.EqvGen R x y → d x = d y := by
    intro x y hrel
    induction hrel with
    | rel a b hab =>
      rcases hab with ⟨i, t, rfl, rfl⟩
      exact hfg i t
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hfib : ∀ x y : N.D, N.φ x = N.φ y → d x = d y :=
    fun x y hxy => hrel_eq x y ((N.bd_eq_iff x y).mp hxy)
  choose r hr using N.quotientMap_φ.surjective
  let h : S → K := fun p => d (r p)
  have hφ : ∀ x : N.D, h (N.φ x) = d x := fun x => hfib (r (N.φ x)) x (hr (N.φ x))
  have hex_W : ∀ z : N.D, ∃ W : Set N.D, IsOpen W ∧ z ∈ W ∧
      ∀ a ∈ W, ∀ b ∈ W, ψ (N.φ a) (N.φ b) = d a + d b := by
    intro z
    obtain ⟨W₀, hW₀, h1⟩ := hd z (mem_univ z)
    obtain ⟨W, hW_sub, hW_open, hzW⟩ := mem_nhds_iff.mp hW₀
    exact ⟨W, hW_open, hzW, fun a ha b hb => h1 a ⟨hW_sub ha, trivial⟩ b ⟨hW_sub hb, trivial⟩⟩
  choose W hW_open hzW hW_eq using hex_W
  obtain ⟨N_coc, hN_coc, hcoc⟩ := hψ
  have hφ_closed : IsClosedMap N.φ := N.quotientMap_φ.continuous.isClosedMap
  have hex_V : ∀ p : S, ∃ V : Set S, IsOpen V ∧ p ∈ V ∧
      ∀ x ∈ V, ∀ y ∈ V, ψ x y = h y - h x := by
    intro p
    let U_p : Set N.D := ⋃ z ∈ N.φ ⁻¹' {p}, W z
    have hUp_open : IsOpen U_p := isOpen_biUnion fun z _ => hW_open z
    let V₁ : Set S := (N.φ '' U_pᶜ)ᶜ
    have hV₁_open : IsOpen V₁ := (hφ_closed _ hUp_open.isClosed_compl).isOpen_compl
    have hpV₁ : p ∈ V₁ := by
      rintro ⟨z, hz, rfl⟩
      exact hz (mem_iUnion₂.mpr ⟨z, rfl, hzW z⟩)
    obtain ⟨u₁, hu₁, u₂, hu₂, hu_sub⟩ := mem_nhds_prod_iff.mp (hN_coc p)
    obtain ⟨V₂, hV₂_sub, hV₂_open, hpV₂⟩ := mem_nhds_iff.mp (Filter.inter_mem hu₁ hu₂)
    refine ⟨V₁ ∩ V₂, hV₁_open.inter hV₂_open, ⟨hpV₁, hpV₂⟩, fun x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ => ?_⟩
    have hxp : ψ x p = h x + h p := by
      obtain ⟨a, rfl⟩ := N.quotientMap_φ.surjective x
      have haU : a ∈ U_p := by
        by_contra hna
        exact hx₁ ⟨a, hna, rfl⟩
      obtain ⟨z, hz, haW⟩ := mem_iUnion₂.mp haU
      have hpz : N.φ z = p := hz
      rw [← hpz, hW_eq z a haW z (hzW z), hφ a, hφ z]
    have hpy : ψ p y = h p + h y := by
      obtain ⟨b, rfl⟩ := N.quotientMap_φ.surjective y
      have hbU : b ∈ U_p := by
        by_contra hnb
        exact hy₁ ⟨b, hnb, rfl⟩
      obtain ⟨z, hz, hbW⟩ := mem_iUnion₂.mp hbU
      have hpz : N.φ z = p := hz
      rw [← hpz, hW_eq z z (hzW z) b hbW, hφ z, hφ b]
    have hxy_coc := hcoc x p y
      (hu_sub ⟨(hV₂_sub hx₂).1, (hV₂_sub hpV₂).2⟩)
      (hu_sub ⟨(hV₂_sub hpV₂).1, (hV₂_sub hy₂).2⟩)
      (hu_sub ⟨(hV₂_sub hx₂).1, (hV₂_sub hy₂).2⟩)
    rw [← hxy_coc, hxp, hpy, CharTwo.sub_eq_add]
    have hring : (h x + h p) + (h p + h y) = (h p + h p) + (h y + h x) := by ring
    rw [hring, CharTwo.add_self_eq_zero, zero_add]
  choose V hV_open hpV hV_eq using hex_V
  refine ⟨h, ⋃ p : S, V p ×ˢ V p, ?_, ?_⟩
  · intro p
    exact Filter.mem_of_superset ((hV_open p).prod (hV_open p) |>.mem_nhds ⟨hpV p, hpV p⟩)
      (subset_iUnion (fun q => V q ×ˢ V q) p)
  · rintro x y hxy
    obtain ⟨p, hxV, hyV⟩ := mem_iUnion.mp hxy
    simpa using hV_eq p x hxV y hyV

/-- Along any seam `i : Fin N.r`, a primitive `g` of `pbk N.φ ψ` on `univ : Set N.D` has constant
jump `g (N.f i t) + g (N.g i t) = g (N.f i 0) + g (N.g i 0)` for all `t : unitInterval`, and in
particular `g (N.f i 0) + g (N.f i 1) = g (N.g i 0) + g (N.g i 1)`. -/
private theorem prim_seam_jump_const (N : Net S) {ψ : S → S → K} {g : N.D → K}
    (hg : Prim (pbk N.φ ψ) univ g) (i : Fin N.r) :
    (∀ t : unitInterval, g (N.f i t) + g (N.g i t) = g (N.f i 0) + g (N.g i 0)) ∧
      g (N.f i 0) + g (N.f i 1) = g (N.g i 0) + g (N.g i 1) := by
  have hpf : Prim (pbk (N.φ ∘ N.f i) ψ) univ (g ∘ N.f i) := by
    intro t _
    obtain ⟨W, hW, h1⟩ := hg (N.f i t) (mem_univ _)
    refine ⟨N.f i ⁻¹' W, (N.f i).continuous.continuousAt.preimage_mem_nhds hW,
      fun s hs s' hs' => h1 (N.f i s) ⟨hs.1, trivial⟩ (N.f i s') ⟨hs'.1, trivial⟩⟩
  have hpg : Prim (pbk (N.φ ∘ N.f i) ψ) univ (g ∘ N.g i) := by
    intro t _
    obtain ⟨W, hW, h1⟩ := hg (N.g i t) (mem_univ _)
    refine ⟨N.g i ⁻¹' W, (N.g i).continuous.continuousAt.preimage_mem_nhds hW,
      fun s hs s' hs' => ?_⟩
    change ψ (N.φ (N.f i s)) (N.φ (N.f i s')) = g (N.g i s) + g (N.g i s')
    rw [N.φ_f_eq_φ_g i s, N.φ_f_eq_φ_g i s']
    exact h1 (N.g i s) ⟨hs.1, trivial⟩ (N.g i s') ⟨hs'.1, trivial⟩
  have hconst : ∀ t : unitInterval, g (N.f i t) + g (N.g i t) = g (N.f i 0) + g (N.g i 0) :=
    fun t => hpf.const hpg isPreconnected_univ Subset.rfl Subset.rfl trivial trivial
  refine ⟨hconst, ?_⟩
  have h1 := hconst 1
  have h2 : (g (N.f i 0) + g (N.f i 1)) + (g (N.g i 0) + g (N.g i 1)) =
      (g (N.f i 0) + g (N.g i 0)) + (g (N.f i 1) + g (N.g i 1)) := by ring
  refine CharTwo.add_eq_zero.mp ?_
  rw [h2, h1, CharTwo.add_self_eq_zero]

/-- Two local cocycles `φ, φ'` that vanish near the diagonal of `bd S` with primitives `g, g'` on
`univ : Set N.D` satisfy `CohRel φ φ'` if and only if their seam voltage difference
`i ↦ (g (N.f i 0) + g (N.f i 1)) + (g' (N.f i 0) + g' (N.f i 1))` lies in `LinearMap.range N.δ`. -/
private theorem cohRel_iff_mem_range_δ (hS : IsSurface S) (N : Net S) (hpos : 0 < N.r)
    {φ φ' : S → S → K} (hφ : IsCoc φ) (hφ' : IsCoc φ')
    {N_bd N'_bd : Set (S × S)} (hN_bd : NearDiag N_bd) (hN'_bd : NearDiag N'_bd)
    (hbd : ∀ x ∈ bd S, ∀ y ∈ bd S, (x, y) ∈ N_bd → φ x y = 0)
    (hbd' : ∀ x ∈ bd S, ∀ y ∈ bd S, (x, y) ∈ N'_bd → φ' x y = 0)
    {g g' : N.D → K} (hg : Prim (pbk N.φ φ) univ g) (hg' : Prim (pbk N.φ φ') univ g') :
    CohRel φ φ' ↔
      (fun i : Fin N.r => (g (N.f i 0) + g (N.f i 1)) + (g' (N.f i 0) + g' (N.f i 1))) ∈
        LinearMap.range N.δ := by
  have : T2Space S := hS.2.1
  constructor
  · rintro ⟨k, N_rel, hN_rel, hrel⟩
    have hk_cuff : ∀ C ∈ cuffs S, ∀ x : N.seamV, x.val ∈ C → ∀ y : N.seamV, y.val ∈ C →
        k x.val = k y.val := by
      intro C hC x hxC y hyC
      have hC_sub : C ⊆ bd S := by
        obtain ⟨z, hz, rfl⟩ := hC
        exact connectedComponentIn_subset _ _
      refine const_of_locally ((cuff_statement S hS).2.2 C hC).isPreconnected
        (u := k) (fun p hp => ?_) hxC hyC
      have hM : NearDiag (N_rel ∩ N_bd ∩ N'_bd) := (hN_rel.inter hN_bd).inter hN'_bd
      have hMp : (fun q => (p, q)) ⁻¹' (N_rel ∩ N_bd ∩ N'_bd) ∈ 𝓝 p :=
        (Continuous.prodMk_right p).continuousAt.preimage_mem_nhds (hM p)
      refine ⟨_, hMp, fun q ⟨⟨⟨hq_rel, hq_bd⟩, hq_bd'⟩, hqC⟩ => ?_⟩
      have hp_bd : p ∈ bd S := hC_sub hp
      have hq_bdS : q ∈ bd S := hC_sub hqC
      have hr := hrel p q hq_rel
      rw [hbd p hp_bd q hq_bdS hq_bd, hbd' p hp_bd q hq_bdS hq_bd', sub_zero,
        CharTwo.sub_eq_add] at hr
      exact CharTwo.add_eq_zero.mp hr.symm
    let w : N.wBd := ⟨fun v => k v.val, hk_cuff⟩
    refine ⟨w, ?_⟩
    ext i
    have hc := const_of_locally (isPreconnected_range (N.f i).continuous)
      (u := fun x => g x + g' x + k (N.φ x)) (fun p _ => by
        obtain ⟨W, hW, h1⟩ := hg p trivial
        obtain ⟨W', hW', h2⟩ := hg' p trivial
        have hNp : (fun x => (N.φ p, N.φ x)) ⁻¹' N_rel ∈ 𝓝 p :=
          (Continuous.prodMk_right (N.φ p) |>.comp
              N.quotientMap_φ.continuous).continuousAt.preimage_mem_nhds
            (hN_rel (N.φ p))
        refine ⟨W ∩ W' ∩ _, Filter.inter_mem (Filter.inter_mem hW hW') hNp, fun x hx => ?_⟩
        have h3 := h1 p ⟨mem_of_mem_nhds hW, trivial⟩ x ⟨hx.1.1.1, trivial⟩
        have h4 := h2 p ⟨mem_of_mem_nhds hW', trivial⟩ x ⟨hx.1.1.2, trivial⟩
        have h5 := hrel (N.φ p) (N.φ x) hx.1.2
        change φ (N.φ p) (N.φ x) = g p + g x at h3
        change φ' (N.φ p) (N.φ x) = g' p + g' x at h4
        rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, h3, h4] at h5
        have h6 : (g x + g' x + k (N.φ x)) + (g p + g' p + k (N.φ p)) =
            (g p + g x + (g' p + g' x)) + (k (N.φ x) + k (N.φ p)) := by ring
        refine CharTwo.add_eq_zero.mp ?_
        rw [h6, h5, CharTwo.add_self_eq_zero]) ⟨0, rfl⟩ ⟨1, rfl⟩
    change k (N.φ (N.f i 0)) + k (N.φ (N.f i 1)) =
      (g (N.f i 0) + g (N.f i 1)) + (g' (N.f i 0) + g' (N.f i 1))
    have h7 : ((g (N.f i 0) + g (N.f i 1)) + (g' (N.f i 0) + g' (N.f i 1))) +
        (k (N.φ (N.f i 0)) + k (N.φ (N.f i 1))) =
        (g (N.f i 0) + g' (N.f i 0) + k (N.φ (N.f i 0))) +
          (g (N.f i 1) + g' (N.f i 1) + k (N.φ (N.f i 1))) := by ring
    refine (CharTwo.add_eq_zero.mp ?_).symm
    rw [h7, hc, CharTwo.add_self_eq_zero]
  · rintro ⟨w, hw⟩
    let ψ : S → S → K := fun x y => φ x y + φ' x y
    let d : N.D → K := fun x => g x + g' x
    have hψ_coc : IsCoc ψ := by
      obtain ⟨N₁, hN₁, hc₁⟩ := hφ
      obtain ⟨N₂, hN₂, hc₂⟩ := hφ'
      refine ⟨N₁ ∩ N₂, hN₁.inter hN₂, fun x y z hxy hyz hxz => ?_⟩
      change (φ x y + φ' x y) + (φ y z + φ' y z) = φ x z + φ' x z
      rw [← hc₁ x y z hxy.1 hyz.1 hxz.1, ← hc₂ x y z hxy.2 hyz.2 hxz.2]
      ring
    have hd_prim : Prim (pbk N.φ ψ) univ d := by
      intro p _
      obtain ⟨W, hW, h1⟩ := hg p trivial
      obtain ⟨W', hW', h2⟩ := hg' p trivial
      refine ⟨W ∩ W', Filter.inter_mem hW hW', fun a ha b hb => ?_⟩
      change pbk N.φ φ a b + pbk N.φ φ' a b = (g a + g' a) + (g b + g' b)
      rw [h1 a ⟨ha.1.1, trivial⟩ b ⟨hb.1.1, trivial⟩,
        h2 a ⟨ha.1.2, trivial⟩ b ⟨hb.1.2, trivial⟩]
      ring
    have hdf : ∀ i : Fin N.r, d (N.f i 0) + d (N.f i 1) = N.δ w i := by
      intro i
      have hi := (congr_fun hw i).symm
      change d (N.f i 0) + d (N.f i 1) = N.δ w i
      calc
        d (N.f i 0) + d (N.f i 1)
          = (g (N.f i 0) + g (N.f i 1)) + (g' (N.f i 0) + g' (N.f i 1)) := by
            dsimp [d]; ring
        _ = N.δ w i := hi
    have hdg : ∀ i : Fin N.r, d (N.g i 0) + d (N.g i 1) = N.δ w i := by
      intro i
      have h1 := (N.prim_seam_jump_const hg i).2
      have h2 := (N.prim_seam_jump_const hg' i).2
      calc
        d (N.g i 0) + d (N.g i 1)
          = (g (N.g i 0) + g (N.g i 1)) + (g' (N.g i 0) + g' (N.g i 1)) := by
            dsimp [d]; ring
        _ = (g (N.f i 0) + g (N.f i 1)) + (g' (N.f i 0) + g' (N.f i 1)) := by
            rw [h1, h2]
        _ = d (N.f i 0) + d (N.f i 1) := by dsimp [d]; ring
        _ = N.δ w i := hdf i
    have hloc : ∀ p ∈ bd N.D ∩ N.φ ⁻¹' (bd S),
        ∃ W ∈ 𝓝 p, ∀ x ∈ W ∩ (bd N.D ∩ N.φ ⁻¹' (bd S)), d x = d p := by
      intro p ⟨hpbd_D, hpbd_S⟩
      obtain ⟨W, hW, h1⟩ := hd_prim p trivial
      have hM : NearDiag (N_bd ∩ N'_bd) := hN_bd.inter hN'_bd
      have hMp : (fun x => (N.φ p, N.φ x)) ⁻¹' (N_bd ∩ N'_bd) ∈ 𝓝 p :=
        (Continuous.prodMk_right (N.φ p) |>.comp
            N.quotientMap_φ.continuous).continuousAt.preimage_mem_nhds
          (hM (N.φ p))
      refine ⟨W ∩ _, Filter.inter_mem hW hMp, fun x ⟨⟨hxW, hxN⟩, _, hxbd_S⟩ => ?_⟩
      have hpx := h1 p ⟨mem_of_mem_nhds hW, trivial⟩ x ⟨hxW, trivial⟩
      change φ (N.φ p) (N.φ x) + φ' (N.φ p) (N.φ x) = d p + d x at hpx
      rw [hbd (N.φ p) hpbd_S (N.φ x) hxbd_S hxN.1,
        hbd' (N.φ p) hpbd_S (N.φ x) hxbd_S hxN.2, zero_add, add_comm (d p)] at hpx
      exact CharTwo.add_eq_zero.mp hpx.symm
    have hfg : ∀ (i : Fin N.r) (t : unitInterval), d (N.f i t) = d (N.g i t) := by
      intro i t
      have hjump := (N.prim_seam_jump_const hd_prim i).1 t
      have hf0_V : N.φ (N.f i 0) ∈ N.seamV := ⟨i, Or.inl rfl⟩
      have hg0_V : N.φ (N.g i 0) ∈ N.seamV := ⟨i, Or.inl (N.φ_f_eq_φ_g i 0)⟩
      have h0 := N.bd_D_const_of_cuff_and_seam hS hpos d w hdf hdg hloc hf0_V hg0_V
      have hw_eq : (⟨N.φ (N.g i 0), hg0_V⟩ : N.seamV) = ⟨N.φ (N.f i 0), hf0_V⟩ :=
        Subtype.ext (N.φ_f_eq_φ_g i 0).symm
      rw [hw_eq] at h0
      rw [add_right_cancel h0, CharTwo.add_self_eq_zero] at hjump
      exact CharTwo.add_eq_zero.mp hjump
    obtain ⟨h_rel, N_rel, hN_rel, hrel⟩ := N.cohRel_of_prim_fib hψ_coc hd_prim hfg
    refine ⟨h_rel, N_rel, hN_rel, fun x y hxy => ?_⟩
    have hr := hrel x y hxy
    simp only [ψ, Pi.zero_apply, add_zero, CharTwo.sub_eq_add] at hr ⊢
    exact hr

/-- If `B ∪ {s, t}` is a line with ends `s` and `t` and `B` is disjoint from `{s, t}`, then
`B ∪ {s, t}` is closed and `s, t ∈ closure B`. -/
private theorem mem_closure_of_isLineWithEnds {X : Type*} [TopologicalSpace X] [T2Space X]
    {B : Set X} {s t : X} (hline : IsLineWithEnds (B ∪ {s, t}) s t) :
    IsClosed (B ∪ {s, t}) ∧ s ∈ closure B ∧ t ∈ closure B := by
  obtain ⟨f, hf0, hf1⟩ := hline
  let γ : unitInterval → X := fun u => (f u).val
  have hγ : Continuous γ := continuous_subtypeVal.comp f.continuous
  have hγ_inj : Function.Injective γ := fun u v h => f.injective (Subtype.ext h)
  have hrange : range γ = B ∪ {s, t} := by
    ext x
    simp only [mem_range, γ]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ (f u).property, fun hx => ⟨f.symm ⟨x, hx⟩, by simp⟩⟩
  have hcl : IsClosed (B ∪ {s, t}) := hrange ▸ (isCompact_range hγ).isClosed
  have hIoo_B : ∀ u ∈ Ioo (0 : unitInterval) 1, γ u ∈ B := by
    intro u hu
    rcases (f u).property with hB | hst
    · exact hB
    · rcases hst with hs | ht
      · exact False.elim (hu.1.ne (hγ_inj (hs.trans hf0.symm)).symm)
      · exact False.elim (hu.2.ne (hγ_inj ((mem_singleton_iff.mp ht).trans hf1.symm)))
  have hcl_end : ∀ u₀ : unitInterval, (u₀ = 0 ∨ u₀ = 1) → γ u₀ ∈ closure B := by
    intro u₀ hu₀
    rw [_root_.mem_closure_iff]
    intro U hU hu₀U
    have hpre : γ ⁻¹' U ∈ 𝓝 u₀ := hγ.continuousAt.preimage_mem_nhds (hU.mem_nhds hu₀U)
    rw [Metric.mem_nhds_iff] at hpre
    obtain ⟨ε, hε, hball⟩ := hpre
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    rcases hu₀ with rfl | rfl
    · let u : unitInterval := ⟨δ, hδ0.le, hδ1.le⟩
      have hu_Ioo : u ∈ Ioo (0 : unitInterval) 1 := by
        constructor <;> rw [← Subtype.coe_lt_coe]
        · exact hδ0
        · exact hδ1
      have hu_ball : u ∈ Metric.ball (0 : unitInterval) ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        change |δ - 0| < ε
        rw [sub_zero, abs_of_pos hδ0]
        exact hδε
      exact ⟨γ u, hball hu_ball, hIoo_B u hu_Ioo⟩
    · let u : unitInterval := ⟨1 - δ, by linarith, by linarith⟩
      have hu_Ioo : u ∈ Ioo (0 : unitInterval) 1 := by
        constructor <;> rw [← Subtype.coe_lt_coe]
        · change (0 : ℝ) < 1 - δ; linarith
        · change 1 - δ < (1 : ℝ); linarith
      have hu_ball : u ∈ Metric.ball (1 : unitInterval) ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        change |(1 - δ) - 1| < ε
        have : (1 - δ) - 1 = -δ := by ring
        rw [this, abs_neg, abs_of_pos hδ0]
        exact hδε
      exact ⟨γ u, hball hu_ball, hIoo_B u hu_Ioo⟩
  exact ⟨hcl, hf0 ▸ hcl_end 0 (Or.inl rfl), hf1 ▸ hcl_end 1 (Or.inr rfl)⟩

/-- Helper for `exists_step_func_on_bd_D`: the two halves `Ico 0 t_mid` and `Ioc t_mid 1` of `N.f i`
lie in opposite components of `bd N.D \ {N.f i t_mid, N.g i t_mid}`. -/
private theorem half_arc_in_opposite_components (N : Net S) (i : Fin N.r)
    {t_mid : unitInterval} (ht_mid : t_mid ∈ Ioo (0 : unitInterval) 1)
    {B₁ B₂ : Set N.D}
    (hcomp : componentsIn (bd N.D \ {N.f i t_mid, N.g i t_mid}) = {B₁, B₂})
    (hdisj : Disjoint B₁ B₂)
    (hunion : bd N.D \ {N.f i t_mid, N.g i t_mid} = B₁ ∪ B₂)
    (hm_cl₁ : N.f i t_mid ∈ closure B₁) (hm_cl₂ : N.f i t_mid ∈ closure B₂) :
    (N.f i '' Ico 0 t_mid ⊆ B₁ ∧ N.f i '' Ioc t_mid 1 ⊆ B₂) ∨
      (N.f i '' Ico 0 t_mid ⊆ B₂ ∧ N.f i '' Ioc t_mid 1 ⊆ B₁) := by
  let M : Set N.D := {N.f i t_mid, N.g i t_mid}
  have hsub_cc : ∀ {A : Set N.D} {a : N.D}, IsPreconnected A → a ∈ A → A ⊆ bd N.D \ M →
      A ⊆ B₁ ∨ A ⊆ B₂ := by
    intro A a hconn ha hsub
    have h1 : A ⊆ connectedComponentIn (bd N.D \ M) a := hconn.subset_connectedComponentIn ha hsub
    have h2 : connectedComponentIn (bd N.D \ M) a ∈ ({B₁, B₂} : Set (Set N.D)) :=
      hcomp ▸ ⟨a, hsub ha, rfl⟩
    rcases h2 with hB1 | hB2
    · exact Or.inl (hB1 ▸ h1)
    · exact Or.inr ((mem_singleton_iff.mp hB2) ▸ h1)
  have hIco_sub : N.f i '' Ico 0 t_mid ⊆ bd N.D \ M := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨N.range_f_subset_bd i ⟨u, rfl⟩, ?_⟩
    rintro (h1 | h2)
    · exact hu.2.ne (N.injective_f i h1)
    · exact N.internally_disjoint_gf i i t_mid ht_mid ⟨u, mem_singleton_iff.mp h2⟩
  have hIoc_sub : N.f i '' Ioc t_mid 1 ⊆ bd N.D \ M := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨N.range_f_subset_bd i ⟨u, rfl⟩, ?_⟩
    rintro (h1 | h2)
    · exact hu.1.ne' (N.injective_f i h1)
    · exact N.internally_disjoint_gf i i t_mid ht_mid ⟨u, mem_singleton_iff.mp h2⟩
  have h0_Ico : N.f i 0 ∈ N.f i '' Ico 0 t_mid := ⟨0, ⟨le_rfl, ht_mid.1⟩, rfl⟩
  have h1_Ioc : N.f i 1 ∈ N.f i '' Ioc t_mid 1 := ⟨1, ⟨ht_mid.2, le_rfl⟩, rfl⟩
  have hIco_B := hsub_cc (isPreconnected_Ico.image _ (N.f i).continuous.continuousOn) h0_Ico
      hIco_sub
  have hIoc_B := hsub_cc (isPreconnected_Ioc.image _ (N.f i).continuous.continuousOn) h1_Ioc
      hIoc_sub
  obtain ⟨U, hU, hU_eq⟩ := N.exists_isOpen_inter_bd_eq_image_Ioo_f i 0 1
  have hmU : N.f i t_mid ∈ U := by
    have h : N.f i t_mid ∈ U ∩ bd N.D := by
      rw [hU_eq]
      exact ⟨t_mid, ht_mid, rfl⟩
    exact h.1
  have hnot_both : ∀ {B B' : Set N.D}, Disjoint B B' → B' ⊆ bd N.D \ M →
      N.f i t_mid ∈ closure B' →
      ¬ (N.f i '' Ico 0 t_mid ⊆ B ∧ N.f i '' Ioc t_mid 1 ⊆ B) := by
    intro B B' hd hB'_sub hm_cl ⟨h1, h2⟩
    obtain ⟨x, hxU, hxB'⟩ := _root_.mem_closure_iff.mp hm_cl U hU hmU
    have hx_Ioo : x ∈ N.f i '' Ioo (0 : unitInterval) 1 := by
      rw [← hU_eq]
      exact ⟨hxU, (hB'_sub hxB').1⟩
    obtain ⟨u, hu, rfl⟩ := hx_Ioo
    rcases lt_trichotomy u t_mid with hlt | rfl | hgt
    · exact hd.le_bot ⟨h1 ⟨u, ⟨hu.1.le, hlt⟩, rfl⟩, hxB'⟩
    · exact (hB'_sub hxB').2 (Or.inl rfl)
    · exact hd.le_bot ⟨h2 ⟨u, ⟨hgt, hu.2.le⟩, rfl⟩, hxB'⟩
  have hB1_sub : B₁ ⊆ bd N.D \ M := fun x hx => hunion ▸ Or.inl hx
  have hB2_sub : B₂ ⊆ bd N.D \ M := fun x hx => hunion ▸ Or.inr hx
  rcases hIco_B with h1 | h1 <;> rcases hIoc_B with h2 | h2
  · exact False.elim (hnot_both hdisj hB2_sub hm_cl₂ ⟨h1, h2⟩)
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact False.elim (hnot_both hdisj.symm hB1_sub hm_cl₁ ⟨h1, h2⟩)

/-- For each seam index `i : Fin N.r`, there is a step function `g_i : N.D → K` jumping only at the
midpoints `N.f i (1/2)` and `N.g i (1/2)` on `bd N.D`, with endpoint jump `δ_{i,j}` on `N.f j` and
constant sum `g_i (N.f j u) + g_i (N.g j u)` along each seam `j`. -/
private theorem exists_step_func_on_bd_D (N : Net S) (i : Fin N.r) :
    let t_mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    ∃ g_i : N.D → K,
      (∀ j : Fin N.r, g_i (N.f j 0) + g_i (N.f j 1) = if j = i then 1 else 0) ∧
      (∀ (j : Fin N.r) (u : unitInterval),
        g_i (N.f j u) + g_i (N.g j u) = g_i (N.f j 0) + g_i (N.g j 0)) ∧
      (∀ p ∈ bd N.D \ {N.f i t_mid, N.g i t_mid},
        ∃ W ∈ 𝓝 p, ∀ x ∈ W ∩ bd N.D, g_i x = g_i p) := by
  classical
  have : T2Space N.D := N.isSurface_D.2.1
  let t_mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht_mid : t_mid ∈ Ioo (0 : unitInterval) 1 := by
    constructor <;> rw [← Subtype.coe_lt_coe] <;> norm_num [t_mid]
  let m₁ : N.D := N.f i t_mid
  let m₂ : N.D := N.g i t_mid
  have hm₁_bd : m₁ ∈ bd N.D := N.range_f_subset_bd i ⟨t_mid, rfl⟩
  have hm₂_bd : m₂ ∈ bd N.D := N.range_g_subset_bd i ⟨t_mid, rfl⟩
  have hm12 : m₁ ≠ m₂ := fun h => N.internally_disjoint_fg i i t_mid ht_mid ⟨t_mid, h.symm⟩
  obtain ⟨B₁, B₂, hcomp, hdisj, hunion, hline₁, hline₂⟩ :=
    oArc_components_diff_pair N.isOArc_bd_D hm₁_bd hm₂_bd hm12
  obtain ⟨hcl₁, hm₁_cl₁, hm₂_cl₁⟩ := mem_closure_of_isLineWithEnds hline₁
  obtain ⟨hcl₂, hm₁_cl₂, hm₂_cl₂⟩ := mem_closure_of_isLineWithEnds hline₂
  have hB1_sub : B₁ ⊆ bd N.D \ {m₁, m₂} := fun x hx => hunion ▸ Or.inl hx
  have hB2_sub : B₂ ⊆ bd N.D \ {m₁, m₂} := fun x hx => hunion ▸ Or.inr hx
  have hf_half := N.half_arc_in_opposite_components i ht_mid hcomp hdisj hunion hm₁_cl₁ hm₁_cl₂
  have hpair_symm : ({m₂, m₁} : Set N.D) = {m₁, m₂} := pair_comm m₂ m₁
  have hg_half :
      (N.g i '' Ico 0 t_mid ⊆ B₁ ∧ N.g i '' Ioc t_mid 1 ⊆ B₂) ∨
        (N.g i '' Ico 0 t_mid ⊆ B₂ ∧ N.g i '' Ioc t_mid 1 ⊆ B₁) := by
    have hcomp' : componentsIn (bd N.swapFG.D \ {N.swapFG.f i t_mid, N.swapFG.g i t_mid}) =
        {B₁, B₂} := by
      change componentsIn (bd N.D \ {m₂, m₁}) = {B₁, B₂}
      rwa [hpair_symm]
    have hunion' : bd N.swapFG.D \ {N.swapFG.f i t_mid, N.swapFG.g i t_mid} =
        B₁ ∪ B₂ := by
      change bd N.D \ {m₂, m₁} = B₁ ∪ B₂
      rwa [hpair_symm]
    have h := N.swapFG.half_arc_in_opposite_components i ht_mid hcomp' hdisj hunion' hm₂_cl₁ hm₂_cl₂
    exact h
  let valB (x : N.D) : K := if x ∈ B₁ then 1 else 0
  let g_i : N.D → K := fun x =>
    if x = m₁ then valB (N.f i 1)
    else if x = m₂ then valB (N.g i 1)
    else valB x
  have hg_i_not_m : ∀ {x : N.D}, x ∉ ({m₁, m₂} : Set N.D) → g_i x = valB x := by
    intro x hx
    have hx1 : x ≠ m₁ := fun h => hx (Or.inl h)
    have hx2 : x ≠ m₂ := fun h => hx (Or.inr (mem_singleton_iff.mpr h))
    simp [g_i, hx1, hx2]
  have hvalB_B1 : ∀ {x : N.D}, x ∈ B₁ → valB x = 1 := by
    intro x hx
    simp [valB, hx]
  have hvalB_B2 : ∀ {x : N.D}, x ∈ B₂ → valB x = 0 := by
    intro x hx
    have hx1 : x ∉ B₁ := fun hx1 => hdisj.le_bot ⟨hx1, hx⟩
    simp [valB, hx1]
  have hf_not_m : ∀ {j : Fin N.r} {u : unitInterval}, (j ≠ i ∨ u ≠ t_mid) →
      N.f j u ∉ ({m₁, m₂} : Set N.D) := by
    rintro j u hju (h1 | h2)
    · rcases hju with hij | hu
      · exact N.internally_disjoint_ff i j (Ne.symm hij) t_mid ht_mid ⟨u, h1⟩
      · by_cases hij : j = i
        · subst hij
          exact hu (N.injective_f j h1)
        · exact N.internally_disjoint_ff i j (Ne.symm hij) t_mid ht_mid ⟨u, h1⟩
    · exact N.internally_disjoint_gf i j t_mid ht_mid ⟨u, mem_singleton_iff.mp h2⟩
  have hg_not_m : ∀ {j : Fin N.r} {u : unitInterval}, (j ≠ i ∨ u ≠ t_mid) →
      N.g j u ∉ ({m₁, m₂} : Set N.D) := by
    rintro j u hju (h1 | h2)
    · exact N.internally_disjoint_fg i j t_mid ht_mid ⟨u, h1⟩
    · rcases hju with hij | hu
      · exact N.internally_disjoint_gg i j (Ne.symm hij) t_mid ht_mid ⟨u, mem_singleton_iff.mp h2⟩
      · by_cases hij : j = i
        · subst hij
          exact hu (N.injective_g j (mem_singleton_iff.mp h2))
        · exact N.internally_disjoint_gg i j (Ne.symm hij) t_mid ht_mid ⟨u, mem_singleton_iff.mp h2⟩
  have h0_ne_mid : (0 : unitInterval) ≠ t_mid := ht_mid.1.ne
  have h1_ne_mid : (1 : unitInterval) ≠ t_mid := ht_mid.2.ne'
  have hf_i_Ico : ∀ u ∈ Ico 0 t_mid, g_i (N.f i u) = g_i (N.f i 0) := by
    intro u hu
    rw [hg_i_not_m (hf_not_m (Or.inr hu.2.ne)), hg_i_not_m (hf_not_m (Or.inr h0_ne_mid))]
    rcases hf_half with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [hvalB_B1 (h1 ⟨u, hu, rfl⟩), hvalB_B1 (h1 ⟨0, ⟨le_rfl, ht_mid.1⟩, rfl⟩)]
    · rw [hvalB_B2 (h1 ⟨u, hu, rfl⟩), hvalB_B2 (h1 ⟨0, ⟨le_rfl, ht_mid.1⟩, rfl⟩)]
  have hf_i_Ioc : ∀ u ∈ Ioc t_mid 1, g_i (N.f i u) = g_i (N.f i 1) := by
    intro u hu
    rw [hg_i_not_m (hf_not_m (Or.inr hu.1.ne')), hg_i_not_m (hf_not_m (Or.inr h1_ne_mid))]
    rcases hf_half with ⟨_, h2⟩ | ⟨_, h2⟩
    · rw [hvalB_B2 (h2 ⟨u, hu, rfl⟩), hvalB_B2 (h2 ⟨1, ⟨ht_mid.2, le_rfl⟩, rfl⟩)]
    · rw [hvalB_B1 (h2 ⟨u, hu, rfl⟩), hvalB_B1 (h2 ⟨1, ⟨ht_mid.2, le_rfl⟩, rfl⟩)]
  have hg_i_Ico : ∀ u ∈ Ico 0 t_mid, g_i (N.g i u) = g_i (N.g i 0) := by
    intro u hu
    rw [hg_i_not_m (hg_not_m (Or.inr hu.2.ne)), hg_i_not_m (hg_not_m (Or.inr h0_ne_mid))]
    rcases hg_half with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [hvalB_B1 (h1 ⟨u, hu, rfl⟩), hvalB_B1 (h1 ⟨0, ⟨le_rfl, ht_mid.1⟩, rfl⟩)]
    · rw [hvalB_B2 (h1 ⟨u, hu, rfl⟩), hvalB_B2 (h1 ⟨0, ⟨le_rfl, ht_mid.1⟩, rfl⟩)]
  have hg_i_Ioc : ∀ u ∈ Ioc t_mid 1, g_i (N.g i u) = g_i (N.g i 1) := by
    intro u hu
    rw [hg_i_not_m (hg_not_m (Or.inr hu.1.ne')), hg_i_not_m (hg_not_m (Or.inr h1_ne_mid))]
    rcases hg_half with ⟨_, h2⟩ | ⟨_, h2⟩
    · rw [hvalB_B2 (h2 ⟨u, hu, rfl⟩), hvalB_B2 (h2 ⟨1, ⟨ht_mid.2, le_rfl⟩, rfl⟩)]
    · rw [hvalB_B1 (h2 ⟨u, hu, rfl⟩), hvalB_B1 (h2 ⟨1, ⟨ht_mid.2, le_rfl⟩, rfl⟩)]
  have hf_i_01 : g_i (N.f i 0) + g_i (N.f i 1) = 1 := by
    rw [hg_i_not_m (hf_not_m (Or.inr h0_ne_mid)), hg_i_not_m (hf_not_m (Or.inr h1_ne_mid))]
    rcases hf_half with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hvalB_B1 (h1 ⟨0, ⟨le_rfl, ht_mid.1⟩, rfl⟩), hvalB_B2 (h2 ⟨1, ⟨ht_mid.2, le_rfl⟩, rfl⟩)]
      rfl
    · rw [hvalB_B2 (h1 ⟨0, ⟨le_rfl, ht_mid.1⟩, rfl⟩), hvalB_B1 (h2 ⟨1, ⟨ht_mid.2, le_rfl⟩, rfl⟩)]
      rfl
  have hg_i_01 : g_i (N.g i 0) + g_i (N.g i 1) = 1 := by
    rw [hg_i_not_m (hg_not_m (Or.inr h0_ne_mid)), hg_i_not_m (hg_not_m (Or.inr h1_ne_mid))]
    rcases hg_half with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hvalB_B1 (h1 ⟨0, ⟨le_rfl, ht_mid.1⟩, rfl⟩), hvalB_B2 (h2 ⟨1, ⟨ht_mid.2, le_rfl⟩, rfl⟩)]
      rfl
    · rw [hvalB_B2 (h1 ⟨0, ⟨le_rfl, ht_mid.1⟩, rfl⟩), hvalB_B1 (h2 ⟨1, ⟨ht_mid.2, le_rfl⟩, rfl⟩)]
      rfl
  have hf_ne_const : ∀ {j : Fin N.r}, j ≠ i → ∀ u : unitInterval, g_i (N.f j u) = g_i (N.f j 0) :=
      by
    intro j hij u
    rw [hg_i_not_m (hf_not_m (Or.inl hij)), hg_i_not_m (hf_not_m (Or.inl hij))]
    have hconn : IsPreconnected (range (N.f j)) := (isConnected_range
        (N.f j).continuous).isPreconnected
    have hsub : range (N.f j) ⊆ bd N.D \ {m₁, m₂} := by
      rintro _ ⟨s, rfl⟩
      exact ⟨N.range_f_subset_bd j ⟨s, rfl⟩, hf_not_m (Or.inl hij)⟩
    have hcc := hconn.subset_connectedComponentIn ⟨0, rfl⟩ hsub
    have hmem : connectedComponentIn (bd N.D \ {m₁, m₂}) (N.f j 0) ∈ ({B₁, B₂} : Set (Set N.D)) :=
      hcomp ▸ ⟨N.f j 0, hsub ⟨0, rfl⟩, rfl⟩
    rcases hmem with hB1 | hB2
    · rw [hvalB_B1 (hB1 ▸ hcc ⟨u, rfl⟩), hvalB_B1 (hB1 ▸ hcc ⟨0, rfl⟩)]
    · have hB2' := mem_singleton_iff.mp hB2
      rw [hvalB_B2 (hB2' ▸ hcc ⟨u, rfl⟩), hvalB_B2 (hB2' ▸ hcc ⟨0, rfl⟩)]
  have hg_ne_const : ∀ {j : Fin N.r}, j ≠ i → ∀ u : unitInterval, g_i (N.g j u) = g_i (N.g j 0) :=
      by
    intro j hij u
    rw [hg_i_not_m (hg_not_m (Or.inl hij)), hg_i_not_m (hg_not_m (Or.inl hij))]
    have hconn : IsPreconnected (range (N.g j)) := (isConnected_range
        (N.g j).continuous).isPreconnected
    have hsub : range (N.g j) ⊆ bd N.D \ {m₁, m₂} := by
      rintro _ ⟨s, rfl⟩
      exact ⟨N.range_g_subset_bd j ⟨s, rfl⟩, hg_not_m (Or.inl hij)⟩
    have hcc := hconn.subset_connectedComponentIn ⟨0, rfl⟩ hsub
    have hmem : connectedComponentIn (bd N.D \ {m₁, m₂}) (N.g j 0) ∈ ({B₁, B₂} : Set (Set N.D)) :=
      hcomp ▸ ⟨N.g j 0, hsub ⟨0, rfl⟩, rfl⟩
    rcases hmem with hB1 | hB2
    · rw [hvalB_B1 (hB1 ▸ hcc ⟨u, rfl⟩), hvalB_B1 (hB1 ▸ hcc ⟨0, rfl⟩)]
    · have hB2' := mem_singleton_iff.mp hB2
      rw [hvalB_B2 (hB2' ▸ hcc ⟨u, rfl⟩), hvalB_B2 (hB2' ▸ hcc ⟨0, rfl⟩)]
  refine ⟨g_i, ?_, ?_, ?_⟩
  · intro j
    by_cases hij : j = i
    · subst hij
      simp only [↓reduceIte, hf_i_01]
    · simp only [hij, ↓reduceIte, hf_ne_const hij 1, CharTwo.add_self_eq_zero]
  · intro j u
    by_cases hij : j = i
    · subst hij
      have hsum1 : g_i (N.f j 1) + g_i (N.g j 1) = g_i (N.f j 0) + g_i (N.g j 0) := by
        have hring : (g_i (N.f j 1) + g_i (N.g j 1)) + (g_i (N.f j 0) + g_i (N.g j 0)) =
            (g_i (N.f j 0) + g_i (N.f j 1)) + (g_i (N.g j 0) + g_i (N.g j 1)) := by ring
        refine CharTwo.add_eq_zero.mp ?_
        rw [hring, hf_i_01, hg_i_01, CharTwo.add_self_eq_zero]
      rcases lt_trichotomy u t_mid with hlt | rfl | hgt
      · rw [hf_i_Ico u ⟨ u.property.1, hlt ⟩, hg_i_Ico u ⟨ u.property.1, hlt ⟩]
      · have hfm : g_i (N.f j t_mid) = g_i (N.f j 1) := by
          rw [hg_i_not_m (hf_not_m (Or.inr h1_ne_mid))]
          simp [g_i, m₁]
        have hgm : g_i (N.g j t_mid) = g_i (N.g j 1) := by
          rw [hg_i_not_m (hg_not_m (Or.inr h1_ne_mid))]
          simp [g_i, m₂, hm12.symm]
        rw [hfm, hgm, hsum1]
      · rw [hf_i_Ioc u ⟨ hgt, u.property.2 ⟩, hg_i_Ioc u ⟨ hgt, u.property.2 ⟩, hsum1]
    · rw [hf_ne_const hij u, hg_ne_const hij u]
  · intro p hp
    have hp_B : p ∈ B₁ ∪ B₂ := hunion ▸ hp
    rcases hp_B with hp1 | hp2
    · have hp_not2 : p ∉ B₂ ∪ {m₁, m₂} := by
        rintro (h2 | hm)
        · exact hdisj.le_bot ⟨hp1, h2⟩
        · exact hp.2 hm
      refine ⟨(B₂ ∪ {m₁, m₂})ᶜ, hcl₂.isOpen_compl.mem_nhds hp_not2, fun x ⟨hxW, hxbd⟩ => ?_⟩
      have hx_not_m : x ∉ ({m₁, m₂} : Set N.D) := fun hm => hxW (Or.inr hm)
      have hx_diff : x ∈ B₁ ∪ B₂ :=
        hunion ▸ (show x ∈ bd N.D \ {m₁, m₂} from ⟨hxbd, hx_not_m⟩)
      have hx_B1 : x ∈ B₁ := hx_diff.resolve_right fun h2 => hxW (Or.inl h2)
      rw [hg_i_not_m hx_not_m, hg_i_not_m hp.2, hvalB_B1 hx_B1, hvalB_B1 hp1]
    · have hp_not1 : p ∉ B₁ ∪ {m₁, m₂} := by
        rintro (h1 | hm)
        · exact hdisj.le_bot ⟨h1, hp2⟩
        · exact hp.2 hm
      refine ⟨(B₁ ∪ {m₁, m₂})ᶜ, hcl₁.isOpen_compl.mem_nhds hp_not1, fun x ⟨hxW, hxbd⟩ => ?_⟩
      have hx_not_m : x ∉ ({m₁, m₂} : Set N.D) := fun hm => hxW (Or.inr hm)
      have hx_diff : x ∈ B₁ ∪ B₂ :=
        hunion ▸ (show x ∈ bd N.D \ {m₁, m₂} from ⟨hxbd, hx_not_m⟩)
      have hx_B2 : x ∈ B₂ := hx_diff.resolve_left fun h1 => hxW (Or.inl h1)
      rw [hg_i_not_m hx_not_m, hg_i_not_m hp.2, hvalB_B2 hx_B2, hvalB_B2 hp2]

/-- Every seam voltage assignment `v : Fin N.r → K` arises from a local cocycle `φ : S → S → K`
that vanishes near the diagonal of `bd S` and has a primitive `g` on `N.D` with endpoint jumps
`v`. -/
private theorem exists_cocycle_of_net_volt (hS : IsSurface S) (N : Net S) (v : Fin N.r → K) :
    ∃ (φ : S → S → K) (g : N.D → K),
      IsCoc φ ∧
      (∃ N_bd : Set (S × S), NearDiag N_bd ∧ ∀ x ∈ bd S, ∀ y ∈ bd S, (x, y) ∈ N_bd → φ x y = 0) ∧
      Prim (pbk N.φ φ) univ g ∧
      ∀ i : Fin N.r, g (N.f i 0) + g (N.f i 1) = v i := by
  have : CompactSpace N.D := N.isSurface_D.1
  have : T2Space N.D := N.isSurface_D.2.1
  have : T2Space S := hS.2.1
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  let t_mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht_mid : t_mid ∈ Ioo (0 : unitInterval) 1 := by
    constructor <;> rw [← Subtype.coe_lt_coe] <;> norm_num [t_mid]
  choose g_step hg_step01 hg_step_sum hg_step_loc using N.exists_step_func_on_bd_D
  let g : N.D → K := fun x => ∑ i : Fin N.r, v i * g_step i x
  have hg_01 : ∀ j : Fin N.r, g (N.f j 0) + g (N.f j 1) = v j := by
    intro j
    calc
      g (N.f j 0) + g (N.f j 1)
        = ∑ i : Fin N.r, v i * (g_step i (N.f j 0) + g_step i (N.f j 1)) := by
          dsimp [g]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => (mul_add (v i) _ _).symm
      _ = ∑ i : Fin N.r, v i * (if j = i then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hg_step01 i j]
      _ = v j := by simp
  have hg_sum : ∀ (j : Fin N.r) (u : unitInterval),
      g (N.f j u) + g (N.g j u) = g (N.f j 0) + g (N.g j 0) := by
    intro j u
    calc
      g (N.f j u) + g (N.g j u)
        = ∑ i : Fin N.r, v i * (g_step i (N.f j u) + g_step i (N.g j u)) := by
          dsimp [g]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => (mul_add (v i) _ _).symm
      _ = ∑ i : Fin N.r, v i * (g_step i (N.f j 0) + g_step i (N.g j 0)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hg_step_sum i j u]
      _ = g (N.f j 0) + g (N.g j 0) := by
          dsimp [g]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => mul_add (v i) _ _
  have hg_loc : ∀ p ∈ bd N.D ∩ N.φ ⁻¹' (bd S), ∃ W ∈ 𝓝 p, ∀ x ∈ W ∩ bd N.D, g x = g p := by
    intro p ⟨hpbd_D, hpbd_S⟩
    have hp_not_m : ∀ i : Fin N.r, p ∈ bd N.D \ {N.f i t_mid, N.g i t_mid} := by
      intro i
      refine ⟨hpbd_D, ?_⟩
      rintro (rfl | h2)
      · exact N.notMem_bd_of_mem_Ioo hS i ht_mid hpbd_S
      · rw [mem_singleton_iff.mp h2] at hpbd_S
        change N.φ (N.g i t_mid) ∈ bd S at hpbd_S
        rw [← N.φ_f_eq_φ_g i t_mid] at hpbd_S
        exact N.notMem_bd_of_mem_Ioo hS i ht_mid hpbd_S
    choose W_i hW_i hW_i_eq using fun i => hg_step_loc i p (hp_not_m i)
    refine ⟨⋂ i : Fin N.r, W_i i, Filter.iInter_mem.mpr hW_i, fun x ⟨hxW, hxbd⟩ => ?_⟩
    dsimp [g]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hW_i_eq i x ⟨mem_iInter.mp hxW i, hxbd⟩]
  let covRel (x y : N.D × K) : Prop := N.φ x.1 = N.φ y.1 ∧ g x.1 + x.2 = g y.1 + y.2
  let covSetoid : Setoid (N.D × K) :=
    { r := covRel
      iseqv :=
        { refl := fun x => ⟨rfl, rfl⟩
          symm := fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩
          trans := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨h1.trans h3, h2.trans h4⟩ } }
  have hcl_cov : IsClosed {p : (N.D × K) × (N.D × K) | covSetoid.r p.1 p.2} := by
    let R₁ : Set ((N.D × K) × (N.D × K)) := {p | p.1 = p.2}
    let R₂ (i : Fin N.r) : Set ((N.D × K) × (N.D × K)) :=
      {p | (p.1.1, p.2.1) ∈ range (fun u => (N.f i u, N.g i u)) ∪
          range (fun u => (N.g i u, N.f i u)) ∧
        p.1.2 + p.2.2 = g (N.f i 0) + g (N.g i 0)}
    let R₃ : Set ((N.D × K) × (N.D × K)) :=
      {p | p.1.1 ∈ N.φ ⁻¹' N.seamV ∧ p.2.1 ∈ N.φ ⁻¹' N.seamV ∧ covRel p.1 p.2}
    have hcov_eq : {p : (N.D × K) × (N.D × K) | covSetoid.r p.1 p.2} =
        (R₁ ∪ ⋃ i : Fin N.r, R₂ i) ∪ R₃ := by
      ext ⟨⟨x, s⟩, ⟨y, t⟩⟩
      simp only [mem_ofPred_eq, mem_union, mem_iUnion]
      constructor
      · rintro ⟨hφ, hg_eq⟩
        by_cases hxy : x = y
        · subst hxy
          exact Or.inl (Or.inl (Prod.ext rfl (add_left_cancel hg_eq)))
        · by_cases hxV : N.φ x ∈ N.seamV
          · have hyV : N.φ y ∈ N.seamV := hφ ▸ hxV
            exact Or.inr ⟨hxV, hyV, hφ, hg_eq⟩
          · have hIoo : ∃ (i : Fin N.r) (u : unitInterval),
                u ∈ Ioo (0 : unitInterval) 1 ∧ N.φ (N.f i u) = N.φ x := by
              by_contra hnot
              let R_step : N.D → N.D → Prop := fun a b =>
                ∃ (j : Fin N.r) (u : unitInterval), a = N.f j u ∧ b = N.g j u
              have hrel : Relation.EqvGen R_step x y := (N.bd_eq_iff x y).mp hφ
              have hno_step : ∀ a b : N.D, R_step a b → N.φ a ≠ N.φ x := by
                rintro a b ⟨j, u, rfl, rfl⟩ hφ_a
                rcases unitInterval_eq_zero_or_one_or_mem_Ioo u with rfl | rfl | hu
                · exact hxV ⟨j, Or.inl hφ_a⟩
                · exact hxV ⟨j, Or.inr hφ_a⟩
                · exact hnot ⟨j, u, hu, hφ_a⟩
              have heq_of_rel : ∀ a b : N.D, Relation.EqvGen R_step a b →
                  (N.φ a = N.φ x → a = b) := by
                intro a b hab
                induction hab with
                | rel u v huv =>
                  exact fun hu => False.elim (hno_step u v huv hu)
                | refl u =>
                  exact fun _ => rfl
                | symm u v huv ih =>
                  intro hv
                  have huv_φ : N.φ u = N.φ v := (N.bd_eq_iff u v).mpr huv
                  exact (ih (huv_φ.trans hv)).symm
                | trans u w v huw _ ih1 ih2 =>
                  intro hu
                  have huw_φ : N.φ u = N.φ w := (N.bd_eq_iff u w).mpr huw
                  exact (ih1 hu).trans (ih2 (huw_φ.symm.trans hu))
              exact hxy (heq_of_rel x y hrel rfl)
            obtain ⟨i, u, hu, hφ_u⟩ := hIoo
            have hx_fg := N.eq_f_or_g_of_φ_eq_of_mem_Ioo i hu hφ_u
            have hy_fg := N.eq_f_or_g_of_φ_eq_of_mem_Ioo i hu (hφ_u.trans hφ)
            rcases hx_fg with rfl | rfl <;> rcases hy_fg with rfl | rfl
            · exact False.elim (hxy rfl)
            · refine Or.inl (Or.inr ⟨i, Or.inl ⟨u, rfl⟩, ?_⟩)
              rw [← hg_sum i u]
              have h1 : (s + t) + (g (N.f i u) + g (N.g i u)) =
                  (g (N.f i u) + s) + (g (N.g i u) + t) := by ring
              refine CharTwo.add_eq_zero.mp ?_
              rw [h1, hg_eq, CharTwo.add_self_eq_zero]
            · refine Or.inl (Or.inr ⟨i, Or.inr ⟨u, rfl⟩, ?_⟩)
              rw [← hg_sum i u]
              have h1 : (s + t) + (g (N.f i u) + g (N.g i u)) =
                  (g (N.g i u) + s) + (g (N.f i u) + t) := by ring
              refine CharTwo.add_eq_zero.mp ?_
              rw [h1, hg_eq, CharTwo.add_self_eq_zero]
            · exact False.elim (hxy rfl)
      · rintro ((h1 | ⟨i, ⟨⟨u, hu⟩ | ⟨u, hu⟩, hst⟩⟩) | ⟨_, _, hcov⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (show (x, s) = (y, t) from h1)
          exact ⟨rfl, rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hu.symm
          refine ⟨N.φ_f_eq_φ_g i u, ?_⟩
          have hst' : s + t = g (N.f i u) + g (N.g i u) := hst.trans (hg_sum i u).symm
          have h1 : (g (N.f i u) + s) + (g (N.g i u) + t) =
              (s + t) + (g (N.f i u) + g (N.g i u)) := by ring
          exact CharTwo.add_eq_zero.mp (by rw [h1, hst', CharTwo.add_self_eq_zero])
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hu.symm
          refine ⟨(N.φ_f_eq_φ_g i u).symm, ?_⟩
          have hst' : s + t = g (N.f i u) + g (N.g i u) := hst.trans (hg_sum i u).symm
          have h1 : (g (N.g i u) + s) + (g (N.f i u) + t) =
              (s + t) + (g (N.f i u) + g (N.g i u)) := by ring
          exact CharTwo.add_eq_zero.mp (by rw [h1, hst', CharTwo.add_self_eq_zero])
        · exact hcov
    rw [hcov_eq]
    refine ((isClosed_diagonal.union (isClosed_iUnion_of_finite fun i => ?_)).union ?_)
    · have hcl_fg : IsClosed (range (fun u => (N.f i u, N.g i u)) ∪
          range (fun u => (N.g i u, N.f i u))) :=
        ((isCompact_range ((N.f i).continuous.prodMk (N.g i).continuous)).isClosed).union
          ((isCompact_range ((N.g i).continuous.prodMk (N.f i).continuous)).isClosed)
      have hc1 : Continuous fun p : (N.D × K) × (N.D × K) => (p.1.1, p.2.1) :=
        (continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
      have hc2 : Continuous fun p : (N.D × K) × (N.D × K) => p.1.2 + p.2.2 :=
        (continuous_of_discreteTopology (f := fun q : K × K => q.1 + q.2)).comp
          ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
      exact (hcl_fg.preimage hc1).inter (isClosed_singleton.preimage hc2)
    · have hfin_pre : (N.φ ⁻¹' N.seamV).Finite := N.finite_preimage N.finite_seamV
      have hfin_R3 : R₃.Finite := by
        refine (((hfin_pre.prod finite_univ).prod (hfin_pre.prod finite_univ)).subset ?_)
        rintro ⟨⟨x, s⟩, ⟨y, t⟩⟩ ⟨hx, hy, _⟩
        exact ⟨⟨hx, trivial⟩, ⟨hy, trivial⟩⟩
      exact hfin_R3.isClosed
  have htZ : T2Space (Quotient covSetoid) :=
    t2Space_quotient_of_isClosed covSetoid hcl_cov
  let Z := Quotient covSetoid
  let mk : N.D × K → Z := Quotient.mk covSetoid
  have hmk : Continuous mk := continuous_quotient_mk'
  have hsound : ∀ {x y : N.D × K}, N.φ x.1 = N.φ y.1 → g x.1 + x.2 = g y.1 + y.2 → mk x = mk y :=
    fun h1 h2 => Quotient.sound ⟨h1, h2⟩
  have hexact : ∀ {x y : N.D × K}, mk x = mk y → N.φ x.1 = N.φ y.1 ∧ g x.1 + x.2 = g y.1 + y.2 :=
    fun h => Quotient.exact h
  let τ : K → Z → Z := fun s =>
    Quotient.lift (fun x => mk (x.1, x.2 + s)) fun x y h =>
      hsound h.1 (by
        have h2 : g x.1 + x.2 = g y.1 + y.2 := h.2
        simp only
        rw [← add_assoc, h2, add_assoc])
  have hτmk : ∀ s x, τ s (mk x) = mk (x.1, x.2 + s) := fun _ _ => rfl
  have hτc : ∀ s, Continuous (τ s) := fun s =>
    Continuous.quotient_lift (hmk.comp (continuous_fst.prodMk
        (continuous_snd.add continuous_const))) _
  have hτ0 : ∀ z, τ 0 z = z := by
    intro z
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    rw [hτmk, add_zero]
  have hτa : ∀ s t z, τ s (τ t z) = τ (t + s) z := by
    intro s t z
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    rw [hτmk, hτmk, hτmk, add_assoc]
  have hfree : ∀ s z, τ s z = z → s = 0 := by
    intro s z he
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    rw [hτmk] at he
    exact add_eq_left.mp (add_left_cancel (hexact he).2)
  let q : Z → S := Quotient.lift (fun x => N.φ x.1) fun _ _ h => h.1
  have hq : Continuous q :=
    Continuous.quotient_lift (N.quotientMap_φ.continuous.comp continuous_fst) _
  have hs : Function.Surjective q := fun y => by
    obtain ⟨a, rfl⟩ := N.quotientMap_φ.surjective y
    exact ⟨mk (a, 0), rfl⟩
  have hfib : ∀ z z', q z = q z' → ∃ s, z' = τ s z := by
    intro z z' he
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    obtain ⟨y, rfl⟩ := Quotient.exists_rep z'
    have h1 : N.φ x.1 = N.φ y.1 := he
    refine ⟨x.2 + g x.1 + g y.1 + y.2, ?_⟩
    rw [hτmk]
    refine hsound h1.symm ?_
    have hring : g x.1 + (x.2 + (x.2 + g x.1 + g y.1 + y.2)) =
        (g x.1 + g x.1) + (x.2 + x.2) + (g y.1 + y.2) := by ring
    rw [hring, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, zero_add]
  have hfib' : ∀ s z, q (τ s z) = q z := by
    intro s z
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    rfl
  choose l hl using N.quotientMap_φ.surjective
  let σ : S → Z := fun y => mk (l y, g (l y))
  have hσ : ∀ y, q (σ y) = y := fun y => hl y
  have hσf : ∀ a : N.D, σ (N.φ a) = mk (a, g a) := fun a =>
    hsound (hl (N.φ a)) (by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero])
  obtain ⟨φ, V_cov, hV_cov, hφ_coc, hφs, hinv⟩ :=
    cocycle_of_cover τ hτc hτ0 hτa hfree q hq hs hfib hfib' σ hσ
  have hprim : Prim (pbk N.φ φ) univ g := by
    let P : N.D → Z := fun z => mk (z, 0)
    have hPc : Continuous P := hmk.comp (continuous_id.prodMk continuous_const)
    intro p _
    have hVp : (fun a : N.D × N.D => (P a.1, P a.2)) ⁻¹' V_cov ∈ 𝓝 (p, p) :=
      ((hPc.comp continuous_fst).prodMk (hPc.comp continuous_snd)).continuousAt.preimage_mem_nhds
        (hV_cov (P p))
    rw [mem_nhds_prod_iff] at hVp
    obtain ⟨W₁, hW₁, W₂, hW₂, hsub⟩ := hVp
    refine ⟨W₁ ∩ W₂, Filter.inter_mem hW₁ hW₂, fun a ha b hb => ?_⟩
    have hab : (P a, P b) ∈ V_cov := hsub (mk_mem_prod ha.1.1 hb.1.2)
    have h2 := hinv (g b) _ _ hab
    change (τ (g b) (mk (a, 0)), τ (g b) (mk (b, 0))) ∈ V_cov at h2
    rw [hτmk, hτmk, zero_add] at h2
    have hab' : mk (a, g b) = τ (g a + g b) (σ (N.φ a)) := by
      rw [hσf a, hτmk]
      congr 2
      have hring : g a + (g a + g b) = (g a + g a) + g b := by ring
      rw [hring, CharTwo.add_self_eq_zero, zero_add]
    rw [hab', ← hσf b] at h2
    exact hφs (N.φ a) (N.φ b) (g a + g b) h2
  have hbd_zero : ∃ N_bd : Set (S × S), NearDiag N_bd ∧
      ∀ x ∈ bd S, ∀ y ∈ bd S, (x, y) ∈ N_bd → φ x y = 0 := by
    obtain ⟨N_coc, hN_coc, hcoc⟩ := hφ_coc
    have hloc_S : ∀ p ∈ bd S, ∃ Ω : Set S, IsOpen Ω ∧ p ∈ Ω ∧ Ω ×ˢ Ω ⊆ N_coc ∧
        ∀ x ∈ Ω ∩ bd S, φ x p = 0 ∧ φ p x = 0 := by
      intro p hp
      have hloc_z : ∀ z : N.D, ∃ U : Set N.D, IsOpen U ∧ z ∈ U ∧
          (N.φ z = p → ∀ a ∈ U ∩ bd N.D, φ (N.φ a) p = 0 ∧ φ p (N.φ a) = 0) := by
        intro z
        by_cases hzp : N.φ z = p
        · have hzp_bd : N.φ z ∈ bd S := hzp.symm ▸ hp
          have hz_bd : z ∈ bd N.D := N.preimage_seamU ▸ N.bd_subset_seamU hzp_bd
          obtain ⟨W₁, hW₁, h1⟩ := hg_loc z ⟨hz_bd, hzp_bd⟩
          obtain ⟨W₂, hW₂, h2⟩ := hprim z trivial
          obtain ⟨U, hU_sub, hU_open, hzU⟩ := mem_nhds_iff.mp (Filter.inter_mem hW₁ hW₂)
          refine ⟨U, hU_open, hzU, fun _ a ⟨haU, habd⟩ => ?_⟩
          have hga : g a = g z := h1 a ⟨(hU_sub haU).1, habd⟩
          have hφ1 := h2 a ⟨(hU_sub haU).2, trivial⟩ z ⟨(hU_sub hzU).2, trivial⟩
          have hφ2 := h2 z ⟨(hU_sub hzU).2, trivial⟩ a ⟨(hU_sub haU).2, trivial⟩
          change φ (N.φ a) (N.φ z) = g a + g z at hφ1
          change φ (N.φ z) (N.φ a) = g z + g a at hφ2
          rw [hzp, hga, CharTwo.add_self_eq_zero] at hφ1 hφ2
          exact ⟨hφ1, hφ2⟩
        · exact ⟨univ, isOpen_univ, trivial, fun h => absurd h hzp⟩
      choose U_z hU_z_open hz_U hU_z_zero using hloc_z
      let U_p : Set N.D := ⋃ z ∈ N.φ ⁻¹' {p}, U_z z
      have hUp_open : IsOpen U_p := isOpen_biUnion fun z _ => hU_z_open z
      let Ω₀ : Set S := (N.φ '' U_pᶜ)ᶜ
      have hΩ₀_open : IsOpen Ω₀ :=
        (N.quotientMap_φ.continuous.isClosedMap U_pᶜ hUp_open.isClosed_compl).isOpen_compl
      have hp_Ω₀ : p ∈ Ω₀ := by
        rintro ⟨z, hz_not, hzp⟩
        exact hz_not (mem_biUnion (mem_singleton_iff.mpr hzp) (hz_U z))
      have hNcoc_p : N_coc ∈ 𝓝 (p, p) := hN_coc p
      rw [mem_nhds_prod_iff] at hNcoc_p
      obtain ⟨V₁, hV₁, V₂, hV₂, hV_sub⟩ := hNcoc_p
      obtain ⟨Ω, hΩ_sub, hΩ_open, hpΩ⟩ :=
        mem_nhds_iff.mp (Filter.inter_mem (hΩ₀_open.mem_nhds hp_Ω₀) (Filter.inter_mem hV₁ hV₂))
      refine ⟨Ω, hΩ_open, hpΩ, ?_, fun x ⟨hxΩ, hxbd⟩ => ?_⟩
      · rintro ⟨a, b⟩ ⟨ha, hb⟩
        exact hV_sub ⟨(hΩ_sub ha).2.1, (hΩ_sub hb).2.2⟩
      · obtain ⟨a, rfl⟩ := N.quotientMap_φ.surjective x
        have habd : a ∈ bd N.D := N.preimage_seamU ▸ N.bd_subset_seamU hxbd
        have ha_Up : a ∈ U_p := by
          by_contra hnot
          exact (hΩ_sub hxΩ).1 ⟨a, hnot, rfl⟩
        obtain ⟨z, hzp, ha_Uz⟩ := mem_iUnion₂.mp ha_Up
        exact hU_z_zero z hzp a ⟨ha_Uz, habd⟩
    have hloc_all : ∀ p : S, ∃ Ω : Set S, IsOpen Ω ∧ p ∈ Ω ∧
        (p ∈ bd S → Ω ×ˢ Ω ⊆ N_coc ∧ ∀ x ∈ Ω ∩ bd S, φ x p = 0 ∧ φ p x = 0) ∧
        (p ∉ bd S → Ω ⊆ (bd S)ᶜ) := by
      intro p
      by_cases hp : p ∈ bd S
      · obtain ⟨Ω, hΩ_open, hpΩ, hsub, hzero⟩ := hloc_S p hp
        exact ⟨Ω, hΩ_open, hpΩ, fun _ => ⟨hsub, hzero⟩, fun h => absurd hp h⟩
      · exact ⟨(bd S)ᶜ, (isClosed_bd S).isOpen_compl, hp, fun h => absurd h hp, fun _ => Subset.rfl⟩
    choose Ω hΩ_open hpΩ hΩ_bd hΩ_not using hloc_all
    let N_bd : Set (S × S) := ⋃ p : S, Ω p ×ˢ Ω p
    have hN_bd_open : IsOpen N_bd := isOpen_iUnion fun p => (hΩ_open p).prod (hΩ_open p)
    have hNear : NearDiag N_bd := fun p =>
      hN_bd_open.mem_nhds (mem_iUnion.mpr ⟨p, hpΩ p, hpΩ p⟩)
    refine ⟨N_bd, hNear, fun x hx y hy hxy => ?_⟩
    obtain ⟨p, hxp, hyp⟩ := mem_iUnion.mp hxy
    have hp_bd : p ∈ bd S := by
      by_contra hnot
      exact hΩ_not p hnot hxp hx
    obtain ⟨hsub_coc, hzero⟩ := hΩ_bd p hp_bd
    have h1 := (hzero x ⟨hxp, hx⟩).1
    have h2 := (hzero y ⟨hyp, hy⟩).2
    have h3 := hcoc x p y (hsub_coc ⟨hxp, hpΩ p⟩) (hsub_coc ⟨hpΩ p, hyp⟩) (hsub_coc ⟨hxp, hyp⟩)
    rw [← h3, h1, h2, add_zero]
  exact ⟨φ, g, hφ_coc, hbd_zero, hprim, hg_01⟩

end Net

local notation "K" => ZMod 2

/-- **(2.2)** (Euler's formula for seam graphs, page 216): if `N` is a net in a surface
`S ≃ₜ Σ(a, b, c)` and `J` is its seam graph, then `|E(J)| + 1 = |V(J)| + 2a + b + c`. -/
@[nolint unusedArguments] theorem seamGraph_euler_formula (S : Type u) [TopologicalSpace S]
    [T1Space S]
    (hS : IsSurface S) (a b c : ℕ) (he : Nonempty (S ≃ₜ SurfaceModel a b c))
    (J : Drawing S) (hSeam : IsSeamGraph J) :
    J.E.ncard + 1 = J.V.ncard + 2 * a + b + c := by
  rcases he with ⟨e_surf⟩
  rcases hSeam with ⟨N, hJ⟩
  have : T2Space S := hS.2.1
  have hpos : 0 < N.r := N.r_pos_of_isSeamGraphFor hJ
  have hfin_V : N.seamV.Finite := N.finite_seamV
  have hfin_bdV : (bd S ∩ N.seamV).Finite := hfin_V.subset inter_subset_right
  obtain ⟨ht_model, f_ew, hf_ew⟩ := presents_ew a b c
  have hcuffs_eq : (cuffs S).ncard = c := by
    rw [ncard_cuffs_congr e_surf, ncard_cuffs hf_ew]
  have hkCl_eq : Nat.card (KCl S K) = 2 ^ (2 * a + b) := by
    rw [card_kCl_congr e_surf, PaperLib.GraphMinor.Surface.card_kCl (A := K) hf_ew, card_lam_two]
  choose φ_v g_v hφ_v_coc hφ_v_bd hg_v_prim hg_v_01 using N.exists_cocycle_of_net_volt hS
  choose N_bd_v hN_bd_v hbd_v using hφ_v_bd
  have hφ_v_mem : ∀ v : Fin N.r → K, φ_v v ∈ KSet S K := by
    intro v
    refine ⟨hφ_v_coc v, 0, N_bd_v v, hN_bd_v v, fun x hx y hy hxy => ?_⟩
    simp [hbd_v v x hx y hy hxy]
  let toKCl : (Fin N.r → K) → KCl S K := fun v =>
    Quotient.mk (kSetoid S K) ⟨φ_v v, hφ_v_mem v⟩
  have hrel_iff : ∀ v w : Fin N.r → K,
      CohRel (φ_v v) (φ_v w) ↔ (Submodule.quotientRel (LinearMap.range N.δ)).r v w := by
    intro v w
    rw [N.cohRel_iff_mem_range_δ hS hpos (hφ_v_coc v) (hφ_v_coc w)
      (hN_bd_v v) (hN_bd_v w) (hbd_v v) (hbd_v w) (hg_v_prim v) (hg_v_prim w)]
    rw [Submodule.quotientRel_def]
    have hfun : (fun i => g_v v (N.f i 0) + g_v v (N.f i 1) +
        (g_v w (N.f i 0) + g_v w (N.f i 1))) = v - w := by
      ext i
      rw [hg_v_01 v i, hg_v_01 w i]
      exact (CharTwo.sub_eq_add (v i) (w i)).symm
    rw [hfun]
  let Φ : ((Fin N.r → K) ⧸ LinearMap.range N.δ) → KCl S K :=
    Quotient.lift toKCl fun v w hvw => Quotient.sound ((hrel_iff v w).mpr hvw)
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · refine Quotient.ind₂ fun v w h => Quotient.sound ?_
      exact (hrel_iff v w).mp (Quotient.exact h)
    · intro q
      obtain ⟨⟨φ, hφ_coc, h_bd, N_bd, hN_bd, hbd⟩, rfl⟩ := Quotient.exists_rep q
      let φ' : S → S → K := fun x y => φ x y + h_bd x + h_bd y
      have hφ'_coc : IsCoc φ' := by
        obtain ⟨N_c, hN_c, hc⟩ := hφ_coc
        refine ⟨N_c, hN_c, fun x y z hxy hyz hxz => ?_⟩
        dsimp [φ']
        rw [← hc x y z hxy hyz hxz]
        have hring : (φ x y + h_bd x + h_bd y) + (φ y z + h_bd y + h_bd z) =
            (φ x y + φ y z + h_bd x + h_bd z) + (h_bd y + h_bd y) := by ring
        rw [hring, CharTwo.add_self_eq_zero, add_zero]
      have hφ'_bd : ∀ x ∈ bd S, ∀ y ∈ bd S, (x, y) ∈ N_bd → φ' x y = 0 := by
        intro x hx y hy hxy
        dsimp [φ']
        rw [hbd x hx y hy hxy, CharTwo.neg_eq]
        have hring : h_bd x + h_bd y + h_bd x + h_bd y =
            (h_bd x + h_bd x) + (h_bd y + h_bd y) := by ring
        rw [hring, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
      have hrel_φ : CohRel φ' φ := by
        refine ⟨h_bd, univ, fun _ => univ_mem, fun x y _ => ?_⟩
        dsimp [φ']
        rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add]
        have hring : (φ x y + h_bd x + h_bd y) + φ x y =
            (φ x y + φ x y) + (h_bd y + h_bd x) := by ring
        rw [hring, CharTwo.add_self_eq_zero, zero_add]
      have hpbk_coc : IsCoc (pbk N.φ φ') := by
        obtain ⟨N_c, hN_c, hc⟩ := hφ'_coc
        refine ⟨(fun p : N.D × N.D => (N.φ p.1, N.φ p.2)) ⁻¹' N_c, fun z => ?_,
          fun a b c hab hbc hac => hc _ _ _ hab hbc hac⟩
        exact ((N.quotientMap_φ.continuous.comp continuous_fst).prodMk
          (N.quotientMap_φ.continuous.comp continuous_snd)).continuousAt.preimage_mem_nhds
          (hN_c (N.φ z))
      obtain ⟨g', hg'_prim⟩ := Net.exists_prim_disc hpbk_coc N.isClosedDisc_D
      let v : Fin N.r → K := fun i => g' (N.f i 0) + g' (N.f i 1)
      have hrel_v : CohRel (φ_v v) φ' := by
        rw [N.cohRel_iff_mem_range_δ hS hpos (hφ_v_coc v) hφ'_coc
          (hN_bd_v v) hN_bd (hbd_v v) hφ'_bd (hg_v_prim v) hg'_prim]
        have hzero : (fun i => g_v v (N.f i 0) + g_v v (N.f i 1) +
            (g' (N.f i 0) + g' (N.f i 1))) = 0 := by
          ext i
          rw [hg_v_01 v i]
          exact CharTwo.add_self_eq_zero (v i)
        rw [hzero]
        exact Submodule.zero_mem _
      refine ⟨Submodule.Quotient.mk v, Quotient.sound (hrel_v.trans hrel_φ)⟩
  have hcard_quot : Nat.card ((Fin N.r → K) ⧸ LinearMap.range N.δ) =
      2 ^ Module.finrank K ((Fin N.r → K) ⧸ LinearMap.range N.δ) := by
    have h : Nat.card ((Fin N.r → K) ⧸ LinearMap.range N.δ) =
        Nat.card K ^ Module.finrank K ((Fin N.r → K) ⧸ LinearMap.range N.δ) :=
      Module.natCard_eq_pow_finrank
    rwa [Nat.card_zmod] at h
  have hfinrank_quot : Module.finrank K ((Fin N.r → K) ⧸ LinearMap.range N.δ) = 2 * a + b := by
    have h1 : 2 ^ Module.finrank K ((Fin N.r → K) ⧸ LinearMap.range N.δ) = 2 ^ (2 * a + b) := by
      rw [← hcard_quot, ← hkCl_eq, Nat.card_congr (Equiv.ofBijective Φ hΦ_bij)]
    exact Nat.pow_right_injective (le_refl 2) h1
  have hquot_add := Submodule.finrank_quotient_add_finrank (LinearMap.range N.δ)
  rw [Module.finrank_fin_fun, hfinrank_quot] at hquot_add
  have hrange_δ := N.finrank_range_δ hS hpos
  have hW_bd := N.finrank_wBd hS hpos
  have hE := N.ncard_E_seamGraph hS hJ
  have hV : J.V = N.seamV := hJ.2.2
  rw [hV] at hE ⊢
  rw [hcuffs_eq] at hW_bd
  omega

end PaperLib.GraphMinor.GM07
