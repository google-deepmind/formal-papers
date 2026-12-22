module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMap
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSplit
import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
import PaperLib.Combinatorics.StructuralDecomposition.WagnerEdgeSurgery
import PaperLib.Combinatorics.StructuralDecomposition.WagnerPlanarMap
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Combinatorial Planar Map Two-Sum and Planar Supergraph Existence

Develops `2`-sum gluing for combinatorial planar maps (`SimpleGraph.PlanarMap`) and proves
that every finite `2`-vertex-connected Wagner-planar graph embeds as a spanning subgraph of a
`2`-connected graph admitting a `PlanarMap`:

1. `planarMap_twoSum`: glues combinatorial planar maps along a shared separating edge
   `(p, q)` when the second piece is `2`-connected, via `4`-swap rotation splicing and Euler
   characteristic `2`.
2. `exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected`: every finite `2`-connected
   `IsWagnerPlanar` graph embeds in a `2`-connected graph admitting a `PlanarMap`.
3. `exists_planarMap_twoSum_fin4`: explicit non-degenerate witness on `Fin 4` obtained by
   `2`-summing two copies of `K_3` along a shared edge.
-/

public section

namespace SimpleGraph

open Equiv Equiv.Perm TauCeti

/-! ### 1. Planar Map Two-Sum Gluing -/

section PlanarMapTwoSumGluing

private lemma sameFace_not_symm_twoSum {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (e : G.Dart) :
    ¬ M.SameFace e e.symm := by
  intro hsf
  obtain ⟨m, hm3, _, _, hc_inj, _, hsame⟩ := M.exists_faceCycle_enum h2 e
  obtain ⟨⟨j, hj⟩, hj_eq⟩ := (hsame e.symm).mp hsf
  have hj1 : (⟨j, hj⟩ : Fin m) = ⟨1, by omega⟩ := hc_inj (by
    change ((M.facePerm ^ j) e).fst = (M.facePerm e).fst
    rw [hj_eq, M.facePerm_fst]; rfl)
  have hj_val : j = 1 := congrArg Fin.val hj1
  subst hj_val
  have hfp : M.facePerm e = e.symm := by simpa using hj_eq
  have h2_eq : (⟨2, by omega⟩ : Fin m) = ⟨0, by omega⟩ := hc_inj (by
    change ((M.facePerm ^ 2) e).fst = ((M.facePerm ^ 0) e).fst
    rw [pow_two, Perm.mul_apply, hfp, M.facePerm_fst]; simp)
  have : (2 : ℕ) = 0 := congrArg Fin.val h2_eq
  omega

private lemma pred_zpow_iff {α : Type*} (σ : Perm α) (P : α → Prop)
    (hpres : ∀ y, P (σ y) ↔ P y) (x : α) (m : ℤ) : P ((σ ^ m) x) ↔ P x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show (k : ℤ) + 1 = 1 + k from add_comm _ _, zpow_add, zpow_one, Perm.mul_apply,
      hpres, ih]
  | pred k ih =>
    rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) from by omega, zpow_add, zpow_neg_one, Perm.mul_apply]
    have h1 := (hpres (σ⁻¹ ((σ ^ (-(k : ℤ))) x))).symm
    rw [show σ (σ⁻¹ ((σ ^ (-(k : ℤ))) x)) = (σ ^ (-(k : ℤ))) x from
      σ.apply_symm_apply _] at h1
    exact h1.trans ih

private lemma rot_ne_self_of_two_conn {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (e : G.Dart) : M.rot e ≠ e := by
  let _ := Fintype.ofFinite V
  classical
  have hdeg : 2 ≤ G.degree e.fst := h2.two_le_degree_of_two e.fst
  have hcard : 1 < (G.neighborFinset e.fst).card := by
    rw [← G.card_neighborFinset_eq_degree] at hdeg; omega
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hcard
  obtain ⟨w, hw, hne⟩ : ∃ w ∈ G.neighborFinset e.fst, w ≠ e.snd :=
    if ha_eq : a = e.snd then ⟨b, hb, fun h ↦ hab (ha_eq.trans h.symm)⟩
    else ⟨a, ha, ha_eq⟩
  let d' : G.Dart := ⟨(e.fst, w), (G.mem_neighborFinset e.fst w).mp hw⟩
  have hne_d : d' ≠ e := fun h ↦ hne (congrArg (fun d : G.Dart ↦ d.snd) h)
  intro hfix
  obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq e d' rfl
  exact hne_d (hk.symm.trans ((pred_zpow_iff M.rot (· = e)
    (fun y ↦ ⟨fun h ↦ M.rot.injective (h.trans hfix.symm), fun h ↦ h ▸ hfix⟩) e k).mpr rfl))

private lemma sameCycle_excise_pt {α : Type*} [Finite α] [DecidableEq α] (σ : Perm α)
    {a x y : α} (hxy : σ.SameCycle x y) (hxa : x ≠ a) (hya : y ≠ a) (hsa : σ a ≠ a) :
    (Equiv.swap a (σ a) * σ).SameCycle x y := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  have hmain : ∀ (m : ℕ) {z : α}, z ≠ a → (σ ^ m) z ≠ a →
      (Equiv.swap a (σ a) * σ).SameCycle z ((σ ^ m) z) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro z hza hzma
      rcases m with _ | m
      · rw [pow_zero, Perm.one_apply]
      · by_cases h1 : σ z = a
        · have hstep : (Equiv.swap a (σ a) * σ) z = σ a := by
            rw [Perm.mul_apply, h1, Equiv.swap_apply_left]
          rcases m with _ | m'
          · exfalso; apply hzma; simpa [pow_one] using h1
          · have heq : (σ ^ (m' + 1 + 1)) z = (σ ^ m') (σ a) := by
              rw [pow_succ, Perm.mul_apply, h1, pow_succ, Perm.mul_apply]
            rw [heq] at hzma ⊢
            exact Equiv.Perm.SameCycle.trans
              ⟨(1 : ℤ), by rw [zpow_one, hstep]⟩ (ih m' (by omega) hsa hzma)
        · have h2 : σ z ≠ σ a := fun h ↦ hza (σ.injective h)
          have hstep : (Equiv.swap a (σ a) * σ) z = σ z := by
            rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
          have heq : (σ ^ (m + 1)) z = (σ ^ m) (σ z) := by rw [pow_succ, Perm.mul_apply]
          rw [heq] at hzma ⊢
          exact Equiv.Perm.SameCycle.trans
            ⟨(1 : ℤ), by rw [zpow_one, hstep]⟩ (ih m (by omega) h1 hzma)
  exact hmain n hxa hya

private lemma sameCycle_of_swap_mul_of_sameCycle {α : Type*} [DecidableEq α]
    {σ : Perm α} {a b x y : α} (hab : σ.SameCycle a b)
    (h : (Equiv.swap a b * σ).SameCycle x y) : σ.SameCycle x y := by
  rcases Equiv.Perm.SameCycle.sameCycle_or_of_swap_mul h with hxy | ⟨hx, hy⟩
  · exact hxy
  · have hxa : σ.SameCycle x a := hx.elim id (·.trans hab.symm)
    have hya : σ.SameCycle y a := hy.elim id (·.trans hab.symm)
    exact hxa.trans hya.symm

/-- **Planar Map Two-Sum**: given a simple graph `H` whose edges all lie inside `V₁` or `V₂`
with `V₁ ∩ V₂ = {p, q}` and `H.Adj p q`, if `H.induce V₂` is `2`-connected then any pair of
planar maps on `H.induce V₁` and `H.induce V₂` glues to a `PlanarMap H`. -/
theorem planarMap_twoSum {V : Type*} [Finite V] {H : SimpleGraph V} {V₁ V₂ : Set V}
    {p q : V} (hpq : p ≠ q) (hadj_pq : H.Adj p q)
    (hinter : V₁ ∩ V₂ = {p, q})
    (hadj_sub : ∀ ⦃x y : V⦄, H.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂))
    (h2₂ : (H.induce V₂).IsVertexConnected 2)
    (M₁ : PlanarMap (H.induce V₁)) (M₂ : PlanarMap (H.induce V₂)) :
    Nonempty (PlanarMap H) := by
  classical
  let _ := Fintype.ofFinite V
  let G₁ := H.induce V₁
  let G₂ := H.induce V₂
  let _ : Finite G₁.Dart := M₁.finite_dart
  let _ : Finite G₂.Dart := M₂.finite_dart
  let _ := Fintype.ofFinite G₁.Dart
  let _ := Fintype.ofFinite G₂.Dart
  let _ := Fintype.ofFinite H.Dart
  have hp_in : p ∈ V₁ ∩ V₂ := hinter ▸ Set.mem_insert p {q}
  have hq_in : q ∈ V₁ ∩ V₂ := hinter ▸ Set.mem_insert_of_mem p rfl
  let p₁ : V₁ := ⟨p, hp_in.1⟩
  let q₁ : V₁ := ⟨q, hq_in.1⟩
  let p₂ : V₂ := ⟨p, hp_in.2⟩
  let q₂ : V₂ := ⟨q, hq_in.2⟩
  let e₁p : G₁.Dart := ⟨(p₁, q₁), hadj_pq⟩
  let e₁m : G₁.Dart := e₁p.symm
  let e₂p : G₂.Dart := ⟨(p₂, q₂), hadj_pq⟩
  let e₂m : G₂.Dart := e₂p.symm
  let αn := M₁.rot e₁p
  let βn := M₂.rot e₂p
  let δv := M₂.rot e₂m
  let Y := G₁.Dart ⊕ G₂.Dart
  let A : Y := Sum.inl αn
  let B : Y := Sum.inr βn
  let C : Y := Sum.inl e₁m
  let D : Y := Sum.inr δv
  let E : Y := Sum.inr e₂m
  let F : Y := Sum.inr e₂p
  have hFB : F ≠ B := fun h ↦ rot_ne_self_of_two_conn h2₂ M₂ e₂p ((Sum.inr.inj h).symm)
  have hED : E ≠ D := fun h ↦ rot_ne_self_of_two_conn h2₂ M₂ e₂m ((Sum.inr.inj h).symm)
  have hFE : F ≠ E := fun h ↦ hpq (congrArg (fun d : G₂.Dart ↦ d.fst.val) (Sum.inr.inj h))
  have hAC : A ≠ C := fun h ↦ hpq (by
    have h1 : αn.fst.val = p := congrArg Subtype.val (M₁.rot_fst e₁p)
    exact h1.symm.trans (congrArg (fun d : G₁.Dart ↦ d.fst.val) (Sum.inl.inj h)))
  have hBD : B ≠ D := fun h ↦ hpq (by
    have h1 : βn.fst.val = p := congrArg Subtype.val (M₂.rot_fst e₂p)
    have h2 : δv.fst.val = q := congrArg Subtype.val (M₂.rot_fst e₂m)
    exact h1.symm.trans ((congrArg (fun d : G₂.Dart ↦ d.fst.val) (Sum.inr.inj h)).trans h2))
  have hBE : B ≠ E := fun h ↦ hpq (by
    have h1 : βn.fst.val = p := congrArg Subtype.val (M₂.rot_fst e₂p)
    exact h1.symm.trans (congrArg (fun d : G₂.Dart ↦ d.fst.val) (Sum.inr.inj h)))
  have hFD : F ≠ D := fun h ↦ hpq (by
    have h2 : δv.fst.val = q := congrArg Subtype.val (M₂.rot_fst e₂m)
    exact (congrArg (fun d : G₂.Dart ↦ d.fst.val) (Sum.inr.inj h)).trans h2)
  let ρ₀ : Perm Y := M₁.rot.sumCongr M₂.rot
  let α₀ : Perm Y := G₁.dartSymmPerm.sumCongr G₂.dartSymmPerm
  let ρ₁ : Perm Y := Equiv.swap F B * ρ₀
  let ρ₂ : Perm Y := Equiv.swap E D * ρ₁
  let ρ₃ : Perm Y := Equiv.swap A B * ρ₂
  let ρ_new : Perm Y := Equiv.swap C D * ρ₃
  let α_new : Perm Y := Equiv.swap F E * α₀
  have hρ₀F : ρ₀ F = B := rfl
  have hρ₀E : ρ₀ E = D := rfl
  have hα₀F : α₀ F = E := rfl
  have hα₀E : α₀ E = F := rfl
  have hρ₁E : ρ₁ E = D := by
    simp only [ρ₁, Perm.mul_apply, hρ₀E]
    exact Equiv.swap_apply_of_ne_of_ne hFD.symm hBD.symm
  have hρ₁_F : ρ₁ F = F := by simp [ρ₁, hρ₀F]
  have hρ₂_F : ρ₂ F = F := by
    simp only [ρ₂, Perm.mul_apply, hρ₁_F]
    exact Equiv.swap_apply_of_ne_of_ne hFE hFD
  have hρ₂_E : ρ₂ E = E := by simp [ρ₂, hρ₁E]
  have hρ₃_F : ρ₃ F = F := by
    simp only [ρ₃, Perm.mul_apply, hρ₂_F]
    exact Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hFB
  have hρ₃_E : ρ₃ E = E := by
    simp only [ρ₃, Perm.mul_apply, hρ₂_E]
    exact Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hBE.symm
  have hρ_F : ρ_new F = F := by
    simp only [ρ_new, Perm.mul_apply, hρ₃_F]
    exact Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hFD
  have hρ_E : ρ_new E = E := by
    simp only [ρ_new, Perm.mul_apply, hρ₃_E]
    exact Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hED
  have hα_F : α_new F = F := by simp [α_new, hα₀F]
  have hα_E : α_new E = E := by simp [α_new, hα₀E]
  have horb_ρ₁ : TauCeti.orbitCount ρ₁ = TauCeti.orbitCount ρ₀ + 1 :=
    TauCeti.orbitCount_swap_mul_of_sameCycle hFB ⟨1, by simp [hρ₀F]⟩
  have horb_ρ₂ : TauCeti.orbitCount ρ₂ = TauCeti.orbitCount ρ₁ + 1 :=
    TauCeti.orbitCount_swap_mul_of_sameCycle hED ⟨1, by simp [hρ₁E]⟩
  have hnot_ρ₂ : ¬ ρ₂.SameCycle A B := fun ⟨k, hk⟩ ↦ by
    let IsLeft : Y → Prop := fun y ↦ match y with | Sum.inl _ => True | Sum.inr _ => False
    have hpres : ∀ y, IsLeft (ρ₂ y) ↔ IsLeft y := fun y ↦ by
      rcases y with d | d
      · have h1 : ρ₁ (Sum.inl d) = Sum.inl (M₁.rot d) := by
          simp only [ρ₁, Perm.mul_apply]; change Equiv.swap F B (Sum.inl (M₁.rot d)) = _
          exact Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
        have h2 : ρ₂ (Sum.inl d) = Sum.inl (M₁.rot d) := by
          simp only [ρ₂, Perm.mul_apply, h1]
          exact Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
        rw [h2]
      · have hd₁ : ∃ d₁, ρ₁ (Sum.inr d) = Sum.inr d₁ := by
          simp only [ρ₁, Perm.mul_apply]; change ∃ d'', Equiv.swap F B (Sum.inr (M₂.rot d)) = _
          by_cases h1 : Sum.inr (M₂.rot d) = F
          · exact ⟨βn, by rw [h1, Equiv.swap_apply_left]⟩
          · by_cases h2 : Sum.inr (M₂.rot d) = B
            · exact ⟨e₂p, by rw [h2, Equiv.swap_apply_right]⟩
            · exact ⟨M₂.rot d, Equiv.swap_apply_of_ne_of_ne h1 h2⟩
        obtain ⟨d₁, hd₁'⟩ := hd₁
        have hd₂ : ∃ d₂, ρ₂ (Sum.inr d) = Sum.inr d₂ := by
          simp only [ρ₂, Perm.mul_apply, hd₁']
          by_cases h1 : Sum.inr d₁ = E
          · exact ⟨δv, by rw [h1, Equiv.swap_apply_left]⟩
          · by_cases h2 : Sum.inr d₁ = D
            · exact ⟨e₂m, by rw [h2, Equiv.swap_apply_right]⟩
            · exact ⟨d₁, Equiv.swap_apply_of_ne_of_ne h1 h2⟩
        obtain ⟨d₂, hd₂'⟩ := hd₂
        rw [hd₂']
    exact (hk ▸ pred_zpow_iff ρ₂ IsLeft hpres A k).mpr trivial
  have horb_ρ₃ : TauCeti.orbitCount ρ₃ + 1 = TauCeti.orbitCount ρ₂ :=
    TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnot_ρ₂
  have hnot_ρ₃ : ¬ ρ₃.SameCycle C D := fun ⟨k, hk⟩ ↦ by
    let IsInlQ : Y → Prop := fun y ↦
      match y with | Sum.inl d => d.fst.val = q | Sum.inr _ => False
    have hpres : ∀ y, IsInlQ (ρ₃ y) ↔ IsInlQ y := fun y ↦ by
      rcases y with d | d
      · have h1 : ρ₁ (Sum.inl d) = Sum.inl (M₁.rot d) := by
          simp only [ρ₁, Perm.mul_apply]; change Equiv.swap F B (Sum.inl (M₁.rot d)) = _
          exact Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
        have h2 : ρ₂ (Sum.inl d) = Sum.inl (M₁.rot d) := by
          simp only [ρ₂, Perm.mul_apply, h1]
          exact Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
        have h3 : ρ₃ (Sum.inl d) = Equiv.swap A B (Sum.inl (M₁.rot d)) := by
          simp only [ρ₃, Perm.mul_apply, h2]
        rw [h3]
        by_cases hA : Sum.inl (M₁.rot d) = A
        · rw [hA, Equiv.swap_apply_left]
          have hfp : d.fst.val = p :=
            (congrArg Subtype.val (M₁.rot_fst d)).symm.trans
              ((congrArg (fun z : G₁.Dart ↦ z.fst.val) (Sum.inl.inj hA)).trans
                (congrArg Subtype.val (M₁.rot_fst e₁p)))
          simp [IsInlQ, B, hfp, hpq]
        · rw [Equiv.swap_apply_of_ne_of_ne hA Sum.inl_ne_inr]
          simp [IsInlQ, congrArg Subtype.val (M₁.rot_fst d)]
      · have h_inr : ∀ z : Y, (∃ d', z = Sum.inr d') → ∃ d', ρ₁ z = Sum.inr d' := by
          rintro _ ⟨d', rfl⟩
          simp only [ρ₁, Perm.mul_apply]; change ∃ d'', Equiv.swap F B (Sum.inr (M₂.rot d')) = _
          by_cases h1 : Sum.inr (M₂.rot d') = F
          · exact ⟨βn, by rw [h1, Equiv.swap_apply_left]⟩
          · by_cases h2 : Sum.inr (M₂.rot d') = B
            · exact ⟨e₂p, by rw [h2, Equiv.swap_apply_right]⟩
            · exact ⟨M₂.rot d', Equiv.swap_apply_of_ne_of_ne h1 h2⟩
        obtain ⟨d₁, hd₁⟩ := h_inr (Sum.inr d) ⟨d, rfl⟩
        have hd₂ : ∃ d₂, ρ₂ (Sum.inr d) = Sum.inr d₂ := by
          simp only [ρ₂, Perm.mul_apply, hd₁]
          by_cases h1 : Sum.inr d₁ = E
          · exact ⟨δv, by rw [h1, Equiv.swap_apply_left]⟩
          · by_cases h2 : Sum.inr d₁ = D
            · exact ⟨e₂m, by rw [h2, Equiv.swap_apply_right]⟩
            · exact ⟨d₁, Equiv.swap_apply_of_ne_of_ne h1 h2⟩
        obtain ⟨d₂, hd₂'⟩ := hd₂
        simp only [ρ₃, Perm.mul_apply, hd₂']
        by_cases hB' : Sum.inr d₂ = B
        · rw [hB', Equiv.swap_apply_right]
          have hfp : αn.fst.val = p := congrArg Subtype.val (M₁.rot_fst e₁p)
          simp [IsInlQ, A, hfp, hpq]
        · rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hB']
    have hC_q : IsInlQ C := by simp [IsInlQ, C, e₁m, e₁p, q₁]
    exact (hk ▸ pred_zpow_iff ρ₃ IsInlQ hpres C k).mpr hC_q
  have horb_ρnew : TauCeti.orbitCount ρ_new + 1 = TauCeti.orbitCount ρ₃ :=
    TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnot_ρ₃
  have horb_ρ_eq : (TauCeti.orbitCount ρ_new : ℤ) = TauCeti.orbitCount ρ₀ := by omega
  have horb_α_eq : (TauCeti.orbitCount α_new : ℤ) = TauCeti.orbitCount α₀ + 1 := by
    have h := TauCeti.orbitCount_swap_mul_of_sameCycle hFE ⟨1, by simpa using hα₀F⟩
    dsimp only [α_new]; omega
  -- Face product identity and orbit count
  let φ₀ : Perm Y := ρ₀ * α₀
  let φ₁ : Perm Y := Equiv.swap F D * φ₀
  let φ₂ : Perm Y := Equiv.swap E B * φ₁
  let φ₃ : Perm Y := Equiv.swap C D * φ₂
  let φ₄ : Perm Y := Equiv.swap B C * φ₃
  let φ₅ : Perm Y := Equiv.swap A B * φ₄
  have hφ_eq : ρ_new * α_new = φ₅ := by
    have hswap_conj : ρ₀ * Equiv.swap F E = Equiv.swap B D * ρ₀ := by
      ext y
      simp only [Perm.mul_apply]
      by_cases hyF : y = F
      · subst hyF; rw [Equiv.swap_apply_left, hρ₀E, hρ₀F, Equiv.swap_apply_left]
      · by_cases hyE : y = E
        · subst hyE; rw [Equiv.swap_apply_right, hρ₀F, hρ₀E, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hyF hyE]
          rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hyF (ρ₀.injective (h.trans hρ₀F.symm)))
            (fun h ↦ hyE (ρ₀.injective (h.trans hρ₀E.symm)))]
    have hperm_id : Equiv.swap C D * Equiv.swap A B * Equiv.swap E D * Equiv.swap F B *
        Equiv.swap B D = Equiv.swap A B * Equiv.swap B C * Equiv.swap C D *
          Equiv.swap E B * Equiv.swap F D := by
      have hsw : ∀ {x u v : Y}, x ≠ u → x ≠ v → Equiv.swap u v x = x :=
        fun h1 h2 ↦ Equiv.swap_apply_of_ne_of_ne h1 h2
      ext y
      simp only [Perm.mul_apply]
      rcases eq_or_ne y A with rfl | hA
      · rw [hsw Sum.inl_ne_inr Sum.inl_ne_inr, hsw Sum.inl_ne_inr Sum.inl_ne_inr,
          hsw Sum.inl_ne_inr Sum.inl_ne_inr, Equiv.swap_apply_left,
          hsw Sum.inr_ne_inl hBD, hsw Sum.inl_ne_inr Sum.inl_ne_inr,
          hsw Sum.inl_ne_inr Sum.inl_ne_inr, hsw hAC Sum.inl_ne_inr,
          hsw Sum.inl_ne_inr hAC, Equiv.swap_apply_left]
      rcases eq_or_ne y B with rfl | hB
      · rw [Equiv.swap_apply_left, hsw hFD.symm hBD.symm, Equiv.swap_apply_right,
          hsw Sum.inr_ne_inl hBE.symm, hsw Sum.inr_ne_inl hED,
          hsw hFB.symm hBD, Equiv.swap_apply_right, hsw Sum.inr_ne_inl hED,
          hsw hBE.symm Sum.inr_ne_inl, hsw Sum.inr_ne_inl hBE.symm]
      rcases eq_or_ne y C with rfl | hC
      · rw [hsw Sum.inl_ne_inr Sum.inl_ne_inr, hsw Sum.inl_ne_inr Sum.inl_ne_inr,
          hsw Sum.inl_ne_inr Sum.inl_ne_inr, hsw hAC.symm Sum.inl_ne_inr,
          Equiv.swap_apply_left, hsw Sum.inl_ne_inr Sum.inl_ne_inr,
          hsw Sum.inl_ne_inr Sum.inl_ne_inr, Equiv.swap_apply_left,
          hsw hBD.symm Sum.inr_ne_inl, hsw Sum.inr_ne_inl hBD.symm]
      rcases eq_or_ne y D with rfl | hD
      · rw [Equiv.swap_apply_right, Equiv.swap_apply_right, hsw hFE hFD,
          hsw Sum.inr_ne_inl hFB, hsw Sum.inr_ne_inl hFD,
          Equiv.swap_apply_right, hsw hFE hFB, hsw Sum.inr_ne_inl hFD,
          hsw hFB Sum.inr_ne_inl, hsw Sum.inr_ne_inl hFB]
      rcases eq_or_ne y E with rfl | hE
      · rw [hsw hBE.symm hED, hsw hFE.symm hBE.symm, Equiv.swap_apply_left,
          hsw Sum.inr_ne_inl hBD.symm, Equiv.swap_apply_right,
          hsw hFE.symm hED, Equiv.swap_apply_left, hsw Sum.inr_ne_inl hBD,
          Equiv.swap_apply_left, hsw hAC.symm Sum.inl_ne_inr]
      rcases eq_or_ne y F with rfl | hF
      · rw [hsw hFB hFD, Equiv.swap_apply_left, hsw hBE hBD,
          Equiv.swap_apply_right, hsw hAC Sum.inl_ne_inr,
          Equiv.swap_apply_left, hsw hED.symm hBD.symm, Equiv.swap_apply_right,
          Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [hsw hB hD, hsw hF hB, hsw hE hD, hsw hA hB, hsw hC hD,
          hsw hF hD, hsw hE hB, hsw hC hD, hsw hB hC, hsw hA hB]
    calc ρ_new * α_new
        = (Equiv.swap C D * Equiv.swap A B * Equiv.swap E D * Equiv.swap F B) *
            (ρ₀ * Equiv.swap F E) * α₀ := by simp only [ρ_new, ρ₃, ρ₂, ρ₁, α_new, mul_assoc]
      _ = (Equiv.swap C D * Equiv.swap A B * Equiv.swap E D * Equiv.swap F B *
            Equiv.swap B D) * (ρ₀ * α₀) := by rw [hswap_conj]; simp only [mul_assoc]
      _ = φ₅ := by rw [hperm_id]; simp only [φ₅, φ₄, φ₃, φ₂, φ₁, φ₀, mul_assoc]
  have hφ₀F : φ₀ F = D := rfl
  have hφ₀E : φ₀ E = B := rfl
  have hφ₁E : φ₁ E = B := by
    simp only [φ₁, Perm.mul_apply, hφ₀E]
    exact Equiv.swap_apply_of_ne_of_ne hFB.symm hBD
  have hφ₀_FD : φ₀.SameCycle F D := ⟨1, by simp [hφ₀F]⟩
  have horb_φ₁ : TauCeti.orbitCount φ₁ = TauCeti.orbitCount φ₀ + 1 :=
    TauCeti.orbitCount_swap_mul_of_sameCycle hFD hφ₀_FD
  have hφ₁_EB : φ₁.SameCycle E B := ⟨1, by simp [hφ₁E]⟩
  have horb_φ₂ : TauCeti.orbitCount φ₂ = TauCeti.orbitCount φ₁ + 1 :=
    TauCeti.orbitCount_swap_mul_of_sameCycle hBE.symm hφ₁_EB
  have hφ₂_sub : ∀ x y, φ₂.SameCycle x y → φ₀.SameCycle x y := fun x y h ↦
    sameCycle_of_swap_mul_of_sameCycle hφ₀_FD (sameCycle_of_swap_mul_of_sameCycle hφ₁_EB h)
  have hφ₀_sum : φ₀ = M₁.facePerm.sumCongr M₂.facePerm := Equiv.ext fun x ↦ by
    cases x <;>
      simp only [φ₀, ρ₀, α₀, Perm.mul_apply, PlanarMap.facePerm_def] <;> rfl
  have hnot_φ₂_CD : ¬ φ₂.SameCycle C D := fun h ↦
    not_sameCycle_sumCongr_inl_inr M₁.facePerm M₂.facePerm e₁m δv (by
      simpa [hφ₀_sum] using hφ₂_sub C D h)
  have horb_φ₃ : TauCeti.orbitCount φ₃ + 1 = TauCeti.orbitCount φ₂ :=
    TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnot_φ₂_CD
  have hnot_φ₃_BC : ¬ φ₃.SameCycle B C := fun h ↦ by
    rcases Equiv.Perm.SameCycle.sameCycle_or_of_swap_mul h with hbc | ⟨hb, _⟩
    · exact not_sameCycle_sumCongr_inl_inr M₁.facePerm M₂.facePerm e₁m βn (by
        simpa [hφ₀_sum] using (hφ₂_sub B C hbc).symm)
    · rcases hb with hbc | hbd
      · exact not_sameCycle_sumCongr_inl_inr M₁.facePerm M₂.facePerm e₁m βn (by
          simpa [hφ₀_sum] using (hφ₂_sub B C hbc).symm)
      · have hbd₀ : M₂.SameFace βn δv := (sameCycle_sumCongr_inr).mp (by
          simpa [hφ₀_sum] using hφ₂_sub B D hbd)
        have hf1 : M₂.facePerm e₂m = βn := M₂.facePerm_apply e₂m
        have hf2 : M₂.facePerm e₂p = δv := M₂.facePerm_apply e₂p
        have hsf : M₂.SameFace e₂p e₂m :=
          Equiv.Perm.SameCycle.trans ⟨1, by simpa using hf2⟩
            (Equiv.Perm.SameCycle.trans hbd₀.symm
              (Equiv.Perm.SameCycle.symm ⟨1, by simpa using hf1⟩))
        exact sameFace_not_symm_twoSum h2₂ M₂ e₂p hsf
  have horb_φ₄ : TauCeti.orbitCount φ₄ + 1 = TauCeti.orbitCount φ₃ :=
    TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hnot_φ₃_BC
  have hφ₄_AB : φ₄.SameCycle A B := by
    have hφ₀C : φ₀ C = A := rfl
    have hφ₁C : φ₁ C = A := by
      simp only [φ₁, Perm.mul_apply, hφ₀C]
      exact Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
    have hφ₂C : φ₂ C = A := by
      simp only [φ₂, Perm.mul_apply, hφ₁C]
      exact Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr
    have hφ₃C : φ₃ C = A := by
      simp only [φ₃, Perm.mul_apply, hφ₂C]
      exact Equiv.swap_apply_of_ne_of_ne hAC Sum.inl_ne_inr
    have hφ₄C : φ₄ C = A := by
      simp only [φ₄, Perm.mul_apply, hφ₃C]
      exact Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr hAC
    have hCA : φ₄.SameCycle C A := ⟨1, by simp [hφ₄C]⟩
    have hBC : φ₄.SameCycle B C :=
      TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
        (φ₃.injective.mem_periodicPts C) hnot_φ₃_BC
    exact hCA.symm.trans hBC.symm
  have horb_φ₅ : TauCeti.orbitCount φ₅ = TauCeti.orbitCount φ₄ + 1 :=
    TauCeti.orbitCount_swap_mul_of_sameCycle Sum.inl_ne_inr hφ₄_AB
  have horb_φ_eq : (TauCeti.orbitCount (ρ_new * α_new) : ℤ) =
      TauCeti.orbitCount (ρ₀ * α₀) + 1 := by
    rw [hφ_eq]; change _ = (TauCeti.orbitCount φ₀ : ℤ) + 1; omega
  -- Euler characteristic calculation and restriction to X
  have heul₀ : TauCeti.dartEulerChar ρ₀ α₀ = 4 := by
    dsimp only [ρ₀, α₀]
    rw [dartEulerChar_sumCongr, M₁.dartEulerChar_eq_two, M₂.dartEulerChar_eq_two]
    norm_num
  have heul_new : TauCeti.dartEulerChar ρ_new α_new = 6 := by
    rw [dartEulerChar_eq_sum_sub_card_mul_right, horb_ρ_eq, horb_α_eq, horb_φ_eq]
    have := dartEulerChar_eq_sum_sub_card_mul_right ρ₀ α₀
    omega
  let P : Y → Prop := fun y ↦ y ≠ F ∧ y ≠ E
  have hPρ : ∀ y, P (ρ_new y) ↔ P y := fun y ↦ by
    simp only [P]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun h ↦ h1 ?_, fun h ↦ h2 ?_⟩
    · rw [h, hρ_F]
    · rw [h, hρ_E]
    · exact ρ_new.injective (h.trans hρ_F.symm)
    · exact ρ_new.injective (h.trans hρ_E.symm)
  have hPα : ∀ y, P (α_new y) ↔ P y := fun y ↦ by
    simp only [P]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun h ↦ h1 ?_, fun h ↦ h2 ?_⟩
    · rw [h, hα_F]
    · rw [h, hα_E]
    · exact α_new.injective (h.trans hα_F.symm)
    · exact α_new.injective (h.trans hα_E.symm)
  have hnPρ : ∀ y, (¬ P (ρ_new y)) ↔ (¬ P y) := fun y ↦ not_congr (hPρ y)
  have hnPα : ∀ y, (¬ P (α_new y)) ↔ (¬ P y) := fun y ↦ not_congr (hPα y)
  let S_drop := {y : Y // ¬ P y}
  have heul_drop : TauCeti.dartEulerChar (ρ_new.subtypePerm (p := fun x ↦ ¬ P x) hnPρ)
      (α_new.subtypePerm (p := fun x ↦ ¬ P x) hnPα) = 4 := by
    have hρ1 : ρ_new.subtypePerm (p := fun x ↦ ¬ P x) hnPρ = 1 := by
      ext ⟨y, hy⟩
      simp only [P, not_and_or, not_not] at hy
      rcases hy with rfl | rfl <;> simp [hρ_F, hρ_E]
    have hα1 : α_new.subtypePerm (p := fun x ↦ ¬ P x) hnPα = 1 := by
      ext ⟨y, hy⟩
      simp only [P, not_and_or, not_not] at hy
      rcases hy with rfl | rfl <;> simp [hα_F, hα_E]
    have hcard_drop : Fintype.card S_drop = 2 := by
      let bEquiv : Bool ≃ S_drop :=
        { toFun := fun b ↦ if b then ⟨F, by simp [P]⟩ else ⟨E, by simp [P]⟩
          invFun := fun ⟨y, _⟩ ↦ decide (y = F)
          left_inv := fun b ↦ by cases b <;> simp [hFE.symm]
          right_inv := fun ⟨y, hy⟩ ↦ by
            simp only [P, not_and_or, not_not] at hy
            rcases hy with rfl | rfl <;> simp [hFE.symm] }
      rw [← Fintype.card_congr bEquiv, Fintype.card_bool]
    rw [dartEulerChar_eq_sum_sub_card_mul_right, hρ1, hα1, mul_one, TauCeti.orbitCount_one,
      Nat.card_eq_fintype_card, hcard_drop]
    omega
  have heul_X : TauCeti.dartEulerChar (ρ_new.subtypePerm hPρ) (α_new.subtypePerm hPα) = 2 := by
    have hadd := dartEulerChar_subtypePerm_add ρ_new α_new P hPρ hPα
    omega
  -- Transport from X = {y // P y} to H.Dart
  let X := {y : Y // P y}
  let eDart : X ≃ H.Dart :=
    { toFun := fun ⟨y, _⟩ ↦ match y with
        | Sum.inl d => dartIncl H V₁ d
        | Sum.inr d => dartIncl H V₂ d
      invFun := fun d ↦
        if h : d.fst ∈ V₁ ∧ d.snd ∈ V₁ then
          ⟨Sum.inl ⟨(⟨d.fst, h.1⟩, ⟨d.snd, h.2⟩), d.adj⟩, Sum.inl_ne_inr, Sum.inl_ne_inr⟩
        else
          have h₂ : d.fst ∈ V₂ ∧ d.snd ∈ V₂ := (hadj_sub d.adj).resolve_left h
          ⟨Sum.inr ⟨(⟨d.fst, h₂.1⟩, ⟨d.snd, h₂.2⟩), d.adj⟩,
            fun heq ↦ h (by
              have he : (⟨(⟨d.fst, h₂.1⟩, ⟨d.snd, h₂.2⟩), d.adj⟩ : G₂.Dart) = e₂p :=
                Sum.inr.inj heq
              have hf : d.fst = p := congrArg (fun z : G₂.Dart ↦ z.fst.val) he
              have hs : d.snd = q := congrArg (fun z : G₂.Dart ↦ z.snd.val) he
              exact ⟨hf ▸ hp_in.1, hs ▸ hq_in.1⟩),
            fun heq ↦ h (by
              have he : (⟨(⟨d.fst, h₂.1⟩, ⟨d.snd, h₂.2⟩), d.adj⟩ : G₂.Dart) = e₂m :=
                Sum.inr.inj heq
              have hf : d.fst = q := congrArg (fun z : G₂.Dart ↦ z.fst.val) he
              have hs : d.snd = p := congrArg (fun z : G₂.Dart ↦ z.snd.val) he
              exact ⟨hf ▸ hq_in.1, hs ▸ hp_in.1⟩)⟩
      left_inv := fun ⟨y, hy⟩ ↦ by
        rcases y with d | d
        · simp
        · have hnmem : ¬ ((dartIncl H V₂ d).fst ∈ V₁ ∧ (dartIncl H V₂ d).snd ∈ V₁) := by
            rintro ⟨h1, h2⟩
            have hpq1 : d.fst.val = p ∨ d.fst.val = q := by
              have hmem : d.fst.val ∈ ({p, q} : Set V) := hinter ▸ ⟨h1, d.fst.property⟩
              simpa using hmem
            have hpq2 : d.snd.val = p ∨ d.snd.val = q := by
              have hmem : d.snd.val ∈ ({p, q} : Set V) := hinter ▸ ⟨h2, d.snd.property⟩
              simpa using hmem
            rcases hpq1 with hf | hf <;> rcases hpq2 with hs | hs
            · exact d.adj.ne (Subtype.ext (hf.trans hs.symm))
            · exact hy.1 (congrArg Sum.inr (Dart.ext d e₂p
                (Prod.ext (Subtype.ext hf) (Subtype.ext hs))))
            · exact hy.2 (congrArg Sum.inr (Dart.ext d e₂m
                (Prod.ext (Subtype.ext hf) (Subtype.ext hs))))
            · exact d.adj.ne (Subtype.ext (hf.trans hs.symm))
          simp only [hnmem, ↓reduceDIte]
          rfl
      right_inv := fun d ↦ by
        by_cases h : d.fst ∈ V₁ ∧ d.snd ∈ V₁
        · simp [h]; rfl
        · simp [h]; rfl }
  have hα_conj : eDart.permCongr (α_new.subtypePerm hPα) = H.dartSymmPerm := by
    apply Equiv.ext
    rintro ⟨⟨u, v⟩, huv⟩
    simp only [Equiv.permCongr_apply, dartSymmPerm_apply]
    have hsymm_X : ∀ x : X, (eDart (α_new.subtypePerm hPα x)) = (eDart x).symm := fun ⟨y, hy⟩ ↦ by
      have h1 : α_new y = α₀ y := by
        simp only [α_new, Perm.mul_apply]
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hy.2 (α₀.injective (h.trans hα₀E.symm)))
          (fun h ↦ hy.1 (α₀.injective (h.trans hα₀F.symm)))
      rcases y with d | d
      · have hsub : α_new.subtypePerm hPα ⟨Sum.inl d, hy⟩ =
            ⟨Sum.inl d.symm, by change P (α₀ (Sum.inl d)); rw [← h1]; exact (hPα _).mpr hy⟩ :=
          Subtype.ext h1
        rw [hsub]; apply Dart.ext; rfl
      · have hsub : α_new.subtypePerm hPα ⟨Sum.inr d, hy⟩ =
            ⟨Sum.inr d.symm, by change P (α₀ (Sum.inr d)); rw [← h1]; exact (hPα _).mpr hy⟩ :=
          Subtype.ext h1
        rw [hsub]; apply Dart.ext; rfl
    calc eDart (α_new.subtypePerm hPα (eDart.symm ⟨(u, v), huv⟩))
        = (eDart (eDart.symm ⟨(u, v), huv⟩)).symm := hsymm_X _
      _ = (⟨(u, v), huv⟩ : H.Dart).symm := by rw [eDart.apply_symm_apply]
  let toVtx : Y → V := fun y ↦ match y with | Sum.inl d => d.fst.val | Sum.inr d => d.fst.val
  have hρ_vtx : ∀ y, toVtx (ρ_new y) = toVtx y := fun y ↦ by
    have hswap_vtx : ∀ {a b : Y}, toVtx a = toVtx b →
        ∀ y', toVtx (Equiv.swap a b y') = toVtx y' := fun {a b} hab y' ↦ by
      by_cases h1 : y' = a
      · subst h1; rw [Equiv.swap_apply_left]; exact hab.symm
      · by_cases h2 : y' = b
        · subst h2; rw [Equiv.swap_apply_right]; exact hab
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hv1 : ∀ y', toVtx (Equiv.swap F B y') = toVtx y' :=
      hswap_vtx (congrArg Subtype.val (M₂.rot_fst e₂p)).symm
    have hv2 : ∀ y', toVtx (Equiv.swap E D y') = toVtx y' :=
      hswap_vtx (congrArg Subtype.val (M₂.rot_fst e₂m)).symm
    have hv3 : ∀ y', toVtx (Equiv.swap A B y') = toVtx y' :=
      hswap_vtx ((congrArg Subtype.val (M₁.rot_fst e₁p)).trans
        (congrArg Subtype.val (M₂.rot_fst e₂p)).symm)
    have hv4 : ∀ y', toVtx (Equiv.swap C D y') = toVtx y' :=
      hswap_vtx (congrArg Subtype.val (M₂.rot_fst e₂m)).symm
    have hv0 : toVtx (ρ₀ y) = toVtx y := by
      rcases y with d | d
      · exact congrArg Subtype.val (M₁.rot_fst d)
      · exact congrArg Subtype.val (M₂.rot_fst d)
    calc toVtx (ρ_new y) = toVtx (ρ₃ y) := hv4 _
      _ = toVtx (ρ₂ y) := hv3 _
      _ = toVtx (ρ₁ y) := hv2 _
      _ = toVtx (ρ₀ y) := hv1 _
      _ = toVtx y := hv0
  have heDart_fst : ∀ x : X, (eDart x).fst = toVtx x.val := fun ⟨y, _⟩ ↦ by
    rcases y with d | d <;> rfl
  let rotH : Perm H.Dart := eDart.permCongr (ρ_new.subtypePerm hPρ)
  have hrotH_fst : ∀ d : H.Dart, (rotH d).fst = d.fst := fun d ↦ by
    change (eDart (ρ_new.subtypePerm hPρ (eDart.symm d))).fst = d.fst
    rw [heDart_fst,
      show (ρ_new.subtypePerm hPρ (eDart.symm d)).val = ρ_new (eDart.symm d).val from rfl,
      hρ_vtx, ← heDart_fst, eDart.apply_symm_apply]
  have hsameH : ∀ d₁ d₂ : H.Dart, d₁.fst = d₂.fst → rotH.SameCycle d₁ d₂ := by
    intro d₁ d₂ hfst
    let x₁ := eDart.symm d₁
    let x₂ := eDart.symm d₂
    have hv_eq : toVtx x₁.val = toVtx x₂.val := by
      rw [← heDart_fst x₁, ← heDart_fst x₂, eDart.apply_symm_apply, eDart.apply_symm_apply, hfst]
    have hsc_ρ_all : ∀ a b : Y, P a → P b → toVtx a = toVtx b → ρ_new.SameCycle a b := by
      have hsub₁ : ∀ {u v : Y}, ρ₀.SameCycle u v → u ≠ F → v ≠ F → ρ₁.SameCycle u v :=
        fun huv hu hv ↦ sameCycle_excise_pt ρ₀ huv hu hv hFB.symm
      have hsub₂ : ∀ {u v : Y}, ρ₁.SameCycle u v → u ≠ E → v ≠ E → ρ₂.SameCycle u v :=
        fun huv hu hv ↦ by
          rw [show ρ₂ = Equiv.swap E (ρ₁ E) * ρ₁ from by simp only [ρ₂, hρ₁E]]
          exact sameCycle_excise_pt ρ₁ huv hu hv (by rw [hρ₁E]; exact hED.symm)
      have hsub₃ : ∀ {u v : Y}, ρ₂.SameCycle u v → ρ₃.SameCycle u v := fun huv ↦
        Equiv.Perm.SameCycle.swap_mul_of_sameCycle
          (TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
            (ρ₂.injective.mem_periodicPts B) hnot_ρ₂) huv
      have hsub₄ : ∀ {u v : Y}, ρ₃.SameCycle u v → ρ_new.SameCycle u v := fun huv ↦
        Equiv.Perm.SameCycle.swap_mul_of_sameCycle
          (TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
            (ρ₃.injective.mem_periodicPts D) hnot_ρ₃) huv
      have hAB_new : ρ_new.SameCycle A B := hsub₄
        (TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
          (ρ₂.injective.mem_periodicPts B) hnot_ρ₂)
      have hCD_new : ρ_new.SameCycle C D :=
        TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
          (ρ₃.injective.mem_periodicPts D) hnot_ρ₃
      have h_same : ∀ u v : Y, P u → P v →
          ((∃ d₁ d₂, u = Sum.inl d₁ ∧ v = Sum.inl d₂ ∧ d₁.fst = d₂.fst) ∨
           (∃ d₁ d₂, u = Sum.inr d₁ ∧ v = Sum.inr d₂ ∧ d₁.fst = d₂.fst)) →
          ρ_new.SameCycle u v := by
        intro u v hu hv hpair
        rcases hpair with ⟨d₁', d₂', rfl, rfl, h12⟩ | ⟨d₁', d₂', rfl, rfl, h12⟩
        · exact hsub₄ (hsub₃ (hsub₂ (hsub₁ ((sameCycle_sumCongr_inl).mpr
            (M₁.sameCycle_of_fst_eq d₁' d₂' h12)) hu.1 hv.1) hu.2 hv.2))
        · exact hsub₄ (hsub₃ (hsub₂ (hsub₁ ((sameCycle_sumCongr_inr).mpr
            (M₂.sameCycle_of_fst_eq d₁' d₂' h12)) hu.1 hv.1) hu.2 hv.2))
      intro a b ha hb hab
      rcases a with da | da <;> rcases b with db | db
      · exact h_same _ _ ha hb (Or.inl ⟨da, db, rfl, rfl, Subtype.ext hab⟩)
      · dsimp only [toVtx] at hab
        have hinter_ab : da.fst.val ∈ V₁ ∩ V₂ := ⟨da.fst.property, hab ▸ db.fst.property⟩
        rw [hinter, Set.mem_insert_iff, Set.mem_singleton_iff] at hinter_ab
        rcases hinter_ab with hp | hq
        · have h1 : ρ_new.SameCycle (Sum.inl da) A :=
            h_same _ A ha ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
              (Or.inl ⟨da, αn, rfl, rfl, Subtype.ext (hp.trans (congrArg Subtype.val
                (M₁.rot_fst e₁p)).symm)⟩)
          have h2 : ρ_new.SameCycle B (Sum.inr db) :=
            h_same B _ ⟨hFB.symm, hBE⟩ hb
              (Or.inr ⟨βn, db, rfl, rfl, Subtype.ext ((congrArg Subtype.val
                (M₂.rot_fst e₂p)).trans (hab.symm.trans hp).symm)⟩)
          exact h1.trans (hAB_new.trans h2)
        · have h1 : ρ_new.SameCycle (Sum.inl da) C :=
            h_same _ C ha ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
              (Or.inl ⟨da, e₁m, rfl, rfl, Subtype.ext hq⟩)
          have h2 : ρ_new.SameCycle D (Sum.inr db) :=
            h_same D _ ⟨hFD.symm, hED.symm⟩ hb
              (Or.inr ⟨δv, db, rfl, rfl, Subtype.ext ((congrArg Subtype.val
                (M₂.rot_fst e₂m)).trans (hab.symm.trans hq).symm)⟩)
          exact h1.trans (hCD_new.trans h2)
      · dsimp only [toVtx] at hab
        have hinter_ab : db.fst.val ∈ V₁ ∩ V₂ := ⟨db.fst.property, hab.symm ▸ da.fst.property⟩
        rw [hinter, Set.mem_insert_iff, Set.mem_singleton_iff] at hinter_ab
        rcases hinter_ab with hp | hq
        · have h1 : ρ_new.SameCycle (Sum.inr da) B :=
            h_same _ B ha ⟨hFB.symm, hBE⟩
              (Or.inr ⟨da, βn, rfl, rfl, Subtype.ext ((hab.trans hp).trans (congrArg Subtype.val
                (M₂.rot_fst e₂p)).symm)⟩)
          have h2 : ρ_new.SameCycle A (Sum.inl db) :=
            h_same A _ ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩ hb
              (Or.inl ⟨αn, db, rfl, rfl, Subtype.ext ((congrArg Subtype.val
                (M₁.rot_fst e₁p)).trans hp.symm)⟩)
          exact h1.trans (hAB_new.symm.trans h2)
        · have h1 : ρ_new.SameCycle (Sum.inr da) D :=
            h_same _ D ha ⟨hFD.symm, hED.symm⟩
              (Or.inr ⟨da, δv, rfl, rfl, Subtype.ext ((hab.trans hq).trans (congrArg Subtype.val
                (M₂.rot_fst e₂m)).symm)⟩)
          have h2 : ρ_new.SameCycle C (Sum.inl db) :=
            h_same C _ ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩ hb
              (Or.inl ⟨e₁m, db, rfl, rfl, Subtype.ext hq.symm⟩)
          exact h1.trans (hCD_new.symm.trans h2)
      · exact h_same _ _ ha hb (Or.inr ⟨da, db, rfl, rfl, Subtype.ext hab⟩)
    obtain ⟨k, hk⟩ := hsc_ρ_all x₁.val x₂.val x₁.property x₂.property hv_eq
    refine ⟨k, ?_⟩
    have hsub_pow : ∀ m : ℤ, ((ρ_new.subtypePerm hPρ ^ m) x₁).val = (ρ_new ^ m) x₁.val :=
      fun m ↦ by
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [show (m : ℤ) + 1 = 1 + (m : ℤ) from add_comm _ _]
        simp only [zpow_add, zpow_one, Perm.mul_apply]
        exact congrArg ρ_new ih
      | pred m ih =>
        rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) from by omega]
        simp only [zpow_add, zpow_neg_one, Perm.mul_apply]
        exact congrArg (fun z : Y ↦ ρ_new⁻¹ z) ih
    have hx_eq : (ρ_new.subtypePerm hPρ ^ k) x₁ = x₂ := Subtype.ext ((hsub_pow k).trans hk)
    have hperm_pow : (eDart.permCongr (ρ_new.subtypePerm hPρ)) ^ k =
        eDart.permCongr (ρ_new.subtypePerm hPρ ^ k) :=
      (map_zpow eDart.permCongrHom (ρ_new.subtypePerm hPρ) k).symm
    rw [show rotH = eDart.permCongr (ρ_new.subtypePerm hPρ) from rfl, hperm_pow,
      Equiv.permCongr_apply, hx_eq, show x₂ = eDart.symm d₂ from rfl, eDart.apply_symm_apply]
  have heulH : TauCeti.dartEulerChar rotH H.dartSymmPerm = 2 := by
    rw [← hα_conj, dartEulerChar_eq_sum_sub_card_mul_right,
      show rotH = eDart.permCongr (ρ_new.subtypePerm hPρ) from rfl,
      ← Equiv.permCongr_mul, Equiv.orbitCount_permCongr, Equiv.orbitCount_permCongr,
      Equiv.orbitCount_permCongr, Fintype.card_congr eDart.symm,
      ← dartEulerChar_eq_sum_sub_card_mul_right]
    exact heul_X
  exact ⟨PlanarMap.ofDartEulerChar rotH hrotH_fst hsameH heulH⟩

end PlanarMapTwoSumGluing

/-! ### 2. Planar Map Supergraphs and Explicit Fin 4 Witness -/

section PlanarSupergraph

private lemma exists_planarMap_top_of_card_three {V : Type*} [Finite V]
    (hcard : Nat.card V = 3) : Nonempty (PlanarMap (⊤ : SimpleGraph V)) := by
  let _ := Fintype.ofFinite V
  have hfc : Fintype.card V = 3 := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨M4⟩ := exists_planarMap_completeGraph_fin4
  have h2_4 : (completeGraph (Fin 4)).IsVertexConnected 2 := by
    rw [isVertexConnected_two_iff_card]
    refine ⟨by simp, fun v ↦ ?_⟩
    have hv_ne : Nonempty ({v}ᶜ : Set (Fin 4)) :=
      ⟨⟨v + 1, by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; fin_cases v <;> decide⟩⟩
    exact @SimpleGraph.Connected.mk _ _ (fun a b ↦ by
      by_cases hab : a = b
      · subst hab; rfl
      · exact SimpleGraph.Adj.reachable (fun h ↦ hab (Subtype.ext h))) hv_ne
  let e₃ : ((completeGraph (Fin 4)).induce ({(3 : Fin 4)}ᶜ : Set (Fin 4))) ≃g
      completeGraph (Fin 3) :=
    { toFun := fun x ↦ ⟨x.val.val, by
        have hlt := x.val.isLt
        have hne : x.val.val ≠ 3 := fun h ↦ x.property (Fin.ext h)
        omega⟩
      invFun := fun i ↦ ⟨i.castSucc, fun h ↦ by
        have hval := congrArg Fin.val h
        have hlt := i.isLt
        dsimp at hval; omega⟩
      left_inv := fun x ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun i ↦ Fin.ext rfl
      map_rel_iff' := fun {a b} ↦
        ⟨fun h hab ↦ h (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) hab)),
         fun h hab ↦ h (Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) hab))⟩ }
  let M3 : PlanarMap (completeGraph (Fin 3)) := (M4.deleteVertex h2_4 (3 : Fin 4)).ofIso e₃
  let eV : completeGraph (Fin 3) ≃g (⊤ : SimpleGraph V) :=
    { toEquiv := (Fintype.equivFinOfCardEq hfc).symm
      map_rel_iff' := fun {a b} ↦ by
        change (Fintype.equivFinOfCardEq hfc).symm a ≠ (Fintype.equivFinOfCardEq hfc).symm b ↔
          a ≠ b
        exact (Fintype.equivFinOfCardEq hfc).symm.injective.ne_iff }
  exact ⟨M3.ofIso eV⟩

/-- **Planar Map Supergraph Theorem**: every finite `2`-vertex-connected Wagner-planar graph
embeds as a spanning subgraph of a `2`-connected graph admitting a combinatorial `PlanarMap`. -/
theorem exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected {V : Type*} [Finite V]
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) (hW : G.IsWagnerPlanar) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.IsWagnerPlanar ∧ H.IsVertexConnected 2 ∧
      Nonempty (PlanarMap H) := by
  suffices hmain : ∀ (n : ℕ) (W : Type _) [Finite W] (G : SimpleGraph W),
      Nat.card W = n → G.IsVertexConnected 2 → G.IsWagnerPlanar →
      ∃ H : SimpleGraph W, G ≤ H ∧ H.IsVertexConnected 2 ∧ Nonempty (PlanarMap H) by
    obtain ⟨H, hGH, h2H, ⟨MH⟩⟩ := hmain (Nat.card V) V G rfl h2 hW
    classical
    let _ := Fintype.ofFinite V
    have hne : Nonempty H.Dart := by
      have h2_conn := h2H.connected (by decide)
      obtain ⟨v⟩ := h2_conn.nonempty
      have hdeg := h2H.two_le_degree_of_two v
      obtain ⟨w, hw⟩ := (H.degree_pos_iff_exists_adj v).mp (by omega)
      exact ⟨⟨(v, w), hw⟩⟩
    let rotP : PlanarRotation H :=
      { rot := MH.rot
        fst_rot := MH.rot_fst
        sameCycle_of_fst_eq := MH.sameCycle_of_fst_eq
        euler_eq_two := by
          change (TauCeti.orbitCount MH.rot : ℤ) + TauCeti.orbitCount H.dartSymmPerm +
            TauCeti.orbitCount (H.dartSymmPerm * MH.rot) = (Nat.card H.Dart : ℤ) + 2
          exact MH.euler_eq_two }
    exact ⟨H, hGH, rotP.isWagnerPlanar (h2H.connected (by decide)) hne, h2H, ⟨MH⟩⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ G hcard h2 hW
    have hge3 : 3 ≤ Nat.card W := by have := h2.add_one_le_natCard; omega
    by_cases hcard3 : Nat.card W = 3
    · obtain ⟨M⟩ := exists_planarMap_top_of_card_three (V := W) hcard3
      refine ⟨⊤, le_top, ?_, ⟨M⟩⟩
      exact isVertexConnected_two_of_le (le_top : G ≤ ⊤) h2
    · by_cases h3 : G.IsVertexConnected 3
      · exact ⟨G, le_rfl, h2, hW.exists_planarMap_of_isVertexConnected_three h3⟩
      · classical
        let _ := Fintype.ofFinite W
        have hfc : Fintype.card W = n := by rwa [← Nat.card_eq_fintype_card]
        have h4 : 4 ≤ Fintype.card W := by omega
        have hex_pair : ∃ p q : W, ¬ (G.induce ({p, q}ᶜ : Set W)).Connected := by
          by_contra hall
          push Not at hall
          exact h3 ((isVertexConnected_three_iff_pair G).mpr ⟨h4, hall⟩)
        obtain ⟨p, q, hnot_pq⟩ := hex_pair
        have hpq : p ≠ q := by
          rintro rfl
          have hconn_p := ((isVertexConnected_two_iff_card G).mp h2).2 p
          rw [Set.pair_eq_singleton] at hnot_pq
          exact hnot_pq hconn_p
        have hcompl_ne : ({p, q}ᶜ : Set W).Nonempty := by
          have hle2 : ({p, q} : Finset W).card ≤ 2 := Finset.card_le_two
          have hle_inter : ((Finset.univ : Finset W) ∩ {p, q}).card ≤ 2 :=
            (Finset.card_le_card Finset.inter_subset_right).trans hle2
          have hle_sdiff := Finset.card_sdiff_add_card_inter (Finset.univ : Finset W) {p, q}
          rw [Finset.card_univ] at hle_sdiff
          have hne_fs : (Finset.univ \ ({p, q} : Finset W)).Nonempty :=
            Finset.card_pos.mp (by omega)
          obtain ⟨a₀, ha₀⟩ := hne_fs
          exact ⟨a₀, by simpa using ha₀⟩
        obtain ⟨a₀, ha₀⟩ := hcompl_ne
        let A : Set W := {x : W | ∃ hx : x ∈ ({p, q}ᶜ : Set W),
          (G.induce ({p, q}ᶜ : Set W)).Reachable ⟨a₀, ha₀⟩ ⟨x, hx⟩}
        let K₂ : Set W := ({p, q}ᶜ : Set W) \ A
        have ha_ne : A.Nonempty := ⟨a₀, ha₀, .refl _⟩
        have hk_ne : K₂.Nonempty := by
          by_contra hK_empty
          rw [Set.not_nonempty_iff_eq_empty] at hK_empty
          apply hnot_pq
          refine @SimpleGraph.Connected.mk _ _ (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_) ⟨⟨a₀, ha₀⟩⟩
          have hxA : x ∈ A := by
            by_contra hnx
            exact Set.eq_empty_iff_forall_notMem.mp hK_empty x ⟨hx, hnx⟩
          have hyA : y ∈ A := by
            by_contra hny
            exact Set.eq_empty_iff_forall_notMem.mp hK_empty y ⟨hy, hny⟩
          exact hxA.2.symm.trans hyA.2
        obtain ⟨b₀, hb₀⟩ := id hk_ne
        have hp_nA : p ∉ A := fun ⟨hp, _⟩ ↦ hp (Set.mem_insert _ _)
        have hq_nA : q ∉ A := fun ⟨hq, _⟩ ↦ hq (Set.mem_insert_of_mem _ rfl)
        have hp_nK₂ : p ∉ K₂ := fun ⟨hp, _⟩ ↦ hp (Set.mem_insert _ _)
        have hq_nK₂ : q ∉ K₂ := fun ⟨hq, _⟩ ↦ hq (Set.mem_insert_of_mem _ rfl)
        have hdisj : Disjoint A K₂ := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁
        have hcover : ∀ x : W, x = p ∨ x = q ∨ x ∈ A ∨ x ∈ K₂ := fun x ↦ by
          by_cases hxp : x = p
          · exact Or.inl hxp
          · by_cases hxq : x = q
            · exact Or.inr (Or.inl hxq)
            · by_cases hxA : x ∈ A
              · exact Or.inr (Or.inr (Or.inl hxA))
              · exact Or.inr (Or.inr (Or.inr
                  ⟨fun h ↦ by rcases h with rfl | rfl <;> contradiction, hxA⟩))
        have hno_edge : ∀ ⦃x y : W⦄, G.Adj x y → x ∈ A → y ∈ K₂ → False :=
          fun x y hxy ⟨_, hrx⟩ ⟨hyc, hyA⟩ ↦ hyA ⟨hyc, hrx.trans (SimpleGraph.Adj.reachable hxy)⟩
        let G' := addEdgeGraph G p q
        have hW' : G'.IsWagnerPlanar := isWagnerPlanar_addEdge_twoCut hW h2 hpq ha_ne hk_ne
          hp_nA hq_nA hp_nK₂ hq_nK₂ hdisj hcover hno_edge
        have h2' : G'.IsVertexConnected 2 := isVertexConnected_two_of_le (le_addEdgeGraph G p q) h2
        let V₁ : Set W := A ∪ {p, q}
        let V₂ : Set W := K₂ ∪ {p, q}
        have hinter : V₁ ∩ V₂ = {p, q} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, V₁, V₂]
          constructor
          · rintro ⟨hA | h1, hK | h2⟩
            · exact (hdisj.notMem_of_mem_left hA hK).elim
            · exact h2
            · exact h1
            · exact h1
          · intro h; exact ⟨Or.inr h, Or.inr h⟩
        have hadj_sub : ∀ ⦃x y : W⦄, G'.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂) := by
          intro x y hxy
          rw [addEdgeGraph_adj] at hxy
          rcases hxy with hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · rcases hcover x with rfl | rfl | hxA | hxK <;>
              rcases hcover y with rfl | rfl | hyA | hyK
            · exact Or.inl ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
            · exact Or.inl ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
            · exact Or.inl ⟨Or.inr (Or.inl rfl), Or.inl hyA⟩
            · exact Or.inr ⟨Or.inr (Or.inl rfl), Or.inl hyK⟩
            · exact Or.inl ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
            · exact Or.inl ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
            · exact Or.inl ⟨Or.inr (Or.inr rfl), Or.inl hyA⟩
            · exact Or.inr ⟨Or.inr (Or.inr rfl), Or.inl hyK⟩
            · exact Or.inl ⟨Or.inl hxA, Or.inr (Or.inl rfl)⟩
            · exact Or.inl ⟨Or.inl hxA, Or.inr (Or.inr rfl)⟩
            · exact Or.inl ⟨Or.inl hxA, Or.inl hyA⟩
            · exact (hno_edge hG hxA hyK).elim
            · exact Or.inr ⟨Or.inl hxK, Or.inr (Or.inl rfl)⟩
            · exact Or.inr ⟨Or.inl hxK, Or.inr (Or.inr rfl)⟩
            · exact (hno_edge hG.symm hyA hxK).elim
            · exact Or.inr ⟨Or.inl hxK, Or.inl hyK⟩
          · exact Or.inl ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
          · exact Or.inl ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
        have hcard₁ : 3 ≤ Nat.card V₁ := by
          rw [Nat.card_eq_fintype_card]
          have hsub : ({a₀, p, q} : Finset W) ⊆ Finset.univ.filter (· ∈ V₁) := fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, V₁]
            rcases hz with rfl | rfl | rfl
            · exact Or.inl ⟨ha₀, .refl _⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          have ha_ne_p : a₀ ≠ p := fun h ↦ hp_nA (h ▸ ⟨ha₀, .refl _⟩)
          have ha_ne_q : a₀ ≠ q := fun h ↦ hq_nA (h ▸ ⟨ha₀, .refl _⟩)
          have hc3 : ({a₀, p, q} : Finset W).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hpq]
            simp [ha_ne_p, ha_ne_q]
          calc 3 = ({a₀, p, q} : Finset W).card := hc3.symm
            _ ≤ (Finset.univ.filter (· ∈ V₁)).card := Finset.card_le_card hsub
            _ = Fintype.card V₁ := (Fintype.card_subtype _).symm
        have hcard₂ : 3 ≤ Nat.card V₂ := by
          rw [Nat.card_eq_fintype_card]
          have hsub : ({b₀, p, q} : Finset W) ⊆ Finset.univ.filter (· ∈ V₂) := fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, V₂]
            rcases hz with rfl | rfl | rfl
            · exact Or.inl hb₀
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          have hb_ne_p : b₀ ≠ p := fun h ↦ hp_nK₂ (h ▸ hb₀)
          have hb_ne_q : b₀ ≠ q := fun h ↦ hq_nK₂ (h ▸ hb₀)
          have hc3 : ({b₀, p, q} : Finset W).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hpq]
            simp [hb_ne_p, hb_ne_q]
          calc 3 = ({b₀, p, q} : Finset W).card := hc3.symm
            _ ≤ (Finset.univ.filter (· ∈ V₂)).card := Finset.card_le_card hsub
            _ = Fintype.card V₂ := (Fintype.card_subtype _).symm
        have hlt₁ : Nat.card V₁ < n := by
          rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : V₁ → W) Subtype.val_injective
            (by rintro ⟨⟨x, hx⟩, hEq⟩
                have hxb : x = b₀ := hEq
                subst hxb
                rcases hx with hA | hp | hq
                · exact hdisj.notMem_of_mem_left hA hb₀
                · exact hp_nK₂ (hp ▸ hb₀)
                · exact hq_nK₂ (hq ▸ hb₀))
        have hlt₂ : Nat.card V₂ < n := by
          rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : V₂ → W) Subtype.val_injective
            (by rintro ⟨⟨x, hx⟩, hEq⟩
                have hxa : x = a₀ := hEq
                subst hxa
                rcases hx with hK | hp | hq
                · exact hdisj.notMem_of_mem_left ⟨ha₀, .refl _⟩ hK
                · exact hp_nA (hp ▸ ⟨ha₀, .refl _⟩)
                · exact hq_nA (hq ▸ ⟨ha₀, .refl _⟩))
        have hadj_pq' : G'.Adj p q := addEdgeGraph_adj_of_ne G hpq
        have h2₁ := isVertexConnected_two_of_two_cut h2' hinter hadj_pq' hadj_sub hcard₁
        have h2₂ := isVertexConnected_two_of_two_cut h2' (Set.inter_comm V₁ V₂ ▸ hinter) hadj_pq'
          (fun _ _ h ↦ (hadj_sub h).symm) hcard₂
        have hW₁ : (G'.induce V₁).IsWagnerPlanar := hW'.of_isMinor (isMinor_induce G' V₁)
        have hW₂ : (G'.induce V₂).IsWagnerPlanar := hW'.of_isMinor (isMinor_induce G' V₂)
        obtain ⟨H₁, hGH₁, _, ⟨M₁⟩⟩ := ih _ hlt₁ V₁ (G'.induce V₁) rfl h2₁ hW₁
        obtain ⟨H₂, hGH₂, h2H₂, ⟨M₂⟩⟩ := ih _ hlt₂ V₂ (G'.induce V₂) rfl h2₂ hW₂
        let H_sum : SimpleGraph W :=
          { Adj := fun x y ↦ (∃ hx hy, H₁.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
              (∃ hx hy, H₂.Adj ⟨x, hx⟩ ⟨y, hy⟩)
            symm := ⟨by
              rintro x y (⟨hx, hy, hadj⟩ | ⟨hx, hy, hadj⟩)
              · exact Or.inl ⟨hy, hx, hadj.symm⟩
              · exact Or.inr ⟨hy, hx, hadj.symm⟩⟩
            loopless := ⟨by
              rintro x (⟨hx, _, hadj⟩ | ⟨hx, _, hadj⟩)
              · exact H₁.loopless.irrefl ⟨x, hx⟩ hadj
              · exact H₂.loopless.irrefl ⟨x, hx⟩ hadj⟩ }
        have hG'_le : G' ≤ H_sum := fun x y hxy ↦ by
          rcases hadj_sub hxy with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
          · exact Or.inl ⟨hx1, hy1, hGH₁ (show (G'.induce V₁).Adj ⟨x, hx1⟩ ⟨y, hy1⟩ from hxy)⟩
          · exact Or.inr ⟨hx2, hy2, hGH₂ (show (G'.induce V₂).Adj ⟨x, hx2⟩ ⟨y, hy2⟩ from hxy)⟩
        have hadj_pq_sum : H_sum.Adj p q := hG'_le hadj_pq'
        have hadj_sub_sum : ∀ ⦃x y : W⦄, H_sum.Adj x y →
            (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂) := fun x y hxy ↦ by
          rcases hxy with ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩
          · exact Or.inl ⟨hx, hy⟩
          · exact Or.inr ⟨hx, hy⟩
        have hH1_iso : H₁ ≃g H_sum.induce V₁ :=
          { toEquiv := Equiv.refl V₁
            map_rel_iff' := fun {a b} ↦ by
              change H_sum.Adj a.val b.val ↔ H₁.Adj a b
              constructor
              · rintro (⟨ha, hb, hadj⟩ | ⟨ha, hb, hadj⟩)
                · exact hadj
                · have ha_pq : a.val ∈ ({p, q} : Set W) := hinter ▸ ⟨a.property, ha⟩
                  have hb_pq : b.val ∈ ({p, q} : Set W) := hinter ▸ ⟨b.property, hb⟩
                  rcases ha_pq with hap | haq <;> rcases hb_pq with hbp | hbq
                  · exact (hadj.ne (Subtype.ext (hap.trans hbp.symm))).elim
                  · exact hGH₁ (show G'.Adj a.val b.val from hap ▸ hbq ▸ hadj_pq')
                  · exact hGH₁ (show G'.Adj a.val b.val from haq ▸ hbp ▸ hadj_pq'.symm)
                  · exact (hadj.ne (Subtype.ext (haq.trans hbq.symm))).elim
              · exact fun h ↦ Or.inl ⟨a.property, b.property, h⟩ }
        have hH2_iso : H₂ ≃g H_sum.induce V₂ :=
          { toEquiv := Equiv.refl V₂
            map_rel_iff' := fun {a b} ↦ by
              change H_sum.Adj a.val b.val ↔ H₂.Adj a b
              constructor
              · rintro (⟨ha, hb, hadj⟩ | ⟨ha, hb, hadj⟩)
                · have ha_pq : a.val ∈ ({p, q} : Set W) := hinter ▸ ⟨ha, a.property⟩
                  have hb_pq : b.val ∈ ({p, q} : Set W) := hinter ▸ ⟨hb, b.property⟩
                  rcases ha_pq with hap | haq <;> rcases hb_pq with hbp | hbq
                  · exact (hadj.ne (Subtype.ext (hap.trans hbp.symm))).elim
                  · exact hGH₂ (show G'.Adj a.val b.val from hap ▸ hbq ▸ hadj_pq')
                  · exact hGH₂ (show G'.Adj a.val b.val from haq ▸ hbp ▸ hadj_pq'.symm)
                  · exact (hadj.ne (Subtype.ext (haq.trans hbq.symm))).elim
                · exact hadj
              · exact fun h ↦ Or.inr ⟨a.property, b.property, h⟩ }
        have hM_sum := planarMap_twoSum hpq hadj_pq_sum hinter hadj_sub_sum
          ((Iso.isVertexConnected_iff hH2_iso).mpr h2H₂) (M₁.ofIso hH1_iso) (M₂.ofIso hH2_iso)
        exact ⟨H_sum, (le_addEdgeGraph G p q).trans hG'_le,
          isVertexConnected_two_of_le hG'_le h2', hM_sum⟩

/-- Explicit non-degenerate `2`-sum witness: constructs a combinatorial planar map on the
diamond graph (`Fin 4` missing edge `{2, 3}`) directly by `planarMap_twoSum` gluing two `K_3`
planar maps along edge `{0, 1}`. -/
theorem exists_planarMap_twoSum_fin4 :
    let H : SimpleGraph (Fin 4) :=
      { Adj := fun a b ↦ a ≠ b ∧ s(a, b) ≠ s((2 : Fin 4), (3 : Fin 4))
        symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, fun heq ↦ h2 (Sym2.eq_swap.trans heq)⟩⟩
        loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1 rfl⟩ }
    Nonempty (PlanarMap H) := by
  intro H
  let V₁ : Set (Fin 4) := {0, 1, 2}
  let V₂ : Set (Fin 4) := {0, 1, 3}
  have hinter : V₁ ∩ V₂ = {0, 1} := by
    ext x; fin_cases x <;> simp [V₁, V₂]
  have hadj_sub : ∀ ⦃x y : Fin 4⦄, H.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂) := by
    intro x y ⟨hne, h23⟩
    fin_cases x <;> fin_cases y <;> simp_all [V₁, V₂]
  have h2_iso : ∀ (S : Set (Fin 4)) (v0 v1 v2 : Fin 4), S = {v0, v1, v2} →
      v0 ≠ v1 → v0 ≠ v2 → v1 ≠ v2 →
      s(v0, v1) ≠ s(2, 3) → s(v0, v2) ≠ s(2, 3) → s(v1, v2) ≠ s(2, 3) →
      (H.induce S).IsVertexConnected 2 ∧ Nonempty (PlanarMap (H.induce S)) := by
    intro S v0 v1 v2 hS h01 h02 h12 e01 e02 e12
    have hcard : Nat.card S = 3 := by
      let f : Fin 3 → S
        | 0 => ⟨v0, hS ▸ Set.mem_insert _ _⟩
        | 1 => ⟨v1, hS ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
        | 2 => ⟨v2, hS ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)⟩
      have hinj : Function.Injective f := fun i j hij ↦ by
        have hv : (f i).val = (f j).val := congrArg Subtype.val hij
        fin_cases i <;> fin_cases j
        exacts [rfl, absurd hv h01, absurd hv h02, absurd hv.symm h01, rfl, absurd hv h12,
          absurd hv.symm h02, absurd hv.symm h12, rfl]
      have hsurj : Function.Surjective f := by
        rintro ⟨x, hx⟩
        rw [hS] at hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      simpa using Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm
    have htop : H.induce S = ⊤ := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      change (a ≠ b ∧ s(a, b) ≠ s(2, 3)) ↔ (⟨a, ha⟩ : S) ≠ ⟨b, hb⟩
      constructor
      · intro h heq; exact h.1 (congrArg Subtype.val heq)
      · intro hne
        have hab : a ≠ b := fun h ↦ hne (Subtype.ext h)
        refine ⟨hab, fun heq ↦ ?_⟩
        rw [hS] at ha hb
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact hab rfl
        · exact e01 heq
        · exact e02 heq
        · exact e01 (Sym2.eq_swap.trans heq)
        · exact hab rfl
        · exact e12 heq
        · exact e02 (Sym2.eq_swap.trans heq)
        · exact e12 (Sym2.eq_swap.trans heq)
        · exact hab rfl
    rw [htop]
    have h2top : (⊤ : SimpleGraph S).IsVertexConnected 2 := by
      rw [isVertexConnected_top_iff, ENat.card_eq_coe_natCard, hcard]; norm_num
    exact ⟨h2top, exists_planarMap_top_of_card_three hcard⟩
  obtain ⟨_, ⟨M₁⟩⟩ := h2_iso V₁ 0 1 2 rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨h2₂, ⟨M₂⟩⟩ := h2_iso V₂ 0 1 3 rfl (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact planarMap_twoSum (p := 0) (q := 1) (by decide) ⟨by decide, by decide⟩ hinter
    hadj_sub h2₂ M₁ M₂

end PlanarSupergraph

end SimpleGraph
