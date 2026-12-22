/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessMap

/-!
# Dual Cycle Separation, Peripheral Cycles, and Whitney Uniqueness

This module proves $\mathbb{F}_2$ Dual Cycle Separation for finite connected spherical rotation
maps, Tutte's peripheral cycle characterization of facial cycles in 3-connected spherical maps,
and Whitney's Uniqueness Theorem (`RotationMap.IsSpherical.eq_or_eq_reverse_of_threeConnected`).
-/

@[expose] public section

namespace SimpleGraph

open Equiv Equiv.Perm TauCeti

universe u

section DualCycleSeparation

variable {V : Type u}

/-- The $\mathbb{F}_2$ vertex-edge boundary operator `∂ : (G.edgeSet → ZMod 2) → (V → ZMod 2)`. -/
def vertexBoundaryMap (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    (G.edgeSet → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun c v := ∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then c e else 0
  map_add' c₁ c₂ := by
    ext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp
  map_smul' r c := by
    ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp

/-- The vertex boundary of a walk's $\mathbb{F}_2$ edge parity is the sum of its endpoint
indicators. -/
lemma vertexBoundaryMap_walkEdgeParity_apply {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {a b : V} (p : G.Walk a b) (v : V) :
    vertexBoundaryMap G (fun e ↦ walkEdgeParity p e.val) v =
      (if v = a then (1 : ZMod 2) else 0) + (if v = b then 1 else 0) := by
  induction p with
  | nil =>
    simp only [vertexBoundaryMap, LinearMap.coe_mk, AddHom.coe_mk, walkEdgeParity_nil,
      ite_self, Finset.sum_const_zero]
    split_ifs <;> decide
  | @cons a x b hadj q ih =>
    have hstep : (fun e : G.edgeSet ↦ walkEdgeParity (Walk.cons hadj q) e.val) =
        (fun e : G.edgeSet ↦ (if e.val = s(a, x) then (1 : ZMod 2) else 0)) +
          (fun e : G.edgeSet ↦ walkEdgeParity q e.val) := by
      ext ⟨e, he⟩
      simp only [Pi.add_apply, walkEdgeParity_cons]
      by_cases h : e = s(a, x) <;> simp [h]
    rw [hstep, map_add, Pi.add_apply, ih]
    have hsingle : vertexBoundaryMap G (fun e : G.edgeSet ↦ if e.val = s(a, x) then 1 else 0) v =
        (if v = a then (1 : ZMod 2) else 0) + (if v = x then 1 else 0) := by
      simp only [vertexBoundaryMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single ⟨s(a, x), hadj⟩]
      · simp only [↓reduceIte, Sym2.mem_iff]
        have hne : a ≠ x := hadj.ne
        by_cases hva : v = a
        · subst hva; simp [hne]
        · by_cases hvx : v = x
          · subst hvx; simp [hne.symm]
          · simp [hva, hvx]
      · intro e _ hne
        have : e.val ≠ s(a, x) := fun h ↦ hne (Subtype.ext h)
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsingle]
    by_cases hvx : v = x
    · subst hvx
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      simp only [↓reduceIte]
      calc ((if v = a then (1 : ZMod 2) else 0) + 1) + (1 + if v = b then 1 else 0)
          = (if v = a then (1 : ZMod 2) else 0) + ((1 + 1) + if v = b then 1 else 0) := by ring
        _ = (if v = a then (1 : ZMod 2) else 0) + (if v = b then 1 else 0) := by rw [h2, zero_add]
    · simp [hvx]

/-- Every closed walk's $\mathbb{F}_2$ edge-parity vector lies in `ker (vertexBoundaryMap G)`. -/
lemma vertexBoundaryMap_walkEdgeParity {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {u : V} (w : G.Walk u u) :
    vertexBoundaryMap G (fun e ↦ walkEdgeParity w e.val) = 0 := by
  ext v
  rw [vertexBoundaryMap_walkEdgeParity_apply w v]
  simp only [Pi.zero_apply]
  split_ifs <;> decide

/-- For a finite connected graph `G`, `finrank (ZMod 2) (ker ∂) = |E| - |V| + 1`. -/
lemma finrank_ker_vertexBoundaryMap {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected) :
    Module.finrank (ZMod 2) (LinearMap.ker (vertexBoundaryMap G)) + Fintype.card V =
      Fintype.card G.edgeSet + 1 := by
  let sumMap : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun f ↦ ∑ v : V, f v
      map_add' := fun f g ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by simp [Finset.mul_sum] }
  have hrange : LinearMap.range (vertexBoundaryMap G) = LinearMap.ker sumMap := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      simp only [sumMap, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [vertexBoundaryMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with | _ a b =>
      have hne : a ≠ b := he.ne
      calc ∑ v : V, (if v ∈ s(a, b) then c ⟨s(a, b), he⟩ else 0)
          = ∑ v ∈ ({a, b} : Finset V), c ⟨s(a, b), he⟩ := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext v; simp [Sym2.mem_iff]
        _ = c ⟨s(a, b), he⟩ + c ⟨s(a, b), he⟩ := Finset.sum_pair hne
        _ = 0 := by
          have : (2 : ZMod 2) = 0 := by decide
          calc c ⟨s(a, b), he⟩ + c ⟨s(a, b), he⟩ = (2 : ZMod 2) * c ⟨s(a, b), he⟩ := by ring
            _ = 0 := by rw [this, zero_mul]
    · intro f hf
      rw [LinearMap.mem_ker] at hf
      have hsum : ∑ v : V, f v = 0 := hf
      obtain ⟨v₀⟩ := hconn.nonempty
      have hpair : ∀ v : V, (fun x : V ↦ (if x = v then (1 : ZMod 2) else 0) +
          (if x = v₀ then 1 else 0)) ∈ LinearMap.range (vertexBoundaryMap G) := by
        intro v
        obtain ⟨p⟩ := hconn v v₀
        exact ⟨fun e ↦ walkEdgeParity p e.val,
          funext fun x ↦ vertexBoundaryMap_walkEdgeParity_apply p x⟩
      have hf_eq : f = ∑ v : V, f v • (fun x : V ↦ (if x = v then (1 : ZMod 2) else 0) +
          (if x = v₀ then 1 else 0)) := by
        ext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_ite, mul_one,
          mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        by_cases hx : x = v₀
        · subst hx; simp [hsum]
        · simp [hx]
      rw [hf_eq]
      exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (hpair v)
  have hsum_surj : LinearMap.range sumMap = ⊤ := by
    rw [eq_top_iff]
    intro r _
    obtain ⟨v₀⟩ := hconn.nonempty
    refine ⟨fun v ↦ if v = v₀ then r else 0, ?_⟩
    simp [sumMap]
  have hrk1 := LinearMap.finrank_range_add_finrank_ker (vertexBoundaryMap G)
  have hrk2 := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [hrange] at hrk1
  rw [hsum_surj, finrank_top] at hrk2
  simp only [Module.finrank_pi, Module.finrank_self] at hrk1 hrk2
  omega

namespace RotationMap

/-- The $\mathbb{F}_2$ facial boundary operator `β : (M.Face → ZMod 2) → (G.edgeSet → ZMod 2)`,
sending `U` to `e = s(u, v) ↦ U(faceOf(u, v)) + U(faceOf(v, u))`. -/
noncomputable def faceBoundaryMap {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : RotationMap G) :
    (M.Face → ZMod 2) →ₗ[ZMod 2] (G.edgeSet → ZMod 2) where
  toFun U e :=
    Sym2.lift ⟨fun u v ↦
      if h : G.Adj u v then U (M.faceOf ⟨(u, v), h⟩) + U (M.faceOf ⟨(v, u), h.symm⟩) else 0,
      fun u v ↦ by
        by_cases h : G.Adj u v
        · simp only [h, h.symm, ↓reduceDIte, add_comm]
        · have h' : ¬ G.Adj v u := fun h' ↦ h h'.symm
          simp only [h, h', ↓reduceDIte]⟩ e.val
  map_add' U₁ U₂ := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    change G.Adj u v at he
    simp only [Pi.add_apply, Sym2.lift_mk, he, ↓reduceDIte]
    ring
  map_smul' r U := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    change G.Adj u v at he
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Sym2.lift_mk, he, ↓reduceDIte]
    ring

@[simp]
lemma faceBoundaryMap_apply_dart {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : RotationMap G) (U : M.Face → ZMod 2) (d : G.Dart) :
    M.faceBoundaryMap U ⟨d.edge, d.edge_mem⟩ = U (M.faceOf d) + U (M.faceOf d.symm) := by
  cases d with
  | mk p hp =>
    rcases p with ⟨u, v⟩
    simp [faceBoundaryMap, hp]

/-- Every facial boundary lies in the $\mathbb{F}_2$ cycle space: `∂ ∘ β = 0`. -/
lemma vertexBoundaryMap_faceBoundaryMap {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (M : RotationMap G) (U : M.Face → ZMod 2) :
    vertexBoundaryMap G (M.faceBoundaryMap U) = 0 := by
  ext v
  simp only [vertexBoundaryMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  -- Rewrite sum over edges containing v as sum over neighbors w of v
  let φ : G.neighborSet v → G.edgeSet := fun w ↦ ⟨s(v, w.val), w.property⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
    have hEq : s(v, w₁) = s(v, w₂) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, rfl⟩ | ⟨_, h2⟩
    · rfl
    · exact (hw₁.ne h2.symm).elim
  have hsum_eq : ∑ e : G.edgeSet, (if v ∈ (e : Sym2 V) then M.faceBoundaryMap U e else 0) =
      ∑ w : G.neighborSet v, M.faceBoundaryMap U (φ w) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun w ↦ φ w) (fun w _ ↦ ?_) (fun _ _ _ _ h ↦ hφ_inj h)
      (fun e he ↦ ?_) (fun _ _ ↦ rfl)
    · simp [φ]
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases e with ⟨e, hE⟩
      induction e using Sym2.ind with | _ a b =>
      simp only [Sym2.mem_iff] at he
      rcases he with rfl | rfl
      · exact ⟨⟨b, hE⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨a, hE.symm⟩, Finset.mem_univ _, Subtype.ext Sym2.eq_swap⟩
  rw [hsum_eq]
  -- Split into outgoing darts (fst = v) and incoming darts (snd = v), then reindex via facePerm!
  have hsplit : ∑ w : G.neighborSet v, M.faceBoundaryMap U (φ w) =
      (∑ d : {d : G.Dart // d.fst = v}, U (M.faceOf d.val)) +
        (∑ d : {d : G.Dart // d.snd = v}, U (M.faceOf d.val)) := by
    have h1 : ∀ w : G.neighborSet v,
        M.faceBoundaryMap U (φ w) =
          U (M.faceOf ⟨(v, w.val), w.property⟩) + U (M.faceOf ⟨(w.val, v), w.property.symm⟩) :=
              fun w ↦
      M.faceBoundaryMap_apply_dart U ⟨(v, w.val), w.property⟩
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_nbij (fun w ↦ ⟨⟨(v, w.val), w.property⟩, rfl⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a b _ _ h ↦ Subtype.ext (congrArg (fun x : {d : G.Dart // d.fst = v} ↦ x.val.snd) h))
        (fun ⟨d, hd⟩ _ ↦ ⟨⟨d.snd, hd ▸ d.adj⟩, Finset.mem_univ _,
          Subtype.ext (by ext <;> simp [hd])⟩)
        (fun _ _ ↦ rfl)
    · refine Finset.sum_nbij (fun w ↦ ⟨⟨(w.val, v), w.property.symm⟩, rfl⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a b _ _ h ↦ Subtype.ext (congrArg (fun x : {d : G.Dart // d.snd = v} ↦ x.val.fst) h))
        (fun ⟨d, hd⟩ _ ↦ ⟨⟨d.fst, (hd ▸ d.adj).symm⟩, Finset.mem_univ _,
          Subtype.ext (by ext <;> simp [hd])⟩)
        (fun _ _ ↦ rfl)
  rw [hsplit]
  have hbij : ∑ d : {d : G.Dart // d.snd = v}, U (M.faceOf d.val) =
      ∑ d : {d : G.Dart // d.fst = v}, U (M.faceOf d.val) := by
    refine Finset.sum_nbij
      (fun d : {d : G.Dart // d.snd =
          v} ↦ ⟨M.facePerm d.val, (M.fst_facePerm d.val).trans d.property⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a b _ _ h ↦ Subtype.ext (M.facePerm.injective (congrArg Subtype.val h)))
      (fun ⟨d, hd⟩ _ ↦ ⟨⟨M.facePerm⁻¹ d, ?_⟩, Finset.mem_univ _, Subtype.ext (by simp)⟩)
      (fun d _ ↦ by dsimp only; rw [M.faceOf_facePerm])
    have := M.fst_facePerm (M.facePerm⁻¹ d)
    simp at this
    exact this.symm.trans hd
  rw [hbij]
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc (∑ d : {d : G.Dart // d.fst = v}, U (M.faceOf d.val)) +
        (∑ d : {d : G.Dart // d.fst = v}, U (M.faceOf d.val))
      = (2 : ZMod 2) * ∑ d : {d : G.Dart // d.fst = v}, U (M.faceOf d.val) := by ring
    _ = 0 := by rw [h2, zero_mul]

/-- For a connected rotation map, `ker (faceBoundaryMap M)` consists precisely of constant
functions, and therefore has dimension `1`. -/
lemma ker_faceBoundaryMap_eq_span_const {G : SimpleGraph V}
    [DecidableRel G.Adj] (M : RotationMap G) (hconn : G.Connected) :
    LinearMap.ker M.faceBoundaryMap =
      Submodule.span (ZMod 2) {(fun _ : M.Face ↦ (1 : ZMod 2))} := by
  apply le_antisymm
  · intro U hU
    rw [LinearMap.mem_ker] at hU
    have hconst : ∀ d₁ d₂ : G.Dart, U (M.faceOf d₁) = U (M.faceOf d₂) := by
      intro d₁ d₂
      have horb := (M.mem_orbit_closure_iff_reachable (d₁ := d₁) (d₂ := d₂)).mpr
        (hconn d₁.fst d₂.fst)
      rw [M.closure_rot_symm_eq_closure_facePerm_symm] at horb
      obtain ⟨⟨g, hg⟩, rfl⟩ := horb
      have hinv : ∀ {k : Equiv.Perm G.Dart},
          k ∈ Subgroup.closure ({M.facePerm, paDartSymm G} : Set (Equiv.Perm G.Dart)) →
          ∀ d : G.Dart, U (M.faceOf (k d)) = U (M.faceOf d) := by
        intro k hk
        induction hk using Subgroup.closure_induction with
        | mem x hx =>
          intro d
          rcases hx with rfl | rfl
          · rw [M.faceOf_facePerm]
          · have h0 := congrFun hU ⟨d.edge, d.edge_mem⟩
            rw [M.faceBoundaryMap_apply_dart U d, Pi.zero_apply] at h0
            change U (M.faceOf d.symm) = U (M.faceOf d)
            have h2 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
            exact h2 _ _ h0
        | one => intro d; rfl
        | mul x y _ _ ihx ihy => intro d; exact (ihx (y d)).trans (ihy d)
        | inv x _ ihx =>
          intro d
          have h := ihx (x⁻¹ d)
          simp at h
          exact h.symm
      exact (hinv hg d₁).symm
    by_cases hne : Nonempty G.Dart
    · obtain ⟨d₀⟩ := hne
      rw [Submodule.mem_span_singleton]
      refine ⟨U (M.faceOf d₀), ?_⟩
      ext f
      induction f using Quotient.inductionOn with | _ d =>
      change (U (M.faceOf d₀) • fun _ : M.Face ↦ (1 : ZMod 2)) (M.faceOf d) = U (M.faceOf d)
      simp [hconst d₀ d]
    · rw [Submodule.mem_span_singleton]
      refine ⟨0, ?_⟩
      ext f
      induction f using Quotient.inductionOn with | _ d =>
      exact (hne ⟨d⟩).elim
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    ext ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [faceBoundaryMap, h11]

/-- **$\mathbb{F}_2$ Dual Cycle Separation**: for a finite connected spherical rotation map with no
isolated vertices, `range (faceBoundaryMap M) = ker (vertexBoundaryMap G)`. -/
theorem IsSpherical.range_faceBoundaryMap_eq_ker_vertexBoundaryMap
    {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {M : RotationMap G}
    (hconn : G.Connected) [Nonempty G.Dart] (hM : M.IsSpherical) :
    LinearMap.range M.faceBoundaryMap = LinearMap.ker (vertexBoundaryMap G) := by
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Finite M.Face := Quotient.finite _
  let _ : Fintype M.Face := Fintype.ofFinite M.Face
  have hle : LinearMap.range M.faceBoundaryMap ≤ LinearMap.ker (vertexBoundaryMap G) := by
    rintro _ ⟨U, rfl⟩
    exact M.vertexBoundaryMap_faceBoundaryMap U
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := by
    intro v
    obtain ⟨d₀⟩ := ‹Nonempty G.Dart›
    obtain ⟨p⟩ := hconn v d₀.fst
    cases p with
    | nil => exact ⟨d₀.snd, d₀.adj⟩
    | cons hadj _ => exact ⟨_, hadj⟩
  have hS := (M.isSpherical_iff_of_connected hconn).mp hM
  rw [M.orbitCount_rot_eq_card hnoiso, orbitCount_dartSymmPerm_eq_card_edgeSet,
    ← two_mul_card_edgeSet_eq_card_dart G] at hS
  have hF : orbitCount M.facePerm = Fintype.card M.Face := by
    rw [orbitCount_def]
    change Nat.card M.Face = Fintype.card M.Face
    exact Nat.card_eq_fintype_card
  rw [hF, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hS
  have hker_face : Module.finrank (ZMod 2) (LinearMap.ker M.faceBoundaryMap) = 1 := by
    rw [M.ker_faceBoundaryMap_eq_span_const hconn]
    apply finrank_span_singleton
    intro h0
    obtain ⟨d₀⟩ := ‹Nonempty G.Dart›
    have := congrFun h0 (M.faceOf d₀)
    exact one_ne_zero this
  have hrk_face := LinearMap.finrank_range_add_finrank_ker M.faceBoundaryMap
  rw [hker_face, Module.finrank_pi] at hrk_face
  have hrk_vert := finrank_ker_vertexBoundaryMap hconn
  omega

/-- Dual Cycle Separation in set form: every closed walk's $\mathbb{F}_2$ edge parity is the primal
boundary of a set of faces. -/
theorem IsSpherical.exists_faceSet_boundary_eq {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {M : RotationMap G}
    (hconn : G.Connected) [Nonempty G.Dart] (hM : M.IsSpherical)
    {c : G.edgeSet → ZMod 2} (hc : vertexBoundaryMap G c = 0) :
    ∃ U : Set M.Face, ∀ d : G.Dart,
      c ⟨d.edge, d.edge_mem⟩ = 1 ↔ (M.faceOf d ∈ U ↔ M.faceOf d.symm ∉ U) := by
  have hmem : c ∈ LinearMap.range M.faceBoundaryMap := by
    rw [hM.range_faceBoundaryMap_eq_ker_vertexBoundaryMap hconn]
    exact hc
  obtain ⟨u, rfl⟩ := hmem
  refine ⟨{f | u f = 1}, fun d ↦ ?_⟩
  rw [M.faceBoundaryMap_apply_dart u d]
  change u (M.faceOf d) + u (M.faceOf d.symm) = 1 ↔ (u (M.faceOf d) = 1 ↔ u (M.faceOf d.symm) ≠ 1)
  have hz : ∀ x y : ZMod 2, x + y = 1 ↔ (x = 1 ↔ y ≠ 1) := by decide
  exact hz _ _

end RotationMap

end DualCycleSeparation

section PeripheralAndWhitney

variable {V : Type u} {G : SimpleGraph V}

/-- A **peripheral cycle** of `G` is an induced (chordless) simple cycle `c` whose removal leaves a
nonempty connected graph `G - V(c)`. -/
def IsPeripheralCycle (G : SimpleGraph V) {u : V} (c : G.Walk u u) : Prop :=
  c.IsCycle ∧
    (∀ x ∈ c.support, ∀ y ∈ c.support, G.Adj x y → s(x, y) ∈ c.edges) ∧
    (G.induce {v : V | v ∉ c.support}).Connected

/-- In a simple path `r : G.Walk x u`, any edge of `r` incident to the endpoint `u` is the last
edge of `r`. -/
private lemma mem_edges_eq_getLast?_of_nodup {G : SimpleGraph V} {x u : V} (r : G.Walk x u)
    (hr : r.support.Nodup) {e : Sym2 V} (he : e ∈ r.edges) (hu : u ∈ e) :
    r.edges.getLast? = some e := by
  induction r with
  | nil => simp at he
  | @cons x y z hadj r' ih =>
    cases r' with
    | nil =>
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
      simp [he]
    | @cons _ t _ hadj' r'' =>
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exfalso
        simp only [Walk.support_cons, List.nodup_cons] at hr
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact hr.1 (Walk.end_mem_support (Walk.cons hadj' r''))
        · exact hr.2.1 (Walk.end_mem_support r'')
      · rw [Walk.edges_cons, Walk.edges_cons, List.getLast?_cons_cons, ← Walk.edges_cons]
        exact ih (List.nodup_cons.mp hr).2 he' hu

/-- Any two vertices in `S` on a simple walk `q : G.Walk x u` whose non-`u` vertices lie in `S`
are reachable in `G.induce S`. -/
private lemma reachable_induce_of_nodup_walk {G : SimpleGraph V} {S : Set V}
    {x u : V} (q : G.Walk x u) (hnd : q.support.Nodup)
    (hqS : ∀ w ∈ q.support, w ≠ u → w ∈ S)
    {q₁ q₂ : V} (hp1 : q₁ ∈ S) (hp2 : q₂ ∈ S)
    (h1m : q₁ ∈ q.support) (h2m : q₂ ∈ q.support) (h1u : q₁ ≠ u) (h2u : q₂ ≠ u) :
    (G.induce S).Reachable ⟨q₁, hp1⟩ ⟨q₂, hp2⟩ := by
  induction q generalizing q₁ q₂ with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at h1m
    exact (h1u h1m).elim
  | @cons x z u hadj q' ih =>
    have hnd' : q'.support.Nodup := (List.nodup_cons.mp hnd).2
    have hq'S : ∀ w ∈ q'.support, w ≠ u → w ∈ S := fun w hw ↦
      hqS w (List.mem_cons_of_mem _ hw)
    simp only [Walk.support_cons, List.mem_cons] at h1m h2m
    rcases h1m with rfl | h1' <;> rcases h2m with rfl | h2'
    · exact Reachable.refl _
    · have hzu : z ≠ u := by
        intro hEq; subst hEq
        cases q' with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at h2'
          exact h2u h2'
        | cons _ _ =>
          exact (List.nodup_cons.mp hnd').1 (Walk.end_mem_support _)
      have hzS : z ∈ S := hq'S z (Walk.start_mem_support q') hzu
      exact (SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨q₁, hp1⟩ ⟨z, hzS⟩ from hadj)).trans
        (ih hnd' hq'S hzS hp2 (Walk.start_mem_support q') h2' hzu h2u)
    · have hzu : z ≠ u := by
        intro hEq; subst hEq
        cases q' with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at h1'
          exact h1u h1'
        | cons _ _ =>
          exact (List.nodup_cons.mp hnd').1 (Walk.end_mem_support _)
      have hzS : z ∈ S := hq'S z (Walk.start_mem_support q') hzu
      exact (ih hnd' hq'S hp1 hzS h1' (Walk.start_mem_support q') h1u hzu).trans
        (SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨z, hzS⟩ ⟨q₂, hp2⟩ from hadj.symm))
    · exact ih hnd' hq'S hp1 hp2 h1' h2' h1u h2u

/-- Helper: if `c₁` and `c₂` are simple cycles with `c₁.edges ⊆ c₂.edges`, then every edge of `c₂`
also belongs to `c₁`. -/
private lemma cycle_edges_eq_of_subset {G : SimpleGraph V}
    {u₁ u₂ : V} {c₁ : G.Walk u₁ u₁} {c₂ : G.Walk u₂ u₂}
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    (hsub : ∀ e : Sym2 V, e ∈ c₁.edges → e ∈ c₂.edges) :
    ∀ e : Sym2 V, e ∈ c₁.edges ↔ e ∈ c₂.edges := by
  have hdeg_c1 : ∀ v ∈ c₁.support, ∃ e₁ e₂ : Sym2 V,
      e₁ ≠ e₂ ∧ v ∈ e₁ ∧ v ∈ e₂ ∧ e₁ ∈ c₁.edges ∧ e₂ ∈ c₁.edges := by
    intro v hv
    classical
    let c₁' := c₁.rotate v hv
    have hc₁' : c₁'.IsCycle := hc₁.rotate hv
    have hlen : 3 ≤ c₁'.length := hc₁'.three_le_length
    have hrot_sub : ∀ e ∈ c₁'.edges, e ∈ c₁.edges := fun e he ↦
      (Walk.rotate_edges c₁ v hv).perm.subset he
    cases h : c₁' with
    | nil => simp [h] at hlen
    | @cons _ w _ hadj q =>
      cases hq : q with
      | nil => simp [h, hq] at hlen
      | @cons _ w2 _ hadj2 q2 =>
        have hlast_ex : ∃ e₂ : Sym2 V, q.edges.getLast? = some e₂ := by
          have hne : q.edges ≠ [] := by rw [hq]; simp
          exact ⟨q.edges.getLast hne, List.getLast?_eq_getLast_of_ne_nil hne⟩
        obtain ⟨e₂, he₂_last⟩ := hlast_ex
        have he₂_mem_q : e₂ ∈ q.edges := List.mem_of_getLast? he₂_last
        have he₂_v : v ∈ e₂ := by
          have hrev_e : q.reverse.edges = q.edges.reverse := Walk.edges_reverse q
          have hhead : q.reverse.edges.head? = some e₂ := by
            rw [hrev_e, List.head?_reverse, he₂_last]
          cases hrv : q.reverse with
          | nil => rw [hrv] at hhead; simp at hhead
          | cons hadj' _ =>
            rw [hrv, Walk.edges_cons, List.head?_cons, Option.some.injEq] at hhead
            rw [← hhead]; simp
        have hnd := h ▸ hc₁'.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnd
        refine ⟨s(v, w), e₂, fun hEq ↦ hnd.1 (hEq ▸ he₂_mem_q), by simp, he₂_v, ?_, ?_⟩
        · exact hrot_sub _ (by rw [h, Walk.edges_cons]; simp)
        · exact hrot_sub _ (by rw [h, Walk.edges_cons]; exact List.mem_cons_of_mem _ he₂_mem_q)
  have hdeg_c2 : ∀ {v : V} {e₁ e₂ e₃ : Sym2 V},
      v ∈ e₁ → v ∈ e₂ → v ∈ e₃ →
      e₁ ∈ c₂.edges → e₂ ∈ c₂.edges → e₃ ∈ c₂.edges →
      e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃ := by
    intro v e₁ e₂ e₃ hv1 hv2 hv3 he1 he2 he3
    classical
    have hv_sup : v ∈ c₂.support := by
      induction e₁ using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hv1 with rfl | rfl
      · exact Walk.fst_mem_support_of_mem_edges c₂ he1
      · exact Walk.snd_mem_support_of_mem_edges c₂ he1
    let c₂' := c₂.rotate v hv_sup
    have hc₂' : c₂'.IsCycle := hc₂.rotate hv_sup
    have hmem' : ∀ e ∈ c₂'.edges, v ∈ e →
        c₂'.edges.head? = some e ∨ c₂'.edges.getLast? = some e := by
      cases h : c₂' with
      | nil =>
        have := hc₂'.three_le_length; rw [h] at this; simp at this
      | @cons _ w _ hadj q =>
        have hnd : q.support.Nodup := by
          have := h ▸ hc₂'.support_nodup; simpa using this
        intro e he hve
        rw [Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | heq
        · left; simp [Walk.edges_cons]
        · right
          cases hqe : q.edges with
          | nil => rw [hqe] at heq; simp at heq
          | cons e₀ rest =>
            rw [Walk.edges_cons, hqe, List.getLast?_cons_cons, ← hqe]
            exact mem_edges_eq_getLast?_of_nodup q hnd heq hve
    have h1' := hmem' e₁ ((Walk.rotate_edges c₂ v hv_sup).perm.symm.subset he1) hv1
    have h2' := hmem' e₂ ((Walk.rotate_edges c₂ v hv_sup).perm.symm.subset he2) hv2
    have h3' := hmem' e₃ ((Walk.rotate_edges c₂ v hv_sup).perm.symm.subset he3) hv3
    rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;> rcases h3' with h3' | h3'
    · exact Or.inl (Option.some.inj (h1'.symm.trans h2'))
    · exact Or.inl (Option.some.inj (h1'.symm.trans h2'))
    · exact Or.inr (Or.inl (Option.some.inj (h1'.symm.trans h3')))
    · exact Or.inr (Or.inr (Option.some.inj (h2'.symm.trans h3')))
    · exact Or.inr (Or.inr (Option.some.inj (h2'.symm.trans h3')))
    · exact Or.inr (Or.inl (Option.some.inj (h1'.symm.trans h3')))
    · exact Or.inl (Option.some.inj (h1'.symm.trans h2'))
    · exact Or.inl (Option.some.inj (h1'.symm.trans h2'))
  -- Now propagate membership in c₁.edges around c₂!
  intro e
  refine ⟨hsub e, fun he2 ↦ ?_⟩
  have hv0 : ∃ v ∈ c₁.support, v ∈ c₂.support := by
    have hne1 : c₁.edges ≠ [] := by
      intro h0; have := congrArg List.length h0; rw [Walk.length_edges, List.length_nil] at this
      have := hc₁.three_le_length; omega
    obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ ∈ c₁.edges := ⟨c₁.edges.head hne1, List.head_mem hne1⟩
    induction e₀ using Sym2.ind with | _ a b =>
    exact ⟨a, Walk.fst_mem_support_of_mem_edges c₁ he₀,
      Walk.fst_mem_support_of_mem_edges c₂ (hsub _ he₀)⟩
  obtain ⟨v₀, hv₀1, hv₀2⟩ := hv0
  -- Rotate c₂ to start at v₀ and propagate membership along c₂'
  classical
  let c₂' := c₂.rotate v₀ hv₀2
  have hperm := (Walk.rotate_edges c₂ v₀ hv₀2).perm
  have hprop : ∀ {a b : V} (p : G.Walk a b),
      (∀ e ∈ p.edges, e ∈ c₂.edges) → a ∈ c₁.support → ∀ e ∈ p.edges, e ∈ c₁.edges := by
    intro a b p
    induction p with
    | nil => intro _ _ _ h; simp at h
    | @cons a x b hadj q ih =>
      intro hsub_p ha e he
      have hax2 : s(a, x) ∈ c₂.edges := hsub_p _ (by simp)
      obtain ⟨e₁, e₂, hne12, ha1, ha2, he1c1, he2c1⟩ := hdeg_c1 a ha
      have hax1 : s(a, x) ∈ c₁.edges := by
        rcases hdeg_c2 (by simp : a ∈ s(a, x)) ha1 ha2 hax2 (hsub _ he1c1) (hsub _ he2c1) with
          h | h | h
        · exact h ▸ he1c1
        · exact h ▸ he2c1
        · exact (hne12 h).elim
      simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | heq
      · exact hax1
      · exact ih (fun e' he' ↦ hsub_p e' (by simp [he']))
          (Walk.snd_mem_support_of_mem_edges c₁ hax1) e heq
  exact hprop c₂' (fun e' he' ↦ hperm.subset he') hv₀1 e (hperm.symm.subset he2)

namespace RotationMap

/-- **Every facial cycle of a finite 3-connected spherical rotation map is peripheral**
(simple cycle, induced/chordless, and non-separating). -/
theorem IsSpherical.isPeripheralCycle_faceCycle [Finite V] {M : RotationMap G}
    (h3 : G.IsVertexConnected 3) (hM : M.IsSpherical) (d : G.Dart) :
    G.IsPeripheralCycle (M.faceCycle d) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Finite M.Face := Quotient.finite _
  let _ : Fintype M.Face := Fintype.ofFinite M.Face
  let _ : Nonempty G.Dart := ⟨d⟩
  have hconn : G.Connected := h3.connected (by decide)
  have h2 : G.IsVertexConnected 2 := isVertexConnected_two_of_three h3
  have h4 : 4 ≤ Nat.card V := h3.four_le_natCard_of_three
  have hcyc : (M.faceCycle d).IsCycle := hM.isCycle_faceCycle h2 (by omega) d
  have hind : ∀ x ∈ (M.faceCycle d).support, ∀ y ∈ (M.faceCycle d).support,
      G.Adj x y → s(x, y) ∈ (M.faceCycle d).edges := by
    intro x hx y hy hadj
    rw [mem_faceCycle_edges_iff]
    exact hM.face_isInduced_of_threeConnected h3
      ((M.mem_faceCycle_support_iff d x).mp hx)
      ((M.mem_faceCycle_support_iff d y).mp hy) hadj
  refine ⟨hcyc, hind, ?_⟩
  -- Show G - V(f) is nonempty and connected!
  let f := M.faceOf d
  let S : Set V := {v : V | v ∉ (M.faceCycle d).support}
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    -- If every vertex lies on f, since f is induced every edge is in f, so deg(d.fst) ≤ 2
    have hdeg3 : 3 ≤ G.degree d.fst := h3.three_le_degree_of_three d.fst
    -- At d.fst, f has only 2 edges: d.edge and (M.facePerm⁻¹ d).edge!
    have hsub : G.neighborFinset d.fst ⊆ {d.snd, (M.facePerm⁻¹ d).fst} := by
      intro w hw
      have hadj : G.Adj d.fst w := (mem_neighborFinset G d.fst w).mp hw
      have hw_sup : w ∈ (M.faceCycle d).support := by
        by_contra hwn; exact Set.notMem_empty w (h ▸ hwn)
      have hedge : M.edgeInFace f s(d.fst, w) :=
        (M.mem_faceCycle_edges_iff d _).mp (hind d.fst (Walk.start_mem_support _) w hw_sup hadj)
      obtain ⟨d', hd'f, hd'e⟩ := hedge
      rw [dart_edge_eq_mk'_iff'] at hd'e
      rcases hd'e with ⟨h1, h2eq⟩ | ⟨h1, h2eq⟩
      · have hd'eq : d' = d := hM.not_sameCycle_facePerm_of_twoConnected h2 h1
          (M.faceOf_eq_iff.mp hd'f)
        simp [← h2eq, hd'eq]
      · have hfp : M.facePerm d' = d := hM.not_sameCycle_facePerm_of_twoConnected h2
          ((M.fst_facePerm d').trans h2eq) (M.faceOf_eq_iff.mp ((M.faceOf_facePerm d').trans hd'f))
        have hd'eq : d' = M.facePerm⁻¹ d := by simp [← hfp]
        simp [← h1, hd'eq]
    have hle2 : (G.neighborFinset d.fst).card ≤ 2 :=
      (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [← G.card_neighborFinset_eq_degree] at hdeg3
    omega
  -- Prove Connected on G.induce S by showing there is no nontrivial partition A ⊔ B of S
  let _ : Nonempty S := hS_ne.to_subtype
  by_contra hdisc
  obtain ⟨u₀, hu₀S⟩ := hS_ne
  let A : Set V := {v : V | ∃ hv : v ∈ S, (G.induce S).Reachable ⟨u₀, hu₀S⟩ ⟨v, hv⟩}
  let B : Set V := S \ A
  have hA_ne : A.Nonempty := ⟨u₀, hu₀S, Reachable.refl _⟩
  have hB_ne : B.Nonempty := by
    by_contra hB
    rw [Set.not_nonempty_iff_eq_empty] at hB
    apply hdisc
    refine ⟨fun x y ↦ ?_⟩
    have hxA : x.val ∈ A := by
      by_contra hxn; exact Set.notMem_empty x.val (hB ▸ ⟨x.property, hxn⟩)
    have hyA : y.val ∈ A := by
      by_contra hyn; exact Set.notMem_empty y.val (hB ▸ ⟨y.property, hyn⟩)
    obtain ⟨_, hrx⟩ := hxA
    obtain ⟨_, hry⟩ := hyA
    exact hrx.symm.trans hry
  have hno_edge_AB : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    rintro a ⟨haS, hra⟩ b ⟨hbS, hbA⟩ hadj
    exact hbA ⟨hbS, hra.trans
      (SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨a, haS⟩ ⟨b, hbS⟩ from hadj))⟩
  -- Claim 1: Every face g ≠ f contains a vertex in S
  have hface_hits_S : ∀ g : M.Face, g ≠ f → ∃ v ∈ S, M.inFace g v := by
    intro g hgf
    by_contra h
    push Not at h
    induction g using Quotient.inductionOn with | _ dg =>
    have hsub_e : ∀ e ∈ (M.faceCycle dg).edges, e ∈ (M.faceCycle d).edges := by
      intro e he
      induction e using Sym2.ind with | _ x y =>
      have hx : x ∈ (M.faceCycle d).support := by
        by_contra hxn
        exact h x hxn ((M.mem_faceCycle_support_iff dg x).mp
          (Walk.fst_mem_support_of_mem_edges _ he))
      have hy : y ∈ (M.faceCycle d).support := by
        by_contra hyn
        exact h y hyn ((M.mem_faceCycle_support_iff dg y).mp
          (Walk.snd_mem_support_of_mem_edges _ he))
      exact hind x hx y hy (Walk.adj_of_mem_edges _ he)
    have heq_e := cycle_edges_eq_of_subset (hM.isCycle_faceCycle h2 (by omega) dg) hcyc hsub_e
    -- Pick 3 distinct vertices on dg (length ≥ 3), contradicting faces_inter
    have hlen : 3 ≤ (M.faceCycle dg).length :=
      (hM.isCycle_faceCycle h2 (by omega) dg).three_le_length
    let d1 := M.facePerm dg
    let d2 := M.facePerm d1
    have hne01 : dg.fst ≠ d1.fst := by rw [M.fst_facePerm]; exact dg.fst_ne_snd
    have hne12 : d1.fst ≠ d2.fst := by rw [M.fst_facePerm d1]; exact d1.fst_ne_snd
    have hne02 : dg.fst ≠ d2.fst := by
      intro hEq
      have hdd : dg = d2 :=
        hM.not_sameCycle_facePerm_of_twoConnected h2 hEq ⟨2, by simp [d1, d2, sq]⟩
      have hper2 : Function.IsPeriodicPt (M.facePerm : G.Dart → G.Dart) 2 dg := by
        simpa [Function.IsPeriodicPt, Function.IsFixedPt, d1, d2] using hdd.symm
      have hle2 : Function.minimalPeriod M.facePerm dg ≤ 2 :=
        Nat.le_of_dvd (by omega) (Function.IsPeriodicPt.minimalPeriod_dvd hper2)
      rw [faceCycle_length] at hlen; omega
    have hin_f : ∀ x, M.inFace (M.faceOf dg) x → M.inFace f x := by
      intro x hx
      by_contra hxf
      exact h x (fun hs ↦ hxf ((M.mem_faceCycle_support_iff d x).mp hs)) hx
    have hinter := hM.faces_inter_of_threeConnected h3 hgf hne01
      ⟨dg, rfl, rfl⟩ (hin_f _ ⟨dg, rfl, rfl⟩)
      ⟨d1, M.faceOf_facePerm dg, rfl⟩ (hin_f _ ⟨d1, M.faceOf_facePerm dg, rfl⟩)
    rcases hinter.2.2 d2.fst ⟨d2, (M.faceOf_facePerm d1).trans (M.faceOf_facePerm dg), rfl⟩
        (hin_f _ ⟨d2, (M.faceOf_facePerm d1).trans (M.faceOf_facePerm dg), rfl⟩) with h0 | h1
    · exact hne02 h0.symm
    · exact hne12 h1.symm
  -- Claim 2: No face g ≠ f contains both a ∈ A and b ∈ B
  have hface_no_AB : ∀ g : M.Face, g ≠ f → ∀ a ∈ A, ∀ b ∈ B, ¬ (M.inFace g a ∧ M.inFace g b) := by
    intro g hgf a haA b hbB ⟨hga, hgb⟩
    obtain ⟨da, hdaf, hda⟩ := hga
    have hb_sup : b ∈ (M.faceCycle da).support :=
      (M.mem_faceCycle_support_iff da b).mpr (hdaf.symm ▸ hgb)
    -- Split faceCycle da into two paths from a to b: p1 = takeUntil b, p2 = (dropUntil b).reverse!
    let c := M.faceCycle da
    have hc : c.IsCycle := hM.isCycle_faceCycle h2 (by omega) da
    let p₁ := c.takeUntil b hb_sup
    let p₂ := (c.dropUntil b hb_sup).reverse
    -- Both p₁ and p₂ must hit V(f) (since no edge crosses A ↔ B)
    have hhit : ∀ {x y : V} (p : G.Walk x y), x ∈ A → y ∈ B →
        ∃ w ∈ p.support, w ∉ S := by
      intro x y p hx hy
      induction p with
      | nil => exact (hy.2 hx).elim
      | @cons x z y hadj q ih =>
        by_cases hzS : z ∈ S
        · by_cases hzA : z ∈ A
          · obtain ⟨w, hw, hwS⟩ := ih hzA hy
            exact ⟨w, List.mem_cons_of_mem _ hw, hwS⟩
          · exact (hno_edge_AB x hx z ⟨hzS, hzA⟩ hadj).elim
        · exact ⟨z, by simp, hzS⟩
    obtain ⟨u, hu1, huS⟩ := hhit p₁ (hda.symm ▸ haA) hbB
    obtain ⟨v, hv2, hvS⟩ := hhit p₂ (hda.symm ▸ haA) hbB
    have hu_f : M.inFace f u := (M.mem_faceCycle_support_iff d u).mp (by simpa [S] using huS)
    have hv_f : M.inFace f v := (M.mem_faceCycle_support_iff d v).mp (by simpa [S] using hvS)
    have hu_g : M.inFace g u :=
      hdaf ▸ (M.mem_faceCycle_support_iff da u).mp
        (Walk.support_takeUntil_subset_support c hb_sup hu1)
    have hv2_drop : v ∈ (c.dropUntil b hb_sup).support := by
      simpa [p₂, Walk.support_reverse] using hv2
    have hv_g : M.inFace g v :=
      hdaf ▸ (M.mem_faceCycle_support_iff da v).mp
        (Walk.support_dropUntil_subset_support c hb_sup hv2_drop)
    have huv : u ≠ v := by
      intro hEq; subst hEq
      have htake := c.take_spec hb_sup
      -- Since c.support.tail is Nodup, takeUntil and dropUntil share ONLY a (endpoints) and b!
      have hua : u ≠ da.fst := fun h ↦ huS (h ▸ hda.symm ▸ haA.1)
      have hub : u ≠ b := fun h ↦ huS (h ▸ hbB.1)
      have hv2' : u ∈ (c.dropUntil b hb_sup).support := hv2_drop
      -- Look at c.support.tail = p₁.support.tail ++ (dropUntil b).support.tail
      have hsup_eq : c.support.tail = p₁.support.tail ++ (c.dropUntil b hb_sup).support.tail := by
        conv_lhs => rw [← htake]
        rw [Walk.support_append]
        cases hp : p₁.support with
        | nil => exact (Walk.support_ne_nil p₁ hp).elim
        | cons x xs => simp
      have hu_t1 : u ∈ p₁.support.tail := by
        cases hp : p₁.support with
        | nil => exact (Walk.support_ne_nil p₁ hp).elim
        | cons x xs =>
          have hx : x = da.fst := by
            have := Walk.head_support p₁
            simpa [hp] using this
          rw [hp] at hu1
          rcases List.mem_cons.mp hu1 with rfl | hmem
          · exact (hua hx).elim
          · exact hmem
      have hu_t2 : u ∈ (c.dropUntil b hb_sup).support.tail := by
        cases hd' : (c.dropUntil b hb_sup).support with
        | nil => exact (Walk.support_ne_nil _ hd').elim
        | cons x xs =>
          have hx : x = b := by
            have := Walk.head_support (c.dropUntil b hb_sup)
            simpa [hd'] using this
          rw [hd'] at hv2'
          rcases List.mem_cons.mp hv2' with rfl | hmem
          · exact (hub hx).elim
          · exact hmem
      have hnd := hc.support_nodup
      rw [hsup_eq, List.nodup_append] at hnd
      exact hnd.2.2 u hu_t1 u hu_t2 rfl
    -- By faces_inter_of_threeConnected, s(u, v) is an edge of g AND V(f) ∩ V(g) = {u, v}!
    obtain ⟨huv_g, _, hinter⟩ := hM.faces_inter_of_threeConnected h3 hgf huv hu_g hu_f hv_g hv_f
    -- Since s(u, v) ∈ c.edges, u and v are CONSECUTIVE in c!
    -- Therefore deleting edge s(u, v) from c gives a path from u to v avoiding {u, v} internally,
    -- which connects a ∈ A to b ∈ B inside S!
    have huv_edge : s(u, v) ∈ c.edges := (M.mem_faceCycle_edges_iff da _).mpr (hdaf.symm ▸ huv_g)
    -- Rotate c to start at u: one of its first or last edge is s(u, v)!
    have hu_sup_c : u ∈ c.support := Walk.support_takeUntil_subset_support c hb_sup hu1
    let c' := c.rotate u hu_sup_c
    have hc' : c'.IsCycle := hc.rotate hu_sup_c
    have huv_edge' : s(u, v) ∈ c'.edges :=
      (Walk.rotate_edges c u hu_sup_c).perm.symm.subset huv_edge
    -- Either c' or c'.reverse starts with u → v; its tail r avoids {u, v} internally
    have hex_path : ∃ r : G.Walk v u, r.support.Nodup ∧ a ∈ r.support ∧ b ∈ r.support ∧
        ∀ w ∈ r.support, w ≠ u → w ≠ v → w ∈ S := by
      have htail_path : ∀ (wcyc : G.Walk u u), wcyc.IsCycle →
          (∀ z ∈ wcyc.support, z ∈ c.support) →
          (∀ z ∈ c.support, z ∈ wcyc.support) →
          s(u, v) ∈ wcyc.edges →
          ∃ r : G.Walk v u, r.support.Nodup ∧ a ∈ r.support ∧ b ∈ r.support ∧
            ∀ w ∈ r.support, w ≠ u → w ≠ v → w ∈ S := by
        intro wcyc hwcyc hsub1 hsub2 huv_w
        cases hw : wcyc with
        | nil => have := hwcyc.three_le_length; rw [hw] at this; simp at this
        | @cons _ z _ hadj q =>
          have hqnd : q.support.Nodup := by
            have := hw ▸ hwcyc.support_nodup; simpa using this
          by_cases hzv : z = v
          · subst hzv
            refine ⟨q, hqnd, ?_, ?_, fun w hwq hwu hwv ↦ ?_⟩
            · have ha_w : a ∈ (Walk.cons hadj q).support :=
                hw ▸ hsub2 a (hda ▸ Walk.start_mem_support c)
              simp only [Walk.support_cons, List.mem_cons] at ha_w
              exact ha_w.resolve_left (fun h ↦ huS (h ▸ haA.1))
            · have hb_w : b ∈ (Walk.cons hadj q).support := hw ▸ hsub2 b hb_sup
              simp only [Walk.support_cons, List.mem_cons] at hb_w
              exact hb_w.resolve_left (fun h ↦ huS (h ▸ hbB.1))
            · by_contra hwS
              have hw_f : M.inFace f w :=
                (M.mem_faceCycle_support_iff d w).mp (by simpa [S] using hwS)
              have hw_g : M.inFace g w := hdaf ▸ (M.mem_faceCycle_support_iff da w).mp
                (hsub1 w (hw.symm ▸ List.mem_cons_of_mem _ hwq))
              rcases hinter w hw_g hw_f with rfl | rfl
              · exact hwu rfl
              · exact hwv rfl
          · -- Then s(u, v) must be the LAST edge of wcyc, i.e., first edge of wcyc.reverse!
            cases hrv : wcyc.reverse with
            | nil =>
              have := hwcyc.reverse.three_le_length; rw [hrv] at this; simp at this
            | @cons _ z' _ hadj' q' =>
              have hz'v : z' = v := by
                have hnd_rv : q'.support.Nodup := by
                  have := hrv ▸ hwcyc.reverse.support_nodup; simpa using this
                have huv_rv : s(u, v) ∈ (Walk.cons hadj' q').edges := by
                  rw [← hrv, Walk.edges_reverse, List.mem_reverse]; exact huv_w
                simp only [Walk.edges_cons, List.mem_cons] at huv_rv
                rcases huv_rv with hEq | hq'e
                · rw [Sym2.eq_iff] at hEq
                  rcases hEq with ⟨_, h⟩ | ⟨h, _⟩
                  · exact h.symm
                  · exact (hadj'.ne h).elim
                · exfalso
                  -- The last edge of q' is the first edge s(u, z) of wcyc, with z ≠ v
                  have hlast : q'.edges.getLast? = some s(u, v) :=
                    mem_edges_eq_getLast?_of_nodup q' hnd_rv hq'e (by simp)
                  have hgetLast : q'.edges.getLast? = some s(u, z) := by
                    have hrve : wcyc.reverse.edges = wcyc.edges.reverse := Walk.edges_reverse wcyc
                    rw [hrv, hw, Walk.edges_cons, Walk.edges_cons, List.reverse_cons] at hrve
                    have hne_q' : q'.edges ≠ [] := fun h0 ↦ by rw [h0] at hq'e; simp at hq'e
                    have h1 := congrArg List.getLast? hrve
                    rw [List.getLast?_cons, List.getLast?_eq_getLast_of_ne_nil hne_q',
                      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
                      List.getLast?_singleton] at h1
                    rw [List.getLast?_eq_getLast_of_ne_nil hne_q']
                    exact h1
                  have heq_e := Option.some.inj (hlast.symm.trans hgetLast)
                  rw [Sym2.eq_iff] at heq_e
                  rcases heq_e with ⟨_, h⟩ | ⟨h, _⟩
                  · exact hzv h.symm
                  · exact (hadj.ne h).elim
              subst hz'v
              have hq'nd : q'.support.Nodup := by
                have := hrv ▸ hwcyc.reverse.support_nodup; simpa using this
              refine ⟨q', hq'nd, ?_, ?_, fun w hwq hwu hwv ↦ ?_⟩
              · have ha_w : a ∈ (Walk.cons hadj' q').support := by
                  rw [← hrv, Walk.support_reverse, List.mem_reverse]
                  exact hsub2 a (hda ▸ Walk.start_mem_support c)
                simp only [Walk.support_cons, List.mem_cons] at ha_w
                exact ha_w.resolve_left (fun h ↦ huS (h ▸ haA.1))
              · have hb_w : b ∈ (Walk.cons hadj' q').support := by
                  rw [← hrv, Walk.support_reverse, List.mem_reverse]
                  exact hsub2 b hb_sup
                simp only [Walk.support_cons, List.mem_cons] at hb_w
                exact hb_w.resolve_left (fun h ↦ huS (h ▸ hbB.1))
              · by_contra hwS
                have hw_f : M.inFace f w :=
                  (M.mem_faceCycle_support_iff d w).mp (by simpa [S] using hwS)
                have hw_g : M.inFace g w := hdaf ▸ (M.mem_faceCycle_support_iff da w).mp
                  (hsub1 w (by
                    rw [← List.mem_reverse, ← Walk.support_reverse, hrv]
                    exact List.mem_cons_of_mem _ hwq))
                rcases hinter w hw_g hw_f with rfl | rfl
                · exact hwu rfl
                · exact hwv rfl
      exact htail_path c' hc' (fun z hz ↦ (Walk.mem_support_rotate_iff c u hu_sup_c).mp hz)
        (fun z hz ↦ (Walk.mem_support_rotate_iff c u hu_sup_c).mpr hz) huv_edge'
    obtain ⟨r, hrnd, har, hbr, hrS⟩ := hex_path
    -- Any two non-endpoint vertices of a simple path whose internal vertices lie in S are
    -- reachable in G.induce S!
    have hconn_ab : (G.induce S).Reachable ⟨a, haA.1⟩ ⟨b, hbB.1⟩ := by
      cases r with
      | nil => exact (huv rfl).elim
      | @cons _ z _ hadj q =>
        have hqnd : q.support.Nodup := (List.nodup_cons.mp hrnd).2
        have hv_not_q : v ∉ q.support := (List.nodup_cons.mp hrnd).1
        have hqS : ∀ w ∈ q.support, w ≠ u → w ∈ S := fun w hw hwu ↦
          hrS w (List.mem_cons_of_mem _ hw) hwu (fun hEq ↦ hv_not_q (hEq ▸ hw))
        have haq : a ∈ q.support :=
          (List.mem_cons.mp har).resolve_left (fun h ↦ hvS (h ▸ haA.1))
        have hbq : b ∈ q.support :=
          (List.mem_cons.mp hbr).resolve_left (fun h ↦ hvS (h ▸ hbB.1))
        exact reachable_induce_of_nodup_walk q hqnd hqS haA.1 hbB.1 haq hbq
          (fun h ↦ huS (h ▸ haA.1)) (fun h ↦ huS (h ▸ hbB.1))
    exact hbB.2 ⟨hbB.1, haA.2.trans hconn_ab⟩
  -- Claim 3 & 4 & 5: F_A indicator has β(1_{F_A}) supported in E(f) ⇒ contradiction!
  let FA : Set M.Face := {g | g ≠ f ∧ ∃ a ∈ A, M.inFace g a}
  let FB : Set M.Face := {g | g ≠ f ∧ ∃ b ∈ B, M.inFace g b}
  have hFA_ne : FA.Nonempty := by
    obtain ⟨a, haA⟩ := hA_ne
    obtain ⟨p⟩ := hconn a d.fst
    cases p with
    | nil => exact (haA.1 (Walk.start_mem_support _)).elim
    | @cons _ w _ hadj _ =>
      let da : G.Dart := ⟨(a, w), hadj⟩
      have hne_f : M.faceOf da ≠ f := fun hEq ↦
        haA.1 ((M.mem_faceCycle_support_iff d a).mpr (show M.inFace f a from hEq ▸ ⟨da, rfl, rfl⟩))
      exact ⟨M.faceOf da, hne_f, a, haA, ⟨da, rfl, rfl⟩⟩
  have hFB_ne : FB.Nonempty := by
    obtain ⟨b, hbB⟩ := hB_ne
    obtain ⟨p⟩ := hconn b d.fst
    cases p with
    | nil => exact (hbB.1 (Walk.start_mem_support _)).elim
    | @cons _ w _ hadj _ =>
      let db : G.Dart := ⟨(b, w), hadj⟩
      have hne_f : M.faceOf db ≠ f := fun hEq ↦
        hbB.1 ((M.mem_faceCycle_support_iff d b).mpr (show M.inFace f b from hEq ▸ ⟨db, rfl, rfl⟩))
      exact ⟨M.faceOf db, hne_f, b, hbB, ⟨db, rfl, rfl⟩⟩
  have hdisj_AB : Disjoint FA FB := Set.disjoint_left.mpr fun g ⟨hgf, a, ha, hga⟩ ⟨_, b, hb, hgb⟩ ↦
    hface_no_AB g hgf a ha b hb ⟨hga, hgb⟩
  let uA : M.Face → ZMod 2 := fun g ↦ if g ∈ FA then 1 else 0
  let cA : G.edgeSet → ZMod 2 := M.faceBoundaryMap uA
  have hcA_ker : vertexBoundaryMap G cA = 0 := M.vertexBoundaryMap_faceBoundaryMap uA
  have hcA_supp : ∀ e : G.edgeSet, e.val ∉ (M.faceCycle d).edges → cA e = 0 := by
    intro ⟨e, he⟩ hnot
    induction e using Sym2.ind with | _ x y =>
    let dxy : G.Dart := ⟨(x, y), he⟩
    change M.faceBoundaryMap uA ⟨dxy.edge, dxy.edge_mem⟩ = 0
    rw [M.faceBoundaryMap_apply_dart uA dxy]
    -- Since f is induced and s(x, y) ∉ E(f), at least one of x, y is in S!
    have hexS : x ∈ S ∨ y ∈ S := by
      by_contra h
      push Not at h
      exact hnot (hind x (by simpa [S] using h.1) y (by simpa [S] using h.2) he)
    have hsame : M.faceOf dxy ∈ FA ↔ M.faceOf dxy.symm ∈ FA := by
      rcases hexS with hxS | hyS
      · have h1 : M.inFace (M.faceOf dxy) x := ⟨dxy, rfl, rfl⟩
        have h2 : M.inFace (M.faceOf dxy.symm) x := M.inFace_of_snd
        have hne1 : M.faceOf dxy ≠ f := fun hEq ↦
          hxS ((M.mem_faceCycle_support_iff d x).mpr (show M.inFace f x from hEq ▸ h1))
        have hne2 : M.faceOf dxy.symm ≠ f := fun hEq ↦
          hxS ((M.mem_faceCycle_support_iff d x).mpr (show M.inFace f x from hEq ▸ h2))
        by_cases hxA : x ∈ A
        · exact iff_of_true ⟨hne1, x, hxA, h1⟩ ⟨hne2, x, hxA, h2⟩
        · have hxB : x ∈ B := ⟨hxS, hxA⟩
          exact iff_of_false
            (fun h ↦ Set.disjoint_left.mp hdisj_AB h ⟨hne1, x, hxB, h1⟩)
            (fun h ↦ Set.disjoint_left.mp hdisj_AB h ⟨hne2, x, hxB, h2⟩)
      · have h1 : M.inFace (M.faceOf dxy) y := M.inFace_of_snd
        have h2 : M.inFace (M.faceOf dxy.symm) y := ⟨dxy.symm, rfl, rfl⟩
        have hne1 : M.faceOf dxy ≠ f := fun hEq ↦
          hyS ((M.mem_faceCycle_support_iff d y).mpr (show M.inFace f y from hEq ▸ h1))
        have hne2 : M.faceOf dxy.symm ≠ f := fun hEq ↦
          hyS ((M.mem_faceCycle_support_iff d y).mpr (show M.inFace f y from hEq ▸ h2))
        by_cases hyA : y ∈ A
        · exact iff_of_true ⟨hne1, y, hyA, h1⟩ ⟨hne2, y, hyA, h2⟩
        · have hyB : y ∈ B := ⟨hyS, hyA⟩
          exact iff_of_false
            (fun h ↦ Set.disjoint_left.mp hdisj_AB h ⟨hne1, y, hyB, h1⟩)
            (fun h ↦ Set.disjoint_left.mp hdisj_AB h ⟨hne2, y, hyB, h2⟩)
    simp only [uA, hsame]
    split_ifs <;> decide
  -- Since ∂ cA = 0 and supp cA ⊆ E(f), cA is constant along the cycle M.faceCycle d!
  have hcA_const : ∀ k : ℕ, cA ⟨((M.facePerm^[k]) d).edge, ((M.facePerm^[k]) d).edge_mem⟩ =
      cA ⟨d.edge, d.edge_mem⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih, Function.iterate_succ_apply']
      let dk := (M.facePerm^[k]) d
      let dk' := M.facePerm dk
      change cA ⟨dk'.edge, dk'.edge_mem⟩ = cA ⟨dk.edge, dk.edge_mem⟩
      -- At dk.snd, the only edges in E(f) are dk.edge and dk'.edge
      have h0 := congrFun hcA_ker dk.snd
      simp only [vertexBoundaryMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
      have hne_e : (⟨dk.edge, dk.edge_mem⟩ : G.edgeSet) ≠ ⟨dk'.edge, dk'.edge_mem⟩ := by
        intro hEq
        have heq : dk.edge = dk'.edge := congrArg Subtype.val hEq
        rcases (dart_edge_eq_iff dk dk').mp heq with h1 | h2eq
        · exact dk.fst_ne_snd ((congrArg (·.fst) h1).trans (M.fst_facePerm dk))
        · have hfp_symm : M.facePerm dk = dk.symm := by
            change dk' = dk.symm; rw [h2eq, Dart.symm_symm]
          exact hM.not_sameCycle_facePerm_symm_of_twoConnected h2 (by omega) dk
            ⟨1, by simpa using hfp_symm⟩
      have hsum2 : ∑ e : G.edgeSet, (if dk.snd ∈ (e : Sym2 V) then cA e else 0) =
          cA ⟨dk.edge, dk.edge_mem⟩ + cA ⟨dk'.edge, dk'.edge_mem⟩ := by
        rw [← Finset.sum_subset (s₁ := {⟨dk.edge, dk.edge_mem⟩, ⟨dk'.edge, dk'.edge_mem⟩})
          (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne_e]
          have h1 : dk.snd ∈ dk.edge := Sym2.mem_mk_right dk.fst dk.snd
          have h2' : dk.snd ∈ dk'.edge := by
            rw [← M.fst_facePerm dk]; exact Sym2.mem_mk_left dk'.fst dk'.snd
          simp [h1, h2']
        · intro e _ hnot
          split_ifs with hmem
          · apply hcA_supp e
            intro he_f
            rw [mem_faceCycle_edges_iff] at he_f
            obtain ⟨de, hdef, hde_e⟩ := he_f
            rw [← hde_e] at hmem
            rcases Sym2.mem_iff.mp hmem with hfst | hsnd
            · have hde_eq : de = dk' := hM.not_sameCycle_facePerm_of_twoConnected h2
                (hfst.symm.trans (M.fst_facePerm dk).symm)
                (M.faceOf_eq_iff.mp (hdef.trans ((M.faceOf_facePerm dk).trans
                  (M.faceOf_facePerm_iterate k d)).symm))
              have he_eq : e = ⟨dk'.edge, dk'.edge_mem⟩ :=
                Subtype.ext (hde_e.symm.trans (congrArg Dart.edge hde_eq))
              exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr he_eq))
            · have hfp_eq : M.facePerm de = dk' := hM.not_sameCycle_facePerm_of_twoConnected h2
                ((M.fst_facePerm de).trans (hsnd.symm.trans (M.fst_facePerm dk).symm))
                (M.faceOf_eq_iff.mp ((M.faceOf_facePerm de).trans
                  (hdef.trans ((M.faceOf_facePerm dk).trans
                    (M.faceOf_facePerm_iterate k d)).symm)))
              have hde_eq : de = dk := M.facePerm.injective hfp_eq
              have he_eq : e = ⟨dk.edge, dk.edge_mem⟩ :=
                Subtype.ext (hde_e.symm.trans (congrArg Dart.edge hde_eq))
              exact hnot (Finset.mem_insert.mpr (Or.inl he_eq))
          · rfl
      rw [hsum2] at h0
      have h2z : ∀ x y : ZMod 2, x + y = 0 → y = x := by decide
      exact h2z _ _ h0
  -- Now split on cA ⟨d.edge, _⟩ = 0 or = 1!
  have hcases : cA ⟨d.edge, d.edge_mem⟩ = 0 ∨ cA ⟨d.edge, d.edge_mem⟩ = 1 := by
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    exact hz _
  rcases hcases with h0 | h1
  · -- cA = 0 ⇒ uA ∈ ker β ⇒ uA is constant, contradicting FA nonempty and f ∉ FA!
    have hcA0 : cA = 0 := by
      ext e
      by_cases he : e.val ∈ (M.faceCycle d).edges
      · rw [Walk.edges, faceCycle_darts, List.map_map, List.mem_map] at he
        obtain ⟨k, _, hk⟩ := he
        have : e = ⟨((M.facePerm^[k]) d).edge, ((M.facePerm^[k]) d).edge_mem⟩ :=
          Subtype.ext hk.symm
        rw [this, hcA_const k, h0]; rfl
      · exact hcA_supp e he
    have huA_ker : uA ∈ LinearMap.ker M.faceBoundaryMap := hcA0
    rw [M.ker_faceBoundaryMap_eq_span_const hconn, Submodule.mem_span_singleton] at huA_ker
    obtain ⟨r, hr⟩ := huA_ker
    obtain ⟨gA, hgA⟩ := hFA_ne
    have hrf : r = 0 := by
      have := congrFun hr f; simpa [uA, FA] using this
    have hrg : r = 1 := by
      have := congrFun hr gA; simpa [uA, hgA] using this
    exact zero_ne_one (hrf.symm.trans hrg)
  · -- cA = β(1_{f}) ⇒ uA + 1_{f} ∈ ker β ⇒ constant, contradicting f ∈ FA∪{f} and FB nonempty!
    let uf : M.Face → ZMod 2 := fun g ↦ if g = f then 1 else 0
    have hsum0 : M.faceBoundaryMap (uA + uf) = 0 := by
      rw [map_add]
      ext e
      simp only [Pi.add_apply, Pi.zero_apply]
      by_cases he : e.val ∈ (M.faceCycle d).edges
      · rw [Walk.edges, faceCycle_darts, List.map_map, List.mem_map] at he
        obtain ⟨k, _, hk⟩ := he
        let dk := (M.facePerm^[k]) d
        have heq : e = ⟨dk.edge, dk.edge_mem⟩ := Subtype.ext hk.symm
        have hca_eq : M.faceBoundaryMap uA ⟨dk.edge, dk.edge_mem⟩ = cA ⟨dk.edge, dk.edge_mem⟩ :=
          rfl
        rw [heq, hca_eq,
          hcA_const k, h1, M.faceBoundaryMap_apply_dart uf dk]
        have hdkf : M.faceOf dk = f := M.faceOf_facePerm_iterate k d
        have hdk_symm_ne : M.faceOf dk.symm ≠ f := fun hEq ↦
          hM.not_sameCycle_facePerm_symm_of_twoConnected h2 (by omega) dk
            (M.faceOf_eq_iff.mp (hdkf.trans hEq.symm))
        simp only [uf, hdkf, hdk_symm_ne, ↓reduceIte, add_zero]
        decide
      · rw [show M.faceBoundaryMap uA e = cA e from rfl, hcA_supp e he, zero_add]
        rcases e with ⟨e, hE⟩
        induction e using Sym2.ind with | _ x y =>
        let dxy : G.Dart := ⟨(x, y), hE⟩
        change M.faceBoundaryMap uf ⟨dxy.edge, dxy.edge_mem⟩ = 0
        rw [M.faceBoundaryMap_apply_dart uf dxy]
        have h1ne : M.faceOf dxy ≠ f := fun hEq ↦
          he ((M.mem_faceCycle_edges_iff d _).mpr ⟨dxy, hEq, rfl⟩)
        have h2ne : M.faceOf dxy.symm ≠ f := fun hEq ↦
          he ((M.mem_faceCycle_edges_iff d _).mpr ⟨dxy.symm, hEq, Dart.edge_symm dxy⟩)
        simp [uf, h1ne, h2ne]
    have hker : uA + uf ∈ LinearMap.ker M.faceBoundaryMap := hsum0
    rw [M.ker_faceBoundaryMap_eq_span_const hconn, Submodule.mem_span_singleton] at hker
    obtain ⟨r, hr⟩ := hker
    obtain ⟨gB, hgB⟩ := hFB_ne
    have hrf : r = 1 := by
      have := congrFun hr f; simpa [uA, uf, FA] using this
    have hrg : r = 0 := by
      have hgB_notA : gB ∉ FA := Set.disjoint_right.mp hdisj_AB hgB
      have := congrFun hr gB; simpa [uA, uf, hgB_notA, hgB.1] using this
    exact zero_ne_one (hrg.symm.trans hrf)

/-- **Every peripheral cycle of a finite 3-connected graph is a facial cycle** of any spherical
rotation map `M` on `G`. -/
theorem IsSpherical.exists_face_eq_of_isPeripheralCycle [Finite V] {M : RotationMap G}
    (h3 : G.IsVertexConnected 3) (hM : M.IsSpherical)
    {u : V} {c : G.Walk u u} (hc : G.IsPeripheralCycle c) :
    ∃ f : M.Face, ∀ e : Sym2 V, e ∈ c.edges ↔ M.edgeInFace f e := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hconn : G.Connected := h3.connected (by decide)
  have h2 : G.IsVertexConnected 2 := isVertexConnected_two_of_three h3
  have h4 : 4 ≤ Nat.card V := h3.four_le_natCard_of_three
  obtain ⟨hcyc, hind, hSconn⟩ := hc
  have hne_c : c.edges ≠ [] := by
    intro h0; have := congrArg List.length h0; rw [Walk.length_edges, List.length_nil] at this
    have := hcyc.three_le_length; omega
  obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ ∈ c.edges := ⟨c.edges.head hne_c, List.head_mem hne_c⟩
  have _ : Nonempty G.Dart := by
    induction e₀ using Sym2.ind with | _ a b => exact ⟨⟨(a, b), Walk.adj_of_mem_edges c he₀⟩⟩
  -- Dual Cycle Separation on walkEdgeParity c
  have hparity_eq : ∀ e : G.edgeSet, walkEdgeParity c e.val = 1 ↔ e.val ∈ c.edges := by
    have hnodup_val : ∀ {x y : V} (p : G.Walk x y), p.edges.Nodup →
        ∀ e : Sym2 V, walkEdgeParity p e = if e ∈ p.edges then 1 else 0 := by
      intro x y p
      induction p with
      | nil => intro _ e; simp [walkEdgeParity_nil]
      | @cons a b d hab q ih =>
        intro hnd e
        rw [Walk.edges_cons, List.nodup_cons] at hnd
        rw [walkEdgeParity_cons, ih hnd.2 e]
        by_cases h : e = s(a, b)
        · subst h; simp [hnd.1]
        · simp [h]
    intro e
    rw [hnodup_val c hcyc.edges_nodup e.val]
    by_cases hmem : e.val ∈ c.edges <;> simp [hmem]
  obtain ⟨U, hU⟩ := hM.exists_faceSet_boundary_eq hconn (vertexBoundaryMap_walkEdgeParity c)
  -- Darts outside c.support preserve U-membership under both paDartSymm and M.rot
  let S : Set V := {v : V | v ∉ c.support}
  have hU_edge : ∀ d : G.Dart, d.edge ∉ c.edges → (M.faceOf d ∈ U ↔ M.faceOf d.symm ∈ U) := by
    intro d hnot
    have h0 := (hU d).not.mp (fun h ↦ hnot ((hparity_eq ⟨d.edge, d.edge_mem⟩).mp h))
    tauto
  have hU_rot : ∀ d : G.Dart, d.fst ∈ S → (M.faceOf (M.rot d) ∈ U ↔ M.faceOf d ∈ U) := by
    intro d hdS
    rw [M.faceOf_rot_symm]
    exact (hU_edge d (fun h ↦ hdS (Walk.fst_mem_support_of_mem_edges c h))).symm
  have hU_S_const : ∀ d₁ d₂ : G.Dart, d₁.fst ∈ S → d₂.fst ∈ S →
      (M.faceOf d₁ ∈ U ↔ M.faceOf d₂ ∈ U) := by
    -- Walk in G.induce S!
    have hsame_fst : ∀ a b : G.Dart, a.fst ∈ S → a.fst = b.fst →
        (M.faceOf a ∈ U ↔ M.faceOf b ∈ U) := by
      intro a b ha hab
      obtain ⟨z, rfl⟩ := M.sameCycle_rot hab
      clear hab
      induction z using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [show ((k : ℤ) + 1) = 1 + (k : ℤ) by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        have hf : ((M.rot ^ (k : ℤ)) a).fst ∈ S := by rw [M.fst_rot_zpow]; exact ha
        exact ih.trans (hU_rot _ hf).symm
      | pred k ih =>
        rw [show (-(k : ℤ) - 1) = -1 + -(k : ℤ) by ring, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply]
        have hf : (M.rot⁻¹ ((M.rot ^ (-(k : ℤ))) a)).fst ∈ S := by
          rw [M.fst_rot_inv, M.fst_rot_zpow]; exact ha
        have hstep := hU_rot (M.rot⁻¹ ((M.rot ^ (-(k : ℤ))) a)) hf
        rw [show M.rot (M.rot⁻¹ ((M.rot ^ (-(k : ℤ))) a)) = (M.rot ^ (-(k : ℤ))) a from
          Equiv.apply_symm_apply M.rot _] at hstep
        exact ih.trans hstep
    intro d₁ d₂ h1 h2
    obtain ⟨p⟩ := hSconn ⟨d₁.fst, h1⟩ ⟨d₂.fst, h2⟩
    suffices ∀ {x y : S} (q : (G.induce S).Walk x y) (a b : G.Dart),
        a.fst = x.val → b.fst = y.val → (M.faceOf a ∈ U ↔ M.faceOf b ∈ U) from this p d₁ d₂ rfl rfl
    intro x y q
    induction q with
    | @nil x => intro a b ha hb; exact hsame_fst a b (ha.symm ▸ x.property) (ha.trans hb.symm)
    | @cons x z y hadj q ih =>
      intro a b ha hb
      let dxz : G.Dart := ⟨(x.val, z.val), hadj⟩
      have h1' := hsame_fst a dxz (ha.symm ▸ x.property) ha
      have h2' := hU_edge dxz (fun h ↦ x.property (Walk.fst_mem_support_of_mem_edges c h))
      have h3' := ih dxz.symm b rfl hb
      exact h1'.trans (h2'.trans h3')
  -- Pick a dart dS with dS.fst ∈ S; replace U by U or Uᶜ so that dS.faceOf ∉ U'!
  obtain ⟨w₀, hw₀S⟩ := hSconn.nonempty
  obtain ⟨p₀⟩ := hconn w₀ u
  have hdS_ex : ∃ dS : G.Dart, dS.fst ∈ S := by
    cases p₀ with
    | nil => exact (hw₀S (Walk.start_mem_support c)).elim
    | cons hadj _ => exact ⟨⟨(w₀, _), hadj⟩, hw₀S⟩
  obtain ⟨dS, hdS⟩ := hdS_ex
  let U' : Set M.Face := if M.faceOf dS ∈ U then Uᶜ else U
  have hU'_bd : ∀ d : G.Dart, d.edge ∈ c.edges ↔ (M.faceOf d ∈ U' ↔ M.faceOf d.symm ∉ U') := by
    intro d
    rw [← hparity_eq ⟨d.edge, d.edge_mem⟩, hU d]
    by_cases h : M.faceOf dS ∈ U <;> simp [U', h]; tauto
  have hU'_not_S : ∀ d : G.Dart, d.fst ∈ S → M.faceOf d ∉ U' := by
    intro d hd
    have hEq := hU_S_const d dS hd hdS
    by_cases h : M.faceOf dS ∈ U <;> simp [U', h, hEq]
  -- Pick a face f ∈ U' (exists since e₀ ∈ c.edges)!
  have hf_ex : ∃ df : G.Dart, M.faceOf df ∈ U' := by
    induction e₀ using Sym2.ind with | _ a b =>
    let dab : G.Dart := ⟨(a, b), Walk.adj_of_mem_edges c he₀⟩
    have hiff := (hU'_bd dab).mp he₀
    by_cases h : M.faceOf dab ∈ U'
    · exact ⟨dab, h⟩
    · exact ⟨dab.symm, by tauto⟩
  obtain ⟨df, hdfU⟩ := hf_ex
  -- Every vertex of M.faceCycle df lies in c.support!
  have hsub_e : ∀ e ∈ (M.faceCycle df).edges, e ∈ c.edges := by
    intro e he
    rw [mem_faceCycle_edges_iff] at he
    obtain ⟨d', hd'f, rfl⟩ := he
    have hx : d'.fst ∈ c.support := by
      by_contra hxn
      exact hU'_not_S d' hxn (hd'f.symm ▸ hdfU)
    have hy : d'.snd ∈ c.support := by
      by_contra hyn
      have hfp : M.faceOf (M.facePerm d') = M.faceOf df :=
        (M.faceOf_facePerm d').trans hd'f
      exact hU'_not_S (M.facePerm d') (by rw [M.fst_facePerm]; exact hyn) (hfp.symm ▸ hdfU)
    exact hind d'.fst hx d'.snd hy d'.adj
  have heq_e := cycle_edges_eq_of_subset (hM.isCycle_faceCycle h2 (by omega) df) hcyc hsub_e
  refine ⟨M.faceOf df, fun e ↦ ?_⟩
  rw [← heq_e e, mem_faceCycle_edges_iff]

/-- **Whitney's Uniqueness Theorem**: any two spherical rotation maps on a finite 3-connected
simple graph are equal up to global orientation reversal (`M₂ = M₁ ∨ M₂ = M₁.reverse`). -/
theorem IsSpherical.eq_or_eq_reverse_of_threeConnected [Finite V] {M₁ M₂ : RotationMap G}
    (h3 : G.IsVertexConnected 3) (hM₁ : M₁.IsSpherical) (hM₂ : M₂.IsSpherical) :
    M₂ = M₁ ∨ M₂ = M₁.reverse := by
  have hconn : G.Connected := h3.connected (by decide)
  have h2 : G.IsVertexConnected 2 := isVertexConnected_two_of_three h3
  have h4 : 4 ≤ Nat.card V := h3.four_le_natCard_of_three
  -- Get a base dart d₀
  have hd0_ex : Nonempty G.Dart := by
    obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨w₁, _, _, hw₁, _⟩ := exists_two_neighbors_of_twoConnected h2 (by omega) v₀
    exact ⟨⟨(v₀, w₁), hw₁⟩⟩
  obtain ⟨d₀⟩ := hd0_ex
  -- Both M₁ and M₂ have the exact same set of unoriented facial edge-sets (= peripheral cycles)
  have hmatch_face : ∀ (A B : RotationMap G), A.IsSpherical → B.IsSpherical →
      ∀ d : G.Dart, ∃ fB : B.Face, ∀ e : Sym2 V,
        A.edgeInFace (A.faceOf d) e ↔ B.edgeInFace fB e := by
    intro A B hA hB d
    obtain ⟨fB, hfB⟩ := hB.exists_face_eq_of_isPeripheralCycle h3
      (hA.isPeripheralCycle_faceCycle h3 d)
    exact ⟨fB, fun e ↦ (A.mem_faceCycle_edges_iff d e).symm.trans (hfB e)⟩
  -- Rigidity: agreeing on the edge-set of d₀'s face forces B = A
  have hrigid : ∀ (A B : RotationMap G), A.IsSpherical → B.IsSpherical →
      (∀ e : Sym2 V, A.edgeInFace (A.faceOf d₀) e ↔ B.edgeInFace (B.faceOf d₀) e) →
      B = A := by
    intro A B hA hB h0
    -- Property P(d) : A.faceOf d and B.faceOf d have the exact same edge-set
    let P : G.Dart → Prop := fun d ↦
      ∀ e : Sym2 V, A.edgeInFace (A.faceOf d) e ↔ B.edgeInFace (B.faceOf d) e
    -- 1. If P(d) holds, then B.facePerm d = A.facePerm d!
    have hstep_eq : ∀ {d : G.Dart}, P d → B.facePerm d = A.facePerm d := by
      intro d hPd
      have he_in_B : B.edgeInFace (B.faceOf d) (A.facePerm d).edge :=
        (hPd _).mp ⟨A.facePerm d, A.faceOf_facePerm d, rfl⟩
      obtain ⟨dB, hdBf, hdBe⟩ := he_in_B
      rcases (dart_edge_eq_iff dB (A.facePerm d)).mp hdBe with hEq | hEq
      · -- dB = A.facePerm d has fst = d.snd = (B.facePerm d).fst, and lies in B.faceOf d!
        exact hB.not_sameCycle_facePerm_of_twoConnected h2
          ((B.fst_facePerm d).trans ((A.fst_facePerm d).symm.trans (congrArg (·.fst) hEq.symm)))
          (B.faceOf_eq_iff.mp ((B.faceOf_facePerm d).trans hdBf.symm)) |>.trans hEq
      · -- dB = (A.facePerm d).symm has snd = d.snd = (B.facePerm d).fst!
        -- So B.facePerm dB = d.symm? Wait: B.facePerm dB has fst = d.snd = (B.facePerm d).fst!
        have hfpB : B.facePerm dB = B.facePerm d :=
          hB.not_sameCycle_facePerm_of_twoConnected h2
            ((B.fst_facePerm dB).trans ((congrArg (·.snd) hEq).trans
              ((A.fst_facePerm d).trans (B.fst_facePerm d).symm)))
            (B.faceOf_eq_iff.mp ((B.faceOf_facePerm dB).trans
              (hdBf.trans (B.faceOf_facePerm d).symm)))
        have hdB_eq : dB = d := B.facePerm.injective hfpB
        exfalso
        have : A.facePerm d = d.symm := by rw [← Dart.symm_symm (A.facePerm d), ← hEq, hdB_eq]
        exact hA.not_sameCycle_facePerm_symm_of_twoConnected h2 (by omega) d
          (this ▸ ⟨1, by simp⟩)
    -- 2. P is preserved by A.facePerm!
    have hP_face : ∀ {d : G.Dart}, P d → P (A.facePerm d) := by
      intro d hPd e
      rw [A.faceOf_facePerm, ← hstep_eq hPd, B.faceOf_facePerm]
      exact hPd e
    -- 3. P is preserved by paDartSymm G (d ↦ d.symm)!
    have hP_symm : ∀ {d : G.Dart}, P d → P d.symm := by
      intro d hPd
      obtain ⟨fB, hfB⟩ := hmatch_face A B hA hB d.symm
      -- Since d.edge ∈ E(fB), either fB = B.faceOf d or fB = B.faceOf d.symm!
      have hde_B : B.edgeInFace fB d.edge := (hfB d.edge).mp ⟨d.symm, rfl, Dart.edge_symm d⟩
      obtain ⟨d', hd'f, hd'e⟩ := hde_B
      rcases (dart_edge_eq_iff d' d).mp hd'e with hd' | hd'
      · -- fB = B.faceOf d! Then E(A.faceOf d.symm) = E(B.faceOf d) = E(A.faceOf d), impossible!
        exfalso
        rw [hd'] at hd'f
        have hsame : ∀ e, A.edgeInFace (A.faceOf d.symm) e ↔ A.edgeInFace (A.faceOf d) e :=
          fun e ↦ (hfB e).trans (hd'f.symm ▸ (hPd e).symm)
        -- Then A.faceOf d.symm and A.faceOf d share all ≥ 3 vertices of A.faceCycle d!
        have hfne : A.faceOf d.symm ≠ A.faceOf d := fun hEq ↦
          hA.not_sameCycle_facePerm_symm_of_twoConnected h2 (by omega) d
            (A.faceOf_eq_iff.mp hEq.symm)
        have hin : ∀ v, A.inFace (A.faceOf d) v → A.inFace (A.faceOf d.symm) v := by
          rintro v ⟨a, haf, rfl⟩
          exact (A.inFace_of_edgeInFace ((hsame a.edge).mpr ⟨a, haf, rfl⟩)).1
        let d1 := A.facePerm d
        let d2 := A.facePerm d1
        have hlen : 3 ≤ (A.faceCycle d).length :=
          (hA.isCycle_faceCycle h2 (by omega) d).three_le_length
        have hne01 : d.fst ≠ d1.fst := by rw [A.fst_facePerm]; exact d.fst_ne_snd
        have hne12 : d1.fst ≠ d2.fst := by rw [A.fst_facePerm d1]; exact d1.fst_ne_snd
        have hne02 : d.fst ≠ d2.fst := by
          intro hEq
          have hdd : d = d2 :=
            hA.not_sameCycle_facePerm_of_twoConnected h2 hEq ⟨2, by simp [d1, d2, sq]⟩
          have hper2 : Function.IsPeriodicPt (A.facePerm : G.Dart → G.Dart) 2 d := by
            simpa [Function.IsPeriodicPt, Function.IsFixedPt, d1, d2] using hdd.symm
          have hle2 : Function.minimalPeriod A.facePerm d ≤ 2 :=
            Nat.le_of_dvd (by omega) (Function.IsPeriodicPt.minimalPeriod_dvd hper2)
          rw [faceCycle_length] at hlen; omega
        have hinter := hA.faces_inter_of_threeConnected h3 hfne hne01
          (hin _ ⟨d, rfl, rfl⟩) ⟨d, rfl, rfl⟩
          (hin _ ⟨d1, A.faceOf_facePerm d, rfl⟩) ⟨d1, A.faceOf_facePerm d, rfl⟩
        rcases hinter.2.2 d2.fst
            (hin _ ⟨d2, (A.faceOf_facePerm d1).trans (A.faceOf_facePerm d), rfl⟩)
            ⟨d2, (A.faceOf_facePerm d1).trans (A.faceOf_facePerm d), rfl⟩ with h1 | h2'
        · exact hne02 h1.symm
        · exact hne12 h2'.symm
      · -- fB = B.faceOf d.symm!
        rw [hd'] at hd'f
        intro e
        rw [hd'f]
        exact hfB e
    -- 4. P is preserved by A.facePerm⁻¹ as well (since V is finite, A.facePerm⁻¹ = A.facePerm^k)!
    have hP_face_inv : ∀ {d : G.Dart}, P d → P (A.facePerm⁻¹ d) := by
      intro d hPd
      let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
      have hper : d ∈ Function.periodicPts (A.facePerm : G.Dart → G.Dart) :=
        A.facePerm.injective.mem_periodicPts d
      let m := Function.minimalPeriod (A.facePerm : G.Dart → G.Dart) d
      have hmpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper
      have hm : (A.facePerm^[m]) d = d := Function.isPeriodicPt_minimalPeriod A.facePerm d
      have hinv_eq : A.facePerm⁻¹ d = (A.facePerm^[m - 1]) d := by
        apply A.facePerm.injective
        rw [show A.facePerm (A.facePerm⁻¹ d) = d from Equiv.apply_symm_apply A.facePerm d,
          ← Function.iterate_succ_apply' (A.facePerm : G.Dart → G.Dart) (m - 1) d,
          show (m - 1).succ = m by omega, hm]
      rw [hinv_eq]
      have hiter : ∀ k : ℕ, P ((A.facePerm^[k]) d) := by
        intro k
        induction k with
        | zero => exact hPd
        | succ k ih => rw [Function.iterate_succ_apply']; exact hP_face ih
      exact hiter (m - 1)
    -- 5. By transitivity of ⟨A.facePerm, paDartSymm G⟩, P holds for ALL d : G.Dart!
    have hPall : ∀ d : G.Dart, P d := by
      let Hpres : Subgroup (Equiv.Perm G.Dart) :=
        { carrier := {k | ∀ x : G.Dart, P x ↔ P (k x)}
          one_mem' := fun _ ↦ Iff.rfl
          mul_mem' := fun {k₁ k₂} h₁ h₂ x ↦ (h₂ x).trans (h₁ (k₂ x))
          inv_mem' := fun {k} hk x ↦ by
            have := hk (k⁻¹ x)
            simp at this
            exact this.symm }
      have hsub_H :
          Subgroup.closure ({A.facePerm, paDartSymm G} : Set (Equiv.Perm G.Dart)) ≤ Hpres := by
        rw [Subgroup.closure_le]
        rintro k (rfl | rfl)
        · intro x
          refine ⟨hP_face, fun h ↦ ?_⟩
          simpa using hP_face_inv h
        · intro x
          refine ⟨hP_symm, fun h ↦ ?_⟩
          simpa [paDartSymm_apply] using hP_symm h
      intro d
      have horb := (A.mem_orbit_closure_iff_reachable (d₁ := d₀) (d₂ := d)).mpr
        (hconn d₀.fst d.fst)
      rw [A.closure_rot_symm_eq_closure_facePerm_symm] at horb
      obtain ⟨⟨g, hg⟩, rfl⟩ := horb
      exact (hsub_H hg d₀).mp h0
    -- 6. Therefore B.facePerm = A.facePerm, hence B.rot = A.rot, so B = A!
    have hfp_eq : B.facePerm = A.facePerm := by ext d : 1; exact hstep_eq (hPall d)
    ext : 1
    rw [B.rot_eq_facePerm_mul_symm, A.rot_eq_facePerm_mul_symm, hfp_eq]
  -- Apply hrigid to either (M₁, M₂) or (M₁, M₂.reverse)!
  obtain ⟨f₂, hf₂⟩ := hmatch_face M₁ M₂ hM₁ hM₂ d₀
  have hd0_in_f2 : M₂.edgeInFace f₂ d₀.edge := (hf₂ d₀.edge).mp ⟨d₀, rfl, rfl⟩
  obtain ⟨d', hd'f, hd'e⟩ := hd0_in_f2
  rcases (dart_edge_eq_iff d' d₀).mp hd'e with rfl | rfl
  · left
    exact hrigid M₁ M₂ hM₁ hM₂ (fun e ↦ hd'f ▸ hf₂ e)
  · right
    have hrev_eq : M₂.reverse = M₁ := hrigid M₁ M₂.reverse hM₁ hM₂.reverse fun e ↦ by
      rw [M₂.edgeInFace_reverse_faceOf_symm d₀ e, hd'f]
      exact hf₂ e
    rw [← M₂.reverse_reverse, hrev_eq]

end RotationMap

end PeripheralAndWhitney

end SimpleGraph
