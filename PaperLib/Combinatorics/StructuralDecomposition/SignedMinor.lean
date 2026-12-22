/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.GraphicSum
public import PaperLib.Combinatorics.StructuralDecomposition.WhitneyUniqueness

/-!
# Signed Binary Coextensions, Switching, Balancedness, and Minor Operations

This module develops the signed-graph / binary-coextension engine for Case B of Tutte's
excluded-minor theorem for graphic matroids (Gerards 1989):

1. **Signed Binary Coextension (`Matroid.signedCoext`)**: binary cycle-space isomorphism, signed
   coextension of a finite-edge multigraph `G` with edge signature `sig : Set β`, and the
   representation theorem for binary single-element coextensions of cycle matroids.
2. **Switching Invariance and Balancedness**: vertex/cut switching invariance of `signedCoext` and
   characterization of balanced signatures via even cycles and vertex cuts.
3. **Minor Operations**: edge deletion (`signedCoext_delete_some`) and non-loop edge contraction
   (`contractEdge`, `contractEdge_cycleMatroid`, `signedCoext_contract_some_of_notMem`,
   `signedCoext_contract_some_of_mem`) on `signedCoext`.
-/

@[expose] public section

open Set Function Submodule
open scoped Graph Matroid symmDiff

namespace Matroid

/-! ### 1. Binary Cycle-Space Isomorphism and Signed Coextensions -/

section SignedCoext

variable {α β γ : Type*}

/-- A nonzero element of `ZMod 2` equals `1`. -/
lemma zmod2_ne_zero_iff {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by revert x; decide

/-- Multiplying `x : ZMod 2` by a `{0, 1}` indicator selects `x` or `0`. -/
lemma zmod2_mul_ite {x : ZMod 2} (p : Prop) [Decidable p] :
    x * (if p then (1 : ZMod 2) else 0) = if p then x else 0 := by split_ifs <;> simp

private lemma sum_ite_dec_eq {ι : Type*} [Fintype ι] {p : ι → Prop}
    (d₁ d₂ : DecidablePred p) (f : ι → ZMod 2) :
    (∑ i : ι, @ite _ (p i) (d₁ i) (f i) 0) = ∑ i : ι, @ite _ (p i) (d₂ i) (f i) 0 :=
  Finset.sum_congr rfl fun i _ ↦ by by_cases h : p i <;> simp [h]

private lemma zmod2_linearMap_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2) (u : ι → ZMod 2) :
    Φ u = ∑ i : ι, u i * Φ (Pi.single i 1) := by
  have hdecomp : ∑ i : ι, u i • Pi.single i (1 : ZMod 2) = u := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_lhs => rw [← hdecomp]
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ map_smul Φ _ _

private lemma linearMap_extend_zmod2 {ι : Type*}
    {W : Submodule (ZMod 2) (ι → ZMod 2)} (φ : ↥W →ₗ[ZMod 2] ZMod 2) :
    ∃ Φ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2, ∀ x : ↥W, Φ x.val = φ x := by
  obtain ⟨U, hWU⟩ := W.exists_isCompl
  refine ⟨φ.comp (W.projectionOnto U hWU), fun x ↦ ?_⟩
  simp [Submodule.projectionOnto_apply_left]

private lemma graphIncVec_eq_zero_of_not_mem_vertexSet {G : Graph α β} {e : β} {v : α}
    (hv : v ∉ V(G)) : graphIncVec G e v = 0 := by
  by_cases he : e ∈ E(G)
  · obtain ⟨u, w, huw⟩ := G.exists_isLink_of_mem_edgeSet he
    rw [graphIncVec_of_isLink huw v]
    have hvu : v ≠ u := fun h ↦ hv (h ▸ huw.left_mem)
    have hvw : v ≠ w := fun h ↦ hv (h ▸ huw.right_mem)
    simp [hvu, hvw]
  · exact graphIncVec_of_notMem he v

/-- The incidence vector entry `graphIncVec G e v` equals `1` iff `e` is a non-loop edge incident
to `v`. -/
lemma graphIncVec_eq_one_iff {G : Graph α β} {e : β} {v : α} :
    graphIncVec G e v = 1 ↔ G.Inc e v ∧ ¬ G.IsLoopAt e v := by
  classical
  by_cases he : e ∈ E(G)
  · obtain ⟨u, w, huw⟩ := G.exists_isLink_of_mem_edgeSet he
    rw [graphIncVec_of_isLink huw v]
    by_cases huw_eq : u = w
    · subst huw_eq
      have h0 : ((if v = u then (1 : ZMod 2) else 0) + if v = u then 1 else 0) = 0 := by
        split_ifs <;> decide
      rw [h0]
      exact iff_of_false (by decide) fun ⟨hi, hnl⟩ ↦
        (hi.eq_or_eq_of_isLink huw).elim (fun h ↦ hnl (h ▸ huw)) (fun h ↦ hnl (h ▸ huw))
    · have hnl : ¬ G.IsLoopAt e v := fun hl ↦
        huw_eq (((huw.left_eq_or_eq hl).elim id id).trans
          ((huw.symm.left_eq_or_eq hl).elim id id).symm)
      by_cases hvu : v = u
      · subst hvu; simp [huw_eq, hnl, huw.inc_left]
      · by_cases hvw : v = w
        · subst hvw; simp [hvu, hnl, huw.inc_right]
        · simp only [hvu, hvw, ↓reduceIte, add_zero, hnl, not_false_eq_true, and_true]
          exact iff_of_false (by decide) fun hi ↦ (hi.eq_or_eq_of_isLink huw).elim hvu hvw
  · rw [graphIncVec_of_notMem he v]
    exact iff_of_false (by decide) fun ⟨hi, _⟩ ↦ he hi.edge_mem


/-- Congruence lemma for `ofBinaryCycleSpace` along an equality of ground sets. -/
lemma ofBinaryCycleSpace_congr {E₁ E₂ : Set α} (hEq : E₁ = E₂)
    (Z₁ : Submodule (ZMod 2) (E₁ → ZMod 2)) (Z₂ : Submodule (ZMod 2) (E₂ → ZMod 2))
    (hZ : ∀ z : E₁ → ZMod 2, z ∈ Z₁ ↔ (fun x : E₂ ↦ z ⟨x.val, hEq ▸ x.property⟩) ∈ Z₂) :
    ofBinaryCycleSpace E₁ Z₁ = ofBinaryCycleSpace E₂ Z₂ := by
  subst hEq; exact congr_arg (ofBinaryCycleSpace E₁) (Submodule.ext hZ)

/-- The cycle matroid of a finite-edge graph is finite. -/
instance finite_cycleMatroid (G : Graph α β) [Finite E(G)] : G.cycleMatroid.Finite :=
  ⟨by rw [Graph.cycleMatroid_ground]; exact Set.toFinite E(G)⟩

/-- The ground set of `G.cycleMatroid` is finite whenever `E(G)` is finite. -/
instance finite_cycleMatroid_ground (G : Graph α β) [Finite E(G)] : Finite G.cycleMatroid.E :=
  (finite_cycleMatroid G).ground_finite.to_subtype

/-- Every cycle matroid of a finite-edge graph is binary (representable over `ZMod 2`). -/
lemma cycleMatroid_isBinary (G : Graph α β) [Finite E(G)] : G.cycleMatroid.IsBinary :=
  cycleMatroid_eq_vectorMatroid_zmod_two G ▸
    vectorMatroid_isRepresentableOver (ZMod 2) (graphIncVec G) E(G)

/-- Two finite binary matroids whose ground sets are in bijection preserving binary cycle spaces
are isomorphic. -/
noncomputable def isoOfBinaryCycleSpaceEquiv {M : Matroid α} {N : Matroid β}
    [M.Finite] [N.Finite] (hM : M.IsBinary) (hN : N.IsBinary) (e : M.E ≃ N.E)
    (hZ : ∀ z : M.E → ZMod 2,
      z ∈ M.binaryCycleSpace ↔ (fun y : N.E ↦ z (e.symm y)) ∈ N.binaryCycleSpace) :
    M.Iso N :=
  Iso.ofForallIndep e fun I ↦ by
    have : Finite M.E := M.ground_finite.to_subtype
    have : Finite N.E := N.ground_finite.to_subtype
    have hMI := congr_arg (fun K : Matroid α ↦ K.Indep ((↑) '' I))
      (ofBinaryCycleSpace_binaryCycleSpace_eq hM)
    have hNI := congr_arg (fun K : Matroid β ↦ K.Indep ((↑) '' (e '' I)))
      (ofBinaryCycleSpace_binaryCycleSpace_eq hN)
    rw [← hMI, ← hNI, ofBinaryCycleSpace_indep_iff, ofBinaryCycleSpace_indep_iff,
      and_iff_right (Subtype.coe_image_subset M.E I),
      and_iff_right (Subtype.coe_image_subset N.E (e '' I))]
    constructor
    · intro hM' w hw hsupp
      let z : M.E → ZMod 2 := fun x ↦ w (e x)
      have hz_eq : (fun y : N.E ↦ z (e.symm y)) = w := funext fun y ↦ by simp [z]
      have hz0 := hM' z ((hZ z).mpr (hz_eq.symm ▸ hw)) fun x hx ↦ by
        obtain ⟨y, ⟨x', hx'I, rfl⟩, hyEq⟩ := hsupp (e x) hx
        exact ⟨x, (e.injective (Subtype.ext hyEq).symm) ▸ hx'I, rfl⟩
      ext y; simpa [z] using congr_fun hz0 (e.symm y)
    · intro hN' z hz hsupp
      have hw0 := hN' (fun y ↦ z (e.symm y)) ((hZ z).mp hz) fun y hy ↦ by
        obtain ⟨x, hxI, hxEq⟩ := hsupp (e.symm y) hy
        exact ⟨y, ⟨x, hxI, (by rw [← e.apply_symm_apply y, Subtype.ext hxEq] : y = e x).symm⟩, rfl⟩
      ext x; simpa using congr_fun hw0 (e x)

private lemma mem_binaryCycleSpace_indicator_of_isCircuit {M : Matroid α} [M.Finite]
    (hM : M.IsBinary) {C : Set α} [DecidablePred (· ∈ C)] (hC : M.IsCircuit C) :
    (fun e : M.E ↦ if e.val ∈ C then (1 : ZMod 2) else 0) ∈ M.binaryCycleSpace := by
  have : Finite M.E := M.ground_finite.to_subtype
  have hdep : ¬ (ofBinaryCycleSpace M.E M.binaryCycleSpace).Indep C := by
    rw [ofBinaryCycleSpace_binaryCycleSpace_eq hM]; exact hC.not_indep
  rw [ofBinaryCycleSpace_indep_iff, and_iff_right hC.subset_ground] at hdep
  push Not at hdep
  obtain ⟨w, hw, hsupp, hwne⟩ := hdep
  have hw_eq : w = fun e : M.E ↦ if e.val ∈ C then (1 : ZMod 2) else 0 := funext fun e ↦ by
    by_cases he : e.val ∈ C
    · have hwe : w e ≠ 0 := fun h0 ↦ by
        have hind : (ofBinaryCycleSpace M.E M.binaryCycleSpace).Indep (C \ {e.val}) := by
          rw [ofBinaryCycleSpace_binaryCycleSpace_eq hM]; exact hC.sdiff_singleton_indep he
        exact hwne ((ofBinaryCycleSpace_indep_iff.mp hind).2 w hw fun f hf ↦
          ⟨hsupp f hf, fun hfe ↦ hf (by rwa [show f = e from Subtype.ext hfe])⟩)
      simp only [he, ↓reduceIte, zmod2_ne_zero_iff.mp hwe]
    · simp only [he, ↓reduceIte]; exact by_contra fun hn ↦ he (hsupp e hn)
  exact hw_eq ▸ hw

private lemma mem_binaryCycleSpace_induction {M : Matroid α} [M.Finite] (hM : M.IsBinary)
    {P : (M.E → ZMod 2) → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hcirc : ∀ (C : Set α) [DecidablePred (· ∈ C)], M.IsCircuit C →
      P (fun e : M.E ↦ if e.val ∈ C then 1 else 0)) :
    ∀ z ∈ M.binaryCycleSpace, P z := by
  classical
  have : Finite M.E := M.ground_finite.to_subtype
  let _ : Fintype M.E := Fintype.ofFinite M.E
  suffices h : ∀ n : ℕ, ∀ z ∈ M.binaryCycleSpace,
      (Finset.univ.filter fun e : M.E ↦ z e ≠ 0).card = n → P z from fun z hz ↦ h _ z hz rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz hcard
    by_cases hz0 : z = 0
    · exact hz0 ▸ h0
    · let supp : Set α := {x | ∃ hx : x ∈ M.E, z ⟨x, hx⟩ ≠ 0}
      have hsuppE : supp ⊆ M.E := fun _ h ↦ h.1
      have hdep : M.Dep supp := by
        rw [dep_iff, and_iff_left hsuppE, ← ofBinaryCycleSpace_binaryCycleSpace_eq hM,
          ofBinaryCycleSpace_indep_iff, and_iff_right hsuppE]
        push Not; exact ⟨z, hz, fun e he ↦ ⟨e.property, he⟩, hz0⟩
      obtain ⟨C, hCsub, hC⟩ := hdep.exists_isCircuit_subset
      let zC : M.E → ZMod 2 := fun e ↦ if e.val ∈ C then 1 else 0
      have hzC_mem : zC ∈ M.binaryCycleSpace := mem_binaryCycleSpace_indicator_of_isCircuit hM hC
      have hlt : (Finset.univ.filter fun e : M.E ↦ (z + zC) e ≠ 0).card < n := by
        rw [← hcard]
        refine Finset.card_lt_card ⟨fun e he ↦ ?_, fun hsub ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at he ⊢
          intro hze
          by_cases heC : e.val ∈ C
          · exact (hCsub heC).2 hze
          · exact he (by simp [zC, hze, heC])
        · obtain ⟨x, hxC⟩ := hC.nonempty
          have hx_out := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨x, hC.subset_ground hxC⟩,
            (hCsub hxC).2⟩)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, zC, hxC,
            ↓reduceIte, zmod2_ne_zero_iff.mp (hCsub hxC).2] at hx_out
          exact hx_out (by decide)
      have hz_eq : (z + zC) + zC = z := funext fun e ↦ by
        simp only [Pi.add_apply]; generalize zC e = a; generalize z e = b
        revert a b; decide
      rw [← hz_eq]
      exact hadd _ _ (ih _ hlt (z + zC) (M.binaryCycleSpace.add_mem hz hzC_mem) rfl) (hcirc C hC)

/-- Ground set `insert none (some '' E(G))` of the signed binary coextension of a multigraph `G`. -/
def signedCoextGround (G : Graph α β) : Set (Option β) := insert none (some '' E(G))

/-- Unfolded definition of `Matroid.signedCoextGround`. -/
theorem signedCoextGround_def (G : Graph α β) :
    signedCoextGround G = insert none (some '' E(G)) := rfl

/-- Every edge of `G.cycleMatroid` embeds via `some` into `signedCoextGround G`. -/
lemma mem_signedCoextGround_some {G : Graph α β} (e : G.cycleMatroid.E) :
    some e.val ∈ signedCoextGround G :=
  mem_insert_of_mem none ⟨e.val, by rw [← Graph.cycleMatroid_ground]; exact e.property, rfl⟩

/-- The binary cycle space of the signed coextension of `G` with edge signature `sig`: vectors
`z` on `signedCoextGround G` whose restriction to `E(G)` lies in `G.cycleMatroid.binaryCycleSpace`
and whose `none`-coordinate equals the `ZMod 2`-sum of `z (some e)` over `e ∈ sig ∩ E(G)`. -/
noncomputable def signedCoextSpace (G : Graph α β) [Finite E(G)] (sig : Set β) :
    Submodule (ZMod 2) (signedCoextGround G → ZMod 2) := by
  classical
  have : Finite G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground]; infer_instance
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  exact
    { carrier := {z |
        (fun e : G.cycleMatroid.E ↦ z ⟨some e.val, mem_signedCoextGround_some e⟩) ∈
          G.cycleMatroid.binaryCycleSpace ∧
        z ⟨none, mem_insert _ _⟩ =
          ∑ e : G.cycleMatroid.E, if e.val ∈ sig then
            z ⟨some e.val, mem_signedCoextGround_some e⟩ else 0}
      add_mem' := fun {x y} hx hy ↦ by
        refine ⟨G.cycleMatroid.binaryCycleSpace.add_mem hx.1 hy.1, ?_⟩
        simp only [Pi.add_apply, hx.2, hy.2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      zero_mem' := ⟨G.cycleMatroid.binaryCycleSpace.zero_mem, by simp⟩
      smul_mem' := fun c {x} hx ↦ by
        refine ⟨G.cycleMatroid.binaryCycleSpace.smul_mem c hx.1, ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, hx.2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp }

/-- Membership characterization of `Matroid.signedCoextSpace` for any `Fintype G.cycleMatroid.E`
instance. -/
theorem mem_signedCoextSpace_iff (G : Graph α β) [Finite E(G)] [Fintype G.cycleMatroid.E]
    (sig : Set β) [DecidablePred (· ∈ sig)] {z : signedCoextGround G → ZMod 2} :
    z ∈ signedCoextSpace G sig ↔
      (fun e : G.cycleMatroid.E ↦ z ⟨some e.val, mem_signedCoextGround_some e⟩) ∈
        G.cycleMatroid.binaryCycleSpace ∧
      z ⟨none, mem_insert _ _⟩ =
        ∑ e : G.cycleMatroid.E, if e.val ∈ sig then
          z ⟨some e.val, mem_signedCoextGround_some e⟩ else 0 := by
  classical
  change _ ∧ z ⟨none, mem_insert _ _⟩ =
    @Finset.sum G.cycleMatroid.E (ZMod 2) _ (@Finset.univ G.cycleMatroid.E (Fintype.ofFinite _)) _ ↔
      _
  rw [Subsingleton.elim (Fintype.ofFinite G.cycleMatroid.E) ‹Fintype G.cycleMatroid.E›]
  refine and_congr_right fun _ ↦ iff_of_eq (congr_arg (z ⟨none, mem_insert _ _⟩ = ·) ?_)
  exact sum_ite_dec_eq (p := fun e : G.cycleMatroid.E ↦ e.val ∈ sig) _ _ _

/-- The **signed binary coextension** `signedCoext G sig` of a finite-edge multigraph `G` with edge
signature `sig : Set β`, on ground set `insert none (some '' E(G))`. -/
noncomputable def signedCoext (G : Graph α β) [Finite E(G)] (sig : Set β) : Matroid (Option β) :=
  ofBinaryCycleSpace (signedCoextGround G) (signedCoextSpace G sig)

/-- The ground set of `signedCoext G sig` is `signedCoextGround G`. -/
@[simp] theorem signedCoext_ground (G : Graph α β) [Finite E(G)] (sig : Set β) :
    (signedCoext G sig).E = signedCoextGround G := ofBinaryCycleSpace_ground _ _

/-- `signedCoext G sig` is a finite matroid whenever `E(G)` is finite. -/
instance signedCoext_finite (G : Graph α β) [Finite E(G)] (sig : Set β) :
    (signedCoext G sig).Finite := ⟨((Set.toFinite E(G)).image some).insert none⟩

/-- Every signed binary coextension `signedCoext G sig` is binary. -/
theorem signedCoext_isBinary (G : Graph α β) [Finite E(G)] (sig : Set β) :
    (signedCoext G sig).IsBinary := isBinary_ofBinaryCycleSpace _ _

/-- The canonical binary cycle space of `signedCoext G sig` is `signedCoextSpace G sig`. -/
theorem signedCoext_binaryCycleSpace (G : Graph α β) [Finite E(G)] (sig : Set β) :
    (signedCoext G sig).binaryCycleSpace = signedCoextSpace G sig :=
  binaryCycleSpace_eq_of_ofBinaryCycleSpace_eq rfl

/-- Contracting the coextension element `none` from `signedCoext G sig` yields a matroid isomorphic
to `G.cycleMatroid`. -/
theorem signedCoext_contract_none (G : Graph α β) [Finite E(G)] (sig : Set β) :
    ((signedCoext G sig) ／ {none}).IsIso G.cycleMatroid := by
  classical
  have : Finite G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground]; infer_instance
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  have hGfin : G.cycleMatroid.Finite := ⟨Set.toFinite _⟩
  have hE : ((signedCoext G sig) ／ {none}).E = some '' E(G) := by
    rw [contract_ground, signedCoext_ground, signedCoextGround_def]
    ext x; simp only [mem_sdiff, mem_insert_iff, mem_image, mem_singleton_iff]
    exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne,
      fun ⟨e, he, hEq⟩ ↦ ⟨Or.inr ⟨e, he, hEq⟩, by simp [← hEq]⟩⟩
  let eqv : ((signedCoext G sig) ／ {none}).E ≃ G.cycleMatroid.E :=
    { toFun := fun ⟨x, hx⟩ ↦
        match x, hx with
        | none, hx => ((by
            rw [hE] at hx
            obtain ⟨e, -, hEq⟩ := hx; exact Option.some_ne_none e hEq : False)).elim
        | some e, hx => ⟨e, by
            rw [hE] at hx
            obtain ⟨e', he', hEq⟩ := hx
            rw [Graph.cycleMatroid_ground]; exact Option.some.inj hEq ▸ he'⟩
      invFun := fun e ↦
        ⟨some e.val, hE ▸ ⟨e.val, by rw [← Graph.cycleMatroid_ground]; exact e.property, rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        cases x with
        | none =>
          rw [hE] at hx
          obtain ⟨e, -, hEq⟩ := hx; exact (Option.some_ne_none e hEq).elim
        | some e => rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  refine ⟨isoOfBinaryCycleSpaceEquiv ((signedCoext_isBinary G sig).contract {none})
    (cycleMatroid_eq_vectorMatroid_zmod_two G ▸
      vectorMatroid_isRepresentableOver (ZMod 2) (graphIncVec G) E(G)) eqv fun z ↦ ?_⟩
  rw [mem_contract_binaryCycleSpace_iff (signedCoext_isBinary G sig) {none},
    signedCoext_binaryCycleSpace]
  constructor
  · rintro ⟨w, hw, hweq⟩
    have hfun : (fun y : G.cycleMatroid.E ↦ z (eqv.symm y)) =
        fun e : G.cycleMatroid.E ↦ w ⟨some e.val, mem_signedCoextGround_some e⟩ :=
      funext fun y ↦ (hweq (eqv.symm y)).symm
    exact hfun ▸ ((mem_signedCoextSpace_iff G sig).mp hw).1
  · intro hz
    let w : signedCoextGround G → ZMod 2 := fun ⟨x, hx⟩ ↦
      match x, hx with
      | none, _ => ∑ e : G.cycleMatroid.E, if e.val ∈ sig then z (eqv.symm e) else 0
      | some e, hx => z ⟨some e, by
          rw [signedCoextGround_def] at hx
          exact hE ▸ hx.resolve_left (Option.some_ne_none e)⟩
    refine ⟨w, (mem_signedCoextSpace_iff G sig).mpr ⟨?_, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    · exact hz
    · simp only [w]; exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> rfl
    · cases x with
      | none =>
        rw [hE] at hx
        obtain ⟨e, -, hEq⟩ := hx; exact (Option.some_ne_none e hEq).elim
      | some e => rfl

/-- **Binary coextension representation theorem**: every finite binary matroid `M` having a
non-loop element `e₀ ∈ M.E` whose contraction `M ／ {e₀}` equals `G.cycleMatroid` is isomorphic to
`signedCoext G sig` for some edge signature `sig : Set β`. -/
theorem exists_signedCoext_iso_of_contract_eq_cycleMatroid {M : Matroid β} [M.Finite]
    (hbin : M.IsBinary) {e₀ : β} (he₀ : e₀ ∈ M.E) (hnl : ¬ M.IsLoop e₀)
    {G : Graph α β} [Finite E(G)] (hC : M ／ {e₀} = G.cycleMatroid) :
    ∃ sig : Set β, M.IsIso (signedCoext G sig) := by
  classical
  have : Finite M.E := M.ground_finite.to_subtype
  have : Finite G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground]; infer_instance
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  have hCE : (M ／ {e₀}).E = E(G) := by rw [hC, Graph.cycleMatroid_ground]
  have he₀_not_EG : e₀ ∉ E(G) := by rw [← hCE, contract_ground]; exact fun h ↦ h.2 rfl
  have hME_eq : M.E = insert e₀ E(G) := by
    rw [← hCE, contract_ground, insert_sdiff_singleton, insert_eq_of_mem he₀]
  let _ : Fintype (M ／ {e₀}).E := (M ／ {e₀}).ground_finite.fintype
  let res : ↥M.binaryCycleSpace →ₗ[ZMod 2] ↥(M ／ {e₀}).binaryCycleSpace :=
    { toFun := fun w ↦ ⟨fun e ↦ w.val ⟨e.val, e.property.1⟩,
        (mem_contract_binaryCycleSpace_iff hbin {e₀}).mpr ⟨w.val, w.property, fun _ ↦ rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hres_surj : Surjective res := fun u ↦ by
    obtain ⟨w, hw, hweq⟩ := (mem_contract_binaryCycleSpace_iff hbin {e₀}).mp u.property
    exact ⟨⟨w, hw⟩, Subtype.ext (funext hweq)⟩
  have hres_inj : Injective res := fun w₁ w₂ hEq ↦ by
    have hdiff : ∀ e : M.E, e.val ≠ e₀ → (w₁.val - w₂.val) e = 0 := fun e he ↦ by
      have h1 : w₁.val ⟨e.val, e.property⟩ = w₂.val ⟨e.val, e.property⟩ :=
        congr_fun (congr_arg Subtype.val hEq) ⟨e.val, e.property, he⟩
      exact sub_eq_zero.mpr h1
    have hind : (ofBinaryCycleSpace M.E M.binaryCycleSpace).Indep {e₀} := by
      rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin, indep_singleton]; exact ⟨hnl, he₀⟩
    exact Subtype.ext (sub_eq_zero.mp ((ofBinaryCycleSpace_indep_iff.mp hind).2 (w₁.val - w₂.val)
      (M.binaryCycleSpace.sub_mem w₁.property w₂.property) fun e he ↦ by_contra fun hne ↦ he
          (hdiff e hne)))
  let eRes : ↥M.binaryCycleSpace ≃ₗ[ZMod 2] ↥(M ／ {e₀}).binaryCycleSpace :=
    LinearEquiv.ofBijective res ⟨hres_inj, hres_surj⟩
  let φ₀ : ↥(M ／ {e₀}).binaryCycleSpace →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u ↦ (eRes.symm u).val ⟨e₀, he₀⟩
      map_add' := fun _ _ ↦ by rw [map_add]; rfl
      map_smul' := fun _ _ ↦ by rw [map_smul]; rfl }
  obtain ⟨Φ, hΦ⟩ := linearMap_extend_zmod2 φ₀
  let sig : Set β := {e | ∃ he : e ∈ (M ／ {e₀}).E, Φ (Pi.single ⟨e, he⟩ 1) = 1}
  have hΦ_sum : ∀ u : (M ／ {e₀}).E → ZMod 2,
      Φ u = ∑ e : (M ／ {e₀}).E, if e.val ∈ sig then u e else 0 := fun u ↦ by
    rw [zmod2_linearMap_eq_sum Φ u]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h1 : Φ (Pi.single e 1) = 1
    · rw [h1]; simp [show e.val ∈ sig from ⟨e.property, h1⟩]
    · have h0 : Φ (Pi.single e 1) = 0 := by_contra fun hn ↦ h1 (zmod2_ne_zero_iff.mp hn)
      rw [h0]; simp [show e.val ∉ sig from fun ⟨_, h⟩ ↦ h1 h]
  let f : M.E → (signedCoext G sig).E := fun x ↦
    if hx : x.val = e₀ then ⟨none, mem_insert _ _⟩
    else ⟨some x.val, mem_insert_of_mem none ⟨x.val, hCE ▸ ⟨x.property, hx⟩, rfl⟩⟩
  let g : (signedCoext G sig).E → M.E := fun ⟨y, hy⟩ ↦
    match y, hy with
    | none, _ => ⟨e₀, he₀⟩
    | some e, hy => ⟨e, by
        rw [signedCoext_ground, signedCoextGround_def] at hy
        obtain ⟨e', he', h2⟩ := hy.resolve_left (Option.some_ne_none e)
        exact hME_eq ▸ mem_insert_of_mem e₀ (Option.some.inj h2 ▸ he')⟩
  let eqv : M.E ≃ (signedCoext G sig).E :=
    { toFun := f
      invFun := g
      left_inv := fun x ↦ by
        apply Subtype.ext
        by_cases hx : x.val = e₀
        · simp only [f, hx, ↓reduceDIte, g]
        · simp only [f, hx, ↓reduceDIte, g]
      right_inv := fun ⟨y, hy⟩ ↦ by
        apply Subtype.ext
        cases y with
        | none => simp [f, g]
        | some e =>
          rw [signedCoext_ground, signedCoextGround_def] at hy
          obtain ⟨e', he', h2⟩ := hy.resolve_left (Option.some_ne_none e)
          have hne : e ≠ e₀ := fun h ↦ he₀_not_EG (h ▸ Option.some.inj h2 ▸ he')
          simp [f, g, hne] }
  refine ⟨sig, ⟨isoOfBinaryCycleSpaceEquiv hbin (signedCoext_isBinary G sig) eqv fun z ↦ ?_⟩⟩
  rw [signedCoext_binaryCycleSpace]
  change z ∈ M.binaryCycleSpace ↔
    (fun y : signedCoextGround G ↦ z (eqv.symm ⟨y.val, y.property⟩)) ∈ signedCoextSpace G sig
  rw [mem_signedCoextSpace_iff]
  have hsum_eq : (∑ e : G.cycleMatroid.E, if e.val ∈ sig then
      z (eqv.symm ⟨some e.val, mem_signedCoextGround_some e⟩) else 0) =
      ∑ e : (M ／ {e₀}).E, if e.val ∈ sig then z ⟨e.val, e.property.1⟩ else 0 :=
    Finset.sum_bij (fun e _ ↦ ⟨e.val, hC.symm ▸ e.property⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun e _ ↦ ⟨⟨e.val, hC ▸ e.property⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      fun e _ ↦ by rfl
  have hsubE : G.cycleMatroid.E ⊆ M.E := fun x hx ↦ by
    have hx' : x ∈ (M ／ {e₀}).E := by rw [hC]; exact hx
    exact hx'.1
  have hmem_iff : (fun e : G.cycleMatroid.E ↦
      z (eqv.symm ⟨some e.val, mem_signedCoextGround_some e⟩)) ∈ G.cycleMatroid.binaryCycleSpace ↔
      (fun e : (M ／ {e₀}).E ↦ z ⟨e.val, e.property.1⟩) ∈ (M ／ {e₀}).binaryCycleSpace := by
    have hfun : (fun e : G.cycleMatroid.E ↦
        z (eqv.symm ⟨some e.val, mem_signedCoextGround_some e⟩)) =
        fun e : G.cycleMatroid.E ↦ z ⟨e.val, hsubE e.property⟩ := funext fun e ↦ rfl
    rw [hfun]
    have hgen : ∀ (N : Matroid β) (hN : M ／ {e₀} = N) (hs : N.E ⊆ M.E),
        (fun e : N.E ↦ z ⟨e.val, hs e.property⟩) ∈ N.binaryCycleSpace ↔
        (fun e : (M ／ {e₀}).E ↦ z ⟨e.val, e.property.1⟩) ∈ (M ／ {e₀}).binaryCycleSpace := by
      rintro N rfl _; rfl
    exact hgen G.cycleMatroid hC hsubE
  rw [hmem_iff, hsum_eq]
  change z ∈ M.binaryCycleSpace ↔
    (fun e : (M ／ {e₀}).E ↦ z ⟨e.val, e.property.1⟩) ∈ (M ／ {e₀}).binaryCycleSpace ∧
    z ⟨e₀, he₀⟩ = ∑ e : (M ／ {e₀}).E, if e.val ∈ sig then z ⟨e.val, e.property.1⟩ else 0
  constructor
  · intro hz
    refine ⟨(res ⟨z, hz⟩).property, ?_⟩
    rw [← hΦ_sum]
    have hres_eq : (fun e : (M ／ {e₀}).E ↦ z ⟨e.val, e.property.1⟩) = (res ⟨z, hz⟩).val := rfl
    rw [hres_eq, hΦ (res ⟨z, hz⟩)]
    change z ⟨e₀, he₀⟩ = (eRes.symm (eRes ⟨z, hz⟩)).val ⟨e₀, he₀⟩
    rw [eRes.symm_apply_apply]
  · rintro ⟨hu, hz0⟩
    let w := eRes.symm ⟨fun e ↦ z ⟨e.val, e.property.1⟩, hu⟩
    have hw_eq : w.val = z := funext fun x ↦ by
      by_cases hx : x.val = e₀
      · rw [show x = ⟨e₀, he₀⟩ from Subtype.ext hx, hz0, ← hΦ_sum,
          hΦ ⟨fun e ↦ z ⟨e.val, e.property.1⟩, hu⟩]; rfl
      · exact congr_fun (congr_arg Subtype.val (eRes.apply_symm_apply
          ⟨fun e ↦ z ⟨e.val, e.property.1⟩, hu⟩)) ⟨x.val, x.property, hx⟩
    exact hw_eq ▸ w.property

end SignedCoext

/-! ### 2. Switching Invariance and Balancedness -/

section SwitchingBalanced

variable {α β : Type*}

/-- A signature `sig : Set β` is *balanced* on a finite-edge multigraph `G` if every binary cycle
of `G` has even `sig`-weight. -/
def IsBalanced (G : Graph α β) [Finite E(G)] (sig : Set β) : Prop := by
  classical
  have : Finite G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground]; infer_instance
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  exact ∀ z : G.cycleMatroid.E → ZMod 2, z ∈ G.cycleMatroid.binaryCycleSpace →
    (∑ e : G.cycleMatroid.E, if e.val ∈ sig then z e else 0) = 0

/-- Characterization of `Matroid.IsBalanced` for any `Fintype G.cycleMatroid.E` instance. -/
theorem isBalanced_iff (G : Graph α β) [Finite E(G)] [Fintype G.cycleMatroid.E] (sig : Set β)
    [DecidablePred (· ∈ sig)] :
    IsBalanced G sig ↔ ∀ z ∈ G.cycleMatroid.binaryCycleSpace,
      (∑ e : G.cycleMatroid.E, if e.val ∈ sig then z e else 0) = 0 := by
  classical
  change (∀ z ∈ G.cycleMatroid.binaryCycleSpace,
    @Finset.sum G.cycleMatroid.E (ZMod 2) _ (@Finset.univ G.cycleMatroid.E (Fintype.ofFinite _)) _ =
      0) ↔ _
  rw [Subsingleton.elim (Fintype.ofFinite G.cycleMatroid.E) ‹Fintype G.cycleMatroid.E›]
  refine forall₂_congr fun z _ ↦ iff_of_eq (congr_arg (· = 0) ?_)
  exact sum_ite_dec_eq (p := fun e : G.cycleMatroid.E ↦ e.val ∈ sig) _ _ _

private lemma ncard_inter_zmod2_eq_sum {G : Graph α β} [Fintype G.cycleMatroid.E] {C : Set β}
    (hCE : C ⊆ G.cycleMatroid.E) (sig : Set β) [DecidablePred (· ∈ sig)] [DecidablePred (· ∈ C)] :
    ((C ∩ sig).ncard : ZMod 2) =
      ∑ e : G.cycleMatroid.E, if e.val ∈ sig then (if e.val ∈ C then
          (1 : ZMod 2) else 0) else 0 := by
  classical
  have hfin : (C ∩ sig).Finite :=
    (Set.toFinite G.cycleMatroid.E).subset (inter_subset_left.trans hCE)
  rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one]
  have hfilt : ∑ e : G.cycleMatroid.E,
        (if e.val ∈ sig then (if e.val ∈ C then (1 : ZMod 2) else 0) else 0) =
      ∑ e ∈ Finset.univ.filter (fun e : G.cycleMatroid.E ↦ e.val ∈ C ∧
          e.val ∈ sig), (1 : ZMod 2) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ ↦ by
      by_cases h1 : e.val ∈ sig <;> by_cases h2 : e.val ∈ C <;> simp [h1, h2]
  rw [hfilt]
  exact Finset.sum_bij (fun e he ↦ ⟨e, hCE (hfin.mem_toFinset.mp he).1⟩)
    (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfin.mem_toFinset.mp he⟩)
    (fun _ _ _ _ h ↦ Subtype.mk.inj h)
    (fun e he ↦ ⟨e.val, hfin.mem_toFinset.mpr (Finset.mem_filter.mp he).2, Subtype.ext rfl⟩)
    fun _ _ ↦ rfl

private lemma natCast_zmod2_eq_zero_iff_even (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- **Cycle characterization of balancedness**: a signature `sig` is balanced on a finite-edge
multigraph `G` if and only if every cycle of `G` contains an even number of edges from `sig`. -/
theorem isBalanced_iff_forall_cycle_even (G : Graph α β) [Finite E(G)] (sig : Set β) :
    IsBalanced G sig ↔
      ∀ (v : α), v ∈ V(G) → ∀ (p : G.Walk v v), p.IsCycle →
        Even {e | e ∈ p.edges ∧ e ∈ sig}.ncard := by
  classical
  have : Finite G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground]; infer_instance
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  have hGfin : G.cycleMatroid.Finite := ⟨Set.toFinite _⟩
  have hGbin : G.cycleMatroid.IsBinary :=
    cycleMatroid_eq_vectorMatroid_zmod_two G ▸
      vectorMatroid_isRepresentableOver (ZMod 2) (graphIncVec G) E(G)
  rw [isBalanced_iff]
  constructor
  · intro hbal v hv p hp
    have hC : G.cycleMatroid.IsCircuit {e | e ∈ p.edges} :=
      G.cycleMatroid_isCircuit_iff.mpr ⟨v, hv, p, hp, rfl⟩
    rw [← natCast_zmod2_eq_zero_iff_even,
      show {e | e ∈ p.edges ∧ e ∈ sig} = {e | e ∈ p.edges} ∩ sig from rfl,
      ncard_inter_zmod2_eq_sum hC.subset_ground sig]
    exact hbal _ (mem_binaryCycleSpace_indicator_of_isCircuit hGbin hC)
  · intro heven z hz
    refine mem_binaryCycleSpace_induction hGbin
      (P := fun w ↦ (∑ e : G.cycleMatroid.E, if e.val ∈ sig then w e else 0) = 0)
      (by simp)
      (fun x y hx hy ↦ by
        have hsplit : (∑ e : G.cycleMatroid.E, if e.val ∈ sig then (x + y) e else 0) =
            (∑ e : G.cycleMatroid.E, if e.val ∈ sig then x e else 0) +
            (∑ e : G.cycleMatroid.E, if e.val ∈ sig then y e else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            simp only [Pi.add_apply]; split_ifs <;> simp
        rw [hsplit, hx, hy, add_zero])
      (fun C _ hC ↦ ?_) z hz
    obtain ⟨v, hv, p, hp, rfl⟩ := G.cycleMatroid_isCircuit_iff.mp hC
    rw [← ncard_inter_zmod2_eq_sum hC.subset_ground sig, natCast_zmod2_eq_zero_iff_even]
    exact heven v hv p hp

/-- Switching a signature `sig` at a single vertex `v`: flips the sign of every non-loop edge
incident to `v`. -/
def switchVertex (G : Graph α β) (sig : Set β) (v : α) : Set β :=
  sig ∆ {e ∈ E(G) | graphIncVec G e v = 1}

/-- Switching a signature `sig` across a vertex subset `U`: flips the sign of every edge in
`G.edgeCut U`. -/
def switchSet (G : Graph α β) (sig : Set β) (U : Set α) : Set β :=
  sig ∆ G.edgeCut U

/-- Membership characterization for `switchSet`. -/
theorem mem_switchSet_iff (G : Graph α β) (sig : Set β) (U : Set α) (e : β) :
    e ∈ switchSet G sig U ↔ e ∈ sig ∆ G.edgeCut U := Iff.rfl

private lemma edgeCut_singleton_eq_graphIncVec_one (G : Graph α β) (v : α) :
    G.edgeCut {v} = {e ∈ E(G) | graphIncVec G e v = 1} := by
  ext e
  simp only [Graph.mem_edgeCut_iff, mem_singleton_iff, mem_sep_iff, graphIncVec_eq_one_iff]
  constructor
  · rintro ⟨x, y, hxy, rfl, hne⟩
    refine ⟨hxy.edge_mem, hxy.inc_left, fun hl ↦ hne ?_⟩
    exact (hxy.symm.left_eq_or_eq hl).elim id id
  · rintro ⟨_, ⟨w, hvw⟩, hnl⟩
    exact ⟨v, w, hvw, rfl, fun h ↦ hnl (h ▸ hvw)⟩

/-- Switching at a single vertex `v` is the special case of `switchSet` for `{v}`. -/
theorem switchVertex_eq_switchSet (G : Graph α β) (sig : Set β) (v : α) :
    switchVertex G sig v = switchSet G sig {v} := by
  rw [switchVertex, switchSet, edgeCut_singleton_eq_graphIncVec_one]

private lemma edgeCut_indicator_eq_sum_graphIncVec (G : Graph α β) {W : Set α} (hW : W.Finite)
    (hact : ∀ e ∈ E(G), ∀ v : α, G.Inc e v → v ∈ W) (U : Set α) {e : β} (he : e ∈ E(G)) :
    (by classical exact if e ∈ G.edgeCut U then (1 : ZMod 2) else 0) =
      ∑ v ∈ (hW.subset (inter_subset_right : U ∩ W ⊆ W)).toFinset, graphIncVec G e v := by
  classical
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  set S := (hW.subset (inter_subset_right : U ∩ W ⊆ W)).toFinset
  have h1 : ∀ z ∈ W, ∑ v ∈ S, (if v = z then (1 : ZMod 2) else 0) = if z ∈ U then 1 else 0 :=
    fun z hzW ↦ by rw [Finset.sum_ite_eq']; simp [S, hzW]
  simp_rw [graphIncVec_of_isLink hxy]
  rw [Finset.sum_add_distrib, h1 x (hact e he x hxy.inc_left), h1 y (hact e he y hxy.inc_right)]
  have hcut_iff : e ∈ G.edgeCut U ↔ (x ∈ U ↔ y ∉ U) := by
    rw [Graph.mem_edgeCut_iff]
    constructor
    · rintro ⟨a, b, hab, haU, hbU⟩
      rcases hab.eq_and_eq_or_eq_and_eq hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact iff_of_true haU hbU
      · exact iff_of_false hbU (not_not.mpr haU)
    · intro hiff
      by_cases hxU : x ∈ U
      · exact ⟨x, y, hxy, hxU, hiff.mp hxU⟩
      · exact ⟨y, x, hxy.symm, by_contra fun hyU ↦ hxU (hiff.mpr hyU), hxU⟩
  by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
  · simp only [hcut_iff, hxU, hyU, not_true_eq_false, iff_false, ↓reduceIte]; decide
  · simp [hcut_iff, hxU, hyU]
  · simp [hcut_iff, hxU, hyU]
  · simp [hcut_iff, hxU, hyU]

private lemma sum_edgeCut_eq_zero_of_mem_binaryCycleSpace (G : Graph α β)
    [Fintype G.cycleMatroid.E] (U : Set α) [DecidablePred (· ∈ G.edgeCut U)]
    {z : G.cycleMatroid.E → ZMod 2} (hz : z ∈ G.cycleMatroid.binaryCycleSpace) :
    (∑ e : G.cycleMatroid.E, if e.val ∈ G.edgeCut U then z e else 0) = 0 := by
  classical
  let W : Set α := {v ∈ V(G) | ∃ e ∈ E(G), G.Inc e v}
  have hWfin : W.Finite := by
    have : Finite E(G) := by rw [← Graph.cycleMatroid_ground]; infer_instance
    choose x y hxy using fun e : E(G) ↦ G.exists_isLink_of_mem_edgeSet e.property
    exact (finite_iUnion fun e : E(G) ↦ (finite_singleton (y e)).insert (x e)).subset
      fun v ⟨_, e, heG, hv⟩ ↦
        mem_iUnion.mpr ⟨⟨e, heG⟩, by simpa using hv.eq_or_eq_of_isLink (hxy ⟨e, heG⟩)⟩
  have hdeg := (mem_cycleMatroid_binaryCycleSpace_iff G).mp hz
  calc
    ∑ e : G.cycleMatroid.E, (if e.val ∈ G.edgeCut U then z e else 0)
      = ∑ e : G.cycleMatroid.E, z e *
          (∑ v ∈ (hWfin.subset (inter_subset_right : U ∩ W ⊆ W)).toFinset,
            graphIncVec G e.val v) :=
        Finset.sum_congr rfl fun e _ ↦ by
          have heG : e.val ∈ E(G) := by rw [← Graph.cycleMatroid_ground]; exact e.property
          rw [← edgeCut_indicator_eq_sum_graphIncVec G hWfin
            (fun _ he _ hv ↦ ⟨hv.vertex_mem, _, he, hv⟩) U heG, zmod2_mul_ite]
          by_cases h : e.val ∈ G.edgeCut U <;> simp [h]
    _ = ∑ v ∈ (hWfin.subset (inter_subset_right : U ∩ W ⊆ W)).toFinset,
          ∑ e : G.cycleMatroid.E, z e * graphIncVec G e.val v := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ _v ∈ (hWfin.subset (inter_subset_right : U ∩ W ⊆ W)).toFinset, 0 :=
        Finset.sum_congr rfl fun v _ ↦ hdeg v
    _ = 0 := Finset.sum_const_zero

private lemma sum_symmDiff_edgeCut_eq (G : Graph α β) [Fintype G.cycleMatroid.E] (sig : Set β)
    (U : Set α) [DecidablePred (· ∈ switchSet G sig U)] [DecidablePred (· ∈ sig)]
    {z : G.cycleMatroid.E → ZMod 2} (hz : z ∈ G.cycleMatroid.binaryCycleSpace) :
    (∑ e : G.cycleMatroid.E, if e.val ∈ switchSet G sig U then z e else 0) =
    (∑ e : G.cycleMatroid.E, if e.val ∈ sig then z e else 0) := by
  classical
  have hadd : ∀ e : G.cycleMatroid.E,
      (if e.val ∈ switchSet G sig U then z e else 0) =
      (if e.val ∈ sig then z e else 0) + (if e.val ∈ G.edgeCut U then z e else 0) := fun e ↦ by
    have hsd : e.val ∈ switchSet G sig U ↔ (e.val ∈ sig ↔ e.val ∉ G.edgeCut U) := by
      simp only [switchSet, mem_symmDiff]; tauto
    by_cases h1 : e.val ∈ sig <;> by_cases h2 : e.val ∈ G.edgeCut U <;> simp only [hsd, h1, h2,
      not_true_eq_false, not_false_eq_true, iff_false, iff_true, ↓reduceIte, add_zero, zero_add]
    generalize z e = a; revert a; decide
  simp_rw [hadd]
  rw [Finset.sum_add_distrib, sum_edgeCut_eq_zero_of_mem_binaryCycleSpace G U hz, add_zero]

/-- **Cut switching invariance**: switching a signature `sig` across any vertex cut `G.edgeCut U`
does not change `signedCoext G sig`. -/
theorem signedCoext_switchSet (G : Graph α β) [Finite E(G)] (sig : Set β) (U : Set α) :
    signedCoext G (switchSet G sig U) = signedCoext G sig := by
  classical
  have : Finite G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground]; infer_instance
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  refine congr_arg (ofBinaryCycleSpace (signedCoextGround G)) (Submodule.ext fun z ↦ ?_)
  rw [mem_signedCoextSpace_iff, mem_signedCoextSpace_iff]
  exact and_congr_right fun hz ↦ by rw [sum_symmDiff_edgeCut_eq G sig U hz]

/-- **Vertex switching invariance**: switching a signature `sig` at any vertex `v` does not change
`signedCoext G sig`. -/
theorem signedCoext_switchVertex (G : Graph α β) [Finite E(G)] (sig : Set β) (v : α) :
    signedCoext G (switchVertex G sig v) = signedCoext G sig := by
  rw [switchVertex_eq_switchSet, signedCoext_switchSet]

/-- Switching across a vertex subset preserves balancedness. -/
theorem isBalanced_switchSet_iff (G : Graph α β) [Finite E(G)] (sig : Set β) (U : Set α) :
    IsBalanced G (switchSet G sig U) ↔ IsBalanced G sig := by
  classical
  have : Finite G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground]; infer_instance
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  rw [isBalanced_iff, isBalanced_iff]
  exact forall₂_congr fun z hz ↦ by rw [sum_symmDiff_edgeCut_eq G sig U hz]

/-- Switching at a single vertex preserves balancedness. -/
theorem isBalanced_switchVertex_iff (G : Graph α β) [Finite E(G)] (sig : Set β) (v : α) :
    IsBalanced G (switchVertex G sig v) ↔ IsBalanced G sig := by
  rw [switchVertex_eq_switchSet, isBalanced_switchSet_iff]

/-- **Balancedness as a vertex cut**: on a finite graph `G`, `sig` is balanced if and only if
`sig ∩ E(G) = G.edgeCut U` for some vertex subset `U ⊆ V(G)`. -/
theorem isBalanced_iff_exists_edgeCut (G : Graph α β) [Finite V(G)] [Finite E(G)] (sig : Set β) :
    IsBalanced G sig ↔ ∃ U ⊆ V(G), sig ∩ E(G) = G.edgeCut U := by
  classical
  have : Finite G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground]; infer_instance
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  rw [isBalanced_iff]
  constructor
  · intro hbal
    let A : (G.cycleMatroid.E → ZMod 2) →ₗ[ZMod 2] (V(G) → ZMod 2) :=
      { toFun := fun z v ↦ ∑ e : G.cycleMatroid.E, z e * graphIncVec G e.val v.val
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_assoc, ← Finset.mul_sum] }
    have hkerA : LinearMap.ker A = G.cycleMatroid.binaryCycleSpace := by
      ext z
      rw [LinearMap.mem_ker, mem_cycleMatroid_binaryCycleSpace_iff G, funext_iff]
      refine ⟨fun h v ↦ ?_, fun h v ↦ h v.val⟩
      by_cases hv : v ∈ V(G)
      · exact h ⟨v, hv⟩
      · exact Finset.sum_eq_zero fun e _ ↦ by
          rw [graphIncVec_eq_zero_of_not_mem_vertexSet hv, mul_zero]
    let L : (G.cycleMatroid.E → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun z ↦ ∑ e : G.cycleMatroid.E, if e.val ∈ sig then z e else 0
        map_add' := fun _ _ ↦ by
          simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
        map_smul' := fun _ _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp }
    have hker_le : LinearMap.ker A ≤ LinearMap.ker L := fun z hz ↦ hbal z (hkerA ▸ hz)
    let φ₀ : ↥(LinearMap.range A) →ₗ[ZMod 2] ZMod 2 :=
      (Submodule.liftQ (LinearMap.ker A) L hker_le).comp A.quotKerEquivRange.symm.toLinearMap
    obtain ⟨Φ, hΦ⟩ := linearMap_extend_zmod2 φ₀
    have hΦA : ∀ z, Φ (A z) = L z := fun z ↦ by
      rw [hΦ ⟨A z, ⟨z, rfl⟩⟩]
      change Submodule.liftQ (LinearMap.ker A) L hker_le
        (A.quotKerEquivRange.symm ⟨A z, ⟨z, rfl⟩⟩) = L z
      have hq : A.quotKerEquivRange.symm ⟨A z, ⟨z, rfl⟩⟩ = Submodule.Quotient.mk z :=
        A.quotKerEquivRange.injective (by
          rw [LinearEquiv.apply_symm_apply]; rfl)
      rw [hq]; rfl
    let U : Set α := {v | ∃ hv : v ∈ V(G), Φ (Pi.single ⟨v, hv⟩ 1) = 1}
    refine ⟨U, fun _ h ↦ h.1, ?_⟩
    ext e
    simp only [mem_inter_iff]
    by_cases he : e ∈ E(G)
    · have heM : e ∈ G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground]; exact he
      have hL : L (Pi.single (⟨e, heM⟩ : G.cycleMatroid.E) (1 : ZMod 2)) =
          if e ∈ sig then 1 else 0 := by
        change ∑ f : G.cycleMatroid.E,
          (if f.val ∈ sig then Pi.single (⟨e, heM⟩ : G.cycleMatroid.E) (1 : ZMod 2) f else 0) = _
        rw [Finset.sum_eq_single (⟨e, heM⟩ : G.cycleMatroid.E)
          (fun f _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
      have hA : A (Pi.single (⟨e, heM⟩ : G.cycleMatroid.E) (1 : ZMod 2)) =
          fun v : V(G) ↦ graphIncVec G e v.val := funext fun v ↦ by
        change ∑ f : G.cycleMatroid.E,
          (Pi.single (⟨e, heM⟩ : G.cycleMatroid.E) (1 : ZMod 2) : G.cycleMatroid.E → ZMod 2) f *
            graphIncVec G f.val v.val = _
        rw [Finset.sum_eq_single (⟨e, heM⟩ : G.cycleMatroid.E)
          (fun f _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
      have hΦe : Φ (fun v : V(G) ↦ graphIncVec G e v.val) =
          if e ∈ G.edgeCut U then 1 else 0 := by
        rw [zmod2_linearMap_eq_sum Φ, edgeCut_indicator_eq_sum_graphIncVec G (Set.toFinite V(G))
          (fun _ _ _ hi ↦ hi.vertex_mem) U he]
        have hstep : ∀ v : V(G), graphIncVec G e v.val * Φ (Pi.single v 1) =
            if v.val ∈ U then graphIncVec G e v.val else 0 := fun v ↦ by
          by_cases h1 : Φ (Pi.single v 1) = 1
          · simp [h1, show v.val ∈ U from ⟨v.property, h1⟩]
          · have h0 : Φ (Pi.single v 1) = 0 := by_contra fun hn ↦ h1 (zmod2_ne_zero_iff.mp hn)
            simp [h0, show v.val ∉ U from fun ⟨_, h⟩ ↦ h1 h]
        simp_rw [hstep]
        rw [← Finset.sum_filter]
        exact Finset.sum_bij (fun v _ ↦ v.val)
          (fun v hv ↦ (Set.Finite.mem_toFinset _).mpr ⟨(Finset.mem_filter.mp hv).2, v.property⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun v hv ↦ let ⟨hvU, hvV⟩ := (Set.Finite.mem_toFinset _).mp hv
            ⟨⟨v, hvV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU⟩, rfl⟩) fun _ _ ↦ rfl
      have hval := hΦA (Pi.single (⟨e, heM⟩ : G.cycleMatroid.E) (1 : ZMod 2))
      rw [hL, hA, hΦe] at hval
      simp only [he, and_true]
      by_cases h1 : e ∈ sig <;> by_cases h2 : e ∈ G.edgeCut U <;> simp [h1, h2] at hval ⊢
    · exact iff_of_false (fun h ↦ he h.2) fun h ↦ he (G.edgeCut_subset_edgeSet h)
  · rintro ⟨U, -, hEq⟩ z hz
    have hterm : ∀ e : G.cycleMatroid.E, (if e.val ∈ sig then z e else 0) =
        if e.val ∈ G.edgeCut U then z e else 0 := fun e ↦ by
      have heG : e.val ∈ E(G) := by rw [← Graph.cycleMatroid_ground]; exact e.property
      have hiff : e.val ∈ sig ↔ e.val ∈ G.edgeCut U := by
        rw [← hEq]; exact ⟨fun h ↦ ⟨h, heG⟩, And.left⟩
      simp only [hiff]
    simp_rw [hterm]
    exact sum_edgeCut_eq_zero_of_mem_binaryCycleSpace G U hz

/-- **Vertex-bipartition characterization of balancedness** on a finite loopless multigraph:
`IsBalanced G sig` iff there exists `U ⊆ V(G)` whose cut equals `sig` on `E(G)`. -/
theorem isBalanced_iff_exists_switch_empty (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (sig : Set β) :
    IsBalanced G sig ↔ ∃ U ⊆ V(G), ∀ e u w, G.IsLink e u w → (e ∈ sig ↔ (u ∈ U ↔ w ∉ U)) := by
  rw [isBalanced_iff_exists_edgeCut]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ ⟨fun hEq e u w huw ↦ ?_, fun h ↦ ?_⟩
  · have hiff : e ∈ sig ↔ e ∈ G.edgeCut U := by
      rw [← hEq]; exact ⟨fun h ↦ ⟨h, huw.edge_mem⟩, And.left⟩
    rw [hiff, Graph.mem_edgeCut_iff]
    refine ⟨fun ⟨a, b, hab, haU, hbU⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hab.eq_and_eq_or_eq_and_eq huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact iff_of_true haU hbU
      · exact iff_of_false hbU (not_not.mpr haU)
    · by_cases huU : u ∈ U
      · exact ⟨u, w, huw, huU, h.mp huU⟩
      · exact ⟨w, u, huw.symm, by_contra fun hwU ↦ huU (h.mpr hwU), huU⟩
  · ext e; simp only [mem_inter_iff, Graph.mem_edgeCut_iff]
    refine ⟨fun ⟨heS, heE⟩ ↦ ?_, fun ⟨u, w, huw, huU, hwU⟩ ↦
      ⟨(h e u w huw).mpr (iff_of_true huU hwU), huw.edge_mem⟩⟩
    obtain ⟨u, w, huw⟩ := G.exists_isLink_of_mem_edgeSet heE
    have hiff := (h e u w huw).mp heS
    by_cases huU : u ∈ U
    · exact ⟨u, w, huw, huU, hiff.mp huU⟩
    · exact ⟨w, u, huw.symm, by_contra fun hwU ↦ huU (hiff.mpr hwU), huU⟩

end SwitchingBalanced

/-! ### 3. Deletion and Contraction on Signed Coextensions -/

section MinorOps

variable {α β : Type*}

/-- Edge deletion preserves finiteness of the edge set. -/
instance finite_edgeSet_deleteEdges (G : Graph α β) [Finite E(G)] (D : Set β) :
    Finite E(G.deleteEdges D) :=
  ((Set.toFinite E(G)).subset (G.deleteEdges_le.edgeSet_mono)).to_subtype

/-- Vertex deletion preserves finiteness of the edge set. -/
instance finite_edgeSet_deleteVerts (G : Graph α β) [Finite E(G)] (X : Set α) :
    Finite E(G.deleteVerts X) :=
  ((Set.toFinite E(G)).subset (G.deleteVerts_le.edgeSet_mono)).to_subtype

/-- Deleting `some '' D` from `signedCoext G sig` equals `signedCoext (G.deleteEdges D) sig`. -/
theorem signedCoext_delete_some (G : Graph α β) [Finite E(G)] (sig D : Set β) :
    (signedCoext G sig) ＼ (some '' D) = signedCoext (G.deleteEdges D) sig := by
  classical
  have hE : ((signedCoext G sig) ＼ (some '' D)).E = signedCoextGround (G.deleteEdges D) := by
    rw [delete_ground, signedCoext_ground, signedCoextGround_def, signedCoextGround_def]
    ext x
    simp only [mem_sdiff, mem_insert_iff, mem_image, Graph.edgeSet_deleteEdges]
    constructor
    · rintro ⟨rfl | ⟨e, he, rfl⟩, hn⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨e, ⟨he, fun heD ↦ hn ⟨e, heD, rfl⟩⟩, rfl⟩
    · rintro (rfl | ⟨e, ⟨he, heD⟩, rfl⟩)
      · exact ⟨Or.inl rfl, fun ⟨_, _, h2⟩ ↦ Option.some_ne_none _ h2⟩
      · exact ⟨Or.inr ⟨e, he, rfl⟩, fun ⟨e', he', h2⟩ ↦ heD (Option.some.inj h2 ▸ he')⟩
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  let _ : Fintype (G.deleteEdges D).cycleMatroid.E := Fintype.ofFinite _
  rw [← ofBinaryCycleSpace_binaryCycleSpace_eq ((signedCoext_isBinary G sig).delete (some '' D))]
  refine ofBinaryCycleSpace_congr hE _ _ fun z ↦ ?_
  rw [mem_delete_binaryCycleSpace_iff (signedCoext_isBinary G sig) (some '' D),
    signedCoext_binaryCycleSpace]
  change (fun e : signedCoextGround G ↦
      if h : e.val ∈ ((signedCoext G sig) ＼ (some '' D)).E then z ⟨e.val, h⟩ else 0) ∈
      signedCoextSpace G sig ↔ _
  rw [mem_signedCoextSpace_iff, mem_signedCoextSpace_iff]
  have h1 : (fun e : G.cycleMatroid.E ↦
        if h : some e.val ∈ ((signedCoext G sig) ＼ (some '' D)).E then z ⟨some e.val, h⟩ else 0) ∈
        G.cycleMatroid.binaryCycleSpace ↔
      (fun e : (G.deleteEdges D).cycleMatroid.E ↦
        z ⟨some e.val, hE ▸ mem_signedCoextGround_some e⟩) ∈
        (G.deleteEdges D).cycleMatroid.binaryCycleSpace := by
    have hgen : ∀ (N : Matroid β) (hN : N = G.cycleMatroid ＼ D),
        (fun e : G.cycleMatroid.E ↦
          if h : some e.val ∈ ((signedCoext G sig) ＼ (some '' D)).E then z ⟨some e.val, h⟩ else 0) ∈
          G.cycleMatroid.binaryCycleSpace ↔
        (fun e : N.E ↦ z ⟨some e.val, hE ▸ mem_insert_of_mem none ⟨e.val, by
          have hm : e.val ∈ E(G) \ D := by
            have h1 : e.val ∈ (G.cycleMatroid ＼ D).E := hN ▸ e.property
            rw [delete_ground, Graph.cycleMatroid_ground] at h1; exact h1
          exact hm, rfl⟩⟩) ∈ N.binaryCycleSpace := by
      rintro _ rfl
      rw [mem_delete_binaryCycleSpace_iff (cycleMatroid_isBinary G) D]
      refine iff_of_eq (congr_arg (· ∈ G.cycleMatroid.binaryCycleSpace) (funext fun e ↦ ?_))
      by_cases he : e.val ∈ (G.cycleMatroid ＼ D).E
      · have hs : some e.val ∈ ((signedCoext G sig) ＼ (some '' D)).E := by
          rw [hE, signedCoextGround_def]
          have h1 : e.val ∈ E(G) \ D :=
            ⟨(Set.ext_iff.mp (Graph.cycleMatroid_ground G) e.val).mp he.1, he.2⟩
          exact mem_insert_of_mem none ⟨e.val, h1, rfl⟩
        simp only [he, hs, ↓reduceDIte]
      · have hs : some e.val ∉ ((signedCoext G sig) ＼ (some '' D)).E := fun h ↦ he <| by
          rw [hE, signedCoextGround_def] at h
          obtain ⟨e', he', hEq⟩ := h.resolve_left (Option.some_ne_none e.val)
          have h1 : e.val ∈ E(G) \ D := Option.some.inj hEq ▸ he'
          exact ⟨(Set.ext_iff.mp (Graph.cycleMatroid_ground G) e.val).mpr h1.1, h1.2⟩
        simp only [he, hs, ↓reduceDIte]
    exact hgen (G.deleteEdges D).cycleMatroid (G.cycleMatroid_deleteEdges D)
  have hnone : none ∈ ((signedCoext G sig) ＼ (some '' D)).E := hE ▸ mem_insert _ _
  have h2 : (∑ e : G.cycleMatroid.E, if e.val ∈ sig then
        (if h : some e.val ∈ ((signedCoext G sig) ＼ (some '' D)).E then z ⟨some e.val, h⟩ else 0)
        else 0) =
      ∑ e : (G.deleteEdges D).cycleMatroid.E, if e.val ∈ sig then
        z ⟨some e.val, hE ▸ mem_signedCoextGround_some e⟩ else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : G.cycleMatroid.E ↦ e.val ∉ D)]
    have hzero : ∑ e ∈ Finset.univ.filter (fun e : G.cycleMatroid.E ↦ ¬ e.val ∉ D),
        (if e.val ∈ sig then (if h : some e.val ∈ ((signedCoext G sig) ＼ (some '' D)).E then
          z ⟨some e.val, h⟩ else 0) else 0) = 0 :=
      Finset.sum_eq_zero fun e he ↦ by
        have hnot : some e.val ∉ ((signedCoext G sig) ＼ (some '' D)).E := fun h ↦
          h.2 ⟨e.val, not_not.mp (Finset.mem_filter.mp he).2, rfl⟩
        simp only [hnot, ↓reduceDIte, ite_self]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun e he ↦ ⟨e.val, by
        rw [Graph.cycleMatroid_ground]
        exact ⟨by rw [← Graph.cycleMatroid_ground]; exact e.property, (Finset.mem_filter.mp he).2⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun e _ ↦ by
        have he' : e.val ∈ E(G) \ D :=
          (Set.ext_iff.mp (Graph.cycleMatroid_ground (G.deleteEdges D)) e.val).mp e.property
        exact ⟨⟨e.val, by rw [Graph.cycleMatroid_ground]; exact he'.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2⟩, Subtype.ext rfl⟩)
      fun e he ↦ by
        have hs : some e.val ∈ ((signedCoext G sig) ＼ (some '' D)).E := by
          rw [hE, signedCoextGround_def]
          exact mem_insert_of_mem none
            ⟨e.val, ⟨by rw [← Graph.cycleMatroid_ground]; exact e.property,
              (Finset.mem_filter.mp he).2⟩, rfl⟩
        simp only [hs, ↓reduceDIte]
  simp only [hnone, ↓reduceDIte, h1, h2]

/-- Deleting any edge set `D` from `G` yields a minor of `signedCoext G sig`. -/
theorem signedCoext_delete_some_isMinor (G : Graph α β) [Finite E(G)] (sig D : Set β) :
    signedCoext (G.deleteEdges D) sig ≤m signedCoext G sig := by
  rw [← signedCoext_delete_some G sig D]; exact ⟨∅, some '' D, by simp⟩

/-- Contraction of an edge `e` (with endpoints `u, v`) in a multigraph `G`: deletes `e` and
identifies vertex `v` with `u`. -/
noncomputable def contractEdge (G : Graph α β) (e : β) (u v : α) : Graph α β := by
  classical exact (G.deleteEdges {e}).map (fun x ↦ if x = v then u else x)

/-- Edge contraction preserves finiteness of the edge set. -/
instance finite_edgeSet_contractEdge (G : Graph α β) [Finite E(G)] (e : β) (u v : α) :
    Finite E(contractEdge G e u v) := by
  classical
  change Finite E((G.deleteEdges {e}).map _)
  exact finite_edgeSet_deleteEdges G {e}

/-- The edge set of `contractEdge G e u v` is `E(G) \ {e}`. -/
@[simp] theorem contractEdge_edgeSet (G : Graph α β) (e : β) (u v : α) :
    E(contractEdge G e u v) = E(G) \ {e} := rfl

/-- For distinct endpoints with `u ∈ V(G)`, the vertex set of `contractEdge G e u v` is
`V(G) \ {v}`. -/
theorem contractEdge_vertexSet (G : Graph α β) {e : β} {u v : α}
    (hu : u ∈ V(G)) (huv : u ≠ v) :
    V(contractEdge G e u v) = V(G) \ {v} := by
  classical
  change (fun x ↦ if x = v then u else x) '' V(G) = V(G) \ {v}
  ext x; simp only [mem_image, mem_sdiff, mem_singleton_iff]
  exact ⟨fun ⟨y, hy, hEq⟩ ↦ by
      subst hEq; by_cases h : y = v
      · simp [h, hu, huv]
      · simp [h, hy],
    fun ⟨hx, hxv⟩ ↦ ⟨x, hx, by simp [hxv]⟩⟩

/-- An edge `f ≠ e` incident to `u` remains incident to `u` after contracting `e` into `u`. -/
theorem contractEdge_inc_left_of_inc_left (G : Graph α β) {e f : β} {u v : α}
    (huv : u ≠ v) (hfe : f ≠ e) (hinc : G.Inc f u) :
    (contractEdge G e u v).Inc f u := by
  classical
  obtain ⟨w, hw⟩ := hinc
  have hdel : (G.deleteEdges {e}).IsLink f u w := ⟨hw, hfe⟩
  have hm := hdel.map (fun x ↦ if x = v then u else x)
  simpa [contractEdge, huv] using hm.inc_left

/-- An edge `f ≠ e` incident to `v` becomes incident to `u` after contracting `e` into `u`. -/
theorem contractEdge_inc_left_of_inc_right (G : Graph α β) {e f : β} {u v : α}
    (hfe : f ≠ e) (hinc : G.Inc f v) :
    (contractEdge G e u v).Inc f u := by
  classical
  obtain ⟨w, hw⟩ := hinc
  have hdel : (G.deleteEdges {e}).IsLink f v w := ⟨hw, hfe⟩
  have hm := hdel.map (fun x ↦ if x = v then u else x)
  simpa [contractEdge] using hm.inc_left

/-- Incidence entry of `contractEdge G e u v` at the eliminated vertex `v` is `0`. -/
lemma graphIncVec_contractEdge_right (G : Graph α β) {e f : β} {u v : α}
    (huv : u ≠ v) (hf : f ∈ E(G) \ {e}) :
    graphIncVec (contractEdge G e u v) f v = 0 := by
  classical
  obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet hf.1
  have hab_del : (G.deleteEdges {e}).IsLink f a b := ⟨hab, hf.2⟩
  let r : α → α := fun y ↦ by classical exact if y = v then u else y
  have hlink : (contractEdge G e u v).IsLink f (r a) (r b) := hab_del.map r
  rw [graphIncVec_of_isLink hlink v]
  have hne : ∀ y : α, v ≠ r y := fun y h ↦ by
    simp only [r] at h; split_ifs at h with hy
    · exact huv h.symm
    · exact hy h.symm
  simp [hne a, hne b]

/-- Incidence entry of `contractEdge G e u v` at the kept vertex `u` sums the entries at `u, v`. -/
lemma graphIncVec_contractEdge_left (G : Graph α β) {e f : β} {u v : α}
    (huv : u ≠ v) (hf : f ∈ E(G) \ {e}) :
    graphIncVec (contractEdge G e u v) f u = graphIncVec G f u + graphIncVec G f v := by
  classical
  obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet hf.1
  have hab_del : (G.deleteEdges {e}).IsLink f a b := ⟨hab, hf.2⟩
  let r : α → α := fun y ↦ by classical exact if y = v then u else y
  have hlink : (contractEdge G e u v).IsLink f (r a) (r b) := hab_del.map r
  rw [graphIncVec_of_isLink hlink u, graphIncVec_of_isLink hab u, graphIncVec_of_isLink hab v]
  have hpt : ∀ y : α,
      (@ite _ (u = r y) (Classical.propDecidable _) (1 : ZMod 2) 0) =
        (@ite _ (u = y) (Classical.propDecidable _) 1 0) +
        (@ite _ (v = y) (Classical.propDecidable _) 1 0) := fun y ↦ by
    simp only [r]
    by_cases hyv : y = v
    · subst y; simp [huv]
    · by_cases hyu : y = u
      · subst y; simp [Ne.symm huv]
      · simp [hyv, Ne.symm hyu, Ne.symm hyv]
  rw [hpt a, hpt b]; ring

/-- Incidence entry of `contractEdge G e u v` at any vertex `x ∉ {u, v}` is unchanged. -/
lemma graphIncVec_contractEdge_of_ne (G : Graph α β) {e f : β} {u v x : α}
    (hf : f ∈ E(G) \ {e}) (hxu : x ≠ u) (hxv : x ≠ v) :
    graphIncVec (contractEdge G e u v) f x = graphIncVec G f x := by
  classical
  obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet hf.1
  have hab_del : (G.deleteEdges {e}).IsLink f a b := ⟨hab, hf.2⟩
  let r : α → α := fun y ↦ by classical exact if y = v then u else y
  have hlink : (contractEdge G e u v).IsLink f (r a) (r b) := hab_del.map r
  rw [graphIncVec_of_isLink hlink x, graphIncVec_of_isLink hab x]
  have hpt : ∀ y : α,
      (@ite _ (x = r y) (Classical.propDecidable _) (1 : ZMod 2) 0) =
        (@ite _ (x = y) (Classical.propDecidable _) 1 0) := fun y ↦ by
    simp only [r]
    by_cases hyv : y = v
    · subst y; simp [hxu, hxv]
    · simp [hyv]
  rw [hpt a, hpt b]

/-- Contracting a non-loop edge `e` in `G` corresponds to contracting `{e}` in `G.cycleMatroid`. -/
theorem contractEdge_cycleMatroid (G : Graph α β) [Finite E(G)] {e : β} {u v : α}
    (he : G.IsLink e u v) (huv : u ≠ v) :
    (contractEdge G e u v).cycleMatroid = G.cycleMatroid ／ {e} := by
  classical
  have hE : (contractEdge G e u v).cycleMatroid.E = (G.cycleMatroid ／ {e}).E := by
    rw [Graph.cycleMatroid_ground, contractEdge_edgeSet, contract_ground, Graph.cycleMatroid_ground]
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  let _ : Fintype (contractEdge G e u v).cycleMatroid.E := Fintype.ofFinite _
  let _ : Fintype (G.cycleMatroid ／ {e}).E := (G.cycleMatroid ／ {e}).ground_finite.fintype
  rw [← ofBinaryCycleSpace_binaryCycleSpace_eq (cycleMatroid_isBinary _),
    ← ofBinaryCycleSpace_binaryCycleSpace_eq ((cycleMatroid_isBinary G).contract {e})]
  refine ofBinaryCycleSpace_congr hE _ _ fun z ↦ ?_
  rw [mem_cycleMatroid_binaryCycleSpace_iff,
    mem_contract_binaryCycleSpace_iff (cycleMatroid_isBinary G) {e}]
  have heM : e ∈ G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground]; exact he.edge_mem
  have hsum_split : ∀ (w : G.cycleMatroid.E → ZMod 2) (x : α),
      (∀ f : (G.cycleMatroid ／ {e}).E, w ⟨f.val, f.property.1⟩ = z ⟨f.val, hE.symm ▸ f.property⟩) →
      (∑ f : G.cycleMatroid.E, w f * graphIncVec G f.val x) =
        w ⟨e, heM⟩ * graphIncVec G e x +
        ∑ f : (contractEdge G e u v).cycleMatroid.E, z f * graphIncVec G f.val x := by
    intro w x hweq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨e, heM⟩ : G.cycleMatroid.E))]
    congr 1
    refine Finset.sum_bij (fun f hf ↦ ⟨f.val, by
        rw [Graph.cycleMatroid_ground, contractEdge_edgeSet]
        exact ⟨by rw [← Graph.cycleMatroid_ground]; exact f.property,
          fun h ↦ (Finset.mem_erase.mp hf).1 (Subtype.ext h)⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun f _ ↦ by
        have hf : f.val ∈ E(G) \ {e} := by
          rw [← contractEdge_edgeSet, ← Graph.cycleMatroid_ground]; exact f.property
        exact ⟨⟨f.val, by rw [Graph.cycleMatroid_ground]; exact hf.1⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ hf.2 (congr_arg Subtype.val h), Finset.mem_univ _⟩,
          Subtype.ext rfl⟩)
      fun f hf ↦ by
        have hfe : f.val ≠ e := fun h ↦ (Finset.mem_erase.mp hf).1 (Subtype.ext h)
        rw [hweq ⟨f.val, f.property, hfe⟩]
  have hinc_e : ∀ x : α, graphIncVec G e x =
      if x = u then 1 else if x = v then 1 else 0 := fun x ↦ by
    rw [graphIncVec_of_isLink he x]
    by_cases hxu : x = u
    · subst x; simp [huv]
    · by_cases hxv : x = v
      · subst x; simp [hxu]
      · simp [hxu, hxv]
  have hsum_u : (∑ f : (contractEdge G e u v).cycleMatroid.E,
      z f * graphIncVec (contractEdge G e u v) f.val u) =
      (∑ f : (contractEdge G e u v).cycleMatroid.E, z f * graphIncVec G f.val u) +
      (∑ f : (contractEdge G e u v).cycleMatroid.E, z f * graphIncVec G f.val v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hf : f.val ∈ E(G) \ {e} := by
      rw [← contractEdge_edgeSet, ← Graph.cycleMatroid_ground]; exact f.property
    rw [graphIncVec_contractEdge_left G huv hf, mul_add]
  have hsum_other : ∀ x : α, x ≠ u → x ≠ v →
      (∑ f : (contractEdge G e u v).cycleMatroid.E,
        z f * graphIncVec (contractEdge G e u v) f.val x) =
      ∑ f : (contractEdge G e u v).cycleMatroid.E, z f * graphIncVec G f.val x :=
    fun x hxu hxv ↦ Finset.sum_congr rfl fun f _ ↦ by
      have hf : f.val ∈ E(G) \ {e} := by
        rw [← contractEdge_edgeSet, ← Graph.cycleMatroid_ground]; exact f.property
      rw [graphIncVec_contractEdge_of_ne G hf hxu hxv]
  constructor
  · intro hz
    let c : ZMod 2 := ∑ f : (contractEdge G e u v).cycleMatroid.E, z f * graphIncVec G f.val u
    let w : G.cycleMatroid.E → ZMod 2 := fun f ↦
      if h : f.val = e then c
      else z ⟨f.val, by
        rw [Graph.cycleMatroid_ground, contractEdge_edgeSet]
        exact ⟨by rw [← Graph.cycleMatroid_ground]; exact f.property, h⟩⟩
    have hweq : ∀ f : (G.cycleMatroid ／ {e}).E, w ⟨f.val, f.property.1⟩ =
        z ⟨f.val, hE.symm ▸ f.property⟩ :=
      fun f ↦ by
        have hfe : f.val ≠ e := f.property.2
        simp only [w, hfe, ↓reduceDIte]
    refine ⟨w, (mem_cycleMatroid_binaryCycleSpace_iff G).mpr fun x ↦ ?_, hweq⟩
    rw [hsum_split w x hweq, hinc_e x, show w ⟨e, heM⟩ = c from by simp [w]]
    by_cases hxu : x = u
    · subst x; simp only [↓reduceIte, mul_one, c]
      generalize ∑ f : (contractEdge G e u v).cycleMatroid.E, z f * graphIncVec G f.val u = s
      revert s; decide
    · by_cases hxv : x = v
      · subst x; simp only [hxu, ↓reduceIte, mul_one, c]; rw [← hsum_u]; exact hz u
      · simp only [hxu, hxv, ↓reduceIte, mul_zero, zero_add]
        rw [← hsum_other x hxu hxv]; exact hz x
  · rintro ⟨w, hw, hweq⟩ x
    have hwx := (mem_cycleMatroid_binaryCycleSpace_iff G).mp hw
    by_cases hxv : x = v
    · subst x
      exact Finset.sum_eq_zero fun f _ ↦ by
        have hf : f.val ∈ E(G) \ {e} := by
          rw [← contractEdge_edgeSet, ← Graph.cycleMatroid_ground]; exact f.property
        rw [graphIncVec_contractEdge_right G huv hf, mul_zero]
    · by_cases hxu : x = u
      · subst x
        have h1 := hwx u; have h2 := hwx v
        rw [hsum_split w u hweq, hinc_e u] at h1
        rw [hsum_split w v hweq, hinc_e v] at h2
        simp only [↓reduceIte, mul_one, huv.symm] at h1 h2
        rw [hsum_u]
        have hadd : (w ⟨e, heM⟩ + ∑ f : (contractEdge G e u v).cycleMatroid.E,
            z f * graphIncVec G f.val u) +
            (w ⟨e, heM⟩ + ∑ f : (contractEdge G e u v).cycleMatroid.E,
            z f * graphIncVec G f.val v) = 0 := by rw [h1, h2, add_zero]
        have h2w : w ⟨e, heM⟩ + w ⟨e, heM⟩ = 0 := by
          generalize w ⟨e, heM⟩ = a; revert a; decide
        linear_combination hadd - h2w
      · have h1 := hwx x
        rw [hsum_split w x hweq, hinc_e x] at h1
        simp only [hxu, hxv, ↓reduceIte, mul_zero, zero_add] at h1
        rw [hsum_other x hxu hxv]; exact h1

/-- Contracting a non-loop edge `e ∉ sig` in `signedCoext G sig` yields
`signedCoext (contractEdge G e u v) sig`. -/
theorem signedCoext_contract_some_of_notMem (G : Graph α β) [Finite E(G)] (sig : Set β)
    {e : β} {u v : α} (he : G.IsLink e u v) (huv : u ≠ v) (heS : e ∉ sig) :
    (signedCoext G sig) ／ {some e} = signedCoext (contractEdge G e u v) sig := by
  classical
  have hE : ((signedCoext G sig) ／ {some e}).E = signedCoextGround (contractEdge G e u v) := by
    rw [contract_ground, signedCoext_ground, signedCoextGround_def, signedCoextGround_def,
      contractEdge_edgeSet]
    ext x; simp only [mem_sdiff, mem_insert_iff, mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | ⟨f, hf, rfl⟩, hn⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨f, ⟨hf, fun hfe ↦ hn (congr_arg some hfe)⟩, rfl⟩
    · rintro (rfl | ⟨f, ⟨hf, hne⟩, rfl⟩)
      · exact ⟨Or.inl rfl, (Option.some_ne_none e).symm⟩
      · exact ⟨Or.inr ⟨f, hf, rfl⟩, fun h2 ↦ hne (Option.some.inj h2)⟩
  let _ : Fintype G.cycleMatroid.E := Fintype.ofFinite _
  let _ : Fintype (contractEdge G e u v).cycleMatroid.E := Fintype.ofFinite _
  rw [← ofBinaryCycleSpace_binaryCycleSpace_eq ((signedCoext_isBinary G sig).contract {some e})]
  refine ofBinaryCycleSpace_congr hE _ _ fun z ↦ ?_
  rw [mem_contract_binaryCycleSpace_iff (signedCoext_isBinary G sig) {some e},
    signedCoext_binaryCycleSpace, mem_signedCoextSpace_iff]
  have heM : e ∈ G.cycleMatroid.E := by rw [Graph.cycleMatroid_ground]; exact he.edge_mem
  have hsum_w : ∀ (w : signedCoextGround G → ZMod 2),
      (∀ x : ((signedCoext G sig) ／ {some e}).E, w ⟨x.val, x.property.1⟩ = z x) →
      (∑ f : G.cycleMatroid.E, if f.val ∈ sig then
        w ⟨some f.val, mem_signedCoextGround_some f⟩ else 0) =
      ∑ f : (contractEdge G e u v).cycleMatroid.E, if f.val ∈ sig then
        z ⟨some f.val, hE ▸ mem_signedCoextGround_some f⟩ else 0 := by
    intro w hweq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨e, heM⟩ : G.cycleMatroid.E))]
    simp only [heS, ↓reduceIte, zero_add]
    refine Finset.sum_bij (fun f hf ↦ ⟨f.val, by
        rw [Graph.cycleMatroid_ground, contractEdge_edgeSet]
        exact ⟨by rw [← Graph.cycleMatroid_ground]; exact f.property,
          fun h ↦ (Finset.mem_erase.mp hf).1 (Subtype.ext h)⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun f _ ↦ by
        have hf : f.val ∈ E(G) \ {e} := by
          rw [← contractEdge_edgeSet, ← Graph.cycleMatroid_ground]; exact f.property
        exact ⟨⟨f.val, by rw [Graph.cycleMatroid_ground]; exact hf.1⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ hf.2 (congr_arg Subtype.val h), Finset.mem_univ _⟩,
          Subtype.ext rfl⟩)
      fun f hf ↦ by
        have hfe : f.val ≠ e := fun h ↦ (Finset.mem_erase.mp hf).1 (Subtype.ext h)
        have hmem : some f.val ∈ ((signedCoext G sig) ／ {some e}).E := by
          rw [hE, signedCoextGround_def, contractEdge_edgeSet]
          exact mem_insert_of_mem none
            ⟨f.val, ⟨by rw [← Graph.cycleMatroid_ground]; exact f.property, hfe⟩, rfl⟩
        rw [hweq ⟨some f.val, hmem⟩]
  have hCiff : ∀ u' : (contractEdge G e u v).cycleMatroid.E → ZMod 2,
      u' ∈ (contractEdge G e u v).cycleMatroid.binaryCycleSpace ↔
      ∃ w' ∈ G.cycleMatroid.binaryCycleSpace,
        ∀ f : (contractEdge G e u v).cycleMatroid.E,
          w' ⟨f.val, by
            have hf : f.val ∈ E(G) \ {e} := by
              rw [← contractEdge_edgeSet, ← Graph.cycleMatroid_ground]; exact f.property
            rw [Graph.cycleMatroid_ground]; exact hf.1⟩ = u' f := by
    intro u'
    have hgen : ∀ (N : Matroid β) (hN : N = G.cycleMatroid ／ {e})
        (hsub : N.E ⊆ G.cycleMatroid.E) (v' : N.E → ZMod 2),
        v' ∈ N.binaryCycleSpace ↔
        ∃ w' ∈ G.cycleMatroid.binaryCycleSpace, ∀ f : N.E, w' ⟨f.val, hsub f.property⟩ = v' f := by
      rintro _ rfl _ v'
      exact mem_contract_binaryCycleSpace_iff (cycleMatroid_isBinary G) {e}
    exact hgen _ (contractEdge_cycleMatroid G he huv) (fun _ hx ↦ by
      rw [Graph.cycleMatroid_ground, contractEdge_edgeSet] at hx
      rw [Graph.cycleMatroid_ground]; exact hx.1) u'
  rw [hCiff]
  constructor
  · rintro ⟨w, hw, hweq⟩
    obtain ⟨hw1, hw2⟩ := (mem_signedCoextSpace_iff G sig).mp hw
    refine ⟨⟨fun f ↦ w ⟨some f.val, mem_signedCoextGround_some f⟩, hw1, fun f ↦
      hweq ⟨some f.val, hE ▸ mem_signedCoextGround_some f⟩⟩, ?_⟩
    have hnone : w ⟨none, mem_insert _ _⟩ = z ⟨none, hE ▸ mem_insert _ _⟩ :=
      hweq ⟨none, hE ▸ mem_insert _ _⟩
    exact hnone.symm.trans (hw2.trans (hsum_w w hweq))
  · rintro ⟨⟨w', hw', hw'eq⟩, hnone_eq⟩
    let w : signedCoextGround G → ZMod 2 := fun ⟨x, hx⟩ ↦
      match x, hx with
      | none, _ => z ⟨none, hE ▸ mem_insert _ _⟩
      | some f, hx => w' ⟨f, by
          rw [signedCoextGround_def] at hx
          obtain ⟨f', hf', hEq⟩ := hx.resolve_left (Option.some_ne_none f)
          rw [Graph.cycleMatroid_ground]; exact Option.some.inj hEq ▸ hf'⟩
    have hweq : ∀ x : ((signedCoext G sig) ／ {some e}).E, w ⟨x.val, x.property.1⟩ = z x :=
        fun ⟨x, hx⟩ ↦ by
      cases x with
      | none => rfl
      | some f =>
        have hf : f ∈ (contractEdge G e u v).cycleMatroid.E := by
          rw [hE, signedCoextGround_def] at hx
          obtain ⟨f', hf', hEq⟩ := hx.resolve_left (Option.some_ne_none f)
          rw [Graph.cycleMatroid_ground]; exact Option.some.inj hEq ▸ hf'
        exact hw'eq ⟨f, hf⟩
    refine ⟨w, (mem_signedCoextSpace_iff G sig).mpr ⟨hw', ?_⟩, hweq⟩
    rw [hsum_w w hweq]; exact hnone_eq

/-- Contracting a non-loop edge `e ∈ sig` in `signedCoext G sig` switches at `v` and yields
`signedCoext (contractEdge G e u v) (switchVertex G sig v)`. -/
theorem signedCoext_contract_some_of_mem (G : Graph α β) [Finite E(G)] (sig : Set β)
    {e : β} {u v : α} (he : G.IsLink e u v) (huv : u ≠ v) (heS : e ∈ sig) :
    (signedCoext G sig) ／ {some e} =
      signedCoext (contractEdge G e u v) (switchVertex G sig v) := by
  rw [← signedCoext_switchVertex G sig v]
  refine signedCoext_contract_some_of_notMem G (switchVertex G sig v) he huv ?_
  have hinc : graphIncVec G e v = 1 := by
    rw [graphIncVec_of_isLink he v]; simp [huv.symm]
  simp only [switchVertex, mem_symmDiff, mem_sep_iff]
  rintro (⟨_, hnot⟩ | ⟨_, hnot⟩)
  · exact hnot ⟨he.edge_mem, hinc⟩
  · exact hnot heS

end MinorOps

end Matroid
