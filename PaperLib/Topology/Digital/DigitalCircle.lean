/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.Digital.Homotopy

/-!
# 1D Contractibility, the 8-Point Digital Circle, Square Rigidity, and Covering Fibrations

Benchmark theorems in Rosenfeld–Kong–Boxer digital homotopy theory, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Nullhomotopy of maps from finite $1$-dimensional Kong complexes $(P, c_1)$ into connected
   targets, and contractibility of nonempty digital intervals $[a, b]_{\mathbb{Z}}$.
2. The $8$-point Kong digital circle $C_8 \subseteq \mathbb{Z}^2$ under $c_1$-adjacency, its
   isomorphism with `zmodCycleGraph 8`, the homotopy-invariant discrete winding sum,
   non-contractibility of $(C_8, c_1)$, and an explicit two-arc nullhomotopic cover of $C_8$.
3. The $4$-point unit square $Q_4 = \{0, 1\}^2 \subseteq \mathbb{Z}^2$: $1$-step contractibility
   under $c_2$ contrasted with rigidity of $\mathrm{id}_{Q_4}$ and non-contractibility under $c_1$.
4. The periodic wrapping map $(\mathbb{Z}, c_1) \to (C_8, c_1)$ as a surjective digital covering
   fibration with unique homotopy lifts.

## Main definitions

- **Cycle & 8-point digital circle**: `SimpleGraph.Digital.zmodCycleGraph`,
  `SimpleGraph.Digital.digitalCircleEightCoord`,
  `SimpleGraph.Digital.digitalCircleEight`,
  `SimpleGraph.Digital.digitalCircleEightGraph`,
  `SimpleGraph.Digital.digitalCircleEightBase`,
  `SimpleGraph.Digital.digitalCircleEightZModIso`,
  `SimpleGraph.Digital.zmodEightSignedDiff`,
  `SimpleGraph.Digital.digitalCircleEightWinding`,
  `SimpleGraph.Digital.digitalCircleEightArc`,
  `SimpleGraph.Digital.digitalCircleEightArcIso`,
  `SimpleGraph.Digital.digitalCircleEightCover`.
- **Unit square**: `SimpleGraph.Digital.digitalUnitSquare`,
  `SimpleGraph.Digital.digitalUnitSquareC1Graph`,
  `SimpleGraph.Digital.digitalUnitSquareC2Graph`,
  `SimpleGraph.Digital.digitalUnitSquareOrigin`.

## Main results

- **1D Kong complexes**:
  `SimpleGraph.Digital.digitalNullhomotopic_of_intLineGraph_finset`,
  `SimpleGraph.Digital.digitalNullhomotopic_of_kongAdj_one_finset`.
- **8-point circle, winding & two-arc cover**:
  `SimpleGraph.Digital.connected_zmodCycleGraph`,
  `SimpleGraph.Digital.digitalCircleEightCoord_injective`,
  `SimpleGraph.Digital.digitalCircleEight_card`,
  `SimpleGraph.Digital.connected_digitalCircleEightGraph`,
  `SimpleGraph.Digital.eight_dvd_digitalCircleEightWinding`,
  `SimpleGraph.Digital.digitalCircleEightWinding_eq_of_forall_adjOrEq`,
  `SimpleGraph.Digital.digitalCircleEightWinding_eq_of_fnGraph_adjOrEq`,
  `SimpleGraph.Digital.DigitalHomotopic.digitalCircleEightWinding_eq`,
  `SimpleGraph.Digital.not_digitalHomotopic_id_const_digitalCircleEight`,
  `SimpleGraph.Digital.not_digitalContractible_digitalCircleEightGraph`,
  `SimpleGraph.Digital.digitalContractible_digitalCircleEightArc`,
  `SimpleGraph.Digital.digitalNullhomotopic_subtypeVal_digitalCircleEightArc`,
  `SimpleGraph.Digital.exists_two_arc_nullhomotopic_cover_digitalCircleEight`.
- **Unit square rigidity vs. contractibility**:
  `SimpleGraph.Digital.digitalUnitSquareC2Graph_eq_top`,
  `SimpleGraph.Digital.connected_digitalUnitSquareC1Graph`,
  `SimpleGraph.Digital.connected_digitalUnitSquareC2Graph`,
  `SimpleGraph.Digital.digitalHomotopic_id_const_digitalUnitSquareC2`,
  `SimpleGraph.Digital.digitalContractible_digitalUnitSquareC2Graph`,
  `SimpleGraph.Digital.eq_fst_of_digitalHomotopy_id_digitalUnitSquareC1`,
  `SimpleGraph.Digital.digitalHomotopic_id_iff_eq_digitalUnitSquareC1`,
  `SimpleGraph.Digital.not_digitalHomotopic_id_const_digitalUnitSquareC1`,
  `SimpleGraph.Digital.not_digitalContractible_digitalUnitSquareC1Graph`.
- **Periodic wrapping fibration**:
  `SimpleGraph.Digital.surjective_digitalCircleEightCover`,
  `SimpleGraph.Digital.digitalContinuous_digitalCircleEightCover`,
  `SimpleGraph.Digital.isDigitalFibration_digitalCircleEightCover`,
  `SimpleGraph.Digital.eq_of_isLift_digitalCircleEightCover`.

## References

- G. T. Herman, *Geometry of Digital Spaces*, Birkhäuser, Boston, 1998,
  doi:10.1007/978-1-4612-4136-2.
- R. Klette and A. Rosenfeld, *Digital Geometry: Geometric Methods for Digital Picture Analysis*,
  Morgan Kaufmann, San Francisco, CA, 2004, ISBN 1-55860-861-3.
- T. Y. Kong, A. W. Roscoe, and A. Rosenfeld, *Concepts of digital topology*, Topology Appl. 46
  (1992), 219–262, doi:10.1016/0166-8641(92)90016-s.
- G. Lupton, J. Oprea, and N. A. Scoville, *Homotopy theory in digital topology*, Discrete Comput.
  Geom. 67 (2021), 112–165, doi:10.1007/s00454-021-00336-x.
* Melih İs, İsmet Karaca, *$m-$homotopic Distances in Digital Images*, arXiv:2408.15596 (2024)
  (source licensed under CC0 1.0).

## Tags

digital topology, digital circle, digital homotopy, winding number, digital fibration
-/

public section

namespace SimpleGraph.Digital

open PaperLib.SimpleGraph.Digital

/-! ### 1. Nullhomotopy of Finite 1D Kong Complexes and Digital Interval Contractibility -/

section OneDimNullhomotopy

private def clampIcc (z n : ℕ) : Set.Icc (0 : ℤ) (z : ℤ) :=
  ⟨min (n : ℤ) (z : ℤ), ⟨le_min (Nat.cast_nonneg n) (Nat.cast_nonneg z), min_le_right _ _⟩⟩

private lemma clampIcc_coe_of_le {z n : ℕ} (hn : (n : ℤ) ≤ z) : (clampIcc z n : ℤ) = n :=
  min_eq_left hn

private lemma clampIcc_toNat_eq {z : ℕ} (t : Set.Icc (0 : ℤ) (z : ℤ)) :
    clampIcc z t.val.toNat = t := by
  have hn : (t.val.toNat : ℤ) = t.val := Int.toNat_of_nonneg t.property.1
  exact Subtype.ext (by rw [clampIcc_coe_of_le (hn ▸ t.property.2), hn])

private lemma clampIcc_zero (z : ℕ) : clampIcc z 0 = digitalIntervalZero z :=
  Subtype.ext (min_eq_left (Nat.cast_nonneg z))

private lemma clampIcc_end (z : ℕ) : clampIcc z z = digitalIntervalEnd z :=
  Subtype.ext (min_eq_left le_rfl)

private lemma clampIcc_adj {z n : ℕ} (hn1 : ((n + 1 : ℕ) : ℤ) ≤ z) :
    (digitalIntervalGraph 0 (z : ℤ)).Adj (clampIcc z n) (clampIcc z (n + 1)) := by
  rw [digitalIntervalGraph_adj, clampIcc_coe_of_le (by omega), clampIcc_coe_of_le hn1,
    abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; right; omega

private lemma induce_intLineGraph_adjOrEq_iff {S : Set ℤ} {x y : S} :
    (intLineGraph.induce S).AdjOrEq x y ↔ |x.val - y.val| ≤ 1 := by
  rw [adjOrEq_iff, induce_adj, intLineGraph_adj, Subtype.ext_iff,
    abs_eq (by norm_num : (0 : ℤ) ≤ 1), abs_le]; omega

private lemma digitalNullhomotopic_of_intLineGraph_finset_card :
    ∀ (n : ℕ) (S : Finset ℤ), S.card = n →
      ∀ {B : Type*} {μ : SimpleGraph B}, μ.Connected →
        ∀ {φ : ↥(S : Set ℤ) → B}, DigitalContinuous (intLineGraph.induce (S : Set ℤ)) μ φ →
          DigitalNullhomotopic (intLineGraph.induce (S : Set ℤ)) μ φ
  | 0, S, hcard, _, _, hconn, _, _ => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard; subst hS
    have : IsEmpty ↥((∅ : Finset ℤ) : Set ℤ) := ⟨fun x ↦ by simpa using x.property⟩
    exact ⟨hconn.nonempty.some, digitalHomotopic_of_isEmpty⟩
  | n + 1, S, hcard, B, μ, hconn, φ, hφ => by
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℤ := S.min' hS
    have hm : m ∈ S := S.min'_mem hS
    have hm_le : ∀ x ∈ S, m ≤ x := fun x hx ↦ S.min'_le x hx
    let S' : Finset ℤ := S.erase m
    have hcard' : S'.card = n := by rw [Finset.card_erase_of_mem hm, hcard]; rfl
    let ι : ↥(S' : Set ℤ) → ↥(S : Set ℤ) := fun y ↦ ⟨y.val, Finset.mem_of_mem_erase y.property⟩
    have hι : DigitalContinuous (intLineGraph.induce (S' : Set ℤ))
        (intLineGraph.induce (S : Set ℤ)) ι := fun _ _ h ↦ Or.inr h
    by_cases hm1 : m + 1 ∈ S
    · -- Step 1: `m + 1 ∈ S`, so `S` retracts onto `S' = S.erase m` by collapsing `m ↦ m + 1`.
      let r : ↥(S : Set ℤ) → ↥(S' : Set ℤ) := fun x ↦
        if hx : x.val = m then ⟨m + 1, Finset.mem_erase.mpr ⟨by omega, hm1⟩⟩
        else ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩
      have hr_val (x : ↥(S : Set ℤ)) : (r x : ℤ) = if x.val = m then m + 1 else x.val := by
        by_cases hx : x.val = m <;> simp [r, hx]
      have hr : DigitalContinuous (intLineGraph.induce (S : Set ℤ))
          (intLineGraph.induce (S' : Set ℤ)) r :=
        digitalContinuous_iff_adjOrEq.mpr fun x y hxy ↦ by
        have hxy' := induce_intLineGraph_adjOrEq_iff.mp (Or.inl hxy)
        have hmx := hm_le x.val x.property; have hmy := hm_le y.val y.property
        rw [induce_intLineGraph_adjOrEq_iff, hr_val, hr_val, abs_le]; rw [abs_le] at hxy'
        split_ifs <;> omega
      let K : ↥(S : Set ℤ) × Set.Icc (0 : ℤ) (1 : ℤ) → ↥(S : Set ℤ) :=
        fun p ↦ if p.2.val = 0 then p.1 else ι (r p.1)
      have hK_val (p : ↥(S : Set ℤ) × Set.Icc (0 : ℤ) (1 : ℤ)) :
          (K p : ℤ) = if p.2.val = 0 then p.1.val else if p.1.val = m then m + 1 else p.1.val := by
        by_cases ht : p.2.val = 0 <;> simp only [K, ht, ↓reduceIte, ι, hr_val]
      have hid_hom : DigitalHomotopic (intLineGraph.induce (S : Set ℤ))
          (intLineGraph.induce (S : Set ℤ)) id (ι ∘ r) :=
        ⟨1, K, digitalContinuous_iff_adjOrEq.mpr fun p q hpq ↦ by
          have hx' := induce_intLineGraph_adjOrEq_iff.mp (strongProd_adjOrEq_iff.mp (Or.inl hpq)).1
          have hmp1 := hm_le p.1.val p.1.property; have hmq1 := hm_le q.1.val q.1.property
          rw [induce_intLineGraph_adjOrEq_iff, hK_val, hK_val, abs_le]; rw [abs_le] at hx'
          split_ifs <;> omega,
         fun x ↦ Subtype.ext (by rw [hK_val, coe_digitalIntervalZero]; simp),
         fun x ↦ Subtype.ext (by rw [hK_val, coe_digitalIntervalEnd]; simp [ι, hr_val])⟩
      obtain ⟨c, hc⟩ :=
        digitalNullhomotopic_of_intLineGraph_finset_card n S' hcard' hconn (hφ.comp hι)
      exact ⟨c, (hid_hom.comp_left hφ).trans (hc.comp_right hr)⟩
    · -- Step 2: `m` is isolated from `S'`, so we glue the path from `φ m` to `c` onto `S'`.
      obtain ⟨c, z₁, hz₁⟩ :=
        digitalNullhomotopic_of_intLineGraph_finset_card n S' hcard' hconn (hφ.comp hι)
      obtain ⟨z₂, hz₂⟩ := digitalHomotopic_const_of_reachable (κ := (⊥ : SimpleGraph Unit))
        (hconn.preconnected (φ ⟨m, hm⟩) c)
      obtain ⟨K₁', hK₁', hK₁'0, hK₁'Z⟩ := hz₁.mono_steps (le_max_left z₁ z₂)
      obtain ⟨K₂', hK₂', hK₂'0, hK₂'Z⟩ := hz₂.mono_steps (le_max_right z₁ z₂)
      let K : ↥(S : Set ℤ) × Set.Icc (0 : ℤ) ((max z₁ z₂ : ℕ) : ℤ) → B := fun p ↦
        if hp : p.1.val = m then K₂' ((), p.2)
        else K₁' (⟨p.1.val, Finset.mem_erase.mpr ⟨hp, p.1.property⟩⟩, p.2)
      refine ⟨c, max z₁ z₂, K, fun p q hpq ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
      · obtain ⟨hx, ht⟩ := strongProd_adjOrEq_iff.mp (Or.inl hpq)
        have hx' := induce_intLineGraph_adjOrEq_iff.mp hx
        have hmp := hm_le p.1.val p.1.property; have hmq :=
            hm_le q.1.val q.1.property; rw [abs_le] at hx'
        by_cases hp : p.1.val = m <;> by_cases hq : q.1.val = m
        · simp only [K, hp, hq, ↓reduceDIte]
          exact (adjOrEq_iff.mp (hK₂'.map_adjOrEq
            (strongProd_adjOrEq_iff.mpr ⟨adjOrEq_refl _ (), ht⟩))).symm
        · exfalso; exact hm1 (show m + 1 = q.1.val by omega ▸ q.1.property)
        · exfalso; exact hm1 (show m + 1 = p.1.val by omega ▸ p.1.property)
        · simp only [K, hp, hq, ↓reduceDIte]
          refine (adjOrEq_iff.mp (hK₁'.map_adjOrEq (strongProd_adjOrEq_iff.mpr ⟨?_, ht⟩))).symm
          rw [induce_intLineGraph_adjOrEq_iff, abs_le]; exact hx'
      · by_cases hx : x.val = m
        · simp only [K, hx, ↓reduceDIte]; rw [hK₂'0]; exact congrArg φ (Subtype.ext hx.symm)
        · simp only [K, hx, ↓reduceDIte]; rw [hK₁'0]; rfl
      · by_cases hx : x.val = m <;> simp only [K, hx, ↓reduceDIte] <;>
          [rw [hK₂'Z]; rw [hK₁'Z]] <;> rfl

/-- Every digitally continuous map from a finite subset `S ⊆ ℤ` (equipped with induced
`intLineGraph` adjacency) into a connected target `(B, μ)` is digitally nullhomotopic. -/
theorem digitalNullhomotopic_of_intLineGraph_finset {S : Finset ℤ} {B : Type*}
    {μ : SimpleGraph B} (hconn : μ.Connected) {φ : ↥(S : Set ℤ) → B}
    (hφ : DigitalContinuous (intLineGraph.induce (S : Set ℤ)) μ φ) :
    DigitalNullhomotopic (intLineGraph.induce (S : Set ℤ)) μ φ :=
  digitalNullhomotopic_of_intLineGraph_finset_card S.card S rfl hconn hφ

/-- Every digitally continuous map from a finite `1`-dimensional Kong complex
`(P, (digitalGridGraph 1 1).induce ↑P)` into a connected target `(B, μ)` is digitally
nullhomotopic. -/
theorem digitalNullhomotopic_of_kongAdj_one_finset {P : Finset (Fin 1 → ℤ)} {B : Type*}
    {μ : SimpleGraph B} (hconn : μ.Connected) {φ : ↥(P : Set (Fin 1 → ℤ)) → B}
    (hφ : DigitalContinuous ((digitalGridGraph 1 1).induce (P : Set (Fin 1 → ℤ))) μ φ) :
    DigitalNullhomotopic ((digitalGridGraph 1 1).induce (P : Set (Fin 1 → ℤ))) μ φ := by
  let S : Finset ℤ := P.image digitalGridGraphOneIsoIntLineGraph
  let e : (digitalGridGraph 1 1).induce (P : Set (Fin 1 → ℤ)) ≃g intLineGraph.induce (S : Set ℤ) :=
    { toFun := fun x ↦ ⟨digitalGridGraphOneIsoIntLineGraph x.val,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ x.property)⟩
      invFun := fun y ↦ ⟨digitalGridGraphOneIsoIntLineGraph.symm y.val, by
        obtain ⟨p, hp, hpy⟩ := Finset.mem_image.mp (Finset.mem_coe.mp y.property)
        rwa [show digitalGridGraphOneIsoIntLineGraph.symm y.val = p by
          rw [← hpy, digitalGridGraphOneIsoIntLineGraph.symm_apply_apply]]⟩
      left_inv := fun x ↦ Subtype.ext (digitalGridGraphOneIsoIntLineGraph.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (digitalGridGraphOneIsoIntLineGraph.apply_symm_apply y.val)
      map_rel_iff' := fun {_ _} ↦ by
        simp only [induce_adj, Equiv.coe_fn_mk]
        exact digitalGridGraphOneIsoIntLineGraph.map_rel_iff }
  have hnull :=
    digitalNullhomotopic_of_intLineGraph_finset hconn (hφ.comp (Iso.digitalContinuous e.symm))
  have hcomp : (φ ∘ e.symm) ∘ e = φ := funext fun x ↦ congrArg φ (e.symm_apply_apply x)
  simpa only [hcomp] using hnull.comp_right (Iso.digitalContinuous e)

end OneDimNullhomotopy

/-! ### 2. The 8-Point Kong Digital Circle, Winding Number, and Two-Arc Cover -/

section ZModCycleAndCircleEight

/-- Cyclic simple graph on `ZMod N`: distinct `i ≠ j` are adjacent iff `i - j = 1` or
`j - i = 1`. -/
@[expose] def zmodCycleGraph (N : ℕ) : SimpleGraph (ZMod N) where
  Adj i j := i ≠ j ∧ (i - j = 1 ∨ j - i = 1)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `SimpleGraph.Digital.zmodCycleGraph`. -/
theorem zmodCycleGraph_def (N : ℕ) (i j : ZMod N) :
    (zmodCycleGraph N).Adj i j = (i ≠ j ∧ (i - j = 1 ∨ j - i = 1)) := rfl

/-- Adjacency characterization for `SimpleGraph.Digital.zmodCycleGraph`. -/
@[simp, grind =] theorem zmodCycleGraph_adj {N : ℕ} {i j : ZMod N} :
    (zmodCycleGraph N).Adj i j ↔ i ≠ j ∧ (i - j = 1 ∨ j - i = 1) := Iff.rfl

/-- Adjacency in `SimpleGraph.Digital.zmodCycleGraph` is decidable. -/
instance instDecidableRelZModCycleGraphAdj (N : ℕ) :
    DecidableRel (zmodCycleGraph N).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ (i - j = 1 ∨ j - i = 1)))

/-- For every nonzero modulus `N`, the cyclic graph `zmodCycleGraph N` is connected. -/
theorem connected_zmodCycleGraph {N : ℕ} [NeZero N] : (zmodCycleGraph N).Connected := by
  by_cases hN : N = 1
  · subst hN; exact { preconnected := fun x y ↦ by rw [Subsingleton.elim x y], nonempty := ⟨0⟩ }
  · have h10 : (1 : ZMod N) ≠ 0 := fun h ↦ by
      have hv := congrArg ZMod.val h; rw [ZMod.val_one'' hN, ZMod.val_zero] at hv; omega
    have hreach : ∀ k : ℕ, (zmodCycleGraph N).Reachable 0 (k : ZMod N) := fun k ↦ by
      induction k with
      | zero => simp only [Nat.cast_zero]; exact Reachable.refl 0
      | succ k ih =>
        refine ih.trans (Adj.reachable ⟨fun h ↦ h10 ?_, Or.inr (by simp [Nat.cast_add])⟩)
        simpa [Nat.cast_add, add_sub_cancel_left] using (congrArg (· - (k : ZMod N)) h).symm
    refine { preconnected := fun x y ↦ ?_, nonempty := ⟨0⟩ }
    have hx := hreach x.val; have hy := hreach y.val
    rw [ZMod.natCast_zmod_val] at hx hy; exact hx.symm.trans hy

/-- Counterclockwise coordinates of `C_8 ⊆ ℤ²`, starting at `(-1, -1)` for `0 : ZMod 8`. -/
@[expose] def digitalCircleEightCoord (i : ZMod 8) : Fin 2 → ℤ :=
  match i.val with
  | 0 => ![-1, -1] | 1 => ![0, -1] | 2 => ![1, -1] | 3 => ![1, 0]
  | 4 => ![1, 1] | 5 => ![0, 1] | 6 => ![-1, 1] | _ => ![-1, 0]

/-- Definitional unfolding of `SimpleGraph.Digital.digitalCircleEightCoord`. -/
theorem digitalCircleEightCoord_def (i : ZMod 8) :
    digitalCircleEightCoord i = match i.val with
      | 0 => ![-1, -1] | 1 => ![0, -1] | 2 => ![1, -1] | 3 => ![1, 0]
      | 4 => ![1, 1] | 5 => ![0, 1] | 6 => ![-1, 1] | _ => ![-1, 0] := rfl

/-- The coordinate enumeration `digitalCircleEightCoord : ZMod 8 → ℤ²` is injective. -/
theorem digitalCircleEightCoord_injective : Function.Injective digitalCircleEightCoord := by
  have hc : ∀ a b : ZMod 8, digitalCircleEightCoord a = digitalCircleEightCoord b → a = b := by
    decide
  exact fun a b h ↦ hc a b h

/-- The 8-point Kong digital circle $C_8 = \{-1, 0, 1\}^2 \setminus \{(0, 0)\} \subseteq
\mathbb{Z}^2$ as a `Finset`. -/
@[expose] def digitalCircleEight : Finset (Fin 2 → ℤ) :=
  Finset.univ.image digitalCircleEightCoord

/-- Definitional unfolding of `SimpleGraph.Digital.digitalCircleEight`. -/
theorem digitalCircleEight_def :
    digitalCircleEight = Finset.univ.image digitalCircleEightCoord := rfl

/-- Membership characterization for `SimpleGraph.Digital.digitalCircleEight`. -/
@[simp, grind =] theorem mem_digitalCircleEight {x : Fin 2 → ℤ} :
    x ∈ digitalCircleEight ↔ ∃ i : ZMod 8, digitalCircleEightCoord i = x := by
  simp [digitalCircleEight_def]

/-- `digitalCircleEight` has cardinality `8`. -/
theorem digitalCircleEight_card : digitalCircleEight.card = 8 := by
  rw [digitalCircleEight_def, Finset.card_image_of_injective _ digitalCircleEightCoord_injective,
    Finset.card_univ, ZMod.card]

/-- The 8-point Kong digital circle graph `(digitalGridGraph 2 1).induce ↑digitalCircleEight`. -/
@[expose] def digitalCircleEightGraph : SimpleGraph ↥(digitalCircleEight : Set (Fin 2 → ℤ)) :=
  (digitalGridGraph 2 1).induce (digitalCircleEight : Set (Fin 2 → ℤ))

/-- Definitional unfolding of `SimpleGraph.Digital.digitalCircleEightGraph`. -/
theorem digitalCircleEightGraph_def :
    digitalCircleEightGraph = (digitalGridGraph 2 1).induce (digitalCircleEight : Set (Fin 2 → ℤ))
    := rfl

/-- Adjacency characterization for `SimpleGraph.Digital.digitalCircleEightGraph`. -/
@[simp, grind =] theorem digitalCircleEightGraph_adj
    {x y : ↥(digitalCircleEight : Set (Fin 2 → ℤ))} :
    digitalCircleEightGraph.Adj x y ↔ (digitalGridGraph 2 1).Adj x.val y.val := Iff.rfl

/-- Base point `(-1, -1)` (`digitalCircleEightCoord 0`) of `digitalCircleEight`. -/
@[expose] def digitalCircleEightBase : ↥(digitalCircleEight : Set (Fin 2 → ℤ)) :=
  ⟨digitalCircleEightCoord 0, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ 0))⟩

/-- Definitional unfolding of `SimpleGraph.Digital.digitalCircleEightBase`. -/
theorem digitalCircleEightBase_def :
    digitalCircleEightBase = ⟨digitalCircleEightCoord 0,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ 0))⟩ := rfl

/-- Underlying coordinate value of `SimpleGraph.Digital.digitalCircleEightBase`. -/
@[simp, grind =] theorem digitalCircleEightBase_coe :
    (digitalCircleEightBase : Fin 2 → ℤ) = digitalCircleEightCoord 0 := rfl

/-- Graph isomorphism `zmodCycleGraph 8 ≃g digitalCircleEightGraph` sending `i : ZMod 8` to
`digitalCircleEightCoord i`. -/
@[expose] def digitalCircleEightZModIso : zmodCycleGraph 8 ≃g digitalCircleEightGraph where
  toEquiv :=
    let inv : ↥(digitalCircleEight : Set (Fin 2 → ℤ)) → ZMod 8 := fun x ↦
      if x.val = digitalCircleEightCoord 0 then 0 else if x.val =
          digitalCircleEightCoord 1 then 1 else
      if x.val = digitalCircleEightCoord 2 then 2 else if x.val =
          digitalCircleEightCoord 3 then 3 else
      if x.val = digitalCircleEightCoord 4 then 4 else if x.val =
          digitalCircleEightCoord 5 then 5 else
      if x.val = digitalCircleEightCoord 6 then 6 else 7
    have hleft : ∀ i : ZMod 8, inv ⟨digitalCircleEightCoord i,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ = i := by
      dsimp only [inv]; decide
    { toFun := fun i ↦ ⟨digitalCircleEightCoord i,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
      invFun := inv, left_inv := hleft
      right_inv := fun x ↦ by
        obtain ⟨i, hi⟩ := mem_digitalCircleEight.mp (Finset.mem_coe.mp x.property)
        have hx : x = ⟨digitalCircleEightCoord i,
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ :=
          Subtype.ext hi.symm
        rw [hx, hleft i] }
  map_rel_iff' {i j} := by
    change (digitalGridGraph 2 1).Adj (digitalCircleEightCoord i) (digitalCircleEightCoord j) ↔
      (zmodCycleGraph 8).Adj i j
    rw [digitalGridGraph_one, intLatticeGraph_adj]
    have h : ∀ a b : ZMod 8, (∑ k : Fin 2, |digitalCircleEightCoord a k -
        digitalCircleEightCoord b k| = 1) ↔ (zmodCycleGraph 8).Adj a b := by decide
    exact h i j

/-- Underlying coordinate evaluation of `digitalCircleEightZModIso`. -/
@[grind =] theorem digitalCircleEightZModIso_coe_apply (i : ZMod 8) :
    (digitalCircleEightZModIso i : Fin 2 → ℤ) = digitalCircleEightCoord i := rfl

/-- Inverse of `digitalCircleEightZModIso` on `digitalCircleEightCoord i`. -/
@[grind =] theorem digitalCircleEightZModIso_symm_apply_coord (i : ZMod 8) :
    digitalCircleEightZModIso.symm ⟨digitalCircleEightCoord i,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ = i :=
  digitalCircleEightZModIso.symm_apply_apply i

/-- The 8-point Kong digital circle graph `digitalCircleEightGraph` is connected. -/
theorem connected_digitalCircleEightGraph : digitalCircleEightGraph.Connected :=
  (Iso.digitalContinuous digitalCircleEightZModIso).connected_of_surjective
    digitalCircleEightZModIso.surjective connected_zmodCycleGraph

end ZModCycleAndCircleEight

section WindingAndNonContractible

/-- Signed unit step in `ℤ` associated to `a, b : ZMod 8`: `1` if `b - a = 1`, `-1` if
`a - b = 1`, and `0` otherwise. -/
@[expose] def zmodEightSignedDiff (a b : ZMod 8) : ℤ :=
  if b - a = 1 then 1 else if a - b = 1 then -1 else 0

/-- Definitional unfolding of `SimpleGraph.Digital.zmodEightSignedDiff`. -/
theorem zmodEightSignedDiff_def (a b : ZMod 8) :
    zmodEightSignedDiff a b = if b - a = 1 then 1 else if a - b = 1 then -1 else 0 := rfl

/-- Diagonal evaluation of `SimpleGraph.Digital.zmodEightSignedDiff`. -/
@[simp, grind =] theorem zmodEightSignedDiff_self (a : ZMod 8) : zmodEightSignedDiff a a = 0 := by
  simp only [zmodEightSignedDiff_def, sub_self]; decide

/-- Negating the order of arguments negates `zmodEightSignedDiff`. -/
theorem zmodEightSignedDiff_neg (a b : ZMod 8) :
    zmodEightSignedDiff b a = -zmodEightSignedDiff a b := by
  have h : ∀ x y : ZMod 8, zmodEightSignedDiff y x = -zmodEightSignedDiff x y := by decide
  exact h a b

/-- Every value of `zmodEightSignedDiff` lies in `{-1, 0, 1}`. -/
theorem abs_zmodEightSignedDiff_le_one (a b : ZMod 8) : |zmodEightSignedDiff a b| ≤ 1 := by
  dsimp only [zmodEightSignedDiff]; split_ifs <;> norm_num

/-- Whenever `(zmodCycleGraph 8).AdjOrEq a b`, the residue of `zmodEightSignedDiff a b` modulo `8`
recovers `b - a`. -/
theorem zmodEightSignedDiff_cast_eq {a b : ZMod 8} (h : (zmodCycleGraph 8).AdjOrEq a b) :
    (zmodEightSignedDiff a b : ZMod 8) = b - a := by
  have hc : ∀ x y : ZMod 8,
      (x - y = 1 ∨ y - x = 1) → (zmodEightSignedDiff x y : ZMod 8) = y - x := by decide
  rcases h with ⟨_, h1⟩ | rfl
  · exact hc a b h1
  · simp

private lemma int_eq_zero_of_abs_le_four_of_zmod {d : ℤ} (hd : |d| ≤ 4)
    (hmod : (d : ZMod 8) = 0) : d = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
  rcases hmod with ⟨k, rfl⟩; rw [abs_le] at hd; omega

private lemma zmodCycleGraph_eight_adjOrEq_of_adjOrEq
    {x y : ↥(digitalCircleEight : Set (Fin 2 → ℤ))} (h : digitalCircleEightGraph.AdjOrEq x y) :
    (zmodCycleGraph 8).AdjOrEq
      (digitalCircleEightZModIso.symm x) (digitalCircleEightZModIso.symm y) := by
  rcases h with h | h
  · exact Or.inl (digitalCircleEightZModIso.symm.map_rel_iff.mpr h)
  · exact Or.inr (congrArg digitalCircleEightZModIso.symm h)

private lemma zmodCycleGraph_eight_adjOrEq_succ
    {f : ↥(digitalCircleEight : Set (Fin 2 → ℤ)) →
      ↥(digitalCircleEight : Set (Fin 2 → ℤ))}
    (hf : DigitalContinuous digitalCircleEightGraph digitalCircleEightGraph f) (i : ZMod 8) :
    (zmodCycleGraph 8).AdjOrEq
      (digitalCircleEightZModIso.symm (f (digitalCircleEightZModIso i)))
      (digitalCircleEightZModIso.symm (f (digitalCircleEightZModIso (i + 1)))) := by
  have hadj : (zmodCycleGraph 8).Adj i (i + 1) := by
    have h : ∀ j : ZMod 8, (zmodCycleGraph 8).Adj j (j + 1) := by decide
    exact h i
  exact zmodCycleGraph_eight_adjOrEq_of_adjOrEq
    (hf.adjOrEq (digitalCircleEightZModIso.map_rel_iff.mpr hadj))

/-- Discrete winding sum of a self-map `f` of `digitalCircleEight`, equal to `8` times the
topological degree of `f` when `f` is digitally continuous. -/
@[expose] def digitalCircleEightWinding
    (f : ↥(digitalCircleEight : Set (Fin 2 → ℤ)) →
      ↥(digitalCircleEight : Set (Fin 2 → ℤ))) : ℤ :=
  ∑ i : ZMod 8, zmodEightSignedDiff
    (digitalCircleEightZModIso.symm (f (digitalCircleEightZModIso i)))
    (digitalCircleEightZModIso.symm (f (digitalCircleEightZModIso (i + 1))))

/-- Definitional unfolding of `SimpleGraph.Digital.digitalCircleEightWinding`. -/
theorem digitalCircleEightWinding_def
    (f : ↥(digitalCircleEight : Set (Fin 2 → ℤ)) →
      ↥(digitalCircleEight : Set (Fin 2 → ℤ))) :
    digitalCircleEightWinding f = ∑ i : ZMod 8, zmodEightSignedDiff
      (digitalCircleEightZModIso.symm (f (digitalCircleEightZModIso i)))
      (digitalCircleEightZModIso.symm (f (digitalCircleEightZModIso (i + 1)))) := rfl

/-- The identity map on `digitalCircleEight` has discrete winding sum `8`. -/
@[simp] theorem digitalCircleEightWinding_id : digitalCircleEightWinding id = 8 := by
  rw [digitalCircleEightWinding_def]
  have hterm : ∀ i : ZMod 8, zmodEightSignedDiff i (i + 1) = 1 := by decide
  simp [hterm]

/-- Every constant self-map of `digitalCircleEight` has discrete winding sum `0`. -/
@[grind =] theorem digitalCircleEightWinding_const (c : ↥(digitalCircleEight : Set (Fin 2 → ℤ))) :
    digitalCircleEightWinding (Function.const _ c) = 0 := by simp [digitalCircleEightWinding_def]

/-- For every digitally continuous self-map `f` of `digitalCircleEightGraph`, `8` divides
`digitalCircleEightWinding f`. -/
theorem eight_dvd_digitalCircleEightWinding
    {f : ↥(digitalCircleEight : Set (Fin 2 → ℤ)) → ↥(digitalCircleEight : Set (Fin 2 → ℤ))}
    (hf : DigitalContinuous digitalCircleEightGraph digitalCircleEightGraph f) :
    (8 : ℤ) ∣ digitalCircleEightWinding f := by
  have hdvd : ((8 : ℕ) : ℤ) ∣ digitalCircleEightWinding f := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, digitalCircleEightWinding_def, Int.cast_sum]
    let a : ZMod 8 → ZMod 8 := fun i ↦
      digitalCircleEightZModIso.symm (f (digitalCircleEightZModIso i))
    rw [Finset.sum_congr rfl fun i _ ↦
        zmodEightSignedDiff_cast_eq (zmodCycleGraph_eight_adjOrEq_succ hf i),
      Finset.sum_sub_distrib,
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod 8)) (fun i ↦ a (i + 1)) a (fun _ ↦ rfl),
      sub_self]
  exact hdvd

/-- Two digitally continuous self-maps `f, g` of `digitalCircleEightGraph` that remain pointwise
reflexively adjacent (`∀ x, AdjOrEq (f x) (g x)`) have equal discrete winding sums. -/
theorem digitalCircleEightWinding_eq_of_forall_adjOrEq
    {f g : ↥(digitalCircleEight : Set (Fin 2 → ℤ)) →
      ↥(digitalCircleEight : Set (Fin 2 → ℤ))}
    (hf : DigitalContinuous digitalCircleEightGraph digitalCircleEightGraph f)
    (hg : DigitalContinuous digitalCircleEightGraph digitalCircleEightGraph g)
    (hfg : ∀ x, digitalCircleEightGraph.AdjOrEq (f x) (g x)) :
    digitalCircleEightWinding f = digitalCircleEightWinding g := by
  let a : ZMod 8 → ZMod 8 := fun i ↦
    digitalCircleEightZModIso.symm (f (digitalCircleEightZModIso i))
  let b : ZMod 8 → ZMod 8 := fun i ↦
    digitalCircleEightZModIso.symm (g (digitalCircleEightZModIso i))
  let δ : ZMod 8 → ℤ := fun i ↦ zmodEightSignedDiff (a i) (b i)
  have hdiff : ∀ i : ZMod 8,
      zmodEightSignedDiff (b i) (b (i + 1)) - zmodEightSignedDiff (a i) (a (i + 1)) =
        δ (i + 1) - δ i := fun i ↦ by
    refine sub_eq_zero.mp (int_eq_zero_of_abs_le_four_of_zmod ?_ ?_)
    · have h1 := abs_zmodEightSignedDiff_le_one (b i) (b (i + 1))
      have h2 := abs_zmodEightSignedDiff_le_one (a i) (a (i + 1))
      have h3 := abs_zmodEightSignedDiff_le_one (a (i + 1)) (b (i + 1))
      have h4 := abs_zmodEightSignedDiff_le_one (a i) (b i)
      dsimp only [δ]; rw [abs_le] at h1 h2 h3 h4 ⊢; omega
    · push_cast
      rw [zmodEightSignedDiff_cast_eq (zmodCycleGraph_eight_adjOrEq_succ hg i),
        zmodEightSignedDiff_cast_eq (zmodCycleGraph_eight_adjOrEq_succ hf i)]
      dsimp only [δ]
      rw [zmodEightSignedDiff_cast_eq (zmodCycleGraph_eight_adjOrEq_of_adjOrEq
          (hfg (digitalCircleEightZModIso (i + 1)))),
        zmodEightSignedDiff_cast_eq (zmodCycleGraph_eight_adjOrEq_of_adjOrEq
          (hfg (digitalCircleEightZModIso i)))]
      ring
  have hsum : digitalCircleEightWinding g - digitalCircleEightWinding f = 0 := by
    rw [digitalCircleEightWinding_def, digitalCircleEightWinding_def, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ ↦ hdiff i, Finset.sum_sub_distrib,
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod 8)) (fun i ↦ δ (i + 1)) δ (fun _ ↦ rfl),
      sub_self]
  omega

/-- Reflexively adjacent maps in `digitalFnGraph digitalCircleEightGraph digitalCircleEightGraph`
have equal discrete winding sums. -/
theorem digitalCircleEightWinding_eq_of_fnGraph_adjOrEq
    {f g : DigitalContinuousMap digitalCircleEightGraph digitalCircleEightGraph}
    (hfg : (digitalFnGraph digitalCircleEightGraph digitalCircleEightGraph).AdjOrEq f g) :
    digitalCircleEightWinding f = digitalCircleEightWinding g :=
  digitalCircleEightWinding_eq_of_forall_adjOrEq f.digitalContinuous g.digitalContinuous
    fun x ↦ digitalFnGraph_adjOrEq_iff.mp hfg x x (adjOrEq_refl _ x)

/-- **Homotopy invariance of the discrete winding sum**: any two digitally homotopic self-maps
of `digitalCircleEightGraph` have the same `digitalCircleEightWinding`. -/
theorem DigitalHomotopic.digitalCircleEightWinding_eq
    {f g : ↥(digitalCircleEight : Set (Fin 2 → ℤ)) → ↥(digitalCircleEight : Set (Fin 2 → ℤ))}
    (H : DigitalHomotopic digitalCircleEightGraph digitalCircleEightGraph f g) :
    digitalCircleEightWinding f = digitalCircleEightWinding g := by
  rcases H with ⟨z, K, hK, h0, hz⟩
  have hstep : ∀ n : ℕ, (hn : (n : ℤ) ≤ z) → digitalCircleEightWinding f =
      digitalCircleEightWinding (fun x ↦ K (x, clampIcc z n)) := fun n ↦ by
    induction n with
    | zero => intro _; rw [show (fun x ↦ K (x, clampIcc z 0)) = f from
        funext fun x ↦ by rw [clampIcc_zero]; exact h0 x]
    | succ n ih =>
      intro hn1; rw [ih (by omega)]
      refine digitalCircleEightWinding_eq_of_forall_adjOrEq
        (digitalContinuous_slice_left hK (clampIcc z n))
        (digitalContinuous_slice_left hK (clampIcc z (n + 1))) fun x ↦
        digitalContinuous_iff_forall_adjOrEq.mp hK
          (strongProd_adjOrEq_iff.mpr ⟨adjOrEq_refl _ x, Or.inl (clampIcc_adj hn1)⟩)
  rw [hstep z le_rfl, show (fun x ↦ K (x, clampIcc z z)) = g from
    funext fun x ↦ by rw [clampIcc_end]; exact hz x]

/-- On `digitalCircleEightGraph`, `id` is not digitally homotopic to any constant map. -/
theorem not_digitalHomotopic_id_const_digitalCircleEight
    (c : ↥(digitalCircleEight : Set (Fin 2 → ℤ))) :
    ¬ DigitalHomotopic digitalCircleEightGraph digitalCircleEightGraph id (Function.const _ c) := by
  intro H; have hw := H.digitalCircleEightWinding_eq
  rw [digitalCircleEightWinding_id, digitalCircleEightWinding_const] at hw; omega

/-- The 8-point Kong digital circle `digitalCircleEightGraph` is not digitally contractible. -/
theorem not_digitalContractible_digitalCircleEightGraph :
    ¬ DigitalContractible digitalCircleEightGraph := by
  rintro ⟨c, H⟩; exact not_digitalHomotopic_id_const_digitalCircleEight c H

/-- Explicit 5-vertex arc starting at `k : ZMod 8` on `digitalCircleEight`. -/
@[expose] def digitalCircleEightArc (k : ZMod 8) :
    Set ↥(digitalCircleEight : Set (Fin 2 → ℤ)) :=
  Set.range fun t : Set.Icc (0 : ℤ) 4 ↦ digitalCircleEightZModIso (k + (t.val : ZMod 8))

/-- Definitional unfolding of `SimpleGraph.Digital.digitalCircleEightArc`. -/
theorem digitalCircleEightArc_def (k : ZMod 8) :
    digitalCircleEightArc k =
      Set.range fun t : Set.Icc (0 : ℤ) 4 ↦ digitalCircleEightZModIso (k + (t.val : ZMod 8)) := rfl

private lemma intCast_zmod8_sub_eq_of_Icc {a b c : ℤ}
    (ha : a ∈ Set.Icc (0 : ℤ) 4) (hb : b ∈ Set.Icc (0 : ℤ) 4) (hc : c = 0 ∨ c = 1) :
    (a : ZMod 8) - (b : ZMod 8) = (c : ZMod 8) ↔ a - b = c := by
  rw [Set.mem_Icc] at ha hb
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((a - b) - c) 8).mp
      (by push_cast; exact sub_eq_zero.mpr h)
    rcases hc with rfl | rfl <;> omega
  · have h' : ((a - b : ℤ) : ZMod 8) = (c : ZMod 8) := by rw [h]
    simpa using h'

private lemma zmod8_val_of_Icc (t : Set.Icc (0 : ℤ) 4) : ((t.val : ZMod 8).val : ℤ) = t.val := by
  set m := t.val.toNat
  have hm : (m : ℤ) = t.val := Int.toNat_of_nonneg t.property.1
  have hlt : m < 8 := by have := t.property.2; omega
  rw [← hm, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Every 5-vertex arc `digitalCircleEightArc k` is graph-isomorphic to
`digitalIntervalGraph 0 4`. -/
@[expose] def digitalCircleEightArcIso (k : ZMod 8) :
    digitalIntervalGraph 0 4 ≃g digitalCircleEightGraph.induce (digitalCircleEightArc k) where
  toEquiv :=
    { toFun := fun t ↦ ⟨digitalCircleEightZModIso (k + (t.val : ZMod 8)), ⟨t, rfl⟩⟩
      invFun := fun y ↦
        let j := digitalCircleEightZModIso.symm y.val - k
        ⟨min (j.val : ℤ) 4, ⟨le_min (Nat.cast_nonneg _) (by norm_num), min_le_right _ _⟩⟩
      left_inv := fun t ↦ Subtype.ext <| by
        dsimp only; rw [digitalCircleEightZModIso.symm_apply_apply, add_sub_cancel_left,
          zmod8_val_of_Icc, min_eq_left t.property.2]
      right_inv := fun y ↦ by
        obtain ⟨t, ht⟩ := y.property; apply Subtype.ext; dsimp only; rw [← ht]
        rw [digitalCircleEightZModIso.symm_apply_apply, add_sub_cancel_left,
          zmod8_val_of_Icc, min_eq_left t.property.2] }
  map_rel_iff' {t₁ t₂} := by
    change digitalCircleEightGraph.Adj (digitalCircleEightZModIso (k + (t₁.val : ZMod 8)))
      (digitalCircleEightZModIso (k + (t₂.val : ZMod 8))) ↔ (digitalIntervalGraph 0 4).Adj t₁ t₂
    rw [digitalCircleEightZModIso.map_rel_iff, zmodCycleGraph_adj, digitalIntervalGraph_adj,
      abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
    have he1 := intCast_zmod8_sub_eq_of_Icc t₁.property t₂.property (Or.inr rfl)
    have he2 := intCast_zmod8_sub_eq_of_Icc t₂.property t₁.property (Or.inr rfl)
    have he0 := intCast_zmod8_sub_eq_of_Icc t₁.property t₂.property (Or.inl rfl)
    simp only [Int.cast_one, Int.cast_zero, sub_eq_zero] at he1 he2 he0
    rw [show (k + (t₁.val : ZMod 8)) - (k + (t₂.val : ZMod 8)) =
        (t₁.val : ZMod 8) - (t₂.val : ZMod 8) by
      ring, show (k + (t₂.val : ZMod 8)) - (k + (t₁.val : ZMod 8)) =
          (t₂.val : ZMod 8) - (t₁.val : ZMod 8)
      by ring, he1, he2]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨fun heq ↦ ?_, ?_⟩⟩
    · rcases h with h | h <;> [left; right] <;> omega
    · rw [he0.mp (add_left_cancel heq)] at h; omega
    · rcases h with h | h <;> [left; right] <;> omega

/-- Every 5-vertex arc `digitalCircleEightGraph.induce (digitalCircleEightArc k)` is digitally
contractible. -/
theorem digitalContractible_digitalCircleEightArc (k : ZMod 8) :
    DigitalContractible (digitalCircleEightGraph.induce (digitalCircleEightArc k)) :=
  (DigitalHomotopyEquiv.ofIso (digitalCircleEightArcIso k)).digitalContractible_iff.mp
    (digitalContractible_digitalIntervalGraph (by norm_num))

/-- The inclusion `Subtype.val : digitalCircleEightArc k → digitalCircleEight` is digitally
nullhomotopic. -/
theorem digitalNullhomotopic_subtypeVal_digitalCircleEightArc (k : ZMod 8) :
    DigitalNullhomotopic (digitalCircleEightGraph.induce (digitalCircleEightArc k))
      digitalCircleEightGraph Subtype.val :=
  (digitalContractible_digitalCircleEightArc k).digitalNullhomotopic_of_domain
    (digitalContinuous_subtypeVal digitalCircleEightGraph (digitalCircleEightArc k))

/-- Explicit two-arc nullhomotopic cover of `digitalCircleEight` by `arc₀ = image {0, 1, 2, 3, 4}`
and `arc₁ = image {4, 5, 6, 7, 0}`. -/
theorem exists_two_arc_nullhomotopic_cover_digitalCircleEight :
    ∃ X₀ X₁ : Set ↥(digitalCircleEight : Set (Fin 2 → ℤ)), X₀ ∪ X₁ = Set.univ ∧
      DigitalNullhomotopic (digitalCircleEightGraph.induce X₀)
        digitalCircleEightGraph Subtype.val ∧
      DigitalNullhomotopic (digitalCircleEightGraph.induce X₁)
        digitalCircleEightGraph Subtype.val := by
  refine ⟨digitalCircleEightArc 0, digitalCircleEightArc 4, ?_,
    digitalNullhomotopic_subtypeVal_digitalCircleEightArc 0,
    digitalNullhomotopic_subtypeVal_digitalCircleEightArc 4⟩
  ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
  let i : ZMod 8 := digitalCircleEightZModIso.symm x
  have hi : digitalCircleEightZModIso i = x := digitalCircleEightZModIso.apply_symm_apply x
  have hval : i.val < 8 := ZMod.val_lt i
  by_cases hle : i.val ≤ 4
  · left; refine ⟨⟨(i.val : ℤ), ⟨Nat.cast_nonneg _, by omega⟩⟩, ?_⟩
    simpa [zero_add, ZMod.natCast_zmod_val] using hi
  · right; refine ⟨⟨(i.val : ℤ) - 4, ⟨by omega, by omega⟩⟩, ?_⟩
    simpa [show (4 : ZMod 8) + (((i.val : ℤ) - 4 : ℤ) : ZMod 8) = i by
      push_cast; rw [add_sub_cancel, ZMod.natCast_zmod_val]] using hi

end WindingAndNonContractible

/-! ### 3. The 4-Point Unit Square: c₁-Rigidity versus c₂-Contractibility -/

section UnitSquare

/-- The 4-point unit square $Q_4 = \{0, 1\}^2 \subseteq \mathbb{Z}^2$ as a `Finset`. -/
@[expose] def digitalUnitSquare : Finset (Fin 2 → ℤ) :=
  {![0, 0], ![1, 0], ![1, 1], ![0, 1]}

/-- Definitional unfolding of `SimpleGraph.Digital.digitalUnitSquare`. -/
theorem digitalUnitSquare_def :
    digitalUnitSquare = ({![0, 0], ![1, 0], ![1, 1], ![0, 1]} : Finset (Fin 2 → ℤ)) := rfl

/-- Membership in `digitalUnitSquare` is `x i ∈ [0, 1]_ℤ` for every `i : Fin 2`. -/
@[simp, grind =] theorem mem_digitalUnitSquare {x : Fin 2 → ℤ} :
    x ∈ digitalUnitSquare ↔ ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℤ) 1 := by
  rw [digitalUnitSquare_def]
  simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_Icc, Fin.forall_fin_two]
  refine ⟨by rintro (rfl | rfl | rfl | rfl) <;> norm_num, fun ⟨h0, h1⟩ ↦ ?_⟩
  rcases (by have := h0.1; have := h0.2; omega : x 0 = 0 ∨ x 0 = 1) with hx0 | hx0 <;>
    rcases (by have := h1.1; have := h1.2; omega : x 1 = 0 ∨ x 1 = 1) with hx1 | hx1
  · left; ext i; fin_cases i <;> simp [hx0, hx1]
  · right; right; right; ext i; fin_cases i <;> simp [hx0, hx1]
  · right; left; ext i; fin_cases i <;> simp [hx0, hx1]
  · right; right; left; ext i; fin_cases i <;> simp [hx0, hx1]

/-- `digitalUnitSquare` has cardinality `4`. -/
theorem digitalUnitSquare_card : digitalUnitSquare.card = 4 := by decide

/-- The `c₁`-induced (4-adjacency) graph on `digitalUnitSquare`. -/
@[expose] def digitalUnitSquareC1Graph : SimpleGraph ↥(digitalUnitSquare : Set (Fin 2 → ℤ)) :=
  (digitalGridGraph 2 1).induce (digitalUnitSquare : Set (Fin 2 → ℤ))

/-- Definitional unfolding of `SimpleGraph.Digital.digitalUnitSquareC1Graph`. -/
theorem digitalUnitSquareC1Graph_def :
    digitalUnitSquareC1Graph = (digitalGridGraph 2 1).induce (digitalUnitSquare : Set (Fin 2 → ℤ))
    := rfl

/-- Adjacency characterization for `SimpleGraph.Digital.digitalUnitSquareC1Graph`. -/
@[simp, grind =] theorem digitalUnitSquareC1Graph_adj
    {x y : ↥(digitalUnitSquare : Set (Fin 2 → ℤ))} :
    digitalUnitSquareC1Graph.Adj x y ↔ (digitalGridGraph 2 1).Adj x.val y.val := Iff.rfl

/-- The `c₂`-induced (8-adjacency) graph on `digitalUnitSquare`. -/
@[expose] def digitalUnitSquareC2Graph : SimpleGraph ↥(digitalUnitSquare : Set (Fin 2 → ℤ)) :=
  (digitalGridGraph 2 2).induce (digitalUnitSquare : Set (Fin 2 → ℤ))

/-- Definitional unfolding of `SimpleGraph.Digital.digitalUnitSquareC2Graph`. -/
theorem digitalUnitSquareC2Graph_def :
    digitalUnitSquareC2Graph = (digitalGridGraph 2 2).induce (digitalUnitSquare : Set (Fin 2 → ℤ))
    := rfl

/-- Under `c₂`-adjacency, `digitalUnitSquareC2Graph` is the complete graph `⊤`. -/
@[simp] theorem digitalUnitSquareC2Graph_eq_top : digitalUnitSquareC2Graph = ⊤ := by
  ext x y
  simp only [digitalUnitSquareC2Graph_def, induce_adj, digitalGridGraph_self_adj, top_adj, ne_eq,
    Subtype.coe_inj]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, fun i ↦ ?_⟩⟩
  have hx := mem_digitalUnitSquare.mp (Finset.mem_coe.mp x.property) i
  have hy := mem_digitalUnitSquare.mp (Finset.mem_coe.mp y.property) i
  rw [Set.mem_Icc] at hx hy; omega

/-- Origin vertex `(0, 0)` of `digitalUnitSquare`. -/
@[expose] def digitalUnitSquareOrigin : ↥(digitalUnitSquare : Set (Fin 2 → ℤ)) :=
  ⟨![0, 0], Finset.mem_coe.mpr (mem_digitalUnitSquare.mpr fun i ↦ by fin_cases i <;> simp)⟩

/-- Definitional unfolding of `SimpleGraph.Digital.digitalUnitSquareOrigin`. -/
theorem digitalUnitSquareOrigin_def :
    digitalUnitSquareOrigin =
      ⟨![0, 0], Finset.mem_coe.mpr (mem_digitalUnitSquare.mpr fun i ↦ by fin_cases i <;> simp)⟩ :=
  rfl

/-- Underlying coordinate value of `SimpleGraph.Digital.digitalUnitSquareOrigin`. -/
@[simp, grind =] theorem digitalUnitSquareOrigin_coe :
    (digitalUnitSquareOrigin : Fin 2 → ℤ) = ![0, 0] := rfl

private lemma digitalUnitSquareC1Graph_adjOrEq_iff
    {x y : ↥(digitalUnitSquare : Set (Fin 2 → ℤ))} :
    digitalUnitSquareC1Graph.AdjOrEq x y ↔ |x.val 0 - y.val 0| + |x.val 1 - y.val 1| ≤ 1 := by
  rw [adjOrEq_iff, digitalUnitSquareC1Graph_adj, digitalGridGraph_one,
    intLatticeGraph_adj, Fin.sum_univ_two, Subtype.ext_iff, funext_iff, Fin.forall_fin_two]
  change (|x.val 0 - y.val 0| + |x.val 1 - y.val 1| = 1 ∨ (x.val 0 = y.val 0 ∧ x.val 1 = y.val 1)) ↔
    |x.val 0 - y.val 0| + |x.val 1 - y.val 1| ≤ 1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h
    · omega
    · simp [h]
  · have h0 := abs_nonneg (x.val 0 - y.val 0); have h1 := abs_nonneg (x.val 1 - y.val 1)
    rcases (by omega : |x.val 0 - y.val 0| + |x.val 1 - y.val 1| = 1 ∨
        |x.val 0 - y.val 0| + |x.val 1 - y.val 1| = 0) with hs | hs
    · exact Or.inl hs
    · exact Or.inr ⟨sub_eq_zero.mp (abs_eq_zero.mp (by omega)),
        sub_eq_zero.mp (abs_eq_zero.mp (by omega))⟩

private lemma adjOrEq_reachable {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.AdjOrEq u v) :
    G.Reachable u v := h.elim Adj.reachable (· ▸ Reachable.refl u)

/-- The `c₁`-induced unit square `digitalUnitSquareC1Graph` is connected. -/
theorem connected_digitalUnitSquareC1Graph : digitalUnitSquareC1Graph.Connected := by
  have hreach : ∀ u : ↥(digitalUnitSquare : Set (Fin 2 → ℤ)),
      digitalUnitSquareC1Graph.Reachable digitalUnitSquareOrigin u := fun u ↦ by
    have hu0 := (Set.mem_Icc).mp (mem_digitalUnitSquare.mp (Finset.mem_coe.mp u.property) 0)
    have hu1 := (Set.mem_Icc).mp (mem_digitalUnitSquare.mp (Finset.mem_coe.mp u.property) 1)
    let u' : ↥(digitalUnitSquare : Set (Fin 2 → ℤ)) :=
      ⟨![u.val 0, 0], Finset.mem_coe.mpr (mem_digitalUnitSquare.mpr fun i ↦ by
        fin_cases i <;> simp [Set.mem_Icc, hu0.1, hu0.2])⟩
    have h1 : digitalUnitSquareC1Graph.AdjOrEq digitalUnitSquareOrigin u' :=
      digitalUnitSquareC1Graph_adjOrEq_iff.mpr <| by
        simp [digitalUnitSquareOrigin_coe, u', abs_of_nonneg hu0.1, hu0.2]
    have h2 : digitalUnitSquareC1Graph.AdjOrEq u' u :=
      digitalUnitSquareC1Graph_adjOrEq_iff.mpr <| by simp [u', abs_of_nonneg hu1.1, hu1.2]
    exact (adjOrEq_reachable h1).trans (adjOrEq_reachable h2)
  exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v),
          nonempty := ⟨digitalUnitSquareOrigin⟩ }

/-- The `c₂`-induced unit square `digitalUnitSquareC2Graph` is connected. -/
theorem connected_digitalUnitSquareC2Graph : digitalUnitSquareC2Graph.Connected :=
  connected_digitalUnitSquareC1Graph.mono (fun _ _ hadj ↦ digitalGridGraph_mono (by norm_num) hadj)

/-- On `digitalUnitSquareC2Graph`, `id` is digitally homotopic in `1` step to the constant map at
`digitalUnitSquareOrigin`. -/
theorem digitalHomotopic_id_const_digitalUnitSquareC2 :
    DigitalHomotopic digitalUnitSquareC2Graph digitalUnitSquareC2Graph
      id (Function.const _ digitalUnitSquareOrigin) := by
  refine ⟨1, fun p ↦ if p.2.val = 0 then p.1 else digitalUnitSquareOrigin, ?_,
    fun x ↦ by simp, fun x ↦ by simp⟩
  rw [digitalUnitSquareC2Graph_eq_top]; exact digitalContinuous_top_right _ _

/-- The `c₂`-induced unit square `digitalUnitSquareC2Graph` is digitally contractible. -/
theorem digitalContractible_digitalUnitSquareC2Graph :
    DigitalContractible digitalUnitSquareC2Graph :=
  ⟨digitalUnitSquareOrigin, digitalHomotopic_id_const_digitalUnitSquareC2⟩

private lemma eq_of_forall_adjOrEq_digitalUnitSquareC1
    {x y : ↥(digitalUnitSquare : Set (Fin 2 → ℤ))}
    (h : ∀ u : ↥(digitalUnitSquare : Set (Fin 2 → ℤ)),
      digitalUnitSquareC1Graph.AdjOrEq x u → digitalUnitSquareC1Graph.AdjOrEq u y) : y = x := by
  have hx0 := (Set.mem_Icc).mp (mem_digitalUnitSquare.mp (Finset.mem_coe.mp x.property) 0)
  have hx1 := (Set.mem_Icc).mp (mem_digitalUnitSquare.mp (Finset.mem_coe.mp x.property) 1)
  have hy0 := (Set.mem_Icc).mp (mem_digitalUnitSquare.mp (Finset.mem_coe.mp y.property) 0)
  have hy1 := (Set.mem_Icc).mp (mem_digitalUnitSquare.mp (Finset.mem_coe.mp y.property) 1)
  rcases (by omega : x.val 0 = 0 ∨ x.val 0 = 1) with hx0e | hx0e <;>
    rcases (by omega : x.val 1 = 0 ∨ x.val 1 = 1) with hx1e | hx1e
  all_goals
    let u₁ : ↥(digitalUnitSquare : Set (Fin 2 → ℤ)) := ⟨![1 - x.val 0, x.val 1],
      Finset.mem_coe.mpr (mem_digitalUnitSquare.mpr fun i ↦ by fin_cases i <;> simp [hx0e, hx1e])⟩
    let u₂ : ↥(digitalUnitSquare : Set (Fin 2 → ℤ)) := ⟨![x.val 0, 1 - x.val 1],
      Finset.mem_coe.mpr (mem_digitalUnitSquare.mpr fun i ↦ by fin_cases i <;> simp [hx0e, hx1e])⟩
    have hxy := digitalUnitSquareC1Graph_adjOrEq_iff.mp (h x (adjOrEq_refl _ x))
    have hu1 := digitalUnitSquareC1Graph_adjOrEq_iff.mp (h u₁ <|
      digitalUnitSquareC1Graph_adjOrEq_iff.mpr (by simp [u₁, hx0e, hx1e]))
    have hu2 := digitalUnitSquareC1Graph_adjOrEq_iff.mp (h u₂ <|
      digitalUnitSquareC1Graph_adjOrEq_iff.mpr (by simp [u₂, hx0e, hx1e]))
    simp only [hx0e, hx1e] at hxy
    simp only [u₁, Matrix.cons_val_zero, Matrix.cons_val_one, hx0e, hx1e] at hu1
    simp only [u₂, Matrix.cons_val_zero, Matrix.cons_val_one, hx0e, hx1e] at hu2
    norm_num at hxy hu1 hu2
    rw [abs_of_nonneg hy0.1, abs_of_nonneg hy1.1, abs_of_nonneg (by omega : 0 ≤ 1 - y.val 0),
      abs_of_nonneg (by omega : 0 ≤ 1 - y.val 1)] at *
    apply Subtype.ext; ext i; fin_cases i
    · change y.val 0 = x.val 0; omega
    · change y.val 1 = x.val 1; omega

/-- **Rigidity of `id` on `digitalUnitSquareC1Graph`**: every digital homotopy starting at `id` on
`(Q₄, c₁)` is stationary at all times `t` and all vertices `x`. -/
theorem eq_fst_of_digitalHomotopy_id_digitalUnitSquareC1 {z : ℕ}
    {K : ↥(digitalUnitSquare : Set (Fin 2 → ℤ)) × Set.Icc (0 : ℤ) (z : ℤ) →
      ↥(digitalUnitSquare : Set (Fin 2 → ℤ))}
    (hK : DigitalContinuous (digitalUnitSquareC1Graph ⊠ digitalIntervalGraph 0 (z : ℤ))
      digitalUnitSquareC1Graph K)
    (h0 : ∀ x, K (x, digitalIntervalZero z) = x)
    (t : Set.Icc (0 : ℤ) (z : ℤ)) (x : ↥(digitalUnitSquare : Set (Fin 2 → ℤ))) :
    K (x, t) = x := by
  have hstep : ∀ (n : ℕ), (n : ℤ) ≤ z → ∀ (v : ↥(digitalUnitSquare : Set (Fin 2 → ℤ))),
      K (v, clampIcc z n) = v := fun n ↦ by
    induction n with
    | zero => intro _ v; simpa [clampIcc_zero] using h0 v
    | succ n ih =>
      intro hn1 v; refine eq_of_forall_adjOrEq_digitalUnitSquareC1 fun u huv ↦ ?_
      rw [← ih (by omega) u]
      exact digitalContinuous_iff_forall_adjOrEq.mp hK
        (strongProd_adjOrEq_iff.mpr ⟨adjOrEq_symm huv, Or.inl (clampIcc_adj hn1)⟩)
  have hn_eq : (t.val.toNat : ℤ) = t.val := Int.toNat_of_nonneg t.property.1
  simpa only [clampIcc_toNat_eq t] using hstep t.val.toNat (hn_eq ▸ t.property.2) x

/-- A map `f` on `digitalUnitSquareC1Graph` is digitally homotopic to `id` iff `f = id`. -/
theorem digitalHomotopic_id_iff_eq_digitalUnitSquareC1
    {f : ↥(digitalUnitSquare : Set (Fin 2 → ℤ)) → ↥(digitalUnitSquare : Set (Fin 2 → ℤ))} :
    DigitalHomotopic digitalUnitSquareC1Graph digitalUnitSquareC1Graph id f ↔ f = id :=
  ⟨fun ⟨_, _, hK, h0, hz⟩ ↦ funext fun x ↦
    hz x ▸ eq_fst_of_digitalHomotopy_id_digitalUnitSquareC1 hK h0 _ x,
   fun h ↦ DigitalHomotopic.of_eq (digitalContinuous_id _) h.symm⟩

/-- On `digitalUnitSquareC1Graph`, `id` is not digitally homotopic to any constant map. -/
theorem not_digitalHomotopic_id_const_digitalUnitSquareC1
    (c : ↥(digitalUnitSquare : Set (Fin 2 → ℤ))) :
    ¬ DigitalHomotopic digitalUnitSquareC1Graph digitalUnitSquareC1Graph
      id (Function.const _ c) := by
  intro H; have heq := digitalHomotopic_id_iff_eq_digitalUnitSquareC1.mp H
  let v11 : ↥(digitalUnitSquare : Set (Fin 2 → ℤ)) :=
    ⟨![1, 1], Finset.mem_coe.mpr (mem_digitalUnitSquare.mpr fun i ↦ by fin_cases i <;> simp)⟩
  have hne : digitalUnitSquareOrigin ≠ v11 := fun h ↦ by
    have h0 := congrFun (congrArg Subtype.val h) 0
    simp only [digitalUnitSquareOrigin_coe, v11, Matrix.cons_val_zero] at h0; omega
  exact hne ((congrFun heq digitalUnitSquareOrigin).symm.trans (congrFun heq v11))

/-- The `c₁`-induced unit square `digitalUnitSquareC1Graph` is not digitally contractible. -/
theorem not_digitalContractible_digitalUnitSquareC1Graph :
    ¬ DigitalContractible digitalUnitSquareC1Graph := by
  rintro ⟨c, H⟩; exact not_digitalHomotopic_id_const_digitalUnitSquareC1 c H

end UnitSquare

/-! ### 4. Universal Digital Covering Fibration ℤ → C₈ -/

section WrappingFibration

/-- Periodic wrapping map `(ℤ, intLineGraph) → (digitalCircleEight, digitalCircleEightGraph)`
sending `n ↦ digitalCircleEightZModIso (n : ZMod 8)`. -/
@[expose] def digitalCircleEightCover (n : ℤ) : ↥(digitalCircleEight : Set (Fin 2 → ℤ)) :=
  digitalCircleEightZModIso (n : ZMod 8)

/-- Definitional unfolding of `SimpleGraph.Digital.digitalCircleEightCover`. -/
theorem digitalCircleEightCover_def (n : ℤ) :
    digitalCircleEightCover n = digitalCircleEightZModIso (n : ZMod 8) := rfl

/-- Evaluation of `SimpleGraph.Digital.digitalCircleEightCover` at an integer `n`. -/
@[simp, grind =] theorem digitalCircleEightCover_apply (n : ℤ) :
    digitalCircleEightCover n = digitalCircleEightZModIso (n : ZMod 8) := rfl

/-- The periodic wrapping map `digitalCircleEightCover` is surjective. -/
theorem surjective_digitalCircleEightCover : Function.Surjective digitalCircleEightCover := fun y ↦
  ⟨((digitalCircleEightZModIso.symm y).val : ℤ), by
    simp only [digitalCircleEightCover_apply, Int.cast_natCast, ZMod.natCast_zmod_val,
      digitalCircleEightZModIso.apply_symm_apply]⟩

/-- The periodic wrapping map `digitalCircleEightCover` is digitally continuous from
`intLineGraph` to `digitalCircleEightGraph`. -/
theorem digitalContinuous_digitalCircleEightCover :
    DigitalContinuous intLineGraph digitalCircleEightGraph digitalCircleEightCover := by
  intro n m hnm; rw [intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hnm
  refine Or.inr (digitalCircleEightZModIso.map_rel_iff.mpr ⟨fun heq ↦ ?_, ?_⟩)
  · obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (n - m) 8).mp
      (by push_cast; exact sub_eq_zero.mpr heq); omega
  · rcases hnm with h | h
    · left; simpa using (by rw [h]; rfl : ((n - m : ℤ) : ZMod 8) = 1)
    · right; simpa using (by rw [show m - n = 1 by omega]; rfl : ((m - n : ℤ) : ZMod 8) = 1)

private def liftCircleEightTrack {B : Type*} {z : ℕ} (k : B → ℤ)
    (K : B × Set.Icc (0 : ℤ) (z : ℤ) → ↥(digitalCircleEight : Set (Fin 2 → ℤ)))
    (b : B) : ℕ → ℤ
  | 0 => k b
  | n + 1 => liftCircleEightTrack k K b n + zmodEightSignedDiff
      (digitalCircleEightZModIso.symm (K (b, clampIcc z n)))
      (digitalCircleEightZModIso.symm (K (b, clampIcc z (n + 1))))

private lemma abs_liftCircleEightTrack_sub_succ_le_one {B : Type*} {z : ℕ} (k : B → ℤ)
    (K : B × Set.Icc (0 : ℤ) (z : ℤ) → ↥(digitalCircleEight : Set (Fin 2 → ℤ)))
    (b : B) (n : ℕ) : |liftCircleEightTrack k K b n - liftCircleEightTrack k K b (n + 1)| ≤ 1 := by
  dsimp only [liftCircleEightTrack]
  have hΔ := abs_zmodEightSignedDiff_le_one (digitalCircleEightZModIso.symm (K (b, clampIcc z n)))
    (digitalCircleEightZModIso.symm (K (b, clampIcc z (n + 1))))
  rw [abs_le] at hΔ ⊢; omega

private lemma int_abs_le_one_of_abs_le_three_of_zmod_diff {d r : ℤ}
    (hd : |d| ≤ 3) (hr : |r| ≤ 1) (hmod : (d : ZMod 8) = (r : ZMod 8)) : |d| ≤ 1 := by
  have habs : |d - r| ≤ 4 := by rw [abs_le] at hd hr ⊢; omega
  have heq := sub_eq_zero.mp (int_eq_zero_of_abs_le_four_of_zmod habs
    (by push_cast; exact sub_eq_zero.mpr hmod))
  rwa [heq]

private lemma zmod_diff_eq_signedDiff_of_cover_adjOrEq {n m : ℤ}
    (hadj : digitalCircleEightGraph.AdjOrEq (digitalCircleEightCover n)
      (digitalCircleEightCover m)) : ((m - n : ℤ) : ZMod 8) = (zmodEightSignedDiff
      (digitalCircleEightZModIso.symm (digitalCircleEightCover n))
      (digitalCircleEightZModIso.symm (digitalCircleEightCover m)) : ZMod 8) := by
  have hcycle : (zmodCycleGraph 8).AdjOrEq (n : ZMod 8) (m : ZMod 8) := by
    rcases hadj with h | h
    · exact Or.inl (digitalCircleEightZModIso.map_rel_iff.mp h)
    · exact Or.inr (digitalCircleEightZModIso.injective h)
  simpa [digitalCircleEightCover_apply, digitalCircleEightZModIso.symm_apply_apply] using
    (zmodEightSignedDiff_cast_eq hcycle).symm

private lemma liftCircleEightTrack_proj {B : Type*} {δ : SimpleGraph B} {z : ℕ}
    {k : B → ℤ} {K : B × Set.Icc (0 : ℤ) (z : ℤ) → ↥(digitalCircleEight : Set (Fin 2 → ℤ))}
    (hK : DigitalContinuous (δ ⊠ digitalIntervalGraph 0 (z : ℤ)) digitalCircleEightGraph K)
    (hcomm : ∀ b, digitalCircleEightCover (k b) = K (b, digitalIntervalZero z))
    (n : ℕ) (hn : (n : ℤ) ≤ z) (b : B) :
    digitalCircleEightCover (liftCircleEightTrack k K b n) = K (b, clampIcc z n) := by
  induction n with
  | zero => simpa [liftCircleEightTrack, clampIcc_zero] using hcomm b
  | succ n ih =>
    have hcast_prev : (liftCircleEightTrack k K b n : ZMod 8) =
        digitalCircleEightZModIso.symm (K (b, clampIcc z n)) := by
      rw [← ih (by omega), digitalCircleEightCover_apply,
        digitalCircleEightZModIso.symm_apply_apply]
    have hK_adj : digitalCircleEightGraph.AdjOrEq (K (b, clampIcc z n))
        (K (b, clampIcc z (n + 1))) := digitalContinuous_iff_forall_adjOrEq.mp hK
      (strongProd_adjOrEq_iff.mpr ⟨adjOrEq_refl _ b, Or.inl (clampIcc_adj hn)⟩)
    have hcast_succ : (liftCircleEightTrack k K b (n + 1) : ZMod 8) =
        digitalCircleEightZModIso.symm (K (b, clampIcc z (n + 1))) := by
      dsimp only [liftCircleEightTrack]; push_cast
      rw [hcast_prev, zmodEightSignedDiff_cast_eq
        (zmodCycleGraph_eight_adjOrEq_of_adjOrEq hK_adj)]
      exact add_sub_cancel _ _
    rw [digitalCircleEightCover_apply, hcast_succ, digitalCircleEightZModIso.apply_symm_apply]

private lemma liftCircleEightTrack_spatial {B : Type*} {δ : SimpleGraph B} {z : ℕ}
    {k : B → ℤ} {K : B × Set.Icc (0 : ℤ) (z : ℤ) → ↥(digitalCircleEight : Set (Fin 2 → ℤ))}
    (hk : DigitalContinuous δ intLineGraph k)
    (hK : DigitalContinuous (δ ⊠ digitalIntervalGraph 0 (z : ℤ)) digitalCircleEightGraph K)
    (hcomm : ∀ b, digitalCircleEightCover (k b) = K (b, digitalIntervalZero z))
    (n : ℕ) (hn : (n : ℤ) ≤ z) {b b' : B} (hbb' : δ.AdjOrEq b b') :
    |liftCircleEightTrack k K b n - liftCircleEightTrack k K b' n| ≤ 1 := by
  induction n with
  | zero =>
    have hadj := digitalContinuous_iff_forall_adjOrEq.mp hk hbb'
    rw [adjOrEq_iff, intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hadj
    dsimp only [liftCircleEightTrack]; rw [abs_le]; omega
  | succ n ih =>
    have ihb := ih (by omega)
    have hΔb := abs_zmodEightSignedDiff_le_one (digitalCircleEightZModIso.symm
      (K (b, clampIcc z n))) (digitalCircleEightZModIso.symm (K (b, clampIcc z (n + 1))))
    have hΔb' := abs_zmodEightSignedDiff_le_one (digitalCircleEightZModIso.symm
      (K (b', clampIcc z n))) (digitalCircleEightZModIso.symm (K (b', clampIcc z (n + 1))))
    have hbound : |liftCircleEightTrack k K b (n + 1) -
        liftCircleEightTrack k K b' (n + 1)| ≤ 3 := by
      dsimp only [liftCircleEightTrack]; rw [abs_le] at ihb hΔb hΔb' ⊢; omega
    have hK_adj : digitalCircleEightGraph.AdjOrEq (K (b', clampIcc z (n + 1)))
        (K (b, clampIcc z (n + 1))) := digitalContinuous_iff_forall_adjOrEq.mp hK
      (strongProd_adjOrEq_iff.mpr ⟨adjOrEq_symm hbb', adjOrEq_refl _ (clampIcc z (n + 1))⟩)
    rw [← liftCircleEightTrack_proj hK hcomm (n + 1) hn b',
      ← liftCircleEightTrack_proj hK hcomm (n + 1) hn b] at hK_adj
    exact int_abs_le_one_of_abs_le_three_of_zmod_diff hbound
      (abs_zmodEightSignedDiff_le_one _ _) (zmod_diff_eq_signedDiff_of_cover_adjOrEq hK_adj)

/-- **Universal digital covering fibration**: `digitalCircleEightCover : ℤ → C_8` satisfies
`IsDigitalFibration intLineGraph digitalCircleEightGraph digitalCircleEightCover`. -/
theorem isDigitalFibration_digitalCircleEightCover :
    IsDigitalFibration intLineGraph digitalCircleEightGraph digitalCircleEightCover := by
  refine ⟨digitalContinuous_digitalCircleEightCover, fun B δ z k K hk hK hcomm ↦ ?_⟩
  let K' : B × Set.Icc (0 : ℤ) (z : ℤ) → ℤ := fun p ↦ liftCircleEightTrack k K p.1 p.2.val.toNat
  refine ⟨K', fun p q hpq ↦ ?_, fun x ↦ ?_, fun b ↦ ?_⟩
  · -- Step 1: bound `|K' p - K' q| ≤ 3`, then tighten to `≤ 1` via `ZMod 8`.
    obtain ⟨hbb', htt'⟩ := strongProd_adjOrEq_iff.mp (Or.inl hpq)
    rw [digitalIntervalGraph_adjOrEq_iff] at htt'
    set n := p.2.val.toNat; set m := q.2.val.toNat
    have hn_eq : (n : ℤ) = p.2.val := Int.toNat_of_nonneg p.2.property.1
    have hm_eq : (m : ℤ) = q.2.val := Int.toNat_of_nonneg q.2.property.1
    have hsp := liftCircleEightTrack_spatial hk hK hcomm n (hn_eq ▸ p.2.property.2) hbb'
    have htime : |liftCircleEightTrack k K q.1 n - liftCircleEightTrack k K q.1 m| ≤ 1 := by
      rcases (by rw [abs_le] at htt'; omega : n = m ∨ m = n + 1 ∨ n = m + 1) with h | h | h
      · rw [h]; simp
      · rw [h]; exact abs_liftCircleEightTrack_sub_succ_le_one k K q.1 n
      · rw [h, abs_sub_comm]; exact abs_liftCircleEightTrack_sub_succ_le_one k K q.1 m
    have hbound : |K' p - K' q| ≤ 3 := by
      change |liftCircleEightTrack k K p.1 n - liftCircleEightTrack k K q.1 m| ≤ 3
      rw [abs_le] at hsp htime ⊢; omega
    have hK_adj := digitalCircleEightGraph.adjOrEq_symm (hK.adjOrEq hpq)
    rw [← show digitalCircleEightCover (K' p) = K p by
          simpa [K', n, clampIcc_toNat_eq p.2] using
            liftCircleEightTrack_proj hK hcomm n (hn_eq ▸ p.2.property.2) p.1,
        ← show digitalCircleEightCover (K' q) = K q by
          simpa [K', m, clampIcc_toNat_eq q.2] using
            liftCircleEightTrack_proj hK hcomm m (hm_eq ▸ q.2.property.2) q.1] at hK_adj
    have h1 := int_abs_le_one_of_abs_le_three_of_zmod_diff hbound
      (abs_zmodEightSignedDiff_le_one _ _) (zmod_diff_eq_signedDiff_of_cover_adjOrEq hK_adj)
    rw [intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; rw [abs_le] at h1
    omega
  · -- Step 2: verify `digitalCircleEightCover (K' x) = K x` and initial condition at `t = 0`.
    have hn_eq : (x.2.val.toNat : ℤ) = x.2.val := Int.toNat_of_nonneg x.2.property.1
    simpa [K', clampIcc_toNat_eq x.2] using
      liftCircleEightTrack_proj hK hcomm x.2.val.toNat (hn_eq ▸ x.2.property.2) x.1
  · simp [K', liftCircleEightTrack]

/-- **Uniqueness of homotopy lifts** along `digitalCircleEightCover`: any two digitally continuous
lifts `K₁, K₂ : B × [0, z]_ℤ → ℤ` sharing the same base slice and projection coincide. -/
theorem eq_of_isLift_digitalCircleEightCover {B : Type*} {δ : SimpleGraph B} {z : ℕ}
    {K₁ K₂ : B × Set.Icc (0 : ℤ) (z : ℤ) → ℤ}
    (hK₁ : DigitalContinuous (δ ⊠ digitalIntervalGraph 0 (z : ℤ)) intLineGraph K₁)
    (hK₂ : DigitalContinuous (δ ⊠ digitalIntervalGraph 0 (z : ℤ)) intLineGraph K₂)
    (hproj : ∀ x, digitalCircleEightCover (K₁ x) = digitalCircleEightCover (K₂ x))
    (hinit : ∀ b, K₁ (b, digitalIntervalZero z) = K₂ (b, digitalIntervalZero z)) :
    K₁ = K₂ := by
  have hnat : ∀ (n : ℕ), (n : ℤ) ≤ z → ∀ (b : B),
      K₁ (b, clampIcc z n) = K₂ (b, clampIcc z n) := fun n ↦ by
    induction n with
    | zero => intro _ b; simpa [clampIcc_zero] using hinit b
    | succ n ih =>
      intro hn1 b
      have hadj : (δ ⊠ digitalIntervalGraph 0 (z : ℤ)).AdjOrEq
          (b, clampIcc z n) (b, clampIcc z (n + 1)) :=
        strongProd_adjOrEq_iff.mpr ⟨adjOrEq_refl _ b, Or.inl (clampIcc_adj hn1)⟩
      have hs₁ := digitalContinuous_iff_forall_adjOrEq.mp hK₁ hadj
      have hs₂ := digitalContinuous_iff_forall_adjOrEq.mp hK₂ hadj
      rw [adjOrEq_iff, intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hs₁ hs₂
      have ihb := ih (by omega) b
      refine sub_eq_zero.mp (int_eq_zero_of_abs_le_four_of_zmod (by
        rw [abs_le]
        rcases hs₁ with (h1 | h1) | h1 <;> rcases hs₂ with (h2 | h2) | h2 <;> omega) ?_)
      have hp := congrArg digitalCircleEightZModIso.symm (hproj (b, clampIcc z (n + 1)))
      simp only [digitalCircleEightCover_apply, digitalCircleEightZModIso.symm_apply_apply] at hp
      push_cast; exact sub_eq_zero.mpr hp
  ext ⟨b, t⟩
  have hn_eq : (t.val.toNat : ℤ) = t.val := Int.toNat_of_nonneg t.property.1
  simpa only [clampIcc_toNat_eq t] using hnat t.val.toNat (hn_eq ▸ t.property.2) b

end WrappingFibration

end SimpleGraph.Digital
