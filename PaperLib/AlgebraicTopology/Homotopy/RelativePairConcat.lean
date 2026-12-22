module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.Pair.Class
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Cube.Pair

import PaperLib.AlgebraicTopology.Homotopy.Basic
import TauCeti.Algebra.Homology.Kronecker
import TauCeti.Algebra.Homology.PrincipalIdealRing
import TauCeti.AlgebraicTopology.Homotopy.Relative.Hurewicz

/-!
# Vertical Concatenation of Cube Pair Maps and Collar-Slide Multiplicativity

For continuous maps `A, C : C(I × (I^N), Y)` sending the relative cube boundary
`Cube.prodBoundary N` into a subspace `B ⊆ Y` and agreeing along `A (1, w) = C (0, w)` for all
`w : I^N`, `TauCeti.cubeVertTrans A C hglue` concatenates `A` and `C` along the distinguished
relative interval coordinate `I` (running `A` on `[0, 1/2]` and `C` on `[1/2, 1]`), dual to
`TauCeti.cubeTransAt` which concatenates along a group coordinate `j : N`.

When `B` is simply connected (`[SimplyConnectedSpace B]`) and `N = Fin (d + 1)`:
1. The relative homotopy group `RelHomotopyGroup (Fin (d + 1)) ⟨TopPair.ofSubset B, b⟩` is
   commutative even when `d = 0` (`TauCeti.RelHomotopyGroup.mul_comm_of_simplyConnected`,
   `TauCeti.RelHomotopyGroup.commGroupOfSimplyConnected`), without requiring ambient simple
   connectivity on `Y`;
2. Contracting the shared seam `w ↦ A (1, w)` inside `B` to `b` and sliding the top, bottom, and
   vertical side collars rotates `cubeVertTrans` through maps of pairs into `cubeTransAt 0`,
   proving `TauCeti.RelHomotopyGroup.pairClass_cubeVertTrans`:
   `pairClass b (cubeVertTrans A C hglue) _ = pairClass b C hC * pairClass b A hA`
   (and `= pairClass b A hA * pairClass b C hC`).

## Main declarations

- `TauCeti.cubeVertTrans`, `TauCeti.cubeVertTrans_def`, `TauCeti.cubeVertTrans_apply_of_le`,
  `TauCeti.cubeVertTrans_apply_of_gt`, `TauCeti.mapsTo_cubeVertTrans`,
  `TauCeti.homotopicWith_cubeVertTrans`: vertical concatenation along the distinguished relative
  coordinate `I` and homotopy congruence through maps of pairs.
- `TauCeti.RelHomotopyGroup.mul_comm_of_simplyConnected`,
  `TauCeti.RelHomotopyGroup.commGroupOfSimplyConnected`: commutativity of
  `RelHomotopyGroup (Fin (d + 1)) ⟨TopPair.ofSubset B, b⟩` for simply connected `B` in all degrees
  `d + 2 ≥ 2`.
- `TauCeti.RelHomotopyGroup.pairClass_cubeVertTrans`,
  `TauCeti.RelHomotopyGroup.pairClass_cubeVertTrans_eq_mul`: multiplicativity of `pairClass` under
  vertical concatenation along `I`.
- `TauCeti.RelHomotopyGroup.exists_nontrivial_sphere_pairClass_cubeVertTrans`: `[Nontrivial]`
  positive witness on `(S^{d+2}, {N})` where doubling along `cubeVertTrans` strictly changes the
  nontrivial generator class.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits AlgebraicTopology Metric Set Topology
open scoped unitInterval Topology.Homotopy

namespace TauCeti

section Helpers

private lemma exists_homotopy_cube_to_const {B : Type*} [TopologicalSpace B] [PathConnectedSpace B]
    {N : Type*} (b : B) (f : C(I^N, B)) :
    ∃ H : C(I × (I^N), B), (∀ w, H (0, w) = f w) ∧ (∀ w, H (1, w) = b) := by
  let γ := PathConnectedSpace.somePath (f (fun _ ↦ 0)) b
  have h1 : f.Homotopic (ContinuousMap.const (I^N) (f (fun _ ↦ 0))) :=
    ⟨{ toFun := fun tw ↦ f (fun i ↦ unitInterval.symm tw.1 * tw.2 i)
       continuous_toFun := f.continuous.comp (continuous_pi fun i ↦
         (unitInterval.continuous_symm.comp continuous_fst).mul
           ((continuous_apply i).comp continuous_snd))
       map_zero_left := fun _ ↦ congrArg f (funext fun _ ↦ by simp)
       map_one_left := fun _ ↦ congrArg f (funext fun _ ↦ by simp) }⟩
  have h2 : (ContinuousMap.const (I^N) (f (fun _ ↦ 0))).Homotopic (ContinuousMap.const (I^N) b) :=
    ⟨{ toFun := fun tw ↦ γ tw.1
       continuous_toFun := γ.continuous.comp continuous_fst
       map_zero_left := fun _ ↦ γ.source
       map_one_left := fun _ ↦ γ.target }⟩
  obtain ⟨H⟩ := h1.trans h2
  exact ⟨H.toContinuousMap, H.apply_zero, H.apply_one⟩

/-- Vertical concatenation of two continuous maps `A, C : C(I × (I^N), Y)` along the distinguished
first interval coordinate `I`, running `A` on `[0, 1/2]` and `C` on `[1/2, 1]` when
`∀ w, A (1, w) = C (0, w)`. -/
def cubeVertTrans {Y : Type*} [TopologicalSpace Y] {N : Type*}
    (A C : C(I × (I^N), Y)) (hglue : ∀ w, A (1, w) = C (0, w)) : C(I × (I^N), Y) where
  toFun sw :=
    if (sw.1 : ℝ) ≤ 1 / 2 then
      A (Set.projIcc 0 1 zero_le_one (2 * (sw.1 : ℝ)), sw.2)
    else
      C (Set.projIcc 0 1 zero_le_one (2 * (sw.1 : ℝ) - 1), sw.2)
  continuous_toFun := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
    intro ⟨s, w⟩ hs
    rw [← unitInterval.firstHalf_def s, ← unitInterval.secondHalf_def s,
      unitInterval.firstHalf_of_ge_half hs.ge, unitInterval.secondHalf_of_le_half hs.le, hglue w]

/-- Definitional piecewise formula for vertical cube concatenation `cubeVertTrans`. -/
theorem cubeVertTrans_def {Y : Type*} [TopologicalSpace Y] {N : Type*}
    (A C : C(I × (I^N), Y)) (hglue : ∀ w, A (1, w) = C (0, w)) (sw : I × (I^N)) :
    cubeVertTrans A C hglue sw =
      if (sw.1 : ℝ) ≤ 1 / 2 then
        A (Set.projIcc 0 1 zero_le_one (2 * (sw.1 : ℝ)), sw.2)
      else
        C (Set.projIcc 0 1 zero_le_one (2 * (sw.1 : ℝ) - 1), sw.2) := by
  rw [cubeVertTrans]
  rfl

/-- Lower-half evaluation (`s ≤ 1/2`) of vertical cube concatenation `cubeVertTrans`. -/
@[simp, grind =]
theorem cubeVertTrans_apply_of_le {Y : Type*} [TopologicalSpace Y] {N : Type*}
    (A C : C(I × (I^N), Y)) (hglue : ∀ w, A (1, w) = C (0, w)) {s : I} (w : I^N)
    (hs : (s : ℝ) ≤ 2⁻¹) :
    cubeVertTrans A C hglue (s, w) = A (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ)), w) := by
  rw [cubeVertTrans_def]
  exact ite_eq_left_iff.2 fun h ↦ absurd (by linarith) h

/-- Upper-half evaluation (`1/2 < s`) of vertical cube concatenation `cubeVertTrans`. -/
@[simp, grind =]
theorem cubeVertTrans_apply_of_gt {Y : Type*} [TopologicalSpace Y] {N : Type*}
    (A C : C(I × (I^N), Y)) (hglue : ∀ w, A (1, w) = C (0, w)) {s : I} (w : I^N)
    (hs : 2⁻¹ < (s : ℝ)) :
    cubeVertTrans A C hglue (s, w) = C (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1), w) := by
  rw [cubeVertTrans_def]
  exact ite_eq_right_iff.2 fun h ↦ absurd h (by linarith)

/-- Vertical concatenation preserves maps sending `Cube.prodBoundary N` into `B`. -/
theorem mapsTo_cubeVertTrans {Y : Type*} [TopologicalSpace Y] {B : Set Y} {N : Type*}
    {A C : C(I × (I^N), Y)} (hA : MapsTo A (Cube.prodBoundary N) B)
    (hC : MapsTo C (Cube.prodBoundary N) B) (hglue : ∀ w, A (1, w) = C (0, w)) :
    MapsTo (cubeVertTrans A C hglue) (Cube.prodBoundary N) B := by
  rintro ⟨s, w⟩ hsw
  rw [cubeVertTrans_def]
  split_ifs with hs
  · rcases Cube.mem_prodBoundary_iff.1 hsw with (rfl | rfl) | hw
    · rw [← unitInterval.firstHalf_def 0, unitInterval.firstHalf_zero]
      exact hA (Cube.mk_zero_mem_prodBoundary w)
    · norm_num at hs
    · exact hA (Cube.mk_mem_prodBoundary (.inr hw))
  · rcases Cube.mem_prodBoundary_iff.1 hsw with (rfl | rfl) | hw
    · norm_num at hs
    · rw [← unitInterval.secondHalf_def 1, unitInterval.secondHalf_one]
      exact hC (Cube.mk_mem_prodBoundary (.inl rfl))
    · exact hC (Cube.mk_mem_prodBoundary (.inr hw))

/-- Vertical concatenation respects homotopies through maps of pairs that agree along the shared
seam `s = 1` / `s = 0` at every homotopy time `τ`. -/
theorem homotopicWith_cubeVertTrans {Y : Type*} [TopologicalSpace Y] {B : Set Y} {N : Type*}
    {A C A' C' : C(I × (I^N), Y)}
    {hglue : ∀ w, A (1, w) = C (0, w)} {hglue' : ∀ w, A' (1, w) = C' (0, w)}
    (FA : A.HomotopyWith A' fun f ↦ MapsTo f (Cube.prodBoundary N) B)
    (FC : C.HomotopyWith C' fun f ↦ MapsTo f (Cube.prodBoundary N) B)
    (hFC : ∀ τ w, FA (τ, (1, w)) = FC (τ, (0, w))) :
    (cubeVertTrans A C hglue).HomotopicWith (cubeVertTrans A' C' hglue')
      fun f ↦ MapsTo f (Cube.prodBoundary N) B := by
  refine ⟨{
    toFun := fun τsw ↦
      if (τsw.2.1 : ℝ) ≤ 1 / 2
      then FA (τsw.1, (unitInterval.firstHalf τsw.2.1, τsw.2.2))
      else FC (τsw.1, (unitInterval.secondHalf τsw.2.1, τsw.2.2))
    continuous_toFun := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
      intro ⟨τ, s, w⟩ hs
      rw [unitInterval.firstHalf_of_ge_half hs.ge, unitInterval.secondHalf_of_le_half hs.le,
        hFC τ w]
    map_zero_left := fun ⟨s, w⟩ ↦ by
      rw [cubeVertTrans_def]
      split_ifs <;> simp [unitInterval.firstHalf_def, unitInterval.secondHalf_def]
    map_one_left := fun ⟨s, w⟩ ↦ by
      rw [cubeVertTrans_def]
      split_ifs <;> simp [unitInterval.firstHalf_def, unitInterval.secondHalf_def]
    prop' := fun τ ↦
      (mapsTo_cubeVertTrans (FA.prop τ) (FC.prop τ)
        (fun w ↦ show FA.curry τ (1, w) = FC.curry τ (0, w) from hFC τ w)).congr fun ⟨s, w⟩ _ ↦ by
        simp [cubeVertTrans_def, unitInterval.firstHalf_def, unitInterval.secondHalf_def] }⟩

private def stretchLeftI (τ x : I) : I :=
  Set.projIcc 0 1 zero_le_one (2 * (x : ℝ) / (2 - (τ : ℝ)))

private def stretchRightI (τ x : I) : I :=
  Set.projIcc 0 1 zero_le_one ((2 * (x : ℝ) - (τ : ℝ)) / (2 - (τ : ℝ)))

@[fun_prop]
private lemma continuous_stretchLeftI : Continuous (fun p : I × I ↦ stretchLeftI p.1 p.2) :=
  continuous_projIcc.comp <|
    (continuous_const.mul (continuous_subtypeVal.comp continuous_snd)).div
      (continuous_const.sub (continuous_subtypeVal.comp continuous_fst))
      fun p ↦ by linarith [p.1.property.2]

@[fun_prop]
private lemma continuous_stretchRightI : Continuous (fun p : I × I ↦ stretchRightI p.1 p.2) :=
  continuous_projIcc.comp <|
    ((continuous_const.mul (continuous_subtypeVal.comp continuous_snd)).sub
      (continuous_subtypeVal.comp continuous_fst)).div
      (continuous_const.sub (continuous_subtypeVal.comp continuous_fst))
      fun p ↦ by linarith [p.1.property.2]

private lemma stretchLeftI_zero_right (τ : I) : stretchLeftI τ 0 = 0 := by
  ext; simp [stretchLeftI]

private lemma stretchRightI_one_right (τ : I) : stretchRightI τ 1 = 1 := by
  have hpos : 0 < 2 - (τ : ℝ) := by linarith [τ.property.2]
  have hge : 1 ≤ (2 * ((1 : I) : ℝ) - (τ : ℝ)) / (2 - (τ : ℝ)) := by
    rw [Set.Icc.coe_one, show (2 * 1 - (τ : ℝ)) = 2 - (τ : ℝ) by ring, div_self hpos.ne']
  exact Set.projIcc_of_right_le zero_le_one hge

private lemma stretchLeftI_of_ge {τ x : I} (h : 1 - (τ : ℝ) / 2 ≤ (x : ℝ)) :
    stretchLeftI τ x = 1 := by
  have hpos : 0 < 2 - (τ : ℝ) := by linarith [τ.property.2]
  have hge : 1 ≤ 2 * (x : ℝ) / (2 - (τ : ℝ)) := by
    rw [one_le_div hpos]
    linarith
  exact Set.projIcc_of_right_le zero_le_one hge

private lemma stretchRightI_of_le {τ x : I} (h : (x : ℝ) ≤ (τ : ℝ) / 2) :
    stretchRightI τ x = 0 := by
  have hpos : 0 < 2 - (τ : ℝ) := by linarith [τ.property.2]
  have hle : (2 * (x : ℝ) - (τ : ℝ)) / (2 - (τ : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
  exact Set.projIcc_of_le_left zero_le_one hle

private lemma stretchLeftI_zero_left (x : I) : stretchLeftI 0 x = x := by
  ext
  simp only [stretchLeftI, Set.Icc.coe_zero, sub_zero,
    mul_div_cancel_left₀ (x : ℝ) (two_ne_zero' ℝ), Set.projIcc_val]

private lemma stretchRightI_zero_left (x : I) : stretchRightI 0 x = x := by
  ext
  simp only [stretchRightI, Set.Icc.coe_zero, sub_zero,
    mul_div_cancel_left₀ (x : ℝ) (two_ne_zero' ℝ), Set.projIcc_val]

private lemma stretchLeftI_one_left (x : I) : stretchLeftI 1 x = unitInterval.firstHalf x := by
  ext
  simp only [stretchLeftI, unitInterval.firstHalf_def, Set.Icc.coe_one]
  norm_num

private lemma stretchRightI_one_left (x : I) : stretchRightI 1 x = unitInterval.secondHalf x := by
  ext
  simp only [stretchRightI, unitInterval.secondHalf_def, Set.Icc.coe_one]
  norm_num

private lemma cubeVertTrans_homotopicWith_cubeTransAt {Y : Type*} [TopologicalSpace Y] {B : Set Y}
    {d : ℕ} (b : B) {A C : C(I × (I^(Fin (d + 1))), Y)}
    (hA : MapsTo A (Cube.prodBoundary (Fin (d + 1))) B)
    (hC : MapsTo C (Cube.prodBoundary (Fin (d + 1))) B)
    (hA1 : ∀ w, A (1, w) = b) (hAt : ∀ s w, A (s, Function.update w 0 1) = b)
    (hC0 : ∀ w, C (0, w) = b) (hCt : ∀ s w, C (s, Function.update w 0 0) = b) :
    let hglueV : ∀ w, A (1, w) = C (0, w) := fun w ↦ (hA1 w).trans (hC0 w).symm
    let hglueH : ∀ s w, A (s, Function.update w 0 1) = C (s, Function.update w 0 0) :=
      fun s w ↦ (hAt s w).trans (hCt s w).symm
    (cubeVertTrans A C hglueV).HomotopicWith (cubeTransAt 0 A C hglueH)
      fun f ↦ MapsTo f (Cube.prodBoundary (Fin (d + 1))) B := by
  intro hglueV hglueH
  let N := Fin (d + 1)
  let A_shrunk : C(I × (I^N), Y) :=
    ⟨fun sw ↦ A (sw.1, Function.update sw.2 0 (unitInterval.firstHalf (sw.2 0))),
     A.continuous.comp (continuous_fst.prodMk
       (continuous_snd.update 0
         (unitInterval.continuous_firstHalf.comp ((continuous_apply 0).comp continuous_snd))))⟩
  let C_shrunk : C(I × (I^N), Y) :=
    ⟨fun sw ↦ C (sw.1, Function.update sw.2 0 (unitInterval.secondHalf (sw.2 0))),
     C.continuous.comp (continuous_fst.prodMk
       (continuous_snd.update 0
         (unitInterval.continuous_secondHalf.comp ((continuous_apply 0).comp continuous_snd))))⟩
  let hFA : A.HomotopyWith A_shrunk (fun f ↦ MapsTo f (Cube.prodBoundary N) B) :=
    { toFun := fun τsw ↦ A (τsw.2.1, Function.update τsw.2.2 0 (stretchLeftI τsw.1 (τsw.2.2 0)))
      continuous_toFun := A.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).update 0 (continuous_stretchLeftI.comp
          (continuous_fst.prodMk
            ((continuous_apply 0).comp (continuous_snd.comp continuous_snd))))))
      map_zero_left := fun ⟨s, w⟩ ↦ by simp [stretchLeftI_zero_left]
      map_one_left := fun ⟨s, w⟩ ↦ by simp [A_shrunk, stretchLeftI_one_left]
      prop' := fun τ ⟨s, w⟩ hsw ↦ by
        change A (s, Function.update w 0 (stretchLeftI τ (w 0))) ∈ B
        refine hA (Cube.update_mem_prodBoundary hsw ?_)
        rintro (h0 | h1)
        · dsimp at h0 ⊢; rw [h0]; exact stretchLeftI_zero_right τ
        · dsimp at h1 ⊢; rw [h1]
          exact stretchLeftI_of_ge (x := 1) (by rw [Set.Icc.coe_one]; linarith [τ.property.1]) }
  let hFC : C.HomotopyWith C_shrunk (fun f ↦ MapsTo f (Cube.prodBoundary N) B) :=
    { toFun := fun τsw ↦ C (τsw.2.1, Function.update τsw.2.2 0 (stretchRightI τsw.1 (τsw.2.2 0)))
      continuous_toFun := C.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).update 0 (continuous_stretchRightI.comp
          (continuous_fst.prodMk
            ((continuous_apply 0).comp (continuous_snd.comp continuous_snd))))))
      map_zero_left := fun ⟨s, w⟩ ↦ by simp [stretchRightI_zero_left]
      map_one_left := fun ⟨s, w⟩ ↦ by simp [C_shrunk, stretchRightI_one_left]
      prop' := fun τ ⟨s, w⟩ hsw ↦ by
        change C (s, Function.update w 0 (stretchRightI τ (w 0))) ∈ B
        refine hC (Cube.update_mem_prodBoundary hsw ?_)
        rintro (h0 | h1)
        · dsimp at h0 ⊢; rw [h0]
          exact stretchRightI_of_le (x := 0) (by rw [Set.Icc.coe_zero]; linarith [τ.property.1])
        · dsimp at h1 ⊢; rw [h1]; exact stretchRightI_one_right τ }
  have hglue_shrunk : ∀ w, A_shrunk (1, w) = C_shrunk (0, w) :=
    fun w ↦ (hA1 _).trans (hC0 _).symm
  have hstage1 : (cubeVertTrans A C hglueV).HomotopicWith
      (cubeVertTrans A_shrunk C_shrunk hglue_shrunk)
      (fun f ↦ MapsTo f (Cube.prodBoundary N) B) :=
    homotopicWith_cubeVertTrans hFA hFC fun τ w ↦ by
      change A (1, _) = C (0, _)
      exact (hA1 _).trans (hC0 _).symm
  let A_v : C(I × (I^N), Y) :=
    ⟨fun sw ↦ A (unitInterval.firstHalf sw.1, sw.2),
     A.continuous.comp ((unitInterval.continuous_firstHalf.comp continuous_fst).prodMk
       continuous_snd)⟩
  let C_v : C(I × (I^N), Y) :=
    ⟨fun sw ↦ C (unitInterval.secondHalf sw.1, sw.2),
     C.continuous.comp ((unitInterval.continuous_secondHalf.comp continuous_fst).prodMk
       continuous_snd)⟩
  have hglueH_v : ∀ s w, A_v (s, Function.update w 0 1) = C_v (s, Function.update w 0 0) :=
    fun s w ↦ (hAt _ w).trans (hCt _ w).symm
  have heq_mid : cubeVertTrans A_shrunk C_shrunk hglue_shrunk = cubeTransAt 0 A_v C_v hglueH_v := by
    ext ⟨s, w⟩
    rw [cubeVertTrans_def, cubeTransAt_apply]
    dsimp [A_shrunk, C_shrunk, A_v, C_v]
    rw [← unitInterval.firstHalf_def s, ← unitInterval.secondHalf_def s,
      ← unitInterval.firstHalf_def (w 0), ← unitInterval.secondHalf_def (w 0)]
    split_ifs with hs hw hw
    · rfl
    · have hw' : 1 / 2 < (w 0 : ℝ) := not_le.1 hw
      rw [unitInterval.firstHalf_of_ge_half hw'.le, hAt,
        unitInterval.secondHalf_of_le_half hs, hC0]
    · have hs' : 1 / 2 < (s : ℝ) := not_le.1 hs
      rw [unitInterval.secondHalf_of_le_half hw, hCt,
        unitInterval.firstHalf_of_ge_half hs'.le, hA1]
    · rfl
  let hGA : A_v.HomotopyWith A (fun f ↦ MapsTo f (Cube.prodBoundary N) B) :=
    { toFun := fun τsw ↦ A (stretchLeftI (unitInterval.symm τsw.1) τsw.2.1, τsw.2.2)
      continuous_toFun := A.continuous.comp ((continuous_stretchLeftI.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
      map_zero_left := fun ⟨s, w⟩ ↦ by simp [A_v, stretchLeftI_one_left]
      map_one_left := fun ⟨s, w⟩ ↦ by simp [stretchLeftI_zero_left]
      prop' := fun τ ⟨s, w⟩ hsw ↦ by
        change A (stretchLeftI (unitInterval.symm τ) s, w) ∈ B
        rcases Cube.mem_prodBoundary_iff.1 hsw with (rfl | rfl) | hw
        · rw [stretchLeftI_zero_right]
          exact hA (Cube.mk_zero_mem_prodBoundary w)
        · rw [stretchLeftI_of_ge
            (by rw [Set.Icc.coe_one]; linarith [(unitInterval.symm τ).property.1])]
          exact hA (Cube.mk_mem_prodBoundary (.inl rfl))
        · exact hA (Cube.mk_mem_prodBoundary (.inr hw)) }
  let hGC : C_v.HomotopyWith C (fun f ↦ MapsTo f (Cube.prodBoundary N) B) :=
    { toFun := fun τsw ↦ C (stretchRightI (unitInterval.symm τsw.1) τsw.2.1, τsw.2.2)
      continuous_toFun := C.continuous.comp ((continuous_stretchRightI.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
      map_zero_left := fun ⟨s, w⟩ ↦ by simp [C_v, stretchRightI_one_left]
      map_one_left := fun ⟨s, w⟩ ↦ by simp [stretchRightI_zero_left]
      prop' := fun τ ⟨s, w⟩ hsw ↦ by
        change C (stretchRightI (unitInterval.symm τ) s, w) ∈ B
        rcases Cube.mem_prodBoundary_iff.1 hsw with (rfl | rfl) | hw
        · rw [stretchRightI_of_le
            (by rw [Set.Icc.coe_zero]; linarith [(unitInterval.symm τ).property.1])]
          exact hC (Cube.mk_zero_mem_prodBoundary w)
        · rw [stretchRightI_one_right]
          exact hC (Cube.mk_mem_prodBoundary (.inl rfl))
        · exact hC (Cube.mk_mem_prodBoundary (.inr hw)) }
  have hstage2 : (cubeTransAt 0 A_v C_v hglueH_v).HomotopicWith (cubeTransAt 0 A C hglueH)
      (fun f ↦ MapsTo f (Cube.prodBoundary N) B) :=
    homotopicWith_cubeTransAt hGA hGC fun τ s w ↦ by
      change A (_, Function.update w 0 1) = C (_, Function.update w 0 0)
      exact (hAt _ w).trans (hCt _ w).symm
  rw [heq_mid] at hstage1
  exact hstage1.trans hstage2

private lemma collarTopCube {Y : Type*} [TopologicalSpace Y] {B : Set Y} {N : Type*}
    {A : C(I × (I^N), Y)} (hA : MapsTo A (Cube.prodBoundary N) B)
    (M : C(I × (I^N), B)) (hM0 : ∀ w, (M (0, w) : Y) = A (1, w)) :
    ∃ A₁ : C(I × (I^N), Y), ∃ F : A.HomotopyWith A₁ (fun f ↦ MapsTo f (Cube.prodBoundary N) B),
      (∀ τ w, F (τ, (1, w)) = (M (τ, w) : Y)) ∧
      (∀ w, A₁ (1, w) = (M (1, w) : Y)) := by
  let MA : I × (I × (I^N)) → Y := fun q ↦
    let τ := q.1; let s := q.2.1; let w := q.2.2
    if (s : ℝ) ≤ 1 - (τ : ℝ) / 2 then
      A (stretchLeftI τ s, w)
    else
      (M (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - (2 - (τ : ℝ))), w) : Y)
  have hMA_cont : Continuous MA := by
    refine Continuous.if_le ?_ ?_ (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))
      (continuous_const.sub ((continuous_subtypeVal.comp continuous_fst).div_const 2)) ?_
    · exact A.continuous.comp ((continuous_stretchLeftI.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
    · exact continuous_subtypeVal.comp (M.continuous.comp
        ((continuous_projIcc.comp (by fun_prop)).prodMk (continuous_snd.comp continuous_snd)))
    · rintro ⟨τ, s, w⟩ hs
      dsimp at hs
      have h1 : stretchLeftI τ s = 1 := stretchLeftI_of_ge hs.ge
      have h2 : Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - (2 - (τ : ℝ))) = 0 :=
        Set.projIcc_of_le_left zero_le_one (by linarith)
      rw [h1, h2, hM0 w]
  let A₁ : C(I × (I^N), Y) :=
    ⟨fun sw ↦ MA (1, sw), hMA_cont.comp (continuous_const.prodMk continuous_id)⟩
  let F : A.HomotopyWith A₁ (fun f ↦ MapsTo f (Cube.prodBoundary N) B) :=
    { toFun := MA
      continuous_toFun := hMA_cont
      map_zero_left := fun ⟨s, w⟩ ↦ by
        change MA (0, (s, w)) = A (s, w)
        dsimp [MA]
        rw [ite_eq_left_iff.2 fun h ↦ absurd
            (by simp only [zero_div, sub_zero]; exact s.property.2) h,
          stretchLeftI_zero_left]
      map_one_left := fun _ ↦ rfl
      prop' := fun τ ⟨s, w⟩ hsw ↦ by
        change MA (τ, (s, w)) ∈ B
        dsimp [MA]
        split_ifs with hs
        · rcases Cube.mem_prodBoundary_iff.1 hsw with (rfl | rfl) | hw
          · rw [stretchLeftI_zero_right]; exact hA (Cube.mk_zero_mem_prodBoundary w)
          · rw [stretchLeftI_of_ge (x := 1) (by rw [Set.Icc.coe_one]; linarith [τ.property.1])]
            exact hA (Cube.mk_mem_prodBoundary (.inl rfl))
          · exact hA (Cube.mk_mem_prodBoundary (.inr hw))
        · exact (M (_, w)).property }
  have hF1 : ∀ τ w, F (τ, (1, w)) = (M (τ, w) : Y) := by
    intro τ w
    change MA (τ, (1, w)) = (M (τ, w) : Y)
    dsimp [MA]
    split_ifs with h
    · have hτ0 : τ = 0 := by
        ext
        simp only [Set.Icc.coe_zero] at h ⊢
        linarith [τ.property.1]
      subst hτ0
      rw [stretchLeftI_zero_left, hM0 w]
    · have hp : Set.projIcc 0 1 zero_le_one (2 * (1 : ℝ) - (2 - (τ : ℝ))) = τ := by ext; simp
      exact congrArg (fun t ↦ (M (t, w) : Y)) hp
  exact ⟨A₁, F, hF1, fun w ↦ hF1 1 w⟩

private lemma collarBotCube {Y : Type*} [TopologicalSpace Y] {B : Set Y} {N : Type*}
    {C : C(I × (I^N), Y)} (hC : MapsTo C (Cube.prodBoundary N) B)
    (M : C(I × (I^N), B)) (hM0 : ∀ w, (M (0, w) : Y) = C (0, w)) :
    ∃ C₁ : C(I × (I^N), Y), ∃ F : C.HomotopyWith C₁ (fun f ↦ MapsTo f (Cube.prodBoundary N) B),
      (∀ τ w, F (τ, (0, w)) = (M (τ, w) : Y)) ∧
      (∀ w, C₁ (0, w) = (M (1, w) : Y)) := by
  let MC : I × (I × (I^N)) → Y := fun q ↦
    let τ := q.1; let s := q.2.1; let w := q.2.2
    if (s : ℝ) ≤ (τ : ℝ) / 2 then
      (M (Set.projIcc 0 1 zero_le_one ((τ : ℝ) - 2 * (s : ℝ)), w) : Y)
    else
      C (stretchRightI τ s, w)
  have hMC_cont : Continuous MC := by
    refine Continuous.if_le ?_ ?_ (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))
      ((continuous_subtypeVal.comp continuous_fst).div_const 2) ?_
    · exact continuous_subtypeVal.comp (M.continuous.comp
        ((continuous_projIcc.comp (by fun_prop)).prodMk (continuous_snd.comp continuous_snd)))
    · exact C.continuous.comp ((continuous_stretchRightI.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
    · rintro ⟨τ, s, w⟩ hs
      dsimp at hs
      have h1 : Set.projIcc 0 1 zero_le_one ((τ : ℝ) - 2 * (s : ℝ)) = 0 :=
        Set.projIcc_of_le_left zero_le_one (by linarith)
      have h2 : stretchRightI τ s = 0 := stretchRightI_of_le hs.le
      rw [h1, h2, hM0 w]
  let C₁ : C(I × (I^N), Y) :=
    ⟨fun sw ↦ MC (1, sw), hMC_cont.comp (continuous_const.prodMk continuous_id)⟩
  let F : C.HomotopyWith C₁ (fun f ↦ MapsTo f (Cube.prodBoundary N) B) :=
    { toFun := MC
      continuous_toFun := hMC_cont
      map_zero_left := fun ⟨s, w⟩ ↦ by
        change MC (0, (s, w)) = C (s, w)
        dsimp [MC]
        split_ifs with hs0
        · have hs_eq : s = 0 := by
            ext
            simp only [Set.Icc.coe_zero] at hs0 ⊢
            linarith [s.property.1]
          subst hs_eq
          have hp : Set.projIcc 0 1 zero_le_one (((0 : I) : ℝ) - 2 * ((0 : I) : ℝ)) = 0 := by
            ext; simp
          change (M (Set.projIcc 0 1 zero_le_one (((0 : I) : ℝ) - 2 * ((0 : I) : ℝ)), w) : Y) =
            C (0, w)
          rw [hp, hM0 w]
        · rw [stretchRightI_zero_left]
      map_one_left := fun _ ↦ rfl
      prop' := fun τ ⟨s, w⟩ hsw ↦ by
        change MC (τ, (s, w)) ∈ B
        dsimp [MC]
        split_ifs with hs
        · exact (M (_, w)).property
        · rcases Cube.mem_prodBoundary_iff.1 hsw with (rfl | rfl) | hw
          · exfalso; exact hs (by rw [Set.Icc.coe_zero]; linarith [τ.property.1])
          · rw [stretchRightI_one_right]; exact hC (Cube.mk_mem_prodBoundary (.inl rfl))
          · exact hC (Cube.mk_mem_prodBoundary (.inr hw)) }
  have hF0 : ∀ τ w, F (τ, (0, w)) = (M (τ, w) : Y) := by
    intro τ w
    change MC (τ, (0, w)) = (M (τ, w) : Y)
    dsimp [MC]
    split_ifs with h
    · have hp : Set.projIcc 0 1 zero_le_one ((τ : ℝ) - 2 * (0 : ℝ)) = τ := by ext; simp
      exact congrArg (fun t ↦ (M (t, w) : Y)) hp
    · exfalso; exact h (by linarith [τ.property.1])
  exact ⟨C₁, F, hF0, fun w ↦ hF0 1 w⟩

private lemma collarSideOneCube {Y : Type*} [TopologicalSpace Y] {B : Set Y} {d : ℕ} (b : B)
    {A : C(I × (I^(Fin (d + 1))), Y)} (hA : MapsTo A (Cube.prodBoundary (Fin (d + 1))) B)
    (hA1 : ∀ w, A (1, w) = b) :
    ∃ A₂ : C(I × (I^(Fin (d + 1))), Y),
      ∃ F : A.HomotopyWith A₂ (fun f ↦ MapsTo f (Cube.prodBoundary (Fin (d + 1))) B),
        (∀ τ w, F (τ, (1, w)) = b) ∧
        (∀ w, A₂ (1, w) = b) ∧ (∀ s w, A₂ (s, Function.update w 0 1) = b) := by
  let N := Fin (d + 1)
  let SA : I × (I × (I^N)) → Y := fun q ↦
    let τ := q.1; let s := q.2.1; let w := q.2.2
    if (w 0 : ℝ) ≤ 1 - (τ : ℝ) / 2 then
      A (s, Function.update w 0 (stretchLeftI τ (w 0)))
    else
      let r : I := Set.projIcc 0 1 zero_le_one (2 * (w 0 : ℝ) - (2 - (τ : ℝ)))
      A (Set.projIcc 0 1 zero_le_one ((1 - (r : ℝ)) * (s : ℝ) + (r : ℝ)),
         Function.update w 0 1)
  have hSA_cont : Continuous SA := by
    refine Continuous.if_le ?_ ?_
      (continuous_subtypeVal.comp ((continuous_apply 0).comp (continuous_snd.comp continuous_snd)))
      (continuous_const.sub ((continuous_subtypeVal.comp continuous_fst).div_const 2)) ?_
    · exact A.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).update 0 (continuous_stretchLeftI.comp
          (continuous_fst.prodMk
            ((continuous_apply 0).comp (continuous_snd.comp continuous_snd))))))
    · refine A.continuous.comp ((continuous_projIcc.comp ?_).prodMk
        ((continuous_snd.comp continuous_snd).update 0 continuous_const))
      have hr : Continuous (fun q : I × (I × (I^N)) ↦
          (Set.projIcc 0 1 zero_le_one (2 * (q.2.2 0 : ℝ) - (2 - (q.1 : ℝ))) : ℝ)) :=
        continuous_subtypeVal.comp (continuous_projIcc.comp
          ((continuous_const.mul (continuous_subtypeVal.comp
            ((continuous_apply 0).comp (continuous_snd.comp continuous_snd)))).sub
            (continuous_const.sub (continuous_subtypeVal.comp continuous_fst))))
      exact ((continuous_const.sub hr).mul
        (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))).add hr
    · rintro ⟨τ, s, w⟩ hw
      dsimp at hw
      have h1 : stretchLeftI τ (w 0) = 1 := stretchLeftI_of_ge hw.ge
      have h2 : Set.projIcc 0 1 zero_le_one (2 * (w 0 : ℝ) - (2 - (τ : ℝ))) = 0 :=
        Set.projIcc_of_le_left zero_le_one (by linarith)
      rw [h1, h2]
      simp
  let A₂ : C(I × (I^N), Y) :=
    ⟨fun sw ↦ SA (1, sw), hSA_cont.comp (continuous_const.prodMk continuous_id)⟩
  let F : A.HomotopyWith A₂ (fun f ↦ MapsTo f (Cube.prodBoundary N) B) :=
    { toFun := SA
      continuous_toFun := hSA_cont
      map_zero_left := fun ⟨s, w⟩ ↦ by
        change SA (0, (s, w)) = A (s, w)
        dsimp [SA]
        rw [ite_eq_left_iff.2 fun h ↦ absurd (by simp only [zero_div, sub_zero]; exact
            (w 0).property.2) h,
          stretchLeftI_zero_left, Function.update_eq_self]
      map_one_left := fun _ ↦ rfl
      prop' := fun τ ⟨s, w⟩ hsw ↦ by
        change SA (τ, (s, w)) ∈ B
        dsimp [SA]
        split_ifs with hw0
        · refine hA (Cube.update_mem_prodBoundary hsw ?_)
          rintro (h0 | h1)
          · dsimp at h0 ⊢; rw [h0]; exact stretchLeftI_zero_right τ
          · dsimp at h1 ⊢; rw [h1]
            exact stretchLeftI_of_ge (x := 1) (by rw [Set.Icc.coe_one]; linarith [τ.property.1])
        · exact hA (Cube.mk_mem_prodBoundary (.inr ⟨0, .inr (Function.update_self ..)⟩)) }
  have hF_top : ∀ τ w, F (τ, (1, w)) = b := by
    intro τ w
    change SA (τ, (1, w)) = b
    dsimp [SA]
    split_ifs with hw0
    · exact hA1 _
    · have hp : Set.projIcc 0 1 zero_le_one
          ((1 - (Set.projIcc 0 1 zero_le_one (2 * (w 0 : ℝ) - (2 - (τ : ℝ))) : ℝ)) * 1 +
            (Set.projIcc 0 1 zero_le_one (2 * (w 0 : ℝ) - (2 - (τ : ℝ))) : ℝ)) = 1 := by
        ext; simp
      change A (Set.projIcc 0 1 zero_le_one
          ((1 - (Set.projIcc 0 1 zero_le_one (2 * (w 0 : ℝ) - (2 - (τ : ℝ))) : ℝ)) * 1 +
            (Set.projIcc 0 1 zero_le_one (2 * (w 0 : ℝ) - (2 - (τ : ℝ))) : ℝ)),
          Function.update w 0 1) = b
      rw [hp, hA1]
  refine ⟨A₂, F, hF_top, fun w ↦ hF_top 1 w, fun s w ↦ ?_⟩
  change SA (1, (s, Function.update w 0 1)) = b
  dsimp [SA]
  split_ifs with hw0
  · exfalso
    rw [Function.update_self, Set.Icc.coe_one] at hw0
    norm_num at hw0
  · have hr1 : Set.projIcc 0 1 zero_le_one
        (2 * ((Function.update w 0 1 0 : I) : ℝ) - (2 - 1)) = 1 := by
      rw [Function.update_self]; ext; norm_num
    change A (Set.projIcc 0 1 zero_le_one
        ((1 - (Set.projIcc 0 1 zero_le_one
          (2 * ((Function.update w 0 1 0 : I) : ℝ) - (2 - 1)) : ℝ)) *
          (s : ℝ) +
          (Set.projIcc 0 1 zero_le_one
            (2 * ((Function.update w 0 1 0 : I) : ℝ) - (2 - 1)) : ℝ)),
        Function.update (Function.update w 0 1) 0 1) = b
    rw [hr1]
    have hp : Set.projIcc 0 1 zero_le_one
        ((1 - ((1 : I) : ℝ)) * (s : ℝ) + ((1 : I) : ℝ)) = 1 := by
      ext; simp
    rw [hp, hA1]

private lemma collarSideZeroCube {Y : Type*} [TopologicalSpace Y] {B : Set Y} {d : ℕ} (b : B)
    {C : C(I × (I^(Fin (d + 1))), Y)} (hC : MapsTo C (Cube.prodBoundary (Fin (d + 1))) B)
    (hC0 : ∀ w, C (0, w) = b) :
    ∃ C₂ : C(I × (I^(Fin (d + 1))), Y),
      ∃ F : C.HomotopyWith C₂ (fun f ↦ MapsTo f (Cube.prodBoundary (Fin (d + 1))) B),
        (∀ τ w, F (τ, (0, w)) = b) ∧
        (∀ w, C₂ (0, w) = b) ∧ (∀ s w, C₂ (s, Function.update w 0 0) = b) := by
  let N := Fin (d + 1)
  let SC : I × (I × (I^N)) → Y := fun q ↦
    let τ := q.1; let s := q.2.1; let w := q.2.2
    if (w 0 : ℝ) ≤ (τ : ℝ) / 2 then
      let r : I := Set.projIcc 0 1 zero_le_one ((τ : ℝ) - 2 * (w 0 : ℝ))
      C (Set.projIcc 0 1 zero_le_one ((1 - (r : ℝ)) * (s : ℝ)),
         Function.update w 0 0)
    else
      C (s, Function.update w 0 (stretchRightI τ (w 0)))
  have hSC_cont : Continuous SC := by
    refine Continuous.if_le ?_ ?_
      (continuous_subtypeVal.comp ((continuous_apply 0).comp (continuous_snd.comp continuous_snd)))
      ((continuous_subtypeVal.comp continuous_fst).div_const 2) ?_
    · refine C.continuous.comp ((continuous_projIcc.comp ?_).prodMk
        ((continuous_snd.comp continuous_snd).update 0 continuous_const))
      have hr : Continuous (fun q : I × (I × (I^N)) ↦
          (Set.projIcc 0 1 zero_le_one ((q.1 : ℝ) - 2 * (q.2.2 0 : ℝ)) : ℝ)) :=
        continuous_subtypeVal.comp (continuous_projIcc.comp
          ((continuous_subtypeVal.comp continuous_fst).sub
            (continuous_const.mul (continuous_subtypeVal.comp
              ((continuous_apply 0).comp (continuous_snd.comp continuous_snd))))))
      exact (continuous_const.sub hr).mul
        (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd))
    · exact C.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).update 0 (continuous_stretchRightI.comp
          (continuous_fst.prodMk
            ((continuous_apply 0).comp (continuous_snd.comp continuous_snd))))))
    · rintro ⟨τ, s, w⟩ hw
      dsimp at hw
      have h1 : Set.projIcc 0 1 zero_le_one ((τ : ℝ) - 2 * (w 0 : ℝ)) = 0 :=
        Set.projIcc_of_le_left zero_le_one (by linarith)
      have h2 : stretchRightI τ (w 0) = 0 := stretchRightI_of_le hw.le
      rw [h1, h2]
      simp
  let C₂ : C(I × (I^N), Y) :=
    ⟨fun sw ↦ SC (1, sw), hSC_cont.comp (continuous_const.prodMk continuous_id)⟩
  let F : C.HomotopyWith C₂ (fun f ↦ MapsTo f (Cube.prodBoundary N) B) :=
    { toFun := SC
      continuous_toFun := hSC_cont
      map_zero_left := fun ⟨s, w⟩ ↦ by
        change SC (0, (s, w)) = C (s, w)
        dsimp [SC]
        split_ifs with hw0
        · have hw_eq : w 0 = 0 := by
            ext
            simp only [Set.Icc.coe_zero] at hw0 ⊢
            linarith [(w 0).property.1]
          have hr0 : Set.projIcc 0 1 zero_le_one ((0 : ℝ) - 2 * (w 0 : ℝ)) = 0 := by
            rw [hw_eq]; ext; simp
          change C (Set.projIcc 0 1 zero_le_one
              ((1 - (Set.projIcc 0 1 zero_le_one ((0 : ℝ) - 2 * (w 0 : ℝ)) : ℝ)) * (s : ℝ)),
              Function.update w 0 0) = C (s, w)
          rw [hr0]
          have hs_eq : Set.projIcc 0 1 zero_le_one ((1 - ((0 : I) : ℝ)) * (s : ℝ)) = s := by
            ext; simp
          rw [hs_eq, ← hw_eq, Function.update_eq_self]
        · rw [stretchRightI_zero_left, Function.update_eq_self]
      map_one_left := fun _ ↦ rfl
      prop' := fun τ ⟨s, w⟩ hsw ↦ by
        change SC (τ, (s, w)) ∈ B
        dsimp [SC]
        split_ifs with hw0
        · exact hC (Cube.mk_mem_prodBoundary (.inr ⟨0, .inl (Function.update_self ..)⟩))
        · refine hC (Cube.update_mem_prodBoundary hsw ?_)
          rintro (h0 | h1)
          · dsimp at h0 ⊢; rw [h0]
            exact stretchRightI_of_le (x := 0) (by rw [Set.Icc.coe_zero]; linarith [τ.property.1])
          · dsimp at h1 ⊢; rw [h1]; exact stretchRightI_one_right τ }
  have hF_bot : ∀ τ w, F (τ, (0, w)) = b := by
    intro τ w
    change SC (τ, (0, w)) = b
    dsimp [SC]
    split_ifs with hw0
    · have hp : Set.projIcc 0 1 zero_le_one
          ((1 - (Set.projIcc 0 1 zero_le_one ((τ : ℝ) - 2 * (w 0 : ℝ)) : ℝ)) * 0) = 0 := by
        ext; simp
      change C (Set.projIcc 0 1 zero_le_one
          ((1 - (Set.projIcc 0 1 zero_le_one ((τ : ℝ) - 2 * (w 0 : ℝ)) : ℝ)) * 0),
          Function.update w 0 0) = b
      rw [hp, hC0]
    · exact hC0 _
  refine ⟨C₂, F, hF_bot, fun w ↦ hF_bot 1 w, fun s w ↦ ?_⟩
  change SC (1, (s, Function.update w 0 0)) = b
  dsimp [SC]
  split_ifs with hw0
  · have hr1 : Set.projIcc 0 1 zero_le_one
        ((1 : ℝ) - 2 * ((Function.update w 0 0 0 : I) : ℝ)) = 1 := by
      rw [Function.update_self]; ext; norm_num
    change C (Set.projIcc 0 1 zero_le_one
        ((1 - (Set.projIcc 0 1 zero_le_one
          ((1 : ℝ) - 2 * ((Function.update w 0 0 0 : I) : ℝ)) : ℝ)) * (s : ℝ)),
        Function.update (Function.update w 0 0) 0 0) = b
    rw [hr1]
    have hp : Set.projIcc 0 1 zero_le_one ((1 - ((1 : I) : ℝ)) * (s : ℝ)) = 0 := by
      ext; simp
    rw [hp, hC0]
  · exfalso
    rw [Function.update_self, Set.Icc.coe_zero] at hw0
    norm_num at hw0

end Helpers

namespace RelHomotopyGroup

/-- For a simply connected subspace `B ⊆ Y` and every `d : ℕ` (so degree `d + 2 ≥ 2`), the relative
homotopy group `RelHomotopyGroup (Fin (d + 1)) ⟨TopPair.ofSubset B, b⟩` is commutative (even at
`d = 0`, with no simple-connectivity assumption on `Y`). -/
theorem mul_comm_of_simplyConnected {Y : TopCat.{u}} {B : Set Y} [SimplyConnectedSpace B]
    (b : B) {d : ℕ}
    (x y : RelHomotopyGroup (Fin (d + 1)) ⟨TopPair.ofSubset B, b⟩) :
    x * y = y * x := by
  cases d with
  | zero =>
    have hfg : Subsingleton (FundamentalGroup B b) := inferInstance
    have hsub : Subsingleton (HomotopyGroup (Fin 1) (TopPair.ofSubset B).snd b) :=
      (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).subsingleton_congr.2 hfg
    exact RelHomotopyGroup.mul_comm_of_subsingleton (X := ⟨TopPair.ofSubset B, b⟩) hsub x y
  | succ _ =>
    exact mul_comm x y

/-- Bundled `CommGroup` structure on `RelHomotopyGroup (Fin (d + 1)) ⟨TopPair.ofSubset B, b⟩` for a
simply connected subspace `B ⊆ Y` in all degrees `d + 2 ≥ 2`. -/
@[instance_reducible]
def commGroupOfSimplyConnected {Y : TopCat.{u}} {B : Set Y} [SimplyConnectedSpace B]
    (b : B) (d : ℕ) :
    CommGroup (RelHomotopyGroup (Fin (d + 1)) ⟨TopPair.ofSubset B, b⟩) :=
  { (inferInstance : Group (RelHomotopyGroup (Fin (d + 1)) ⟨TopPair.ofSubset B, b⟩)) with
    mul_comm := mul_comm_of_simplyConnected b }

/-- **Multiplicativity of `pairClass` under vertical concatenation along `I`**: if `B ⊆ Y` is simply
connected and `A, C : C(I × (I^(Fin (d + 1))), Y)` map `Cube.prodBoundary (Fin (d + 1))` into `B`
with `∀ w, A (1, w) = C (0, w)`, then the relative pair class of `cubeVertTrans A C hglue` equals
`pairClass b C hC * pairClass b A hA`. -/
theorem pairClass_cubeVertTrans {Y : TopCat.{u}} {B : Set Y} [SimplyConnectedSpace B]
    {d : ℕ} (b : B) {A C : C(I × (I^(Fin (d + 1))), Y)}
    (hA : MapsTo A (Cube.prodBoundary (Fin (d + 1))) B)
    (hC : MapsTo C (Cube.prodBoundary (Fin (d + 1))) B)
    (hglue : ∀ w, A (1, w) = C (0, w)) :
    pairClass b (cubeVertTrans A C hglue) (mapsTo_cubeVertTrans hA hC hglue) =
      pairClass b C hC * pairClass b A hA := by
  let N := Fin (d + 1)
  let seam : C(I^N, B) := ⟨fun w ↦ ⟨A (1, w), hA (Cube.mk_mem_prodBoundary (.inl rfl))⟩,
    (A.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  obtain ⟨M, hM0, hM1⟩ := exists_homotopy_cube_to_const b seam
  obtain ⟨A₁, FA₁, hFA₁_seam, hA₁_top⟩ :=
    collarTopCube hA M fun w ↦ congrArg Subtype.val (hM0 w)
  obtain ⟨C₁, FC₁, hFC₁_seam, hC₁_bot⟩ :=
    collarBotCube hC M fun w ↦ (congrArg Subtype.val (hM0 w)).trans (hglue w)
  have hA₁_maps : MapsTo A₁ (Cube.prodBoundary N) B :=
    (FA₁.prop 1).congr fun x _ ↦ FA₁.apply_one x
  have hC₁_maps : MapsTo C₁ (Cube.prodBoundary N) B :=
    (FC₁.prop 1).congr fun x _ ↦ FC₁.apply_one x
  have hA₁_top' : ∀ w, A₁ (1, w) = b := fun w ↦ (hA₁_top w).trans (congrArg Subtype.val (hM1 w))
  have hC₁_bot' : ∀ w, C₁ (0, w) = b := fun w ↦ (hC₁_bot w).trans (congrArg Subtype.val (hM1 w))
  have hglue₁ : ∀ w, A₁ (1, w) = C₁ (0, w) := fun w ↦ (hA₁_top' w).trans (hC₁_bot' w).symm
  have hhom₁ : (cubeVertTrans A C hglue).HomotopicWith (cubeVertTrans A₁ C₁ hglue₁)
      (fun f ↦ MapsTo f (Cube.prodBoundary N) B) :=
    homotopicWith_cubeVertTrans FA₁ FC₁ fun τ w ↦ (hFA₁_seam τ w).trans (hFC₁_seam τ w).symm
  obtain ⟨A₂, FA₂, hFA₂_top, hA₂_top, hA₂_side⟩ := collarSideOneCube b hA₁_maps hA₁_top'
  obtain ⟨C₂, FC₂, hFC₂_bot, hC₂_bot, hC₂_side⟩ := collarSideZeroCube b hC₁_maps hC₁_bot'
  have hA₂_maps : MapsTo A₂ (Cube.prodBoundary N) B :=
    (FA₂.prop 1).congr fun x _ ↦ FA₂.apply_one x
  have hC₂_maps : MapsTo C₂ (Cube.prodBoundary N) B :=
    (FC₂.prop 1).congr fun x _ ↦ FC₂.apply_one x
  have hglue₂ : ∀ w, A₂ (1, w) = C₂ (0, w) := fun w ↦ (hA₂_top w).trans (hC₂_bot w).symm
  have hhom₂ : (cubeVertTrans A₁ C₁ hglue₁).HomotopicWith (cubeVertTrans A₂ C₂ hglue₂)
      (fun f ↦ MapsTo f (Cube.prodBoundary N) B) :=
    homotopicWith_cubeVertTrans FA₂ FC₂ fun τ w ↦ (hFA₂_top τ w).trans (hFC₂_bot τ w).symm
  have hglueH₂ : ∀ s w, A₂ (s, Function.update w 0 1) = C₂ (s, Function.update w 0 0) :=
    fun s w ↦ (hA₂_side s w).trans (hC₂_side s w).symm
  have hhom₃ : (cubeVertTrans A₂ C₂ hglue₂).HomotopicWith (cubeTransAt 0 A₂ C₂ hglueH₂)
      (fun f ↦ MapsTo f (Cube.prodBoundary N) B) :=
    cubeVertTrans_homotopicWith_cubeTransAt b hA₂_maps hC₂_maps hA₂_top hA₂_side hC₂_bot hC₂_side
  have htotal := (hhom₁.trans hhom₂).trans hhom₃
  have hA_eq : pairClass b A hA = pairClass b A₂ hA₂_maps :=
    pairClass_eq_of_homotopicWith hA₂_maps (ContinuousMap.HomotopicWith.trans ⟨FA₁⟩ ⟨FA₂⟩)
  have hC_eq : pairClass b C hC = pairClass b C₂ hC₂_maps :=
    pairClass_eq_of_homotopicWith hC₂_maps (ContinuousMap.HomotopicWith.trans ⟨FC₁⟩ ⟨FC₂⟩)
  rw [pairClass_eq_of_homotopicWith (mapsTo_cubeTransAt hA₂_maps hC₂_maps hglueH₂) htotal,
    pairClass_cubeTransAt 0 hA₂_maps hC₂_maps hglueH₂, hA_eq, hC_eq]

/-- Unreversed product form of `pairClass_cubeVertTrans`, using commutativity of
`RelHomotopyGroup (Fin (d + 1)) ⟨TopPair.ofSubset B, b⟩` for simply connected `B`. -/
theorem pairClass_cubeVertTrans_eq_mul {Y : TopCat.{u}} {B : Set Y} [SimplyConnectedSpace B]
    {d : ℕ} (b : B) {A C : C(I × (I^(Fin (d + 1))), Y)}
    (hA : MapsTo A (Cube.prodBoundary (Fin (d + 1))) B)
    (hC : MapsTo C (Cube.prodBoundary (Fin (d + 1))) B)
    (hglue : ∀ w, A (1, w) = C (0, w)) :
    pairClass b (cubeVertTrans A C hglue) (mapsTo_cubeVertTrans hA hC hglue) =
      pairClass b A hA * pairClass b C hC :=
  (pairClass_cubeVertTrans b hA hC hglue).trans (mul_comm_of_simplyConnected b _ _)

/-- `[Nontrivial]` non-vacuity witness for `cubeVertTrans` and `pairClass_cubeVertTrans`: on the
nontrivial sphere `S^{d+2}` relative to its north pole `{N}`, the tautological relative cube `p` has
nontrivial class `g ≠ 1`, and self-concatenation along `cubeVertTrans` produces `g * g ≠ g`. -/
theorem exists_nontrivial_sphere_pairClass_cubeVertTrans (d : ℕ) :
    let Y := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1)
    let B : Set Y := {sphereNorthPole (d + 2)}
    let b : B := ⟨sphereNorthPole (d + 2), rfl⟩
    Nontrivial Y ∧ Nontrivial (RelHomotopyGroup (Fin (d + 1)) ⟨TopPair.ofSubset B, b⟩) ∧
      ∃ (A : C(I × (I^(Fin (d + 1))), Y)) (hA : MapsTo A (Cube.prodBoundary (Fin (d + 1))) B)
        (hglue : ∀ w, A (1, w) = A (0, w)),
        pairClass b A hA ≠ 1 ∧
        pairClass b (cubeVertTrans A A hglue) (mapsTo_cubeVertTrans hA hA hglue) ≠
          pairClass b A hA := by
  let Y := TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1)
  let B : Set Y := {sphereNorthPole (d + 2)}
  let b : B := ⟨sphereNorthPole (d + 2), rfl⟩
  have hNY : Nontrivial Y := by
    let xPos : EuclideanSpace ℝ (Fin (d + 3)) := EuclideanSpace.single 0 1
    let xNeg : EuclideanSpace ℝ (Fin (d + 3)) := EuclideanSpace.single 0 (-1)
    refine ⟨⟨xPos, by simp [xPos]⟩, ⟨xNeg, by simp [xNeg]⟩, fun h ↦ ?_⟩
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin (d + 3)) ↦ w.ofLp 0) (congrArg Subtype.val h)
    simp [xPos, xNeg] at h0
    norm_num at h0
  let BP : BasedTopPair.{0} := ⟨TopPair.ofSubset B, b⟩
  let γ₀ : Ω^ (Fin (d + 2)) BP.pair.fst (BP.pair.map BP.basepoint) := sphereGenLoop (d + 2)
  let γ₀c : HomotopyGroup (Fin (d + 2)) BP.pair.fst (BP.pair.map BP.basepoint) := ⟦γ₀⟧
  let γ := GenLoop.congr (BP.pair.map BP.basepoint) (finSuccEquiv (d + 1)) γ₀
  let γc : HomotopyGroup (Option (Fin (d + 1))) BP.pair.fst (BP.pair.map BP.basepoint) :=
    HomotopyGroup.congrEquiv (finSuccEquiv (d + 1)) γ₀c
  let p : RelGenLoop (Fin (d + 1)) BP := RelGenLoop.ofGenLoop γ
  have hpB : MapsTo p.val (Cube.prodBoundary (Fin (d + 1))) B := by
    intro x hx
    exact TopPair.range_ofSubset_map.subset (RelGenLoop.mapsTo_prodBoundary p.property hx)
  have hglue : ∀ w : I^(Fin (d + 1)), p.val (1, w) = p.val (0, w) := by
    intro w
    have h1 : p.val (1, w) = (b : Y) := RelGenLoop.apply_one p w
    have h0 : p.val (0, w) ∈ B := hpB (Cube.mk_zero_mem_prodBoundary w)
    exact h1.trans (mem_singleton_iff.1 h0).symm
  have hp_ne : mk p ≠ (1 : RelHomotopyGroup (Fin (d + 1)) BP) := by
    intro hp1
    have hhur := congrArg (fun q : RelHomotopyGroup (Fin (d + 1)) BP ↦
      hurewiczIntHom BP d (Additive.ofMul q)) hp1
    rw [ofMul_one, map_zero, hurewiczIntHom_apply, toMul_ofMul] at hhur
    have hγc : γc = ⟦γ⟧ := HomotopyGroup.congrEquiv_mk (finSuccEquiv (d + 1)) γ₀
    have hof : mk p = ofHomotopyGroup γc := by
      rw [hγc]
      exact (ofHomotopyGroup_mk γ).symm
    rw [hof, hurewicz_ofHomotopyGroup, Equiv.symm_apply_apply] at hhur
    have hmk : HomotopyGroup.hurewicz (ModuleCat.of ℤ ℤ) (d + 1) γ₀c =
        GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (d + 2)) :=
      HomotopyGroup.hurewicz_mk (ModuleCat.of ℤ ℤ) (d + 1) (sphereGenLoop (d + 2))
    rw [hmk] at hhur
    let isoSing := singularHomologyIsoOfSubsetSingleton
      (X := sphere (0 : EuclideanSpace ℝ (Fin (d + 3))) 1)
      (ModuleCat.of ℤ ℤ) (d + 1) (sphereNorthPole (d + 2))
    have hiso_π : CategoryTheory.IsIso (BP.pair.singularHomologyπ (ModuleCat.of ℤ ℤ) (d + 2)) := by
      have : BP.pair.singularHomologyπ (ModuleCat.of ℤ ℤ) (d + 2) = isoSing.hom :=
        (singularHomologyIsoOfSubsetSingleton_hom _ _ _).symm
      rw [this]
      exact CategoryTheory.Iso.isIso_hom isoSing
    have hiso_g : CategoryTheory.IsIso
        (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (d + 2))) :=
      isIso_hurewicz_sphereGenLoop (d + 1) (ModuleCat.of ℤ ℤ)
    have hiso_comp : CategoryTheory.IsIso
        (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (d + 2)) ≫
          BP.pair.singularHomologyπ (ModuleCat.of ℤ ℤ) (d + 2)) :=
      @CategoryTheory.IsIso.comp_isIso _ _ _ _ _ _ _ hiso_g hiso_π
    let f_iso := GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (d + 2)) ≫
      BP.pair.singularHomologyπ (ModuleCat.of ℤ ℤ) (d + 2)
    have _ : CategoryTheory.IsIso f_iso := hiso_comp
    let e_iso := CategoryTheory.asIso f_iso
    have hhur' : f_iso.hom 1 = 0 := hhur
    have hinv := congrArg (fun z ↦ e_iso.inv.hom z) hhur'
    have hid : e_iso.inv.hom (f_iso.hom 1) = (1 : ℤ) :=
      ConcreteCategory.congr_hom e_iso.hom_inv_id (1 : ℤ)
    rw [hid, map_zero] at hinv
    exact one_ne_zero hinv
  have hNT : Nontrivial (RelHomotopyGroup (Fin (d + 1)) ⟨TopPair.ofSubset B, b⟩) :=
    ⟨mk p, 1, hp_ne⟩
  refine ⟨hNY, hNT, p.val, hpB, hglue, ?_, ?_⟩
  · rwa [pairClass_coe p hpB]
  · rw [pairClass_cubeVertTrans b hpB hpB hglue, pairClass_coe p hpB]
    intro hmul
    exact hp_ne (mul_eq_right.1 hmul)

end RelHomotopyGroup

section CubePairULift

private abbrev ZU := ULift.{u} ℤ

private def downCubeHom (m : ℕ) :
    C((cubeBoundaryPair.{u} m).fst, (cubeBoundaryPair.{0} m).fst) :=
  ⟨fun z ↦ ULift.up z.down, continuous_uliftUp.comp continuous_uliftDown⟩

private def downCubeMapAny {m r : ℕ} (c : SingularCube (cubeBoundaryPair.{u} m).fst r) :
    SingularCube (cubeBoundaryPair.{0} m).fst r :=
  (downCubeHom m).comp c

private lemma isDegenerate_downCubeMapAny {m r : ℕ}
    {c : SingularCube (cubeBoundaryPair.{u} m).fst r} (hc : c.IsDegenerate) :
    (downCubeMapAny c).IsDegenerate := by
  obtain ⟨i, hi⟩ := SingularCube.isDegenerate_iff.1 hc
  refine SingularCube.isDegenerate_iff.2 ⟨i, SingularCube.isDegenerateAt_iff.2 fun z t ↦ ?_⟩
  change downCubeHom m (c (Function.update z i t)) = downCubeHom m (c z)
  rw [SingularCube.isDegenerateAt_iff.1 hi z t]

private lemma exists_cocycle_ulift (n : ℕ) :
    ∃ ψ : ((cubeBoundaryPair.{u} (n + 2)).cubicalChainComplex ZU.{u}).X (n + 2) ⟶
        ModuleCat.of ZU.{u} ZU.{u},
      ((cubeBoundaryPair.{u} (n + 2)).cubicalChainComplex ZU.{u}).d (n + 3) (n + 2) ≫ ψ = 0 ∧
        ψ (TopPair.cubicalChainOfCube ZU.{u}
          (upCube.{u} (n + 2) : SingularCube (cubeBoundaryPair.{u} (n + 2)).fst (n + 2))) = 1 := by
  obtain ⟨ε, hε⟩ :=
    exists_singularCubicalHomologyIso_inv_homologyπ_cubeBoundaryPairCycle_eq_units_smul (n + 1)
  let K₀ := (cubeBoundaryPair.{0} (n + 2)).cubicalChainComplex ℤ
  let τ : K₀.homology (n + 2) →ₗ[ℤ] ℤ := (ε : ℤ) •
    ((TopPair.singularCubicalHomologyIso ℤ (cubeBoundaryPair.{0} (n + 2)) (n + 2)).inv ≫
      (singularHomologyCubeBoundaryPairIso (ModuleCat.of ℤ ℤ) (n + 2)).hom).hom
  have hτ : τ (K₀.homologyπ (n + 2) (cubeBoundaryPairCycle ℤ (n + 1))) = 1 := by
    rw [LinearMap.smul_apply, ModuleCat.hom_comp, LinearMap.comp_apply, hε]
    simp [← Units.val_mul]
  let φ : K₀.X (n + 2) ⟶ ModuleCat.of ℤ ℤ :=
    retraction (K₀.iCycles (n + 2)) ≫ K₀.homologyπ (n + 2) ≫ ModuleCat.ofHom τ
  have hφd : K₀.d (n + 3) (n + 2) ≫ φ = 0 :=
    (ChainComplex.d_comp_retraction_iCycles_comp_homologyπ_assoc _ _ _).trans zero_comp
  have hφ : φ (TopPair.cubicalChainOfCube ℤ
      (upCube.{0} (n + 2) : SingularCube (cubeBoundaryPair.{0} (n + 2)).fst (n + 2))) = 1 := by
    rw [← iCycles_cubeBoundaryPairCycle, ← ConcreteCategory.comp_apply, IsSplitMono.id_assoc]
    exact hτ
  let g : SingularCube (cubeBoundaryPair.{u} (n + 2)).fst (n + 2) → ZU.{u} :=
    fun c ↦ ULift.up (φ (TopPair.cubicalChainOfCube ℤ (downCubeMapAny c)))
  have hg (c : SingularCube (cubeBoundaryPair.{u} (n + 2)).fst (n + 2))
      (hc : SingularCube.IsDegenerate c) : g c = 0 := by
    simp only [g, TopPair.cubicalChainOfCube_eq_zero ℤ (isDegenerate_downCubeMapAny hc), map_zero]
    rfl
  have hg₀ : NormalizedCubicalChain.desc g hg ∘ₗ
      NormalizedCubicalChain.map ZU.{u} (cubeBoundaryPair.{u} (n + 2)).map.hom (n + 2) = 0 :=
    NormalizedCubicalChain.linearMap_ext fun c ↦ by
      simp only [LinearMap.comp_apply, NormalizedCubicalChain.map_ofCube,
        NormalizedCubicalChain.desc_ofCube, g, LinearMap.zero_apply]
      let c₀ : SingularCube (cubeBoundaryPair.{0} (n + 2)).snd (n + 2) :=
        ⟨fun y ↦ ⟨ULift.up (c y).val.down, (c y).property⟩,
          (continuous_uliftUp.comp (continuous_uliftDown.comp
            (continuous_subtypeVal.comp c.continuous))).subtype_mk _⟩
      have heq : downCubeMapAny ((cubeBoundaryPair.{u} (n + 2)).map.hom.comp c) =
          (cubeBoundaryPair.{0} (n + 2)).map.hom.comp c₀ := rfl
      rw [heq, TopPair.cubicalChainOfCube_map_comp_eq_zero, map_zero]
      rfl
  let ψ := TopPair.cubicalChainComplexXDesc ZU.{u} (NormalizedCubicalChain.desc g hg) hg₀
  have hψ (c : SingularCube (cubeBoundaryPair.{u} (n + 2)).fst (n + 2)) :
      ψ (TopPair.cubicalChainOfCube ZU.{u} c) =
        ULift.up (φ (TopPair.cubicalChainOfCube ℤ (downCubeMapAny c))) :=
    (TopPair.cubicalChainComplexXDesc_cubicalChainOfCube ZU.{u} _ hg₀ c).trans
      (NormalizedCubicalChain.desc_ofCube g hg c)
  have hψd (c : SingularCube (cubeBoundaryPair.{u} (n + 2)).fst (n + 3)) :
      ψ (((cubeBoundaryPair.{u} (n + 2)).cubicalChainComplex ZU.{u}).d (n + 3) (n + 2)
          (TopPair.cubicalChainOfCube ZU.{u} c)) =
        ULift.up (φ (K₀.d (n + 3) (n + 2)
          (TopPair.cubicalChainOfCube ℤ (downCubeMapAny c)))) := by
    have hface : ∀ (i : Fin (n + 3)) (e : I),
        downCubeMapAny (SingularCube.face i e c) = SingularCube.face i e (downCubeMapAny c) :=
      fun i e ↦ (SingularCube.face_comp i e (downCubeHom (n + 2)) c).symm
    rw [TopPair.d_cubicalChainOfCube_eq_sum, TopPair.d_cubicalChainOfCube_eq_sum,
      map_sum, map_sum]
    ext
    have hdown_sum : ∀ (f_term : Fin (n + 3) → ZU.{u}),
        (∑ i : Fin (n + 3), f_term i).down = ∑ i : Fin (n + 3), (f_term i).down :=
      fun f_term ↦ map_sum (ULift.ringEquiv : ZU.{u} ≃+* ℤ).toAddMonoidHom f_term Finset.univ
    refine (hdown_sum _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hlin := LinearMap.map_smul ψ ((-1 : ZU.{u}) ^ (i : ℕ))
      (TopPair.cubicalChainOfCube ZU.{u} (SingularCube.face i 0 c) -
        TopPair.cubicalChainOfCube ZU.{u} (SingularCube.face i 1 c))
    have hlin0 := LinearMap.map_smul φ.hom ((-1 : ℤ) ^ (i : ℕ))
      (TopPair.cubicalChainOfCube ℤ (SingularCube.face i 0 (downCubeMapAny c)) -
        TopPair.cubicalChainOfCube ℤ (SingularCube.face i 1 (downCubeMapAny c)))
    change (ψ _).down = φ.hom _
    rw [hlin, hlin0, map_sub, map_sub, hψ, hψ, hface, hface]
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with hi1 | hi1
    · have hiU : (-1 : ZU.{u}) ^ (i : ℕ) = 1 := by
        ext; change (-1 : ℤ) ^ (i : ℕ) = 1; exact hi1
      rw [hiU, hi1, one_smul, one_smul]; rfl
    · have hiU : (-1 : ZU.{u}) ^ (i : ℕ) = -1 := by
        ext; change (-1 : ℤ) ^ (i : ℕ) = -1; exact hi1
      rw [hiU, hi1, neg_one_smul, neg_one_smul]; rfl
  refine ⟨ModuleCat.ofHom ψ, ?_, ?_⟩
  · ext c
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, hψd,
      ← ConcreteCategory.comp_apply, hφd]
    rfl
  · rw [ModuleCat.ofHom_apply]
    have hup_val := hψ (upCube.{u} (n + 2) :
      SingularCube (cubeBoundaryPair.{u} (n + 2)).fst (n + 2))
    have hup : downCubeMapAny (upCube.{u} (n + 2) :
        SingularCube (cubeBoundaryPair.{u} (n + 2)).fst (n + 2)) = upCube.{0} (n + 2) := rfl
    exact hup_val.trans (by rw [hup, hφ]; rfl)

/-- Universe-polymorphic fundamental cycle comparison: in `cubeBoundaryPair.{u} (m + 1)` over
`ULift.{u} ℤ`, the cubical fundamental cycle maps under `singularCubicalHomologyIso.inv` to a unit
multiple `±1` of the singular generator `singularHomologyCubeBoundaryPairIso.inv 1`. -/
theorem exists_singularCubicalHomologyIso_inv_cubeBoundaryPairCycle_ulift (m : ℕ) :
    ∃ ε : ℤˣ,
      (TopPair.singularCubicalHomologyIso (ULift.{u} ℤ) (cubeBoundaryPair.{u} (m + 1)) (m + 1)).inv
        (((cubeBoundaryPair.{u} (m + 1)).cubicalChainComplex (ULift.{u} ℤ)).homologyπ (m + 1)
          (cubeBoundaryPairCycle (ULift.{u} ℤ) m)) =
      (ε : ℤ) •
        (singularHomologyCubeBoundaryPairIso (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
          (m + 1)).inv 1 := by
  cases m with
  | zero =>
    refine ⟨1, ?_⟩
    rw [Units.val_one, one_smul]
    exact singularCubicalHomologyIso_inv_homologyπ_cubeBoundaryPairCycle_zero ZU.{u}
  | succ n =>
    obtain ⟨ψ, hψd, hψ⟩ := exists_cocycle_ulift.{u} n
    let K := (cubeBoundaryPair.{u} (n + 2)).cubicalChainComplex ZU.{u}
    let x := K.homologyπ (n + 2) (cubeBoundaryPairCycle ZU.{u} (n + 1))
    have hψd' : K.d ((ComplexShape.up ℕ).next (n + 2)) (n + 2) ≫ ψ = 0 := by
      rwa [CochainComplex.next]
    let Ψ := ChainComplex.kronecker ZU.{u} K (ModuleCat.of ZU.{u} ZU.{u}) (n + 2)
      (ChainComplex.homologyClassOfComp ZU.{u} (ModuleCat.of ZU.{u} ZU.{u}) ψ hψd' (𝟙 _))
    have hΨ : Ψ x = 1 := by
      have h := ConcreteCategory.congr_hom
        (ChainComplex.homologyπ_kronecker_homologyClassOfComp (k := ZU.{u}) ψ hψd'
          (𝟙 (ModuleCat.of ZU.{u} ZU.{u})))
        (cubeBoundaryPairCycle ZU.{u} (n + 1))
      rw [Category.comp_id, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        iCycles_cubeBoundaryPairCycle, hψ] at h
      exact h
    let iso_sing := singularHomologyCubeBoundaryPairIso (ModuleCat.of ZU.{u} ZU.{u}) (n + 2)
    let iso_cub := TopPair.singularCubicalHomologyIso ZU.{u} (cubeBoundaryPair.{u} (n + 2)) (n + 2)
    let c : ℤ := (iso_sing.hom (iso_cub.inv x)).down
    have hc1 : c • (1 : ZU.{u}) = iso_sing.hom (iso_cub.inv x) := by
      ext; simp [c]
    have hx_eq : iso_cub.inv x = c • iso_sing.inv 1 := by
      have hm := map_zsmul iso_sing.inv.hom c (1 : ZU.{u})
      change iso_sing.inv (c • 1) = c • iso_sing.inv 1 at hm
      rw [← hm, hc1, Iso.hom_inv_id_apply]
    have hx_cub : x = c • iso_cub.hom (iso_sing.inv 1) := by
      have hm := map_zsmul iso_cub.hom.hom c (iso_sing.inv 1)
      change iso_cub.hom (c • iso_sing.inv 1) = c • iso_cub.hom (iso_sing.inv 1) at hm
      rw [← hm, ← hx_eq, Iso.inv_hom_id_apply]
    have hunit : IsUnit c := by
      have hm := map_zsmul Ψ.hom c (iso_cub.hom (iso_sing.inv 1))
      change Ψ (c • iso_cub.hom (iso_sing.inv 1)) =
        c • Ψ (iso_cub.hom (iso_sing.inv 1)) at hm
      rw [← hx_cub, hΨ] at hm
      have hmul : c * (Ψ (iso_cub.hom (iso_sing.inv 1))).down = 1 := by
        have hd := congrArg ULift.down hm.symm
        simpa using hd
      exact IsUnit.of_mul_eq_one _ hmul
    exact ⟨hunit.unit, by rw [hunit.unit_spec]; exact hx_eq⟩

end CubePairULift

end TauCeti

end
