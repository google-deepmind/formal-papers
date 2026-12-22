/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2ePart3
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.Basic
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.DiscDrawing
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2a
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2d
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S3a

/-!
Part 4 of the 5 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2e`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM09.S2ePart3`.
-/

@[expose] public section
namespace PaperLib.GraphMinor.GM09
open Set Function Topology Metric Graph PaperLib.GraphMinor PaperLib.GraphMinor.Surface
    PaperLib.GraphMinor.GM06 PaperLib.GraphMinor.GM11
universe u v
variable {α : Type u} {β : Type v}
noncomputable section

open Classical in
theorem shiftedAngle_iterate_strictMono {Ω : CyclicPerm α} {L : List α}
    (hnd : L.Nodup)
    (hL_next : ∀ (i : ℕ) (hi : i < L.length),
      Ω.toFun (L[i]'hi) = L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))
    {θ : α → ℝ}
    (hθ_mono : ∀ i j (hi : i < L.length) (hj : j < L.length),
      i < j → θ (L[i]'hi) < θ (L[j]'hj))
    (hθ_span : ∀ i (hi : i < L.length),
      θ (L[i]'hi) < θ (L[0]'(Nat.zero_lt_of_lt hi)) + 2 * Real.pi)
    {i₀ : ℕ} (hi₀ : i₀ < L.length) {d₁ d₂ : ℕ}
    (hd₁₂ : d₁ < d₂) (hd₂ : d₂ < L.length) :
    shiftedAngle L θ i₀ ((Ω.toFun^[d₁]) (L[i₀]'hi₀)) <
      shiftedAngle L θ i₀ ((Ω.toFun^[d₂]) (L[i₀]'hi₀)) := by
  have hpos : 0 < L.length := Nat.zero_lt_of_lt hi₀
  rw [iterate_toFun_eq_getElem_of_next hL_next hi₀ d₁,
    iterate_toFun_eq_getElem_of_next hL_next hi₀ d₂]
  have hm₁ : (i₀ + d₁) % L.length < L.length := Nat.mod_lt _ hpos
  have hm₂ : (i₀ + d₂) % L.length < L.length := Nat.mod_lt _ hpos
  have hmem₁ : L[(i₀ + d₁) % L.length]'hm₁ ∈ L := List.getElem_mem hm₁
  have hmem₂ : L[(i₀ + d₂) % L.length]'hm₂ ∈ L := List.getElem_mem hm₂
  simp only [shiftedAngle, hmem₁, hmem₂, ↓reduceDIte,
    CyclicPerm.indexOfMem_getElem hnd hm₁, CyclicPerm.indexOfMem_getElem hnd hm₂]
  by_cases h1 : i₀ + d₁ < L.length <;> by_cases h2 : i₀ + d₂ < L.length
  · have hmod₁ : (i₀ + d₁) % L.length = i₀ + d₁ := Nat.mod_eq_of_lt h1
    have hmod₂ : (i₀ + d₂) % L.length = i₀ + d₂ := Nat.mod_eq_of_lt h2
    have hn₁ : ¬ (i₀ + d₁) % L.length < i₀ := by omega
    have hn₂ : ¬ (i₀ + d₂) % L.length < i₀ := by omega
    simp only [hn₁, hn₂, ↓reduceIte]
    exact hθ_mono _ _ hm₁ hm₂ (by omega)
  · have hmod₁ : (i₀ + d₁) % L.length = i₀ + d₁ := Nat.mod_eq_of_lt h1
    have hmod₂ : (i₀ + d₂) % L.length = i₀ + d₂ - L.length :=
      mod_eq_sub_of_le_of_lt (by omega) (by omega)
    have hn₁ : ¬ (i₀ + d₁) % L.length < i₀ := by omega
    have hp₂ : (i₀ + d₂) % L.length < i₀ := by omega
    simp only [hn₁, hp₂, ↓reduceIte]
    have h_sp := hθ_span ((i₀ + d₁) % L.length) hm₁
    by_cases h0 : (i₀ + d₂) % L.length = 0
    · have h_eq : θ (L[0]'hpos) = θ (L[(i₀ + d₂) % L.length]'hm₂) := by congr 2; exact h0.symm
      linarith
    · have h_gt0 : 0 < (i₀ + d₂) % L.length := Nat.pos_of_ne_zero h0
      have h_m0 := hθ_mono 0 ((i₀ + d₂) % L.length) hpos hm₂ h_gt0
      linarith
  · omega
  · have hmod₁ : (i₀ + d₁) % L.length = i₀ + d₁ - L.length :=
      mod_eq_sub_of_le_of_lt (by omega) (by omega)
    have hmod₂ : (i₀ + d₂) % L.length = i₀ + d₂ - L.length :=
      mod_eq_sub_of_le_of_lt (by omega) (by omega)
    have hp₁ : (i₀ + d₁) % L.length < i₀ := by omega
    have hp₂ : (i₀ + d₂) % L.length < i₀ := by omega
    simp only [hp₁, hp₂, ↓reduceIte]
    have h_lt := hθ_mono _ _ hm₁ hm₂ (by omega)
    linarith

open Classical in
theorem shiftedAngle_iterate_lt_span {Ω : CyclicPerm α} {L : List α}
    (hnd : L.Nodup)
    (hL_next : ∀ (i : ℕ) (hi : i < L.length),
      Ω.toFun (L[i]'hi) = L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))
    {θ : α → ℝ}
    (hθ_mono : ∀ i j (hi : i < L.length) (hj : j < L.length),
      i < j → θ (L[i]'hi) < θ (L[j]'hj))
    (hθ_span : ∀ i (hi : i < L.length),
      θ (L[i]'hi) < θ (L[0]'(Nat.zero_lt_of_lt hi)) + 2 * Real.pi)
    {i₀ : ℕ} (hi₀ : i₀ < L.length) {d : ℕ} (hd : d < L.length) :
    shiftedAngle L θ i₀ ((Ω.toFun^[d]) (L[i₀]'hi₀)) <
      shiftedAngle L θ i₀ (L[i₀]'hi₀) + 2 * Real.pi := by
  have hpos : 0 < L.length := Nat.zero_lt_of_lt hi₀
  rw [shiftedAngle_getElem_self hnd θ hi₀, iterate_toFun_eq_getElem_of_next hL_next hi₀ d]
  have hm : (i₀ + d) % L.length < L.length := Nat.mod_lt _ hpos
  have hmem : L[(i₀ + d) % L.length]'hm ∈ L := List.getElem_mem hm
  simp only [shiftedAngle, hmem, ↓reduceDIte, CyclicPerm.indexOfMem_getElem hnd hm]
  by_cases h1 : i₀ + d < L.length
  · have hmod : (i₀ + d) % L.length = i₀ + d := Nat.mod_eq_of_lt h1
    have hn : ¬ (i₀ + d) % L.length < i₀ := by omega
    simp only [hn, ↓reduceIte]
    have h_sp := hθ_span ((i₀ + d) % L.length) hm
    by_cases hi0 : i₀ = 0
    · have h_eq : θ (L[0]'hpos) = θ (L[i₀]'hi₀) := by congr 2; exact hi0.symm
      linarith
    · have h_gt0 := hθ_mono 0 i₀ hpos hi₀ (Nat.pos_of_ne_zero hi0)
      linarith
  · have hmod : (i₀ + d) % L.length = i₀ + d - L.length :=
      mod_eq_sub_of_le_of_lt (by omega) (by omega)
    have hp : (i₀ + d) % L.length < i₀ := by omega
    simp only [hp, ↓reduceIte]
    have h_lt := hθ_mono _ i₀ hm hi₀ (by omega)
    linarith

/-- A nodup list `L` enumerating `Ω.bar` in `Ω.toFun`-orbit order. -/
def CyclicPerm.IsOrbitList (Ω : CyclicPerm α) (L : List α) : Prop :=
  L.Nodup ∧ L ≠ [] ∧ {v | v ∈ L} = Ω.bar ∧
    ∀ (i : ℕ) (hi : i < L.length),
      Ω.toFun (L[i]'hi) = L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))

theorem CyclicPerm.isOrbitList_ofNodupList (L : List α) (hnd : L.Nodup) (hne : L ≠ []) :
    (CyclicPerm.ofNodupList L hnd hne).IsOrbitList L :=
  ⟨hnd, hne, rfl, fun _ hi => CyclicPerm.ofNodupList_toFun_getElem L hnd hne hi⟩

theorem isOrbitList_splitList (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar) :
    (splitCyclicPerm S hs ht hst hP hP_bar).IsOrbitList (splitList S hs ht hP) :=
  CyclicPerm.isOrbitList_ofNodupList _ _ _

theorem CyclicPerm.exists_isOrbitList_starting_at (Ω : CyclicPerm α) {w₀ : α} (hw₀ : w₀ ∈ Ω.bar) :
    ∃ L : List α, Ω.IsOrbitList L ∧ ∀ h : 0 < L.length, L[0]'h = w₀ := by
  let K := Ω.hitStep hw₀ hw₀
  have hK1 : 1 ≤ K := Ω.hitStep_ge_one hw₀ hw₀
  have hK_eq : (Ω.toFun^[K]) w₀ = w₀ := Ω.iterate_hitStep hw₀ hw₀
  have hK_min : ∀ j : ℕ, 1 ≤ j → j < K → (Ω.toFun^[j]) w₀ ≠ w₀ :=
    fun j hj1 hjK => Ω.iterate_ne_of_lt_hitStep hw₀ hw₀ hj1 hjK
  let L : List α := (List.range K).map (fun i => (Ω.toFun^[i]) w₀)
  have hlen : L.length = K := by simp [L]
  have hget : ∀ (i : ℕ) (hi : i < L.length), L[i]'hi = (Ω.toFun^[i]) w₀ := by
    intro i _; simp [L]
  have hnd : L.Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij heq
    rw [hget i hi, hget j hj] at heq
    rw [hlen] at hi hj
    have hiter : (Ω.toFun^[i]) ((Ω.toFun^[j - i]) w₀) = (Ω.toFun^[i]) w₀ := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hij), heq]
    have hsub := Ω.injOn_iterate i (Ω.iterate_mem (j - i) hw₀) hw₀ hiter
    exact (hK_min (j - i) (by omega) (by omega) hsub).elim
  have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hbar : {v | v ∈ L} = Ω.bar := by
    ext v
    simp only [mem_ofPred_eq, List.mem_iff_getElem, hlen]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hget i (by omega)]
      exact Ω.iterate_mem i hw₀
    · intro hv
      obtain ⟨m, rfl⟩ := Ω.single_orbit w₀ hw₀ v hv
      have hmul : ∀ q : ℕ, (Ω.toFun^[K * q]) w₀ = w₀ := by
        intro q
        induction q with
        | zero => rfl
        | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hK_eq]
      refine ⟨m % K, Nat.mod_lt _ (by omega), ?_⟩
      rw [hget (m % K) (by rw [hlen]; exact Nat.mod_lt _ (by omega))]
      conv_rhs => rw [← Nat.div_add_mod m K, add_comm]
      rw [Function.iterate_add_apply, hmul]
  have hnext : ∀ (i : ℕ) (hi : i < L.length),
      Ω.toFun (L[i]'hi) = L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
    intro i hi
    have hiK : i < K := hlen ▸ hi
    rw [hget i hi, hget ((i + 1) % L.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt hi)),
      ← Function.iterate_succ_apply' Ω.toFun i w₀, hlen]
    by_cases h1 : i + 1 < K
    · rw [Nat.mod_eq_of_lt h1]
    · have hi_eq : i + 1 = K := by omega
      rw [hi_eq, Nat.mod_self, Function.iterate_zero_apply]
      change (Ω.toFun^[i + 1]) w₀ = w₀
      rw [hi_eq, hK_eq]
  exact ⟨L, ⟨hnd, hne, hbar, hnext⟩, fun h => hget 0 h⟩

theorem CyclicPerm.exists_isOrbitList_of_mem (Ω : CyclicPerm α) {w₀ : α} (hw₀ : w₀ ∈ Ω.bar) :
    ∃ L : List α, Ω.IsOrbitList L :=
  (Ω.exists_isOrbitList_starting_at hw₀).imp fun _ h => h.1

/-- An angle assignment `θ : α → ℝ` is valid on `L` if it is strictly increasing along `L`
and spans strictly less than `2π`. -/
def IsValidAngle (L : List α) (θ : α → ℝ) : Prop :=
  (∀ i j (hi : i < L.length) (hj : j < L.length), i < j → θ (L[i]'hi) < θ (L[j]'hj)) ∧
  (∀ i (hi : i < L.length), θ (L[i]'hi) < θ (L[0]'(Nat.zero_lt_of_lt hi)) + 2 * Real.pi)

theorem injOn_circle_exp_of_isValidAngle {Ω : CyclicPerm α} {L : List α}
    (hL : Ω.IsOrbitList L) {θ : α → ℝ} (hθ : IsValidAngle L θ) :
    InjOn (fun v => (Circle.exp (θ v) : ℂ)) Ω.bar := by
  intro u hu v hv heq
  rw [← hL.2.2.1, mem_ofPred_eq, List.mem_iff_getElem] at hu hv
  obtain ⟨i, hi, rfl⟩ := hu
  obtain ⟨j, hj, rfl⟩ := hv
  have hexp : Circle.exp (θ (L[i]'hi)) = Circle.exp (θ (L[j]'hj)) := Subtype.ext heq
  have hpos : 0 < L.length := Nat.zero_lt_of_lt hi
  have hge0 : ∀ k (hk : k < L.length), θ (L[0]'hpos) ≤ θ (L[k]'hk) := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | hpos_k
    · exact le_rfl
    · exact (hθ.1 0 k hpos hk hpos_k).le
  have hθ_eq : θ (L[i]'hi) = θ (L[j]'hj) := by
    apply circle_exp_inj_of_abs_sub_lt _ hexp
    exact abs_lt.mpr ⟨by linarith [hge0 i hi, hθ.2 j hj], by linarith [hge0 j hj, hθ.2 i hi]⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · linarith [hθ.1 i j hi hj hij]
  · rfl
  · linarith [hθ.1 j i hj hi hji]

theorem hitStep_add_hitStep_le_length {Ω : CyclicPerm α} {L : List α}
    (hL : Ω.IsOrbitList L) {s t : α} (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar) (hst : s ≠ t) :
    Ω.hitStep hs ht + Ω.hitStep ht hs ≤ L.length := by
  have hsL : s ∈ L := by rwa [← hL.2.2.1] at hs
  let i₀ := CyclicPerm.indexOfMem L hsL
  have hi₀ : i₀ < L.length := CyclicPerm.indexOfMem_lt L hsL
  have hpos : 0 < L.length := Nat.zero_lt_of_lt hi₀
  have hLi₀ : L[i₀]'hi₀ = s := CyclicPerm.getElem_indexOfMem L hsL
  have hiter_len : (Ω.toFun^[L.length]) s = s := by
    rw [← hLi₀, iterate_toFun_eq_getElem_of_next hL.2.2.2 hi₀ L.length]
    congr 1
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi₀]
  have hk₁_lt : Ω.hitStep hs ht < L.length := by
    by_contra hge
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
    · have : t = s := by rw [← Ω.iterate_hitStep hs ht, ← heq, hiter_len]
      exact hst this.symm
    · exact Ω.iterate_ne_self_of_lt_hitStep hs ht hst hpos hgt hiter_len
  by_contra hgt
  have hrem_pos : 1 ≤ L.length - Ω.hitStep hs ht := by omega
  have hrem_lt : L.length - Ω.hitStep hs ht < Ω.hitStep ht hs := by omega
  have hrem_eq : (Ω.toFun^[L.length - Ω.hitStep hs ht]) t = s := by
    calc (Ω.toFun^[L.length - Ω.hitStep hs ht]) t
      _ = (Ω.toFun^[L.length - Ω.hitStep hs ht]) ((Ω.toFun^[Ω.hitStep hs ht]) s) := by
        rw [Ω.iterate_hitStep hs ht]
      _ = s := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hiter_len]
  exact Ω.iterate_ne_of_lt_hitStep ht hs hrem_pos hrem_lt hrem_eq

open Classical in
/-- Angle assignment on `splitList S hs ht hP` for the upper half-disc society `S₁`. -/
def upperSplitAngle {G P : Graph α β} {s t : α}
    (hP : IsGraphPathWithEnds G P s t) (θ' : α → ℝ) (v : α) : ℝ :=
  let L_P := (pathWalkTS hP).support
  let m := L_P.length
  if hv : v ∈ L_P then
    2 * Real.pi - Real.arccos (pathX m (CyclicPerm.indexOfMem L_P hv))
  else
    2 * Real.pi + Real.pi * (θ' v - θ' s) / (θ' t - θ' s)

open Classical in
/-- Angle assignment on `splitList S ht hs hP.symm` for the lower half-disc society `S₂`. -/
def lowerSplitAngle {G P : Graph α β} {s t : α}
    (hP : IsGraphPathWithEnds G P s t) (θ' : α → ℝ) (v : α) : ℝ :=
  let L_P := (pathWalkTS hP).support
  let m := L_P.length
  if hv : v ∈ L_P then
    Real.arccos (pathX m (CyclicPerm.indexOfMem L_P hv))
  else
    Real.pi + Real.pi * (θ' v - θ' t) / (θ' s + 2 * Real.pi - θ' t)

open Classical in
theorem upperSplitAngle_of_mem_P {G P : Graph α β} {s t : α}
    (hP : IsGraphPathWithEnds G P s t) (θ' : α → ℝ) {k : ℕ}
    (hk : k < (pathWalkTS hP).support.length) :
    upperSplitAngle hP θ' ((pathWalkTS hP).support[k]'hk) =
      2 * Real.pi - Real.arccos (pathX (pathWalkTS hP).support.length k) := by
  have hmem : (pathWalkTS hP).support[k]'hk ∈ (pathWalkTS hP).support := List.getElem_mem hk
  simp only [upperSplitAngle, hmem, ↓reduceDIte,
    CyclicPerm.indexOfMem_getElem (isSimple_pathWalkTS hP) hk]

open Classical in
theorem upperSplitAngle_of_not_mem_P {G P : Graph α β} {s t : α}
    (hP : IsGraphPathWithEnds G P s t) (θ' : α → ℝ) {v : α}
    (hv : v ∉ V(P)) :
    upperSplitAngle hP θ' v =
      2 * Real.pi + Real.pi * (θ' v - θ' s) / (θ' t - θ' s) := by
  have hv_not : v ∉ (pathWalkTS hP).support := fun h =>
    hv (by rw [vertexSet_eq_support_pathWalkTS hP]; exact h)
  simp [upperSplitAngle, hv_not]

open Classical in
theorem lowerSplitAngle_of_mem_P {G P : Graph α β} {s t : α}
    (hP : IsGraphPathWithEnds G P s t) (θ' : α → ℝ) {k : ℕ}
    (hk : k < (pathWalkTS hP).support.length) :
    lowerSplitAngle hP θ' ((pathWalkTS hP).support[k]'hk) =
      Real.arccos (pathX (pathWalkTS hP).support.length k) := by
  have hmem : (pathWalkTS hP).support[k]'hk ∈ (pathWalkTS hP).support := List.getElem_mem hk
  simp only [lowerSplitAngle, hmem, ↓reduceDIte,
    CyclicPerm.indexOfMem_getElem (isSimple_pathWalkTS hP) hk]

open Classical in
theorem lowerSplitAngle_of_not_mem_P {G P : Graph α β} {s t : α}
    (hP : IsGraphPathWithEnds G P s t) (θ' : α → ℝ) {v : α}
    (hv : v ∉ V(P)) :
    lowerSplitAngle hP θ' v =
      Real.pi + Real.pi * (θ' v - θ' t) / (θ' s + 2 * Real.pi - θ' t) := by
  have hv_not : v ∉ (pathWalkTS hP).support := fun h =>
    hv (by rw [vertexSet_eq_support_pathWalkTS hP]; exact h)
  simp [lowerSplitAngle, hv_not]

theorem arccos_pathX_strictAnti {m : ℕ} (hm : 2 ≤ m) {i j : ℕ} (hij : i < j) (hj : j < m) :
    Real.arccos (pathX m j) < Real.arccos (pathX m i) :=
  Real.strictAntiOn_arccos (pathX_mem_Icc hm (Nat.lt_trans hij hj)) (pathX_mem_Icc hm hj)
    (pathX_strictMono hm hij)

theorem isValidAngle_upperSplitAngle (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    {θ' : α → ℝ}
    (h_st : θ' s < θ' t)
    (h_W1_bounds : ∀ a (ha : a < (S.Ω.intervalList hs ht).length),
      θ' s < θ' ((S.Ω.intervalList hs ht)[a]'ha) ∧
      θ' ((S.Ω.intervalList hs ht)[a]'ha) < θ' t)
    (h_W1_mono : ∀ a₁ a₂ (ha₁ : a₁ < (S.Ω.intervalList hs ht).length)
      (ha₂ : a₂ < (S.Ω.intervalList hs ht).length),
      a₁ < a₂ → θ' ((S.Ω.intervalList hs ht)[a₁]'ha₁) < θ' ((S.Ω.intervalList hs ht)[a₂]'ha₂)) :
    IsValidAngle (splitList S hs ht hP) (upperSplitAngle hP θ') := by
  let L₁ := splitList S hs ht hP
  let m := (pathWalkTS hP).support.length
  have hm : 2 ≤ m := two_le_length_support_pathWalkTS hst hP
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiff : 0 < θ' t - θ' s := by linarith
  have h_val_lt : ∀ i (hi : i < m),
      upperSplitAngle hP θ' (L₁[i]'(by rw [length_splitList]; omega)) =
        2 * Real.pi - Real.arccos (pathX m i) := by
    intro i hi
    rw [getElem_splitList_of_lt S hs ht hP hi, upperSplitAngle_of_mem_P hP θ' hi]
  have h_val_ge : ∀ i (hmi : m ≤ i) (hi : i < L₁.length),
      upperSplitAngle hP θ' (L₁[i]'hi) =
        2 * Real.pi + Real.pi *
          (θ' ((S.Ω.intervalList hs ht)[i - m]'(by rw [length_splitList] at hi; omega)) - θ' s) /
          (θ' t - θ' s) := by
    intro i hmi hi
    have hnotP : L₁[i]'hi ∉ V(P) := by
      rw [getElem_splitList_mem_P_iff S hs ht hst hP hP_bar hi]
      omega
    rw [upperSplitAngle_of_not_mem_P hP θ' hnotP, getElem_splitList_of_le S hs ht hP hmi hi]
  have h_0_val : upperSplitAngle hP θ' (L₁[0]'(by rw [length_splitList]; omega)) = Real.pi := by
    rw [h_val_lt 0 (by omega), pathX_zero, Real.arccos_neg_one]
    ring
  refine ⟨fun i j hi hj hij => ?_, fun i hi => ?_⟩
  · by_cases him : i < m <;> by_cases hjm : j < m
    · rw [h_val_lt i him, h_val_lt j hjm]
      linarith [arccos_pathX_strictAnti hm hij hjm]
    · rw [h_val_lt i him, h_val_ge j (by omega) hj]
      have harc : 0 ≤ Real.arccos (pathX m i) := Real.arccos_nonneg _
      have hb := (h_W1_bounds (j - m) (by rw [length_splitList] at hj; omega)).1
      have hpos : 0 < Real.pi * (θ' ((S.Ω.intervalList hs ht)[j -
          m]'(by rw [length_splitList] at hj; omega)) - θ' s) / (θ' t - θ' s) :=
        div_pos (mul_pos hpi (by linarith)) hdiff
      linarith
    · omega
    · rw [h_val_ge i (by omega) hi, h_val_ge j (by omega) hj]
      have hmono := h_W1_mono (i - m) (j - m)
        (by rw [length_splitList] at hi; omega) (by rw [length_splitList] at hj; omega) (by omega)
      have hlt_div :
          Real.pi * (θ' ((S.Ω.intervalList hs ht)[i - m]'(by rw [length_splitList] at hi; omega)) -
              θ' s) / (θ' t - θ' s) <
          Real.pi * (θ' ((S.Ω.intervalList hs ht)[j - m]'(by rw [length_splitList] at hj; omega)) -
              θ' s) / (θ' t - θ' s) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hpi) hdiff
      linarith
  · rw [h_0_val]
    by_cases him : i < m
    · rw [h_val_lt i him]
      have harc : 0 ≤ Real.arccos (pathX m i) := Real.arccos_nonneg _
      linarith
    · rw [h_val_ge i (by omega) hi]
      have hb := (h_W1_bounds (i - m) (by rw [length_splitList] at hi; omega)).2
      have hlt_pi :
          Real.pi * (θ' ((S.Ω.intervalList hs ht)[i - m]'(by rw [length_splitList] at hi; omega)) -
              θ' s) / (θ' t - θ' s) < Real.pi := by
        rw [div_lt_iff₀ hdiff]
        nlinarith
      linarith

theorem isValidAngle_lowerSplitAngle (S : Society α β) {P : Graph α β} {s t : α}
    (hs : s ∈ S.Ω.bar) (ht : t ∈ S.Ω.bar) (hst : s ≠ t)
    (hP : IsGraphPathWithEnds S.G P s t)
    (hP_bar : Disjoint (V(P) \ {s, t}) S.Ω.bar)
    {θ' : α → ℝ}
    (h_span : θ' t < θ' s + 2 * Real.pi)
    (h_W2_bounds : ∀ b (hb : b < (S.Ω.intervalList ht hs).length),
      θ' t < θ' ((S.Ω.intervalList ht hs)[b]'hb) ∧
      θ' ((S.Ω.intervalList ht hs)[b]'hb) < θ' s + 2 * Real.pi)
    (h_W2_mono : ∀ b₁ b₂ (hb₁ : b₁ < (S.Ω.intervalList ht hs).length)
      (hb₂ : b₂ < (S.Ω.intervalList ht hs).length),
      b₁ < b₂ → θ' ((S.Ω.intervalList ht hs)[b₁]'hb₁) < θ' ((S.Ω.intervalList ht hs)[b₂]'hb₂)) :
    IsValidAngle (splitList S ht hs hP.symm) (lowerSplitAngle hP θ') := by
  let L₂ := splitList S ht hs hP.symm
  let m := (pathWalkTS hP).support.length
  have hm : 2 ≤ m := two_le_length_support_pathWalkTS hst hP
  have hlen_symm : (pathWalkTS hP.symm).support.length = m := by
    rw [support_pathWalkTS_symm hP, List.length_reverse]
  have hP_bar₂ : Disjoint (V(P) \ {t, s}) S.Ω.bar := by rw [pair_comm]; exact hP_bar
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiff : 0 < θ' s + 2 * Real.pi - θ' t := by linarith
  have h_val_lt : ∀ i (hi : i < m),
      lowerSplitAngle hP θ' (L₂[i]'(by rw [length_splitList, hlen_symm]; omega)) =
        Real.arccos (pathX m (m - 1 - i)) := by
    intro i hi
    have hi_symm : i < (pathWalkTS hP.symm).support.length := hlen_symm ▸ hi
    have h_elem : L₂[i]'(by rw [length_splitList, hlen_symm]; omega) =
        (pathWalkTS hP).support[m - 1 - i]'(by omega) := by
      rw [getElem_splitList_of_lt S ht hs hP.symm hi_symm]
      simp only [support_pathWalkTS_symm hP, List.getElem_reverse]
      rfl
    rw [h_elem, lowerSplitAngle_of_mem_P hP θ' (by omega)]
  have h_val_ge : ∀ i (hmi : m ≤ i) (hi : i < L₂.length),
      lowerSplitAngle hP θ' (L₂[i]'hi) =
        Real.pi + Real.pi *
          (θ' ((S.Ω.intervalList ht hs)[i - m]'(by rw [length_splitList, hlen_symm] at hi; omega)) -
              θ' t) /
          (θ' s + 2 * Real.pi - θ' t) := by
    intro i hmi hi
    have hmi_symm : (pathWalkTS hP.symm).support.length ≤ i := hlen_symm ▸ hmi
    have hnotP : L₂[i]'hi ∉ V(P) := by
      rw [getElem_splitList_mem_P_iff S ht hs hst.symm hP.symm hP_bar₂ hi, hlen_symm]
      omega
    rw [lowerSplitAngle_of_not_mem_P hP θ' hnotP, getElem_splitList_of_le S ht hs hP.symm hmi_symm
        hi]
    congr 6
    rw [hlen_symm]
  have h_0_val : lowerSplitAngle hP θ' (L₂[0]'(by rw [length_splitList, hlen_symm]; omega)) = 0 :=
      by
    rw [h_val_lt 0 (by omega), Nat.sub_zero, pathX_pred hm, Real.arccos_one]
  refine ⟨fun i j hi hj hij => ?_, fun i hi => ?_⟩
  · by_cases him : i < m <;> by_cases hjm : j < m
    · rw [h_val_lt i him, h_val_lt j hjm]
      exact arccos_pathX_strictAnti hm (by omega) (by omega)
    · rw [h_val_lt i him, h_val_ge j (by omega) hj]
      have harc : Real.arccos (pathX m (m - 1 - i)) ≤ Real.pi := Real.arccos_le_pi _
      have hb := (h_W2_bounds (j - m) (by rw [length_splitList, hlen_symm] at hj; omega)).1
      have hpos : 0 < Real.pi * (θ' ((S.Ω.intervalList ht hs)[j -
          m]'(by rw [length_splitList, hlen_symm] at hj; omega)) - θ' t) /
          (θ' s + 2 * Real.pi - θ' t) :=
        div_pos (mul_pos hpi (by linarith)) hdiff
      linarith
    · omega
    · rw [h_val_ge i (by omega) hi, h_val_ge j (by omega) hj]
      have hmono := h_W2_mono (i - m) (j - m)
        (by rw [length_splitList, hlen_symm] at hi; omega)
        (by rw [length_splitList, hlen_symm] at hj; omega) (by omega)
      have hlt_div :
          Real.pi * (θ' ((S.Ω.intervalList ht hs)[i -
              m]'(by rw [length_splitList, hlen_symm] at hi; omega)) - θ' t) /
              (θ' s + 2 * Real.pi - θ' t) <
          Real.pi * (θ' ((S.Ω.intervalList ht hs)[j -
              m]'(by rw [length_splitList, hlen_symm] at hj; omega)) - θ' t) /
              (θ' s + 2 * Real.pi - θ' t) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hpi) hdiff
      linarith
  · rw [h_0_val]
    by_cases him : i < m
    · rw [h_val_lt i him]
      have harc : Real.arccos (pathX m (m - 1 - i)) ≤ Real.pi := Real.arccos_le_pi _
      linarith
    · rw [h_val_ge i (by omega) hi]
      have hb := (h_W2_bounds (i - m) (by rw [length_splitList, hlen_symm] at hi; omega)).2
      have hlt_pi :
          Real.pi * (θ' ((S.Ω.intervalList ht hs)[i -
              m]'(by rw [length_splitList, hlen_symm] at hi; omega)) - θ' t) /
              (θ' s + 2 * Real.pi - θ' t) < Real.pi := by
        rw [div_lt_iff₀ hdiff]
        nlinarith
      linarith

open Classical in
theorem shiftedAngle_intervalList_props {Ω : CyclicPerm α} {L : List α}
    (hL : Ω.IsOrbitList L) {θ : α → ℝ} (hθ : IsValidAngle L θ)
    {s t : α} (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar) (hst : s ≠ t) :
    let hsL : s ∈ L := by rwa [← hL.2.2.1] at hs
    let i₀ := CyclicPerm.indexOfMem L hsL
    let θ' := shiftedAngle L θ i₀
    θ' s < θ' t ∧
    θ' t < θ' s + 2 * Real.pi ∧
    (∀ a (ha : a < (Ω.intervalList hs ht).length),
      θ' s < θ' ((Ω.intervalList hs ht)[a]'ha) ∧
      θ' ((Ω.intervalList hs ht)[a]'ha) < θ' t) ∧
    (∀ a₁ a₂ (ha₁ : a₁ < (Ω.intervalList hs ht).length)
      (ha₂ : a₂ < (Ω.intervalList hs ht).length),
      a₁ < a₂ → θ' ((Ω.intervalList hs ht)[a₁]'ha₁) < θ' ((Ω.intervalList hs ht)[a₂]'ha₂)) ∧
    (∀ b (hb : b < (Ω.intervalList ht hs).length),
      θ' t < θ' ((Ω.intervalList ht hs)[b]'hb) ∧
      θ' ((Ω.intervalList ht hs)[b]'hb) < θ' s + 2 * Real.pi) ∧
    (∀ b₁ b₂ (hb₁ : b₁ < (Ω.intervalList ht hs).length)
      (hb₂ : b₂ < (Ω.intervalList ht hs).length),
      b₁ < b₂ → θ' ((Ω.intervalList ht hs)[b₁]'hb₁) < θ' ((Ω.intervalList ht hs)[b₂]'hb₂)) := by
  intro hsL i₀ θ'
  have hi₀ : i₀ < L.length := CyclicPerm.indexOfMem_lt L hsL
  have hLi₀ : L[i₀]'hi₀ = s := CyclicPerm.getElem_indexOfMem L hsL
  have hsum_le : Ω.hitStep hs ht + Ω.hitStep ht hs ≤ L.length :=
    hitStep_add_hitStep_le_length hL hs ht hst
  have hk₁_ge : 1 ≤ Ω.hitStep hs ht := Ω.hitStep_ge_one hs ht
  have hk₂_ge : 1 ≤ Ω.hitStep ht hs := Ω.hitStep_ge_one ht hs
  have h_mono : ∀ {d₁ d₂ : ℕ}, d₁ < d₂ → d₂ < L.length →
      θ' ((Ω.toFun^[d₁]) s) < θ' ((Ω.toFun^[d₂]) s) := by
    intro d₁ d₂ hd₁₂ hd₂
    rw [← hLi₀]
    exact shiftedAngle_iterate_strictMono hL.1 hL.2.2.2 hθ.1 hθ.2 hi₀ hd₁₂ hd₂
  have h_span : ∀ {d : ℕ}, d < L.length → θ' ((Ω.toFun^[d]) s) < θ' s + 2 * Real.pi := by
    intro d hd
    conv_lhs => rw [← hLi₀]
    conv_rhs => rw [← hLi₀]
    exact shiftedAngle_iterate_lt_span hL.1 hL.2.2.2 hθ.1 hθ.2 hi₀ hd
  have ht_iter : (Ω.toFun^[Ω.hitStep hs ht]) s = t := Ω.iterate_hitStep hs ht
  have hW1_iter : ∀ a (ha : a < (Ω.intervalList hs ht).length),
      (Ω.intervalList hs ht)[a]'ha = (Ω.toFun^[a + 1]) s :=
    fun a ha => Ω.getElem_intervalList hs ht ha
  have hW2_iter : ∀ b (hb : b < (Ω.intervalList ht hs).length),
      (Ω.intervalList ht hs)[b]'hb = (Ω.toFun^[b + 1 + Ω.hitStep hs ht]) s := by
    intro b hb
    rw [Ω.getElem_intervalList ht hs hb,
      Function.iterate_add_apply Ω.toFun (b + 1) (Ω.hitStep hs ht) s, ht_iter]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Function.iterate_zero_apply Ω.toFun s, ← ht_iter]
    exact h_mono (by omega) (by omega)
  · rw [← ht_iter]
    exact h_span (by omega)
  · intro a ha
    have ha_len : a < Ω.hitStep hs ht - 1 := by rwa [Ω.length_intervalList] at ha
    rw [hW1_iter a ha]
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [← Function.iterate_zero_apply Ω.toFun s]
      exact h_mono (by omega) (by omega)
    · rw [← ht_iter]
      exact h_mono (by omega) (by omega)
  · intro a₁ a₂ ha₁ ha₂ ha₁₂
    have ha₂_len : a₂ < Ω.hitStep hs ht - 1 := by rwa [Ω.length_intervalList] at ha₂
    rw [hW1_iter a₁ ha₁, hW1_iter a₂ ha₂]
    exact h_mono (by omega) (by omega)
  · intro b hb
    have hb_len : b < Ω.hitStep ht hs - 1 := by rwa [Ω.length_intervalList] at hb
    rw [hW2_iter b hb]
    refine ⟨?_, h_span (by omega)⟩
    conv_lhs => rw [← ht_iter]
    exact h_mono (by omega) (by omega)
  · intro b₁ b₂ hb₁ hb₂ hb₁₂
    have hb₂_len : b₂ < Ω.hitStep ht hs - 1 := by rwa [Ω.length_intervalList] at hb₂
    rw [hW2_iter b₁ hb₁, hW2_iter b₂ hb₂]
    exact h_mono (by omega) (by omega)

/-- `S₀` is a simple spanning reduction of `S`. -/
def IsSimpleReduction (S₀ S : Society α β) : Prop :=
  S₀.G ≤ S.G ∧
  V(S₀.G) = V(S.G) ∧
  S₀.Ω = S.Ω ∧
  S₀.IsKConnected 3 ∧
  (¬ ∃ Q₁ Q₂ : Graph α β, S₀.IsCross Q₁ Q₂) ∧
  (¬ ∃ T₁ T₂ T₃ : Graph α β, S₀.IsTripod T₁ T₂ T₃) ∧
  (∀ x : α, ¬ S₀.G.Adj x x) ∧
  (∀ e₁ e₂ x y, S₀.G.IsLink e₁ x y → S₀.G.IsLink e₂ x y → e₁ = e₂) ∧
  (∀ e x y, S.G.IsLink e x y → x = y ∨ S₀.G.Adj x y)

theorem exists_isSimpleReduction (S : Society α β)
    (hconn : S.IsKConnected 3)
    (hnocross : ¬ ∃ Q₁ Q₂ : Graph α β, S.IsCross Q₁ Q₂)
    (hnotripod : ¬ ∃ T₁ T₂ T₃ : Graph α β, S.IsTripod T₁ T₂ T₃) :
    ∃ S₀ : Society α β, IsSimpleReduction S₀ S :=
  exists_simple_reduction S hconn hnocross hnotripod

theorem exists_split_simple_reductions {S₀ S : Society α β}
    (hred : IsSimpleReduction S₀ S)
    {s t : α} (hs : s ∈ S₀.Ω.bar) (ht : t ∈ S₀.Ω.bar) (hst : s ≠ t)
    {P : Graph α β} (hP : IsGraphPathWithEnds S₀.G P s t) (hP_ind : P ≤i S₀.G)
    (hP_bar : Disjoint (V(P) \ {s, t}) S₀.Ω.bar)
    (hcatch : Catches (S₀.Ω.bar \ {s, t}) (deleteVertices S₀.G V(P))) :
    let hP_bar₂ : Disjoint (V(P) \ {t, s}) S₀.Ω.bar := by rw [pair_comm]; exact hP_bar
    let S₀₁ := splitSociety S₀ hs ht hst hP hP_bar hred.2.2.2.2.1
    let S₀₂ := splitSociety S₀ ht hs hst.symm hP.symm hP_bar₂ hred.2.2.2.2.1
    ∃ (E_base E_P : Set β) (S₁ S₂ : Society α β),
      IsSimpleReduction S₀₁ S₁ ∧
      IsSimpleReduction S₀₂ S₂ ∧
      S₁.G ≤ S.G.restrict E_base ∧
      S₂.G ≤ S.G.restrict E_base ∧
      V(S₁.G) ∪ V(S₂.G) = V(S.G.restrict E_base) ∧
      V(S₁.G) ∩ V(S₂.G) = V(P) ∧
      E(S₁.G) ∪ E(S₂.G) = E(S.G.restrict E_base) ∧
      Disjoint E(S₁.G) E(S₂.G) ∧
      E_base ∪ E_P = E(S.G) ∧
      Disjoint E_base E_P ∧
      (∀ e ∈ E_P, ∃ u v : α, S.G.IsLink e u v ∧ P.Adj u v) := by
  intro hP_bar₂ S₀₁ S₀₂
  have hcatch₂ : Catches (S₀.Ω.bar \ {t, s}) (deleteVertices S₀.G V(P)) := by
    rw [pair_comm]; exact hcatch
  rcases hred with ⟨hG₀_le, hV₀_eq, hΩ₀_eq, hconn₀, hnc₀, hnt₀, hloop₀, hsimp₀, hadj₀⟩
  let H₁ := splitSide S₀.G P (S₀.Ω.interval s t)
  let H₂ := splitSide S₀.G P (S₀.Ω.interval t s)
  have hV_S₀₁ : V(S₀₁.G) = V(P) ∪ V(H₁) :=
    vertexSet_splitGraph_eq_union S₀ hs ht hst hP hcatch hnc₀
  have hV_S₀₂ : V(S₀₂.G) = V(P) ∪ V(H₂) :=
    vertexSet_splitGraph_eq_union S₀ ht hs hst.symm hP.symm hcatch₂ hnc₀
  have hdisj_H : Disjoint V(H₁) V(H₂) := (lemma_2_4_H1_disjoint_H2 S₀ hs ht hst hP hnc₀).1
  have hdisj_P_H₁ : Disjoint V(P) V(H₁) := (disjoint_vertexSet_splitSide_P S₀.G P _).symm
  have hdisj_P_H₂ : Disjoint V(P) V(H₂) := (disjoint_vertexSet_splitSide_P S₀.G P _).symm
  have hV_union₀ : V(S₀₁.G) ∪ V(S₀₂.G) = V(S.G) := by
    rw [hV_S₀₁, hV_S₀₂, ← hV₀_eq]
    have hunion_H := congrArg Graph.vertexSet (lemma_2_4_H1_union_H2 S₀ hs ht hst hcatch)
    change V(H₁) ∪ V(H₂) = V(S₀.G) \ V(P) at hunion_H
    ext x
    simp only [mem_union]
    constructor
    · rintro ((hxP | hx₁) | (hxP | hx₂))
      · exact hP.1.vertexSet_mono hxP
      · exact (splitSide_le S₀.G P _).vertexSet_mono hx₁
      · exact hP.1.vertexSet_mono hxP
      · exact (splitSide_le S₀.G P _).vertexSet_mono hx₂
    · intro hxG₀
      by_cases hxP : x ∈ V(P)
      · exact Or.inl (Or.inl hxP)
      · have hxH : x ∈ V(H₁) ∪ V(H₂) := by rw [hunion_H]; exact ⟨hxG₀, hxP⟩
        rcases hxH with hx₁ | hx₂
        · exact Or.inl (Or.inr hx₁)
        · exact Or.inr (Or.inr hx₂)
  have hV_inter₀ : V(S₀₁.G) ∩ V(S₀₂.G) = V(P) := by
    rw [hV_S₀₁, hV_S₀₂]
    ext x
    simp only [mem_inter_iff, mem_union]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun hxP => ⟨Or.inl hxP, Or.inl hxP⟩⟩
    rcases h1 with hxP | hx₁
    · exact hxP
    · rcases h2 with hxP | hx₂
      · exact hxP
      · exact (disjoint_left.mp hdisj_H hx₁ hx₂).elim
  let E_P : Set β := {e ∈ E(S.G) | ∃ u ∈ V(P), ∃ v ∈ V(P), u ≠ v ∧ S.G.IsLink e u v}
  let E₁ : Set β := {e ∈ E(S.G) \ E_P | ∃ u ∈ V(S₀₁.G), ∃ v ∈ V(S₀₁.G), S.G.IsLink e u v}
  let E₂ : Set β := {e ∈ E(S.G) \ (E_P ∪ E₁) | ∃ u ∈ V(S₀₂.G), ∃ v ∈ V(S₀₂.G), S.G.IsLink e u v}
  let E_base : Set β := E₁ ∪ E₂
  have hE₁_sub : E₁ ⊆ E(S.G) := fun _ he => he.1.1
  have hE₂_sub : E₂ ⊆ E(S.G) := fun _ he => he.1.1
  have hEP_sub : E_P ⊆ E(S.G) := fun _ he => he.1
  let G₁ := (S.G.induce V(S₀₁.G)).restrict E₁
  let G₂ := (S.G.induce V(S₀₂.G)).restrict E₂
  have hV_G₁ : V(G₁) = V(S₀₁.G) := rfl
  have hV_G₂ : V(G₂) = V(S₀₂.G) := rfl
  have hE_G₁ : E(G₁) = E₁ := by
    change E((S.G.induce V(S₀₁.G)).restrict E₁) = E₁
    rw [edgeSet_restrict, inter_eq_right]
    rintro e ⟨_, u, hu, v, hv, huv⟩
    exact ⟨u, v, huv, hu, hv⟩
  have hE_G₂ : E(G₂) = E₂ := by
    change E((S.G.induce V(S₀₂.G)).restrict E₂) = E₂
    rw [edgeSet_restrict, inter_eq_right]
    rintro e ⟨_, u, hu, v, hv, huv⟩
    exact ⟨u, v, huv, hu, hv⟩
  have hS₀₁_le_G₁ : S₀₁.G ≤ G₁ := by
    refine ⟨le_rfl, fun {e x y} hlink => ?_⟩
    have hlink₀ : S₀.G.IsLink e x y := hlink.mono (splitGraph_le S₀ P s t)
    have hlinkG : S.G.IsLink e x y := hlink₀.mono hG₀_le
    have hx₁ : x ∈ V(S₀₁.G) := hlink.left_mem
    have hy₁ : y ∈ V(S₀₁.G) := hlink.right_mem
    have hnot_EP : e ∉ E_P := by
      rintro ⟨_, u, huP, v, hvP, _, huv⟩
      rcases hlinkG.eq_and_eq_or_eq_and_eq huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact not_isLink_splitGraph_of_mem_P S₀ s t hP_ind hlink huP hvP
      · exact not_isLink_splitGraph_of_mem_P S₀ s t hP_ind hlink hvP huP
    have he₁ : e ∈ E₁ := ⟨⟨hlinkG.edge_mem, hnot_EP⟩, x, hx₁, y, hy₁, hlinkG⟩
    exact ⟨he₁, hlinkG, hx₁, hy₁⟩
  have hS₀₂_le_G₂ : S₀₂.G ≤ G₂ := by
    refine ⟨le_rfl, fun {e x y} hlink => ?_⟩
    have hlink₀ : S₀.G.IsLink e x y := hlink.mono (splitGraph_le S₀ P t s)
    have hlinkG : S.G.IsLink e x y := hlink₀.mono hG₀_le
    have hx₂ : x ∈ V(S₀₂.G) := hlink.left_mem
    have hy₂ : y ∈ V(S₀₂.G) := hlink.right_mem
    have hnot_both_P : ¬ (x ∈ V(P) ∧ y ∈ V(P)) := fun ⟨hxP, hyP⟩ =>
      not_isLink_splitGraph_of_mem_P S₀ t s hP_ind hlink hxP hyP
    have hnot_EP : e ∉ E_P := by
      rintro ⟨_, u, huP, v, hvP, _, huv⟩
      rcases hlinkG.eq_and_eq_or_eq_and_eq huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot_both_P ⟨huP, hvP⟩
      · exact hnot_both_P ⟨hvP, huP⟩
    have hnot_E₁ : e ∉ E₁ := by
      rintro ⟨_, u, hu₁, v, hv₁, huv⟩
      rcases hlinkG.eq_and_eq_or_eq_and_eq huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hxP : x ∈ V(P) := hV_inter₀ ▸ ⟨hu₁, hx₂⟩
        have hyP : y ∈ V(P) := hV_inter₀ ▸ ⟨hv₁, hy₂⟩
        exact hnot_both_P ⟨hxP, hyP⟩
      · have hxP : x ∈ V(P) := hV_inter₀ ▸ ⟨hv₁, hx₂⟩
        have hyP : y ∈ V(P) := hV_inter₀ ▸ ⟨hu₁, hy₂⟩
        exact hnot_both_P ⟨hxP, hyP⟩
    have he₂ : e ∈ E₂ := ⟨⟨hlinkG.edge_mem, fun h => h.elim hnot_EP hnot_E₁⟩, x, hx₂, y, hy₂,
        hlinkG⟩
    exact ⟨he₂, hlinkG, hx₂, hy₂⟩
  have hG₁_le_S : G₁ ≤ S.G :=
    restrict_le.trans (S.G.induce_le (hV₀_eq ▸ (splitGraph_le S₀ P s t).vertexSet_mono))
  have hG₂_le_S : G₂ ≤ S.G :=
    restrict_le.trans (S.G.induce_le (hV₀_eq ▸ (splitGraph_le S₀ P t s).vertexSet_mono))
  let S₁ : Society α β := ⟨G₁, S₀₁.Ω, S.finite_V.subset hG₁_le_S.vertexSet_mono,
    S.finite_E.subset hG₁_le_S.edgeSet_mono, S₀₁.bar_subset⟩
  let S₂ : Society α β := ⟨G₂, S₀₂.Ω, S.finite_V.subset hG₂_le_S.vertexSet_mono,
    S.finite_E.subset hG₂_le_S.edgeSet_mono, S₀₂.bar_subset⟩
  have hred₁ : IsSimpleReduction S₀₁ S₁ := by
    refine ⟨hS₀₁_le_G₁, rfl, rfl,
      lemma_2_4_isKConnected_three S₀ hs ht hst hP hP_bar hcatch hnc₀ hconn₀,
      lemma_2_4_no_cross S₀ hs ht hst hP hP_ind hP_bar hcatch hnc₀ hnt₀,
      lemma_2_4_no_tripod S₀ hs ht hst hP hP_ind hP_bar hcatch hnc₀ hnt₀,
      fun x hx => hloop₀ x (hx.mono (splitGraph_le S₀ P s t)),
      fun e₁ e₂ x y h1 h2 =>
        hsimp₀ e₁ e₂ x y (h1.mono (splitGraph_le S₀ P s t)) (h2.mono (splitGraph_le S₀ P s t)),
      fun e x y hlink => ?_⟩
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right
      have hlinkG : S.G.IsLink e x y := hlink.2.1
      have hx₁ : x ∈ V(S₀₁.G) := hlink.2.2.1
      have hy₁ : y ∈ V(S₀₁.G) := hlink.2.2.2
      have he_not_EP : e ∉ E_P := hlink.1.1.2
      obtain ⟨e₀, he₀⟩ := (hadj₀ e x y hlinkG).resolve_left hxy
      have he₀_not_P : e₀ ∉ E(P) := by
        intro he₀P
        obtain ⟨u, v, huvP⟩ := P.exists_isLink_of_mem_edgeSet he₀P
        rcases he₀.eq_and_eq_or_eq_and_eq (huvP.mono hP.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he_not_EP ⟨hlinkG.edge_mem, x, huvP.left_mem, y, huvP.right_mem, hxy, hlinkG⟩
        · exact he_not_EP ⟨hlinkG.edge_mem, x, huvP.right_mem, y, huvP.left_mem, hxy, hlinkG⟩
      exact ⟨e₀, (splitGraph_isLink_iff S₀ P s t).mpr ⟨he₀, he₀_not_P, hx₁.2, hy₁.2⟩⟩
  have hred₂ : IsSimpleReduction S₀₂ S₂ := by
    refine ⟨hS₀₂_le_G₂, rfl, rfl,
      lemma_2_4_isKConnected_three S₀ ht hs hst.symm hP.symm hP_bar₂ hcatch₂ hnc₀ hconn₀,
      lemma_2_4_no_cross S₀ ht hs hst.symm hP.symm hP_ind hP_bar₂ hcatch₂ hnc₀ hnt₀,
      lemma_2_4_no_tripod S₀ ht hs hst.symm hP.symm hP_ind hP_bar₂ hcatch₂ hnc₀ hnt₀,
      fun x hx => hloop₀ x (hx.mono (splitGraph_le S₀ P t s)),
      fun e₁ e₂ x y h1 h2 =>
        hsimp₀ e₁ e₂ x y (h1.mono (splitGraph_le S₀ P t s)) (h2.mono (splitGraph_le S₀ P t s)),
      fun e x y hlink => ?_⟩
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right
      have hlinkG : S.G.IsLink e x y := hlink.2.1
      have hx₂ : x ∈ V(S₀₂.G) := hlink.2.2.1
      have hy₂ : y ∈ V(S₀₂.G) := hlink.2.2.2
      have he_not_EP : e ∉ E_P := fun h => hlink.1.1.2 (Or.inl h)
      obtain ⟨e₀, he₀⟩ := (hadj₀ e x y hlinkG).resolve_left hxy
      have he₀_not_P : e₀ ∉ E(P) := by
        intro he₀P
        obtain ⟨u, v, huvP⟩ := P.exists_isLink_of_mem_edgeSet he₀P
        rcases he₀.eq_and_eq_or_eq_and_eq (huvP.mono hP.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he_not_EP ⟨hlinkG.edge_mem, x, huvP.left_mem, y, huvP.right_mem, hxy, hlinkG⟩
        · exact he_not_EP ⟨hlinkG.edge_mem, x, huvP.right_mem, y, huvP.left_mem, hxy, hlinkG⟩
      exact ⟨e₀, (splitGraph_isLink_iff S₀ P t s).mpr ⟨he₀, he₀_not_P, hx₂.2, hy₂.2⟩⟩
  have hE_union_all : E_base ∪ E_P = E(S.G) := by
    refine Subset.antisymm (union_subset (union_subset hE₁_sub hE₂_sub) hEP_sub) fun e he => ?_
    by_cases heP : e ∈ E_P
    · exact Or.inr heP
    · left
      by_cases he₁ : e ∈ E₁
      · exact Or.inl he₁
      · right
        obtain ⟨x, y, hxy⟩ := S.G.exists_isLink_of_mem_edgeSet he
        refine ⟨⟨he, fun h => h.elim heP he₁⟩, x, ?_, y, ?_, hxy⟩
        · have hx_in : x ∈ V(S₀₁.G) ∪ V(S₀₂.G) := hV_union₀.symm ▸ hxy.left_mem
          rcases hx_in with hx₁ | hx₂
          · by_cases hy₁ : y ∈ V(S₀₁.G)
            · exact (he₁ ⟨⟨he, heP⟩, x, hx₁, y, hy₁, hxy⟩).elim
            · have hy_in : y ∈ V(S₀₁.G) ∪ V(S₀₂.G) := hV_union₀.symm ▸ hxy.right_mem
              have hy₂ : y ∈ V(S₀₂.G) := hy_in.resolve_left hy₁
              have hyH₂ : y ∈ V(H₂) := (hV_S₀₂ ▸ hy₂).resolve_left fun hyP =>
                  hy₁ (hV_S₀₁ ▸ Or.inl hyP)
              rcases hV_S₀₁ ▸ hx₁ with hxP | hxH₁
              · exact hV_S₀₂ ▸ Or.inl hxP
              · have hne : x ≠ y := fun h => disjoint_left.mp hdisj_H hxH₁ (h ▸ hyH₂)
                obtain ⟨e₀, he₀⟩ := (hadj₀ e x y hxy).resolve_left hne
                exact (no_link_between_splitSides S₀ hs ht hst hP hnc₀ he₀ hxH₁ hyH₂).elim
          · exact hx₂
        · have hy_in : y ∈ V(S₀₁.G) ∪ V(S₀₂.G) := hV_union₀.symm ▸ hxy.right_mem
          rcases hy_in with hy₁ | hy₂
          · by_cases hx₁ : x ∈ V(S₀₁.G)
            · exact (he₁ ⟨⟨he, heP⟩, x, hx₁, y, hy₁, hxy⟩).elim
            · have hx_in : x ∈ V(S₀₁.G) ∪ V(S₀₂.G) := hV_union₀.symm ▸ hxy.left_mem
              have hx₂ : x ∈ V(S₀₂.G) := hx_in.resolve_left hx₁
              have hxH₂ : x ∈ V(H₂) := (hV_S₀₂ ▸ hx₂).resolve_left fun hxP =>
                  hx₁ (hV_S₀₁ ▸ Or.inl hxP)
              rcases hV_S₀₁ ▸ hy₁ with hyP | hyH₁
              · exact hV_S₀₂ ▸ Or.inl hyP
              · have hne : x ≠ y := fun h => disjoint_left.mp hdisj_H (h ▸ hyH₁) hxH₂
                obtain ⟨e₀, he₀⟩ := (hadj₀ e x y hxy).resolve_left hne
                exact (no_link_between_splitSides S₀ hs ht hst hP hnc₀ he₀.symm hyH₁ hxH₂).elim
          · exact hy₂
  refine ⟨E_base, E_P, S₁, S₂, hred₁, hred₂, ?_, ?_, ?_, hV_inter₀, ?_, ?_, hE_union_all, ?_, ?_⟩
  · exact ⟨by rw [vertexSet_restrict]; exact hG₁_le_S.vertexSet_mono,
      fun {_ _ _} hl => ⟨Or.inl hl.1, hl.2.1⟩⟩
  · exact ⟨by rw [vertexSet_restrict]; exact hG₂_le_S.vertexSet_mono,
      fun {_ _ _} hl => ⟨Or.inr hl.1, hl.2.1⟩⟩
  · rw [vertexSet_restrict]
    exact hV_union₀
  · change E(G₁) ∪ E(G₂) = E(S.G.restrict (E₁ ∪ E₂))
    rw [hE_G₁, hE_G₂, edgeSet_restrict, inter_eq_right.mpr (union_subset hE₁_sub hE₂_sub)]
  · change Disjoint E(G₁) E(G₂)
    rw [hE_G₁, hE_G₂, disjoint_left]
    exact fun _ he₁ he₂ => he₂.1.2 (Or.inr he₁)
  · rw [disjoint_left]
    rintro e (he₁ | he₂) heP
    · exact he₁.1.2 heP
    · exact he₂.1.2 (Or.inl heP)
  · rintro e ⟨_, u, huP, v, hvP, huv_ne, huv_link⟩
    obtain ⟨e₀, he₀⟩ := (hadj₀ e u v huv_link).resolve_left huv_ne
    exact ⟨u, v, huv_link, e₀, hP_ind.isLink_of_mem_mem he₀ huP hvP⟩

theorem upperDiscMap_exp_upperSplitAngle_of_mem_P {G P : Graph α β} {s t : α}
    (hst : s ≠ t) (hP : IsGraphPathWithEnds G P s t) (θ' : α → ℝ) {k : ℕ}
    (hk : k < (pathWalkTS hP).support.length) :
    upperDiscMap (pathWalkTS hP).support.length
      (Circle.exp (upperSplitAngle hP θ' ((pathWalkTS hP).support[k]'hk)) : ℂ) =
      (pathX (pathWalkTS hP).support.length k : ℂ) := by
  let m := (pathWalkTS hP).support.length
  have hm : 2 ≤ m := two_le_length_support_pathWalkTS hst hP
  rw [upperSplitAngle_of_mem_P hP θ' hk, circle_exp_two_pi_sub_arccos (pathX_mem_Icc hm hk)]
  exact upperDiscMap_pathX m hk

theorem lowerDiscMap_exp_lowerSplitAngle_of_mem_P {G P : Graph α β} {s t : α}
    (hst : s ≠ t) (hP : IsGraphPathWithEnds G P s t) (θ' : α → ℝ) {k : ℕ}
    (hk : k < (pathWalkTS hP).support.length) :
    lowerDiscMap (pathWalkTS hP).support.length
      (Circle.exp (lowerSplitAngle hP θ' ((pathWalkTS hP).support[k]'hk)) : ℂ) =
      (pathX (pathWalkTS hP).support.length k : ℂ) := by
  let m := (pathWalkTS hP).support.length
  have hm : 2 ≤ m := two_le_length_support_pathWalkTS hst hP
  rw [lowerSplitAngle_of_mem_P hP θ' hk, circle_exp_arccos (pathX_mem_Icc hm hk)]
  exact lowerDiscMap_pathX m hk

theorem upperDiscMap_exp_upperSplitAngle_of_not_mem_P {G P : Graph α β} {s t : α}
    (hP : IsGraphPathWithEnds G P s t) {θ' : α → ℝ} {v : α}
    (hv_not_P : v ∉ V(P)) (h1 : θ' s < θ' v) (h2 : θ' v < θ' t) :
    upperDiscMap (pathWalkTS hP).support.length
      (Circle.exp (upperSplitAngle hP θ' v) : ℂ) =
      (Circle.exp (2 * Real.pi + Real.pi * (θ' v - θ' s) / (θ' t - θ' s)) : ℂ) := by
  rw [upperSplitAngle_of_not_mem_P hP θ' hv_not_P]
  let u := Real.pi * (θ' v - θ' s) / (θ' t - θ' s)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiff : 0 < θ' t - θ' s := by linarith
  have hu0 : 0 < u := div_pos (mul_pos hpi (by linarith)) hdiff
  have hu_pi : u < Real.pi := by
    dsimp [u]
    rw [div_lt_iff₀ hdiff]
    nlinarith
  have hexp_eq : Circle.exp (2 * Real.pi + u) = Circle.exp u := by
    rw [Circle.exp_add, Circle.exp_two_pi, one_mul]
  have him : 0 ≤ ((Circle.exp (2 * Real.pi + u) : ℂ)).im := by
    rw [hexp_eq]
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact (Real.sin_pos_of_pos_of_lt_pi hu0 hu_pi).le
  exact upperDiscMap_eq_self_of_mem_sphere (Circle.exp _).property him

theorem lowerDiscMap_exp_lowerSplitAngle_of_not_mem_P {G P : Graph α β} {s t : α}
    (hP : IsGraphPathWithEnds G P s t) {θ' : α → ℝ} {v : α}
    (hv_not_P : v ∉ V(P)) (h1 : θ' t < θ' v) (h2 : θ' v < θ' s + 2 * Real.pi) :
    lowerDiscMap (pathWalkTS hP).support.length
      (Circle.exp (lowerSplitAngle hP θ' v) : ℂ) =
      (Circle.exp (Real.pi + Real.pi * (θ' v - θ' t) / (θ' s + 2 * Real.pi - θ' t)) : ℂ) := by
  rw [lowerSplitAngle_of_not_mem_P hP θ' hv_not_P]
  let u := Real.pi * (θ' v - θ' t) / (θ' s + 2 * Real.pi - θ' t)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiff : 0 < θ' s + 2 * Real.pi - θ' t := by linarith
  have hu0 : 0 < u := div_pos (mul_pos hpi (by linarith)) hdiff
  have hu_pi : u < Real.pi := by
    dsimp [u]
    rw [div_lt_iff₀ hdiff]
    nlinarith
  have him : ((Circle.exp (Real.pi + u) : ℂ)).im ≤ 0 := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rw [add_comm Real.pi u, Real.sin_add_pi]
    linarith [Real.sin_pos_of_pos_of_lt_pi hu0 hu_pi]
  exact lowerDiscMap_eq_self_of_mem_sphere (Circle.exp _).property him

open Classical in
theorem exists_disc_drawing_of_isSimpleReduction :
    ∀ (n : ℕ) (S₀ S : Society α β),
      IsSimpleReduction S₀ S →
      E(S₀.G).ncard = n →
      ∀ (L : List α), S.Ω.IsOrbitList L →
      ∀ (θ : α → ℝ), IsValidAngle L θ →
      ∃ (ν : α → ℂ) (Γ : GraphDrawing S.G ℂ),
        InjOn ν V(S.G) ∧
        (∀ v ∈ S.Ω.bar, ν v = (Circle.exp (θ v) : ℂ)) ∧
        Γ.drawing.U ⊆ Metric.closedBall (0 : ℂ) 1 ∧
        Γ.drawing.U ∩ Metric.sphere (0 : ℂ) 1 = ν '' S.Ω.bar ∧
        ∀ v : V(S.G), (Γ.iso.vertexEquiv v).val = ν v.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S₀ S hred hn L hL θ hθ
    by_cases hE₀ : E(S₀.G).Nonempty
    · obtain ⟨s, hs₀, t, ht₀, hst, P, hP₀, hP_ind₀, hP_bar₀, hcatch₀⟩ :=
        exists_induced_catches_path_of_three_connected_nonempty S₀
          hred.2.2.2.1 hred.2.2.2.2.2.2.1 hred.2.2.2.2.2.2.2.1 hE₀
      have hP_bar₂₀ : Disjoint (V(P) \ {t, s}) S₀.Ω.bar := by rw [pair_comm]; exact hP_bar₀
      let S₀₁ := splitSociety S₀ hs₀ ht₀ hst hP₀ hP_bar₀ hred.2.2.2.2.1
      let S₀₂ := splitSociety S₀ ht₀ hs₀ hst.symm hP₀.symm hP_bar₂₀ hred.2.2.2.2.1
      obtain ⟨E_base, E_P, S₁, S₂, hred₁, hred₂, hS₁_le_base, hS₂_le_base,
          hV_union_base, hV_inter_P, hE_union_base, hE_disj_base,
          hE_union_all, hE_disj_all, hEP_adj⟩ :=
        exists_split_simple_reductions hred hs₀ ht₀ hst hP₀ hP_ind₀ hP_bar₀ hcatch₀
      have hlt₁ : E(S₀₁.G).ncard < n := by
        rw [← hn]
        exact lemma_2_4_edgeSet_ncard_lt S₀ hst hP₀
      have hlt₂ : E(S₀₂.G).ncard < n := by
        rw [← hn]
        exact lemma_2_4_edgeSet_ncard_lt S₀ hst.symm hP₀.symm
      have hL₀ : S₀.Ω.IsOrbitList L := hred.2.2.1 ▸ hL
      have hsL : s ∈ L := by rwa [← hL₀.2.2.1] at hs₀
      let i₀ := CyclicPerm.indexOfMem L hsL
      let θ' := shiftedAngle L θ i₀
      obtain ⟨h_st, h_span, h_W1_bounds, h_W1_mono, h_W2_bounds, h_W2_mono⟩ :=
        shiftedAngle_intervalList_props hL₀ hθ hs₀ ht₀ hst
      let L₁ := splitList S₀ hs₀ ht₀ hP₀
      let L₂ := splitList S₀ ht₀ hs₀ hP₀.symm
      let θ₁ := upperSplitAngle hP₀ θ'
      let θ₂ := lowerSplitAngle hP₀ θ'
      have hL₁ : S₁.Ω.IsOrbitList L₁ := hred₁.2.2.1 ▸ isOrbitList_splitList S₀ hs₀ ht₀ hst hP₀
          hP_bar₀
      have hL₂ : S₂.Ω.IsOrbitList L₂ :=
        hred₂.2.2.1 ▸ isOrbitList_splitList S₀ ht₀ hs₀ hst.symm hP₀.symm hP_bar₂₀
      have hθ₁ : IsValidAngle L₁ θ₁ :=
        isValidAngle_upperSplitAngle S₀ hs₀ ht₀ hst hP₀ hP_bar₀ h_st h_W1_bounds h_W1_mono
      have hθ₂ : IsValidAngle L₂ θ₂ :=
        isValidAngle_lowerSplitAngle S₀ hs₀ ht₀ hst hP₀ hP_bar₀ h_span h_W2_bounds h_W2_mono
      obtain ⟨ν₁, Γ₁, hν₁_inj, hν₁_bar, hU₁_ball, hU₁_sph, hν₁_eq⟩ :=
        ih _ hlt₁ S₀₁ S₁ hred₁ rfl L₁ hL₁ θ₁ hθ₁
      obtain ⟨ν₂, Γ₂, hν₂_inj, hν₂_bar, hU₂_ball, hU₂_sph, hν₂_eq⟩ :=
        ih _ hlt₂ S₀₂ S₂ hred₂ rfl L₂ hL₂ θ₂ hθ₂
      let L_P := (pathWalkTS hP₀).support
      let m := L_P.length
      have hm : 2 ≤ m := two_le_length_support_pathWalkTS hst hP₀
      have hbar₁_eq : S₁.Ω.bar = S₀.Ω.interval s t ∪ V(P) := by
        rw [← hred₁.2.2.1]; exact splitCyclicPerm_bar S₀ hs₀ ht₀ hst hP₀ hP_bar₀
      have hbar₂_eq : S₂.Ω.bar = S₀.Ω.interval t s ∪ V(P) := by
        rw [← hred₂.2.2.1]; exact splitCyclicPerm_bar S₀ ht₀ hs₀ hst.symm hP₀.symm hP_bar₂₀
      have hP_val₁ : ∀ k (hk : k < m),
          upperDiscMap m (ν₁ (L_P[k]'hk)) = (pathX m k : ℂ) := by
        intro k hk
        have hvP : L_P[k]'hk ∈ V(P) := by
          rw [vertexSet_eq_support_pathWalkTS hP₀]; exact List.getElem_mem hk
        rw [hν₁_bar _ (hbar₁_eq ▸ Or.inr hvP)]
        exact upperDiscMap_exp_upperSplitAngle_of_mem_P hst hP₀ θ' hk
      have hP_val₂ : ∀ k (hk : k < m),
          lowerDiscMap m (ν₂ (L_P[k]'hk)) = (pathX m k : ℂ) := by
        intro k hk
        have hvP : L_P[k]'hk ∈ V(P) := by
          rw [vertexSet_eq_support_pathWalkTS hP₀]; exact List.getElem_mem hk
        rw [hν₂_bar _ (hbar₂_eq ▸ Or.inr hvP)]
        exact lowerDiscMap_exp_lowerSplitAngle_of_mem_P hst hP₀ θ' hk
      have hP_agree : ∀ v ∈ V(P), upperDiscMap m (ν₁ v) = lowerDiscMap m (ν₂ v) := by
        intro v hvP
        have hv_LP : v ∈ L_P := by
          change v ∈ {x | x ∈ (pathWalkTS hP₀).support}
          rwa [← vertexSet_eq_support_pathWalkTS hP₀]
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv_LP
        rw [hP_val₁ k hk, hP_val₂ k hk]
      obtain ⟨Γ₁', hU₁', hV₁', hν₁'_eq⟩ :=
        GraphDrawing.transport Γ₁
          ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset Γ₁.drawing.isClosed_U hU₁_ball)
          hν₁_eq (continuous_upperDiscMap m) (injOn_upperDiscMap hm |>.mono hU₁_ball)
      obtain ⟨Γ₂', hU₂', hV₂', hν₂'_eq⟩ :=
        GraphDrawing.transport Γ₂
          ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset Γ₂.drawing.isClosed_U hU₂_ball)
          hν₂_eq (continuous_lowerDiscMap m) (injOn_lowerDiscMap hm |>.mono hU₂_ball)
      let ν_mid (v : α) : ℂ :=
        if v ∈ V(S₁.G) then upperDiscMap m (ν₁ v) else lowerDiscMap m (ν₂ v)
      have hν_mid_1 : ∀ v ∈ V(S₁.G), ν_mid v = upperDiscMap m (ν₁ v) :=
        fun v hv => by simp [ν_mid, hv]
      have hν_mid_2 : ∀ v ∈ V(S₂.G), ν_mid v = lowerDiscMap m (ν₂ v) := by
        intro v hv₂
        dsimp [ν_mid]
        split_ifs with hv₁
        · exact hP_agree v (hV_inter_P ▸ ⟨hv₁, hv₂⟩)
        · rfl
      have hν₁_in_ball : ∀ v ∈ V(S₁.G), ν₁ v ∈ Metric.closedBall (0 : ℂ) 1 := by
        intro v hv
        have : ν₁ v ∈ Γ₁.drawing.V := by
          rw [← hν₁_eq ⟨v, hv⟩]; exact (Γ₁.iso.vertexEquiv ⟨v, hv⟩).property
        exact hU₁_ball (Γ₁.drawing.V_subset_U this)
      have hν₂_in_ball : ∀ v ∈ V(S₂.G), ν₂ v ∈ Metric.closedBall (0 : ℂ) 1 := by
        intro v hv
        have : ν₂ v ∈ Γ₂.drawing.V := by
          rw [← hν₂_eq ⟨v, hv⟩]; exact (Γ₂.iso.vertexEquiv ⟨v, hv⟩).property
        exact hU₂_ball (Γ₂.drawing.V_subset_U this)
      have hU_inter_P :
          (upperDiscMap m '' Metric.closedBall (0 : ℂ) 1) ∩
            (lowerDiscMap m '' Metric.closedBall (0 : ℂ) 1) ⊆
            ν_mid '' V(P) := by
        intro w hw
        obtain ⟨k, hk, rfl⟩ := upperDiscMap_inter_lowerDiscMap hm hw
        have hkP : L_P[k]'hk ∈ V(P) := by
          rw [vertexSet_eq_support_pathWalkTS hP₀]; exact List.getElem_mem hk
        have hk₁ : L_P[k]'hk ∈ V(S₁.G) := by
          have : V(P) ⊆ V(S₁.G) := hV_inter_P ▸ inter_subset_left
          exact this hkP
        refine ⟨L_P[k]'hk, hkP, ?_⟩
        rw [hν_mid_1 _ hk₁, hP_val₁ k hk]
      have hν_mid_inj : InjOn ν_mid V(S.G) := by
        have hV_S_eq : V(S.G) = V(S₁.G) ∪ V(S₂.G) := by
          have := hV_union_base.symm
          rwa [vertexSet_restrict] at this
        intro u hu v hv heq
        rw [hV_S_eq] at hu hv
        rcases hu with hu₁ | hu₂ <;> rcases hv with hv₁ | hv₂
        · rw [hν_mid_1 u hu₁, hν_mid_1 v hv₁] at heq
          exact hν₁_inj hu₁ hv₁ (injOn_upperDiscMap hm (hν₁_in_ball u hu₁) (hν₁_in_ball v hv₁) heq)
        · have hw_in : ν_mid u ∈
              (upperDiscMap m '' Metric.closedBall (0 : ℂ) 1) ∩
                (lowerDiscMap m '' Metric.closedBall (0 : ℂ) 1) := by
            refine ⟨?_, ?_⟩
            · rw [hν_mid_1 u hu₁]; exact ⟨ν₁ u, hν₁_in_ball u hu₁, rfl⟩
            · rw [heq, hν_mid_2 v hv₂]; exact ⟨ν₂ v, hν₂_in_ball v hv₂, rfl⟩
          obtain ⟨p, hpP, hp_eq⟩ := hU_inter_P hw_in
          have hp₁ : p ∈ V(S₁.G) := (hV_inter_P ▸ inter_subset_left) hpP
          have hp₂ : p ∈ V(S₂.G) := (hV_inter_P ▸ inter_subset_right) hpP
          have hup : u = p := by
            have heq1 : upperDiscMap m (ν₁ p) = upperDiscMap m (ν₁ u) := by
              rw [← hν_mid_1 p hp₁, ← hν_mid_1 u hu₁, hp_eq]
            exact (hν₁_inj hp₁ hu₁
              (injOn_upperDiscMap hm (hν₁_in_ball p hp₁) (hν₁_in_ball u hu₁) heq1)).symm
          have hvp : v = p := by
            have heq2 : lowerDiscMap m (ν₂ p) = lowerDiscMap m (ν₂ v) := by
              rw [← hν_mid_2 p hp₂, ← hν_mid_2 v hv₂, hp_eq, heq]
            exact (hν₂_inj hp₂ hv₂
              (injOn_lowerDiscMap hm (hν₂_in_ball p hp₂) (hν₂_in_ball v hv₂) heq2)).symm
          exact hup.trans hvp.symm
        · have hw_in : ν_mid v ∈
              (upperDiscMap m '' Metric.closedBall (0 : ℂ) 1) ∩
                (lowerDiscMap m '' Metric.closedBall (0 : ℂ) 1) := by
            refine ⟨?_, ?_⟩
            · rw [hν_mid_1 v hv₁]; exact ⟨ν₁ v, hν₁_in_ball v hv₁, rfl⟩
            · rw [← heq, hν_mid_2 u hu₂]; exact ⟨ν₂ u, hν₂_in_ball u hu₂, rfl⟩
          obtain ⟨p, hpP, hp_eq⟩ := hU_inter_P hw_in
          have hp₁ : p ∈ V(S₁.G) := (hV_inter_P ▸ inter_subset_left) hpP
          have hp₂ : p ∈ V(S₂.G) := (hV_inter_P ▸ inter_subset_right) hpP
          have hvp : v = p := by
            have heq1 : upperDiscMap m (ν₁ p) = upperDiscMap m (ν₁ v) := by
              rw [← hν_mid_1 p hp₁, ← hν_mid_1 v hv₁, hp_eq]
            exact (hν₁_inj hp₁ hv₁
              (injOn_upperDiscMap hm (hν₁_in_ball p hp₁) (hν₁_in_ball v hv₁) heq1)).symm
          have hup : u = p := by
            have heq2 : lowerDiscMap m (ν₂ p) = lowerDiscMap m (ν₂ u) := by
              rw [← hν_mid_2 p hp₂, ← hν_mid_2 u hu₂, hp_eq, ← heq]
            exact (hν₂_inj hp₂ hu₂
              (injOn_lowerDiscMap hm (hν₂_in_ball p hp₂) (hν₂_in_ball u hu₂) heq2)).symm
          exact hup.trans hvp.symm
        · rw [hν_mid_2 u hu₂, hν_mid_2 v hv₂] at heq
          exact hν₂_inj hu₂ hv₂ (injOn_lowerDiscMap hm (hν₂_in_ball u hu₂) (hν₂_in_ball v hv₂) heq)
      have hmeet_base : Γ₁'.drawing.U ∩ Γ₂'.drawing.U ⊆ ν_mid '' (V(S₁.G) ∩ V(S₂.G)) := by
        rw [hU₁', hU₂', hV_inter_P]
        exact (inter_subset_inter (image_mono hU₁_ball) (image_mono hU₂_ball)).trans hU_inter_P
      obtain ⟨Γ_base, hU_base, hν_base⟩ :=
        GraphDrawing.glue hS₁_le_base hS₂_le_base hV_union_base hE_union_base hE_disj_base
          (by rw [vertexSet_restrict]; exact hν_mid_inj) Γ₁' Γ₂'
          (fun v => (hν₁'_eq v).trans (hν_mid_1 v.val v.property).symm)
          (fun v => (hν₂'_eq v).trans (hν_mid_2 v.val v.property).symm)
          hmeet_base
      have hU_base_sub : Γ_base.drawing.U ⊆
          (upperDiscMap m '' Metric.closedBall (0 : ℂ) 1) ∪
          (lowerDiscMap m '' Metric.closedBall (0 : ℂ) 1) := by
        rw [hU_base, hU₁', hU₂']
        exact union_subset_union (image_mono hU₁_ball) (image_mono hU₂_ball)
      have hEP_links : ∀ e ∈ E_P, ∃ u v : α, S.G.IsLink e u v ∧
          ∃ k : ℕ, k + 1 < m ∧ ν_mid u = (pathX m k : ℂ) ∧ ν_mid v = (pathX m (k + 1) : ℂ) := by
        intro e heP
        obtain ⟨u, v, huv_link, huv_adj⟩ := hEP_adj e heP
        obtain ⟨k, hk, hpair⟩ := exists_support_index_of_adj_pathWalkTS hP₀ huv_adj
        have hk0 : k < m := Nat.lt_trans (Nat.lt_succ_self k) hk
        have hkP0 : L_P[k]'hk0 ∈ V(P) := by
          rw [vertexSet_eq_support_pathWalkTS hP₀]; exact List.getElem_mem hk0
        have hkP1 : L_P[k + 1]'hk ∈ V(P) := by
          rw [vertexSet_eq_support_pathWalkTS hP₀]; exact List.getElem_mem hk
        have hk1_0 : L_P[k]'hk0 ∈ V(S₁.G) := (hV_inter_P ▸ inter_subset_left) hkP0
        have hk1_1 : L_P[k + 1]'hk ∈ V(S₁.G) := (hV_inter_P ▸ inter_subset_left) hkP1
        have hval0 : ν_mid (L_P[k]'hk0) = (pathX m k : ℂ) := by
          rw [hν_mid_1 _ hk1_0, hP_val₁ k hk0]
        have hval1 : ν_mid (L_P[k + 1]'hk) = (pathX m (k + 1) : ℂ) := by
          rw [hν_mid_1 _ hk1_1, hP_val₁ (k + 1) hk]
        have hu_in : u ∈ ({L_P[k]'hk0, L_P[k + 1]'hk} : Set α) := hpair ▸ by simp
        have hv_in : v ∈ ({L_P[k]'hk0, L_P[k + 1]'hk} : Set α) := hpair ▸ by simp
        have hLP0_in : L_P[k]'hk0 ∈ ({u, v} : Set α) := by
          rw [hpair]; exact Or.inl rfl
        have hLP1_in : L_P[k + 1]'hk ∈ ({u, v} : Set α) := by
          rw [hpair]; exact Or.inr (mem_singleton _)
        have hne_LP : L_P[k]'hk0 ≠ L_P[k + 1]'hk := fun heq => by
          have := (List.Nodup.getElem_inj_iff (isSimple_pathWalkTS hP₀)).mp heq
          omega
        rcases hu_in with rfl | rfl <;> rcases hv_in with rfl | rfl
        · exfalso
          rcases hLP1_in with h1 | h1
          · exact hne_LP h1.symm
          · exact hne_LP (mem_singleton_iff.mp h1).symm
        · exact ⟨_, _, huv_link, k, hk, hval0, hval1⟩
        · exact ⟨_, _, huv_link.symm, k, hk, hval0, hval1⟩
        · exfalso
          rcases hLP0_in with h0 | h0
          · exact hne_LP h0
          · exact hne_LP (mem_singleton_iff.mp h0)
      obtain ⟨Γ_mid, hU_mid_sub₁, hU_mid_sub₂, hν_mid_eq⟩ :=
        exists_drawing_gluing_lensArcs hm S.finite_E hE_union_all hE_disj_all
          hν_mid_inj hEP_links Γ_base hU_base_sub hν_base
      have hU_mid_ball : Γ_mid.drawing.U ⊆ Metric.closedBall (0 : ℂ) 1 := by
        refine hU_mid_sub₂.trans (union_subset ?_ ?_)
        · refine hU_base_sub.trans (union_subset ?_ ?_)
          · rintro w ⟨z, hz, rfl⟩; exact upperDiscMap_mem_closedBall hm hz
          · rintro w ⟨z, hz, rfl⟩; exact lowerDiscMap_mem_closedBall hm hz
        · rintro w ⟨j, k, hk, hw⟩
          have hc0 : (0 : ℝ) < 1 / (4 * ((j : ℝ) + 2)) := by positivity
          have hc1 : 1 / (4 * ((j : ℝ) + 2)) < (1 : ℝ) / 2 := by
            have : (2 : ℝ) < 4 * ((j : ℝ) + 2) := by linarith
            exact one_div_lt_one_div_of_lt (by norm_num) this
          exact lensArc_subset_closedBall hm hk hc0 hc1 hw
      have hν_mid_s : ν_mid s = 1 := by
        have hpos : 0 < m := by omega
        have hs_LP : L_P[m - 1]'(by omega) = s := support_getElem_last (pathWalkTS hP₀)
        have hsP : s ∈ V(P) := hP₀.left_mem
        have hs₁ : s ∈ V(S₁.G) := (hV_inter_P ▸ inter_subset_left) hsP
        rw [hν_mid_1 s hs₁, ← hs_LP, hP_val₁ (m - 1) (by omega), pathX_pred hm]
        simp
      have hν_mid_t : ν_mid t = -1 := by
        have hpos : 0 < m := by omega
        have ht_LP : L_P[0]'hpos = t := support_getElem_zero (pathWalkTS hP₀) hpos
        have htP : t ∈ V(P) := hP₀.right_mem
        have ht₁ : t ∈ V(S₁.G) := (hV_inter_P ▸ inter_subset_left) htP
        rw [hν_mid_1 t ht₁, ← ht_LP, hP_val₁ 0 hpos, pathX_zero]
        simp
      have hν_mid_W1 : ∀ v ∈ S₀.Ω.interval s t,
          ν_mid v = (Circle.exp (2 * Real.pi + Real.pi * (θ' v - θ' s) / (θ' t - θ' s)) : ℂ) := by
        intro v hvW1
        have hv_bar₁ : v ∈ S₁.Ω.bar := hbar₁_eq ▸ Or.inl hvW1
        have hv₁ : v ∈ V(S₁.G) := S₁.bar_subset hv_bar₁
        have hv_not_P : v ∉ V(P) := fun hvP =>
          disjoint_left.mp hP_bar₀ ⟨hvP, hvW1.1.2⟩ hvW1.1.1
        have hv_LW1 : v ∈ S₀.Ω.intervalList hs₀ ht₀ :=
          (S₀.Ω.mem_intervalList_iff hs₀ ht₀ hst v).mpr hvW1
        obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hv_LW1
        obtain ⟨hb1, hb2⟩ := h_W1_bounds a ha
        rw [hν_mid_1 _ hv₁, hν₁_bar _ hv_bar₁]
        exact upperDiscMap_exp_upperSplitAngle_of_not_mem_P hP₀ hv_not_P hb1 hb2
      have hν_mid_W2 : ∀ v ∈ S₀.Ω.interval t s,
          ν_mid v = (Circle.exp (Real.pi + Real.pi * (θ' v - θ' t) / (θ' s + 2 * Real.pi - θ' t)) :
              ℂ) := by
        intro v hvW2
        have hv_bar₂ : v ∈ S₂.Ω.bar := hbar₂_eq ▸ Or.inl hvW2
        have hv₂ : v ∈ V(S₂.G) := S₂.bar_subset hv_bar₂
        have hv_not_P : v ∉ V(P) := fun hvP =>
          disjoint_left.mp hP_bar₂₀ ⟨hvP, hvW2.1.2⟩ hvW2.1.1
        have hv_LW2 : v ∈ S₀.Ω.intervalList ht₀ hs₀ :=
          (S₀.Ω.mem_intervalList_iff ht₀ hs₀ hst.symm v).mpr hvW2
        obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hv_LW2
        obtain ⟨hb1, hb2⟩ := h_W2_bounds b hb
        rw [hν_mid_2 _ hv₂, hν₂_bar _ hv_bar₂]
        exact lowerDiscMap_exp_lowerSplitAngle_of_not_mem_P hP₀ hv_not_P hb1 hb2
      have hU_mid_sph : Γ_mid.drawing.U ∩ Metric.sphere (0 : ℂ) 1 = ν_mid '' S.Ω.bar := by
        refine Subset.antisymm ?_ ?_
        · rintro w ⟨hwU, hwS⟩
          rcases hU_mid_sub₂ hwU with hw_base | ⟨j, k, hk, hw_lens⟩
          · rw [hU_base] at hw_base
            rcases hw_base with hw₁' | hw₂'
            · rw [hU₁'] at hw₁'
              obtain ⟨z, hzU₁, rfl⟩ := hw₁'
              have hz_sph : z ∈ Metric.sphere (0 : ℂ) 1 :=
                ((upperDiscMap_mem_sphere_iff hm (hU₁_ball hzU₁)).mp hwS).1
              have hz_bar₁ : z ∈ ν₁ '' S₁.Ω.bar := hU₁_sph ▸ ⟨hzU₁, hz_sph⟩
              obtain ⟨v, hv_bar₁, rfl⟩ := hz_bar₁
              have hv₁ : v ∈ V(S₁.G) := S₁.bar_subset hv_bar₁
              rw [← hν_mid_1 v hv₁] at hwS ⊢
              rcases hbar₁_eq ▸ hv_bar₁ with hvW1 | hvP
              · exact ⟨v, hred.2.2.1 ▸ hvW1.1.1, rfl⟩
              · have hv_LP : v ∈ L_P := by
                  change v ∈ {x | x ∈ (pathWalkTS hP₀).support}
                  rwa [← vertexSet_eq_support_pathWalkTS hP₀]
                obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv_LP
                rw [hν_mid_1 _ hv₁, hP_val₁ k hk] at hwS
                have hnorm1 : |pathX m k| = 1 := by
                  simpa [Complex.norm_real] using hwS
                have hxk_Icc := pathX_mem_Icc hm hk
                have hk_end : k = 0 ∨ k = m - 1 := by
                  rcases eq_or_eq_neg_of_abs_eq hnorm1 with h1 | h1
                  · right
                    by_contra hne
                    have : pathX m k < pathX m (m - 1) := pathX_strictMono hm (by omega)
                    rw [pathX_pred hm] at this
                    linarith
                  · left
                    by_contra hne
                    have : pathX m 0 < pathX m k := pathX_strictMono hm (by omega)
                    rw [pathX_zero] at this
                    linarith
                rcases hk_end with rfl | rfl
                · have ht_LP : L_P[0]'hk = t := support_getElem_zero (pathWalkTS hP₀) hk
                  rw [ht_LP]
                  exact ⟨t, hred.2.2.1 ▸ ht₀, rfl⟩
                · have hs_LP : L_P[m - 1]'hk = s := support_getElem_last (pathWalkTS hP₀)
                  rw [hs_LP]
                  exact ⟨s, hred.2.2.1 ▸ hs₀, rfl⟩
            · rw [hU₂'] at hw₂'
              obtain ⟨z, hzU₂, rfl⟩ := hw₂'
              have hz_sph : z ∈ Metric.sphere (0 : ℂ) 1 :=
                ((lowerDiscMap_mem_sphere_iff hm (hU₂_ball hzU₂)).mp hwS).1
              have hz_bar₂ : z ∈ ν₂ '' S₂.Ω.bar := hU₂_sph ▸ ⟨hzU₂, hz_sph⟩
              obtain ⟨v, hv_bar₂, rfl⟩ := hz_bar₂
              have hv₂ : v ∈ V(S₂.G) := S₂.bar_subset hv_bar₂
              rw [← hν_mid_2 v hv₂] at hwS ⊢
              rcases hbar₂_eq ▸ hv_bar₂ with hvW2 | hvP
              · exact ⟨v, hred.2.2.1 ▸ hvW2.1.1, rfl⟩
              · have hv_LP : v ∈ L_P := by
                  change v ∈ {x | x ∈ (pathWalkTS hP₀).support}
                  rwa [← vertexSet_eq_support_pathWalkTS hP₀]
                obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv_LP
                rw [hν_mid_2 _ hv₂, hP_val₂ k hk] at hwS
                have hnorm1 : |pathX m k| = 1 := by
                  simpa [Complex.norm_real] using hwS
                have hk_end : k = 0 ∨ k = m - 1 := by
                  rcases eq_or_eq_neg_of_abs_eq hnorm1 with h1 | h1
                  · right
                    by_contra hne
                    have : pathX m k < pathX m (m - 1) := pathX_strictMono hm (by omega)
                    rw [pathX_pred hm] at this
                    linarith
                  · left
                    by_contra hne
                    have : pathX m 0 < pathX m k := pathX_strictMono hm (by omega)
                    rw [pathX_zero] at this
                    linarith
                rcases hk_end with rfl | rfl
                · have ht_LP : L_P[0]'hk = t := support_getElem_zero (pathWalkTS hP₀) hk
                  rw [ht_LP]
                  exact ⟨t, hred.2.2.1 ▸ ht₀, rfl⟩
                · have hs_LP : L_P[m - 1]'hk = s := support_getElem_last (pathWalkTS hP₀)
                  rw [hs_LP]
                  exact ⟨s, hred.2.2.1 ▸ hs₀, rfl⟩
          · have hc0 : (0 : ℝ) < 1 / (4 * ((j : ℝ) + 2)) := by positivity
            have hc1 : 1 / (4 * ((j : ℝ) + 2)) < (1 : ℝ) / 2 := by
              have : (2 : ℝ) < 4 * ((j : ℝ) + 2) := by linarith
              exact one_div_lt_one_div_of_lt (by norm_num) this
            rcases lensArc_inter_sphere hm hk hc0 hc1 ⟨hw_lens, hwS⟩ with rfl | rfl
            · rw [pathX_zero]; exact ⟨t, hred.2.2.1 ▸ ht₀, by simpa using hν_mid_t⟩
            · rw [pathX_pred hm]; exact ⟨s, hred.2.2.1 ▸ hs₀, by simpa using hν_mid_s⟩
        · rintro w ⟨v, hv_bar, rfl⟩
          have hvG : v ∈ V(S.G) := S.bar_subset hv_bar
          have hvU : ν_mid v ∈ Γ_mid.drawing.U := by
            rw [← hν_mid_eq ⟨v, hvG⟩]
            exact Γ_mid.drawing.V_subset_U (Γ_mid.iso.vertexEquiv ⟨v, hvG⟩).property
          refine ⟨hvU, ?_⟩
          have hv_bar₀ : v ∈ S₀.Ω.bar := hred.2.2.1.symm ▸ hv_bar
          by_cases hvs : v = s
          · subst hvs; rw [hν_mid_s]; simp
          · by_cases hvt : v = t
            · subst hvt; rw [hν_mid_t]; simp
            · rcases S₀.Ω.mem_interval_or_interval_swap hs₀ ht₀ hv_bar₀ hst hvs hvt with hv1 | hv2
              · rw [hν_mid_W1 v hv1]; exact (Circle.exp _).property
              · rw [hν_mid_W2 v hv2]; exact (Circle.exp _).property
      let Φ := discAngleMap (θ' s) (θ' t)
      have hΦ_inj : Function.Injective Φ := injective_discAngleMap h_st h_span
      obtain ⟨Γ, hU_Γ, _, hν_Γ⟩ :=
        GraphDrawing.transport Γ_mid
          ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset Γ_mid.drawing.isClosed_U hU_mid_ball)
          hν_mid_eq (continuous_discAngleMap (θ' s) (θ' t)) hΦ_inj.injOn
      let ν (v : α) : ℂ := Φ (ν_mid v)
      refine ⟨ν, Γ, hΦ_inj.injOn.comp hν_mid_inj (mapsTo_univ _ _), ?_, ?_, ?_, hν_Γ⟩
      · intro v hv_bar
        have hvL : v ∈ L := by rwa [← hL.2.2.1] at hv_bar
        have hexp_θ' : (Circle.exp (θ' v) : ℂ) = (Circle.exp (θ v) : ℂ) :=
          congrArg Subtype.val (circle_exp_shiftedAngle L θ i₀ hvL)
        rw [← hexp_θ']
        have hv_bar₀ : v ∈ S₀.Ω.bar := hred.2.2.1.symm ▸ hv_bar
        by_cases hvs : v = s
        · subst hvs
          change discAngleMap (θ' v) (θ' t) (ν_mid v) = (Circle.exp (θ' v) : ℂ)
          rw [hν_mid_s, discAngleMap_one]
        · by_cases hvt : v = t
          · subst hvt
            change discAngleMap (θ' s) (θ' v) (ν_mid v) = (Circle.exp (θ' v) : ℂ)
            rw [hν_mid_t, discAngleMap_neg_one]
          · rcases S₀.Ω.mem_interval_or_interval_swap hs₀ ht₀ hv_bar₀ hst hvs hvt with hv1 | hv2
            · have hv_LW1 : v ∈ S₀.Ω.intervalList hs₀ ht₀ :=
                (S₀.Ω.mem_intervalList_iff hs₀ ht₀ hst v).mpr hv1
              obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hv_LW1
              obtain ⟨hb1, hb2⟩ := h_W1_bounds a ha
              change discAngleMap (θ' s) (θ' t) (ν_mid _) = _
              rw [hν_mid_W1 _ hv1]
              exact discAngleMap_upper_exp hb1 hb2
            · have hv_LW2 : v ∈ S₀.Ω.intervalList ht₀ hs₀ :=
                (S₀.Ω.mem_intervalList_iff ht₀ hs₀ hst.symm v).mpr hv2
              obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hv_LW2
              obtain ⟨hb1, hb2⟩ := h_W2_bounds b hb
              change discAngleMap (θ' s) (θ' t) (ν_mid _) = _
              rw [hν_mid_W2 _ hv2]
              exact discAngleMap_lower_exp hb1 hb2
      · rw [hU_Γ]
        rintro w ⟨z, hz, rfl⟩
        exact (discAngleMap_mem_closedBall_iff (θ' s) (θ' t) z).mpr (hU_mid_ball hz)
      · rw [hU_Γ]
        ext w
        simp only [mem_inter_iff, mem_image]
        constructor
        · rintro ⟨⟨z, hzU, rfl⟩, hwS⟩
          have hzS : z ∈ Metric.sphere (0 : ℂ) 1 :=
            (discAngleMap_mem_sphere_iff (θ' s) (θ' t) z).mp hwS
          have hz_in : z ∈ ν_mid '' S.Ω.bar := hU_mid_sph ▸ ⟨hzU, hzS⟩
          obtain ⟨v, hv_bar, rfl⟩ := hz_in
          exact ⟨v, hv_bar, rfl⟩
        · rintro ⟨v, hv_bar, rfl⟩
          have hz_in : ν_mid v ∈ Γ_mid.drawing.U ∩ Metric.sphere (0 : ℂ) 1 :=
            hU_mid_sph.symm ▸ ⟨v, hv_bar, rfl⟩
          exact ⟨⟨ν_mid v, hz_in.1, rfl⟩,
            (discAngleMap_mem_sphere_iff (θ' s) (θ' t) (ν_mid v)).mpr hz_in.2⟩
    · have hE₀_empty : E(S₀.G) = ∅ := Set.not_nonempty_iff_eq_empty.mp hE₀
      have hV_eq : V(S.G) = S.Ω.bar := by
        rw [← hred.2.1, ← hred.2.2.1]
        exact vertexSet_eq_bar_of_edgeSet_eq_empty S₀ hred.2.2.2.1 hE₀_empty
      have hloops : ∀ e x y, S.G.IsLink e x y → x = y := by
        intro e x y hlink
        rcases hred.2.2.2.2.2.2.2.2 e x y hlink with rfl | ⟨f, hf⟩
        · rfl
        · have hfE : f ∈ E(S₀.G) := hf.edge_mem
          rw [hE₀_empty] at hfE
          exact hfE.elim
      let ν (v : α) : ℂ := (Circle.exp (θ v) : ℂ)
      have hν_inj : InjOn ν V(S.G) := hV_eq ▸ injOn_circle_exp_of_isValidAngle hL hθ
      have hν_sph : ∀ v ∈ V(S.G), ν v ∈ Metric.sphere (0 : ℂ) 1 :=
          fun v _ => (Circle.exp _).property
      obtain ⟨Γ, hU_ball, hU_sph, hν_eq⟩ :=
        exists_drawing_of_loops_only S.finite_V S.finite_E hloops hν_inj hν_sph
      exact ⟨ν, Γ, hν_inj, fun _ _ => rfl, hU_ball, hV_eq ▸ hU_sph, hν_eq⟩

theorem CyclicPerm.isOrbitList_mem_interval_of_lt {Ω : CyclicPerm α} {L : List α}
    (hL : Ω.IsOrbitList L) {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < L.length) :
    (L[j]'(Nat.lt_trans hjk hk)) ∈
      Ω.interval (L[i]'(Nat.lt_trans (Nat.lt_trans hij hjk) hk)) (L[k]'hk) := by
  have hi : i < L.length := Nat.lt_trans (Nat.lt_trans hij hjk) hk
  have hj : j < L.length := Nat.lt_trans hjk hk
  have hi_bar : L[i]'hi ∈ Ω.bar := hL.2.2.1 ▸ List.getElem_mem hi
  have hj_bar : L[j]'hj ∈ Ω.bar := hL.2.2.1 ▸ List.getElem_mem hj
  have hk_bar : L[k]'hk ∈ Ω.bar := hL.2.2.1 ▸ List.getElem_mem hk
  have hne_ik : L[i]'hi ≠ L[k]'hk := fun h => by
    have := (List.Nodup.getElem_inj_iff hL.1).mp h; omega
  have hne_ji : L[j]'hj ≠ L[i]'hi := fun h => by
    have := (List.Nodup.getElem_inj_iff hL.1).mp h; omega
  have hne_jk : L[j]'hj ≠ L[k]'hk := fun h => by
    have := (List.Nodup.getElem_inj_iff hL.1).mp h; omega
  rw [Ω.mem_interval_iff_firstHitIn hi_bar hk_bar hj_bar hne_ik hne_ji hne_jk]
  refine ⟨j - i, by omega, ?_, by simp, ?_⟩
  · rw [iterate_toFun_eq_getElem_of_next hL.2.2.2 hi (j - i)]
    congr 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro m hm1 hmj hmem
    have hm_lt : i + m < L.length := by omega
    have h_eq : (Ω.toFun^[m]) (L[i]'hi) = L[i + m]'hm_lt := by
      rw [iterate_toFun_eq_getElem_of_next hL.2.2.2 hi m]
      congr 1; exact Nat.mod_eq_of_lt hm_lt
    rw [h_eq] at hmem
    rcases hmem with h1 | h2 | h3
    · have := (List.Nodup.getElem_inj_iff hL.1).mp h1; omega
    · have := (List.Nodup.getElem_inj_iff hL.1).mp h2; omega
    · have := (List.Nodup.getElem_inj_iff hL.1).mp (mem_singleton_iff.mp h3); omega

/-- An orbit list has valid angles, spaced evenly around the circle. -/
theorem CyclicPerm.IsOrbitList.exists_isValidAngle {Ω : CyclicPerm α} {L : List α}
    (hL : Ω.IsOrbitList L) : ∃ θ : α → ℝ, IsValidAngle L θ := by
  classical
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hL.2.1
  have hpos_real : (0 : ℝ) < (L.length : ℝ) := Nat.cast_pos.mpr hpos
  let θ (v : α) : ℝ :=
    if hv : v ∈ L then 2 * Real.pi * (CyclicPerm.indexOfMem L hv : ℝ) / (L.length : ℝ) else 0
  have hθ_get : ∀ i (hi : i < L.length),
      θ (L[i]'hi) = 2 * Real.pi * (i : ℝ) / (L.length : ℝ) := by
    intro i hi
    have hmem : L[i]'hi ∈ L := List.getElem_mem hi
    simp only [θ, hmem, ↓reduceDIte]
    rw [CyclicPerm.indexOfMem_getElem hL.1 hi]
  have hθ : IsValidAngle L θ := by
    refine ⟨?_, ?_⟩
    · intro i j hi hj hij
      rw [hθ_get i hi, hθ_get j hj]
      have hij_real : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      gcongr
    · intro i hi
      have h0_eq : θ (L[0]'(Nat.zero_lt_of_lt hi)) = 0 := by
        rw [hθ_get 0 (Nat.zero_lt_of_lt hi)]
        simp
      rw [h0_eq, hθ_get i hi, zero_add]
      have hi_real : (i : ℝ) < (L.length : ℝ) := Nat.cast_lt.mpr hi
      calc
        2 * Real.pi * (i : ℝ) / (L.length : ℝ) < 2 * Real.pi * (L.length : ℝ) / (L.length : ℝ) := by
          gcongr
        _ = 2 * Real.pi := mul_div_cancel_right₀ _ (ne_of_gt hpos_real)
  exact ⟨θ, hθ⟩

end
end PaperLib.GraphMinor.GM09
end
