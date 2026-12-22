module

public import PaperLib.Combinatorics.GraphMinor.PlanarFaceInsert
public import PaperLib.Combinatorics.GraphMinor.VertexSplit
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Preservation

/-!
# Peripheral Facial Link Cycles in Four-Connected Planar Graphs

This module proves that around any deleted vertex `v₀` of a finite 4-vertex-connected planar simple
graph `H`, any simple facial cycle `L` in `H.induce {v₀}ᶜ` is chordless (`link_cycle_chordless`),
every vertex of `L` has an exterior neighbor (`exists_adj_compl_link`), and the exterior complement
`(Set.range cyc)ᶜ` in `H.induce {v₀}ᶜ` is connected (`connected_induce_compl_link`).

## References

* Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia Zhang, *A characterization of 4-connected graphs
  with no $K_{3,3}+v$-minor*, arXiv:2310.12283 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.GraphMinor

open _root_.SimpleGraph

section LinkCyclePeripheral

/-- Forward cyclic distance from `p` to `x` in `Fin m`. -/
@[expose] def cycDist {m : ℕ} (p x : Fin m) : ℕ := (x.val + m - p.val) % m

lemma inCyclicArc_iff_cycDist {m : ℕ} {a b x : Fin m} :
    InCyclicArc m a b x ↔ cycDist a x ≤ cycDist a b := inCyclicArc_iff m a b x

lemma cycDist_lt {m : ℕ} (p x : Fin m) : cycDist p x < m :=
  Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt)

@[simp] lemma cycDist_self {m : ℕ} (p : Fin m) : cycDist p p = 0 := by
  dsimp only [cycDist]
  rw [Nat.add_sub_cancel_left, Nat.mod_self]

@[simp] lemma cycDist_eq_zero_iff {m : ℕ} (p x : Fin m) : cycDist p x = 0 ↔ x = p := by
  unfold cycDist
  constructor
  · intro h
    apply Fin.ext
    by_cases hpx : p.val ≤ x.val
    · rw [show x.val + m - p.val = m + (x.val - p.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
  · rintro rfl; exact cycDist_self x

lemma cycDist_shift {m : ℕ} (p : Fin m) {k : ℕ} (hk : k < m) :
    cycDist p ⟨(p.val + k) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt)⟩ = k := by
  unfold cycDist; dsimp only
  by_cases hlt : p.val + k < m
  · rw [Nat.mod_eq_of_lt hlt, show p.val + k + m - p.val = m + k by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hk]
  · have hmod : (p.val + k) % m = p.val + k - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show p.val + k - m + m - p.val = k by omega, Nat.mod_eq_of_lt hk]

lemma shift_cycDist_val {m : ℕ} (p z : Fin m) :
    (p.val + cycDist p z) % m = z.val := by
  have hp := p.isLt
  have hz := z.isLt
  unfold cycDist
  by_cases h : p.val ≤ z.val
  · have hmod : (z.val + m - p.val) % m = z.val - p.val := by
      rw [show z.val + m - p.val = m + (z.val - p.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show p.val + (z.val - p.val) = z.val by omega, Nat.mod_eq_of_lt hz]
  · have hmod : (z.val + m - p.val) % m = z.val + m - p.val := Nat.mod_eq_of_lt (by omega)
    rw [hmod, show p.val + (z.val + m - p.val) = m + z.val by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt hz]

/-- Half-open cyclic vertex arc `[a, b)` along `c : Fin m → W`. -/
@[expose] def cycleArc {W : Type*} {m : ℕ} (c : Fin m → W) (a b : Fin m) : Set W :=
  {w | ∃ k : Fin m, cycDist a k < cycDist a b ∧ c k = w}

lemma cycDist_rel {m : ℕ} (o u z : Fin m) :
    cycDist u z = (cycDist o z + m - cycDist o u) % m := by
  have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) o.isLt
  have ho := shift_cycDist_val o u
  have hu := shift_cycDist_val u z
  have hsum : (o.val + (cycDist o u + cycDist u z) % m) % m = z.val := by
    rw [Nat.add_mod o.val, Nat.mod_mod, ← Nat.add_mod, ← add_assoc,
      Nat.add_mod (o.val + cycDist o u), ho, Nat.mod_eq_of_lt (cycDist_lt u z), hu]
  have hsh := cycDist_shift o (Nat.mod_lt (cycDist o u + cycDist u z) hm0)
  have hfin : (⟨(o.val + (cycDist o u + cycDist u z) % m) % m,
      Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) o.isLt)⟩ : Fin m) = z := Fin.ext hsum
  have hadd : cycDist o z = (cycDist o u + cycDist u z) % m := by rw [← hsh, hfin]
  have hlu := cycDist_lt o u
  have hlz := cycDist_lt u z
  by_cases hlt : cycDist o u + cycDist u z < m
  · rw [Nat.mod_eq_of_lt hlt] at hadd
    rw [hadd, show cycDist o u + cycDist u z + m - cycDist o u = m + cycDist u z by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hlz]
  · have hm' : (cycDist o u + cycDist u z) % m = cycDist o u + cycDist u z - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm'] at hadd
    rw [hadd, show cycDist o u + cycDist u z - m + m - cycDist o u = cycDist u z by omega,
      Nat.mod_eq_of_lt hlz]

lemma disjoint_symm_of_lt {α V : Type*} [LinearOrder α] {B : α → Set V}
    (hlt : ∀ a b, a < b → Disjoint (B a) (B b)) :
    ∀ a b, a ≠ b → Disjoint (B a) (B b) := fun a b hab ↦
  (lt_or_gt_of_ne hab).elim (hlt a b) fun hba ↦ (hlt b a hba).symm

private lemma disjoint_none_some_image {W : Type*} (S : Set W) :
    Disjoint ({none} : Set (Option W)) (Option.some '' S) := by
  rw [Set.disjoint_left]
  rintro _ rfl ⟨_, _, h⟩
  exact Option.some_ne_none _ h

private lemma disjoint_some_image {W : Type*} {S₁ S₂ : Set W} (h : Disjoint S₁ S₂) :
    Disjoint (Option.some '' S₁) (Option.some '' S₂) :=
  Set.disjoint_image_of_injective (Option.some_injective W) h

private def apexGraph {W : Type*} (H₀ : SimpleGraph W) (T : Set W) : SimpleGraph (Option W) where
  Adj a b :=
    match a, b with
    | some x, some y => H₀.Adj x y
    | none, some x => x ∈ T
    | some x, none => x ∈ T
    | none, none => False
  symm := ⟨fun a b h ↦ by
    rcases a with _ | x <;> rcases b with _ | y
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun a h ↦ by
    rcases a with _ | x
    · exact h
    · exact H₀.loopless.irrefl x h⟩

private lemma isWagnerPlanar_apexGraph {W : Type*} [Finite W] {H₀ : SimpleGraph W}
    (hconn : H₀.Connected) (MH : PlanarMap H₀) (d₀ : H₀.Dart)
    (hnd : (faceWalkList MH d₀).Nodup) (hlen : 3 ≤ (faceWalkList MH d₀).length)
    {T : Set W} (hT2 : 2 ≤ T.ncard) (hT_sub : ∀ w ∈ T, w ∈ faceWalkList MH d₀) :
    (apexGraph H₀ T).IsWagnerPlanar := by
  let G := apexGraph H₀ T
  let eOpt : H₀ ≃g G.induce ({none}ᶜ : Set (Option W)) :=
    { toFun := fun x ↦ ⟨some x, Option.some_ne_none x⟩
      invFun := fun u ↦ match u with
        | ⟨some x, _⟩ => x
        | ⟨none, h⟩ => (h rfl).elim
      left_inv := fun _ ↦ rfl
      right_inv := fun u ↦ by
        rcases u with ⟨_ | x, h⟩
        · exact (h rfl).elim
        · rfl
      map_rel_iff' := Iff.rfl }
  let R' := MH.ofIso eOpt
  let d' := PlanarMap.dartEquivOfIso eOpt d₀
  have hwalk_eq : faceWalkList R' d' = (faceWalkList MH d₀).map eOpt :=
    faceWalkList_ofIso eOpt MH d₀
  have hnd' : (faceWalkList R' d').Nodup := by rw [hwalk_eq]; exact hnd.map eOpt.injective
  have hlen' : 3 ≤ (faceWalkList R' d').length := by rw [hwalk_eq, List.length_map]; exact hlen
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := (Set.one_lt_ncard (Set.toFinite T)).mp (by omega)
  have hdeg : ∃ a₁ a₂ : Option W, a₁ ≠ a₂ ∧ G.Adj none a₁ ∧ G.Adj none a₂ :=
    ⟨some u₁, some u₂, fun h ↦ hne (Option.some.inj h), hu₁, hu₂⟩
  have hcov : ∀ w : ({none}ᶜ : Set (Option W)), G.Adj none w.val → w ∈ faceWalkList R' d' := by
    rintro ⟨_ | x, h⟩ hx
    · exact (h rfl).elim
    · rw [hwalk_eq, List.mem_map]
      exact ⟨x, hT_sub x hx, rfl⟩
  obtain ⟨RG, _, _, _, _, _⟩ :=
    exists_planarMap_insertVertex_in_simpleFace none R' d' hnd' hlen' hdeg hcov
      (faceWalkList R' d').length (fun k _ ↦ k.isLt.le)
  have hG_conn : G.Connected := by
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨none⟩⟩
    have hto : ∀ z : Option W, G.Reachable none z := by
      rintro (_ | x)
      · exact .refl _
      · obtain ⟨p⟩ := hconn.preconnected u₁ x
        have hwalk : ∀ {s t : W}, H₀.Walk s t → G.Reachable (some s) (some t) := by
          intro s t q
          induction q with
          | nil => exact .refl _
          | cons hst _ ih => exact ((show G.Adj (some _) (some _) from hst).reachable).trans ih
        exact ((show G.Adj none (some u₁) from hu₁).reachable).trans (hwalk p)
    exact (hto a).symm.trans (hto b)
  exact planarMap_isWagnerPlanar RG hG_conn ⟨⟨(none, some u₁), hu₁⟩⟩

lemma cycDist_eq_sub_of_le {m : ℕ} {a b : Fin m} (h : a.val ≤ b.val) :
    cycDist a b = b.val - a.val := by
  unfold cycDist
  rw [show b.val + m - a.val = m + (b.val - a.val) by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt (by omega)]

lemma cycDist_eq_add_sub_of_lt {m : ℕ} {a b : Fin m} (h : b.val < a.val) :
    cycDist a b = b.val + m - a.val := by
  unfold cycDist
  exact Nat.mod_eq_of_lt (by omega)

private lemma cycDist_lt_iff_lt {m : ℕ} {a b : Fin m} (hab : a < b) (k : Fin m) :
    cycDist a k < cycDist a b ↔ a.val ≤ k.val ∧ k.val < b.val := by
  rw [cycDist_eq_sub_of_le hab.le]
  by_cases h : a.val ≤ k.val
  · rw [cycDist_eq_sub_of_le h]; omega
  · rw [cycDist_eq_add_sub_of_lt (by omega)]; omega

private lemma cycDist_lt_iff_gt {m : ℕ} {a b : Fin m} (hba : b < a) (k : Fin m) :
    cycDist a k < cycDist a b ↔ a.val ≤ k.val ∨ k.val < b.val := by
  rw [cycDist_eq_add_sub_of_lt hba]
  by_cases h : a.val ≤ k.val
  · rw [cycDist_eq_sub_of_le h]; omega
  · rw [cycDist_eq_add_sub_of_lt (by omega)]; omega

lemma connected_induce_cycleArc' {W : Type*} {G : SimpleGraph W} {m : ℕ} (hm : 0 < m)
    {c : Fin m → W} (hadj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩))
    {a b : Fin m} (hne : a ≠ b) :
    (G.induce (cycleArc c a b)).Connected := by
  have ha_mem : c a ∈ cycleArc c a b := by
    refine ⟨a, ?_, rfl⟩
    rw [cycDist_self]
    by_contra h0
    exact hne ((cycDist_eq_zero_iff a b).mp (by omega)).symm
  have hreach : ∀ k : ℕ, (hk : k < cycDist a b) →
      (G.induce (cycleArc c a b)).Reachable ⟨c a, ha_mem⟩
        ⟨c ⟨(a.val + k) % m, Nat.mod_lt _ hm⟩,
          ⟨⟨(a.val + k) % m, Nat.mod_lt _ hm⟩,
            by rw [cycDist_shift a (lt_trans hk (cycDist_lt a b))]; exact hk, rfl⟩⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (⟨(a.val + 0) % m, Nat.mod_lt _ hm⟩ : Fin m) = a := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt a.isLt]
      convert SimpleGraph.Reachable.refl (G := G.induce (cycleArc c a b)) ⟨c a, ha_mem⟩ using 1
      apply Subtype.ext; exact congrArg c h0
    | succ k ih =>
      intro hlt
      let i_k : Fin m := ⟨(a.val + k) % m, Nat.mod_lt _ hm⟩
      let i_s : Fin m := ⟨(a.val + (k + 1)) % m, Nat.mod_lt _ hm⟩
      have hnext : (⟨(i_k.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = i_s := by
        apply Fin.ext; dsimp only [i_k, i_s]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      have hstep : G.Adj (c i_k) (c i_s) := hnext ▸ hadj i_k
      exact (ih (by omega)).trans (Adj.reachable hstep)
  rw [connected_iff]
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, ⟨⟨c a, ha_mem⟩⟩⟩
  have hto : ∀ w : cycleArc c a b, (G.induce (cycleArc c a b)).Reachable ⟨c a, ha_mem⟩ w := by
    rintro ⟨w, ⟨i, hi, rfl⟩⟩
    have hi_eq : (⟨(a.val + cycDist a i) % m, Nat.mod_lt _ hm⟩ : Fin m) = i :=
      Fin.ext (shift_cycDist_val a i)
    convert hreach (cycDist a i) hi using 1
    apply Subtype.ext; exact congrArg c hi_eq.symm
  exact (hto ⟨u, hu⟩).symm.trans (hto ⟨v, hv⟩)

lemma exists_adj_cycleArc_end' {W : Type*} {G : SimpleGraph W} {m : ℕ} (hm : 0 < m)
    {c : Fin m → W} (hadj : ∀ i : Fin m, G.Adj (c i) (c ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩))
    {a b : Fin m} (hne : a ≠ b) :
    ∃ v ∈ cycleArc c a b, G.Adj v (c b) := by
  have hd_pos : 0 < cycDist a b := by
    by_contra h0; exact hne ((cycDist_eq_zero_iff a b).mp (by omega)).symm
  have hd_lt : cycDist a b < m := cycDist_lt a b
  let k := cycDist a b - 1
  let j : Fin m := ⟨(a.val + k) % m, Nat.mod_lt _ hm⟩
  have hj_mem : c j ∈ cycleArc c a b := ⟨j, by rw [cycDist_shift a (by omega)]; omega, rfl⟩
  have hj_next : (⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = b := by
    apply Fin.ext; dsimp only [j]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show a.val + k + 1 = a.val + cycDist a b by omega, shift_cycDist_val]
  exact ⟨c j, hj_mem, hj_next ▸ hadj j⟩

lemma disjoint_cycleArc_quad {W : Type*} {m : ℕ} {c : Fin m → W}
    (hc_inj : Function.Injective c) {u₀ u₁ u₂ u₃ : Fin m}
    (h01 : 0 < cycDist u₀ u₁) (h12 : cycDist u₀ u₁ < cycDist u₀ u₂)
    (h23 : cycDist u₀ u₂ < cycDist u₀ u₃) :
    let A0 := cycleArc c u₀ u₁
    let A1 := cycleArc c u₁ u₂
    let A2 := cycleArc c u₂ u₃
    let A3 := cycleArc c u₃ u₀
    Disjoint A0 A1 ∧ Disjoint A0 A2 ∧ Disjoint A0 A3 ∧
      Disjoint A1 A2 ∧ Disjoint A1 A3 ∧ Disjoint A2 A3 := by
  have hlt3 : cycDist u₀ u₃ < m := cycDist_lt u₀ u₃
  have hrel : ∀ (x z : Fin m), cycDist x z = (cycDist u₀ z + m - cycDist u₀ x) % m :=
    fun x z ↦ cycDist_rel u₀ x z
  have hmem0 : ∀ k : Fin m, c k ∈ cycleArc c u₀ u₁ ↔ cycDist u₀ k < cycDist u₀ u₁ := by
    intro k; refine ⟨fun ⟨j, hj, hkj⟩ ↦ hc_inj hkj ▸ hj, fun hk ↦ ⟨k, hk, rfl⟩⟩
  have hmem1 : ∀ k : Fin m, c k ∈ cycleArc c u₁ u₂ ↔
      cycDist u₀ u₁ ≤ cycDist u₀ k ∧ cycDist u₀ k < cycDist u₀ u₂ := by
    intro k
    have hc12 : cycDist u₁ u₂ = cycDist u₀ u₂ - cycDist u₀ u₁ := by
      rw [hrel u₁ u₂, show cycDist u₀ u₂ + m - cycDist u₀ u₁ =
        m + (cycDist u₀ u₂ - cycDist u₀ u₁) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    have hk_lt := cycDist_lt u₀ k
    refine ⟨fun ⟨j, hj, hkj⟩ ↦ ?_, fun ⟨_h1, _h2⟩ ↦ ⟨k, ?_, rfl⟩⟩
    · cases hc_inj hkj; rw [hc12, hrel u₁ k] at hj
      by_cases hge : cycDist u₀ u₁ ≤ cycDist u₀ k
      · rw [show cycDist u₀ k + m - cycDist u₀ u₁ = m + (cycDist u₀ k - cycDist u₀ u₁) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hj; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hj; omega
    · rw [hc12, hrel u₁ k, show cycDist u₀ k + m - cycDist u₀ u₁ =
        m + (cycDist u₀ k - cycDist u₀ u₁) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hmem2 : ∀ k : Fin m, c k ∈ cycleArc c u₂ u₃ ↔
      cycDist u₀ u₂ ≤ cycDist u₀ k ∧ cycDist u₀ k < cycDist u₀ u₃ := by
    intro k
    have hc23 : cycDist u₂ u₃ = cycDist u₀ u₃ - cycDist u₀ u₂ := by
      rw [hrel u₂ u₃, show cycDist u₀ u₃ + m - cycDist u₀ u₂ =
        m + (cycDist u₀ u₃ - cycDist u₀ u₂) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    have hk_lt := cycDist_lt u₀ k
    refine ⟨fun ⟨j, hj, hkj⟩ ↦ ?_, fun ⟨_h1, _h2⟩ ↦ ⟨k, ?_, rfl⟩⟩
    · cases hc_inj hkj; rw [hc23, hrel u₂ k] at hj
      by_cases hge : cycDist u₀ u₂ ≤ cycDist u₀ k
      · rw [show cycDist u₀ k + m - cycDist u₀ u₂ = m + (cycDist u₀ k - cycDist u₀ u₂) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hj; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hj; omega
    · rw [hc23, hrel u₂ k, show cycDist u₀ k + m - cycDist u₀ u₂ =
        m + (cycDist u₀ k - cycDist u₀ u₂) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hmem3 : ∀ k : Fin m, c k ∈ cycleArc c u₃ u₀ ↔ cycDist u₀ u₃ ≤ cycDist u₀ k := by
    intro k
    have hc30 : cycDist u₃ u₀ = m - cycDist u₀ u₃ := by
      rw [hrel u₃ u₀, cycDist_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    have hk_lt := cycDist_lt u₀ k
    refine ⟨fun ⟨j, hj, hkj⟩ ↦ ?_, fun h1 ↦ ⟨k, ?_, rfl⟩⟩
    · cases hc_inj hkj; rw [hc30, hrel u₃ k] at hj
      by_cases hge : cycDist u₀ u₃ ≤ cycDist u₀ k
      · exact hge
      · rw [Nat.mod_eq_of_lt (by omega)] at hj; omega
    · rw [hc30, hrel u₃ k, show cycDist u₀ k + m - cycDist u₀ u₃ =
        m + (cycDist u₀ k - cycDist u₀ u₃) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]; omega
  have mk_disj : ∀ {S T : Set W}, (S ⊆ Set.range c) →
      (∀ k : Fin m, c k ∈ S → c k ∈ T → False) → Disjoint S T := by
    intro S T hS hfn
    rw [Set.disjoint_left]
    intro w hwS hwT
    obtain ⟨k, rfl⟩ := hS hwS
    exact hfn k hwS hwT
  have hsub : ∀ a b : Fin m, cycleArc c a b ⊆ Set.range c := fun a b _ ⟨k, _, hkw⟩ ↦ ⟨k, hkw⟩
  refine ⟨mk_disj (hsub _ _) fun k h0 h1 ↦ ?_,
    mk_disj (hsub _ _) fun k h0 h2 ↦ ?_,
    mk_disj (hsub _ _) fun k h0 h3 ↦ ?_,
    mk_disj (hsub _ _) fun k h1 h2 ↦ ?_,
    mk_disj (hsub _ _) fun k h1 h3 ↦ ?_,
    mk_disj (hsub _ _) fun k h2 h3 ↦ ?_⟩
  · have := (hmem0 k).mp h0; have := (hmem1 k).mp h1; omega
  · have := (hmem0 k).mp h0; have := (hmem2 k).mp h2; omega
  · have := (hmem0 k).mp h0; have := (hmem3 k).mp h3; omega
  · have := (hmem1 k).mp h1; have := (hmem2 k).mp h2; omega
  · have := (hmem1 k).mp h1; have := (hmem3 k).mp h3; omega
  · have := (hmem2 k).mp h2; have := (hmem3 k).mp h3; omega

private lemma connected_induce_union_of_adj {W : Type*} {G : SimpleGraph W} {A B : Set W}
    (hA : (G.induce A).Connected) (hB : (G.induce B).Connected)
    {a₀ b₀ : W} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (hab : G.Adj a₀ b₀) :
    (G.induce (A ∪ B)).Connected := by
  have liftA : ∀ x : A, (G.induce
      (A ∪ B)).Reachable ⟨a₀, Or.inl ha₀⟩ ⟨x.val, Or.inl x.property⟩ := by
    intro x
    let f : G.induce A →g G.induce (A ∪ B) :=
      { toFun := fun z ↦ ⟨z.val, Or.inl z.property⟩, map_rel' := id }
    exact Reachable.map f (hA.preconnected ⟨a₀, ha₀⟩ x)
  have liftB : ∀ y : B, (G.induce
      (A ∪ B)).Reachable ⟨b₀, Or.inr hb₀⟩ ⟨y.val, Or.inr y.property⟩ := by
    intro y
    let f : G.induce B →g G.induce (A ∪ B) :=
      { toFun := fun z ↦ ⟨z.val, Or.inr z.property⟩, map_rel' := id }
    exact Reachable.map f (hB.preconnected ⟨b₀, hb₀⟩ y)
  have hstep : (G.induce (A ∪ B)).Reachable ⟨a₀, Or.inl ha₀⟩ ⟨b₀, Or.inr hb₀⟩ :=
    Adj.reachable hab
  have hto_a0 : ∀ z : (A ∪ B : Set W), (G.induce (A ∪ B)).Reachable ⟨a₀, Or.inl ha₀⟩ z := by
    rintro ⟨z, hzA | hzB⟩
    · exact liftA ⟨z, hzA⟩
    · exact hstep.trans (liftB ⟨z, hzB⟩)
  rw [connected_iff]
  exact ⟨fun u v ↦ (hto_a0 u).symm.trans (hto_a0 v), ⟨⟨a₀, Or.inl ha₀⟩⟩⟩

private lemma connected_some_image {W : Type*} {H₀ : SimpleGraph W} {T S : Set W}
    (hS : (H₀.induce S).Connected) :
    ((apexGraph H₀ T).induce (Option.some '' S)).Connected := by
  obtain ⟨⟨s₀, hs₀⟩⟩ := hS.nonempty
  let f : H₀.induce S →g (apexGraph H₀ T).induce (Option.some '' S) :=
    { toFun := fun z ↦ ⟨some z.val, ⟨z.val, z.property, rfl⟩⟩, map_rel' := id }
  rw [connected_iff]
  refine ⟨fun ⟨u, x, hxS, hxu⟩ ⟨v, y, hyS, hyv⟩ ↦ ?_, ⟨⟨some s₀, ⟨s₀, hs₀, rfl⟩⟩⟩⟩
  subst hxu hyv
  exact Reachable.map f (hS.preconnected ⟨x, hxS⟩ ⟨y, hyS⟩)

/-- Chordlessness of the simple facial link cycle `cyc` in a 3-connected planar `H₀`. -/
lemma link_cycle_chordless {W : Type*} [Finite W] {H₀ : SimpleGraph W}
    (hH₀3 : H₀.IsVertexConnected 3) (MH : PlanarMap H₀)
    (d₀ : H₀.Dart) (hnd : (faceWalkList MH d₀).Nodup) (hlen : 3 ≤ (faceWalkList MH d₀).length)
    (i j : Fin (faceWalkList MH d₀).length)
    (hadj : H₀.Adj ((faceWalkList MH d₀)[i.val]'i.isLt) ((faceWalkList MH d₀)[j.val]'j.isLt)) :
    cycDist i j = 1 ∨ cycDist i j = (faceWalkList MH d₀).length - 1 := by
  let L := faceWalkList MH d₀
  let m := L.length
  change cycDist i j = 1 ∨ cycDist i j = m - 1
  have hm3 : 3 ≤ m := hlen
  have hm0 : 0 < m := by omega
  let cyc : Fin m → W := fun k ↦ L[k.val]'k.isLt
  have hcyc_inj : Function.Injective cyc := fun a b h ↦ Fin.ext (hnd.getElem_inj_iff.mp h)
  have hcyc_adj : ∀ k : Fin m, H₀.Adj (cyc k) (cyc ⟨(k.val + 1) % m, Nat.mod_lt _ hm0⟩) :=
    fun k ↦ faceWalk_adj_mod MH d₀ hnd hlen k
  have hij_ne : i ≠ j := fun h ↦ hadj.ne (congrArg cyc h)
  have hd_pos : 0 < cycDist i j := by
    by_contra h0; exact hij_ne ((cycDist_eq_zero_iff i j).mp (by omega)).symm
  have hd_lt : cycDist i j < m := cycDist_lt i j
  by_contra hnot_consec
  push Not at hnot_consec
  have hd_gt1 : 1 < cycDist i j := by omega
  have hd_lt_m1 : cycDist i j < m - 1 := by omega
  let p : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm0⟩
  let q : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ hm0⟩
  have hip_d : cycDist i p = 1 := cycDist_shift i (by omega)
  have hij_q_d : cycDist i q = cycDist i j + 1 := by
    have hj_sh : (i.val + cycDist i j) % m = j.val := shift_cycDist_val i j
    have hq_val : q.val = (i.val + (cycDist i j + 1)) % m := by
      dsimp only [q]
      rw [← hj_sh, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have hq_eq : q = ⟨(i.val + (cycDist i j + 1)) % m, Nat.mod_lt _ hm0⟩ := Fin.ext hq_val
    rw [hq_eq]
    exact cycDist_shift i (show cycDist i j + 1 < m by omega)
  obtain ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ :=
    disjoint_cycleArc_quad hcyc_inj (u₀ := i) (u₁ := p) (u₂ := j) (u₃ := q)
      (by omega) (by omega) (by omega)
  have hcA_i : cycleArc cyc i p = {cyc i} := by
    ext w; refine ⟨fun ⟨k, hk, hkw⟩ ↦ ?_, fun hw ↦ ?_⟩
    · rw [hip_d] at hk
      have hk0 : k = i := (cycDist_eq_zero_iff i k).mp (by omega)
      exact Set.mem_singleton_iff.mpr (hkw.symm.trans (congrArg cyc hk0))
    · rw [Set.mem_singleton_iff.mp hw]
      exact ⟨i, by rw [cycDist_self, hip_d]; omega, rfl⟩
  have hcA_j : cycleArc cyc j q = {cyc j} := by
    ext w; refine ⟨fun ⟨k, hk, hkw⟩ ↦ ?_, fun hw ↦ ?_⟩
    · have hjq_d : cycDist j q = 1 := cycDist_shift j (by omega)
      rw [hjq_d] at hk
      have hk0 : k = j := (cycDist_eq_zero_iff j k).mp (by omega)
      exact Set.mem_singleton_iff.mpr (hkw.symm.trans (congrArg cyc hk0))
    · rw [Set.mem_singleton_iff.mp hw]
      have hjq_d : cycDist j q = 1 := cycDist_shift j (by omega)
      exact ⟨j, by rw [cycDist_self, hjq_d]; omega, rfl⟩
  let A_pj := cycleArc cyc p j
  let A_qi := cycleArc cyc q i
  have hp_ne_j : p ≠ j := fun h ↦ by rw [h] at hip_d; omega
  have hq_ne_i : q ≠ i := fun h ↦ by rw [h, cycDist_self] at hij_q_d; omega
  have hp_mem_pj : cyc p ∈ A_pj := by
    refine ⟨p, ?_, rfl⟩
    rw [cycDist_self]
    by_contra h0; exact hp_ne_j ((cycDist_eq_zero_iff p j).mp (by omega)).symm
  have hq_mem_qi : cyc q ∈ A_qi := by
    refine ⟨q, ?_, rfl⟩
    rw [cycDist_self]
    by_contra h0; exact hq_ne_i ((cycDist_eq_zero_iff q i).mp (by omega)).symm
  -- Cover `Set.range cyc = {cyc i} ∪ A_pj ∪ {cyc j} ∪ A_qi`
  have _hrange_cov : ∀ k : Fin m,
      cyc k = cyc i ∨ cyc k ∈ A_pj ∨ cyc k = cyc j ∨ cyc k ∈ A_qi := by
    intro k
    have hk_lt : cycDist i k < m := cycDist_lt i k
    by_cases hk0 : cycDist i k = 0
    · exact Or.inl (congrArg cyc ((cycDist_eq_zero_iff i k).mp hk0))
    · by_cases hkj : cycDist i k < cycDist i j
      · right; left
        refine ⟨k, ?_, rfl⟩
        -- cycDist p k = cycDist i k - 1 < cycDist i j - 1 = cycDist p j
        have hp_sh : (i.val + 1) % m = p.val := rfl
        have hk_eq : (p.val + (cycDist i k - 1)) % m = k.val := by
          rw [← hp_sh, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i.val + 1 + (cycDist i k - 1) = i.val + cycDist i k by omega, shift_cycDist_val]
        have hj_eq : (p.val + (cycDist i j - 1)) % m = j.val := by
          rw [← hp_sh, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i.val + 1 + (cycDist i j - 1) = i.val + cycDist i j by omega, shift_cycDist_val]
        have hpk : cycDist p k = cycDist i k - 1 := by
          have hs := cycDist_shift p (k := cycDist i k - 1) (by omega)
          convert hs using 2; exact Fin.ext hk_eq.symm
        have hpj : cycDist p j = cycDist i j - 1 := by
          have hs := cycDist_shift p (k := cycDist i j - 1) (by omega)
          convert hs using 2; exact Fin.ext hj_eq.symm
        omega
      · by_cases hkeq : cycDist i k = cycDist i j
        · right; right; left
          have h1 := shift_cycDist_val i k
          have h2 := shift_cycDist_val i j
          rw [hkeq] at h1
          exact congrArg cyc (Fin.ext (h1.symm.trans h2))
        · right; right; right
          refine ⟨k, ?_, rfl⟩
          have hq_sh : (i.val + (cycDist i j + 1)) % m = q.val := by
            rw [← hij_q_d, shift_cycDist_val]
          have hk_eq : (q.val + (cycDist i k - (cycDist i j + 1))) % m = k.val := by
            rw [← hq_sh, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show i.val + (cycDist i j + 1) + (cycDist i k - (cycDist i j + 1)) =
                i.val + cycDist i k by omega, shift_cycDist_val]
          have hi_eq : (q.val + (m - (cycDist i j + 1))) % m = i.val := by
            rw [← hq_sh, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show i.val + (cycDist i j + 1) + (m - (cycDist i j + 1)) = i.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          have hqk : cycDist q k = cycDist i k - (cycDist i j + 1) := by
            have hs := cycDist_shift q (k := cycDist i k - (cycDist i j + 1))
              (show cycDist i k - (cycDist i j + 1) < m by omega)
            convert hs using 2; exact Fin.ext hk_eq.symm
          have hqi : cycDist q i = m - (cycDist i j + 1) := by
            have hs := cycDist_shift q (k := m - (cycDist i j + 1))
              (show m - (cycDist i j + 1) < m by omega)
            convert hs using 2; exact Fin.ext hi_eq.symm
          omega
  -- Define `U₁ := ({cyc i, cyc j} ∪ A_qi)ᶜ` and reachable component `X₁` in `H₀.induce U₁`
  let U₁ : Set W := ({cyc i, cyc j} ∪ A_qi)ᶜ
  have hApj_sub_U₁ : A_pj ⊆ U₁ := by
    intro w hw hbad
    rcases hbad with (rfl | rfl) | hw_qi
    · exact Set.disjoint_left.mp hd01 (hcA_i.symm ▸ Set.mem_singleton _) hw
    · exact Set.disjoint_left.mp hd12 hw (hcA_j.symm ▸ Set.mem_singleton _)
    · exact Set.disjoint_left.mp hd13 hw hw_qi
  have hp_U₁ : cyc p ∈ U₁ := hApj_sub_U₁ hp_mem_pj
  let X₁ : Set W := {x | ∃ hx : x ∈ U₁, (H₀.induce U₁).Reachable ⟨cyc p, hp_U₁⟩ ⟨x, hx⟩}
  have hX₁_sub : X₁ ⊆ U₁ := fun _ ⟨hx, _⟩ ↦ hx
  have hApj_sub_X₁ : A_pj ⊆ X₁ := by
    intro w hw
    have hconn := connected_induce_cycleArc' hm0 hcyc_adj hp_ne_j
    let f : H₀.induce A_pj →g H₀.induce U₁ :=
      { toFun := fun z ↦ ⟨z.val, hApj_sub_U₁ z.property⟩, map_rel' := id }
    exact ⟨hApj_sub_U₁ hw, Reachable.map f (hconn.preconnected ⟨cyc p, hp_mem_pj⟩ ⟨w, hw⟩)⟩
  have hX₁_conn : (H₀.induce X₁).Connected := by
    have hp_X₁ : cyc p ∈ X₁ := hApj_sub_X₁ hp_mem_pj
    have hto : ∀ z : X₁, (H₀.induce X₁).Reachable ⟨cyc p, hp_X₁⟩ z := by
      rintro ⟨z, hzU, ⟨w⟩⟩
      have hwalk : ∀ {a b : U₁} (r : (H₀.induce U₁).Walk a b)
          (ha : (H₀.induce U₁).Reachable ⟨cyc p, hp_U₁⟩ a),
          (H₀.induce X₁).Reachable ⟨a.val, a.property, ha⟩ ⟨b.val, b.property, ha.trans ⟨r⟩⟩ := by
        intro a b r ha
        induction r with
        | nil => exact .refl _
        | @cons s t _ hst r' ih =>
          have ht : (H₀.induce U₁).Reachable ⟨cyc p, hp_U₁⟩ t := ha.trans (Adj.reachable hst)
          exact (Adj.reachable
            (show (H₀.induce X₁).Adj ⟨s.val, s.property, ha⟩ ⟨t.val, t.property, ht⟩ from
                hst)).trans (ih ht)
      exact hwalk w (.refl _)
    rw [connected_iff]
    exact ⟨fun a b ↦ (hto a).symm.trans (hto b), ⟨⟨cyc p, hp_X₁⟩⟩⟩
  -- By 3-connectivity of `H₀`, `H₀ - {cyc i, cyc j}` is connected, yielding an edge `X₁ ~ A_qi`!
  have hcut_lt : ({cyc i, cyc j} : Set W).encard < 3 := by
    exact (Set.encard_insert_le {cyc j} (cyc i)).trans_lt (by rw [Set.encard_singleton]; decide)
  have hpre_cut := (isVertexConnected_iff.mp hH₀3).2 hcut_lt
  have hp_not_ij : cyc p ∈ ({cyc i, cyc j} : Set W)ᶜ := fun h ↦ hp_U₁ (Or.inl h)
  have hq_not_ij : cyc q ∈ ({cyc i, cyc j} : Set W)ᶜ := by
    rintro (hq_i | hq_j)
    · exact Set.disjoint_left.mp hd03 (hcA_i.symm ▸ hq_i ▸ Set.mem_singleton _) hq_mem_qi
    · exact Set.disjoint_left.mp hd23 (hcA_j.symm ▸ hq_j ▸ Set.mem_singleton _) hq_mem_qi
  obtain ⟨w_cut⟩ := hpre_cut ⟨cyc p, hp_not_ij⟩ ⟨cyc q, hq_not_ij⟩
  have hex_cross : ∃ x ∈ X₁, ∃ y ∈ A_qi, H₀.Adj x y := by
    suffices hwalk : ∀ {a b : (({cyc i, cyc j} : Set W)ᶜ : Set W)},
        (H₀.induce ({cyc i, cyc j} : Set W)ᶜ).Walk a b →
        a.val ∈ X₁ → b.val ∉ X₁ → ∃ x ∈ X₁, ∃ y ∈ A_qi, H₀.Adj x y from
      hwalk w_cut (hApj_sub_X₁ hp_mem_pj) (fun hqX ↦ (hX₁_sub hqX) (Or.inr hq_mem_qi))
    intro a b r ha hb
    induction r with
    | nil => exact (hb ha).elim
    | @cons u v _ huv _r' ih =>
      by_cases hvX : v.val ∈ X₁
      · exact ih hvX hb
      · refine ⟨u.val, ha, v.val, ?_, huv⟩
        by_contra hv_not_qi
        have hvU : v.val ∈ U₁ := fun hbad ↦ hbad.elim v.property hv_not_qi
        obtain ⟨huU, hru⟩ := ha
        exact hvX ⟨hvU, hru.trans (Adj.reachable (show (H₀.induce U₁).Adj ⟨u.val, huU⟩ ⟨v.val, hvU⟩
          from huv))⟩
  obtain ⟨x_cr, hx_cr, y_cr, hy_cr, hxy_cr⟩ := hex_cross
  -- Insert apex joined to `T := {cyc i, cyc p, cyc j, cyc q}` and exhibit `K₅` minor!
  let T : Set W := {cyc i, cyc p, cyc j, cyc q}
  have hT2 : 2 ≤ T.ncard := by
    have hsub : ({cyc i, cyc j} : Set W) ⊆ T := fun z hz ↦ by
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    have hc2 : ({cyc i, cyc j} : Set W).ncard = 2 := Set.ncard_pair (hcyc_inj.ne hij_ne)
    exact hc2 ▸ Set.ncard_le_ncard hsub (Set.toFinite T)
  have hT_sub : ∀ w ∈ T, w ∈ L := by
    rintro w (rfl | rfl | rfl | rfl) <;> exact List.getElem_mem _
  have hW_apex := isWagnerPlanar_apexGraph (hH₀3.connected (by decide)) MH d₀ hnd hlen hT2 hT_sub
  apply hW_apex.1
  let B : Fin 5 → Set (Option W) := fun k ↦
    match k.val with
    | 0 => {none}
    | 1 => Option.some '' {cyc i}
    | 2 => Option.some '' {cyc j}
    | 3 => Option.some '' X₁
    | _ => Option.some '' A_qi
  have hsing : ∀ x : W, (H₀.induce ({x} : Set W)).Connected := fun x ↦
    (connected_iff _).mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      rw [Set.mem_singleton_iff] at ha hb; subst ha hb; exact .refl _, ⟨⟨x, rfl⟩⟩⟩
  obtain ⟨v_pj, hv_pj, hadj_pj_j⟩ := exists_adj_cycleArc_end' hm0 hcyc_adj hp_ne_j
  obtain ⟨v_qi, hv_qi, hadj_qi_i⟩ := exists_adj_cycleArc_end' hm0 hcyc_adj hq_ne_i
  refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro k; fin_cases k
    · exact ⟨none, rfl⟩
    · exact ⟨some (cyc i), ⟨cyc i, rfl, rfl⟩⟩
    · exact ⟨some (cyc j), ⟨cyc j, rfl, rfl⟩⟩
    · exact ⟨some (cyc p), ⟨cyc p, hApj_sub_X₁ hp_mem_pj, rfl⟩⟩
    · exact ⟨some (cyc q), ⟨cyc q, hq_mem_qi, rfl⟩⟩
  · intro k; fin_cases k
    · exact (connected_iff _).mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by cases ha; cases hb; exact .refl _,
        ⟨⟨none, rfl⟩⟩⟩
    · exact connected_some_image (hsing (cyc i))
    · exact connected_some_image (hsing (cyc j))
    · exact connected_some_image hX₁_conn
    · exact connected_some_image (connected_induce_cycleArc' hm0 hcyc_adj hq_ne_i)
  · refine disjoint_symm_of_lt fun a b hab ↦ ?_
    fin_cases a <;> fin_cases b
    all_goals try exact (lt_irrefl _ hab).elim
    all_goals try exact (not_lt_of_gt hab (by decide)).elim
    · exact disjoint_none_some_image _
    · exact disjoint_none_some_image _
    · exact disjoint_none_some_image _
    · exact disjoint_none_some_image _
    · exact disjoint_some_image (Set.disjoint_singleton.mpr (hcyc_inj.ne hij_ne))
    · exact disjoint_some_image
        (Set.disjoint_singleton_left.mpr fun hx ↦ (hX₁_sub hx) (Or.inl (Or.inl rfl)))
    · exact disjoint_some_image (Set.disjoint_singleton_left.mpr fun hx ↦
        Set.disjoint_left.mp hd03 (hcA_i.symm ▸ Set.mem_singleton _) hx)
    · exact disjoint_some_image
        (Set.disjoint_singleton_left.mpr fun hx ↦ (hX₁_sub hx) (Or.inl (Or.inr rfl)))
    · exact disjoint_some_image (Set.disjoint_singleton_left.mpr fun hx ↦
        Set.disjoint_left.mp hd23 (hcA_j.symm ▸ Set.mem_singleton _) hx)
    · exact disjoint_some_image (Set.disjoint_left.mpr fun _ hx hy ↦ (hX₁_sub hx) (Or.inr hy))
  · intro a b hab
    have hne : a ≠ b := hab
    have hip_adj : H₀.Adj (cyc i) (cyc p) := hcyc_adj i
    have hjq_adj : H₀.Adj (cyc j) (cyc q) := hcyc_adj j
    have hTi : cyc i ∈ T := Or.inl rfl
    have hTp : cyc p ∈ T := Or.inr (Or.inl rfl)
    have hTj : cyc j ∈ T := Or.inr (Or.inr (Or.inl rfl))
    have hTq : cyc q ∈ T := Or.inr (Or.inr (Or.inr rfl))
    fin_cases a <;> fin_cases b
    all_goals try exact (hne rfl).elim
    · exact ⟨none, rfl, some (cyc i), ⟨cyc i, rfl, rfl⟩, hTi⟩
    · exact ⟨none, rfl, some (cyc j), ⟨cyc j, rfl, rfl⟩, hTj⟩
    · exact ⟨none, rfl, some (cyc p), ⟨cyc p, hApj_sub_X₁ hp_mem_pj, rfl⟩, hTp⟩
    · exact ⟨none, rfl, some (cyc q), ⟨cyc q, hq_mem_qi, rfl⟩, hTq⟩
    · exact ⟨some (cyc i), ⟨cyc i, rfl, rfl⟩, none, rfl, hTi⟩
    · exact ⟨some (cyc i), ⟨cyc i, rfl, rfl⟩, some (cyc j), ⟨cyc j, rfl, rfl⟩, hadj⟩
    · exact ⟨some (cyc i), ⟨cyc i, rfl, rfl⟩,
        some (cyc p), ⟨cyc p, hApj_sub_X₁ hp_mem_pj, rfl⟩, hip_adj⟩
    · exact ⟨some (cyc i), ⟨cyc i, rfl, rfl⟩, some v_qi, ⟨v_qi, hv_qi, rfl⟩, hadj_qi_i.symm⟩
    · exact ⟨some (cyc j), ⟨cyc j, rfl, rfl⟩, none, rfl, hTj⟩
    · exact ⟨some (cyc j), ⟨cyc j, rfl, rfl⟩, some (cyc i), ⟨cyc i, rfl, rfl⟩, hadj.symm⟩
    · exact ⟨some (cyc j), ⟨cyc j, rfl, rfl⟩,
        some v_pj, ⟨v_pj, hApj_sub_X₁ hv_pj, rfl⟩, hadj_pj_j.symm⟩
    · exact ⟨some (cyc j), ⟨cyc j, rfl, rfl⟩, some (cyc q), ⟨cyc q, hq_mem_qi, rfl⟩, hjq_adj⟩
    · exact ⟨some (cyc p), ⟨cyc p, hApj_sub_X₁ hp_mem_pj, rfl⟩, none, rfl, hTp⟩
    · exact ⟨some (cyc p), ⟨cyc p, hApj_sub_X₁ hp_mem_pj, rfl⟩,
        some (cyc i), ⟨cyc i, rfl, rfl⟩, hip_adj.symm⟩
    · exact ⟨some v_pj, ⟨v_pj, hApj_sub_X₁ hv_pj, rfl⟩,
        some (cyc j), ⟨cyc j, rfl, rfl⟩, hadj_pj_j⟩
    · exact ⟨some x_cr, ⟨x_cr, hx_cr, rfl⟩, some y_cr, ⟨y_cr, hy_cr, rfl⟩, hxy_cr⟩
    · exact ⟨some (cyc q), ⟨cyc q, hq_mem_qi, rfl⟩, none, rfl, hTq⟩
    · exact ⟨some v_qi, ⟨v_qi, hv_qi, rfl⟩, some (cyc i), ⟨cyc i, rfl, rfl⟩, hadj_qi_i⟩
    · exact ⟨some (cyc q), ⟨cyc q, hq_mem_qi, rfl⟩,
        some (cyc j), ⟨cyc j, rfl, rfl⟩, hjq_adj.symm⟩
    · exact ⟨some y_cr, ⟨y_cr, hy_cr, rfl⟩, some x_cr, ⟨x_cr, hx_cr, rfl⟩, hxy_cr.symm⟩

/-- Every vertex on the link cycle `L` around `v₀` in 4-connected `H` has a neighbor in `H - v₀`
outside `Set.range cyc`. -/
lemma exists_adj_compl_link {U : Type*} [Finite U] {H : SimpleGraph U}
    (hH4 : H.IsVertexConnected 4) {v₀ : U}
    (MH : PlanarMap (H.induce ({v₀}ᶜ : Set U)))
    (d₀ : (H.induce ({v₀}ᶜ : Set U)).Dart)
    (hnd : (faceWalkList MH d₀).Nodup) (hlen : 3 ≤ (faceWalkList MH d₀).length)
    (i : Fin (faceWalkList MH d₀).length) :
    let H₀ := H.induce ({v₀}ᶜ : Set U)
    let cyc : Fin (faceWalkList MH d₀).length → ({v₀}ᶜ : Set U) :=
      fun k ↦ (faceWalkList MH d₀)[k.val]'k.isLt
    ∃ k ∈ (Set.range cyc)ᶜ, H₀.Adj (cyc i) k := by
  intro H₀ cyc
  have hH₀3 : H₀.IsVertexConnected 3 :=
    (by rw [Set.encard_singleton]; norm_num; exact hH4 :
      H.IsVertexConnected (({v₀} : Set U).encard + 3)).induce_compl (Set.finite_singleton v₀)
  let m := (faceWalkList MH d₀).length
  have hm0 : 0 < m := by omega
  by_contra hno
  push Not at hno
  let p_next : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm0⟩
  let p_prev : Fin m := ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ hm0⟩
  have hd_next : cycDist i p_next = 1 := cycDist_shift i (by omega)
  have hd_prev : cycDist i p_prev = m - 1 := cycDist_shift i (by omega)
  have hsub : H.neighborSet (cyc i).val ⊆ {v₀, (cyc p_next).val, (cyc p_prev).val} := by
    intro w hw
    by_cases hwv : w = v₀
    · exact Or.inl hwv
    · have hadj₀ : H₀.Adj (cyc i) ⟨w, hwv⟩ := hw
      have hmem_rng : (⟨w, hwv⟩ : ({v₀}ᶜ : Set U)) ∈ Set.range cyc := by
        by_contra hnot; exact hno ⟨w, hwv⟩ hnot hadj₀
      obtain ⟨j, hj⟩ := hmem_rng
      have hadj_ij : H₀.Adj (cyc i) (cyc j) := hj ▸ hadj₀
      rcases link_cycle_chordless hH₀3 MH d₀ hnd hlen i j hadj_ij with hd1 | hdm
      · have hj_eq : j = p_next := by
          have h1 := shift_cycDist_val i j
          have h2 := shift_cycDist_val i p_next
          rw [hd1] at h1; rw [hd_next] at h2
          exact Fin.ext (h1.symm.trans h2)
        exact Or.inr (Or.inl (congrArg Subtype.val (hj.symm.trans (congrArg cyc hj_eq))))
      · have hj_eq : j = p_prev := by
          have h1 := shift_cycDist_val i j
          have h2 := shift_cycDist_val i p_prev
          rw [hdm] at h1; rw [hd_prev] at h2
          exact Fin.ext (h1.symm.trans h2)
        exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr
          (congrArg Subtype.val (hj.symm.trans (congrArg cyc hj_eq)))))
  have hle3 : (H.neighborSet (cyc i).val).ncard ≤ 3 :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
        ((Set.ncard_insert_le _ _).trans (by simp)) 1))
  have hge4 : 4 ≤ (H.neighborSet (cyc i).val).ncard := hH4.le_ncard_neighborSet (cyc i).val
  omega

/-- The exterior `(Set.range cyc)ᶜ` of the link cycle around `v₀` in `H - v₀` is connected. -/
lemma connected_induce_compl_link {U : Type*} [Finite U] {H : SimpleGraph U}
    (hH4 : H.IsVertexConnected 4) {v₀ : U}
    (MH : PlanarMap (H.induce ({v₀}ᶜ : Set U)))
    (d₀ : (H.induce ({v₀}ᶜ : Set U)).Dart)
    (hnd : (faceWalkList MH d₀).Nodup) (hlen : 3 ≤ (faceWalkList MH d₀).length) :
    let H₀ := H.induce ({v₀}ᶜ : Set U)
    let cyc : Fin (faceWalkList MH d₀).length → ({v₀}ᶜ : Set U) :=
      fun k ↦ (faceWalkList MH d₀)[k.val]'k.isLt
    ((H₀.induce (Set.range cyc)ᶜ)).Connected := by
  classical
  intro H₀ cyc
  let L := faceWalkList MH d₀
  let m := L.length
  have hm3 : 3 ≤ m := hlen
  have hm0 : 0 < m := by omega
  have hH₀3 : H₀.IsVertexConnected 3 :=
    (by rw [Set.encard_singleton]; norm_num; exact hH4 :
      H.IsVertexConnected (({v₀} : Set U).encard + 3)).induce_compl (Set.finite_singleton v₀)
  have hcyc_inj : Function.Injective cyc := fun a b h ↦ Fin.ext (hnd.getElem_inj_iff.mp h)
  have hcyc_adj : ∀ k : Fin m, H₀.Adj (cyc k) (cyc ⟨(k.val + 1) % m, Nat.mod_lt _ hm0⟩) :=
    fun k ↦ faceWalk_adj_mod MH d₀ hnd hlen k
  let K_ext : Set ({v₀}ᶜ : Set U) := (Set.range cyc)ᶜ
  obtain ⟨k₀_val, hk₀_mem, _⟩ := exists_adj_compl_link hH4 MH d₀ hnd hlen ⟨0, hm0⟩
  rw [connected_iff]
  refine ⟨?_, ⟨⟨k₀_val, hk₀_mem⟩⟩⟩
  by_contra hnot_pre
  unfold Preconnected at hnot_pre
  push Not at hnot_pre
  obtain ⟨k_start, k_end, hnreach_se⟩ := hnot_pre
  -- Component of any `k : K_ext` inside `H₀.induce K_ext` and its attachment finset on `Fin m`
  let compOf : K_ext → Set ({v₀}ᶜ : Set U) := fun k ↦
    {x | ∃ hx : x ∈ K_ext, (H₀.induce K_ext).Reachable k ⟨x, hx⟩}
  let SOf : K_ext → Finset (Fin m) := fun k ↦
    Finset.univ.filter fun i : Fin m ↦ ∃ x ∈ compOf k, H₀.Adj (cyc i) x
  have hcomp_conn : ∀ k : K_ext, (H₀.induce (compOf k)).Connected := fun k ↦ by
    have hk_mem : k.val ∈ compOf k := ⟨k.property, .refl _⟩
    have hto : ∀ z : compOf k, (H₀.induce (compOf k)).Reachable ⟨k.val, hk_mem⟩ z := by
      rintro ⟨z, hzK, ⟨w⟩⟩
      have hwalk : ∀ {a b : K_ext} (r : (H₀.induce K_ext).Walk a b)
          (ha : (H₀.induce K_ext).Reachable k a),
          (H₀.induce (compOf k)).Reachable ⟨a.val, a.property, ha⟩ ⟨b.val, b.property, ha.trans
              ⟨r⟩⟩ := by
        intro a b r ha
        induction r with
        | nil => exact .refl _
        | @cons s t _ hst r' ih =>
          have ht := ha.trans (Adj.reachable hst)
          exact (Adj.reachable (show (H₀.induce
              (compOf k)).Adj ⟨s.val, s.property, ha⟩ ⟨t.val, t.property, ht⟩
            from hst)).trans (ih ht)
      exact hwalk w (.refl _)
    exact (connected_iff _).mpr ⟨fun a b ↦ (hto a).symm.trans (hto b), ⟨⟨k.val, hk_mem⟩⟩⟩
  have hcomp_closed : ∀ (k : K_ext) {x y : ({v₀}ᶜ : Set U)},
      x ∈ compOf k → H₀.Adj x y → y ∈ compOf k ∨ ∃ i ∈ SOf k, cyc i = y := by
    intro k x y ⟨hxK, hrx⟩ hxy
    by_cases hyK : y ∈ K_ext
    · exact Or.inl ⟨hyK, hrx.trans (Adj.reachable (show (H₀.induce K_ext).Adj ⟨x, hxK⟩ ⟨y, hyK⟩
        from hxy))⟩
    · simp only [K_ext, Set.mem_compl_iff, not_not] at hyK
      obtain ⟨i, rfl⟩ := hyK
      exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, ⟨hxK, hrx⟩, hxy.symm⟩⟩, rfl⟩
  have hSOf_card_ge3 : ∀ (k₁ k₂ : K_ext), ¬ (H₀.induce K_ext).Reachable k₁ k₂ →
      3 ≤ (SOf k₁).card := by
    intro k₁ k₂ hnr
    by_contra! hlt3
    let Scut : Set ({v₀}ᶜ : Set U) := cyc '' (SOf k₁ : Set (Fin m))
    have hScut_lt : Scut.encard < 3 := by
      rw [hcyc_inj.encard_image, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hlt3
    have hpre := (isVertexConnected_iff.mp hH₀3).2 hScut_lt
    have hk₁_not : k₁.val ∈ Scutᶜ := fun ⟨i, _, hi⟩ ↦ k₁.property ⟨i, hi⟩
    have hk₂_not : k₂.val ∈ Scutᶜ := fun ⟨i, _, hi⟩ ↦ k₂.property ⟨i, hi⟩
    obtain ⟨w⟩ := hpre ⟨k₁.val, hk₁_not⟩ ⟨k₂.val, hk₂_not⟩
    have hwalk : ∀ {a b : (Scutᶜ : Set ({v₀}ᶜ : Set U))},
        (H₀.induce Scutᶜ).Walk a b → a.val ∈ compOf k₁ → b.val ∈ compOf k₁ := by
      intro a b r ha
      induction r with
      | nil => exact ha
      | @cons u v _ huv _r' ih =>
        rcases hcomp_closed k₁ ha huv with hv | ⟨i, hi, hiv⟩
        · exact ih hv
        · exact (v.property ⟨i, hi, hiv⟩).elim
    obtain ⟨_, hr⟩ := hwalk w ⟨k₁.property, .refl _⟩
    exact hnr hr
  -- Refute 3 common neighbors of `(SOf k_start, SOf k)` for any `k` not reachable from `k_start`
  have hno_common3 : ∀ (k : K_ext), ¬ (H₀.induce K_ext).Reachable k_start k →
      ¬ 3 ≤ (SOf k_start ∩ SOf k).card := by
    intro k hnr h3
    obtain ⟨c₀, hc₀, c₁, hc₁, c₂, hc₂, h01, h02, h12⟩ :=
      Finset.two_lt_card.mp (show 2 < (SOf k_start ∩ SOf k).card by omega)
    let T : Set ({v₀}ᶜ : Set U) := {cyc c₀, cyc c₁, cyc c₂}
    have hT2 : 2 ≤ T.ncard := by
      have hsub : ({cyc c₀, cyc c₁} : Set ({v₀}ᶜ : Set U)) ⊆ T :=
        fun z hz ↦ hz.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
      have hc2 : ({cyc c₀, cyc c₁} : Set ({v₀}ᶜ : Set U)).ncard = 2 :=
        Set.ncard_pair (hcyc_inj.ne h01)
      exact hc2 ▸ Set.ncard_le_ncard hsub (Set.toFinite T)
    have hT_sub : ∀ w ∈ T, w ∈ L := by
      rintro w (rfl | rfl | rfl) <;> exact List.getElem_mem _
    have hW := isWagnerPlanar_apexGraph (hH₀3.connected (by decide)) MH d₀ hnd hlen hT2 hT_sub
    apply hW.2
    let B : Fin 3 ⊕ Fin 3 → Set (Option ({v₀}ᶜ : Set U)) := fun s ↦
      match s with
      | .inl 0 => {none}
      | .inl 1 => Option.some '' compOf k_start
      | .inl _ => Option.some '' compOf k
      | .inr 0 => Option.some '' {cyc c₀}
      | .inr 1 => Option.some '' {cyc c₁}
      | .inr _ => Option.some '' {cyc c₂}
    have hsing_opt : ∀ z : Option ({v₀}ᶜ : Set U),
        ((apexGraph H₀ T).induce ({z} : Set _)).Connected := fun z ↦
      (connected_iff _).mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by cases ha; cases hb; exact .refl _,
        ⟨⟨z, rfl⟩⟩⟩
    have hsing_h0 : ∀ z : ({v₀}ᶜ : Set U), (H₀.induce ({z} : Set _)).Connected := fun z ↦
      (connected_iff _).mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by cases ha; cases hb; exact .refl _,
        ⟨⟨z, rfl⟩⟩⟩
    have hdisj_comp : Disjoint (compOf k_start) (compOf k) :=
      Set.disjoint_left.mpr fun x ⟨_, hr1⟩ ⟨_, hr2⟩ ↦ hnr (hr1.trans hr2.symm)
    refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro (a | b) <;> [fin_cases a; fin_cases b]
      · exact ⟨none, rfl⟩
      · exact ⟨some k_start.val, ⟨k_start.val, ⟨k_start.property, .refl _⟩, rfl⟩⟩
      · exact ⟨some k.val, ⟨k.val, ⟨k.property, .refl _⟩, rfl⟩⟩
      · exact ⟨some (cyc c₀), ⟨cyc c₀, rfl, rfl⟩⟩
      · exact ⟨some (cyc c₁), ⟨cyc c₁, rfl, rfl⟩⟩
      · exact ⟨some (cyc c₂), ⟨cyc c₂, rfl, rfl⟩⟩
    · rintro (a | b) <;> [fin_cases a; fin_cases b]
      · exact hsing_opt none
      · exact connected_some_image (hcomp_conn k_start)
      · exact connected_some_image (hcomp_conn k)
      · exact connected_some_image (hsing_h0 _)
      · exact connected_some_image (hsing_h0 _)
      · exact connected_some_image (hsing_h0 _)
    · have hinl_inr : ∀ (a b : Fin 3), Disjoint (B (.inl a)) (B (.inr b)) := by
        intro a b
        fin_cases a <;> fin_cases b
        · exact disjoint_none_some_image _
        · exact disjoint_none_some_image _
        · exact disjoint_none_some_image _
        · exact disjoint_some_image (Set.disjoint_singleton_right.mpr fun hx ↦ hx.1 ⟨c₀, rfl⟩)
        · exact disjoint_some_image (Set.disjoint_singleton_right.mpr fun hx ↦ hx.1 ⟨c₁, rfl⟩)
        · exact disjoint_some_image (Set.disjoint_singleton_right.mpr fun hx ↦ hx.1 ⟨c₂, rfl⟩)
        · exact disjoint_some_image (Set.disjoint_singleton_right.mpr fun hx ↦ hx.1 ⟨c₀, rfl⟩)
        · exact disjoint_some_image (Set.disjoint_singleton_right.mpr fun hx ↦ hx.1 ⟨c₁, rfl⟩)
        · exact disjoint_some_image (Set.disjoint_singleton_right.mpr fun hx ↦ hx.1 ⟨c₂, rfl⟩)
      have hinl : ∀ a b : Fin 3, a ≠ b → Disjoint (B (.inl a)) (B (.inl b)) :=
        disjoint_symm_of_lt fun a b hab ↦ by
          fin_cases a <;> fin_cases b
          all_goals try exact (lt_irrefl _ hab).elim
          all_goals try exact (not_lt_of_gt hab (by decide)).elim
          · exact disjoint_none_some_image _
          · exact disjoint_none_some_image _
          · exact disjoint_some_image hdisj_comp
      have hinr : ∀ a b : Fin 3, a ≠ b → Disjoint (B (.inr a)) (B (.inr b)) :=
        disjoint_symm_of_lt fun a b hab ↦ by
          fin_cases a <;> fin_cases b
          all_goals try exact (lt_irrefl _ hab).elim
          all_goals try exact (not_lt_of_gt hab (by decide)).elim
          · exact disjoint_some_image (Set.disjoint_singleton.mpr (hcyc_inj.ne h01))
          · exact disjoint_some_image (Set.disjoint_singleton.mpr (hcyc_inj.ne h02))
          · exact disjoint_some_image (Set.disjoint_singleton.mpr (hcyc_inj.ne h12))
      rintro (a | a) (b | b) huv
      · exact hinl a b (fun h ↦ huv (congrArg Sum.inl h))
      · exact hinl_inr a b
      · exact (hinl_inr b a).symm
      · exact hinr a b (fun h ↦ huv (congrArg Sum.inr h))
    · intro u v huv
      have h0_1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hc₀).1).2
      have h0_2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hc₀).2).2
      have h1_1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hc₁).1).2
      have h1_2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hc₁).2).2
      have h2_1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hc₂).1).2
      have h2_2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hc₂).2).2
      have hT0 : cyc c₀ ∈ T := Or.inl rfl
      have hT1 : cyc c₁ ∈ T := Or.inr (Or.inl rfl)
      have hT2' : cyc c₂ ∈ T := Or.inr (Or.inr rfl)
      have hleft_right : ∀ (i j : Fin 3),
          ∃ x ∈ B (.inl i), ∃ y ∈ B (.inr j), (apexGraph H₀ T).Adj x y := by
        intro i j
        fin_cases i <;> fin_cases j
        · exact ⟨none, rfl, some (cyc c₀), ⟨cyc c₀, rfl, rfl⟩, hT0⟩
        · exact ⟨none, rfl, some (cyc c₁), ⟨cyc c₁, rfl, rfl⟩, hT1⟩
        · exact ⟨none, rfl, some (cyc c₂), ⟨cyc c₂, rfl, rfl⟩, hT2'⟩
        · obtain ⟨x, hx, hadj⟩ := h0_1
          exact ⟨some x, ⟨x, hx, rfl⟩, some (cyc c₀), ⟨cyc c₀, rfl, rfl⟩, hadj.symm⟩
        · obtain ⟨x, hx, hadj⟩ := h1_1
          exact ⟨some x, ⟨x, hx, rfl⟩, some (cyc c₁), ⟨cyc c₁, rfl, rfl⟩, hadj.symm⟩
        · obtain ⟨x, hx, hadj⟩ := h2_1
          exact ⟨some x, ⟨x, hx, rfl⟩, some (cyc c₂), ⟨cyc c₂, rfl, rfl⟩, hadj.symm⟩
        · obtain ⟨x, hx, hadj⟩ := h0_2
          exact ⟨some x, ⟨x, hx, rfl⟩, some (cyc c₀), ⟨cyc c₀, rfl, rfl⟩, hadj.symm⟩
        · obtain ⟨x, hx, hadj⟩ := h1_2
          exact ⟨some x, ⟨x, hx, rfl⟩, some (cyc c₁), ⟨cyc c₁, rfl, rfl⟩, hadj.symm⟩
        · obtain ⟨x, hx, hadj⟩ := h2_2
          exact ⟨some x, ⟨x, hx, rfl⟩, some (cyc c₂), ⟨cyc c₂, rfl, rfl⟩, hadj.symm⟩
      rcases u with i | j <;> rcases v with i' | j'
      · simp [completeBipartiteGraph] at huv
      · exact hleft_right i j'
      · obtain ⟨x, hx, y, hy, hxy⟩ := hleft_right i' j
        exact ⟨y, hy, x, hx, hxy.symm⟩
      · simp [completeBipartiteGraph] at huv
  -- Refute alternating quadruple of `(SOf k_start, SOf k)` via `K₅` minor in `apexGraph`!
  have hno_alt : ∀ (k : K_ext), ¬ (H₀.induce K_ext).Reachable k_start k →
      ∀ (u₀ u₁ u₂ u₃ : Fin m),
        ¬ (u₀ ∈ SOf k_start ∧ u₁ ∈ SOf k ∧ u₂ ∈ SOf k_start ∧ u₃ ∈ SOf k ∧
          0 < cycDist u₀ u₁ ∧ cycDist u₀ u₁ < cycDist u₀ u₂ ∧ cycDist u₀ u₂ < cycDist u₀ u₃) := by
    intro k hnr u₀ u₁ u₂ u₃ ⟨hu₀, hu₁, hu₂, hu₃, hd01, hd12, hd23⟩
    have hlt3 := cycDist_lt u₀ u₃
    let T : Set ({v₀}ᶜ : Set U) := {cyc u₀, cyc u₁, cyc u₂, cyc u₃}
    have hu01_ne : u₀ ≠ u₁ := fun h ↦ by rw [← h, cycDist_self] at hd01; omega
    have hu12_ne : u₁ ≠ u₂ := fun h ↦ by rw [h] at hd12; omega
    have hu23_ne : u₂ ≠ u₃ := fun h ↦ by rw [h] at hd23; omega
    have hu30_ne : u₃ ≠ u₀ := fun h ↦ by rw [h, cycDist_self] at hd23; omega
    have hT2 : 2 ≤ T.ncard := by
      have hsub : ({cyc u₀, cyc u₁} : Set _) ⊆ T :=
        fun z hz ↦ hz.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
      have hc2 : ({cyc u₀, cyc u₁} : Set _).ncard = 2 := Set.ncard_pair (hcyc_inj.ne hu01_ne)
      exact hc2 ▸ Set.ncard_le_ncard hsub (Set.toFinite T)
    have hT_sub : ∀ w ∈ T, w ∈ L := by
      rintro w (rfl | rfl | rfl | rfl) <;> exact List.getElem_mem _
    have hW := isWagnerPlanar_apexGraph (hH₀3.connected (by decide)) MH d₀ hnd hlen hT2 hT_sub
    apply hW.1
    obtain ⟨hd_01, hd_02, hd_03, hd_12, hd_13, hd_23⟩ :=
      disjoint_cycleArc_quad (c := cyc) hcyc_inj hd01 hd12 hd23
    have hdisj_comp : Disjoint (compOf k_start) (compOf k) :=
      Set.disjoint_left.mpr fun x ⟨_, hr1⟩ ⟨_, hr2⟩ ↦ hnr (hr1.trans hr2.symm)
    obtain ⟨x₀, hx₀, hadj_x₀⟩ := (Finset.mem_filter.mp hu₀).2
    obtain ⟨y₁, hy₁, hadj_y₁⟩ := (Finset.mem_filter.mp hu₁).2
    obtain ⟨x₂, hx₂, hadj_x₂⟩ := (Finset.mem_filter.mp hu₂).2
    obtain ⟨y₃, hy₃, hadj_y₃⟩ := (Finset.mem_filter.mp hu₃).2
    have hm_u0 : cyc u₀ ∈ cycleArc cyc u₀ u₁ := ⟨u₀, by rw [cycDist_self]; exact hd01, rfl⟩
    have hm_u1 : cyc u₁ ∈ cycleArc cyc u₁ u₂ := by
      refine ⟨u₁, ?_, rfl⟩
      rw [cycDist_self]
      by_contra h0; exact hu12_ne ((cycDist_eq_zero_iff u₁ u₂).mp (by omega)).symm
    have hm_u2 : cyc u₂ ∈ cycleArc cyc u₂ u₃ := by
      refine ⟨u₂, ?_, rfl⟩
      rw [cycDist_self]
      by_contra h0; exact hu23_ne ((cycDist_eq_zero_iff u₂ u₃).mp (by omega)).symm
    have hm_u3 : cyc u₃ ∈ cycleArc cyc u₃ u₀ := by
      refine ⟨u₃, ?_, rfl⟩
      rw [cycDist_self]
      by_contra h0; exact hu30_ne ((cycDist_eq_zero_iff u₃ u₀).mp (by omega)).symm
    obtain ⟨v01, hv01, hadj01⟩ := exists_adj_cycleArc_end' hm0 hcyc_adj hu01_ne
    obtain ⟨v12, hv12, hadj12⟩ := exists_adj_cycleArc_end' hm0 hcyc_adj hu12_ne
    obtain ⟨v23, hv23, hadj23⟩ := exists_adj_cycleArc_end' hm0 hcyc_adj hu23_ne
    obtain ⟨v30, hv30, hadj30⟩ := exists_adj_cycleArc_end' hm0 hcyc_adj hu30_ne
    let B : Fin 5 → Set (Option ({v₀}ᶜ : Set U)) := fun r ↦
      match r.val with
      | 0 => {none}
      | 1 => Option.some '' (compOf k_start ∪ cycleArc cyc u₀ u₁)
      | 2 => Option.some '' (compOf k ∪ cycleArc cyc u₁ u₂)
      | 3 => Option.some '' cycleArc cyc u₂ u₃
      | _ => Option.some '' cycleArc cyc u₃ u₀
    have hconn1 : (H₀.induce (compOf k_start ∪ cycleArc cyc u₀ u₁)).Connected :=
      connected_induce_union_of_adj (hcomp_conn k_start)
        (connected_induce_cycleArc' hm0 hcyc_adj hu01_ne) hx₀ hm_u0 hadj_x₀.symm
    have hconn2 : (H₀.induce (compOf k ∪ cycleArc cyc u₁ u₂)).Connected :=
      connected_induce_union_of_adj (hcomp_conn k)
        (connected_induce_cycleArc' hm0 hcyc_adj hu12_ne) hy₁ hm_u1 hadj_y₁.symm
    refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro r; fin_cases r
      · exact ⟨none, rfl⟩
      · exact ⟨some (cyc u₀), ⟨cyc u₀, Or.inr hm_u0, rfl⟩⟩
      · exact ⟨some (cyc u₁), ⟨cyc u₁, Or.inr hm_u1, rfl⟩⟩
      · exact ⟨some (cyc u₂), ⟨cyc u₂, hm_u2, rfl⟩⟩
      · exact ⟨some (cyc u₃), ⟨cyc u₃, hm_u3, rfl⟩⟩
    · intro r; fin_cases r
      · exact (connected_iff _).mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by cases ha; cases hb; exact .refl _,
          ⟨⟨none, rfl⟩⟩⟩
      · exact connected_some_image hconn1
      · exact connected_some_image hconn2
      · exact connected_some_image (connected_induce_cycleArc' hm0 hcyc_adj hu23_ne)
      · exact connected_some_image (connected_induce_cycleArc' hm0 hcyc_adj hu30_ne)
    · have hK_arc : ∀ (S : Set ({v₀}ᶜ : Set U)) (p q : Fin m),
          (S ⊆ K_ext) → Disjoint S (cycleArc cyc p q) := by
        intro S p q hS
        rw [Set.disjoint_left]
        rintro x hx ⟨j, _, hjx⟩
        exact hS hx ⟨j, hjx⟩
      have hsub_s : compOf k_start ⊆ K_ext := fun _ hx ↦ hx.1
      have hsub_k : compOf k ⊆ K_ext := fun _ hx ↦ hx.1
      refine disjoint_symm_of_lt fun a b hab ↦ ?_
      have hab_val : a.val < b.val := hab
      rcases a with ⟨_ | _ | _ | _ | a', ha⟩ <;> rcases b with ⟨_ | _ | _ | _ | b', hb⟩
      all_goals dsimp only at hab_val
      all_goals try omega
      · exact disjoint_none_some_image _
      · exact disjoint_none_some_image _
      · exact disjoint_none_some_image _
      · exact disjoint_none_some_image _
      · exact disjoint_some_image
          ((hdisj_comp.union_left (hK_arc _ u₀ u₁ hsub_k).symm).union_right
            ((hK_arc _ u₁ u₂ hsub_s).union_left hd_01))
      · exact disjoint_some_image ((hK_arc _ u₂ u₃ hsub_s).union_left hd_02)
      · exact disjoint_some_image ((hK_arc _ u₃ u₀ hsub_s).union_left hd_03)
      · exact disjoint_some_image ((hK_arc _ u₂ u₃ hsub_k).union_left hd_12)
      · exact disjoint_some_image ((hK_arc _ u₃ u₀ hsub_k).union_left hd_13)
      · exact disjoint_some_image hd_23
    · intro a b hab
      have hne : a ≠ b := hab
      have hT0 : cyc u₀ ∈ T := Or.inl rfl
      have hT1 : cyc u₁ ∈ T := Or.inr (Or.inl rfl)
      have hT2' : cyc u₂ ∈ T := Or.inr (Or.inr (Or.inl rfl))
      have hT3 : cyc u₃ ∈ T := Or.inr (Or.inr (Or.inr rfl))
      fin_cases a <;> fin_cases b
      all_goals try exact (hne rfl).elim
      · exact ⟨none, rfl, some (cyc u₀), ⟨cyc u₀, Or.inr hm_u0, rfl⟩, hT0⟩
      · exact ⟨none, rfl, some (cyc u₁), ⟨cyc u₁, Or.inr hm_u1, rfl⟩, hT1⟩
      · exact ⟨none, rfl, some (cyc u₂), ⟨cyc u₂, hm_u2, rfl⟩, hT2'⟩
      · exact ⟨none, rfl, some (cyc u₃), ⟨cyc u₃, hm_u3, rfl⟩, hT3⟩
      · exact ⟨some (cyc u₀), ⟨cyc u₀, Or.inr hm_u0, rfl⟩, none, rfl, hT0⟩
      · exact ⟨some v01, ⟨v01, Or.inr hv01, rfl⟩,
          some (cyc u₁), ⟨cyc u₁, Or.inr hm_u1, rfl⟩, hadj01⟩
      · exact ⟨some x₂, ⟨x₂, Or.inl hx₂, rfl⟩, some (cyc u₂), ⟨cyc u₂, hm_u2, rfl⟩, hadj_x₂.symm⟩
      · exact ⟨some (cyc u₀), ⟨cyc u₀, Or.inr hm_u0, rfl⟩,
          some v30, ⟨v30, hv30, rfl⟩, hadj30.symm⟩
      · exact ⟨some (cyc u₁), ⟨cyc u₁, Or.inr hm_u1, rfl⟩, none, rfl, hT1⟩
      · exact ⟨some (cyc u₁), ⟨cyc u₁, Or.inr hm_u1, rfl⟩,
          some v01, ⟨v01, Or.inr hv01, rfl⟩, hadj01.symm⟩
      · exact ⟨some v12, ⟨v12, Or.inr hv12, rfl⟩,
          some (cyc u₂), ⟨cyc u₂, hm_u2, rfl⟩, hadj12⟩
      · exact ⟨some y₃, ⟨y₃, Or.inl hy₃, rfl⟩, some (cyc u₃), ⟨cyc u₃, hm_u3, rfl⟩, hadj_y₃.symm⟩
      · exact ⟨some (cyc u₂), ⟨cyc u₂, hm_u2, rfl⟩, none, rfl, hT2'⟩
      · exact ⟨some (cyc u₂), ⟨cyc u₂, hm_u2, rfl⟩, some x₂, ⟨x₂, Or.inl hx₂, rfl⟩, hadj_x₂⟩
      · exact ⟨some (cyc u₂), ⟨cyc u₂, hm_u2, rfl⟩,
          some v12, ⟨v12, Or.inr hv12, rfl⟩, hadj12.symm⟩
      · exact ⟨some v23, ⟨v23, hv23, rfl⟩, some (cyc u₃), ⟨cyc u₃, hm_u3, rfl⟩, hadj23⟩
      · exact ⟨some (cyc u₃), ⟨cyc u₃, hm_u3, rfl⟩, none, rfl, hT3⟩
      · exact ⟨some v30, ⟨v30, hv30, rfl⟩,
          some (cyc u₀), ⟨cyc u₀, Or.inr hm_u0, rfl⟩, hadj30⟩
      · exact ⟨some (cyc u₃), ⟨cyc u₃, hm_u3, rfl⟩, some y₃, ⟨y₃, Or.inl hy₃, rfl⟩, hadj_y₃⟩
      · exact ⟨some (cyc u₃), ⟨cyc u₃, hm_u3, rfl⟩, some v23, ⟨v23, hv23, rfl⟩, hadj23.symm⟩
  -- Now separate `S₀ := SOf k_end` from `S₁ := SOf k_start` and derive a 2-cut `{cyc p₁, cyc q₁}`!
  let S₁ := SOf k_start
  let S₀ := SOf k_end
  have hS₁_card : 3 ≤ S₁.card := hSOf_card_ge3 k_start k_end hnreach_se
  have hS₀_card : 3 ≤ S₀.card := hSOf_card_ge3 k_end k_start (fun h ↦ hnreach_se h.symm)
  have hrel_m : ∀ (o u z : Fin m), cycDist u z = (cycDist o z + m - cycDist o u) % m := cycDist_rel
  rcases cyclic_split_or_obstruction S₀ S₁ (by omega : 2 ≤ S₀.card) (by omega : 2 ≤ S₁.card)
    with ⟨i₁, i₂, i₃, h12, h23, hi₁, hi₂, hi₃⟩ | halt | ⟨p, q, hpq, hA_arc, hB_arc⟩
  · have hsub3 : ({i₁, i₂, i₃} : Finset (Fin m)) ⊆ S₁ ∩ S₀ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.inter_comm]
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({i₁, i₂, i₃} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12.ne, (h12.trans h23).ne]),
        Finset.card_pair h23.ne]
    exact hno_common3 k_end hnreach_se (hc3 ▸ Finset.card_le_card hsub3)
  · obtain ⟨i₁, j₁, i₂, j₂, h1, h2, h3_, hor⟩ := halt
    rcases hor with ⟨ha1, hb1, ha2, hb2⟩ | ⟨hb1, ha1, hb2, ha2⟩
    · refine hno_alt k_end hnreach_se j₁ i₂ j₂ i₁ ⟨hb1, ha2, hb2, ha1, ?_, ?_, ?_⟩
      · rw [cycDist_eq_sub_of_le h2.le]; exact Nat.sub_pos_of_lt h2
      · rw [cycDist_eq_sub_of_le h2.le, cycDist_eq_sub_of_le (h2.trans h3_).le]; omega
      · rw [cycDist_eq_sub_of_le (h2.trans h3_).le, cycDist_eq_add_sub_of_lt h1]
        have := j₂.isLt; omega
    · refine hno_alt k_end hnreach_se i₁ j₁ i₂ j₂ ⟨hb1, ha1, hb2, ha2, ?_, ?_, ?_⟩
      · rw [cycDist_eq_sub_of_le h1.le]; exact Nat.sub_pos_of_lt h1
      · rw [cycDist_eq_sub_of_le h1.le, cycDist_eq_sub_of_le (h1.trans h2).le]; omega
      · rw [cycDist_eq_sub_of_le (h1.trans h2).le,
          cycDist_eq_sub_of_le ((h1.trans h2).trans h3_).le]; omega
  -- Convert `InCyclicArc m p q` / `InCyclicArc m q p` to `s := cycDist p q`
  let s := cycDist p q
  have hs0 : 0 < s := by
    by_contra h0; exact hpq ((cycDist_eq_zero_iff p q).mp (by omega)).symm
  have hsm : s < m := cycDist_lt p q
  have hS₀_le : ∀ a ∈ S₀, cycDist p a ≤ s := fun a ha ↦ hA_arc a ha
  have hS₁_out : ∀ b ∈ S₁, cycDist p b = 0 ∨ s ≤ cycDist p b := by
    intro b hb
    have hqb : cycDist q b ≤ cycDist q p := hB_arc b hb
    have hqp : cycDist q p = m - s := by
      rw [hrel_m p q p, cycDist_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [hqp, hrel_m p q b] at hqb
    by_cases h0 : cycDist p b = 0
    · exact Or.inl h0
    · right
      by_contra hlt_s
      rw [Nat.mod_eq_of_lt (by omega)] at hqb; omega
  -- Choose `q₁ ∈ S₁` minimizing `cycDist p b ≥ s`, and `p₁ ∈ S₁.erase q₁` maximizing `cycDist q₁ b`
  have hF_ne : (S₁.filter fun b ↦ s ≤ cycDist p b).Nonempty := by
    have hsub : S₁.erase p ⊆ S₁.filter fun b ↦ s ≤ cycDist p b := fun b hb ↦ by
      have hbS := Finset.mem_of_mem_erase hb
      have hbp := Finset.ne_of_mem_erase hb
      refine Finset.mem_filter.mpr ⟨hbS, (hS₁_out b hbS).resolve_left fun h0 ↦
        hbp ((cycDist_eq_zero_iff p b).mp h0)⟩
    have hc : 2 ≤ (S₁.erase p).card := by
      by_cases hpS : p ∈ S₁
      · rw [Finset.card_erase_of_mem hpS]; omega
      · rw [Finset.erase_eq_of_notMem hpS]; omega
    exact Finset.card_pos.mp (lt_of_lt_of_le (by omega) (Finset.card_le_card hsub))
  let imgQ := (S₁.filter fun b ↦ s ≤ cycDist p b).image (cycDist p)
  have himgQ_ne : imgQ.Nonempty := hF_ne.image _
  obtain ⟨q₁, hq₁F, hdq_min⟩ := Finset.mem_image.mp (Finset.min'_mem imgQ himgQ_ne)
  have hq₁S₁ : q₁ ∈ S₁ := (Finset.mem_filter.mp hq₁F).1
  let dq := cycDist p q₁
  have hdq_ge : s ≤ dq := (Finset.mem_filter.mp hq₁F).2
  have hdq_lt : dq < m := cycDist_lt p q₁
  have herase_ne : (S₁.erase q₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hq₁S₁]; omega
  let imgP := (S₁.erase q₁).image (cycDist q₁)
  have himgP_ne : imgP.Nonempty := herase_ne.image _
  obtain ⟨p₁, hp₁E, hdp_max⟩ := Finset.mem_image.mp (Finset.max'_mem imgP himgP_ne)
  have hp₁S₁ : p₁ ∈ S₁ := Finset.mem_of_mem_erase hp₁E
  have hp₁_ne_q₁ : p₁ ≠ q₁ := Finset.ne_of_mem_erase hp₁E
  let dp := cycDist q₁ p₁
  have hdp_pos : 0 < dp := by
    have hne0 : cycDist q₁ p₁ ≠ 0 := fun h0 ↦ hp₁_ne_q₁ ((cycDist_eq_zero_iff q₁ p₁).mp h0)
    dsimp only [dp]; omega
  have hdp_le : dp ≤ m - dq := by
    have hlt_b := cycDist_lt p p₁
    dsimp only [dp, dq] at hdq_ge hdq_lt ⊢
    rcases hS₁_out p₁ hp₁S₁ with h0 | hge
    · rw [hrel_m p q₁ p₁, h0, zero_add, Nat.mod_eq_of_lt (by omega)]
    · have hge_dq : cycDist p q₁ ≤ cycDist p p₁ := by
        rw [hdq_min]
        exact Finset.min'_le imgQ _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp₁S₁, hge⟩))
      have _hne_dq : cycDist p p₁ ≠ cycDist p q₁ := fun heq ↦ hp₁_ne_q₁ <| by
        have h1 := shift_cycDist_val p p₁; have h2 := shift_cycDist_val p q₁
        rw [heq] at h1; exact Fin.ext (h1.symm.trans h2)
      rw [hrel_m p q₁ p₁,
        show cycDist p p₁ + m - cycDist p q₁ = m + (cycDist p p₁ - cycDist p q₁) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
  -- Every `b ∈ S₁` satisfies `cycDist q₁ b ≤ dp`
  have hS₁_le_dp : ∀ b ∈ S₁, cycDist q₁ b ≤ dp := fun b hb ↦ by
    by_cases hbq : b = q₁
    · subst hbq; rw [cycDist_self]; omega
    · dsimp only [dp]
      rw [hdp_max]
      exact Finset.le_max' imgP _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hbq, hb⟩))
  -- `S₀` has an element `a₀` with `dp < cycDist q₁ a₀`!
  have hex_a0 : ∃ a₀ ∈ S₀, dp < cycDist q₁ a₀ := by
    have hcard_er : 1 ≤ ((S₀.erase q₁).erase p₁).card := by
      have h1 : 2 ≤ (S₀.erase q₁).card := by
        by_cases h : q₁ ∈ S₀
        · rw [Finset.card_erase_of_mem h]; omega
        · rw [Finset.erase_eq_of_notMem h]; omega
      by_cases h : p₁ ∈ S₀.erase q₁
      · rw [Finset.card_erase_of_mem h]; omega
      · rw [Finset.erase_eq_of_notMem h]; omega
    obtain ⟨a₀, ha₀_er⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hcard_er)
    have ha₀_ne_p₁ : a₀ ≠ p₁ := Finset.ne_of_mem_erase ha₀_er
    have ha₀_ne_q₁ : a₀ ≠ q₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha₀_er)
    have ha₀S₀ : a₀ ∈ S₀ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₀_er)
    have ha₀_le_s : cycDist p a₀ ≤ s := hS₀_le a₀ ha₀S₀
    have ha₀_lt_dq : cycDist p a₀ < dq := by
      by_contra hge
      have heq_dq : cycDist p a₀ = cycDist p q₁ := by dsimp only [dq] at hge hdq_ge; omega
      have h1 := shift_cycDist_val p a₀; have h2 := shift_cycDist_val p q₁
      rw [heq_dq] at h1
      exact ha₀_ne_q₁ (Fin.ext (h1.symm.trans h2))
    have hdist_a0 : cycDist q₁ a₀ = cycDist p a₀ + m - dq := by
      dsimp only [dq] at hdq_lt ha₀_lt_dq ⊢
      rw [hrel_m p q₁ a₀, Nat.mod_eq_of_lt (by omega)]
    have hne_dp : cycDist q₁ a₀ ≠ dp := fun heq ↦ ha₀_ne_p₁ <| by
      have h1 := shift_cycDist_val q₁ a₀; have h2 := shift_cycDist_val q₁ p₁
      dsimp only [dp] at heq
      rw [heq] at h1; exact Fin.ext (h1.symm.trans h2)
    exact ⟨a₀, ha₀S₀, by omega⟩
  obtain ⟨a₀, ha₀S₀, ha₀_gt⟩ := hex_a0
  -- Define `SideA` separated from `k_start` by `{cyc p₁, cyc q₁}` (size 2 < 3)!
  let SideA : Set ({v₀}ᶜ : Set U) :=
    {x | (∃ k : Fin m, dp < cycDist q₁ k ∧ cyc k = x) ∨
      (∃ hx : x ∈ K_ext, ¬ (H₀.induce K_ext).Reachable k_start ⟨x, hx⟩ ∧
        ∃ k ∈ SOf ⟨x, hx⟩, dp < cycDist q₁ k)}
  have hkend_A : k_end.val ∈ SideA := Or.inr ⟨k_end.property, hnreach_se, a₀, ha₀S₀, ha₀_gt⟩
  have hkstart_notA : k_start.val ∉ SideA := by
    rintro (⟨k, _, hk⟩ | ⟨_, hnr, _⟩)
    · exact k_start.property ⟨k, hk⟩
    · exact hnr (.refl _)
  have hcut2_lt : ({cyc p₁, cyc q₁} : Set ({v₀}ᶜ : Set U)).encard < 3 :=
    (Set.encard_insert_le _ _).trans_lt (by rw [Set.encard_singleton]; decide)
  have hkstart_not2 : k_start.val ∈ ({cyc p₁, cyc q₁} : Set _)ᶜ := by
    rintro (h1 | h2)
    · exact k_start.property ⟨p₁, h1.symm⟩
    · exact k_start.property ⟨q₁, h2.symm⟩
  have hkend_not2 : k_end.val ∈ ({cyc p₁, cyc q₁} : Set _)ᶜ := by
    rintro (h1 | h2)
    · exact k_end.property ⟨p₁, h1.symm⟩
    · exact k_end.property ⟨q₁, h2.symm⟩
  obtain ⟨w_sep⟩ := ((isVertexConnected_iff.mp hH₀3).2 hcut2_lt)
    ⟨k_end.val, hkend_not2⟩ ⟨k_start.val, hkstart_not2⟩
  have hclosed_A : ∀ {u v : (({cyc p₁, cyc q₁} : Set _)ᶜ : Set _)},
      (H₀.induce ({cyc p₁, cyc q₁} : Set _)ᶜ).Walk u v → u.val ∈ SideA → v.val ∈ SideA := by
    intro u v r huA
    induction r with
    | nil => exact huA
    | @cons x y _ hxy _r' ih =>
      apply ih
      have hy_ne_p1 : y.val ≠ cyc p₁ := fun h ↦ y.property (Or.inl h)
      have hy_ne_q1 : y.val ≠ cyc q₁ := fun h ↦ y.property (Or.inr h)
      rcases huA with ⟨k, hk_gt, hkx⟩ | ⟨hxK, hnr_x, k₀, hk₀S, hk₀_gt⟩
      · have hky : H₀.Adj (cyc k) y.val := hkx.symm ▸ (show H₀.Adj x.val y.val from hxy)
        by_cases hyK : y.val ∈ K_ext
        · refine Or.inr ⟨hyK, fun hr_sy ↦ ?_, k, ?_, hk_gt⟩
          · have hkS₁ : k ∈ S₁ := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨y.val, ⟨hyK, hr_sy⟩, hky⟩⟩
            have := hS₁_le_dp k hkS₁; omega
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y.val, ⟨hyK, .refl _⟩, hky⟩⟩
        · simp only [K_ext, Set.mem_compl_iff, not_not] at hyK
          obtain ⟨k', hk'⟩ := hyK
          refine Or.inl ⟨k', ?_, hk'⟩
          have hk'_ne_p1 : k' ≠ p₁ := fun h ↦ hy_ne_p1 (hk'.symm.trans (congrArg cyc h))
          have hk'_ne_q1 : k' ≠ q₁ := fun h ↦ hy_ne_q1 (hk'.symm.trans (congrArg cyc h))
          have hadj_kk' : H₀.Adj (cyc k) (cyc k') := hk' ▸ hky
          have hk_lt_m : cycDist q₁ k < m := cycDist_lt q₁ k
          have hk'_lt_m : cycDist q₁ k' < m := cycDist_lt q₁ k'
          rcases link_cycle_chordless hH₀3 MH d₀ hnd hlen k k' hadj_kk' with hd1 | hdm
          · rw [hrel_m q₁ k k'] at hd1
            by_cases hkk' : cycDist q₁ k ≤ cycDist q₁ k'
            · omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hd1
              have hk'0 : cycDist q₁ k' = 0 := by omega
              exact (hk'_ne_q1 ((cycDist_eq_zero_iff q₁ k').mp hk'0)).elim
          · change cycDist k k' = m - 1 at hdm
            rw [hrel_m q₁ k k'] at hdm
            by_cases hkk' : cycDist q₁ k ≤ cycDist q₁ k'
            · rw [show cycDist q₁ k' + m - cycDist q₁ k =
                m + (cycDist q₁ k' - cycDist q₁ k) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega)] at hdm
              omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hdm
              have hne_dp : cycDist q₁ k' ≠ dp := fun heq ↦ hk'_ne_p1 <| by
                have h1 := shift_cycDist_val q₁ k'; have h2 := shift_cycDist_val q₁ p₁
                dsimp only [dp] at heq
                rw [heq] at h1; exact Fin.ext (h1.symm.trans h2)
              omega
      · by_cases hyK : y.val ∈ K_ext
        · have hry : (H₀.induce K_ext).Reachable ⟨x.val, hxK⟩ ⟨y.val, hyK⟩ := Adj.reachable hxy
          have hk₀S_y : k₀ ∈ SOf ⟨y.val, hyK⟩ := by
            obtain ⟨z, ⟨hzK, hrz⟩, hjz⟩ := (Finset.mem_filter.mp hk₀S).2
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨z, ⟨hzK, hry.symm.trans hrz⟩, hjz⟩⟩
          exact Or.inr ⟨hyK, fun hr_sy ↦ hnr_x (hr_sy.trans hry.symm), k₀, hk₀S_y, hk₀_gt⟩
        · simp only [K_ext, Set.mem_compl_iff, not_not] at hyK
          obtain ⟨k', hk'⟩ := hyK
          refine Or.inl ⟨k', ?_, hk'⟩
          have hk'_ne_p1 : k' ≠ p₁ := fun h ↦ hy_ne_p1 (hk'.symm.trans (congrArg cyc h))
          have hk'_ne_q1 : k' ≠ q₁ := fun h ↦ hy_ne_q1 (hk'.symm.trans (congrArg cyc h))
          have hk'S : k' ∈ SOf ⟨x.val, hxK⟩ := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨x.val, ⟨hxK, .refl _⟩,
              hk' ▸ (show H₀.Adj x.val y.val from hxy).symm⟩⟩
          have hk'_pos : 0 < cycDist q₁ k' := by
            by_contra h0; exact hk'_ne_q1 ((cycDist_eq_zero_iff q₁ k').mp (by omega))
          have hk'_ne_dp : cycDist q₁ k' ≠ dp := fun heq ↦ hk'_ne_p1 <| by
            have h1 := shift_cycDist_val q₁ k'; have h2 := shift_cycDist_val q₁ p₁
            dsimp only [dp] at heq
            rw [heq] at h1; exact Fin.ext (h1.symm.trans h2)
          by_contra hle_dp
          exact hno_alt ⟨x.val, hxK⟩ hnr_x q₁ k' p₁ k₀
            ⟨hq₁S₁, hk'S, hp₁S₁, hk₀S, hk'_pos, by omega, by omega⟩
  exact hkstart_notA (hclosed_A w_sep hkend_A)

end LinkCyclePeripheral

end PaperLib.Combinatorics.GraphMinor
