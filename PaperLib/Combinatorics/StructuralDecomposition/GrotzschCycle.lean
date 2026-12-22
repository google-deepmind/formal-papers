module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarSplice

import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Preservation
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Neighbor Cycle from Vertex Deletion in a 3-Connected Planar Rotation

Proves `SimpleGraph.PlanarRotation.deleteVertexCycle`: deleting a vertex `v₀` from a `3`-connected
planar rotation `P` produces a simple cycle in `G - v₀` visiting all neighbors of `v₀` in exact
cyclic rotation order.
-/

public section

open Equiv Equiv.Perm TauCeti

namespace SimpleGraph

private lemma mul_pow_eq_of_forall_fix {α : Type*} (σ τ : Perm α) (x : α)
    (hfix : ∀ n : ℕ, τ ((σ ^ n) x) = (σ ^ n) x) :
    ∀ n : ℕ, ((σ * τ) ^ n) x = (σ ^ n) x := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, Perm.mul_apply, hfix n]

private lemma sameCycle_mul_iff_of_forall_fix {α : Type*} [Finite α] (σ τ : Perm α) (x y : α)
    (hfix : ∀ n : ℕ, τ ((σ ^ n) x) = (σ ^ n) x) :
    (σ * τ).SameCycle x y ↔ σ.SameCycle x y := by
  have hpow := mul_pow_eq_of_forall_fix σ τ x hfix
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq h
    rw [hpow n] at hn
    exact ⟨(n : ℤ), by rw [zpow_natCast]; exact hn⟩
  · intro h
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq h
    exact ⟨(n : ℤ), by rw [zpow_natCast, hpow n]; exact hn⟩

/-! ### 4. Deleting a Vertex from a 3-Connected Planar Rotation Yields a Neighbor Cycle -/

section DeleteVertexCycle

private def kCycle {α : Type*} [DecidableEq α] {k : ℕ} (a : Fin k → α) : (r : ℕ) → r < k → Perm α
  | 0, _ => 1
  | r + 1, hr => kCycle a r (by omega) * Equiv.swap (a ⟨0, by omega⟩) (a ⟨r + 1, hr⟩)

private lemma kCycle_apply_zero {α : Type*} [DecidableEq α] {k : ℕ} (a : Fin k → α)
    (ha : Function.Injective a) :
    ∀ (r : ℕ) (hr : r < k), kCycle a r hr (a ⟨0, by omega⟩) = a ⟨r, hr⟩ := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    have hne : ∀ j : Fin k, j.val ≤ r → a ⟨r + 1, hr⟩ ≠ a j := fun j hj h ↦ by
      have := congrArg Fin.val (ha h); dsimp at this; omega
    have hfix : ∀ (m : ℕ) (hm : m < k), m ≤ r →
        kCycle a m hm (a ⟨r + 1, hr⟩) = a ⟨r + 1, hr⟩ := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ihm =>
        intro hm hmr
        simp only [kCycle, Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (hne ⟨0, by omega⟩ (by dsimp; omega))
          (hne ⟨m + 1, hm⟩ (by dsimp; omega)), ihm (by omega) (by omega)]
    simp only [kCycle, Perm.mul_apply, Equiv.swap_apply_left]
    exact hfix r (by omega) (le_refl r)

private lemma kCycle_apply_pos {α : Type*} [DecidableEq α] {k : ℕ} (a : Fin k → α)
    (ha : Function.Injective a) :
    ∀ (r : ℕ) (hr : r < k) (j : Fin k), 0 < j.val → j.val ≤ r →
      kCycle a r hr (a j) = a ⟨j.val - 1, by omega⟩ := by
  intro r
  induction r with
  | zero => intro _ j hj0 hjle; omega
  | succ r ih =>
    intro hr j hj0 hjle
    simp only [kCycle, Perm.mul_apply]
    by_cases hjeq : j.val = r + 1
    · have hj : j = ⟨r + 1, hr⟩ := Fin.ext hjeq
      rw [hj, Equiv.swap_apply_right, kCycle_apply_zero a ha r (by omega)]
      rfl
    · have hne0 : a j ≠ a ⟨0, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val (ha h); dsimp at this; omega
      have hner : a j ≠ a ⟨r + 1, hr⟩ := fun h ↦ hjeq (by
        have := congrArg Fin.val (ha h); dsimp at this; exact this)
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hner]
      exact ih (by omega) j hj0 (by omega)

private lemma kCycle_apply_other {α : Type*} [DecidableEq α] {k : ℕ} (a : Fin k → α) :
    ∀ (r : ℕ) (hr : r < k) (x : α), (∀ j : Fin k, j.val ≤ r → x ≠ a j) →
      kCycle a r hr x = x := by
  intro r
  induction r with
  | zero => intro _ _ _; rfl
  | succ r ih =>
    intro hr x hx
    simp only [kCycle, Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (hx ⟨0, by omega⟩ (by dsimp; omega))
      (hx ⟨r + 1, hr⟩ (le_refl _))]
    exact ih (by omega) x fun j hj ↦ hx j (by omega)

/-- Deleting a vertex `v₀` from a `3`-connected planar rotation `P'` produces a simple cycle in
`G' - v₀` visiting all neighbors `(d 0).snd, ..., (d (k - 1)).snd` of `v₀` in exact cyclic
rotation order. -/
theorem PlanarRotation.deleteVertexCycle {V' : Type*} [Finite V'] {G' : SimpleGraph V'}
    (P' : PlanarRotation G') (h3 : G'.IsVertexConnected 3) {v₀ : V'} {k : ℕ} (hk : 2 ≤ k)
    (d : Fin k → G'.Dart) (hd_fst : ∀ i, (d i).fst = v₀)
    (hd_inj : Function.Injective d) (hd_surj : ∀ e : G'.Dart, e.fst = v₀ → ∃ i, d i = e)
    (hd_step : ∀ i : Fin k, P'.rot (d i) = d ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) :
    ∃ (m : ℕ) (hm : 0 < m) (cyc : Fin m → V') (idx : Fin k → Fin m),
      Function.Injective cyc ∧ (∀ t : Fin m, cyc t ≠ v₀) ∧
      (∀ t : Fin m, G'.Adj (cyc t) (cyc ⟨(t.val + 1) % m, Nat.mod_lt _ hm⟩)) ∧
      StrictMono idx ∧ (∀ i : Fin k, cyc (idx i) = (d i).snd) := by
  classical
  cases nonempty_fintype V'
  have h2 : G'.IsVertexConnected 2 := h3.anti (by norm_num)
  set H : SimpleGraph ({v : V' // v ≠ v₀}) := G'.induce ({v₀}ᶜ : Set V')
  have hH2 : H.IsVertexConnected 2 :=
    IsVertexConnected.induce_compl (Set.finite_singleton v₀)
      (by rwa [Set.encard_singleton, show (1 : ENat) + 2 = 3 by norm_num])
  set Dout : Set G'.Dart := {e | e.fst = v₀}
  set Din : Set G'.Dart := {e | e.snd = v₀}
  set S : Set G'.Dart := Dout ∪ Din
  have hDout_inv : ∀ e : G'.Dart, P'.rot e ∈ Dout ↔ e ∈ Dout := fun e ↦ by
    change (P'.rot e).fst = v₀ ↔ e.fst = v₀; rw [P'.fst_rot]
  have hDoutc_inv : ∀ e : G'.Dart, P'.rot e ∈ Doutᶜ ↔ e ∈ Doutᶜ := fun e ↦
    not_congr (hDout_inv e)
  let ρ_in : Perm (Dout : Set G'.Dart) := P'.rot.subtypePerm hDout_inv
  let ρ_c : Perm (Doutᶜ : Set G'.Dart) := P'.rot.subtypePerm hDoutc_inv
  have hρc_pow : ∀ (n : ℕ) (z : (Doutᶜ : Set G'.Dart)), ((ρ_c ^ n) z).val = (P'.rot ^ n) z.val := by
    intro n; induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply]
      exact congrArg P'.rot (ih z)
  have horb_in : orbitCount ρ_in = 1 := by
    let _ : Nonempty (Dout : Set G'.Dart) := ⟨⟨d ⟨0, by omega⟩, hd_fst _⟩⟩
    refine orbitCount_eq_one_of_forall_sameCycle fun x y ↦ ?_
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq
      (P'.sameCycle_of_fst_eq x.val y.val (x.property.trans y.property.symm))
    have hpow : ∀ (m : ℕ) (z : (Dout : Set G'.Dart)), ((ρ_in ^ m) z).val = (P'.rot ^ m) z.val := by
      intro m; induction m with
      | zero => intro z; rfl
      | succ m ih =>
        intro z; rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply]
        exact congrArg P'.rot (ih z)
    exact ⟨(n : ℤ), Subtype.ext (by rw [zpow_natCast, hpow, hn])⟩
  have horb_c : orbitCount ρ_c + 1 = orbitCount P'.rot := by
    let eC : (Dout : Set G'.Dart) ⊕ (Doutᶜ : Set G'.Dart) ≃ G'.Dart := Equiv.Set.sumCompl Dout
    have hconj : eC.permCongr (Perm.sumCongr ρ_in ρ_c) = P'.rot := by
      apply Equiv.ext; intro e
      by_cases he : e ∈ Dout
      · have hs : eC.symm e = Sum.inl ⟨e, he⟩ := Equiv.Set.sumCompl_symm_apply_of_mem he
        simp [hs, eC, ρ_in]
      · have hs : eC.symm e = Sum.inr ⟨e, he⟩ := Equiv.Set.sumCompl_symm_apply_of_notMem he
        simp [hs, eC, ρ_c]
    have h := congrArg orbitCount hconj
    rw [Equiv.orbitCount_permCongr, Perm.orbitCount_sumCongr, horb_in] at h
    omega
  set DinSub : Set (Doutᶜ : Set G'.Dart) := {z | z.val ∈ Din}
  have hDin_ret : ∀ z : (Doutᶜ : Set G'.Dart), ∃ n : ℕ, (ρ_c ^ n) z ∉ DinSub := fun z ↦ by
    by_cases hz : z ∉ DinSub
    · exact ⟨0, by simpa using hz⟩
    · rw [not_not] at hz
      refine ⟨1, ?_⟩; rw [pow_one]
      intro hmem
      have h1 : (P'.rot z.val).fst = z.val.fst := P'.fst_rot z.val
      have hsnd : (P'.rot z.val).snd = z.val.snd := hmem.trans hz.symm
      exact (P'.not_sameCycle_symm_of_isVertexConnected_two h2 z.val).2
        (Dart.ext _ _ (Prod.ext h1 hsnd))
  let eDart : H.Dart ≃ {e : G'.Dart // e ∉ S} :=
    { toFun := fun e ↦ ⟨⟨(e.fst.val, e.snd.val), e.adj⟩, fun h ↦ h.elim e.fst.property
        e.snd.property⟩
      invFun := fun e ↦ ⟨(⟨e.val.fst, fun h ↦ e.property (Or.inl h)⟩,
        ⟨e.val.snd, fun h ↦ e.property (Or.inr h)⟩), e.val.adj⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let eSub : {z : (Doutᶜ : Set G'.Dart) // z ∉ DinSub} ≃ {e : G'.Dart // e ∉ S} :=
    { toFun := fun z ↦ ⟨z.val.val, fun h ↦ h.elim z.val.property z.property⟩
      invFun := fun e ↦ ⟨⟨e.val, fun h ↦ e.property (Or.inl h)⟩, fun h ↦ e.property (Or.inr h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let ρ_sub : Perm {e : G'.Dart // e ∉ S} := eSub.permCongr (firstReturn ρ_c DinSub hDin_ret)
  let ρH : Perm H.Dart := eDart.symm.permCongr ρ_sub
  have hfst : ∀ e : H.Dart, (ρH e).fst = e.fst := fun e ↦ by
    apply Subtype.ext
    have hsc : ρ_c.SameCycle (eSub.symm (eDart e)).val (eSub.symm (eDart (ρH e))).val := by
      have h1 : eSub.symm (eDart (ρH e)) = firstReturn ρ_c DinSub hDin_ret (eSub.symm (eDart e)) :=
        by simp [ρH, ρ_sub, Equiv.permCongr_apply]
      rw [h1]
      exact (sameCycle_firstReturn_iff ρ_c DinSub hDin_ret _ _).mp ⟨1, by simp⟩
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq hsc
    have hv := congrArg (fun z : (Doutᶜ : Set G'.Dart) ↦ z.val.fst) hn
    rw [hρc_pow, ← zpow_natCast, P'.fst_rot_zpow] at hv
    exact hv.symm
  have hsame : ∀ e₁ e₂ : H.Dart, e₁.fst = e₂.fst → ρH.SameCycle e₁ e₂ := fun e₁ e₂ h ↦ by
    have h1 : e₁ = eDart.symm (eDart e₁) := (eDart.symm_apply_apply e₁).symm
    have h2 : e₂ = eDart.symm (eDart e₂) := (eDart.symm_apply_apply e₂).symm
    rw [h1, h2, sameCycle_permCongr_iff]
    have h3 : eDart e₁ = eSub (eSub.symm (eDart e₁)) := (eSub.apply_symm_apply _).symm
    have h4 : eDart e₂ = eSub (eSub.symm (eDart e₂)) := (eSub.apply_symm_apply _).symm
    rw [h3, h4, sameCycle_permCongr_iff, sameCycle_firstReturn_iff]
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq
      (P'.sameCycle_of_fst_eq (eDart e₁).val (eDart e₂).val (congrArg Subtype.val h))
    exact ⟨(n : ℤ), Subtype.ext (by rw [zpow_natCast, hρc_pow]; exact hn)⟩
  -- Define `a i = P'.rot⁻¹ (d i).symm` as elements of `{e // e ∉ S}`.
  have ha_notS : ∀ i : Fin k, P'.rot⁻¹ (d i).symm ∉ S := fun i ↦ by
    rintro (h | h)
    · have h1 : (P'.rot⁻¹ (d i).symm).fst = (d i).snd := P'.fst_rot_inv (d i).symm
      exact (d i).adj.ne ((hd_fst i).trans (h1.symm.trans h).symm)
    · have h1 : (P'.rot⁻¹ (d i).symm).fst = (d i).symm.fst := P'.fst_rot_inv (d i).symm
      have heq : P'.rot⁻¹ (d i).symm = (d i).symm :=
        Dart.ext _ _ (Prod.ext h1 (h.trans (hd_fst i).symm))
      exact (P'.not_sameCycle_symm_of_isVertexConnected_two h2 (d i).symm).2
        (by have h' := congrArg P'.rot heq.symm; simpa [Perm.inv_def] using h')
  let a : Fin k → {e : G'.Dart // e ∉ S} := fun i ↦ ⟨P'.rot⁻¹ (d i).symm, ha_notS i⟩
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    have := congrArg Subtype.val hij
    have h1 := P'.rot⁻¹.injective this
    exact hd_inj (by simpa using congrArg Dart.symm h1)
  have hface_di_symm_notS : ∀ i : Fin k, P'.facePerm (d i).symm ∉ S := fun i ↦ by
    rintro (h | h)
    · change (P'.rot (d i).symm).snd = v₀ at h
      have heq : P'.rot (d i).symm = (d i).symm :=
        Dart.ext _ _ (Prod.ext (P'.fst_rot (d i).symm) (h.trans (hd_fst i).symm))
      exact (P'.not_sameCycle_symm_of_isVertexConnected_two h2 (d i).symm).2 heq
    · change (P'.facePerm (d i).symm).snd = v₀ at h
      rw [P'.facePerm_snd] at h
      exact (d i).adj.ne ((hd_fst i).trans h.symm)
  have hS_face : ∀ e : G'.Dart, ∃ n : ℕ, (P'.facePerm ^ n) e ∉ S := fun e ↦ by
    by_cases he : e ∉ S
    · exact ⟨0, by simpa using he⟩
    · rw [not_not] at he
      rcases he with h1 | h2
      · obtain ⟨i, rfl⟩ := hd_surj e h1
        refine ⟨2, ?_⟩
        rw [pow_two, Perm.mul_apply]
        have hstep : P'.facePerm (d i) = (d ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).symm := by
          change (P'.rot (d i)).symm = _; rw [hd_step i]
        rw [hstep]; exact hface_di_symm_notS _
      · obtain ⟨i, hi⟩ := hd_surj e.symm h2
        have heq : e = (d i).symm := by simpa using congrArg Dart.symm hi.symm
        rw [heq]
        exact ⟨1, by rw [pow_one]; exact hface_di_symm_notS i⟩
  let ψ : Perm {e : G'.Dart // e ∉ S} := firstReturn P'.facePerm S hS_face
  let c : Perm {e : G'.Dart // e ∉ S} := kCycle a (k - 1) (by omega)
  have hψ_a : ∀ i : Fin k,
      (ψ (a i)).val = P'.facePerm (d ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).symm := fun i ↦ by
    have h1 : P'.facePerm (a i).val = d i := by
      change (P'.rot (P'.rot⁻¹ (d i).symm)).symm = d i
      rw [Perm.inv_def, P'.rot.apply_symm_apply]; rfl
    have h2 : P'.facePerm (P'.facePerm (a i).val) =
        (d ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩).symm := by
      rw [h1]; change (P'.rot (d i)).symm = _; rw [hd_step i]
    rw [firstReturn_apply_of_mem_mem_notMem P'.facePerm S hS_face (a i)
      (h1 ▸ Or.inl (hd_fst i)) (h2 ▸ Or.inr (hd_fst _)) (h2 ▸ hface_di_symm_notS _), h2]
  have hface_eq : dartRev H * ρH = eDart.symm.permCongr (ψ * c) := by
    apply Equiv.ext
    intro e
    apply eDart.injective
    apply Subtype.ext
    set x := eDart e
    have hLHS : (eDart ((dartRev H * ρH) e)).val = (ρ_sub x).val.symm := rfl
    have hRHS : (eDart ((eDart.symm.permCongr (ψ * c)) e)).val = ((ψ * c) x).val := by
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]; rfl
    rw [hLHS, hRHS]
    by_cases hx : ∃ i : Fin k, x = a i
    · rcases hx with ⟨i, hxi⟩
      rw [hxi]
      have hrot1 : ρ_c (eSub.symm (a i)).val = ⟨(d i).symm, fun h ↦
          (d i).adj.ne ((hd_fst i).trans h.symm)⟩ := by
        apply Subtype.ext; change P'.rot (P'.rot⁻¹ (d i).symm) = (d i).symm
        rw [Perm.inv_def, P'.rot.apply_symm_apply]
      have hrot2 : (ρ_c (ρ_c (eSub.symm (a i)).val)) ∉ DinSub := by
        rw [hrot1]; change (P'.rot (d i).symm).snd ≠ v₀
        intro h
        exact (P'.not_sameCycle_symm_of_isVertexConnected_two h2 (d i).symm).2
          (Dart.ext _ _ (Prod.ext (P'.fst_rot (d i).symm) (h.trans (hd_fst i).symm)))
      have hρa : (ρ_sub (a i)).val = P'.rot (d i).symm := by
        change (firstReturn ρ_c DinSub hDin_ret (eSub.symm (a i))).val.val = P'.rot (d i).symm
        rw [firstReturn_apply_of_mem_notMem ρ_c DinSub hDin_ret (eSub.symm (a i))
          (hrot1 ▸ hd_fst i) hrot2, hrot1]; rfl
      rw [hρa]
      change P'.facePerm (d i).symm = (ψ (c (a i))).val
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi, kCycle_apply_zero a ha_inj, hψ_a]
        have hmod : (k - 1 + 1) % k = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp [hmod]
      · rw [kCycle_apply_pos a ha_inj (k - 1) (by omega) i (by omega) (by omega), hψ_a]
        have hmod : (i.val - 1 + 1) % k = i.val := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.isLt]
        simp [hmod]
    · push Not at hx
      have hrot_notIn : ρ_c (eSub.symm x).val ∉ DinSub := by
        intro hmem
        obtain ⟨i, hi⟩ := hd_surj (P'.rot x.val).symm hmem
        have hxi : x = a i := Subtype.ext (by
          apply P'.rot.injective
          change P'.rot x.val = P'.rot (P'.rot⁻¹ (d i).symm)
          rw [Perm.inv_def, P'.rot.apply_symm_apply]
          simpa using congrArg Dart.symm hi.symm)
        exact hx i hxi
      have hρx : (ρ_sub x).val = P'.rot x.val := by
        change (firstReturn ρ_c DinSub hDin_ret (eSub.symm x)).val.val = P'.rot x.val
        rw [firstReturn_apply_of_notMem ρ_c DinSub hDin_ret (eSub.symm x) hrot_notIn]; rfl
      have hcx : c x = x := kCycle_apply_other a (k - 1) (by omega) x fun j _ ↦ hx j
      have hfnotS : P'.facePerm x.val ∉ S := by
        rintro (h1 | h2)
        · exact hrot_notIn h1
        · change (P'.facePerm x.val).snd = v₀ at h2
          rw [P'.facePerm_snd] at h2
          exact x.property (Or.inl h2)
      rw [hρx, Perm.mul_apply, hcx, firstReturn_apply_of_notMem P'.facePerm S hS_face x hfnotS]
      rfl
  have hψ_pair : Pairwise fun i j : Fin k ↦ ¬ ψ.SameCycle (a i) (a j) := by
    intro i j hij hsc
    rw [sameCycle_firstReturn_iff] at hsc
    have ha_sc : ∀ t : Fin k, P'.facePerm.SameCycle (a t).val (d t) := fun t ↦
      ⟨1, by
        rw [zpow_one]
        change (P'.rot (P'.rot⁻¹ (d t).symm)).symm = d t
        rw [Perm.inv_def, P'.rot.apply_symm_apply]; rfl⟩
    have hd_sc : P'.facePerm.SameCycle (d i) (d j) := (ha_sc i).symm.trans (hsc.trans (ha_sc j))
    exact P'.fst_ne_of_sameCycle_facePerm h2 (hd_inj.ne hij) hd_sc
      ((hd_fst i).trans (hd_fst j).symm)
  have horb_face : orbitCount (dartRev H * ρH) + (k - 1) = orbitCount P'.facePerm := by
    rw [hface_eq, Equiv.orbitCount_permCongr]
    have hstep : ∀ (r : ℕ) (hr : r < k), orbitCount (ψ * kCycle a r hr) + r = orbitCount ψ := by
      intro r
      induction r with
      | zero => intro _; simp [kCycle]
      | succ r ih =>
        intro hr
        have hnot : ¬ (ψ * kCycle a r (by omega)).SameCycle (a ⟨0, by omega⟩)
            (a ⟨r + 1, hr⟩) := by
          intro hsc
          have hfix : ∀ n : ℕ, kCycle a r (by omega) ((ψ ^ n) (a ⟨r + 1, hr⟩)) =
              (ψ ^ n) (a ⟨r + 1, hr⟩) := fun n ↦
            kCycle_apply_other a r (by omega) _ fun j hj heq ↦
              hψ_pair (show (⟨r + 1, hr⟩ : Fin k) ≠ j from fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega)
                ⟨(n : ℤ), by rw [zpow_natCast]; exact heq⟩
          have hsc' := (sameCycle_mul_iff_of_forall_fix ψ (kCycle a r (by omega))
            (a ⟨r + 1, hr⟩) (a ⟨0, by omega⟩) hfix).mp hsc.symm
          exact hψ_pair (show (⟨r + 1, hr⟩ : Fin k) ≠ ⟨0, by omega⟩ from fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega) hsc'
        have hadd : orbitCount (ψ * kCycle a (r + 1) hr) + 1 =
            orbitCount (ψ * kCycle a r (by omega)) := by
          rw [show ψ * kCycle a (r + 1) hr =
            (ψ * kCycle a r (by omega)) * Equiv.swap (a ⟨0, by omega⟩) (a ⟨r + 1, hr⟩) by
              simp [kCycle, mul_assoc]]
          exact TauCeti.orbitCount_mul_swap_add_one_of_not_sameCycle hnot
        have ih' := ih (by omega)
        omega
    have hψ_orb : orbitCount ψ = orbitCount P'.facePerm := orbitCount_firstReturn _ _ _
    have hk1 := hstep (k - 1) (by omega)
    rw [← hψ_orb]
    exact hk1
  have heuler : (orbitCount ρH : ℤ) + orbitCount (dartRev H) + orbitCount (dartRev H * ρH) =
      (Nat.card H.Dart : ℤ) + 2 := by
    have horb_rot : orbitCount ρH + 1 = orbitCount P'.rot := by
      rw [Equiv.orbitCount_permCongr, Equiv.orbitCount_permCongr, orbitCount_firstReturn]
      exact horb_c
    have hcard : Nat.card H.Dart + 2 * k = Nat.card G'.Dart := by
      rw [Nat.card_congr eDart, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hS_fin : Fintype.card {e : G'.Dart // e ∉ S} + Fintype.card {e : G'.Dart // e ∈ S} =
          Fintype.card G'.Dart := by
        rw [← Fintype.card_sum]
        exact Fintype.card_congr ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl S))
      have hS2k : Fintype.card {e : G'.Dart // e ∈ S} = 2 * k := by
        have he : Fin k ⊕ Fin k ≃ {e : G'.Dart // e ∈ S} :=
          { toFun := fun
              | Sum.inl i => ⟨d i, Or.inl (hd_fst i)⟩
              | Sum.inr i => ⟨(d i).symm, Or.inr (hd_fst i)⟩
            invFun := fun z ↦
              if h1 : z.val.fst = v₀ then Sum.inl (hd_surj z.val h1).choose
              else Sum.inr (hd_surj z.val.symm (z.property.resolve_left h1)).choose
            left_inv := fun z ↦ by
              rcases z with i | i
              · dsimp only; rw [dite_eq_left_of_eq_true (eq_true (hd_fst i))]
                exact congrArg Sum.inl (hd_inj (hd_surj (d i) (hd_fst i)).choose_spec)
              · have hne : (d i).symm.fst ≠ v₀ := fun h ↦ (d i).adj.ne ((hd_fst i).trans h.symm)
                dsimp only; rw [dite_eq_right_of_eq_false (eq_false hne)]
                exact congrArg Sum.inr (hd_inj (hd_surj (d i).symm.symm (hd_fst i)).choose_spec)
            right_inv := fun z ↦ by
              by_cases h1 : z.val.fst = v₀
              · apply Subtype.ext; dsimp only; rw [dite_eq_left_of_eq_true (eq_true h1)]
                exact (hd_surj z.val h1).choose_spec
              · apply Subtype.ext; dsimp only; rw [dite_eq_right_of_eq_false (eq_false h1)]
                have hspec := (hd_surj z.val.symm (z.property.resolve_left h1)).choose_spec
                simpa using congrArg Dart.symm hspec }
        rw [← Fintype.card_congr he, Fintype.card_sum, Fintype.card_fin]; omega
      omega
    have hpm1 := (dartRev_isPerfectMatching G').two_mul_orbitCount
    have hpmH := (dartRev_isPerfectMatching H).two_mul_orbitCount
    have heu := P'.euler_eq_two
    change (orbitCount P'.rot : ℤ) + orbitCount (dartRev G') + orbitCount P'.facePerm =
      (Nat.card G'.Dart : ℤ) + 2 at heu
    omega
  let P_H : PlanarRotation H := ⟨ρH, hfst, hsame, heuler⟩
  -- Compute the exact `ψ * c`-orbit of `a 0` from the `ψ`-cycle lengths `L j`.
  let φ_sub : Perm {e : G'.Dart // e ∉ S} := ψ * c
  let L : Fin k → ℕ := fun j ↦ Function.minimalPeriod ψ (a j)
  have hL_pos : ∀ j : Fin k, 0 < L j := fun j ↦
    Function.minimalPeriod_pos_of_mem_periodicPts (ψ.injective.mem_periodicPts (a j))
  have hφ_seg : ∀ (j : Fin k) (t : ℕ), 1 ≤ t → t ≤ L j →
      (φ_sub ^ t) (a ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩) = (ψ ^ t) (a j) := by
    intro j t ht1 htle
    induction t with
    | zero => omega
    | succ t ih =>
      rcases eq_or_ne t 0 with rfl | ht0
      · rw [pow_one, pow_one, Perm.mul_apply]
        congr 1
        by_cases hj : j.val + 1 = k
        · have hmod : (j.val + 1) % k = 0 := by rw [hj, Nat.mod_self]
          have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [show (⟨(j.val + 1) % k, _⟩ : Fin k) = ⟨0, by omega⟩ from Fin.ext hmod,
            kCycle_apply_zero a ha_inj, hj_eq]
        · have hmod : (j.val + 1) % k = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [kCycle_apply_pos a ha_inj (k - 1) (by omega) _ (by dsimp; omega) (by dsimp; omega)]
          exact congrArg a (Fin.ext (by dsimp; omega))
      · rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih (by omega) (by omega),
          Perm.mul_apply]
        congr 1
        refine kCycle_apply_other a (k - 1) (by omega) _ fun r _ heq ↦ ?_
        by_cases hrj : r = j
        · subst hrj
          have hlt : t < Function.minimalPeriod ψ (a r) := by change t < L r; omega
          have hper : Function.IsPeriodicPt ψ t (a r) := by
            simpa only [Function.IsPeriodicPt, Function.IsFixedPt, Perm.coe_pow] using heq
          have hdvd := Function.IsPeriodicPt.minimalPeriod_dvd hper
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        · exact hψ_pair hrj (Perm.SameCycle.symm ⟨(t : ℤ), by rw [zpow_natCast]; exact heq⟩)
  have hφ_jump : ∀ j : Fin k,
      (φ_sub ^ L j) (a ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩) = a j := fun j ↦ by
    rw [hφ_seg j (L j) (hL_pos j) (le_refl _)]
    simpa only [L, Perm.coe_pow] using Function.iterate_minimalPeriod (f := ψ) (x := a j)
  let Srev : ℕ → ℕ := fun r ↦
    Finset.sum (Finset.range r) fun t ↦ if ht : t < k then L ⟨k - 1 - t, by omega⟩ else 0
  have hSrev_succ : ∀ r < k, Srev (r + 1) = Srev r + L ⟨k - 1 - r, by omega⟩ := fun r hr ↦ by
    simp [Srev, Finset.sum_range_succ, hr]
  have hSrev_mono : ∀ r₁ r₂, r₁ < r₂ → r₂ ≤ k → Srev r₁ < Srev r₂ := by
    intro r₁ r₂ hlt hle
    induction r₂ with
    | zero => omega
    | succ r₂ ih =>
      have hpos : 0 < L ⟨k - 1 - r₂, by omega⟩ := hL_pos _
      rw [hSrev_succ r₂ (by omega)]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
      · omega
      · have := ih hlt' (by omega); omega
  have hφ_Srev : ∀ r ≤ k, (φ_sub ^ Srev r) (a ⟨0, by omega⟩) =
      a ⟨(k - r) % k, Nat.mod_lt _ (by omega)⟩ := by
    intro r hr
    induction r with
    | zero => simp [Srev]
    | succ r ih =>
      rw [hSrev_succ r (by omega), add_comm, pow_add, Perm.mul_apply, ih (by omega)]
      have hmod : ((k - 1 - r) + 1) % k = (k - r) % k := by
        congr 1; omega
      have harg : (⟨(k - r) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
          ⟨(k - 1 - r + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod.symm
      rw [harg, hφ_jump ⟨k - 1 - r, by omega⟩]
      exact congrArg a (Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))
  set m : ℕ := Srev k
  have hm : 0 < m := by
    have := hSrev_mono 0 k (by omega) (le_refl k)
    simpa [Srev] using this
  have hmin_sub : Function.minimalPeriod φ_sub (a ⟨0, by omega⟩) = m := by
    have hfix : (φ_sub ^ m) (a ⟨0, by omega⟩) = a ⟨0, by omega⟩ := by
      simpa [m] using hφ_Srev k (le_refl k)
    have hper : Function.IsPeriodicPt φ_sub m (a ⟨0, by omega⟩) := by
      simpa only [Function.IsPeriodicPt, Function.IsFixedPt, Perm.coe_pow] using hfix
    have hle : Function.minimalPeriod φ_sub (a ⟨0, by omega⟩) ≤ m :=
      Nat.le_of_dvd hm (Function.IsPeriodicPt.minimalPeriod_dvd hper)
    have hge : m ≤ Function.minimalPeriod φ_sub (a ⟨0, by omega⟩) := by
      by_contra hlt; push Not at hlt
      set q := Function.minimalPeriod φ_sub (a ⟨0, by omega⟩)
      have hqpos : 0 < q :=
        Function.minimalPeriod_pos_of_mem_periodicPts (φ_sub.injective.mem_periodicPts _)
      have hqfix : (φ_sub ^ q) (a ⟨0, by omega⟩) = a ⟨0, by omega⟩ := by
        simpa only [q, Perm.coe_pow] using
          Function.iterate_minimalPeriod (f := φ_sub) (x := a ⟨0, by omega⟩)
      have hex : ∃ r < k, Srev r ≤ q ∧ q < Srev (r + 1) := by
        have hne : (Finset.filter (fun r ↦ Srev r ≤ q) (Finset.range k)).Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [Srev]⟩⟩
        set r := (Finset.filter (fun r ↦ Srev r ≤ q) (Finset.range k)).max' hne
        have hr_mem := Finset.mem_filter.mp (Finset.max'_mem _ hne)
        have hr_lt : r < k := Finset.mem_range.mp hr_mem.1
        refine ⟨r, hr_lt, hr_mem.2, ?_⟩
        by_contra hge'; push Not at hge'
        by_cases hr1 : r + 1 < k
        · have hle_max := Finset.le_max' (Finset.filter (fun r ↦ Srev r ≤ q) (Finset.range k))
            (r + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr1, hge'⟩)
          omega
        · have heqk : r + 1 = k := by omega
          rw [heqk] at hge'
          exact absurd hge' (not_le.mpr hlt)
      obtain ⟨r, hrk, hle_r, hlt_r⟩ := hex
      rcases eq_or_lt_of_le hle_r with hqeq | hql
      · have hrpos : 0 < r := by
          by_contra hr0; have : r = 0 := by omega
          subst this; simp [Srev] at hqeq; omega
        rw [← hqeq, hφ_Srev r (by omega)] at hqfix
        have := congrArg Fin.val (ha_inj hqfix)
        dsimp at this
        rw [Nat.mod_eq_of_lt (by omega)] at this
        omega
      · set t := q - Srev r
        have ht1 : 1 ≤ t := by omega
        have htlt : t < L ⟨k - 1 - r, by omega⟩ := by rw [hSrev_succ r hrk] at hlt_r; omega
        have hqsplit : (φ_sub ^ q) (a ⟨0, by omega⟩) =
            (φ_sub ^ t) ((φ_sub ^ Srev r) (a ⟨0, by omega⟩)) := by
          rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle_r]
        rw [hqsplit, hφ_Srev r (by omega)] at hqfix
        have hmod : ((k - 1 - r) + 1) % k = (k - r) % k := by congr 1; omega
        have harg : (⟨(k - r) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
            ⟨(k - 1 - r + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod.symm
        rw [harg, hφ_seg ⟨k - 1 - r, by omega⟩ t ht1 htlt.le] at hqfix
        by_cases heq0 : k - 1 - r = 0
        · have hper' : Function.IsPeriodicPt ψ t (a ⟨0, by omega⟩) := by
            simpa only [Function.IsPeriodicPt, Function.IsFixedPt, Perm.coe_pow, heq0] using hqfix
          have hle' := Nat.le_of_dvd (by omega) (Function.IsPeriodicPt.minimalPeriod_dvd hper')
          have : L ⟨k - 1 - r, by omega⟩ = Function.minimalPeriod ψ (a ⟨0, by omega⟩) := by
            simp [L, heq0]
          omega
        · exact hψ_pair (show (⟨k - 1 - r, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ from fun h ↦
            heq0 (by simpa using congrArg Fin.val h))
            ⟨(t : ℤ), by rw [zpow_natCast]; exact hqfix⟩
    exact le_antisymm hle hge
  -- Transport `P_H.facePerm` powers to `φ_sub` powers via `eDart`.
  set a0H : H.Dart := eDart.symm (a ⟨0, by omega⟩)
  have hpow_PH : ∀ n : ℕ, (P_H.facePerm ^ n) a0H = eDart.symm ((φ_sub ^ n) (a ⟨0, by omega⟩)) := by
    intro n
    have hconj : P_H.facePerm = eDart.symm.permCongr φ_sub := hface_eq
    have hz : eDart.symm.permCongr (φ_sub ^ n) = (eDart.symm.permCongr φ_sub) ^ n := by
      simpa only [Equiv.permCongrHom_coe] using map_pow eDart.symm.permCongrHom φ_sub n
    rw [hconj, ← hz, Equiv.permCongr_apply]
    simp [a0H]
  have hmin_PH : Function.minimalPeriod P_H.facePerm a0H = m := by
    rw [← hmin_sub]
    refine le_antisymm ?_ ?_
    · refine Nat.le_of_dvd (Function.minimalPeriod_pos_of_mem_periodicPts
        (φ_sub.injective.mem_periodicPts _)) (Function.IsPeriodicPt.minimalPeriod_dvd ?_)
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, hpow_PH]
      congr 1
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := φ_sub)
        (x := a ⟨0, by omega⟩)
    · refine Nat.le_of_dvd (Function.minimalPeriod_pos_of_mem_periodicPts
        (P_H.facePerm.injective.mem_periodicPts _)) (Function.IsPeriodicPt.minimalPeriod_dvd ?_)
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
      apply eDart.symm.injective
      rw [← hpow_PH]
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := P_H.facePerm) (x := a0H)
  let cyc : Fin m → V' := fun t ↦ (((φ_sub ^ ((m - t.val) % m)) (a ⟨0, by omega⟩)).val).fst
  let idx : Fin k → Fin m := fun i ↦
    if hi : i.val = 0 then ⟨0, hm⟩
    else ⟨m - Srev (k - i.val), by
      have hpos : 0 < Srev (k - i.val) := by
        simpa [Srev] using hSrev_mono 0 (k - i.val) (by omega) (by omega)
      omega⟩
  refine ⟨m, hm, cyc, idx, ?_, ?_, ?_, ?_, ?_⟩
  · intro t₁ t₂ ht
    have hinj := P_H.facePerm_pow_fst_injective hH2 a0H
    have hlt1 : (m - t₁.val) % m < Function.minimalPeriod P_H.facePerm a0H := by
      rw [hmin_PH]; exact Nat.mod_lt _ hm
    have hlt2 : (m - t₂.val) % m < Function.minimalPeriod P_H.facePerm a0H := by
      rw [hmin_PH]; exact Nat.mod_lt _ hm
    have hfst_eq : ((P_H.facePerm ^ ((m - t₁.val) % m)) a0H).fst =
        ((P_H.facePerm ^ ((m - t₂.val) % m)) a0H).fst := by
      apply Subtype.ext
      rw [hpow_PH, hpow_PH]; exact ht
    have hmod_eq : (m - t₁.val) % m = (m - t₂.val) % m := by
      have := hinj (a₁ := ⟨(m - t₁.val) % m, hlt1⟩) (a₂ := ⟨(m - t₂.val) % m, hlt2⟩) hfst_eq
      exact congrArg Fin.val this
    rcases eq_or_ne t₁.val 0 with h1 | h1 <;> rcases eq_or_ne t₂.val 0 with h2 | h2
    · exact Fin.ext (h1.trans h2.symm)
    · rw [h1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
    · rw [h2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq
      exact Fin.ext (by omega)
  · intro t h
    exact (((φ_sub ^ ((m - t.val) % m)) (a ⟨0, by omega⟩)).property) (Or.inl h)
  · intro t
    set u := (m - (t.val + 1) % m) % m
    set w := (m - t.val) % m
    have huw : (u + 1) % m = w := by
      rcases eq_or_ne t.val 0 with h0 | h0
      · by_cases hm1 : m = 1
        · simp [u, w, hm1, h0]
        · have h1 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
          have h2 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
          simp only [u, w, h0, h1, h2]
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self, Nat.sub_zero, Nat.mod_self]
      · by_cases ht1 : t.val + 1 = m
        · have h1 : (t.val + 1) % m = 0 := by rw [ht1, Nat.mod_self]
          have h3 : (m - t.val) % m = 1 := by
            rw [show m - t.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]
          have h4 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
          simp [u, w, h1, h3, h4]
        · have h1 : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h2 : (m - (t.val + 1)) % m = m - (t.val + 1) := Nat.mod_eq_of_lt (by omega)
          have h3 : (m - t.val) % m = m - t.val := Nat.mod_eq_of_lt (by omega)
          have h4 : (m - (t.val + 1) + 1) % m = m - t.val := by
            rw [show m - (t.val + 1) + 1 = m - t.val by omega, Nat.mod_eq_of_lt (by omega)]
          simp [u, w, h1, h2, h3, h4]
    have hstep : P_H.facePerm ((P_H.facePerm ^ u) a0H) = (P_H.facePerm ^ w) a0H := by
      rw [← Perm.mul_apply, ← pow_succ', ← huw, ← hmin_PH]
      simpa only [Perm.coe_pow] using
        (Function.iterate_mod_minimalPeriod_eq (f := P_H.facePerm) (x := a0H) (n := u + 1)).symm
    have hsnd : ((P_H.facePerm ^ w) a0H).snd = ((P_H.facePerm ^ u) a0H).fst := by
      rw [← hstep, P_H.facePerm_snd]
    have hadj : H.Adj ((P_H.facePerm ^ w) a0H).fst ((P_H.facePerm ^ u) a0H).fst := by
      rw [← hsnd]; exact ((P_H.facePerm ^ w) a0H).adj
    change G'.Adj ((P_H.facePerm ^ w) a0H).fst.val ((P_H.facePerm ^ u) a0H).fst.val at hadj
    rw [hpow_PH, hpow_PH] at hadj
    exact hadj
  · intro i j hij
    change (idx i).val < (idx j).val
    have hj0 : j.val ≠ 0 := by intro h; have : i.val < j.val := hij; omega
    by_cases hi0 : i.val = 0
    · simp only [idx, hi0, hj0, ↓reduceDIte]
      have hlt : Srev (k - j.val) < m := hSrev_mono (k - j.val) k (by omega) (le_refl k)
      omega
    · simp only [idx, hi0, hj0, ↓reduceDIte]
      have hlt : Srev (k - j.val) < Srev (k - i.val) :=
        hSrev_mono (k - j.val) (k - i.val) (by omega) (by omega)
      have hle : Srev (k - i.val) < m := hSrev_mono (k - i.val) k (by omega) (le_refl k)
      omega
  · intro i
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]
      simp only [cyc, idx, ↓reduceDIte, Nat.sub_zero, Nat.mod_self, pow_zero, Perm.one_apply]
      exact P'.fst_rot_inv (d ⟨0, by omega⟩).symm
    · simp only [cyc, idx, hi0, ↓reduceDIte]
      have hlt : Srev (k - i.val) < m := hSrev_mono (k - i.val) k (by omega) (le_refl k)
      have hpos : 0 < Srev (k - i.val) := by
        simpa [Srev] using hSrev_mono 0 (k - i.val) (by omega) (by omega)
      have hmod : (m - (m - Srev (k - i.val))) % m = Srev (k - i.val) := by
        rw [Nat.sub_sub_self hlt.le, Nat.mod_eq_of_lt hlt]
      rw [hmod, hφ_Srev (k - i.val) (by omega)]
      have hkmod : (k - (k - i.val)) % k = i.val := by
        rw [Nat.sub_sub_self i.isLt.le, Nat.mod_eq_of_lt i.isLt]
      have harg : (⟨(k - (k - i.val)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i := Fin.ext hkmod
      rw [harg]
      exact P'.fst_rot_inv (d i).symm

end DeleteVertexCycle

end SimpleGraph
