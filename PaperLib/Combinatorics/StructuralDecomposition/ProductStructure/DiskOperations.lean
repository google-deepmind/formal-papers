module

public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.DiskCycle

import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Disk Initialization (`Disk.init`)

This module proves that deleting any single triangular face `f₀ = faceOf M d₀` from a `2`-connected
triangulated `SimpleGraph.PlanarMap` on at least `4` vertices yields a valid combinatorial disk
`PaperLib.ProductStructure.Disk M` (`Disk.init`), together with exact characterizations of its face
set (`Disk.init_faces`) and boundary dart set (`Disk.init_bdyDarts`).

## References

* Sergey Pupyrev, *A Gap in the 42-Queue Layout Algorithm for Planar Graphs*, arXiv:2608.05508
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProductStructure

open Equiv Equiv.Perm SimpleGraph

universe u

local instance instFiniteDartOps {V : Type u} [Finite V] {T : SimpleGraph V} : Finite T.Dart :=
  Finite.of_injective (fun d : T.Dart ↦ d.toProd) (fun _ _ h ↦ Dart.ext _ _ h)

/-! ### Disk Initialization (`Disk.init`) -/

section DiskInit

variable {V : Type u} [Finite V] {T : SimpleGraph V}

/-- Helper: in a `2`-connected planar map, a dart `d` and its reverse `d.symm` never lie on the
same face. -/
theorem faceOf_symm_ne {M : PlanarMap T} (h2 : T.IsVertexConnected 2) (d : T.Dart) :
    faceOf M d.symm ≠ faceOf M d := by
  intro heq
  obtain ⟨m, hm3, hper, _, hc_inj, h_mem, _⟩ := M.exists_faceCycle_enum h2 d
  have hsc : M.facePerm.SameCycle d d.symm := ((faceOf_eq_iff M).mp heq).symm
  obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
  have hmod : ∀ q : ℕ, (M.facePerm ^ (m * q)) d = d := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hper, ih]
  have hpow : (M.facePerm ^ (k % m)) d = d.symm := by
    rw [← hk]
    conv_rhs => rw [← Nat.div_add_mod k m]
    rw [Nat.add_comm, pow_add, Perm.mul_apply, hmod]
  have hlt : k % m < m := Nat.mod_lt k (by omega)
  have hfst : ((M.facePerm ^ (k % m)) d).fst = d.snd := by rw [hpow]; rfl
  have h1fst : ((M.facePerm ^ 1) d).fst = d.snd := by rw [pow_one, M.facePerm_fst]
  have hEq : (⟨k % m, hlt⟩ : Fin m) = ⟨1, by omega⟩ := hc_inj (hfst.trans h1fst.symm)
  have hkm1 : k % m = 1 := congrArg Fin.val hEq
  rw [hkm1, pow_one] at hpow
  -- Now `M.facePerm d = d.symm`, so `(M.facePerm ^ 2) d = M.facePerm d.symm` has tail `d.fst`!
  have h2fst : ((M.facePerm ^ 2) d).fst = d.fst := by
    rw [pow_two, Perm.mul_apply, hpow, M.facePerm_fst]; rfl
  have hEq2 : (⟨2, by omega⟩ : Fin m) = ⟨0, by omega⟩ := hc_inj (by simpa using h2fst)
  have : (2 : ℕ) = 0 := congrArg Fin.val hEq2
  omega

/-- Helper: in a `2`-connected triangulated planar map, the three vertices of any face are
pairwise distinct. -/
theorem face_verts_pairwise_ne {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (d : T.Dart) :
    d.fst ≠ (M.facePerm d).fst ∧ (M.facePerm d).fst ≠ ((M.facePerm ^ 2) d).fst ∧
      d.fst ≠ ((M.facePerm ^ 2) d).fst := by
  obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 d
  have hm_eq : m = 3 := by
    have hper' : Function.IsPeriodicPt M.facePerm 3 d := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact htri d
    have hmin_le : Function.minimalPeriod M.facePerm d ≤ 3 := hper'.minimalPeriod_le (by omega)
    have hmin_ge : m ≤ Function.minimalPeriod M.facePerm d := by
      by_contra hlt; push Not at hlt
      set p := Function.minimalPeriod M.facePerm d
      have hp_pos : 0 < p :=
        Function.minimalPeriod_pos_of_mem_periodicPts (M.facePerm.injective.mem_periodicPts d)
      have hp_eq : (M.facePerm ^ p) d = d := by
        rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
      have hEq : (⟨p, by omega⟩ : Fin m) = ⟨0, by omega⟩ :=
        hc_inj (by simpa using congrArg (fun x : T.Dart ↦ x.fst) hp_eq)
      have : p = 0 := congrArg Fin.val hEq
      omega
    omega
  subst hm_eq
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h01 : (⟨0, by omega⟩ : Fin 3) = ⟨1, by omega⟩ := hc_inj (by simpa using h)
    exact absurd (congrArg Fin.val h01) (by decide)
  · have h12 : (⟨1, by omega⟩ : Fin 3) = ⟨2, by omega⟩ := hc_inj (by simpa using h)
    exact absurd (congrArg Fin.val h12) (by decide)
  · have h02 : (⟨0, by omega⟩ : Fin 3) = ⟨2, by omega⟩ := hc_inj (by simpa using h)
    exact absurd (congrArg Fin.val h02) (by decide)

/-- Helper: `SameCycle (α * ρ) x (α x)` is equivalent to `SameCycle (ρ * α) x (α x)` when `α` is
an involution. -/
theorem sameCycle_mul_left_iff_right {X : Type*} {ρ α : Perm X} (hα : Function.Involutive α)
    (x : X) :
    (α * ρ).SameCycle x (α x) ↔ (ρ * α).SameCycle x (α x) := by
  have hαα : α * α = 1 := Equiv.ext hα
  have hconj : α * ρ = α * (ρ * α) * α⁻¹ := by
    have hinv : α⁻¹ = α := inv_eq_of_mul_eq_one_right hαα
    rw [hinv, mul_assoc, mul_assoc, hαα, mul_one]
  constructor
  · rintro ⟨k, hk⟩
    rw [hconj, conj_zpow] at hk
    have hinv : α⁻¹ = α := inv_eq_of_mul_eq_one_right hαα
    rw [hinv] at hk
    have h1 : ((ρ * α) ^ k) (α x) = x := by
      have h' := congrArg α hk
      change α (α (((ρ * α) ^ k) (α x))) = α (α x) at h'
      rwa [hα, hα] at h'
    exact Perm.SameCycle.symm ⟨k, h1⟩
  · intro h
    obtain ⟨k, hk⟩ := h.symm
    refine ⟨k, ?_⟩
    rw [hconj, conj_zpow]
    have hinv : α⁻¹ = α := inv_eq_of_mul_eq_one_right hαα
    rw [hinv]
    change α (((ρ * α) ^ k) (α x)) = α x
    rw [hk]

/-- Helper: `deleteInvolution α x` commutes with `α`, so
`ρ * deleteInvolution α x = (ρ * α) * swap x (α x)`. -/
theorem mul_deleteInvolution {X : Type*} [DecidableEq X] (ρ : Perm X) {α : Perm X}
    (hα : Function.Involutive α) (x : X) :
    ρ * TauCeti.deleteInvolution α x = (ρ * α) * Equiv.swap x (α x) := by
  rw [TauCeti.deleteInvolution_def]
  have hcomm : Equiv.swap x (α x) * α = α * Equiv.swap x (α x) := by
    ext z
    by_cases h1 : z = x
    · subst h1; simp [hα z]
    · by_cases h2 : z = α x
      · subst h2; simp [hα x]
      · have h3 : α z ≠ x := fun h ↦ h2 (by rw [← h, hα z])
        have h4 : α z ≠ α x := fun h ↦ h1 (α.injective h)
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  rw [hcomm, mul_assoc]

/-- **Disk Initialization**: erasing any single face `f₀ = faceOf M d₀` from a `2`-connected
triangulated `PlanarMap M` on at least `4` vertices yields a `Disk M` whose boundary darts are
precisely the three reversed darts of `f₀`. -/
noncomputable def Disk.init {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (d₀ : T.Dart) :
    Disk M := by
  classical
  let _ : Fintype T.Dart := Fintype.ofFinite T.Dart
  set d₁ : T.Dart := M.facePerm d₀
  set d₂ : T.Dart := (M.facePerm ^ 2) d₀
  set f₀ : Face M := faceOf M d₀
  set K : Finset (Face M) := Finset.univ.erase f₀
  have hfp1 : M.facePerm d₁ = d₂ := by
    change (M.facePerm * M.facePerm) d₀ = (M.facePerm ^ 2) d₀; rw [pow_two]
  have hfp2 : M.facePerm d₂ = d₀ := by
    change (M.facePerm * M.facePerm ^ 2) d₀ = d₀; rw [← pow_succ', htri]
  have hrot0 : M.rot d₀.symm = d₁ := by
    change M.rot (T.dartSymmPerm d₀) = M.facePerm d₀; rw [M.facePerm_def]; rfl
  have hrot1 : M.rot d₁.symm = d₂ := by
    rw [← hfp1]; change M.rot (T.dartSymmPerm d₁) = M.facePerm d₁; rw [M.facePerm_def]; rfl
  have hrot2 : M.rot d₂.symm = d₀ := by
    rw [← hfp2]; change M.rot (T.dartSymmPerm d₂) = M.facePerm d₂; rw [M.facePerm_def]; rfl
  obtain ⟨hv01, hv12, hv02⟩ := face_verts_pairwise_ne h2 htri d₀
  have hsd0 : d₀.snd = d₁.fst := (M.facePerm_fst d₀).symm
  have hsd1 : d₁.snd = d₂.fst :=
    (M.facePerm_fst d₁).symm.trans (congrArg (fun d : T.Dart ↦ d.fst) hfp1)
  have hsd2 : d₂.snd = d₀.fst :=
    (M.facePerm_fst d₂).symm.trans (congrArg (fun d : T.Dart ↦ d.fst) hfp2)
  have hf0_ne : faceOf M d₀.symm ≠ f₀ := faceOf_symm_ne h2 d₀
  have hf1_ne : faceOf M d₁.symm ≠ f₀ := by
    have : faceOf M d₁ = f₀ := faceOf_facePerm M d₀
    rw [← this]; exact faceOf_symm_ne h2 d₁
  have hf2_ne : faceOf M d₂.symm ≠ f₀ := by
    have : faceOf M d₂ = f₀ := faceOf_facePerm_pow M d₀ 2
    rw [← this]; exact faceOf_symm_ne h2 d₂
  have hK_nonempty : K.Nonempty :=
    ⟨faceOf M d₀.symm, Finset.mem_erase.mpr ⟨hf0_ne, Finset.mem_univ _⟩⟩
  have hbdy_eq : bdyDarts M K = {d₀.symm, d₁.symm, d₂.symm} := by
    ext d
    simp only [mem_bdyDarts_iff, K, Finset.mem_erase, Finset.mem_univ, and_true,
      not_not, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, hsymm⟩
      have hmem : d.symm ∈ faceDarts M f₀ := (mem_faceDarts_iff M f₀ d.symm).mpr hsymm
      rw [faceDarts_eq_triple htri d₀] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · left; exact (congrArg Dart.symm h).symm.trans (Dart.symm_symm d) |> Eq.symm
      · right; left; exact (congrArg Dart.symm h).symm.trans (Dart.symm_symm d) |> Eq.symm
      · right; right; exact (congrArg Dart.symm h).symm.trans (Dart.symm_symm d) |> Eq.symm
    · rintro (rfl | rfl | rfl)
      · exact ⟨hf0_ne, by simp [f₀]⟩
      · exact ⟨hf1_ne, by simp only [Dart.symm_symm, d₁, f₀]; exact faceOf_facePerm M d₀⟩
      · exact ⟨hf2_ne, by simp only [Dart.symm_symm, d₂, f₀]; exact faceOf_facePerm_pow M d₀ 2⟩
  have hbdy_nonempty : (bdyDarts M K).Nonempty := ⟨d₀.symm, by rw [hbdy_eq]; simp⟩
  have hbdy_inj : ∀ x y : T.Dart,
      x ∈ bdyDarts M K → y ∈ bdyDarts M K → x.fst = y.fst → x = y := by
    intro x y hx hy hfst
    rw [hbdy_eq] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    have h0 : d₀.symm.fst = d₁.fst := hsd0
    have h1 : d₁.symm.fst = d₂.fst := hsd1
    have h2' : d₂.symm.fst = d₀.fst := hsd2
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp only [h0, h1, h2'] at hfst
    · rfl
    · exact absurd hfst hv12
    · exact absurd hfst.symm hv01
    · exact absurd hfst.symm hv12
    · rfl
    · exact absurd hfst.symm hv02
    · exact absurd hfst hv01
    · exact absurd hfst hv02
    · rfl
  have hprops :
      (Nat.card (MulAction.orbitRel.Quotient
          (Subgroup.closure ({faceOn M K, intSwap M K} : Set (Perm (DartIn M K))))
          (DartIn M K)) = 1) ∧
      TauCeti.dartEulerChar (faceOn M K) (intSwap M K) = 2 ∧
      (∀ a b : DartIn M K,
          a.val ∈ bdyDarts M K → b.val ∈ bdyDarts M K → (psi M K).SameCycle a b) := by
    set ρ : Perm T.Dart := M.facePerm
    set α₀ : Perm T.Dart := T.dartSymmPerm
    set α₁ : Perm T.Dart := TauCeti.deleteInvolution α₀ d₀
    set α₂ : Perm T.Dart := TauCeti.deleteInvolution α₁ d₁
    set α₃ : Perm T.Dart := TauCeti.deleteInvolution α₂ d₂
    have hα₀ : Function.Involutive α₀ := T.involutive_dartSymmPerm
    have hα₁ : Function.Involutive α₁ := TauCeti.involutive_deleteInvolution hα₀ d₀
    have hα₂ : Function.Involutive α₂ := TauCeti.involutive_deleteInvolution hα₁ d₁
    have hα₃ : Function.Involutive α₃ := TauCeti.involutive_deleteInvolution hα₂ d₂
    have hPM₀ : IsPlanarMap ρ α₀ := isPlanarMap_facePerm_dartSymm h2
    have hPM₁ : IsPlanarMap ρ α₁ := hPM₀.delete d₀
    have hPM₂ : IsPlanarMap ρ α₂ := hPM₁.delete d₁
    have hPM₃ : IsPlanarMap ρ α₃ := hPM₂.delete d₂
    have hψ₀ : ρ * α₀ = M.rot := by
      have hα₀_sq : T.dartSymmPerm * T.dartSymmPerm = 1 := Equiv.ext T.involutive_dartSymmPerm
      change M.facePerm * T.dartSymmPerm = M.rot
      rw [M.facePerm_def, mul_assoc, hα₀_sq, mul_one]
    -- Extract the 3 disjoint `M.rot`-cycles at `d₀.fst`, `d₁.fst`, `d₂.fst`.
    obtain ⟨L₀, hL₀, hd₀L₀⟩ := exists_isCycleList M.rot d₀
    obtain ⟨L₁, hL₁, hd₁L₁⟩ := exists_isCycleList M.rot d₁
    obtain ⟨L₂, hL₂, hd₂L₂⟩ := exists_isCycleList M.rot d₂
    have hL_fst : ∀ {L : List T.Dart} {x : T.Dart}, IsCycleList M.rot L → x ∈ L →
        ∀ z ∈ L, z.fst = x.fst := by
      intro L x hL hx z hz
      obtain ⟨k, rfl⟩ := (hL.sameCycle_of_mem hx hz).exists_nat_pow_eq
      clear hz
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Perm.mul_apply, M.rot_fst, ih]
    have hd₂s_L₀ : d₂.symm ∈ L₀ :=
      hL₀.mem_of_sameCycle hd₀L₀ (M.sameCycle_of_fst_eq d₀ d₂.symm hsd2.symm)
    have hd₀s_L₁ : d₀.symm ∈ L₁ :=
      hL₁.mem_of_sameCycle hd₁L₁ (M.sameCycle_of_fst_eq d₁ d₀.symm hsd0.symm)
    have hd₁s_L₂ : d₁.symm ∈ L₂ :=
      hL₂.mem_of_sameCycle hd₂L₂ (M.sameCycle_of_fst_eq d₂ d₁.symm hsd1.symm)
    have hd₀_ne_d₂s : d₀ ≠ d₂.symm := fun h ↦ hv12 (by
      have := congrArg (fun d : T.Dart ↦ d.snd) h; simpa [hsd0] using this)
    have hd₁_ne_d₀s : d₁ ≠ d₀.symm := fun h ↦ hv02 (by
      have := congrArg (fun d : T.Dart ↦ d.snd) h; simpa [hsd1] using this.symm)
    have hd₂_ne_d₁s : d₂ ≠ d₁.symm := fun h ↦ hv01 (by
      have := congrArg (fun d : T.Dart ↦ d.snd) h; simpa [hsd2] using this)
    -- Since `M.rot d₂.symm = d₀`, in `L₀` `d₀` immediately follows `d₂.symm`!
    have hsplit_succ : ∀ {L : List T.Dart} {a b : T.Dart}, IsCycleList M.rot L →
        a ∈ L → b ∈ L → a ≠ b → M.rot a = b →
        ∃ A : List T.Dart, IsCycleList M.rot (A ++ [a, b]) ∧ ∀ z, z ∈ A ++ [a, b] ↔ z ∈ L := by
      intro L a b hL ha hb hab hrot
      obtain ⟨P, Q, hPQ, hmem⟩ := hL.exists_split_two hb ha hab.symm
      have hQ : Q = [] := by
        -- In `P ++ [a] ++ Q ++ [b]`, the element after `a` is `M.rot a = b`, which is at the end!
        have hstep := hPQ.step P.length (by simp)
        have hl : (P ++ [a] ++ Q ++ [b])[P.length]'(by simp) = a := by
          simp [List.append_assoc]
        rw [hl, hrot] at hstep
        by_contra hQne
        have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQne
        have hr : (P ++ [a] ++ Q ++ [b])[(P.length + 1) % (P ++ [a] ++ Q ++ [b]).length]'(
            Nat.mod_lt _ (by simp)) = Q[0]'hQpos := by
          have hmod : (P.length + 1) % (P ++ [a] ++ Q ++ [b]).length = P.length + 1 :=
            Nat.mod_eq_of_lt (by simp)
          have hstep1 : (P ++ [a] ++ Q ++ [b])[(P.length + 1) % (P ++ [a] ++ Q ++ [b]).length]'(
              Nat.mod_lt _ (by simp)) =
              (P ++ [a] ++ Q ++ [b])[P.length + 1]'(by simp) := by
            congr 1
          rw [hstep1]
          simp only [List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp)]
          have hsub : P.length + 1 - P.length - 1 = 0 := by omega
          simp only [List.length_cons, List.length_nil, hsub, List.getElem_append_left hQpos]
        rw [hr] at hstep
        have hnod := List.nodup_append.mp (show ((P ++ [a] ++ Q) ++ [b]).Nodup from hPQ.nodup)
        exact hnod.2.2 b (by simp [hstep, List.getElem_mem]) b (by simp) rfl
      subst hQ
      exact ⟨P, by simpa [List.append_assoc] using hPQ, by simpa [List.append_assoc] using hmem⟩
    obtain ⟨A₀, hA₀, hmem₀⟩ := hsplit_succ hL₀ hd₂s_L₀ hd₀L₀ hd₀_ne_d₂s.symm hrot2
    obtain ⟨A₁, hA₁, hmem₁⟩ := hsplit_succ hL₁ hd₀s_L₁ hd₁L₁ hd₁_ne_d₀s.symm hrot0
    obtain ⟨A₂, hA₂, hmem₂⟩ := hsplit_succ hL₂ hd₁s_L₂ hd₂L₂ hd₂_ne_d₁s.symm hrot1
    have hdisj01 : ∀ z, z ∈ A₀ ++ [d₂.symm, d₀] → z ∉ A₁ ++ [d₀.symm, d₁] := by
      intro z h0 h1
      have hf0 := hL_fst hL₀ hd₀L₀ z ((hmem₀ z).mp h0)
      have hf1 := hL_fst hL₁ hd₁L₁ z ((hmem₁ z).mp h1)
      exact hv01 (hf0.symm.trans hf1)
    have hdisj02 : ∀ z, z ∈ A₀ ++ [d₂.symm, d₀] → z ∉ A₂ ++ [d₁.symm, d₂] := by
      intro z h0 h2'
      have hf0 := hL_fst hL₀ hd₀L₀ z ((hmem₀ z).mp h0)
      have hf2 := hL_fst hL₂ hd₂L₂ z ((hmem₂ z).mp h2')
      exact hv02 (hf0.symm.trans hf2)
    have hdisj12 : ∀ z, z ∈ A₁ ++ [d₀.symm, d₁] → z ∉ A₂ ++ [d₁.symm, d₂] := by
      intro z h1 h2'
      have hf1 := hL_fst hL₁ hd₁L₁ z ((hmem₁ z).mp h1)
      have hf2 := hL_fst hL₂ hd₂L₂ z ((hmem₂ z).mp h2')
      exact hv12 (hf1.symm.trans hf2)
    -- Track `α_i` on `d₁, d₂` and `ψ_i = ρ * α_i`:
    have hα₀_d₀ : α₀ d₀ = d₀.symm := rfl
    have hα₁_d₁ : α₁ d₁ = d₁.symm := by
      have hne1 : d₁ ≠ d₀ := fun h ↦ hv01 (congrArg (fun d : T.Dart ↦ d.fst) h).symm
      have hne2 : d₁ ≠ d₀.symm := hd₁_ne_d₀s
      exact TauCeti.deleteInvolution_apply_of_ne hα₀ hne1 hne2
    have hα₂_d₂ : α₂ d₂ = d₂.symm := by
      have hne1 : d₂ ≠ d₁ := fun h ↦ hv12 (congrArg (fun d : T.Dart ↦ d.fst) h).symm
      have hne2 : d₂ ≠ d₁.symm := hd₂_ne_d₁s
      have hne3 : d₂ ≠ d₀ := fun h ↦ hv02 (congrArg (fun d : T.Dart ↦ d.fst) h).symm
      have hne4 : d₂ ≠ d₀.symm := fun h ↦ hv12 (by
        have := congrArg (fun d : T.Dart ↦ d.fst) h; simpa [hsd0] using this.symm)
      rw [TauCeti.deleteInvolution_apply_of_ne hα₁ hne1 (hα₁_d₁ ▸ hne2)]
      exact TauCeti.deleteInvolution_apply_of_ne hα₀ hne3 hne4
    -- Step 1: `ψ₁ = ρ * α₁ = M.rot * swap d₀ d₀.symm` merges `L₀` and `L₁`.
    have hψ₁ : ρ * α₁ = M.rot * Equiv.swap d₀ d₀.symm := by
      rw [mul_deleteInvolution ρ hα₀ d₀, hψ₀]; rfl
    have hnot_sc0 : ¬ (α₀ * ρ).SameCycle d₀ (α₀ d₀) := by
      rw [sameCycle_mul_left_iff_right hα₀, hψ₀, hα₀_d₀]
      intro hsc
      have hmem : d₀.symm ∈ L₀ := hL₀.mem_of_sameCycle hd₀L₀ hsc
      exact hdisj01 d₀.symm ((hmem₀ _).mpr hmem) (by simp)
    have hA₁_rot : IsCycleList M.rot (([d₁] ++ A₁) ++ [d₀.symm]) := by
      have h1 : IsCycleList M.rot ((A₁ ++ [d₀.symm]) ++ [d₁]) := by
        simpa [List.append_assoc] using hA₁
      simpa [List.append_assoc] using h1.rotate
    have hC₁ : IsCycleList (ρ * α₁) ((A₀ ++ [d₂.symm]) ++ [d₀] ++ ([d₁] ++ A₁) ++ [d₀.symm]) := by
      rw [hψ₁]
      have hA₀' : IsCycleList M.rot ((A₀ ++ [d₂.symm]) ++ [d₀]) := by
        simpa [List.append_assoc] using hA₀
      exact hA₀'.merge_mul_swap hA₁_rot (fun z hz0 hz1 ↦
        hdisj01 z (by simpa [List.append_assoc] using hz0)
          (by
            have : z = d₁ ∨ z ∈ A₁ ∨ z = d₀.symm := by simpa [List.append_assoc] using hz1
            rcases this with rfl | h | rfl
            · simp
            · simp [h]
            · simp))
    have hC₁_rot : IsCycleList (ρ * α₁) ((A₁ ++ [d₀.symm] ++ A₀ ++ [d₂.symm, d₀]) ++ [d₁]) := by
      have h1 : IsCycleList (ρ * α₁)
          ((A₀ ++ [d₂.symm, d₀, d₁]) ++ (A₁ ++ [d₀.symm])) := by
        simpa [List.append_assoc] using hC₁
      simpa [List.append_assoc] using h1.rotate
    -- `L₂` is untouched by Step 1!
    have hA₂_1 : IsCycleList (ρ * α₁) (([d₂] ++ A₂) ++ [d₁.symm]) := by
      have hrot2' : IsCycleList M.rot (([d₂] ++ A₂) ++ [d₁.symm]) := by
        have h1 : IsCycleList M.rot ((A₂ ++ [d₁.symm]) ++ [d₂]) := by
          simpa [List.append_assoc] using hA₂
        simpa [List.append_assoc] using h1.rotate
      rw [hψ₁]
      exact hrot2'.mul_swap_of_not_mem
        (fun hm ↦ hdisj02 d₀ (by simp)
          (by simpa [List.append_assoc, or_comm, or_left_comm] using hm))
        (fun hm ↦ hdisj12 d₀.symm (by simp)
          (by simpa [List.append_assoc, or_comm, or_left_comm] using hm))
    -- Step 2: `ψ₂ = ρ * α₂ = (ρ * α₁) * swap d₁ d₁.symm` merges `C₁` and `L₂`.
    have hψ₂ : ρ * α₂ = (ρ * α₁) * Equiv.swap d₁ d₁.symm := by
      rw [mul_deleteInvolution ρ hα₁ d₁, hα₁_d₁]
    have hdisjC₁2 : ∀ z, z ∈ (A₁ ++ [d₀.symm] ++ A₀ ++ [d₂.symm, d₀]) ++ [d₁] →
        z ∉ ([d₂] ++ A₂) ++ [d₁.symm] := by
      intro z h1 h2'
      have h2'' : z ∈ A₂ ++ [d₁.symm, d₂] := by
        simpa [List.append_assoc, or_comm, or_left_comm] using h2'
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with ((((h | h) | h) | h | h) | h)
      · exact hdisj12 z (by simp [h]) h2''
      · exact hdisj12 z (by simp [h]) h2''
      · exact hdisj02 z (by simp [h]) h2''
      · exact hdisj02 z (by simp [h]) h2''
      · exact hdisj02 z (by simp [h]) h2''
      · exact hdisj12 z (by simp [h]) h2''
    have hnot_sc1 : ¬ (α₁ * ρ).SameCycle d₁ (α₁ d₁) := by
      rw [sameCycle_mul_left_iff_right hα₁, hα₁_d₁]
      intro hsc
      have hmem := hC₁_rot.mem_of_sameCycle (by simp) hsc
      exact hdisjC₁2 d₁.symm hmem (by simp)
    have hC₂ : IsCycleList (ρ * α₂)
        ((A₁ ++ [d₀.symm] ++ A₀ ++ [d₂.symm, d₀]) ++ [d₁] ++ ([d₂] ++ A₂) ++ [d₁.symm]) := by
      rw [hψ₂]
      exact hC₁_rot.merge_mul_swap hA₂_1 hdisjC₁2
    -- Rotate `C₂` into `P ++ [d₂.symm] ++ [d₀, d₁] ++ [d₂]`!
    have hC₂_rot : IsCycleList (ρ * α₂)
        ((A₂ ++ [d₁.symm] ++ A₁ ++ [d₀.symm] ++ A₀) ++ [d₂.symm] ++ [d₀, d₁] ++ [d₂]) := by
      have h1 : IsCycleList (ρ * α₂)
          ((A₁ ++ [d₀.symm] ++ A₀ ++ [d₂.symm, d₀, d₁, d₂]) ++ (A₂ ++ [d₁.symm])) := by
        simpa [List.append_assoc] using hC₂
      simpa [List.append_assoc] using h1.rotate
    -- Step 3: `ψ₃ = ρ * α₃ = (ρ * α₂) * swap d₂ d₂.symm` SPLITS `C₂`!
    have hψ₃ : ρ * α₃ = (ρ * α₂) * Equiv.swap d₂ d₂.symm := by
      rw [mul_deleteInvolution ρ hα₂ d₂, hα₂_d₂]
    have hsc2 : (α₂ * ρ).SameCycle d₂ (α₂ d₂) := by
      rw [sameCycle_mul_left_iff_right hα₂, hα₂_d₂]
      exact hC₂_rot.sameCycle_of_mem (by simp) (by simp)
    obtain ⟨hC_bdy, hC_f0⟩ := hC₂_rot.split_mul_swap
    rw [← hψ₃] at hC_bdy hC_f0
    -- Euler characteristic computation: 2 → 2 → 2 → 4, so `numOrbits(ρ, α₃) = 2`!
    have heu0 : TauCeti.dartEulerChar ρ α₀ = 2 := by
      rw [dartEulerChar_eq_two_mul_orbits_of_isPlanarMap hPM₀]
      have heu := M.euler_eq_two
      have h1 : TauCeti.orbitCount (T.dartSymmPerm * M.facePerm) = TauCeti.orbitCount M.rot := by
        rw [M.facePerm_def, TauCeti.orbitCount_mul_comm T.dartSymmPerm (M.rot * T.dartSymmPerm)]
        have hsq : T.dartSymmPerm * T.dartSymmPerm = 1 := Equiv.ext T.involutive_dartSymmPerm
        rw [mul_assoc, hsq, mul_one]
      have h2f : TauCeti.orbitCount M.facePerm = TauCeti.orbitCount (T.dartSymmPerm * M.rot) := by
        rw [M.facePerm_def, TauCeti.orbitCount_mul_comm]
      have hpm : TauCeti.orbitCount M.facePerm + TauCeti.orbitCount T.dartSymmPerm +
          TauCeti.orbitCount (T.dartSymmPerm * M.facePerm) =
          Nat.card T.Dart + 2 * Nat.card (MulAction.orbitRel.Quotient
            (Subgroup.closure ({ρ, α₀} : Set (Perm T.Dart))) T.Dart) := hPM₀.2
      rw [h1, h2f] at hpm
      omega
    have heu1 : TauCeti.dartEulerChar ρ α₁ = 2 := by
      rw [TauCeti.dartEulerChar_delete_of_not_sameCycle_face hnot_sc0, heu0]
    have heu2 : TauCeti.dartEulerChar ρ α₂ = 2 := by
      rw [TauCeti.dartEulerChar_delete_of_not_sameCycle_face hnot_sc1, heu1]
    have heu3 : TauCeti.dartEulerChar ρ α₃ = 4 := by
      have hne : α₂ d₂ ≠ d₂ := by rw [hα₂_d₂]; exact T.dartSymmPerm_ne_self d₂
      rw [TauCeti.dartEulerChar_delete_of_sameCycle_face hne hsc2, heu2]
      norm_num
    have horb3 : Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure ({ρ, α₃} : Set (Perm T.Dart))) T.Dart) = 2 := by
      have := dartEulerChar_eq_two_mul_orbits_of_isPlanarMap hPM₃
      omega
    -- Check `α₃` equals `intSwap` on `DartIn M K` and fixes `d₀, d₁, d₂`!
    have hα₃_apply : ∀ d : T.Dart, α₃ d =
        if faceOf M d = f₀ ∨ faceOf M d.symm = f₀ then d else d.symm := by
      intro d
      have hfold : α₃ = ([d₀, d₁, d₂] : List T.Dart).foldl TauCeti.deleteInvolution α₀ := rfl
      rw [hfold, foldl_deleteInvolution_apply hα₀]
      have hiff : (d ∈ ([d₀, d₁, d₂] : List T.Dart) ∨ α₀ d ∈ ([d₀, d₁, d₂] : List T.Dart)) ↔
          (faceOf M d = f₀ ∨ faceOf M d.symm = f₀) := by
        have hm : ∀ x : T.Dart, x ∈ ([d₀, d₁, d₂] : List T.Dart) ↔ faceOf M x = f₀ := by
          intro x
          rw [← mem_faceDarts_iff M f₀ x, faceDarts_eq_triple htri d₀]
          simp [d₁, d₂]
        change (d ∈ [d₀, d₁, d₂] ∨ d.symm ∈ [d₀, d₁, d₂]) ↔ _
        simp only [hm]
      by_cases hcond : faceOf M d = f₀ ∨ faceOf M d.symm = f₀
      · have hl : d ∈ ([d₀, d₁, d₂] : List T.Dart) ∨ α₀ d ∈ ([d₀, d₁, d₂] : List T.Dart) :=
          hiff.mpr hcond
        simp only [hl, hcond, ↓reduceIte]
      · have hl : ¬ (d ∈ ([d₀, d₁, d₂] : List T.Dart) ∨ α₀ d ∈ ([d₀, d₁, d₂] : List T.Dart)) :=
          fun h ↦ hcond (hiff.mp h)
        simp only [hl, hcond, ↓reduceIte]
        rfl
    -- `S₀ = {d | faceOf M d = f₀}` is a single `<ρ, α₃>`-orbit!
    set G₃ := Subgroup.closure ({ρ, α₃} : Set (Perm T.Dart))
    have hS₀_inv : ∀ g ∈ G₃, ∀ d : T.Dart, faceOf M d = f₀ → faceOf M (g d) = f₀ := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        intro d hd
        rcases hx with rfl | rfl
        · rw [faceOf_facePerm]; exact hd
        · rw [hα₃_apply]; simp only [hd, true_or, ↓reduceIte]
      | one => intro d hd; exact hd
      | mul a b _ _ iha ihb => intro d hd; exact iha _ (ihb _ hd)
      | inv a ha iha =>
        intro d hd
        -- Since `a` preserves the finite set `{d | faceOf M d = f₀}`, so does `a⁻¹`!
        by_contra hne
        have hsub : ∀ x, faceOf M x = f₀ → faceOf M (a x) = f₀ := iha
        have hcard : (faceDarts M f₀).card = ((faceDarts M f₀).image a).card :=
          (Finset.card_image_of_injective _ a.injective).symm
        have hss : (faceDarts M f₀).image a ⊆ faceDarts M f₀ := by
          intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact (mem_faceDarts_iff M f₀ _).mpr (hsub x ((mem_faceDarts_iff M f₀ x).mp hx))
        have heq := Finset.eq_of_subset_of_card_le hss (le_of_eq hcard)
        have hd_mem : d ∈ (faceDarts M f₀).image a := heq.symm ▸ (mem_faceDarts_iff M f₀ d).mpr hd
        obtain ⟨x, hx, hax⟩ := Finset.mem_image.mp hd_mem
        have : a⁻¹ d = x := by rw [← hax]; simp
        exact hne (this ▸ (mem_faceDarts_iff M f₀ x).mp hx)
    -- Every dart in `K` lies in the SAME `<ρ, α₃>`-orbit (since there are only 2 orbits total,
    -- and `S₀` is already 1 orbit, and `K` is nonempty!).
    have hK_orb : ∀ a b : DartIn M K,
        ∃ g : Subgroup.closure ({faceOn M K, intSwap M K} : Set (Perm (DartIn M K))),
          g • a = b := by
      -- First show `G₃` acts transitively on `{d | faceOf M d ∈ K}`.
      have hK_inv : ∀ g ∈ G₃, ∀ d : T.Dart, faceOf M d ∈ K → faceOf M (g d) ∈ K := by
        intro g hg d hd
        rw [Finset.mem_erase] at hd ⊢
        refine ⟨fun heq ↦ hd.1 ?_, Finset.mem_univ _⟩
        have := hS₀_inv g⁻¹ (G₃.inv_mem hg) (g d) heq
        simpa using this
      have htrans_K : ∀ d₁' d₂' : T.Dart, faceOf M d₁' ∈ K → faceOf M d₂' ∈ K →
          ∃ g ∈ G₃, g d₁' = d₂' := by
        intro x y hx hy
        -- In `orbitRel.Quotient G₃ T.Dart` (cardinality 2), `⟦d₀⟧ ≠ ⟦x⟧` and `⟦d₀⟧ ≠ ⟦y⟧`!
        have hne_x : (⟦d₀⟧ : MulAction.orbitRel.Quotient G₃ T.Dart) ≠ ⟦x⟧ := by
          intro hq
          obtain ⟨⟨g, hg⟩, hgd⟩ := Quotient.exact hq
          have : faceOf M d₀ = f₀ := rfl
          have hfx := hS₀_inv g⁻¹ (G₃.inv_mem hg) d₀ this
          have hgx : g x = d₀ := hgd
          have : g⁻¹ d₀ = x := by rw [← hgx]; simp
          rw [this] at hfx
          exact (Finset.mem_erase.mp hx).1 hfx
        have hne_y : (⟦d₀⟧ : MulAction.orbitRel.Quotient G₃ T.Dart) ≠ ⟦y⟧ := by
          intro hq
          obtain ⟨⟨g, hg⟩, hgd⟩ := Quotient.exact hq
          have hfx := hS₀_inv g⁻¹ (G₃.inv_mem hg) d₀ rfl
          have hgy : g y = d₀ := hgd
          have : g⁻¹ d₀ = y := by rw [← hgy]; simp
          rw [this] at hfx
          exact (Finset.mem_erase.mp hy).1 hfx
        -- With `Nat.card Q = 2`, any two elements both `≠ ⟦d₀⟧` must be equal!
        have hq_eq : (⟦x⟧ : MulAction.orbitRel.Quotient G₃ T.Dart) = ⟦y⟧ := by
          by_contra hxy
          let _ : Fintype (MulAction.orbitRel.Quotient G₃ T.Dart) := Fintype.ofFinite _
          have h3 :
              ({⟦d₀⟧, ⟦x⟧, ⟦y⟧} : Finset (MulAction.orbitRel.Quotient G₃ T.Dart)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hne_x, hne_y]),
              Finset.card_pair hxy]
          have hle : ({⟦d₀⟧, ⟦x⟧, ⟦y⟧} : Finset _).card ≤
              Fintype.card (MulAction.orbitRel.Quotient G₃ T.Dart) := Finset.card_le_univ _
          rw [← Nat.card_eq_fintype_card, horb3] at hle
          omega
        obtain ⟨⟨g, hg⟩, hgy⟩ := Quotient.exact hq_eq
        exact ⟨g⁻¹, G₃.inv_mem hg, by have : g y = x := hgy; rw [← this]; simp⟩
      -- Lift any `g ∈ G₃` to `Subgroup.closure {faceOn M K, intSwap M K}`.
      set GK := Subgroup.closure ({faceOn M K, intSwap M K} : Set (Perm (DartIn M K)))
      have hlift : ∀ g ∈ G₃, ∃ gK ∈ GK, ∀ x : DartIn M K, (gK x).val = g x.val := by
        intro g hg
        induction hg using Subgroup.closure_induction with
        | mem s hs =>
          rcases hs with rfl | rfl
          · exact ⟨faceOn M K, Subgroup.subset_closure (by simp), fun x ↦ faceOn_apply_val M K x⟩
          · refine ⟨intSwap M K, Subgroup.subset_closure (by simp), fun x ↦ ?_⟩
            rw [hα₃_apply]
            have hxne : faceOf M x.val ≠ f₀ := (Finset.mem_erase.mp x.property).1
            by_cases hsymm : faceOf M x.val.symm ∈ K
            · have hsymm_ne : faceOf M x.val.symm ≠ f₀ := (Finset.mem_erase.mp hsymm).1
              simp [hxne, hsymm_ne, intSwap_apply_of_int M K x hsymm]
            · have hsymm_eq : faceOf M x.val.symm = f₀ := by
                by_contra hne; exact hsymm (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
              simp [hsymm_eq, intSwap_apply_of_bdy M K x hsymm]
        | one => exact ⟨1, GK.one_mem, fun _ ↦ rfl⟩
        | mul g₁ g₂ _ _ ih₁ ih₂ =>
          rcases ih₁ with ⟨k₁, hk₁, h₁⟩; rcases ih₂ with ⟨k₂, hk₂, h₂⟩
          exact ⟨k₁ * k₂, GK.mul_mem hk₁ hk₂, fun x ↦ by
            change (k₁ (k₂ x)).val = g₁ (g₂ x.val); rw [h₁, h₂]⟩
        | inv g₁ hg₁ ih₁ =>
          rcases ih₁ with ⟨k₁, hk₁, h₁⟩
          refine ⟨k₁⁻¹, GK.inv_mem hk₁, fun x ↦ ?_⟩
          have hx' : (k₁ (k₁⁻¹ x)).val = g₁ (k₁⁻¹ x).val := h₁ (k₁⁻¹ x)
          have hkk : k₁ (k₁⁻¹ x) = x := k₁.apply_symm_apply x
          rw [hkk] at hx'
          exact g₁.injective (by simp [hx'])
      intro a b
      obtain ⟨g, hg, hgab⟩ := htrans_K a.val b.val a.property b.property
      obtain ⟨gK, hgK, hval⟩ := hlift g hg
      exact ⟨⟨gK, hgK⟩, Subtype.ext ((hval a).trans hgab)⟩
    have hdual_conn : Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure ({faceOn M K, intSwap M K} : Set (Perm (DartIn M K)))) (DartIn M K)) =
        1 := by
      have _ : Nonempty (MulAction.orbitRel.Quotient
          (Subgroup.closure ({faceOn M K, intSwap M K} : Set (Perm (DartIn M K)))) (DartIn M K)) :=
        ⟨Quotient.mk _ ⟨d₀.symm, ((mem_bdyDarts_iff M K d₀.symm).mp (by rw [hbdy_eq]; simp)).1⟩⟩
      have _ : Subsingleton (MulAction.orbitRel.Quotient
          (Subgroup.closure ({faceOn M K, intSwap M K} : Set (Perm (DartIn M K)))) (DartIn M K)) :=
        ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun a b ↦ Quotient.sound (by
          obtain ⟨g, hg⟩ := hK_orb b a; exact ⟨g, hg⟩)⟩
      exact Nat.card_unique
    have heuler : TauCeti.dartEulerChar (faceOn M K) (intSwap M K) = 2 := by
      rw [dartEulerChar_eq_two_mul_orbits_of_isPlanarMap (isPlanarMap_faceOn_intSwap h2 K),
        hdual_conn]
      norm_num
    -- Finally, `bdy_sameCycle`: all three darts `d₀.symm, d₁.symm, d₂.symm` lie in `hC_bdy` of
    -- `ρ * α₃`, and on `DartIn M K`, `psi M K` agrees with `ρ * α₃`!
    have hpsi_eq : ∀ a : DartIn M K, (psi M K a).val = (ρ * α₃) a.val := by
      intro a
      rw [Perm.mul_apply, hα₃_apply]
      have hane : faceOf M a.val ≠ f₀ := (Finset.mem_erase.mp a.property).1
      by_cases h : faceOf M a.val.symm ∈ K
      · have hne : faceOf M a.val.symm ≠ f₀ := (Finset.mem_erase.mp h).1
        rw [psi_apply_of_int M K a h]
        have hrot_eq : M.rot a.val = ρ a.val.symm := by
          change M.rot a.val = M.facePerm a.val.symm
          rw [M.facePerm_def, Perm.mul_apply, T.dartSymmPerm_apply, Dart.symm_symm]
        simp [hane, hne, hrot_eq]
      · have heq : faceOf M a.val.symm = f₀ := by
          by_contra hne; exact h (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        rw [psi_apply_of_bdy M K a h]
        simp [heq, ρ]
    have hbdy_sc : ∀ a b : DartIn M K,
        a.val ∈ bdyDarts M K → b.val ∈ bdyDarts M K → (psi M K).SameCycle a b := by
      intro a b ha hb
      have hmemC : ∀ x : T.Dart, x ∈ bdyDarts M K →
          x ∈ (A₂ ++ [d₁.symm] ++ A₁ ++ [d₀.symm] ++ A₀) ++ [d₂.symm] := by
        intro x hx
        rw [hbdy_eq] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp
      have hsc3 : (ρ * α₃).SameCycle a.val b.val :=
        hC_bdy.sameCycle_of_mem (hmemC a.val ha) (hmemC b.val hb)
      obtain ⟨k, hk⟩ := hsc3.exists_nat_pow_eq
      have hpow : ∀ n : ℕ, ((psi M K ^ n) a).val = ((ρ * α₃) ^ n) a.val := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, hpsi_eq, ih]
      exact ⟨(k : ℤ), Subtype.ext (by rw [zpow_natCast, hpow k, hk])⟩
    exact ⟨hdual_conn, heuler, hbdy_sc⟩
  exact
    { faces := K
      nonempty := hK_nonempty
      bdy_nonempty := hbdy_nonempty
      dual_connected := hprops.1
      euler_eq_two := hprops.2.1
      bdy_sameCycle := hprops.2.2
      bdy_fst_inj := hbdy_inj }

theorem Disk.mem_init_faces_iff {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (d₀ : T.Dart)
    (f : Face M) :
    f ∈ (Disk.init h2 htri d₀).faces ↔ f ≠ faceOf M d₀ := by
  unfold Disk.init
  simp

theorem Disk.init_bdyDarts [DecidableEq T.Dart] {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (d₀ : T.Dart) :
    bdyDarts M (Disk.init h2 htri d₀).faces =
      {d₀.symm, (M.facePerm d₀).symm, ((M.facePerm ^ 2) d₀).symm} := by
  classical
  ext d
  simp only [mem_bdyDarts_iff, Disk.mem_init_faces_iff, not_not, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨_, hsymm⟩
    have hmem : d.symm ∈ faceDarts M (faceOf M d₀) := (mem_faceDarts_iff M _ d.symm).mpr hsymm
    rw [faceDarts_eq_triple htri d₀] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · left; exact (Dart.symm_symm d).symm.trans (congrArg Dart.symm h)
    · right; left; exact (Dart.symm_symm d).symm.trans (congrArg Dart.symm h)
    · right; right; exact (Dart.symm_symm d).symm.trans (congrArg Dart.symm h)
  · rintro (rfl | rfl | rfl)
    · exact ⟨faceOf_symm_ne h2 d₀, by simp⟩
    · exact ⟨by rw [← faceOf_facePerm M d₀]; exact faceOf_symm_ne h2 _,
        by simp only [Dart.symm_symm]; exact faceOf_facePerm M d₀⟩
    · exact ⟨by rw [← faceOf_facePerm_pow M d₀ 2]; exact faceOf_symm_ne h2 _,
        by simp only [Dart.symm_symm]; exact faceOf_facePerm_pow M d₀ 2⟩

end DiskInit

end PaperLib.ProductStructure
