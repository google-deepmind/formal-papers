/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.Basic

/-!
# Platonic Solid Graphs and Exact Adjacent-Edge Effective Resistances

Explicit finite simple-graph realizations of the three nontrivial Platonic solids—the octahedron
(`K_{2, 2, 2}` on `Fin 6`), dodecahedron (generalized Petersen graph `G(10, 2)` on `Fin 20`), and
icosahedron (bicapped pentagonal antiprism on `Fin 12`)—together with proofs of connectedness,
regularity, edge-transitivity, and exact adjacent-vertex effective resistances (`5/12 R`,
`19/30 R`, and `11/30 R`) via Foster's first theorem.

## Main declarations

- `SimpleGraph.octahedronGraph`, `SimpleGraph.octahedronGraph_adj`,
  `SimpleGraph.connected_octahedronGraph`, `SimpleGraph.isRegularOfDegree_octahedronGraph`,
  `SimpleGraph.isEdgeTransitive_octahedronGraph`: octahedron graph (`Fin 6`, `4`-regular).
- `SimpleGraph.dodDirAdj`, `SimpleGraph.dodDirAdj_def`, `SimpleGraph.dodDirAdj_eq_true`,
  `SimpleGraph.dodecahedronGraph`, `SimpleGraph.dodecahedronGraph_adj`,
  `SimpleGraph.connected_dodecahedronGraph`, `SimpleGraph.isRegularOfDegree_dodecahedronGraph`,
  `SimpleGraph.isEdgeTransitive_dodecahedronGraph`: dodecahedron graph (`Fin 20`, `3`-regular).
- `SimpleGraph.icoDirAdj`, `SimpleGraph.icoDirAdj_def`, `SimpleGraph.icoDirAdj_eq_true`,
  `SimpleGraph.icosahedronGraph`, `SimpleGraph.icosahedronGraph_adj`,
  `SimpleGraph.connected_icosahedronGraph`, `SimpleGraph.isRegularOfDegree_icosahedronGraph`,
  `SimpleGraph.isEdgeTransitive_icosahedronGraph`: icosahedron graph (`Fin 12`, `5`-regular).
- `SimpleGraph.effectiveResistance_octahedronGraph`,
  `SimpleGraph.effectiveResistance_dodecahedronGraph`,
  `SimpleGraph.effectiveResistance_icosahedronGraph`,
  `SimpleGraph.effectiveResistance_platonic_solids`: exact adjacent-vertex effective resistances.

## References

* Johan Kok, *The Derivative Degree Sequences of Finite Simple Connected Graphs are Parking
  Functions*, arXiv:1409.4163 (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-! ### 1. Automorphism and Connectivity Helpers -/

private lemma adj_iter_of_adj {G : SimpleGraph V} {f : V → V}
    (hm : ∀ u v, G.Adj u v → G.Adj (f u) (f v)) :
    ∀ m u v, G.Adj u v → G.Adj (f^[m] u) (f^[m] v)
  | 0, _, _, h => h
  | m + 1, u, v, h => by
      simpa only [Function.iterate_succ_apply'] using hm _ _ (adj_iter_of_adj hm m u v h)

private def autOfFiniteOrder {G : SimpleGraph V} (f : V → V) (k : ℕ)
    (hiter : ∀ x, f^[k + 1] x = x) (hmap : ∀ u v, G.Adj u v → G.Adj (f u) (f v)) : G ≃g G where
  toFun := f
  invFun := f^[k]
  left_inv x := by simpa only [Function.iterate_succ_apply] using hiter x
  right_inv x := by simpa only [Function.iterate_succ_apply'] using hiter x
  map_rel_iff' {u v} :=
    ⟨fun h ↦ by
      have h' := adj_iter_of_adj hmap k (f u) (f v) h
      rwa [show f^[k] (f u) = u by simpa only [Function.iterate_succ_apply] using hiter u,
        show f^[k] (f v) = v by simpa only [Function.iterate_succ_apply] using hiter v] at h',
     hmap u v⟩

private lemma autOfFiniteOrder_apply {G : SimpleGraph V} (f : V → V) (k : ℕ)
    (hi : ∀ x, f^[k + 1] x = x) (hm : ∀ u v, G.Adj u v → G.Adj (f u) (f v)) (x : V) :
    autOfFiniteOrder f k hi hm x = f x := rfl

private lemma autOfFiniteOrder_symm_apply {G : SimpleGraph V} (f : V → V) (k : ℕ)
    (hi : ∀ x, f^[k + 1] x = x) (hm : ∀ u v, G.Adj u v → G.Adj (f u) (f v)) (x : V) :
    (autOfFiniteOrder f k hi hm).symm x = f^[k] x := rfl

private def autPow {G : SimpleGraph V} (σ : G ≃g G) : ℕ → (G ≃g G)
  | 0 => .refl
  | n + 1 => (autPow σ n).trans σ

private lemma autPow_apply {G : SimpleGraph V} (f : V → V) (k : ℕ)
    (hi : ∀ x, f^[k + 1] x = x) (hm : ∀ u v, G.Adj u v → G.Adj (f u) (f v)) (n : ℕ) (x : V) :
    autPow (autOfFiniteOrder f k hi hm) n x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => change f (autPow _ n x) = _; rw [ih, Function.iterate_succ_apply']

private lemma aut_orbit_pair {G : SimpleGraph V} {f : V → V} {k : ℕ}
    {hi : ∀ x, f^[k + 1] x = x} {hm : ∀ u v, G.Adj u v → G.Adj (f u) (f v)}
    (i : ℕ) {a b u v u₀ v₀ : V} (τ : G ≃g G)
    (hu : f^[i] a = u) (hv : f^[i] b = v) (hτ : s(τ a, τ b) = s(u₀, v₀)) :
    ∃ σ : G ≃g G, s(σ u, σ v) = s(u₀, v₀) :=
  ⟨(autPow (autOfFiniteOrder f k hi hm) i).symm.trans τ, by
    have hsym : ∀ z, (autPow (autOfFiniteOrder f k hi hm) i).symm (f^[i] z) = z := fun z ↦ by
      rw [← autPow_apply f k hi hm i z, RelIso.symm_apply_apply]
    rw [← hu, ← hv, RelIso.trans_apply, RelIso.trans_apply, hsym, hsym, hτ]⟩

private lemma connected_of_parent {G : SimpleGraph V} (r : V) (p : V → V) (d : V → ℕ)
    (h0 : ∀ x, d x = 0 → x = r) (hs : ∀ x, d x ≠ 0 → G.Adj x (p x) ∧ d (p x) < d x) :
    G.Connected := by
  have hr : ∀ n x, d x ≤ n → G.Reachable x r := fun n ↦ by
    induction n with
    | zero => intro x hx; rw [h0 x (Nat.eq_zero_of_le_zero hx)]
    | succ n ih =>
      intro x hx; by_cases hdx : d x = 0
      · rw [h0 x hdx]
      · obtain ⟨hadj, hlt⟩ := hs x hdx
        exact hadj.reachable.trans (ih (p x) (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hx)))
  have : Nonempty V := ⟨r⟩
  exact SimpleGraph.Connected.mk fun u v ↦ (hr (d u) u le_rfl).trans (hr (d v) v le_rfl).symm

private lemma isEdgeTransitive_of_orbit_rep (G : SimpleGraph V) (u₀ v₀ : V)
    (hrep : ∀ u v, G.Adj u v → ∃ σ : G ≃g G, s(σ u, σ v) = s(u₀, v₀)) : G.IsEdgeTransitive :=
  isEdgeTransitive_iff.mpr fun e₁ h₁ e₂ h₂ ↦ by
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    obtain ⟨σ₁, hσ₁⟩ := hrep u₁ v₁ h₁; obtain ⟨σ₂, hσ₂⟩ := hrep u₂ v₂ h₂
    refine ⟨σ₁.trans σ₂.symm, ?_⟩
    change Sym2.map σ₂.symm s(σ₁ u₁, σ₁ v₁) = s(u₂, v₂); rw [hσ₁, ← hσ₂]; simp

/-! ### 2. Octahedron (`Fin 6`, `4`-Regular) -/

/-- The $1$-skeleton of a regular octahedron (`K_{2, 2, 2}` on `Fin 6`, antipodes `u + v = 5`). -/
def octahedronGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ u.val + v.val ≠ 5
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency for `octahedronGraph`. -/
instance instDecidableRelOctahedronGraphAdj : DecidableRel octahedronGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u.val + v.val ≠ 5))

@[simp, grind =]
theorem octahedronGraph_adj (u v : Fin 6) :
    octahedronGraph.Adj u v ↔ u ≠ v ∧ u.val + v.val ≠ 5 := Iff.rfl

/-- `octahedronGraph` is connected. -/
theorem connected_octahedronGraph : octahedronGraph.Connected :=
  connected_of_parent 0 (fun x ↦ if x = 5 then 1 else 0)
    (fun x ↦ if x = 0 then 0 else if x = 5 then 2 else 1) (by decide) (by decide)

/-- `octahedronGraph` is `4`-regular. -/
theorem isRegularOfDegree_octahedronGraph : octahedronGraph.IsRegularOfDegree 4 :=
  show ∀ v : Fin 6, octahedronGraph.degree v = 4 by decide

private def octFlip (a b x : Fin 6) : Fin 6 := if x = a then b else if x = b then a else x

private def octLoFun (a x : Fin 6) : Fin 6 :=
  if a = 5 then octFlip 0 5 x else if a = 4 then octFlip 1 4 x
  else if a = 3 then octFlip 2 3 x else x

private def octCycleFun : Fin 6 → Fin 6
  | 0 => 1 | 1 => 2 | 2 => 0 | 5 => 4 | 4 => 3 | 3 => 5

/-- `octahedronGraph` is edge-transitive. -/
theorem isEdgeTransitive_octahedronGraph : octahedronGraph.IsEdgeTransitive := by
  let s05 : octahedronGraph ≃g octahedronGraph :=
    autOfFiniteOrder (octFlip 0 5) 1 (by decide) (by decide)
  let s14 : octahedronGraph ≃g octahedronGraph :=
    autOfFiniteOrder (octFlip 1 4) 1 (by decide) (by decide)
  let s23 : octahedronGraph ≃g octahedronGraph :=
    autOfFiniteOrder (octFlip 2 3) 1 (by decide) (by decide)
  let cyc : octahedronGraph ≃g octahedronGraph :=
    autOfFiniteOrder octCycleFun 2 (by decide) (by decide)
  let lo (a : Fin 6) : octahedronGraph ≃g octahedronGraph :=
    if a = 5 then s05 else if a = 4 then s14 else if a = 3 then s23 else .refl
  have hlo : ∀ a x : Fin 6, lo a x = octLoFun a x := fun a x ↦ by
    dsimp [lo, octLoFun]; split_ifs <;> rfl
  have htri : ∀ u v : Fin 6, octahedronGraph.Adj u v →
      let a := octLoFun u u; let b := octLoFun u v
      s(octLoFun b a, octLoFun b b) = s(0, 1) ∨ s(octLoFun b a, octLoFun b b) = s(1, 2) ∨
        s(octLoFun b a, octLoFun b b) = s(2, 0) := by decide
  exact isEdgeTransitive_of_orbit_rep octahedronGraph 0 1 fun u v huv ↦ by
    let τ := (lo u).trans (lo (lo u v))
    have hτ : s(τ u, τ v) = s(octLoFun (octLoFun u v) (octLoFun u u),
        octLoFun (octLoFun u v) (octLoFun u v)) := by simp only [τ, RelIso.trans_apply, hlo]
    rcases htri u v huv with h | h | h
    · exact ⟨τ, hτ.trans h⟩
    · refine ⟨τ.trans cyc.symm, ?_⟩
      change Sym2.map cyc.symm s(τ u, τ v) = s(0, 1); rw [hτ, h]
      change s(octCycleFun^[2] 1, octCycleFun^[2] 2) = s(0, 1); decide
    · refine ⟨τ.trans cyc, ?_⟩
      change Sym2.map cyc s(τ u, τ v) = s(0, 1); rw [hτ, h]
      change s(octCycleFun 2, octCycleFun 0) = s(0, 1); decide

/-! ### 3. Dodecahedron (`G(10, 2)` on `Fin 20`, `3`-Regular) -/

/-- Directed adjacency helper for `G(10, 2)` (dodecahedron). -/
def dodDirAdj (a b : Fin 20) : Bool :=
  (a.val < 10 && b.val < 10 && (a.val + 1) % 10 == b.val) ||
  (a.val < 10 && 10 ≤ b.val && a.val + 10 == b.val) ||
  (10 ≤ a.val && 10 ≤ b.val && (a.val - 10 + 2) % 10 == b.val - 10)

theorem dodDirAdj_def (a b : Fin 20) :
    dodDirAdj a b =
      ((a.val < 10 && b.val < 10 && (a.val + 1) % 10 == b.val) ||
       (a.val < 10 && 10 ≤ b.val && a.val + 10 == b.val) ||
       (10 ≤ a.val && 10 ≤ b.val && (a.val - 10 + 2) % 10 == b.val - 10)) := rfl

/-- Explicit arithmetic characterization of `dodDirAdj a b = true`. -/
@[grind =]
theorem dodDirAdj_eq_true (a b : Fin 20) :
    dodDirAdj a b = true ↔
      (a.val < 10 ∧ b.val < 10 ∧ (a.val + 1) % 10 = b.val) ∨
      (a.val < 10 ∧ 10 ≤ b.val ∧ a.val + 10 = b.val) ∨
      (10 ≤ a.val ∧ 10 ≤ b.val ∧ (a.val - 10 + 2) % 10 = b.val - 10) := by
  simp only [dodDirAdj_def, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    and_assoc, or_assoc]

/-- The $1$-skeleton of a regular dodecahedron, realized as `G(10, 2)` on `Fin 20`. -/
def dodecahedronGraph : SimpleGraph (Fin 20) where
  Adj u v := u ≠ v ∧ (dodDirAdj u v = true ∨ dodDirAdj v u = true)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency for `dodecahedronGraph`. -/
instance instDecidableRelDodecahedronGraphAdj : DecidableRel dodecahedronGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (dodDirAdj u v = true ∨ dodDirAdj v u = true)))

@[simp, grind =]
theorem dodecahedronGraph_adj (u v : Fin 20) :
    dodecahedronGraph.Adj u v ↔ u ≠ v ∧ (dodDirAdj u v = true ∨ dodDirAdj v u = true) := Iff.rfl

private def dodRho (u : Fin 20) : Fin 20 :=
  if u.val < 10 then ⟨(u.val + 1) % 10, by omega⟩ else ⟨10 + (u.val - 10 + 1) % 10, by omega⟩

private def dodGamma (u : Fin 20) : Fin 20 := match u.val with
  | 0 => 0 | 5 => 5 | 9 => 1 | 1 => 10 | 10 => 9 | 19 => 2 | 2 => 18 | 18 => 19 | 11 => 12
  | 12 => 8 | 8 => 11 | 17 => 3 | 3 => 16 | 16 => 17 | 13 => 14 | 14 => 7 | 7 => 13 | 15 => 4
  | 4 => 6 | _ => 15

private lemma dod_preserves_adj (f : Fin 20 → Fin 20)
    (h1 : ∀ i : Fin 10,
      dodecahedronGraph.Adj (f ⟨i.val, by omega⟩) (f ⟨(i.val + 1) % 10, by omega⟩))
    (h2 : ∀ i : Fin 10,
      dodecahedronGraph.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 10, by omega⟩))
    (h3 : ∀ i : Fin 10,
      dodecahedronGraph.Adj (f ⟨10 + i.val, by omega⟩) (f ⟨10 + (i.val + 2) % 10, by omega⟩)) :
    ∀ u v, dodecahedronGraph.Adj u v → dodecahedronGraph.Adj (f u) (f v) := by
  have hdir : ∀ u v : Fin 20, dodDirAdj u v = true → dodecahedronGraph.Adj (f u) (f v) := by
    intro u v h
    rw [dodDirAdj_eq_true] at h
    rcases h with ⟨hu, _, huv⟩ | ⟨hu, _, huv⟩ | ⟨hu, hv, huv⟩
    · convert h1 ⟨u.val, hu⟩ using 2; exact Fin.ext huv.symm
    · convert h2 ⟨u.val, hu⟩ using 2; exact Fin.ext huv.symm
    · convert h3 ⟨u.val - 10, by omega⟩ using 2
      · exact Fin.ext (by dsimp; omega)
      · exact Fin.ext (by dsimp; omega)
  exact fun u v huv ↦ huv.2.elim (hdir u v) fun h ↦ (hdir v u h).symm

private lemma dodRho_iter : ∀ i : Fin 10,
    dodRho^[i.val] 0 = ⟨i.val, by omega⟩ ∧ dodRho^[i.val] 1 = ⟨(i.val + 1) % 10, by omega⟩ ∧
    dodRho^[i.val] 10 = ⟨10 + i.val, by omega⟩ ∧
    dodRho^[i.val] 12 = ⟨10 + (i.val + 2) % 10, by omega⟩ := by decide

/-- `dodecahedronGraph` is connected. -/
theorem connected_dodecahedronGraph : dodecahedronGraph.Connected :=
  connected_of_parent 0
    (fun x ↦ if x.val < 10 then ⟨x.val - 1, by omega⟩ else ⟨x.val - 10, by omega⟩)
    (fun x ↦ x.val) (fun x hx ↦ Fin.ext hx) (by decide)

/-- `dodecahedronGraph` is `3`-regular. -/
theorem isRegularOfDegree_dodecahedronGraph : dodecahedronGraph.IsRegularOfDegree 3 :=
  show ∀ v : Fin 20, dodecahedronGraph.degree v = 3 by decide

/-- `dodecahedronGraph` is edge-transitive. -/
theorem isEdgeTransitive_dodecahedronGraph : dodecahedronGraph.IsEdgeTransitive := by
  have hρi : ∀ x, dodRho^[10] x = x := by decide
  have hρm := dod_preserves_adj dodRho (by decide) (by decide) (by decide)
  let ρ : dodecahedronGraph ≃g dodecahedronGraph := autOfFiniteOrder dodRho 9 hρi hρm
  let γ : dodecahedronGraph ≃g dodecahedronGraph :=
    autOfFiniteOrder dodGamma 2 (by decide)
      (dod_preserves_adj dodGamma (by decide) (by decide) (by decide))
  have hdir : ∀ u v : Fin 20, dodDirAdj u v = true →
      ∃ σ : dodecahedronGraph ≃g dodecahedronGraph, s(σ u, σ v) = s(0, 1) := by
    intro u v h
    rw [dodDirAdj_eq_true] at h
    rcases h with ⟨hu, _, huv⟩ | ⟨hu, _, huv⟩ | ⟨hu, hv, huv⟩
    · exact aut_orbit_pair (hi := hρi) (hm := hρm) u.val .refl (dodRho_iter ⟨u.val, hu⟩).1
        ((dodRho_iter ⟨u.val, hu⟩).2.1.trans (Fin.ext huv)) rfl
    · exact aut_orbit_pair (hi := hρi) (hm := hρm) u.val γ.symm (dodRho_iter ⟨u.val, hu⟩).1
        ((dodRho_iter ⟨u.val, hu⟩).2.2.1.trans (Fin.ext (by dsimp; omega)))
        (show s(dodGamma^[2] 0, dodGamma^[2] 10) = s(0, 1) by decide)
    · let i : Fin 10 := ⟨u.val - 10, by omega⟩
      refine aut_orbit_pair (hi := hρi) (hm := hρm) i.val
        (((autPow ρ 8).trans γ).trans (ρ.trans γ.symm))
        ((dodRho_iter i).2.2.1.trans (Fin.ext (by dsimp [i]; omega)))
        ((dodRho_iter i).2.2.2.trans (Fin.ext (by dsimp [i]; omega))) ?_
      simp only [ρ, γ, RelIso.trans_apply, autPow_apply, autOfFiniteOrder_apply,
        autOfFiniteOrder_symm_apply]
      decide
  exact isEdgeTransitive_of_orbit_rep dodecahedronGraph 0 1 fun u v huv ↦
    huv.2.elim (hdir u v) fun h ↦ let ⟨σ, hσ⟩ := hdir v u h; ⟨σ, by rw [Sym2.eq_swap, hσ]⟩

/-! ### 4. Icosahedron (Bicapped Pentagonal Antiprism on `Fin 12`, `5`-Regular) -/

/-- Directed adjacency helper for the bicapped pentagonal antiprism (icosahedron). -/
def icoDirAdj (a b : Fin 12) : Bool :=
  (a.val == 10 && b.val < 5) || (a.val == 11 && 5 ≤ b.val && b.val < 10) ||
  (a.val < 5 && b.val < 5 && (a.val + 1) % 5 == b.val) ||
  (5 ≤ a.val && a.val < 10 && 5 ≤ b.val && b.val < 10 && (a.val - 5 + 1) % 5 == b.val - 5) ||
  (a.val < 5 && 5 ≤ b.val && b.val < 10 && (b.val - 5 == a.val || b.val - 5 == (a.val + 1) % 5))

theorem icoDirAdj_def (a b : Fin 12) :
    icoDirAdj a b =
      ((a.val == 10 && b.val < 5) || (a.val == 11 && 5 ≤ b.val && b.val < 10) ||
       (a.val < 5 && b.val < 5 && (a.val + 1) % 5 == b.val) ||
       (5 ≤ a.val && a.val < 10 && 5 ≤ b.val && b.val < 10 && (a.val - 5 + 1) % 5 == b.val - 5) ||
       (a.val < 5 && 5 ≤ b.val && b.val < 10 &&
         (b.val - 5 == a.val || b.val - 5 == (a.val + 1) % 5))) := rfl

/-- Explicit arithmetic characterization of `icoDirAdj a b = true`. -/
@[grind =]
theorem icoDirAdj_eq_true (a b : Fin 12) :
    icoDirAdj a b = true ↔
      (a.val = 10 ∧ b.val < 5) ∨
      (a.val = 11 ∧ 5 ≤ b.val ∧ b.val < 10) ∨
      (a.val < 5 ∧ b.val < 5 ∧ (a.val + 1) % 5 = b.val) ∨
      (5 ≤ a.val ∧ a.val < 10 ∧ 5 ≤ b.val ∧ b.val < 10 ∧ (a.val - 5 + 1) % 5 = b.val - 5) ∨
      (a.val < 5 ∧ 5 ≤ b.val ∧ b.val < 10 ∧
        (b.val - 5 = a.val ∨ b.val - 5 = (a.val + 1) % 5)) := by
  simp only [icoDirAdj_def, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    and_assoc, or_assoc]

/-- The $1$-skeleton of a regular icosahedron on `Fin 12`. -/
def icosahedronGraph : SimpleGraph (Fin 12) where
  Adj u v := u ≠ v ∧ (icoDirAdj u v = true ∨ icoDirAdj v u = true)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency for `icosahedronGraph`. -/
instance instDecidableRelIcosahedronGraphAdj : DecidableRel icosahedronGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (icoDirAdj u v = true ∨ icoDirAdj v u = true)))

@[simp, grind =]
theorem icosahedronGraph_adj (u v : Fin 12) :
    icosahedronGraph.Adj u v ↔ u ≠ v ∧ (icoDirAdj u v = true ∨ icoDirAdj v u = true) := Iff.rfl

private def icoRho (u : Fin 12) : Fin 12 :=
  if u.val < 5 then ⟨(u.val + 1) % 5, by omega⟩
  else if u.val < 10 then ⟨5 + (u.val - 5 + 1) % 5, by omega⟩ else u

private def icoGamma (u : Fin 12) : Fin 12 := match u.val with
  | 10 => 0 | 0 => 1 | 1 => 10 | 2 => 4 | 4 => 6 | 6 => 2
  | 3 => 5 | 5 => 7 | 7 => 3 | 8 => 9 | 9 => 11 | _ => 8

private lemma icoRho_iter : ∀ i : Fin 5,
    icoRho^[i.val] 10 = 10 ∧ icoRho^[i.val] 11 = 11 ∧
    icoRho^[i.val] 0 = ⟨i.val, by omega⟩ ∧ icoRho^[i.val] 1 = ⟨(i.val + 1) % 5, by omega⟩ ∧
    icoRho^[i.val] 5 = ⟨5 + i.val, by omega⟩ ∧
    icoRho^[i.val] 6 = ⟨5 + (i.val + 1) % 5, by omega⟩ := by decide

/-- `icosahedronGraph` is connected. -/
theorem connected_icosahedronGraph : icosahedronGraph.Connected :=
  connected_of_parent 10
    (fun x ↦ if x.val < 5 then 10 else if x.val < 10 then ⟨x.val - 5, by omega⟩ else 5)
    (fun x ↦ if x = 10 then 0 else if x.val < 5 then 1 else if x.val < 10 then 2 else 3)
    (by decide) (by decide)

/-- `icosahedronGraph` is `5`-regular. -/
theorem isRegularOfDegree_icosahedronGraph : icosahedronGraph.IsRegularOfDegree 5 :=
  show ∀ v : Fin 12, icosahedronGraph.degree v = 5 by decide

/-- `icosahedronGraph` is edge-transitive. -/
theorem isEdgeTransitive_icosahedronGraph : icosahedronGraph.IsEdgeTransitive := by
  have hρi : ∀ x, icoRho^[5] x = x := by decide
  have hρm : ∀ u v, icosahedronGraph.Adj u v → icosahedronGraph.Adj (icoRho u) (icoRho v) := by
    decide
  let ρ : icosahedronGraph ≃g icosahedronGraph := autOfFiniteOrder icoRho 4 hρi hρm
  let γ : icosahedronGraph ≃g icosahedronGraph :=
    autOfFiniteOrder icoGamma 2 (by decide) (by decide)
  have hdir : ∀ u v : Fin 12, icoDirAdj u v = true →
      ∃ σ : icosahedronGraph ≃g icosahedronGraph, s(σ u, σ v) = s(10, 0) := by
    intro u v h
    rw [icoDirAdj_eq_true] at h
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv1, hv2⟩ | ⟨hu, _, huv⟩ |
      ⟨hu1, hu2, hv1, hv2, huv⟩ | ⟨hu, hv1, hv2, huv | huv⟩
    · exact aut_orbit_pair (hi := hρi) (hm := hρm) v.val .refl
        ((icoRho_iter ⟨v.val, hv⟩).1.trans (Fin.ext hu.symm)) (icoRho_iter ⟨v.val, hv⟩).2.2.1 rfl
    · let i : Fin 5 := ⟨v.val - 5, by omega⟩
      refine aut_orbit_pair (hi := hρi) (hm := hρm) i.val
        ((γ.symm.trans (autPow ρ 2)).trans (γ.symm.trans ρ))
        ((icoRho_iter i).2.1.trans (Fin.ext hu.symm))
        ((icoRho_iter i).2.2.2.2.1.trans (Fin.ext (by dsimp [i]; omega))) ?_
      simp only [ρ, γ, RelIso.trans_apply, autPow_apply, autOfFiniteOrder_apply,
        autOfFiniteOrder_symm_apply]
      decide
    · exact aut_orbit_pair (hi := hρi) (hm := hρm) u.val γ.symm (icoRho_iter ⟨u.val, hu⟩).2.2.1
        ((icoRho_iter ⟨u.val, hu⟩).2.2.2.1.trans (Fin.ext huv))
        (show s(icoGamma^[2] 0, icoGamma^[2] 1) = s(10, 0) by decide)
    · let i : Fin 5 := ⟨u.val - 5, by omega⟩
      refine aut_orbit_pair (hi := hρi) (hm := hρm) i.val
        ((γ.symm.trans (autPow ρ 2)).trans γ.symm)
        ((icoRho_iter i).2.2.2.2.1.trans (Fin.ext (by dsimp [i]; omega)))
        ((icoRho_iter i).2.2.2.2.2.trans (Fin.ext (by dsimp [i]; omega))) ?_
      simp only [ρ, γ, RelIso.trans_apply, autPow_apply, autOfFiniteOrder_symm_apply]
      decide
    · refine aut_orbit_pair (hi := hρi) (hm := hρm) u.val
        ((ρ.trans γ.symm).trans (ρ.trans γ.symm)) (icoRho_iter ⟨u.val, hu⟩).2.2.1
        ((icoRho_iter ⟨u.val, hu⟩).2.2.2.2.1.trans (Fin.ext (by dsimp; omega))) ?_
      simp only [ρ, γ, RelIso.trans_apply, autOfFiniteOrder_apply, autOfFiniteOrder_symm_apply]
      decide
    · refine aut_orbit_pair (hi := hρi) (hm := hρm) u.val (γ.symm.trans ρ)
        (icoRho_iter ⟨u.val, hu⟩).2.2.1
        ((icoRho_iter ⟨u.val, hu⟩).2.2.2.2.2.trans (Fin.ext (by dsimp; omega))) ?_
      simp only [ρ, γ, RelIso.trans_apply, autOfFiniteOrder_apply, autOfFiniteOrder_symm_apply]
      decide
  exact isEdgeTransitive_of_orbit_rep icosahedronGraph 10 0 fun u v huv ↦
    huv.2.elim (hdir u v) fun h ↦ let ⟨σ, hσ⟩ := hdir v u h; ⟨σ, by rw [Sym2.eq_swap, hσ]⟩

/-! ### 5. Exact Adjacent-Vertex Effective Resistances -/

/-- Adjacent-vertex effective resistance of an octahedron with edge resistance `R > 0`. -/
theorem effectiveResistance_octahedronGraph {R : ℝ} (hR : 0 < R) {u v : Fin 6}
    (huv : octahedronGraph.Adj u v) :
    octahedronGraph.effectiveResistance R u v = (5 / 12 : ℝ) * R := by
  rw [isEdgeTransitive_octahedronGraph.effectiveResistance_eq_of_isRegularOfDegree
      connected_octahedronGraph isRegularOfDegree_octahedronGraph hR huv]; norm_num

/-- Adjacent-vertex effective resistance of a dodecahedron with edge resistance `R > 0`. -/
theorem effectiveResistance_dodecahedronGraph {R : ℝ} (hR : 0 < R) {u v : Fin 20}
    (huv : dodecahedronGraph.Adj u v) :
    dodecahedronGraph.effectiveResistance R u v = (19 / 30 : ℝ) * R := by
  rw [isEdgeTransitive_dodecahedronGraph.effectiveResistance_eq_of_isRegularOfDegree
      connected_dodecahedronGraph isRegularOfDegree_dodecahedronGraph hR huv]; norm_num

/-- Adjacent-vertex effective resistance of an icosahedron with edge resistance `R > 0`. -/
theorem effectiveResistance_icosahedronGraph {R : ℝ} (hR : 0 < R) {u v : Fin 12}
    (huv : icosahedronGraph.Adj u v) :
    icosahedronGraph.effectiveResistance R u v = (11 / 30 : ℝ) * R := by
  rw [isEdgeTransitive_icosahedronGraph.effectiveResistance_eq_of_isRegularOfDegree
      connected_icosahedronGraph isRegularOfDegree_icosahedronGraph hR huv]; norm_num

/-- **Effective resistance of adjacent vertices in the three nontrivial Platonic solids.** -/
theorem effectiveResistance_platonic_solids {R : ℝ} (hR : 0 < R) :
    (∀ u v : Fin 6, octahedronGraph.Adj u v →
      octahedronGraph.effectiveResistance R u v = (5 / 12 : ℝ) * R) ∧
    (∀ u v : Fin 20, dodecahedronGraph.Adj u v →
      dodecahedronGraph.effectiveResistance R u v = (19 / 30 : ℝ) * R) ∧
    (∀ u v : Fin 12, icosahedronGraph.Adj u v →
      icosahedronGraph.effectiveResistance R u v = (11 / 30 : ℝ) * R) :=
  ⟨fun _ _ huv ↦ effectiveResistance_octahedronGraph hR huv,
   fun _ _ huv ↦ effectiveResistance_dodecahedronGraph hR huv,
   fun _ _ huv ↦ effectiveResistance_icosahedronGraph hR huv⟩

end SimpleGraph

end
