module

public import PaperLib.Combinatorics.DigitalTopology.Basic

/-!
# Digital Topology Homotopy: Homotopies, Contractibility, and Deformation Retractions

Reusable Layer-3 foundations for digital homotopy theory on simple graphs (`SimpleGraph V`):
1. Digital homotopies (`SimpleGraph.DigitalHomotopy`) and strong digital homotopies
   (`SimpleGraph.StrongDigitalHomotopy`) with time/space slices (`atTime`, `atPoint`), basepoint
   fixation (`IsPointed`), strong-product characterization (`toStrongProdDigitalMap`), `refl`,
   `symm`, `trans`, `compLeft`, `compRight`, and `ofOneStep`.
2. Homotopy relations (`DigitalHomotopic`, `StrongDigitalHomotopic`, `PointedDigitalHomotopic`,
   `PointedStrongDigitalHomotopic`), `oneStep_iff_adjOrEq`, homotopy equivalences
   (`IsDigitalHomotopyEquiv`, `IsStrongDigitalHomotopyEquiv`, `IsPointedDigitalHomotopyEquiv`,
   `IsPointedStrongDigitalHomotopyEquiv`), contractibility (`IsDigitalContractible`,
   `IsStrongDigitalContractible`, `IsPointedDigitalContractible`,
   `IsPointedStrongDigitalContractible`) with equivalences to `(⊥ : SimpleGraph Unit)`, and
   deformation retractions (`IsDigitalDeformRetraction`, `IsStrongHtpyDeformRetraction`,
   `IsFixedDeformRetraction`, `IsStrongFixedDeformRetraction`).
3. Witness: `pathGraph_three_contractible_witness` (pointed strong contractibility and fixed
   deformation retraction of `pathGraph 3`).

## Main declarations

- `DigitalHomotopy`, `DigitalHomotopy.atTime`, `DigitalHomotopy.atPoint`,
  `DigitalHomotopy.IsPointed`, `DigitalHomotopy.refl`, `DigitalHomotopy.symm`,
  `DigitalHomotopy.trans`, `DigitalHomotopy.compLeft`, `DigitalHomotopy.compRight`,
  `DigitalHomotopy.ofOneStep`, `StrongDigitalHomotopy`, `StrongDigitalHomotopy.toDigitalHomotopy`,
  `StrongDigitalHomotopy.toStrongProdDigitalMap`, `StrongDigitalHomotopy.IsPointed`,
  `StrongDigitalHomotopy.refl`, `StrongDigitalHomotopy.symm`, `StrongDigitalHomotopy.trans`,
  `StrongDigitalHomotopy.compLeft`, `StrongDigitalHomotopy.compRight`.
- `DigitalHomotopic`, `StrongDigitalHomotopic`, `PointedDigitalHomotopic`,
  `PointedStrongDigitalHomotopic`, `oneStep_iff_adjOrEq`, `IsDigitalHomotopyEquiv`,
  `IsStrongDigitalHomotopyEquiv`, `IsPointedDigitalHomotopyEquiv`,
  `IsPointedStrongDigitalHomotopyEquiv`, `IsDigitalContractible`, `IsStrongDigitalContractible`,
  `IsPointedDigitalContractible`, `IsPointedStrongDigitalContractible`,
  `isDigitalContractible_iff_homotopyEquiv_unit`,
  `isStrongDigitalContractible_iff_strongHomotopyEquiv_unit`,
  `isPointedDigitalContractible_iff_pointedHomotopyEquiv_unit`,
  `isPointedStrongDigitalContractible_iff_pointedStrongHomotopyEquiv_unit`,
  `IsDigitalDeformRetraction`, `IsStrongHtpyDeformRetraction`, `IsFixedDeformRetraction`,
  `IsStrongFixedDeformRetraction`, `pathGraph_three_contractible_witness`.

## References

* Laurence Boxer, *Hyperspaces and Function Graphs in Digital Topology*, arXiv:2108.13310 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Digital Homotopies and Strong Digital Homotopies -/

section Homotopies

variable {U V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

private lemma pathGraph_adjOrEq_iff_abs {n : ℕ} {t₀ t₁ : Fin n} :
    (pathGraph n).AdjOrEq t₀ t₁ ↔ t₀.val ≤ t₁.val + 1 ∧ t₁.val ≤ t₀.val + 1 := by
  rw [adjOrEq_iff, pathGraph_adj]
  constructor
  · rintro ((h | h) | rfl) <;> omega
  · intro ⟨h1, h2⟩; by_cases h : t₀.val = t₁.val
    · exact Or.inr (Fin.ext h)
    · left; omega

/-- A digital homotopy of positive step length `m` from `f` to `g` (`DigitalMap G H`): a map
`V → Fin (m + 1) → W` starting at `f`, ending at `g`, continuous in time and in each slice. -/
structure DigitalHomotopy {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f g : DigitalMap G H) (m : ℕ) where
  /-- Positivity of the step length `m`. -/
  pos : 0 < m
  /-- Underlying time-indexed family of vertex maps. -/
  toFun : V → Fin (m + 1) → W
  /-- Initial slice at `t = 0` equals `f`. -/
  map_zero' : ∀ x : V, toFun x 0 = f x
  /-- Terminal slice at `t = Fin.last m` equals `g`. -/
  map_last' : ∀ x : V, toFun x (Fin.last m) = g x
  /-- Time-continuity along each point `x : V`. -/
  adj_time' : ∀ x : V, ∀ {t₀ t₁ : Fin (m + 1)},
    (pathGraph (m + 1)).Adj t₀ t₁ → H.AdjOrEq (toFun x t₀) (toFun x t₁)
  /-- Space-continuity at each time slice `t`. -/
  adj_space' : ∀ t : Fin (m + 1), ∀ {x₀ x₁ : V},
    G.Adj x₀ x₁ → H.AdjOrEq (toFun x₀ t) (toFun x₁ t)

/-- Function-like coercion for `SimpleGraph.DigitalHomotopy`. -/
instance {f g : DigitalMap G H} {m : ℕ} :
    DFunLike (DigitalHomotopy G H f g m) V (fun _ ↦ Fin (m + 1) → W) where
  coe F := F.toFun
  coe_injective F₁ F₂ h := by cases F₁; cases F₂; congr

namespace DigitalHomotopy
section
variable {f g h : DigitalMap G H} {m m₁ m₂ : ℕ} {x₀ : V} {y₀ : W}

/-- Extensionality for `SimpleGraph.DigitalHomotopy`. -/
@[ext] theorem ext {F₁ F₂ : DigitalHomotopy G H f g m} (ht : ∀ x t, F₁ x t = F₂ x t) :
    F₁ = F₂ := DFunLike.ext F₁ F₂ fun x ↦ funext (ht x)

@[simp] theorem coe_mk (pos : 0 < m) (toFun : V → Fin (m + 1) → W)
    (h0 : ∀ x, toFun x 0 = f x) (hlast : ∀ x, toFun x (Fin.last m) = g x)
    (htime : ∀ x {t₀ t₁ : Fin (m + 1)},
      (pathGraph (m + 1)).Adj t₀ t₁ → H.AdjOrEq (toFun x t₀) (toFun x t₁))
    (hspace : ∀ t {x₀ x₁ : V}, G.Adj x₀ x₁ → H.AdjOrEq (toFun x₀ t) (toFun x₁ t)) :
    ⇑(mk pos toFun h0 hlast @htime @hspace) = toFun := rfl

@[simp] theorem apply_zero (F : DigitalHomotopy G H f g m) (x : V) : F x 0 = f x := F.map_zero' x

@[simp] theorem apply_last (F : DigitalHomotopy G H f g m) (x : V) :
    F x (Fin.last m) = g x := F.map_last' x

/-- Time-adjacent evaluations along a `DigitalHomotopy` are `AdjOrEq` in `H`. -/
theorem adj_time (F : DigitalHomotopy G H f g m) (x : V) {t₀ t₁ : Fin (m + 1)}
    (ht : (pathGraph (m + 1)).Adj t₀ t₁) : H.AdjOrEq (F x t₀) (F x t₁) := F.adj_time' x ht

/-- Space-adjacent evaluations at a fixed time along a `DigitalHomotopy` are `AdjOrEq` in `H`. -/
theorem adj_space (F : DigitalHomotopy G H f g m) (t : Fin (m + 1)) {x₀ x₁ : V}
    (hx : G.Adj x₀ x₁) : H.AdjOrEq (F x₀ t) (F x₁ t) := F.adj_space' t hx

/-- Reflexively space-adjacent evaluations at a fixed time along a `DigitalHomotopy` are
`AdjOrEq`. -/
theorem adj_space_of_adjOrEq (F : DigitalHomotopy G H f g m) (t : Fin (m + 1)) {x₀ x₁ : V}
    (hx : G.AdjOrEq x₀ x₁) : H.AdjOrEq (F x₀ t) (F x₁ t) := by
  rcases adjOrEq_iff.mp hx with hadj | rfl
  · exact F.adj_space t hadj
  · exact adjOrEq_refl H (F x₀ t)

/-- Time slice of `F : DigitalHomotopy G H f g m` at `t` as a `DigitalMap G H`. -/
def atTime (F : DigitalHomotopy G H f g m) (t : Fin (m + 1)) : DigitalMap G H :=
  ⟨fun x ↦ F x t, fun hadj ↦ F.adj_space t hadj⟩

@[simp] theorem atTime_apply (F : DigitalHomotopy G H f g m) (t : Fin (m + 1)) (x : V) :
    F.atTime t x = F x t := rfl

@[simp] theorem atTime_zero (F : DigitalHomotopy G H f g m) : F.atTime 0 = f :=
  DigitalMap.ext fun x ↦ F.apply_zero x

@[simp] theorem atTime_last (F : DigitalHomotopy G H f g m) : F.atTime (Fin.last m) = g :=
  DigitalMap.ext fun x ↦ F.apply_last x

/-- Trajectory of `x : V` under `F : DigitalHomotopy G H f g m` as a `DigitalPath H m`. -/
def atPoint (F : DigitalHomotopy G H f g m) (x : V) : DigitalPath H m (f x) (g x) :=
  ⟨F x, fun hij ↦ F.adj_time x hij, F.apply_zero x, F.apply_last x⟩

@[simp] theorem atPoint_apply (F : DigitalHomotopy G H f g m) (x : V) (t : Fin (m + 1)) :
    F.atPoint x t = F x t := rfl

/-- A `DigitalHomotopy` holds basepoint `x₀ : V` fixed at `y₀ : W` if `F x₀ t = y₀` for all
time indices `t`. -/
def IsPointed (F : DigitalHomotopy G H f g m) (x₀ : V) (y₀ : W) : Prop :=
  ∀ t : Fin (m + 1), F x₀ t = y₀

theorem isPointed_def (F : DigitalHomotopy G H f g m) (x₀ : V) (y₀ : W) :
    F.IsPointed x₀ y₀ = ∀ t : Fin (m + 1), F x₀ t = y₀ := rfl

@[simp, grind =] theorem isPointed_iff {F : DigitalHomotopy G H f g m} :
    F.IsPointed x₀ y₀ ↔ ∀ t : Fin (m + 1), F x₀ t = y₀ := Iff.rfl

theorem IsPointed.map_zero {F : DigitalHomotopy G H f g m} (hp : F.IsPointed x₀ y₀) :
    f x₀ = y₀ := (F.apply_zero x₀).symm.trans (hp 0)

theorem IsPointed.map_last {F : DigitalHomotopy G H f g m} (hp : F.IsPointed x₀ y₀) :
    g x₀ = y₀ := (F.apply_last x₀).symm.trans (hp (Fin.last m))

/-- Constant digital homotopy of step length `1` from `f` to `f`. -/
def refl (f : DigitalMap G H) : DigitalHomotopy G H f f 1 where
  pos := Nat.one_pos; toFun x _ := f x; map_zero' _ := rfl; map_last' _ := rfl
  adj_time' := fun x {_ _} _ ↦ adjOrEq_refl H (f x)
  adj_space' := fun _ {_ _} hx ↦ f.map_adjOrEq hx

@[simp] theorem refl_apply (f : DigitalMap G H) (x : V) (t : Fin 2) : refl f x t = f x := rfl

theorem IsPointed.refl (hf : f x₀ = y₀) : (refl f).IsPointed x₀ y₀ := fun _ ↦ hf

/-- Time-reversal of a `DigitalHomotopy` from `f` to `g`. -/
def symm (F : DigitalHomotopy G H f g m) : DigitalHomotopy G H g f m where
  pos := F.pos; toFun x t := F x t.rev
  map_zero' x := by simp only [Fin.rev_zero, F.apply_last]
  map_last' x := by simp only [Fin.rev_last, F.apply_zero]
  adj_time' := fun x {_ _} ht ↦ by
    simpa only [DigitalPath.reverse_apply, atPoint_apply] using (F.atPoint x).reverse.map_adjOrEq ht
  adj_space' := fun t {_ _} hx ↦ F.adj_space t.rev hx

@[simp] theorem symm_apply (F : DigitalHomotopy G H f g m) (x : V) (t : Fin (m + 1)) :
    F.symm x t = F x t.rev := rfl

@[simp] theorem symm_symm (F : DigitalHomotopy G H f g m) : F.symm.symm = F :=
  ext fun x t ↦ by simp only [symm_apply, Fin.rev_rev]

theorem IsPointed.symm {F : DigitalHomotopy G H f g m} (hp : F.IsPointed x₀ y₀) :
    F.symm.IsPointed x₀ y₀ := fun t ↦ hp t.rev

/-- Concatenation of digital homotopies `F₁` (length `m₁`) and `F₂` (length `m₂`) into a
digital homotopy of length `m₁ + m₂`. -/
def trans (F₁ : DigitalHomotopy G H f g m₁) (F₂ : DigitalHomotopy G H g h m₂) :
    DigitalHomotopy G H f h (m₁ + m₂) where
  pos := Nat.add_pos_left F₁.pos m₂
  toFun x t := ((F₁.atPoint x).concat (F₂.atPoint x)) t
  map_zero' x := ((F₁.atPoint x).concat (F₂.atPoint x)).apply_zero
  map_last' x := ((F₁.atPoint x).concat (F₂.atPoint x)).apply_last
  adj_time' := fun x {_ _} ht ↦ ((F₁.atPoint x).concat (F₂.atPoint x)).map_adjOrEq ht
  adj_space' := fun t {_ _} hx ↦ by
    by_cases ht : t.val ≤ m₁
    · simpa only [DigitalPath.concat_apply_le _ _ ht, atPoint_apply] using
        F₁.adj_space ⟨t.val, Nat.lt_succ_of_le ht⟩ hx
    · have hge : m₁ ≤ t.val := by omega
      simpa only [DigitalPath.concat_apply_ge _ _ hge, atPoint_apply] using
        F₂.adj_space ⟨t.val - m₁, by omega⟩ hx

theorem trans_apply_le (F₁ : DigitalHomotopy G H f g m₁) (F₂ : DigitalHomotopy G H g h m₂)
    (x : V) {t : Fin (m₁ + m₂ + 1)} (ht : t.val ≤ m₁) :
    (F₁.trans F₂) x t = F₁ x ⟨t.val, Nat.lt_succ_of_le ht⟩ :=
  (F₁.atPoint x).concat_apply_le (F₂.atPoint x) ht

theorem trans_apply_ge (F₁ : DigitalHomotopy G H f g m₁) (F₂ : DigitalHomotopy G H g h m₂)
    (x : V) {t : Fin (m₁ + m₂ + 1)} (ht : m₁ ≤ t.val) :
    (F₁.trans F₂) x t = F₂ x ⟨t.val - m₁, by omega⟩ :=
  (F₁.atPoint x).concat_apply_ge (F₂.atPoint x) ht

theorem IsPointed.trans {F₁ : DigitalHomotopy G H f g m₁} {F₂ : DigitalHomotopy G H g h m₂}
    (h₁ : F₁.IsPointed x₀ y₀) (h₂ : F₂.IsPointed x₀ y₀) : (F₁.trans F₂).IsPointed x₀ y₀ := by
  intro t; by_cases ht : t.val ≤ m₁
  · rw [F₁.trans_apply_le F₂ x₀ ht]; exact h₁ _
  · rw [F₁.trans_apply_ge F₂ x₀ (by omega)]; exact h₂ _

/-- Post-composition (left whiskering) of a `DigitalHomotopy` with `k : DigitalMap H K`. -/
def compLeft (F : DigitalHomotopy G H f g m) (k : DigitalMap H K) :
    DigitalHomotopy G K (k.comp f) (k.comp g) m where
  pos := F.pos; toFun x t := k (F x t)
  map_zero' x := by simp only [F.apply_zero, DigitalMap.comp_apply]
  map_last' x := by simp only [F.apply_last, DigitalMap.comp_apply]
  adj_time' := fun x {_ _} ht ↦ k.map_adjOrEq_of_adjOrEq (F.adj_time x ht)
  adj_space' := fun t {_ _} hx ↦ k.map_adjOrEq_of_adjOrEq (F.adj_space t hx)

@[simp] theorem compLeft_apply (F : DigitalHomotopy G H f g m) (k : DigitalMap H K) (x : V)
    (t : Fin (m + 1)) : F.compLeft k x t = k (F x t) := rfl

theorem IsPointed.compLeft {F : DigitalHomotopy G H f g m} (hp : F.IsPointed x₀ y₀)
    (k : DigitalMap H K) : (F.compLeft k).IsPointed x₀ (k y₀) := fun t ↦ congrArg k (hp t)

/-- Pre-composition (right whiskering) of a `DigitalHomotopy` with `j : DigitalMap K G`. -/
def compRight (F : DigitalHomotopy G H f g m) (j : DigitalMap K G) :
    DigitalHomotopy K H (f.comp j) (g.comp j) m where
  pos := F.pos; toFun u t := F (j u) t
  map_zero' u := by simp only [F.apply_zero, DigitalMap.comp_apply]
  map_last' u := by simp only [F.apply_last, DigitalMap.comp_apply]
  adj_time' := fun u {_ _} ht ↦ F.adj_time (j u) ht
  adj_space' := fun t {_ _} hu ↦ F.adj_space_of_adjOrEq t (j.map_adjOrEq hu)

@[simp] theorem compRight_apply (F : DigitalHomotopy G H f g m) (j : DigitalMap K G) (u : U)
    (t : Fin (m + 1)) : F.compRight j u t = F (j u) t := rfl

theorem IsPointed.compRight {F : DigitalHomotopy G H f g m} {j : DigitalMap K G} {u₀ : U}
    (hp : F.IsPointed (j u₀) y₀) : (F.compRight j).IsPointed u₀ y₀ := fun t ↦ hp t

/-- Construct a length-`1` `DigitalHomotopy` from pointwise `AdjOrEq`-related digital maps. -/
def ofOneStep (hstep : ∀ x : V, H.AdjOrEq (f x) (g x)) : DigitalHomotopy G H f g 1 where
  pos := Nat.one_pos; toFun x t := if t = 0 then f x else g x
  map_zero' _ := by simp
  map_last' _ := by simp
  adj_time' := fun x {t₀ t₁} ht ↦ by
    fin_cases t₀ <;> fin_cases t₁
    · exact absurd rfl ((pathGraph 2).ne_of_adj ht)
    · change H.AdjOrEq (if (0 : Fin 2) = 0 then f x else g x)
        (if (1 : Fin 2) = 0 then f x else g x)
      simp only [ite_true, Fin.reduceEq, ite_false]; exact hstep x
    · change H.AdjOrEq (if (1 : Fin 2) = 0 then f x else g x)
        (if (0 : Fin 2) = 0 then f x else g x)
      simp only [Fin.reduceEq, ite_false, ite_true]; exact adjOrEq_symm (hstep x)
    · exact absurd rfl ((pathGraph 2).ne_of_adj ht)
  adj_space' := fun t {_ _} hx ↦ by
    fin_cases t <;> [exact f.map_adjOrEq hx; exact g.map_adjOrEq hx]

@[simp] theorem ofOneStep_apply_zero (hstep : ∀ x : V, H.AdjOrEq (f x) (g x)) (x : V) :
    ofOneStep hstep x 0 = f x := rfl

@[simp] theorem ofOneStep_apply_one (hstep : ∀ x : V, H.AdjOrEq (f x) (g x)) (x : V) :
    ofOneStep hstep x 1 = g x := rfl

theorem IsPointed.ofOneStep {hstep : ∀ x : V, H.AdjOrEq (f x) (g x)}
    (hf : f x₀ = y₀) (hg : g x₀ = y₀) : (ofOneStep hstep).IsPointed x₀ y₀ := by
  intro t; fin_cases t <;> assumption

end
end DigitalHomotopy

/-- A strong digital homotopy of positive step length `m` from `f` to `g` (`DigitalMap G H`):
a map `V → Fin (m + 1) → W` starting at `f`, ending at `g`, and sending simultaneous
`AdjOrEq`-pairs in space and time to `H.AdjOrEq`. -/
structure StrongDigitalHomotopy {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f g : DigitalMap G H) (m : ℕ) where
  /-- Positivity of the step length `m`. -/
  pos : 0 < m
  /-- Underlying time-indexed family of vertex maps. -/
  toFun : V → Fin (m + 1) → W
  /-- Initial slice at `t = 0` equals `f`. -/
  map_zero' : ∀ x : V, toFun x 0 = f x
  /-- Terminal slice at `t = Fin.last m` equals `g`. -/
  map_last' : ∀ x : V, toFun x (Fin.last m) = g x
  /-- Simultaneous `AdjOrEq` in space and time maps to `H.AdjOrEq`. -/
  adj_strong' : ∀ {x₀ x₁ : V} {t₀ t₁ : Fin (m + 1)},
    G.AdjOrEq x₀ x₁ → (pathGraph (m + 1)).AdjOrEq t₀ t₁ → H.AdjOrEq (toFun x₀ t₀) (toFun x₁ t₁)

/-- Function-like coercion for `SimpleGraph.StrongDigitalHomotopy`. -/
instance {f g : DigitalMap G H} {m : ℕ} :
    DFunLike (StrongDigitalHomotopy G H f g m) V (fun _ ↦ Fin (m + 1) → W) where
  coe F := F.toFun
  coe_injective F₁ F₂ h := by cases F₁; cases F₂; congr

namespace StrongDigitalHomotopy
section
variable {f g h : DigitalMap G H} {m m₁ m₂ : ℕ} {x₀ : V} {y₀ : W}

/-- Extensionality for `SimpleGraph.StrongDigitalHomotopy`. -/
@[ext] theorem ext {F₁ F₂ : StrongDigitalHomotopy G H f g m} (ht : ∀ x t, F₁ x t = F₂ x t) :
    F₁ = F₂ := DFunLike.ext F₁ F₂ fun x ↦ funext (ht x)

@[simp] theorem coe_mk (pos : 0 < m) (toFun : V → Fin (m + 1) → W)
    (h0 : ∀ x, toFun x 0 = f x) (hlast : ∀ x, toFun x (Fin.last m) = g x)
    (hstrong : ∀ {x₀ x₁ : V} {t₀ t₁ : Fin (m + 1)},
      G.AdjOrEq x₀ x₁ → (pathGraph (m + 1)).AdjOrEq t₀ t₁ →
        H.AdjOrEq (toFun x₀ t₀) (toFun x₁ t₁)) :
    ⇑(mk pos toFun h0 hlast @hstrong) = toFun := rfl

@[simp] theorem apply_zero (F : StrongDigitalHomotopy G H f g m) (x : V) : F x 0 = f x :=
  F.map_zero' x

@[simp] theorem apply_last (F : StrongDigitalHomotopy G H f g m) (x : V) :
    F x (Fin.last m) = g x := F.map_last' x

/-- Simultaneous `AdjOrEq` in space and time maps to `H.AdjOrEq` under a
`StrongDigitalHomotopy`. -/
theorem adj_strong (F : StrongDigitalHomotopy G H f g m) {x₀ x₁ : V} {t₀ t₁ : Fin (m + 1)}
    (hx : G.AdjOrEq x₀ x₁) (ht : (pathGraph (m + 1)).AdjOrEq t₀ t₁) :
    H.AdjOrEq (F x₀ t₀) (F x₁ t₁) := F.adj_strong' hx ht

/-- Forget a `StrongDigitalHomotopy` to an ordinary `DigitalHomotopy`. -/
def toDigitalHomotopy (F : StrongDigitalHomotopy G H f g m) : DigitalHomotopy G H f g m where
  pos := F.pos; toFun := F; map_zero' := F.apply_zero; map_last' := F.apply_last
  adj_time' := fun x {_ _} ht ↦ F.adj_strong (adjOrEq_refl G x) (adjOrEq_iff.mpr (Or.inl ht))
  adj_space' := fun t {_ _} hx ↦
    F.adj_strong (adjOrEq_iff.mpr (Or.inl hx)) (adjOrEq_refl (pathGraph (m + 1)) t)

@[simp] theorem toDigitalHomotopy_apply (F : StrongDigitalHomotopy G H f g m) (x : V)
    (t : Fin (m + 1)) : F.toDigitalHomotopy x t = F x t := rfl

/-- Time slice of `F : StrongDigitalHomotopy G H f g m` at `t` as a `DigitalMap G H`. -/
def atTime (F : StrongDigitalHomotopy G H f g m) (t : Fin (m + 1)) : DigitalMap G H :=
  F.toDigitalHomotopy.atTime t

@[simp] theorem atTime_apply (F : StrongDigitalHomotopy G H f g m) (t : Fin (m + 1)) (x : V) :
    F.atTime t x = F x t := rfl

@[simp] theorem atTime_zero (F : StrongDigitalHomotopy G H f g m) : F.atTime 0 = f :=
  F.toDigitalHomotopy.atTime_zero

@[simp] theorem atTime_last (F : StrongDigitalHomotopy G H f g m) : F.atTime (Fin.last m) = g :=
  F.toDigitalHomotopy.atTime_last

/-- Trajectory of `x : V` under `F : StrongDigitalHomotopy G H f g m` as a `DigitalPath H m`. -/
def atPoint (F : StrongDigitalHomotopy G H f g m) (x : V) : DigitalPath H m (f x) (g x) :=
  F.toDigitalHomotopy.atPoint x

@[simp] theorem atPoint_apply (F : StrongDigitalHomotopy G H f g m) (x : V) (t : Fin (m + 1)) :
    F.atPoint x t = F x t := rfl

/-- View a `StrongDigitalHomotopy G H f g m` as a `DigitalMap` out of the strong product
`G ⊠ pathGraph (m + 1)`. -/
def toStrongProdDigitalMap (F : StrongDigitalHomotopy G H f g m) :
    DigitalMap (G ⊠ pathGraph (m + 1)) H where
  toFun p := F p.1 p.2
  map_adjOrEq' hpq :=
    let hprod := strongProd_adjOrEq_iff.mp (adjOrEq_iff.mpr (Or.inl hpq))
    F.adj_strong hprod.1 hprod.2

@[simp] theorem toStrongProdDigitalMap_apply (F : StrongDigitalHomotopy G H f g m)
    (p : V × Fin (m + 1)) : F.toStrongProdDigitalMap p = F p.1 p.2 := rfl

/-- A `StrongDigitalHomotopy` holds basepoint `x₀ : V` fixed at `y₀ : W` if `F x₀ t = y₀` for
all time indices `t`. -/
def IsPointed (F : StrongDigitalHomotopy G H f g m) (x₀ : V) (y₀ : W) : Prop :=
  ∀ t : Fin (m + 1), F x₀ t = y₀

theorem isPointed_def (F : StrongDigitalHomotopy G H f g m) (x₀ : V) (y₀ : W) :
    F.IsPointed x₀ y₀ = ∀ t : Fin (m + 1), F x₀ t = y₀ := rfl

@[simp, grind =] theorem isPointed_iff {F : StrongDigitalHomotopy G H f g m} :
    F.IsPointed x₀ y₀ ↔ ∀ t : Fin (m + 1), F x₀ t = y₀ := Iff.rfl

theorem isPointed_toDigitalHomotopy {F : StrongDigitalHomotopy G H f g m} :
    F.toDigitalHomotopy.IsPointed x₀ y₀ ↔ F.IsPointed x₀ y₀ := Iff.rfl

theorem IsPointed.map_zero {F : StrongDigitalHomotopy G H f g m} (hp : F.IsPointed x₀ y₀) :
    f x₀ = y₀ := (F.apply_zero x₀).symm.trans (hp 0)

theorem IsPointed.map_last {F : StrongDigitalHomotopy G H f g m} (hp : F.IsPointed x₀ y₀) :
    g x₀ = y₀ := (F.apply_last x₀).symm.trans (hp (Fin.last m))

/-- Constant strong digital homotopy of step length `1` from `f` to `f`. -/
def refl (f : DigitalMap G H) : StrongDigitalHomotopy G H f f 1 where
  pos := Nat.one_pos; toFun x _ := f x; map_zero' _ := rfl; map_last' _ := rfl
  adj_strong' hx _ := f.map_adjOrEq_of_adjOrEq hx

@[simp] theorem refl_apply (f : DigitalMap G H) (x : V) (t : Fin 2) : refl f x t = f x := rfl

theorem IsPointed.refl (hf : f x₀ = y₀) : (refl f).IsPointed x₀ y₀ := fun _ ↦ hf

/-- Time-reversal of a `StrongDigitalHomotopy` from `f` to `g`. -/
def symm (F : StrongDigitalHomotopy G H f g m) : StrongDigitalHomotopy G H g f m where
  pos := F.pos; toFun x t := F x t.rev
  map_zero' x := by simp only [Fin.rev_zero, F.apply_last]
  map_last' x := by simp only [Fin.rev_last, F.apply_zero]
  adj_strong' hx ht := by
    rw [pathGraph_adjOrEq_iff_abs] at ht
    exact F.adj_strong hx (pathGraph_adjOrEq_iff_abs.mpr (by simp only [Fin.val_rev]; omega))

@[simp] theorem symm_apply (F : StrongDigitalHomotopy G H f g m) (x : V) (t : Fin (m + 1)) :
    F.symm x t = F x t.rev := rfl

@[simp] theorem symm_symm (F : StrongDigitalHomotopy G H f g m) : F.symm.symm = F :=
  ext fun x t ↦ by simp only [symm_apply, Fin.rev_rev]

theorem IsPointed.symm {F : StrongDigitalHomotopy G H f g m} (hp : F.IsPointed x₀ y₀) :
    F.symm.IsPointed x₀ y₀ := fun t ↦ hp t.rev

/-- Concatenation of strong digital homotopies `F₁` (length `m₁`) and `F₂` (length `m₂`) into a
strong digital homotopy of length `m₁ + m₂`. -/
def trans (F₁ : StrongDigitalHomotopy G H f g m₁) (F₂ : StrongDigitalHomotopy G H g h m₂) :
    StrongDigitalHomotopy G H f h (m₁ + m₂) where
  pos := Nat.add_pos_left F₁.pos m₂
  toFun x t := ((F₁.atPoint x).concat (F₂.atPoint x)) t
  map_zero' x := ((F₁.atPoint x).concat (F₂.atPoint x)).apply_zero
  map_last' x := ((F₁.atPoint x).concat (F₂.atPoint x)).apply_last
  adj_strong' {x₀ x₁ t₀ t₁} hx ht := by
    obtain ⟨h01, h10⟩ := pathGraph_adjOrEq_iff_abs.mp ht
    by_cases hle : t₀.val ≤ m₁ ∧ t₁.val ≤ m₁
    · simpa only [DigitalPath.concat_apply_le _ _ hle.1,
        DigitalPath.concat_apply_le _ _ hle.2, atPoint_apply] using
        F₁.adj_strong hx (pathGraph_adjOrEq_iff_abs.mpr ⟨h01, h10⟩)
    · have hge : m₁ ≤ t₀.val ∧ m₁ ≤ t₁.val := by omega
      simpa only [DigitalPath.concat_apply_ge _ _ hge.1,
        DigitalPath.concat_apply_ge _ _ hge.2, atPoint_apply] using
        F₂.adj_strong hx (pathGraph_adjOrEq_iff_abs.mpr ⟨by dsimp; omega, by dsimp; omega⟩)

theorem trans_apply_le (F₁ : StrongDigitalHomotopy G H f g m₁)
    (F₂ : StrongDigitalHomotopy G H g h m₂) (x : V) {t : Fin (m₁ + m₂ + 1)} (ht : t.val ≤ m₁) :
    (F₁.trans F₂) x t = F₁ x ⟨t.val, Nat.lt_succ_of_le ht⟩ :=
  (F₁.atPoint x).concat_apply_le (F₂.atPoint x) ht

theorem trans_apply_ge (F₁ : StrongDigitalHomotopy G H f g m₁)
    (F₂ : StrongDigitalHomotopy G H g h m₂) (x : V) {t : Fin (m₁ + m₂ + 1)} (ht : m₁ ≤ t.val) :
    (F₁.trans F₂) x t = F₂ x ⟨t.val - m₁, by omega⟩ :=
  (F₁.atPoint x).concat_apply_ge (F₂.atPoint x) ht

theorem IsPointed.trans {F₁ : StrongDigitalHomotopy G H f g m₁}
    {F₂ : StrongDigitalHomotopy G H g h m₂} (h₁ : F₁.IsPointed x₀ y₀) (h₂ : F₂.IsPointed x₀ y₀) :
    (F₁.trans F₂).IsPointed x₀ y₀ := by
  intro t; by_cases ht : t.val ≤ m₁
  · rw [F₁.trans_apply_le F₂ x₀ ht]; exact h₁ _
  · rw [F₁.trans_apply_ge F₂ x₀ (by omega)]; exact h₂ _

/-- Post-composition (left whiskering) of a `StrongDigitalHomotopy` with `k : DigitalMap H K`. -/
def compLeft (F : StrongDigitalHomotopy G H f g m) (k : DigitalMap H K) :
    StrongDigitalHomotopy G K (k.comp f) (k.comp g) m where
  pos := F.pos; toFun x t := k (F x t)
  map_zero' x := by simp only [F.apply_zero, DigitalMap.comp_apply]
  map_last' x := by simp only [F.apply_last, DigitalMap.comp_apply]
  adj_strong' hx ht := k.map_adjOrEq_of_adjOrEq (F.adj_strong hx ht)

@[simp] theorem compLeft_apply (F : StrongDigitalHomotopy G H f g m) (k : DigitalMap H K)
    (x : V) (t : Fin (m + 1)) : F.compLeft k x t = k (F x t) := rfl

theorem IsPointed.compLeft {F : StrongDigitalHomotopy G H f g m} (hp : F.IsPointed x₀ y₀)
    (k : DigitalMap H K) : (F.compLeft k).IsPointed x₀ (k y₀) := fun t ↦ congrArg k (hp t)

/-- Pre-composition (right whiskering) of a `StrongDigitalHomotopy` with `j : DigitalMap K G`. -/
def compRight (F : StrongDigitalHomotopy G H f g m) (j : DigitalMap K G) :
    StrongDigitalHomotopy K H (f.comp j) (g.comp j) m where
  pos := F.pos; toFun u t := F (j u) t
  map_zero' u := by simp only [F.apply_zero, DigitalMap.comp_apply]
  map_last' u := by simp only [F.apply_last, DigitalMap.comp_apply]
  adj_strong' hu ht := F.adj_strong (j.map_adjOrEq_of_adjOrEq hu) ht

@[simp] theorem compRight_apply (F : StrongDigitalHomotopy G H f g m) (j : DigitalMap K G)
    (u : U) (t : Fin (m + 1)) : F.compRight j u t = F (j u) t := rfl

theorem IsPointed.compRight {F : StrongDigitalHomotopy G H f g m} {j : DigitalMap K G} {u₀ : U}
    (hp : F.IsPointed (j u₀) y₀) : (F.compRight j).IsPointed u₀ y₀ := fun t ↦ hp t

end
end StrongDigitalHomotopy

end Homotopies

/-! ### 2. Homotopy Relations, Equivalences, Contractibility, and Deformation Retractions -/

section HomotopyRelations

variable {U V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
  {x₀ : V} {y₀ : W} {f g h : DigitalMap G H}

/-- Two digital maps `f, g : DigitalMap G H` are *digitally homotopic* if there exists a
`DigitalHomotopy` of some positive step length between them. -/
def DigitalHomotopic {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f g : DigitalMap G H) : Prop := ∃ m : ℕ, Nonempty (DigitalHomotopy G H f g m)

theorem digitalHomotopic_def (f g : DigitalMap G H) :
    DigitalHomotopic f g = ∃ m : ℕ, Nonempty (DigitalHomotopy G H f g m) := rfl

@[grind =] theorem digitalHomotopic_iff :
    DigitalHomotopic f g ↔ ∃ m : ℕ, Nonempty (DigitalHomotopy G H f g m) := Iff.rfl

@[refl] theorem DigitalHomotopic.refl (f : DigitalMap G H) : DigitalHomotopic f f :=
  ⟨1, ⟨DigitalHomotopy.refl f⟩⟩

@[symm] theorem DigitalHomotopic.symm (hp : DigitalHomotopic f g) : DigitalHomotopic g f :=
  let ⟨m, ⟨F⟩⟩ := hp; ⟨m, ⟨F.symm⟩⟩

@[trans] theorem DigitalHomotopic.trans (h₁ : DigitalHomotopic f g) (h₂ : DigitalHomotopic g h) :
    DigitalHomotopic f h :=
  let ⟨m₁, ⟨F₁⟩⟩ := h₁; let ⟨m₂, ⟨F₂⟩⟩ := h₂; ⟨m₁ + m₂, ⟨F₁.trans F₂⟩⟩

/-- `DigitalHomotopic` is an equivalence relation on `DigitalMap G H`. -/
theorem equivalence_digitalHomotopic (G : SimpleGraph V) (H : SimpleGraph W) :
    Equivalence (DigitalHomotopic (G := G) (H := H)) :=
  ⟨DigitalHomotopic.refl, fun hp ↦ hp.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem DigitalHomotopic.compLeft (hp : DigitalHomotopic f g) (k : DigitalMap H K) :
    DigitalHomotopic (k.comp f) (k.comp g) := let ⟨m, ⟨F⟩⟩ := hp; ⟨m, ⟨F.compLeft k⟩⟩

theorem DigitalHomotopic.compRight (hp : DigitalHomotopic f g) (j : DigitalMap K G) :
    DigitalHomotopic (f.comp j) (g.comp j) := let ⟨m, ⟨F⟩⟩ := hp; ⟨m, ⟨F.compRight j⟩⟩

theorem DigitalHomotopic.comp {g₀ g₁ : DigitalMap H K} {f₀ f₁ : DigitalMap G H}
    (hg : DigitalHomotopic g₀ g₁) (hf : DigitalHomotopic f₀ f₁) :
    DigitalHomotopic (g₀.comp f₀) (g₁.comp f₁) := (hg.compRight f₀).trans (hf.compLeft g₁)

/-- Two digital maps `f, g : DigitalMap G H` are *strongly digitally homotopic* if there exists a
`StrongDigitalHomotopy` of some positive step length between them. -/
def StrongDigitalHomotopic {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f g : DigitalMap G H) : Prop := ∃ m : ℕ, Nonempty (StrongDigitalHomotopy G H f g m)

theorem strongDigitalHomotopic_def (f g : DigitalMap G H) :
    StrongDigitalHomotopic f g = ∃ m : ℕ, Nonempty (StrongDigitalHomotopy G H f g m) := rfl

@[grind =] theorem strongDigitalHomotopic_iff :
    StrongDigitalHomotopic f g ↔ ∃ m : ℕ, Nonempty (StrongDigitalHomotopy G H f g m) := Iff.rfl

@[refl] theorem StrongDigitalHomotopic.refl (f : DigitalMap G H) : StrongDigitalHomotopic f f :=
  ⟨1, ⟨StrongDigitalHomotopy.refl f⟩⟩

@[symm] theorem StrongDigitalHomotopic.symm (hp : StrongDigitalHomotopic f g) :
    StrongDigitalHomotopic g f := let ⟨m, ⟨F⟩⟩ := hp; ⟨m, ⟨F.symm⟩⟩

@[trans] theorem StrongDigitalHomotopic.trans (h₁ : StrongDigitalHomotopic f g)
    (h₂ : StrongDigitalHomotopic g h) : StrongDigitalHomotopic f h :=
  let ⟨m₁, ⟨F₁⟩⟩ := h₁; let ⟨m₂, ⟨F₂⟩⟩ := h₂; ⟨m₁ + m₂, ⟨F₁.trans F₂⟩⟩

/-- `StrongDigitalHomotopic` is an equivalence relation on `DigitalMap G H`. -/
theorem equivalence_strongDigitalHomotopic (G : SimpleGraph V) (H : SimpleGraph W) :
    Equivalence (StrongDigitalHomotopic (G := G) (H := H)) :=
  ⟨StrongDigitalHomotopic.refl, fun hp ↦ hp.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem StrongDigitalHomotopic.compLeft (hp : StrongDigitalHomotopic f g) (k : DigitalMap H K) :
    StrongDigitalHomotopic (k.comp f) (k.comp g) := let ⟨m, ⟨F⟩⟩ := hp; ⟨m, ⟨F.compLeft k⟩⟩

theorem StrongDigitalHomotopic.compRight (hp : StrongDigitalHomotopic f g) (j : DigitalMap K G) :
    StrongDigitalHomotopic (f.comp j) (g.comp j) := let ⟨m, ⟨F⟩⟩ := hp; ⟨m, ⟨F.compRight j⟩⟩

theorem StrongDigitalHomotopic.comp {g₀ g₁ : DigitalMap H K} {f₀ f₁ : DigitalMap G H}
    (hg : StrongDigitalHomotopic g₀ g₁) (hf : StrongDigitalHomotopic f₀ f₁) :
    StrongDigitalHomotopic (g₀.comp f₀) (g₁.comp f₁) := (hg.compRight f₀).trans (hf.compLeft g₁)

/-- Two digital maps `f, g : DigitalMap G H` are *pointed digitally homotopic* relative to
`(x₀, y₀)` if there exists a `DigitalHomotopy` between them holding `x₀` fixed at `y₀`. -/
def PointedDigitalHomotopic {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (x₀ : V) (y₀ : W) (f g : DigitalMap G H) : Prop :=
  ∃ m : ℕ, ∃ F : DigitalHomotopy G H f g m, F.IsPointed x₀ y₀

theorem pointedDigitalHomotopic_def (x₀ : V) (y₀ : W) (f g : DigitalMap G H) :
    PointedDigitalHomotopic x₀ y₀ f g =
      ∃ m : ℕ, ∃ F : DigitalHomotopy G H f g m, F.IsPointed x₀ y₀ := rfl

@[grind =] theorem pointedDigitalHomotopic_iff :
    PointedDigitalHomotopic x₀ y₀ f g ↔
      ∃ m : ℕ, ∃ F : DigitalHomotopy G H f g m, F.IsPointed x₀ y₀ := Iff.rfl

theorem PointedDigitalHomotopic.map_basepoint_fst (hp : PointedDigitalHomotopic x₀ y₀ f g) :
    f x₀ = y₀ := let ⟨_, _, hF⟩ := hp; hF.map_zero

theorem PointedDigitalHomotopic.map_basepoint_snd (hp : PointedDigitalHomotopic x₀ y₀ f g) :
    g x₀ = y₀ := let ⟨_, _, hF⟩ := hp; hF.map_last

theorem PointedDigitalHomotopic.refl (hf : f x₀ = y₀) : PointedDigitalHomotopic x₀ y₀ f f :=
  ⟨1, DigitalHomotopy.refl f, DigitalHomotopy.IsPointed.refl hf⟩

@[symm] theorem PointedDigitalHomotopic.symm (hp : PointedDigitalHomotopic x₀ y₀ f g) :
    PointedDigitalHomotopic x₀ y₀ g f := let ⟨m, F, hF⟩ := hp; ⟨m, F.symm, hF.symm⟩

@[trans] theorem PointedDigitalHomotopic.trans (h₁ : PointedDigitalHomotopic x₀ y₀ f g)
    (h₂ : PointedDigitalHomotopic x₀ y₀ g h) : PointedDigitalHomotopic x₀ y₀ f h :=
  let ⟨m₁, F₁, hF₁⟩ := h₁; let ⟨m₂, F₂, hF₂⟩ := h₂; ⟨m₁ + m₂, F₁.trans F₂, hF₁.trans hF₂⟩

theorem PointedDigitalHomotopic.compLeft (hp : PointedDigitalHomotopic x₀ y₀ f g)
    (k : DigitalMap H K) : PointedDigitalHomotopic x₀ (k y₀) (k.comp f) (k.comp g) :=
  let ⟨m, F, hF⟩ := hp; ⟨m, F.compLeft k, hF.compLeft k⟩

theorem PointedDigitalHomotopic.compRight {u₀ : U} (hp : PointedDigitalHomotopic x₀ y₀ f g)
    {j : DigitalMap K G} (hj : j u₀ = x₀) :
    PointedDigitalHomotopic u₀ y₀ (f.comp j) (g.comp j) :=
  let ⟨m, F, hF⟩ := hp; ⟨m, F.compRight j, (hj ▸ hF).compRight⟩

theorem PointedDigitalHomotopic.comp {z₀ : U} {g₀ g₁ : DigitalMap H K} {f₀ f₁ : DigitalMap G H}
    (hg : PointedDigitalHomotopic y₀ z₀ g₀ g₁) (hf : PointedDigitalHomotopic x₀ y₀ f₀ f₁) :
    PointedDigitalHomotopic x₀ z₀ (g₀.comp f₀) (g₁.comp f₁) :=
  (hg.compRight hf.map_basepoint_fst).trans (hg.map_basepoint_snd ▸ hf.compLeft g₁)

/-- Two digital maps `f, g : DigitalMap G H` are *pointed strongly digitally homotopic* relative
to `(x₀, y₀)` if there exists a `StrongDigitalHomotopy` between them holding `x₀` fixed at `y₀`.
-/
def PointedStrongDigitalHomotopic {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (x₀ : V) (y₀ : W) (f g : DigitalMap G H) : Prop :=
  ∃ m : ℕ, ∃ F : StrongDigitalHomotopy G H f g m, F.IsPointed x₀ y₀

theorem pointedStrongDigitalHomotopic_def (x₀ : V) (y₀ : W) (f g : DigitalMap G H) :
    PointedStrongDigitalHomotopic x₀ y₀ f g =
      ∃ m : ℕ, ∃ F : StrongDigitalHomotopy G H f g m, F.IsPointed x₀ y₀ := rfl

@[grind =] theorem pointedStrongDigitalHomotopic_iff :
    PointedStrongDigitalHomotopic x₀ y₀ f g ↔
      ∃ m : ℕ, ∃ F : StrongDigitalHomotopy G H f g m, F.IsPointed x₀ y₀ := Iff.rfl

theorem PointedStrongDigitalHomotopic.map_basepoint_fst
    (hp : PointedStrongDigitalHomotopic x₀ y₀ f g) : f x₀ = y₀ := let ⟨_, _, hF⟩ := hp; hF.map_zero

theorem PointedStrongDigitalHomotopic.map_basepoint_snd
    (hp : PointedStrongDigitalHomotopic x₀ y₀ f g) : g x₀ = y₀ := let ⟨_, _, hF⟩ := hp; hF.map_last

theorem PointedStrongDigitalHomotopic.refl (hf : f x₀ = y₀) :
    PointedStrongDigitalHomotopic x₀ y₀ f f :=
  ⟨1, StrongDigitalHomotopy.refl f, StrongDigitalHomotopy.IsPointed.refl hf⟩

@[symm] theorem PointedStrongDigitalHomotopic.symm
    (hp : PointedStrongDigitalHomotopic x₀ y₀ f g) : PointedStrongDigitalHomotopic x₀ y₀ g f :=
  let ⟨m, F, hF⟩ := hp; ⟨m, F.symm, hF.symm⟩

@[trans] theorem PointedStrongDigitalHomotopic.trans
    (h₁ : PointedStrongDigitalHomotopic x₀ y₀ f g)
    (h₂ : PointedStrongDigitalHomotopic x₀ y₀ g h) : PointedStrongDigitalHomotopic x₀ y₀ f h :=
  let ⟨m₁, F₁, hF₁⟩ := h₁; let ⟨m₂, F₂, hF₂⟩ := h₂; ⟨m₁ + m₂, F₁.trans F₂, hF₁.trans hF₂⟩

theorem PointedStrongDigitalHomotopic.compLeft (hp : PointedStrongDigitalHomotopic x₀ y₀ f g)
    (k : DigitalMap H K) : PointedStrongDigitalHomotopic x₀ (k y₀) (k.comp f) (k.comp g) :=
  let ⟨m, F, hF⟩ := hp; ⟨m, F.compLeft k, hF.compLeft k⟩

theorem PointedStrongDigitalHomotopic.compRight {u₀ : U}
    (hp : PointedStrongDigitalHomotopic x₀ y₀ f g) {j : DigitalMap K G} (hj : j u₀ = x₀) :
    PointedStrongDigitalHomotopic u₀ y₀ (f.comp j) (g.comp j) :=
  let ⟨m, F, hF⟩ := hp; ⟨m, F.compRight j, (hj ▸ hF).compRight⟩

theorem PointedStrongDigitalHomotopic.comp {z₀ : U} {g₀ g₁ : DigitalMap H K}
    {f₀ f₁ : DigitalMap G H} (hg : PointedStrongDigitalHomotopic y₀ z₀ g₀ g₁)
    (hf : PointedStrongDigitalHomotopic x₀ y₀ f₀ f₁) :
    PointedStrongDigitalHomotopic x₀ z₀ (g₀.comp f₀) (g₁.comp f₁) :=
  (hg.compRight hf.map_basepoint_fst).trans (hg.map_basepoint_snd ▸ hf.compLeft g₁)

theorem StrongDigitalHomotopic.digitalHomotopic (hp : StrongDigitalHomotopic f g) :
    DigitalHomotopic f g := let ⟨m, ⟨F⟩⟩ := hp; ⟨m, ⟨F.toDigitalHomotopy⟩⟩

theorem PointedStrongDigitalHomotopic.pointedDigitalHomotopic
    (hp : PointedStrongDigitalHomotopic x₀ y₀ f g) : PointedDigitalHomotopic x₀ y₀ f g :=
  let ⟨m, F, hF⟩ := hp; ⟨m, F.toDigitalHomotopy, hF⟩

theorem PointedDigitalHomotopic.digitalHomotopic (hp : PointedDigitalHomotopic x₀ y₀ f g) :
    DigitalHomotopic f g := let ⟨m, F, _⟩ := hp; ⟨m, ⟨F⟩⟩

theorem PointedStrongDigitalHomotopic.strongDigitalHomotopic
    (hp : PointedStrongDigitalHomotopic x₀ y₀ f g) : StrongDigitalHomotopic f g :=
  let ⟨m, F, _⟩ := hp; ⟨m, ⟨F⟩⟩

/-- A `1`-step digital homotopy between `f` and `g` exists if and only if `f x` and `g x` are
`AdjOrEq` in `H` for every `x : V`. -/
theorem oneStep_iff_adjOrEq :
    Nonempty (DigitalHomotopy G H f g 1) ↔ ∀ x : V, H.AdjOrEq (f x) (g x) := by
  constructor
  · rintro ⟨F⟩ x
    have h01 : (pathGraph 2).Adj 0 (Fin.last 1) := by decide
    simpa only [DigitalHomotopy.apply_zero, DigitalHomotopy.apply_last] using F.adj_time x h01
  · exact fun hp ↦ ⟨DigitalHomotopy.ofOneStep hp⟩

/-- Pointwise `AdjOrEq`-related digital maps are digitally homotopic. -/
theorem DigitalHomotopic.of_adjOrEq (hp : ∀ x : V, H.AdjOrEq (f x) (g x)) :
    DigitalHomotopic f g := ⟨1, oneStep_iff_adjOrEq.mpr hp⟩

end HomotopyRelations

section HomotopyEquiv

variable {U V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
  {x₀ : V} {y₀ : W} {z₀ : U}

/-- Two simple graphs `G` and `H` are *digitally homotopy equivalent* if there exist digital maps
`f : DigitalMap G H` and `g : DigitalMap H G` with `g.comp f` homotopic to `id G` and
`f.comp g` homotopic to `id H`. -/
def IsDigitalHomotopyEquiv {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ (f : DigitalMap G H) (g : DigitalMap H G),
    DigitalHomotopic (g.comp f) (DigitalMap.id G) ∧ DigitalHomotopic (f.comp g) (DigitalMap.id H)

theorem isDigitalHomotopyEquiv_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsDigitalHomotopyEquiv H = ∃ (f : DigitalMap G H) (g : DigitalMap H G),
      DigitalHomotopic (g.comp f) (DigitalMap.id G) ∧
      DigitalHomotopic (f.comp g) (DigitalMap.id H) := rfl

@[grind =] theorem isDigitalHomotopyEquiv_iff :
    G.IsDigitalHomotopyEquiv H ↔ ∃ (f : DigitalMap G H) (g : DigitalMap H G),
      DigitalHomotopic (g.comp f) (DigitalMap.id G) ∧
      DigitalHomotopic (f.comp g) (DigitalMap.id H) := Iff.rfl

@[refl] theorem IsDigitalHomotopyEquiv.refl (G : SimpleGraph V) : G.IsDigitalHomotopyEquiv G :=
  ⟨DigitalMap.id G, DigitalMap.id G, DigitalHomotopic.refl _, DigitalHomotopic.refl _⟩

@[symm] theorem IsDigitalHomotopyEquiv.symm (h : G.IsDigitalHomotopyEquiv H) :
    H.IsDigitalHomotopyEquiv G := let ⟨f, g, hL, hR⟩ := h; ⟨g, f, hR, hL⟩

@[trans] theorem IsDigitalHomotopyEquiv.trans (h₁ : G.IsDigitalHomotopyEquiv H)
    (h₂ : H.IsDigitalHomotopyEquiv K) : G.IsDigitalHomotopyEquiv K :=
  let ⟨f₁, g₁, hL₁, hR₁⟩ := h₁; let ⟨f₂, g₂, hL₂, hR₂⟩ := h₂
  ⟨f₂.comp f₁, g₁.comp g₂, ((hL₂.compLeft g₁).compRight f₁).trans hL₁,
    ((hR₁.compLeft f₂).compRight g₂).trans hR₂⟩

/-- Every graph isomorphism induces a digital homotopy equivalence. -/
theorem Iso.isDigitalHomotopyEquiv (e : G ≃g H) : G.IsDigitalHomotopyEquiv H :=
  ⟨e.toDigitalMap, e.symm.toDigitalMap,
    by rw [show e.symm.toDigitalMap.comp e.toDigitalMap = DigitalMap.id G from
      DigitalMap.ext fun x ↦ e.symm_apply_apply x],
    by rw [show e.toDigitalMap.comp e.symm.toDigitalMap = DigitalMap.id H from
      DigitalMap.ext fun y ↦ e.apply_symm_apply y]⟩

/-- Two simple graphs `G` and `H` are *strongly digitally homotopy equivalent* if there exist
digital maps `f : DigitalMap G H` and `g : DigitalMap H G` with `g.comp f` strongly homotopic to
`id G` and `f.comp g` strongly homotopic to `id H`. -/
def IsStrongDigitalHomotopyEquiv {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ (f : DigitalMap G H) (g : DigitalMap H G),
    StrongDigitalHomotopic (g.comp f) (DigitalMap.id G) ∧
    StrongDigitalHomotopic (f.comp g) (DigitalMap.id H)

theorem isStrongDigitalHomotopyEquiv_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsStrongDigitalHomotopyEquiv H = ∃ (f : DigitalMap G H) (g : DigitalMap H G),
      StrongDigitalHomotopic (g.comp f) (DigitalMap.id G) ∧
      StrongDigitalHomotopic (f.comp g) (DigitalMap.id H) := rfl

@[grind =] theorem isStrongDigitalHomotopyEquiv_iff :
    G.IsStrongDigitalHomotopyEquiv H ↔ ∃ (f : DigitalMap G H) (g : DigitalMap H G),
      StrongDigitalHomotopic (g.comp f) (DigitalMap.id G) ∧
      StrongDigitalHomotopic (f.comp g) (DigitalMap.id H) := Iff.rfl

@[refl] theorem IsStrongDigitalHomotopyEquiv.refl (G : SimpleGraph V) :
    G.IsStrongDigitalHomotopyEquiv G :=
  ⟨DigitalMap.id G, DigitalMap.id G, StrongDigitalHomotopic.refl _, StrongDigitalHomotopic.refl _⟩

@[symm] theorem IsStrongDigitalHomotopyEquiv.symm (h : G.IsStrongDigitalHomotopyEquiv H) :
    H.IsStrongDigitalHomotopyEquiv G := let ⟨f, g, hL, hR⟩ := h; ⟨g, f, hR, hL⟩

@[trans] theorem IsStrongDigitalHomotopyEquiv.trans (h₁ : G.IsStrongDigitalHomotopyEquiv H)
    (h₂ : H.IsStrongDigitalHomotopyEquiv K) : G.IsStrongDigitalHomotopyEquiv K :=
  let ⟨f₁, g₁, hL₁, hR₁⟩ := h₁; let ⟨f₂, g₂, hL₂, hR₂⟩ := h₂
  ⟨f₂.comp f₁, g₁.comp g₂, ((hL₂.compLeft g₁).compRight f₁).trans hL₁,
    ((hR₁.compLeft f₂).compRight g₂).trans hR₂⟩

theorem IsStrongDigitalHomotopyEquiv.isDigitalHomotopyEquiv
    (h : G.IsStrongDigitalHomotopyEquiv H) : G.IsDigitalHomotopyEquiv H :=
  let ⟨f, g, hL, hR⟩ := h; ⟨f, g, hL.digitalHomotopic, hR.digitalHomotopic⟩

/-- Every graph isomorphism induces a strong digital homotopy equivalence. -/
theorem Iso.isStrongDigitalHomotopyEquiv (e : G ≃g H) : G.IsStrongDigitalHomotopyEquiv H :=
  ⟨e.toDigitalMap, e.symm.toDigitalMap,
    by rw [show e.symm.toDigitalMap.comp e.toDigitalMap = DigitalMap.id G from
      DigitalMap.ext fun x ↦ e.symm_apply_apply x],
    by rw [show e.toDigitalMap.comp e.symm.toDigitalMap = DigitalMap.id H from
      DigitalMap.ext fun y ↦ e.apply_symm_apply y]⟩

/-- Pointed simple graphs `(G, x₀)` and `(H, y₀)` are *pointed digitally homotopy equivalent* if
there exist pointed digital maps `f` (`f x₀ = y₀`) and `g` (`g y₀ = x₀`) with `g.comp f` pointed
homotopic to `id G` at `x₀` and `f.comp g` pointed homotopic to `id H` at `y₀`. -/
def IsPointedDigitalHomotopyEquiv {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (x₀ : V) (y₀ : W) : Prop :=
  ∃ (f : DigitalMap G H) (g : DigitalMap H G), f x₀ = y₀ ∧ g y₀ = x₀ ∧
    PointedDigitalHomotopic x₀ x₀ (g.comp f) (DigitalMap.id G) ∧
    PointedDigitalHomotopic y₀ y₀ (f.comp g) (DigitalMap.id H)

theorem isPointedDigitalHomotopyEquiv_def (G : SimpleGraph V) (H : SimpleGraph W)
    (x₀ : V) (y₀ : W) :
    G.IsPointedDigitalHomotopyEquiv H x₀ y₀ =
      ∃ (f : DigitalMap G H) (g : DigitalMap H G), f x₀ = y₀ ∧ g y₀ = x₀ ∧
        PointedDigitalHomotopic x₀ x₀ (g.comp f) (DigitalMap.id G) ∧
        PointedDigitalHomotopic y₀ y₀ (f.comp g) (DigitalMap.id H) := rfl

@[grind =] theorem isPointedDigitalHomotopyEquiv_iff :
    G.IsPointedDigitalHomotopyEquiv H x₀ y₀ ↔
      ∃ (f : DigitalMap G H) (g : DigitalMap H G), f x₀ = y₀ ∧ g y₀ = x₀ ∧
        PointedDigitalHomotopic x₀ x₀ (g.comp f) (DigitalMap.id G) ∧
        PointedDigitalHomotopic y₀ y₀ (f.comp g) (DigitalMap.id H) := Iff.rfl

theorem IsPointedDigitalHomotopyEquiv.refl (G : SimpleGraph V) (x₀ : V) :
    G.IsPointedDigitalHomotopyEquiv G x₀ x₀ :=
  ⟨DigitalMap.id G, DigitalMap.id G, rfl, rfl,
    PointedDigitalHomotopic.refl rfl, PointedDigitalHomotopic.refl rfl⟩

@[symm] theorem IsPointedDigitalHomotopyEquiv.symm (h : G.IsPointedDigitalHomotopyEquiv H x₀ y₀) :
    H.IsPointedDigitalHomotopyEquiv G y₀ x₀ :=
  let ⟨f, g, hf, hg, hL, hR⟩ := h; ⟨g, f, hg, hf, hR, hL⟩

@[trans] theorem IsPointedDigitalHomotopyEquiv.trans (h₁ : G.IsPointedDigitalHomotopyEquiv H x₀ y₀)
    (h₂ : H.IsPointedDigitalHomotopyEquiv K y₀ z₀) : G.IsPointedDigitalHomotopyEquiv K x₀ z₀ :=
  let ⟨f₁, g₁, hf₁, hg₁, hL₁, hR₁⟩ := h₁; let ⟨f₂, g₂, hf₂, hg₂, hL₂, hR₂⟩ := h₂
  ⟨f₂.comp f₁, g₁.comp g₂, by simp only [DigitalMap.comp_apply, hf₁, hf₂],
    by simp only [DigitalMap.comp_apply, hg₂, hg₁],
    (hg₁ ▸ (hL₂.compRight hf₁).compLeft g₁).trans hL₁,
    (hf₂ ▸ (hR₁.compRight hg₂).compLeft f₂).trans hR₂⟩

theorem IsPointedDigitalHomotopyEquiv.isDigitalHomotopyEquiv
    (h : G.IsPointedDigitalHomotopyEquiv H x₀ y₀) : G.IsDigitalHomotopyEquiv H :=
  let ⟨f, g, _, _, hL, hR⟩ := h; ⟨f, g, hL.digitalHomotopic, hR.digitalHomotopic⟩

/-- Pointed simple graphs `(G, x₀)` and `(H, y₀)` are *pointed strongly digitally homotopy
equivalent* if there exist pointed digital maps `f` (`f x₀ = y₀`) and `g` (`g y₀ = x₀`) with
`g.comp f` pointed strongly homotopic to `id G` at `x₀` and `f.comp g` pointed strongly homotopic
to `id H` at `y₀`. -/
def IsPointedStrongDigitalHomotopyEquiv {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (x₀ : V) (y₀ : W) : Prop :=
  ∃ (f : DigitalMap G H) (g : DigitalMap H G), f x₀ = y₀ ∧ g y₀ = x₀ ∧
    PointedStrongDigitalHomotopic x₀ x₀ (g.comp f) (DigitalMap.id G) ∧
    PointedStrongDigitalHomotopic y₀ y₀ (f.comp g) (DigitalMap.id H)

theorem isPointedStrongDigitalHomotopyEquiv_def (G : SimpleGraph V) (H : SimpleGraph W)
    (x₀ : V) (y₀ : W) :
    G.IsPointedStrongDigitalHomotopyEquiv H x₀ y₀ =
      ∃ (f : DigitalMap G H) (g : DigitalMap H G), f x₀ = y₀ ∧ g y₀ = x₀ ∧
        PointedStrongDigitalHomotopic x₀ x₀ (g.comp f) (DigitalMap.id G) ∧
        PointedStrongDigitalHomotopic y₀ y₀ (f.comp g) (DigitalMap.id H) := rfl

@[grind =] theorem isPointedStrongDigitalHomotopyEquiv_iff :
    G.IsPointedStrongDigitalHomotopyEquiv H x₀ y₀ ↔
      ∃ (f : DigitalMap G H) (g : DigitalMap H G), f x₀ = y₀ ∧ g y₀ = x₀ ∧
        PointedStrongDigitalHomotopic x₀ x₀ (g.comp f) (DigitalMap.id G) ∧
        PointedStrongDigitalHomotopic y₀ y₀ (f.comp g) (DigitalMap.id H) := Iff.rfl

theorem IsPointedStrongDigitalHomotopyEquiv.refl (G : SimpleGraph V) (x₀ : V) :
    G.IsPointedStrongDigitalHomotopyEquiv G x₀ x₀ :=
  ⟨DigitalMap.id G, DigitalMap.id G, rfl, rfl,
    PointedStrongDigitalHomotopic.refl rfl, PointedStrongDigitalHomotopic.refl rfl⟩

@[symm] theorem IsPointedStrongDigitalHomotopyEquiv.symm
    (h : G.IsPointedStrongDigitalHomotopyEquiv H x₀ y₀) :
    H.IsPointedStrongDigitalHomotopyEquiv G y₀ x₀ :=
  let ⟨f, g, hf, hg, hL, hR⟩ := h; ⟨g, f, hg, hf, hR, hL⟩

@[trans] theorem IsPointedStrongDigitalHomotopyEquiv.trans
    (h₁ : G.IsPointedStrongDigitalHomotopyEquiv H x₀ y₀)
    (h₂ : H.IsPointedStrongDigitalHomotopyEquiv K y₀ z₀) :
    G.IsPointedStrongDigitalHomotopyEquiv K x₀ z₀ :=
  let ⟨f₁, g₁, hf₁, hg₁, hL₁, hR₁⟩ := h₁; let ⟨f₂, g₂, hf₂, hg₂, hL₂, hR₂⟩ := h₂
  ⟨f₂.comp f₁, g₁.comp g₂, by simp only [DigitalMap.comp_apply, hf₁, hf₂],
    by simp only [DigitalMap.comp_apply, hg₂, hg₁],
    (hg₁ ▸ (hL₂.compRight hf₁).compLeft g₁).trans hL₁,
    (hf₂ ▸ (hR₁.compRight hg₂).compLeft f₂).trans hR₂⟩

theorem IsPointedStrongDigitalHomotopyEquiv.isPointedDigitalHomotopyEquiv
    (h : G.IsPointedStrongDigitalHomotopyEquiv H x₀ y₀) :
    G.IsPointedDigitalHomotopyEquiv H x₀ y₀ :=
  let ⟨f, g, hf, hg, hL, hR⟩ := h
  ⟨f, g, hf, hg, hL.pointedDigitalHomotopic, hR.pointedDigitalHomotopic⟩

theorem IsPointedStrongDigitalHomotopyEquiv.isStrongDigitalHomotopyEquiv
    (h : G.IsPointedStrongDigitalHomotopyEquiv H x₀ y₀) : G.IsStrongDigitalHomotopyEquiv H :=
  let ⟨f, g, _, _, hL, hR⟩ := h; ⟨f, g, hL.strongDigitalHomotopic, hR.strongDigitalHomotopic⟩

end HomotopyEquiv

section Contractibility

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {x₀ : V} {y₀ : W}

/-- A simple graph `G` is *digitally contractible* if `DigitalMap.id G` is digitally homotopic
to a constant map `DigitalMap.const G G c`. -/
def IsDigitalContractible {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V, DigitalHomotopic (DigitalMap.id G) (DigitalMap.const G G c)

theorem isDigitalContractible_def (G : SimpleGraph V) :
    G.IsDigitalContractible =
      ∃ c : V, DigitalHomotopic (DigitalMap.id G) (DigitalMap.const G G c) := rfl

@[grind =] theorem isDigitalContractible_iff :
    G.IsDigitalContractible ↔
      ∃ c : V, DigitalHomotopic (DigitalMap.id G) (DigitalMap.const G G c) := Iff.rfl

/-- A simple graph `G` is *strongly digitally contractible* if `DigitalMap.id G` is strongly
digitally homotopic to a constant map `DigitalMap.const G G c`. -/
def IsStrongDigitalContractible {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V, StrongDigitalHomotopic (DigitalMap.id G) (DigitalMap.const G G c)

theorem isStrongDigitalContractible_def (G : SimpleGraph V) :
    G.IsStrongDigitalContractible =
      ∃ c : V, StrongDigitalHomotopic (DigitalMap.id G) (DigitalMap.const G G c) := rfl

@[grind =] theorem isStrongDigitalContractible_iff :
    G.IsStrongDigitalContractible ↔
      ∃ c : V, StrongDigitalHomotopic (DigitalMap.id G) (DigitalMap.const G G c) := Iff.rfl

/-- A simple graph `G` is *pointed digitally contractible* at `x₀ : V` if `DigitalMap.id G` is
pointed digitally homotopic to `DigitalMap.const G G x₀` holding `x₀` fixed. -/
def IsPointedDigitalContractible {V : Type*} (G : SimpleGraph V) (x₀ : V) : Prop :=
  PointedDigitalHomotopic x₀ x₀ (DigitalMap.id G) (DigitalMap.const G G x₀)

theorem isPointedDigitalContractible_def (G : SimpleGraph V) (x₀ : V) :
    G.IsPointedDigitalContractible x₀ =
      PointedDigitalHomotopic x₀ x₀ (DigitalMap.id G) (DigitalMap.const G G x₀) := rfl

@[grind =] theorem isPointedDigitalContractible_iff :
    G.IsPointedDigitalContractible x₀ ↔
      PointedDigitalHomotopic x₀ x₀ (DigitalMap.id G) (DigitalMap.const G G x₀) := Iff.rfl

/-- A simple graph `G` is *pointed strongly digitally contractible* at `x₀ : V` if `DigitalMap.id G`
is pointed strongly digitally homotopic to `DigitalMap.const G G x₀` holding `x₀` fixed. -/
def IsPointedStrongDigitalContractible {V : Type*} (G : SimpleGraph V) (x₀ : V) : Prop :=
  PointedStrongDigitalHomotopic x₀ x₀ (DigitalMap.id G) (DigitalMap.const G G x₀)

theorem isPointedStrongDigitalContractible_def (G : SimpleGraph V) (x₀ : V) :
    G.IsPointedStrongDigitalContractible x₀ =
      PointedStrongDigitalHomotopic x₀ x₀ (DigitalMap.id G) (DigitalMap.const G G x₀) := rfl

@[grind =] theorem isPointedStrongDigitalContractible_iff :
    G.IsPointedStrongDigitalContractible x₀ ↔
      PointedStrongDigitalHomotopic x₀ x₀ (DigitalMap.id G) (DigitalMap.const G G x₀) := Iff.rfl

theorem IsStrongDigitalContractible.isDigitalContractible (h : G.IsStrongDigitalContractible) :
    G.IsDigitalContractible := let ⟨c, hc⟩ := h; ⟨c, hc.digitalHomotopic⟩

theorem IsPointedDigitalContractible.isDigitalContractible
    (h : G.IsPointedDigitalContractible x₀) : G.IsDigitalContractible := ⟨x₀, h.digitalHomotopic⟩

theorem IsPointedStrongDigitalContractible.isPointedDigitalContractible
    (h : G.IsPointedStrongDigitalContractible x₀) : G.IsPointedDigitalContractible x₀ :=
  h.pointedDigitalHomotopic

theorem IsPointedStrongDigitalContractible.isStrongDigitalContractible
    (h : G.IsPointedStrongDigitalContractible x₀) : G.IsStrongDigitalContractible :=
  ⟨x₀, h.strongDigitalHomotopic⟩

/-- Every digitally contractible graph is connected. -/
theorem IsDigitalContractible.connected (h : G.IsDigitalContractible) : G.Connected := by
  obtain ⟨c, m, ⟨F⟩⟩ := h; have : Nonempty V := ⟨c⟩
  exact ⟨fun u v ↦ (reachable_iff_exists_digitalPath.mpr ⟨m, ⟨F.atPoint u⟩⟩).trans
    (reachable_iff_exists_digitalPath.mpr ⟨m, ⟨F.atPoint v⟩⟩).symm⟩

/-- Every graph on a subsingleton vertex type is pointed strongly contractible at any vertex. -/
theorem isPointedStrongDigitalContractible_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    (x₀ : V) : G.IsPointedStrongDigitalContractible x₀ := by
  rw [isPointedStrongDigitalContractible_iff,
    show DigitalMap.const G G x₀ = DigitalMap.id G from
      DigitalMap.ext fun x ↦ Subsingleton.elim x₀ x]
  exact PointedStrongDigitalHomotopic.refl rfl

/-- `G` is digitally contractible if and only if it is digitally homotopy equivalent to
`(⊥ : SimpleGraph Unit)`. -/
theorem isDigitalContractible_iff_homotopyEquiv_unit :
    G.IsDigitalContractible ↔ G.IsDigitalHomotopyEquiv (⊥ : SimpleGraph Unit) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨DigitalMap.const G _ (), DigitalMap.const _ G c, hc.symm, ?_⟩
    rw [show (DigitalMap.const G (⊥ : SimpleGraph Unit) ()).comp
      (DigitalMap.const (⊥ : SimpleGraph Unit) G c) =
      DigitalMap.id (⊥ : SimpleGraph Unit) from DigitalMap.ext fun _ ↦ rfl]
  · rintro ⟨f, g, hL, _⟩
    exact ⟨g (), (show DigitalMap.const G G (g ()) = g.comp f from
      DigitalMap.ext fun _ ↦ rfl) ▸ hL.symm⟩

/-- `G` is strongly digitally contractible if and only if it is strongly digitally homotopy
equivalent to `(⊥ : SimpleGraph Unit)`. -/
theorem isStrongDigitalContractible_iff_strongHomotopyEquiv_unit :
    G.IsStrongDigitalContractible ↔ G.IsStrongDigitalHomotopyEquiv (⊥ : SimpleGraph Unit) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨DigitalMap.const G _ (), DigitalMap.const _ G c, hc.symm, ?_⟩
    rw [show (DigitalMap.const G (⊥ : SimpleGraph Unit) ()).comp
      (DigitalMap.const (⊥ : SimpleGraph Unit) G c) =
      DigitalMap.id (⊥ : SimpleGraph Unit) from DigitalMap.ext fun _ ↦ rfl]
  · rintro ⟨f, g, hL, _⟩
    exact ⟨g (), (show DigitalMap.const G G (g ()) = g.comp f from
      DigitalMap.ext fun _ ↦ rfl) ▸ hL.symm⟩

/-- `G` is pointed digitally contractible at `x₀` if and only if `(G, x₀)` is pointed digitally
homotopy equivalent to `((⊥ : SimpleGraph Unit), ())`. -/
theorem isPointedDigitalContractible_iff_pointedHomotopyEquiv_unit :
    G.IsPointedDigitalContractible x₀ ↔
      G.IsPointedDigitalHomotopyEquiv (⊥ : SimpleGraph Unit) x₀ () := by
  constructor
  · intro h
    refine ⟨DigitalMap.const G _ (), DigitalMap.const _ G x₀, rfl, rfl, h.symm, ?_⟩
    rw [show (DigitalMap.const G (⊥ : SimpleGraph Unit) ()).comp
      (DigitalMap.const (⊥ : SimpleGraph Unit) G x₀) =
      DigitalMap.id (⊥ : SimpleGraph Unit) from DigitalMap.ext fun _ ↦ rfl]
    exact PointedDigitalHomotopic.refl rfl
  · rintro ⟨f, g, _, hg, hL, _⟩
    rw [isPointedDigitalContractible_iff,
      show DigitalMap.const G G x₀ = g.comp f from
        DigitalMap.ext fun _ ↦ by simp only [DigitalMap.comp_apply, DigitalMap.const_apply, ← hg]]
    exact hL.symm

/-- `G` is pointed strongly digitally contractible at `x₀` if and only if `(G, x₀)` is pointed
strongly digitally homotopy equivalent to `((⊥ : SimpleGraph Unit), ())`. -/
theorem isPointedStrongDigitalContractible_iff_pointedStrongHomotopyEquiv_unit :
    G.IsPointedStrongDigitalContractible x₀ ↔
      G.IsPointedStrongDigitalHomotopyEquiv (⊥ : SimpleGraph Unit) x₀ () := by
  constructor
  · intro h
    refine ⟨DigitalMap.const G _ (), DigitalMap.const _ G x₀, rfl, rfl, h.symm, ?_⟩
    rw [show (DigitalMap.const G (⊥ : SimpleGraph Unit) ()).comp
      (DigitalMap.const (⊥ : SimpleGraph Unit) G x₀) =
      DigitalMap.id (⊥ : SimpleGraph Unit) from DigitalMap.ext fun _ ↦ rfl]
    exact PointedStrongDigitalHomotopic.refl rfl
  · rintro ⟨f, g, _, hg, hL, _⟩
    rw [isPointedStrongDigitalContractible_iff,
      show DigitalMap.const G G x₀ = g.comp f from
        DigitalMap.ext fun _ ↦ by simp only [DigitalMap.comp_apply, DigitalMap.const_apply, ← hg]]
    exact hL.symm

/-- Digital homotopy equivalence preserves digital contractibility. -/
theorem IsDigitalHomotopyEquiv.isDigitalContractible_iff (e : G.IsDigitalHomotopyEquiv H) :
    G.IsDigitalContractible ↔ H.IsDigitalContractible := by
  simp only [isDigitalContractible_iff_homotopyEquiv_unit]
  exact ⟨fun h ↦ e.symm.trans h, fun h ↦ e.trans h⟩

/-- Strong digital homotopy equivalence preserves strong digital contractibility. -/
theorem IsStrongDigitalHomotopyEquiv.isStrongDigitalContractible_iff
    (e : G.IsStrongDigitalHomotopyEquiv H) :
    G.IsStrongDigitalContractible ↔ H.IsStrongDigitalContractible := by
  simp only [isStrongDigitalContractible_iff_strongHomotopyEquiv_unit]
  exact ⟨fun h ↦ e.symm.trans h, fun h ↦ e.trans h⟩

/-- Pointed digital homotopy equivalence preserves pointed digital contractibility. -/
theorem IsPointedDigitalHomotopyEquiv.isPointedDigitalContractible_iff
    (e : G.IsPointedDigitalHomotopyEquiv H x₀ y₀) :
    G.IsPointedDigitalContractible x₀ ↔ H.IsPointedDigitalContractible y₀ := by
  simp only [isPointedDigitalContractible_iff_pointedHomotopyEquiv_unit]
  exact ⟨fun h ↦ e.symm.trans h, fun h ↦ e.trans h⟩

/-- Pointed strong digital homotopy equivalence preserves pointed strong contractibility. -/
theorem IsPointedStrongDigitalHomotopyEquiv.isPointedStrongDigitalContractible_iff
    (e : G.IsPointedStrongDigitalHomotopyEquiv H x₀ y₀) :
    G.IsPointedStrongDigitalContractible x₀ ↔ H.IsPointedStrongDigitalContractible y₀ := by
  simp only [isPointedStrongDigitalContractible_iff_pointedStrongHomotopyEquiv_unit]
  exact ⟨fun h ↦ e.symm.trans h, fun h ↦ e.trans h⟩

end Contractibility

section DeformationRetraction

variable {V : Type*} {G : SimpleGraph V} {Y : Set V} {r : DigitalMap G (G.induce Y)}

/-- A digital map `r : DigitalMap G (G.induce Y)` is a *digital deformation retraction* onto `Y`
if it is a digital retraction and `(DigitalMap.subtypeVal G Y).comp r` is digitally homotopic to
`DigitalMap.id G`. -/
def IsDigitalDeformRetraction (G : SimpleGraph V) (Y : Set V)
    (r : DigitalMap G (G.induce Y)) : Prop :=
  G.IsDigitalRetraction Y r ∧
    DigitalHomotopic (DigitalMap.id G) ((DigitalMap.subtypeVal G Y).comp r)

theorem isDigitalDeformRetraction_def (G : SimpleGraph V) (Y : Set V)
    (r : DigitalMap G (G.induce Y)) :
    G.IsDigitalDeformRetraction Y r = (G.IsDigitalRetraction Y r ∧
      DigitalHomotopic (DigitalMap.id G) ((DigitalMap.subtypeVal G Y).comp r)) := rfl

@[grind =] theorem isDigitalDeformRetraction_iff :
    G.IsDigitalDeformRetraction Y r ↔ G.IsDigitalRetraction Y r ∧
      DigitalHomotopic (DigitalMap.id G) ((DigitalMap.subtypeVal G Y).comp r) := Iff.rfl

/-- A digital map `r : DigitalMap G (G.induce Y)` is a *strong-homotopy digital deformation
retraction* onto `Y` if it is a digital retraction and `(DigitalMap.subtypeVal G Y).comp r` is
strongly digitally homotopic to `DigitalMap.id G`. -/
def IsStrongHtpyDeformRetraction (G : SimpleGraph V) (Y : Set V)
    (r : DigitalMap G (G.induce Y)) : Prop :=
  G.IsDigitalRetraction Y r ∧
    StrongDigitalHomotopic (DigitalMap.id G) ((DigitalMap.subtypeVal G Y).comp r)

theorem isStrongHtpyDeformRetraction_def (G : SimpleGraph V) (Y : Set V)
    (r : DigitalMap G (G.induce Y)) :
    G.IsStrongHtpyDeformRetraction Y r = (G.IsDigitalRetraction Y r ∧
      StrongDigitalHomotopic (DigitalMap.id G) ((DigitalMap.subtypeVal G Y).comp r)) := rfl

@[grind =] theorem isStrongHtpyDeformRetraction_iff :
    G.IsStrongHtpyDeformRetraction Y r ↔ G.IsDigitalRetraction Y r ∧
      StrongDigitalHomotopic (DigitalMap.id G) ((DigitalMap.subtypeVal G Y).comp r) := Iff.rfl

/-- A digital map `r : DigitalMap G (G.induce Y)` is a *fixed digital deformation retraction*
onto `Y` if it is a digital retraction and there is a digital homotopy from `DigitalMap.id G` to
`(DigitalMap.subtypeVal G Y).comp r` holding every `y ∈ Y` fixed throughout. -/
def IsFixedDeformRetraction (G : SimpleGraph V) (Y : Set V)
    (r : DigitalMap G (G.induce Y)) : Prop :=
  G.IsDigitalRetraction Y r ∧
    ∃ (m : ℕ) (F : DigitalHomotopy G G (DigitalMap.id G) ((DigitalMap.subtypeVal G Y).comp r) m),
      ∀ y ∈ Y, F.IsPointed y y

theorem isFixedDeformRetraction_def (G : SimpleGraph V) (Y : Set V)
    (r : DigitalMap G (G.induce Y)) :
    G.IsFixedDeformRetraction Y r = (G.IsDigitalRetraction Y r ∧
      ∃ (m : ℕ) (F : DigitalHomotopy G G (DigitalMap.id G)
        ((DigitalMap.subtypeVal G Y).comp r) m), ∀ y ∈ Y, F.IsPointed y y) := rfl

@[grind =] theorem isFixedDeformRetraction_iff :
    G.IsFixedDeformRetraction Y r ↔ G.IsDigitalRetraction Y r ∧
      ∃ (m : ℕ) (F : DigitalHomotopy G G (DigitalMap.id G)
        ((DigitalMap.subtypeVal G Y).comp r) m), ∀ y ∈ Y, F.IsPointed y y := Iff.rfl

/-- Any homotopy from `id G` to `(subtypeVal G Y).comp r` fixing `Y` pointwise witnesses
`IsFixedDeformRetraction`. -/
theorem IsFixedDeformRetraction.of_homotopy {m : ℕ}
    (F : DigitalHomotopy G G (DigitalMap.id G) ((DigitalMap.subtypeVal G Y).comp r) m)
    (hfix : ∀ y ∈ Y, F.IsPointed y y) : G.IsFixedDeformRetraction Y r :=
  ⟨isDigitalRetraction_iff.mpr fun y ↦ Subtype.ext (hfix y.val y.property).map_last, m, F, hfix⟩

/-- A digital map `r : DigitalMap G (G.induce Y)` is a *strong fixed digital deformation
retraction* onto `Y` if it is a digital retraction and there is a strong digital homotopy from
`DigitalMap.id G` to `(DigitalMap.subtypeVal G Y).comp r` holding every `y ∈ Y` fixed. -/
def IsStrongFixedDeformRetraction (G : SimpleGraph V) (Y : Set V)
    (r : DigitalMap G (G.induce Y)) : Prop :=
  G.IsDigitalRetraction Y r ∧
    ∃ (m : ℕ) (F : StrongDigitalHomotopy G G (DigitalMap.id G)
      ((DigitalMap.subtypeVal G Y).comp r) m), ∀ y ∈ Y, F.IsPointed y y

theorem isStrongFixedDeformRetraction_def (G : SimpleGraph V) (Y : Set V)
    (r : DigitalMap G (G.induce Y)) :
    G.IsStrongFixedDeformRetraction Y r = (G.IsDigitalRetraction Y r ∧
      ∃ (m : ℕ) (F : StrongDigitalHomotopy G G (DigitalMap.id G)
        ((DigitalMap.subtypeVal G Y).comp r) m), ∀ y ∈ Y, F.IsPointed y y) := rfl

@[grind =] theorem isStrongFixedDeformRetraction_iff :
    G.IsStrongFixedDeformRetraction Y r ↔ G.IsDigitalRetraction Y r ∧
      ∃ (m : ℕ) (F : StrongDigitalHomotopy G G (DigitalMap.id G)
        ((DigitalMap.subtypeVal G Y).comp r) m), ∀ y ∈ Y, F.IsPointed y y := Iff.rfl

/-- Any strong homotopy from `id G` to `(subtypeVal G Y).comp r` fixing `Y` pointwise witnesses
`IsStrongFixedDeformRetraction`. -/
theorem IsStrongFixedDeformRetraction.of_homotopy {m : ℕ}
    (F : StrongDigitalHomotopy G G (DigitalMap.id G) ((DigitalMap.subtypeVal G Y).comp r) m)
    (hfix : ∀ y ∈ Y, F.IsPointed y y) : G.IsStrongFixedDeformRetraction Y r :=
  ⟨isDigitalRetraction_iff.mpr fun y ↦ Subtype.ext (hfix y.val y.property).map_last, m, F, hfix⟩

theorem IsDigitalDeformRetraction.isDigitalRetraction (h : G.IsDigitalDeformRetraction Y r) :
    G.IsDigitalRetraction Y r := h.1

theorem IsDigitalDeformRetraction.isDigitalRetract (h : G.IsDigitalDeformRetraction Y r) :
    G.IsDigitalRetract Y := h.1.isDigitalRetract

theorem IsStrongHtpyDeformRetraction.isDigitalDeformRetraction
    (h : G.IsStrongHtpyDeformRetraction Y r) : G.IsDigitalDeformRetraction Y r :=
  ⟨h.1, h.2.digitalHomotopic⟩

theorem IsFixedDeformRetraction.isDigitalDeformRetraction (h : G.IsFixedDeformRetraction Y r) :
    G.IsDigitalDeformRetraction Y r := let ⟨hr, m, F, _⟩ := h; ⟨hr, ⟨m, ⟨F⟩⟩⟩

theorem IsStrongFixedDeformRetraction.isFixedDeformRetraction
    (h : G.IsStrongFixedDeformRetraction Y r) : G.IsFixedDeformRetraction Y r :=
  let ⟨hr, m, F, hfix⟩ := h; ⟨hr, m, F.toDigitalHomotopy, hfix⟩

theorem IsStrongFixedDeformRetraction.isStrongHtpyDeformRetraction
    (h : G.IsStrongFixedDeformRetraction Y r) : G.IsStrongHtpyDeformRetraction Y r :=
  let ⟨hr, m, F, _⟩ := h; ⟨hr, ⟨m, ⟨F⟩⟩⟩

/-- A digital deformation retraction induces a digital homotopy equivalence `G ≃ G.induce Y`. -/
theorem IsDigitalDeformRetraction.isDigitalHomotopyEquiv (h : G.IsDigitalDeformRetraction Y r) :
    G.IsDigitalHomotopyEquiv (G.induce Y) :=
  ⟨r, DigitalMap.subtypeVal G Y, h.2.symm, by
    rw [show r.comp (DigitalMap.subtypeVal G Y) = DigitalMap.id (G.induce Y) from
      DigitalMap.ext fun y ↦ h.1 y]⟩

/-- A strong-homotopy deformation retraction induces a strong digital homotopy equivalence
`G ≃ G.induce Y`. -/
theorem IsStrongHtpyDeformRetraction.isStrongDigitalHomotopyEquiv
    (h : G.IsStrongHtpyDeformRetraction Y r) : G.IsStrongDigitalHomotopyEquiv (G.induce Y) :=
  ⟨r, DigitalMap.subtypeVal G Y, h.2.symm, by
    rw [show r.comp (DigitalMap.subtypeVal G Y) = DigitalMap.id (G.induce Y) from
      DigitalMap.ext fun y ↦ h.1 y]⟩

/-- A fixed digital deformation retraction onto `Y` induces a pointed digital homotopy equivalence
at any `y₀ ∈ Y`. -/
theorem IsFixedDeformRetraction.isPointedDigitalHomotopyEquiv (h : G.IsFixedDeformRetraction Y r)
    {y₀ : V} (hy₀ : y₀ ∈ Y) : G.IsPointedDigitalHomotopyEquiv (G.induce Y) y₀ ⟨y₀, hy₀⟩ := by
  obtain ⟨hr, m, F, hfix⟩ := h
  refine ⟨r, DigitalMap.subtypeVal G Y, hr ⟨y₀, hy₀⟩, rfl,
    PointedDigitalHomotopic.symm ⟨m, F, hfix y₀ hy₀⟩, ?_⟩
  rw [show r.comp (DigitalMap.subtypeVal G Y) = DigitalMap.id (G.induce Y) from
    DigitalMap.ext fun y ↦ hr y]
  exact PointedDigitalHomotopic.refl rfl

/-- A strong fixed digital deformation retraction onto `Y` induces a pointed strong digital
homotopy equivalence at any `y₀ ∈ Y`. -/
theorem IsStrongFixedDeformRetraction.isPointedStrongDigitalHomotopyEquiv
    (h : G.IsStrongFixedDeformRetraction Y r) {y₀ : V} (hy₀ : y₀ ∈ Y) :
    G.IsPointedStrongDigitalHomotopyEquiv (G.induce Y) y₀ ⟨y₀, hy₀⟩ := by
  obtain ⟨hr, m, F, hfix⟩ := h
  refine ⟨r, DigitalMap.subtypeVal G Y, hr ⟨y₀, hy₀⟩, rfl,
    PointedStrongDigitalHomotopic.symm ⟨m, F, hfix y₀ hy₀⟩, ?_⟩
  rw [show r.comp (DigitalMap.subtypeVal G Y) = DigitalMap.id (G.induce Y) from
    DigitalMap.ext fun y ↦ hr y]
  exact PointedStrongDigitalHomotopic.refl rfl

end DeformationRetraction

/-! ### 3. Concrete Witness -/

section Witnesses

/-- Concrete witness on `pathGraph 3`: `pathGraph 3` is pointed strongly contractible at `0`, and
clamping `i ↦ min i 1` is a fixed (and strong fixed) deformation retraction onto
`{x : Fin 3 | x.1 ≤ 1}`. -/
theorem pathGraph_three_contractible_witness :
    (pathGraph 3).IsPointedStrongDigitalContractible 0 ∧
      ∃ r : DigitalMap (pathGraph 3) ((pathGraph 3).induce {x : Fin 3 | x.val ≤ 1}),
        (∀ i : Fin 3, (r i).val.val = min i.val 1) ∧
        (pathGraph 3).IsFixedDeformRetraction {x : Fin 3 | x.val ≤ 1} r ∧
        (pathGraph 3).IsStrongFixedDeformRetraction {x : Fin 3 | x.val ≤ 1} r := by
  let Fcon : StrongDigitalHomotopy (pathGraph 3) (pathGraph 3)
      (DigitalMap.id (pathGraph 3)) (DigitalMap.const (pathGraph 3) (pathGraph 3) 0) 2 :=
    { pos := by decide
      toFun x t := ⟨min x.val (2 - t.val), by omega⟩
      map_zero' x := Fin.ext (by have := x.isLt; dsimp; omega)
      map_last' x := Fin.ext (by simp)
      adj_strong' {x₀ x₁ t₀ t₁} hx ht := by
        obtain ⟨hx1, hx2⟩ := pathGraph_adjOrEq_iff_abs.mp hx
        obtain ⟨ht1, ht2⟩ := pathGraph_adjOrEq_iff_abs.mp ht
        exact pathGraph_adjOrEq_iff_abs.mpr ⟨by dsimp; omega, by dsimp; omega⟩ }
  have hcon : (pathGraph 3).IsPointedStrongDigitalContractible 0 :=
    ⟨2, Fcon, fun t ↦ Fin.ext (by simp [Fcon])⟩
  let r : DigitalMap (pathGraph 3) ((pathGraph 3).induce {x : Fin 3 | x.val ≤ 1}) :=
    ⟨fun i ↦ ⟨⟨min i.val 1, by omega⟩, by simp⟩, fun {a b} hab ↦ by
      obtain ⟨h1, h2⟩ := pathGraph_adjOrEq_iff_abs.mp (adjOrEq_iff.mpr (Or.inl hab))
      rw [adjOrEq_iff]; by_cases heq : min a.val 1 = min b.val 1
      · exact Or.inr (Subtype.ext (Fin.ext heq))
      · left; rw [comap_adj, Function.Embedding.coe_subtype, pathGraph_adj]; dsimp; omega⟩
  let Fret : StrongDigitalHomotopy (pathGraph 3) (pathGraph 3)
      (DigitalMap.id (pathGraph 3)) ((DigitalMap.subtypeVal (pathGraph 3)
        {x : Fin 3 | x.val ≤ 1}).comp r) 1 :=
    { pos := Nat.one_pos
      toFun x t := ⟨min x.val (2 - t.val), by omega⟩
      map_zero' x := Fin.ext (by have := x.isLt; dsimp; omega)
      map_last' x := Fin.ext (by
        simp only [DigitalMap.comp_apply, DigitalMap.subtypeVal_apply, DigitalMap.coe_mk, r]
        have h1 : (Fin.last 1 : Fin 2).val = 1 := rfl
        omega)
      adj_strong' {x₀ x₁ t₀ t₁} hx ht := by
        obtain ⟨hx1, hx2⟩ := pathGraph_adjOrEq_iff_abs.mp hx
        obtain ⟨ht1, ht2⟩ := pathGraph_adjOrEq_iff_abs.mp ht
        exact pathGraph_adjOrEq_iff_abs.mpr ⟨by dsimp; omega, by dsimp; omega⟩ }
  have hstrong : (pathGraph 3).IsStrongFixedDeformRetraction {x : Fin 3 | x.val ≤ 1} r :=
    IsStrongFixedDeformRetraction.of_homotopy Fret fun y hy t ↦ Fin.ext (by
      have hy1 : y.val ≤ 1 := hy
      have ht1 : t.val ≤ 1 := Nat.lt_succ_iff.mp t.isLt
      change min y.val (2 - t.val) = y.val
      omega)
  exact ⟨hcon, r, fun _ ↦ rfl, hstrong.isFixedDeformRetraction, hstrong⟩

end Witnesses

end SimpleGraph
