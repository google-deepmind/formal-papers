module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.DegreeFormula
public import PaperLib.Combinatorics.RibbonGraph.EdgeDeletion
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# Flag Maps and the Double-Flag Correspondence for Ribbon Graphs

A finite **flag map** (combinatorial map on flags, allowing non-orientable surfaces) consists of a
finite type `Fl` of flags and three fixed-point-free involutions `τ₀, τ₁, τ₂ ∈ Perm Fl`
(`TauCeti.IsPerfectMatching`) with `τ₀ * τ₂ = τ₂ * τ₀`, `τ₀ x ≠ τ₂ x`,
`((τ₁ * τ₂) ^ n) (τ₂ x) ≠ x`, and `((τ₁ * τ₀) ^ n) (τ₀ x) ≠ x`. We develop `vertPerm`, `facePerm`,
the six cell quotients (`Corner`, `SideEdge`, `DirFace`, `Edge`, `Vertex`, `Face`) with computable
`Fintype`/`DecidableEq`, projections, degrees, `dirFaceCycleEquiv`, handshake identities, `IsCubic`,
`IsFaciallyLoopless`, `IsOrientable`, `rp2Loop`, and the `PaperLib.RibbonGraph.toFlagMap` bridge.

## References

* Mathieu Dutour Sikirić, *A variation on the Rubik's cube*, arXiv:2012.00473 (2020) (source
  licensed under CC BY 4.0).
-/

public section

universe u

namespace CombinatorialMap

/-! ### Private finiteness and cycle-enumeration helpers -/

private theorem sum_filter_eq_card {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (p : α → ι) : ∑ i : ι, (Finset.univ.filter fun a : α ↦ p a = i).card = Fintype.card α := by
  classical
  rw [← Finset.card_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun _ hi hj ↦
    hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)]
  convert Finset.card_univ; ext a; simp

private theorem mul_card_of_fiber {α Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (k : ℕ) (q : α → Q) (hq : ∀ c : Q, (Finset.univ.filter fun a : α ↦ q a = c).card = k) :
    k * Fintype.card Q = Fintype.card α := by
  simpa [Finset.sum_congr rfl fun x _ ↦ hq x, mul_comm] using sum_filter_eq_card q

private theorem card_filter_equiv {α β ι κ : Type*} [Fintype α] [Fintype β]
    [DecidableEq ι] [DecidableEq κ] (e : α ≃ β) (q : ι ≃ κ) (p : α → ι) (p' : β → κ)
    (hcomm : ∀ a, p' (e a) = q (p a)) (i : ι) :
    (Finset.univ.filter fun a : α ↦ p a = i).card =
      (Finset.univ.filter fun b : β ↦ p' b = q i).card :=
  Finset.card_bij (fun a _ ↦ e a)
    (fun _ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcomm, (Finset.mem_filter.mp h).2]⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    fun b h ↦ ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.injective <| by
      rw [← hcomm, e.apply_symm_apply, (Finset.mem_filter.mp h).2]⟩, e.apply_symm_apply b⟩

private noncomputable def fiberCycleEquiv {α ι : Type*} [Fintype α] [DecidableEq ι]
    (p : α → ι) (σ : Equiv.Perm α) (x₀ : α) (deg : ℕ)
    (hp : ∀ y, p y = p x₀ ↔ σ.SameCycle y x₀) (hdeg : deg = Function.minimalPeriod σ x₀) :
    Fin deg ≃ {y : α // p y = p x₀} :=
  have hcard : Fintype.card {y : α // p y = p x₀} = deg := by
    rw [hdeg, ← Nat.card_eq_fintype_card,
      Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ (hp y).trans Equiv.Perm.sameCycle_comm),
      ← Set.ncard_ofPred, σ.ncard_setOf_sameCycle x₀]
  Equiv.ofBijective
    (fun i ↦ ⟨(σ ^ i.val) x₀, (hp _).mpr ((Equiv.Perm.SameCycle.refl _ x₀).trans
      ⟨(i.val : ℤ), by simp⟩).symm⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ Fin.ext <|
      Function.iterate_injOn_Iio_minimalPeriod (by rw [← hdeg]; exact i.isLt)
        (by rw [← hdeg]; exact j.isLt)
            (by simpa [Equiv.Perm.coe_pow] using congrArg Subtype.val hij),
      by rw [Fintype.card_fin, hcard]⟩)

private theorem card_perm_fiber {α Q : Type*} [Fintype α] [DecidableEq Q]
    {σ : Equiv.Perm α} (hσ : TauCeti.IsPerfectMatching σ) (q : α → Q)
    (hsurj : Function.Surjective q) (hiff : ∀ x y : α, q x = q y ↔ x = y ∨ x = σ y) (c : Q) :
    (Finset.univ.filter fun x : α ↦ q x = c).card = 2 := by
  classical
  obtain ⟨x₀, rfl⟩ := hsurj c
  rw [show (Finset.univ.filter fun x : α ↦ q x = q x₀) = {x₀, σ x₀} by ext x; simp [hiff x x₀]]
  exact Finset.card_pair (hσ.apply_ne x₀).symm

private theorem card_fiber_eq_two_mul_proj {α Q T : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    [DecidableEq T] (q : α → Q) (proj : Q → T)
    (hq : ∀ c : Q, (Finset.univ.filter fun x : α ↦ q x = c).card = 2) (t : T) :
    (Finset.univ.filter fun x : α ↦ proj (q x) = t).card =
      2 * (Finset.univ.filter fun c : Q ↦ proj c = t).card := by
  classical
  have hpart : (Finset.univ.filter fun x : α ↦ proj (q x) = t) =
      (Finset.univ.filter fun c : Q ↦ proj c = t).biUnion
        (fun c ↦ Finset.univ.filter fun x : α ↦ q x = c) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hx ↦ ⟨q x, hx, rfl⟩, fun ⟨c, hc, hqc⟩ ↦ hqc ▸ hc⟩
  rw [hpart, Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2),
    Finset.sum_congr rfl fun c _ ↦ hq c, Finset.sum_const, smul_eq_mul, mul_comm]

private theorem deg_eq_minimalPeriod_of_involutivePair {α : Type u} [Fintype α] [DecidableEq α]
    {f g : Equiv.Perm α} (hf : Function.Involutive f) (hg : Function.Involutive g)
    (hdisj : ∀ x : α, ¬ (f * g).SameCycle x (g x)) (x₀ : α) (deg : ℕ)
    (hfib : (Finset.univ.filter fun x : α ↦
      (f * g).SameCycle x x₀ ∨ (f * g).SameCycle (g x) x₀).card = 2 * deg) :
    deg = Function.minimalPeriod (f * g) x₀ := by
  classical
  have hinv {a b : α} : (f * g).SameCycle (g a) (g b) ↔ (f * g).SameCycle a b :=
    hf.sameCycle_apply_apply_iff hg
  set s := Finset.univ.filter fun x ↦ (f * g).SameCycle x₀ x
  set t := Finset.univ.filter fun x ↦ (f * g).SameCycle (g x₀) x
  have hpart : (Finset.univ.filter fun x ↦
      (f * g).SameCycle x x₀ ∨ (f * g).SameCycle (g x) x₀) = s ∪ t := by
    ext x; simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact or_congr Equiv.Perm.sameCycle_comm
      ((by rw [← hg x₀, hinv, hg x₀] :
        (f * g).SameCycle (g x) x₀ ↔ (f * g).SameCycle x (g x₀)).trans Equiv.Perm.sameCycle_comm)
  have hdisj' : Disjoint s t := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hdisj x₀ ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
  have hst : t = s.image g := by
    ext x; simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hx ↦ ⟨g x, by simpa [hg x₀] using hinv.mpr hx, hg x⟩,
      fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa [hg x₀] using hinv.mpr hy⟩
  have hcard : s.card = Function.minimalPeriod (f * g) x₀ := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Set.ncard_ofPred,
      (f * g).ncard_setOf_sameCycle x₀]
  rw [hpart, Finset.card_union_of_disjoint hdisj', hst,
    Finset.card_image_of_injective s g.injective, hcard] at hfib
  omega

private def symSetoid {α : Type u} (σ τ : Equiv.Perm α)
    (hinv : ∀ {a b : α}, σ.SameCycle (τ a) (τ b) ↔ σ.SameCycle a b)
    (hτ : Function.Involutive τ) : Setoid α where
  r x y := σ.SameCycle x y ∨ σ.SameCycle (τ x) y
  iseqv := ⟨fun x ↦ Or.inl (.refl _ x), fun {x y} h ↦ h.elim (fun h ↦ Or.inl h.symm)
    fun h ↦ Or.inr (by simpa only [hτ x] using (hinv.mpr h).symm),
    fun {x y z} hxy hyz ↦ by
      rcases hxy with h | h <;> rcases hyz with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr ((hinv.mpr h).trans h')
      · exact Or.inr (h.trans h')
      · exact Or.inl (by simpa only [hτ x] using (hinv.mpr h).trans h')⟩

/-! ### Flag maps and involution algebra -/

/-- A finite flag map (combinatorial map on flags, possibly non-orientable), given by a finite
type `Fl` of flags and three fixed-point-free involutions `τ₀, τ₁, τ₂` such that `τ₀` and `τ₂`
commute without coinciding anywhere, and neither `τ₁ * τ₂` nor `τ₁ * τ₀` reflects a flag onto
its `τ₂`- or `τ₀`-partner. -/
structure FlagMap : Type (u + 1) where
  /-- The finite type of flags. -/
  Fl : Type u
  /-- Finiteness of the flag set. -/
  fintypeFl : Fintype Fl
  /-- Decidable equality on flags. -/
  decidableEqFl : DecidableEq Fl
  /-- Edge-midpoint involution exchanging the two flags along one side of an edge. -/
  τ₀ : Equiv.Perm Fl
  /-- Corner involution exchanging the two flags forming a corner at a vertex. -/
  τ₁ : Equiv.Perm Fl
  /-- Edge-width involution exchanging the two sides of an edge at a vertex. -/
  τ₂ : Equiv.Perm Fl
  /-- `τ₀` is a fixed-point-free involution. -/
  isPerfectMatching_τ₀ : TauCeti.IsPerfectMatching τ₀
  /-- `τ₁` is a fixed-point-free involution. -/
  isPerfectMatching_τ₁ : TauCeti.IsPerfectMatching τ₁
  /-- `τ₂` is a fixed-point-free involution. -/
  isPerfectMatching_τ₂ : TauCeti.IsPerfectMatching τ₂
  /-- `τ₀` and `τ₂` commute. -/
  τ₀_mul_τ₂ : τ₀ * τ₂ = τ₂ * τ₀
  /-- `τ₀` and `τ₂` disagree on every flag. -/
  τ₀_ne_τ₂ : ∀ x : Fl, τ₀ x ≠ τ₂ x
  /-- No power of `τ₁ * τ₂` carries `τ₂ x` back to `x`. -/
  vert_no_refl : ∀ (x : Fl) (n : ℕ), ((τ₁ * τ₂) ^ n) (τ₂ x) ≠ x
  /-- No power of `τ₁ * τ₀` carries `τ₀ x` back to `x`. -/
  face_no_refl : ∀ (x : Fl) (n : ℕ), ((τ₁ * τ₀) ^ n) (τ₀ x) ≠ x

namespace FlagMap

open Equiv.Perm (SameCycle)

attribute [instance] fintypeFl decidableEqFl

variable (M : FlagMap.{u})

/-- Applying `τ₀` twice returns the original flag. -/
@[simp, grind =] theorem τ₀_apply_apply (x : M.Fl) : M.τ₀ (M.τ₀ x) = x :=
  M.isPerfectMatching_τ₀.apply_apply x

/-- `τ₀` is involutive. -/
theorem involutive_τ₀ : Function.Involutive M.τ₀ := M.isPerfectMatching_τ₀.involutive

/-- Every flag differs from `M.τ₀ x`. -/
@[simp] theorem τ₀_ne (x : M.Fl) : M.τ₀ x ≠ x := M.isPerfectMatching_τ₀.apply_ne x

/-- Squaring `τ₀` gives the identity permutation. -/
theorem τ₀_mul_self : M.τ₀ * M.τ₀ = 1 := Equiv.ext M.τ₀_apply_apply

/-- The inverse of `τ₀` is `τ₀`. -/
@[simp] theorem τ₀_inv : M.τ₀⁻¹ = M.τ₀ := inv_eq_iff_mul_eq_one.mpr M.τ₀_mul_self

/-- Applying `τ₁` twice returns the original flag. -/
@[simp, grind =] theorem τ₁_apply_apply (x : M.Fl) : M.τ₁ (M.τ₁ x) = x :=
  M.isPerfectMatching_τ₁.apply_apply x

/-- `τ₁` is involutive. -/
theorem involutive_τ₁ : Function.Involutive M.τ₁ := M.isPerfectMatching_τ₁.involutive

/-- Every flag differs from `M.τ₁ x`. -/
@[simp] theorem τ₁_ne (x : M.Fl) : M.τ₁ x ≠ x := M.isPerfectMatching_τ₁.apply_ne x

/-- Squaring `τ₁` gives the identity permutation. -/
theorem τ₁_mul_self : M.τ₁ * M.τ₁ = 1 := Equiv.ext M.τ₁_apply_apply

/-- The inverse of `τ₁` is `τ₁`. -/
@[simp] theorem τ₁_inv : M.τ₁⁻¹ = M.τ₁ := inv_eq_iff_mul_eq_one.mpr M.τ₁_mul_self

/-- Applying `τ₂` twice returns the original flag. -/
@[simp, grind =] theorem τ₂_apply_apply (x : M.Fl) : M.τ₂ (M.τ₂ x) = x :=
  M.isPerfectMatching_τ₂.apply_apply x

/-- `τ₂` is involutive. -/
theorem involutive_τ₂ : Function.Involutive M.τ₂ := M.isPerfectMatching_τ₂.involutive

/-- Every flag differs from `M.τ₂ x`. -/
@[simp] theorem τ₂_ne (x : M.Fl) : M.τ₂ x ≠ x := M.isPerfectMatching_τ₂.apply_ne x

/-- Squaring `τ₂` gives the identity permutation. -/
theorem τ₂_mul_self : M.τ₂ * M.τ₂ = 1 := Equiv.ext M.τ₂_apply_apply

/-- The inverse of `τ₂` is `τ₂`. -/
@[simp] theorem τ₂_inv : M.τ₂⁻¹ = M.τ₂ := inv_eq_iff_mul_eq_one.mpr M.τ₂_mul_self

/-- Pointwise commutation of `τ₀` and `τ₂`. -/
theorem τ₀_τ₂_apply (x : M.Fl) : M.τ₀ (M.τ₂ x) = M.τ₂ (M.τ₀ x) :=
  Equiv.Perm.congr_fun M.τ₀_mul_τ₂ x

/-- `M.τ₀ (M.τ₂ x)` is distinct from `x` for every flag `x`. -/
@[simp] theorem τ₀_τ₂_ne (x : M.Fl) : M.τ₀ (M.τ₂ x) ≠ x := fun h ↦
  M.τ₀_ne_τ₂ x (by rw [← M.τ₀_apply_apply (M.τ₂ x), h])

/-- The vertex rotation permutation `τ₁ * τ₂` on flags. -/
@[expose] def vertPerm : Equiv.Perm M.Fl := M.τ₁ * M.τ₂

/-- Definitional equation for `FlagMap.vertPerm`. -/
theorem vertPerm_def : M.vertPerm = M.τ₁ * M.τ₂ := (rfl)

/-- The face boundary permutation `τ₁ * τ₀` on flags. -/
@[expose] def facePerm : Equiv.Perm M.Fl := M.τ₁ * M.τ₀

/-- Definitional equation for `FlagMap.facePerm`. -/
theorem facePerm_def : M.facePerm = M.τ₁ * M.τ₀ := (rfl)

/-- Reversal identity `τ₂ * vertPerm = vertPerm⁻¹ * τ₂`. -/
theorem τ₂_mul_vertPerm : M.τ₂ * M.vertPerm = M.vertPerm⁻¹ * M.τ₂ :=
  Equiv.ext (M.involutive_τ₁.semiconj_mul M.involutive_τ₂)

/-- Right-multiplication identity `vertPerm * τ₂ = τ₁`. -/
theorem vertPerm_mul_τ₂ : M.vertPerm * M.τ₂ = M.τ₁ := by
  rw [M.vertPerm_def, mul_assoc, M.τ₂_mul_self, mul_one]

/-- `τ₂` preserves the `SameCycle` relation of `vertPerm`. -/
theorem sameCycle_vertPerm_τ₂_iff {x y : M.Fl} :
    M.vertPerm.SameCycle (M.τ₂ x) (M.τ₂ y) ↔ M.vertPerm.SameCycle x y :=
  M.involutive_τ₁.sameCycle_apply_apply_iff M.involutive_τ₂

/-- No flag lies in the same `vertPerm`-cycle as its `τ₂`-partner. -/
theorem not_sameCycle_vertPerm_τ₂ (x : M.Fl) : ¬ M.vertPerm.SameCycle x (M.τ₂ x) :=
  M.isPerfectMatching_τ₁.not_sameCycle_self_apply M.isPerfectMatching_τ₂ x

/-- Reversal identity `τ₀ * facePerm = facePerm⁻¹ * τ₀`. -/
theorem τ₀_mul_facePerm : M.τ₀ * M.facePerm = M.facePerm⁻¹ * M.τ₀ :=
  Equiv.ext (M.involutive_τ₁.semiconj_mul M.involutive_τ₀)

/-- Right-multiplication identity `facePerm * τ₀ = τ₁`. -/
theorem facePerm_mul_τ₀ : M.facePerm * M.τ₀ = M.τ₁ := by
  rw [M.facePerm_def, mul_assoc, M.τ₀_mul_self, mul_one]

/-- `τ₀` preserves the `SameCycle` relation of `facePerm`. -/
theorem sameCycle_facePerm_τ₀_iff {x y : M.Fl} :
    M.facePerm.SameCycle (M.τ₀ x) (M.τ₀ y) ↔ M.facePerm.SameCycle x y :=
  M.involutive_τ₁.sameCycle_apply_apply_iff M.involutive_τ₀

/-- No flag lies in the same `facePerm`-cycle as its `τ₀`-partner. -/
theorem not_sameCycle_facePerm_τ₀ (x : M.Fl) : ¬ M.facePerm.SameCycle x (M.τ₀ x) :=
  M.isPerfectMatching_τ₁.not_sameCycle_self_apply M.isPerfectMatching_τ₀ x

/-! ### Corners, side-edges, directed faces, and edges -/

/-- A corner of a flag map is a `τ₁`-orbit `{x, τ₁ x}` of flags. -/
@[expose] def Corner : Type u := Quotient (SameCycle.setoid M.τ₁)

/-- Computable finiteness of `M.Corner`. -/
instance instFintypeCorner : Fintype M.Corner :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (SameCycle M.τ₁)))

/-- Computable decidable equality on `M.Corner`. -/
instance instDecidableEqCorner : DecidableEq M.Corner :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (SameCycle M.τ₁)))

/-- The corner containing a flag `x`. -/
@[expose] def cornerOf (x : M.Fl) : M.Corner := Quotient.mk (SameCycle.setoid M.τ₁) x

/-- Definitional equation for `FlagMap.cornerOf`. -/
theorem cornerOf_def (x : M.Fl) : M.cornerOf x = Quotient.mk (SameCycle.setoid M.τ₁) x := (rfl)

/-- Every corner is represented by a flag. -/
theorem cornerOf_surjective : Function.Surjective M.cornerOf := Quotient.mk_surjective

/-- Applying `τ₁` preserves the corner of a flag. -/
@[simp] theorem cornerOf_τ₁ (x : M.Fl) : M.cornerOf (M.τ₁ x) = M.cornerOf x :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (SameCycle.refl M.τ₁ x))

/-- Two flags determine the same corner iff they are equal or related by `τ₁`. -/
theorem cornerOf_eq_cornerOf_iff {x y : M.Fl} : M.cornerOf x = M.cornerOf y ↔ x = y ∨ x = M.τ₁ y :=
  Quotient.eq.trans (M.involutive_τ₁.sameCycle_iff x y)

/-- Every corner has exactly two flags. -/
theorem card_corner_fiber (c : M.Corner) :
    (Finset.univ.filter fun x : M.Fl ↦ M.cornerOf x = c).card = 2 :=
  card_perm_fiber M.isPerfectMatching_τ₁ M.cornerOf M.cornerOf_surjective
    (fun _ _ ↦ M.cornerOf_eq_cornerOf_iff) c

/-- The number of corners of a flag map. -/
@[expose] def cornerCount : ℕ := Fintype.card M.Corner

/-- Definitional equation for `FlagMap.cornerCount`. -/
theorem cornerCount_def : M.cornerCount = Fintype.card M.Corner := (rfl)

/-- Twice the number of corners equals the number of flags. -/
theorem two_mul_cornerCount : 2 * M.cornerCount = Fintype.card M.Fl :=
  mul_card_of_fiber 2 M.cornerOf M.card_corner_fiber

/-- A side-edge (half-edge side) of a flag map is a `τ₀`-orbit `{x, τ₀ x}` of flags. -/
@[expose] def SideEdge : Type u := Quotient (SameCycle.setoid M.τ₀)

/-- Computable finiteness of `M.SideEdge`. -/
instance instFintypeSideEdge : Fintype M.SideEdge :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (SameCycle M.τ₀)))

/-- Computable decidable equality on `M.SideEdge`. -/
instance instDecidableEqSideEdge : DecidableEq M.SideEdge :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (SameCycle M.τ₀)))

/-- The side-edge containing a flag `x`. -/
@[expose] def sideEdgeOf (x : M.Fl) : M.SideEdge := Quotient.mk (SameCycle.setoid M.τ₀) x

/-- Definitional equation for `FlagMap.sideEdgeOf`. -/
theorem sideEdgeOf_def (x : M.Fl) : M.sideEdgeOf x = Quotient.mk (SameCycle.setoid M.τ₀) x := (rfl)

/-- Every side-edge is represented by a flag. -/
theorem sideEdgeOf_surjective : Function.Surjective M.sideEdgeOf := Quotient.mk_surjective

/-- Applying `τ₀` preserves the side-edge of a flag. -/
@[simp] theorem sideEdgeOf_τ₀ (x : M.Fl) : M.sideEdgeOf (M.τ₀ x) = M.sideEdgeOf x :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (SameCycle.refl M.τ₀ x))

/-- Two flags determine the same side-edge iff they are equal or related by `τ₀`. -/
theorem sideEdgeOf_eq_sideEdgeOf_iff {x y : M.Fl} :
    M.sideEdgeOf x = M.sideEdgeOf y ↔ x = y ∨ x = M.τ₀ y :=
  Quotient.eq.trans (M.involutive_τ₀.sameCycle_iff x y)

/-- Every side-edge has exactly two flags. -/
theorem card_sideEdge_fiber (s : M.SideEdge) :
    (Finset.univ.filter fun x : M.Fl ↦ M.sideEdgeOf x = s).card = 2 :=
  card_perm_fiber M.isPerfectMatching_τ₀ M.sideEdgeOf M.sideEdgeOf_surjective
    (fun _ _ ↦ M.sideEdgeOf_eq_sideEdgeOf_iff) s

/-- The number of side-edges of a flag map. -/
@[expose] def sideEdgeCount : ℕ := Fintype.card M.SideEdge

/-- Definitional equation for `FlagMap.sideEdgeCount`. -/
theorem sideEdgeCount_def : M.sideEdgeCount = Fintype.card M.SideEdge := (rfl)

/-- Twice the number of side-edges equals the number of flags. -/
theorem two_mul_sideEdgeCount : 2 * M.sideEdgeCount = Fintype.card M.Fl :=
  mul_card_of_fiber 2 M.sideEdgeOf M.card_sideEdge_fiber

/-- A directed face of a flag map is a cycle of `facePerm = τ₁ * τ₀` on flags. -/
@[expose] def DirFace : Type u := Quotient (SameCycle.setoid M.facePerm)

/-- Computable finiteness of `M.DirFace`. -/
instance instFintypeDirFace : Fintype M.DirFace :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (SameCycle M.facePerm)))

/-- Computable decidable equality on `M.DirFace`. -/
instance instDecidableEqDirFace : DecidableEq M.DirFace :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (SameCycle M.facePerm)))

/-- The directed face containing a flag `x`. -/
@[expose] def dirFaceOf (x : M.Fl) : M.DirFace := Quotient.mk (SameCycle.setoid M.facePerm) x

/-- Definitional equation for `FlagMap.dirFaceOf`. -/
theorem dirFaceOf_def (x : M.Fl) :
    M.dirFaceOf x = Quotient.mk (SameCycle.setoid M.facePerm) x := (rfl)

/-- Every directed face is represented by a flag. -/
theorem dirFaceOf_surjective : Function.Surjective M.dirFaceOf := Quotient.mk_surjective

/-- Stepping along `facePerm` preserves the directed face of a flag. -/
@[simp] theorem dirFaceOf_facePerm (x : M.Fl) : M.dirFaceOf (M.facePerm x) = M.dirFaceOf x :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (SameCycle.refl M.facePerm x))

/-- Two flags lie on the same directed face iff they lie in the same cycle of `facePerm`. -/
theorem dirFaceOf_eq_dirFaceOf_iff {x y : M.Fl} :
    M.dirFaceOf x = M.dirFaceOf y ↔ M.facePerm.SameCycle x y := Quotient.eq

/-- The degree (length) of a directed face `df`. -/
def dirFaceDegree (df : M.DirFace) : ℕ :=
  (Finset.univ.filter fun x : M.Fl ↦ M.dirFaceOf x = df).card

/-- Definitional equation for `FlagMap.dirFaceDegree`. -/
theorem dirFaceDegree_def (df : M.DirFace) :
    M.dirFaceDegree df = (Finset.univ.filter fun x : M.Fl ↦ M.dirFaceOf x = df).card := (rfl)

/-- Every directed face has positive degree. -/
theorem dirFaceDegree_pos (df : M.DirFace) : 0 < M.dirFaceDegree df := by
  obtain ⟨x, rfl⟩ := M.dirFaceOf_surjective df
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩

/-- Every directed face degree is nonzero. -/
instance instNeZeroDirFaceDegree (df : M.DirFace) : NeZero (M.dirFaceDegree df) :=
  ⟨(M.dirFaceDegree_pos df).ne'⟩

/-- The degree of `M.dirFaceOf x` equals the minimal positive period of `x` under `facePerm`. -/
theorem dirFaceDegree_dirFaceOf_eq_minimalPeriod (x : M.Fl) :
    M.dirFaceDegree (M.dirFaceOf x) = Function.minimalPeriod M.facePerm x := by
  rw [M.dirFaceDegree_def, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
      M.dirFaceOf_eq_dirFaceOf_iff.trans Equiv.Perm.sameCycle_comm),
    ← Set.ncard_ofPred, M.facePerm.ncard_setOf_sameCycle x]

/-- The sum of all directed face degrees equals the number of flags. -/
theorem sum_dirFaceDegree : ∑ df : M.DirFace, M.dirFaceDegree df = Fintype.card M.Fl :=
  sum_filter_eq_card M.dirFaceOf

/-- Cyclic enumeration of the flags around the directed face of `x₀`. -/
noncomputable def dirFaceCycleEquiv (x₀ : M.Fl) :
    Fin (M.dirFaceDegree (M.dirFaceOf x₀)) ≃ {x : M.Fl // M.dirFaceOf x = M.dirFaceOf x₀} :=
  fiberCycleEquiv M.dirFaceOf M.facePerm x₀ (M.dirFaceDegree (M.dirFaceOf x₀))
    (fun _ ↦ M.dirFaceOf_eq_dirFaceOf_iff) (M.dirFaceDegree_dirFaceOf_eq_minimalPeriod x₀)

/-- Pointwise evaluation of `FlagMap.dirFaceCycleEquiv`. -/
@[simp, grind =] theorem dirFaceCycleEquiv_apply_val (x₀ : M.Fl)
    (i : Fin (M.dirFaceDegree (M.dirFaceOf x₀))) :
    (M.dirFaceCycleEquiv x₀ i).val = (M.facePerm ^ i.val) x₀ := (rfl)

/-- Advancing the cyclic index by `1` in `dirFaceCycleEquiv` applies `facePerm`. -/
theorem dirFaceCycleEquiv_add_one (x₀ : M.Fl) (i : Fin (M.dirFaceDegree (M.dirFaceOf x₀))) :
    (M.dirFaceCycleEquiv x₀ (i + 1)).val = M.facePerm (M.dirFaceCycleEquiv x₀ i).val := by
  simp only [dirFaceCycleEquiv_apply_val, Equiv.Perm.coe_pow]
  rw [show (i + 1).val = (i.val + 1) % Function.minimalPeriod M.facePerm x₀ by
      rw [← M.dirFaceDegree_dirFaceOf_eq_minimalPeriod, Fin.val_add, Fin.val_one']; simp,
    Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']

/-- The equivalence relation generated by `τ₀` and `τ₂`, partitioning flags into `4`-flag
edges. -/
@[expose] def edgeSetoid : Setoid M.Fl where
  r x y := y = x ∨ y = M.τ₀ x ∨ y = M.τ₂ x ∨ y = M.τ₀ (M.τ₂ x)
  iseqv := ⟨fun _ ↦ Or.inl rfl, fun {x y} h ↦ by
    rcases h with rfl | rfl | rfl | rfl <;>
      simp [M.τ₀_apply_apply, M.τ₂_apply_apply, M.τ₀_τ₂_apply],
    fun {x y z} hxy hyz ↦ by
      rcases hyz with rfl | rfl | rfl | rfl
      · exact hxy
      · rcases hxy with rfl | rfl | rfl | rfl <;> simp [M.τ₀_apply_apply]
      · rcases hxy with rfl | rfl | rfl | rfl <;> simp [M.τ₂_apply_apply, ← M.τ₀_τ₂_apply]
      · rcases hxy with rfl | rfl | rfl | rfl <;>
          simp [M.τ₀_apply_apply, M.τ₂_apply_apply, M.τ₀_τ₂_apply]⟩

/-- Computable decidability of `M.edgeSetoid`. -/
instance instDecidableRelEdgeSetoid : DecidableRel M.edgeSetoid.r := fun x y ↦
  inferInstanceAs (Decidable (y = x ∨ y = M.τ₀ x ∨ y = M.τ₂ x ∨ y = M.τ₀ (M.τ₂ x)))

/-- An undirected edge of a flag map is a `4`-flag orbit of `⟨τ₀, τ₂⟩`. -/
@[expose] def Edge : Type u := Quotient M.edgeSetoid

/-- Computable finiteness of `M.Edge`. -/
instance instFintypeEdge : Fintype M.Edge :=
  @Quotient.fintype _ _ M.edgeSetoid M.instDecidableRelEdgeSetoid

/-- Computable decidable equality on `M.Edge`. -/
instance instDecidableEqEdge : DecidableEq M.Edge :=
  @Quotient.decidableEq _ _ M.instDecidableRelEdgeSetoid

/-- The undirected edge containing a flag `x`. -/
@[expose] def edgeOf (x : M.Fl) : M.Edge := Quotient.mk M.edgeSetoid x

/-- Definitional equation for `FlagMap.edgeOf`. -/
theorem edgeOf_def (x : M.Fl) : M.edgeOf x = Quotient.mk M.edgeSetoid x := (rfl)

/-- Every edge is represented by a flag. -/
theorem edgeOf_surjective : Function.Surjective M.edgeOf := Quotient.mk_surjective

/-- Applying `τ₀` preserves the edge of a flag. -/
@[simp] theorem edgeOf_τ₀ (x : M.Fl) : M.edgeOf (M.τ₀ x) = M.edgeOf x :=
  (Quotient.sound (Or.inr (Or.inl rfl))).symm

/-- Applying `τ₂` preserves the edge of a flag. -/
@[simp] theorem edgeOf_τ₂ (x : M.Fl) : M.edgeOf (M.τ₂ x) = M.edgeOf x :=
  (Quotient.sound (Or.inr (Or.inr (Or.inl rfl)))).symm

/-- Two flags belong to the same edge iff one lies in `{x, τ₀ x, τ₂ x, τ₀ (τ₂ x)}`. -/
theorem edgeOf_eq_edgeOf_iff {x y : M.Fl} :
    M.edgeOf x = M.edgeOf y ↔ y = x ∨ y = M.τ₀ x ∨ y = M.τ₂ x ∨ y = M.τ₀ (M.τ₂ x) := Quotient.eq

/-- Every edge contains exactly four flags. -/
theorem card_edge_fiber (e : M.Edge) :
    (Finset.univ.filter fun x : M.Fl ↦ M.edgeOf x = e).card = 4 := by
  obtain ⟨x₀, rfl⟩ := M.edgeOf_surjective e
  rw [show (Finset.univ.filter fun x : M.Fl ↦ M.edgeOf x = M.edgeOf x₀) =
      {x₀, M.τ₀ x₀, M.τ₂ x₀, M.τ₀ (M.τ₂ x₀)} by ext x; simp [eq_comm, M.edgeOf_eq_edgeOf_iff],
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [(M.τ₀_ne (M.τ₂ x₀)).symm]
  · simp [M.τ₀_ne_τ₂ x₀, M.τ₀.injective.ne (M.τ₂_ne x₀).symm]
  · simp [(M.τ₀_ne x₀).symm, (M.τ₂_ne x₀).symm, (M.τ₀_τ₂_ne x₀).symm]

/-- The number of edges of a flag map. -/
@[expose] def edgeCount : ℕ := Fintype.card M.Edge

/-- Definitional equation for `FlagMap.edgeCount`. -/
theorem edgeCount_def : M.edgeCount = Fintype.card M.Edge := (rfl)

/-- Four times the edge count equals the number of flags. -/
theorem four_mul_edgeCount : 4 * M.edgeCount = Fintype.card M.Fl :=
  mul_card_of_fiber 4 M.edgeOf M.card_edge_fiber

/-- The side-edge count is twice the edge count. -/
theorem sideEdgeCount_eq_two_mul_edgeCount : M.sideEdgeCount = 2 * M.edgeCount := by
  have := M.two_mul_sideEdgeCount; have := M.four_mul_edgeCount; omega

/-- The corner count is twice the edge count. -/
theorem cornerCount_eq_two_mul_edgeCount : M.cornerCount = 2 * M.edgeCount := by
  have := M.two_mul_cornerCount; have := M.four_mul_edgeCount; omega

/-- A side-edge descends to its underlying edge. -/
def sideEdgeEdge : M.SideEdge → M.Edge :=
  Quotient.lift M.edgeOf fun _ _ h ↦
    ((M.involutive_τ₀.sameCycle_iff _ _).mp h).elim (fun h ↦ h ▸ rfl) fun h ↦ h ▸ M.edgeOf_τ₀ _

/-- `sideEdgeEdge` maps `M.sideEdgeOf x` to `M.edgeOf x`. -/
@[simp] theorem sideEdgeEdge_sideEdgeOf (x : M.Fl) :
    M.sideEdgeEdge (M.sideEdgeOf x) = M.edgeOf x := (rfl)

/-- `sideEdgeEdge` is surjective. -/
theorem sideEdgeEdge_surjective : Function.Surjective M.sideEdgeEdge := fun e ↦ by
  obtain ⟨x, rfl⟩ := M.edgeOf_surjective e; exact ⟨M.sideEdgeOf x, rfl⟩

/-! ### Vertices, corner projection, and vertex degrees -/

/-- The vertex equivalence relation on flags, identifying a `vertPerm`-cycle with its
`τ₂`-reversal. -/
def vertSetoid : Setoid M.Fl :=
  symSetoid M.vertPerm M.τ₂ M.sameCycle_vertPerm_τ₂_iff M.involutive_τ₂

/-- Computable decidability of `M.vertSetoid`. -/
instance instDecidableRelVertSetoid : DecidableRel M.vertSetoid.r := fun x y ↦
  inferInstanceAs (Decidable (M.vertPerm.SameCycle x y ∨ M.vertPerm.SameCycle (M.τ₂ x) y))

/-- A vertex of a flag map is an equivalence class of `vertSetoid` on flags. -/
@[expose] def Vertex : Type u := Quotient M.vertSetoid

/-- Computable finiteness of `M.Vertex`. -/
instance instFintypeVertex : Fintype M.Vertex :=
  @Quotient.fintype _ _ M.vertSetoid M.instDecidableRelVertSetoid

/-- Computable decidable equality on `M.Vertex`. -/
instance instDecidableEqVertex : DecidableEq M.Vertex :=
  @Quotient.decidableEq _ _ M.instDecidableRelVertSetoid

/-- The vertex incident to a flag `x`. -/
@[expose] def vertexOf (x : M.Fl) : M.Vertex := Quotient.mk M.vertSetoid x

/-- Definitional equation for `FlagMap.vertexOf`. -/
theorem vertexOf_def (x : M.Fl) : M.vertexOf x = Quotient.mk M.vertSetoid x := (rfl)

/-- Every vertex is represented by a flag. -/
theorem vertexOf_surjective : Function.Surjective M.vertexOf := Quotient.mk_surjective

/-- Applying `τ₂` preserves the vertex of a flag. -/
@[simp] theorem vertexOf_τ₂ (x : M.Fl) : M.vertexOf (M.τ₂ x) = M.vertexOf x :=
  (Quotient.sound (Or.inr (SameCycle.refl M.vertPerm (M.τ₂ x)))).symm

/-- Applying `τ₁` preserves the vertex of a flag. -/
@[simp] theorem vertexOf_τ₁ (x : M.Fl) : M.vertexOf (M.τ₁ x) = M.vertexOf x := by
  refine (Quotient.sound (Or.inr ⟨1, ?_⟩)).symm; simp [M.vertPerm_def, M.τ₂_apply_apply]

/-- Stepping along `vertPerm` preserves the vertex of a flag. -/
@[simp] theorem vertexOf_vertPerm (x : M.Fl) : M.vertexOf (M.vertPerm x) = M.vertexOf x :=
  (Quotient.sound (Or.inl ⟨1, by simp⟩)).symm

/-- Two flags belong to the same vertex iff they lie in the same `vertPerm`-cycle up to `τ₂`. -/
theorem vertexOf_eq_vertexOf_iff {x y : M.Fl} :
    M.vertexOf x = M.vertexOf y ↔ M.vertPerm.SameCycle x y ∨ M.vertPerm.SameCycle (M.τ₂ x) y :=
  Quotient.eq

/-- The number of vertices of a flag map. -/
@[expose] def vertexCount : ℕ := Fintype.card M.Vertex

/-- Definitional equation for `FlagMap.vertexCount`. -/
theorem vertexCount_def : M.vertexCount = Fintype.card M.Vertex := (rfl)

/-- Every corner lies at a well-defined vertex. -/
def cornerVertex : M.Corner → M.Vertex :=
  Quotient.lift M.vertexOf fun _ _ h ↦
    ((M.involutive_τ₁.sameCycle_iff _ _).mp h).elim (fun h ↦ h ▸ rfl) fun h ↦ h ▸ M.vertexOf_τ₁ _

/-- `cornerVertex` sends `M.cornerOf x` to `M.vertexOf x`. -/
@[simp] theorem cornerVertex_cornerOf (x : M.Fl) :
    M.cornerVertex (M.cornerOf x) = M.vertexOf x := (rfl)

/-- `cornerVertex` is surjective. -/
theorem cornerVertex_surjective : Function.Surjective M.cornerVertex := fun v ↦ by
  obtain ⟨x, rfl⟩ := M.vertexOf_surjective v; exact ⟨M.cornerOf x, rfl⟩

/-- The degree (valency) of a vertex `v`, counted as the number of corners incident to `v`. -/
def vertexDegree (v : M.Vertex) : ℕ :=
  (Finset.univ.filter fun c : M.Corner ↦ M.cornerVertex c = v).card

/-- Definitional equation for `FlagMap.vertexDegree`. -/
theorem vertexDegree_def (v : M.Vertex) :
    M.vertexDegree v = (Finset.univ.filter fun c : M.Corner ↦ M.cornerVertex c = v).card := (rfl)

/-- Every vertex has positive degree. -/
theorem vertexDegree_pos (v : M.Vertex) : 0 < M.vertexDegree v := by
  obtain ⟨c, hc⟩ := M.cornerVertex_surjective v
  exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩

/-- Every vertex degree is nonzero. -/
instance instNeZeroVertexDegree (v : M.Vertex) : NeZero (M.vertexDegree v) :=
  ⟨(M.vertexDegree_pos v).ne'⟩

/-- Each vertex is incident to `2 * M.vertexDegree v` flags. -/
theorem card_vertex_fiber (v : M.Vertex) :
    (Finset.univ.filter fun x : M.Fl ↦ M.vertexOf x = v).card = 2 * M.vertexDegree v :=
  card_fiber_eq_two_mul_proj M.cornerOf M.cornerVertex M.card_corner_fiber v

/-- The degree of `M.vertexOf x₀` equals the minimal positive period of `x₀` under `vertPerm`. -/
theorem vertexDegree_vertexOf_eq_minimalPeriod (x₀ : M.Fl) :
    M.vertexDegree (M.vertexOf x₀) = Function.minimalPeriod M.vertPerm x₀ :=
  deg_eq_minimalPeriod_of_involutivePair M.involutive_τ₁ M.involutive_τ₂
    M.not_sameCycle_vertPerm_τ₂ x₀ (M.vertexDegree (M.vertexOf x₀))
    (by simpa only [M.vertexOf_eq_vertexOf_iff, M.vertPerm_def] using
      M.card_vertex_fiber (M.vertexOf x₀))

/-- The sum of vertex degrees equals the number of corners. -/
theorem sum_vertexDegree_eq_cornerCount : ∑ v : M.Vertex, M.vertexDegree v = M.cornerCount :=
  M.cornerCount_def ▸ sum_filter_eq_card M.cornerVertex

/-- The sum of vertex degrees equals twice the number of edges. -/
theorem sum_vertexDegree_eq_two_mul_edgeCount :
    ∑ v : M.Vertex, M.vertexDegree v = 2 * M.edgeCount :=
  M.sum_vertexDegree_eq_cornerCount.trans M.cornerCount_eq_two_mul_edgeCount

/-! ### Undirected faces, face projections, and face degrees -/

/-- The face equivalence relation on flags, identifying a `facePerm`-cycle with its
`τ₀`-reversal. -/
def faceSetoid : Setoid M.Fl :=
  symSetoid M.facePerm M.τ₀ M.sameCycle_facePerm_τ₀_iff M.involutive_τ₀

/-- Computable decidability of `M.faceSetoid`. -/
instance instDecidableRelFaceSetoid : DecidableRel M.faceSetoid.r := fun x y ↦
  inferInstanceAs (Decidable (M.facePerm.SameCycle x y ∨ M.facePerm.SameCycle (M.τ₀ x) y))

/-- An undirected face of a flag map is an equivalence class of `faceSetoid` on flags. -/
@[expose] def Face : Type u := Quotient M.faceSetoid

/-- Computable finiteness of `M.Face`. -/
instance instFintypeFace : Fintype M.Face :=
  @Quotient.fintype _ _ M.faceSetoid M.instDecidableRelFaceSetoid

/-- Computable decidable equality on `M.Face`. -/
instance instDecidableEqFace : DecidableEq M.Face :=
  @Quotient.decidableEq _ _ M.instDecidableRelFaceSetoid

/-- The face containing a flag `x`. -/
@[expose] def faceOf (x : M.Fl) : M.Face := Quotient.mk M.faceSetoid x

/-- Definitional equation for `FlagMap.faceOf`. -/
theorem faceOf_def (x : M.Fl) : M.faceOf x = Quotient.mk M.faceSetoid x := (rfl)

/-- Every face is represented by a flag. -/
theorem faceOf_surjective : Function.Surjective M.faceOf := Quotient.mk_surjective

/-- Applying `τ₀` preserves the face of a flag. -/
@[simp] theorem faceOf_τ₀ (x : M.Fl) : M.faceOf (M.τ₀ x) = M.faceOf x :=
  (Quotient.sound (Or.inr (SameCycle.refl M.facePerm (M.τ₀ x)))).symm

/-- Applying `τ₁` preserves the face of a flag. -/
@[simp] theorem faceOf_τ₁ (x : M.Fl) : M.faceOf (M.τ₁ x) = M.faceOf x := by
  refine (Quotient.sound (Or.inr ⟨1, ?_⟩)).symm; simp [M.facePerm_def, M.τ₀_apply_apply]

/-- Stepping along `facePerm` preserves the face of a flag. -/
@[simp] theorem faceOf_facePerm (x : M.Fl) : M.faceOf (M.facePerm x) = M.faceOf x :=
  (Quotient.sound (Or.inl ⟨1, by simp⟩)).symm

/-- Two flags belong to the same face iff they lie in the same `facePerm`-cycle up to `τ₀`. -/
theorem faceOf_eq_faceOf_iff {x y : M.Fl} :
    M.faceOf x = M.faceOf y ↔ M.facePerm.SameCycle x y ∨ M.facePerm.SameCycle (M.τ₀ x) y :=
  Quotient.eq

/-- The number of undirected faces of a flag map. -/
@[expose] def faceCount : ℕ := Fintype.card M.Face

/-- Definitional equation for `FlagMap.faceCount`. -/
theorem faceCount_def : M.faceCount = Fintype.card M.Face := (rfl)

/-- Every side-edge lies on a well-defined face. -/
def sideEdgeFace : M.SideEdge → M.Face :=
  Quotient.lift M.faceOf fun _ _ h ↦
    ((M.involutive_τ₀.sameCycle_iff _ _).mp h).elim (fun h ↦ h ▸ rfl) fun h ↦ h ▸ M.faceOf_τ₀ _

/-- `sideEdgeFace` sends `M.sideEdgeOf x` to `M.faceOf x`. -/
@[simp] theorem sideEdgeFace_sideEdgeOf (x : M.Fl) :
    M.sideEdgeFace (M.sideEdgeOf x) = M.faceOf x := (rfl)

/-- `sideEdgeFace` is surjective. -/
theorem sideEdgeFace_surjective : Function.Surjective M.sideEdgeFace := fun f ↦ by
  obtain ⟨x, rfl⟩ := M.faceOf_surjective f; exact ⟨M.sideEdgeOf x, rfl⟩

/-- Every directed face projects to its underlying undirected face. -/
def dirFaceFace : M.DirFace → M.Face :=
  Quotient.lift M.faceOf fun _ _ h ↦ Quotient.sound (Or.inl h)

/-- `dirFaceFace` sends `M.dirFaceOf x` to `M.faceOf x`. -/
@[simp] theorem dirFaceFace_dirFaceOf (x : M.Fl) : M.dirFaceFace (M.dirFaceOf x) = M.faceOf x :=
  (rfl)

/-- `dirFaceFace` is surjective. -/
theorem dirFaceFace_surjective : Function.Surjective M.dirFaceFace := fun f ↦ by
  obtain ⟨x, rfl⟩ := M.faceOf_surjective f; exact ⟨M.dirFaceOf x, rfl⟩

/-- Reversal of a directed face, induced by `τ₀`. -/
def dirFaceRev : M.DirFace → M.DirFace :=
  Quotient.map M.τ₀ fun _ _ h ↦ M.sameCycle_facePerm_τ₀_iff.mpr h

/-- `dirFaceRev` sends `M.dirFaceOf x` to `M.dirFaceOf (M.τ₀ x)`. -/
@[simp] theorem dirFaceRev_dirFaceOf (x : M.Fl) :
    M.dirFaceRev (M.dirFaceOf x) = M.dirFaceOf (M.τ₀ x) := (rfl)

/-- Reversing a directed face twice returns the original directed face. -/
@[simp] theorem dirFaceRev_apply_apply (df : M.DirFace) : M.dirFaceRev (M.dirFaceRev df) = df := by
  obtain ⟨x, rfl⟩ := M.dirFaceOf_surjective df; simp [M.τ₀_apply_apply]

/-- `dirFaceRev` fixes the underlying undirected face. -/
@[simp] theorem dirFaceFace_dirFaceRev (df : M.DirFace) :
    M.dirFaceFace (M.dirFaceRev df) = M.dirFaceFace df := by
  obtain ⟨x, rfl⟩ := M.dirFaceOf_surjective df; simp

/-- No directed face equals its own reversal. -/
@[simp] theorem dirFaceRev_ne (df : M.DirFace) : M.dirFaceRev df ≠ df := by
  obtain ⟨x, rfl⟩ := M.dirFaceOf_surjective df
  exact fun h ↦ M.not_sameCycle_facePerm_τ₀ x (M.dirFaceOf_eq_dirFaceOf_iff.mp h).symm

/-- On any nonempty flag map, `dirFaceRev` is not the identity map. -/
theorem dirFaceRev_ne_id [Nonempty M.Fl] : M.dirFaceRev ≠ id := fun h ↦ by
  obtain ⟨x⟩ := ‹Nonempty M.Fl›; exact M.dirFaceRev_ne (M.dirFaceOf x) (congrFun h _)

/-- Two directed faces project to the same undirected face iff equal or mutually reverse. -/
theorem dirFaceFace_eq_iff (df₁ df₂ : M.DirFace) :
    M.dirFaceFace df₁ = M.dirFaceFace df₂ ↔ df₁ = df₂ ∨ df₁ = M.dirFaceRev df₂ := by
  obtain ⟨x, rfl⟩ := M.dirFaceOf_surjective df₁
  obtain ⟨y, rfl⟩ := M.dirFaceOf_surjective df₂
  simp only [dirFaceFace_dirFaceOf, dirFaceRev_dirFaceOf, M.faceOf_eq_faceOf_iff,
    M.dirFaceOf_eq_dirFaceOf_iff]
  exact or_congr Iff.rfl (by rw [← M.sameCycle_facePerm_τ₀_iff, M.τ₀_apply_apply])

/-- Every face has exactly two directed faces above it (`dirFaceFace` is `2`-to-`1`). -/
theorem card_dirFaceFace_fiber (f : M.Face) :
    (Finset.univ.filter fun df : M.DirFace ↦ M.dirFaceFace df = f).card = 2 := by
  obtain ⟨df₀, rfl⟩ := M.dirFaceFace_surjective f
  rw [show (Finset.univ.filter fun df : M.DirFace ↦ M.dirFaceFace df = M.dirFaceFace df₀) =
      {df₀, M.dirFaceRev df₀} by ext df; simp [M.dirFaceFace_eq_iff]]
  exact Finset.card_pair (M.dirFaceRev_ne df₀).symm

/-- The degree (boundary length) of a face `f`, counted as the number of side-edges around `f`. -/
def faceDegree (f : M.Face) : ℕ :=
  (Finset.univ.filter fun s : M.SideEdge ↦ M.sideEdgeFace s = f).card

/-- Definitional equation for `FlagMap.faceDegree`. -/
theorem faceDegree_def (f : M.Face) :
    M.faceDegree f = (Finset.univ.filter fun s : M.SideEdge ↦ M.sideEdgeFace s = f).card := (rfl)

/-- Every face has positive degree. -/
theorem faceDegree_pos (f : M.Face) : 0 < M.faceDegree f := by
  obtain ⟨s, hs⟩ := M.sideEdgeFace_surjective f
  exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩

/-- Every face degree is nonzero. -/
instance instNeZeroFaceDegree (f : M.Face) : NeZero (M.faceDegree f) :=
  ⟨(M.faceDegree_pos f).ne'⟩

/-- Each face is incident to `2 * M.faceDegree f` flags. -/
theorem card_face_fiber (f : M.Face) :
    (Finset.univ.filter fun x : M.Fl ↦ M.faceOf x = f).card = 2 * M.faceDegree f :=
  card_fiber_eq_two_mul_proj M.sideEdgeOf M.sideEdgeFace M.card_sideEdge_fiber f

/-- The degree of `M.faceOf x₀` equals the minimal positive period of `x₀` under `facePerm`. -/
theorem faceDegree_faceOf_eq_minimalPeriod (x₀ : M.Fl) :
    M.faceDegree (M.faceOf x₀) = Function.minimalPeriod M.facePerm x₀ :=
  deg_eq_minimalPeriod_of_involutivePair M.involutive_τ₁ M.involutive_τ₀
    M.not_sameCycle_facePerm_τ₀ x₀ (M.faceDegree (M.faceOf x₀))
    (by simpa only [M.faceOf_eq_faceOf_iff, M.facePerm_def] using
      M.card_face_fiber (M.faceOf x₀))

/-- Every directed face has the same degree as its underlying undirected face. -/
theorem faceDegree_dirFaceFace (df : M.DirFace) :
    M.faceDegree (M.dirFaceFace df) = M.dirFaceDegree df := by
  obtain ⟨x, rfl⟩ := M.dirFaceOf_surjective df
  rw [M.dirFaceFace_dirFaceOf, M.faceDegree_faceOf_eq_minimalPeriod,
    M.dirFaceDegree_dirFaceOf_eq_minimalPeriod]

/-- Reversing a directed face preserves its degree. -/
@[simp] theorem dirFaceDegree_dirFaceRev (df : M.DirFace) :
    M.dirFaceDegree (M.dirFaceRev df) = M.dirFaceDegree df := by
  rw [← M.faceDegree_dirFaceFace, M.dirFaceFace_dirFaceRev, M.faceDegree_dirFaceFace]

/-- The sum of face degrees equals the number of side-edges. -/
theorem sum_faceDegree_eq_sideEdgeCount : ∑ f : M.Face, M.faceDegree f = M.sideEdgeCount :=
  M.sideEdgeCount_def ▸ sum_filter_eq_card M.sideEdgeFace

/-- The sum of face degrees equals twice the number of edges. -/
theorem sum_faceDegree_eq_two_mul_edgeCount :
    ∑ f : M.Face, M.faceDegree f = 2 * M.edgeCount :=
  M.sum_faceDegree_eq_sideEdgeCount.trans M.sideEdgeCount_eq_two_mul_edgeCount

/-! ### Map predicates: cubicity, facial looplessness, and orientability -/

/-- A flag map is cubic (`3`-valent) when every vertex has degree `3`. -/
def IsCubic (M : FlagMap.{u}) : Prop := ∀ v : M.Vertex, M.vertexDegree v = 3

/-- Defining equivalence for `FlagMap.IsCubic`. -/
@[grind =] theorem isCubic_iff : M.IsCubic ↔ ∀ v : M.Vertex, M.vertexDegree v = 3 := Iff.rfl

/-- In a cubic flag map, `3 * vertexCount = 2 * edgeCount`. -/
theorem IsCubic.three_mul_vertexCount_eq_two_mul_edgeCount {M : FlagMap.{u}} (hM : M.IsCubic) :
    3 * M.vertexCount = 2 * M.edgeCount := by
  simpa [Finset.sum_congr rfl fun v _ ↦ hM v, ← M.vertexCount_def, mul_comm] using
    M.sum_vertexDegree_eq_two_mul_edgeCount

/-- In a cubic flag map, the corner count is `3 * vertexCount`. -/
theorem IsCubic.cornerCount_eq_three_mul_vertexCount {M : FlagMap.{u}} (hM : M.IsCubic) :
    M.cornerCount = 3 * M.vertexCount :=
  M.cornerCount_eq_two_mul_edgeCount.trans hM.three_mul_vertexCount_eq_two_mul_edgeCount.symm

/-- In a cubic flag map, the vertex permutation satisfies `vertPerm ^ 3 = 1`. -/
theorem IsCubic.vertPerm_pow_three {M : FlagMap.{u}} (hM : M.IsCubic) : M.vertPerm ^ 3 = 1 := by
  ext x
  rw [Equiv.Perm.coe_pow, ← hM (M.vertexOf x), M.vertexDegree_vertexOf_eq_minimalPeriod x,
    Function.iterate_minimalPeriod, Equiv.Perm.one_apply]

/-- In a cubic flag map, every vertex has exactly `3` incident corners. -/
theorem IsCubic.cornerVertex_fiber_card {M : FlagMap.{u}} (hM : M.IsCubic) (v : M.Vertex) :
    (Finset.univ.filter fun c : M.Corner ↦ M.cornerVertex c = v).card = 3 := hM v

/-- A flag map is facially loopless when every edge separates two distinct faces. -/
def IsFaciallyLoopless (M : FlagMap.{u}) : Prop := ∀ x : M.Fl, M.faceOf (M.τ₂ x) ≠ M.faceOf x

/-- Defining equivalence for `FlagMap.IsFaciallyLoopless`. -/
@[grind =] theorem isFaciallyLoopless_iff :
    M.IsFaciallyLoopless ↔ ∀ x : M.Fl, M.faceOf (M.τ₂ x) ≠ M.faceOf x := Iff.rfl

/-- A flag map is orientable when its flags admit a bipartition flipped by `τ₀`, `τ₁`, `τ₂`. -/
def IsOrientable (M : FlagMap.{u}) : Prop :=
  ∃ ori : M.Fl → Bool,
    (∀ x, ori (M.τ₀ x) = !ori x) ∧ (∀ x, ori (M.τ₁ x) = !ori x) ∧ (∀ x, ori (M.τ₂ x) = !ori x)

/-- Defining equivalence for `FlagMap.IsOrientable`. -/
@[grind =] theorem isOrientable_iff :
    M.IsOrientable ↔ ∃ ori : M.Fl → Bool, (∀ x, ori (M.τ₀ x) = !ori x) ∧
      (∀ x, ori (M.τ₁ x) = !ori x) ∧ (∀ x, ori (M.τ₂ x) = !ori x) := Iff.rfl

/-- Minimal non-orientable `4`-flag map on the real projective plane (`1` vertex, `1` edge,
`1` face, Euler characteristic `1`). -/
@[expose] def rp2Loop : FlagMap.{0} :=
  let τ₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  let τ₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let mod2 (σ τ : Equiv.Perm (Fin 4)) (hsq : σ ^ 2 = 1) (h0 : ∀ x, τ x ≠ x)
      (h1 : ∀ x, σ (τ x) ≠ x) (x : Fin 4) (n : ℕ) : (σ ^ n) (τ x) ≠ x := by
    have hm : σ ^ n = σ ^ (n % 2) := by
      conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, hsq, one_pow, one_mul]
    rw [hm]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h]
    · simpa using h0 x
    · simpa using h1 x
  { Fl := Fin 4, fintypeFl := inferInstance, decidableEqFl := inferInstance
    τ₀ := τ₀, τ₁ := τ₁, τ₂ := τ₂
    isPerfectMatching_τ₀ := TauCeti.isPerfectMatching_iff.mpr (by decide)
    isPerfectMatching_τ₁ := TauCeti.isPerfectMatching_iff.mpr (by decide)
    isPerfectMatching_τ₂ := TauCeti.isPerfectMatching_iff.mpr (by decide)
    τ₀_mul_τ₂ := by decide, τ₀_ne_τ₂ := by decide
    vert_no_refl := mod2 (τ₁ * τ₂) τ₂ (by decide) (by decide) (by decide)
    face_no_refl := mod2 (τ₁ * τ₀) τ₀ (by decide) (by decide) (by decide) }

/-- `rp2Loop` is not orientable. -/
theorem not_isOrientable_rp2Loop : ¬ rp2Loop.IsOrientable := by
  rintro ⟨ori, h0, h1, h2⟩
  have e1 : ori (1 : Fin 4) = !ori (0 : Fin 4) :=
    (congrArg ori (by decide : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 :
      Equiv.Perm (Fin 4)) 0 = 1)).symm.trans (h0 (0 : Fin 4))
  have e2 : ori (2 : Fin 4) = !ori (0 : Fin 4) :=
    (congrArg ori (by decide : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 :
      Equiv.Perm (Fin 4)) 0 = 2)).symm.trans (h2 (0 : Fin 4))
  have e3 : ori (3 : Fin 4) = !ori (0 : Fin 4) :=
    (congrArg ori (by decide : (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 :
      Equiv.Perm (Fin 4)) 0 = 3)).symm.trans (h1 (0 : Fin 4))
  have e3' : ori (3 : Fin 4) = !ori (2 : Fin 4) :=
    (congrArg ori (by decide : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 :
      Equiv.Perm (Fin 4)) 2 = 3)).symm.trans (h0 (2 : Fin 4))
  cases ori (0 : Fin 4) <;> simp_all

end FlagMap

end CombinatorialMap

/-! ### Canonical double-flag bridge for `PaperLib.RibbonGraph` -/

namespace PaperLib.RibbonGraph
open TauCeti

section ToFlagMap

variable (M : RibbonGraph.{u})

private theorem perm_zpow_const_fst {α : Type*} (τ : Equiv.Perm (Bool × α)) (σ : Equiv.Perm α)
    (b : Bool) (h : ∀ a, τ (b, a) = (b, σ a)) (k : ℤ) (a : α) :
    (τ ^ k) (b, a) = (b, (σ ^ k) a) := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, h]
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, Equiv.Perm.inv_def, Equiv.symm_apply_eq,
      h, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

private theorem boolProd_sameCycle_iff {α : Type*} (τ : Equiv.Perm (Bool × α)) (σ : Equiv.Perm α)
    (b : Bool) (h : ∀ a, τ (b, a) = (b, σ a)) (a₁ : α) (p₂ : Bool × α) :
    τ.SameCycle (b, a₁) p₂ ↔ b = p₂.1 ∧ σ.SameCycle a₁ p₂.2 :=
  have hz := perm_zpow_const_fst τ σ b h
  ⟨fun ⟨k, hk⟩ ↦ ⟨congrArg Prod.fst ((hz k a₁).symm.trans hk),
     ⟨k, congrArg Prod.snd ((hz k a₁).symm.trans hk)⟩⟩,
   fun ⟨hb, k, hk⟩ ↦ ⟨k, (hz k a₁).trans (Prod.ext hb hk)⟩⟩

/-- Canonical double-flag map `M.toFlagMap` of an uncolored finite ribbon graph `M`, with flag
set `Bool × M.D`. -/
@[expose] def toFlagMap : CombinatorialMap.FlagMap.{u} :=
  let τ₀ := Function.Involutive.toPerm (fun p : Bool × M.D ↦ (!p.1, M.edgeRev p.2))
    fun ⟨b, d⟩ ↦ Prod.ext (Bool.not_not b) (M.edgeRev_apply_apply d)
  let τ₁ := Function.Involutive.toPerm
    (fun p : Bool × M.D ↦ if p.1 then (false, M.rot⁻¹ p.2) else (true, M.rot p.2))
    (by rintro ⟨_ | _, d⟩ <;> simp)
  let τ₂ := Function.Involutive.toPerm (fun p : Bool × M.D ↦ (!p.1, p.2))
    fun ⟨b, _⟩ ↦ Prod.ext (Bool.not_not b) rfl
  let fst_pow (σ : Equiv.Perm (Bool × M.D)) (hσ : ∀ p, (σ p).1 = p.1)
      (n : ℕ) (p : Bool × M.D) : ((σ ^ n) p).1 = p.1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (hσ _).trans ih
  { Fl := Bool × M.D, fintypeFl := inferInstance, decidableEqFl := inferInstance
    τ₀ := τ₀, τ₁ := τ₁, τ₂ := τ₂
    isPerfectMatching_τ₀ := TauCeti.isPerfectMatching_iff.mpr
      ⟨τ₀.left_inv, fun ⟨b, _⟩ h ↦ Bool.not_ne_self b (congrArg Prod.fst h)⟩
    isPerfectMatching_τ₁ := TauCeti.isPerfectMatching_iff.mpr
      ⟨τ₁.left_inv, by rintro ⟨_ | _, _⟩ h <;> simp [τ₁] at h⟩
    isPerfectMatching_τ₂ := TauCeti.isPerfectMatching_iff.mpr
      ⟨τ₂.left_inv, fun ⟨b, _⟩ h ↦ Bool.not_ne_self b (congrArg Prod.fst h)⟩
    τ₀_mul_τ₂ := by ext ⟨b, d⟩ <;> rfl
    τ₀_ne_τ₂ := fun ⟨_, d⟩ h ↦ M.edgeRev_ne d (congrArg Prod.snd h)
    vert_no_refl := fun ⟨b, _⟩ n h ↦ Bool.not_ne_self b <|
      (fst_pow (τ₁ * τ₂) (by rintro ⟨_ | _, _⟩ <;> rfl) n _).symm.trans (congrArg Prod.fst h)
    face_no_refl := fun ⟨b, _⟩ n h ↦ Bool.not_ne_self b <|
      (fst_pow (τ₁ * τ₀) (by rintro ⟨_ | _, _⟩ <;> rfl) n _).symm.trans (congrArg Prod.fst h) }

/-- Evaluation of `τ₀` on `M.toFlagMap`. -/
@[simp] theorem toFlagMap_τ₀_apply (b : Bool) (d : M.D) :
    M.toFlagMap.τ₀ (b, d) = (!b, M.edgeRev d) := (rfl)

/-- Evaluation of `τ₁` on `(false, d)` in `M.toFlagMap`. -/
@[simp] theorem toFlagMap_τ₁_false (d : M.D) : M.toFlagMap.τ₁ (false, d) = (true, M.rot d) := (rfl)

/-- Evaluation of `τ₁` on `(true, d)` in `M.toFlagMap`. -/
@[simp] theorem toFlagMap_τ₁_true (d : M.D) :
    M.toFlagMap.τ₁ (true, d) = (false, M.rot⁻¹ d) := (rfl)

/-- Evaluation of `τ₂` on `M.toFlagMap`. -/
@[simp] theorem toFlagMap_τ₂_apply (b : Bool) (d : M.D) : M.toFlagMap.τ₂ (b, d) = (!b, d) := (rfl)

/-- Evaluation of `vertPerm` on `(false, d)` in `M.toFlagMap`. -/
theorem toFlagMap_vertPerm_false (d : M.D) :
    M.toFlagMap.vertPerm (false, d) = (false, M.rot⁻¹ d) := (rfl)

/-- Evaluation of `vertPerm` on `(true, d)` in `M.toFlagMap`. -/
theorem toFlagMap_vertPerm_true (d : M.D) :
    M.toFlagMap.vertPerm (true, d) = (true, M.rot d) := (rfl)

/-- Evaluation of `facePerm` on `(false, d)` in `M.toFlagMap`. -/
theorem toFlagMap_facePerm_false (d : M.D) :
    M.toFlagMap.facePerm (false, d) = (false, M.facePerm d) := by
  rw [M.facePerm_eq_rot_inv_mul_edgeRev]; rfl

/-- Evaluation of `facePerm` on `(true, d)` in `M.toFlagMap`. -/
theorem toFlagMap_facePerm_true (d : M.D) :
    M.toFlagMap.facePerm (true, d) = (true, M.rot (M.edgeRev d)) := (rfl)

private theorem toFlagMap_vertPerm_sameCycle_iff (p₁ p₂ : Bool × M.D) :
    M.toFlagMap.vertPerm.SameCycle p₁ p₂ ↔ p₁.1 = p₂.1 ∧ M.rot.SameCycle p₁.2 p₂.2 := by
  rcases p₁ with ⟨_ | _, d₁⟩
  · exact (boolProd_sameCycle_iff _ M.rot⁻¹ false M.toFlagMap_vertPerm_false d₁ p₂).trans
      (and_congr Iff.rfl Equiv.Perm.sameCycle_inv)
  · exact boolProd_sameCycle_iff _ M.rot true M.toFlagMap_vertPerm_true d₁ p₂

/-- Canonical vertex equivalence between `M.toFlagMap.Vertex` and `M.Vertex`. -/
def toFlagMapVertexEquiv : M.toFlagMap.Vertex ≃ M.Vertex where
  toFun := Quotient.lift (fun p : Bool × M.D ↦ M.vertexOf p.2) fun p₁ p₂ h ↦
    M.vertexOf_eq_vertexOf_iff.mpr <|
      h.elim (fun h ↦ ((M.toFlagMap_vertPerm_sameCycle_iff p₁ p₂).mp h).2)
        fun h ↦ ((M.toFlagMap_vertPerm_sameCycle_iff (M.toFlagMap.τ₂ p₁) p₂).mp h).2
  invFun := Quotient.lift (fun d : M.D ↦ M.toFlagMap.vertexOf (false, d)) fun d₁ d₂ h ↦
    Quotient.sound (Or.inl ((M.toFlagMap_vertPerm_sameCycle_iff (false, d₁) (false, d₂)).mpr
      ⟨rfl, h⟩))
  left_inv v := by
    obtain ⟨⟨_ | _, d⟩, rfl⟩ := M.toFlagMap.vertexOf_surjective v
    · rfl
    · exact (M.toFlagMap.vertexOf_τ₂ (false, d)).symm
  right_inv v := by obtain ⟨d, rfl⟩ := M.vertexOf_surjective v; rfl

/-- `toFlagMapVertexEquiv` maps `M.toFlagMap.vertexOf (b, d)` to `M.vertexOf d`. -/
@[simp] theorem toFlagMapVertexEquiv_vertexOf (b : Bool) (d : M.D) :
    M.toFlagMapVertexEquiv (M.toFlagMap.vertexOf (b, d)) = M.vertexOf d := (rfl)

/-- `toFlagMapVertexEquiv.symm` maps `M.vertexOf d` to `M.toFlagMap.vertexOf (false, d)`. -/
@[simp] theorem toFlagMapVertexEquiv_symm_vertexOf (d : M.D) :
    M.toFlagMapVertexEquiv.symm (M.vertexOf d) = M.toFlagMap.vertexOf (false, d) := (rfl)

/-- Canonical edge equivalence between `M.toFlagMap.Edge` and `M.Edge`. -/
def toFlagMapEdgeEquiv : M.toFlagMap.Edge ≃ M.Edge where
  toFun := Quotient.lift (fun p : Bool × M.D ↦ M.edgeOf p.2) fun p₁ p₂ h ↦
    M.edgeOf_eq_edgeOf_iff.mpr <| by
      rcases h with rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr (M.edgeRev_apply_apply p₁.2).symm
  invFun := Quotient.lift (fun d : M.D ↦ M.toFlagMap.edgeOf (false, d)) fun d₁ d₂ h ↦ by
    rcases (M.involutive_edgeRev.sameCycle_iff d₁ d₂).mp h with rfl | rfl
    · rfl
    · exact Quotient.sound (Or.inr (Or.inr (Or.inr (Prod.ext rfl (M.edgeRev_apply_apply d₂).symm))))
  left_inv e := by
    obtain ⟨⟨_ | _, d⟩, rfl⟩ := M.toFlagMap.edgeOf_surjective e
    · rfl
    · exact (M.toFlagMap.edgeOf_τ₂ (false, d)).symm
  right_inv e := by obtain ⟨d, rfl⟩ := M.edgeOf_surjective e; rfl

/-- `toFlagMapEdgeEquiv` maps `M.toFlagMap.edgeOf (b, d)` to `M.edgeOf d`. -/
@[simp] theorem toFlagMapEdgeEquiv_edgeOf (b : Bool) (d : M.D) :
    M.toFlagMapEdgeEquiv (M.toFlagMap.edgeOf (b, d)) = M.edgeOf d := (rfl)

/-- `toFlagMapEdgeEquiv.symm` maps `M.edgeOf d` to `M.toFlagMap.edgeOf (false, d)`. -/
@[simp] theorem toFlagMapEdgeEquiv_symm_edgeOf (d : M.D) :
    M.toFlagMapEdgeEquiv.symm (M.edgeOf d) = M.toFlagMap.edgeOf (false, d) := (rfl)

private def faceDart (p : Bool × M.D) : M.D := if p.1 then M.edgeRev p.2 else p.2

private theorem faceDart_τ₀ (p : Bool × M.D) : M.faceDart (M.toFlagMap.τ₀ p) = M.faceDart p := by
  rcases p with ⟨_ | _, d⟩ <;> simp [faceDart]

private theorem toFlagMap_facePerm_sameCycle_iff (p₁ p₂ : Bool × M.D) :
    M.toFlagMap.facePerm.SameCycle p₁ p₂ ↔
      p₁.1 = p₂.1 ∧ M.facePerm.SameCycle (M.faceDart p₁) (M.faceDart p₂) := by
  have hf (d₁ : M.D) (q : Bool × M.D) :=
    boolProd_sameCycle_iff _ M.facePerm false M.toFlagMap_facePerm_false d₁ q
  rcases p₁ with ⟨_ | _, d₁⟩ <;> rcases p₂ with ⟨_ | _, d₂⟩
  · exact hf d₁ (false, d₂)
  · exact (hf d₁ (true, d₂)).trans (by simp)
  · exact Equiv.Perm.sameCycle_comm.trans ((hf d₂ (true, d₁)).trans (by simp [eq_comm]))
  · have hu (d : M.D) : M.toFlagMap.τ₀ ((false, M.edgeRev d) : M.toFlagMap.Fl) =
        ((true, d) : M.toFlagMap.Fl) := Prod.ext Bool.not_false (M.edgeRev_apply_apply d)
    exact ⟨fun h ↦ by
        simpa [faceDart] using (hf (M.edgeRev d₁) (false, M.edgeRev d₂)).mp
          (M.toFlagMap.sameCycle_facePerm_τ₀_iff.mp ((hu d₁).symm ▸ (hu d₂).symm ▸ h)),
      fun ⟨_, h⟩ ↦ (hu d₁) ▸ (hu d₂) ▸ M.toFlagMap.sameCycle_facePerm_τ₀_iff.mpr
        ((hf (M.edgeRev d₁) (false, M.edgeRev d₂)).mpr ⟨rfl, h⟩)⟩

/-- Canonical face equivalence between `M.toFlagMap.Face` and `M.Face`. -/
def toFlagMapFaceEquiv : M.toFlagMap.Face ≃ M.Face where
  toFun := Quotient.lift (fun p : Bool × M.D ↦ M.faceOf (M.faceDart p)) fun p₁ p₂ h ↦
    M.faceOf_eq_faceOf_iff.mpr <|
      h.elim (fun h ↦ ((M.toFlagMap_facePerm_sameCycle_iff p₁ p₂).mp h).2)
        fun h ↦ M.faceDart_τ₀ p₁ ▸
          ((M.toFlagMap_facePerm_sameCycle_iff (M.toFlagMap.τ₀ p₁) p₂).mp h).2
  invFun := Quotient.lift (fun d : M.D ↦ M.toFlagMap.faceOf (false, d)) fun d₁ d₂ h ↦
    Quotient.sound (Or.inl ((M.toFlagMap_facePerm_sameCycle_iff (false, d₁) (false, d₂)).mpr
      ⟨rfl, h⟩))
  left_inv f := by
    obtain ⟨⟨_ | _, d⟩, rfl⟩ := M.toFlagMap.faceOf_surjective f
    · rfl
    · exact M.toFlagMap.faceOf_τ₀ (true, d)
  right_inv f := by obtain ⟨d, rfl⟩ := M.faceOf_surjective f; rfl

/-- `toFlagMapFaceEquiv` maps `M.toFlagMap.faceOf (false, d)` to `M.faceOf d`. -/
@[simp] theorem toFlagMapFaceEquiv_faceOf_false (d : M.D) :
    M.toFlagMapFaceEquiv (M.toFlagMap.faceOf (false, d)) = M.faceOf d := (rfl)

/-- `toFlagMapFaceEquiv` maps `M.toFlagMap.faceOf (true, d)` to `M.faceOf (M.edgeRev d)`. -/
@[simp] theorem toFlagMapFaceEquiv_faceOf_true (d : M.D) :
    M.toFlagMapFaceEquiv (M.toFlagMap.faceOf (true, d)) = M.faceOf (M.edgeRev d) := (rfl)

/-- `toFlagMapFaceEquiv.symm` maps `M.faceOf d` to `M.toFlagMap.faceOf (false, d)`. -/
@[simp] theorem toFlagMapFaceEquiv_symm_faceOf (d : M.D) :
    M.toFlagMapFaceEquiv.symm (M.faceOf d) = M.toFlagMap.faceOf (false, d) := (rfl)

/-- Canonical bijection between `M.toFlagMap.Corner` and `M.D`. -/
def toFlagMapCornerEquiv : M.toFlagMap.Corner ≃ M.D where
  toFun := Quotient.lift (fun p : Bool × M.D ↦ if p.1 then M.rot⁻¹ p.2 else p.2) fun p₁ p₂ h ↦ by
    rcases (M.toFlagMap.involutive_τ₁.sameCycle_iff p₁ p₂).mp h with rfl | rfl
    · rfl
    · rcases p₂ with ⟨_ | _, d⟩ <;> simp
  invFun d := M.toFlagMap.cornerOf (false, d)
  left_inv c := by
    obtain ⟨⟨_ | _, d⟩, rfl⟩ := M.toFlagMap.cornerOf_surjective c
    · rfl
    · exact M.toFlagMap.cornerOf_τ₁ (true, d)
  right_inv _ := rfl

/-- `toFlagMapCornerEquiv` maps `M.toFlagMap.cornerOf (false, d)` to `d`. -/
@[simp] theorem toFlagMapCornerEquiv_cornerOf_false (d : M.D) :
    M.toFlagMapCornerEquiv (M.toFlagMap.cornerOf (false, d)) = d := (rfl)

/-- `toFlagMapCornerEquiv` maps `M.toFlagMap.cornerOf (true, d)` to `M.rot⁻¹ d`. -/
@[simp] theorem toFlagMapCornerEquiv_cornerOf_true (d : M.D) :
    M.toFlagMapCornerEquiv (M.toFlagMap.cornerOf (true, d)) = M.rot⁻¹ d := (rfl)

/-- `toFlagMapCornerEquiv.symm` maps `d` to `M.toFlagMap.cornerOf (false, d)`. -/
@[simp] theorem toFlagMapCornerEquiv_symm_apply (d : M.D) :
    M.toFlagMapCornerEquiv.symm d = M.toFlagMap.cornerOf (false, d) := (rfl)

/-- Canonical bijection between `M.toFlagMap.SideEdge` and `M.D`. -/
def toFlagMapSideEdgeEquiv : M.toFlagMap.SideEdge ≃ M.D where
  toFun := Quotient.lift (fun p : Bool × M.D ↦ M.faceDart p) fun p₁ p₂ h ↦
    ((M.toFlagMap.involutive_τ₀.sameCycle_iff p₁ p₂).mp h).elim
      (fun h ↦ h ▸ rfl) fun h ↦ h ▸ M.faceDart_τ₀ p₂
  invFun d := M.toFlagMap.sideEdgeOf (false, d)
  left_inv s := by
    obtain ⟨⟨_ | _, d⟩, rfl⟩ := M.toFlagMap.sideEdgeOf_surjective s
    · rfl
    · exact M.toFlagMap.sideEdgeOf_τ₀ (true, d)
  right_inv _ := rfl

/-- `toFlagMapSideEdgeEquiv` maps `M.toFlagMap.sideEdgeOf (false, d)` to `d`. -/
@[simp] theorem toFlagMapSideEdgeEquiv_sideEdgeOf_false (d : M.D) :
    M.toFlagMapSideEdgeEquiv (M.toFlagMap.sideEdgeOf (false, d)) = d := (rfl)

/-- `toFlagMapSideEdgeEquiv` maps `M.toFlagMap.sideEdgeOf (true, d)` to `M.edgeRev d`. -/
@[simp] theorem toFlagMapSideEdgeEquiv_sideEdgeOf_true (d : M.D) :
    M.toFlagMapSideEdgeEquiv (M.toFlagMap.sideEdgeOf (true, d)) = M.edgeRev d := (rfl)

/-- `toFlagMapSideEdgeEquiv.symm` maps `d` to `M.toFlagMap.sideEdgeOf (false, d)`. -/
@[simp] theorem toFlagMapSideEdgeEquiv_symm_apply (d : M.D) :
    M.toFlagMapSideEdgeEquiv.symm d = M.toFlagMap.sideEdgeOf (false, d) := (rfl)

/-- Canonical embedding of `M.Face` into `M.toFlagMap.DirFace` selecting `false`-flags. -/
def toFlagMapDirFace : M.Face → M.toFlagMap.DirFace :=
  Quotient.lift (fun d : M.D ↦ M.toFlagMap.dirFaceOf (false, d)) fun d₁ d₂ h ↦
    Quotient.sound ((M.toFlagMap_facePerm_sameCycle_iff (false, d₁) (false, d₂)).mpr ⟨rfl, h⟩)

/-- `toFlagMapDirFace` sends `M.faceOf d` to `M.toFlagMap.dirFaceOf (false, d)`. -/
@[simp] theorem toFlagMapDirFace_faceOf (d : M.D) :
    M.toFlagMapDirFace (M.faceOf d) = M.toFlagMap.dirFaceOf (false, d) := (rfl)

/-- Projecting `M.toFlagMapDirFace f` to `M.toFlagMap.Face` recovers
`M.toFlagMapFaceEquiv.symm f`. -/
@[simp] theorem dirFaceFace_toFlagMapDirFace (f : M.Face) :
    M.toFlagMap.dirFaceFace (M.toFlagMapDirFace f) = M.toFlagMapFaceEquiv.symm f := by
  obtain ⟨d, rfl⟩ := M.faceOf_surjective f; rfl

/-- `toFlagMapDirFace` is injective. -/
theorem toFlagMapDirFace_injective : Function.Injective M.toFlagMapDirFace := fun f₁ f₂ h ↦
  M.toFlagMapFaceEquiv.symm.injective <| by
    rw [← M.dirFaceFace_toFlagMapDirFace f₁, ← M.dirFaceFace_toFlagMapDirFace f₂, h]

/-- Every ribbon graph embeds as an orientable flag map via `Prod.fst`. -/
theorem toFlagMap_isOrientable : M.toFlagMap.IsOrientable :=
  ⟨Prod.fst, fun _ ↦ rfl, by rintro ⟨_ | _, _⟩ <;> rfl, fun _ ↦ rfl⟩

/-- `M.toFlagMap` preserves vertex degrees along `M.toFlagMapVertexEquiv`. -/
@[simp] theorem toFlagMap_vertexDegree (v : M.toFlagMap.Vertex) :
    M.toFlagMap.vertexDegree v = M.vertexDegree (M.toFlagMapVertexEquiv v) := by
  rw [M.toFlagMap.vertexDegree_def, M.vertexDegree_def]
  refine CombinatorialMap.card_filter_equiv M.toFlagMapCornerEquiv M.toFlagMapVertexEquiv
    M.toFlagMap.cornerVertex M.vertexOf (fun c ↦ ?_) v
  obtain ⟨⟨_ | _, d⟩, rfl⟩ := M.toFlagMap.cornerOf_surjective c
  · rfl
  · change M.vertexOf (M.rot⁻¹ d) = M.vertexOf d; simpa using (M.vertexOf_rot (M.rot⁻¹ d)).symm

/-- `M.toFlagMap` preserves face degrees along `M.toFlagMapFaceEquiv`. -/
@[simp] theorem toFlagMap_faceDegree (f : M.toFlagMap.Face) :
    M.toFlagMap.faceDegree f = M.faceDegree (M.toFlagMapFaceEquiv f) := by
  rw [M.toFlagMap.faceDegree_def, M.faceDegree_def]
  refine CombinatorialMap.card_filter_equiv M.toFlagMapSideEdgeEquiv M.toFlagMapFaceEquiv
    M.toFlagMap.sideEdgeFace M.faceOf (fun s ↦ ?_) f
  obtain ⟨_, rfl⟩ := M.toFlagMap.sideEdgeOf_surjective s; rfl

/-- `M.toFlagMapDirFace f` has the same directed-face degree as `M.faceDegree f`. -/
@[simp] theorem dirFaceDegree_toFlagMapDirFace (f : M.Face) :
    M.toFlagMap.dirFaceDegree (M.toFlagMapDirFace f) = M.faceDegree f := by
  rw [← M.toFlagMap.faceDegree_dirFaceFace, M.dirFaceFace_toFlagMapDirFace,
    M.toFlagMap_faceDegree, M.toFlagMapFaceEquiv.apply_symm_apply]

/-- `M.toFlagMap` is cubic iff every vertex of `M` has degree `3`. -/
theorem toFlagMap_isCubic_iff :
    M.toFlagMap.IsCubic ↔ ∀ v : M.Vertex, M.vertexDegree v = 3 := by
  rw [M.toFlagMap.isCubic_iff]
  exact ⟨fun h v ↦ by simpa [M.toFlagMap_vertexDegree] using h (M.toFlagMapVertexEquiv.symm v),
    fun h v ↦ M.toFlagMap_vertexDegree v ▸ h (M.toFlagMapVertexEquiv v)⟩

/-- `M.toFlagMap` is facially loopless iff every edge of `M` separates two distinct faces. -/
theorem toFlagMap_isFaciallyLoopless_iff :
    M.toFlagMap.IsFaciallyLoopless ↔ ∀ d : M.D, M.faceOf (M.edgeRev d) ≠ M.faceOf d := by
  rw [M.toFlagMap.isFaciallyLoopless_iff]
  exact ⟨fun h d ↦ by simpa using M.toFlagMapFaceEquiv.injective.ne (h (false, d)),
    by rintro h ⟨_ | _, d⟩ hf
       · exact h d (by simpa using congrArg M.toFlagMapFaceEquiv hf)
       · exact h d (by simpa using (congrArg M.toFlagMapFaceEquiv hf).symm)⟩

end ToFlagMap

end PaperLib.RibbonGraph

namespace CombinatorialMap.FlagMap

/-- Nontrivial witnesses separating `IsOrientable`, `IsCubic`, and `IsFaciallyLoopless` on
`FlagMap`. -/
theorem exists_flagMap_witnesses :
    (∃ M : FlagMap.{0}, Nontrivial M.Fl ∧ M.IsOrientable ∧ M.IsCubic ∧
      ¬ M.IsFaciallyLoopless) ∧
    (∃ M : FlagMap.{0}, Nontrivial M.Fl ∧ M.IsOrientable ∧ ¬ M.IsCubic ∧
      M.IsFaciallyLoopless) ∧
    (∃ M : FlagMap.{0}, Nontrivial M.Fl ∧ ¬ M.IsOrientable) := by
  have hnt (M : PaperLib.RibbonGraph.{0}) (h : 1 < Fintype.card M.D) : Nontrivial M.toFlagMap.Fl :=
    Fintype.one_lt_card_iff_nontrivial.mp <| by
      change 1 < Fintype.card (Bool × M.D); rw [Fintype.card_prod, Fintype.card_bool]; omega
  refine ⟨⟨_, hnt _ (by decide), PaperLib.RibbonGraph.torusHexangulation2.toFlagMap_isOrientable,
      PaperLib.RibbonGraph.torusHexangulation2.toFlagMap_isCubic_iff.mpr
        PaperLib.RibbonGraph.vertexDegree_torusHexangulation2, ?_⟩,
    ⟨_, hnt _ (by decide), PaperLib.RibbonGraph.torusTriangulation1.toFlagMap_isOrientable, ?_, ?_⟩,
    ⟨rp2Loop, Fintype.one_lt_card_iff_nontrivial.mp
      (by change 1 < Fintype.card (Fin 4); decide), not_isOrientable_rp2Loop⟩⟩
  · rw [PaperLib.RibbonGraph.torusHexangulation2.toFlagMap_isFaciallyLoopless_iff]; push Not
    have hcard : Fintype.card PaperLib.RibbonGraph.torusHexangulation2.Face = 1 :=
      PaperLib.RibbonGraph.torusHexangulation2.faceCount_def ▸
        PaperLib.RibbonGraph.faceCount_torusHexangulation2
    exact ⟨(0 : Fin 6), (Fintype.card_le_one_iff_subsingleton.mp hcard.le).elim _ _⟩
  · rw [PaperLib.RibbonGraph.torusTriangulation1.toFlagMap_isCubic_iff]; push Not
    exact ⟨PaperLib.RibbonGraph.torusTriangulation1.vertexOf (0 : Fin 6),
      by rw [PaperLib.RibbonGraph.vertexDegree_torusTriangulation1]; decide⟩
  · rw [PaperLib.RibbonGraph.torusTriangulation1.toFlagMap_isFaciallyLoopless_iff]
    obtain ⟨c, hc⟩ := PaperLib.RibbonGraph.torusTriangulation1.isFaceBipartite_iff.mp
      PaperLib.RibbonGraph.isFaceBipartite_torusTriangulation1
    exact fun d hd ↦ hc d (congrArg c hd)

end CombinatorialMap.FlagMap
