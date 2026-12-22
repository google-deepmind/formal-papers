module

public import Mathlib.GroupTheory.RegularWreathProduct
public import TauCeti.GroupTheory.GroupAlgGeom.AlgebraicSet
public import TauCeti.GroupTheory.GroupAlgGeom.CoordGroup

import Mathlib.GroupTheory.HNNExtension

/-!
# Solvability in Overgroups and Levin's Wreath Solution Theorem

Given a group `G` and a system of formal equations `S ⊆ G[X] = G ∗ F(X)`, solutions need not exist
inside `G` itself; a classical theory initiated by B. H. Neumann (1943, 1952) and F. Levin (1962)
studies when `G` embeds into an overgroup `H ⊇ G` in which `S` acquires a simultaneous solution.

This module develops two foundational pillars of equations in overgroups on top of
`TauCeti.GroupTheory.GroupAlgGeom` (while existentially and algebraically closed groups and Scott's
embedding theorem are developed in `PaperLib.GroupTheory.Equations.AlgebraicallyClosed`):

1. **Solvability in overgroups and B. H. Neumann's universal criterion**:
   `TauCeti.GroupAlgGeom.IsSolvableInOvergroup` characterizes when `S ⊆ G[X]` has a solution in an
   overgroup `ι : G ↪* H` in the same universe, proved equivalent to injectivity of the canonical
   coefficient homomorphism `SystemGroup.coeff S : G →* G_S` into `G_S = G[X] ⧸ ncl(S)` and to
   `inl g ∉ Subgroup.normalClosure S` for every nontrivial `g ∈ G`. For the single-variable
   conjugacy equation `x g₁ x⁻¹ = g₂` (`conjEquationWord`), Higman–Neumann–Neumann extensions
   establish the exact element-order dichotomy `orderOf g₁ = orderOf g₂`, witnessed negatively by
   `x a x⁻¹ = a²` over `Multiplicative (ZMod 4)`.
2. **Levin's positive-exponent wreath product theorem and root extraction**:
   `RegularWreathProduct.const` embeds any base group `D` diagonally into `D ≀ᵣ Q`. Using a general
   palindromic product cancellation identity (`List.prod_ofFn_mul_rev_inv`), we construct an
   explicit solution `TauCeti.GroupAlgGeom.levinWreathSolution` in `G ≀ᵣ Multiplicative (ZMod d)`
   of every nonempty positive-exponent single-variable equation `c₀ x c₁ x ⋯ c_{d-1} x = 1`
   (`positiveExpWord`), deduce finite-overgroup cardinality `Nat.card G ^ d * d`, and extract
   `d`-th roots (`exists_pow_eq_in_regularWreathProduct`, `isSolvableInOvergroup_root`).

## Main declarations

* `TauCeti.GroupAlgGeom.IsSolvableInOvergroup`,
  `TauCeti.GroupAlgGeom.isSolvableInOvergroup_iff_injective_coeff`,
  `TauCeti.GroupAlgGeom.isSolvableInOvergroup_iff_inl_not_mem_normalClosure`
* `TauCeti.GroupAlgGeom.conjEquationWord`,
  `TauCeti.GroupAlgGeom.exists_overgroup_conj_eq_of_orderOf_eq`,
  `TauCeti.GroupAlgGeom.isSolvableInOvergroup_conjEquationWord_iff`,
  `TauCeti.GroupAlgGeom.not_isSolvableInOvergroup_conjEquationWord_zmod_four`
* `RegularWreathProduct.const`, `RegularWreathProduct.const_injective`,
  `List.prod_ofFn_mul_rev_inv`, `List.prod_ofFn_palindromic`,
  `TauCeti.GroupAlgGeom.positiveExpWord`,
  `TauCeti.GroupAlgGeom.levinWreathSolution`,
  `TauCeti.GroupAlgGeom.prod_const_mul_levinWreathSolution`,
  `TauCeti.GroupAlgGeom.eval_positiveExpWord_levinWreathSolution`,
  `TauCeti.GroupAlgGeom.isSolvableInOvergroup_positiveExpWord`,
  `TauCeti.GroupAlgGeom.card_regularWreathProduct_zmod`,
  `TauCeti.GroupAlgGeom.exists_pow_eq_in_regularWreathProduct`,
  `TauCeti.GroupAlgGeom.isSolvableInOvergroup_root`
-/

public section

open Monoid.Coprod Subgroup

universe u

/-! ### 1. Solvability in Overgroups and B. H. Neumann's Criterion -/

namespace TauCeti.GroupAlgGeom

section NeumannCriterion

variable {G : Type u} [Group G] {X : Type u}

/-- A system of formal equations `S ⊆ G[X]` is solvable in an overgroup of `G` if `G` embeds via an
injective group homomorphism `ι : G →* H` into a group `H` in the same universe carrying a solution
`v ∈ V ι S`. -/
def IsSolvableInOvergroup (S : Set (GX G X)) : Prop :=
  ∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : X → H), Function.Injective ι ∧ v ∈ V ι S

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.IsSolvableInOvergroup`. -/
theorem isSolvableInOvergroup_def (S : Set (GX G X)) :
    IsSolvableInOvergroup S =
      ∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : X → H), Function.Injective ι ∧ v ∈ V ι S := by
  rfl

@[simp, grind =]
theorem isSolvableInOvergroup_iff {S : Set (GX G X)} :
    IsSolvableInOvergroup S ↔
      ∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : X → H), Function.Injective ι ∧ v ∈ V ι S := by
  rfl

/-- Solvability in an overgroup passes to subsystems. -/
theorem IsSolvableInOvergroup.mono {S T : Set (GX G X)} (hST : S ⊆ T)
    (hT : IsSolvableInOvergroup T) : IsSolvableInOvergroup S := by
  obtain ⟨H, instH, ι, v, hι, hv⟩ := hT
  exact ⟨H, instH, ι, v, hι, V_antitone ι hST hv⟩

/-- The empty system of equations over `G` is solvable in `G` itself. -/
theorem isSolvableInOvergroup_empty : IsSolvableInOvergroup (∅ : Set (GX G X)) :=
  ⟨G, inferInstance, .id G, fun _ ↦ 1, Function.injective_id, by simp⟩

/-- **B. H. Neumann's universal coordinate-group criterion**: a system `S ⊆ G[X]` is solvable in an
overgroup of `G` if and only if the canonical coefficient homomorphism
`SystemGroup.coeff S : G →* G_S` into `G_S = G[X] ⧸ ncl(S)` is injective. -/
theorem isSolvableInOvergroup_iff_injective_coeff {S : Set (GX G X)} :
    IsSolvableInOvergroup S ↔ Function.Injective (SystemGroup.coeff S) := by
  refine ⟨fun ⟨_, _, _, v, hι, hv⟩ ↦ SystemGroup.coeff_injective hι ⟨v, hv⟩, fun hκ ↦ ?_⟩
  refine ⟨SystemGroup G S, inferInstance, SystemGroup.coeff S,
    fun x ↦ ((inr (FreeGroup.of x) : GX G X) : SystemGroup G S), hκ, mem_V.mpr fun w hw ↦ ?_⟩
  have hcomp : (QuotientGroup.mk' (normalClosure S)).comp inl = SystemGroup.coeff S := by
    ext g; simp
  have heq : eval (SystemGroup.coeff S)
      (fun x ↦ ((inr (FreeGroup.of x) : GX G X) : SystemGroup G S)) =
      QuotientGroup.mk' (normalClosure S) := eval_eq_of_comp_inl hcomp
  rw [heq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact subset_normalClosure hw

/-- **Normal-closure formulation of B. H. Neumann's criterion**: a system `S ⊆ G[X]` is solvable in
an overgroup of `G` if and only if `inl g ∈ Subgroup.normalClosure S` implies `g = 1` for every
`g : G`. -/
theorem isSolvableInOvergroup_iff_inl_not_mem_normalClosure {S : Set (GX G X)} :
    IsSolvableInOvergroup S ↔ ∀ g : G, (inl g : GX G X) ∈ normalClosure S → g = 1 := by
  rw [isSolvableInOvergroup_iff_injective_coeff, ← MonoidHom.ker_eq_bot_iff,
    Subgroup.eq_bot_iff_forall]
  refine ⟨fun h g hg ↦ h g ?_, fun h g hg ↦ h g ?_⟩
  · rwa [MonoidHom.mem_ker, SystemGroup.coeff_apply, QuotientGroup.eq_one_iff]
  · rwa [MonoidHom.mem_ker, SystemGroup.coeff_apply, QuotientGroup.eq_one_iff] at hg

end NeumannCriterion

section ConjugacyEquation

variable {G : Type u} [Group G]

/-- The single-variable conjugacy equation word `x g₁ x⁻¹ g₂⁻¹ ∈ G[{x}]` representing
`x g₁ x⁻¹ = g₂` over `G`. -/
def conjEquationWord (g₁ g₂ : G) : GX G PUnit.{u + 1} :=
  inr (FreeGroup.of PUnit.unit) * inl g₁ * (inr (FreeGroup.of PUnit.unit))⁻¹ * (inl g₂)⁻¹

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.conjEquationWord`. -/
theorem conjEquationWord_def (g₁ g₂ : G) :
    conjEquationWord g₁ g₂ =
      inr (FreeGroup.of PUnit.unit) * inl g₁ * (inr (FreeGroup.of PUnit.unit))⁻¹ * (inl g₂)⁻¹ := by
  rfl

@[simp, grind =]
theorem eval_conjEquationWord {H : Type*} [Group H] (ι : G →* H) (v : PUnit.{u + 1} → H)
    (g₁ g₂ : G) :
    eval ι v (conjEquationWord g₁ g₂) =
      v PUnit.unit * ι g₁ * (v PUnit.unit)⁻¹ * (ι g₂)⁻¹ := by
  simp [conjEquationWord]

/-- A valuation `v` solves `{conjEquationWord g₁ g₂}` over `ι : G →* H` iff `v ()` conjugates
`ι g₁` to `ι g₂`. -/
theorem mem_V_singleton_conjEquationWord_iff {H : Type*} [Group H] {ι : G →* H}
    {v : PUnit.{u + 1} → H} {g₁ g₂ : G} :
    v ∈ V ι {conjEquationWord g₁ g₂} ↔ v PUnit.unit * ι g₁ * (v PUnit.unit)⁻¹ = ι g₂ := by
  simp [mul_inv_eq_one]

private theorem ker_zpowersHom_eq_of_orderOf_eq {K : Type*} [Group K] {g₁ g₂ : K}
    (h : orderOf g₁ = orderOf g₂) :
    (zpowersHom K g₁).ker = (zpowersHom K g₂).ker := by
  ext k
  simp only [MonoidHom.mem_ker, zpowersHom_apply, ← orderOf_dvd_iff_zpow_eq_one, h]

private noncomputable def zpowersMulEquivOfOrderOfEq {K : Type*} [Group K] {g₁ g₂ : K}
    (h : orderOf g₁ = orderOf g₂) : zpowers g₁ ≃* zpowers g₂ :=
  (MulEquiv.subgroupCongr (range_zpowersHom g₁).symm).trans <|
    (QuotientGroup.quotientKerEquivRange (zpowersHom K g₁)).symm.trans <|
      (QuotientGroup.quotientMulEquivOfEq (ker_zpowersHom_eq_of_orderOf_eq h)).trans <|
        (QuotientGroup.quotientKerEquivRange (zpowersHom K g₂)).trans <|
          MulEquiv.subgroupCongr (range_zpowersHom g₂)

private theorem zpowersMulEquivOfOrderOfEq_apply_gen {K : Type*} [Group K] {g₁ g₂ : K}
    (h : orderOf g₁ = orderOf g₂) :
    (zpowersMulEquivOfOrderOfEq h ⟨g₁, mem_zpowers g₁⟩ : K) = g₂ := by
  let x : Multiplicative ℤ := Multiplicative.ofAdd 1
  have h1 : MulEquiv.subgroupCongr (range_zpowersHom g₁).symm ⟨g₁, mem_zpowers g₁⟩ =
      ⟨g₁, x, zpow_one g₁⟩ := Subtype.ext rfl
  have hx1 : QuotientGroup.quotientKerEquivRange (zpowersHom K g₁) (QuotientGroup.mk x) =
      ⟨g₁, x, zpow_one g₁⟩ := Subtype.ext (zpow_one g₁)
  have hx2 : QuotientGroup.quotientKerEquivRange (zpowersHom K g₂) (QuotientGroup.mk x) =
      ⟨g₂, x, zpow_one g₂⟩ := Subtype.ext (zpow_one g₂)
  have hsymm : (QuotientGroup.quotientKerEquivRange (zpowersHom K g₁)).symm ⟨g₁, x, zpow_one g₁⟩ =
      QuotientGroup.mk x := (MulEquiv.symm_apply_eq _).mpr hx1.symm
  unfold zpowersMulEquivOfOrderOfEq
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.trans_apply,
    h1, hsymm, QuotientGroup.quotientMulEquivOfEq_mk, hx2]
  rfl

/-- If two elements `g₁, g₂ : G` have the same order, then the Higman–Neumann–Neumann extension of
`G` along the cyclic-subgroup isomorphism `⟨g₁⟩ ≃* ⟨g₂⟩` embeds `G` injectively and conjugates
`g₁` to `g₂` via its stable letter. -/
theorem exists_overgroup_conj_eq_of_orderOf_eq {g₁ g₂ : G} (h : orderOf g₁ = orderOf g₂) :
    ∃ (H : Type u) (_ : Group H) (ι : G →* H) (t : H),
      Function.Injective ι ∧ t * ι g₁ * t⁻¹ = ι g₂ := by
  let φ := zpowersMulEquivOfOrderOfEq h
  refine ⟨HNNExtension G (zpowers g₁) (zpowers g₂) φ, inferInstance, HNNExtension.of,
    HNNExtension.t, HNNExtension.of_injective φ, ?_⟩
  rw [← HNNExtension.equiv_eq_conj (φ := φ) ⟨g₁, mem_zpowers g₁⟩,
    zpowersMulEquivOfOrderOfEq_apply_gen]

/-- **Conjugacy-order dichotomy in overgroups**: the single-variable conjugacy equation
`x g₁ x⁻¹ = g₂` is solvable in an overgroup of `G` if and only if `orderOf g₁ = orderOf g₂`. -/
theorem isSolvableInOvergroup_conjEquationWord_iff {g₁ g₂ : G} :
    IsSolvableInOvergroup {conjEquationWord g₁ g₂} ↔ orderOf g₁ = orderOf g₂ := by
  constructor
  · rintro ⟨H, _, ι, v, hι, hv⟩
    have hconj := mem_V_singleton_conjEquationWord_iff.mp hv
    have hsemi : SemiconjBy (v PUnit.unit) (ι g₁) (ι g₂) := by rw [SemiconjBy, ← hconj]; group
    rw [← orderOf_injective ι hι g₁, ← orderOf_injective ι hι g₂]
    exact SemiconjBy.orderOf_eq (v PUnit.unit) hsemi
  · intro hord
    obtain ⟨H, instH, ι, t, hι, ht⟩ := exists_overgroup_conj_eq_of_orderOf_eq hord
    exact ⟨H, instH, ι, fun _ ↦ t, hι, mem_V_singleton_conjEquationWord_iff.mpr ht⟩

/-- **Concrete obstruction**: in the cyclic group `Multiplicative (ZMod 4)` of order `4`, the
conjugacy equation `x a x⁻¹ = a²` for generator `a = ofAdd 1` has no solution in any overgroup. -/
theorem not_isSolvableInOvergroup_conjEquationWord_zmod_four :
    ¬ IsSolvableInOvergroup
      {conjEquationWord (Multiplicative.ofAdd (1 : ZMod 4))
        (Multiplicative.ofAdd (2 : ZMod 4))} := by
  rw [isSolvableInOvergroup_conjEquationWord_iff]
  have h1 : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have h2 : orderOf (Multiplicative.ofAdd (2 : ZMod 4)) = 2 := by
    rw [orderOf_ofAdd_eq_addOrderOf]
    simpa using ZMod.addOrderOf_coe 2 (n := 4) (by decide)
  rw [h1, h2]; decide

end ConjugacyEquation

end TauCeti.GroupAlgGeom

/-! ### 2. Levin's Positive-Exponent Wreath Solution Theorem and Root Extraction -/

namespace RegularWreathProduct

section ConstEmbedding

variable (D Q : Type*) [Group D] [Group Q]

/-- The diagonal base embedding `D →* D ≀ᵣ Q` sending `d` to `⟨fun _ ↦ d, 1⟩`. -/
def const : D →* D ≀ᵣ Q where
  toFun d := ⟨fun _ ↦ d, 1⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

variable {D Q}

/-- Definitional unfolding of `RegularWreathProduct.const`. -/
theorem const_def (d : D) : const D Q d = ⟨fun _ ↦ d, 1⟩ := by rfl

@[simp, grind =]
theorem left_const (d : D) (q : Q) : (const D Q d).left q = d := by rfl

@[simp, grind =]
theorem right_const (d : D) : (const D Q d).right = 1 := by rfl

/-- For any groups `D` and `Q`, the diagonal base embedding `RegularWreathProduct.const D Q` is
injective. -/
theorem const_injective : Function.Injective (const D Q) := fun _ _ h ↦
  congrArg (fun w : D ≀ᵣ Q ↦ w.left 1) h

end ConstEmbedding

end RegularWreathProduct

namespace List

/-- **Palindromic product cancellation on `Fin n`**: for any map `f : Fin n → G` into a group `G`,
the product `∏_{j=0}^{n-1} f(j) f(n - 1 - j)⁻¹` equals `1`. -/
theorem prod_ofFn_mul_rev_inv {G : Type*} [Group G] :
    ∀ {n : ℕ} (f : Fin n → G),
      (List.ofFn fun j : Fin n ↦ f j * (f (Fin.rev j))⁻¹).prod = 1
  | 0, _ => by simp
  | 1, f => by simp [Fin.rev]
  | n + 2, f => by
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ', List.concat_eq_append, List.prod_append,
      List.prod_singleton]
    have ih := prod_ofFn_mul_rev_inv (fun i : Fin n ↦ f i.succ.castSucc)
    have hmid : (List.ofFn fun i : Fin n ↦ f i.castSucc.succ * (f i.castSucc.succ.rev)⁻¹) =
        (List.ofFn fun i : Fin n ↦ f i.succ.castSucc * (f i.rev.succ.castSucc)⁻¹) := by
      congr 1; funext i; rw [Fin.rev_succ, Fin.rev_castSucc, Fin.succ_castSucc]
    rw [hmid, ih, Fin.succ_last, Fin.rev_zero, Fin.rev_last]; group

/-- **Palindromic list product cancellation**: for every list `l : List G` in a group `G`,
`∏_{j=0}^{|l|-1} l[j] * l[|l| - 1 - j]⁻¹ = 1`. -/
theorem prod_ofFn_palindromic {G : Type*} [Group G] (l : List G) :
    (List.ofFn fun j : Fin l.length ↦ l[j.val] * (l[l.length - 1 - j.val])⁻¹).prod = 1 := by
  have h := prod_ofFn_mul_rev_inv (fun j : Fin l.length ↦ l[j.val])
  have heq : (fun j : Fin l.length ↦ l[j.val] * (l[l.length - 1 - j.val])⁻¹) =
      (fun j : Fin l.length ↦ l[j.val] * (l[(Fin.rev j).val])⁻¹) := by
    funext j
    have hj : l.length - 1 - j.val = (Fin.rev j).val := by simp [Fin.rev]; omega
    simp_rw [hj]
  rw [heq, h]

end List

namespace TauCeti.GroupAlgGeom

section LevinWreath

private theorem prod_ofFn_regularWreathProduct {D Q : Type*} [Group D] [Group Q]
    (σ : Q) : ∀ {m : ℕ} (F : Fin m → Q → D),
    (List.ofFn fun j : Fin m ↦ (⟨F j, σ⟩ : D ≀ᵣ Q)).prod =
      ⟨fun q ↦ (List.ofFn fun j : Fin m ↦ F j ((σ ^ j.val)⁻¹ * q)).prod, σ ^ m⟩
  | 0, _ => by ext <;> simp
  | m + 1, F => by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      prod_ofFn_regularWreathProduct σ (fun i : Fin m ↦ F i.castSucc)]
    ext q
    · simp only [RegularWreathProduct.mul_left, Pi.mul_apply]
      rw [List.ofFn_succ' (f := fun j : Fin (m + 1) ↦ F j ((σ ^ j.val)⁻¹ * q)),
        List.concat_eq_append, List.prod_append, List.prod_singleton]
      simp [Fin.val_castSucc]
    · simp [pow_succ]

/-- The positive-exponent single-variable word `c₀ x c₁ x ⋯ c_{d-1} x ∈ G[{x}]` associated to a
coefficient list `c = [c₀, …, c_{d-1}] : List G`. -/
def positiveExpWord {G : Type u} [Group G] (c : List G) : GX G PUnit.{u + 1} :=
  (c.map fun g ↦ inl g * inr (FreeGroup.of PUnit.unit)).prod

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.positiveExpWord`. -/
theorem positiveExpWord_def {G : Type u} [Group G] (c : List G) :
    positiveExpWord c = (c.map fun g ↦ inl g * inr (FreeGroup.of PUnit.unit)).prod := by rfl

@[simp, grind =]
theorem positiveExpWord_nil {G : Type u} [Group G] :
    positiveExpWord ([] : List G) = 1 := by rfl

@[simp, grind =]
theorem positiveExpWord_cons {G : Type u} [Group G] (g : G) (c : List G) :
    positiveExpWord (g :: c) =
      (inl g * inr (FreeGroup.of PUnit.unit)) * positiveExpWord c := by
  simp [positiveExpWord]

@[simp, grind =]
theorem eval_positiveExpWord {G : Type u} {H : Type*} [Group G] [Group H]
    (ι : G →* H) (v : PUnit.{u + 1} → H) (c : List G) :
    eval ι v (positiveExpWord c) = (c.map fun g ↦ ι g * v PUnit.unit).prod := by
  induction c with
  | nil => simp
  | cons g c ih => simp [ih]

/-- **Levin's explicit regular wreath-product solution**: for a nonempty list `c : List G` of length
`d ≥ 1`, the element `(q ↦ c[q.val]⁻¹, ofAdd 1)` in `G ≀ᵣ Multiplicative (ZMod c.length)`. -/
def levinWreathSolution {G : Type u} [Group G] (c : List G) (hc : c ≠ []) :
    G ≀ᵣ Multiplicative (ZMod c.length) :=
  have : NeZero c.length := ⟨(List.length_pos_iff.mpr hc).ne'⟩
  ⟨fun q ↦ (c[(Multiplicative.toAdd q).val]'(ZMod.val_lt _))⁻¹, Multiplicative.ofAdd 1⟩

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.levinWreathSolution`. -/
theorem levinWreathSolution_def {G : Type u} [Group G] (c : List G) (hc : c ≠ []) :
    have : NeZero c.length := ⟨(List.length_pos_iff.mpr hc).ne'⟩
    levinWreathSolution c hc =
      ⟨fun q ↦ (c[(Multiplicative.toAdd q).val]'(ZMod.val_lt _))⁻¹, Multiplicative.ofAdd 1⟩ := by
  rfl

@[simp, grind =]
theorem right_levinWreathSolution {G : Type u} [Group G] (c : List G) (hc : c ≠ []) :
    (levinWreathSolution c hc).right = Multiplicative.ofAdd 1 := by rfl

private theorem zmod_shift_val {d : ℕ} [NeZero d] (q : Multiplicative (ZMod d)) (j : ℕ)
    (hj : j < d) :
    (Multiplicative.toAdd (((Multiplicative.ofAdd (1 : ZMod d)) ^ j)⁻¹ * q)).val =
      if j ≤ (Multiplicative.toAdd q).val then (Multiplicative.toAdd q).val - j
      else d + (Multiplicative.toAdd q).val - j := by
  set s := (Multiplicative.toAdd q).val
  have hs : s < d := ZMod.val_lt _
  have hq : Multiplicative.toAdd q = (s : ZMod d) := (ZMod.natCast_zmod_val _).symm
  change (-(j • (1 : ZMod d)) + Multiplicative.toAdd q).val = _
  rw [nsmul_one]
  split_ifs with hjs
  · have hsub : -(j : ZMod d) + Multiplicative.toAdd q = ((s - j : ℕ) : ZMod d) := by
      rw [hq, Nat.cast_sub hjs]; ring
    rw [hsub, ZMod.val_natCast_of_lt (by omega)]
  · have hsub : -(j : ZMod d) + Multiplicative.toAdd q = ((d + s - j : ℕ) : ZMod d) := by
      rw [hq, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]; ring
    rw [hsub, ZMod.val_natCast_of_lt (by omega)]

/-- **Levin's positive-exponent wreath solution theorem** (product form): for every nonempty list
`c : List G`, `levinWreathSolution c hc` solves `Δ(c₀) h Δ(c₁) h ⋯ Δ(c_{d-1}) h = 1` in the regular
wreath product `G ≀ᵣ Multiplicative (ZMod c.length)`. -/
@[simp]
theorem prod_const_mul_levinWreathSolution {G : Type u} [Group G] (c : List G) (hc : c ≠ []) :
    (c.map fun g ↦ RegularWreathProduct.const G (Multiplicative (ZMod c.length)) g *
      levinWreathSolution c hc).prod = 1 := by
  have : NeZero c.length := ⟨(List.length_pos_iff.mpr hc).ne'⟩
  set d := c.length
  set Q := Multiplicative (ZMod d)
  set h := levinWreathSolution c hc
  have hmap : (c.map fun g ↦ RegularWreathProduct.const G Q g * h) =
      List.ofFn fun j : Fin d ↦
        (⟨fun q : Q ↦ c[j.val] * h.left q, Multiplicative.ofAdd (1 : ZMod d)⟩ : G ≀ᵣ Q) := by
    rw [← List.ofFn_getElem_eq_map]; congr 1; funext j; ext q <;> simp [h, levinWreathSolution]
  rw [hmap, prod_ofFn_regularWreathProduct]
  ext q
  · simp only [RegularWreathProduct.one_left, Pi.one_apply]
    set s := (Multiplicative.toAdd q).val
    have hs : s < d := ZMod.val_lt _
    have hsplit : (s + 1) + (d - 1 - s) = d := by omega
    have hfn : (List.ofFn fun j : Fin d ↦
        c[j.val] * h.left (((Multiplicative.ofAdd (1 : ZMod d)) ^ j.val)⁻¹ * q)) =
        (List.ofFn fun i : Fin (s + 1) ↦ c[i.val] * (c[s - i.val])⁻¹) ++
        (List.ofFn fun i : Fin (d - 1 - s) ↦ c[s + 1 + i.val] * (c[d - 1 - i.val])⁻¹) := by
      rw [← List.ofFn_fin_append, List.ofFn_congr hsplit.symm]
      congr 1; funext ⟨jval, hjval⟩; simp only [Fin.cast_mk]
      have hsh := zmod_shift_val q jval (by omega)
      by_cases hj : jval < s + 1
      · have happ : Fin.append (fun i : Fin (s + 1) ↦ c[i.val] * (c[s - i.val])⁻¹)
            (fun i : Fin (d - 1 - s) ↦ c[s + 1 + i.val] * (c[d - 1 - i.val])⁻¹) ⟨jval, hjval⟩ =
            c[jval] * (c[s - jval])⁻¹ := Fin.append_left _ _ ⟨jval, hj⟩
        rw [happ]; simp only [h, levinWreathSolution]; congr 2; congr 1
        have hle : jval ≤ (Multiplicative.toAdd q).val := Nat.lt_succ_iff.mp hj
        rw [hsh]; simp only [hle, ↓reduceIte]; rfl
      · have hrhs : Fin.append (fun i : Fin (s + 1) ↦ c[i.val] * (c[s - i.val])⁻¹)
            (fun i : Fin (d - 1 - s) ↦ c[s + 1 + i.val] * (c[d - 1 - i.val])⁻¹) ⟨jval, hjval⟩ =
            c[jval] * (c[d - 1 - (jval - (s + 1))])⁻¹ := by
          have happ : Fin.append (fun i : Fin (s + 1) ↦ c[i.val] * (c[s - i.val])⁻¹)
              (fun i : Fin (d - 1 - s) ↦ c[s + 1 + i.val] * (c[d - 1 - i.val])⁻¹)
              ⟨s + 1 + (jval - (s + 1)), by omega⟩ =
              c[s + 1 + (jval - (s + 1))] * (c[d - 1 - (jval - (s + 1))])⁻¹ :=
            Fin.append_right _ _ ⟨jval - (s + 1), by omega⟩
          have hjeq : (⟨jval, hjval⟩ : Fin ((s + 1) + (d - 1 - s))) =
              ⟨s + 1 + (jval - (s + 1)), by omega⟩ := by ext; simp; omega
          rw [hjeq, happ]
          have h1 : s + 1 + (jval - (s + 1)) = jval := by omega
          simp_rw [h1]
        rw [hrhs]; simp only [h, levinWreathSolution]; congr 2; congr 1
        have hnotle : ¬ jval ≤ (Multiplicative.toAdd q).val := by omega
        rw [hsh]; simp only [hnotle, ↓reduceIte]; omega
    rw [hfn, List.prod_append]
    have hlen1 : (c.take (s + 1)).length = s + 1 := List.length_take_of_le (by omega)
    have heq1 : (List.ofFn fun i : Fin (s + 1) ↦ c[i.val] * (c[s - i.val])⁻¹) =
        (List.ofFn fun j : Fin (c.take (s + 1)).length ↦
          (c.take (s + 1))[j.val] * ((c.take (s + 1))[(c.take (s + 1)).length - 1 - j.val])⁻¹) := by
      rw [List.ofFn_congr hlen1.symm]; congr 1; funext i; simp [List.getElem_take, hlen1]
    have hlen2 : (c.drop (s + 1)).length = d - 1 - s := by simp [d]; omega
    have heq2 : (List.ofFn fun i : Fin (d - 1 - s) ↦ c[s + 1 + i.val] * (c[d - 1 - i.val])⁻¹) =
        (List.ofFn fun j : Fin (c.drop (s + 1)).length ↦
          (c.drop (s + 1))[j.val] * ((c.drop (s + 1))[(c.drop (s + 1)).length - 1 - j.val])⁻¹) := by
      rw [List.ofFn_congr hlen2.symm]; congr 1; funext i
      simp only [Fin.val_cast, List.getElem_drop, hlen2]
      have hidx : s + 1 + (d - 1 - s - 1 - i.val) = d - 1 - i.val := by omega
      simp_rw [hidx]
    rw [heq1, List.prod_ofFn_palindromic, heq2, List.prod_ofFn_palindromic, one_mul]
  · simp only [RegularWreathProduct.one_right]
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]

/-- Evaluating `positiveExpWord c` at `levinWreathSolution c hc` along `RegularWreathProduct.const`
yields `1`. -/
theorem eval_positiveExpWord_levinWreathSolution {G : Type u} [Group G]
    (c : List G) (hc : c ≠ []) :
    eval (RegularWreathProduct.const G (Multiplicative (ZMod c.length)))
      (fun _ ↦ levinWreathSolution c hc) (positiveExpWord c) = 1 := by
  rw [eval_positiveExpWord]
  exact prod_const_mul_levinWreathSolution c hc

/-- **Levin's theorem (1962)**: every single-variable equation `positiveExpWord c` with coefficients
`c : List G` (either empty or of positive degree) is solvable in an overgroup of `G`. -/
theorem isSolvableInOvergroup_positiveExpWord {G : Type u} [Group G] (c : List G) :
    IsSolvableInOvergroup {positiveExpWord c} := by
  by_cases hc : c = []
  · subst hc; exact ⟨G, inferInstance, .id G, fun _ ↦ 1, Function.injective_id, by simp⟩
  · let Q₀ := Multiplicative (ZMod c.length)
    let Q : Type u := ULift.{u} Q₀
    let e : G ≀ᵣ Q₀ ≃* G ≀ᵣ Q := RegularWreathProduct.congr (.refl G) MulEquiv.ulift.symm
    let ι : G →* G ≀ᵣ Q := e.toMonoidHom.comp (RegularWreathProduct.const G Q₀)
    refine ⟨G ≀ᵣ Q, inferInstance, ι, fun _ ↦ e (levinWreathSolution c hc),
      e.injective.comp RegularWreathProduct.const_injective, mem_V.mpr fun w hw ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hw]
    have h1 := (congrArg e (eval_positiveExpWord_levinWreathSolution c hc)).trans (map_one e)
    have hcomp : eval (X := PUnit.{u + 1}) ι (fun _ ↦ e (levinWreathSolution c hc)) =
        e.toMonoidHom.comp (eval (X := PUnit.{u + 1}) (RegularWreathProduct.const G Q₀)
          (fun _ ↦ levinWreathSolution c hc)) := by rw [MonoidHom.comp_eval]; rfl
    exact (DFunLike.congr_fun hcomp (positiveExpWord c)).trans h1

/-- For any type `G` and `1 ≤ d`, the regular wreath carrier `G ≀ᵣ Multiplicative (ZMod d)` has
cardinality `Nat.card G ^ d * d` (in particular, a finite overgroup of `G` when `G` is finite). -/
theorem card_regularWreathProduct_zmod (G : Type u) {d : ℕ} (hd : 1 ≤ d) :
    Nat.card (G ≀ᵣ Multiplicative (ZMod d)) = Nat.card G ^ d * d := by
  have : NeZero d := ⟨by omega⟩
  rw [RegularWreathProduct.card]
  have hcard : Nat.card (Multiplicative (ZMod d)) = d := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  rw [hcard]

/-- **Adjunction of `d`-th roots in a regular wreath product**: for every `1 ≤ d` and every `g : G`,
there exists `h : G ≀ᵣ Multiplicative (ZMod d)` such that `h ^ d = const G _ g`. -/
theorem exists_pow_eq_in_regularWreathProduct {G : Type u} [Group G] {d : ℕ} (hd : 1 ≤ d)
    (g : G) :
    ∃ h : G ≀ᵣ Multiplicative (ZMod d),
      h ^ d = RegularWreathProduct.const G (Multiplicative (ZMod d)) g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let c : List G := g⁻¹ :: List.replicate k 1
  have hc : c ≠ [] := List.cons_ne_nil _ _
  have hlen : c.length = k + 1 := by simp [c]
  let h₀ := levinWreathSolution c hc
  have hsol := prod_const_mul_levinWreathSolution c hc
  change ((g⁻¹ :: List.replicate k 1).map fun x ↦
    RegularWreathProduct.const G (Multiplicative (ZMod c.length)) x * h₀).prod = 1 at hsol
  simp only [List.map_cons, List.map_replicate, map_one, one_mul, List.prod_cons,
    List.prod_replicate] at hsol
  let φQ : Multiplicative (ZMod c.length) ≃* Multiplicative (ZMod (k + 1)) :=
    hlen ▸ MulEquiv.refl _
  let e : G ≀ᵣ Multiplicative (ZMod c.length) ≃* G ≀ᵣ Multiplicative (ZMod (k + 1)) :=
    RegularWreathProduct.congr (.refl G) φQ
  refine ⟨e h₀, ?_⟩
  have he_const : ∀ x : G, e (RegularWreathProduct.const G (Multiplicative (ZMod c.length)) x) =
      RegularWreathProduct.const G (Multiplicative (ZMod (k + 1))) x := fun x ↦ by
    ext q
    · rfl
    · change Multiplicative.toAdd (φQ 1) = 0
      rw [map_one, toAdd_one]
  have h1 := congrArg e hsol
  rw [map_mul, map_mul, map_one, he_const, map_pow, mul_assoc, ← pow_succ', map_inv,
    inv_mul_eq_one] at h1
  exact h1.symm

/-- For every `d : ℕ` with `1 ≤ d` and every `g : G`, the root equation `x ^ d = g` is solvable in
an overgroup of `G`. -/
theorem isSolvableInOvergroup_root {G : Type u} [Group G] {d : ℕ} (hd : 1 ≤ d) (g : G) :
    IsSolvableInOvergroup
      {(inr (FreeGroup.of PUnit.unit) : GX G PUnit.{u + 1}) ^ d * (inl g)⁻¹} := by
  let Q₀ := Multiplicative (ZMod d)
  let Q : Type u := ULift.{u} Q₀
  let e : G ≀ᵣ Q₀ ≃* G ≀ᵣ Q := RegularWreathProduct.congr (.refl G) MulEquiv.ulift.symm
  obtain ⟨h₀, hh₀⟩ := exists_pow_eq_in_regularWreathProduct hd g
  refine ⟨G ≀ᵣ Q, inferInstance, e.toMonoidHom.comp (RegularWreathProduct.const G Q₀),
    fun _ ↦ e h₀, e.injective.comp RegularWreathProduct.const_injective, mem_V.mpr fun w hw ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hw]
  simp only [map_mul, map_pow, map_inv, eval_inr_of, eval_inl, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]
  rw [← map_pow, hh₀, mul_inv_cancel]

end LevinWreath

end TauCeti.GroupAlgGeom
