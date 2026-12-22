module

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Faces

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Genus-Preserving Map Surgeries and Concrete Genus Witnesses

Genus-monotonicity and genus-preserving combinatorial map surgeries on `SimpleGraph.graphGenus`
(`PaperLib.Combinatorics.GraphMinor.GridForcing.RibbonGenus`), together with exact orientable
genus witnesses for complete graphs $K_4$ and $K_7$:

1. **Map surgeries**: monotonicity of `graphGenus` under spanning subgraphs (`graphGenus_le_of_le`)
   and induced subgraphs (`graphGenus_induce_le`), edge subdivision (`graphGenus_subdivideEdge_le`),
   subdivided star contraction (`starContractGraph`, `graphGenus_starContract_le`), and degree-`3`
   vertex blow-up into a triangle (`blowUpDegThree`, `graphGenus_blowUpDegThree_le`).
2. **Concrete genus witnesses**: exact orientable genus computations for $K_4$ (`graphGenus = 0`)
   and $K_7$ (`graphGenus = 1`) via triangular rotation systems and Euler's formula.

## Main declarations

* `SimpleGraph.graphGenus_le_of_le`, `SimpleGraph.graphGenus_induce_le`: subgraph monotonicity.
* `SimpleGraph.graphGenus_subdivideEdge_le`: edge subdivision preserves or decreases genus.
* `SimpleGraph.starContractGraph`, `SimpleGraph.graphGenus_starContract_le`: subdivided star
  contraction along an edge preserves or decreases genus.
* `SimpleGraph.blowUpDegThree`, `SimpleGraph.graphGenus_blowUpDegThree_le`: replacing a degree-`3`
  vertex by a triangle preserves or decreases genus.
* `SimpleGraph.graphGenus_top_fin_four`, `SimpleGraph.graphGenus_top_fin_seven_le_one`,
  `SimpleGraph.graphGenus_top_fin_seven`, `SimpleGraph.exists_planar_and_toroidal_complete_graph`:
  exact orientable genus witnesses for $K_4$ and $K_7$.
-/

@[expose] public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

/-! ### 3. Genus-Preserving Map Surgeries and Concrete Genus Witnesses -/

section MapSurgeries

/-- Orientable combinatorial genus is monotone under spanning subgraph inclusion `H ≤ G`. -/
theorem graphGenus_le_of_le {V : Type*} [Finite V] {H G : SimpleGraph V} (hle : H ≤ G) :
    H.graphGenus ≤ G.graphGenus :=
  (IsMinor.of_injective_of_adj Function.injective_id fun _ _ h ↦ hle h).graphGenus_le

/-- Orientable combinatorial genus is monotone under taking induced subgraphs. -/
theorem graphGenus_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).graphGenus ≤ G.graphGenus :=
  (IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h ↦ h).graphGenus_le

private lemma isGraphRotation_of_fst {W : Type*} {H : SimpleGraph W} {ρ : Perm H.Dart}
    (hfst : ∀ d : H.Dart, (ρ d).fst = d.fst)
    (htrans : ∀ d₁ d₂ : H.Dart, d₁.fst = d₂.fst → ρ.SameCycle d₁ d₂) :
    IsGraphRotation H ρ := fun d₁ d₂ ↦ by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, htrans d₁ d₂⟩
  have hinv : ∀ d : H.Dart, (ρ⁻¹ d).fst = d.fst := fun d ↦ by
    have := hfst (ρ⁻¹ d); simpa using this.symm
  have hpow : ∀ m : ℤ, ((ρ ^ m) d₁).fst = d₁.fst := fun m ↦
    Int.induction_on m rfl
      (fun n ih ↦ by rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, hfst, ih])
      (fun n ih ↦ by
        rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply,
          hinv, ih])
  exact (hpow k).symm.trans (congrArg (fun d : H.Dart ↦ d.fst) hk)

private lemma permCongr_zpow_aux {X Y : Type*} (e : X ≃ Y) (g : Perm X) (k : ℤ) :
    e.permCongr (g ^ k) = e.permCongr g ^ k := by
  have h1 : e.permCongr 1 = 1 := Equiv.ext fun _ ↦ by simp [Equiv.permCongr_apply]
  have hinv : e.permCongr g⁻¹ = (e.permCongr g)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← Equiv.permCongr_mul, mul_inv_cancel, h1])
  refine Int.induction_on k (by simpa using h1)
    (fun _ ih ↦ by rw [zpow_add, zpow_one, zpow_add, zpow_one, Equiv.permCongr_mul, ih])
    (fun _ ih ↦ by
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one, Equiv.permCongr_mul,
        ih, hinv])

private lemma sameCycle_permCongr_iff_aux {X Y : Type*} (e : X ≃ Y) (ρ : Perm X) (a b : Y) :
    (e.permCongr ρ).SameCycle a b ↔ ρ.SameCycle (e.symm a) (e.symm b) :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k, by
      have hk' : (e.permCongr ρ ^ k) a = b := hk; rw [← permCongr_zpow_aux] at hk'
      simpa [Equiv.permCongr_apply] using congrArg e.symm hk'⟩,
   fun ⟨k, hk⟩ ↦ ⟨k, by
      rw [← permCongr_zpow_aux]; simpa [Equiv.permCongr_apply] using congrArg e hk⟩⟩

private lemma sumCongr_zpow_aux {X₁ X₂ : Type*} (σ₁ : Perm X₁) (σ₂ : Perm X₂) (k : ℤ) :
    Perm.sumCongr σ₁ σ₂ ^ k = Perm.sumCongr (σ₁ ^ k) (σ₂ ^ k) :=
  Int.induction_on k (Equiv.ext fun a ↦ by cases a <;> simp)
    (fun _ ih ↦ by
      rw [zpow_add, zpow_one, ih, zpow_add, zpow_one, zpow_add, zpow_one]
      exact Equiv.ext fun a ↦ by cases a <;> rfl)
    (fun _ ih ↦ by
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ih, zpow_add, zpow_neg_one, zpow_add,
        zpow_neg_one]
      exact Equiv.ext fun a ↦ by cases a <;> rfl)

private lemma orbitCount_sumCongr_aux {X₁ X₂ : Type*} [Finite X₁] [Finite X₂]
    (σ₁ : Perm X₁) (σ₂ : Perm X₂) :
    orbitCount (Perm.sumCongr σ₁ σ₂) = orbitCount σ₁ + orbitCount σ₂ := by
  have hL : ∀ x y, (Perm.sumCongr σ₁ σ₂).SameCycle (Sum.inl x) (Sum.inl y) ↔ σ₁.SameCycle x y :=
    fun _ _ ↦ ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simpa [sumCongr_zpow_aux] using hk⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by rw [sumCongr_zpow_aux]; exact congrArg Sum.inl hk⟩⟩
  have hR : ∀ x y, (Perm.sumCongr σ₁ σ₂).SameCycle (Sum.inr x) (Sum.inr y) ↔ σ₂.SameCycle x y :=
    fun _ _ ↦ ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simpa [sumCongr_zpow_aux] using hk⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by rw [sumCongr_zpow_aux]; exact congrArg Sum.inr hk⟩⟩
  have hLR : ∀ x y, ¬ (Perm.sumCongr σ₁ σ₂).SameCycle (Sum.inl x) (Sum.inr y) :=
    fun _ _ ⟨k, hk⟩ ↦ by
      change (Perm.sumCongr σ₁ σ₂ ^ k) _ = _ at hk; rw [sumCongr_zpow_aux] at hk
      exact Sum.inl_ne_inr hk
  let φ : Quotient (SameCycle.setoid σ₁) ⊕ Quotient (SameCycle.setoid σ₂) →
      Quotient (SameCycle.setoid (Perm.sumCongr σ₁ σ₂)) :=
    Sum.elim (Quotient.map Sum.inl fun _ _ h ↦ (hL _ _).mpr h)
      (Quotient.map Sum.inr fun _ _ h ↦ (hR _ _).mpr h)
  have hbij : Function.Bijective φ := ⟨by
    rintro (q₁ | q₁) (q₂ | q₂) h
    · exact Quotient.inductionOn₂ q₁ q₂ (fun a b h ↦
        congrArg Sum.inl (Quotient.sound ((hL a b).mp (Quotient.exact h)))) h
    · exact Quotient.inductionOn₂ q₁ q₂ (fun a b h ↦ (hLR a b (Quotient.exact h)).elim) h
    · exact Quotient.inductionOn₂ q₁ q₂ (fun a b h ↦
        (hLR b a (SameCycle.symm (Quotient.exact h))).elim) h
    · exact Quotient.inductionOn₂ q₁ q₂ (fun a b h ↦
        congrArg Sum.inr (Quotient.sound ((hR a b).mp (Quotient.exact h)))) h,
    fun q ↦ by
      obtain ⟨x | x, rfl⟩ := Quotient.exists_rep q
      · exact ⟨Sum.inl (Quotient.mk _ x), rfl⟩
      · exact ⟨Sum.inr (Quotient.mk _ x), rfl⟩⟩
  rw [orbitCount_def, orbitCount_def, orbitCount_def, ← Nat.card_sum]
  exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm

private lemma not_sameCycle_of_fixed {X : Type*} {τ : Perm X} {x y : X}
    (hx : τ x = x) (hne : y ≠ x) : ¬ τ.SameCycle y x := by
  intro hsc; obtain ⟨k, hk⟩ := hsc.symm
  have hinv : τ⁻¹ x = x := by have := congrArg (τ⁻¹ : Perm X) hx; simpa using this.symm
  have hpow : ∀ m : ℤ, (τ ^ m) x = x := fun m ↦
    Int.induction_on m rfl
      (fun _ ih ↦ by rw [zpow_add, zpow_one, Perm.mul_apply, hx, ih])
      (fun _ ih ↦ by rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Perm.mul_apply, hinv, ih])
  exact hne ((hpow k).symm.trans hk).symm

private lemma eq_or_eq_of_sameCycle_two {X : Type*} {ρ : Perm X} {a b c : X}
    (hab : ρ a = b) (hba : ρ b = a) (hsc : ρ.SameCycle a c) : c = a ∨ c = b := by
  obtain ⟨k, hk⟩ := hsc
  have hinv_a : ρ⁻¹ a = b := by rw [← hba]; simp
  have hinv_b : ρ⁻¹ b = a := by rw [← hab]; simp
  have hpow : ∀ m : ℤ, (ρ ^ m) a = a ∨ (ρ ^ m) a = b := fun m ↦
    Int.induction_on m (Or.inl rfl)
      (fun n ih ↦ by
        rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr hab
        · exact Or.inl hba)
      (fun n ih ↦ by
        rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
        rcases ih with h | h <;> rw [h]
        · exact Or.inr hinv_a
        · exact Or.inl hinv_b)
  rcases hpow k with h | h
  · exact Or.inl (hk.symm.trans h)
  · exact Or.inr (hk.symm.trans h)

private lemma orbitCount_of_isGraphRotation {W : Type*} {H : SimpleGraph W}
    {ρ : Perm H.Dart} (hρ : IsGraphRotation H ρ) :
    orbitCount ρ = Nat.card {v : W // ∃ w : W, H.Adj v w} := by
  let φ : Quotient (SameCycle.setoid ρ) → {v : W // ∃ w : W, H.Adj v w} :=
    Quotient.lift (fun d : H.Dart ↦ ⟨d.fst, d.snd, d.adj⟩) fun _ _ h ↦ Subtype.ext ((hρ _ _).mp h)
  have hbij : Function.Bijective φ :=
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun _ _ h ↦
        Quotient.sound ((hρ _ _).mpr (congrArg Subtype.val h))) h,
     fun ⟨v, w, hvw⟩ ↦ ⟨Quotient.mk _ ⟨(v, w), hvw⟩, rfl⟩⟩
  rw [orbitCount_def, Nat.card_congr (Equiv.ofBijective φ hbij)]

private lemma orbitRel_closure_map {X Y : Type*} {ρ₁ α₁ : Perm X} {ρ₂ α₂ : Perm Y} (f : X → Y)
    (hρ : ∀ x, orbitRel (Subgroup.closure {ρ₂, α₂}) Y (f (ρ₁ x)) (f x))
    (hα : ∀ x, orbitRel (Subgroup.closure {ρ₂, α₂}) Y (f (α₁ x)) (f x)) :
    ∀ g ∈ Subgroup.closure ({ρ₁, α₁} : Set (Perm X)),
      ∀ x, orbitRel (Subgroup.closure {ρ₂, α₂}) Y (f (g x)) (f x) := fun g hg ↦ by
  let H₂ := Subgroup.closure ({ρ₂, α₂} : Set (Perm Y))
  refine Subgroup.closure_induction ?_ (fun _ ↦ ⟨1, rfl⟩)
    (fun a b _ _ ha hb x ↦ (orbitRel H₂ Y).trans (ha (b x)) (hb x))
    (fun a _ ha x ↦ by
      have h := ha (a⁻¹ x); simp only [Perm.coe_inv, Equiv.apply_symm_apply] at h
      exact (orbitRel H₂ Y).symm h) hg
  rintro t (rfl | ht) x
  · exact hρ x
  · rw [Set.mem_singleton_iff.mp ht]; exact hα x

private lemma card_orbitRelQuotient_eq_of_section {X Y : Type*} {ρ₁ α₁ : Perm X}
    {ρ₂ α₂ : Perm Y} (ι : X → Y) (π : Y → X) (hπι : ∀ x, π (ι x) = x)
    (hιρ : ∀ x, orbitRel (Subgroup.closure {ρ₂, α₂}) Y (ι (ρ₁ x)) (ι x))
    (hια : ∀ x, orbitRel (Subgroup.closure {ρ₂, α₂}) Y (ι (α₁ x)) (ι x))
    (hπρ : ∀ y, orbitRel (Subgroup.closure {ρ₁, α₁}) X (π (ρ₂ y)) (π y))
    (hπα : ∀ y, orbitRel (Subgroup.closure {ρ₁, α₁}) X (π (α₂ y)) (π y))
    (hsec : ∀ y, orbitRel (Subgroup.closure {ρ₂, α₂}) Y (ι (π y)) y) :
    Nat.card (orbitRel.Quotient (Subgroup.closure {ρ₂, α₂}) Y) =
      Nat.card (orbitRel.Quotient (Subgroup.closure {ρ₁, α₁}) X) := by
  have h1 := orbitRel_closure_map ι hιρ hια; have h2 := orbitRel_closure_map π hπρ hπα
  exact Nat.card_congr (Equiv.symm
    { toFun := Quotient.lift (fun x ↦ Quotient.mk'' (ι x))
        fun _ _ ⟨⟨g, hg⟩, h⟩ ↦ Quotient.sound (h ▸ h1 g hg _)
      invFun := Quotient.lift (fun y ↦ Quotient.mk'' (π y))
        fun _ _ ⟨⟨g, hg⟩, h⟩ ↦ Quotient.sound (h ▸ h2 g hg _)
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
        change Quotient.mk'' (π (ι x)) = Quotient.mk'' x; rw [hπι]
      right_inv := fun q ↦ Quotient.inductionOn q fun y ↦ Quotient.sound (hsec y) })

private lemma card_orbitRelQuotient_permCongr_aux {X Y : Type*} (e : X ≃ Y) (ρ α : Perm X) :
    Nat.card (orbitRel.Quotient (Subgroup.closure {e.permCongr ρ, e.permCongr α}) Y) =
      Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, α}) X) :=
  card_orbitRelQuotient_eq_of_section e e.symm e.symm_apply_apply
    (fun _ ↦ ⟨⟨e.permCongr ρ, Subgroup.subset_closure (Set.mem_insert _ _)⟩, by simp⟩)
    (fun _ ↦ ⟨⟨e.permCongr α, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, by simp⟩)
    (fun _ ↦ ⟨⟨ρ, Subgroup.subset_closure (Set.mem_insert _ _)⟩, by simp⟩)
    (fun _ ↦ ⟨⟨α, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, by simp⟩)
    (fun _ ↦ ⟨1, by simp⟩)

private lemma rotationGenus_eq_of_dartSurgery {V W Extra : Type*} [Finite V] [Finite W]
    [Fintype Extra] {G : SimpleGraph V} {G' : SimpleGraph W} {ρ : Perm G.Dart}
    (e : G.Dart ⊕ Extra ≃ G'.Dart) (ρ0 : Perm (G.Dart ⊕ Extra)) {dV dF : ℕ}
    (hV : orbitCount ρ0 = orbitCount ρ + dV)
    (hF : orbitCount (e.symm.permCongr (dartSymmPerm G') * ρ0) =
      orbitCount (dartSymmPerm G * ρ) + dF)
    (hE : Fintype.card Extra = 2 * (dV + dF))
    (hC : Nat.card (orbitRel.Quotient
        (Subgroup.closure {ρ0, e.symm.permCongr (dartSymmPerm G')}) (G.Dart ⊕ Extra)) =
      Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, dartSymmPerm G}) G.Dart)) :
    rotationGenus G' (e.permCongr ρ0) = rotationGenus G ρ := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite G'.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let _ : Fintype G'.Dart := Fintype.ofFinite G'.Dart
  let α0 := e.symm.permCongr (dartSymmPerm G')
  have hα0 : e.permCongr α0 = dartSymmPerm G' :=
    Equiv.ext fun x ↦ by simp [α0, Equiv.permCongr_apply]
  have hedge : involutionEdgeCount α0 = involutionEdgeCount (dartSymmPerm G) + (dV + dF) := by
    have h1 := two_mul_involutionEdgeCount_of_isPerfectMatching (isPerfectMatching_dartSymmPerm G)
    have h2 : involutionEdgeCount (dartSymmPerm G') = involutionEdgeCount α0 := by
      rw [← hα0, involutionEdgeCount_permCongr]
    have h3 := two_mul_involutionEdgeCount_of_isPerfectMatching (isPerfectMatching_dartSymmPerm G')
    have hc : Fintype.card G'.Dart = Fintype.card G.Dart + Fintype.card Extra := by
      rw [← Fintype.card_congr e, Fintype.card_sum]
    omega
  have hχ :
      dartEulerChar (e.permCongr ρ0) (dartSymmPerm G') = dartEulerChar ρ (dartSymmPerm G) := by
    rw [← hα0, dartEulerChar_permCongr, dartEulerChar_def, dartEulerChar_def, hV, hedge, hF]; omega
  have hcomp :
      Nat.card (orbitRel.Quotient (Subgroup.closure {e.permCongr ρ0, dartSymmPerm G'}) G'.Dart) =
        Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, dartSymmPerm G}) G.Dart) := by
    rw [← hα0, card_orbitRelQuotient_permCongr_aux]; exact hC
  have h1 := two_mul_rotationGenus G' (e.permCongr ρ0); have h2 := two_mul_rotationGenus G ρ
  rw [hχ, hcomp] at h1; omega

private noncomputable def subdivideEdgeDartEquiv {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) : G.Dart ⊕ Bool ≃ (G.subdivideEdge s(u, v)).Dart := by
  classical
  let G' := G.subdivideEdge s(u, v)
  let duv : G.Dart := ⟨(u, v), huv⟩; let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  have hduv_ne : duv ≠ dvu := fun h ↦ huv.ne (congrArg (fun d : G.Dart ↦ d.fst) h)
  have hsu : G'.Adj (Sum.inl u) (Sum.inr ()) :=
    (subdivideEdge_adj_inl_inr G s(u, v) u ()).mpr (Sym2.mem_mk_left u v)
  have hsv : G'.Adj (Sum.inl v) (Sum.inr ()) :=
    (subdivideEdge_adj_inl_inr G s(u, v) v ()).mpr (Sym2.mem_mk_right u v)
  exact
    { toFun := Sum.elim (fun d ↦
          if h1 : d = duv then ⟨(Sum.inl u, Sum.inr ()), hsu⟩
          else if h2 : d = dvu then ⟨(Sum.inl v, Sum.inr ()), hsv⟩
          else ⟨(Sum.inl d.fst, Sum.inl d.snd),
            (subdivideEdge_adj_inl_inl G s(u, v) d.fst d.snd).mpr ⟨d.adj, fun heq ↦ by
              rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact h1 (Dart.ext _ _ (Prod.ext ha hb))
              · exact h2 (Dart.ext _ _ (Prod.ext ha hb))⟩⟩)
        (fun | false => ⟨(Sum.inr (), Sum.inl u), hsu.symm⟩
             | true => ⟨(Sum.inr (), Sum.inl v), hsv.symm⟩)
      invFun := fun
        | ⟨⟨Sum.inl x, Sum.inl y⟩, h⟩ =>
          Sum.inl ⟨(x, y), ((subdivideEdge_adj_inl_inl G s(u, v) x y).mp h).1⟩
        | ⟨⟨Sum.inl x, Sum.inr ()⟩, _⟩ => if x = u then Sum.inl duv else Sum.inl dvu
        | ⟨⟨Sum.inr (), Sum.inl y⟩, _⟩ => if y = u then Sum.inr false else Sum.inr true
        | ⟨⟨Sum.inr (), Sum.inr ()⟩, h⟩ => (subdivideEdge_adj_inr_inr G s(u, v) () () h).elim
      left_inv := by
        rintro (d | b)
        · dsimp only [Sum.elim_inl]; split_ifs with h1 h2
          · simp [h1]
          · simp [h2, huv.ne.symm]
          · rfl
        · cases b <;> simp [huv.ne.symm]
      right_inv := by
        rintro ⟨⟨x | ⟨⟩, y | ⟨⟩⟩, h⟩
        · have hne := ((subdivideEdge_adj_inl_inl G s(u, v) x y).mp h).2
          have h1 : (⟨(x, y), ((subdivideEdge_adj_inl_inl G s(u, v) x y).mp h).1⟩ : G.Dart) ≠
              duv := fun eq ↦ hne (congrArg₂ (fun a b ↦ s(a, b))
            (congrArg (fun z : G.Dart ↦ z.fst) eq) (congrArg (fun z : G.Dart ↦ z.snd) eq))
          have h2 : (⟨(x, y), ((subdivideEdge_adj_inl_inl G s(u, v) x y).mp h).1⟩ : G.Dart) ≠
              dvu := fun eq ↦ hne ((congrArg₂ (fun a b ↦ s(a, b))
            (congrArg (fun z : G.Dart ↦ z.fst) eq) (congrArg (fun z : G.Dart ↦ z.snd) eq)).trans
            Sym2.eq_swap)
          simp [h1, h2]
        · rcases Sym2.mem_iff.mp ((subdivideEdge_adj_inl_inr G s(u, v) x ()).mp h) with rfl | rfl
          · simp
          · simp [huv.ne.symm, hduv_ne.symm]
        · rcases Sym2.mem_iff.mp ((subdivideEdge_adj_inr_inl G s(u, v) () y).mp h) with rfl | rfl
          · simp
          · simp [huv.ne.symm]
        · exact (subdivideEdge_adj_inr_inr G s(u, v) () () h).elim }

private lemma subdivideEdge_isGraphRotation_aux {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) :
    IsGraphRotation (G.subdivideEdge s(u, v))
      ((subdivideEdgeDartEquiv huv).permCongr (Perm.sumCongr ρ (Equiv.swap false true))) := by
  have he_fst : ∀ d : G.Dart, (subdivideEdgeDartEquiv huv (Sum.inl d)).fst = Sum.inl d.fst :=
    fun d ↦ by
      dsimp [subdivideEdgeDartEquiv]; split_ifs with h1 h2
      · rw [h1]
      · rw [h2]
      · rfl
  have he_fst_inr : ∀ b : Bool, (subdivideEdgeDartEquiv huv (Sum.inr b)).fst = Sum.inr () :=
    fun b ↦ by cases b <;> rfl
  exact isGraphRotation_of_fst
    (fun d ↦ by
      obtain ⟨x | b, rfl⟩ := (subdivideEdgeDartEquiv huv).surjective d
      · simp [Equiv.permCongr_apply, he_fst, hρ.fst_apply]
      · simp [Equiv.permCongr_apply, he_fst_inr])
    (fun d₁ d₂ hfst ↦ by
      obtain ⟨x₁, rfl⟩ := (subdivideEdgeDartEquiv huv).surjective d₁
      obtain ⟨x₂, rfl⟩ := (subdivideEdgeDartEquiv huv).surjective d₂
      rw [sameCycle_permCongr_iff_aux]; simp only [Equiv.symm_apply_apply]
      rcases x₁ with a₁ | b₁ <;> rcases x₂ with a₂ | b₂
      · rw [he_fst, he_fst] at hfst; obtain ⟨k, hk⟩ := (hρ a₁ a₂).mpr (Sum.inl.inj hfst)
        exact ⟨k, by
          change (Perm.sumCongr ρ _ ^ k) _ = _; rw [sumCongr_zpow_aux]; exact congrArg Sum.inl hk⟩
      · rw [he_fst, he_fst_inr] at hfst; exact (Sum.inl_ne_inr hfst).elim
      · rw [he_fst_inr, he_fst] at hfst; exact (Sum.inr_ne_inl hfst).elim
      · obtain ⟨k, hk⟩ : (Equiv.swap false true).SameCycle b₁ b₂ := by
          cases b₁ <;> cases b₂ <;> first | exact SameCycle.refl _ _ | exact ⟨1, by decide⟩
        exact ⟨k, by
          change (Perm.sumCongr ρ _ ^ k) _ = _; rw [sumCongr_zpow_aux]; exact congrArg Sum.inr hk⟩)

private lemma subdivideEdge_α0_action_aux {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) :
    let e := subdivideEdgeDartEquiv huv
    let α0 : Perm (G.Dart ⊕ Bool) := e.symm.permCongr (dartSymmPerm (G.subdivideEdge s(u, v)))
    let duv : G.Dart := ⟨(u, v), huv⟩
    let dvu : G.Dart := ⟨(v, u), huv.symm⟩
    α0 (Sum.inl duv) = Sum.inr false ∧ α0 (Sum.inl dvu) = Sum.inr true ∧
      α0 (Sum.inr false) = Sum.inl duv ∧ α0 (Sum.inr true) = Sum.inl dvu ∧
      ∀ d : G.Dart, d ≠ duv → d ≠ dvu → α0 (Sum.inl d) = Sum.inl d.symm := by
  classical
  let duv : G.Dart := ⟨(u, v), huv⟩; let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  have hduv_ne : duv ≠ dvu := fun h ↦ huv.ne (congrArg (fun d : G.Dart ↦ d.fst) h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply (subdivideEdgeDartEquiv huv).injective
    simp [Equiv.permCongr_apply, subdivideEdgeDartEquiv]
  · apply (subdivideEdgeDartEquiv huv).injective
    simp [Equiv.permCongr_apply, subdivideEdgeDartEquiv, duv, dvu, hduv_ne.symm, huv.ne.symm]
  · apply (subdivideEdgeDartEquiv huv).injective
    simp [Equiv.permCongr_apply, subdivideEdgeDartEquiv]
  · apply (subdivideEdgeDartEquiv huv).injective
    simp [Equiv.permCongr_apply, subdivideEdgeDartEquiv, duv, dvu, hduv_ne.symm, huv.ne.symm]
  · intro d h1 h2; apply (subdivideEdgeDartEquiv huv).injective
    have h1s : d.symm ≠ duv := fun h ↦ h2 (by rw [← Dart.symm_symm d, h]; rfl)
    have h2s : d.symm ≠ dvu := fun h ↦ h1 (by rw [← Dart.symm_symm d, h]; rfl)
    simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply, dartSymmPerm_apply]
    change (subdivideEdgeDartEquiv huv (Sum.inl d)).symm =
      subdivideEdgeDartEquiv huv (Sum.inl d.symm)
    dsimp only [subdivideEdgeDartEquiv, Equiv.coe_fn_mk, Sum.elim_inl]
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h1s, dite_eq_right h2s]; rfl

private lemma subdivideEdge_orbitCount_face_aux {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) (ρ : Perm G.Dart) :
    orbitCount (((subdivideEdgeDartEquiv huv).symm.permCongr
      (dartSymmPerm (G.subdivideEdge s(u, v)))) * (Perm.sumCongr ρ (Equiv.swap false true))) =
      orbitCount (dartSymmPerm G * ρ) + 0 := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let e := subdivideEdgeDartEquiv huv
  let ρ0 : Perm (G.Dart ⊕ Bool) := Perm.sumCongr ρ (Equiv.swap false true)
  let α0 : Perm (G.Dart ⊕ Bool) := e.symm.permCongr (dartSymmPerm (G.subdivideEdge s(u, v)))
  let duv : G.Dart := ⟨(u, v), huv⟩; let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  have hduv_ne : duv ≠ dvu := fun h ↦ huv.ne (congrArg (fun d : G.Dart ↦ d.fst) h)
  obtain ⟨hα0_duv, hα0_dvu, hα0_f, hα0_t, hα0_other⟩ := subdivideEdge_α0_action_aux huv
  let σ := dartSymmPerm G * ρ; let τ := Perm.sumCongr σ (1 : Perm Bool)
  let τ₁ := Equiv.swap (Sum.inl duv) (Sum.inr true) * τ
  have hface_eq : α0 * ρ0 = Equiv.swap (Sum.inl dvu) (Sum.inr false) * τ₁ := by
    ext x; rcases x with d | b
    · change α0 (Sum.inl (ρ d)) = Equiv.swap (Sum.inl dvu) (Sum.inr false)
        (Equiv.swap (Sum.inl duv) (Sum.inr true) (Sum.inl (dartSymmPerm G (ρ d))))
      by_cases h1 : ρ d = duv
      · rw [h1, hα0_duv, show dartSymmPerm G duv = dvu from rfl,
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hduv_ne (Sum.inl.inj h).symm) Sum.inl_ne_inr,
          Equiv.swap_apply_left]
      · by_cases h2 : ρ d = dvu
        · rw [h2, hα0_dvu, show dartSymmPerm G dvu = duv from rfl, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (by simp)]
        · have hs1 : dartSymmPerm G (ρ d) ≠ duv := fun h ↦
            h2 (Dart.symm_involutive.injective (h.trans (show duv = dvu.symm from rfl)))
          have hs2 : dartSymmPerm G (ρ d) ≠ dvu := fun h ↦
            h1 (Dart.symm_involutive.injective (h.trans (show dvu = duv.symm from rfl)))
          rw [hα0_other (ρ d) h1 h2,
            Equiv.swap_apply_of_ne_of_ne (fun h ↦ hs1 (Sum.inl.inj h)) Sum.inl_ne_inr,
            Equiv.swap_apply_of_ne_of_ne (fun h ↦ hs2 (Sum.inl.inj h)) Sum.inl_ne_inr]; rfl
    · cases b
      · change α0 (Sum.inr true) = Equiv.swap (Sum.inl dvu) (Sum.inr false)
          (Equiv.swap (Sum.inl duv) (Sum.inr true) (Sum.inr false))
        rw [hα0_t, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (by simp), Equiv.swap_apply_right]
      · change α0 (Sum.inr false) = Equiv.swap (Sum.inl dvu) (Sum.inr false)
          (Equiv.swap (Sum.inl duv) (Sum.inr true) (Sum.inr true))
        rw [hα0_f, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hduv_ne (Sum.inl.inj h)) Sum.inl_ne_inr]
  have h0 : orbitCount (Equiv.swap (Sum.inl dvu) (Sum.inr false) * τ₁) + 1 = orbitCount τ₁ :=
    orbitCount_swap_mul_add_one_of_not_sameCycle
      (not_sameCycle_of_fixed (show τ₁ (Sum.inr false) = Sum.inr false by
        change Equiv.swap (Sum.inl duv) (Sum.inr true) (Sum.inr false) = _
        exact Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (by simp)) Sum.inl_ne_inr)
  have h1 : orbitCount τ₁ + 1 = orbitCount τ :=
    orbitCount_swap_mul_add_one_of_not_sameCycle
      (not_sameCycle_of_fixed (x := Sum.inr true) (y := Sum.inl duv) (τ := τ) rfl Sum.inl_ne_inr)
  have hτ : orbitCount τ = orbitCount σ + 2 := by
    rw [orbitCount_sumCongr_aux, orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_bool]
  dsimp only [σ] at hτ; change orbitCount (α0 * ρ0) = _; rw [hface_eq]; omega

/-- Subdividing an existing edge `s(u, v)` of a finite simple graph does not increase its
orientable combinatorial genus. -/
theorem graphGenus_subdivideEdge_le {V : Type*} [Finite V] {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) : (G.subdivideEdge s(u, v)).graphGenus ≤ G.graphGenus := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus G
  let e := subdivideEdgeDartEquiv huv
  let ρ0 : Perm (G.Dart ⊕ Bool) := Perm.sumCongr ρ (Equiv.swap false true)
  let α0 : Perm (G.Dart ⊕ Bool) := e.symm.permCongr (dartSymmPerm (G.subdivideEdge s(u, v)))
  let duv : G.Dart := ⟨(u, v), huv⟩; let dvu : G.Dart := ⟨(v, u), huv.symm⟩
  obtain ⟨hα0_duv, hα0_dvu, hα0_f, hα0_t, hα0_other⟩ := subdivideEdge_α0_action_aux huv
  have hrot' : IsGraphRotation (G.subdivideEdge s(u, v)) (e.permCongr ρ0) :=
    subdivideEdge_isGraphRotation_aux huv hρ
  have horb_face : orbitCount (α0 * ρ0) = orbitCount (dartSymmPerm G * ρ) + 0 :=
    subdivideEdge_orbitCount_face_aux huv ρ
  have horb_rot : orbitCount ρ0 = orbitCount ρ + 1 := by
    rw [orbitCount_sumCongr_aux]
    have hsw : orbitCount (Equiv.swap false true) + 1 = 2 := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_bool] using
        orbitCount_swap_add_one (by decide : false ≠ true)
    omega
  let H := Subgroup.closure ({ρ, dartSymmPerm G} : Set (Perm G.Dart))
  let H0 := Subgroup.closure ({ρ0, α0} : Set (Perm (G.Dart ⊕ Bool)))
  have hρ0m : ρ0 ∈ H0 := Subgroup.subset_closure (Set.mem_insert _ _)
  have hα0m : α0 ∈ H0 := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hρm : ρ ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hαm : dartSymmPerm G ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hC : Nat.card (orbitRel.Quotient H0 (G.Dart ⊕ Bool)) =
      Nat.card (orbitRel.Quotient H G.Dart) :=
    card_orbitRelQuotient_eq_of_section Sum.inl
      (Sum.elim id (fun | false => duv | true => dvu)) (fun _ ↦ rfl)
      (fun _ ↦ ⟨⟨ρ0, hρ0m⟩, rfl⟩)
      (fun d ↦ by
        by_cases h1 : d = duv
        · subst h1; exact ⟨⟨α0 * ρ0 * α0, H0.mul_mem (H0.mul_mem hα0m hρ0m) hα0m⟩,
            by change α0 (ρ0 (α0 (Sum.inl duv))) = Sum.inl dvu; rw [hα0_duv]; exact hα0_t⟩
        · by_cases h2 : d = dvu
          · subst h2; exact ⟨⟨α0 * ρ0 * α0, H0.mul_mem (H0.mul_mem hα0m hρ0m) hα0m⟩,
              by change α0 (ρ0 (α0 (Sum.inl dvu))) = Sum.inl duv; rw [hα0_dvu]; exact hα0_f⟩
          · exact ⟨⟨α0, hα0m⟩, hα0_other d h1 h2⟩)
      (fun | Sum.inl _ => ⟨⟨ρ, hρm⟩, rfl⟩ | Sum.inr false => ⟨⟨dartSymmPerm G, hαm⟩, rfl⟩
           | Sum.inr true => ⟨⟨dartSymmPerm G, hαm⟩, rfl⟩)
      (fun x ↦ by
        rcases x with d | b
        · by_cases h1 : d = duv
          · subst h1; rw [hα0_duv]; exact ⟨1, rfl⟩
          · by_cases h2 : d = dvu
            · subst h2; rw [hα0_dvu]; exact ⟨1, rfl⟩
            · rw [hα0_other d h1 h2]; exact ⟨⟨dartSymmPerm G, hαm⟩, rfl⟩
        · cases b
          · rw [hα0_f]; exact ⟨1, rfl⟩
          · rw [hα0_t]; exact ⟨1, rfl⟩)
      (fun | Sum.inl _ => ⟨1, rfl⟩ | Sum.inr false => ⟨⟨α0, hα0m⟩, hα0_f⟩
           | Sum.inr true => ⟨⟨α0, hα0m⟩, hα0_t⟩)
  have hrg := rotationGenus_eq_of_dartSurgery e ρ0 horb_rot horb_face (by decide) hC
  exact (graphGenus_le_rotationGenus hrot').trans (by rw [hrg, hgen])

private def subdivideStar {V : Type*} (G : SimpleGraph V) (v : V) (T : Finset V) :
    SimpleGraph (V ⊕ {u : V // u ∈ T}) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y ∧ ¬ (x = v ∧ y ∈ T) ∧ ¬ (y = v ∧ x ∈ T)
    | Sum.inl x, Sum.inr u => x = v ∨ x = u.val
    | Sum.inr u, Sum.inl y => y = v ∨ y = u.val
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> tauto⟩
  loopless := ⟨fun a h ↦ by
    cases a with | inl x => exact G.loopless.irrefl x h.1 | inr _ => exact h⟩

private lemma graphGenus_subdivideStar_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) (T : Finset V) (hT : ∀ u ∈ T, G.Adj v u) :
    (subdivideStar G v T).graphGenus ≤ G.graphGenus := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    let iso : subdivideStar G v ∅ ≃g G :=
      { toFun := Sum.elim id fun u ↦ (Finset.notMem_empty u.val u.property).elim
        invFun := Sum.inl
        left_inv := fun | Sum.inl _ => rfl | Sum.inr ⟨_, hu⟩ => (Finset.notMem_empty _ hu).elim
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          rintro (x | ⟨_, hu⟩) (y | ⟨_, hw⟩)
          · change G.Adj x y ↔ G.Adj x y ∧ ¬ (x = v ∧ y ∈ (∅ : Finset V)) ∧
              ¬ (y = v ∧ x ∈ (∅ : Finset V)); simp
          · exact (Finset.notMem_empty _ hw).elim
          · exact (Finset.notMem_empty _ hu).elim
          · exact (Finset.notMem_empty _ hu).elim }
    rw [iso.graphGenus_eq]
  | @insert a s ha ih =>
    have hs : ∀ u ∈ s, G.Adj v u := fun u hu ↦ hT u (Finset.mem_insert_of_mem hu)
    have hva : G.Adj v a := hT a (Finset.mem_insert_self a s)
    have hadj_sub : (subdivideStar G v s).Adj (Sum.inl v) (Sum.inl a) :=
      ⟨hva, fun h ↦ ha h.2, fun h ↦ hva.ne h.1.symm⟩
    let iso : (subdivideStar G v s).subdivideEdge s(Sum.inl v, Sum.inl a) ≃g
        subdivideStar G v (insert a s) :=
      { toFun := Sum.elim (Sum.elim Sum.inl fun u ↦ Sum.inr ⟨u.val, Finset.mem_insert_of_mem
          u.property⟩)
          (fun _ ↦ Sum.inr ⟨a, Finset.mem_insert_self a s⟩)
        invFun := Sum.elim (fun x ↦ Sum.inl (Sum.inl x))
          (fun u ↦ if h : u.val = a then Sum.inr () else
            Sum.inl (Sum.inr ⟨u.val, (Finset.mem_insert.mp u.property).resolve_left h⟩))
        left_inv := by
          rintro ((_ | ⟨u, hu⟩) | ⟨⟩)
          · rfl
          · simp [show u ≠ a from fun h ↦ ha (h ▸ hu)]
          · simp
        right_inv := by
          rintro (_ | ⟨u, hu⟩)
          · rfl
          · by_cases h : u = a
            · subst h; simp
            · simp [h]
        map_rel_iff' := by
          rintro ((x | ⟨u, hu⟩) | ⟨⟩) ((y | ⟨w, hw⟩) | ⟨⟩)
          · simp only [Equiv.coe_fn_mk, Sum.elim_inl, subdivideEdge_adj_inl_inl]
            change (G.Adj x y ∧ ¬ (x = v ∧ y ∈ insert a s) ∧ ¬ (y = v ∧ x ∈ insert a s)) ↔
              (G.Adj x y ∧ ¬ (x = v ∧ y ∈ s) ∧ ¬ (y = v ∧ x ∈ s)) ∧
                s(Sum.inl x, Sum.inl y) ≠ s(Sum.inl v, Sum.inl a)
            simp [Finset.mem_insert]; tauto
          · simp [subdivideStar]
          · simp [subdivideStar, Sym2.mem_iff]
          · simp [subdivideStar]
          · simp [subdivideStar]
          · simp [subdivideStar, Sym2.mem_iff]
          · simp [subdivideStar, Sym2.mem_iff]
          · simp [subdivideStar, Sym2.mem_iff]
          · simp [subdivideStar] }
    rw [← iso.graphGenus_eq]; exact (graphGenus_subdivideEdge_le hadj_sub).trans (ih hs)

/-- Given `G : SimpleGraph V` and `v v₀ : V`, `starContractGraph G v v₀` is the graph on
`{x : V // x ≠ v} ⊕ {u : V // G.Adj v u ∧ u ≠ v₀ ∧ ¬ G.Adj v₀ u}` obtained from `G - v` by
attaching a degree-`2` subdivision vertex `Sum.inr u` adjacent exclusively to `v₀` and `u`. -/
def starContractGraph {V : Type*} (G : SimpleGraph V) (v v₀ : V) :
    SimpleGraph ({x : V // x ≠ v} ⊕ {u : V // G.Adj v u ∧ u ≠ v₀ ∧ ¬ G.Adj v₀ u}) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x.val y.val
    | Sum.inl x, Sum.inr u => x.val = v₀ ∨ x.val = u.val
    | Sum.inr u, Sum.inl y => y.val = v₀ ∨ y.val = u.val
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> [exact h.symm; exact h; exact h; exact h]⟩
  loopless := ⟨fun a h ↦ by
    cases a with | inl x => exact G.loopless.irrefl x.val h | inr _ => exact h⟩

lemma starContractGraph_def {V : Type*} (G : SimpleGraph V) (v v₀ : V)
    (a b : {x : V // x ≠ v} ⊕ {u : V // G.Adj v u ∧ u ≠ v₀ ∧ ¬ G.Adj v₀ u}) :
    (starContractGraph G v v₀).Adj a b = match a, b with
      | Sum.inl x, Sum.inl y => G.Adj x.val y.val
      | Sum.inl x, Sum.inr u => x.val = v₀ ∨ x.val = u.val
      | Sum.inr u, Sum.inl y => y.val = v₀ ∨ y.val = u.val
      | Sum.inr _, Sum.inr _ => False := rfl

@[simp, grind =] lemma starContractGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V) (v v₀ : V)
    (x y : {x : V // x ≠ v}) :
    (starContractGraph G v v₀).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x.val y.val := Iff.rfl

@[simp, grind =] lemma starContractGraph_adj_inl_inr {V : Type*} (G : SimpleGraph V) (v v₀ : V)
    (x : {x : V // x ≠ v}) (u : {u : V // G.Adj v u ∧ u ≠ v₀ ∧ ¬ G.Adj v₀ u}) :
    (starContractGraph G v v₀).Adj (Sum.inl x) (Sum.inr u) ↔ x.val = v₀ ∨ x.val = u.val := Iff.rfl

@[simp, grind =] lemma starContractGraph_adj_inr_inl {V : Type*} (G : SimpleGraph V) (v v₀ : V)
    (u : {u : V // G.Adj v u ∧ u ≠ v₀ ∧ ¬ G.Adj v₀ u}) (y : {x : V // x ≠ v}) :
    (starContractGraph G v v₀).Adj (Sum.inr u) (Sum.inl y) ↔ y.val = v₀ ∨ y.val = u.val := Iff.rfl

@[simp] lemma starContractGraph_adj_inr_inr {V : Type*} (G : SimpleGraph V) (v v₀ : V)
    (u₁ u₂ : {u : V // G.Adj v u ∧ u ≠ v₀ ∧ ¬ G.Adj v₀ u}) :
    ¬ (starContractGraph G v v₀).Adj (Sum.inr u₁) (Sum.inr u₂) := id

/-- Subdivided star contraction along an edge `v ~ v₀` does not increase orientable genus. -/
theorem graphGenus_starContract_le {V : Type*} [Finite V] {G : SimpleGraph V} {v v₀ : V}
    (hvv₀ : G.Adj v v₀) : (starContractGraph G v v₀).graphGenus ≤ G.graphGenus := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let T : Finset V := Finset.univ.filter (fun u : V ↦ G.Adj v u ∧ u ≠ v₀ ∧ ¬ G.Adj v₀ u)
  have hsub_le := graphGenus_subdivideStar_le G v T fun u hu ↦ (Finset.mem_filter.mp hu).2.1
  let Gsub := subdivideStar G v T
  have hvv₀_sub : Gsub.Adj (Sum.inl v) (Sum.inl v₀) :=
    ⟨hvv₀, fun h ↦ (Finset.mem_filter.mp h.2).2.2.1 rfl, fun h ↦ hvv₀.ne h.1.symm⟩
  let S := {u : V // G.Adj v u ∧ u ≠ v₀ ∧ ¬ G.Adj v₀ u}
  let toT : S → {u : V // u ∈ T} :=
      fun u ↦ ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩⟩
  let B : ({x : V // x ≠ v} ⊕ S) → Set (V ⊕ {u : V // u ∈ T}) :=
    Sum.elim (fun x ↦ if x.val = v₀ then {Sum.inl v, Sum.inl v₀} else {Sum.inl x.val})
      (fun u ↦ {Sum.inr (toT u)})
  have hminor : IsMinor (starContractGraph G v v₀) Gsub := by
    rw [isMinor_iff]; refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro (x | u)
      · dsimp [B]; split_ifs
        · exact ⟨Sum.inl v₀, by simp⟩
        · exact ⟨Sum.inl x.val, by simp⟩
      · exact ⟨Sum.inr (toT u), by simp [B]⟩
    · rintro (x | u)
      · change (Gsub.induce (if x.val =
          v₀ then {Sum.inl v, Sum.inl v₀} else {Sum.inl x.val})).Connected
        by_cases hx : x.val = v₀
        · rw [ite_eq_left hx]
          refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, nonempty := ⟨⟨Sum.inl v, by simp⟩⟩ }
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact .refl _
          · exact Adj.reachable hvv₀_sub
          · exact Adj.reachable hvv₀_sub.symm
          · exact .refl _
        · rw [ite_eq_right hx]
          exact { preconnected := Preconnected.of_subsingleton, nonempty := ⟨⟨Sum.inl x.val, rfl⟩⟩ }
      · change (Gsub.induce {Sum.inr (toT u)}).Connected
        exact { preconnected := Preconnected.of_subsingleton,
                nonempty := ⟨⟨Sum.inr (toT u), rfl⟩⟩ }
    · rintro (x | u) (y | w) hne
      · change Disjoint (B (Sum.inl x)) (B (Sum.inl y))
        rw [Set.disjoint_left]; intro z hz₁ hz₂; dsimp [B] at hz₁ hz₂
        split_ifs at hz₁ with hx <;> split_ifs at hz₂ with hy
        · exact hne (congrArg Sum.inl (Subtype.ext (hx.trans hy.symm)))
        · rcases hz₁ with rfl | rfl
          · exact y.property (Sum.inl.inj (Set.mem_singleton_iff.mp hz₂)).symm
          · exact hy (Sum.inl.inj (Set.mem_singleton_iff.mp hz₂)).symm
        · rcases hz₂ with rfl | rfl
          · exact x.property (Sum.inl.inj (Set.mem_singleton_iff.mp hz₁)).symm
          · exact hx (Sum.inl.inj (Set.mem_singleton_iff.mp hz₁)).symm
        · exact hne (congrArg Sum.inl (Subtype.ext (Sum.inl.inj
            ((Set.mem_singleton_iff.mp hz₁).symm.trans (Set.mem_singleton_iff.mp hz₂)))))
      · change Disjoint (B (Sum.inl x)) (B (Sum.inr w))
        rw [Set.disjoint_left]; intro z hz₁ hz₂; dsimp [B] at hz₁ hz₂
        rw [Set.mem_singleton_iff.mp hz₂] at hz₁; split_ifs at hz₁ <;> simp at hz₁
      · change Disjoint (B (Sum.inr u)) (B (Sum.inl y))
        rw [Set.disjoint_left]; intro z hz₁ hz₂; dsimp [B] at hz₁ hz₂
        rw [Set.mem_singleton_iff.mp hz₁] at hz₂; split_ifs at hz₂ <;> simp at hz₂
      · change Disjoint ({Sum.inr (toT u)} : Set _) {Sum.inr (toT w)}
        rw [Set.disjoint_singleton]
        exact fun h ↦ by
          have h' := Sum.inr.inj h
          exact hne (congrArg Sum.inr (Subtype.ext (congrArg (fun z : {x // x ∈ T} ↦ z.val) h')))
    · rintro (x | u) (y | w) hadj
      · refine ⟨Sum.inl x.val, ?_, Sum.inl y.val, ?_,
          ⟨(starContractGraph_adj_inl_inl G v v₀ x y).mp hadj, fun h ↦ x.property h.1, fun h ↦
              y.property h.1⟩⟩
        · dsimp [B]; split_ifs with hx <;> simp [hx]
        · dsimp [B]; split_ifs with hy <;> simp [hy]
      · rcases (starContractGraph_adj_inl_inr G v v₀ x w).mp hadj with hx | hx
        · exact ⟨Sum.inl v, by simp [B, hx], Sum.inr (toT w), by simp [B], Or.inl rfl⟩
        · refine ⟨Sum.inl x.val, ?_, Sum.inr (toT w), by simp [B], Or.inr hx⟩
          dsimp [B]; split_ifs with h0 <;> simp [h0]
      · rcases (starContractGraph_adj_inr_inl G v v₀ u y).mp hadj with hy | hy
        · exact ⟨Sum.inr (toT u), by simp [B], Sum.inl v, by simp [B, hy], Or.inl rfl⟩
        · refine ⟨Sum.inr (toT u), by simp [B], Sum.inl y.val, ?_, Or.inr hy⟩
          dsimp [B]; split_ifs with h0 <;> simp [h0]
      · exact (starContractGraph_adj_inr_inr G v v₀ u w hadj).elim
  exact hminor.graphGenus_le.trans hsub_le

/-- Replaces vertex `u` of `G` with a triangle `Fin 3` whose vertex `i` attaches to `u_i`. -/
def blowUpDegThree {V : Type*} (G : SimpleGraph V) (u u₀ u₁ u₂ : V) :
    SimpleGraph ({x : V // x ≠ u} ⊕ Fin 3) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x.val y.val
    | Sum.inl x, Sum.inr i => x.val = match i with | 0 => u₀ | 1 => u₁ | 2 => u₂
    | Sum.inr i, Sum.inl y => y.val = match i with | 0 => u₀ | 1 => u₁ | 2 => u₂
    | Sum.inr i, Sum.inr j => i ≠ j
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> [exact h.symm; exact h; exact h; exact h.symm]⟩
  loopless := ⟨fun a h ↦ by
    cases a with | inl x => exact G.loopless.irrefl x.val h | inr _ => exact h rfl⟩

lemma blowUpDegThree_def {V : Type*} (G : SimpleGraph V) (u u₀ u₁ u₂ : V)
    (a b : {x : V // x ≠ u} ⊕ Fin 3) :
    (blowUpDegThree G u u₀ u₁ u₂).Adj a b = match a, b with
      | Sum.inl x, Sum.inl y => G.Adj x.val y.val
      | Sum.inl x, Sum.inr i => x.val = match i with | 0 => u₀ | 1 => u₁ | 2 => u₂
      | Sum.inr i, Sum.inl y => y.val = match i with | 0 => u₀ | 1 => u₁ | 2 => u₂
      | Sum.inr i, Sum.inr j => i ≠ j := rfl

@[simp, grind =]
lemma blowUpDegThree_adj_inl_inl {V : Type*} (G : SimpleGraph V) (u u₀ u₁ u₂ : V)
    (x y : {x : V // x ≠ u}) :
    (blowUpDegThree G u u₀ u₁ u₂).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x.val y.val := Iff.rfl

@[simp, grind =]
lemma blowUpDegThree_adj_inl_inr {V : Type*} (G : SimpleGraph V) (u u₀ u₁ u₂ : V)
    (x : {x : V // x ≠ u}) (i : Fin 3) :
    (blowUpDegThree G u u₀ u₁ u₂).Adj (Sum.inl x) (Sum.inr i) ↔
      x.val = match i with | 0 => u₀ | 1 => u₁ | 2 => u₂ := Iff.rfl

@[simp, grind =]
lemma blowUpDegThree_adj_inr_inl {V : Type*} (G : SimpleGraph V) (u u₀ u₁ u₂ : V)
    (i : Fin 3) (y : {x : V // x ≠ u}) :
    (blowUpDegThree G u u₀ u₁ u₂).Adj (Sum.inr i) (Sum.inl y) ↔
      y.val = match i with | 0 => u₀ | 1 => u₁ | 2 => u₂ := Iff.rfl

@[simp, grind =]
lemma blowUpDegThree_adj_inr_inr {V : Type*} (G : SimpleGraph V) (u u₀ u₁ u₂ : V)
    (i j : Fin 3) :
    (blowUpDegThree G u u₀ u₁ u₂).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j := Iff.rfl

private def blowUpNbr {V : Type*} (u₀ u₁ u₂ : V) : Fin 3 → V :=
  fun | 0 => u₀ | 1 => u₁ | 2 => u₂

private lemma blowUpNbr_adj {V : Type*} {G : SimpleGraph V} {u u₀ u₁ u₂ : V}
    (hnbr : ∀ w : V, G.Adj u w ↔ w = u₀ ∨ w = u₁ ∨ w = u₂) (i : Fin 3) :
    G.Adj u (blowUpNbr u₀ u₁ u₂ i) := (hnbr _).mpr (by
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl))

private lemma blowUpNbr_inj {V : Type*} {u₀ u₁ u₂ : V}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂) :
    Function.Injective (blowUpNbr u₀ u₁ u₂) := fun i j hij ↦ by
  have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
  · rfl
  · exact (h01 hij).elim
  · exact (h02 hij).elim
  · exact (h01 hij.symm).elim
  · rfl
  · exact (h12 hij).elim
  · exact (h02 hij.symm).elim
  · exact (h12 hij.symm).elim
  · rfl

private def blowUpDOut {V : Type*} {G : SimpleGraph V} {u u₀ u₁ u₂ : V}
    (hnbr : ∀ w : V, G.Adj u w ↔ w = u₀ ∨ w = u₁ ∨ w = u₂) (i : Fin 3) : G.Dart :=
  ⟨(u, blowUpNbr u₀ u₁ u₂ i), blowUpNbr_adj hnbr i⟩

private lemma blowUpDOut_inj {V : Type*} {G : SimpleGraph V} {u u₀ u₁ u₂ : V}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hnbr : ∀ w : V, G.Adj u w ↔ w = u₀ ∨ w = u₁ ∨ w = u₂) :
    Function.Injective (blowUpDOut hnbr) := fun _ _ h ↦
  blowUpNbr_inj h01 h02 h12 (congrArg (fun d : G.Dart ↦ d.snd) h)

private lemma blowUpDOut_exists {V : Type*} {G : SimpleGraph V} {u u₀ u₁ u₂ : V}
    (hnbr : ∀ w : V, G.Adj u w ↔ w = u₀ ∨ w = u₁ ∨ w = u₂) {d : G.Dart} (hd : d.fst = u) :
    ∃ i : Fin 3, d = blowUpDOut hnbr i := by
  rcases (hnbr d.snd).mp (hd ▸ d.adj) with h | h | h
  · exact ⟨0, Dart.ext _ _ (Prod.ext hd h)⟩
  · exact ⟨1, Dart.ext _ _ (Prod.ext hd h)⟩
  · exact ⟨2, Dart.ext _ _ (Prod.ext hd h)⟩

private noncomputable def blowUpDartEquiv {V : Type*} {G : SimpleGraph V} {u u₀ u₁ u₂ : V}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hnbr : ∀ w : V, G.Adj u w ↔ w = u₀ ∨ w = u₁ ∨ w = u₂) :
    G.Dart ⊕ (Fin 3 ⊕ Fin 3) ≃ (blowUpDegThree G u u₀ u₁ u₂).Dart := by
  classical
  let G' := blowUpDegThree G u u₀ u₁ u₂
  let nbr := blowUpNbr u₀ u₁ u₂
  let dOut := blowUpDOut hnbr
  have hnbr_ne : ∀ i : Fin 3, nbr i ≠ u := fun i ↦ (blowUpNbr_adj hnbr i).ne.symm
  have hdOut_inj := blowUpDOut_inj h01 h02 h12 hnbr
  have hadd1_ne : ∀ i : Fin 3, i + 1 ≠ i := by decide
  let toG' : G.Dart ⊕ (Fin 3 ⊕ Fin 3) → G'.Dart := Sum.elim
    (fun d ↦
      if h1 : d.fst = u then
        let i := (blowUpDOut_exists hnbr h1).choose
        ⟨(Sum.inr i, Sum.inl ⟨nbr i, hnbr_ne i⟩), rfl⟩
      else if h2 : d.snd = u then
        let i := (blowUpDOut_exists hnbr (d := d.symm) h2).choose
        ⟨(Sum.inl ⟨nbr i, hnbr_ne i⟩, Sum.inr i), rfl⟩
      else ⟨(Sum.inl ⟨d.fst, h1⟩, Sum.inl ⟨d.snd, h2⟩), d.adj⟩)
    (Sum.elim (fun i ↦ ⟨(Sum.inr (i + 1), Sum.inr i), hadd1_ne i⟩)
      (fun i ↦ ⟨(Sum.inr i, Sum.inr (i + 1)), (hadd1_ne i).symm⟩))
  have htoG'_dOut : ∀ i : Fin 3,
      toG' (Sum.inl (dOut i)) = ⟨(Sum.inr i, Sum.inl ⟨nbr i, hnbr_ne i⟩), rfl⟩ := fun i ↦ by
    dsimp [toG', dOut, blowUpDOut]; rw [dite_eq_left rfl]
    have hc : (blowUpDOut_exists hnbr (d := blowUpDOut hnbr i) rfl).choose = i :=
      hdOut_inj (blowUpDOut_exists hnbr (d := blowUpDOut hnbr i) rfl).choose_spec.symm
    exact Dart.ext _ _ (Prod.ext (congrArg Sum.inr hc)
      (congrArg Sum.inl (Subtype.ext (congrArg nbr hc))))
  have htoG'_dIn : ∀ i : Fin 3,
      toG' (Sum.inl (dOut i).symm) = ⟨(Sum.inl ⟨nbr i, hnbr_ne i⟩, Sum.inr i), rfl⟩ := fun i ↦ by
    dsimp [toG', Dart.symm, dOut, blowUpDOut]
    rw [dite_eq_right (hnbr_ne i), dite_eq_left rfl]
    have hc : (blowUpDOut_exists hnbr (d := (dOut i).symm.symm) rfl).choose = i :=
      hdOut_inj (blowUpDOut_exists hnbr (d := (dOut i).symm.symm) rfl).choose_spec.symm
    exact Dart.ext _ _ (Prod.ext (congrArg Sum.inl (Subtype.ext (congrArg nbr hc)))
      (congrArg Sum.inr hc))
  let fromG' : G'.Dart → G.Dart ⊕ (Fin 3 ⊕ Fin 3) := fun
    | ⟨⟨Sum.inl x, Sum.inl y⟩, hadj⟩ => Sum.inl ⟨(x.val, y.val), hadj⟩
    | ⟨⟨Sum.inr i, Sum.inl _⟩, _⟩ => Sum.inl (dOut i)
    | ⟨⟨Sum.inl _, Sum.inr i⟩, _⟩ => Sum.inl (dOut i).symm
    | ⟨⟨Sum.inr i, Sum.inr j⟩, _⟩ =>
      if j = i + 1 then Sum.inr (Sum.inr i) else Sum.inr (Sum.inl j)
  exact
    { toFun := toG', invFun := fromG'
      left_inv := by
        rintro (d | (i | i))
        · dsimp [toG']; split_ifs with h1 h2
          · simp [fromG', dOut, (blowUpDOut_exists hnbr h1).choose_spec.symm]
          · simp [fromG', dOut, (blowUpDOut_exists hnbr (d := d.symm) h2).choose_spec.symm]
          · rfl
        · dsimp [toG', fromG']; rw [ite_eq_right (by revert i; decide)]
        · dsimp [toG', fromG']; rw [ite_eq_left rfl]
      right_inv := by
        rintro ⟨⟨x | i, y | j⟩, hadj⟩
        · dsimp [fromG', toG']; rw [dite_eq_right x.property, dite_eq_right y.property]
        · have hx : x.val = nbr j := (blowUpDegThree_adj_inl_inr G u u₀ u₁ u₂ x j).mp hadj
          dsimp [fromG']; rw [htoG'_dIn]
          exact Dart.ext _ _ (Prod.ext (congrArg Sum.inl (Subtype.ext hx.symm)) rfl)
        · have hy : y.val = nbr i := (blowUpDegThree_adj_inr_inl G u u₀ u₁ u₂ i y).mp hadj
          dsimp [fromG']; rw [htoG'_dOut]
          exact Dart.ext _ _ (Prod.ext rfl (congrArg Sum.inl (Subtype.ext hy.symm)))
        · have hij : i ≠ j := (blowUpDegThree_adj_inr_inr G u u₀ u₁ u₂ i j).mp hadj
          dsimp [fromG']; split_ifs with h
          · subst h; rfl
          · have : i = j + 1 :=
              (by decide : ∀ a b : Fin 3, a ≠ b → b ≠ a + 1 → a = b + 1) i j hij h
            subst this; rfl }

private lemma blowUpDartEquiv_eval_aux {V : Type*} {G : SimpleGraph V} {u u₀ u₁ u₂ : V}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hnbr : ∀ w : V, G.Adj u w ↔ w = u₀ ∨ w = u₁ ∨ w = u₂) :
    let e := blowUpDartEquiv h01 h02 h12 hnbr
    let nbr := blowUpNbr u₀ u₁ u₂
    let dOut := blowUpDOut hnbr
    let hnbr_ne : ∀ i : Fin 3, nbr i ≠ u := fun i ↦ (blowUpNbr_adj hnbr i).ne.symm
    (∀ i : Fin 3, e (Sum.inl (dOut i)) = ⟨(Sum.inr i, Sum.inl ⟨nbr i, hnbr_ne i⟩), rfl⟩) ∧
    (∀ i : Fin 3, e (Sum.inl (dOut i).symm) = ⟨(Sum.inl ⟨nbr i, hnbr_ne i⟩, Sum.inr i), rfl⟩) ∧
    (∀ d : G.Dart, ∀ h : d.fst ≠ u, (e (Sum.inl d)).fst = Sum.inl ⟨d.fst, h⟩) ∧
    (∀ d : G.Dart, (e.symm.permCongr (dartSymmPerm (blowUpDegThree G u u₀ u₁ u₂))) (Sum.inl d) =
      Sum.inl d.symm) ∧
    (∀ i : Fin 3, (e.symm.permCongr (dartSymmPerm (blowUpDegThree G u u₀ u₁ u₂)))
      (Sum.inr (Sum.inl i)) = Sum.inr (Sum.inr i)) ∧
    (∀ i : Fin 3, (e.symm.permCongr (dartSymmPerm (blowUpDegThree G u u₀ u₁ u₂)))
      (Sum.inr (Sum.inr i)) = Sum.inr (Sum.inl i)) := by
  classical
  dsimp only
  set e := blowUpDartEquiv h01 h02 h12 hnbr
  set nbr := blowUpNbr u₀ u₁ u₂
  set dOut := blowUpDOut hnbr
  have hnbr_ne : ∀ i : Fin 3, nbr i ≠ u := fun i ↦ (blowUpNbr_adj hnbr i).ne.symm
  have he_dOut : ∀ i : Fin 3,
      e (Sum.inl (dOut i)) = ⟨(Sum.inr i, Sum.inl ⟨nbr i, hnbr_ne i⟩), rfl⟩ := fun i ↦ by
    apply e.symm.injective; rw [Equiv.symm_apply_apply]; rfl
  have he_dIn : ∀ i : Fin 3,
      e (Sum.inl (dOut i).symm) = ⟨(Sum.inl ⟨nbr i, hnbr_ne i⟩, Sum.inr i), rfl⟩ := fun i ↦ by
    apply e.symm.injective; rw [Equiv.symm_apply_apply]; rfl
  refine ⟨he_dOut, he_dIn, ?_, ?_, ?_, ?_⟩
  · intro d hd
    dsimp [e, blowUpDartEquiv]; rw [dite_eq_right hd]; split_ifs with h2
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : G.Dart ↦ z.snd)
        (blowUpDOut_exists hnbr (d := d.symm) h2).choose_spec.symm))
    · rfl
  · intro d; apply e.injective
    simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply, dartSymmPerm_apply]
    change (e (Sum.inl d)).symm = e (Sum.inl d.symm)
    by_cases h1 : d.fst = u
    · obtain ⟨i, rfl⟩ := blowUpDOut_exists hnbr h1; rw [he_dOut, he_dIn]; rfl
    · by_cases h2 : d.snd = u
      · obtain ⟨i, hi⟩ := blowUpDOut_exists hnbr (d := d.symm) h2
        rw [show d = (dOut i).symm from by rw [← Dart.symm_symm d, hi], he_dIn,
          Dart.symm_symm, he_dOut]; rfl
      · dsimp only [e, blowUpDartEquiv, Equiv.coe_fn_mk, Sum.elim_inl]
        rw [dite_eq_right h1, dite_eq_right h2,
          dite_eq_right (show d.symm.fst ≠ u from h2),
          dite_eq_right (show d.symm.snd ≠ u from h1)]; rfl
  · intro i; apply e.injective
    simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply, dartSymmPerm_apply]; rfl
  · intro i; apply e.injective
    simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply, dartSymmPerm_apply]; rfl

private noncomputable def blowUpRotPerm {V : Type*} {G : SimpleGraph V} {u u₀ u₁ u₂ : V}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hnbr : ∀ w : V, G.Adj u w ↔ w = u₀ ∨ w = u₁ ∨ w = u₂)
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) : Perm (G.Dart ⊕ (Fin 3 ⊕ Fin 3)) := by
  classical
  let dOut := blowUpDOut hnbr
  have hdOut_inj := blowUpDOut_inj h01 h02 h12 hnbr
  let ρ0Fun : G.Dart ⊕ (Fin 3 ⊕ Fin 3) → G.Dart ⊕ (Fin 3 ⊕ Fin 3) := Sum.elim
    (fun d ↦ if h : d.fst = u then Sum.inr (Sum.inr (blowUpDOut_exists hnbr h).choose)
      else Sum.inl (ρ d))
    (Sum.elim (fun i ↦ Sum.inl (dOut (i + 1))) (fun i ↦ Sum.inr (Sum.inl (i - 1))))
  let ρ0Inv : G.Dart ⊕ (Fin 3 ⊕ Fin 3) → G.Dart ⊕ (Fin 3 ⊕ Fin 3) := Sum.elim
    (fun d ↦ if h : d.fst = u then Sum.inr (Sum.inl ((blowUpDOut_exists hnbr h).choose - 1))
      else Sum.inl (ρ⁻¹ d))
    (Sum.elim (fun i ↦ Sum.inr (Sum.inr (i + 1))) (fun i ↦ Sum.inl (dOut i)))
  exact
    { toFun := ρ0Fun, invFun := ρ0Inv
      left_inv := by
        rintro (d | (i | i))
        · dsimp [ρ0Fun, ρ0Inv]; split_ifs with h
          · simp [dOut, (blowUpDOut_exists hnbr h).choose_spec.symm]
          · dsimp only [Sum.elim_inl]; rw [dite_eq_right (by rw [hρ.fst_apply]; exact h)]; simp
        · dsimp [ρ0Fun, ρ0Inv]; rw [dite_eq_left (show (dOut (i + 1)).fst = u from rfl)]
          simp [hdOut_inj (blowUpDOut_exists hnbr (d := dOut (i + 1)) rfl).choose_spec.symm]
        · simp [ρ0Fun, ρ0Inv]
      right_inv := by
        rintro (d | (i | i))
        · dsimp [ρ0Fun, ρ0Inv]; split_ifs with h
          · simp [dOut, (blowUpDOut_exists hnbr h).choose_spec.symm]
          · dsimp only [Sum.elim_inl]
            have hne : ((Equiv.symm ρ) d).fst ≠ u := by
              change (ρ⁻¹ d).fst ≠ u; rw [hρ.fst_inv_apply]; exact h
            rw [dite_eq_right hne]; simp
        · simp [ρ0Fun, ρ0Inv]
        · dsimp [ρ0Fun, ρ0Inv]; rw [dite_eq_left (show (dOut i).fst = u from rfl)]
          simp [hdOut_inj (blowUpDOut_exists hnbr (d := dOut i) rfl).choose_spec.symm] }

private lemma blowUpRotPerm_eval_aux {V : Type*} {G : SimpleGraph V} {u u₀ u₁ u₂ : V}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hnbr : ∀ w : V, G.Adj u w ↔ w = u₀ ∨ w = u₁ ∨ w = u₂)
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) :
    let ρ0 := blowUpRotPerm h01 h02 h12 hnbr hρ
    (∀ i : Fin 3, ρ0 (Sum.inl (blowUpDOut hnbr i)) = Sum.inr (Sum.inr i)) ∧
    (∀ d : G.Dart, d.fst ≠ u → ρ0 (Sum.inl d) = Sum.inl (ρ d)) ∧
    (∀ i : Fin 3, ρ0 (Sum.inr (Sum.inl i)) = Sum.inl (blowUpDOut hnbr (i + 1))) ∧
    (∀ i : Fin 3, ρ0 (Sum.inr (Sum.inr i)) = Sum.inr (Sum.inl (i - 1))) ∧
    (∀ i : Fin 3, ρ0⁻¹ (Sum.inr (Sum.inr i)) = Sum.inl (blowUpDOut hnbr i)) := by
  classical
  have hdOut_inj := blowUpDOut_inj h01 h02 h12 hnbr
  refine ⟨fun i ↦ ?_, fun d hd ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · dsimp [blowUpRotPerm]; rw [dite_eq_left (show (blowUpDOut hnbr i).fst = u from rfl)]
    simp [hdOut_inj (blowUpDOut_exists hnbr (d := blowUpDOut hnbr i) rfl).choose_spec.symm]
  · dsimp [blowUpRotPerm]; rw [dite_eq_right hd]

private lemma blowUp_isGraphRotation_aux {V : Type*} {G : SimpleGraph V} {u u₀ u₁ u₂ : V}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hnbr : ∀ w : V, G.Adj u w ↔ w = u₀ ∨ w = u₁ ∨ w = u₂)
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) :
    IsGraphRotation (blowUpDegThree G u u₀ u₁ u₂)
      ((blowUpDartEquiv h01 h02 h12 hnbr).permCongr (blowUpRotPerm h01 h02 h12 hnbr hρ)) := by
  classical
  set e := blowUpDartEquiv h01 h02 h12 hnbr
  set ρ0 := blowUpRotPerm h01 h02 h12 hnbr hρ
  let dOut := blowUpDOut hnbr
  obtain ⟨he_dOut, _, he_fst_other, _, _, _⟩ := blowUpDartEquiv_eval_aux h01 h02 h12 hnbr
  obtain ⟨hρ0_dOut, hρ0_other, hρ0_il, hρ0_ir, _⟩ := blowUpRotPerm_eval_aux h01 h02 h12 hnbr hρ
  have hρ0_other_zpow : ∀ d : G.Dart, d.fst ≠ u → ∀ k : ℤ,
      (ρ0 ^ k) (Sum.inl d) = Sum.inl ((ρ ^ k) d) := fun d hd k ↦
    Int.induction_on k rfl
      (fun n ih ↦ by
        rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, ih, zpow_add, zpow_one,
          Perm.mul_apply]
        exact hρ0_other _ (((hρ d ((ρ ^ (n : ℤ)) d)).mp ⟨(n : ℤ), rfl⟩) ▸ hd))
      (fun n ih ↦ by
        rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply, ih,
          zpow_add, zpow_neg_one, Perm.mul_apply]
        dsimp [ρ0, blowUpRotPerm]
        rw [dite_eq_right (((hρ d ((ρ ^ (-(n : ℤ))) d)).mp ⟨-(n : ℤ), rfl⟩) ▸ hd)])
  have hfst_eq : ∀ x : G.Dart ⊕ (Fin 3 ⊕ Fin 3),
      (∃ i : Fin 3, (e x).fst = Sum.inr i ∧ ρ0.SameCycle x (Sum.inl (dOut i))) ∨
      (∃ d : G.Dart, ∃ h : d.fst ≠ u, x = Sum.inl d ∧ (e x).fst = Sum.inl ⟨d.fst, h⟩) := by
    rintro (d | (i | i))
    · by_cases hd : d.fst = u
      · obtain ⟨i, rfl⟩ := blowUpDOut_exists hnbr hd
        exact Or.inl ⟨i, by rw [he_dOut], SameCycle.refl _ _⟩
      · exact Or.inr ⟨d, hd, rfl, he_fst_other d hd⟩
    · exact Or.inl ⟨i + 1, by dsimp [e, blowUpDartEquiv], ⟨1, hρ0_il i⟩⟩
    · exact Or.inl ⟨i, by dsimp [e, blowUpDartEquiv],
        SameCycle.symm ⟨1, by simpa using hρ0_dOut i⟩⟩
  exact isGraphRotation_of_fst
    (fun d ↦ by
      obtain ⟨x, rfl⟩ := e.surjective d
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rcases x with a | (i | i)
      · by_cases ha : a.fst = u
        · obtain ⟨i, rfl⟩ := blowUpDOut_exists hnbr ha
          rw [hρ0_dOut, he_dOut]; rfl
        · rw [hρ0_other a ha, he_fst_other _ (by rw [hρ.fst_apply]; exact ha), he_fst_other a ha]
          simp [hρ.fst_apply]
      · rw [hρ0_il, he_dOut]; rfl
      · rw [hρ0_ir]; change Sum.inr (i - 1 + 1) = Sum.inr i; simp)
    (fun d₁ d₂ hfst ↦ by
      obtain ⟨x₁, rfl⟩ := e.surjective d₁; obtain ⟨x₂, rfl⟩ := e.surjective d₂
      rw [sameCycle_permCongr_iff_aux]; simp only [Equiv.symm_apply_apply]
      rcases hfst_eq x₁ with ⟨i₁, hf₁, hsc₁⟩ | ⟨a₁, ha₁, rfl, hf₁⟩ <;>
        rcases hfst_eq x₂ with ⟨i₂, hf₂, hsc₂⟩ | ⟨a₂, ha₂, rfl, hf₂⟩
      · rw [hf₁, hf₂] at hfst; cases Sum.inr.inj hfst; exact hsc₁.trans hsc₂.symm
      · rw [hf₁, hf₂] at hfst; exact (Sum.inr_ne_inl hfst).elim
      · rw [hf₁, hf₂] at hfst; exact (Sum.inl_ne_inr hfst).elim
      · rw [hf₁, hf₂] at hfst
        obtain ⟨k, hk⟩ := (hρ a₁ a₂).mpr (congrArg Subtype.val (Sum.inl.inj hfst))
        exact ⟨k, by rw [hρ0_other_zpow a₁ ha₁ k, hk]⟩)

private lemma blowUp_orbitCount_rot_aux {V : Type*} [Finite V] {G : SimpleGraph V}
    {u u₀ u₁ u₂ : V} (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hnbr : ∀ w : V, G.Adj u w ↔ w = u₀ ∨ w = u₁ ∨ w = u₂)
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) :
    orbitCount (blowUpRotPerm h01 h02 h12 hnbr hρ) = orbitCount ρ + 2 := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let G' := blowUpDegThree G u u₀ u₁ u₂
  let e := blowUpDartEquiv h01 h02 h12 hnbr
  let ρ0 := blowUpRotPerm h01 h02 h12 hnbr hρ
  have hrot' : IsGraphRotation G' (e.permCongr ρ0) := blowUp_isGraphRotation_aux h01 h02 h12 hnbr hρ
  rw [show orbitCount ρ0 = orbitCount (e.permCongr ρ0) from (Equiv.orbitCount_permCongr e ρ0).symm,
    orbitCount_of_isGraphRotation hrot', orbitCount_of_isGraphRotation hρ]
  have hnoniso : ∀ x : {x : V // x ≠ u}, (∃ y, G'.Adj (Sum.inl x) y) ↔ (∃ w, G.Adj x.val w) :=
    fun x ↦ ⟨by
      rintro ⟨y | i, hy⟩
      · exact ⟨y.val, hy⟩
      · exact ⟨u, (show x.val = blowUpNbr u₀ u₁ u₂ i from hy) ▸ (blowUpNbr_adj hnbr i).symm⟩,
      fun ⟨w, hw⟩ ↦ by
        by_cases hwu : w = u
        · subst hwu; rcases (hnbr x.val).mp hw.symm with h | h | h
          · exact ⟨Sum.inr 0, h⟩
          · exact ⟨Sum.inr 1, h⟩
          · exact ⟨Sum.inr 2, h⟩
        · exact ⟨Sum.inl ⟨w, hwu⟩, hw⟩⟩
  have hadj01 : G'.Adj (Sum.inr (0 : Fin 3)) (Sum.inr 1) :=
    (blowUpDegThree_adj_inr_inr G u u₀ u₁ u₂ 0 1).mpr (by decide)
  have hadj10 : G'.Adj (Sum.inr (1 : Fin 3)) (Sum.inr 0) :=
    (blowUpDegThree_adj_inr_inr G u u₀ u₁ u₂ 1 0).mpr (by decide)
  have hadj20 : G'.Adj (Sum.inr (2 : Fin 3)) (Sum.inr 0) :=
    (blowUpDegThree_adj_inr_inr G u u₀ u₁ u₂ 2 0).mpr (by decide)
  let φV : {v : V // ∃ w, G.Adj v w} ⊕ Fin 2 ≃
      {x : {x : V // x ≠ u} ⊕ Fin 3 // ∃ y, G'.Adj x y} :=
    { toFun := Sum.elim
        (fun v ↦ if hv : v.val = u then ⟨Sum.inr 0, Sum.inr 1, hadj01⟩
          else ⟨Sum.inl ⟨v.val, hv⟩, (hnoniso ⟨v.val, hv⟩).mpr v.property⟩)
        (fun | 0 => ⟨Sum.inr 1, Sum.inr 0, hadj10⟩ | 1 => ⟨Sum.inr 2, Sum.inr 0, hadj20⟩)
      invFun := fun
        | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x.val, (hnoniso x).mp hx⟩
        | ⟨Sum.inr 0, _⟩ => Sum.inl ⟨u, u₀, blowUpNbr_adj hnbr 0⟩
        | ⟨Sum.inr 1, _⟩ => Sum.inr 0
        | ⟨Sum.inr 2, _⟩ => Sum.inr 1
      left_inv := by
        rintro (⟨v, hv⟩ | i)
        · dsimp only [Sum.elim_inl]; split_ifs with h
          · subst h; rfl
          · rfl
        · rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl <;> rfl
      right_inv := by
        rintro ⟨x | i, hx⟩
        · dsimp only [Sum.elim_inl]; rw [dite_eq_right x.property]
        · rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
          · simp
          · rfl
          · rfl }
  rw [← Nat.card_congr φV, Nat.card_sum, Nat.card_fin]

private lemma blowUp_orbitCount_face_aux {V : Type*} [Finite V] {G : SimpleGraph V}
    {u u₀ u₁ u₂ : V} (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hnbr : ∀ w : V, G.Adj u w ↔ w = u₀ ∨ w = u₁ ∨ w = u₂)
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hρ_dOut : ∀ i : Fin 3, ρ (blowUpDOut hnbr i) = blowUpDOut hnbr (i + 1)) :
    orbitCount (((blowUpDartEquiv h01 h02 h12 hnbr).symm.permCongr
      (dartSymmPerm (blowUpDegThree G u u₀ u₁ u₂))) * (blowUpRotPerm h01 h02 h12 hnbr hρ)) =
      orbitCount (dartSymmPerm G * ρ) + 1 := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let e := blowUpDartEquiv h01 h02 h12 hnbr
  let ρ0 := blowUpRotPerm h01 h02 h12 hnbr hρ
  let α0 := e.symm.permCongr (dartSymmPerm (blowUpDegThree G u u₀ u₁ u₂))
  let dOut := blowUpDOut hnbr
  have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have hdOut_inj := blowUpDOut_inj h01 h02 h12 hnbr
  obtain ⟨_, _, _, hα0_inl, hα0_inr_inl, hα0_inr_inr⟩ := blowUpDartEquiv_eval_aux h01 h02 h12 hnbr
  obtain ⟨hρ0_dOut, hρ0_other, hρ0_il, hρ0_ir, _⟩ := blowUpRotPerm_eval_aux h01 h02 h12 hnbr hρ
  let σ := dartSymmPerm G * ρ; let rot3 : Perm (Fin 3) := Equiv.addRight (2 : Fin 3)
  let τ₀ : Perm (G.Dart ⊕ (Fin 3 ⊕ Fin 3)) := Perm.sumCongr σ (Perm.sumCongr 1 rot3)
  let sw (i : Fin 3) : Perm (G.Dart ⊕ (Fin 3 ⊕ Fin 3)) :=
    Equiv.swap (Sum.inl (dOut (i + 1)).symm) (Sum.inr (Sum.inl i))
  let τ₁ := sw 2 * τ₀; let τ₂ := sw 1 * τ₁
  have hsw_ne : ∀ (i : Fin 3) (x : G.Dart ⊕ (Fin 3 ⊕ Fin 3)),
      x ≠ Sum.inl (dOut (i + 1)).symm → x ≠ Sum.inr (Sum.inl i) → sw i x = x :=
    fun i _ h1 h2 ↦ Equiv.swap_apply_of_ne_of_ne h1 h2
  have hface_eq : α0 * ρ0 = sw 0 * τ₂ := by
    have hne_symm : ∀ a b : Fin 3, a ≠ b → (dOut (a + 1)).symm ≠ (dOut (b + 1)).symm :=
      fun a b hab h ↦ hab (add_right_cancel (hdOut_inj (Dart.symm_involutive.injective h)))
    ext x; rcases x with d | (i | i)
    · by_cases hd : d.fst = u
      · obtain ⟨i, rfl⟩ := blowUpDOut_exists hnbr hd
        have hσi : σ (dOut i) = (dOut (i + 1)).symm := by
          change (ρ (dOut i)).symm = _; rw [hρ_dOut]
        change α0 (ρ0 (Sum.inl (dOut i))) = sw 0 (sw 1 (sw 2 (Sum.inl (σ (dOut i)))))
        rw [hρ0_dOut, hα0_inr_inr, hσi]
        rcases hfin3 i with rfl | rfl | rfl
        · rw [hsw_ne 2 _ (fun h ↦ hne_symm 0 2 (by decide) (Sum.inl.inj h)) Sum.inl_ne_inr,
            hsw_ne 1 _ (fun h ↦ hne_symm 0 1 (by decide) (Sum.inl.inj h)) Sum.inl_ne_inr]
          exact (Equiv.swap_apply_left _ _).symm
        · rw [hsw_ne 2 _ (fun h ↦ hne_symm 1 2 (by decide) (Sum.inl.inj h)) Sum.inl_ne_inr,
            show sw 1 (Sum.inl (dOut (1 + 1)).symm) = Sum.inr (Sum.inl 1) from
              Equiv.swap_apply_left _ _,
            hsw_ne 0 _ Sum.inr_ne_inl (by simp)]
        · rw [show sw 2 (Sum.inl (dOut (2 + 1)).symm) = Sum.inr (Sum.inl 2) from
              Equiv.swap_apply_left _ _,
            hsw_ne 1 _ Sum.inr_ne_inl (by simp), hsw_ne 0 _ Sum.inr_ne_inl (by simp)]
      · have hσ_ne : ∀ j : Fin 3, σ d ≠ (dOut (j + 1)).symm := fun j h ↦
          hd (by rw [ρ.injective ((Dart.symm_involutive.injective h).trans (hρ_dOut j).symm)]; rfl)
        change α0 (ρ0 (Sum.inl d)) = sw 0 (sw 1 (sw 2 (Sum.inl (σ d))))
        rw [hρ0_other d hd, hα0_inl,
          hsw_ne 2 _ (fun h ↦ hσ_ne 2 (Sum.inl.inj h)) Sum.inl_ne_inr,
          hsw_ne 1 _ (fun h ↦ hσ_ne 1 (Sum.inl.inj h)) Sum.inl_ne_inr,
          hsw_ne 0 _ (fun h ↦ hσ_ne 0 (Sum.inl.inj h)) Sum.inl_ne_inr]; rfl
    · change α0 (ρ0 (Sum.inr (Sum.inl i))) = sw 0 (sw 1 (sw 2 (Sum.inr (Sum.inl i))))
      rw [hρ0_il, hα0_inl]
      rcases hfin3 i with rfl | rfl | rfl
      · rw [hsw_ne 2 _ Sum.inr_ne_inl (by simp), hsw_ne 1 _ Sum.inr_ne_inl (by simp)]
        exact (Equiv.swap_apply_right _ _).symm
      · rw [hsw_ne 2 _ Sum.inr_ne_inl (by simp),
          show sw 1 (Sum.inr (Sum.inl 1)) = Sum.inl (dOut (1 + 1)).symm from
            Equiv.swap_apply_right _ _,
          hsw_ne 0 _ (fun h ↦ hne_symm 1 0 (by decide) (Sum.inl.inj h)) Sum.inl_ne_inr]
      · rw [show sw 2 (Sum.inr (Sum.inl 2)) = Sum.inl (dOut (2 + 1)).symm from
            Equiv.swap_apply_right _ _,
          hsw_ne 1 _ (fun h ↦ hne_symm 2 1 (by decide) (Sum.inl.inj h)) Sum.inl_ne_inr,
          hsw_ne 0 _ (fun h ↦ hne_symm 2 0 (by decide) (Sum.inl.inj h)) Sum.inl_ne_inr]
    · change α0 (ρ0 (Sum.inr (Sum.inr i))) = sw 0 (sw 1 (sw 2 (Sum.inr (Sum.inr (i + 2)))))
      rw [hρ0_ir, hα0_inr_inl, hsw_ne 2 _ Sum.inr_ne_inl (by simp),
        hsw_ne 1 _ Sum.inr_ne_inl (by simp), hsw_ne 0 _ Sum.inr_ne_inl (by simp),
        show i - 1 = i + 2 by revert i; decide]
  have horb_rot3 : orbitCount rot3 = 1 := by
    have hle : orbitCount rot3 ≤ 1 := orbitCount_le_one_iff.mpr fun a b ↦ by
      obtain ⟨k, hk⟩ := (by decide : ∀ x y : Fin 3, ∃ k : Fin 3, (rot3 ^ k.val) x = y) a b
      exact ⟨(k.val : ℤ), by simpa using hk⟩
    have hpos : 0 < orbitCount rot3 := by
      rw [orbitCount_def]; exact Nat.card_pos_iff.mpr ⟨⟨Quotient.mk _ 0⟩, inferInstance⟩
    omega
  have h2 : orbitCount τ₁ + 1 = orbitCount τ₀ := orbitCount_swap_mul_add_one_of_not_sameCycle
    (not_sameCycle_of_fixed (x := Sum.inr (Sum.inl 2)) (y := Sum.inl (dOut (2 + 1)).symm)
      (τ := τ₀) rfl Sum.inl_ne_inr)
  have h1 : orbitCount τ₂ + 1 = orbitCount τ₁ := orbitCount_swap_mul_add_one_of_not_sameCycle
    (not_sameCycle_of_fixed (show τ₁ (Sum.inr (Sum.inl 1)) = Sum.inr (Sum.inl 1) by
      change sw 2 (Sum.inr (Sum.inl 1)) = _; exact hsw_ne 2 _ Sum.inr_ne_inl (by simp))
      Sum.inl_ne_inr)
  have h0 : orbitCount (sw 0 * τ₂) + 1 = orbitCount τ₂ :=
    orbitCount_swap_mul_add_one_of_not_sameCycle
      (not_sameCycle_of_fixed (show τ₂ (Sum.inr (Sum.inl 0)) = Sum.inr (Sum.inl 0) by
        change sw 1 (sw 2 (Sum.inr (Sum.inl 0))) = _
        rw [hsw_ne 2 _ Sum.inr_ne_inl (by simp), hsw_ne 1 _ Sum.inr_ne_inl (by simp)])
        Sum.inl_ne_inr)
  have hτ : orbitCount τ₀ = orbitCount (dartSymmPerm G * ρ) + 4 := by
    rw [orbitCount_sumCongr_aux, orbitCount_sumCongr_aux, orbitCount_one, horb_rot3, Nat.card_fin]
  change orbitCount (α0 * ρ0) = _; rw [hface_eq]; omega

private lemma graphGenus_blowUpDegThree_le_of_cyclic {V : Type*} [Finite V] {G : SimpleGraph V}
    {u u₀ u₁ u₂ : V} (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hnbr : ∀ w : V, G.Adj u w ↔ w = u₀ ∨ w = u₁ ∨ w = u₂)
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hcyc : ∀ i : Fin 3,
      let nbr : Fin 3 → V := fun | 0 => u₀ | 1 => u₁ | 2 => u₂
      let hadj : ∀ j : Fin 3, G.Adj u (nbr j) := fun j ↦ (hnbr (nbr j)).mpr (by
        obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl))
      ρ ⟨(u, nbr i), hadj i⟩ = ⟨(u, nbr (i + 1)), hadj (i + 1)⟩) :
    (blowUpDegThree G u u₀ u₁ u₂).graphGenus ≤ rotationGenus G ρ := by
  classical
  let e := blowUpDartEquiv h01 h02 h12 hnbr
  let ρ0 := blowUpRotPerm h01 h02 h12 hnbr hρ
  let α0 := e.symm.permCongr (dartSymmPerm (blowUpDegThree G u u₀ u₁ u₂))
  let dOut := blowUpDOut hnbr
  have hρ_dOut : ∀ i : Fin 3, ρ (dOut i) = dOut (i + 1) := hcyc
  obtain ⟨_, _, _, hα0_inl, hα0_inr_inl, hα0_inr_inr⟩ := blowUpDartEquiv_eval_aux h01 h02 h12 hnbr
  obtain ⟨hρ0_dOut, hρ0_other, hρ0_il, hρ0_ir, hρ0_inv_ir⟩ :=
    blowUpRotPerm_eval_aux h01 h02 h12 hnbr hρ
  have hrot' : IsGraphRotation (blowUpDegThree G u u₀ u₁ u₂) (e.permCongr ρ0) :=
    blowUp_isGraphRotation_aux h01 h02 h12 hnbr hρ
  have horb_rot : orbitCount ρ0 = orbitCount ρ + 2 :=
    blowUp_orbitCount_rot_aux h01 h02 h12 hnbr hρ
  have horb_face : orbitCount (α0 * ρ0) = orbitCount (dartSymmPerm G * ρ) + 1 :=
    blowUp_orbitCount_face_aux h01 h02 h12 hnbr hρ hρ_dOut
  let H := Subgroup.closure ({ρ, dartSymmPerm G} : Set (Perm G.Dart))
  let H0 := Subgroup.closure ({ρ0, α0} : Set (Perm (G.Dart ⊕ (Fin 3 ⊕ Fin 3))))
  have hρ0m : ρ0 ∈ H0 := Subgroup.subset_closure (Set.mem_insert _ _)
  have hα0m : α0 ∈ H0 := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hρm : ρ ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hαm : dartSymmPerm G ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hC : Nat.card (orbitRel.Quotient H0 (G.Dart ⊕ (Fin 3 ⊕ Fin 3))) =
      Nat.card (orbitRel.Quotient H G.Dart) :=
    card_orbitRelQuotient_eq_of_section Sum.inl
      (Sum.elim id (Sum.elim (fun i ↦ dOut (i + 1)) dOut)) (fun _ ↦ rfl)
      (fun d ↦ by
        by_cases hd : d.fst = u
        · obtain ⟨i, rfl⟩ := blowUpDOut_exists hnbr hd
          refine ⟨⟨ρ0 * α0 * ρ0, H0.mul_mem (H0.mul_mem hρ0m hα0m) hρ0m⟩, ?_⟩
          change ρ0 (α0 (ρ0 (Sum.inl (dOut i)))) = Sum.inl (ρ (dOut i))
          rw [hρ0_dOut, hα0_inr_inr, hρ0_il, hρ_dOut]
        · exact ⟨⟨ρ0, hρ0m⟩, hρ0_other d hd⟩)
      (fun d ↦ ⟨⟨α0, hα0m⟩, hα0_inl d⟩)
      (fun x ↦ by
        rcases x with d | (i | i)
        · by_cases hd : d.fst = u
          · obtain ⟨i, rfl⟩ := blowUpDOut_exists hnbr hd; rw [hρ0_dOut]; exact ⟨1, rfl⟩
          · rw [hρ0_other d hd]; exact ⟨⟨ρ, hρm⟩, rfl⟩
        · rw [hρ0_il]; exact ⟨1, rfl⟩
        · rw [hρ0_ir]; exact ⟨1, by simp⟩)
      (fun x ↦ by
        rcases x with d | (i | i)
        · rw [hα0_inl]; exact ⟨⟨dartSymmPerm G, hαm⟩, rfl⟩
        · rw [hα0_inr_inl]; exact ⟨⟨ρ⁻¹, H.inv_mem hρm⟩, by
            change ρ⁻¹ (dOut (i + 1)) = dOut i; rw [← hρ_dOut]; simp⟩
        · rw [hα0_inr_inr]; exact ⟨⟨ρ, hρm⟩, hρ_dOut i⟩)
      (fun | Sum.inl _ => ⟨1, rfl⟩ | Sum.inr (Sum.inl i) => ⟨⟨ρ0, hρ0m⟩, hρ0_il i⟩
           | Sum.inr (Sum.inr i) => ⟨⟨ρ0⁻¹, H0.inv_mem hρ0m⟩, hρ0_inv_ir i⟩)
  have hrg := rotationGenus_eq_of_dartSurgery e ρ0 horb_rot horb_face (by decide) hC
  exact (graphGenus_le_rotationGenus hrot').trans (le_of_eq hrg)

/-- Replacing a degree-`3` vertex `u` (with distinct neighbors `u₀, u₁, u₂`) by a triangle does not
increase orientable combinatorial genus. -/
theorem graphGenus_blowUpDegThree_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {u u₀ u₁ u₂ : V} (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hnbr : ∀ w : V, G.Adj u w ↔ w = u₀ ∨ w = u₁ ∨ w = u₂) :
    (blowUpDegThree G u u₀ u₁ u₂).graphGenus ≤ G.graphGenus := by
  obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus G
  let d0 : G.Dart := ⟨(u, u₀), (hnbr u₀).mpr (Or.inl rfl)⟩
  let d1 : G.Dart := ⟨(u, u₁), (hnbr u₁).mpr (Or.inr (Or.inl rfl))⟩
  let d2 : G.Dart := ⟨(u, u₂), (hnbr u₂).mpr (Or.inr (Or.inr rfl))⟩
  have hne01 : d0 ≠ d1 := fun h ↦ h01 (congrArg (fun d : G.Dart ↦ d.snd) h)
  have hne02 : d0 ≠ d2 := fun h ↦ h02 (congrArg (fun d : G.Dart ↦ d.snd) h)
  have hne12 : d1 ≠ d2 := fun h ↦ h12 (congrArg (fun d : G.Dart ↦ d.snd) h)
  have hρ_mem : ∀ d : G.Dart, d.fst = u → d = d0 ∨ d = d1 ∨ d = d2 := fun d hd ↦ by
    rcases (hnbr d.snd).mp (hd ▸ d.adj) with h | h | h
    · exact Or.inl (Dart.ext _ _ (Prod.ext hd h))
    · exact Or.inr (Or.inl (Dart.ext _ _ (Prod.ext hd h)))
    · exact Or.inr (Or.inr (Dart.ext _ _ (Prod.ext hd h)))
  have hno_fix : ∀ d : G.Dart, d.fst = u → ρ d ≠ d := fun d hd hfix ↦ by
    rcases hρ_mem d hd with rfl | rfl | rfl
    · exact not_sameCycle_of_fixed hfix hne01.symm ((hρ d1 d0).mpr rfl)
    · exact not_sameCycle_of_fixed hfix hne01 ((hρ d0 d1).mpr rfl)
    · exact not_sameCycle_of_fixed hfix hne02 ((hρ d0 d2).mpr rfl)
  have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases hρ_mem (ρ d0) (hρ.fst_apply d0) with h0 | h0 | h0
  · exact (hno_fix d0 rfl h0).elim
  · have h1 : ρ d1 = d2 := by
      rcases hρ_mem (ρ d1) (hρ.fst_apply d1) with h | h | h
      · rcases eq_or_eq_of_sameCycle_two h0 h ((hρ d0 d2).mpr rfl) with hc | hc
        · exact (hne02 hc.symm).elim
        · exact (hne12 hc.symm).elim
      · exact (hno_fix d1 rfl h).elim
      · exact h
    have h2 : ρ d2 = d0 := by
      rcases hρ_mem (ρ d2) (hρ.fst_apply d2) with h | h | h
      · exact h
      · exact (hne02 (ρ.injective (h0.trans h.symm))).elim
      · exact (hno_fix d2 rfl h).elim
    rw [← hgen]
    refine graphGenus_blowUpDegThree_le_of_cyclic h01 h02 h12 hnbr hρ fun i ↦ ?_
    rcases hfin3 i with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  · have h2 : ρ d2 = d1 := by
      rcases hρ_mem (ρ d2) (hρ.fst_apply d2) with h | h | h
      · rcases eq_or_eq_of_sameCycle_two h0 h ((hρ d0 d1).mpr rfl) with hc | hc
        · exact (hne01 hc.symm).elim
        · exact (hne12 hc).elim
      · exact h
      · exact (hno_fix d2 rfl h).elim
    have h1 : ρ d1 = d0 := by
      rcases hρ_mem (ρ d1) (hρ.fst_apply d1) with h | h | h
      · exact h
      · exact (hno_fix d1 rfl h).elim
      · exact (hne01 (ρ.injective (h0.trans h.symm))).elim
    let iso : blowUpDegThree G u u₀ u₁ u₂ ≃g blowUpDegThree G u u₀ u₂ u₁ :=
      { toEquiv := Equiv.sumCongr (Equiv.refl _) (Equiv.swap (1 : Fin 3) 2)
        map_rel_iff' := by
          rintro (x | i) (y | j)
          · rfl
          · rcases hfin3 j with rfl | rfl | rfl <;> rfl
          · rcases hfin3 i with rfl | rfl | rfl <;> rfl
          · exact (Equiv.swap (1 : Fin 3) 2).injective.ne_iff }
    rw [iso.graphGenus_eq, ← hgen]
    refine graphGenus_blowUpDegThree_le_of_cyclic h02 h01 h12.symm
      (fun w ↦ by rw [hnbr]; tauto) hρ fun i ↦ ?_
    rcases hfin3 i with rfl | rfl | rfl
    · exact h0
    · exact h2
    · exact h1

end MapSurgeries

section ConcreteWitnesses

private lemma rotationGenus_top_of_triangular {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {ρ : Perm (⊤ : SimpleGraph (Fin n)).Dart} (hrot : IsGraphRotation (⊤ : SimpleGraph (Fin n)) ρ)
    (hface3 : ∀ d, (rotationFacePerm (⊤ : SimpleGraph (Fin n)) ρ)^[3] d = d) :
    12 * (rotationGenus (⊤ : SimpleGraph (Fin n)) ρ : ℤ) = (n : ℤ) * (n - 7) + 12 := by
  have hdegV : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree,
      show (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v from by ext w; simp,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hdeg3 : ∀ f : RotationFace (⊤ : SimpleGraph (Fin n)) ρ,
      rotationFaceDegree (⊤ : SimpleGraph (Fin n)) ρ f = 3 := fun f ↦ by
    have hge := three_le_rotationFaceDegree hrot (fun v ↦ by rw [hdegV]; omega) f
    obtain ⟨d, rfl⟩ := rotationFaceOf_surjective (⊤ : SimpleGraph (Fin n)) ρ f
    have hle : Function.minimalPeriod (rotationFacePerm (⊤ : SimpleGraph (Fin n)) ρ) d ≤ 3 :=
      Function.IsPeriodicPt.minimalPeriod_le (by norm_num) (hface3 d)
    rw [rotationFaceDegree_eq_minimalPeriod] at hge ⊢; omega
  have h2E : 2 * (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n * (n - 1) := by
    have h := (⊤ : SimpleGraph (Fin n)).sum_degrees_eq_twice_card_edges
    simp only [hdegV, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h; omega
  have h3F : 3 * Fintype.card (RotationFace (⊤ : SimpleGraph (Fin n)) ρ) =
      2 * (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
    have h := sum_rotationFaceDegree_eq_two_mul_card_edges (⊤ : SimpleGraph (Fin n)) ρ
    simp only [hdeg3, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h; omega
  have hconn : (⊤ : SimpleGraph (Fin n)).Connected := ⟨fun a b ↦ by
    by_cases h : a = b
    · subst h; exact .refl _
    · exact Adj.reachable h⟩
  have heuler := euler_formula_of_isGraphRotation hconn
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide)⟩⟩ hrot
  rw [Fintype.card_fin] at heuler
  have h2EZ : (2 : ℤ) * (⊤ : SimpleGraph (Fin n)).edgeFinset.card = (n : ℤ) * ((n : ℤ) - 1) := by
    have h1 : (2 * (⊤ : SimpleGraph (Fin n)).edgeFinset.card : ℤ) =
        ((n * (n - 1) : ℕ) : ℤ) := by exact_mod_cast h2E
    push_cast [show 1 ≤ n by omega] at h1; linarith
  have h3FZ : (3 : ℤ) * Fintype.card (RotationFace (⊤ : SimpleGraph (Fin n)) ρ) =
      (2 : ℤ) * (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by exact_mod_cast h3F
  nlinarith

private def k4Next : Fin 4 → Fin 4 → Fin 4
  | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 1 | 1, 0 => 3 | 1, 3 => 2 | 1, 2 => 0
  | 2, 0 => 1 | 2, 1 => 3 | 2, 3 => 0 | 3, 0 => 2 | 3, 2 => 1 | 3, 1 => 0 | _, b => b

private def k4Prev : Fin 4 → Fin 4 → Fin 4
  | 0, 2 => 1 | 0, 3 => 2 | 0, 1 => 3 | 1, 3 => 0 | 1, 2 => 3 | 1, 0 => 2
  | 2, 1 => 0 | 2, 3 => 1 | 2, 0 => 3 | 3, 2 => 0 | 3, 1 => 2 | 3, 0 => 1 | _, b => b

/-- The complete graph $K_4$ on `Fin 4` is planar: `(⊤ : SimpleGraph (Fin 4)).graphGenus = 0`. -/
theorem graphGenus_top_fin_four : (⊤ : SimpleGraph (Fin 4)).graphGenus = 0 := by
  let K4 : SimpleGraph (Fin 4) := ⊤
  let ρ : Perm K4.Dart :=
    { toFun := fun d ↦ ⟨(d.fst, k4Next d.fst d.snd),
        (by decide : ∀ a b : Fin 4, a ≠ b → a ≠ k4Next a b) d.fst d.snd d.adj⟩
      invFun := fun d ↦ ⟨(d.fst, k4Prev d.fst d.snd),
        (by decide : ∀ a b : Fin 4, a ≠ b → a ≠ k4Prev a b) d.fst d.snd d.adj⟩
      left_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl
        ((by decide : ∀ a b : Fin 4, a ≠ b → k4Prev a (k4Next a b) = b) d.fst d.snd d.adj))
      right_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl
        ((by decide : ∀ a b : Fin 4, a ≠ b → k4Next a (k4Prev a b) = b) d.fst d.snd d.adj)) }
  have hrot : IsGraphRotation K4 ρ := isGraphRotation_of_fst (fun _ ↦ rfl)
    fun ⟨⟨a, b⟩, hab⟩ ⟨⟨a', c⟩, hac⟩ hfst ↦ by
      dsimp only at hfst; subst hfst
      rcases (by decide : ∀ a b c : Fin 4, a ≠ b → a ≠ c →
        b = c ∨ k4Next a b = c ∨ k4Next a (k4Next a b) = c) a b c hab hac with h | h | h
      · exact ⟨0, Dart.ext _ _ (Prod.ext rfl h)⟩
      · exact ⟨1, Dart.ext _ _ (Prod.ext rfl h)⟩
      · exact ⟨2, Dart.ext _ _ (Prod.ext rfl h)⟩
  have hface3 : ∀ d : K4.Dart, (rotationFacePerm K4 ρ)^[3] d = d := fun ⟨⟨a, b⟩, hab⟩ ↦ by
    have ⟨h1, h2⟩ := (by decide : ∀ a b : Fin 4, a ≠ b →
      k4Prev (k4Prev b a) b = a ∧ k4Prev a (k4Prev b a) = b) a b hab
    exact Dart.ext _ _ (Prod.ext h1 (by change k4Prev (k4Prev (k4Prev b a) b) (k4Prev b a) = b
                                        rw [h1]; exact h2))
  have hg := rotationGenus_top_of_triangular (n := 4) (by norm_num) hrot hface3
  have hgen0 : rotationGenus K4 ρ = 0 := by norm_num at hg; omega
  exact Nat.eq_zero_of_le_zero ((graphGenus_le_rotationGenus hrot).trans (le_of_eq hgen0))

/-- The complete graph $K_7$ on `Fin 7` embeds on the torus (`graphGenus ≤ 1`), witnessed by the
$\mathbb{Z}/7\mathbb{Z}$-equivariant rotation `(v, w) ↦ (v, v + 3 * (w - v))`. -/
theorem graphGenus_top_fin_seven_le_one : (⊤ : SimpleGraph (Fin 7)).graphGenus ≤ 1 := by
  let K7 : SimpleGraph (Fin 7) := ⊤
  let ρ : Perm K7.Dart :=
    { toFun := fun d ↦ ⟨(d.fst, d.fst + 3 * (d.snd - d.fst)),
        (by decide : ∀ a b : Fin 7, a ≠ b → a ≠ a + 3 * (b - a)) d.fst d.snd d.adj⟩
      invFun := fun d ↦ ⟨(d.fst, d.fst + 5 * (d.snd - d.fst)),
        (by decide : ∀ a b : Fin 7, a ≠ b → a ≠ a + 5 * (b - a)) d.fst d.snd d.adj⟩
      left_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl
        ((by decide : ∀ a b : Fin 7, a + 5 * (a + 3 * (b - a) - a) = b) d.fst d.snd))
      right_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl
        ((by decide : ∀ a b : Fin 7, a + 3 * (a + 5 * (b - a) - a) = b) d.fst d.snd)) }
  have hrot : IsGraphRotation K7 ρ := isGraphRotation_of_fst (fun _ ↦ rfl)
    fun ⟨⟨a, b⟩, hab⟩ ⟨⟨a', c⟩, hac⟩ hfst ↦ by
      dsimp only at hfst; subst hfst
      have hpow_fst : ∀ n : ℕ, ((ρ ^ n) ⟨(a, b), hab⟩).fst = a := fun n ↦ by
        induction n with | zero => rfl | succ m ihm => rw [pow_succ', Perm.mul_apply]; exact ihm
      have hpow_snd : ∀ n : ℕ, ((ρ ^ n) ⟨(a, b), hab⟩).snd = a + (3 : Fin 7) ^ n * (b - a) := by
        intro n; induction n with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Perm.mul_apply]
          change ((ρ ^ k) ⟨(a, b), hab⟩).fst +
              3 * (((ρ ^ k) ⟨(a, b), hab⟩).snd - ((ρ ^ k) ⟨(a, b), hab⟩).fst) = _
          rw [hpow_fst k, ih, pow_succ']; simp [mul_assoc]
      obtain ⟨n, hn⟩ := (by decide : ∀ x y : Fin 7, x ≠ 0 → y ≠ 0 →
        ∃ n : Fin 6, (3 : Fin 7) ^ n.val * x = y) (b - a) (c - a)
        (sub_ne_zero.mpr (Ne.symm hab)) (sub_ne_zero.mpr (Ne.symm hac))
      exact ⟨(n.val : ℤ), Dart.ext _ _ (Prod.ext (by rw [zpow_natCast, hpow_fst])
        (by rw [zpow_natCast, hpow_snd, hn, add_sub_cancel]))⟩
  have hface3 : ∀ d : K7.Dart, (rotationFacePerm K7 ρ)^[3] d = d := fun ⟨⟨a, b⟩, _⟩ ↦ by
    have ⟨h1, h2⟩ := (by decide : ∀ a b : Fin 7,
      let c := b + 5 * (a - b); let d := c + 5 * (b - c); d = a ∧ d + 5 * (c - d) = b) a b
    exact Dart.ext _ _ (Prod.ext h1 h2)
  have hg := rotationGenus_top_of_triangular (n := 7) (by norm_num) hrot hface3
  have hgen1 : rotationGenus K7 ρ = 1 := by norm_num at hg; omega
  exact (graphGenus_le_rotationGenus hrot).trans (le_of_eq hgen1)

/-- The complete graph $K_7$ on `Fin 7` has orientable combinatorial genus equal to `1`. -/
theorem graphGenus_top_fin_seven : (⊤ : SimpleGraph (Fin 7)).graphGenus = 1 := by
  refine le_antisymm graphGenus_top_fin_seven_le_one ?_
  obtain ⟨ρ, hrot, hgen⟩ :=
    exists_isGraphRotation_rotationGenus_eq_graphGenus (⊤ : SimpleGraph (Fin 7))
  have hdeg6 : ∀ v : Fin 7, (⊤ : SimpleGraph (Fin 7)).degree v = 6 := by decide
  have hcardE : (⊤ : SimpleGraph (Fin 7)).edgeFinset.card = 21 := by
    have h := (⊤ : SimpleGraph (Fin 7)).sum_degrees_eq_twice_card_edges
    simp only [hdeg6, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h; omega
  have hcardF_le : 3 * Fintype.card (RotationFace (⊤ : SimpleGraph (Fin 7)) ρ) ≤ 42 := by
    have hsum := sum_rotationFaceDegree_eq_two_mul_card_edges (⊤ : SimpleGraph (Fin 7)) ρ
    have h3 : ∑ _ : RotationFace (⊤ : SimpleGraph (Fin 7)) ρ, (3 : ℕ) ≤
        ∑ f : RotationFace (⊤ : SimpleGraph (Fin 7)) ρ,
          rotationFaceDegree (⊤ : SimpleGraph (Fin 7)) ρ f :=
      Finset.sum_le_sum fun f _ ↦
        three_le_rotationFaceDegree hrot (fun v ↦ by rw [hdeg6 v]; omega) f
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3; omega
  have hconn : (⊤ : SimpleGraph (Fin 7)).Connected := ⟨fun a b ↦ by
    by_cases h : a = b
    · subst h; exact .refl _
    · exact Adj.reachable h⟩
  have heuler := euler_formula_of_isGraphRotation hconn ⟨⟨(0, 1), by decide⟩⟩ hrot
  rw [Fintype.card_fin, hcardE, hgen] at heuler; omega

/-- Non-vacuity and separation witness on nontrivial vertex carriers: $K_4$ has orientable genus
`0` while $K_7$ has orientable genus `1`. -/
theorem exists_planar_and_toroidal_complete_graph :
    (⊤ : SimpleGraph (Fin 4)).graphGenus = 0 ∧ (⊤ : SimpleGraph (Fin 7)).graphGenus = 1 :=
  ⟨graphGenus_top_fin_four, graphGenus_top_fin_seven⟩

end ConcreteWitnesses

end SimpleGraph
