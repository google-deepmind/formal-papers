module

public import PaperLib.Combinatorics.Grid.GridGraph
public import PaperLib.Combinatorics.Grid.AllOddCube
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Faces
public import PaperLib.Combinatorics.SurfaceEmbedding.ProductGluing

import PaperLib.Combinatorics.Grid.RectGridRotation
import PaperLib.Combinatorics.SurfaceEmbedding.Iso
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Face-Glued Rotation Systems for Three-Dimensional Grid Graphs

This module establishes general rotation-system transport across graph isomorphisms and $4$-face
handle gluings (`exists_rotation_of_iso`, `exists_rotation_faceGlued`), identifies the rotation
genus of `allOddCubeRotation`, and constructs explicit rotation-system and combinatorial genus
upper bounds for $3$-dimensional grid graphs with one or two even side lengths.

## Main declarations

- `Combinatorics.Grid.exists_rotation_of_iso`: transport of a rotation system, its rotation genus,
  and all face degrees across a graph isomorphism `G ≃g H`.
- `Combinatorics.Grid.exists_rotation_faceGlued`: transport of a $4$-face handle-gluing rotation
  system onto any graph isomorphic to `faceGluedGraph G₁ G₂ u v`.
- `Combinatorics.Grid.rotationGenus_allOddCubeRotation_eq`: identification of the rotation genus of
  `allOddCubeRotation β hodd` with `(gridGraph β).graphGenus`.
- `Combinatorics.Grid.exists_rotation_gridGraph_one_even_two_odd`,
  `Combinatorics.Grid.graphGenus_gridGraph_le_one_even_two_odd`: rotation embedding and genus
  upper bound when `α 0`, `α 1` are odd and `α 2` is positive and even.
- `Combinatorics.Grid.exists_rotation_gridGraph_two_even_one_odd`,
  `Combinatorics.Grid.graphGenus_gridGraph_le_two_even_one_odd`: rotation embedding and genus
  upper bound when `α 0` is odd and `α 1`, `α 2` are positive and even.

## References

* Christian Millichap, Fabian Salinas, *Embedding Grid Graphs on Surfaces*, arXiv:2104.12270
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.Grid

open SimpleGraph Equiv Equiv.Perm

/-! ### 1. Rotation Transport and Gluing Theorems -/

section RotationTransport

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by revert i; decide

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

private lemma fin3_eq {α : Fin 3 → ℕ} {x y : ∀ i : Fin 3, Fin (α i + 1)}
    (h0 : (x 0).val = (y 0).val) (h1 : (x 1).val = (y 1).val) (h2 : (x 2).val = (y 2).val) :
    x = y :=
  funext fun j ↦ Fin.ext <| by rcases fin3_cases j with rfl | rfl | rfl <;> assumption

private lemma fin2_eq {α : Fin 2 → ℕ} {x y : ∀ i : Fin 2, Fin (α i + 1)}
    (h0 : (x 0).val = (y 0).val) (h1 : (x 1).val = (y 1).val) : x = y := by
  funext j
  fin_cases j <;> exact Fin.ext ‹_›

/-- The rotation genus of the all-odd cube rotation `allOddCubeRotation β hodd` equals the
combinatorial genus `(gridGraph β).graphGenus`. -/
theorem rotationGenus_allOddCubeRotation_eq (β : Fin 3 → ℕ) (hodd : ∀ i, β i % 2 = 1) :
    rotationGenus (gridGraph β) (allOddCubeRotation β hodd) = (gridGraph β).graphGenus := by
  let G := gridGraph β
  let ρ := allOddCubeRotation β hodd
  have h0 : 0 < (β 0 + 1) / 2 := by have := hodd 0; omega
  have h1 : 0 < (β 1 + 1) / 2 := by have := hodd 1; omega
  let d₀ := allOddWall2Dart β hodd ⟨0, h0⟩ ⟨0, h1⟩
  have heul := euler_formula_of_isGraphRotation (connected_gridGraph β) ⟨d₀⟩
    (isGraphRotation_allOddCubeRotation β hodd)
  have hsum := sum_rotationFaceDegree_eq_two_mul_card_edges G ρ
  have hFsum : ∑ f : RotationFace G ρ, rotationFaceDegree G ρ f =
      4 * Fintype.card (RotationFace G ρ) := by
    calc ∑ f : RotationFace G ρ, rotationFaceDegree G ρ f
        = ∑ _f : RotationFace G ρ, (4 : ℕ) :=
          Finset.sum_congr rfl fun f _ ↦ rotationFaceDegree_allOddCubeRotation β hodd f
      _ = 4 * Fintype.card (RotationFace G ρ) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hEF : 2 * G.edgeFinset.card = 4 * Fintype.card (RotationFace G ρ) := by rw [← hsum, hFsum]
  have heulQ : (Fintype.card (∀ i : Fin 3, Fin (β i + 1)) : ℚ) - G.edgeFinset.card +
      Fintype.card (RotationFace G ρ) = 2 - 2 * (rotationGenus G ρ : ℚ) := by
    exact_mod_cast heul
  have hFQ : (Fintype.card (RotationFace G ρ) : ℚ) = (G.edgeFinset.card : ℚ) / 2 := by
    have : (2 * G.edgeFinset.card : ℚ) = 4 * (Fintype.card (RotationFace G ρ) : ℚ) := by
      exact_mod_cast hEF
    linarith
  have hgenQ := graphGenus_gridGraph_three_odd β hodd
  have hrotQ : (rotationGenus G ρ : ℚ) =
      1 + (G.edgeFinset.card : ℚ) / 4 -
        (Fintype.card (∀ i : Fin 3, Fin (β i + 1)) : ℚ) / 2 := by linarith [heulQ, hFQ]
  exact_mod_cast hrotQ.trans hgenQ.symm

private lemma permCongr_inv_eq {X Y : Type*} (e : X ≃ Y) (g : Perm X) :
    (e.permCongr g)⁻¹ = e.permCongr g⁻¹ :=
  rfl

private lemma permCongr_zpow_apply {X Y : Type*} (e : X ≃ Y) (g : Perm X) (n : ℤ) (x : X) :
    (e.permCongr g ^ n) (e x) = e ((g ^ n) x) := by
  revert x
  induction n using Int.induction_on with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [zpow_add, zpow_one, Perm.mul_apply, zpow_add, zpow_one, Perm.mul_apply,
      Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact ih (g x)
  | pred k ih =>
    intro x
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one, Perm.mul_apply,
      Perm.mul_apply, permCongr_inv_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact ih (g⁻¹ x)

private lemma permCongr_sameCycle_iff {X Y : Type*} (e : X ≃ Y) (g : Perm X) (a b : Y) :
    (e.permCongr g).SameCycle a b ↔ g.SameCycle (e.symm a) (e.symm b) := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, e.injective ?_⟩
    have h1 := permCongr_zpow_apply e g n (e.symm a)
    rw [e.apply_symm_apply, hn] at h1
    rw [e.apply_symm_apply]
    exact h1.symm
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 := permCongr_zpow_apply e g n (e.symm a)
    rw [e.apply_symm_apply, hn, e.apply_symm_apply] at h1
    exact h1

/-- Transport of a rotation system, its rotation genus, and its face-degree profile across a
graph isomorphism `e : G ≃g H`. -/
theorem exists_rotation_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (hG : G.Connected) (hH : H.Connected)
    (hd : Nonempty G.Dart) {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (f₀ : RotationFace G ρ) (P : ℕ) (hdeg0 : rotationFaceDegree G ρ f₀ = P)
    (hdegOther : ∀ f ≠ f₀, rotationFaceDegree G ρ f = 4) :
    ∃ ρ' : Perm H.Dart, IsGraphRotation H ρ' ∧ rotationGenus H ρ' = rotationGenus G ρ ∧
      ∃ f₀' : RotationFace H ρ',
        rotationFaceDegree H ρ' f₀' = P ∧ ∀ f ≠ f₀', rotationFaceDegree H ρ' f = 4 := by
  let ρ' : Perm H.Dart := e.mapDart.permCongr ρ
  have hρ' : IsGraphRotation H ρ' := fun d₁ d₂ ↦ by
    dsimp only [ρ']
    rw [permCongr_sameCycle_iff, hρ]
    simp only [Iso.mapDart_symm, Iso.mapDart_fst, e.symm.injective.eq_iff]
  have hfacePerm : rotationFacePerm H ρ' = e.mapDart.permCongr (rotationFacePerm G ρ) := by
    refine Equiv.ext fun d ↦ ?_
    simp only [rotationFacePerm_apply, Equiv.permCongr_apply, ρ', permCongr_inv_eq]
    rw [Iso.mapDart_symm, Iso.mapDart_symm_dart]
  let faceEquiv : RotationFace G ρ ≃ RotationFace H ρ' :=
    { toFun := Quotient.lift (fun d ↦ rotationFaceOf H ρ' (e.mapDart d)) fun d₁ d₂ hsc ↦
        Quotient.sound (by
          change (rotationFacePerm H ρ').SameCycle (e.mapDart d₁) (e.mapDart d₂)
          rw [hfacePerm, permCongr_sameCycle_iff, e.mapDart.symm_apply_apply,
            e.mapDart.symm_apply_apply]
          exact hsc)
      invFun := Quotient.lift (fun d ↦ rotationFaceOf G ρ (e.mapDart.symm d)) fun d₁ d₂ hsc ↦
        Quotient.sound (by
          change (rotationFacePerm G ρ).SameCycle (e.mapDart.symm d₁) (e.mapDart.symm d₂)
          rw [← permCongr_sameCycle_iff e.mapDart, ← hfacePerm]
          exact hsc)
      left_inv := fun q ↦ Quotient.inductionOn q fun d ↦ by
        change rotationFaceOf G ρ (e.mapDart.symm (e.mapDart d)) = rotationFaceOf G ρ d
        rw [e.mapDart.symm_apply_apply]
      right_inv := fun q ↦ Quotient.inductionOn q fun d ↦ by
        change rotationFaceOf H ρ' (e.mapDart (e.mapDart.symm d)) = rotationFaceOf H ρ' d
        rw [e.mapDart.apply_symm_apply] }
  have hdegEq : ∀ f : RotationFace G ρ,
      rotationFaceDegree H ρ' (faceEquiv f) = rotationFaceDegree G ρ f := fun f ↦ by
    rw [rotationFaceDegree_def, rotationFaceDegree_def]
    refine (Finset.card_bij (fun d _ ↦ e.mapDart d) (fun d hd' ↦ ?_)
      (fun d₁ _ d₂ _ h ↦ e.mapDart.injective h) (fun d' hd' ↦ ?_)).symm
    · rw [mem_rotationFaceDarts_iff] at hd' ⊢; subst hd'; rfl
    · rw [mem_rotationFaceDarts_iff] at hd'
      refine ⟨e.mapDart.symm d', ?_, e.mapDart.apply_symm_apply d'⟩
      rw [mem_rotationFaceDarts_iff]
      change faceEquiv.symm (rotationFaceOf H ρ' d') = f
      rw [hd', faceEquiv.symm_apply_apply]
  have hd' : Nonempty H.Dart := ⟨e.mapDart hd.some⟩
  have heG := euler_formula_of_isGraphRotation hG hd hρ
  have heH := euler_formula_of_isGraphRotation hH hd' hρ'
  have hV : Fintype.card W = Fintype.card V := Fintype.card_congr e.toEquiv.symm
  have hE : H.edgeFinset.card = G.edgeFinset.card := by
    have h1 := H.dart_card_eq_twice_card_edges
    have h2 := G.dart_card_eq_twice_card_edges
    have hD := Fintype.card_congr e.mapDart
    omega
  have hF : Fintype.card (RotationFace H ρ') = Fintype.card (RotationFace G ρ) :=
    Fintype.card_congr faceEquiv.symm
  have hgen : rotationGenus H ρ' = rotationGenus G ρ := by omega
  refine ⟨ρ', hρ', hgen, faceEquiv f₀, (hdegEq f₀).trans hdeg0, fun f hf ↦ ?_⟩
  rw [← faceEquiv.apply_symm_apply f, hdegEq]
  exact hdegOther (faceEquiv.symm f) fun h ↦ hf (faceEquiv.symm_apply_eq.mp h)

/-- Rotation-system and face-degree construction on any connected graph `G` isomorphic to a
$4$-face handle gluing `faceGluedGraph G₁ G₂ u v` along disjoint $4$-faces with `G₂` of genus
`0`. -/
theorem exists_rotation_faceGlued {V₁ V₂ V ι : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G.Adj]
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (hG : G.Connected)
    {ρ₁ : Perm G₁.Dart} {ρ₂ : Perm G₂.Dart} (hρ₁ : IsGraphRotation G₁ ρ₁)
    (hρ₂ : IsGraphRotation G₂ ρ₂) (hgen₂ : rotationGenus G₂ ρ₂ = 0)
    (hdeg₁ : ∀ f : RotationFace G₁ ρ₁, rotationFaceDegree G₁ ρ₁ f = 4)
    (d₂₀ : G₂.Dart) (P : ℕ)
    (hdeg₂_out : rotationFaceDegree G₂ ρ₂ (rotationFaceOf G₂ ρ₂ d₂₀) = P)
    (hdeg₂_ne : ∀ f ≠ rotationFaceOf G₂ ρ₂ d₂₀, rotationFaceDegree G₂ ρ₂ f = 4)
    (a : ι → G₁.Dart) (b : ι → G₂.Dart)
    (ha_inj : Function.Injective (fun t ↦ rotationFaceOf G₁ ρ₁ (a t)))
    (hb_inj : Function.Injective (fun t ↦ rotationFaceOf G₂ ρ₂ (b t)))
    (hd₂₀_ne : ∀ t, rotationFaceOf G₂ ρ₂ d₂₀ ≠ rotationFaceOf G₂ ρ₂ (b t))
    (hbridge_inj : Function.Injective (fun p : ι × Fin 4 ↦
      (((rotationFacePerm G₁ ρ₁ ^ p.2.val) (a p.1)).fst,
       ((rotationFacePerm G₂ ρ₂ ^ (-(p.2.val : ℤ))) (b p.1)).fst)))
    (iso : faceGluedGraph G₁ G₂
      (fun t k ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst)
      (fun t k ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst) ≃g G) :
    ∃ ρ : Perm G.Dart, IsGraphRotation G ρ ∧
      rotationGenus G ρ = rotationGenus G₁ ρ₁ + Fintype.card ι - 1 ∧
      ∃ f₀ : RotationFace G ρ,
        rotationFaceDegree G ρ f₀ = P ∧ ∀ f ≠ f₀, rotationFaceDegree G ρ f = 4 := by
  let u := fun t (k : Fin 4) ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst
  let v := fun t (k : Fin 4) ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst
  let H := faceGluedGraph G₁ G₂ u v
  have ha4 : ∀ t, rotationFaceDegree G₁ ρ₁ (rotationFaceOf G₁ ρ₁ (a t)) = 4 := fun t ↦ hdeg₁ _
  have hb4 : ∀ t, rotationFaceDegree G₂ ρ₂ (rotationFaceOf G₂ ρ₂ (b t)) = 4 := fun t ↦
    hdeg₂_ne _ (hd₂₀_ne t).symm
  let ρH := faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
  have hρH : IsGraphRotation H ρH :=
    isGraphRotation_faceGluedRotation hρ₁ hρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
  have hgenH : rotationGenus H ρH = rotationGenus G₁ ρ₁ + Fintype.card ι - 1 := by
    have hg := rotationGenus_faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
      h₁ h₂ hρ₁ hρ₂
    rw [hgen₂, add_zero] at hg
    exact hg
  have hy₂₀ : rotationFaceOf G₂ ρ₂ d₂₀ ∉ Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t)) := by
    rintro ⟨t, ht⟩
    exact hd₂₀_ne t ht.symm
  let eF := faceGluedRotationFaceEquiv ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
  let f₂₀ : RotationFace H ρH := eF.symm (.inr (.inl ⟨rotationFaceOf G₂ ρ₂ d₂₀, hy₂₀⟩))
  have hdeg_out : rotationFaceDegree H ρH f₂₀ = P :=
    (rotationFaceDegree_faceGluedRotation_inr ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
      ⟨rotationFaceOf G₂ ρ₂ d₂₀, hy₂₀⟩).trans hdeg₂_out
  have hdeg_ne : ∀ f ≠ f₂₀, rotationFaceDegree H ρH f = 4 := fun f hf ↦ by
    rw [← eF.symm_apply_apply f]
    rcases he : eF f with f₁ | f₂ | ⟨t, k⟩
    · exact (rotationFaceDegree_faceGluedRotation_inl ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj
        hbridge_inj f₁).trans (hdeg₁ f₁.val)
    · have hne : f₂.val ≠ rotationFaceOf G₂ ρ₂ d₂₀ := fun h ↦ hf <| by
        have hsub : f₂ = ⟨rotationFaceOf G₂ ρ₂ d₂₀, hy₂₀⟩ := Subtype.ext h
        rw [← eF.symm_apply_apply f, he, hsub]
      exact (rotationFaceDegree_faceGluedRotation_inr ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj
        hbridge_inj f₂).trans (hdeg₂_ne f₂.val hne)
    · exact rotationFaceDegree_faceGluedRotation_tube ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
        t k
  obtain ⟨ρ, hρ, hgen, f₀, hf₀, hfne⟩ := exists_rotation_of_iso iso
    (faceGluedGraph_connected u v h₁ h₂) hG ⟨faceGluedDartInr G₁ G₂ u v d₂₀⟩ hρH f₂₀ P
    hdeg_out hdeg_ne
  exact ⟨ρ, hρ, hgen.trans hgenH, f₀, hf₀, hfne⟩

private lemma perm_zpow_neg_mul_one {α : Type*} (φ : Perm α) {d : α} (h4 : (φ ^ 4) d = d)
    (k : Fin 4) :
    (φ ^ (-(k.val : ℤ))) (φ d) = (φ ^ (1 - k).val) d := by
  have h4z : (φ ^ (4 : ℤ)) d = d := by simpa [zpow_natCast] using h4
  have hshift : ∀ r : ℤ, (φ ^ r) d = (φ ^ (r + 4)) d := fun r ↦ by
    rw [zpow_add, Perm.mul_apply, h4z]
  have hstep : ∀ n : ℤ, (φ ^ n) (φ d) = (φ ^ (n + 1)) d := fun n ↦ by
    rw [zpow_add, zpow_one, Perm.mul_apply]
  fin_cases k
  · simp
  · change (φ ^ (-1 : ℤ)) (φ d) = (φ ^ 0) d
    rw [hstep (-1), show (-1 + 1 : ℤ) = 0 by decide, zpow_zero, pow_zero]
  · change (φ ^ (-2 : ℤ)) (φ d) = (φ ^ 3) d
    rw [hstep (-2), show (-2 + 1 : ℤ) = -1 by decide, hshift (-1),
      show (-1 + 4 : ℤ) = (3 : ℕ) by decide, zpow_natCast]
  · change (φ ^ (-3 : ℤ)) (φ d) = (φ ^ 2) d
    rw [hstep (-3), show (-3 + 1 : ℤ) = -2 by decide, hshift (-2),
      show (-2 + 4 : ℤ) = (2 : ℕ) by decide, zpow_natCast]

private lemma perm_zpow_neg_eq {α : Type*} (φ : Perm α) {d : α} (h4 : (φ ^ 4) d = d)
    (k : Fin 4) :
    (φ ^ (-(k.val : ℤ))) d = (φ ^ (-k).val) d := by
  have h4z : (φ ^ (4 : ℤ)) d = d := by simpa [zpow_natCast] using h4
  have hshift : ∀ r : ℤ, (φ ^ r) d = (φ ^ (r + 4)) d := fun r ↦ by
    rw [zpow_add, Perm.mul_apply, h4z]
  fin_cases k
  · simp
  · change (φ ^ (-1 : ℤ)) d = (φ ^ 3) d
    rw [hshift (-1), show (-1 + 4 : ℤ) = (3 : ℕ) by decide, zpow_natCast]
  · change (φ ^ (-2 : ℤ)) d = (φ ^ 2) d
    rw [hshift (-2), show (-2 + 4 : ℤ) = (2 : ℕ) by decide, zpow_natCast]
  · change (φ ^ (-3 : ℤ)) d = (φ ^ 1) d
    rw [hshift (-3), show (-3 + 4 : ℤ) = (1 : ℕ) by decide, zpow_natCast]

private lemma fin4_neg_ite0 (k : Fin 4) (a b : ℕ) :
    (if -k = 0 ∨ -k = 3 then a else b) = (if k = 0 ∨ k = 1 then a else b) := by
  have h : (-k = 0 ∨ -k = 3) ↔ (k = 0 ∨ k = 1) := by revert k; decide
  by_cases h1 : -k = 0 ∨ -k = 3
  · simp only [h1, h.mp h1, ↓reduceIte]
  · simp only [h1, mt h.mpr h1, ↓reduceIte]

private lemma fin4_neg_ite1 (k : Fin 4) (a b : ℕ) :
    (if -k = 0 ∨ -k = 1 then a else b) = (if k = 0 ∨ k = 3 then a else b) := by
  have h : (-k = 0 ∨ -k = 1) ↔ (k = 0 ∨ k = 3) := by revert k; decide
  by_cases h1 : -k = 0 ∨ -k = 1
  · simp only [h1, h.mp h1, ↓reduceIte]
  · simp only [h1, mt h.mpr h1, ↓reduceIte]

private lemma fin4_oneSub_ite0 (k : Fin 4) (a b : ℕ) :
    (if 1 - k = 0 ∨ 1 - k = 3 then a else b) = (if k = 0 ∨ k = 3 then b else a) := by
  have h : (1 - k = 0 ∨ 1 - k = 3) ↔ ¬ (k = 0 ∨ k = 3) := by revert k; decide
  by_cases h1 : 1 - k = 0 ∨ 1 - k = 3
  · simp only [h1, h.mp h1, ↓reduceIte]
  · simp only [h1, of_not_not (mt h.mpr h1), ↓reduceIte]

private lemma fin4_oneSub_ite1 (k : Fin 4) (a b : ℕ) :
    (if 1 - k = 0 ∨ 1 - k = 1 then a else b) = (if k = 0 ∨ k = 1 then a else b) := by
  have h : (1 - k = 0 ∨ 1 - k = 1) ↔ (k = 0 ∨ k = 1) := by revert k; decide
  by_cases h1 : 1 - k = 0 ∨ 1 - k = 1
  · simp only [h1, h.mp h1, ↓reduceIte]
  · simp only [h1, mt h.mpr h1, ↓reduceIte]

private lemma fin4_parities_a (a b : ℕ) :
    ∃ k : Fin 4,
      (if k = 0 ∨ k = 3 then (1 : ℕ) else 0) = a % 2 ∧
      (if k = 0 ∨ k = 1 then (0 : ℕ) else 1) = b % 2 := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · exact ⟨1, by simp [ha], by simp [hb]⟩
  · exact ⟨2, by simp [ha], by simp [hb]⟩
  · exact ⟨0, by simp [ha], by simp [hb]⟩
  · exact ⟨3, by simp [ha], by simp [hb]⟩

private lemma fin4_parities_b (a b : ℕ) :
    ∃ k : Fin 4,
      (if k = 0 ∨ k = 1 then (0 : ℕ) else 1) = a % 2 ∧
      (if k = 0 ∨ k = 3 then (1 : ℕ) else 0) = b % 2 :=
  let ⟨k, hk1, hk0⟩ := fin4_parities_a b a; ⟨k, hk0, hk1⟩

private lemma fin4_inj_a {p₁ p₂ q₁ q₂ : ℕ} {k₁ k₂ : Fin 4}
    (h0 : 2 * p₁ + (if k₁ = 0 ∨ k₁ = 3 then 1 else 0) =
      2 * p₂ + (if k₂ = 0 ∨ k₂ = 3 then 1 else 0))
    (h1 : 2 * q₁ + (if k₁ = 0 ∨ k₁ = 1 then 0 else 1) =
      2 * q₂ + (if k₂ = 0 ∨ k₂ = 1 then 0 else 1)) :
    p₁ = p₂ ∧ q₁ = q₂ ∧ k₁ = k₂ := by
  have hp : p₁ = p₂ := by split_ifs at h0 <;> omega
  have hq : q₁ = q₂ := by split_ifs at h1 <;> omega
  subst hp; subst hq
  refine ⟨rfl, rfl, ?_⟩
  fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | simp at h0 h1

private lemma fin4_inj_b {p₁ p₂ q₁ q₂ : ℕ} {k₁ k₂ : Fin 4}
    (h0 : 2 * p₁ + (if k₁ = 0 ∨ k₁ = 1 then 0 else 1) =
      2 * p₂ + (if k₂ = 0 ∨ k₂ = 1 then 0 else 1))
    (h1 : 2 * q₁ + (if k₁ = 0 ∨ k₁ = 3 then 1 else 0) =
      2 * q₂ + (if k₂ = 0 ∨ k₂ = 3 then 1 else 0)) :
    p₁ = p₂ ∧ q₁ = q₂ ∧ k₁ = k₂ :=
  let h := fin4_inj_a h1 h0; ⟨h.2.1, h.1, h.2.2⟩

end RotationTransport

/-! ### 2. Case 1: One Even and Two Odd Parameters -/

section OneEvenTwoOdd

private def oneEvenToFun (α : Fin 3 → ℕ) (_h2pos : 1 ≤ α 2) :
    (∀ i : Fin 3, Fin (![α 0, α 1, α 2 - 1] i + 1)) ⊕
        (∀ i : Fin 2, Fin (![α 0, α 1] i + 1)) →
      ∀ i : Fin 3, Fin (α i + 1)
  | .inl x => fun
    | 0 => x 0
    | 1 => x 1
    | 2 => ⟨(x 2).val, by have := (x 2).isLt; dsimp at this; omega⟩
  | .inr y => fun | 0 => y 0 | 1 => y 1 | 2 => ⟨α 2, Nat.lt_succ_self _⟩

private def oneEvenInvFun (α : Fin 3 → ℕ) (_h2pos : 1 ≤ α 2)
    (z : ∀ i : Fin 3, Fin (α i + 1)) :
    (∀ i : Fin 3, Fin (![α 0, α 1, α 2 - 1] i + 1)) ⊕
      (∀ i : Fin 2, Fin (![α 0, α 1] i + 1)) :=
  if hz : (z 2).val < α 2 then
    .inl fun | 0 => z 0 | 1 => z 1 | 2 => ⟨(z 2).val, by dsimp; omega⟩
  else
    .inr fun | 0 => z 0 | 1 => z 1

private def oneEvenIso (α : Fin 3 → ℕ) (h2pos : 1 ≤ α 2)
    (uFn : Fin ((α 0 + 1) / 2) × Fin ((α 1 + 1) / 2) → Fin 4 →
      (∀ i : Fin 3, Fin (![α 0, α 1, α 2 - 1] i + 1)))
    (vFn : Fin ((α 0 + 1) / 2) × Fin ((α 1 + 1) / 2) → Fin 4 →
      (∀ i : Fin 2, Fin (![α 0, α 1] i + 1)))
    (hu : ∀ t k, (uFn t k 0).val = 2 * t.1.val + (if k = 0 ∨ k = 3 then 1 else 0) ∧
      (uFn t k 1).val = 2 * t.2.val + (if k = 0 ∨ k = 1 then 0 else 1) ∧
      (uFn t k 2).val = α 2 - 1)
    (hv : ∀ t k, (vFn t k 0).val = 2 * t.1.val + (if k = 0 ∨ k = 3 then 1 else 0) ∧
      (vFn t k 1).val = 2 * t.2.val + (if k = 0 ∨ k = 1 then 0 else 1))
    (h0 : α 0 % 2 = 1) (h1 : α 1 % 2 = 1) :
    faceGluedGraph (gridGraph ![α 0, α 1, α 2 - 1]) (gridGraph ![α 0, α 1]) uFn vFn ≃g
      gridGraph α where
  toFun := oneEvenToFun α h2pos
  invFun := oneEvenInvFun α h2pos
  left_inv := fun s ↦ by
    rcases s with x | y
    · have hx : (x 2).val < α 2 := by have := (x 2).isLt; dsimp at this; omega
      dsimp only [oneEvenToFun, oneEvenInvFun]
      split_ifs with hbad
      · exact congrArg Sum.inl (fin3_eq rfl rfl rfl)
      · exact absurd hx hbad
    · dsimp only [oneEvenToFun, oneEvenInvFun]
      split_ifs with hbad
      · exact absurd hbad (Nat.not_lt.mpr le_rfl)
      · exact congrArg Sum.inr (fin2_eq rfl rfl)
  right_inv := fun z ↦ by
    dsimp only [oneEvenInvFun]
    split_ifs with hz
    · exact fin3_eq rfl rfl rfl
    · have hz2 : (z 2).val = α 2 := by have := (z 2).isLt; omega
      exact fin3_eq rfl rfl hz2.symm
  map_rel_iff' := fun {s₁ s₂} ↦ by
    have inl_inr : ∀ (x : ∀ i : Fin 3, Fin (![α 0, α 1, α 2 - 1] i + 1))
        (y : ∀ i : Fin 2, Fin (![α 0, α 1] i + 1)),
        (gridGraph α).Adj (oneEvenToFun α h2pos (.inl x)) (oneEvenToFun α h2pos (.inr y)) ↔
          ∃ t k, uFn t k = x ∧ vFn t k = y := fun x y ↦ by
      rw [gridGraph_adj]; constructor
      · rintro ⟨i, hi, heq⟩
        have hi2 : i = 2 := by
          by_contra hne
          have h2v := congrArg Fin.val (heq 2 (Ne.symm hne))
          simp only [oneEvenToFun] at h2v
          have hx := (x 2).isLt; dsimp at hx; omega
        subst hi2
        have he0 : (x 0).val = (y 0).val := congrArg Fin.val (heq 0 (by decide))
        have he1 : (x 1).val = (y 1).val := congrArg Fin.val (heq 1 (by decide))
        rw [SimpleGraph.pathGraph_adj] at hi; dsimp [oneEvenToFun] at hi
        have hx := (x 2).isLt; dsimp at hx
        have hx2 : (x 2).val = α 2 - 1 := by omega
        obtain ⟨k, hk0, hk1⟩ := fin4_parities_a (x 0).val (x 1).val
        let p : Fin ((α 0 + 1) / 2) := ⟨(x 0).val / 2, by have := (x 0).isLt; dsimp at *; omega⟩
        let q : Fin ((α 1 + 1) / 2) := ⟨(x 1).val / 2, by have := (x 1).isLt; dsimp at *; omega⟩
        have hpv : p.val = (x 0).val / 2 := rfl
        have hqv : q.val = (x 1).val / 2 := rfl
        refine ⟨(p, q), k, fin3_eq ?_ ?_ ?_, fin2_eq ?_ ?_⟩
        · rw [(hu (p, q) k).1, hpv]; omega
        · rw [(hu (p, q) k).2.1, hqv]; omega
        · exact (hu (p, q) k).2.2.trans hx2.symm
        · rw [(hv (p, q) k).1, hpv]; omega
        · rw [(hv (p, q) k).2, hqv]; omega
      · rintro ⟨t, k, hxt, hyt⟩
        refine ⟨2, ?_, fun j hj ↦ Fin.ext ?_⟩
        · rw [SimpleGraph.pathGraph_adj]
          have h2eq : (x 2).val = α 2 - 1 := by rw [← hxt]; exact (hu t k).2.2
          simp [oneEvenToFun, h2eq]; omega
        · fin_cases j
          · have h0x := congrArg (fun z ↦ (z 0).val) hxt
            have h0y := congrArg (fun z ↦ (z 0).val) hyt
            dsimp [oneEvenToFun]; rw [← h0x, ← h0y, (hu t k).1, (hv t k).1]
          · have h1x := congrArg (fun z ↦ (z 1).val) hxt
            have h1y := congrArg (fun z ↦ (z 1).val) hyt
            dsimp [oneEvenToFun]; rw [← h1x, ← h1y, (hu t k).2.1, (hv t k).2]
          · exact (hj rfl).elim
    rcases s₁ with x₁ | y₁ <;> rcases s₂ with x₂ | y₂
    · rw [faceGluedGraph_adj_inl_inl, gridGraph_adj, gridGraph_adj]
      constructor <;>
        · rintro ⟨i, hi, heq⟩
          refine ⟨i, ?_, fun j hj ↦ Fin.ext ?_⟩
          · fin_cases i <;>
              · rw [SimpleGraph.pathGraph_adj] at hi ⊢; simpa [oneEvenToFun] using hi
          · have := congrArg Fin.val (heq j hj)
            fin_cases j <;> simpa [oneEvenToFun] using this
    · rw [faceGluedGraph_adj_inl_inr]; exact inl_inr x₁ y₂
    · rw [faceGluedGraph_adj_inr_inl, SimpleGraph.adj_comm (gridGraph α)]; exact inl_inr x₂ y₁
    · rw [faceGluedGraph_adj_inr_inr, gridGraph_adj, gridGraph_adj]
      constructor
      · rintro ⟨i, hi, heq⟩
        fin_cases i
        · refine ⟨0, hi, fun j hj ↦ Fin.ext ?_⟩
          fin_cases j <;> [exact (hj rfl).elim; exact congrArg Fin.val (heq 1 (by decide))]
        · refine ⟨1, hi, fun j hj ↦ Fin.ext ?_⟩
          fin_cases j <;> [exact congrArg Fin.val (heq 0 (by decide)); exact (hj rfl).elim]
        · rw [SimpleGraph.pathGraph_adj] at hi; dsimp [oneEvenToFun] at hi; omega
      · rintro ⟨i, hi, heq⟩
        fin_cases i
        · refine ⟨0, hi, fun j hj ↦ Fin.ext ?_⟩
          fin_cases j <;> [exact (hj rfl).elim; exact congrArg Fin.val (heq 1 (by decide)); rfl]
        · refine ⟨1, hi, fun j hj ↦ Fin.ext ?_⟩
          fin_cases j <;> [exact congrArg Fin.val (heq 0 (by decide)); exact (hj rfl).elim; rfl]

/-- Explicit rotation system on `gridGraph α` when `α 0`, `α 1` are odd and `α 2` is positive and
even, with rotation genus `(gridGraph ![α 0, α 1, α 2 - 1]).graphGenus + (α 0 + 1) * (α 1 + 1)
/ 4 - 1`, one outer face of degree `2 * α 0 + 2 * α 1`, and all other faces of degree `4`. -/
theorem exists_rotation_gridGraph_one_even_two_odd (α : Fin 3 → ℕ)
    (h0 : α 0 % 2 = 1) (h1 : α 1 % 2 = 1) (h2 : α 2 % 2 = 0) (h2pos : 1 ≤ α 2) :
    ∃ ρ : Equiv.Perm (gridGraph α).Dart,
      SimpleGraph.IsGraphRotation (gridGraph α) ρ ∧
      SimpleGraph.rotationGenus (gridGraph α) ρ =
        (gridGraph ![α 0, α 1, α 2 - 1]).graphGenus + (α 0 + 1) * (α 1 + 1) / 4 - 1 ∧
      ∃ f₀ : SimpleGraph.RotationFace (gridGraph α) ρ,
        SimpleGraph.rotationFaceDegree (gridGraph α) ρ f₀ = 2 * α 0 + 2 * α 1 ∧
        ∀ f ≠ f₀, SimpleGraph.rotationFaceDegree (gridGraph α) ρ f = 4 := by
  let β : Fin 3 → ℕ := ![α 0, α 1, α 2 - 1]
  have hodd : ∀ i : Fin 3, β i % 2 = 1 := fun i ↦ by
    fin_cases i <;> [exact h0; exact h1; (dsimp [β]; omega)]
  have h1pos : 1 ≤ α 1 := by omega
  let G₁ := gridGraph β; let ρ₁ := allOddCubeRotation β hodd
  let G₂ := gridGraph ![α 0, α 1]; let ρ₂ := rectGridPlanarRotation (α 0) (α 1)
  let φ₁ := rotationFacePerm G₁ ρ₁; let φ₂ := rotationFacePerm G₂ ρ₂
  let ι := Fin ((α 0 + 1) / 2) × Fin ((α 1 + 1) / 2)
  have hneι : Nonempty ι := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let a : ι → G₁.Dart := fun t ↦ allOddWall2Dart β hodd t.1 t.2
  let b : ι → G₂.Dart := fun t ↦
    φ₂ (rectGridInteriorDart (α 0) (α 1)
      ⟨2 * t.1.val, by have := t.1.isLt; omega⟩ ⟨2 * t.2.val, by have := t.2.isLt; omega⟩)
  have hu : ∀ (t : ι) (k : Fin 4),
      (((φ₁ ^ k.val) (a t)).fst 0).val = 2 * t.1.val + (if k = 0 ∨ k = 3 then 1 else 0) ∧
      (((φ₁ ^ k.val) (a t)).fst 1).val = 2 * t.2.val + (if k = 0 ∨ k = 1 then 0 else 1) ∧
      (((φ₁ ^ k.val) (a t)).fst 2).val = α 2 - 1 := fun t k ↦ by
    obtain ⟨hw0, hw1, hw2⟩ := rotationFacePerm_pow_allOddWall2Dart_fst β hodd t.1 t.2 k
    change _ = _ at hw0 hw1 hw2
    refine ⟨?_, ?_, hw2⟩ <;> [rw [hw0]; rw [hw1]] <;> split_ifs <;> omega
  have hv : ∀ (t : ι) (k : Fin 4),
      (((φ₂ ^ (-(k.val : ℤ))) (b t)).fst 0).val = 2 * t.1.val + (if k = 0 ∨ k = 3 then 1 else 0) ∧
      (((φ₂ ^ (-(k.val : ℤ))) (b t)).fst 1).val =
        2 * t.2.val + (if k = 0 ∨ k = 1 then 0 else 1) := fun t k ↦ by
    let p' : Fin (α 0) := ⟨2 * t.1.val, by have := t.1.isLt; omega⟩
    let q' : Fin (α 1) := ⟨2 * t.2.val, by have := t.2.isLt; omega⟩
    have h4 := rotationFacePerm_four_rectGridInteriorDart (α 0) (α 1) p' q'
    change (((φ₂ ^ (-(k.val : ℤ))) (φ₂ (rectGridInteriorDart (α 0) (α 1) p' q'))).fst 0).val = _
      ∧ _
    rw [perm_zpow_neg_mul_one φ₂ h4 k]
    obtain ⟨hp0, hp1⟩ := rotationFacePerm_pow_rectGridInteriorDart_fst (α 0) (α 1) p' q' (1 - k)
    change _ = _ at hp0 hp1
    rw [hp0, hp1, fin4_oneSub_ite0, fin4_oneSub_ite1]; dsimp only [p', q']
    split_ifs <;> omega
  have ha_inj : Function.Injective (fun t ↦ rotationFaceOf G₁ ρ₁ (a t)) :=
    rotationFaceOf_allOddWall2Dart_inj β hodd
  have hb_inj : Function.Injective (fun t ↦ rotationFaceOf G₂ ρ₂ (b t)) := by
    intro t₁ t₂ ht
    dsimp only [b] at ht
    rw [rotationFaceOf_facePerm, rotationFaceOf_facePerm] at ht
    have hpair := Prod.mk.inj (rotationFaceOf_rectGridInteriorDart_inj (α 0) (α 1) ht)
    have hp : 2 * t₁.1.val = 2 * t₂.1.val := congrArg Fin.val hpair.1
    have hq : 2 * t₁.2.val = 2 * t₂.2.val := congrArg Fin.val hpair.2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let d₂₀ := rectGridOuterDart (α 0) (α 1) h1pos
  have hd₂₀_ne : ∀ t, rotationFaceOf G₂ ρ₂ d₂₀ ≠ rotationFaceOf G₂ ρ₂ (b t) := fun t ↦ by
    dsimp only [b]; rw [rotationFaceOf_facePerm]
    exact rotationFaceOf_rectGridOuterDart_ne_interior (α 0) (α 1) h1pos _ _
  have hbridge_inj : Function.Injective (fun p : ι × Fin 4 ↦
      (((φ₁ ^ p.2.val) (a p.1)).fst, ((φ₂ ^ (-(p.2.val : ℤ))) (b p.1)).fst)) := by
    rintro ⟨t₁, k₁⟩ ⟨t₂, k₂⟩ heq
    have hfst := (Prod.mk.inj heq).1
    have h0' := congrArg (fun z : ∀ i : Fin 3, Fin (β i + 1) ↦ (z 0).val) hfst
    have h1' := congrArg (fun z : ∀ i : Fin 3, Fin (β i + 1) ↦ (z 1).val) hfst
    rw [(hu t₁ k₁).1, (hu t₂ k₂).1] at h0'
    rw [(hu t₁ k₁).2.1, (hu t₂ k₂).2.1] at h1'
    obtain ⟨hp, hq, hk⟩ := fin4_inj_a h0' h1'
    exact Prod.ext (Prod.ext (Fin.ext hp) (Fin.ext hq)) hk
  let iso := oneEvenIso α h2pos (fun t k ↦ ((φ₁ ^ k.val) (a t)).fst)
    (fun t k ↦ ((φ₂ ^ (-(k.val : ℤ))) (b t)).fst) hu hv h0 h1
  obtain ⟨ρ, hρ, hgen, f₀, hf₀, hfne⟩ := exists_rotation_faceGlued
    (connected_gridGraph β) (connected_gridGraph ![α 0, α 1]) (connected_gridGraph α)
    (isGraphRotation_allOddCubeRotation β hodd) (isGraphRotation_rectGridPlanarRotation (α 0) (α 1))
    (rotationGenus_rectGridPlanarRotation (α 0) (α 1) h1pos)
    (rotationFaceDegree_allOddCubeRotation β hodd) d₂₀ (2 * α 0 + 2 * α 1)
    (rotationFaceDegree_rectGridOuterDart (α 0) (α 1) h1pos)
    (fun f hf ↦ rotationFaceDegree_rectGridPlanarRotation_ne_outer (α 0) (α 1) h1pos hf)
    a b ha_inj hb_inj hd₂₀_ne hbridge_inj iso
  have hcard : Fintype.card ι = (α 0 + 1) * (α 1 + 1) / 4 := by
    simp only [ι, Fintype.card_prod, Fintype.card_fin]
    set q0 := (α 0 + 1) / 2; set q1 := (α 1 + 1) / 2
    have hq0 : α 0 + 1 = 2 * q0 := by omega
    have hq1 : α 1 + 1 = 2 * q1 := by omega
    rw [hq0, hq1, show 2 * q0 * (2 * q1) = 4 * (q0 * q1) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  rw [rotationGenus_allOddCubeRotation_eq, hcard] at hgen
  exact ⟨ρ, hρ, hgen, f₀, hf₀, hfne⟩

/-- Genus upper bound for `gridGraph α` when `α 0`, `α 1` are odd and `α 2` is positive and
even. -/
theorem graphGenus_gridGraph_le_one_even_two_odd (α : Fin 3 → ℕ)
    (h0 : α 0 % 2 = 1) (h1 : α 1 % 2 = 1) (h2 : α 2 % 2 = 0) (h2pos : 1 ≤ α 2) :
    (gridGraph α).graphGenus ≤
      (gridGraph ![α 0, α 1, α 2 - 1]).graphGenus + (α 0 + 1) * (α 1 + 1) / 4 - 1 := by
  obtain ⟨ρ, hρ, hgen, _⟩ := exists_rotation_gridGraph_one_even_two_odd α h0 h1 h2 h2pos
  exact hgen ▸ graphGenus_le_rotationGenus hρ

end OneEvenTwoOdd

/-! ### 3. Case 2: Two Even and One Odd Parameters -/

section TwoEvenOneOdd

private def twoEvenToFun (α : Fin 3 → ℕ) (_h1pos : 1 ≤ α 1) (_h2pos : 1 ≤ α 2) :
    (∀ i : Fin 3, Fin (![α 0, α 1 - 1, α 2 - 1] i + 1)) ⊕
        (∀ i : Fin 2, Fin (![α 0, α 1 + α 2] i + 1)) →
      ∀ i : Fin 3, Fin (α i + 1)
  | .inl x => fun
    | 0 => x 0
    | 1 => ⟨(x 1).val, by have := (x 1).isLt; dsimp at this; omega⟩
    | 2 => ⟨(x 2).val, by have := (x 2).isLt; dsimp at this; omega⟩
  | .inr y => fun
    | 0 => y 0
    | 1 => ⟨if (y 1).val ≤ α 1 then (y 1).val else α 1, by split_ifs <;> omega⟩
    | 2 => ⟨if (y 1).val ≤ α 1 then α 2 else α 1 + α 2 - (y 1).val, by
        have := (y 1).isLt; dsimp at this; split_ifs <;> omega⟩

private def twoEvenInvFun (α : Fin 3 → ℕ) (_h1pos : 1 ≤ α 1) (_h2pos : 1 ≤ α 2)
    (z : ∀ i : Fin 3, Fin (α i + 1)) :
    (∀ i : Fin 3, Fin (![α 0, α 1 - 1, α 2 - 1] i + 1)) ⊕
      (∀ i : Fin 2, Fin (![α 0, α 1 + α 2] i + 1)) :=
  if hz : (z 1).val < α 1 ∧ (z 2).val < α 2 then
    .inl fun | 0 => z 0 | 1 => ⟨(z 1).val, by dsimp; omega⟩ | 2 => ⟨(z 2).val, by dsimp; omega⟩
  else
    .inr fun
      | 0 => z 0
      | 1 => ⟨if (z 2).val = α 2 then (z 1).val else α 1 + α 2 - (z 2).val, by
          have := (z 1).isLt; have := (z 2).isLt; dsimp; split_ifs <;> omega⟩

private structure TwoEvenMaps (α : Fin 3 → ℕ) where
  uFn : (Fin ((α 0 + 1) / 2) × Fin (α 2 / 2)) ⊕ (Fin ((α 0 + 1) / 2) × Fin (α 1 / 2)) →
    Fin 4 → (∀ i : Fin 3, Fin (![α 0, α 1 - 1, α 2 - 1] i + 1))
  vFn : (Fin ((α 0 + 1) / 2) × Fin (α 2 / 2)) ⊕ (Fin ((α 0 + 1) / 2) × Fin (α 1 / 2)) →
    Fin 4 → (∀ i : Fin 2, Fin (![α 0, α 1 + α 2] i + 1))
  hu_inl : ∀ p r k, (uFn (.inl (p, r)) k 0).val = 2 * p.val + (if k = 0 ∨ k = 1 then 0 else 1) ∧
    (uFn (.inl (p, r)) k 1).val = α 1 - 1 ∧
    (uFn (.inl (p, r)) k 2).val = 2 * r.val + (if k = 0 ∨ k = 3 then 1 else 0)
  hu_inr : ∀ p q k, (uFn (.inr (p, q)) k 0).val = 2 * p.val + (if k = 0 ∨ k = 3 then 1 else 0) ∧
    (uFn (.inr (p, q)) k 1).val = 2 * q.val + (if k = 0 ∨ k = 1 then 0 else 1) ∧
    (uFn (.inr (p, q)) k 2).val = α 2 - 1
  hv_inl : ∀ p r k, (vFn (.inl (p, r)) k 0).val = 2 * p.val + (if k = 0 ∨ k = 1 then 0 else 1) ∧
    (vFn (.inl (p, r)) k 1).val = α 1 + α 2 - (2 * r.val + (if k = 0 ∨ k = 3 then 1 else 0))
  hv_inr : ∀ p q k, (vFn (.inr (p, q)) k 0).val = 2 * p.val + (if k = 0 ∨ k = 3 then 1 else 0) ∧
    (vFn (.inr (p, q)) k 1).val = 2 * q.val + (if k = 0 ∨ k = 1 then 0 else 1)

private lemma twoEvenIso_inl_inr (α : Fin 3 → ℕ) (h1pos : 1 ≤ α 1) (h2pos : 1 ≤ α 2)
    (h0 : α 0 % 2 = 1) (h1 : α 1 % 2 = 0) (h2 : α 2 % 2 = 0) (M : TwoEvenMaps α)
    (x : ∀ i : Fin 3, Fin (![α 0, α 1 - 1, α 2 - 1] i + 1))
    (y : ∀ i : Fin 2, Fin (![α 0, α 1 + α 2] i + 1)) :
    (gridGraph α).Adj (twoEvenToFun α h1pos h2pos (.inl x)) (twoEvenToFun α h1pos h2pos (.inr y)) ↔
      ∃ t k, M.uFn t k = x ∧ M.vFn t k = y := by
  rw [gridGraph_adj]; constructor
  · rintro ⟨i, hi, heq⟩
    rw [SimpleGraph.pathGraph_adj] at hi
    have hx0 := (x 0).isLt; have hx1 := (x 1).isLt; have hx2 := (x 2).isLt
    have hy1 := (y 1).isLt
    change (x 0).val < α 0 + 1 at hx0
    change (x 1).val < (α 1 - 1) + 1 at hx1
    change (x 2).val < (α 2 - 1) + 1 at hx2
    change (y 1).val < (α 1 + α 2) + 1 at hy1
    fin_cases i
    · have h1' := congrArg Fin.val (heq 1 (by decide))
      have h2' := congrArg Fin.val (heq 2 (by decide))
      dsimp [twoEvenToFun] at h1' h2'; split_ifs at h1' h2' <;> omega
    · have h0' := congrArg Fin.val (heq 0 (by decide))
      have h2' := congrArg Fin.val (heq 2 (by decide))
      dsimp [twoEvenToFun] at hi h0' h2'
      split_ifs at hi h2' with hy_le
      · omega
      · have hx1eq : (x 1).val = α 1 - 1 := by omega
        have hy1eq : (y 1).val = α 1 + α 2 - (x 2).val := by omega
        obtain ⟨k, hk0, hk2⟩ := fin4_parities_b (x 0).val (x 2).val
        let p : Fin ((α 0 + 1) / 2) := ⟨(x 0).val / 2, by omega⟩
        let r : Fin (α 2 / 2) := ⟨(x 2).val / 2, by omega⟩
        have hpv : p.val = (x 0).val / 2 := rfl
        have hrv : r.val = (x 2).val / 2 := rfl
        refine ⟨.inl (p, r), k, fin3_eq ?_ ?_ ?_, fin2_eq ?_ ?_⟩
        · rw [(M.hu_inl p r k).1, hpv]; omega
        · exact (M.hu_inl p r k).2.1.trans hx1eq.symm
        · rw [(M.hu_inl p r k).2.2, hrv]; omega
        · rw [(M.hv_inl p r k).1, hpv]; omega
        · rw [(M.hv_inl p r k).2, hrv]; omega
    · have h0' := congrArg Fin.val (heq 0 (by decide))
      have h1' := congrArg Fin.val (heq 1 (by decide))
      dsimp [twoEvenToFun] at hi h0' h1'
      split_ifs at hi h1' with hy_le
      · have hx2eq : (x 2).val = α 2 - 1 := by omega
        have hy1eq : (y 1).val = (x 1).val := by omega
        obtain ⟨k, hk0, hk1⟩ := fin4_parities_a (x 0).val (x 1).val
        let p : Fin ((α 0 + 1) / 2) := ⟨(x 0).val / 2, by omega⟩
        let q : Fin (α 1 / 2) := ⟨(x 1).val / 2, by omega⟩
        have hpv : p.val = (x 0).val / 2 := rfl
        have hqv : q.val = (x 1).val / 2 := rfl
        refine ⟨.inr (p, q), k, fin3_eq ?_ ?_ ?_, fin2_eq ?_ ?_⟩
        · rw [(M.hu_inr p q k).1, hpv]; omega
        · rw [(M.hu_inr p q k).2.1, hqv]; omega
        · exact (M.hu_inr p q k).2.2.trans hx2eq.symm
        · rw [(M.hv_inr p q k).1, hpv]; omega
        · rw [(M.hv_inr p q k).2, hqv]; omega
      · omega
  · rintro ⟨(⟨p, r⟩ | ⟨p, q⟩), k, hxt, hyt⟩
    · have hr := r.isLt
      have hbd : 2 * r.val + (if k = 0 ∨ k = 3 then 1 else 0) < α 2 := by split_ifs <;> omega
      have h1y : (y 1).val = α 1 + α 2 - (2 * r.val + (if k = 0 ∨ k = 3 then 1 else 0)) := by
        rw [← hyt]; exact (M.hv_inl p r k).2
      have hnotle : ¬ (y 1).val ≤ α 1 := by omega
      refine ⟨1, ?_, fun j hj ↦ Fin.ext ?_⟩
      · rw [SimpleGraph.pathGraph_adj]
        have h1x : (x 1).val = α 1 - 1 := by rw [← hxt]; exact (M.hu_inl p r k).2.1
        simp [twoEvenToFun, h1x, hnotle]; omega
      · fin_cases j
        · have h0x := congrArg (fun z ↦ (z 0).val) hxt
          have h0y := congrArg (fun z ↦ (z 0).val) hyt
          dsimp [twoEvenToFun]; rw [← h0x, ← h0y, (M.hu_inl p r k).1, (M.hv_inl p r k).1]
        · exact (hj rfl).elim
        · have h2x := congrArg (fun z ↦ (z 2).val) hxt
          have h1y' := congrArg (fun z ↦ (z 1).val) hyt
          dsimp [twoEvenToFun]
          rw [ite_eq_right (fun h ↦ absurd h hnotle), ← h2x, ← h1y', (M.hu_inl p r k).2.2,
            (M.hv_inl p r k).2]
          omega
    · have hq := q.isLt
      have hbd : 2 * q.val + (if k = 0 ∨ k = 1 then 0 else 1) < α 1 := by split_ifs <;> omega
      have h1y : (y 1).val = 2 * q.val + (if k = 0 ∨ k = 1 then 0 else 1) := by
        rw [← hyt]; exact (M.hv_inr p q k).2
      have hle : (y 1).val ≤ α 1 := by omega
      refine ⟨2, ?_, fun j hj ↦ Fin.ext ?_⟩
      · rw [SimpleGraph.pathGraph_adj]
        have h2x : (x 2).val = α 2 - 1 := by rw [← hxt]; exact (M.hu_inr p q k).2.2
        simp [twoEvenToFun, h2x, hle]; omega
      · fin_cases j
        · have h0x := congrArg (fun z ↦ (z 0).val) hxt
          have h0y := congrArg (fun z ↦ (z 0).val) hyt
          dsimp [twoEvenToFun]; rw [← h0x, ← h0y, (M.hu_inr p q k).1, (M.hv_inr p q k).1]
        · have h1x := congrArg (fun z ↦ (z 1).val) hxt
          have h1y' := congrArg (fun z ↦ (z 1).val) hyt
          dsimp [twoEvenToFun]
          split_ifs with hle'
          · have h1x' : (x 1).val = 2 * q.val + (if k = 0 ∨ k = 1 then 0 else 1) := by
              rw [← hxt]; exact (M.hu_inr p q k).2.1
            rw [h1x', ← h1y', (M.hv_inr p q k).2]
          · exact absurd hle hle'
        · exact (hj rfl).elim

private def twoEvenIso (α : Fin 3 → ℕ) (h1pos : 1 ≤ α 1) (h2pos : 1 ≤ α 2)
    (h0 : α 0 % 2 = 1) (h1 : α 1 % 2 = 0) (h2 : α 2 % 2 = 0) (M : TwoEvenMaps α) :
    faceGluedGraph (gridGraph ![α 0, α 1 - 1, α 2 - 1]) (gridGraph ![α 0, α 1 + α 2])
      M.uFn M.vFn ≃g gridGraph α where
  toFun := twoEvenToFun α h1pos h2pos
  invFun := twoEvenInvFun α h1pos h2pos
  left_inv := fun s ↦ by
    rcases s with x | y
    · have hlt1 : (x 1).val < α 1 := by have := (x 1).isLt; dsimp at this; omega
      have hlt2 : (x 2).val < α 2 := by have := (x 2).isLt; dsimp at this; omega
      have hlt12 : (x 1).val < α 1 ∧ (x 2).val < α 2 := ⟨hlt1, hlt2⟩
      dsimp only [twoEvenToFun, twoEvenInvFun]
      simp only [hlt12]
      exact congrArg Sum.inl (fin3_eq rfl rfl rfl)
    · by_cases hy : (y 1).val ≤ α 1
      · have hnot : ¬ ((if (y 1).val ≤ α 1 then (y 1).val else α 1) < α 1 ∧
            (if (y 1).val ≤ α 1 then α 2 else α 1 + α 2 - (y 1).val) < α 2) := by simp [hy]
        dsimp only [twoEvenToFun, twoEvenInvFun]
        simp only [hnot]
        exact congrArg Sum.inr (fin2_eq rfl (by dsimp; simp [hy]))
      · have hy1 := (y 1).isLt; change (y 1).val < α 1 + α 2 + 1 at hy1
        have hnot : ¬ ((if (y 1).val ≤ α 1 then (y 1).val else α 1) < α 1 ∧
            (if (y 1).val ≤ α 1 then α 2 else α 1 + α 2 - (y 1).val) < α 2) := by simp [hy]
        dsimp only [twoEvenToFun, twoEvenInvFun]
        simp only [hnot]
        refine congrArg Sum.inr (fin2_eq rfl ?_)
        dsimp; split_ifs <;> omega
  right_inv := fun z ↦ by
    by_cases hlt : (z 1).val < α 1 ∧ (z 2).val < α 2
    · simp only [twoEvenInvFun, hlt]
      exact fin3_eq rfl rfl rfl
    · simp only [twoEvenInvFun, hlt]
      have hz1 := (z 1).isLt; have hz2 := (z 2).isLt
      by_cases h2eq : (z 2).val = α 2
      · have hle : (z 1).val ≤ α 1 := by omega
        exact fin3_eq rfl (by dsimp [twoEvenToFun]; split_ifs <;> omega)
          (by dsimp [twoEvenToFun]; split_ifs <;> omega)
      · have h1eq : (z 1).val = α 1 := by omega
        exact fin3_eq rfl (by dsimp [twoEvenToFun]; split_ifs <;> omega)
          (by dsimp [twoEvenToFun]; split_ifs <;> omega)
  map_rel_iff' := fun {s₁ s₂} ↦ by
    rcases s₁ with x₁ | y₁ <;> rcases s₂ with x₂ | y₂
    · rw [faceGluedGraph_adj_inl_inl, gridGraph_adj, gridGraph_adj]
      constructor <;>
        · rintro ⟨i, hi, heq⟩
          refine ⟨i, ?_, fun j hj ↦ Fin.ext ?_⟩
          · fin_cases i <;>
              · rw [SimpleGraph.pathGraph_adj] at hi ⊢; simpa [twoEvenToFun] using hi
          · have := congrArg Fin.val (heq j hj)
            fin_cases j <;> simpa [twoEvenToFun] using this
    · rw [faceGluedGraph_adj_inl_inr]
      exact twoEvenIso_inl_inr α h1pos h2pos h0 h1 h2 M x₁ y₂
    · rw [faceGluedGraph_adj_inr_inl, SimpleGraph.adj_comm (gridGraph α)]
      exact twoEvenIso_inl_inr α h1pos h2pos h0 h1 h2 M x₂ y₁
    · rw [faceGluedGraph_adj_inr_inr, gridGraph_adj, gridGraph_adj]
      have h12 := (y₁ 1).isLt; have h22 := (y₂ 1).isLt
      change (y₁ 1).val < α 1 + α 2 + 1 at h12
      change (y₂ 1).val < α 1 + α 2 + 1 at h22
      constructor
      · rintro ⟨i, hi, heq⟩
        rcases fin3_cases i with rfl | rfl | rfl
        · rw [SimpleGraph.pathGraph_adj] at hi; dsimp [twoEvenToFun] at hi
          refine ⟨0, ?_, fun j hj ↦ Fin.ext ?_⟩
          · rw [SimpleGraph.pathGraph_adj]; exact hi
          · have h1' := congrArg Fin.val (heq 1 (by decide))
            have h2' := congrArg Fin.val (heq 2 (by decide))
            dsimp [twoEvenToFun] at h1' h2'
            rcases fin2_cases j with rfl | rfl
            · exact (hj rfl).elim
            · split_ifs at h1' h2' <;> omega
        · have h0' := congrArg Fin.val (heq 0 (by decide))
          have h2' := congrArg Fin.val (heq 2 (by decide))
          rw [SimpleGraph.pathGraph_adj] at hi; dsimp [twoEvenToFun] at hi h0' h2'
          refine ⟨1, ?_, fun j hj ↦ Fin.ext ?_⟩
          · rw [SimpleGraph.pathGraph_adj]; split_ifs at hi h2' <;> omega
          · rcases fin2_cases j with rfl | rfl
            · exact h0'
            · exact (hj rfl).elim
        · have h0' := congrArg Fin.val (heq 0 (by decide))
          have h1' := congrArg Fin.val (heq 1 (by decide))
          rw [SimpleGraph.pathGraph_adj] at hi; dsimp [twoEvenToFun] at hi h0' h1'
          refine ⟨1, ?_, fun j hj ↦ Fin.ext ?_⟩
          · rw [SimpleGraph.pathGraph_adj]; split_ifs at hi h1' <;> omega
          · rcases fin2_cases j with rfl | rfl
            · exact h0'
            · exact (hj rfl).elim
      · rintro ⟨i, hi, heq⟩
        rw [SimpleGraph.pathGraph_adj] at hi
        rcases fin2_cases i with rfl | rfl
        · refine ⟨0, ?_, fun j hj ↦ Fin.ext ?_⟩
          · rw [SimpleGraph.pathGraph_adj]; exact hi
          · have h1' := congrArg Fin.val (heq 1 (by decide))
            rcases fin3_cases j with rfl | rfl | rfl
            · exact (hj rfl).elim
            · dsimp [twoEvenToFun]; rw [h1']
            · dsimp [twoEvenToFun]; rw [h1']
        · have h0' := congrArg Fin.val (heq 0 (by decide))
          rcases hi with hstep | hstep
          · by_cases hy : (y₁ 1).val < α 1
            · refine ⟨1, ?_, fun j hj ↦ Fin.ext ?_⟩
              · rw [SimpleGraph.pathGraph_adj]; dsimp [twoEvenToFun]; split_ifs <;> omega
              · rcases fin3_cases j with rfl | rfl | rfl
                · exact h0'
                · exact (hj rfl).elim
                · dsimp [twoEvenToFun]; split_ifs <;> omega
            · refine ⟨2, ?_, fun j hj ↦ Fin.ext ?_⟩
              · rw [SimpleGraph.pathGraph_adj]; dsimp [twoEvenToFun]; split_ifs <;> omega
              · rcases fin3_cases j with rfl | rfl | rfl
                · exact h0'
                · dsimp [twoEvenToFun]; split_ifs <;> omega
                · exact (hj rfl).elim
          · by_cases hy : (y₂ 1).val < α 1
            · refine ⟨1, ?_, fun j hj ↦ Fin.ext ?_⟩
              · rw [SimpleGraph.pathGraph_adj]; dsimp [twoEvenToFun]; split_ifs <;> omega
              · rcases fin3_cases j with rfl | rfl | rfl
                · exact h0'
                · exact (hj rfl).elim
                · dsimp [twoEvenToFun]; split_ifs <;> omega
            · refine ⟨2, ?_, fun j hj ↦ Fin.ext ?_⟩
              · rw [SimpleGraph.pathGraph_adj]; dsimp [twoEvenToFun]; split_ifs <;> omega
              · rcases fin3_cases j with rfl | rfl | rfl
                · exact h0'
                · dsimp [twoEvenToFun]; split_ifs <;> omega
                · exact (hj rfl).elim

/-- Explicit rotation system on `gridGraph α` when `α 0` is odd and `α 1`, `α 2` are positive and
even, with rotation genus `(gridGraph ![α 0, α 1 - 1, α 2 - 1]).graphGenus + (α 0 + 1) *
(α 1 + α 2) / 4 - 1`, one outer face of degree `2 * α 0 + 2 * α 1 + 2 * α 2`, and all other faces
of degree `4`. -/
theorem exists_rotation_gridGraph_two_even_one_odd (α : Fin 3 → ℕ)
    (h0 : α 0 % 2 = 1) (h1 : α 1 % 2 = 0) (h2 : α 2 % 2 = 0)
    (h1pos : 1 ≤ α 1) (h2pos : 1 ≤ α 2) :
    ∃ ρ : Equiv.Perm (gridGraph α).Dart,
      SimpleGraph.IsGraphRotation (gridGraph α) ρ ∧
      SimpleGraph.rotationGenus (gridGraph α) ρ =
        (gridGraph ![α 0, α 1 - 1, α 2 - 1]).graphGenus + (α 0 + 1) * (α 1 + α 2) / 4 - 1 ∧
      ∃ f₀ : SimpleGraph.RotationFace (gridGraph α) ρ,
        SimpleGraph.rotationFaceDegree (gridGraph α) ρ f₀ = 2 * α 0 + 2 * α 1 + 2 * α 2 ∧
        ∀ f ≠ f₀, SimpleGraph.rotationFaceDegree (gridGraph α) ρ f = 4 := by
  let β : Fin 3 → ℕ := ![α 0, α 1 - 1, α 2 - 1]
  have hodd : ∀ i : Fin 3, β i % 2 = 1 := fun i ↦ by
    fin_cases i <;> [exact h0; (dsimp [β]; omega); (dsimp [β]; omega)]
  let G₁ := gridGraph β; let ρ₁ := allOddCubeRotation β hodd
  let G₂ := gridGraph ![α 0, α 1 + α 2]; let ρ₂ := rectGridPlanarRotation (α 0) (α 1 + α 2)
  let φ₁ := rotationFacePerm G₁ ρ₁; let φ₂ := rotationFacePerm G₂ ρ₂
  let ι := (Fin ((α 0 + 1) / 2) × Fin (α 2 / 2)) ⊕ (Fin ((α 0 + 1) / 2) × Fin (α 1 / 2))
  have hneι : Nonempty ι := ⟨.inl (⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  let b1Base (p : Fin ((α 0 + 1) / 2)) (r : Fin (α 2 / 2)) : G₂.Dart :=
    rectGridInteriorDart (α 0) (α 1 + α 2)
      ⟨2 * p.val, by have := p.isLt; omega⟩
      ⟨α 1 + α 2 - 2 * r.val - 1, by have := r.isLt; omega⟩
  let b2Base (p : Fin ((α 0 + 1) / 2)) (q : Fin (α 1 / 2)) : G₂.Dart :=
    rectGridInteriorDart (α 0) (α 1 + α 2)
      ⟨2 * p.val, by have := p.isLt; omega⟩ ⟨2 * q.val, by have := q.isLt; omega⟩
  let a : ι → G₁.Dart
    | .inl (p, r) => allOddWall1Dart β hodd
        ⟨p.val, by have := p.isLt; dsimp [β]; omega⟩
        ⟨r.val, by have := r.isLt; dsimp [β]; omega⟩
    | .inr (p, q) => allOddWall2Dart β hodd
        ⟨p.val, by have := p.isLt; dsimp [β]; omega⟩
        ⟨q.val, by have := q.isLt; dsimp [β]; omega⟩
  let b : ι → G₂.Dart | .inl (p, r) => b1Base p r | .inr (p, q) => φ₂ (b2Base p q)
  have hu_inl : ∀ p r (k : Fin 4),
      (((φ₁ ^ k.val) (a (.inl (p, r)))).fst 0).val = 2 * p.val + (if k = 0 ∨ k = 1 then 0 else 1) ∧
      (((φ₁ ^ k.val) (a (.inl (p, r)))).fst 1).val = α 1 - 1 ∧
      (((φ₁ ^ k.val) (a (.inl (p, r)))).fst 2).val =
        2 * r.val + (if k = 0 ∨ k = 3 then 1 else 0) := fun p r k ↦ by
    obtain ⟨hw0, hw1, hw2⟩ := rotationFacePerm_pow_allOddWall1Dart_fst β hodd
      ⟨p.val, by have := p.isLt; dsimp [β]; omega⟩
      ⟨r.val, by have := r.isLt; dsimp [β]; omega⟩ k
    change _ = _ at hw0 hw1 hw2
    dsimp only at hw0 hw2
    refine ⟨?_, hw1, ?_⟩ <;> [rw [hw0]; rw [hw2]] <;> split_ifs <;> omega
  have hu_inr : ∀ p q (k : Fin 4),
      (((φ₁ ^ k.val) (a (.inr (p, q)))).fst 0).val = 2 * p.val + (if k = 0 ∨ k = 3 then 1 else 0) ∧
      (((φ₁ ^ k.val) (a (.inr (p, q)))).fst 1).val = 2 * q.val + (if k = 0 ∨ k = 1 then 0 else 1) ∧
      (((φ₁ ^ k.val) (a (.inr (p, q)))).fst 2).val = α 2 - 1 := fun p q k ↦ by
    obtain ⟨hw0, hw1, hw2⟩ := rotationFacePerm_pow_allOddWall2Dart_fst β hodd
      ⟨p.val, by have := p.isLt; dsimp [β]; omega⟩
      ⟨q.val, by have := q.isLt; dsimp [β]; omega⟩ k
    change _ = _ at hw0 hw1 hw2
    dsimp only at hw0 hw1
    refine ⟨?_, ?_, hw2⟩ <;> [rw [hw0]; rw [hw1]] <;> split_ifs <;> omega
  have hv_inl : ∀ p r (k : Fin 4),
      (((φ₂ ^ (-(k.val : ℤ))) (b (.inl (p, r)))).fst 0).val =
        2 * p.val + (if k = 0 ∨ k = 1 then 0 else 1) ∧
      (((φ₂ ^ (-(k.val : ℤ))) (b (.inl (p, r)))).fst 1).val =
        α 1 + α 2 - (2 * r.val + (if k = 0 ∨ k = 3 then 1 else 0)) := fun p r k ↦ by
    let p' : Fin (α 0) := ⟨2 * p.val, by have := p.isLt; omega⟩
    let q' : Fin (α 1 + α 2) := ⟨α 1 + α 2 - 2 * r.val - 1, by have := r.isLt; omega⟩
    have h4 := rotationFacePerm_four_rectGridInteriorDart (α 0) (α 1 + α 2) p' q'
    change (((φ₂ ^ (-(k.val : ℤ))) (rectGridInteriorDart (α 0) (α 1 + α 2) p' q')).fst 0).val = _
      ∧ _
    rw [perm_zpow_neg_eq φ₂ h4 k]
    obtain ⟨hp0, hp1⟩ := rotationFacePerm_pow_rectGridInteriorDart_fst (α 0) (α 1 + α 2) p' q' (-k)
    change _ = _ at hp0 hp1
    rw [hp0, hp1, fin4_neg_ite0, fin4_neg_ite1]; dsimp only [p', q']
    have := r.isLt; split_ifs <;> omega
  have hv_inr : ∀ p q (k : Fin 4),
      (((φ₂ ^ (-(k.val : ℤ))) (b (.inr (p, q)))).fst 0).val =
        2 * p.val + (if k = 0 ∨ k = 3 then 1 else 0) ∧
      (((φ₂ ^ (-(k.val : ℤ))) (b (.inr (p, q)))).fst 1).val =
        2 * q.val + (if k = 0 ∨ k = 1 then 0 else 1) := fun p q k ↦ by
    let p' : Fin (α 0) := ⟨2 * p.val, by have := p.isLt; omega⟩
    let q' : Fin (α 1 + α 2) := ⟨2 * q.val, by have := q.isLt; omega⟩
    have h4 := rotationFacePerm_four_rectGridInteriorDart (α 0) (α 1 + α 2) p' q'
    change (((φ₂ ^ (-(k.val : ℤ))) (φ₂ (rectGridInteriorDart (α 0) (α 1 + α 2) p' q'))).fst 0).val
      = _ ∧ _
    rw [perm_zpow_neg_mul_one φ₂ h4 k]
    obtain ⟨hp0, hp1⟩ :=
      rotationFacePerm_pow_rectGridInteriorDart_fst (α 0) (α 1 + α 2) p' q' (1 - k)
    change _ = _ at hp0 hp1
    rw [hp0, hp1, fin4_oneSub_ite0, fin4_oneSub_ite1]; dsimp only [p', q']
    split_ifs <;> omega
  have ha_inj : Function.Injective (fun t ↦ rotationFaceOf G₁ ρ₁ (a t)) := by
    rintro (⟨p₁, r₁⟩ | ⟨p₁, q₁⟩) (⟨p₂, r₂⟩ | ⟨p₂, q₂⟩) ht
    · have hp := Prod.mk.inj (rotationFaceOf_allOddWall1Dart_inj β hodd ht)
      have h0' := congrArg Fin.val hp.1
      have h2' := congrArg Fin.val hp.2
      dsimp only at h0' h2'
      exact congrArg Sum.inl (Prod.ext (Fin.ext h0') (Fin.ext h2'))
    · exact absurd ht (rotationFaceOf_allOddWall1Dart_ne_wall2 β hodd _ _ _ _)
    · exact absurd ht.symm (rotationFaceOf_allOddWall1Dart_ne_wall2 β hodd _ _ _ _)
    · have hp := Prod.mk.inj (rotationFaceOf_allOddWall2Dart_inj β hodd ht)
      have h0' := congrArg Fin.val hp.1
      have h1' := congrArg Fin.val hp.2
      dsimp only at h0' h1'
      exact congrArg Sum.inr (Prod.ext (Fin.ext h0') (Fin.ext h1'))
  have hb_inj : Function.Injective (fun t ↦ rotationFaceOf G₂ ρ₂ (b t)) := by
    rintro (⟨p₁, r₁⟩ | ⟨p₁, q₁⟩) (⟨p₂, r₂⟩ | ⟨p₂, q₂⟩) ht
    · dsimp only [b, b1Base] at ht
      have hp := Prod.mk.inj (rotationFaceOf_rectGridInteriorDart_inj (α 0) (α 1 + α 2) ht)
      have h0' : 2 * p₁.val = 2 * p₂.val := congrArg Fin.val hp.1
      have h1' : α 1 + α 2 - 2 * r₁.val - 1 = α 1 + α 2 - 2 * r₂.val - 1 := congrArg Fin.val hp.2
      have := r₁.isLt; have := r₂.isLt
      exact congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
    · dsimp only [b, b1Base, b2Base] at ht; rw [rotationFaceOf_facePerm] at ht
      have hp := Prod.mk.inj (rotationFaceOf_rectGridInteriorDart_inj (α 0) (α 1 + α 2) ht)
      have h1' : α 1 + α 2 - 2 * r₁.val - 1 = 2 * q₂.val := congrArg Fin.val hp.2
      have := r₁.isLt; have := q₂.isLt; omega
    · dsimp only [b, b1Base, b2Base] at ht; rw [rotationFaceOf_facePerm] at ht
      have hp := Prod.mk.inj (rotationFaceOf_rectGridInteriorDart_inj (α 0) (α 1 + α 2) ht)
      have h1' : 2 * q₁.val = α 1 + α 2 - 2 * r₂.val - 1 := congrArg Fin.val hp.2
      have := q₁.isLt; have := r₂.isLt; omega
    · dsimp only [b, b2Base] at ht; rw [rotationFaceOf_facePerm, rotationFaceOf_facePerm] at ht
      have hp := Prod.mk.inj (rotationFaceOf_rectGridInteriorDart_inj (α 0) (α 1 + α 2) ht)
      have h0' : 2 * p₁.val = 2 * p₂.val := congrArg Fin.val hp.1
      have h1' : 2 * q₁.val = 2 * q₂.val := congrArg Fin.val hp.2
      exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  let d₂₀ := rectGridOuterDart (α 0) (α 1 + α 2) (by omega)
  have hd₂₀_ne : ∀ t, rotationFaceOf G₂ ρ₂ d₂₀ ≠ rotationFaceOf G₂ ρ₂ (b t) := by
    rintro (⟨p, r⟩ | ⟨p, q⟩)
    · exact rotationFaceOf_rectGridOuterDart_ne_interior (α 0) (α 1 + α 2) _ _ _
    · dsimp only [b, b2Base]; rw [rotationFaceOf_facePerm]
      exact rotationFaceOf_rectGridOuterDart_ne_interior (α 0) (α 1 + α 2) _ _ _
  have hbridge_inj : Function.Injective (fun p : ι × Fin 4 ↦
      (((φ₁ ^ p.2.val) (a p.1)).fst, ((φ₂ ^ (-(p.2.val : ℤ))) (b p.1)).fst)) := by
    rintro ⟨⟨p₁, r₁⟩ | ⟨p₁, q₁⟩, k₁⟩ ⟨⟨p₂, r₂⟩ | ⟨p₂, q₂⟩, k₂⟩ heq
    · have hsnd := (Prod.mk.inj heq).2
      have h0' := congrArg (fun z : ∀ i : Fin 2, Fin (![α 0, α 1 + α 2] i + 1) ↦ (z 0).val) hsnd
      have h1' := congrArg (fun z : ∀ i : Fin 2, Fin (![α 0, α 1 + α 2] i + 1) ↦ (z 1).val) hsnd
      rw [(hv_inl p₁ r₁ k₁).1, (hv_inl p₂ r₂ k₂).1] at h0'
      rw [(hv_inl p₁ r₁ k₁).2, (hv_inl p₂ r₂ k₂).2] at h1'
      have := r₁.isLt; have := r₂.isLt
      have h1'' : 2 * r₁.val + (if k₁ = 0 ∨ k₁ = 3 then 1 else 0) =
          2 * r₂.val + (if k₂ = 0 ∨ k₂ = 3 then 1 else 0) := by split_ifs at h1' ⊢ <;> omega
      obtain ⟨hp, hr, hk⟩ := fin4_inj_b h0' h1''
      exact Prod.ext (congrArg Sum.inl (Prod.ext (Fin.ext hp) (Fin.ext hr))) hk
    · have h1' := congrArg (fun z : ∀ i : Fin 2, Fin (![α 0, α 1 + α 2] i + 1) ↦ (z 1).val)
        (Prod.mk.inj heq).2
      rw [(hv_inl p₁ r₁ k₁).2, (hv_inr p₂ q₂ k₂).2] at h1'
      have := r₁.isLt; have := q₂.isLt; split_ifs at h1' <;> omega
    · have h1' := congrArg (fun z : ∀ i : Fin 2, Fin (![α 0, α 1 + α 2] i + 1) ↦ (z 1).val)
        (Prod.mk.inj heq).2
      rw [(hv_inr p₁ q₁ k₁).2, (hv_inl p₂ r₂ k₂).2] at h1'
      have := q₁.isLt; have := r₂.isLt; split_ifs at h1' <;> omega
    · have hsnd := (Prod.mk.inj heq).2
      have h0' := congrArg (fun z : ∀ i : Fin 2, Fin (![α 0, α 1 + α 2] i + 1) ↦ (z 0).val) hsnd
      have h1' := congrArg (fun z : ∀ i : Fin 2, Fin (![α 0, α 1 + α 2] i + 1) ↦ (z 1).val) hsnd
      rw [(hv_inr p₁ q₁ k₁).1, (hv_inr p₂ q₂ k₂).1] at h0'
      rw [(hv_inr p₁ q₁ k₁).2, (hv_inr p₂ q₂ k₂).2] at h1'
      obtain ⟨hp, hq, hk⟩ := fin4_inj_a h0' h1'
      exact Prod.ext (congrArg Sum.inr (Prod.ext (Fin.ext hp) (Fin.ext hq))) hk
  let M : TwoEvenMaps α :=
    { uFn := fun t k ↦ ((φ₁ ^ k.val) (a t)).fst
      vFn := fun t k ↦ ((φ₂ ^ (-(k.val : ℤ))) (b t)).fst
      hu_inl := hu_inl, hu_inr := hu_inr, hv_inl := hv_inl, hv_inr := hv_inr }
  obtain ⟨ρ, hρ, hgen, f₀, hf₀, hfne⟩ := exists_rotation_faceGlued
    (connected_gridGraph β) (connected_gridGraph ![α 0, α 1 + α 2]) (connected_gridGraph α)
    (isGraphRotation_allOddCubeRotation β hodd)
    (isGraphRotation_rectGridPlanarRotation (α 0) (α 1 + α 2))
    (rotationGenus_rectGridPlanarRotation (α 0) (α 1 + α 2) (by omega))
    (rotationFaceDegree_allOddCubeRotation β hodd) d₂₀ (2 * α 0 + 2 * (α 1 + α 2))
    (rotationFaceDegree_rectGridOuterDart (α 0) (α 1 + α 2) (by omega))
    (fun f hf ↦ rotationFaceDegree_rectGridPlanarRotation_ne_outer (α 0) (α 1 + α 2) (by omega) hf)
    a b ha_inj hb_inj hd₂₀_ne hbridge_inj (twoEvenIso α h1pos h2pos h0 h1 h2 M)
  have hcard : Fintype.card ι = (α 0 + 1) * (α 1 + α 2) / 4 := by
    simp only [ι, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    set q0 := (α 0 + 1) / 2; set q1 := α 1 / 2; set q2 := α 2 / 2
    have hq0 : α 0 + 1 = 2 * q0 := by omega
    have hq1 : α 1 = 2 * q1 := by omega
    have hq2 : α 2 = 2 * q2 := by omega
    rw [hq0, hq1, hq2, show 2 * q0 * (2 * q1 + 2 * q2) = 4 * (q0 * q2 + q0 * q1) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  rw [rotationGenus_allOddCubeRotation_eq, hcard] at hgen
  exact ⟨ρ, hρ, hgen, f₀, by omega, hfne⟩

/-- Genus upper bound for `gridGraph α` when `α 0` is odd and `α 1`, `α 2` are positive and
even. -/
theorem graphGenus_gridGraph_le_two_even_one_odd (α : Fin 3 → ℕ)
    (h0 : α 0 % 2 = 1) (h1 : α 1 % 2 = 0) (h2 : α 2 % 2 = 0)
    (h1pos : 1 ≤ α 1) (h2pos : 1 ≤ α 2) :
    (gridGraph α).graphGenus ≤
      (gridGraph ![α 0, α 1 - 1, α 2 - 1]).graphGenus + (α 0 + 1) * (α 1 + α 2) / 4 - 1 := by
  obtain ⟨ρ, hρ, hgen, _⟩ := exists_rotation_gridGraph_two_even_one_odd α h0 h1 h2 h1pos h2pos
  exact hgen ▸ graphGenus_le_rotationGenus hρ

end TwoEvenOneOdd

end Combinatorics.Grid
