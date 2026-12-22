module

public import PaperLib.GroupTheory.Commutator.VerbalProbability.Basic

import PaperLib.GroupTheory.Commutator.CommutingProbability

/-!
# The `95 / 96` Probability Gap for the `2`-Engel Word

Following Delizia, Jezernik, Moravec, and Nicotera (2020), this module proves the unconditional
upper bound `PaperLib.Group.wordProb G (PaperLib.FreeGroup.engelWord 2) ≤ 95 / 96` on every finite
group `G` that is not `2`-Engel (`¬ Group.IsBoundedEngel 2 G`), under standard Lean axioms,
combining:
1. the three-point commutator shift, nine explicit bijections
   `PaperLib.Group.twoEngelQuadEquiv G` on `G⁴`, and double central-quotient descent via
   Gustafson's `5 / 8` bound when `γ₃(G) ≠ ⊥`; and
2. triple-commutator centrality, trilinearity, and the `7 / 8` polarization bound when
   `γ₃(G) = ⊥`.

## Main definitions

* `PaperLib.Group.twoEngelQuadEquiv`: nine explicit bijections on `G⁴` implementing the
  quadruple-commutator counting argument for the `2`-Engel word.

## Main results

* `PaperLib.Group.engelCommutator_two_eq_one_iff_commutatorElement_conj`,
  `PaperLib.Group.engelCommutator_two_eq_one_iff_commute_conj`,
  `PaperLib.Group.commutatorElement_conj_eq_of_engelCommutator_two`,
  `PaperLib.Group.commutatorElement_quadruple_eq_one_of_nine_engelCommutator_two`,
  `PaperLib.Group.twoEngelQuadEquiv_def` (with coordinatewise `@[simp]` lemmas
  `PaperLib.Group.twoEngelQuadEquiv_zero_apply` through
  `PaperLib.Group.twoEngelQuadEquiv_eight_symm_apply`),
  `PaperLib.Group.ncard_quadruple_commutator_ne_one_le`,
  `PaperLib.Group.cast_ncard_quadruple_commutator_ne_one_le`.
* `PaperLib.Group.lowerCentralSeries_three_eq_bot_iff_isMulCommutative_quotient_center`,
  `PaperLib.Group.le_cast_ncard_quadruple_commutator_ne_one_of_lowerCentralSeries_three_ne_bot`,
  `PaperLib.Group.wordProb_engelWord_two_le_of_lowerCentralSeries_three_ne_bot`,
  `PaperLib.Group.lowerCentralSeries_three_eq_bot_of_lt_wordProb_engelWord_two`,
  `PaperLib.Group.isNilpotent_of_lt_wordProb_engelWord_two`,
  `PaperLib.Group.nilpotencyClass_le_three_of_lt_wordProb_engelWord_two`.
* Class-`3` trilinearity (`γ₃(G) = ⊥`):
  `PaperLib.Group.commutatorElement_commutatorElement_mem_center_of_lowerCentralSeries_three_eq_bot`
  along with `PaperLib.Group.commutatorElement_commutatorElement_mul_left`,
  `PaperLib.Group.commutatorElement_commutatorElement_mul_mid`,
  `PaperLib.Group.commutatorElement_commutatorElement_mul_right`,
  `PaperLib.Group.le_cast_ncard_engelCommutator_two_ne_one_of_lowerCentralSeries_three_eq_bot`,
  `PaperLib.Group.wordProb_engelWord_two_le_seven_eighths_of_lowerCentralSeries_three_eq_bot`.
* `PaperLib.Group.wordProb_engelWord_two_le_of_not_isBoundedEngel`,
  `PaperLib.Group.wordProb_engelWord_two_le_of_not_satisfiesIdentity`,
  `PaperLib.Group.tfae_wordProb_engelWord_two_gap`,
  `PaperLib.Group.ninety_five_ninety_sixths_lt_wordProb_engelWord_two_iff`,
  `PaperLib.DihedralGroup.lowerCentralSeries_three_eight`,
  `PaperLib.DihedralGroup.wordProb_engelWord_two_eight`,
  `PaperLib.Equiv.Perm.lowerCentralSeries_three_fin_three_ne_bot`.

## References

* C. Delizia, U. Jezernik, P. Moravec, and C. Nicotera, *Gaps in probabilities of satisfying some
  commutator-like identities*, Israel J. Math. 238 (2020), 677–698,
  `doi:10.1007/s11856-020-1999-7`.
* W. H. Gustafson, *What is the probability that two group elements commute?*, Amer. Math.
  Monthly 80 (1973), 1031–1034, `doi:10.1080/00029890.1973.11993437`.
* H. Heineken, *Engelsche Elemente der Länge drei*, Illinois J. Math. 5 (1961), 681–707,
  `doi:10.1215/ijm/1255631589`.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics 92, American Mathematical
  Society, Providence, RI, 2008, `doi:10.1090/gsm/092`.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics
  80, Springer-Verlag, New York, 1996, `doi:10.1007/978-1-4419-8594-1`.
* Andrea Lucchini, *A generalization of a question asked by B. H. Neumann*, arXiv:2201.13244
  (2022) (source licensed under CC BY 4.0).
-/

public section

open PaperLib
open scoped BigOperators commutatorElement IsMulCommutative

/-! ### 1. Conjugation Reformulation and Three-Point Commutator Shift -/

namespace PaperLib.Group

open _root_.Group

section ConjugationShift

variable {G : Type*} [Group G]

/-- The `2`-Engel relation `engelCommutator x y 2 = 1` holds if and only if `x * y * x⁻¹` commutes
with `y`. -/
theorem engelCommutator_two_eq_one_iff_commute_conj {x y : G} :
    engelCommutator x y 2 = 1 ↔ Commute (x * y * x⁻¹) y := by
  rw [engelCommutator_succ, engelCommutator_succ, engelCommutator_zero,
    commutatorElement_eq_one_iff_commute]
  have hconj : x * y * x⁻¹ = ⁅x, y⁆ * y := by rw [commutatorElement_def]; group
  rw [hconj]
  refine ⟨fun h ↦ h.mul_left (Commute.refl y), fun h ↦ ?_⟩
  rw [commute_iff_eq] at h ⊢
  exact mul_right_cancel (a := ⁅x, y⁆ * y) (b := y) (c := y * ⁅x, y⁆)
    (by simpa only [mul_assoc] using h)

/-- The `2`-Engel relation `engelCommutator x y 2 = 1` holds if and only if
`⁅x * y * x⁻¹, y⁆ = 1`. -/
theorem engelCommutator_two_eq_one_iff_commutatorElement_conj {x y : G} :
    engelCommutator x y 2 = 1 ↔ ⁅x * y * x⁻¹, y⁆ = 1 :=
  engelCommutator_two_eq_one_iff_commute_conj.trans commutatorElement_eq_one_iff_commute.symm

/-- **Three-point commutator shift**: if `(x, y)`, `(x, z)`, and `(x, y⁻¹ * z)` satisfy the
`2`-Engel relation, then `⁅x * y * x⁻¹, z⁆ = ⁅y, x * z * x⁻¹⁆`. -/
theorem commutatorElement_conj_eq_of_engelCommutator_two {x y z : G}
    (hxy : engelCommutator x y 2 = 1) (hxz : engelCommutator x z 2 = 1)
    (hxyz : engelCommutator x (y⁻¹ * z) 2 = 1) :
    ⁅x * y * x⁻¹, z⁆ = ⁅y, x * z * x⁻¹⁆ := by
  let y' : G := x * y * x⁻¹
  let z' : G := x * z * x⁻¹
  have hy : Commute y' y := engelCommutator_two_eq_one_iff_commute_conj.mp hxy
  have hz : Commute z' z := engelCommutator_two_eq_one_iff_commute_conj.mp hxz
  have hyz : Commute (y'⁻¹ * z') (y⁻¹ * z) := by
    have hmul : x * (y⁻¹ * z) * x⁻¹ = y'⁻¹ * z' := by dsimp only [y', z']; group
    exact hmul ▸ engelCommutator_two_eq_one_iff_commute_conj.mp hxyz
  calc ⁅x * y * x⁻¹, z⁆ = y' * z * y'⁻¹ * z⁻¹ := by rw [commutatorElement_def]
    _ = y * (y⁻¹ * y') * z * y'⁻¹ * (z⁻¹ * z' * z'⁻¹) := by group
    _ = y * (y' * y⁻¹) * z * y'⁻¹ * (z' * z⁻¹ * z'⁻¹) := by
        rw [← hy.inv_right.eq, ← hz.inv_right.eq]
    _ = y * y' * ((y⁻¹ * z) * (y'⁻¹ * z')) * (z⁻¹ * z'⁻¹) := by group
    _ = y * y' * ((y'⁻¹ * z') * (y⁻¹ * z)) * (z⁻¹ * z'⁻¹) := by rw [hyz.symm.eq]
    _ = y * z' * y⁻¹ * z'⁻¹ := by group
    _ = ⁅y, x * z * x⁻¹⁆ := by rw [commutatorElement_def]

end ConjugationShift

/-! ### 2. Nine-Bijection Quadruple Commutator Identity and Counting Bound -/

/-- If the nine ordered pairs associated with `(x₁, x₂, w, y)` satisfy `engelCommutator u v 2 = 1`
(with `b = x₂⁻¹ * x₁⁻¹ * w * x₁ * x₂` and `b' = x₁⁻¹ * w * x₁`), then the quadruple commutator
`⁅⁅⁅x₂, x₁⁆, w⁻¹⁆, y⁆` equals `1`. -/
theorem commutatorElement_quadruple_eq_one_of_nine_engelCommutator_two {G : Type*} [Group G]
    {x₁ x₂ w y : G}
    (h₁ : engelCommutator (x₂ * x₁) y 2 = 1)
    (h₂ : engelCommutator (x₂ * x₁) (x₂⁻¹ * x₁⁻¹ * w * x₁ * x₂) 2 = 1)
    (h₃ : engelCommutator (x₂ * x₁) (y⁻¹ * (x₂⁻¹ * x₁⁻¹ * w * x₁ * x₂)) 2 = 1)
    (h₄ : engelCommutator x₂ (x₁ * y * x₁⁻¹) 2 = 1)
    (h₅ : engelCommutator x₂ (x₂⁻¹ * x₁⁻¹ * w * x₁ * x₂) 2 = 1)
    (h₆ : engelCommutator x₂ (x₁ * y⁻¹ * x₁⁻¹ * (x₂⁻¹ * x₁⁻¹ * w * x₁ * x₂)) 2 = 1)
    (h₇ : engelCommutator x₁ y 2 = 1)
    (h₈ : engelCommutator x₁ (x₁⁻¹ * w * x₁) 2 = 1)
    (h₉ : engelCommutator x₁ (y⁻¹ * (x₁⁻¹ * w * x₁)) 2 = 1) :
    ⁅⁅⁅x₂, x₁⁆, w⁻¹⁆, y⁆ = 1 := by
  let b : G := x₂⁻¹ * x₁⁻¹ * w * x₁ * x₂
  let b' : G := x₁⁻¹ * w * x₁
  let c : G := ⁅x₂, x₁⁆
  have h₆' : engelCommutator x₂ ((x₁ * y * x₁⁻¹)⁻¹ * b) 2 = 1 :=
    (show (x₁ * y * x₁⁻¹)⁻¹ * b = x₁ * y⁻¹ * x₁⁻¹ * b by group).symm ▸ h₆
  have hs₁ := commutatorElement_conj_eq_of_engelCommutator_two h₁ h₂ h₃
  have hs₂ := commutatorElement_conj_eq_of_engelCommutator_two h₄ h₅ h₆'
  have hs₃ := commutatorElement_conj_eq_of_engelCommutator_two h₇ h₈ h₉
  have hcb : (x₂ * x₁) * b * (x₂ * x₁)⁻¹ = c * w * c⁻¹ := by
    dsimp only [b, c]; rw [commutatorElement_def]; group
  have hlhs₂ : x₂ * (x₁ * y * x₁⁻¹) * x₂⁻¹ = (x₂ * x₁) * y * (x₂ * x₁)⁻¹ := by group
  have hrhs₂ : x₂ * b * x₂⁻¹ = b' := by dsimp only [b, b']; group
  have hrhs₃ : x₁ * b' * x₁⁻¹ = w := by dsimp only [b']; group
  have hcomm_yw : ⁅y, c * w * c⁻¹⁆ = ⁅y, w⁆ := by
    rw [← hcb, ← hs₁, ← hlhs₂, hs₂, hrhs₂, hs₃, hrhs₃]
  have hcwc : c * w * c⁻¹ = w * ⁅w⁻¹, c⁆ := by rw [commutatorElement_def]; group
  have hsplit : ⁅y, w⁆ * (w * ⁅y, ⁅w⁻¹, c⁆⁆ * w⁻¹) = ⁅y, w⁆ * 1 := by
    calc ⁅y, w⁆ * (w * ⁅y, ⁅w⁻¹, c⁆⁆ * w⁻¹)
        = ⁅y, w * ⁅w⁻¹, c⁆⁆ := by simp only [commutatorElement_def]; group
      _ = ⁅y, w⁆ * 1 := by rw [← hcwc, hcomm_yw, mul_one]
  have hconj1 : w * ⁅y, ⁅w⁻¹, c⁆⁆ * w⁻¹ = 1 := mul_left_cancel hsplit
  have hywc : ⁅y, ⁅w⁻¹, c⁆⁆ = 1 := by
    calc ⁅y, ⁅w⁻¹, c⁆⁆ = w⁻¹ * (w * ⁅y, ⁅w⁻¹, c⁆⁆ * w⁻¹) * w := by group
      _ = 1 := by rw [hconj1, mul_one, inv_mul_cancel]
  have hc1 : Commute y ⁅c, w⁻¹⁆⁻¹ := by
    rw [commutatorElement_inv c w⁻¹]; exact commutatorElement_eq_one_iff_commute.mp hywc
  exact commutatorElement_eq_one_iff_commute.mpr (Commute.inv_right_iff.mp hc1).symm

end PaperLib.Group

private lemma lowerCentralSeries_two_le_center_iff {G : Type*} [Group G] :
    (⊤ : Subgroup G).lowerCentralSeries 2 ≤ Subgroup.center G ↔
      (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h z hz ↦ ?_⟩
  · rw [show (3 : ℕ) = 2 + 1 from rfl, Subgroup.lowerCentralSeries_succ, ← le_bot_iff,
      Subgroup.commutator_le]
    exact fun _ hz y _ ↦ Subgroup.mem_bot.mpr
      (commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (h hz) y).symm)
  · rw [show (3 : ℕ) = 2 + 1 from rfl, Subgroup.lowerCentralSeries_succ, ← le_bot_iff,
      Subgroup.commutator_le] at h
    exact Subgroup.mem_center_iff.mpr fun y ↦ (commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.mem_bot.mp (h z hz y (Subgroup.mem_top y)))).symm

private lemma lowerCentralSeries_three_eq_bot_iff_forall_quadruple {G : Type*} [Group G] :
    (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ ↔ ∀ x₁ x₂ w y : G, ⁅⁅⁅x₂, x₁⁆, w⁆, y⁆ = 1 := by
  let Z₁ := Subgroup.center G; let Z₂ := Subgroup.upperCentralSeriesStep Z₁
  have h2 : (⊤ : Subgroup G).lowerCentralSeries 2 ≤ Z₁ ↔
      (⊤ : Subgroup G).lowerCentralSeries 1 ≤ Z₂ := by
    refine ⟨fun h u hu w ↦ ?_, fun h ↦ ?_⟩
    · rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.lowerCentralSeries_succ,
        Subgroup.commutator_le] at h
      exact h u hu w (Subgroup.mem_top w)
    · rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
      exact fun _ hu w _ ↦ h hu w
  have h1 : (⊤ : Subgroup G).lowerCentralSeries 1 ≤ Z₂ ↔ ∀ x₁ x₂ : G, ⁅x₂, x₁⁆ ∈ Z₂ := by
    rw [Subgroup.top_lowerCentralSeries_one, _root_.commutator_def, Subgroup.commutator_le]
    exact ⟨fun h x₁ x₂ ↦ h x₂ (Subgroup.mem_top x₂) x₁ (Subgroup.mem_top x₁),
      fun h x₂ _ x₁ _ ↦ h x₁ x₂⟩
  rw [← lowerCentralSeries_two_le_center_iff, h2, h1]
  exact ⟨fun h x₁ x₂ w y ↦ commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (h x₁ x₂ w) y).symm,
    fun h x₁ x₂ w ↦ Subgroup.mem_center_iff.mpr fun y ↦
      (commutatorElement_eq_one_iff_mul_comm.mp (h x₁ x₂ w y)).symm⟩

private lemma ncard_mul_le_of_fiber {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (S : Set α) (T : α → Set β) (U : Set γ) (f : α → β → γ)
    (hinj : ∀ a₁ b₁ a₂ b₂, f a₁ b₁ = f a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (hmaps : ∀ a ∈ S, ∀ b ∈ T a, f a b ∈ U) {m k : ℕ} (hcard : ∀ a ∈ S, m ≤ k * (T a).ncard) :
    S.ncard * m ≤ k * U.ncard := by
  classical
  have hFinα := Fintype.ofFinite α
  have hFinβ := Fintype.ofFinite β
  have hFinγ := Fintype.ofFinite γ
  let sig : Finset (Σ _a : α, β) := S.toFinset.sigma fun a ↦ (T a).toFinset
  have hsig_le : sig.card ≤ U.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_le_card_of_injOn (fun s ↦ f s.1 s.2) (fun s hs ↦ ?_)
      (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq ↦ by obtain ⟨rfl, rfl⟩ := hinj a₁ b₁ a₂ b₂ heq; rfl)
    rw [Finset.mem_coe, Finset.mem_sigma] at hs
    have hu := hmaps s.1 (Set.mem_toFinset.mp hs.1) s.2 (Set.mem_toFinset.mp hs.2)
    exact Finset.mem_coe.mpr (Set.mem_toFinset.mpr hu)
  have hsum : S.ncard * m ≤ k * sig.card := by
    rw [Set.ncard_eq_toFinset_card', Finset.card_sigma, Finset.mul_sum]
    calc S.toFinset.card * m = ∑ _a ∈ S.toFinset, m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ S.toFinset, k * (T a).toFinset.card := Finset.sum_le_sum fun a ha ↦ by
          rw [← Set.ncard_eq_toFinset_card']; exact hcard a (Set.mem_toFinset.mp ha)
  exact hsum.trans (Nat.mul_le_mul_left k hsig_le)

namespace PaperLib.Group

open _root_.Group

/-- Explicit family of nine bijections `Φ₁, …, Φ₉ : G⁴ ≃ G⁴` sending `(x₁, x₂, w, y)` in their
first two coordinates to the nine `2`-Engel test pairs for `⁅⁅⁅x₂, x₁⁆, w⁻¹⁆, y⁆`. -/
def twoEngelQuadEquiv (G : Type*) [Group G] : Fin 9 → ((G × G × G × G) ≃ (G × G × G × G))
  | ⟨0, _⟩ => ⟨fun q ↦ (q.2.1 * q.1, q.2.2.2, q.1, q.2.2.1),
      fun p ↦ (p.2.2.1, p.1 * p.2.2.1⁻¹, p.2.2.2, p.2.1),
      fun ⟨_, _, _, _⟩ ↦ Prod.ext rfl (Prod.ext (by dsimp; group) rfl),
      fun ⟨_, _, _, _⟩ ↦ Prod.ext (by dsimp; group) rfl⟩
  | ⟨1, _⟩ => ⟨fun q ↦ (q.2.1 * q.1, q.2.1⁻¹ * q.1⁻¹ * q.2.2.1 * q.1 * q.2.1, q.1, q.2.2.2),
      fun p ↦ (p.2.2.1, p.1 * p.2.2.1⁻¹,
        (p.2.2.1 * p.1 * p.2.2.1⁻¹) * p.2.1 * (p.2.2.1 * p.1 * p.2.2.1⁻¹)⁻¹, p.2.2.2),
      fun ⟨_, _, _, _⟩ ↦
        Prod.ext rfl (Prod.ext (by dsimp; group) (Prod.ext (by dsimp; group) rfl)),
      fun ⟨_, _, _, _⟩ ↦ Prod.ext (by dsimp; group) (Prod.ext (by dsimp; group) rfl)⟩
  | ⟨2, _⟩ =>
    ⟨fun q ↦ (q.2.1 * q.1, q.2.2.2⁻¹ * (q.2.1⁻¹ * q.1⁻¹ * q.2.2.1 * q.1 * q.2.1), q.1, q.2.2.2),
      fun p ↦ (p.2.2.1, p.1 * p.2.2.1⁻¹,
        (p.2.2.1 * p.1 * p.2.2.1⁻¹) * p.2.2.2 * p.2.1 * (p.2.2.1 * p.1 * p.2.2.1⁻¹)⁻¹, p.2.2.2),
      fun ⟨_, _, _, _⟩ ↦
        Prod.ext rfl (Prod.ext (by dsimp; group) (Prod.ext (by dsimp; group) rfl)),
      fun ⟨_, _, _, _⟩ ↦ Prod.ext (by dsimp; group) (Prod.ext (by dsimp; group) rfl)⟩
  | ⟨3, _⟩ => ⟨fun q ↦ (q.2.1, q.1 * q.2.2.2 * q.1⁻¹, q.1, q.2.2.1),
      fun p ↦ (p.2.2.1, p.1, p.2.2.2, p.2.2.1⁻¹ * p.2.1 * p.2.2.1),
      fun ⟨_, _, _, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (by dsimp; group))),
      fun ⟨_, _, _, _⟩ ↦ Prod.ext rfl (Prod.ext (by dsimp; group) rfl)⟩
  | ⟨4, _⟩ => ⟨fun q ↦ (q.2.1, q.2.1⁻¹ * q.1⁻¹ * q.2.2.1 * q.1 * q.2.1, q.1, q.2.2.2),
      fun p ↦ (p.2.2.1, p.1, (p.2.2.1 * p.1) * p.2.1 * (p.2.2.1 * p.1)⁻¹, p.2.2.2),
      fun ⟨_, _, _, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp; group) rfl)),
      fun ⟨_, _, _, _⟩ ↦ Prod.ext rfl (Prod.ext (by dsimp; group) rfl)⟩
  | ⟨5, _⟩ =>
    ⟨fun q ↦ (q.2.1,
        q.1 * q.2.2.2⁻¹ * q.1⁻¹ * (q.2.1⁻¹ * q.1⁻¹ * q.2.2.1 * q.1 * q.2.1), q.1, q.2.2.2),
      fun p ↦ (p.2.2.1, p.1,
        (p.2.2.1 * p.1) * p.2.2.1 * p.2.2.2 * p.2.2.1⁻¹ * p.2.1 * (p.2.2.1 * p.1)⁻¹, p.2.2.2),
      fun ⟨_, _, _, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp; group) rfl)),
      fun ⟨_, _, _, _⟩ ↦ Prod.ext rfl (Prod.ext (by dsimp; group) rfl)⟩
  | ⟨6, _⟩ => ⟨fun q ↦ (q.1, q.2.2.2, q.2.1, q.2.2.1), fun p ↦ (p.1, p.2.2.1, p.2.2.2, p.2.1),
      fun ⟨_, _, _, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩
  | ⟨7, _⟩ => ⟨fun q ↦ (q.1, q.1⁻¹ * q.2.2.1 * q.1, q.2.1, q.2.2.2),
      fun p ↦ (p.1, p.2.2.1, p.1 * p.2.1 * p.1⁻¹, p.2.2.2),
      fun ⟨_, _, _, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp; group) rfl)),
      fun ⟨_, _, _, _⟩ ↦ Prod.ext rfl (Prod.ext (by dsimp; group) rfl)⟩
  | ⟨8, _⟩ => ⟨fun q ↦ (q.1, q.2.2.2⁻¹ * (q.1⁻¹ * q.2.2.1 * q.1), q.2.1, q.2.2.2),
      fun p ↦ (p.1, p.2.2.1, p.1 * p.2.2.2 * p.2.1 * p.1⁻¹, p.2.2.2),
      fun ⟨_, _, _, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp; group) rfl)),
      fun ⟨_, _, _, _⟩ ↦ Prod.ext rfl (Prod.ext (by dsimp; group) rfl)⟩

/-- Explicit indexwise evaluation equation for `Group.twoEngelQuadEquiv`. -/
theorem twoEngelQuadEquiv_def (G : Type*) [Group G] (i : Fin 9) (q : G × G × G × G) :
    twoEngelQuadEquiv G i q =
      match i with
      | ⟨0, _⟩ => (q.2.1 * q.1, q.2.2.2, q.1, q.2.2.1)
      | ⟨1, _⟩ => (q.2.1 * q.1, q.2.1⁻¹ * q.1⁻¹ * q.2.2.1 * q.1 * q.2.1, q.1, q.2.2.2)
      | ⟨2, _⟩ =>
        (q.2.1 * q.1, q.2.2.2⁻¹ * (q.2.1⁻¹ * q.1⁻¹ * q.2.2.1 * q.1 * q.2.1), q.1, q.2.2.2)
      | ⟨3, _⟩ => (q.2.1, q.1 * q.2.2.2 * q.1⁻¹, q.1, q.2.2.1)
      | ⟨4, _⟩ => (q.2.1, q.2.1⁻¹ * q.1⁻¹ * q.2.2.1 * q.1 * q.2.1, q.1, q.2.2.2)
      | ⟨5, _⟩ =>
        (q.2.1, q.1 * q.2.2.2⁻¹ * q.1⁻¹ * (q.2.1⁻¹ * q.1⁻¹ * q.2.2.1 * q.1 * q.2.1), q.1, q.2.2.2)
      | ⟨6, _⟩ => (q.1, q.2.2.2, q.2.1, q.2.2.1)
      | ⟨7, _⟩ => (q.1, q.1⁻¹ * q.2.2.1 * q.1, q.2.1, q.2.2.2)
      | ⟨8, _⟩ => (q.1, q.2.2.2⁻¹ * (q.1⁻¹ * q.2.2.1 * q.1), q.2.1, q.2.2.2) := by
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩ <;> try rfl
  omega

section QuadEquivSimp

variable {G : Type*} [Group G] (q p : G × G × G × G)

@[simp, grind =] theorem twoEngelQuadEquiv_zero_apply :
    twoEngelQuadEquiv G 0 q = (q.2.1 * q.1, q.2.2.2, q.1, q.2.2.1) := by rfl

@[simp, grind =] theorem twoEngelQuadEquiv_zero_symm_apply :
    (twoEngelQuadEquiv G 0).symm p = (p.2.2.1, p.1 * p.2.2.1⁻¹, p.2.2.2, p.2.1) := by rfl

@[simp, grind =] theorem twoEngelQuadEquiv_one_apply :
    twoEngelQuadEquiv G 1 q =
      (q.2.1 * q.1, q.2.1⁻¹ * q.1⁻¹ * q.2.2.1 * q.1 * q.2.1, q.1, q.2.2.2) := by rfl

@[simp, grind =] theorem twoEngelQuadEquiv_one_symm_apply :
    (twoEngelQuadEquiv G 1).symm p = (p.2.2.1, p.1 * p.2.2.1⁻¹,
      (p.2.2.1 * p.1 * p.2.2.1⁻¹) * p.2.1 * (p.2.2.1 * p.1 * p.2.2.1⁻¹)⁻¹, p.2.2.2) := by rfl

@[simp, grind =] theorem twoEngelQuadEquiv_two_apply :
    twoEngelQuadEquiv G 2 q =
      (q.2.1 * q.1, q.2.2.2⁻¹ * (q.2.1⁻¹ * q.1⁻¹ * q.2.2.1 * q.1 * q.2.1), q.1, q.2.2.2) := by
  rfl

@[simp, grind =] theorem twoEngelQuadEquiv_two_symm_apply :
    (twoEngelQuadEquiv G 2).symm p = (p.2.2.1, p.1 * p.2.2.1⁻¹,
      (p.2.2.1 * p.1 * p.2.2.1⁻¹) * p.2.2.2 * p.2.1 * (p.2.2.1 * p.1 * p.2.2.1⁻¹)⁻¹,
      p.2.2.2) := by rfl

@[simp, grind =] theorem twoEngelQuadEquiv_three_apply :
    twoEngelQuadEquiv G 3 q = (q.2.1, q.1 * q.2.2.2 * q.1⁻¹, q.1, q.2.2.1) := by rfl

@[simp, grind =] theorem twoEngelQuadEquiv_three_symm_apply :
    (twoEngelQuadEquiv G 3).symm p =
      (p.2.2.1, p.1, p.2.2.2, p.2.2.1⁻¹ * p.2.1 * p.2.2.1) := by rfl

@[simp, grind =] theorem twoEngelQuadEquiv_four_apply :
    twoEngelQuadEquiv G 4 q =
      (q.2.1, q.2.1⁻¹ * q.1⁻¹ * q.2.2.1 * q.1 * q.2.1, q.1, q.2.2.2) := by rfl

@[simp, grind =] theorem twoEngelQuadEquiv_four_symm_apply :
    (twoEngelQuadEquiv G 4).symm p =
      (p.2.2.1, p.1, (p.2.2.1 * p.1) * p.2.1 * (p.2.2.1 * p.1)⁻¹, p.2.2.2) := by rfl

@[simp, grind =] theorem twoEngelQuadEquiv_five_apply :
    twoEngelQuadEquiv G 5 q = (q.2.1,
      q.1 * q.2.2.2⁻¹ * q.1⁻¹ * (q.2.1⁻¹ * q.1⁻¹ * q.2.2.1 * q.1 * q.2.1), q.1, q.2.2.2) := by
  rfl

@[simp, grind =] theorem twoEngelQuadEquiv_five_symm_apply :
    (twoEngelQuadEquiv G 5).symm p = (p.2.2.1, p.1,
      (p.2.2.1 * p.1) * p.2.2.1 * p.2.2.2 * p.2.2.1⁻¹ * p.2.1 * (p.2.2.1 * p.1)⁻¹,
      p.2.2.2) := by rfl

@[simp, grind =] theorem twoEngelQuadEquiv_six_apply :
    twoEngelQuadEquiv G 6 q = (q.1, q.2.2.2, q.2.1, q.2.2.1) := by rfl

@[simp, grind =] theorem twoEngelQuadEquiv_six_symm_apply :
    (twoEngelQuadEquiv G 6).symm p = (p.1, p.2.2.1, p.2.2.2, p.2.1) := by rfl

@[simp, grind =] theorem twoEngelQuadEquiv_seven_apply :
    twoEngelQuadEquiv G 7 q = (q.1, q.1⁻¹ * q.2.2.1 * q.1, q.2.1, q.2.2.2) := by rfl

@[simp, grind =] theorem twoEngelQuadEquiv_seven_symm_apply :
    (twoEngelQuadEquiv G 7).symm p = (p.1, p.2.2.1, p.1 * p.2.1 * p.1⁻¹, p.2.2.2) := by rfl

@[simp, grind =] theorem twoEngelQuadEquiv_eight_apply :
    twoEngelQuadEquiv G 8 q =
      (q.1, q.2.2.2⁻¹ * (q.1⁻¹ * q.2.2.1 * q.1), q.2.1, q.2.2.2) := by rfl

@[simp, grind =] theorem twoEngelQuadEquiv_eight_symm_apply :
    (twoEngelQuadEquiv G 8).symm p =
      (p.1, p.2.2.1, p.1 * p.2.2.2 * p.2.1 * p.1⁻¹, p.2.2.2) := by rfl

end QuadEquivSimp

/-- In a finite group `G`, the number of quadruples `(x₁, x₂, w, y) : G × G × G × G` satisfying
`⁅⁅⁅x₂, x₁⁆, w⁻¹⁆, y⁆ ≠ 1` is at most
`9 * Nat.card G ^ 2 * { p : G × G | engelCommutator p.1 p.2 2 ≠ 1 }.ncard`. -/
theorem ncard_quadruple_commutator_ne_one_le (G : Type*) [Group G] [Finite G] :
    { q : G × G × G × G | ⁅⁅⁅q.2.1, q.1⁆, q.2.2.1⁻¹⁆, q.2.2.2⁆ ≠ 1 }.ncard ≤
      9 * Nat.card G ^ 2 * { p : G × G | engelCommutator p.1 p.2 2 ≠ 1 }.ncard := by
  classical
  have hFinG := Fintype.ofFinite G
  let N₂ : Set (G × G) := { p : G × G | engelCommutator p.1 p.2 2 ≠ 1 }
  let C : Set (G × G × G × G) := { p : G × G × G × G | (p.1, p.2.1) ∈ N₂ }
  let Q₄ : Set (G × G × G × G) :=
    { q : G × G × G × G | ⁅⁅⁅q.2.1, q.1⁆, q.2.2.1⁻¹⁆, q.2.2.2⁆ ≠ 1 }
  have hsub : Q₄ ⊆ ⋃ i : Fin 9, (twoEngelQuadEquiv G i) ⁻¹' C := by
    intro q hq
    by_contra hnot
    rw [Set.mem_iUnion] at hnot
    push Not at hnot
    have hi : ∀ i : Fin 9,
        engelCommutator (twoEngelQuadEquiv G i q).1 (twoEngelQuadEquiv G i q).2.1 2 = 1 :=
      fun i ↦ not_ne_iff.mp (hnot i)
    exact hq (commutatorElement_quadruple_eq_one_of_nine_engelCommutator_two
      (hi 0) (hi 1) (hi 2) (hi 3) (hi 4) (hi 5) (hi 6) (hi 7) (hi 8))
  have hC_card : C.ncard = Nat.card G ^ 2 * N₂.ncard := by
    let eAssoc : (G × G) × (G × G) ≃ (G × G × G × G) :=
      ⟨fun p ↦ (p.1.1, p.1.2, p.2.1, p.2.2), fun q ↦ ((q.1, q.2.1), q.2.2),
        fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩
    have himg : eAssoc '' (N₂ ×ˢ (Set.univ : Set (G × G))) = C := by
      ext q
      exact ⟨fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨huv, _⟩, hq⟩ ↦ hq ▸ huv,
        fun hqC ↦ ⟨((q.1, q.2.1), q.2.2), ⟨hqC, trivial⟩, rfl⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ eAssoc.injective, Set.ncard_prod, Set.ncard_univ,
      Nat.card_prod, ← sq, mul_comm]
  have hpre_card : ∀ i : Fin 9, ((twoEngelQuadEquiv G i) ⁻¹' C).ncard = C.ncard := fun i ↦ by
    rw [← (twoEngelQuadEquiv G i).image_symm_eq_preimage C,
      Set.ncard_image_of_injective _ (twoEngelQuadEquiv G i).symm.injective]
  have hfin_sub : Q₄.toFinset ⊆ Finset.univ.biUnion
      (fun i : Fin 9 ↦ ((twoEngelQuadEquiv G i) ⁻¹' C).toFinset) := fun q hq ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub (Set.mem_toFinset.mp hq))
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Set.mem_toFinset.mpr hi⟩
  calc Q₄.ncard = Q₄.toFinset.card := Set.ncard_eq_toFinset_card' Q₄
    _ ≤ (Finset.univ.biUnion
          (fun i : Fin 9 ↦ ((twoEngelQuadEquiv G i) ⁻¹' C).toFinset)).card :=
        Finset.card_le_card hfin_sub
    _ ≤ ∑ i : Fin 9, (((twoEngelQuadEquiv G i) ⁻¹' C).toFinset).card := Finset.card_biUnion_le
    _ = ∑ _i : Fin 9, (Nat.card G ^ 2 * N₂.ncard) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Set.ncard_eq_toFinset_card', hpre_card i, hC_card]
    _ = 9 * Nat.card G ^ 2 * N₂.ncard := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- Rational form of the nine-bijection quadruple-commutator counting bound: in a finite group
`G`, the number of quadruples `(x₁, x₂, w, y) : G × G × G × G` with `⁅⁅⁅x₂, x₁⁆, w⁻¹⁆, y⁆ ≠ 1`
is at most `9 * (1 - wordProb G (FreeGroup.engelWord 2)) * (Nat.card G : ℚ) ^ 4`. -/
theorem cast_ncard_quadruple_commutator_ne_one_le (G : Type*) [Group G] [Finite G] :
    ({ q : G × G × G × G | ⁅⁅⁅q.2.1, q.1⁆, q.2.2.1⁻¹⁆, q.2.2.2⁆ ≠ 1 }.ncard : ℚ) ≤
      9 * (1 - wordProb G (FreeGroup.engelWord 2)) * (Nat.card G : ℚ) ^ 4 := by
  have hnat :
      ({ q : G × G × G × G | ⁅⁅⁅q.2.1, q.1⁆, q.2.2.1⁻¹⁆, q.2.2.2⁆ ≠ 1 }.ncard : ℚ) ≤
        9 * (Nat.card G : ℚ) ^ 2 *
          ({ p : G × G | engelCommutator p.1 p.2 2 ≠ 1 }.ncard : ℚ) := by
    exact_mod_cast ncard_quadruple_commutator_ne_one_le G
  rw [cast_ncard_engelCommutator_ne_one G 2] at hnat
  linarith [show 9 * (Nat.card G : ℚ) ^ 2 *
      ((1 - wordProb G (FreeGroup.engelWord 2)) * (Nat.card G : ℚ) ^ 2) =
    9 * (1 - wordProb G (FreeGroup.engelWord 2)) * (Nat.card G : ℚ) ^ 4 by ring]

/-! ### 3. Double Central-Quotient Descent Bound -/

/-- For any group `G`, `(⊤ : Subgroup G).lowerCentralSeries 3 = ⊥` holds if and only if the
iterated central quotient `(G ⧸ Subgroup.center G) ⧸ Subgroup.center (G ⧸ Subgroup.center G)` is
commutative. -/
theorem lowerCentralSeries_three_eq_bot_iff_isMulCommutative_quotient_center {G : Type*}
    [Group G] :
    (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ ↔
      IsMulCommutative ((G ⧸ Subgroup.center G) ⧸ Subgroup.center (G ⧸ Subgroup.center G)) := by
  let Q₁ := G ⧸ Subgroup.center G
  let π₁ : G →* Q₁ := QuotientGroup.mk' (Subgroup.center G)
  let Q₂ := Q₁ ⧸ Subgroup.center Q₁
  let π₂ : Q₁ →* Q₂ := QuotientGroup.mk' (Subgroup.center Q₁)
  have hsurj₁ : Function.Surjective π₁ := QuotientGroup.mk'_surjective _
  have hsurj₂ : Function.Surjective π₂ := QuotientGroup.mk'_surjective _
  rw [lowerCentralSeries_three_eq_bot_iff_forall_quadruple,
    show IsMulCommutative Q₂ ↔ ∀ u₁ u₂ : Q₂, Commute u₂ u₁ from
      ⟨fun _ u₁ u₂ ↦ Commute.all u₂ u₁, fun h ↦ ⟨⟨fun u₁ u₂ ↦ h u₂ u₁⟩⟩⟩]
  constructor
  · intro h u₁ u₂
    obtain ⟨v₁, rfl⟩ := hsurj₂ u₁; obtain ⟨v₂, rfl⟩ := hsurj₂ u₂
    obtain ⟨x₁, rfl⟩ := hsurj₁ v₁; obtain ⟨x₂, rfl⟩ := hsurj₁ v₂
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, ← map_commutatorElement,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
    intro v
    obtain ⟨w, rfl⟩ := hsurj₁ v
    refine (commutatorElement_eq_one_iff_mul_comm.mp ?_).symm
    rw [← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_center_iff]
    exact fun y ↦ (commutatorElement_eq_one_iff_mul_comm.mp (h x₁ x₂ w y)).symm
  · intro h x₁ x₂ w y
    have hZ₁ : π₁ ⁅x₂, x₁⁆ ∈ Subgroup.center Q₁ := by
      have hc : Commute (π₂ (π₁ x₂)) (π₂ (π₁ x₁)) := h (π₂ (π₁ x₁)) (π₂ (π₁ x₂))
      rwa [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement,
        ← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hc
    have hc₁ : π₁ ⁅⁅x₂, x₁⁆, w⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.mp hZ₁ (π₁ w)).symm
    have hZ₀ : ⁅⁅x₂, x₁⁆, w⁆ ∈ Subgroup.center G := by
      rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hc₁
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hZ₀ y).symm

private lemma nat_card_le_two_mul_ncard_commutatorElement_ne_one {H : Type*} [Group H]
    [Finite H] {z : H} (hz : z ∉ Subgroup.center H) :
    Nat.card H ≤ 2 * { y : H | ⁅z, y⁆ ≠ 1 }.ncard := by
  let C := Subgroup.centralizer ({z} : Set H)
  have hC_ne_top : C ≠ ⊤ := fun htop ↦ hz <| Subgroup.mem_center_iff.mpr fun y ↦
    have hy : y ∈ C := by rw [htop]; exact Subgroup.mem_top y
    Subgroup.mem_centralizer_singleton_iff.mp hy
  have hidx_pos : 0 < C.index := Subgroup.index_pos
  have hidx_ne1 : C.index ≠ 1 := mt Subgroup.index_eq_one.mp hC_ne_top
  have hcard_C : 2 * Nat.card ↥C ≤ Nat.card H :=
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ C.index)).trans (by rw [mul_comm, C.card_mul_index])
  let S : Set H := { y : H | ⁅z, y⁆ = 1 }
  have hS_eq : S = (C : Set H) := by
    ext y
    rw [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff,
      commutatorElement_eq_one_iff_mul_comm]
    exact eq_comm
  have hS_card : S.ncard = Nat.card ↥C := by rw [hS_eq, ← Nat.card_coe_set_eq]; rfl
  have hsum : S.ncard + Sᶜ.ncard = Nat.card H := S.ncard_add_ncard_compl
  change Nat.card H ≤ 2 * Sᶜ.ncard
  omega

private lemma ncard_preimage_mul_card_of_surjective {A B : Type*} [Group A] [Finite A]
    [Group B] [Finite B] (f : A →* B) (hf : Function.Surjective f) (S : Set B) :
    (f ⁻¹' S).ncard * Nat.card B = S.ncard * Nat.card A := by
  classical
  have hFinA := Fintype.ofFinite A
  have hFinB := Fintype.ofFinite B
  have hA_card : Nat.card A = Nat.card ↥f.ker * Nat.card B := by
    have hidx : f.ker.index = Nat.card B :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv
    rw [← hidx, f.ker.card_mul_index]
  have hfiber : ∀ b : B, ({ a : A | f a = b }.toFinset).card = Nat.card ↥f.ker := by
    intro b
    obtain ⟨a₀, rfl⟩ := hf b
    have himg : (fun x : A ↦ a₀ * x) '' (f.ker : Set A) = { a : A | f a = f a₀ } := by
      ext a
      refine ⟨fun ⟨k, hk, hka⟩ ↦ ?_, fun ha ↦ ⟨a₀⁻¹ * a, ?_, mul_inv_cancel_left a₀ a⟩⟩
      · rw [← hka, Set.mem_ofPred_eq, map_mul, MonoidHom.mem_ker.mp hk, mul_one]
      · change f (a₀⁻¹ * a) = 1
        rw [map_mul, map_inv, Set.mem_ofPred_eq.mp ha, inv_mul_cancel]
    rw [← Set.ncard_eq_toFinset_card', ← himg,
      Set.ncard_image_of_injective _ (mul_right_injective a₀), ← Nat.card_coe_set_eq]
    rfl
  have hbiUnion : (f ⁻¹' S).toFinset =
      S.toFinset.biUnion (fun b ↦ { a : A | f a = b }.toFinset) := by
    ext a
    simp only [Set.mem_toFinset, Set.mem_preimage, Finset.mem_biUnion, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨f a, h, rfl⟩, fun ⟨_, hb, hab⟩ ↦ hab ▸ hb⟩
  have hdisj : (S.toFinset : Set B).PairwiseDisjoint
      (fun b ↦ { a : A | f a = b }.toFinset) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ ha₁ ha₂ ↦
      hne ((Set.mem_toFinset.mp ha₁).symm.trans (Set.mem_toFinset.mp ha₂))
  have hpre : (f ⁻¹' S).ncard = S.ncard * Nat.card ↥f.ker := by
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', hbiUnion,
      Finset.card_biUnion hdisj, Finset.sum_congr rfl fun b _ ↦ hfiber b, Finset.sum_const,
      smul_eq_mul]
  rw [hpre, hA_card, mul_assoc]

/-- In a finite group `G` with `(⊤ : Subgroup G).lowerCentralSeries 3 ≠ ⊥`, at least
`(3 / 32) * (Nat.card G : ℚ) ^ 4` quadruples `(x₁, x₂, w, y) : G × G × G × G` satisfy
`⁅⁅⁅x₂, x₁⁆, w⁻¹⁆, y⁆ ≠ 1`. -/
theorem le_cast_ncard_quadruple_commutator_ne_one_of_lowerCentralSeries_three_ne_bot
    {G : Type*} [Group G] [Finite G]
    (hγ : (⊤ : Subgroup G).lowerCentralSeries 3 ≠ ⊥) :
    (3 / 32 : ℚ) * (Nat.card G : ℚ) ^ 4 ≤
      ({ q : G × G × G × G | ⁅⁅⁅q.2.1, q.1⁆, q.2.2.1⁻¹⁆, q.2.2.2⁆ ≠ 1 }.ncard : ℚ) := by
  let Q₁ := G ⧸ Subgroup.center G
  let π₁ : G →* Q₁ := QuotientGroup.mk' (Subgroup.center G)
  let Q₂ := Q₁ ⧸ Subgroup.center Q₁
  let π₂ : Q₁ →* Q₂ := QuotientGroup.mk' (Subgroup.center Q₁)
  let π : G →* Q₂ := π₂.comp π₁
  have hsurj₁ : Function.Surjective π₁ := QuotientGroup.mk'_surjective _
  have hsurj_π : Function.Surjective π := (QuotientGroup.mk'_surjective _).comp hsurj₁
  have hgust : commProb Q₂ ≤ 5 / 8 := commProb_le_five_eighths_of_not_isMulCommutative
    (mt lowerCentralSeries_three_eq_bot_iff_isMulCommutative_quotient_center.mpr hγ)
  let B₂ : Set (Q₂ × Q₂) := { p : Q₂ × Q₂ | ⁅p.2, p.1⁆ ≠ 1 }
  have hB₂_eq :
      B₂ = { p : Q₂ × Q₂ | FreeGroup.evalWord FreeGroup.commutatorWord ![p.1, p.2] ≠ 1 } := by
    ext p
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      FreeGroup.evalWord_commutatorWord_eq_commutatorElement, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ⟨fun h hc ↦ h (commutatorElement_eq_one_iff_commute.mpr
        (commutatorElement_eq_one_iff_commute.mp hc).symm),
      fun h hc ↦ h (commutatorElement_eq_one_iff_commute.mpr
        (commutatorElement_eq_one_iff_commute.mp hc).symm)⟩
  have hB₂_rat : (3 / 8 : ℚ) * (Nat.card Q₂ : ℚ) ^ 2 ≤ (B₂.ncard : ℚ) := by
    have hcard := cast_ncard_evalWord_ne_one Q₂ FreeGroup.commutatorWord
    rw [← hB₂_eq, wordProb_commutatorWord] at hcard
    nlinarith [sq_nonneg (Nat.card Q₂ : ℚ)]
  have hB₂_nat : 3 * Nat.card Q₂ ^ 2 ≤ 8 * B₂.ncard := by
    exact_mod_cast (show ((3 * Nat.card Q₂ ^ 2 : ℕ) : ℚ) ≤ ((8 * B₂.ncard : ℕ) : ℚ) by
      push_cast; linarith)
  let πProd : G × G →* Q₂ × Q₂ := π.prodMap π
  let S₂ : Set (G × G) := { p : G × G | π₁ ⁅p.2, p.1⁆ ∉ Subgroup.center Q₁ }
  have hS₂_pre : S₂ = πProd ⁻¹' B₂ := by
    ext ⟨x₁, x₂⟩
    change π₁ ⁅x₂, x₁⁆ ∉ Subgroup.center Q₁ ↔ ⁅π₂ (π₁ x₂), π₂ (π₁ x₁)⁆ ≠ 1
    dsimp only [π₂]
    rw [← map_commutatorElement, ← map_commutatorElement, ne_eq, ← MonoidHom.mem_ker,
      QuotientGroup.ker_mk']
  have hS₂_nat : 3 * Nat.card G ^ 2 ≤ 8 * S₂.ncard := by
    have hpre := ncard_preimage_mul_card_of_surjective πProd (hsurj_π.prodMap hsurj_π) B₂
    rw [← hS₂_pre, Nat.card_prod, ← sq, Nat.card_prod, ← sq] at hpre
    nlinarith [pow_pos (Finite.card_pos (α := Q₂)) 2]
  let W : G × G → Set G := fun p ↦ { w : G | ⁅⁅p.2, p.1⁆, w⁻¹⁆ ∉ Subgroup.center G }
  have hW_nat : ∀ p ∈ S₂, Nat.card G ≤ 2 * (W p).ncard := by
    intro p hp
    let U₁ : Set Q₁ := { v : Q₁ | ⁅π₁ ⁅p.2, p.1⁆, v⁆ ≠ 1 }
    have hU₁ := nat_card_le_two_mul_ncard_commutatorElement_ne_one hp
    have hpre₁ := ncard_preimage_mul_card_of_surjective π₁ hsurj₁ U₁
    have himgW : (Equiv.inv G) '' (W p) = π₁ ⁻¹' U₁ := by
      ext w'
      refine ⟨fun ⟨w, hw, hw'⟩ ↦ ?_, fun hw' ↦ ⟨w'⁻¹, ?_, inv_inv w'⟩⟩
      · rw [← hw']
        change ⁅π₁ ⁅p.2, p.1⁆, π₁ w⁻¹⁆ ≠ 1
        dsimp only [π₁]
        rwa [← map_commutatorElement, QuotientGroup.mk'_apply, ne_eq, QuotientGroup.eq_one_iff]
      · change ⁅⁅p.2, p.1⁆, (w'⁻¹)⁻¹⁆ ∉ Subgroup.center G
        dsimp only [π₁] at hw'
        rwa [inv_inv, ← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply,
          map_commutatorElement]
    have hW_pre : (W p).ncard = (π₁ ⁻¹' U₁).ncard := by
      rw [← himgW, Set.ncard_image_of_injective _ (Equiv.inv G).injective]
    nlinarith [Finite.card_pos (α := Q₁)]
  let S₃ : Set ((G × G) × G) := { t | t.1 ∈ S₂ ∧ t.2 ∈ W t.1 }
  have hS₃_nat : S₂.ncard * Nat.card G ≤ 2 * S₃.ncard :=
    ncard_mul_le_of_fiber S₂ W S₃ Prod.mk (fun _ _ _ _ h ↦ Prod.mk.inj h)
      (fun _ hp _ hw ↦ ⟨hp, hw⟩) hW_nat
  let Q₄ : Set (G × G × G × G) :=
    { q : G × G × G × G | ⁅⁅⁅q.2.1, q.1⁆, q.2.2.1⁻¹⁆, q.2.2.2⁆ ≠ 1 }
  have hQ₄_nat : S₃.ncard * Nat.card G ≤ 2 * Q₄.ncard :=
    ncard_mul_le_of_fiber S₃ (fun t ↦ { y : G | ⁅⁅⁅t.1.2, t.1.1⁆, t.2⁻¹⁆, y⁆ ≠ 1 }) Q₄
      (fun t y ↦ (t.1.1, t.1.2, t.2, y))
      (fun ⟨⟨_, _⟩, _⟩ _ ⟨⟨_, _⟩, _⟩ _ h ↦ by
        rcases Prod.mk.inj h with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
        rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩)
      (fun _ _ _ hy ↦ hy)
      (fun _ ht ↦ nat_card_le_two_mul_ncard_commutatorElement_ne_one ht.2)
  have h32_nat : 3 * Nat.card G ^ 4 ≤ 32 * Q₄.ncard := by
    have hpow : Nat.card G ^ 4 = Nat.card G ^ 2 * Nat.card G * Nat.card G := by ring
    rw [hpow]
    nlinarith
  have h32_rat : (3 : ℚ) * (Nat.card G : ℚ) ^ 4 ≤ 32 * (Q₄.ncard : ℚ) := by
    exact_mod_cast h32_nat
  linarith

/-- If a finite group `G` satisfies `(⊤ : Subgroup G).lowerCentralSeries 3 ≠ ⊥`, then
`wordProb G (FreeGroup.engelWord 2) ≤ 95 / 96`. -/
theorem wordProb_engelWord_two_le_of_lowerCentralSeries_three_ne_bot {G : Type*} [Group G]
    [Finite G] (hγ : (⊤ : Subgroup G).lowerCentralSeries 3 ≠ ⊥) :
    wordProb G (FreeGroup.engelWord 2) ≤ 95 / 96 := by
  have hcomb := (le_cast_ncard_quadruple_commutator_ne_one_of_lowerCentralSeries_three_ne_bot
    hγ).trans (cast_ncard_quadruple_commutator_ne_one_le G)
  linarith [le_of_mul_le_mul_right hcomb (pow_pos (Nat.cast_pos.mpr Finite.card_pos) 4)]

/-- If a finite group `G` satisfies `95 / 96 < wordProb G (FreeGroup.engelWord 2)`, then
`(⊤ : Subgroup G).lowerCentralSeries 3 = ⊥`. -/
theorem lowerCentralSeries_three_eq_bot_of_lt_wordProb_engelWord_two {G : Type*} [Group G]
    [Finite G] (h : 95 / 96 < wordProb G (FreeGroup.engelWord 2)) :
    (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ :=
  by_contra fun hne ↦
    not_le_of_gt h (wordProb_engelWord_two_le_of_lowerCentralSeries_three_ne_bot hne)

/-- If a finite group `G` satisfies `95 / 96 < wordProb G (FreeGroup.engelWord 2)`, then `G` is
nilpotent. -/
theorem isNilpotent_of_lt_wordProb_engelWord_two {G : Type*} [Group G] [Finite G]
    (h : 95 / 96 < wordProb G (FreeGroup.engelWord 2)) : IsNilpotent G :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr
    ⟨3, lowerCentralSeries_three_eq_bot_of_lt_wordProb_engelWord_two h⟩

/-- If a finite group `G` satisfies `95 / 96 < wordProb G (FreeGroup.engelWord 2)`, then `G` has
nilpotency class at most `3`. -/
theorem nilpotencyClass_le_three_of_lt_wordProb_engelWord_two {G : Type*} [Group G] [Finite G]
    (h : 95 / 96 < wordProb G (FreeGroup.engelWord 2)) : Group.nilpotencyClass G ≤ 3 := by
  have hnil := isNilpotent_of_lt_wordProb_engelWord_two h
  exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
    (lowerCentralSeries_three_eq_bot_of_lt_wordProb_engelWord_two h)

/-! ### 4. Class-`3` Triple-Commutator Trilinearity and the `7 / 8` Polarization Bound -/

section ClassThreeTrilinearity

variable {G : Type*} [Group G]

private lemma comm_mem_lowerCentralSeries_one (a b : G) :
    ⁅a, b⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 1 := by
  rw [Subgroup.top_lowerCentralSeries_one]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

/-- When `(⊤ : Subgroup G).lowerCentralSeries 3 = ⊥`, every triple commutator `⁅⁅x, u⁆, v⁆`
lies in `Subgroup.center G`. -/
theorem commutatorElement_commutatorElement_mem_center_of_lowerCentralSeries_three_eq_bot
    (hγ : (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥) (x u v : G) :
    ⁅⁅x, u⁆, v⁆ ∈ Subgroup.center G := by
  refine lowerCentralSeries_two_le_center_iff.mpr hγ ?_
  rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.lowerCentralSeries_succ]
  exact Subgroup.commutator_mem_commutator (comm_mem_lowerCentralSeries_one x u)
    (Subgroup.mem_top v)

private lemma commutatorElement_mul_left_of_mem_lowerCentralSeries_one
    (hγ : (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥) (a : G) {b : G}
    (hb : b ∈ (⊤ : Subgroup G).lowerCentralSeries 1) (v : G) : ⁅a * b, v⁆ = ⁅a, v⁆ * ⁅b, v⁆ := by
  have hbv : ⁅b, v⁆ ∈ Subgroup.center G := lowerCentralSeries_two_le_center_iff.mpr hγ <| by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator hb (Subgroup.mem_top v)
  rw [commutatorElement_mul_left_eq_conj_mul, Subgroup.mem_center_iff.mp hbv a,
    mul_inv_cancel_right]
  exact (Subgroup.mem_center_iff.mp hbv ⁅a, v⁆).symm

/-- First-slot multiplicativity of triple commutators when `γ₃(G) = ⊥`:
`⁅⁅x₁ * x₂, u⁆, v⁆ = ⁅⁅x₁, u⁆, v⁆ * ⁅⁅x₂, u⁆, v⁆`. -/
theorem commutatorElement_commutatorElement_mul_left
    (hγ : (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥) (x₁ x₂ u v : G) :
    ⁅⁅x₁ * x₂, u⁆, v⁆ = ⁅⁅x₁, u⁆, v⁆ * ⁅⁅x₂, u⁆, v⁆ := by
  let z : G := ⁅x₁, ⁅x₂, u⁆⁆
  have hsplit : ⁅x₁ * x₂, u⁆ = z * ⁅x₂, u⁆ * ⁅x₁, u⁆ := by
    dsimp only [z]; simp only [commutatorElement_def]; group
  have hz_cent : z ∈ Subgroup.center G := by
    dsimp only [z]; rw [← commutatorElement_inv ⁅x₂, u⁆ x₁]
    exact inv_mem
      (commutatorElement_commutatorElement_mem_center_of_lowerCentralSeries_three_eq_bot
        hγ x₂ u x₁)
  have hzv : ⁅z, v⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz_cent v).symm
  have hx₂v_cent :=
    commutatorElement_commutatorElement_mem_center_of_lowerCentralSeries_three_eq_bot hγ x₂ u v
  rw [hsplit, commutatorElement_mul_left_of_mem_lowerCentralSeries_one hγ _
      (comm_mem_lowerCentralSeries_one x₁ u) v,
    commutatorElement_mul_left_of_mem_lowerCentralSeries_one hγ z
      (comm_mem_lowerCentralSeries_one x₂ u) v, hzv, one_mul]
  exact (Subgroup.mem_center_iff.mp hx₂v_cent ⁅⁅x₁, u⁆, v⁆).symm

/-- Second-slot multiplicativity of triple commutators when `γ₃(G) = ⊥`:
`⁅⁅x, u₁ * u₂⁆, v⁆ = ⁅⁅x, u₁⁆, v⁆ * ⁅⁅x, u₂⁆, v⁆`. -/
theorem commutatorElement_commutatorElement_mul_mid
    (hγ : (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥) (x u₁ u₂ v : G) :
    ⁅⁅x, u₁ * u₂⁆, v⁆ = ⁅⁅x, u₁⁆, v⁆ * ⁅⁅x, u₂⁆, v⁆ := by
  let z : G := ⁅u₁, ⁅x, u₂⁆⁆
  have hsplit : ⁅x, u₁ * u₂⁆ = ⁅x, u₁⁆ * (z * ⁅x, u₂⁆) := by
    dsimp only [z]; simp only [commutatorElement_def]; group
  have hz_cent : z ∈ Subgroup.center G := by
    dsimp only [z]; rw [← commutatorElement_inv ⁅x, u₂⁆ u₁]
    exact inv_mem
      (commutatorElement_commutatorElement_mem_center_of_lowerCentralSeries_three_eq_bot
        hγ x u₂ u₁)
  have hzv : ⁅z, v⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz_cent v).symm
  rw [hsplit, commutatorElement_mul_left_of_mem_lowerCentralSeries_one hγ _
      (mul_mem (comm_mem_lowerCentralSeries_one u₁ ⁅x, u₂⁆)
        (comm_mem_lowerCentralSeries_one x u₂)) v,
    commutatorElement_mul_left_of_mem_lowerCentralSeries_one hγ z
      (comm_mem_lowerCentralSeries_one x u₂) v, hzv, one_mul]

/-- Third-slot multiplicativity of triple commutators when `γ₃(G) = ⊥`:
`⁅⁅x, u⁆, v₁ * v₂⁆ = ⁅⁅x, u⁆, v₁⁆ * ⁅⁅x, u⁆, v₂⁆`. -/
theorem commutatorElement_commutatorElement_mul_right
    (hγ : (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥) (x u v₁ v₂ : G) :
    ⁅⁅x, u⁆, v₁ * v₂⁆ = ⁅⁅x, u⁆, v₁⁆ * ⁅⁅x, u⁆, v₂⁆ := by
  have hcent :=
    commutatorElement_commutatorElement_mem_center_of_lowerCentralSeries_three_eq_bot hγ x u v₂
  have hconj : ⁅⁅x, u⁆, v₁ * v₂⁆ = ⁅⁅x, u⁆, v₁⁆ * (v₁ * ⁅⁅x, u⁆, v₂⁆ * v₁⁻¹) := by
    simp only [commutatorElement_def]; group
  rw [hconj, Subgroup.mem_center_iff.mp hcent v₁, mul_inv_cancel_right]

end ClassThreeTrilinearity

private lemma two_mul_card_ker_le_of_ne_one {G : Type*} [Group G] [Finite G]
    (f : G →* G) {x₀ : G} (hx₀ : f x₀ ≠ 1) : 2 * Nat.card ↥f.ker ≤ Nat.card G := by
  have hker_ne : f.ker ≠ ⊤ := fun htop ↦
    hx₀ (MonoidHom.mem_ker.mp (by rw [htop]; exact Subgroup.mem_top x₀))
  have hidx_pos : 0 < f.ker.index := Subgroup.index_pos
  have hidx_ne1 : f.ker.index ≠ 1 := mt Subgroup.index_eq_one.mp hker_ne
  exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ f.ker.index)).trans
    (by rw [mul_comm, f.ker.card_mul_index])

private lemma nat_card_le_two_mul_ncard_apply_ne_of_ne_one {G : Type*} [Group G] [Finite G]
    (f : G →* G) {z : G} (hz : z ≠ 1) : Nat.card G ≤ 2 * { u : G | f u ≠ z }.ncard := by
  let F : Set G := { u : G | f u = z }
  have hF : 2 * F.ncard ≤ Nat.card G := by
    rcases F.eq_empty_or_nonempty with hemp | ⟨u₁, hu₁⟩
    · rw [hemp, Set.ncard_empty, mul_zero]; exact Nat.zero_le _
    · rw [Set.mem_ofPred_eq] at hu₁
      have himg : (fun x : G ↦ u₁ * x) '' (f.ker : Set G) = F := by
        ext u
        refine ⟨fun ⟨k, hk, hku⟩ ↦ ?_, fun hu ↦ ⟨u₁⁻¹ * u, ?_, mul_inv_cancel_left u₁ u⟩⟩
        · rw [← hku, Set.mem_ofPred_eq, map_mul, MonoidHom.mem_ker.mp hk, mul_one, hu₁]
        · change f (u₁⁻¹ * u) = 1
          rw [map_mul, map_inv, hu₁, Set.mem_ofPred_eq.mp hu, inv_mul_cancel]
      have hF_card : F.ncard = Nat.card ↥f.ker := by
        rw [← himg, Set.ncard_image_of_injective _ (mul_right_injective u₁),
          ← Nat.card_coe_set_eq]
        rfl
      exact hF_card ▸ two_mul_card_ker_le_of_ne_one f (hu₁.symm ▸ hz)
  have hsum : F.ncard + Fᶜ.ncard = Nat.card G := F.ncard_add_ncard_compl
  change Nat.card G ≤ 2 * Fᶜ.ncard; omega

/-- **Polarization lower bound in nilpotency class at most `3`**: if a finite group `G` satisfies
`(⊤ : Subgroup G).lowerCentralSeries 3 = ⊥` and is not `2`-Engel, then at least
`(1 / 8) * (Nat.card G : ℚ) ^ 2` ordered pairs `(x, y) : G × G` satisfy
`engelCommutator x y 2 ≠ 1`. -/
theorem le_cast_ncard_engelCommutator_two_ne_one_of_lowerCentralSeries_three_eq_bot
    {G : Type*} [Group G] [Finite G] (hγ : (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥)
    (hG : ¬ IsBoundedEngel 2 G) :
    (1 / 8 : ℚ) * (Nat.card G : ℚ) ^ 2 ≤
      ({ p : G × G | engelCommutator p.1 p.2 2 ≠ 1 }.ncard : ℚ) := by
  rw [isBoundedEngel_iff] at hG; push Not at hG
  obtain ⟨x₀, y₀, hc₀_engel⟩ := hG
  let c₀ : G := ⁅⁅x₀, y₀⁆, y₀⁆
  have hc₀ : c₀ ≠ 1 := by simpa only [engelCommutator_succ, engelCommutator_zero] using hc₀_engel
  let ψ : G →* G :=
    { toFun := fun u ↦ ⁅⁅x₀, u⁆, y₀⁆ * ⁅⁅x₀, y₀⁆, u⁆
      map_one' := by
        rw [commutatorElement_one_right, commutatorElement_one_left, commutatorElement_one_right,
          mul_one]
      map_mul' := fun u₁ u₂ ↦ by
        rw [commutatorElement_commutatorElement_mul_mid hγ x₀ u₁ u₂ y₀,
          commutatorElement_commutatorElement_mul_right hγ x₀ y₀ u₁ u₂]
        have hcent :=
          commutatorElement_commutatorElement_mem_center_of_lowerCentralSeries_three_eq_bot
            hγ x₀ u₂ y₀
        calc (⁅⁅x₀, u₁⁆, y₀⁆ * ⁅⁅x₀, u₂⁆, y₀⁆) * (⁅⁅x₀, y₀⁆, u₁⁆ * ⁅⁅x₀, y₀⁆, u₂⁆)
            = ⁅⁅x₀, u₁⁆, y₀⁆ * (⁅⁅x₀, u₂⁆, y₀⁆ * ⁅⁅x₀, y₀⁆, u₁⁆) * ⁅⁅x₀, y₀⁆, u₂⁆ := by
                simp only [mul_assoc]
          _ = (⁅⁅x₀, u₁⁆, y₀⁆ * ⁅⁅x₀, y₀⁆, u₁⁆) * (⁅⁅x₀, u₂⁆, y₀⁆ * ⁅⁅x₀, y₀⁆, u₂⁆) := by
                rw [(Subgroup.mem_center_iff.mp hcent ⁅⁅x₀, y₀⁆, u₁⁆).symm]
                simp only [mul_assoc] }
  let qMap : G → G := fun y ↦ ⁅⁅x₀, y⁆, y⁆
  have hpolar : ∀ u : G, qMap (u * y₀) = qMap u * ψ u * c₀ := fun u ↦ by
    dsimp only [qMap, ψ, c₀, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [commutatorElement_commutatorElement_mul_mid hγ x₀ u y₀ (u * y₀),
      commutatorElement_commutatorElement_mul_right hγ x₀ u u y₀,
      commutatorElement_commutatorElement_mul_right hγ x₀ y₀ u y₀]
    simp only [mul_assoc]
  have hFc := nat_card_le_two_mul_ncard_apply_ne_of_ne_one ψ (inv_ne_one.mpr hc₀)
  let Y : Set G := { y : G | qMap y ≠ 1 }
  have hsub_Y : { u : G | ψ u ≠ c₀⁻¹ } ⊆ Y ∪ (Equiv.mulRight y₀⁻¹) '' Y := fun u hu ↦ by
    rw [Set.mem_ofPred_eq] at hu
    by_cases hqu : qMap u = 1
    · refine Or.inr ⟨u * y₀, fun hquy ↦ hu (eq_inv_of_mul_eq_one_left ?_),
        mul_inv_cancel_right u y₀⟩
      have hp := hpolar u; rw [hquy, hqu, one_mul] at hp; exact hp.symm
    · exact Or.inl hqu
  have hY_ge : Nat.card G ≤ 4 * Y.ncard := by
    have hunion := (Set.ncard_le_ncard hsub_Y).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_image_of_injective _ (Equiv.mulRight y₀⁻¹).injective] at hunion; omega
  let X : G → Set G := fun y ↦ { x : G | engelCommutator x y 2 ≠ 1 }
  have hX_ge : ∀ y ∈ Y, Nat.card G ≤ 2 * (X y).ncard := fun y hy ↦ by
    let φy : G →* G :=
      ⟨⟨fun x ↦ ⁅⁅x, y⁆, y⁆, by rw [commutatorElement_one_left, commutatorElement_one_left]⟩,
        fun x₁ x₂ ↦ commutatorElement_commutatorElement_mul_left hγ x₁ x₂ y y⟩
    let K : Set G := { x : G | φy x = 1 }
    have hK_nat : K.ncard = Nat.card ↥φy.ker := by
      change (φy.ker : Set G).ncard = Nat.card ↥φy.ker; rw [← Nat.card_coe_set_eq]; rfl
    have hK_le : 2 * K.ncard ≤ Nat.card G :=
      hK_nat ▸ two_mul_card_ker_le_of_ne_one φy (x₀ := x₀) hy
    have hsum : K.ncard + Kᶜ.ncard = Nat.card G := K.ncard_add_ncard_compl
    have hX_eq : X y = Kᶜ := by
      ext x
      rw [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_ofPred_eq, engelCommutator_succ,
        engelCommutator_succ, engelCommutator_zero]; rfl
    rw [hX_eq]; omega
  let N₂ : Set (G × G) := { p : G × G | engelCommutator p.1 p.2 2 ≠ 1 }
  have hYN₂ : Y.ncard * Nat.card G ≤ 2 * N₂.ncard :=
    ncard_mul_le_of_fiber Y X N₂ (fun y x ↦ (x, y))
      (fun _ _ _ _ h ↦ ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩) (fun _ _ _ hx ↦ hx) hX_ge
  have h8_nat : Nat.card G ^ 2 ≤ 8 * N₂.ncard := by nlinarith
  have h8_rat : (Nat.card G : ℚ) ^ 2 ≤ 8 * (N₂.ncard : ℚ) := by exact_mod_cast h8_nat
  linarith

/-- **The `7 / 8` bound in nilpotency class at most `3`**: if a finite group `G` satisfies
`(⊤ : Subgroup G).lowerCentralSeries 3 = ⊥` and is not `2`-Engel, then
`wordProb G (FreeGroup.engelWord 2) ≤ 7 / 8`. -/
theorem wordProb_engelWord_two_le_seven_eighths_of_lowerCentralSeries_three_eq_bot
    {G : Type*} [Group G] [Finite G] (hγ : (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥)
    (hG : ¬ IsBoundedEngel 2 G) : wordProb G (FreeGroup.engelWord 2) ≤ 7 / 8 := by
  have hlow := le_cast_ncard_engelCommutator_two_ne_one_of_lowerCentralSeries_three_eq_bot hγ hG
  rw [cast_ncard_engelCommutator_ne_one G 2] at hlow
  linarith [le_of_mul_le_mul_right hlow (pow_pos (Nat.cast_pos.mpr Finite.card_pos) 2)]

/-! ### 5. The `95 / 96` Probability Gap for `2`-Engel Groups and Finite Benchmarks -/

/-- **Delizia–Jezernik–Moravec–Nicotera `2`-Engel probability gap (`95 / 96` theorem)**: every
finite group `G` that is not `2`-Engel (`¬ IsBoundedEngel 2 G`) satisfies
`wordProb G (FreeGroup.engelWord 2) ≤ 95 / 96`. -/
theorem wordProb_engelWord_two_le_of_not_isBoundedEngel {G : Type*} [Group G] [Finite G]
    (hG : ¬ IsBoundedEngel 2 G) : wordProb G (FreeGroup.engelWord 2) ≤ 95 / 96 := by
  by_cases hγ : (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥
  · linarith [wordProb_engelWord_two_le_seven_eighths_of_lowerCentralSeries_three_eq_bot hγ hG]
  · exact wordProb_engelWord_two_le_of_lowerCentralSeries_three_ne_bot hγ

/-- Verbal-identity form of the `95 / 96` probability gap: every finite group `G` that does not
satisfy the identity `FreeGroup.engelWord 2` has
`wordProb G (FreeGroup.engelWord 2) ≤ 95 / 96`. -/
theorem wordProb_engelWord_two_le_of_not_satisfiesIdentity {G : Type*} [Group G] [Finite G]
    (hG : ¬ SatisfiesIdentity G (FreeGroup.engelWord 2)) :
    wordProb G (FreeGroup.engelWord 2) ≤ 95 / 96 :=
  wordProb_engelWord_two_le_of_not_isBoundedEngel (mt (satisfiesIdentity_engelWord_iff 2).mpr hG)

/-- A finite group `G` satisfies `95 / 96 < wordProb G (FreeGroup.engelWord 2)` if and only if `G`
is a `2`-Engel group (`IsBoundedEngel 2 G`). -/
theorem ninety_five_ninety_sixths_lt_wordProb_engelWord_two_iff {G : Type*} [Group G] [Finite G] :
    95 / 96 < wordProb G (FreeGroup.engelWord 2) ↔ IsBoundedEngel 2 G := by
  refine ⟨fun hlt ↦ by_contra fun hG ↦
      not_le_of_gt hlt (wordProb_engelWord_two_le_of_not_isBoundedEngel hG), fun hG ↦ ?_⟩
  rw [IsBoundedEngel.wordProb_engelWord_eq_one hG]; norm_num

/-- Three-way characterization of the `(95 / 96, 1]` gap for the `2`-Engel word on a finite group
`G`:
1. `95 / 96 < wordProb G (FreeGroup.engelWord 2)`;
2. `wordProb G (FreeGroup.engelWord 2) = 1`;
3. `IsBoundedEngel 2 G`. -/
theorem tfae_wordProb_engelWord_two_gap {G : Type*} [Group G] [Finite G] :
    List.TFAE [95 / 96 < wordProb G (FreeGroup.engelWord 2),
      wordProb G (FreeGroup.engelWord 2) = 1, IsBoundedEngel 2 G] := by
  tfae_have 1 ↔ 3 := ninety_five_ninety_sixths_lt_wordProb_engelWord_two_iff
  tfae_have 2 ↔ 3 := wordProb_engelWord_eq_one_iff
  tfae_finish

end PaperLib.Group

namespace PaperLib.DihedralGroup

open _root_.DihedralGroup

private lemma exists_commutatorElement_eq_r_two_mul (a b : DihedralGroup 8) :
    ∃ k : ZMod 8, ⁅a, b⁆ = r (2 * k) := by
  rcases a with i | i <;> rcases b with j | j
  · exact ⟨0, by
      simp only [commutatorElement_def, r_mul_r, inv_r, mul_zero]; exact congrArg r (by ring)⟩
  · exact ⟨i, by
      simp only [commutatorElement_def, r_mul_sr, inv_r, inv_sr, sr_mul_r, sr_mul_sr]
      exact congrArg r (by ring)⟩
  · exact ⟨-j, by
      simp only [commutatorElement_def, sr_mul_r, inv_sr, inv_r, sr_mul_sr, r_mul_r]
      exact congrArg r (by ring)⟩
  · exact ⟨j - i, by
      simp only [commutatorElement_def, inv_sr, sr_mul_sr, r_mul_sr]; exact congrArg r (by ring)⟩

private lemma exists_commutatorElement_r_two_mul_eq_r_four_mul (k : ZMod 8)
    (c : DihedralGroup 8) : ∃ t : ZMod 8, ⁅r (2 * k), c⁆ = r (4 * t) := by
  rcases c with m | m
  · exact ⟨0, by
      simp only [commutatorElement_def, r_mul_r, inv_r, mul_zero]; exact congrArg r (by ring)⟩
  · exact ⟨k, by
      simp only [commutatorElement_def, r_mul_sr, inv_r, inv_sr, sr_mul_r, sr_mul_sr]
      exact congrArg r (by ring)⟩

private lemma commutatorElement_r_four_mul_eq_one (t : ZMod 8) (d : DihedralGroup 8) :
    ⁅r (4 * t), d⁆ = 1 := by
  rw [one_def]
  rcases d with n | n
  · simp only [commutatorElement_def, r_mul_r, inv_r]; exact congrArg r (by ring)
  · simp only [commutatorElement_def, r_mul_sr, inv_r, inv_sr, sr_mul_r, sr_mul_sr]
    have h80 : (8 : ZMod 8) = 0 := by decide
    exact congrArg r ((by ring : n - (n - 4 * t + -(4 * t)) = (8 : ZMod 8) * t).trans
      (by rw [h80, zero_mul]))

/-- The dihedral group `DihedralGroup 8` of order `16` satisfies
`(⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 3 = ⊥` (nilpotency class `3`, while
`DihedralGroup.not_isBoundedEngel_two_eight` shows it is not `2`-Engel). -/
theorem lowerCentralSeries_three_eight :
    (⊤ : Subgroup (DihedralGroup 8)).lowerCentralSeries 3 = ⊥ :=
  lowerCentralSeries_three_eq_bot_iff_forall_quadruple.mpr fun x₁ x₂ w y ↦ by
    obtain ⟨k, hk⟩ := exists_commutatorElement_eq_r_two_mul x₂ x₁
    obtain ⟨t, ht⟩ := exists_commutatorElement_r_two_mul_eq_r_four_mul k w
    rw [hk, ht]; exact commutatorElement_r_four_mul_eq_one t y

private def subtypeSumEquiv {α β : Type*} (P : α ⊕ β → Prop) :
    { s : α ⊕ β // P s } ≃ { a : α // P (Sum.inl a) } ⊕ { b : β // P (Sum.inr b) } where
  toFun | ⟨Sum.inl a, ha⟩ => Sum.inl ⟨a, ha⟩ | ⟨Sum.inr b, hb⟩ => Sum.inr ⟨b, hb⟩
  invFun | Sum.inl ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩ | Sum.inr ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩
  left_inv | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, _⟩ => rfl
  right_inv | Sum.inl ⟨_, _⟩ => rfl | Sum.inr ⟨_, _⟩ => rfl

/-- The dihedral group `DihedralGroup 8` of order `16` has `2`-Engel word satisfaction probability
`3 / 4` (`192` satisfying ordered pairs out of `256`), providing an exact class-`3` non-`2`-Engel
benchmark below `7 / 8`. -/
theorem wordProb_engelWord_two_eight :
    PaperLib.Group.wordProb (DihedralGroup 8) (PaperLib.FreeGroup.engelWord 2) = 3 / 4 := by
  rw [PaperLib.Group.wordProb_engelWord_eq, DihedralGroup.nat_card]
  let eD8 : ZMod 8 ⊕ ZMod 8 ≃ DihedralGroup 8 :=
    ⟨Sum.elim r sr, fun | r i => .inl i | sr i => .inr i,
      fun | .inl _ | .inr _ => rfl, fun | r _ | sr _ => rfl⟩
  let eQuadrant :
      ((ZMod 8 × ZMod 8) ⊕ (ZMod 8 × ZMod 8)) ⊕
        ((ZMod 8 × ZMod 8) ⊕ (ZMod 8 × ZMod 8)) ≃
      DihedralGroup 8 × DihedralGroup 8 :=
    ((Equiv.sumCongr (Equiv.prodSumDistrib _ _ _) (Equiv.prodSumDistrib _ _ _)).symm.trans
      (Equiv.sumProdDistrib _ _ _).symm).trans (eD8.prodCongr eD8)
  let P : (((ZMod 8 × ZMod 8) ⊕ (ZMod 8 × ZMod 8)) ⊕
      ((ZMod 8 × ZMod 8) ⊕ (ZMod 8 × ZMod 8))) → Prop :=
    fun q ↦ engelCommutator (eQuadrant q).1 (eQuadrant q).2 2 = 1
  have hcongr :
      Nat.card { p : DihedralGroup 8 × DihedralGroup 8 // engelCommutator p.1 p.2 2 = 1 } =
        Nat.card { q // P q } :=
    Nat.card_congr (Equiv.subtypeEquiv eQuadrant.symm fun p ↦ by
      dsimp only [P]; rw [eQuadrant.apply_symm_apply])
  have hsplit : Nat.card { q // P q } =
      Fintype.card { p : ZMod 8 × ZMod 8 // engelCommutator (r p.1) (r p.2) 2 = 1 } +
      Fintype.card { p : ZMod 8 × ZMod 8 // engelCommutator (r p.1) (sr p.2) 2 = 1 } +
      (Fintype.card { p : ZMod 8 × ZMod 8 // engelCommutator (sr p.1) (r p.2) 2 = 1 } +
       Fintype.card { p : ZMod 8 × ZMod 8 // engelCommutator (sr p.1) (sr p.2) 2 = 1 }) := by
    have eAll := (subtypeSumEquiv P).trans
      (Equiv.sumCongr (subtypeSumEquiv fun s ↦ P (Sum.inl s))
        (subtypeSumEquiv fun s ↦ P (Sum.inr s)))
    rw [Nat.card_congr eAll, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_sum]
    rfl
  have c1 : Fintype.card
      { p : ZMod 8 × ZMod 8 // engelCommutator (r p.1) (r p.2) 2 = 1 } = 64 := by decide
  have c2 : Fintype.card
      { p : ZMod 8 × ZMod 8 // engelCommutator (r p.1) (sr p.2) 2 = 1 } = 32 := by decide
  have c3 : Fintype.card
      { p : ZMod 8 × ZMod 8 // engelCommutator (sr p.1) (r p.2) 2 = 1 } = 64 := by decide
  have c4 : Fintype.card
      { p : ZMod 8 × ZMod 8 // engelCommutator (sr p.1) (sr p.2) 2 = 1 } = 32 := by decide
  rw [hcongr, hsplit, c1, c2, c3, c4]
  norm_num

end PaperLib.DihedralGroup

namespace PaperLib.Equiv.Perm

/-- The symmetric group `Equiv.Perm (Fin 3)` of order `6` satisfies
`(⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries 3 ≠ ⊥`, providing a non-nilpotent
benchmark outside class `3` (with `PaperLib.Equiv.Perm.wordProb_engelWord_two_fin_three` giving
`2 / 3 ≤ 95 / 96`). -/
theorem lowerCentralSeries_three_fin_three_ne_bot :
    (⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries 3 ≠ ⊥ := by
  intro hbot
  have hmem :
      engelCommutator (finRotate 3) (Equiv.swap (0 : Fin 3) 1) 3 ∈
        (⊤ : Subgroup (Equiv.Perm (Fin 3))).lowerCentralSeries 3 :=
    engelCommutator_mem_lowerCentralSeries (finRotate 3) (Equiv.swap (0 : Fin 3) 1) 3
  rw [hbot, Subgroup.mem_bot] at hmem
  have h2 : engelCommutator (finRotate 3) (Equiv.swap (0 : Fin 3) 1) 2 = finRotate 3 := by decide
  rw [engelCommutator_succ, h2] at hmem
  have hne : ⁅finRotate 3, Equiv.swap (0 : Fin 3) 1⁆ ≠ 1 := by decide
  exact hne hmem

end PaperLib.Equiv.Perm

end
