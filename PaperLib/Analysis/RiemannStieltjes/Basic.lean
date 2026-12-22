module

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic

/-!
# One-Dimensional Riemann–Stieltjes and Darboux–Stieltjes Integration: Refinements and Algebra

This module develops subdivision refinements, tagged Riemann–Stieltjes sums, lower and upper
Darboux–Stieltjes sums, monotone refinement sandwiching, refinement-directed Riemann–Stieltjes
integrability, lower and upper Darboux–Stieltjes integrals, uniqueness, congruence, and complete
bilinear algebra in both the integrand `f` and the integrator `g` on compact intervals `[a, b]`.

## Main declarations

- `IntervalSubdivision.IsRefinement`, `IntervalSubdivision.refine`,
  `IntervalSubdivision.isRefinement_refine_left`, `IntervalSubdivision.isRefinement_refine_right`:
  the node-inclusion refinement preorder on `IntervalSubdivision a b` and the canonical node-union
  common refinement.
- `IntervalSubdivision.IsTag`, `IntervalSubdivision.taggedStieltjesSum`,
  `IntervalSubdivision.lowerStieltjesSum`, `IntervalSubdivision.upperStieltjesSum`:
  cell tags `ξ k ∈ [P.pts k.castSucc, P.pts k.succ]`, tagged Riemann–Stieltjes sums, and lower and
  upper Darboux–Stieltjes sums, together with cell-image boundedness guards, Darboux sandwiching,
  monotonicity of lower and upper sums under refinement (`IsRefinement.lowerStieltjesSum_le`,
  `IsRefinement.upperStieltjesSum_le`), and `lowerStieltjesSum_le_upperStieltjesSum_any`.
- `MeasureTheory.IsBoundedOnIcc`, `MeasureTheory.HasRiemannStieltjesIntegral`,
  `MeasureTheory.RiemannStieltjesIntegrableOn`, `MeasureTheory.riemannStieltjesIntegral`,
  `MeasureTheory.lowerRiemannStieltjesIntegral`, `MeasureTheory.upperRiemannStieltjesIntegral`:
  boundedness on `[a, b]`, refinement-filter Riemann–Stieltjes integrability and integral value,
  lower and upper Darboux–Stieltjes integrals, uniqueness
  (`MeasureTheory.HasRiemannStieltjesIntegral.unique`),
  `MeasureTheory.lowerRiemannStieltjesIntegral_le_upperRiemannStieltjesIntegral`, elementary
  evaluations, congruence on `[a, b]`, and bilinear algebra in `(f, g)`.

## References

* Milan Pasteka, *On statistical independence and density independence*, arXiv:2411.02357 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Set

namespace IntervalSubdivision

section RefinementAndTags
variable {a b : ℝ}

/-- Subdivision `Q` refines `P` if every node of `P` appears among the nodes of `Q`. -/
def IsRefinement (Q P : IntervalSubdivision a b) : Prop :=
  ∀ i : Fin (P.n + 1), ∃ j : Fin (Q.n + 1), Q.pts j = P.pts i

/-- Explicit unfolding of `IntervalSubdivision.IsRefinement`. -/
theorem isRefinement_def (Q P : IntervalSubdivision a b) :
    Q.IsRefinement P = ∀ i : Fin (P.n + 1), ∃ j : Fin (Q.n + 1), Q.pts j = P.pts i := by rfl

@[grind =]
theorem isRefinement_iff (Q P : IntervalSubdivision a b) :
    Q.IsRefinement P ↔ ∀ i : Fin (P.n + 1), ∃ j : Fin (Q.n + 1), Q.pts j = P.pts i := by rfl

/-- Every finite subdivision refines itself. -/
@[simp]
theorem isRefinement_refl (P : IntervalSubdivision a b) : P.IsRefinement P :=
  fun i ↦ ⟨i, rfl⟩

/-- Transitivity of subdivision refinement. -/
theorem IsRefinement.trans {R Q P : IntervalSubdivision a b}
    (hRQ : R.IsRefinement Q) (hQP : Q.IsRefinement P) : R.IsRefinement P := by
  intro i
  obtain ⟨j, hj⟩ := hQP i
  obtain ⟨k, hk⟩ := hRQ j
  exact ⟨k, hk.trans hj⟩

/-- On `[a, b]` with `a = b`, every node of `P` equals `a`. -/
theorem pts_eq_of_eq (h : a = b) (P : IntervalSubdivision a b) (i : Fin (P.n + 1)) :
    P.pts i = a :=
  le_antisymm ((P.pts_mem_Icc i).2.trans_eq h.symm) (P.pts_mem_Icc i).1

/-- On `[a, b]` with `a = b`, all nodes equal `a` and every subdivision refines every other. -/
theorem isRefinement_of_eq (h : a = b) (Q P : IntervalSubdivision a b) : Q.IsRefinement P :=
  fun i ↦ ⟨0, Q.pts_zero.trans (pts_eq_of_eq h P i).symm⟩

private noncomputable def refineOfNe (P Q : IntervalSubdivision a b) (h : a ≠ b) :
    IntervalSubdivision a b := by
  classical
  let S : Finset ℝ := Finset.univ.image P.pts ∪ Finset.univ.image Q.pts
  have haS : a ∈ S := Finset.mem_union.mpr <| Or.inl <|
    Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, P.pts_zero⟩
  have hbS : b ∈ S := Finset.mem_union.mpr <| Or.inl <|
    Finset.mem_image.mpr ⟨Fin.last P.n, Finset.mem_univ _, P.pts_last⟩
  have hcard2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨a, haS, b, hbS, h⟩
  have hcard_eq : S.card = S.card - 1 + 1 := (Nat.sub_add_cancel (by omega)).symm
  let emb := S.orderEmbOfFin hcard_eq
  have hmem : ∀ x ∈ S, x ∈ Icc a b := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxP | hxQ
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxP; exact P.pts_mem_Icc i
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxQ; exact Q.pts_mem_Icc j
  exact
    { n := S.card - 1
      hn := Nat.sub_pos_of_lt hcard2
      pts := emb
      monotone := emb.monotone
      pts_zero := by
        have h0 : emb 0 ∈ Icc a b := hmem _ (S.orderEmbOfFin_mem hcard_eq 0)
        obtain ⟨k, hk⟩ : a ∈ range emb := by rwa [Finset.range_orderEmbOfFin]
        exact le_antisymm ((emb.monotone (Fin.zero_le k)).trans_eq hk) h0.1
      pts_last := by
        have hl : emb (Fin.last (S.card - 1)) ∈ Icc a b :=
          hmem _ (S.orderEmbOfFin_mem hcard_eq _)
        obtain ⟨k, hk⟩ : b ∈ range emb := by rwa [Finset.range_orderEmbOfFin]
        exact le_antisymm hl.2 (hk.symm.trans_le (emb.monotone (Fin.le_last k))) }

private lemma range_pts_refineOfNe (P Q : IntervalSubdivision a b) (h : a ≠ b) :
    range (refineOfNe P Q h).pts = range P.pts ∪ range Q.pts := by
  classical
  let S : Finset ℝ := Finset.univ.image P.pts ∪ Finset.univ.image Q.pts
  have haS : a ∈ S := Finset.mem_union.mpr <| Or.inl <|
    Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, P.pts_zero⟩
  have hbS : b ∈ S := Finset.mem_union.mpr <| Or.inl <|
    Finset.mem_image.mpr ⟨Fin.last P.n, Finset.mem_univ _, P.pts_last⟩
  have hcard2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨a, haS, b, hbS, h⟩
  have hcard_eq : S.card = S.card - 1 + 1 := (Nat.sub_add_cancel (by omega)).symm
  change range (S.orderEmbOfFin hcard_eq) = range P.pts ∪ range Q.pts
  rw [Finset.range_orderEmbOfFin]
  simp [S, Finset.coe_union, Finset.coe_image]

/-- Canonical common refinement of two finite subdivisions `P` and `Q` of `[a, b]`, returning `P`
when `a = b` and the strictly increasing node-union subdivision when `a ≠ b`. -/
noncomputable def refine (P Q : IntervalSubdivision a b) : IntervalSubdivision a b := by
  classical
  exact if h : a = b then P else refineOfNe P Q h

/-- The common refinement `P.refine Q` refines `P`. -/
theorem isRefinement_refine_left (P Q : IntervalSubdivision a b) :
    (P.refine Q).IsRefinement P := by
  classical
  rw [refine]
  split_ifs with h
  · exact isRefinement_refl P
  · intro i
    have hmem : P.pts i ∈ range (refineOfNe P Q h).pts := by
      rw [range_pts_refineOfNe]; exact Or.inl ⟨i, rfl⟩
    exact hmem

/-- The common refinement `P.refine Q` refines `Q`. -/
theorem isRefinement_refine_right (P Q : IntervalSubdivision a b) :
    (P.refine Q).IsRefinement Q := by
  classical
  rw [refine]
  split_ifs with h
  · exact isRefinement_of_eq h P Q
  · intro j
    have hmem : Q.pts j ∈ range (refineOfNe P Q h).pts := by
      rw [range_pts_refineOfNe]; exact Or.inr ⟨j, rfl⟩
    exact hmem

/-- When `a < b`, the nodes of `P.refine Q` are strictly increasing. -/
theorem strictMono_refine (hab : a < b) (P Q : IntervalSubdivision a b) :
    StrictMono (P.refine Q).pts := by
  classical
  have hne : a ≠ b := hab.ne
  have heq : P.refine Q = refineOfNe P Q hne := by simp [refine, hne]
  rw [heq]
  exact OrderEmbedding.strictMono _

/-- Every node of `P.refine Q` comes from either a node of `P` or a node of `Q`. -/
theorem pts_refine_mem (P Q : IntervalSubdivision a b) (k : Fin ((P.refine Q).n + 1)) :
    (∃ i : Fin (P.n + 1), (P.refine Q).pts k = P.pts i) ∨
      (∃ j : Fin (Q.n + 1), (P.refine Q).pts k = Q.pts j) := by
  classical
  by_cases h : a = b
  · exact Or.inl ⟨0, (pts_eq_of_eq h (P.refine Q) k).trans P.pts_zero.symm⟩
  · have heq : P.refine Q = refineOfNe P Q h := by simp [refine, h]
    have hmem : (P.refine Q).pts k ∈ range P.pts ∪ range Q.pts := by
      rw [← range_pts_refineOfNe P Q h,
        ← congrArg (fun R : IntervalSubdivision a b ↦ range R.pts) heq]
      exact ⟨k, rfl⟩
    rcases hmem with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨i, hi.symm⟩
    · exact Or.inr ⟨j, hj.symm⟩

/-- Predicate asserting that `ξ : Fin P.n → ℝ` selects a tag point in each closed cell
`[P.pts k.castSucc, P.pts k.succ]` of `P`. -/
def IsTag (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ) : Prop :=
  ∀ k : Fin P.n, ξ k ∈ Icc (P.pts k.castSucc) (P.pts k.succ)

/-- Explicit unfolding of `IntervalSubdivision.IsTag`. -/
theorem isTag_def (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ) :
    P.IsTag ξ = ∀ k : Fin P.n, ξ k ∈ Icc (P.pts k.castSucc) (P.pts k.succ) := by rfl

@[simp, grind =]
theorem isTag_iff (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ) :
    P.IsTag ξ ↔ ∀ k : Fin P.n, ξ k ∈ Icc (P.pts k.castSucc) (P.pts k.succ) := by rfl

/-- Left cell endpoints `k ↦ P.pts k.castSucc` form a valid cell tag for `P`. -/
theorem isTag_pts_castSucc (P : IntervalSubdivision a b) :
    P.IsTag (fun k ↦ P.pts k.castSucc) :=
  fun k ↦ ⟨le_rfl, P.pts_castSucc_le_succ k⟩

/-- Right cell endpoints `k ↦ P.pts k.succ` form a valid cell tag for `P`. -/
theorem isTag_pts_succ (P : IntervalSubdivision a b) :
    P.IsTag (fun k ↦ P.pts k.succ) :=
  fun k ↦ ⟨P.pts_castSucc_le_succ k, le_rfl⟩

/-- Every point selected by a cell tag `ξ` of `P` belongs to `Set.Icc a b`. -/
theorem IsTag.mem_Icc {P : IntervalSubdivision a b} {ξ : Fin P.n → ℝ}
    (hξ : P.IsTag ξ) (k : Fin P.n) : ξ k ∈ Icc a b :=
  ⟨(P.pts_mem_Icc k.castSucc).1.trans (hξ k).1, (hξ k).2.trans (P.pts_mem_Icc k.succ).2⟩

end RefinementAndTags

section TaggedSums
variable {a b : ℝ}

private lemma fin_sum_succ_sub_castSucc :
    ∀ (n : ℕ) (u : Fin (n + 1) → ℝ),
      (∑ k : Fin n, (u k.succ - u k.castSucc)) = u (Fin.last n) - u 0
  | 0, u => by simp
  | n + 1, u => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc]
    rw [fin_sum_succ_sub_castSucc n (fun i ↦ u i.castSucc)]
    simp [Fin.castSucc_zero]

/-- Telescoping sum of increments of `g` across the cells of `P`. -/
theorem sum_pts_succ_sub_castSucc (P : IntervalSubdivision a b) (g : ℝ → ℝ) :
    (∑ k : Fin P.n, (g (P.pts k.succ) - g (P.pts k.castSucc))) = g b - g a := by
  simpa using fin_sum_succ_sub_castSucc P.n (fun i ↦ g (P.pts i))

/-- The tagged Riemann–Stieltjes sum of `f` with respect to `g` over `(P, ξ)`. -/
def taggedStieltjesSum (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∑ k : Fin P.n, f (ξ k) * (g (P.pts k.succ) - g (P.pts k.castSucc))

/-- Explicit unfolding of `IntervalSubdivision.taggedStieltjesSum`. -/
theorem taggedStieltjesSum_def (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ) (f g : ℝ → ℝ) :
    P.taggedStieltjesSum ξ f g =
      ∑ k : Fin P.n, f (ξ k) * (g (P.pts k.succ) - g (P.pts k.castSucc)) := by rfl

/-- Congruence of `taggedStieltjesSum` for functions agreeing on `Set.Icc a b` at a cell tag `ξ`. -/
theorem taggedStieltjesSum_congr {P : IntervalSubdivision a b} {ξ : Fin P.n → ℝ}
    {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hξ : P.IsTag ξ) (hf : EqOn f₁ f₂ (Icc a b))
    (hg : EqOn g₁ g₂ (Icc a b)) :
    P.taggedStieltjesSum ξ f₁ g₁ = P.taggedStieltjesSum ξ f₂ g₂ := by
  rw [taggedStieltjesSum_def, taggedStieltjesSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hf (hξ.mem_Icc k), hg (P.pts_mem_Icc k.succ), hg (P.pts_mem_Icc k.castSucc)]

/-- Tagged Riemann–Stieltjes sum of a constant integrand `fun _ ↦ c`. -/
@[simp]
theorem taggedStieltjesSum_const_left (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ)
    (c : ℝ) (g : ℝ → ℝ) :
    P.taggedStieltjesSum ξ (fun _ ↦ c) g = c * (g b - g a) := by
  rw [taggedStieltjesSum_def, ← Finset.mul_sum, P.sum_pts_succ_sub_castSucc]

/-- Tagged Riemann–Stieltjes sum against a constant integrator `fun _ ↦ c`. -/
@[simp]
theorem taggedStieltjesSum_const_right (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ)
    (f : ℝ → ℝ) (c : ℝ) :
    P.taggedStieltjesSum ξ f (fun _ ↦ c) = 0 := by
  simp [taggedStieltjesSum_def]

/-- On `[a, b]` with `a = b`, every tagged Riemann–Stieltjes sum vanishes. -/
theorem taggedStieltjesSum_self (h : a = b) (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ)
    (f g : ℝ → ℝ) : P.taggedStieltjesSum ξ f g = 0 := by
  simp [taggedStieltjesSum_def, pts_eq_of_eq h]

/-- Additivity of `taggedStieltjesSum` in the integrand `f`. -/
theorem taggedStieltjesSum_add (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ)
    (f₁ f₂ g : ℝ → ℝ) :
    P.taggedStieltjesSum ξ (fun x ↦ f₁ x + f₂ x) g =
      P.taggedStieltjesSum ξ f₁ g + P.taggedStieltjesSum ξ f₂ g := by
  simp only [taggedStieltjesSum_def, add_mul, Finset.sum_add_distrib]

/-- Negation in the integrand of `taggedStieltjesSum`. -/
theorem taggedStieltjesSum_neg (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ) (f g : ℝ → ℝ) :
    P.taggedStieltjesSum ξ (fun x ↦ -f x) g = -P.taggedStieltjesSum ξ f g := by
  simp only [taggedStieltjesSum_def, neg_mul, Finset.sum_neg_distrib]

/-- Subtraction in the integrand of `taggedStieltjesSum`. -/
theorem taggedStieltjesSum_sub (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ)
    (f₁ f₂ g : ℝ → ℝ) :
    P.taggedStieltjesSum ξ (fun x ↦ f₁ x - f₂ x) g =
      P.taggedStieltjesSum ξ f₁ g - P.taggedStieltjesSum ξ f₂ g := by
  simp only [taggedStieltjesSum_def, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `taggedStieltjesSum` in the integrand `f`. -/
theorem taggedStieltjesSum_const_mul (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ)
    (c : ℝ) (f g : ℝ → ℝ) :
    P.taggedStieltjesSum ξ (fun x ↦ c * f x) g = c * P.taggedStieltjesSum ξ f g := by
  simp only [taggedStieltjesSum_def, mul_assoc, ← Finset.mul_sum]

/-- Finite-sum linearity of `taggedStieltjesSum` in the integrand `f`. -/
theorem taggedStieltjesSum_sum {ι : Type*} (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ)
    (s : Finset ι) (f : ι → ℝ → ℝ) (g : ℝ → ℝ) :
    P.taggedStieltjesSum ξ (fun x ↦ ∑ i ∈ s, f i x) g =
      ∑ i ∈ s, P.taggedStieltjesSum ξ (f i) g := by
  simp only [taggedStieltjesSum_def, Finset.sum_mul]
  exact Finset.sum_comm

/-- Additivity of `taggedStieltjesSum` in the integrator `g`. -/
theorem taggedStieltjesSum_add_right (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ)
    (f g₁ g₂ : ℝ → ℝ) :
    P.taggedStieltjesSum ξ f (fun x ↦ g₁ x + g₂ x) =
      P.taggedStieltjesSum ξ f g₁ + P.taggedStieltjesSum ξ f g₂ := by
  rw [taggedStieltjesSum_def, taggedStieltjesSum_def, taggedStieltjesSum_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Negation in the integrator of `taggedStieltjesSum`. -/
theorem taggedStieltjesSum_neg_right (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ)
    (f g : ℝ → ℝ) :
    P.taggedStieltjesSum ξ f (fun x ↦ -g x) = -P.taggedStieltjesSum ξ f g := by
  rw [taggedStieltjesSum_def, taggedStieltjesSum_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Subtraction in the integrator of `taggedStieltjesSum`. -/
theorem taggedStieltjesSum_sub_right (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ)
    (f g₁ g₂ : ℝ → ℝ) :
    P.taggedStieltjesSum ξ f (fun x ↦ g₁ x - g₂ x) =
      P.taggedStieltjesSum ξ f g₁ - P.taggedStieltjesSum ξ f g₂ := by
  rw [taggedStieltjesSum_def, taggedStieltjesSum_def, taggedStieltjesSum_def,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Scalar homogeneity of `taggedStieltjesSum` in the integrator `g`. -/
theorem taggedStieltjesSum_const_mul_right (P : IntervalSubdivision a b) (ξ : Fin P.n → ℝ)
    (c : ℝ) (f g : ℝ → ℝ) :
    P.taggedStieltjesSum ξ f (fun x ↦ c * g x) = c * P.taggedStieltjesSum ξ f g := by
  rw [taggedStieltjesSum_def, taggedStieltjesSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

end TaggedSums

section DarbouxSums
variable {a b : ℝ}

/-- The lower Darboux–Stieltjes sum of `f` with respect to `g` over `P`. -/
noncomputable def lowerStieltjesSum (P : IntervalSubdivision a b) (f g : ℝ → ℝ) : ℝ :=
  ∑ k : Fin P.n, sInf (f '' Icc (P.pts k.castSucc) (P.pts k.succ)) *
    (g (P.pts k.succ) - g (P.pts k.castSucc))

/-- Explicit unfolding of `IntervalSubdivision.lowerStieltjesSum`. -/
theorem lowerStieltjesSum_def (P : IntervalSubdivision a b) (f g : ℝ → ℝ) :
    P.lowerStieltjesSum f g =
      ∑ k : Fin P.n, sInf (f '' Icc (P.pts k.castSucc) (P.pts k.succ)) *
        (g (P.pts k.succ) - g (P.pts k.castSucc)) := by rfl

/-- The upper Darboux–Stieltjes sum of `f` with respect to `g` over `P`. -/
noncomputable def upperStieltjesSum (P : IntervalSubdivision a b) (f g : ℝ → ℝ) : ℝ :=
  ∑ k : Fin P.n, sSup (f '' Icc (P.pts k.castSucc) (P.pts k.succ)) *
    (g (P.pts k.succ) - g (P.pts k.castSucc))

/-- Explicit unfolding of `IntervalSubdivision.upperStieltjesSum`. -/
theorem upperStieltjesSum_def (P : IntervalSubdivision a b) (f g : ℝ → ℝ) :
    P.upperStieltjesSum f g =
      ∑ k : Fin P.n, sSup (f '' Icc (P.pts k.castSucc) (P.pts k.succ)) *
        (g (P.pts k.succ) - g (P.pts k.castSucc)) := by rfl

/-- Every closed cell `[P.pts k.castSucc, P.pts k.succ]` of `P` lies inside `Set.Icc a b`. -/
theorem cell_subset_Icc (P : IntervalSubdivision a b) (k : Fin P.n) :
    Icc (P.pts k.castSucc) (P.pts k.succ) ⊆ Icc a b :=
  Icc_subset_Icc (P.pts_mem_Icc k.castSucc).1 (P.pts_mem_Icc k.succ).2

/-- Every cell image `f '' [P.pts k.castSucc, P.pts k.succ]` is nonempty. -/
theorem cellImage_nonempty (P : IntervalSubdivision a b) (f : ℝ → ℝ) (k : Fin P.n) :
    (f '' Icc (P.pts k.castSucc) (P.pts k.succ)).Nonempty :=
  (nonempty_Icc.mpr (P.pts_castSucc_le_succ k)).image f

/-- If `f '' Set.Icc a b` is bounded below, then every cell image of `P` is bounded below. -/
theorem bddBelow_cellImage (P : IntervalSubdivision a b) {f : ℝ → ℝ}
    (hf : BddBelow (f '' Icc a b)) (k : Fin P.n) :
    BddBelow (f '' Icc (P.pts k.castSucc) (P.pts k.succ)) :=
  hf.mono (image_mono (P.cell_subset_Icc k))

/-- If `f '' Set.Icc a b` is bounded above, then every cell image of `P` is bounded above. -/
theorem bddAbove_cellImage (P : IntervalSubdivision a b) {f : ℝ → ℝ}
    (hf : BddAbove (f '' Icc a b)) (k : Fin P.n) :
    BddAbove (f '' Icc (P.pts k.castSucc) (P.pts k.succ)) :=
  hf.mono (image_mono (P.cell_subset_Icc k))

/-- On `[a, b]` with `a = b`, the lower Darboux–Stieltjes sum vanishes. -/
theorem lowerStieltjesSum_self (h : a = b) (P : IntervalSubdivision a b) (f g : ℝ → ℝ) :
    P.lowerStieltjesSum f g = 0 := by
  simp [lowerStieltjesSum_def, pts_eq_of_eq h]

/-- On `[a, b]` with `a = b`, the upper Darboux–Stieltjes sum vanishes. -/
theorem upperStieltjesSum_self (h : a = b) (P : IntervalSubdivision a b) (f g : ℝ → ℝ) :
    P.upperStieltjesSum f g = 0 := by
  simp [upperStieltjesSum_def, pts_eq_of_eq h]

/-- Lower Darboux–Stieltjes sum of a constant integrand `fun _ ↦ c`. -/
@[simp]
theorem lowerStieltjesSum_const_left (P : IntervalSubdivision a b) (c : ℝ) (g : ℝ → ℝ) :
    P.lowerStieltjesSum (fun _ ↦ c) g = c * (g b - g a) := by
  rw [lowerStieltjesSum_def]
  have hcell : ∀ k : Fin P.n,
      sInf ((fun _ : ℝ ↦ c) '' Icc (P.pts k.castSucc) (P.pts k.succ)) = c := fun k ↦ by
    rw [(nonempty_Icc.mpr (P.pts_castSucc_le_succ k)).image_const, csInf_singleton]
  simp only [hcell, ← Finset.mul_sum, P.sum_pts_succ_sub_castSucc]

/-- Upper Darboux–Stieltjes sum of a constant integrand `fun _ ↦ c`. -/
@[simp]
theorem upperStieltjesSum_const_left (P : IntervalSubdivision a b) (c : ℝ) (g : ℝ → ℝ) :
    P.upperStieltjesSum (fun _ ↦ c) g = c * (g b - g a) := by
  rw [upperStieltjesSum_def]
  have hcell : ∀ k : Fin P.n,
      sSup ((fun _ : ℝ ↦ c) '' Icc (P.pts k.castSucc) (P.pts k.succ)) = c := fun k ↦ by
    rw [(nonempty_Icc.mpr (P.pts_castSucc_le_succ k)).image_const, csSup_singleton]
  simp only [hcell, ← Finset.mul_sum, P.sum_pts_succ_sub_castSucc]

/-- Lower Darboux–Stieltjes sum against a constant integrator `fun _ ↦ c`. -/
@[simp]
theorem lowerStieltjesSum_const_right (P : IntervalSubdivision a b) (f : ℝ → ℝ) (c : ℝ) :
    P.lowerStieltjesSum f (fun _ ↦ c) = 0 := by simp [lowerStieltjesSum_def]

/-- Upper Darboux–Stieltjes sum against a constant integrator `fun _ ↦ c`. -/
@[simp]
theorem upperStieltjesSum_const_right (P : IntervalSubdivision a b) (f : ℝ → ℝ) (c : ℝ) :
    P.upperStieltjesSum f (fun _ ↦ c) = 0 := by simp [upperStieltjesSum_def]

/-- When `f` is bounded below on `[a, b]` and `g` is monotone nondecreasing on `[a, b]`, the lower
Darboux–Stieltjes sum bounds every tagged Riemann–Stieltjes sum from below. -/
theorem lowerStieltjesSum_le_taggedStieltjesSum (P : IntervalSubdivision a b) {ξ : Fin P.n → ℝ}
    {f g : ℝ → ℝ} (hξ : P.IsTag ξ) (hf : BddBelow (f '' Icc a b))
    (hg : MonotoneOn g (Icc a b)) :
    P.lowerStieltjesSum f g ≤ P.taggedStieltjesSum ξ f g := by
  rw [lowerStieltjesSum_def, taggedStieltjesSum_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hinc : 0 ≤ g (P.pts k.succ) - g (P.pts k.castSucc) :=
    sub_nonneg.mpr
      (hg (P.pts_mem_Icc k.castSucc) (P.pts_mem_Icc k.succ) (P.pts_castSucc_le_succ k))
  exact mul_le_mul_of_nonneg_right
    (csInf_le (P.bddBelow_cellImage hf k) ⟨ξ k, hξ k, rfl⟩) hinc

/-- When `f` is bounded above on `[a, b]` and `g` is monotone nondecreasing on `[a, b]`, the upper
Darboux–Stieltjes sum bounds every tagged Riemann–Stieltjes sum from above. -/
theorem taggedStieltjesSum_le_upperStieltjesSum (P : IntervalSubdivision a b) {ξ : Fin P.n → ℝ}
    {f g : ℝ → ℝ} (hξ : P.IsTag ξ) (hf : BddAbove (f '' Icc a b))
    (hg : MonotoneOn g (Icc a b)) :
    P.taggedStieltjesSum ξ f g ≤ P.upperStieltjesSum f g := by
  rw [taggedStieltjesSum_def, upperStieltjesSum_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hinc : 0 ≤ g (P.pts k.succ) - g (P.pts k.castSucc) :=
    sub_nonneg.mpr
      (hg (P.pts_mem_Icc k.castSucc) (P.pts_mem_Icc k.succ) (P.pts_castSucc_le_succ k))
  exact mul_le_mul_of_nonneg_right
    (le_csSup (P.bddAbove_cellImage hf k) ⟨ξ k, hξ k, rfl⟩) hinc

/-- On any finite subdivision `P`, `lowerStieltjesSum` is at most `upperStieltjesSum` when `f` is
bounded below and above on `[a, b]` and `g` is monotone nondecreasing on `[a, b]`. -/
theorem lowerStieltjesSum_le_upperStieltjesSum (P : IntervalSubdivision a b) {f g : ℝ → ℝ}
    (hf₁ : BddBelow (f '' Icc a b)) (hf₂ : BddAbove (f '' Icc a b))
    (hg : MonotoneOn g (Icc a b)) :
    P.lowerStieltjesSum f g ≤ P.upperStieltjesSum f g :=
  (P.lowerStieltjesSum_le_taggedStieltjesSum P.isTag_pts_castSucc hf₁ hg).trans
    (P.taggedStieltjesSum_le_upperStieltjesSum P.isTag_pts_castSucc hf₂ hg)

private lemma sum_Ico_fin_blocks :
    ∀ {m : ℕ} (u : Fin (m + 1) → ℕ), u 0 = 0 → Monotone u → ∀ (H : ℕ → ℝ),
      (∑ i : Fin m, ∑ k ∈ Finset.Ico (u i.castSucc) (u i.succ), H k) =
        ∑ k ∈ Finset.Ico 0 (u (Fin.last m)), H k
  | 0, u, hu0, _, H => by simp [hu0]
  | m + 1, u, hu0, hu, H => by
    have ih := sum_Ico_fin_blocks (fun i : Fin (m + 1) ↦ u i.castSucc)
      (by simpa [Fin.castSucc_zero] using hu0)
      (fun i j hij ↦ hu (Fin.castSucc_le_castSucc_iff.mpr hij)) H
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc]
    rw [ih]
    exact Finset.sum_Ico_consecutive H (Nat.zero_le _) (hu (Fin.le_last _))

private lemma exists_monotone_node_map {Q P : IntervalSubdivision a b} (hQP : Q.IsRefinement P) :
    ∃ σ : Fin (P.n + 1) → Fin (Q.n + 1),
      σ 0 = 0 ∧ σ (Fin.last P.n) = Fin.last Q.n ∧ Monotone σ ∧
        ∀ i : Fin (P.n + 1), Q.pts (σ i) = P.pts i := by
  classical
  have hlast_ne_zero : Fin.last P.n ≠ 0 := by simp [Fin.ext_iff, P.hn.ne']
  let S (i : Fin (P.n + 1)) : Finset (Fin (Q.n + 1)) :=
    Finset.univ.filter fun j ↦ Q.pts j = P.pts i
  have hS (i : Fin (P.n + 1)) : (S i).Nonempty := by
    obtain ⟨j, hj⟩ := hQP i
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let σ : Fin (P.n + 1) → Fin (Q.n + 1) := fun i ↦
    if i = 0 then 0 else if i = Fin.last P.n then Fin.last Q.n else (S i).min' (hS i)
  have hpts : ∀ i : Fin (P.n + 1), Q.pts (σ i) = P.pts i := by
    intro i; dsimp only [σ]; split_ifs with h0 hl
    · rw [h0, Q.pts_zero, P.pts_zero]
    · rw [hl, Q.pts_last, P.pts_last]
    · exact (Finset.mem_filter.mp ((S i).min'_mem (hS i))).2
  refine ⟨σ, by simp [σ], by simp [σ, hlast_ne_zero], ?_, hpts⟩
  intro i₁ i₂ hi
  by_cases h10 : i₁ = 0
  · subst h10; simp [σ]
  · by_cases h2l : i₂ = Fin.last P.n
    · subst h2l; simp [σ, hlast_ne_zero, Fin.le_last]
    · have h20 : i₂ ≠ 0 := fun h ↦ h10 (le_antisymm (h ▸ hi) (Fin.zero_le i₁))
      have h1l : i₁ ≠ Fin.last P.n := fun h ↦ h2l (le_antisymm (Fin.le_last i₂) (h ▸ hi))
      rcases eq_or_lt_of_le (P.monotone hi) with hpeq | hplt
      · have hSeq : S i₁ = S i₂ := by ext j; simp [S, hpeq]
        have hσeq : σ i₁ = σ i₂ := by
          simp only [σ, h10, h1l, h20, h2l, ↓reduceIte]
          congr 1
        exact hσeq.le
      · by_contra! hlt
        have hq : Q.pts (σ i₂) ≤ Q.pts (σ i₁) := Q.monotone hlt.le
        rw [hpts i₁, hpts i₂] at hq
        exact not_lt_of_ge hq hplt

/-- Lower Darboux–Stieltjes sums are monotone nondecreasing under subdivision refinement when `f` is
bounded below on `[a, b]` and `g` is monotone nondecreasing on `[a, b]`. -/
theorem IsRefinement.lowerStieltjesSum_le {Q P : IntervalSubdivision a b}
    (hQP : Q.IsRefinement P) {f g : ℝ → ℝ} (hf : BddBelow (f '' Icc a b))
    (hg : MonotoneOn g (Icc a b)) :
    P.lowerStieltjesSum f g ≤ Q.lowerStieltjesSum f g := by
  obtain ⟨σ, hσ0, hσl, hσmono, hσpts⟩ := exists_monotone_node_map hQP
  let G : ℕ → ℝ := fun k ↦ if hk : k < Q.n + 1 then g (Q.pts ⟨k, hk⟩) else 0
  let H : ℕ → ℝ := fun k ↦
    if hk : k < Q.n then
      sInf (f '' Icc (Q.pts (⟨k, hk⟩ : Fin Q.n).castSucc) (Q.pts (⟨k, hk⟩ : Fin Q.n).succ)) *
        (g (Q.pts (⟨k, hk⟩ : Fin Q.n).succ) - g (Q.pts (⟨k, hk⟩ : Fin Q.n).castSucc))
    else 0
  have hQsum : Q.lowerStieltjesSum f g = ∑ k ∈ Finset.Ico 0 (σ (Fin.last P.n)).val, H k := by
    rw [hσl, Fin.val_last, Nat.Ico_zero_eq_range, lowerStieltjesSum_def,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [H, k.isLt, ↓reduceDIte, Fin.eta]
  rw [hQsum, ← sum_Ico_fin_blocks (fun i ↦ (σ i).val) (by simp [hσ0])
    (fun i j hij ↦ Fin.val_le_of_le (hσmono hij)) H, lowerStieltjesSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have htele :
      (∑ k ∈ Finset.Ico (σ i.castSucc).val (σ i.succ).val, (G (k + 1) - G k)) =
        g (P.pts i.succ) - g (P.pts i.castSucc) := by
    rw [Finset.sum_Ico_sub G (Fin.val_le_of_le (hσmono (Fin.castSucc_le_succ i)))]
    have hs : (σ i.succ).val < Q.n + 1 := (σ i.succ).isLt
    have hc : (σ i.castSucc).val < Q.n + 1 := (σ i.castSucc).isLt
    simp only [G, hs, hc, ↓reduceDIte, Fin.eta, hσpts]
  rw [← htele, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  obtain ⟨hk_ge, hk_lt⟩ := Finset.mem_Ico.mp hk
  have hkQ : k < Q.n := lt_of_lt_of_le hk_lt (Nat.lt_succ_iff.mp (σ i.succ).isLt)
  let kFin : Fin Q.n := ⟨k, hkQ⟩
  have hk1 : k + 1 < Q.n + 1 := Nat.succ_lt_succ hkQ
  have hk0 : k < Q.n + 1 := Nat.lt_succ_of_lt hkQ
  have hGdiff : G (k + 1) - G k = g (Q.pts kFin.succ) - g (Q.pts kFin.castSucc) := by
    simp only [G, hk1, hk0, ↓reduceDIte]; rfl
  have hH : H k = sInf (f '' Icc (Q.pts kFin.castSucc) (Q.pts kFin.succ)) *
      (g (Q.pts kFin.succ) - g (Q.pts kFin.castSucc)) := by
    simp only [H, hkQ, ↓reduceDIte, kFin]
  rw [hGdiff, hH]
  have hinc : 0 ≤ g (Q.pts kFin.succ) - g (Q.pts kFin.castSucc) :=
    sub_nonneg.mpr
      (hg (Q.pts_mem_Icc kFin.castSucc) (Q.pts_mem_Icc kFin.succ) (Q.pts_castSucc_le_succ kFin))
  have hsub : Icc (Q.pts kFin.castSucc) (Q.pts kFin.succ) ⊆
      Icc (P.pts i.castSucc) (P.pts i.succ) :=
    Icc_subset_Icc (hσpts i.castSucc ▸ Q.monotone (Fin.le_iff_val_le_val.mpr hk_ge))
      (hσpts i.succ ▸ Q.monotone (Fin.le_iff_val_le_val.mpr hk_lt))
  exact mul_le_mul_of_nonneg_right
    (csInf_le_csInf (P.bddBelow_cellImage hf i) (Q.cellImage_nonempty f kFin) (image_mono hsub))
    hinc

open scoped Pointwise in
/-- Upper Darboux–Stieltjes sums are antitone under subdivision refinement when `f` is bounded above
on `[a, b]` and `g` is monotone nondecreasing on `[a, b]`. -/
theorem IsRefinement.upperStieltjesSum_le {Q P : IntervalSubdivision a b}
    (hQP : Q.IsRefinement P) {f g : ℝ → ℝ} (hf : BddAbove (f '' Icc a b))
    (hg : MonotoneOn g (Icc a b)) :
    Q.upperStieltjesSum f g ≤ P.upperStieltjesSum f g := by
  have hneg : BddBelow ((fun x ↦ -f x) '' Icc a b) := by
    obtain ⟨M, hM⟩ := hf
    refine ⟨-M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (hM ⟨x, hx, rfl⟩)
  have hrel : ∀ R : IntervalSubdivision a b,
      R.lowerStieltjesSum (fun x ↦ -f x) g = -R.upperStieltjesSum f g := by
    intro R
    rw [lowerStieltjesSum_def, upperStieltjesSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have himg : (fun x ↦ -f x) '' Icc (R.pts k.castSucc) (R.pts k.succ) =
        -(f '' Icc (R.pts k.castSucc) (R.pts k.succ)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (neg_neg (f x)).symm⟩
      · rintro ⟨x, hx, hfx⟩; exact ⟨x, hx, by linarith⟩
    rw [himg, Real.sInf_neg, neg_mul]
  have hle := hQP.lowerStieltjesSum_le hneg hg
  rw [hrel P, hrel Q] at hle
  linarith

/-- For any two finite subdivisions `P` and `Q` of `[a, b]`, `P.lowerStieltjesSum f g` is at most
`Q.upperStieltjesSum f g` whenever `f` is bounded below and above on `[a, b]` and `g` is monotone
nondecreasing on `[a, b]`. -/
theorem lowerStieltjesSum_le_upperStieltjesSum_any {f g : ℝ → ℝ}
    (hf₁ : BddBelow (f '' Icc a b)) (hf₂ : BddAbove (f '' Icc a b))
    (hg : MonotoneOn g (Icc a b)) (P Q : IntervalSubdivision a b) :
    P.lowerStieltjesSum f g ≤ Q.upperStieltjesSum f g :=
  ((isRefinement_refine_left P Q).lowerStieltjesSum_le hf₁ hg).trans <|
    ((P.refine Q).lowerStieltjesSum_le_upperStieltjesSum hf₁ hf₂ hg).trans <|
      (isRefinement_refine_right P Q).upperStieltjesSum_le hf₂ hg

end DarbouxSums

end IntervalSubdivision

/-! ### Boundedness on closed intervals -/

namespace MeasureTheory

section BoundedOnIcc

/-- Predicate asserting that `f : ℝ → ℝ` is bounded both below and above on `Set.Icc a b`. -/
def IsBoundedOnIcc (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  BddBelow (f '' Icc a b) ∧ BddAbove (f '' Icc a b)

/-- Explicit unfolding of `IsBoundedOnIcc`. -/
theorem isBoundedOnIcc_def (f : ℝ → ℝ) (a b : ℝ) :
    IsBoundedOnIcc f a b = (BddBelow (f '' Icc a b) ∧ BddAbove (f '' Icc a b)) := by rfl

@[grind =]
theorem isBoundedOnIcc_iff (f : ℝ → ℝ) (a b : ℝ) :
    IsBoundedOnIcc f a b ↔ BddBelow (f '' Icc a b) ∧ BddAbove (f '' Icc a b) := by rfl

/-- Lower-boundedness projection of `IsBoundedOnIcc`. -/
theorem IsBoundedOnIcc.bddBelow {f : ℝ → ℝ} {a b : ℝ} (h : IsBoundedOnIcc f a b) :
    BddBelow (f '' Icc a b) := h.1

/-- Upper-boundedness projection of `IsBoundedOnIcc`. -/
theorem IsBoundedOnIcc.bddAbove {f : ℝ → ℝ} {a b : ℝ} (h : IsBoundedOnIcc f a b) :
    BddAbove (f '' Icc a b) := h.2

/-- On `[a, b]` with `a = b`, every function is bounded. -/
theorem isBoundedOnIcc_of_eq (f : ℝ → ℝ) {a b : ℝ} (h : a = b) : IsBoundedOnIcc f a b := by
  subst h; simp [IsBoundedOnIcc]

@[simp]
theorem isBoundedOnIcc_self (f : ℝ → ℝ) (a : ℝ) : IsBoundedOnIcc f a a :=
  isBoundedOnIcc_of_eq f rfl

/-- Every constant function is bounded on `[a, b]`. -/
@[simp]
theorem isBoundedOnIcc_const (c a b : ℝ) : IsBoundedOnIcc (fun _ ↦ c) a b :=
  ⟨⟨c, by rintro _ ⟨_, -, rfl⟩; exact le_rfl⟩, ⟨c, by rintro _ ⟨_, -, rfl⟩; exact le_rfl⟩⟩

/-- Interval-restriction monotonicity of `IsBoundedOnIcc`. -/
theorem IsBoundedOnIcc.mono {f : ℝ → ℝ} {a b c d : ℝ} (hf : IsBoundedOnIcc f a b)
    (hac : a ≤ c) (hdb : d ≤ b) : IsBoundedOnIcc f c d :=
  ⟨hf.1.mono (image_mono (Icc_subset_Icc hac hdb)),
    hf.2.mono (image_mono (Icc_subset_Icc hac hdb))⟩

/-- Congruence of `IsBoundedOnIcc` for functions agreeing on `Set.Icc a b`. -/
theorem IsBoundedOnIcc.congr {f₁ f₂ : ℝ → ℝ} {a b : ℝ} (hf : IsBoundedOnIcc f₁ a b)
    (heq : EqOn f₁ f₂ (Icc a b)) : IsBoundedOnIcc f₂ a b := by
  rw [isBoundedOnIcc_iff, ← image_congr heq]; exact hf

/-- Closure of `IsBoundedOnIcc` under pointwise addition. -/
theorem IsBoundedOnIcc.add {f₁ f₂ : ℝ → ℝ} {a b : ℝ} (h₁ : IsBoundedOnIcc f₁ a b)
    (h₂ : IsBoundedOnIcc f₂ a b) : IsBoundedOnIcc (fun x ↦ f₁ x + f₂ x) a b := by
  obtain ⟨⟨m₁, hm₁⟩, ⟨M₁, hM₁⟩⟩ := h₁
  obtain ⟨⟨m₂, hm₂⟩, ⟨M₂, hM₂⟩⟩ := h₂
  refine ⟨⟨m₁ + m₂, ?_⟩, ⟨M₁ + M₂, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩; exact add_le_add (hm₁ ⟨x, hx, rfl⟩) (hm₂ ⟨x, hx, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩; exact add_le_add (hM₁ ⟨x, hx, rfl⟩) (hM₂ ⟨x, hx, rfl⟩)

/-- Closure of `IsBoundedOnIcc` under scalar multiplication. -/
theorem IsBoundedOnIcc.const_mul {f : ℝ → ℝ} {a b : ℝ} (h : IsBoundedOnIcc f a b) (c : ℝ) :
    IsBoundedOnIcc (fun x ↦ c * f x) a b := by
  obtain ⟨⟨m, hm⟩, ⟨M, hM⟩⟩ := h
  rcases le_or_gt 0 c with hc | hc
  · refine ⟨⟨c * m, ?_⟩, ⟨c * M, ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hm ⟨x, hx, rfl⟩) hc
    · rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨x, hx, rfl⟩) hc
  · refine ⟨⟨c * M, ?_⟩, ⟨c * m, ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonpos_left (hM ⟨x, hx, rfl⟩) hc.le
    · rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonpos_left (hm ⟨x, hx, rfl⟩) hc.le

/-- Closure of `IsBoundedOnIcc` under negation. -/
theorem IsBoundedOnIcc.neg {f : ℝ → ℝ} {a b : ℝ} (h : IsBoundedOnIcc f a b) :
    IsBoundedOnIcc (fun x ↦ -f x) a b := by
  simpa only [neg_one_mul] using h.const_mul (-1)

/-- Closure of `IsBoundedOnIcc` under pointwise subtraction. -/
theorem IsBoundedOnIcc.sub {f₁ f₂ : ℝ → ℝ} {a b : ℝ} (h₁ : IsBoundedOnIcc f₁ a b)
    (h₂ : IsBoundedOnIcc f₂ a b) : IsBoundedOnIcc (fun x ↦ f₁ x - f₂ x) a b := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Closure of `IsBoundedOnIcc` under finite sums. -/
theorem isBoundedOnIcc_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IsBoundedOnIcc (f i) a b) :
    IsBoundedOnIcc (fun x ↦ ∑ i ∈ s, f i x) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hjB := h j (Finset.mem_insert_self j s)
    have hsB := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert hj] using hjB.add hsB
end BoundedOnIcc

end MeasureTheory

/-- Every function continuous on `Set.Icc a b` is bounded on `Set.Icc a b`. -/
theorem ContinuousOn.isBoundedOnIcc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    MeasureTheory.IsBoundedOnIcc f a b :=
  ⟨(isCompact_Icc.image_of_continuousOn hf).bddBelow,
    (isCompact_Icc.image_of_continuousOn hf).bddAbove⟩

namespace MeasureTheory

section BoundedOnIcc
/-- Every constant-valued set indicator `s.indicator (fun _ ↦ c)` is bounded on `Set.Icc a b`. -/
theorem isBoundedOnIcc_indicator_const (s : Set ℝ) (c a b : ℝ) :
    IsBoundedOnIcc (s.indicator fun _ ↦ c) a b := by
  refine ⟨⟨min 0 c, ?_⟩, ⟨max 0 c, ?_⟩⟩
  · rintro _ ⟨x, -, rfl⟩; by_cases hx : x ∈ s <;> simp [hx]
  · rintro _ ⟨x, -, rfl⟩; by_cases hx : x ∈ s <;> simp [hx]

/-- Every function bounded on `Set.Icc a b` admits a nonnegative uniform bound `|f x| ≤ M` on
`Set.Icc a b`. -/
theorem IsBoundedOnIcc.exists_abs_le {f : ℝ → ℝ} {a b : ℝ} (hf : IsBoundedOnIcc f a b) :
    ∃ M ≥ 0, ∀ x ∈ Icc a b, |f x| ≤ M := by
  obtain ⟨⟨m, hm⟩, ⟨M, hM⟩⟩ := hf
  refine ⟨max 0 (max |m| |M|), le_max_left _ _, fun x hx ↦ ?_⟩
  have h1 : m ≤ f x := hm ⟨x, hx, rfl⟩
  have h2 : f x ≤ M := hM ⟨x, hx, rfl⟩
  have habs : |f x| ≤ max |m| |M| := abs_le.mpr
    ⟨by linarith [neg_abs_le m, le_max_left |m| |M|],
     by linarith [le_abs_self M, le_max_right |m| |M|]⟩
  exact habs.trans (le_max_right _ _)

end BoundedOnIcc

/-! ### Riemann–Stieltjes and Darboux–Stieltjes integrals and bilinear algebra -/

section RiemannStieltjesIntegral

/-- `HasRiemannStieltjesIntegral f g a b I` asserts that `a ≤ b`, `f` is bounded on `[a, b]`, and
the tagged Riemann–Stieltjes sums of `f` with respect to `g` converge to `I` along the refinement
preorder on `IntervalSubdivision a b`. -/
def HasRiemannStieltjesIntegral (f g : ℝ → ℝ) (a b I : ℝ) : Prop :=
  a ≤ b ∧ IsBoundedOnIcc f a b ∧
    ∀ ε > 0, ∃ P : IntervalSubdivision a b, ∀ Q : IntervalSubdivision a b, Q.IsRefinement P →
      ∀ ξ : Fin Q.n → ℝ, Q.IsTag ξ → |Q.taggedStieltjesSum ξ f g - I| < ε

/-- Explicit unfolding of `HasRiemannStieltjesIntegral`. -/
theorem hasRiemannStieltjesIntegral_def (f g : ℝ → ℝ) (a b I : ℝ) :
    HasRiemannStieltjesIntegral f g a b I =
      (a ≤ b ∧ IsBoundedOnIcc f a b ∧
        ∀ ε > 0, ∃ P : IntervalSubdivision a b, ∀ Q : IntervalSubdivision a b, Q.IsRefinement P →
          ∀ ξ : Fin Q.n → ℝ, Q.IsTag ξ → |Q.taggedStieltjesSum ξ f g - I| < ε) := by rfl

@[grind =]
theorem hasRiemannStieltjesIntegral_iff (f g : ℝ → ℝ) (a b I : ℝ) :
    HasRiemannStieltjesIntegral f g a b I ↔
      a ≤ b ∧ IsBoundedOnIcc f a b ∧
        ∀ ε > 0, ∃ P : IntervalSubdivision a b, ∀ Q : IntervalSubdivision a b, Q.IsRefinement P →
          ∀ ξ : Fin Q.n → ℝ, Q.IsTag ξ → |Q.taggedStieltjesSum ξ f g - I| < ε := by rfl

/-- Endpoint order `a ≤ b` implied by `HasRiemannStieltjesIntegral`. -/
theorem HasRiemannStieltjesIntegral.le {f g : ℝ → ℝ} {a b I : ℝ}
    (h : HasRiemannStieltjesIntegral f g a b I) : a ≤ b := h.1

/-- Boundedness of `f` on `Set.Icc a b` implied by `HasRiemannStieltjesIntegral`. -/
theorem HasRiemannStieltjesIntegral.isBoundedOnIcc {f g : ℝ → ℝ} {a b I : ℝ}
    (h : HasRiemannStieltjesIntegral f g a b I) : IsBoundedOnIcc f a b := h.2.1

/-- `RiemannStieltjesIntegrableOn f g a b` asserts the existence of `I : ℝ` such that
`HasRiemannStieltjesIntegral f g a b I`. -/
def RiemannStieltjesIntegrableOn (f g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ I : ℝ, HasRiemannStieltjesIntegral f g a b I

/-- Explicit unfolding of `RiemannStieltjesIntegrableOn`. -/
theorem riemannStieltjesIntegrableOn_def (f g : ℝ → ℝ) (a b : ℝ) :
    RiemannStieltjesIntegrableOn f g a b = ∃ I : ℝ, HasRiemannStieltjesIntegral f g a b I := by rfl

@[grind =]
theorem riemannStieltjesIntegrableOn_iff (f g : ℝ → ℝ) (a b : ℝ) :
    RiemannStieltjesIntegrableOn f g a b ↔ ∃ I : ℝ, HasRiemannStieltjesIntegral f g a b I := by rfl

/-- `HasRiemannStieltjesIntegral` implies `RiemannStieltjesIntegrableOn`. -/
theorem HasRiemannStieltjesIntegral.riemannStieltjesIntegrableOn {f g : ℝ → ℝ} {a b I : ℝ}
    (h : HasRiemannStieltjesIntegral f g a b I) : RiemannStieltjesIntegrableOn f g a b := ⟨I, h⟩

/-- Endpoint order `a ≤ b` implied by `RiemannStieltjesIntegrableOn`. -/
theorem RiemannStieltjesIntegrableOn.le {f g : ℝ → ℝ} {a b : ℝ}
    (h : RiemannStieltjesIntegrableOn f g a b) : a ≤ b :=
  let ⟨_, hI⟩ := h; hI.le

/-- Boundedness of `f` on `Set.Icc a b` implied by `RiemannStieltjesIntegrableOn`. -/
theorem RiemannStieltjesIntegrableOn.isBoundedOnIcc {f g : ℝ → ℝ} {a b : ℝ}
    (h : RiemannStieltjesIntegrableOn f g a b) : IsBoundedOnIcc f a b :=
  let ⟨_, hI⟩ := h; hI.isBoundedOnIcc

/-- The Riemann–Stieltjes integral `∫_a^b f dg`, equal to the unique value `I` satisfying
`HasRiemannStieltjesIntegral f g a b I` when `RiemannStieltjesIntegrableOn f g a b` holds and `0`
otherwise. -/
noncomputable def riemannStieltjesIntegral (f g : ℝ → ℝ) (a b : ℝ) : ℝ := by
  classical
  exact if h : RiemannStieltjesIntegrableOn f g a b then
    ((riemannStieltjesIntegrableOn_iff f g a b).mp h).choose
  else 0

/-- Explicit unfolding of `riemannStieltjesIntegral`. -/
theorem riemannStieltjesIntegral_def (f g : ℝ → ℝ) (a b : ℝ) :
    riemannStieltjesIntegral f g a b = by
      classical
      exact if h : RiemannStieltjesIntegrableOn f g a b then
        ((riemannStieltjesIntegrableOn_iff f g a b).mp h).choose
      else 0 := by rfl

/-- When `f` is not Riemann–Stieltjes integrable on `[a, b]`, `riemannStieltjesIntegral` returns
`0`. -/
theorem riemannStieltjesIntegral_of_not_integrable {f g : ℝ → ℝ} {a b : ℝ}
    (h : ¬RiemannStieltjesIntegrableOn f g a b) :
    riemannStieltjesIntegral f g a b = 0 := by
  classical
  rw [riemannStieltjesIntegral_def]
  simp only [h, ↓reduceDIte]

/-- The lower Darboux–Stieltjes integral `sup_P L(P, f, g)` when `a ≤ b`, `IsBoundedOnIcc f a b`,
and `MonotoneOn g (Set.Icc a b)` (and `0` otherwise). -/
noncomputable def lowerRiemannStieltjesIntegral (f g : ℝ → ℝ) (a b : ℝ) : ℝ := by
  classical
  exact if a ≤ b ∧ IsBoundedOnIcc f a b ∧ MonotoneOn g (Icc a b) then
    sSup (range fun P : IntervalSubdivision a b ↦ P.lowerStieltjesSum f g)
  else 0

/-- Explicit unfolding of `lowerRiemannStieltjesIntegral`. -/
theorem lowerRiemannStieltjesIntegral_def (f g : ℝ → ℝ) (a b : ℝ) :
    lowerRiemannStieltjesIntegral f g a b = by
      classical
      exact if a ≤ b ∧ IsBoundedOnIcc f a b ∧ MonotoneOn g (Icc a b) then
        sSup (range fun P : IntervalSubdivision a b ↦ P.lowerStieltjesSum f g)
      else 0 := by rfl

/-- Evaluation of `lowerRiemannStieltjesIntegral` under its domain hypotheses. -/
theorem lowerRiemannStieltjesIntegral_eq_sSup {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IsBoundedOnIcc f a b) (hg : MonotoneOn g (Icc a b)) :
    lowerRiemannStieltjesIntegral f g a b =
      sSup (range fun P : IntervalSubdivision a b ↦ P.lowerStieltjesSum f g) := by
  classical
  rw [lowerRiemannStieltjesIntegral_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hab, hf, hg⟩ h

/-- The upper Darboux–Stieltjes integral `inf_P U(P, f, g)` when `a ≤ b`, `IsBoundedOnIcc f a b`,
and `MonotoneOn g (Set.Icc a b)` (and `0` otherwise). -/
noncomputable def upperRiemannStieltjesIntegral (f g : ℝ → ℝ) (a b : ℝ) : ℝ := by
  classical
  exact if a ≤ b ∧ IsBoundedOnIcc f a b ∧ MonotoneOn g (Icc a b) then
    sInf (range fun P : IntervalSubdivision a b ↦ P.upperStieltjesSum f g)
  else 0

/-- Explicit unfolding of `upperRiemannStieltjesIntegral`. -/
theorem upperRiemannStieltjesIntegral_def (f g : ℝ → ℝ) (a b : ℝ) :
    upperRiemannStieltjesIntegral f g a b = by
      classical
      exact if a ≤ b ∧ IsBoundedOnIcc f a b ∧ MonotoneOn g (Icc a b) then
        sInf (range fun P : IntervalSubdivision a b ↦ P.upperStieltjesSum f g)
      else 0 := by rfl

/-- Evaluation of `upperRiemannStieltjesIntegral` under its domain hypotheses. -/
theorem upperRiemannStieltjesIntegral_eq_sInf {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IsBoundedOnIcc f a b) (hg : MonotoneOn g (Icc a b)) :
    upperRiemannStieltjesIntegral f g a b =
      sInf (range fun P : IntervalSubdivision a b ↦ P.upperStieltjesSum f g) := by
  classical
  rw [upperRiemannStieltjesIntegral_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hab, hf, hg⟩ h

/-- The range of lower Darboux–Stieltjes sums is bounded above when `f` is bounded on `[a, b]` and
`g` is monotone nondecreasing on `[a, b]`. -/
theorem bddAbove_range_lowerStieltjesSum {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IsBoundedOnIcc f a b) (hg : MonotoneOn g (Icc a b)) :
    BddAbove (range fun P : IntervalSubdivision a b ↦ P.lowerStieltjesSum f g) := by
  by_cases hab : a ≤ b
  · refine ⟨(IntervalSubdivision.uniform hab 1 Nat.one_pos).upperStieltjesSum f g, ?_⟩
    rintro _ ⟨P, rfl⟩
    exact IntervalSubdivision.lowerStieltjesSum_le_upperStieltjesSum_any hf.1 hf.2 hg P _
  · refine ⟨0, ?_⟩; rintro _ ⟨P, -⟩; exact absurd P.hab hab

/-- The range of upper Darboux–Stieltjes sums is bounded below when `f` is bounded on `[a, b]` and
`g` is monotone nondecreasing on `[a, b]`. -/
theorem bddBelow_range_upperStieltjesSum {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IsBoundedOnIcc f a b) (hg : MonotoneOn g (Icc a b)) :
    BddBelow (range fun P : IntervalSubdivision a b ↦ P.upperStieltjesSum f g) := by
  by_cases hab : a ≤ b
  · refine ⟨(IntervalSubdivision.uniform hab 1 Nat.one_pos).lowerStieltjesSum f g, ?_⟩
    rintro _ ⟨Q, rfl⟩
    exact IntervalSubdivision.lowerStieltjesSum_le_upperStieltjesSum_any hf.1 hf.2 hg _ Q
  · refine ⟨0, ?_⟩; rintro _ ⟨Q, -⟩; exact absurd Q.hab hab

/-- Every lower Darboux–Stieltjes sum is bounded above by `lowerRiemannStieltjesIntegral`. -/
theorem le_lowerRiemannStieltjesIntegral {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IsBoundedOnIcc f a b) (hg : MonotoneOn g (Icc a b)) (P : IntervalSubdivision a b) :
    P.lowerStieltjesSum f g ≤ lowerRiemannStieltjesIntegral f g a b := by
  rw [lowerRiemannStieltjesIntegral_eq_sSup P.hab hf hg]
  exact le_csSup (bddAbove_range_lowerStieltjesSum hf hg) ⟨P, rfl⟩

/-- Every upper Darboux–Stieltjes sum bounds `upperRiemannStieltjesIntegral` from above. -/
theorem upperRiemannStieltjesIntegral_le {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IsBoundedOnIcc f a b) (hg : MonotoneOn g (Icc a b)) (P : IntervalSubdivision a b) :
    upperRiemannStieltjesIntegral f g a b ≤ P.upperStieltjesSum f g := by
  rw [upperRiemannStieltjesIntegral_eq_sInf P.hab hf hg]
  exact csInf_le (bddBelow_range_upperStieltjesSum hf hg) ⟨P, rfl⟩

/-- The lower Darboux–Stieltjes integral never exceeds the upper Darboux–Stieltjes integral. -/
theorem lowerRiemannStieltjesIntegral_le_upperRiemannStieltjesIntegral (f g : ℝ → ℝ) (a b : ℝ) :
    lowerRiemannStieltjesIntegral f g a b ≤ upperRiemannStieltjesIntegral f g a b := by
  classical
  rw [lowerRiemannStieltjesIntegral_def, upperRiemannStieltjesIntegral_def]
  split_ifs with h
  · obtain ⟨hab, hf, hg⟩ := h
    have hne : (range fun P : IntervalSubdivision a b ↦ P.lowerStieltjesSum f g).Nonempty :=
      ⟨_, ⟨IntervalSubdivision.uniform hab 1 Nat.one_pos, rfl⟩⟩
    have hne' : (range fun Q : IntervalSubdivision a b ↦ Q.upperStieltjesSum f g).Nonempty :=
      ⟨_, ⟨IntervalSubdivision.uniform hab 1 Nat.one_pos, rfl⟩⟩
    refine csSup_le hne ?_
    rintro _ ⟨P, rfl⟩
    refine le_csInf hne' ?_
    rintro _ ⟨Q, rfl⟩
    exact IntervalSubdivision.lowerStieltjesSum_le_upperStieltjesSum_any hf.1 hf.2 hg P Q
  · exact le_rfl

/-- Uniqueness of the refinement-directed Riemann–Stieltjes integral on `[a, b]`. -/
theorem HasRiemannStieltjesIntegral.unique {f g : ℝ → ℝ} {a b I₁ I₂ : ℝ}
    (h₁ : HasRiemannStieltjesIntegral f g a b I₁)
    (h₂ : HasRiemannStieltjesIntegral f g a b I₂) : I₁ = I₂ := by
  by_contra hne
  have hpos : 0 < |I₁ - I₂| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨P₁, hP₁⟩ := h₁.2.2 (|I₁ - I₂| / 2) hpos
  obtain ⟨P₂, hP₂⟩ := h₂.2.2 (|I₁ - I₂| / 2) hpos
  let R := P₁.refine P₂
  have hR₁ := hP₁ R (IntervalSubdivision.isRefinement_refine_left P₁ P₂)
    (fun k ↦ R.pts k.castSucc) R.isTag_pts_castSucc
  have hR₂ := hP₂ R (IntervalSubdivision.isRefinement_refine_right P₁ P₂)
    (fun k ↦ R.pts k.castSucc) R.isTag_pts_castSucc
  have htri : |I₁ - I₂| ≤ |R.taggedStieltjesSum (fun k ↦ R.pts k.castSucc) f g - I₁| +
      |R.taggedStieltjesSum (fun k ↦ R.pts k.castSucc) f g - I₂| := by
    rw [abs_sub_comm _ I₁]
    exact abs_sub_le I₁ _ I₂
  linarith

/-- If `RiemannStieltjesIntegrableOn f g a b`, then `riemannStieltjesIntegral f g a b` satisfies
`HasRiemannStieltjesIntegral`. -/
theorem RiemannStieltjesIntegrableOn.hasRiemannStieltjesIntegral {f g : ℝ → ℝ} {a b : ℝ}
    (h : RiemannStieltjesIntegrableOn f g a b) :
    HasRiemannStieltjesIntegral f g a b (riemannStieltjesIntegral f g a b) := by
  classical
  rw [riemannStieltjesIntegral_def]
  simp only [h, ↓reduceDIte]
  exact ((riemannStieltjesIntegrableOn_iff f g a b).mp h).choose_spec

/-- If `HasRiemannStieltjesIntegral f g a b I`, then `riemannStieltjesIntegral f g a b = I`. -/
theorem HasRiemannStieltjesIntegral.riemannStieltjesIntegral_eq {f g : ℝ → ℝ} {a b I : ℝ}
    (h : HasRiemannStieltjesIntegral f g a b I) :
    riemannStieltjesIntegral f g a b = I :=
  h.riemannStieltjesIntegrableOn.hasRiemannStieltjesIntegral.unique h

/-- On `[a, b]` with `a = b`, every function has Riemann–Stieltjes integral `0`. -/
theorem hasRiemannStieltjesIntegral_self (f g : ℝ → ℝ) {a b : ℝ} (h : a = b) :
    HasRiemannStieltjesIntegral f g a b 0 :=
  ⟨h.le, isBoundedOnIcc_of_eq f h, fun ε hε ↦
    ⟨IntervalSubdivision.uniform h.le 1 Nat.one_pos, fun Q _ ξ _ ↦ by
      rw [Q.taggedStieltjesSum_self h, sub_zero, abs_zero]; exact hε⟩⟩

@[simp]
theorem riemannStieltjesIntegrableOn_self (f g : ℝ → ℝ) (a : ℝ) :
    RiemannStieltjesIntegrableOn f g a a :=
  (hasRiemannStieltjesIntegral_self f g rfl).riemannStieltjesIntegrableOn

/-- On `[a, a]`, the Riemann–Stieltjes integral vanishes. -/
@[simp, grind =]
theorem riemannStieltjesIntegral_self (f g : ℝ → ℝ) (a : ℝ) :
    riemannStieltjesIntegral f g a a = 0 :=
  (hasRiemannStieltjesIntegral_self f g rfl).riemannStieltjesIntegral_eq

/-- A constant integrand `fun _ ↦ c` on `[a, b]` (`a ≤ b`) has Riemann–Stieltjes integral
`c * (g b - g a)` with respect to any `g`. -/
theorem hasRiemannStieltjesIntegral_const_left {a b : ℝ} (hab : a ≤ b) (c : ℝ) (g : ℝ → ℝ) :
    HasRiemannStieltjesIntegral (fun _ ↦ c) g a b (c * (g b - g a)) :=
  ⟨hab, isBoundedOnIcc_const c a b, fun ε hε ↦
    ⟨IntervalSubdivision.uniform hab 1 Nat.one_pos, fun Q _ ξ _ ↦ by simpa using hε⟩⟩

/-- Constant functions are Riemann–Stieltjes integrable on `[a, b]` (`a ≤ b`) with respect to any
`g`. -/
theorem riemannStieltjesIntegrableOn_const_left {a b : ℝ} (hab : a ≤ b) (c : ℝ) (g : ℝ → ℝ) :
    RiemannStieltjesIntegrableOn (fun _ ↦ c) g a b :=
  (hasRiemannStieltjesIntegral_const_left hab c g).riemannStieltjesIntegrableOn

/-- Riemann–Stieltjes integral of a constant integrand `fun _ ↦ c` on `[a, b]` (`a ≤ b`). -/
theorem riemannStieltjesIntegral_const_left {a b : ℝ} (hab : a ≤ b) (c : ℝ) (g : ℝ → ℝ) :
    riemannStieltjesIntegral (fun _ ↦ c) g a b = c * (g b - g a) :=
  (hasRiemannStieltjesIntegral_const_left hab c g).riemannStieltjesIntegral_eq

@[simp]
theorem riemannStieltjesIntegral_zero_left (g : ℝ → ℝ) (a b : ℝ) :
    riemannStieltjesIntegral (fun _ ↦ 0) g a b = 0 := by
  by_cases hab : a ≤ b
  · simpa using riemannStieltjesIntegral_const_left hab 0 g
  · exact riemannStieltjesIntegral_of_not_integrable fun h ↦ hab h.le

/-- Any bounded function `f` on `[a, b]` (`a ≤ b`) has Riemann–Stieltjes integral `0` with respect
to a constant integrator `fun _ ↦ c`. -/
theorem hasRiemannStieltjesIntegral_const_right {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IsBoundedOnIcc f a b) (c : ℝ) :
    HasRiemannStieltjesIntegral f (fun _ ↦ c) a b 0 :=
  ⟨hab, hf, fun ε hε ↦
    ⟨IntervalSubdivision.uniform hab 1 Nat.one_pos, fun Q _ ξ _ ↦ by simpa using hε⟩⟩

/-- Bounded functions on `[a, b]` (`a ≤ b`) are Riemann–Stieltjes integrable with respect to any
constant integrator. -/
theorem riemannStieltjesIntegrableOn_const_right {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IsBoundedOnIcc f a b) (c : ℝ) :
    RiemannStieltjesIntegrableOn f (fun _ ↦ c) a b :=
  (hasRiemannStieltjesIntegral_const_right hab hf c).riemannStieltjesIntegrableOn

/-- The Riemann–Stieltjes integral with respect to a constant integrator vanishes identically. -/
@[simp]
theorem riemannStieltjesIntegral_const_right (f : ℝ → ℝ) (a b c : ℝ) :
    riemannStieltjesIntegral f (fun _ ↦ c) a b = 0 := by
  by_cases h : a ≤ b ∧ IsBoundedOnIcc f a b
  · exact (hasRiemannStieltjesIntegral_const_right h.1 h.2 c).riemannStieltjesIntegral_eq
  · exact riemannStieltjesIntegral_of_not_integrable fun hi ↦ h ⟨hi.le, hi.isBoundedOnIcc⟩

/-- Congruence of `HasRiemannStieltjesIntegral` under agreement of `f` and `g` on `Set.Icc a b`. -/
theorem HasRiemannStieltjesIntegral.congr {f₁ f₂ g₁ g₂ : ℝ → ℝ} {a b I : ℝ}
    (h : HasRiemannStieltjesIntegral f₁ g₁ a b I) (hf : EqOn f₁ f₂ (Icc a b))
    (hg : EqOn g₁ g₂ (Icc a b)) :
    HasRiemannStieltjesIntegral f₂ g₂ a b I := by
  refine ⟨h.le, h.isBoundedOnIcc.congr hf, fun ε hε ↦ ?_⟩
  obtain ⟨P, hP⟩ := h.2.2 ε hε
  exact ⟨P, fun Q hQP ξ hξ ↦ by
    rw [← Q.taggedStieltjesSum_congr hξ hf hg]
    exact hP Q hQP ξ hξ⟩

/-- Congruence of `RiemannStieltjesIntegrableOn` under agreement of `f` and `g` on `Set.Icc a b`. -/
theorem RiemannStieltjesIntegrableOn.congr {f₁ f₂ g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (h : RiemannStieltjesIntegrableOn f₁ g₁ a b) (hf : EqOn f₁ f₂ (Icc a b))
    (hg : EqOn g₁ g₂ (Icc a b)) :
    RiemannStieltjesIntegrableOn f₂ g₂ a b :=
  let ⟨I, hI⟩ := h; ⟨I, hI.congr hf hg⟩

/-- Congruence of `riemannStieltjesIntegral` under agreement of `f` and `g` on `Set.Icc a b`. -/
theorem riemannStieltjesIntegral_congr {f₁ f₂ g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (hf : EqOn f₁ f₂ (Icc a b)) (hg : EqOn g₁ g₂ (Icc a b)) :
    riemannStieltjesIntegral f₁ g₁ a b = riemannStieltjesIntegral f₂ g₂ a b := by
  by_cases h₁ : RiemannStieltjesIntegrableOn f₁ g₁ a b
  · exact ((h₁.hasRiemannStieltjesIntegral.congr hf hg).riemannStieltjesIntegral_eq).symm
  · have h₂ : ¬RiemannStieltjesIntegrableOn f₂ g₂ a b := fun h ↦ h₁ (h.congr hf.symm hg.symm)
    rw [riemannStieltjesIntegral_of_not_integrable h₁,
      riemannStieltjesIntegral_of_not_integrable h₂]

/-- Additivity of `HasRiemannStieltjesIntegral` in the integrand `f`. -/
theorem HasRiemannStieltjesIntegral.add {f₁ f₂ g : ℝ → ℝ} {a b I₁ I₂ : ℝ}
    (h₁ : HasRiemannStieltjesIntegral f₁ g a b I₁)
    (h₂ : HasRiemannStieltjesIntegral f₂ g a b I₂) :
    HasRiemannStieltjesIntegral (fun x ↦ f₁ x + f₂ x) g a b (I₁ + I₂) := by
  refine ⟨h₁.le, h₁.isBoundedOnIcc.add h₂.isBoundedOnIcc, fun ε hε ↦ ?_⟩
  obtain ⟨P₁, hP₁⟩ := h₁.2.2 (ε / 2) (half_pos hε)
  obtain ⟨P₂, hP₂⟩ := h₂.2.2 (ε / 2) (half_pos hε)
  refine ⟨P₁.refine P₂, fun Q hQ ξ hξ ↦ ?_⟩
  have hQ₁ := hP₁ Q (hQ.trans (IntervalSubdivision.isRefinement_refine_left P₁ P₂)) ξ hξ
  have hQ₂ := hP₂ Q (hQ.trans (IntervalSubdivision.isRefinement_refine_right P₁ P₂)) ξ hξ
  rw [Q.taggedStieltjesSum_add]
  have htri : |(Q.taggedStieltjesSum ξ f₁ g + Q.taggedStieltjesSum ξ f₂ g) - (I₁ + I₂)| ≤
      |Q.taggedStieltjesSum ξ f₁ g - I₁| + |Q.taggedStieltjesSum ξ f₂ g - I₂| := by
    simpa only [add_sub_add_comm] using
      abs_add_le (Q.taggedStieltjesSum ξ f₁ g - I₁) (Q.taggedStieltjesSum ξ f₂ g - I₂)
  linarith

/-- Scalar multiplication in the integrand of `HasRiemannStieltjesIntegral`. -/
theorem HasRiemannStieltjesIntegral.const_mul {f g : ℝ → ℝ} {a b I : ℝ}
    (h : HasRiemannStieltjesIntegral f g a b I) (c : ℝ) :
    HasRiemannStieltjesIntegral (fun x ↦ c * f x) g a b (c * I) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using hasRiemannStieltjesIntegral_const_left h.le 0 g
  · refine ⟨h.le, h.isBoundedOnIcc.const_mul c, fun ε hε ↦ ?_⟩
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨P, hP⟩ := h.2.2 (ε / |c|) (div_pos hε hc_pos)
    refine ⟨P, fun Q hQP ξ hξ ↦ ?_⟩
    rw [Q.taggedStieltjesSum_const_mul, ← mul_sub, abs_mul]
    exact (mul_lt_mul_of_pos_left (hP Q hQP ξ hξ) hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne')

/-- Negation in the integrand of `HasRiemannStieltjesIntegral`. -/
theorem HasRiemannStieltjesIntegral.neg {f g : ℝ → ℝ} {a b I : ℝ}
    (h : HasRiemannStieltjesIntegral f g a b I) :
    HasRiemannStieltjesIntegral (fun x ↦ -f x) g a b (-I) := by
  simpa only [neg_one_mul] using h.const_mul (-1)

/-- Subtraction in the integrand of `HasRiemannStieltjesIntegral`. -/
theorem HasRiemannStieltjesIntegral.sub {f₁ f₂ g : ℝ → ℝ} {a b I₁ I₂ : ℝ}
    (h₁ : HasRiemannStieltjesIntegral f₁ g a b I₁)
    (h₂ : HasRiemannStieltjesIntegral f₂ g a b I₂) :
    HasRiemannStieltjesIntegral (fun x ↦ f₁ x - f₂ x) g a b (I₁ - I₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Finite-sum linearity of `HasRiemannStieltjesIntegral` in the integrand `f`. -/
theorem hasRiemannStieltjesIntegral_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    {g : ℝ → ℝ} {a b : ℝ} {I : ι → ℝ} (hab : a ≤ b)
    (h : ∀ i ∈ s, HasRiemannStieltjesIntegral (f i) g a b (I i)) :
    HasRiemannStieltjesIntegral (fun x ↦ ∑ i ∈ s, f i x) g a b (∑ i ∈ s, I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasRiemannStieltjesIntegral_const_left hab 0 g
  | @insert j s hj ih =>
    have hjI := h j (Finset.mem_insert_self j s)
    have hsI := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert hj] using hjI.add hsI

/-- Additivity of `HasRiemannStieltjesIntegral` in the integrator `g`. -/
theorem HasRiemannStieltjesIntegral.add_right {f g₁ g₂ : ℝ → ℝ} {a b I₁ I₂ : ℝ}
    (h₁ : HasRiemannStieltjesIntegral f g₁ a b I₁)
    (h₂ : HasRiemannStieltjesIntegral f g₂ a b I₂) :
    HasRiemannStieltjesIntegral f (fun x ↦ g₁ x + g₂ x) a b (I₁ + I₂) := by
  refine ⟨h₁.le, h₁.isBoundedOnIcc, fun ε hε ↦ ?_⟩
  obtain ⟨P₁, hP₁⟩ := h₁.2.2 (ε / 2) (half_pos hε)
  obtain ⟨P₂, hP₂⟩ := h₂.2.2 (ε / 2) (half_pos hε)
  refine ⟨P₁.refine P₂, fun Q hQ ξ hξ ↦ ?_⟩
  have hQ₁ := hP₁ Q (hQ.trans (IntervalSubdivision.isRefinement_refine_left P₁ P₂)) ξ hξ
  have hQ₂ := hP₂ Q (hQ.trans (IntervalSubdivision.isRefinement_refine_right P₁ P₂)) ξ hξ
  rw [Q.taggedStieltjesSum_add_right]
  have htri : |(Q.taggedStieltjesSum ξ f g₁ + Q.taggedStieltjesSum ξ f g₂) - (I₁ + I₂)| ≤
      |Q.taggedStieltjesSum ξ f g₁ - I₁| + |Q.taggedStieltjesSum ξ f g₂ - I₂| := by
    simpa only [add_sub_add_comm] using
      abs_add_le (Q.taggedStieltjesSum ξ f g₁ - I₁) (Q.taggedStieltjesSum ξ f g₂ - I₂)
  linarith

/-- Scalar multiplication in the integrator of `HasRiemannStieltjesIntegral`. -/
theorem HasRiemannStieltjesIntegral.const_mul_right {f g : ℝ → ℝ} {a b I : ℝ}
    (h : HasRiemannStieltjesIntegral f g a b I) (c : ℝ) :
    HasRiemannStieltjesIntegral f (fun x ↦ c * g x) a b (c * I) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using hasRiemannStieltjesIntegral_const_right h.le h.isBoundedOnIcc 0
  · refine ⟨h.le, h.isBoundedOnIcc, fun ε hε ↦ ?_⟩
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨P, hP⟩ := h.2.2 (ε / |c|) (div_pos hε hc_pos)
    refine ⟨P, fun Q hQP ξ hξ ↦ ?_⟩
    rw [Q.taggedStieltjesSum_const_mul_right, ← mul_sub, abs_mul]
    exact (mul_lt_mul_of_pos_left (hP Q hQP ξ hξ) hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne')

/-- Negation in the integrator of `HasRiemannStieltjesIntegral`. -/
theorem HasRiemannStieltjesIntegral.neg_right {f g : ℝ → ℝ} {a b I : ℝ}
    (h : HasRiemannStieltjesIntegral f g a b I) :
    HasRiemannStieltjesIntegral f (fun x ↦ -g x) a b (-I) := by
  simpa only [neg_one_mul] using h.const_mul_right (-1)

/-- Subtraction in the integrator of `HasRiemannStieltjesIntegral`. -/
theorem HasRiemannStieltjesIntegral.sub_right {f g₁ g₂ : ℝ → ℝ} {a b I₁ I₂ : ℝ}
    (h₁ : HasRiemannStieltjesIntegral f g₁ a b I₁)
    (h₂ : HasRiemannStieltjesIntegral f g₂ a b I₂) :
    HasRiemannStieltjesIntegral f (fun x ↦ g₁ x - g₂ x) a b (I₁ - I₂) := by
  simpa only [sub_eq_add_neg] using h₁.add_right h₂.neg_right

/-- Closure of `RiemannStieltjesIntegrableOn` under integrand addition. -/
theorem RiemannStieltjesIntegrableOn.add {f₁ f₂ g : ℝ → ℝ} {a b : ℝ}
    (h₁ : RiemannStieltjesIntegrableOn f₁ g a b) (h₂ : RiemannStieltjesIntegrableOn f₂ g a b) :
    RiemannStieltjesIntegrableOn (fun x ↦ f₁ x + f₂ x) g a b :=
  let ⟨I₁, hI₁⟩ := h₁; let ⟨I₂, hI₂⟩ := h₂; ⟨I₁ + I₂, hI₁.add hI₂⟩

/-- Closure of `RiemannStieltjesIntegrableOn` under integrand scalar multiplication. -/
theorem RiemannStieltjesIntegrableOn.const_mul {f g : ℝ → ℝ} {a b : ℝ}
    (h : RiemannStieltjesIntegrableOn f g a b) (c : ℝ) :
    RiemannStieltjesIntegrableOn (fun x ↦ c * f x) g a b :=
  let ⟨I, hI⟩ := h; ⟨c * I, hI.const_mul c⟩

/-- Closure of `RiemannStieltjesIntegrableOn` under integrand negation. -/
theorem RiemannStieltjesIntegrableOn.neg {f g : ℝ → ℝ} {a b : ℝ}
    (h : RiemannStieltjesIntegrableOn f g a b) :
    RiemannStieltjesIntegrableOn (fun x ↦ -f x) g a b :=
  let ⟨I, hI⟩ := h; ⟨-I, hI.neg⟩

/-- Closure of `RiemannStieltjesIntegrableOn` under integrand subtraction. -/
theorem RiemannStieltjesIntegrableOn.sub {f₁ f₂ g : ℝ → ℝ} {a b : ℝ}
    (h₁ : RiemannStieltjesIntegrableOn f₁ g a b) (h₂ : RiemannStieltjesIntegrableOn f₂ g a b) :
    RiemannStieltjesIntegrableOn (fun x ↦ f₁ x - f₂ x) g a b :=
  let ⟨I₁, hI₁⟩ := h₁; let ⟨I₂, hI₂⟩ := h₂; ⟨I₁ - I₂, hI₁.sub hI₂⟩

/-- Closure of `RiemannStieltjesIntegrableOn` under finite integrand sums. -/
theorem riemannStieltjesIntegrableOn_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ i ∈ s, RiemannStieltjesIntegrableOn (f i) g a b) :
    RiemannStieltjesIntegrableOn (fun x ↦ ∑ i ∈ s, f i x) g a b :=
  (hasRiemannStieltjesIntegral_finset_sum hab
    fun i hi ↦ (h i hi).hasRiemannStieltjesIntegral).riemannStieltjesIntegrableOn

/-- Closure of `RiemannStieltjesIntegrableOn` under integrator addition. -/
theorem RiemannStieltjesIntegrableOn.add_right {f g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (h₁ : RiemannStieltjesIntegrableOn f g₁ a b) (h₂ : RiemannStieltjesIntegrableOn f g₂ a b) :
    RiemannStieltjesIntegrableOn f (fun x ↦ g₁ x + g₂ x) a b :=
  let ⟨I₁, hI₁⟩ := h₁; let ⟨I₂, hI₂⟩ := h₂; ⟨I₁ + I₂, hI₁.add_right hI₂⟩

/-- Closure of `RiemannStieltjesIntegrableOn` under integrator scalar multiplication. -/
theorem RiemannStieltjesIntegrableOn.const_mul_right {f g : ℝ → ℝ} {a b : ℝ}
    (h : RiemannStieltjesIntegrableOn f g a b) (c : ℝ) :
    RiemannStieltjesIntegrableOn f (fun x ↦ c * g x) a b :=
  let ⟨I, hI⟩ := h; ⟨c * I, hI.const_mul_right c⟩

/-- Closure of `RiemannStieltjesIntegrableOn` under integrator negation. -/
theorem RiemannStieltjesIntegrableOn.neg_right {f g : ℝ → ℝ} {a b : ℝ}
    (h : RiemannStieltjesIntegrableOn f g a b) :
    RiemannStieltjesIntegrableOn f (fun x ↦ -g x) a b :=
  let ⟨I, hI⟩ := h; ⟨-I, hI.neg_right⟩

/-- Closure of `RiemannStieltjesIntegrableOn` under integrator subtraction. -/
theorem RiemannStieltjesIntegrableOn.sub_right {f g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (h₁ : RiemannStieltjesIntegrableOn f g₁ a b) (h₂ : RiemannStieltjesIntegrableOn f g₂ a b) :
    RiemannStieltjesIntegrableOn f (fun x ↦ g₁ x - g₂ x) a b :=
  let ⟨I₁, hI₁⟩ := h₁; let ⟨I₂, hI₂⟩ := h₂; ⟨I₁ - I₂, hI₁.sub_right hI₂⟩

/-- Additivity of `riemannStieltjesIntegral` in the integrand `f`. -/
theorem riemannStieltjesIntegral_add {f₁ f₂ g : ℝ → ℝ} {a b : ℝ}
    (h₁ : RiemannStieltjesIntegrableOn f₁ g a b) (h₂ : RiemannStieltjesIntegrableOn f₂ g a b) :
    riemannStieltjesIntegral (fun x ↦ f₁ x + f₂ x) g a b =
      riemannStieltjesIntegral f₁ g a b + riemannStieltjesIntegral f₂ g a b :=
  (h₁.hasRiemannStieltjesIntegral.add h₂.hasRiemannStieltjesIntegral).riemannStieltjesIntegral_eq

/-- Scalar homogeneity of `riemannStieltjesIntegral` in the integrand `f`. -/
theorem riemannStieltjesIntegral_const_mul (c : ℝ) (f g : ℝ → ℝ) (a b : ℝ) :
    riemannStieltjesIntegral (fun x ↦ c * f x) g a b = c * riemannStieltjesIntegral f g a b := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hf : RiemannStieltjesIntegrableOn f g a b
    · exact (hf.hasRiemannStieltjesIntegral.const_mul c).riemannStieltjesIntegral_eq
    · have hcf : ¬RiemannStieltjesIntegrableOn (fun x ↦ c * f x) g a b := by
        intro h
        have hf' := h.const_mul c⁻¹
        refine hf (hf'.congr (fun x _ ↦ ?_) (eqOn_refl g _))
        exact inv_mul_cancel_left₀ hc (f x)
      rw [riemannStieltjesIntegral_of_not_integrable hf,
        riemannStieltjesIntegral_of_not_integrable hcf, mul_zero]

/-- Negation in the integrand of `riemannStieltjesIntegral`. -/
theorem riemannStieltjesIntegral_neg (f g : ℝ → ℝ) (a b : ℝ) :
    riemannStieltjesIntegral (fun x ↦ -f x) g a b = -riemannStieltjesIntegral f g a b := by
  simpa only [neg_one_mul] using riemannStieltjesIntegral_const_mul (-1) f g a b

/-- Subtraction in the integrand of `riemannStieltjesIntegral`. -/
theorem riemannStieltjesIntegral_sub {f₁ f₂ g : ℝ → ℝ} {a b : ℝ}
    (h₁ : RiemannStieltjesIntegrableOn f₁ g a b) (h₂ : RiemannStieltjesIntegrableOn f₂ g a b) :
    riemannStieltjesIntegral (fun x ↦ f₁ x - f₂ x) g a b =
      riemannStieltjesIntegral f₁ g a b - riemannStieltjesIntegral f₂ g a b :=
  (h₁.hasRiemannStieltjesIntegral.sub h₂.hasRiemannStieltjesIntegral).riemannStieltjesIntegral_eq

/-- Finite-sum linearity of `riemannStieltjesIntegral` in the integrand `f`. -/
theorem riemannStieltjesIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {g : ℝ → ℝ} {a b : ℝ} (h : ∀ i ∈ s, RiemannStieltjesIntegrableOn (f i) g a b) :
    riemannStieltjesIntegral (fun x ↦ ∑ i ∈ s, f i x) g a b =
      ∑ i ∈ s, riemannStieltjesIntegral (f i) g a b := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp
  · exact (hasRiemannStieltjesIntegral_finset_sum (h j hj).le
      fun i hi ↦ (h i hi).hasRiemannStieltjesIntegral).riemannStieltjesIntegral_eq

/-- Additivity of `riemannStieltjesIntegral` in the integrator `g`. -/
theorem riemannStieltjesIntegral_add_right {f g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (h₁ : RiemannStieltjesIntegrableOn f g₁ a b) (h₂ : RiemannStieltjesIntegrableOn f g₂ a b) :
    riemannStieltjesIntegral f (fun x ↦ g₁ x + g₂ x) a b =
      riemannStieltjesIntegral f g₁ a b + riemannStieltjesIntegral f g₂ a b :=
  (h₁.hasRiemannStieltjesIntegral.add_right
    h₂.hasRiemannStieltjesIntegral).riemannStieltjesIntegral_eq

/-- Scalar homogeneity of `riemannStieltjesIntegral` in the integrator `g`. -/
theorem riemannStieltjesIntegral_const_mul_right (c : ℝ) (f g : ℝ → ℝ) (a b : ℝ) :
    riemannStieltjesIntegral f (fun x ↦ c * g x) a b = c * riemannStieltjesIntegral f g a b := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hg : RiemannStieltjesIntegrableOn f g a b
    · exact (hg.hasRiemannStieltjesIntegral.const_mul_right c).riemannStieltjesIntegral_eq
    · have hcg : ¬RiemannStieltjesIntegrableOn f (fun x ↦ c * g x) a b := by
        intro h
        have hg' := h.const_mul_right c⁻¹
        refine hg (hg'.congr (eqOn_refl f _) fun x _ ↦ ?_)
        exact inv_mul_cancel_left₀ hc (g x)
      rw [riemannStieltjesIntegral_of_not_integrable hg,
        riemannStieltjesIntegral_of_not_integrable hcg, mul_zero]

/-- Negation in the integrator of `riemannStieltjesIntegral`. -/
theorem riemannStieltjesIntegral_neg_right (f g : ℝ → ℝ) (a b : ℝ) :
    riemannStieltjesIntegral f (fun x ↦ -g x) a b = -riemannStieltjesIntegral f g a b := by
  simpa only [neg_one_mul] using riemannStieltjesIntegral_const_mul_right (-1) f g a b

/-- Subtraction in the integrator of `riemannStieltjesIntegral`. -/
theorem riemannStieltjesIntegral_sub_right {f g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (h₁ : RiemannStieltjesIntegrableOn f g₁ a b) (h₂ : RiemannStieltjesIntegrableOn f g₂ a b) :
    riemannStieltjesIntegral f (fun x ↦ g₁ x - g₂ x) a b =
      riemannStieltjesIntegral f g₁ a b - riemannStieltjesIntegral f g₂ a b :=
  (h₁.hasRiemannStieltjesIntegral.sub_right
    h₂.hasRiemannStieltjesIntegral).riemannStieltjesIntegral_eq

end RiemannStieltjesIntegral

end MeasureTheory

end
