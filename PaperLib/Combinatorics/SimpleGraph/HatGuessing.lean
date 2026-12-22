module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.SimpleGraph.Degeneracy

/-!
# Hat Guessing Games on Simple Graphs

Reusable theory of ordinary and proper deterministic hat-guessing strategies, neighbor-avoiding
normalization, and the ordinary (`SimpleGraph.hatGuessingNumber`) and proper
(`SimpleGraph.properHatGuessingNumber`) hat-guessing numbers on canonical `SimpleGraph V` carriers.

## Main declarations

- **Strategies & evaluation**: `SimpleGraph.HatStrategy`, `SimpleGraph.HatStrategy.eval`,
  `SimpleGraph.HatStrategy.eval_eq_of_eqOn_neighborSet`, `SimpleGraph.HatStrategy.ofLE`,
  `SimpleGraph.HatStrategy.comapColors`, `SimpleGraph.HatStrategy.congr`,
  `SimpleGraph.HatStrategy.congr_refl`, `SimpleGraph.HatStrategy.congr_trans`.
- **Winning predicates & normalization**: `SimpleGraph.HatStrategy.IsWinning`,
  `SimpleGraph.HatStrategy.IsProperWinning`, `SimpleGraph.HatStrategy.AvoidsNeighbors`,
  `SimpleGraph.HatStrategy.avoidsNeighbors_congr_iff`,
  `SimpleGraph.HatStrategy.IsProperWinning.exists_avoidsNeighbors`.
- **Graph invariants & structural properties**: `SimpleGraph.HasWinningStrategy`,
  `SimpleGraph.HasProperWinningStrategy`, `SimpleGraph.hatGuessingNumber`,
  `SimpleGraph.properHatGuessingNumber`, `SimpleGraph.hatGuessingNumber_pos`,
  `SimpleGraph.properHatGuessingNumber_pos`, `SimpleGraph.Iso.hatGuessingNumber_eq`,
  `SimpleGraph.Iso.properHatGuessingNumber_eq`, `SimpleGraph.hatGuessingNumber_mono`,
  `SimpleGraph.properHatGuessingNumber_mono`,
  `SimpleGraph.chromaticNumber_toNat_le_properHatGuessingNumber`,
  `SimpleGraph.properHatGuessingNumber_eq_sSup_colorable`.
- **Counting & general upper bounds**: `SimpleGraph.nonempty_coloring_of_maxDegree_lt`,
  `SimpleGraph.card_filter_eval_eq_le_card_coloring`, `SimpleGraph.sum_correctGuesses_le`,
  `SimpleGraph.HasWinningStrategy.le_card`,
  `SimpleGraph.HasProperWinningStrategy.le_card_add_maxDegree`,
  `SimpleGraph.hatGuessingNumber_le_properHatGuessingNumber`,
  `SimpleGraph.hatGuessingNumber_le_card`,
  `SimpleGraph.properHatGuessingNumber_le_card_add_maxDegree`,
  `SimpleGraph.hasWinningStrategy_iff_pos_le`,
  `SimpleGraph.hasProperWinningStrategy_iff_pos_le`.
- **Base cases & concrete witnesses**: `SimpleGraph.hatGuessingNumber_of_isEmpty`,
  `SimpleGraph.properHatGuessingNumber_of_isEmpty`, `SimpleGraph.hatGuessingNumber_bot`,
  `SimpleGraph.properHatGuessingNumber_bot`,
  `SimpleGraph.hatGuessingNumber_completeGraph_fin_two`,
  `SimpleGraph.properHatGuessingNumber_completeGraph_fin_two`,
  `SimpleGraph.five_le_properHatGuessingNumber_completeGraph_fin_three`,
  `SimpleGraph.properHatGuessingNumber_completeGraph_fin_three`.

## References

* Ioannis Kakatelis, *An upper bound on the proper hat guessing number of graphs*,
  arXiv:2610.04124 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Strategies, Evaluation, and Structural Maps -/

section HatStrategyAPI

variable {V W α β : Type*}

/-- A deterministic hat-guessing strategy on `G` with color type `α`: player `u` outputs a
guess in `α` depending only on the hat colors assigned to `G.neighborSet u`. -/
@[ext]
structure HatStrategy (G : SimpleGraph V) (α : Type*) where
  /-- Local guessing function at vertex `u`, depending only on the colors of `G.neighborSet u`. -/
  guess : ∀ u : V, (G.neighborSet u → α) → α

/-- Evaluate strategy `S` at vertex `u` on a hat assignment `c : V → α`. -/
def HatStrategy.eval {G : SimpleGraph V} (S : G.HatStrategy α) (c : V → α) (u : V) : α :=
  S.guess u (fun w : G.neighborSet u ↦ c w.val)

/-- Definitional expansion of `SimpleGraph.HatStrategy.eval`. -/
theorem HatStrategy.eval_def {G : SimpleGraph V} (S : G.HatStrategy α) (c : V → α) (u : V) :
    S.eval c u = S.guess u (fun w : G.neighborSet u ↦ c w.val) := rfl

@[simp, grind =]
theorem HatStrategy.eval_mk {G : SimpleGraph V}
    (g : ∀ u : V, (G.neighborSet u → α) → α) (c : V → α) (u : V) :
    (HatStrategy.mk (G := G) g).eval c u = g u (fun w : G.neighborSet u ↦ c w.val) := rfl

/-- Evaluation at `u` depends only on the values of the coloring on `G.neighborSet u`. -/
theorem HatStrategy.eval_eq_of_eqOn_neighborSet {G : SimpleGraph V} (S : G.HatStrategy α)
    {c₁ c₂ : V → α} {u : V} (h : ∀ w : V, G.Adj u w → c₁ w = c₂ w) :
    S.eval c₁ u = S.eval c₂ u := by
  simp only [HatStrategy.eval_def]
  congr 1; funext w; exact h w.val w.property

/-- Lift a strategy on `G` to a supergraph `H` (`G ≤ H`) by ignoring extra neighbor edges. -/
def HatStrategy.ofLE {G H : SimpleGraph V} (h : G ≤ H) (S : G.HatStrategy α) : H.HatStrategy α where
  guess u σ := S.guess u (fun w : G.neighborSet u ↦ σ ⟨w.val, h w.property⟩)

@[simp, grind =]
theorem HatStrategy.eval_ofLE {G H : SimpleGraph V} (h : G ≤ H) (S : G.HatStrategy α)
    (c : V → α) (u : V) : (S.ofLE h).eval c u = S.eval c u := rfl

/-- Pull back a strategy on color type `β` along a map `ι : α → β` and post-composition
`r : β → α`. -/
def HatStrategy.comapColors {G : SimpleGraph V} (S : G.HatStrategy β)
    (ι : α → β) (r : β → α) : G.HatStrategy α where
  guess u σ := r (S.guess u (fun w ↦ ι (σ w)))

@[simp, grind =]
theorem HatStrategy.eval_comapColors {G : SimpleGraph V} (S : G.HatStrategy β)
    (ι : α → β) (r : β → α) (c : V → α) (u : V) :
    (S.comapColors ι r).eval c u = r (S.eval (fun v ↦ ι (c v)) u) := rfl

/-- Equivalence of guessing strategies induced by a graph isomorphism and a color bijection. -/
def HatStrategy.congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (g : α ≃ β) :
    G.HatStrategy α ≃ H.HatStrategy β where
  toFun S :=
    { guess := fun w σ ↦
        g (S.guess (e.symm w) (fun v ↦ g.symm (σ ⟨e v.val, by
          have hadj : H.Adj (e (e.symm w)) (e v.val) := e.map_adj_iff.mpr v.property
          rwa [e.apply_symm_apply] at hadj⟩))) }
  invFun S :=
    { guess := fun u σ ↦
        g.symm (S.guess (e u) (fun w ↦ g (σ ⟨e.symm w.val, by
          have hadj : G.Adj (e.symm (e u)) (e.symm w.val) := e.symm.map_adj_iff.mpr w.property
          rwa [e.symm_apply_apply] at hadj⟩))) }
  left_inv S := by
    ext u σ
    dsimp only
    rw [g.symm_apply_apply]
    have hguess : ∀ (x y : V) (hxy : x = y) (f : G.neighborSet x → α) (σ' : G.neighborSet y → α),
        (∀ v : G.neighborSet y, f ⟨v.val, hxy.symm ▸ v.property⟩ = σ' v) →
        S.guess x f = S.guess y σ' := by
      intro x y hxy f σ' hf
      subst hxy
      congr 1
      exact funext hf
    refine hguess (e.symm (e u)) u (e.symm_apply_apply u) _ _ fun v ↦ ?_
    rw [g.symm_apply_apply]
    exact congrArg σ (Subtype.ext (e.symm_apply_apply _))
  right_inv S := by
    ext w σ
    dsimp only
    rw [g.apply_symm_apply]
    have hguess : ∀ (x y : W) (hxy : x = y) (f : H.neighborSet x → β) (σ' : H.neighborSet y → β),
        (∀ v : H.neighborSet y, f ⟨v.val, hxy.symm ▸ v.property⟩ = σ' v) →
        S.guess x f = S.guess y σ' := by
      intro x y hxy f σ' hf
      subst hxy
      congr 1
      exact funext hf
    refine hguess (e (e.symm w)) w (e.apply_symm_apply w) _ _ fun v ↦ ?_
    rw [g.apply_symm_apply]
    exact congrArg σ (Subtype.ext (e.apply_symm_apply _))

@[simp, grind =]
theorem HatStrategy.eval_congr_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : α ≃ β) (S : G.HatStrategy α) (c : W → β) (w : W) :
    (HatStrategy.congr e g S).eval c w =
      g (S.eval (fun v ↦ g.symm (c (e v))) (e.symm w)) := rfl

@[simp]
theorem HatStrategy.congr_symm_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : α ≃ β) :
    (HatStrategy.congr e g).symm = HatStrategy.congr e.symm g.symm := rfl

@[simp]
theorem HatStrategy.congr_refl {G : SimpleGraph V} :
    HatStrategy.congr (RelIso.refl G.Adj) (Equiv.refl α) = Equiv.refl (G.HatStrategy α) := by
  ext S u σ
  rfl

@[simp]
theorem HatStrategy.congr_trans {U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} {γ : Type*} (e₁ : G ≃g H) (e₂ : H ≃g K) (g₁ : α ≃ β) (g₂ : β ≃ γ) :
    (HatStrategy.congr e₁ g₁).trans (HatStrategy.congr e₂ g₂) =
      HatStrategy.congr (e₁.trans e₂) (g₁.trans g₂) := by
  ext S u σ
  rfl

end HatStrategyAPI

/-! ### 2. Winning Predicates and Neighbor-Avoiding Normalization -/

section WinningPredicates

variable {V W α β : Type*}

/-- A strategy `S` is *winning* (ordinary hat-guessing game) if for every color assignment `c`,
at least one vertex guesses its own color correctly. -/
def HatStrategy.IsWinning {G : SimpleGraph V} (S : G.HatStrategy α) : Prop :=
  ∀ c : V → α, ∃ u : V, S.eval c u = c u

/-- Definitional expansion of `SimpleGraph.HatStrategy.IsWinning`. -/
theorem HatStrategy.isWinning_def {G : SimpleGraph V} (S : G.HatStrategy α) :
    S.IsWinning = ∀ c : V → α, ∃ u : V, S.eval c u = c u := rfl

@[simp, grind =]
theorem HatStrategy.isWinning_iff {G : SimpleGraph V} {S : G.HatStrategy α} :
    S.IsWinning ↔ ∀ c : V → α, ∃ u : V, S.eval c u = c u := Iff.rfl

/-- A strategy `S` is *proper winning* (proper hat-guessing game) if for every proper coloring
`c : G.Coloring α`, at least one vertex guesses its own color correctly. -/
def HatStrategy.IsProperWinning {G : SimpleGraph V} (S : G.HatStrategy α) : Prop :=
  ∀ c : G.Coloring α, ∃ u : V, S.eval c u = c u

/-- Definitional expansion of `SimpleGraph.HatStrategy.IsProperWinning`. -/
theorem HatStrategy.isProperWinning_def {G : SimpleGraph V} (S : G.HatStrategy α) :
    S.IsProperWinning = ∀ c : G.Coloring α, ∃ u : V, S.eval c u = c u := rfl

@[simp, grind =]
theorem HatStrategy.isProperWinning_iff {G : SimpleGraph V} {S : G.HatStrategy α} :
    S.IsProperWinning ↔ ∀ c : G.Coloring α, ∃ u : V, S.eval c u = c u := Iff.rfl

/-- Every ordinary winning strategy is a proper winning strategy. -/
theorem HatStrategy.IsWinning.isProperWinning {G : SimpleGraph V} {S : G.HatStrategy α}
    (h : S.IsWinning) : S.IsProperWinning := fun c ↦ h c

/-- No winning strategy exists on an empty vertex type. -/
theorem HatStrategy.IsWinning.nonempty {G : SimpleGraph V} {S : G.HatStrategy α}
    (h : S.IsWinning) (a : α) : Nonempty V :=
  let ⟨u, _⟩ := h (fun _ ↦ a); ⟨u⟩

/-- No proper winning strategy exists on an empty vertex type. -/
theorem HatStrategy.IsProperWinning.nonempty {G : SimpleGraph V} {S : G.HatStrategy α}
    (h : S.IsProperWinning) : Nonempty V := by
  by_contra hne
  have : IsEmpty V := not_nonempty_iff.mp hne
  obtain ⟨u, _⟩ := h Coloring.ofIsEmpty
  exact isEmptyElim u

/-- Lifting an ordinary winning strategy to a supergraph `H` (`G ≤ H`) preserves winning. -/
theorem HatStrategy.IsWinning.ofLE {G H : SimpleGraph V} (hle : G ≤ H) {S : G.HatStrategy α}
    (h : S.IsWinning) : (S.ofLE hle).IsWinning := fun c ↦ by
  simpa using h c

/-- Lifting a proper winning strategy to a supergraph `H` (`G ≤ H`) preserves proper winning. -/
theorem HatStrategy.IsProperWinning.ofLE {G H : SimpleGraph V} (hle : G ≤ H) {S : G.HatStrategy α}
    (h : S.IsProperWinning) : (S.ofLE hle).IsProperWinning := fun c ↦ by
  simpa using h (c.comap (Hom.ofLE hle))

/-- Pulling back a winning strategy along a retraction `(ι, r)` with `r ∘ ι = id` preserves
winning. -/
theorem HatStrategy.IsWinning.comapColors {G : SimpleGraph V} {S : G.HatStrategy β}
    (h : S.IsWinning) {ι : α → β} {r : β → α} (hr : Function.LeftInverse r ι) :
    (S.comapColors ι r).IsWinning := fun c ↦ by
  obtain ⟨u, hu⟩ := h (fun v ↦ ι (c v))
  exact ⟨u, by rw [HatStrategy.eval_comapColors, hu, hr (c u)]⟩

/-- Pulling back a proper winning strategy along an embedding `ι : α ↪ β` with left inverse
`r : β → α` preserves proper winning. -/
theorem HatStrategy.IsProperWinning.comapColors {G : SimpleGraph V} {S : G.HatStrategy β}
    (h : S.IsProperWinning) (ι : α ↪ β) {r : β → α} (hr : Function.LeftInverse r ι) :
    (S.comapColors ι r).IsProperWinning := fun c ↦ by
  obtain ⟨u, hu⟩ := h (G.recolorOfEmbedding ι c)
  exact ⟨u, by
    simpa [HatStrategy.eval_comapColors, Function.comp_def, hr (c u)] using congrArg r hu⟩

/-- Graph isomorphisms and color bijections preserve ordinary winning strategies. -/
theorem HatStrategy.isWinning_congr_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : α ≃ β) {S : G.HatStrategy α} :
    (HatStrategy.congr e g S).IsWinning ↔ S.IsWinning := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨w, hw⟩ := h (fun y ↦ g (c (e.symm y)))
    refine ⟨e.symm w, g.injective ?_⟩
    simpa only [HatStrategy.eval_congr_apply, Equiv.symm_apply_apply, RelIso.symm_apply_apply,
      RelIso.apply_symm_apply] using hw
  · obtain ⟨v, hv⟩ := h (fun x ↦ g.symm (c (e x)))
    refine ⟨e v, ?_⟩
    simp only [HatStrategy.eval_congr_apply, RelIso.symm_apply_apply]
    exact (congrArg g hv).trans (g.apply_symm_apply _)

/-- Graph isomorphisms and color bijections preserve proper winning strategies. -/
theorem HatStrategy.isProperWinning_congr_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : α ≃ β) {S : G.HatStrategy α} :
    (HatStrategy.congr e g S).IsProperWinning ↔ S.IsProperWinning := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨w, hw⟩ := h (coloringCongr e g c)
    have hcw : ∀ y, (coloringCongr e g c) y = g (c (e.symm y)) := fun _ ↦ rfl
    refine ⟨e.symm w, g.injective ?_⟩
    simpa only [HatStrategy.eval_congr_apply, hcw, Equiv.symm_apply_apply,
      RelIso.symm_apply_apply] using hw
  · obtain ⟨v, hv⟩ := h (coloringCongr e.symm g.symm c)
    have hfun : (coloringCongr e.symm g.symm c : V → α) = fun x ↦ g.symm (c (e x)) := rfl
    refine ⟨e v, ?_⟩
    simp only [HatStrategy.eval_congr_apply, RelIso.symm_apply_apply]
    have hv' : S.eval (fun x ↦ g.symm (c (e x))) v = g.symm (c (e v)) := by
      simpa only [hfun] using hv
    exact (congrArg g hv').trans (g.apply_symm_apply _)

/-- A strategy `S` is *neighbor-avoiding* on proper colorings if for every proper coloring `c`,
vertex `u`, and neighbor `w` of `u`, `S.eval c u ≠ c w`. -/
def HatStrategy.AvoidsNeighbors {G : SimpleGraph V} (S : G.HatStrategy α) : Prop :=
  ∀ (c : G.Coloring α) (u : V) (w : G.neighborSet u), S.eval c u ≠ c w.val

/-- Definitional expansion of `SimpleGraph.HatStrategy.AvoidsNeighbors`. -/
theorem HatStrategy.avoidsNeighbors_def {G : SimpleGraph V} (S : G.HatStrategy α) :
    S.AvoidsNeighbors =
      ∀ (c : G.Coloring α) (u : V) (w : G.neighborSet u), S.eval c u ≠ c w.val := rfl

@[simp, grind =]
theorem HatStrategy.avoidsNeighbors_iff {G : SimpleGraph V} {S : G.HatStrategy α} :
    S.AvoidsNeighbors ↔
      ∀ (c : G.Coloring α) (u : V) (w : G.neighborSet u), S.eval c u ≠ c w.val := Iff.rfl

/-- Graph isomorphisms and color bijections preserve neighbor-avoiding strategies. -/
theorem HatStrategy.avoidsNeighbors_congr_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : α ≃ β) {S : G.HatStrategy α} :
    (HatStrategy.congr e g S).AvoidsNeighbors ↔ S.AvoidsNeighbors := by
  refine ⟨fun h c u w ↦ ?_, fun h c u w ↦ ?_⟩
  · have hne := h (coloringCongr e g c) (e u) ⟨e w.val, e.map_adj_iff.mpr w.property⟩
    have heval : (HatStrategy.congr e g S).eval (coloringCongr e g c) (e u) =
        g (S.eval c u) := by
      simp only [HatStrategy.eval_congr_apply, RelIso.symm_apply_apply]
      congr 1
      refine S.eval_eq_of_eqOn_neighborSet fun v _ ↦ ?_
      change g.symm (g (c (e.symm (e v)))) = c v
      simp
    have hcol : (coloringCongr e g c) (e w.val) = g (c w.val) := by
      change g (c (e.symm (e w.val))) = g (c w.val)
      simp
    intro heq
    apply hne
    rw [heval, hcol, heq]
  · have hadj : G.Adj (e.symm u) (e.symm w.val) := e.symm.map_adj_iff.mpr w.property
    have hne := h (coloringCongr e.symm g.symm c) (e.symm u) ⟨e.symm w.val, hadj⟩
    have hfun : (coloringCongr e.symm g.symm c : V → α) = fun v ↦ g.symm (c (e v)) := rfl
    have hcw : (coloringCongr e.symm g.symm c) (e.symm w.val) = g.symm (c w.val) := by
      change g.symm (c (e (e.symm w.val))) = g.symm (c w.val)
      simp
    simp only [HatStrategy.eval_congr_apply]
    intro heq
    apply hne
    rw [hfun]
    exact (g.eq_symm_apply.mpr heq).trans hcw.symm

/-- **Neighbor-avoiding normalization**: every proper winning strategy can be normalized into a
proper winning strategy that never guesses a color appearing on any neighbor. -/
theorem HatStrategy.IsProperWinning.exists_avoidsNeighbors {G : SimpleGraph V}
    {S : G.HatStrategy α} (hS : S.IsProperWinning) :
    ∃ S' : G.HatStrategy α, S'.IsProperWinning ∧ S'.AvoidsNeighbors := by
  classical
  let guess' : ∀ u : V, (G.neighborSet u → α) → α := fun u σ ↦
    if ∀ w : G.neighborSet u, S.guess u σ ≠ σ w then S.guess u σ
    else if h : ∃ a : α, ∀ w : G.neighborSet u, a ≠ σ w then h.choose
    else S.guess u σ
  let S' : G.HatStrategy α := ⟨guess'⟩
  refine ⟨S', fun c ↦ ?_, fun c u w ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hS c
    have havoid : ∀ x : G.neighborSet u, S.guess u (fun y ↦ c y.val) ≠ c x.val := fun x ↦ by
      change S.eval c u ≠ c x.val
      rw [hu]; exact c.valid x.property
    refine ⟨u, ?_⟩
    change guess' u (fun w : G.neighborSet u ↦ c w.val) = c u
    dsimp only [guess']
    rw [ite_eq_left_of_eq_true _ _ (eq_true havoid)]
    exact hu
  · set σ : G.neighborSet u → α := fun x ↦ c x.val
    have hfresh : ∃ a : α, ∀ x : G.neighborSet u, a ≠ σ x :=
      ⟨c u, fun x ↦ c.valid x.property⟩
    change guess' u σ ≠ c w.val
    dsimp only [guess']
    by_cases h1 : ∀ x : G.neighborSet u, S.guess u σ ≠ σ x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      exact h1 w
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), dite_eq_left_of_eq_true (eq_true hfresh)]
      exact hfresh.choose_spec w

end WinningPredicates

/-! ### 3. Winning Existence Predicates and Hat Guessing Numbers -/

section HatGuessingNumbers

variable {V W : Type*}

/-- `G` admits a winning `q`-color ordinary hat-guessing strategy (with `0 < q`). -/
def HasWinningStrategy (G : SimpleGraph V) (q : ℕ) : Prop :=
  0 < q ∧ ∃ S : G.HatStrategy (Fin q), S.IsWinning

/-- Definitional expansion of `SimpleGraph.HasWinningStrategy`. -/
theorem hasWinningStrategy_def (G : SimpleGraph V) (q : ℕ) :
    G.HasWinningStrategy q = (0 < q ∧ ∃ S : G.HatStrategy (Fin q), S.IsWinning) := rfl

@[simp, grind =]
theorem hasWinningStrategy_iff {G : SimpleGraph V} {q : ℕ} :
    G.HasWinningStrategy q ↔ 0 < q ∧ ∃ S : G.HatStrategy (Fin q), S.IsWinning := Iff.rfl

/-- `G` admits a winning `q`-color proper hat-guessing strategy (with `0 < q`). -/
def HasProperWinningStrategy (G : SimpleGraph V) (q : ℕ) : Prop :=
  0 < q ∧ ∃ S : G.HatStrategy (Fin q), S.IsProperWinning

/-- Definitional expansion of `SimpleGraph.HasProperWinningStrategy`. -/
theorem hasProperWinningStrategy_def (G : SimpleGraph V) (q : ℕ) :
    G.HasProperWinningStrategy q =
      (0 < q ∧ ∃ S : G.HatStrategy (Fin q), S.IsProperWinning) := rfl

@[simp, grind =]
theorem hasProperWinningStrategy_iff {G : SimpleGraph V} {q : ℕ} :
    G.HasProperWinningStrategy q ↔
      0 < q ∧ ∃ S : G.HatStrategy (Fin q), S.IsProperWinning := Iff.rfl

/-- The ordinary hat guessing number $\mathrm{HG}(G)$. -/
noncomputable def hatGuessingNumber (G : SimpleGraph V) : ℕ :=
  sSup {q : ℕ | G.HasWinningStrategy q}

/-- Definitional expansion of `SimpleGraph.hatGuessingNumber`. -/
theorem hatGuessingNumber_def (G : SimpleGraph V) :
    G.hatGuessingNumber = sSup {q : ℕ | G.HasWinningStrategy q} := rfl

/-- The proper hat guessing number $\mathrm{HG}_P(G)$. -/
noncomputable def properHatGuessingNumber (G : SimpleGraph V) : ℕ :=
  sSup {q : ℕ | G.HasProperWinningStrategy q}

/-- Definitional expansion of `SimpleGraph.properHatGuessingNumber`. -/
theorem properHatGuessingNumber_def (G : SimpleGraph V) :
    G.properHatGuessingNumber = sSup {q : ℕ | G.HasProperWinningStrategy q} := rfl

/-- Every `q`-color ordinary winning strategy is also a `q`-color proper winning strategy. -/
theorem HasWinningStrategy.hasProperWinningStrategy {G : SimpleGraph V} {q : ℕ}
    (h : G.HasWinningStrategy q) : G.HasProperWinningStrategy q :=
  ⟨h.1, let ⟨S, hS⟩ := h.2; ⟨S, hS.isProperWinning⟩⟩

/-- Downward color-number monotonicity for `SimpleGraph.HasWinningStrategy`. -/
theorem HasWinningStrategy.mono_le_colors {G : SimpleGraph V} {q₁ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hle : q₁ ≤ q₂) (h : G.HasWinningStrategy q₂) : G.HasWinningStrategy q₁ := by
  obtain ⟨_, S, hS⟩ := h
  let ι : Fin q₁ → Fin q₂ := Fin.castLE hle
  let r : Fin q₂ → Fin q₁ := fun x ↦ if hx : x.val < q₁ then ⟨x.val, hx⟩ else ⟨0, hq₁⟩
  have hr : Function.LeftInverse r ι := fun y ↦ by simp [r, ι, y.isLt]
  exact ⟨hq₁, S.comapColors ι r, hS.comapColors hr⟩

/-- Downward color-number monotonicity for `SimpleGraph.HasProperWinningStrategy`. -/
theorem HasProperWinningStrategy.mono_le_colors {G : SimpleGraph V} {q₁ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hle : q₁ ≤ q₂) (h : G.HasProperWinningStrategy q₂) :
    G.HasProperWinningStrategy q₁ := by
  obtain ⟨_, S, hS⟩ := h
  let ι : Fin q₁ ↪ Fin q₂ := Fin.castLEEmb hle
  let r : Fin q₂ → Fin q₁ := fun x ↦ if hx : x.val < q₁ then ⟨x.val, hx⟩ else ⟨0, hq₁⟩
  have hr : Function.LeftInverse r ι := fun y ↦ by simp [r, ι, y.isLt]
  exact ⟨hq₁, S.comapColors ι r, hS.comapColors ι hr⟩

/-- Adding edges (`G ≤ H`) preserves `SimpleGraph.HasWinningStrategy`. -/
theorem HasWinningStrategy.mono_graph {G H : SimpleGraph V} (hle : G ≤ H) {q : ℕ}
    (h : G.HasWinningStrategy q) : H.HasWinningStrategy q :=
  ⟨h.1, let ⟨S, hS⟩ := h.2; ⟨S.ofLE hle, hS.ofLE hle⟩⟩

/-- Adding edges (`G ≤ H`) preserves `SimpleGraph.HasProperWinningStrategy`. -/
theorem HasProperWinningStrategy.mono_graph {G H : SimpleGraph V} (hle : G ≤ H) {q : ℕ}
    (h : G.HasProperWinningStrategy q) : H.HasProperWinningStrategy q :=
  ⟨h.1, let ⟨S, hS⟩ := h.2; ⟨S.ofLE hle, hS.ofLE hle⟩⟩

/-- Graph isomorphisms preserve `SimpleGraph.HasWinningStrategy`. -/
theorem Iso.hasWinningStrategy_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (q : ℕ) : G.HasWinningStrategy q ↔ H.HasWinningStrategy q := by
  refine ⟨fun ⟨hq, S, hS⟩ ↦ ⟨hq, HatStrategy.congr e (.refl _) S,
      (HatStrategy.isWinning_congr_iff e (.refl _)).mpr hS⟩,
    fun ⟨hq, S, hS⟩ ↦ ⟨hq, (HatStrategy.congr e (.refl _)).symm S,
      (HatStrategy.isWinning_congr_iff e (.refl _)).mp (by simpa using hS)⟩⟩

/-- Graph isomorphisms preserve `SimpleGraph.HasProperWinningStrategy`. -/
theorem Iso.hasProperWinningStrategy_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (q : ℕ) : G.HasProperWinningStrategy q ↔ H.HasProperWinningStrategy q := by
  refine ⟨fun ⟨hq, S, hS⟩ ↦ ⟨hq, HatStrategy.congr e (.refl _) S,
      (HatStrategy.isProperWinning_congr_iff e (.refl _)).mpr hS⟩,
    fun ⟨hq, S, hS⟩ ↦ ⟨hq, (HatStrategy.congr e (.refl _)).symm S,
      (HatStrategy.isProperWinning_congr_iff e (.refl _)).mp (by simpa using hS)⟩⟩

/-- Graph isomorphisms preserve `SimpleGraph.hatGuessingNumber`. -/
theorem Iso.hatGuessingNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.hatGuessingNumber = H.hatGuessingNumber := by
  simp only [hatGuessingNumber_def]
  congr 1; ext q; exact e.hasWinningStrategy_iff q

/-- Graph isomorphisms preserve `SimpleGraph.properHatGuessingNumber`. -/
theorem Iso.properHatGuessingNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.properHatGuessingNumber = H.properHatGuessingNumber := by
  simp only [properHatGuessingNumber_def]
  congr 1; ext q; exact e.hasProperWinningStrategy_iff q

/-- Every graph on a nonempty vertex set admits a `1`-color ordinary winning strategy. -/
theorem hasWinningStrategy_one_of_nonempty (G : SimpleGraph V) [Nonempty V] :
    G.HasWinningStrategy 1 :=
  ⟨zero_lt_one, ⟨fun _ _ ↦ 0⟩, fun c ↦
    ⟨Classical.arbitrary V, Subsingleton.elim _ (c (Classical.arbitrary V))⟩⟩

/-- Every nonempty finitely colorable graph admits a proper winning strategy with
`G.chromaticNumber.toNat` colors (using a constant strategy since minimum colorings are
surjective). -/
theorem hasProperWinningStrategy_chromaticNumber_toNat (G : SimpleGraph V) [Nonempty V]
    (hχ : G.chromaticNumber ≠ ⊤) :
    G.HasProperWinningStrategy G.chromaticNumber.toNat := by
  have hcol : G.Colorable G.chromaticNumber.toNat := colorable_of_chromaticNumber_ne_top hχ
  have hpos : 0 < G.chromaticNumber.toNat := by
    have hposE : 0 < G.chromaticNumber := hcol.chromaticNumber_pos
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hχ
    rw [← hn] at hposE ⊢
    exact_mod_cast hposE
  have hsurj : ∀ c : G.Coloring (Fin G.chromaticNumber.toNat), Function.Surjective c := by
    rw [← le_chromaticNumber_iff_forall_surjective]
    exact ENat.natCast_toNat_le_self _
  refine ⟨hpos, ⟨fun _ _ ↦ ⟨0, hpos⟩⟩, fun c ↦ ?_⟩
  obtain ⟨u, hu⟩ := hsurj c ⟨0, hpos⟩
  exact ⟨u, hu.symm⟩

/-- On an empty vertex type, `SimpleGraph.hatGuessingNumber` equals `0`. -/
@[simp]
theorem hatGuessingNumber_of_isEmpty (G : SimpleGraph V) [IsEmpty V] :
    G.hatGuessingNumber = 0 := by
  have hempty : {q : ℕ | G.HasWinningStrategy q} = ∅ := Set.eq_empty_of_forall_notMem fun q hq ↦ by
    obtain ⟨hqpos, S, hS⟩ := hq
    exact isEmptyElim (hS.nonempty ⟨0, hqpos⟩).some
  rw [hatGuessingNumber_def, hempty]
  simp

/-- On an empty vertex type, `SimpleGraph.properHatGuessingNumber` equals `0`. -/
@[simp]
theorem properHatGuessingNumber_of_isEmpty (G : SimpleGraph V) [IsEmpty V] :
    G.properHatGuessingNumber = 0 := by
  have hempty : {q : ℕ | G.HasProperWinningStrategy q} = ∅ :=
    Set.eq_empty_of_forall_notMem fun q hq ↦
      isEmptyElim (let ⟨_, _, hS⟩ := hq; hS.nonempty).some
  rw [properHatGuessingNumber_def, hempty]
  simp

end HatGuessingNumbers

/-! ### 4. Neighborhood-Fiber Counting and Finite Upper Bounds -/

section FiberBounds

variable {V : Type*}

private lemma colorable_of_maxDegree_lt [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq : G.maxDegree < q) : G.Colorable q :=
  G.isSubgraphDegenerate_maxDegree.colorable_of_finite.mono hq

/-- Whenever `G.maxDegree < q`, the set of proper `q`-colorings of `G` is nonempty. -/
theorem nonempty_coloring_of_maxDegree_lt [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (hq : G.maxDegree < q) : Nonempty (G.Coloring (Fin q)) :=
  colorable_of_maxDegree_lt G hq

/-- **Neighborhood-fiber upper bound at a single vertex**: for any finite graph `G`, strategy `S`
with `q` colors, and vertex `u` with `G.degree u ≤ q`,
`(q - G.degree u) * #{c : G.Coloring (Fin q) | S.eval c u = c u} ≤`
`Fintype.card (G.Coloring (Fin q))`. -/
theorem card_filter_eval_eq_le_card_coloring [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (S : G.HatStrategy (Fin q)) (u : V) (hq : G.degree u ≤ q) :
    (q - G.degree u) * #{c : G.Coloring (Fin q) | S.eval c u = c u} ≤
      Fintype.card (G.Coloring (Fin q)) := by
  classical
  let V' : Set V := {w : V | w ≠ u}
  let G' := G.induce V'
  let res : G.Coloring (Fin q) → G'.Coloring (Fin q) :=
    fun c ↦ c.comap (Embedding.induce V').toHom
  let F : G'.Coloring (Fin q) → Finset (G.Coloring (Fin q)) :=
    fun g ↦ Finset.univ.filter fun c ↦ res c = g
  have hpart : (Finset.univ : Finset (G.Coloring (Fin q))) =
      Finset.univ.biUnion F := by
    ext c; simp [F]
  have hdisj : (Set.univ : Set (G'.Coloring (Fin q))).PairwiseDisjoint F := by
    intro g₁ _ g₂ _ hne
    change Disjoint (F g₁) (F g₂)
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    exact hne (hc₁.symm.trans hc₂)
  have hF_win_le : ∀ g : G'.Coloring (Fin q),
      #(F g |>.filter fun c : G.Coloring (Fin q) ↦ S.eval c u = c u) ≤ 1 := fun g ↦ by
    rw [Finset.card_le_one]
    intro c₁ hc₁ c₂ hc₂
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    have hres : res c₁ = res c₂ := hc₁.1.trans hc₂.1.symm
    have hne_u : ∀ w : V, w ≠ u → c₁ w = c₂ w := fun w hw ↦
      DFunLike.congr_fun hres ⟨w, hw⟩
    have heval : S.eval c₁ u = S.eval c₂ u :=
      S.eval_eq_of_eqOn_neighborSet fun w hadj ↦ hne_u w (G.ne_of_adj hadj).symm
    refine DFunLike.ext _ _ fun v ↦ ?_
    by_cases hv : v = u
    · subst hv; exact hc₁.2.symm.trans (heval.trans hc₂.2)
    · exact hne_u v hv
  have hF_nonempty_lb : ∀ g : G'.Coloring (Fin q),
      (F g).Nonempty → q - G.degree u ≤ #(F g) := fun g _ ↦ by
    let used : Finset (Fin q) := (G.neighborFinset u).attach.image fun w ↦
      g ⟨w.val, (G.ne_of_adj ((G.mem_neighborFinset u w.val).mp w.property)).symm⟩
    have hused_le : #used ≤ G.degree u := by
      calc #used ≤ #(G.neighborFinset u).attach := Finset.card_image_le
        _ = #(G.neighborFinset u) := Finset.card_attach
        _ = G.degree u := G.card_neighborFinset_eq_degree u
    let avail : Finset (Fin q) := Finset.univ \ used
    have hcard_sdiff := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin q)) used
    simp only [Finset.card_univ, Fintype.card_fin, Finset.univ_inter] at hcard_sdiff
    have havail_ge : q - G.degree u ≤ #avail := by
      refine Nat.le_of_add_le_add_right (b := G.degree u) ?_
      rw [Nat.sub_add_cancel hq]
      calc q = #avail + #used := hcard_sdiff.symm
        _ ≤ #avail + G.degree u := Nat.add_le_add_left hused_le #avail
    have hcard_le : #avail ≤ #(F g) := by
      rw [← Finset.card_attach]
      let extFn (a : ↥avail) : V → Fin q := fun v ↦ if hv : v = u then a.val else g ⟨v, hv⟩
      refine Finset.card_le_card_of_injOn
        (fun a ↦ Coloring.mk (extFn a) ?_)
        (fun a _ ↦ ?_) (fun a₁ _ a₂ _ heq ↦ Subtype.ext ?_)
      · intro x y hadj
        by_cases hx : x = u <;> by_cases hy : y = u
        · rw [hx, hy] at hadj; exact (G.loopless.irrefl u hadj).elim
        · have hyadj : G.Adj u y := hx ▸ hadj
          simp only [extFn, hx, hy, ↓reduceDIte]
          intro hcol
          have hmem : g ⟨y, hy⟩ ∈ used := Finset.mem_image.mpr
            ⟨⟨y, (G.mem_neighborFinset u y).mpr hyadj⟩, Finset.mem_attach _ _, rfl⟩
          exact (Finset.mem_sdiff.mp a.property).2 (hcol ▸ hmem)
        · have hxadj : G.Adj u x := hy ▸ hadj.symm
          simp only [extFn, hx, hy, ↓reduceDIte]
          intro hcol
          have hmem : g ⟨x, hx⟩ ∈ used := Finset.mem_image.mpr
            ⟨⟨x, (G.mem_neighborFinset u x).mpr hxadj⟩, Finset.mem_attach _ _, rfl⟩
          exact (Finset.mem_sdiff.mp a.property).2 (hcol.symm ▸ hmem)
        · simp only [extFn, hx, hy, ↓reduceDIte]
          exact g.valid hadj
      · simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        refine DFunLike.ext _ _ fun ⟨w, hw⟩ ↦ ?_
        change (if hv : w = u then a.val else g ⟨w, hv⟩) = g ⟨w, hw⟩
        have hwu : w ≠ u := hw
        simp [hwu]
      · have hval : (if hv : u = u then a₁.val else g ⟨u, hv⟩) =
            (if hv : u = u then a₂.val else g ⟨u, hv⟩) := DFunLike.congr_fun heq u
        simp only [↓reduceDIte] at hval
        exact hval
    exact havail_ge.trans hcard_le
  have hterm : ∀ g : G'.Coloring (Fin q),
      (q - G.degree u) * #(F g |>.filter fun c : G.Coloring (Fin q) ↦ S.eval c u = c u) ≤
        #(F g) := fun g ↦ by
    by_cases hne : (F g).Nonempty
    · calc (q - G.degree u) * #(F g |>.filter fun c : G.Coloring (Fin q) ↦ S.eval c u = c u)
          ≤ (q - G.degree u) * 1 := Nat.mul_le_mul_left _ (hF_win_le g)
        _ = q - G.degree u := Nat.mul_one _
        _ ≤ #(F g) := hF_nonempty_lb g hne
    · have hemp : F g = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hemp]
  have hsum_win : #{c : G.Coloring (Fin q) | S.eval c u = c u} =
      ∑ g : G'.Coloring (Fin q),
        #(F g |>.filter fun c : G.Coloring (Fin q) ↦ S.eval c u = c u) := by
    have hsplit : (Finset.univ.filter fun c : G.Coloring (Fin q) ↦ S.eval c u = c u) =
        Finset.univ.biUnion fun g ↦
          (F g).filter fun c : G.Coloring (Fin q) ↦ S.eval c u = c u := by
      ext c; simp [F]
    rw [hsplit, Finset.card_biUnion]
    intro g₁ _ g₂ _ hne
    exact (hdisj (Set.mem_univ g₁) (Set.mem_univ g₂) hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hsum_win, Finset.mul_sum, ← Finset.card_univ, hpart, Finset.card_biUnion]
  · exact Finset.sum_le_sum fun g _ ↦ hterm g
  · exact fun g₁ _ g₂ _ hne ↦ hdisj (Set.mem_univ g₁) (Set.mem_univ g₂) hne

/-- **Total correct-guess upper bound across all proper $q$-colorings**: for any finite graph `G`
with `|V| = n`, maximum degree `Δ = G.maxDegree`, and strategy `S` with `q ≥ Δ` colors,
`(q - Δ) * ∑ c, #{u | S.eval c u = c u} ≤ n * |C(G, q)|`. -/
theorem sum_correctGuesses_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (S : G.HatStrategy (Fin q)) (hq : G.maxDegree ≤ q) :
    (q - G.maxDegree) *
        (∑ c : G.Coloring (Fin q), #{u : V | S.eval c u = c u}) ≤
      Fintype.card V * Fintype.card (G.Coloring (Fin q)) := by
  have hswap : (∑ c : G.Coloring (Fin q), #{u : V | S.eval c u = c u}) =
      ∑ u : V, #{c : G.Coloring (Fin q) | S.eval c u = c u} := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  calc ∑ u : V, (q - G.maxDegree) * #{c : G.Coloring (Fin q) | S.eval c u = c u}
      ≤ ∑ u : V, (q - G.degree u) * #{c : G.Coloring (Fin q) | S.eval c u = c u} :=
        Finset.sum_le_sum fun u _ ↦ Nat.mul_le_mul_right _ (Nat.sub_le_sub_left
          (G.degree_le_maxDegree u) q)
    _ ≤ ∑ _u : V, Fintype.card (G.Coloring (Fin q)) :=
        Finset.sum_le_sum fun u _ ↦
          card_filter_eval_eq_le_card_coloring G S u ((G.degree_le_maxDegree u).trans hq)
    _ = Fintype.card V * Fintype.card (G.Coloring (Fin q)) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Every ordinary `q`-color winning strategy satisfies `q ≤ Fintype.card V`. -/
theorem HasWinningStrategy.le_card [Fintype V] {G : SimpleGraph V} {q : ℕ}
    (h : G.HasWinningStrategy q) : q ≤ Fintype.card V := by
  classical
  obtain ⟨hq, S, hS⟩ := h
  have hV_nonempty : Nonempty V := hS.nonempty ⟨0, hq⟩
  have hV_pos : 0 < Fintype.card V := Fintype.card_pos
  have hfib : ∀ u : V, #{c : V → Fin q | S.eval c u = c u} = q ^ (Fintype.card V - 1) := by
    intro u
    let V' := {w : V // w ≠ u}
    let e : {c : V → Fin q // S.eval c u = c u} ≃ (V' → Fin q) :=
      { toFun := fun c w ↦ c.val w.val
        invFun := fun g ↦
          ⟨fun v ↦ if hv : v = u then S.guess u (fun x ↦ g ⟨x.val, (G.ne_of_adj x.property).symm⟩)
            else g ⟨v, hv⟩, by
            have hne : ∀ x : G.neighborSet u, x.val ≠ u := fun x ↦ (G.ne_of_adj x.property).symm
            simp [HatStrategy.eval_def, hne]⟩
        left_inv := fun ⟨c, hc⟩ ↦ by
          ext1
          funext v
          by_cases hv : v = u
          · subst hv; simp only [HatStrategy.eval_def] at hc; simpa using hc
          · simp [hv]
        right_inv := fun g ↦ by ext ⟨w, hw⟩; simp [hw] }
    have hcard_eq : Fintype.card {c : V → Fin q // S.eval c u = c u} =
        #{c : V → Fin q | S.eval c u = c u} := by
      simp [Fintype.card_subtype]
    rw [← hcard_eq, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
    congr 1
    simp [V']
  have hcover : (Finset.univ : Finset (V → Fin q)) ⊆
      Finset.univ.biUnion fun u : V ↦ Finset.univ.filter fun c : V → Fin q ↦ S.eval c u = c u := by
    intro c _
    obtain ⟨u, hu⟩ := hS c
    exact Finset.mem_biUnion.mpr
      ⟨u, Finset.mem_univ u, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hu⟩⟩
  have hle : q ^ Fintype.card V ≤ Fintype.card V * q ^ (Fintype.card V - 1) := by
    calc q ^ Fintype.card V = #(Finset.univ : Finset (V → Fin q)) := by simp
      _ ≤ #(Finset.univ.biUnion fun u : V ↦
            Finset.univ.filter fun c : V → Fin q ↦ S.eval c u = c u) := Finset.card_le_card hcover
      _ ≤ ∑ u : V, #{c : V → Fin q | S.eval c u = c u} := Finset.card_biUnion_le
      _ = ∑ _u : V, q ^ (Fintype.card V - 1) := Finset.sum_congr rfl fun u _ ↦ hfib u
      _ = Fintype.card V * q ^ (Fintype.card V - 1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hpow : q ^ Fintype.card V = q * q ^ (Fintype.card V - 1) := by
    conv_lhs => rw [show Fintype.card V = (Fintype.card V - 1) + 1 by omega, pow_succ']
  rw [hpow] at hle
  exact Nat.le_of_mul_le_mul_right hle (Nat.pow_pos hq)

/-- Every proper `q`-color winning strategy on a finite graph satisfies
`q ≤ Fintype.card V + G.maxDegree`. -/
theorem HasProperWinningStrategy.le_card_add_maxDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {q : ℕ} (h : G.HasProperWinningStrategy q) :
    q ≤ Fintype.card V + G.maxDegree := by
  by_cases hle : q ≤ G.maxDegree
  · exact hle.trans (Nat.le_add_left _ _)
  · obtain ⟨_, S, hS⟩ := h
    have hgt : G.maxDegree < q := Nat.lt_of_not_ge hle
    have hne : Nonempty (G.Coloring (Fin q)) := nonempty_coloring_of_maxDegree_lt G hgt
    have hcard_pos : 0 < Fintype.card (G.Coloring (Fin q)) := Fintype.card_pos
    have hwin_sum : Fintype.card (G.Coloring (Fin q)) ≤
        ∑ c : G.Coloring (Fin q), #{u : V | S.eval c u = c u} := by
      calc Fintype.card (G.Coloring (Fin q))
          = ∑ _c : G.Coloring (Fin q), 1 := by simp
        _ ≤ ∑ c : G.Coloring (Fin q), #{u : V | S.eval c u = c u} :=
            Finset.sum_le_sum fun c _ ↦ by
              obtain ⟨u, hu⟩ := hS c
              exact Finset.card_pos.mpr
                ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    have hmul : (q - G.maxDegree) * Fintype.card (G.Coloring (Fin q)) ≤
        Fintype.card V * Fintype.card (G.Coloring (Fin q)) :=
      (Nat.mul_le_mul_left _ hwin_sum).trans (sum_correctGuesses_le G S hgt.le)
    have hsub := Nat.le_of_mul_le_mul_right hmul hcard_pos
    omega

/-- On a finite vertex type, `{q | G.HasWinningStrategy q}` is bounded above. -/
theorem bddAbove_hasWinningStrategy [Finite V] (G : SimpleGraph V) :
    BddAbove {q : ℕ | G.HasWinningStrategy q} := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V, fun _ hq ↦ hq.le_card⟩

/-- On a finite vertex type, `{q | G.HasProperWinningStrategy q}` is bounded above. -/
theorem bddAbove_hasProperWinningStrategy [Finite V] (G : SimpleGraph V) :
    BddAbove {q : ℕ | G.HasProperWinningStrategy q} := by
  cases nonempty_fintype V
  classical
  exact ⟨Fintype.card V + G.maxDegree, fun _ hq ↦ hq.le_card_add_maxDegree⟩

/-- On a finite graph, `G.HasWinningStrategy q` holds iff `0 < q ∧ q ≤ G.hatGuessingNumber`. -/
theorem hasWinningStrategy_iff_pos_le [Finite V] {G : SimpleGraph V} {q : ℕ} :
    G.HasWinningStrategy q ↔ 0 < q ∧ q ≤ G.hatGuessingNumber := by
  refine ⟨fun hq ↦ ⟨hq.1, le_csSup (bddAbove_hasWinningStrategy G) hq⟩, fun ⟨hqpos, hqle⟩ ↦ ?_⟩
  have hneV : Nonempty V := by
    by_contra hemp
    have : IsEmpty V := not_nonempty_iff.mp hemp
    have h0 := hatGuessingNumber_of_isEmpty G
    omega
  have hmem : G.hatGuessingNumber ∈ {m : ℕ | G.HasWinningStrategy m} :=
    Nat.sSup_mem ⟨1, hasWinningStrategy_one_of_nonempty G⟩ (bddAbove_hasWinningStrategy G)
  exact hmem.mono_le_colors hqpos hqle

/-- On a finite graph, `G.HasProperWinningStrategy q` holds iff
`0 < q ∧ q ≤ G.properHatGuessingNumber`. -/
theorem hasProperWinningStrategy_iff_pos_le [Finite V] {G : SimpleGraph V} {q : ℕ} :
    G.HasProperWinningStrategy q ↔ 0 < q ∧ q ≤ G.properHatGuessingNumber := by
  refine ⟨fun hq ↦ ⟨hq.1, le_csSup (bddAbove_hasProperWinningStrategy G) hq⟩,
    fun ⟨hqpos, hqle⟩ ↦ ?_⟩
  have hneV : Nonempty V := by
    by_contra hemp
    have : IsEmpty V := not_nonempty_iff.mp hemp
    have h0 := properHatGuessingNumber_of_isEmpty G
    omega
  have hmem : G.properHatGuessingNumber ∈ {m : ℕ | G.HasProperWinningStrategy m} :=
    Nat.sSup_mem ⟨1, (hasWinningStrategy_one_of_nonempty G).hasProperWinningStrategy⟩
      (bddAbove_hasProperWinningStrategy G)
  exact hmem.mono_le_colors hqpos hqle

/-- On a nonempty finite graph, `1 ≤ G.hatGuessingNumber`. -/
theorem hatGuessingNumber_pos [Finite V] [Nonempty V] (G : SimpleGraph V) :
    0 < G.hatGuessingNumber :=
  (hasWinningStrategy_iff_pos_le.mp (hasWinningStrategy_one_of_nonempty G)).2

/-- On a nonempty finite graph, `1 ≤ G.properHatGuessingNumber`. -/
theorem properHatGuessingNumber_pos [Finite V] [Nonempty V] (G : SimpleGraph V) :
    0 < G.properHatGuessingNumber :=
  (hasProperWinningStrategy_iff_pos_le.mp
    (hasWinningStrategy_one_of_nonempty G).hasProperWinningStrategy).2

/-- On a finite graph, `G.hatGuessingNumber ≤ G.properHatGuessingNumber`. -/
theorem hatGuessingNumber_le_properHatGuessingNumber [Finite V] (G : SimpleGraph V) :
    G.hatGuessingNumber ≤ G.properHatGuessingNumber :=
  csSup_le' fun _ hq ↦
    le_csSup (bddAbove_hasProperWinningStrategy G) hq.hasProperWinningStrategy

/-- Monotonicity of `SimpleGraph.hatGuessingNumber` under spanning subgraph inclusions on finite
vertex types. -/
theorem hatGuessingNumber_mono [Finite V] {G H : SimpleGraph V} (hle : G ≤ H) :
    G.hatGuessingNumber ≤ H.hatGuessingNumber :=
  csSup_le' fun _ hq ↦ le_csSup (bddAbove_hasWinningStrategy H) (hq.mono_graph hle)

/-- Monotonicity of `SimpleGraph.properHatGuessingNumber` under spanning subgraph inclusions on
finite vertex types. -/
theorem properHatGuessingNumber_mono [Finite V] {G H : SimpleGraph V} (hle : G ≤ H) :
    G.properHatGuessingNumber ≤ H.properHatGuessingNumber :=
  csSup_le' fun _ hq ↦ le_csSup (bddAbove_hasProperWinningStrategy H) (hq.mono_graph hle)

/-- For any finite graph `G`, `G.hatGuessingNumber ≤ Fintype.card V`. -/
theorem hatGuessingNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.hatGuessingNumber ≤ Fintype.card V :=
  csSup_le' fun _ hq ↦ hq.le_card

/-- For any finite graph `G`, `G.properHatGuessingNumber ≤ Fintype.card V + G.maxDegree`. -/
theorem properHatGuessingNumber_le_card_add_maxDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.properHatGuessingNumber ≤ Fintype.card V + G.maxDegree :=
  csSup_le' fun _ hq ↦ hq.le_card_add_maxDegree

/-- For any finite graph `G`, `G.chromaticNumber.toNat ≤ G.properHatGuessingNumber`. -/
theorem chromaticNumber_toNat_le_properHatGuessingNumber [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber.toNat ≤ G.properHatGuessingNumber := by
  by_cases hV : Nonempty V
  · cases nonempty_fintype V
    have hχ : G.chromaticNumber ≠ ⊤ := G.chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card V,
      G.colorable_of_fintype⟩
    exact le_csSup (bddAbove_hasProperWinningStrategy G)
      (hasProperWinningStrategy_chromaticNumber_toNat G hχ)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp [chromaticNumber_eq_zero_of_isEmpty]

/-- Restricting to colorable color counts `q` does not change `SimpleGraph.properHatGuessingNumber`
on finite graphs. -/
theorem properHatGuessingNumber_eq_sSup_colorable [Finite V] (G : SimpleGraph V) :
    G.properHatGuessingNumber =
      sSup {q : ℕ | G.Colorable q ∧ G.HasProperWinningStrategy q} := by
  by_cases hV : Nonempty V
  · cases nonempty_fintype V
    classical
    have hχ : G.chromaticNumber ≠ ⊤ := G.chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card V,
      G.colorable_of_fintype⟩
    have hcol : G.Colorable G.chromaticNumber.toNat := colorable_of_chromaticNumber_ne_top hχ
    have hmem : G.properHatGuessingNumber ∈
        {q : ℕ | G.Colorable q ∧ G.HasProperWinningStrategy q} := by
      have hpos := properHatGuessingNumber_pos G
      have hle := chromaticNumber_toNat_le_properHatGuessingNumber G
      exact ⟨hcol.mono hle, hasProperWinningStrategy_iff_pos_le.mpr ⟨hpos, le_rfl⟩⟩
    exact le_antisymm
      (le_csSup ⟨Fintype.card V + G.maxDegree, fun _ hq ↦ hq.2.le_card_add_maxDegree⟩ hmem)
      (csSup_le' fun _ hq ↦ le_csSup (bddAbove_hasProperWinningStrategy G) hq.2)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hemp : {q : ℕ | G.Colorable q ∧ G.HasProperWinningStrategy q} = ∅ :=
      Set.eq_empty_of_forall_notMem fun q hq ↦
        isEmptyElim (let ⟨_, _, hS⟩ := hq.2; hS.nonempty).some
    rw [properHatGuessingNumber_of_isEmpty, hemp]
    simp

end FiberBounds

/-! ### 5. Exact Values and Concrete Witnesses -/

section Witnesses

private lemma fin2_win_two (a b : Fin 2) : b = a ∨ a + 1 = b := by
  revert a b
  decide

private lemma fin2_proper_win_three (a b : Fin 3) (hne : a ≠ b) : b + 1 = a ∨ a + 1 = b := by
  revert a b
  decide

private lemma fin3_adj_succ (u : Fin 3) : (⊤ : SimpleGraph (Fin 3)).Adj u (u + 1) := by
  revert u
  decide

private lemma fin3_adj_add_two (u : Fin 3) : (⊤ : SimpleGraph (Fin 3)).Adj u (u + 2) := by
  revert u
  decide

private lemma fin3_five_color_win (a₀ a₁ a₂ : Fin 5)
    (h01 : a₀ ≠ a₁) (h12 : a₁ ≠ a₂) (h20 : a₂ ≠ a₀) :
    2 * a₁ - a₂ = a₀ ∨ 2 * a₂ - a₀ = a₁ ∨ 2 * a₀ - a₁ = a₂ := by
  revert a₀ a₁ a₂
  decide

/-- The edgeless graph on any nonempty finite vertex set has `properHatGuessingNumber = 1`. -/
theorem properHatGuessingNumber_bot {V : Type*} [Finite V] [Nonempty V] :
    (⊥ : SimpleGraph V).properHatGuessingNumber = 1 := by
  refine le_antisymm (csSup_le' fun q hq ↦ ?_) (properHatGuessingNumber_pos (⊥ : SimpleGraph V))
  by_contra! hgt
  obtain ⟨_, S, hS⟩ := hq
  let a : V → Fin q := fun u ↦ S.guess u fun w ↦ False.elim w.property
  have hex : ∀ u : V, ∃ b : Fin q, b ≠ a u := fun u ↦ by
    by_cases h0 : (⟨0, by omega⟩ : Fin q) = a u
    · refine ⟨⟨1, hgt⟩, fun heq ↦ ?_⟩
      have hval := congrArg Fin.val (heq.trans h0.symm)
      dsimp at hval
      omega
    · exact ⟨⟨0, by omega⟩, h0⟩
  let c : (⊥ : SimpleGraph V).Coloring (Fin q) :=
    Coloring.mk (fun u ↦ (hex u).choose) fun {_ _} h ↦ False.elim h
  obtain ⟨u, hu⟩ := hS c
  have heval : S.eval c u = a u := by
    simp only [HatStrategy.eval_def, a]
    congr 1; funext w; exact False.elim w.property
  have hc_u : c u = (hex u).choose := rfl
  exact (hex u).choose_spec (hc_u.symm.trans (hu.symm.trans heval))

/-- The edgeless graph on any nonempty finite vertex set has `hatGuessingNumber = 1`. -/
theorem hatGuessingNumber_bot {V : Type*} [Finite V] [Nonempty V] :
    (⊥ : SimpleGraph V).hatGuessingNumber = 1 :=
  le_antisymm
    ((hatGuessingNumber_le_properHatGuessingNumber (⊥ : SimpleGraph V)).trans_eq
      properHatGuessingNumber_bot)
    (hatGuessingNumber_pos (⊥ : SimpleGraph V))

/-- The complete graph $K_2$ satisfies $\mathrm{HG}(K_2) = 2$. -/
theorem hatGuessingNumber_completeGraph_fin_two :
    (⊤ : SimpleGraph (Fin 2)).hatGuessingNumber = 2 := by
  refine le_antisymm ((hatGuessingNumber_le_card _).trans_eq (Fintype.card_fin 2)) ?_
  let S : (⊤ : SimpleGraph (Fin 2)).HatStrategy (Fin 2) :=
    ⟨fun u σ ↦ if h : u = 0 then σ ⟨1, by simp [h]⟩ else σ ⟨0, by simp [Ne.symm h]⟩ + 1⟩
  refine le_csSup (bddAbove_hasWinningStrategy _) ⟨by decide, S, fun c ↦ ?_⟩
  rcases fin2_win_two (c 0) (c 1) with h | h
  · exact ⟨0, by simpa [S, HatStrategy.eval_mk] using h⟩
  · exact ⟨1, by simpa [S, HatStrategy.eval_mk] using h⟩

/-- The complete graph $K_2$ satisfies $\mathrm{HG}_P(K_2) = 3$. -/
theorem properHatGuessingNumber_completeGraph_fin_two :
    (⊤ : SimpleGraph (Fin 2)).properHatGuessingNumber = 3 := by
  refine le_antisymm ?_ ?_
  · calc (⊤ : SimpleGraph (Fin 2)).properHatGuessingNumber
        ≤ Fintype.card (Fin 2) + (⊤ : SimpleGraph (Fin 2)).maxDegree :=
          properHatGuessingNumber_le_card_add_maxDegree _
      _ ≤ 2 + 1 := by
          gcongr
          · simp
          · exact maxDegree_le_of_forall_degree_le _ _ fun v ↦ by
              have hlt := (⊤ : SimpleGraph (Fin 2)).degree_lt_card_verts v
              simp only [Fintype.card_fin] at hlt
              omega
  · let S : (⊤ : SimpleGraph (Fin 2)).HatStrategy (Fin 3) :=
      ⟨fun u σ ↦ if h : u = 0 then σ ⟨1, by simp [h]⟩ + 1 else σ ⟨0, by simp [Ne.symm h]⟩ + 1⟩
    refine le_csSup (bddAbove_hasProperWinningStrategy _) ⟨by decide, S, fun c ↦ ?_⟩
    rcases fin2_proper_win_three (c 0) (c 1) (c.valid (by decide)) with h | h
    · exact ⟨0, by simpa [S, HatStrategy.eval_mk] using h⟩
    · exact ⟨1, by simpa [S, HatStrategy.eval_mk] using h⟩

/-- The complete graph $K_3$ satisfies $\mathrm{HG}_P(K_3) \ge 5$. -/
theorem five_le_properHatGuessingNumber_completeGraph_fin_three :
    5 ≤ (⊤ : SimpleGraph (Fin 3)).properHatGuessingNumber := by
  let S : (⊤ : SimpleGraph (Fin 3)).HatStrategy (Fin 5) :=
    ⟨fun u σ ↦ 2 * σ ⟨u + 1, fin3_adj_succ u⟩ - σ ⟨u + 2, fin3_adj_add_two u⟩⟩
  refine le_csSup (bddAbove_hasProperWinningStrategy _) ⟨by decide, S, fun c ↦ ?_⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  have h20 : c 2 ≠ c 0 := c.valid (by decide)
  rcases fin3_five_color_win (c 0) (c 1) (c 2) h01 h12 h20 with h | h | h
  · exact ⟨0, by simpa [S, HatStrategy.eval_mk] using h⟩
  · exact ⟨1, by simpa [S, HatStrategy.eval_mk] using h⟩
  · exact ⟨2, by simpa [S, HatStrategy.eval_mk] using h⟩

/-- Exact value $\mathrm{HG}_P(K_3) = 5$. -/
theorem properHatGuessingNumber_completeGraph_fin_three :
    (⊤ : SimpleGraph (Fin 3)).properHatGuessingNumber = 5 := by
  refine le_antisymm ?_ five_le_properHatGuessingNumber_completeGraph_fin_three
  calc (⊤ : SimpleGraph (Fin 3)).properHatGuessingNumber
      ≤ Fintype.card (Fin 3) + (⊤ : SimpleGraph (Fin 3)).maxDegree :=
        properHatGuessingNumber_le_card_add_maxDegree _
    _ ≤ 3 + 2 := by
        gcongr
        · simp
        · exact maxDegree_le_of_forall_degree_le _ _ fun v ↦
            Nat.le_sub_one_of_lt ((⊤ : SimpleGraph (Fin 3)).degree_lt_card_verts v)
    _ = 5 := rfl

end Witnesses

end SimpleGraph
