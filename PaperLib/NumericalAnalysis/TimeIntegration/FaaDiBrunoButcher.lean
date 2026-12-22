module

public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherTree
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import PaperLib.NumericalAnalysis.TimeIntegration.RKMK
public import PaperLib.NumericalAnalysis.TimeIntegration.SDIRK
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-!
# Faà-di-Bruno Butcher Trees, General-Order Conditions, and Canonical Runge–Kutta Tableaus

Ordered-partition Butcher trees `ButcherTableau.FaaTree` matching the one-dimensional Faà di Bruno
formula, finiteness of `FaaTree q`, tree density `γ(τ)`, recursive stage-slope factor
`slopeCoeff(τ)` with the identity `q * slopeCoeff(τ) = γ(τ)`, Banach-space elementary differentials
`elemDiff`, recursive Butcher stage and quadrature tree weights, general-order algebraic Runge–Kutta
conditions `HasFaaButcherOrder p`, classical quartic conditions `IsOrderFour`, exact equivalence of
`HasFaaButcherOrder p` with the classical conditions for `1 ≤ p ≤ 4`, and canonical explicit
Runge–Kutta tableaus of orders `1` through `4` (Forward Euler, Explicit Midpoint, Heun RK2, Heun
RK3, Gottlieb–Shu–Osher SSP RK3, and classic four-stage RK4) with sharp order barriers and
stage-abscissa bounds in `[0, 1]`.

## Main declarations

- `ButcherTableau.FaaTree`, `ButcherTableau.FaaTree.equivSigma`,
  `ButcherTableau.FaaTree.instFintype`, `ButcherTableau.FaaTree.density`,
  `ButcherTableau.FaaTree.slopeCoeff`, `ButcherTableau.FaaTree.elemDiff`,
  `ButcherTableau.FaaTree.mul_slopeCoeff_eq_density`: Faà-di-Bruno ordered-partition Butcher trees,
  finiteness, tree density, recursive stage-slope factor, and elementary differentials.
- `ButcherTableau.faaStageWeight`, `ButcherTableau.faaTreeWeight`,
  `ButcherTableau.HasFaaButcherOrder`, `ButcherTableau.IsOrderFour`,
  `ButcherTableau.hasFaaButcherOrder_one_iff`, `ButcherTableau.hasFaaButcherOrder_two_iff`,
  `ButcherTableau.hasFaaButcherOrder_three_iff`, `ButcherTableau.hasFaaButcherOrder_four_iff`:
  recursive Butcher stage/tree weights, general-order `p` Butcher conditions, classical quartic
  order conditions, and exact equivalence for `1 ≤ p ≤ 4`.
- `NumericalAnalysis.heunRK3Tableau`,
  `NumericalAnalysis.forwardEulerTableau_hasFaaButcherOrder_one`,
  `NumericalAnalysis.heunTableau_hasFaaButcherOrder_two`,
  `NumericalAnalysis.shuOsherRK3Tableau_hasFaaButcherOrder_three`,
  `NumericalAnalysis.explicitMidpointTableau_hasFaaButcherOrder_two`,
  `NumericalAnalysis.heunRK3Tableau_hasFaaButcherOrder_three`,
  `NumericalAnalysis.classicRK4Tableau_hasFaaButcherOrder_four`,
  `NumericalAnalysis.not_classicRK4Tableau_hasFaaButcherOrder_five`: canonical explicit
  Runge–Kutta tableaus of orders `1` through `4` with sharp order barriers and stage-abscissa bounds
  in `[0, 1]`.

## References

* Fabio Nobile, Sébastien Riffaud, *High-order BUG dynamical low-rank integrators based on
  explicit Runge--Kutta methods*, arXiv:2502.07040 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Faà-di-Bruno Butcher Trees and General-Order Algebraic Conditions -/

namespace ButcherTableau

/-- Ordered-partition Butcher tree of order `q ≥ 1`, indexed by `OrderedFinpartition` blocks from
the one-dimensional Faà di Bruno formula. -/
inductive FaaTree : ℕ → Type
  | mk {r : ℕ} (c : OrderedFinpartition r) (ch : ∀ j : Fin c.length, FaaTree (c.partSize j)) :
      FaaTree (r + 1)

namespace FaaTree

/-- There are no Faà-di-Bruno Butcher trees of order `0`. -/
instance instIsEmptyZero : IsEmpty (FaaTree 0) := ⟨fun τ ↦ by nomatch τ⟩

/-- Canonical decomposition equivalence between `FaaTree (r + 1)` and pairs `(c, ch)` of an
ordered partition `c : OrderedFinpartition r` with child trees of sizes `c.partSize j`. -/
def equivSigma (r : ℕ) :
    FaaTree (r + 1) ≃ Σ c : OrderedFinpartition r, ∀ j : Fin c.length, FaaTree (c.partSize j) where
  toFun | .mk c ch => ⟨c, ch⟩
  invFun p := .mk p.1 p.2
  left_inv | .mk _ _ => rfl
  right_inv | ⟨_, _⟩ => rfl

@[simp, grind =] lemma equivSigma_apply {r : ℕ} (c : OrderedFinpartition r)
    (ch : ∀ j : Fin c.length, FaaTree (c.partSize j)) :
    equivSigma r (.mk c ch) = ⟨c, ch⟩ := rfl

@[simp, grind =] lemma equivSigma_symm_apply {r : ℕ}
    (p : Σ c : OrderedFinpartition r, ∀ j : Fin c.length, FaaTree (c.partSize j)) :
    (equivSigma r).symm p = .mk p.1 p.2 := rfl

/-- Finite enumeration of all Faà-di-Bruno Butcher trees of any given order `q : ℕ`. -/
noncomputable instance instFintype : ∀ q : ℕ, Fintype (FaaTree q)
  | 0 => Fintype.ofIsEmpty
  | r + 1 =>
    have _ : ∀ (c : OrderedFinpartition r) (m : Fin c.length), Fintype (FaaTree (c.partSize m)) :=
      fun c m ↦ instFintype (c.partSize m)
    Fintype.ofEquiv _ (equivSigma r).symm
termination_by q => q
decreasing_by exact Nat.lt_succ_of_le (c.partSize_le m)

/-- Index-cast map `FaaTree p → FaaTree q` induced by `p = q`. -/
def cast {p q : ℕ} (h : p = q) : FaaTree p → FaaTree q := h ▸ id

@[simp, grind =] lemma cast_rfl {q : ℕ} (τ : FaaTree q) : τ.cast rfl = τ := rfl

@[simp, grind =] lemma cast_cast {p q r : ℕ} (h₁ : p = q) (h₂ : q = r) (τ : FaaTree p) :
    (τ.cast h₁).cast h₂ = τ.cast (h₁.trans h₂) := by
  subst h₁; subst h₂; rfl

/-- The unique single-vertex Butcher tree of order `1`. -/
def root : FaaTree 1 :=
  .mk (OrderedFinpartition.atomic 0) fun j ↦ (Nat.not_lt_zero j.val (by simpa using j.isLt)).elim

lemma root_def : root = .mk (OrderedFinpartition.atomic 0)
    (fun j ↦ (Nat.not_lt_zero j.val (by simpa using j.isLt)).elim) := rfl

/-- `FaaTree 1` has a unique inhabitant `FaaTree.root`. -/
instance instUniqueOne : Unique (FaaTree 1) where
  default := root
  uniq τ := by
    match τ with
    | .mk c _ =>
      obtain rfl : c = OrderedFinpartition.atomic 0 := Subsingleton.elim c _
      rw [root_def]; congr 1; funext j; exact (Nat.not_lt_zero j.val (by simpa using j.isLt)).elim

private lemma eq_root_cast {p : ℕ} (hp : p = 1) (τ : FaaTree p) : τ = root.cast hp.symm := by
  subst hp; exact Subsingleton.elim _ _

/-- The bushy tree of order `r + 1`, having `r` leaf children attached via `atomic r`. -/
def bushy (r : ℕ) : FaaTree (r + 1) :=
  .mk (OrderedFinpartition.atomic r) fun j ↦
    root.cast (congrFun (OrderedFinpartition.atomic_partSize r) j).symm

lemma bushy_def (r : ℕ) : bushy r = .mk (OrderedFinpartition.atomic r)
    (fun j ↦ root.cast (congrFun (OrderedFinpartition.atomic_partSize r) j).symm) := rfl

/-- The unique two-vertex Butcher tree of order `2`. -/
def tallTwo : FaaTree 2 := bushy 1

lemma tallTwo_def : tallTwo = bushy 1 := rfl

/-- `FaaTree 2` has a unique inhabitant `FaaTree.tallTwo`. -/
instance instUniqueTwo : Unique (FaaTree 2) where
  default := tallTwo
  uniq τ := by
    match τ with
    | .mk c ch =>
      obtain rfl : c = OrderedFinpartition.atomic 1 := Subsingleton.elim c _
      rw [tallTwo_def, bushy_def]; congr 1; funext j
      exact eq_root_cast (congrFun (OrderedFinpartition.atomic_partSize 1) j) (ch j)

private lemma eq_tallTwo_cast {p : ℕ} (hp : p = 2) (τ : FaaTree p) : τ = tallTwo.cast hp.symm := by
  subst hp; exact Subsingleton.elim _ _

/-- Tree density `γ(τ)` of a Faà-di-Bruno Butcher tree `τ : FaaTree q`. -/
def density : ∀ {q : ℕ}, FaaTree q → ℕ
  | _, .mk (r := r) c ch => (r + 1) * ∏ j : Fin c.length, (ch j).density

lemma density_def {r : ℕ} (c : OrderedFinpartition r)
    (ch : ∀ j : Fin c.length, FaaTree (c.partSize j)) :
    density (.mk c ch) = (r + 1) * ∏ j : Fin c.length, (ch j).density := rfl

@[simp, grind =] lemma density_mk {r : ℕ} (c : OrderedFinpartition r)
    (ch : ∀ j : Fin c.length, FaaTree (c.partSize j)) :
    density (.mk c ch) = (r + 1) * ∏ j : Fin c.length, (ch j).density := rfl

@[simp, grind =] lemma density_cast {p q : ℕ} (h : p = q) (τ : FaaTree p) :
    (τ.cast h).density = τ.density := by cases h; rfl

/-- The density of every Faà-di-Bruno Butcher tree is strictly positive. -/
theorem density_pos : ∀ {q : ℕ} (τ : FaaTree q), 0 < τ.density
  | _, .mk (r := r) _ ch =>
    Nat.mul_pos (Nat.succ_pos r) (Finset.prod_pos fun j _ ↦ density_pos (ch j))

/-- The density of every Faà-di-Bruno Butcher tree is nonzero. -/
theorem density_ne_zero {q : ℕ} (τ : FaaTree q) : τ.density ≠ 0 := (density_pos τ).ne'

@[simp, grind =] lemma density_root : root.density = 1 := by
  rw [root_def, density_mk, Nat.zero_add, one_mul]
  exact Finset.prod_eq_one fun j _ ↦ (Nat.not_lt_zero j.val (by simpa using j.isLt)).elim

@[simp, grind =] lemma density_bushy (r : ℕ) : (bushy r).density = r + 1 := by simp [bushy_def]

@[simp, grind =] lemma density_tallTwo : tallTwo.density = 2 := by simp [tallTwo_def]

/-- Recursive stage-slope coefficient `∏ j, c.partSize j * (ch j).slopeCoeff` appearing in the
Leibniz expansion of Runge–Kutta stage slopes at `h = 0`. -/
def slopeCoeff : ∀ {q : ℕ}, FaaTree q → ℕ
  | _, .mk c ch => ∏ j : Fin c.length, c.partSize j * (ch j).slopeCoeff

lemma slopeCoeff_def {r : ℕ} (c : OrderedFinpartition r)
    (ch : ∀ j : Fin c.length, FaaTree (c.partSize j)) :
    slopeCoeff (.mk c ch) = ∏ j : Fin c.length, c.partSize j * (ch j).slopeCoeff := rfl

@[simp, grind =] lemma slopeCoeff_mk {r : ℕ} (c : OrderedFinpartition r)
    (ch : ∀ j : Fin c.length, FaaTree (c.partSize j)) :
    slopeCoeff (.mk c ch) = ∏ j : Fin c.length, c.partSize j * (ch j).slopeCoeff := rfl

/-- Fundamental identity relating `slopeCoeff` and `density`: `q * τ.slopeCoeff = τ.density`. -/
theorem mul_slopeCoeff_eq_density : ∀ {q : ℕ} (τ : FaaTree q), q * τ.slopeCoeff = τ.density
  | _, .mk _ ch => slopeCoeff_mk _ ch ▸ density_mk _ ch ▸
      congrArg _ (Finset.prod_congr rfl fun j _ ↦ mul_slopeCoeff_eq_density (ch j))

/-- Specialization `(r + 1) * τ.slopeCoeff = τ.density` for `τ : FaaTree (r + 1)`. -/
theorem succ_mul_slopeCoeff_eq_density {r : ℕ} (τ : FaaTree (r + 1)) :
    (r + 1) * τ.slopeCoeff = τ.density := mul_slopeCoeff_eq_density τ

/-- The stage-slope coefficient of every Faà-di-Bruno Butcher tree is strictly positive. -/
theorem slopeCoeff_pos {q : ℕ} (τ : FaaTree q) : 0 < τ.slopeCoeff := by
  rcases τ with ⟨c, ch⟩
  have hpos := density_pos (.mk c ch)
  rw [← mul_slopeCoeff_eq_density] at hpos
  exact Nat.pos_of_mul_pos_left hpos

/-- Elementary differential `F(τ)(y)` of `G : F → F` along `τ : FaaTree q` at `y : F`. -/
noncomputable def elemDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : F → F) : ∀ {q : ℕ}, FaaTree q → F → F
  | _, .mk c ch, y => iteratedFDeriv ℝ c.length G y (fun j ↦ (ch j).elemDiff G y)

lemma elemDiff_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : F → F) {r : ℕ}
    (c : OrderedFinpartition r) (ch : ∀ j : Fin c.length, FaaTree (c.partSize j)) (y : F) :
    elemDiff G (.mk c ch) y = iteratedFDeriv ℝ c.length G y (fun j ↦ (ch j).elemDiff G y) := rfl

@[simp, grind =] lemma elemDiff_mk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : F → F) {r : ℕ} (c : OrderedFinpartition r)
    (ch : ∀ j : Fin c.length, FaaTree (c.partSize j)) (y : F) :
    elemDiff G (.mk c ch) y = iteratedFDeriv ℝ c.length G y (fun j ↦ (ch j).elemDiff G y) := rfl

private lemma iteratedFDeriv_of_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (hn : n = 0) (G : F → F) (y : F) (v : Fin n → F) :
    iteratedFDeriv ℝ n G y v = G y := by subst hn; simp

@[simp, grind =] lemma elemDiff_root {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : F → F) (y : F) : root.elemDiff G y = G y := by
  rw [root_def, elemDiff_mk]
  exact iteratedFDeriv_of_eq_zero (OrderedFinpartition.atomic_length 0) G y _

end FaaTree

section ButcherTreeWeights
variable {s : ℕ}

/-- Recursive stage weight `Φ_i(τ)` assigned by a Butcher tableau `T` to stage `i : Fin s`. -/
def faaStageWeight (T : ButcherTableau s) : ∀ {q : ℕ}, FaaTree q → Fin s → ℝ
  | _, .mk c ch, i =>
    ∏ j : Fin c.length, (∑ k : Fin s, T.matrix i k * T.faaStageWeight (ch j) k)

lemma faaStageWeight_def (T : ButcherTableau s) {r : ℕ} (c : OrderedFinpartition r)
    (ch : ∀ j : Fin c.length, FaaTree (c.partSize j)) (i : Fin s) :
    T.faaStageWeight (.mk c ch) i =
      ∏ j : Fin c.length, (∑ k : Fin s, T.matrix i k * T.faaStageWeight (ch j) k) := rfl

@[simp, grind =] lemma faaStageWeight_mk (T : ButcherTableau s) {r : ℕ}
    (c : OrderedFinpartition r) (ch : ∀ j : Fin c.length, FaaTree (c.partSize j)) (i : Fin s) :
    T.faaStageWeight (.mk c ch) i =
      ∏ j : Fin c.length, (∑ k : Fin s, T.matrix i k * T.faaStageWeight (ch j) k) := rfl

@[simp, grind =] lemma faaStageWeight_cast (T : ButcherTableau s) {p q : ℕ} (h : p = q)
    (τ : FaaTree p) (i : Fin s) : T.faaStageWeight (τ.cast h) i = T.faaStageWeight τ i := by
  cases h; rfl

@[simp, grind =] lemma faaStageWeight_root (T : ButcherTableau s) (i : Fin s) :
    T.faaStageWeight FaaTree.root i = 1 := by
  rw [FaaTree.root_def, faaStageWeight_mk]
  exact Finset.prod_eq_one fun j _ ↦ (Nat.not_lt_zero j.val (by simpa using j.isLt)).elim

/-- Under node consistency, `T.faaStageWeight (FaaTree.bushy r) i = T.nodes i ^ r`. -/
theorem IsNodeConsistent.faaStageWeight_bushy {T : ButcherTableau s} (hT : T.IsNodeConsistent)
    (r : ℕ) (i : Fin s) : T.faaStageWeight (FaaTree.bushy r) i = T.nodes i ^ r := by
  rw [FaaTree.bushy_def, faaStageWeight_mk]
  simp only [faaStageWeight_cast, faaStageWeight_root, mul_one, ← hT i, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, OrderedFinpartition.atomic_length]

/-- Under node consistency, `T.faaStageWeight FaaTree.tallTwo i = T.nodes i`. -/
theorem IsNodeConsistent.faaStageWeight_tallTwo {T : ButcherTableau s} (hT : T.IsNodeConsistent)
    (i : Fin s) : T.faaStageWeight FaaTree.tallTwo i = T.nodes i := by
  simpa [FaaTree.tallTwo_def] using hT.faaStageWeight_bushy 1 i

/-- Quadrature tree weight `Φ(τ) = ∑_i b_i Φ_i(τ)` assigned by `T` to `τ : FaaTree q`. -/
def faaTreeWeight (T : ButcherTableau s) {q : ℕ} (τ : FaaTree q) : ℝ :=
  ∑ i : Fin s, T.weights i * T.faaStageWeight τ i

lemma faaTreeWeight_def (T : ButcherTableau s) {q : ℕ} (τ : FaaTree q) :
    T.faaTreeWeight τ = ∑ i : Fin s, T.weights i * T.faaStageWeight τ i := rfl

@[simp, grind =] lemma faaTreeWeight_apply (T : ButcherTableau s) {q : ℕ} (τ : FaaTree q) :
    T.faaTreeWeight τ = ∑ i : Fin s, T.weights i * T.faaStageWeight τ i := rfl

/-- At the singleton root tree, `T.faaTreeWeight FaaTree.root = ∑_i b_i`. -/
@[grind =] theorem faaTreeWeight_root (T : ButcherTableau s) :
    T.faaTreeWeight FaaTree.root = ∑ i : Fin s, T.weights i := by simp

/-- Under node consistency, `T.faaTreeWeight (FaaTree.bushy r) = ∑_i b_i c_i ^ r`. -/
theorem IsNodeConsistent.faaTreeWeight_bushy {T : ButcherTableau s} (hT : T.IsNodeConsistent)
    (r : ℕ) : T.faaTreeWeight (FaaTree.bushy r) = ∑ i : Fin s, T.weights i * T.nodes i ^ r := by
  simp [hT.faaStageWeight_bushy]

/-- General-order `p` Butcher tree conditions: `T` is node-consistent and satisfies
`T.faaTreeWeight τ = (τ.density : ℝ)⁻¹` for every `1 ≤ q ≤ p` and every `τ : FaaTree q`. -/
def HasFaaButcherOrder (T : ButcherTableau s) (p : ℕ) : Prop :=
  T.IsNodeConsistent ∧
    ∀ q : ℕ, 1 ≤ q → q ≤ p → ∀ τ : FaaTree q, T.faaTreeWeight τ = ((τ.density : ℝ))⁻¹

lemma hasFaaButcherOrder_def (T : ButcherTableau s) (p : ℕ) :
    T.HasFaaButcherOrder p = (T.IsNodeConsistent ∧
      ∀ q : ℕ, 1 ≤ q → q ≤ p → ∀ τ : FaaTree q, T.faaTreeWeight τ = ((τ.density : ℝ))⁻¹) := rfl

@[simp, grind =] lemma hasFaaButcherOrder_iff {T : ButcherTableau s} {p : ℕ} :
    T.HasFaaButcherOrder p ↔ T.IsNodeConsistent ∧
      ∀ q : ℕ, 1 ≤ q → q ≤ p → ∀ τ : FaaTree q, T.faaTreeWeight τ = ((τ.density : ℝ))⁻¹ := Iff.rfl

/-- Every tableau satisfying `T.HasFaaButcherOrder p` is node-consistent. -/
theorem HasFaaButcherOrder.isNodeConsistent {T : ButcherTableau s} {p : ℕ}
    (h : T.HasFaaButcherOrder p) : T.IsNodeConsistent := h.1

/-- `HasFaaButcherOrder` is downward-monotone in the order parameter `p`. -/
theorem HasFaaButcherOrder.mono {T : ButcherTableau s} {p₁ p₂ : ℕ}
    (h : T.HasFaaButcherOrder p₂) (hp : p₁ ≤ p₂) : T.HasFaaButcherOrder p₁ :=
  ⟨h.1, fun q hq1 hqp₁ ↦ h.2 q hq1 (hqp₁.trans hp)⟩

/-- At order `0`, `HasFaaButcherOrder 0` reduces to node consistency. -/
theorem hasFaaButcherOrder_zero_iff {T : ButcherTableau s} :
    T.HasFaaButcherOrder 0 ↔ T.IsNodeConsistent :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hq1 hq0 ↦ absurd (hq1.trans hq0) (by omega)⟩⟩

/-- If `T.HasFaaButcherOrder p`, then `T` satisfies quadrature order $B(p)$
(`HasQuadratureOrder`). -/
theorem HasFaaButcherOrder.hasQuadratureOrder {T : ButcherTableau s} {p : ℕ}
    (h : T.HasFaaButcherOrder p) : T.HasQuadratureOrder p := by
  intro k hk1 hkp
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨r, rfl⟩
  have hbushy := h.2 (r + 1) (by omega) hkp (FaaTree.bushy r)
  rw [h.1.faaTreeWeight_bushy, FaaTree.density_bushy] at hbushy
  simpa using hbushy

/-- Equivalence between `T.HasFaaButcherOrder 1` and node consistency plus `T.IsOrderOne`. -/
theorem hasFaaButcherOrder_one_iff {T : ButcherTableau s} :
    T.HasFaaButcherOrder 1 ↔ T.IsNodeConsistent ∧ T.IsOrderOne := by
  rw [hasFaaButcherOrder_iff, isOrderOne_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ by simpa using h 1 le_rfl le_rfl FaaTree.root,
    fun h q hq1 hq τ ↦ ?_⟩
  obtain rfl : q = 1 := by omega
  rw [Subsingleton.elim τ FaaTree.root]; simpa using h

/-- `T.HasFaaButcherOrder p` with `1 ≤ p` implies `T.IsOrderOne`. -/
theorem HasFaaButcherOrder.isOrderOne {T : ButcherTableau s} {p : ℕ}
    (h : T.HasFaaButcherOrder p) (hp : 1 ≤ p) : T.IsOrderOne :=
  (hasFaaButcherOrder_one_iff.mp (h.mono hp)).2

/-- Equivalence between `T.HasFaaButcherOrder 2` and node consistency plus `T.IsOrderTwo`. -/
theorem hasFaaButcherOrder_two_iff {T : ButcherTableau s} :
    T.HasFaaButcherOrder 2 ↔ T.IsNodeConsistent ∧ T.IsOrderTwo := by
  refine ⟨fun h ↦ ⟨h.1, h.hasQuadratureOrder.isOrderTwo le_rfl⟩, fun ⟨hnode, h2⟩ ↦ ⟨hnode, ?_⟩⟩
  intro q hq1 hq2 τ; interval_cases q
  · rw [Subsingleton.elim τ FaaTree.root]; simpa [isOrderOne_iff] using h2.1
  · rw [Subsingleton.elim τ FaaTree.tallTwo]
    simp only [faaTreeWeight_apply, hnode.faaStageWeight_tallTwo, FaaTree.density_tallTwo,
      Nat.cast_ofNat]
    rw [← one_div]; exact h2.2

/-- `T.HasFaaButcherOrder p` with `2 ≤ p` implies `T.IsOrderTwo`. -/
theorem HasFaaButcherOrder.isOrderTwo {T : ButcherTableau s} {p : ℕ}
    (h : T.HasFaaButcherOrder p) (hp : 2 ≤ p) : T.IsOrderTwo :=
  (hasFaaButcherOrder_two_iff.mp (h.mono hp)).2

private lemma sum_partSize_eq {r : ℕ} (c : OrderedFinpartition r) : ∑ i, c.partSize i = r := by
  simpa using c.sum_sigma_eq_sum (fun _ ↦ (1 : ℕ))

private lemma fin_eq_cast_zero {n : ℕ} (hn : n = 1) (j : Fin n) : j = Fin.cast hn.symm 0 := by
  subst hn; exact Subsingleton.elim _ _

private lemma partSize_eq_of_length_eq_one {r : ℕ} {c : OrderedFinpartition r}
    (hlen : c.length = 1) (j : Fin c.length) : c.partSize j = r := by
  have hsum := sum_partSize_eq c
  rw [fin_eq_cast_zero hlen j]
  rw [← (Fin.castOrderIso hlen.symm).toEquiv.sum_comp, Fin.sum_univ_one] at hsum
  exact hsum

private lemma faaStageWeight_of_length_eq {T : ButcherTableau s} (hnode : T.IsNodeConsistent)
    {r : ℕ} {c : OrderedFinpartition r} (hlen : c.length = r)
    (ch : ∀ j : Fin c.length, FaaTree (c.partSize j)) :
    (∀ i, T.faaStageWeight (.mk c ch) i = T.nodes i ^ r) ∧
      (FaaTree.mk c ch).density = r + 1 := by
  have hsz : ∀ j : Fin c.length, c.partSize j = 1 := fun j ↦ by
    have heq : (∑ _ : Fin c.length, (1 : ℕ)) = ∑ i, c.partSize i := by simp [hlen, sum_partSize_eq]
    have hle := Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun _ : Fin c.length ↦ 1)
      (g := c.partSize) fun i _ ↦ c.partSize_pos i
    exact (hle.mp heq j (Finset.mem_univ j)).symm
  have hch : ∀ j, ch j = FaaTree.root.cast (hsz j).symm :=
    fun j ↦ FaaTree.eq_root_cast (hsz j) (ch j)
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [faaStageWeight_mk]
    have hp : ∀ j, (∑ k, T.matrix i k * T.faaStageWeight (ch j) k) = T.nodes i := fun j ↦ by
      simp [hch j, ← hnode i]
    simp [hp, hlen]
  · rw [FaaTree.density_mk]
    have hp : ∀ j, (ch j).density = 1 := fun j ↦ by simp [hch j]
    simp [hp]

private lemma faaStageWeight_single_child (T : ButcherTableau s) {r q : ℕ}
    {c : OrderedFinpartition r} (hlen : c.length = 1) (hsz : ∀ j, c.partSize j = q)
    (τ₀ : FaaTree q) (ch : ∀ j : Fin c.length, FaaTree (c.partSize j))
    (hch : ∀ j, ch j = τ₀.cast (hsz j).symm) :
    (∀ i, T.faaStageWeight (.mk c ch) i = ∑ k : Fin s, T.matrix i k * T.faaStageWeight τ₀ k) ∧
      (FaaTree.mk c ch).density = (r + 1) * τ₀.density := by
  have h1 : ∀ i, T.faaStageWeight (.mk c ch) i =
      ∏ _j : Fin c.length, ∑ k : Fin s, T.matrix i k * T.faaStageWeight τ₀ k := fun i ↦ by
    rw [faaStageWeight_mk]; exact Finset.prod_congr rfl fun j _ ↦ by simp [hch j]
  have h2 : (FaaTree.mk c ch).density = (r + 1) * ∏ _j : Fin c.length, τ₀.density := by
    rw [FaaTree.density_mk]; congr 1; exact Finset.prod_congr rfl fun j _ ↦ by simp [hch j]
  simp [h1, h2, hlen]

private noncomputable def tallThree : FaaTree 3 :=
  let c : OrderedFinpartition 2 := (OrderedFinpartition.atomic 1).extendMiddle ⟨0, by simp⟩
  .mk c fun j ↦ FaaTree.tallTwo.cast (partSize_eq_of_length_eq_one (by simp [c]) j).symm

private lemma tallThree_props {T : ButcherTableau s} (hnode : T.IsNodeConsistent) :
    (∀ i, T.faaStageWeight tallThree i = ∑ k : Fin s, T.matrix i k * T.nodes k) ∧
      tallThree.density = 6 :=
  ⟨fun i ↦ by simp [tallThree, hnode.faaStageWeight_tallTwo], by simp [tallThree]⟩

private lemma forall_faaTree_three_iff {T : ButcherTableau s} (hnode : T.IsNodeConsistent) :
    (∀ τ : FaaTree 3, T.faaTreeWeight τ = ((τ.density : ℝ))⁻¹) ↔
      (∑ i : Fin s, T.weights i * T.nodes i ^ 2) = 1 / 3 ∧
        (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j) = 1 / 6 := by
  obtain ⟨ht_st, ht_d⟩ := tallThree_props hnode
  have ht_wt : T.faaTreeWeight tallThree = ∑ i, ∑ j, T.weights i * T.matrix i j * T.nodes j := by
    rw [faaTreeWeight_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ht_st i, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  constructor
  · intro h
    have hb := h (FaaTree.bushy 2); rw [hnode.faaTreeWeight_bushy, FaaTree.density_bushy] at hb
    have ht := h tallThree; rw [ht_wt, ht_d] at ht
    exact ⟨by norm_num at hb; exact hb, by norm_num at ht; exact ht⟩
  · rintro ⟨hb, ht⟩ ⟨c, ch⟩
    have hcases : c.length = 1 ∨ c.length = 2 := by
      have := c.length_le; have := c.length_pos (by omega); omega
    rcases hcases with hlen | hlen
    · have hsz := partSize_eq_of_length_eq_one hlen
      have hev := T.faaStageWeight_single_child hlen hsz FaaTree.tallTwo ch
        fun j ↦ FaaTree.eq_tallTwo_cast (hsz j) (ch j)
      have hwt : T.faaTreeWeight (.mk c ch) = ∑ i, ∑ j, T.weights i * T.matrix i j * T.nodes j := by
        rw [faaTreeWeight_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hev.1 i, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [hnode.faaStageWeight_tallTwo]; ring
      rw [hwt, hev.2, FaaTree.density_tallTwo, ht]; norm_num
    · obtain ⟨hst, hd⟩ := faaStageWeight_of_length_eq hnode hlen ch
      simp only [faaTreeWeight_apply, hst, hd, zero_add]; rw [hb]; norm_num

/-- Equivalence between `T.HasFaaButcherOrder 3` and node consistency plus `T.IsOrderThree`. -/
theorem hasFaaButcherOrder_three_iff {T : ButcherTableau s} :
    T.HasFaaButcherOrder 3 ↔ T.IsNodeConsistent ∧ T.IsOrderThree := by
  refine ⟨fun h ↦ ⟨h.1, h.isOrderTwo (by omega),
    (forall_faaTree_three_iff h.1).mp (h.2 3 (by omega) le_rfl)⟩, fun ⟨hnode, h3⟩ ↦ ⟨hnode, ?_⟩⟩
  have h2 := (hasFaaButcherOrder_two_iff.mpr ⟨hnode, h3.1⟩).2
  intro q hq1 hq3; rcases Nat.lt_or_eq_of_le hq3 with hlt | rfl
  · exact h2 q hq1 (by omega)
  · exact (forall_faaTree_three_iff hnode).mpr h3.2

/-- `T.HasFaaButcherOrder p` with `3 ≤ p` implies `T.IsOrderThree`. -/
theorem HasFaaButcherOrder.isOrderThree {T : ButcherTableau s} {p : ℕ}
    (h : T.HasFaaButcherOrder p) (hp : 3 ≤ p) : T.IsOrderThree :=
  (hasFaaButcherOrder_three_iff.mp (h.mono hp)).2

private lemma faaTreeWeight_two_parts {T : ButcherTableau s} (hnode : T.IsNodeConsistent)
    {c : OrderedFinpartition 3} (hlen : c.length = 2)
    (ch : ∀ j : Fin c.length, FaaTree (c.partSize j))
    (h12 : (c.partSize (Fin.cast hlen.symm 0) = 2 ∧ c.partSize (Fin.cast hlen.symm 1) = 1) ∨
      (c.partSize (Fin.cast hlen.symm 0) = 1 ∧ c.partSize (Fin.cast hlen.symm 1) = 2)) :
    T.faaTreeWeight (.mk c ch) =
        (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) ∧
      (FaaTree.mk c ch).density = 8 := by
  let j0 : Fin c.length := Fin.cast hlen.symm 0
  let j1 : Fin c.length := Fin.cast hlen.symm 1
  have hpr : ∀ f : Fin c.length → ℝ, (∏ j, f j) = f j0 * f j1 := fun f ↦ by
    rw [← (Fin.castOrderIso hlen.symm).toEquiv.prod_comp, Fin.prod_univ_two]; rfl
  have hpn : ∀ f : Fin c.length → ℕ, (∏ j, f j) = f j0 * f j1 := fun f ↦ by
    rw [← (Fin.castOrderIso hlen.symm).toEquiv.prod_comp, Fin.prod_univ_two]; rfl
  have hev1 : ∀ j, c.partSize j = 1 →
      (∀ i, (∑ k, T.matrix i k * T.faaStageWeight (ch j) k) = T.nodes i) ∧ (ch j).density = 1 :=
    fun j hj ↦ ⟨fun i ↦ by simp [FaaTree.eq_root_cast hj (ch j), ← hnode i],
      by simp [FaaTree.eq_root_cast hj (ch j)]⟩
  have hev2 : ∀ j, c.partSize j = 2 →
      (∀ i, (∑ k, T.matrix i k * T.faaStageWeight (ch j) k) = ∑ k, T.matrix i k * T.nodes k) ∧
        (ch j).density = 2 :=
    fun j hj ↦ ⟨fun i ↦ by simp [FaaTree.eq_tallTwo_cast hj (ch j), hnode.faaStageWeight_tallTwo],
      by simp [FaaTree.eq_tallTwo_cast hj (ch j)]⟩
  rcases h12 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · obtain ⟨hw0, hd0⟩ := hev2 j0 h0; obtain ⟨hw1, hd1⟩ := hev1 j1 h1
    refine ⟨?_, by rw [FaaTree.density_mk, hpn, hd0, hd1]⟩
    rw [faaTreeWeight_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [faaStageWeight_mk, hpr, hw0 i, hw1 i]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · obtain ⟨hw0, hd0⟩ := hev1 j0 h0; obtain ⟨hw1, hd1⟩ := hev2 j1 h1
    refine ⟨?_, by rw [FaaTree.density_mk, hpn, hd0, hd1]⟩
    rw [faaTreeWeight_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [faaStageWeight_mk, hpr, hw0 i, hw1 i]
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma forall_faaTree_four_iff {T : ButcherTableau s} (hnode : T.IsNodeConsistent) :
    (∀ τ : FaaTree 4, T.faaTreeWeight τ = ((τ.density : ℝ))⁻¹) ↔
      (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24 := by
  let c_mid1 : OrderedFinpartition 2 := (OrderedFinpartition.atomic 1).extendMiddle ⟨0, by simp⟩
  let c₁₂b : OrderedFinpartition 3 := c_mid1.extendLeft
  have hlen_12b : c₁₂b.length = 2 := by simp [c₁₂b, c_mid1]
  have hsz0_12b : c₁₂b.partSize (Fin.cast hlen_12b.symm 0) = 1 := by
    revert hlen_12b; generalize hc : c_mid1.length = m
    have hm : m = 1 := by rw [← hc]; simp [c_mid1]
    subst hm; intro _; rfl
  have hsz1_12b : c₁₂b.partSize (Fin.cast hlen_12b.symm 1) = 2 := by
    have hsum := sum_partSize_eq c₁₂b
    rw [← (Fin.castOrderIso hlen_12b.symm).toEquiv.sum_comp, Fin.sum_univ_two] at hsum
    change c₁₂b.partSize (Fin.cast hlen_12b.symm 0) +
      c₁₂b.partSize (Fin.cast hlen_12b.symm 1) = 3 at hsum; omega
  let c₃ : OrderedFinpartition 3 := c_mid1.extendMiddle ⟨0, by simp [c_mid1]⟩
  have hlen_3 : c₃.length = 1 := by simp [c₃, c_mid1]
  have hsz_3 := partSize_eq_of_length_eq_one hlen_3
  obtain ⟨ht3_st, ht3_d⟩ := tallThree_props hnode
  constructor
  · intro h
    have hq1 := h (FaaTree.bushy 3); rw [hnode.faaTreeWeight_bushy, FaaTree.density_bushy] at hq1
    have hch12 : ∀ j : Fin c₁₂b.length, Nonempty (FaaTree (c₁₂b.partSize j)) := fun j ↦ by
      obtain ⟨k, rfl⟩ := (Fin.castOrderIso hlen_12b.symm).toEquiv.surjective j
      fin_cases k
      · exact ⟨FaaTree.root.cast hsz0_12b.symm⟩
      · exact ⟨FaaTree.tallTwo.cast hsz1_12b.symm⟩
    let ch12 : ∀ j : Fin c₁₂b.length, FaaTree (c₁₂b.partSize j) := fun j ↦ (hch12 j).some
    have hq2 := h (.mk c₁₂b ch12)
    obtain ⟨hw2, hd2⟩ := faaTreeWeight_two_parts hnode hlen_12b ch12 (Or.inr ⟨hsz0_12b, hsz1_12b⟩)
    rw [hw2, hd2] at hq2
    have h3_all : ∀ τ₃ : FaaTree 3,
        (∑ i, T.weights i * ∑ j, T.matrix i j * T.faaStageWeight τ₃ j) =
          ((4 * τ₃.density : ℕ) : ℝ)⁻¹ := fun τ₃ ↦ by
      let ch₃ : ∀ j, FaaTree (c₃.partSize j) := fun j ↦ τ₃.cast (hsz_3 j).symm
      have hev := T.faaStageWeight_single_child hlen_3 hsz_3 τ₃ ch₃ (fun _ ↦ rfl)
      have hτ := h (.mk c₃ ch₃); rw [faaTreeWeight_def] at hτ; simpa [hev.1, hev.2] using hτ
    have hq3 := h3_all (FaaTree.bushy 2)
    simp only [hnode.faaStageWeight_bushy, FaaTree.density_bushy,
      Finset.mul_sum, ← mul_assoc] at hq3
    have hq4 := h3_all tallThree
    have hq4_eq : (∑ i, T.weights i * ∑ j, T.matrix i j * T.faaStageWeight tallThree j) =
        ∑ i, ∑ j, ∑ k, T.weights i * T.matrix i j * T.matrix j k * T.nodes k := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ht3_st j]; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hq4_eq, ht3_d] at hq4
    exact ⟨by norm_num at hq1; exact hq1, by norm_num at hq2; exact hq2,
      by norm_num at hq3; exact hq3, by norm_num at hq4; exact hq4⟩
  · rintro ⟨hq1, hq2, hq3, hq4⟩ ⟨c, ch⟩
    have hc_cases : c.length = 1 ∨ c.length = 2 ∨ c.length = 3 := by
      have := c.length_le; have := c.length_pos (by omega); omega
    rcases hc_cases with hlen | hlen | hlen
    · have hsz := partSize_eq_of_length_eq_one hlen
      have hsingle : ∀ (τ₃ : FaaTree 3), (∀ j, ch j = τ₃.cast (hsz j).symm) →
          T.faaTreeWeight (.mk c ch) = ((FaaTree.mk c ch).density : ℝ)⁻¹ := by
        rintro ⟨c₂, ch₂⟩ hch
        have hev := T.faaStageWeight_single_child hlen hsz (.mk c₂ ch₂) ch hch
        have hc2_cases : c₂.length = 1 ∨ c₂.length = 2 := by
          have := c₂.length_le; have := c₂.length_pos (by omega); omega
        rcases hc2_cases with hl2 | hl2
        · have hsz2 := partSize_eq_of_length_eq_one hl2
          have hev2 := T.faaStageWeight_single_child hl2 hsz2 FaaTree.tallTwo ch₂
            fun j ↦ FaaTree.eq_tallTwo_cast (hsz2 j) (ch₂ j)
          have hwt : T.faaTreeWeight (.mk c ch) = ∑ i, ∑ j, ∑ k,
              T.weights i * T.matrix i j * T.matrix j k * T.nodes k := by
            rw [faaTreeWeight_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hev.1 i, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hev2.1 j]; simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [hnode.faaStageWeight_tallTwo]; ring
          rw [hwt, hev.2, hev2.2, FaaTree.density_tallTwo, hq4]; norm_num
        · obtain ⟨hst2, hd2⟩ := faaStageWeight_of_length_eq hnode hl2 ch₂
          have hwt : T.faaTreeWeight (.mk c ch) =
              ∑ i, ∑ j, T.weights i * T.matrix i j * T.nodes j ^ 2 := by
            rw [faaTreeWeight_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hev.1 i, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hst2 j]; ring
          rw [hwt, hev.2, hd2, hq3]; norm_num
      refine hsingle ((ch (Fin.cast hlen.symm 0)).cast (hsz _)) fun j ↦ ?_
      rw [fin_eq_cast_zero hlen j, FaaTree.cast_cast, FaaTree.cast_rfl]
    · have hsum := sum_partSize_eq c
      rw [← (Fin.castOrderIso hlen.symm).toEquiv.sum_comp, Fin.sum_univ_two] at hsum
      change c.partSize (Fin.cast hlen.symm 0) + c.partSize (Fin.cast hlen.symm 1) = 3 at hsum
      have hp0 := c.partSize_pos (Fin.cast hlen.symm 0)
      have hp1 := c.partSize_pos (Fin.cast hlen.symm 1)
      obtain ⟨hw, hd⟩ := faaTreeWeight_two_parts hnode hlen ch (by omega)
      rw [hw, hd, hq2]; norm_num
    · obtain ⟨hst, hd⟩ := faaStageWeight_of_length_eq hnode hlen ch
      simp only [faaTreeWeight_apply, hst, hd, zero_add]; rw [hq1]; norm_num

/-- Equivalence between `T.HasFaaButcherOrder 4` and node consistency plus `T.IsOrderFour`. -/
theorem hasFaaButcherOrder_four_iff {T : ButcherTableau s} :
    T.HasFaaButcherOrder 4 ↔ T.IsNodeConsistent ∧ T.IsOrderFour := by
  refine ⟨fun h ↦ ⟨h.1, h.isOrderThree (by omega),
    (forall_faaTree_four_iff h.1).mp (h.2 4 (by omega) le_rfl)⟩, fun ⟨hnode, h4⟩ ↦ ⟨hnode, ?_⟩⟩
  have h3 := (hasFaaButcherOrder_three_iff.mpr ⟨hnode, h4.1⟩).2
  intro q hq1 hq4; rcases Nat.lt_or_eq_of_le hq4 with hlt | rfl
  · exact h3 q hq1 (by omega)
  · exact (forall_faaTree_four_iff hnode).mpr h4.2

/-- `T.HasFaaButcherOrder p` with `4 ≤ p` implies `T.IsOrderFour`. -/
theorem HasFaaButcherOrder.isOrderFour {T : ButcherTableau s} {p : ℕ}
    (h : T.HasFaaButcherOrder p) (hp : 4 ≤ p) : T.IsOrderFour :=
  (hasFaaButcherOrder_four_iff.mp (h.mono hp)).2

end ButcherTreeWeights

end ButcherTableau

/-! ### Canonical Explicit Runge–Kutta Tableaus of Orders 1 through 4 -/

namespace NumericalAnalysis

section CanonicalExplicitTableaus

/-- Forward Euler satisfies `HasFaaButcherOrder 1`. -/
theorem forwardEulerTableau_hasFaaButcherOrder_one : forwardEulerTableau.HasFaaButcherOrder 1 :=
  ButcherTableau.hasFaaButcherOrder_one_iff.mpr
    ⟨forwardEulerTableau_isNodeConsistent, forwardEulerTableau_isOrderOne⟩

/-- Forward Euler violates `HasFaaButcherOrder 2`. -/
theorem not_forwardEulerTableau_hasFaaButcherOrder_two :
    ¬ forwardEulerTableau.HasFaaButcherOrder 2 :=
  fun h ↦ not_forwardEulerTableau_isOrderTwo (h.isOrderTwo le_rfl)

/-- Every stage node of `forwardEulerTableau` lies in `[0, 1]`. -/
theorem forwardEulerTableau_nodes_mem_Icc (i : Fin 1) :
    forwardEulerTableau.nodes i ∈ Set.Icc (0 : ℝ) 1 := by simp

/-- The 2-stage explicit Heun tableau satisfies `HasFaaButcherOrder 2`. -/
theorem heunTableau_hasFaaButcherOrder_two : heunTableau.HasFaaButcherOrder 2 :=
  ButcherTableau.hasFaaButcherOrder_two_iff.mpr
    ⟨heunTableau_isNodeConsistent, heunTableau_isOrderTwo⟩

/-- The 2-stage explicit Heun tableau violates `HasFaaButcherOrder 3`. -/
theorem not_heunTableau_hasFaaButcherOrder_three : ¬ heunTableau.HasFaaButcherOrder 3 :=
  fun h ↦ not_heunTableau_isOrderThree (h.isOrderThree le_rfl)

/-- Every stage node of `heunTableau` lies in `[0, 1]`. -/
theorem heunTableau_nodes_mem_Icc (i : Fin 2) :
    heunTableau.nodes i ∈ Set.Icc (0 : ℝ) 1 := by fin_cases i <;> simp

/-- The 3-stage Shu–Osher SSP RK3 tableau satisfies `HasFaaButcherOrder 3`. -/
theorem shuOsherRK3Tableau_hasFaaButcherOrder_three : shuOsherRK3Tableau.HasFaaButcherOrder 3 :=
  ButcherTableau.hasFaaButcherOrder_three_iff.mpr
    ⟨shuOsherRK3Tableau_isNodeConsistent, shuOsherRK3Tableau_isOrderThree⟩

/-- The 3-stage Shu–Osher SSP RK3 tableau violates `IsOrderFour` (`b^T A^2 c = 0 ≠ 1 / 24`). -/
theorem not_shuOsherRK3Tableau_isOrderFour : ¬ shuOsherRK3Tableau.IsOrderFour := by
  rw [ButcherTableau.isOrderFour_iff]; rintro ⟨_, _, _, _, h4⟩
  simp only [Fin.sum_univ_three] at h4; norm_num at h4

/-- The 3-stage Shu–Osher SSP RK3 tableau violates `HasFaaButcherOrder 4`. -/
theorem not_shuOsherRK3Tableau_hasFaaButcherOrder_four :
    ¬ shuOsherRK3Tableau.HasFaaButcherOrder 4 :=
  fun h ↦ not_shuOsherRK3Tableau_isOrderFour (h.isOrderFour le_rfl)

/-- Every stage node of `shuOsherRK3Tableau` lies in `[0, 1]`. -/
theorem shuOsherRK3Tableau_nodes_mem_Icc (i : Fin 3) :
    shuOsherRK3Tableau.nodes i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> norm_num

lemma explicitMidpointTableau_def : explicitMidpointTableau =
    ⟨Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 / 2 | _, _ => 0,
      fun i ↦ match i.val with | 0 => 0 | _ => 1,
      fun i ↦ match i.val with | 0 => 0 | _ => 1 / 2⟩ := rfl

@[simp, grind =] lemma explicitMidpointTableau_matrix_of_le {i j : Fin 2} (hij : i ≤ j) :
    explicitMidpointTableau.matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [explicitMidpointTableau]

@[simp, grind =] lemma explicitMidpointTableau_matrix_one_zero :
    explicitMidpointTableau.matrix 1 0 = 1 / 2 := rfl

@[simp, grind =] lemma explicitMidpointTableau_weights_zero :
    explicitMidpointTableau.weights 0 = 0 := rfl

@[simp, grind =] lemma explicitMidpointTableau_weights_one :
    explicitMidpointTableau.weights 1 = 1 := rfl

@[simp, grind =] lemma explicitMidpointTableau_nodes_zero :
    explicitMidpointTableau.nodes 0 = 0 := rfl

@[simp, grind =] lemma explicitMidpointTableau_nodes_one :
    explicitMidpointTableau.nodes 1 = 1 / 2 := rfl

/-- The 2-stage Explicit Midpoint tableau satisfies `HasFaaButcherOrder 2`. -/
theorem explicitMidpointTableau_hasFaaButcherOrder_two :
    explicitMidpointTableau.HasFaaButcherOrder 2 :=
  ButcherTableau.hasFaaButcherOrder_two_iff.mpr
    ⟨explicitMidpointTableau_isNodeConsistent, explicitMidpointTableau_isOrderTwo⟩

/-- The 2-stage Explicit Midpoint tableau violates `IsOrderThree`. -/
theorem not_explicitMidpointTableau_isOrderThree : ¬ explicitMidpointTableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff]; rintro ⟨_, h1, _⟩
  rw [Fin.sum_univ_two] at h1; norm_num [explicitMidpointTableau] at h1

/-- The 2-stage Explicit Midpoint tableau violates `HasFaaButcherOrder 3`. -/
theorem not_explicitMidpointTableau_hasFaaButcherOrder_three :
    ¬ explicitMidpointTableau.HasFaaButcherOrder 3 :=
  fun h ↦ not_explicitMidpointTableau_isOrderThree (h.isOrderThree le_rfl)

/-- Every stage node of `explicitMidpointTableau` lies in `[0, 1]`. -/
theorem explicitMidpointTableau_nodes_mem_Icc (i : Fin 2) :
    explicitMidpointTableau.nodes i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> norm_num [explicitMidpointTableau]

/-- Heun's 3-stage, 3rd-order explicit Runge–Kutta Butcher tableau with `c = (0, 1/3, 2/3)`,
`a_{10} = 1/3`, `a_{21} = 2/3`, all other `a_{ij} = 0`, and `b = (1/4, 0, 3/4)`. -/
noncomputable def heunRK3Tableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 / 3 | 2, 1 => 2 / 3 | _, _ => 0
  weights := fun i ↦ match i.val with | 0 => 1 / 4 | 1 => 0 | _ => 3 / 4
  nodes := fun i ↦ match i.val with | 0 => 0 | 1 => 1 / 3 | _ => 2 / 3

lemma heunRK3Tableau_def : heunRK3Tableau =
    ⟨Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 / 3 | 2, 1 => 2 / 3 | _, _ => 0,
      fun i ↦ match i.val with | 0 => 1 / 4 | 1 => 0 | _ => 3 / 4,
      fun i ↦ match i.val with | 0 => 0 | 1 => 1 / 3 | _ => 2 / 3⟩ := rfl

@[simp, grind =] lemma heunRK3Tableau_matrix_of_le {i j : Fin 3} (hij : i ≤ j) :
    heunRK3Tableau.matrix i j = 0 := by fin_cases i <;> fin_cases j <;> simp_all [heunRK3Tableau]

@[simp, grind =] lemma heunRK3Tableau_matrix_one_zero : heunRK3Tableau.matrix 1 0 = 1 / 3 := rfl

@[simp, grind =] lemma heunRK3Tableau_matrix_two_zero : heunRK3Tableau.matrix 2 0 = 0 := rfl

@[simp, grind =] lemma heunRK3Tableau_matrix_two_one : heunRK3Tableau.matrix 2 1 = 2 / 3 := rfl

@[simp, grind =] lemma heunRK3Tableau_weights_zero : heunRK3Tableau.weights 0 = 1 / 4 := rfl

@[simp, grind =] lemma heunRK3Tableau_weights_one : heunRK3Tableau.weights 1 = 0 := rfl

@[simp, grind =] lemma heunRK3Tableau_weights_two : heunRK3Tableau.weights 2 = 3 / 4 := rfl

@[simp, grind =] lemma heunRK3Tableau_nodes_zero : heunRK3Tableau.nodes 0 = 0 := rfl

@[simp, grind =] lemma heunRK3Tableau_nodes_one : heunRK3Tableau.nodes 1 = 1 / 3 := rfl

@[simp, grind =] lemma heunRK3Tableau_nodes_two : heunRK3Tableau.nodes 2 = 2 / 3 := rfl

/-- Heun's 3-stage RK3 tableau is explicit. -/
theorem heunRK3Tableau_isExplicit : heunRK3Tableau.IsExplicit :=
  fun _ _ hij ↦ heunRK3Tableau_matrix_of_le hij

/-- Heun's 3-stage RK3 tableau is node-consistent. -/
theorem heunRK3Tableau_isNodeConsistent : heunRK3Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i; rw [Fin.sum_univ_three]; fin_cases i <;> norm_num [heunRK3Tableau]

/-- Heun's 3-stage RK3 tableau satisfies the classical order-3 conditions. -/
theorem heunRK3Tableau_isOrderThree : heunRK3Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_three]; norm_num [heunRK3Tableau]

/-- Heun's 3-stage RK3 tableau satisfies `HasFaaButcherOrder 3`. -/
theorem heunRK3Tableau_hasFaaButcherOrder_three : heunRK3Tableau.HasFaaButcherOrder 3 :=
  ButcherTableau.hasFaaButcherOrder_three_iff.mpr
    ⟨heunRK3Tableau_isNodeConsistent, heunRK3Tableau_isOrderThree⟩

/-- Heun's 3-stage RK3 tableau violates `IsOrderFour`. -/
theorem not_heunRK3Tableau_isOrderFour : ¬ heunRK3Tableau.IsOrderFour := by
  rw [ButcherTableau.isOrderFour_iff]; rintro ⟨_, h1, _⟩
  rw [Fin.sum_univ_three] at h1; norm_num [heunRK3Tableau] at h1

/-- Heun's 3-stage RK3 tableau violates `HasFaaButcherOrder 4`. -/
theorem not_heunRK3Tableau_hasFaaButcherOrder_four : ¬ heunRK3Tableau.HasFaaButcherOrder 4 :=
  fun h ↦ not_heunRK3Tableau_isOrderFour (h.isOrderFour le_rfl)

/-- Every stage node of `heunRK3Tableau` lies in `[0, 1]`. -/
theorem heunRK3Tableau_nodes_mem_Icc (i : Fin 3) :
    heunRK3Tableau.nodes i ∈ Set.Icc (0 : ℝ) 1 := by fin_cases i <;> norm_num [heunRK3Tableau]

private lemma classicRK4Tableau_isOrderFour_aux : classicRK4Tableau.IsOrderFour := by
  rw [ButcherTableau.isOrderFour_iff, ButcherTableau.isOrderThree_iff,
    ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four, classicRK4Tableau_matrix_apply,
    classicRK4Tableau_weights_apply, classicRK4Tableau_nodes_apply]
  norm_num

/-- The classical 4-stage RK4 tableau satisfies `HasFaaButcherOrder 4`. -/
theorem classicRK4Tableau_hasFaaButcherOrder_four : classicRK4Tableau.HasFaaButcherOrder 4 :=
  ButcherTableau.hasFaaButcherOrder_four_iff.mpr
    ⟨classicRK4Tableau_isNodeConsistent, classicRK4Tableau_isOrderFour_aux⟩

/-- The classical 4-stage RK4 tableau violates `HasFaaButcherOrder 5`
(`∑ b_i c_i^4 = 5/24 ≠ 1/5`). -/
theorem not_classicRK4Tableau_hasFaaButcherOrder_five :
    ¬ classicRK4Tableau.HasFaaButcherOrder 5 := by
  intro h; have h5 := h.hasQuadratureOrder 5 (by omega) le_rfl
  rw [Fin.sum_univ_four] at h5
  norm_num [classicRK4Tableau_weights_apply, classicRK4Tableau_nodes_apply] at h5

/-- Every stage node of `classicRK4Tableau` lies in `[0, 1]`. -/
theorem classicRK4Tableau_nodes_mem_Icc (i : Fin 4) :
    classicRK4Tableau.nodes i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> norm_num [classicRK4Tableau_nodes_apply]

end CanonicalExplicitTableaus

end NumericalAnalysis
