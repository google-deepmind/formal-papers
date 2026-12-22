module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.FineGraph
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.WordMetric

/-!
# Coned-Off Cayley Graphs, Bowditch Relative Hyperbolicity, and Almost-Malnormality

Given a group $G$, a subset $S \subseteq G$, and an indexed family $\{H_k\}_{k \in \kappa}$ of
subgroups of $G$, Farb and Bowditch form the coned-off Cayley graph
$\widehat{\Gamma}(G, S, \{H_k\}_{k \in \kappa})$ on $G \sqcup \bigsqcup_{k \in \kappa} G / H_k$ by
adjoining cone vertices over all left cosets to $\mathrm{Cay}(G, S)$. Bowditch characterized
relative hyperbolicity of $(G, \{H_k\}_{k \in \kappa})$ via finiteness of $\kappa$, finite
generation of each $H_k$, and existence of a finite generating subset $S \subseteq G$ whose
coned-off Cayley graph is both Rips hyperbolic and fine.

This module under standard Lean axioms develops `Group.conedOffCayleyGraph`, left-translation
automorphisms,
`Group.IsRelativelyHyperbolic`, connectivity and `1`-Lipschitz group inclusion, coset diameter
bounds, empty-peripheral Cayley isomorphisms, generator-change `(L, 0)`-quasi-isometries, Bowditch
almost-malnormality, and concrete finite, infinite, and negative separation witnesses.

## Main declarations

- `Group.conedOffCayleyGraph`, `Group.conedOffLeftMulIso`, `Group.conedOffCayleyGraphEmptyIso`
- `Group.IsRelativelyHyperbolic`, `Group.IsRelativelyHyperbolic.finite_index`,
  `Group.IsRelativelyHyperbolic.fg_peripheral`, `Group.IsRelativelyHyperbolic.fg`,
  `Group.IsRelativelyHyperbolic.countable`
- `Group.connected_conedOffCayleyGraph`, `Group.conedOffCayleyGraph_dist_inl_le_signedWordDist`,
  `Group.lipschitzWith_inl_conedOffCayleyGraph`,
  `Group.conedOffCayleyGraph_dist_inl_le_two_of_quotient_eq`,
  `Group.conedOffCayleyGraph_dist_inl_mul_mem_le_two`,
  `Group.exists_isQuasiIsometry_id_conedOffCayleyGraph`
- `Group.finite_setOf_mem_and_conj_mem_of_isFine_conedOffCayleyGraph`,
  `Group.finite_inter_conj_of_isFine_conedOffCayleyGraph`,
  `Group.IsRelativelyHyperbolic.finite_inter_conj`,
  `Group.IsRelativelyHyperbolic.finite_setOf_mem_and_conj_mem`
- `Group.isRelativelyHyperbolic_of_finite`, `Group.isRelativelyHyperbolic_perm_fin_three_swap`,
  `Group.isRelativelyHyperbolic_multiplicative_int_empty`,
  `Group.not_isRelativelyHyperbolic_prod_int_axes`
-/

@[expose] public section

open scoped NNReal Pointwise

namespace Group

/-! ### 1. Coned-Off Cayley Graphs, Left-Translation Automorphisms, and Relative Hyperbolicity -/
section ConedOffDefs
variable {G : Type*} [Group G]

/-- Farb–Bowditch coned-off Cayley graph $\widehat{\Gamma}(G, S, \{H_k\}_{k \in \kappa})$ on
$G \sqcup \bigsqcup_{k \in \kappa} G / H_k$, joining distinct $g_1, g_2 \in G$ when
$g_1^{-1} g_2 \in S \vee g_2^{-1} g_1 \in S$ and joining $g \in G$ to $(k, c)$ when
$(g : G / H_k) = c$. -/
def conedOffCayleyGraph (S : Set G) {κ : Type*} (H : κ → Subgroup G) :
    SimpleGraph (G ⊕ Σ k : κ, G ⧸ H k) where
  Adj u v := match u, v with
    | .inl g₁, .inl g₂ => g₁ ≠ g₂ ∧ (g₁⁻¹ * g₂ ∈ S ∨ g₂⁻¹ * g₁ ∈ S)
    | .inl g, .inr p | .inr p, .inl g => (g : G ⧸ H p.1) = p.2
    | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> [exact ⟨h.1.symm, h.2.symm⟩; exact h; exact h; exact h]⟩
  loopless := ⟨fun u h ↦ by cases u with | inl _ => exact h.1 rfl | inr _ => exact h⟩

/-- Definitional unfolding of `Group.conedOffCayleyGraph`. -/
theorem conedOffCayleyGraph_def (S : Set G) {κ : Type*} (H : κ → Subgroup G) :
    conedOffCayleyGraph S H =
      { Adj := fun u v ↦ match u, v with
          | .inl g₁, .inl g₂ => g₁ ≠ g₂ ∧ (g₁⁻¹ * g₂ ∈ S ∨ g₂⁻¹ * g₁ ∈ S)
          | .inl g, .inr p | .inr p, .inl g => (g : G ⧸ H p.1) = p.2
          | .inr _, .inr _ => False
        symm := (conedOffCayleyGraph S H).symm
        loopless := (conedOffCayleyGraph S H).loopless } := rfl

/-- Definitional unfolding of `(Group.conedOffCayleyGraph S H).Adj`. -/
theorem conedOffCayleyGraph_adj_def (S : Set G) {κ : Type*} (H : κ → Subgroup G)
    (u v : G ⊕ Σ k : κ, G ⧸ H k) :
    (conedOffCayleyGraph S H).Adj u v = match u, v with
      | .inl g₁, .inl g₂ => g₁ ≠ g₂ ∧ (g₁⁻¹ * g₂ ∈ S ∨ g₂⁻¹ * g₁ ∈ S)
      | .inl g, .inr p | .inr p, .inl g => (g : G ⧸ H p.1) = p.2
      | .inr _, .inr _ => False := rfl

@[simp, grind =] theorem conedOffCayleyGraph_adj_inl_inl (S : Set G) {κ : Type*}
    (H : κ → Subgroup G) (g₁ g₂ : G) :
    (conedOffCayleyGraph S H).Adj (.inl g₁) (.inl g₂) ↔
      g₁ ≠ g₂ ∧ (g₁⁻¹ * g₂ ∈ S ∨ g₂⁻¹ * g₁ ∈ S) := Iff.rfl

@[simp, grind =] theorem conedOffCayleyGraph_adj_inl_inr (S : Set G) {κ : Type*}
    (H : κ → Subgroup G) (g : G) (p : Σ k : κ, G ⧸ H k) :
    (conedOffCayleyGraph S H).Adj (.inl g) (.inr p) ↔ (g : G ⧸ H p.1) = p.2 := Iff.rfl

@[simp, grind =] theorem conedOffCayleyGraph_adj_inr_inl (S : Set G) {κ : Type*}
    (H : κ → Subgroup G) (p : Σ k : κ, G ⧸ H k) (g : G) :
    (conedOffCayleyGraph S H).Adj (.inr p) (.inl g) ↔ (g : G ⧸ H p.1) = p.2 := Iff.rfl

@[simp, grind =] theorem conedOffCayleyGraph_adj_inr_inr (S : Set G) {κ : Type*}
    (H : κ → Subgroup G) (p₁ p₂ : Σ k : κ, G ⧸ H k) :
    (conedOffCayleyGraph S H).Adj (.inr p₁) (.inr p₂) ↔ False := Iff.rfl

/-- Left-translation graph automorphism $\lambda_z$ of `Group.conedOffCayleyGraph S H` sending
`.inl g` to `.inl (z * g)` and `.inr ⟨k, c⟩` to `.inr ⟨k, z • c⟩`. -/
def conedOffLeftMulIso (S : Set G) {κ : Type*} (H : κ → Subgroup G) (z : G) :
    conedOffCayleyGraph S H ≃g conedOffCayleyGraph S H where
  toFun | .inl g => .inl (z * g) | .inr ⟨k, c⟩ => .inr ⟨k, z • c⟩
  invFun | .inl g => .inl (z⁻¹ * g) | .inr ⟨k, c⟩ => .inr ⟨k, z⁻¹ • c⟩
  left_inv u := by cases u <;> simp
  right_inv u := by cases u <;> simp
  map_rel_iff' {u v} := by
    cases u with
    | inl g₁ => cases v with
      | inl g₂ => simp only [Equiv.coe_fn_mk, conedOffCayleyGraph_adj_inl_inl, ne_eq,
          mul_right_inj, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      | inr p =>
        rcases p with ⟨k, c⟩; simp only [Equiv.coe_fn_mk, conedOffCayleyGraph_adj_inl_inr]
        rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, (MulAction.injective z).eq_iff]
    | inr p => cases v with
      | inl g₂ =>
        rcases p with ⟨k, c⟩; simp only [Equiv.coe_fn_mk, conedOffCayleyGraph_adj_inr_inl]
        rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, (MulAction.injective z).eq_iff]
      | inr _ => simp

/-- Definitional unfolding of the underlying map of `Group.conedOffLeftMulIso`. -/
theorem conedOffLeftMulIso_def (S : Set G) {κ : Type*} (H : κ → Subgroup G) (z : G) :
    (conedOffLeftMulIso S H z : (G ⊕ Σ k : κ, G ⧸ H k) → G ⊕ Σ k : κ, G ⧸ H k) =
      fun | .inl g => .inl (z * g) | .inr ⟨k, c⟩ => .inr ⟨k, z • c⟩ := rfl

@[simp, grind =] theorem conedOffLeftMulIso_apply_inl (S : Set G) {κ : Type*}
    (H : κ → Subgroup G) (z g : G) : conedOffLeftMulIso S H z (.inl g) = .inl (z * g) := rfl

@[simp, grind =] theorem conedOffLeftMulIso_apply_inr (S : Set G) {κ : Type*}
    (H : κ → Subgroup G) (z : G) (k : κ) (c : G ⧸ H k) :
    conedOffLeftMulIso S H z (.inr ⟨k, c⟩) = .inr ⟨k, z • c⟩ := rfl

@[simp, grind =] theorem conedOffLeftMulIso_symm_apply_inl (S : Set G) {κ : Type*}
    (H : κ → Subgroup G) (z g : G) :
    (conedOffLeftMulIso S H z).symm (.inl g) = .inl (z⁻¹ * g) := rfl

@[simp, grind =] theorem conedOffLeftMulIso_symm_apply_inr (S : Set G) {κ : Type*}
    (H : κ → Subgroup G) (z : G) (k : κ) (c : G ⧸ H k) :
    (conedOffLeftMulIso S H z).symm (.inr ⟨k, c⟩) = .inr ⟨k, z⁻¹ • c⟩ := rfl

/-- Left translation by `1 : G` is the identity automorphism of `conedOffCayleyGraph S H`. -/
@[simp] theorem conedOffLeftMulIso_one (S : Set G) {κ : Type*} (H : κ → Subgroup G) :
    conedOffLeftMulIso S H (1 : G) = RelIso.refl _ := by
  ext u; cases u with | inl _ => simp | inr p => rcases p with ⟨_, _⟩; simp

/-- Left translation by `z₁ * z₂` composes `conedOffLeftMulIso` in left-action order. -/
theorem conedOffLeftMulIso_mul (S : Set G) {κ : Type*} (H : κ → Subgroup G) (z₁ z₂ : G) :
    conedOffLeftMulIso S H (z₁ * z₂) =
      (conedOffLeftMulIso S H z₂).trans (conedOffLeftMulIso S H z₁) := by
  ext u; cases u with | inl _ => simp [mul_assoc] | inr p => rcases p with ⟨_, _⟩; simp [mul_smul]

variable (G) in
/-- Bowditch relative hyperbolicity: a group `G` is relatively hyperbolic relative to an indexed
family `H : κ → Subgroup G` if `κ` is finite, each `H k` is finitely generated, and `G` admits a
finite generating subset `S` whose coned-off Cayley graph is both Rips hyperbolic and fine. -/
def IsRelativelyHyperbolic {κ : Type*} (H : κ → Subgroup G) : Prop :=
  Finite κ ∧ (∀ k : κ, Group.FG (H k)) ∧
    ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧
      (conedOffCayleyGraph S H).IsRipsHyperbolic ∧ (conedOffCayleyGraph S H).IsFine

variable (G) in
/-- Definitional unfolding of `Group.IsRelativelyHyperbolic`. -/
theorem isRelativelyHyperbolic_def {κ : Type*} (H : κ → Subgroup G) :
    IsRelativelyHyperbolic G H =
      (Finite κ ∧ (∀ k : κ, Group.FG (H k)) ∧
        ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧
          (conedOffCayleyGraph S H).IsRipsHyperbolic ∧ (conedOffCayleyGraph S H).IsFine) := rfl

@[simp, grind =] theorem isRelativelyHyperbolic_iff {κ : Type*} {H : κ → Subgroup G} :
    IsRelativelyHyperbolic G H ↔
      Finite κ ∧ (∀ k : κ, Group.FG (H k)) ∧
        ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧
          (conedOffCayleyGraph S H).IsRipsHyperbolic ∧ (conedOffCayleyGraph S H).IsFine := Iff.rfl

/-- In a relatively hyperbolic pair `(G, H)`, the peripheral index type `κ` is finite. -/
theorem IsRelativelyHyperbolic.finite_index {κ : Type*} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) : Finite κ := hRH.1

/-- In a relatively hyperbolic pair `(G, H)`, every peripheral subgroup `H k` is finitely
generated. -/
theorem IsRelativelyHyperbolic.fg_peripheral {κ : Type*} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) (k : κ) : Group.FG (H k) := hRH.2.1 k

/-- In a relatively hyperbolic pair `(G, H)`, the ambient group `G` is finitely generated. -/
theorem IsRelativelyHyperbolic.fg {κ : Type*} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) : Group.FG G := by
  obtain ⟨_, _, S, hS_fin, hS, -⟩ := hRH; exact Group.fg_iff.mpr ⟨S, hS, hS_fin⟩

/-- In a relatively hyperbolic pair `(G, H)`, the ambient group `G` is countable. -/
theorem IsRelativelyHyperbolic.countable {κ : Type*} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) : Countable G := by
  have := hRH.fg; exact countable_of_fg

end ConedOffDefs

/-! ### 2. Coned-Off Geometry, Bowditch Almost-Malnormality, and Separation Witnesses -/
section ConedOffGeometryAndMalnormality
variable {G : Type*} [Group G]

private def mapWalkInl (S : Set G) {κ : Type*} (H : κ → Subgroup G) :
    ∀ {a b : G}, (SimpleGraph.mulCayley S).Walk a b →
      (conedOffCayleyGraph S H).Walk (.inl a) (.inl b)
  | _, _, .nil => .nil
  | _, _, .cons hadj w => .cons ((conedOffCayleyGraph_adj_inl_inl S H _ _).mpr
      ((SimpleGraph.mulCayley_adj S _ _).mp hadj)) (mapWalkInl S H w)

private lemma mapWalkInl_length (S : Set G) {κ : Type*} (H : κ → Subgroup G) :
    ∀ {a b : G} (w : (SimpleGraph.mulCayley S).Walk a b), (mapWalkInl S H w).length = w.length
  | _, _, .nil => rfl
  | _, _, .cons _ w => congrArg Nat.succ (mapWalkInl_length S H w)

private lemma inr_notMem_mapWalkInl (S : Set G) {κ : Type*} (H : κ → Subgroup G)
    (p : Σ i : κ, G ⧸ H i) :
    ∀ {a b : G} (w : (SimpleGraph.mulCayley S).Walk a b), Sum.inr p ∉ (mapWalkInl S H w).support
  | _, _, .nil => by simp [mapWalkInl]
  | _, _, .cons _ w => fun h ↦
      (List.mem_cons.mp h).elim Sum.inr_ne_inl (inr_notMem_mapWalkInl S H p w)

private noncomputable def inlGeodesicWalk {S : Set G} (hS : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) (a b : G) :
    (conedOffCayleyGraph S H).Walk (.inl a) (.inl b) :=
  mapWalkInl S H ((connected_mulCayley hS).geodesicWalk a b)

private lemma inlGeodesicWalk_length {S : Set G} (hS : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) (a b : G) :
    (inlGeodesicWalk hS H a b).length = signedWordDist S a b := by
  rw [inlGeodesicWalk, mapWalkInl_length, (connected_mulCayley hS).geodesicWalk_length,
    mulCayley_dist_eq_signedWordDist hS]

private lemma inr_notMem_inlGeodesicWalk {S : Set G} (hS : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) (a b : G) (p : Σ i : κ, G ⧸ H i) :
    Sum.inr p ∉ (inlGeodesicWalk hS H a b).support :=
  inr_notMem_mapWalkInl S H p _

/-- When $\langle S \rangle = G$, `Group.conedOffCayleyGraph S H` is connected. -/
theorem connected_conedOffCayleyGraph {S : Set G} (hS : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) : (conedOffCayleyGraph S H).Connected := by
  have hreach : ∀ u : G ⊕ Σ k : κ, G ⧸ H k,
      (conedOffCayleyGraph S H).Reachable (.inl 1) u := fun u ↦ by
    cases u with
    | inl g => exact (inlGeodesicWalk hS H 1 g).reachable
    | inr p =>
      rcases p with ⟨k, c⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
      have hadj : (conedOffCayleyGraph S H).Adj (.inl g) (.inr ⟨k, (g : G ⧸ H k)⟩) := rfl
      exact (inlGeodesicWalk hS H 1 g).reachable.trans hadj.reachable
  exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨.inl 1⟩ }

/-- When $\langle S \rangle = G$, the vertex inclusion $G \hookrightarrow \widehat{\Gamma}$
contracts shortest-walk distances: $d_{\widehat{\Gamma}}(\mathrm{inl}\,g, \mathrm{inl}\,h) \le
d_S(g, h)$. -/
theorem conedOffCayleyGraph_dist_inl_le_signedWordDist {S : Set G} (hS : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) (g h : G) :
    (conedOffCayleyGraph S H).dist (.inl g) (.inl h) ≤ signedWordDist S g h :=
  (SimpleGraph.dist_le (inlGeodesicWalk hS H g h)).trans_eq (inlGeodesicWalk_length hS H g h)

/-- When $\langle S \rangle = G$, `Sum.inl : (G, d_S) → V(\widehat{\Gamma})` is `1`-Lipschitz. -/
theorem lipschitzWith_inl_conedOffCayleyGraph {S : Set G} (hS : Subgroup.closure S = ⊤)
    {κ : Type*} (H : κ → Subgroup G) :
    @LipschitzWith G (G ⊕ Σ k : κ, G ⧸ H k)
      (wordMetricSpace hS).toPseudoEMetricSpace
      (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoEMetricSpace 1 Sum.inl :=
  @LipschitzWith.of_dist_le_mul G (G ⊕ Σ k : κ, G ⧸ H k)
    (wordMetricSpace hS).toPseudoMetricSpace
    (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace 1 Sum.inl fun g h ↦ by
      rw [NNReal.coe_one, one_mul, (connected_conedOffCayleyGraph hS H).metricSpace_dist_eq,
        wordMetricSpace_dist_eq]
      exact_mod_cast conedOffCayleyGraph_dist_inl_le_signedWordDist hS H g h

/-- Any two elements $y_1, y_2 \in G$ lying in the same left coset $c \in G / H_k$ sit at distance
at most $2$ in `conedOffCayleyGraph S H` for every subset $S \subseteq G$. -/
theorem conedOffCayleyGraph_dist_inl_le_two_of_quotient_eq (S : Set G) {κ : Type*}
    (H : κ → Subgroup G) {k : κ} {y₁ y₂ : G} {c : G ⧸ H k}
    (hy₁ : (y₁ : G ⧸ H k) = c) (hy₂ : (y₂ : G ⧸ H k) = c) :
    (conedOffCayleyGraph S H).dist (.inl y₁) (.inl y₂) ≤ 2 := by
  have ha₁ : (conedOffCayleyGraph S H).Adj (.inl y₁) (.inr ⟨k, c⟩) := hy₁
  have ha₂ : (conedOffCayleyGraph S H).Adj (.inr ⟨k, c⟩) (.inl y₂) := hy₂
  exact (SimpleGraph.dist_le (.cons ha₁ (.cons ha₂ .nil))).trans_eq rfl

/-- For every subset $S \subseteq G$, $x \in G$, and $h \in H_k$, the coset points $x$ and $x h$
sit at distance at most $2$ in `conedOffCayleyGraph S H`. -/
theorem conedOffCayleyGraph_dist_inl_mul_mem_le_two (S : Set G) {κ : Type*} (H : κ → Subgroup G)
    (x : G) {k : κ} {h : G} (hh : h ∈ H k) :
    (conedOffCayleyGraph S H).dist (.inl x) (.inl (x * h)) ≤ 2 :=
  conedOffCayleyGraph_dist_inl_le_two_of_quotient_eq S H (k := k) rfl
    (QuotientGroup.eq.mpr (by simpa [mul_assoc] using (H k).inv_mem hh))

/-- When the peripheral index type `κ` is empty, `conedOffCayleyGraph S H` is canonically
isomorphic to `SimpleGraph.mulCayley S` for any subset $S \subseteq G$. -/
def conedOffCayleyGraphEmptyIso (S : Set G) {κ : Type*} [IsEmpty κ] (H : κ → Subgroup G) :
    conedOffCayleyGraph S H ≃g SimpleGraph.mulCayley S where
  toFun | .inl g => g | .inr p => isEmptyElim p.1
  invFun g := .inl g
  left_inv u := by cases u with | inl _ => rfl | inr p => exact isEmptyElim p.1
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    cases u with
    | inl g₁ => cases v with
      | inl g₂ =>
        simp only [Equiv.coe_fn_mk, SimpleGraph.mulCayley_adj, conedOffCayleyGraph_adj_inl_inl]
      | inr p => exact isEmptyElim p.1
    | inr p => exact isEmptyElim p.1

/-- Definitional unfolding of `Group.conedOffCayleyGraphEmptyIso`. -/
theorem conedOffCayleyGraphEmptyIso_def (S : Set G) {κ : Type*} [IsEmpty κ]
    (H : κ → Subgroup G) :
    (conedOffCayleyGraphEmptyIso S H : (G ⊕ Σ k : κ, G ⧸ H k) → G) =
      fun | .inl g => g | .inr p => isEmptyElim p.1 := rfl

@[simp, grind =] theorem conedOffCayleyGraphEmptyIso_apply_inl (S : Set G) {κ : Type*} [IsEmpty κ]
    (H : κ → Subgroup G) (g : G) : conedOffCayleyGraphEmptyIso S H (.inl g) = g := rfl

@[simp, grind =] theorem conedOffCayleyGraphEmptyIso_symm_apply (S : Set G) {κ : Type*}
    [IsEmpty κ] (H : κ → Subgroup G) (g : G) :
    (conedOffCayleyGraphEmptyIso S H).symm g = .inl g := rfl

private lemma graph_walk_dist_le {V : Type*} {Γ₁ Γ₂ : SimpleGraph V} (hconn₂ : Γ₂.Connected)
    {M : ℕ} (hadj : ∀ ⦃a b : V⦄, Γ₁.Adj a b → Γ₂.dist a b ≤ M) :
    ∀ {a b : V} (w : Γ₁.Walk a b), Γ₂.dist a b ≤ M * w.length
  | _, _, .nil => by simp
  | a, b, .cons (v := m) hab w => by
    have htri := hconn₂.dist_triangle (u := a) (v := m) (w := b)
    have hstep := hadj hab; have ih := graph_walk_dist_le hconn₂ hadj w
    simp only [SimpleGraph.Walk.length_cons, Nat.mul_succ]; omega

private lemma conedOffCayleyGraph_dist_le_mul {P Q : Set G}
    (hP : Subgroup.closure P = ⊤) (hQ : Subgroup.closure Q = ⊤) {M : ℕ} (hM1 : 1 ≤ M)
    (hPQ : ∀ p ∈ P, signedWordLength Q p ≤ M) {κ : Type*} (H : κ → Subgroup G)
    (u v : G ⊕ Σ k : κ, G ⧸ H k) :
    (conedOffCayleyGraph Q H).dist u v ≤ M * (conedOffCayleyGraph P H).dist u v := by
  have hconnP := connected_conedOffCayleyGraph hP H
  have hconnQ := connected_conedOffCayleyGraph hQ H
  have hadj : ∀ ⦃a b : G ⊕ Σ k : κ, G ⧸ H k⦄,
      (conedOffCayleyGraph P H).Adj a b → (conedOffCayleyGraph Q H).dist a b ≤ M := by
    intro a b hab; cases a with
    | inl g₁ => cases b with
      | inl g₂ =>
        refine (conedOffCayleyGraph_dist_inl_le_signedWordDist hQ H g₁ g₂).trans ?_
        rw [signedWordDist_def]
        exact hab.2.elim (hPQ _) fun h2 ↦ by
          rw [← signedWordLength_inv, mul_inv_rev, inv_inv]; exact hPQ _ h2
      | inr p =>
        have habQ : (conedOffCayleyGraph Q H).Adj (.inl g₁) (.inr p) := hab
        exact (SimpleGraph.dist_le habQ.toWalk).trans hM1
    | inr p => cases b with
      | inl g₂ =>
        have habQ : (conedOffCayleyGraph Q H).Adj (.inr p) (.inl g₂) := hab
        exact (SimpleGraph.dist_le habQ.toWalk).trans hM1
      | inr _ => exact False.elim hab
  simpa [hconnP.geodesicWalk_length] using
    graph_walk_dist_le hconnQ hadj (hconnP.geodesicWalk u v)

/-- For any two finite generating subsets $S, S' \subseteq G$, there exists $L \ge 1$ such that the
identity map on $G \sqcup \bigsqcup_{k \in \kappa} G / H_k$ is an $(L, 0)$-quasi-isometry between
the coned-off Cayley metrics associated to $S$ and $S'$. -/
theorem exists_isQuasiIsometry_id_conedOffCayleyGraph {S S' : Set G}
    (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤)
    (hS'_fin : S'.Finite) (hS' : Subgroup.closure S' = ⊤)
    {κ : Type*} (H : κ → Subgroup G) :
    ∃ L : ℝ, 1 ≤ L ∧
      @Metric.IsQuasiIsometry (G ⊕ Σ k : κ, G ⧸ H k) (G ⊕ Σ k : κ, G ⧸ H k)
        (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace
        (connected_conedOffCayleyGraph hS' H).metricSpace.toPseudoMetricSpace L 0 id := by
  let A : Set ℕ := insert 1 ((signedWordLength S' '' S) ∪ (signedWordLength S '' S'))
  have hA_bdd : BddAbove A := (((hS_fin.image _).union (hS'_fin.image _)).insert 1).bddAbove
  let M : ℕ := sSup A
  have hM1 : 1 ≤ M := le_csSup hA_bdd (Set.mem_insert 1 _)
  have hL1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hLpos : (0 : ℝ) < (M : ℝ) := zero_lt_one.trans_le hL1
  have hSS' : ∀ s ∈ S, signedWordLength S' s ≤ M :=
    fun s hs ↦ le_csSup hA_bdd (Set.mem_insert_of_mem 1 (Or.inl ⟨s, hs, rfl⟩))
  have hS'S : ∀ s' ∈ S', signedWordLength S s' ≤ M :=
    fun s' hs' ↦ le_csSup hA_bdd (Set.mem_insert_of_mem 1 (Or.inr ⟨s', hs', rfl⟩))
  let pS := (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace
  let pS' := (connected_conedOffCayleyGraph hS' H).metricSpace.toPseudoMetricSpace
  refine ⟨(M : ℝ), hL1, ?_⟩
  rw [@Metric.isQuasiIsometry_iff _ _ pS pS', @Metric.isQuasiIsometricEmbedding_iff _ _ pS pS']
  refine ⟨⟨hL1, le_rfl, fun u v ↦ ?_⟩, fun y ↦ ⟨y, by simp⟩⟩
  rw [id_eq, id_eq, (connected_conedOffCayleyGraph hS H).metricSpace_dist_eq,
    (connected_conedOffCayleyGraph hS' H).metricSpace_dist_eq]
  have hhi : ((conedOffCayleyGraph S' H).dist u v : ℝ) ≤
      (M : ℝ) * ((conedOffCayleyGraph S H).dist u v : ℝ) := by
    exact_mod_cast conedOffCayleyGraph_dist_le_mul hS hS' hM1 hSS' H u v
  have hrev : ((conedOffCayleyGraph S H).dist u v : ℝ) ≤
      (M : ℝ) * ((conedOffCayleyGraph S' H).dist u v : ℝ) := by
    exact_mod_cast conedOffCayleyGraph_dist_le_mul hS' hS hM1 hS'S H u v
  have hlo := (mul_le_mul_of_nonneg_left hrev (inv_nonneg.mpr hLpos.le)).trans_eq
    (inv_mul_cancel_left₀ hLpos.ne' _)
  exact ⟨by linarith, by linarith⟩

/-- Bowditch almost-malnormality (element form): if $\langle S \rangle = G$ and
`conedOffCayleyGraph S H` is fine, then whenever $k \ne m$ or $(k = m \wedge g \notin H_k)$, the
set $\{x \in G \mid x \in H_k \wedge g^{-1} x g \in H_m\}$ is finite. -/
theorem finite_setOf_mem_and_conj_mem_of_isFine_conedOffCayleyGraph {S : Set G}
    (hS : Subgroup.closure S = ⊤) {κ : Type*} {H : κ → Subgroup G}
    (hfine : (conedOffCayleyGraph S H).IsFine) {k m : κ} {g : G}
    (hkm : k ≠ m ∨ (k = m ∧ g ∉ H k)) :
    {x : G | x ∈ H k ∧ g⁻¹ * x * g ∈ H m}.Finite := by
  classical
  let p₁ : Σ i : κ, G ⧸ H i := ⟨k, ((1 : G) : G ⧸ H k)⟩
  let p₂ : Σ i : κ, G ⧸ H i := ⟨m, (g : G ⧸ H m)⟩
  have hp_ne : (Sum.inr p₁ : G ⊕ Σ i : κ, G ⧸ H i) ≠ Sum.inr p₂ := fun heq ↦ by
    rcases Sigma.mk.inj_iff.mp (Sum.inr.inj heq) with ⟨rfl, hq⟩
    have hg_mem : g ∈ H k := by
      simpa using QuotientGroup.eq.mp (eq_of_heq hq : ((1 : G) : G ⧸ H k) = (g : G ⧸ H k))
    exact hkm.elim (fun hne ↦ hne rfl) (fun h ↦ h.2 hg_mem)
  have hadj_c₁_one : (conedOffCayleyGraph S H).Adj (.inr p₁) (.inl 1) :=
    (conedOffCayleyGraph_adj_inr_inl S H p₁ 1).mpr rfl
  have hadj_c₂_g : (conedOffCayleyGraph S H).Adj (.inr p₂) (.inl g) :=
    (conedOffCayleyGraph_adj_inr_inl S H p₂ g).mpr rfl
  let Kset : Set G := {x : G | x ∈ H k ∧ g⁻¹ * x * g ∈ H m}
  have hadj_xg_c₂ (x : Kset) : (conedOffCayleyGraph S H).Adj (.inl (x.val * g)) (.inr p₂) :=
    (conedOffCayleyGraph_adj_inl_inr S H (x.val * g) p₂).mpr
      (QuotientGroup.eq.mpr (by simpa [mul_inv_rev, mul_assoc] using (H m).inv_mem x.property.2))
  let tailOf (x : Kset) : (conedOffCayleyGraph S H).Walk (.inl x.val) (.inl 1) :=
    (inlGeodesicWalk hS H x.val (x.val * g)).append
      (.cons (hadj_xg_c₂ x) (.cons hadj_c₂_g (inlGeodesicWalk hS H 1 g).reverse))
  have hadj_c₁_x (x : Kset) : (conedOffCayleyGraph S H).Adj (.inr p₁) (.inl x.val) :=
    (conedOffCayleyGraph_adj_inr_inl S H p₁ x.val).mpr
      (QuotientGroup.eq.mpr (by simpa using (H k).inv_mem x.property.1))
  let pathOf (x : Kset) : (conedOffCayleyGraph S H).Walk (.inr p₁) (.inl 1) :=
    SimpleGraph.Walk.cons (hadj_c₁_x x) (tailOf x).toPath.val
  have hmem (x : Kset) : pathOf x ∈ {q : (conedOffCayleyGraph S H).Walk (.inr p₁) (.inl 1) |
      q.IsPath ∧ q.length ≤ 2 * signedWordDist S 1 g + 3} := by
    have hc₁_not_tail : Sum.inr p₁ ∉ (tailOf x).support := by
      intro hmem_supp; dsimp only [tailOf] at hmem_supp
      rw [SimpleGraph.Walk.support_append] at hmem_supp
      rcases List.mem_append.mp hmem_supp with h₁ | h₂
      · exact inr_notMem_inlGeodesicWalk hS H x.val (x.val * g) p₁ h₁
      · have h₂' := List.tail_subset _ h₂
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_reverse] at h₂'
        rcases List.mem_cons.mp h₂' with heq | h₃
        · exact Sum.inr_ne_inl heq
        · rcases List.mem_cons.mp h₃ with heq_c | hw₀
          · exact hp_ne heq_c
          · exact inr_notMem_inlGeodesicWalk hS H 1 g p₁ (List.mem_reverse.mp hw₀)
    have hc₁_not_tp : Sum.inr p₁ ∉ (tailOf x).toPath.val.support :=
      fun h ↦ hc₁_not_tail (SimpleGraph.Walk.support_toPath_subset_support _ h)
    refine ⟨SimpleGraph.Walk.IsPath.cons (tailOf x).toPath.property hc₁_not_tp, ?_⟩
    have hwx_len : (inlGeodesicWalk hS H x.val (x.val * g)).length = signedWordDist S 1 g := by
      rw [inlGeodesicWalk_length]; simpa using signedWordDist_mul_left S x.val 1 g
    have hlen_tail : (tailOf x).length = 2 * signedWordDist S 1 g + 2 := by
      dsimp only [tailOf]
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse, hwx_len,
        inlGeodesicWalk_length]
      omega
    have htp : (tailOf x).toPath.val.length ≤ (tailOf x).length :=
      SimpleGraph.Walk.length_bypass_le_length (tailOf x)
    dsimp only [pathOf]; rw [SimpleGraph.Walk.length_cons]; omega
  have hinj : Function.Injective pathOf := fun x₁ x₂ heq ↦ by
    have hget := congrArg (fun p ↦ p.getVert 1) heq
    dsimp only [pathOf] at hget
    rw [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_cons_succ,
      SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_zero] at hget
    exact Subtype.ext (Sum.inl.inj hget)
  have hfin_paths := (SimpleGraph.isFine_iff.mp hfine) hadj_c₁_one (2 * signedWordDist S 1 g + 3)
  have _ : Finite {q : (conedOffCayleyGraph S H).Walk (.inr p₁) (.inl 1) |
      q.IsPath ∧ q.length ≤ 2 * signedWordDist S 1 g + 3} := hfin_paths.to_subtype
  have _ : Finite Kset := Finite.of_injective (fun x : Kset ↦ (⟨pathOf x, hmem x⟩ :
    {q : (conedOffCayleyGraph S H).Walk (.inr p₁) (.inl 1) |
      q.IsPath ∧ q.length ≤ 2 * signedWordDist S 1 g + 3}))
    (fun _ _ hab ↦ hinj (congrArg Subtype.val hab))
  exact Set.toFinite Kset

private lemma inter_map_conj_eq_setOf (H₁ H₂ : Subgroup G) (g : G) :
    ((H₁ : Set G) ∩ (Subgroup.map (MulAut.conj g).toMonoidHom H₂ : Set G)) =
      {x : G | x ∈ H₁ ∧ g⁻¹ * x * g ∈ H₂} := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ ⟨?_, fun hx ↦ ⟨g⁻¹ * x * g, hx, by group⟩⟩
  rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy

/-- Bowditch almost-malnormality: if $\langle S \rangle = G$ and `conedOffCayleyGraph S H` is fine,
then whenever $k \ne m$ or $(k = m \wedge g \notin H_k)$, the intersection
$H_k \cap g H_m g^{-1}$ is finite. -/
theorem finite_inter_conj_of_isFine_conedOffCayleyGraph {S : Set G}
    (hS : Subgroup.closure S = ⊤) {κ : Type*} {H : κ → Subgroup G}
    (hfine : (conedOffCayleyGraph S H).IsFine) {k m : κ} {g : G}
    (hkm : k ≠ m ∨ (k = m ∧ g ∉ H k)) :
    ((H k : Set G) ∩ (Subgroup.map (MulAut.conj g).toMonoidHom (H m) : Set G)).Finite := by
  rw [inter_map_conj_eq_setOf]
  exact finite_setOf_mem_and_conj_mem_of_isFine_conedOffCayleyGraph hS hfine hkm

/-- Every peripheral subgroup family of a relatively hyperbolic group satisfies Bowditch
almost-malnormality: $H_k \cap g H_m g^{-1}$ is finite whenever $k \ne m$ or
$(k = m \wedge g \notin H_k)$. -/
theorem IsRelativelyHyperbolic.finite_inter_conj {κ : Type*} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) {k m : κ} {g : G}
    (hkm : k ≠ m ∨ (k = m ∧ g ∉ H k)) :
    ((H k : Set G) ∩ (Subgroup.map (MulAut.conj g).toMonoidHom (H m) : Set G)).Finite := by
  obtain ⟨_, _, S, _, hS, _, hfine⟩ := hRH
  exact finite_inter_conj_of_isFine_conedOffCayleyGraph hS hfine hkm

/-- Element-set form of Bowditch almost-malnormality for relatively hyperbolic groups. -/
theorem IsRelativelyHyperbolic.finite_setOf_mem_and_conj_mem {κ : Type*} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) {k m : κ} {g : G}
    (hkm : k ≠ m ∨ (k = m ∧ g ∉ H k)) :
    {x : G | x ∈ H k ∧ g⁻¹ * x * g ∈ H m}.Finite := by
  rw [← inter_map_conj_eq_setOf]; exact hRH.finite_inter_conj hkm

/-- Every finite group `G` is relatively hyperbolic relative to any finite family of subgroups
`H : κ → Subgroup G`. -/
theorem isRelativelyHyperbolic_of_finite [Finite G] {κ : Type*} [Finite κ]
    (H : κ → Subgroup G) : IsRelativelyHyperbolic G H := by
  classical
  let V := G ⊕ Σ k : κ, G ⧸ H k; cases nonempty_fintype V
  have hconn := connected_conedOffCayleyGraph (G := G) Subgroup.closure_univ H
  refine ⟨‹Finite κ›, fun _ ↦ Group.fg_iff.mpr ⟨Set.univ, Subgroup.closure_univ, Set.finite_univ⟩,
    Set.univ, Set.finite_univ, Subgroup.closure_univ, ?_, SimpleGraph.isFine_of_locallyFinite _⟩
  rw [SimpleGraph.isRipsHyperbolic_iff]
  refine ⟨Fintype.card V, SimpleGraph.isRipsHyperbolicWith_iff.mpr ⟨hconn,
    fun x _ _ _ p₂ _ _ _ _ w _ ↦ ⟨x, Or.inl (SimpleGraph.Walk.start_mem_support p₂), ?_⟩⟩⟩
  have hlen : (hconn.geodesicWalk w x).support.length ≤ Fintype.card V :=
    (hconn.isGeodesic_geodesicWalk w x).isPath.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support, hconn.geodesicWalk_length] at hlen; omega

/-- Concrete `[Nontrivial]` finite witness: $S_3$ (`Equiv.Perm (Fin 3)`) is relatively hyperbolic
relative to the transposition subgroup $\{\langle (0\;1) \rangle\}$. -/
theorem isRelativelyHyperbolic_perm_fin_three_swap :
    IsRelativelyHyperbolic (Equiv.Perm (Fin 3))
      (fun _ : Unit ↦ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) :=
  isRelativelyHyperbolic_of_finite _

private def mulCayleyMultiplicativeIntIso :
    SimpleGraph.mulCayley ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) ≃g
      SimpleGraph.addCayley {(1 : ℤ)} where
  toFun := Multiplicative.toAdd
  invFun := Multiplicative.ofAdd
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    rw [SimpleGraph.addCayley_adj, SimpleGraph.mulCayley_adj]
    simp only [Equiv.coe_fn_mk, ne_eq, EmbeddingLike.apply_eq_iff_eq, Set.mem_singleton_iff]
    refine and_congr_right fun _ ↦ or_congr ?_ ?_
    · rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_mul, toAdd_inv, toAdd_ofAdd]
    · rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_mul, toAdd_inv, toAdd_ofAdd]

/-- Positive `[Nontrivial]` infinite witness: `Multiplicative ℤ` is relatively hyperbolic relative
to the empty peripheral family `Fin.elim0`. -/
theorem isRelativelyHyperbolic_multiplicative_int_empty :
    IsRelativelyHyperbolic (Multiplicative ℤ)
      (Fin.elim0 : Fin 0 → Subgroup (Multiplicative ℤ)) := by
  let S : Set (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ)}
  let e : conedOffCayleyGraph S Fin.elim0 ≃g SimpleGraph.addCayley {(1 : ℤ)} :=
    (conedOffCayleyGraphEmptyIso S Fin.elim0).trans mulCayleyMultiplicativeIntIso
  exact ⟨inferInstance, fun k ↦ k.elim0, S, Set.finite_singleton _,
    closure_multiplicative_int_singleton_one,
    e.isRipsHyperbolic_iff.mpr SimpleGraph.isRipsHyperbolic_addCayley_int_singleton_one,
    e.isFine_iff.mpr SimpleGraph.isFine_addCayley_int_singleton_one⟩

/-- Negative `[Nontrivial]` witness: $\mathbb{Z}^2$ (`Multiplicative ℤ × Multiplicative ℤ`) is not
relatively hyperbolic relative to its coordinate axes
$\{\mathbb{Z} \times \{1\},\, \{1\} \times \mathbb{Z}\}$. -/
theorem not_isRelativelyHyperbolic_prod_int_axes :
    ¬ IsRelativelyHyperbolic (Multiplicative ℤ × Multiplicative ℤ)
        (fun b : Bool ↦
          if b then (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)).range
          else (MonoidHom.inr (Multiplicative ℤ) (Multiplicative ℤ)).range) := by
  intro hRH
  let g : Multiplicative ℤ × Multiplicative ℤ := (1, Multiplicative.ofAdd (1 : ℤ))
  have hg_notMem : g ∉ (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)).range := by
    rintro ⟨_, hx⟩
    have h01 : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd (congrArg Prod.snd hx); omega
  have hfin := hRH.finite_setOf_mem_and_conj_mem (k := true) (m := true) (g := g)
    (Or.inr ⟨rfl, hg_notMem⟩)
  simp only [↓reduceIte] at hfin
  let emb : ℤ → Multiplicative ℤ × Multiplicative ℤ := fun n ↦ (Multiplicative.ofAdd n, 1)
  have hemb_mem : ∀ n : ℤ, emb n ∈
      {u : Multiplicative ℤ × Multiplicative ℤ |
        u ∈ (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)).range ∧
          g⁻¹ * u * g ∈ (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)).range} := by
    intro n
    have hmem : emb n ∈ (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)).range :=
      ⟨Multiplicative.ofAdd n, rfl⟩
    have hcomm : g⁻¹ * emb n * g = emb n := by rw [mul_comm g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    rw [Set.mem_ofPred_eq, hcomm]; exact ⟨hmem, hmem⟩
  have hinj : Function.Injective emb := fun _ _ h ↦
    Multiplicative.ofAdd.injective (congrArg Prod.fst h)
  exact Set.infinite_range_of_injective hinj (hfin.subset (Set.range_subset_iff.mpr hemb_mem))

end ConedOffGeometryAndMalnormality

end Group
