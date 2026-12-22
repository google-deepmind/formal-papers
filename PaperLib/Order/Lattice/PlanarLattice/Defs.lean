module

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

/-!
# Planar Order Diagrams, Hasse Graph Planarity, and Monotone Chain Crossing

This module introduces planar order diagrams for partially ordered sets on genuine Euclidean
coordinates in `ℝ × ℝ` and builds the foundational geometric and chain-crossing API used in planar
lattice theory:
1. **Planar order diagrams (`PaperLib.Order.PlanarOrderDiagram`, `PaperLib.Order.IsPlanarOrder`)**:
   injective coordinates `(x, y) : P → ℝ × ℝ` with `y` strictly monotone along `<` and
   continuous covering edge curves `edgeX h : ℝ → ℝ` whose open interiors avoid all vertices and
   are pairwise disjoint.
2. **Straight-line diagrams (`PaperLib.Order.linearEdgeX`,
   `PaperLib.Order.PlanarOrderDiagram.ofLinear`)**: affine x-coordinate interpolation along
   covering edges and straight-line diagram constructor.
3. **Symmetries (`PaperLib.Order.PlanarOrderDiagram.reflect`,
   `PaperLib.Order.PlanarOrderDiagram.dual`)**: horizontal reflection (`x ↦ -x`) and vertical
   order-dual inversion (`y ↦ -y`, `t ↦ -t`).
4. **Hasse graph planarity (`PaperLib.Order.hasseGraph`,
   `PaperLib.Order.PlanarOrderDiagram.isPlanarDrawing_hasseGraph`)**: induced
   `SimpleGraph.IsPlanarDrawing` of the Hasse graph in `ℂ`.
5. **Covering-chain curves and chain crossing (`PaperLib.Order.chainX`,
   `PaperLib.Order.exists_mem_inter_of_chainX_cross`)**: piecewise continuous x-curves along
   `List.IsChain (· ⋖ ·)` chains, reflection/duality laws, coincidence dichotomy, 1D IVT crossing
   theorem, and vertex-on-chain membership recovery.
6. **Concrete nontrivial witness (`PaperLib.Order.fin2ProdPlanarDiagram`,
   `PaperLib.Order.isPlanarOrder_fin2_prod`)**: explicit straight-line diagram of the four-element
   diamond `Fin 2 × Fin 2`.

## Main declarations

- `PaperLib.Order.PlanarOrderDiagram`, `PaperLib.Order.IsPlanarOrder`,
  `PaperLib.Order.isPlanarOrder_def`, `PaperLib.Order.isPlanarOrder_iff`,
  `PaperLib.Order.PlanarOrderDiagram.y_lt_y`, `PaperLib.Order.PlanarOrderDiagram.y_le_y`,
  `PaperLib.Order.PlanarOrderDiagram.x_ne_x_of_y_eq`, `PaperLib.Order.PlanarOrderDiagram.ext`.
- `PaperLib.Order.linearEdgeX`, `PaperLib.Order.PlanarOrderDiagram.ofLinear`,
  `PaperLib.Order.PlanarOrderDiagram.ofLinear_x`, `PaperLib.Order.PlanarOrderDiagram.ofLinear_y`,
  `PaperLib.Order.PlanarOrderDiagram.ofLinear_edgeX`.
- `PaperLib.Order.PlanarOrderDiagram.reflect`,
  `PaperLib.Order.PlanarOrderDiagram.reflect_reflect`, `PaperLib.Order.PlanarOrderDiagram.dual`,
  `PaperLib.Order.IsPlanarOrder.dual`.
- `PaperLib.Order.hasseGraph`, `PaperLib.Order.PlanarOrderDiagram.toComplex`,
  `PaperLib.Order.PlanarOrderDiagram.edgePath`, `PaperLib.Order.PlanarOrderDiagram.hassePath`,
  `PaperLib.Order.PlanarOrderDiagram.isPlanarDrawing_hasseGraph`.
- `PaperLib.Order.chainX`, `PaperLib.Order.continuousOn_chainX`, `PaperLib.Order.chainX_mem`,
  `PaperLib.Order.chainX_reflect`, `PaperLib.Order.chainX_dual`,
  `PaperLib.Order.exists_mem_inter_of_chainX_eq`,
  `PaperLib.Order.exists_mem_inter_of_chainX_cross`, `PaperLib.Order.mem_of_x_eq_chainX`.
- `PaperLib.Order.fin2ProdPlanarDiagram`, `PaperLib.Order.isPlanarOrder_fin2_prod`.

## References

* G. Grätzer, *Atom-generated planar lattices*, arXiv:2104.13532 (2021) (source licensed under
  CC0 1.0).
-/

public section

namespace PaperLib.Order

/-! ### 1. Planar Order Diagrams -/

section PlanarOrderDiagram

/-- A **planar order diagram** of a partial order `P` in `ℝ × ℝ` consists of an injective
coordinate placement `(x, y) : P → ℝ × ℝ` with `y` strictly increasing along `<`, together with
continuous edge functions `edgeX h : ℝ → ℝ` on `[y u, y v]` for every covering relation `u ⋖ v`
such that edge interiors avoid all placed vertices and distinct covering edges have disjoint open
interiors. -/
@[ext]
structure PlanarOrderDiagram (P : Type*) [PartialOrder P] where
  /-- Horizontal coordinate of each element of `P`. -/
  x : P → ℝ
  /-- Vertical coordinate of each element of `P`. -/
  y : P → ℝ
  /-- Distinct elements occupy distinct points in `ℝ × ℝ`. -/
  pos_inj : Function.Injective (fun a ↦ (x a, y a))
  /-- Vertical coordinate is strictly increasing with respect to `<` on `P`. -/
  y_strictMono : ∀ {a b : P}, a < b → y a < y b
  /-- Horizontal coordinate along a covering edge `u ⋖ v` parametrized by vertical height `t`. -/
  edgeX : ∀ ⦃u v : P⦄, u ⋖ v → ℝ → ℝ
  /-- Continuity of each covering-edge parametrization on `[y u, y v]`. -/
  edgeX_continuousOn : ∀ ⦃u v : P⦄ (h : u ⋖ v), ContinuousOn (edgeX h) (Set.Icc (y u) (y v))
  /-- Left endpoint condition at height `y u`. -/
  edgeX_left : ∀ ⦃u v : P⦄ (h : u ⋖ v), edgeX h (y u) = x u
  /-- Right endpoint condition at height `y v`. -/
  edgeX_right : ∀ ⦃u v : P⦄ (h : u ⋖ v), edgeX h (y v) = x v
  /-- No placed vertex lies in the open interior of any covering edge. -/
  vertex_not_on_edge_interior : ∀ ⦃u v : P⦄ (h : u ⋖ v) (w : P),
    y u < y w → y w < y v → x w ≠ edgeX h (y w)
  /-- Distinct covering edges are disjoint on the intersection of their open height intervals. -/
  edges_disjoint_interior : ∀ ⦃u v u' v' : P⦄ (h : u ⋖ v) (h' : u' ⋖ v'),
    (u, v) ≠ (u', v') → ∀ t, y u < t → t < y v → y u' < t → t < y v' → edgeX h t ≠ edgeX h' t

/-- A partial order `P` is a **planar order** if it admits a `PlanarOrderDiagram P` in `ℝ × ℝ`. -/
@[expose]
def IsPlanarOrder (P : Type*) [PartialOrder P] : Prop :=
  Nonempty (PlanarOrderDiagram P)

/-- Definitional unfolding of `PaperLib.Order.IsPlanarOrder`. -/
theorem isPlanarOrder_def (P : Type*) [PartialOrder P] :
    IsPlanarOrder P = Nonempty (PlanarOrderDiagram P) := rfl

/-- Characterization of `PaperLib.Order.IsPlanarOrder`. -/
@[simp, grind =]
theorem isPlanarOrder_iff {P : Type*} [PartialOrder P] :
    IsPlanarOrder P ↔ Nonempty (PlanarOrderDiagram P) := Iff.rfl

namespace PlanarOrderDiagram

variable {P : Type*} [PartialOrder P] (D : PlanarOrderDiagram P)

/-- Strict monotonicity of the vertical coordinate `D.y`. -/
theorem y_lt_y {a b : P} (h : a < b) : D.y a < D.y b := D.y_strictMono h

/-- Non-strict monotonicity of the vertical coordinate `D.y`. -/
theorem y_le_y {a b : P} (h : a ≤ b) : D.y a ≤ D.y b :=
  h.eq_or_lt.elim (fun e ↦ e ▸ le_rfl) fun hlt ↦ (D.y_strictMono hlt).le

/-- Distinct elements sharing a vertical coordinate have distinct horizontal coordinates. -/
theorem x_ne_x_of_y_eq {a b : P} (hne : a ≠ b) (hy : D.y a = D.y b) : D.x a ≠ D.x b :=
  fun hx ↦ hne (D.pos_inj (Prod.ext hx hy))

end PlanarOrderDiagram

end PlanarOrderDiagram

/-! ### 2. Straight-Line Edge Parametrization and Constructor -/

section Linear

/-- Straight-line x-coordinate interpolation between `(x u, y u)` and `(x v, y v)` at height `t`. -/
@[expose]
noncomputable def linearEdgeX {P : Type*} (x y : P → ℝ) (u v : P) (t : ℝ) : ℝ :=
  x u + ((t - y u) / (y v - y u)) * (x v - x u)

/-- Definitional unfolding of `PaperLib.Order.linearEdgeX`. -/
theorem linearEdgeX_def {P : Type*} (x y : P → ℝ) (u v : P) (t : ℝ) :
    linearEdgeX x y u v t = x u + ((t - y u) / (y v - y u)) * (x v - x u) := rfl

/-- Continuity of straight-line interpolation `linearEdgeX x y u v` on `ℝ`. -/
theorem continuous_linearEdgeX {P : Type*} (x y : P → ℝ) (u v : P) :
    Continuous (linearEdgeX x y u v) := by
  unfold linearEdgeX; fun_prop

/-- Left endpoint evaluation of `PaperLib.Order.linearEdgeX`. -/
@[simp]
theorem linearEdgeX_left {P : Type*} (x y : P → ℝ) (u v : P) :
    linearEdgeX x y u v (y u) = x u := by
  simp [linearEdgeX]

/-- Right endpoint evaluation of `PaperLib.Order.linearEdgeX` when `y u ≠ y v`. -/
@[simp]
theorem linearEdgeX_right {P : Type*} (x y : P → ℝ) {u v : P} (hy : y u ≠ y v) :
    linearEdgeX x y u v (y v) = x v := by
  simp [linearEdgeX, div_self (sub_ne_zero.mpr hy.symm)]

namespace PlanarOrderDiagram

section OfLinear

variable {P : Type*} [PartialOrder P] (x y : P → ℝ)
  (h_inj : Function.Injective (fun a ↦ (x a, y a)))
  (h_mono : ∀ {a b : P}, a < b → y a < y b)
  (h_vertex : ∀ ⦃u v : P⦄, u ⋖ v → ∀ w : P, y u < y w → y w < y v →
    x w ≠ linearEdgeX x y u v (y w))
  (h_disj : ∀ ⦃u v u' v' : P⦄, u ⋖ v → u' ⋖ v' → (u, v) ≠ (u', v') → ∀ t,
    y u < t → t < y v → y u' < t → t < y v' → linearEdgeX x y u v t ≠ linearEdgeX x y u' v' t)

/-- Constructs a straight-line `PlanarOrderDiagram P` from vertex coordinates `(x, y)` using
`PaperLib.Order.linearEdgeX` along every covering relation. -/
@[expose]
noncomputable def ofLinear : PlanarOrderDiagram P where
  x := x; y := y; pos_inj := h_inj; y_strictMono := h_mono
  edgeX u v _ t := linearEdgeX x y u v t
  edgeX_continuousOn _ _ _ := (continuous_linearEdgeX x y _ _).continuousOn
  edgeX_left _ _ _ := linearEdgeX_left x y _ _
  edgeX_right _ _ h := linearEdgeX_right x y (h_mono h.lt).ne
  vertex_not_on_edge_interior _ _ h := h_vertex h
  edges_disjoint_interior _ _ _ _ h h' := h_disj h h'

@[simp, grind =] theorem ofLinear_x (a : P) :
    (ofLinear x y h_inj h_mono h_vertex h_disj).x a = x a := rfl

@[simp, grind =] theorem ofLinear_y (a : P) :
    (ofLinear x y h_inj h_mono h_vertex h_disj).y a = y a := rfl

@[simp, grind =] theorem ofLinear_edgeX {u v : P} (h : u ⋖ v) (t : ℝ) :
    (ofLinear x y h_inj h_mono h_vertex h_disj).edgeX h t = linearEdgeX x y u v t := rfl

end OfLinear

end PlanarOrderDiagram

end Linear

/-! ### 3. Horizontal Reflection and Order Duality -/

section Symmetries

namespace PlanarOrderDiagram

variable {P : Type*} [PartialOrder P]

/-- Horizontal reflection of a planar order diagram across the vertical axis (`x ↦ -x`). -/
@[expose]
noncomputable def reflect (D : PlanarOrderDiagram P) : PlanarOrderDiagram P where
  x a := -D.x a
  y := D.y
  pos_inj _ _ h := D.pos_inj (Prod.ext (neg_inj.mp (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2)
  y_strictMono h := D.y_strictMono h
  edgeX _ _ h t := -D.edgeX h t
  edgeX_continuousOn _ _ h := (D.edgeX_continuousOn h).neg
  edgeX_left _ _ h := congrArg Neg.neg (D.edgeX_left h)
  edgeX_right _ _ h := congrArg Neg.neg (D.edgeX_right h)
  vertex_not_on_edge_interior _ _ h w hw₁ hw₂ :=
    neg_inj.ne.mpr (D.vertex_not_on_edge_interior h w hw₁ hw₂)
  edges_disjoint_interior _ _ _ _ h h' hne t h₁ h₂ h₃ h₄ :=
    neg_inj.ne.mpr (D.edges_disjoint_interior h h' hne t h₁ h₂ h₃ h₄)

@[simp, grind =] theorem reflect_x (D : PlanarOrderDiagram P) (a : P) :
    D.reflect.x a = -D.x a := rfl

@[simp, grind =] theorem reflect_y (D : PlanarOrderDiagram P) (a : P) :
    D.reflect.y a = D.y a := rfl

@[simp, grind =] theorem reflect_edgeX (D : PlanarOrderDiagram P) {u v : P} (h : u ⋖ v)
    (t : ℝ) : D.reflect.edgeX h t = -D.edgeX h t := rfl

/-- Horizontal reflection is an involution on `PlanarOrderDiagram`. -/
@[simp] theorem reflect_reflect (D : PlanarOrderDiagram P) :
    D.reflect.reflect = D := by ext <;> simp

/-- Vertical inversion of a planar order diagram producing a diagram for the order dual `Pᵒᵈ`
(`y ↦ -y`, `edgeX` evaluated at `-t`). -/
@[expose]
noncomputable def dual (D : PlanarOrderDiagram P) : PlanarOrderDiagram Pᵒᵈ where
  x a := D.x (OrderDual.ofDual a)
  y a := -D.y (OrderDual.ofDual a)
  pos_inj _ _ h := OrderDual.ofDual.injective
    (D.pos_inj (Prod.ext (Prod.ext_iff.mp h).1 (neg_inj.mp (Prod.ext_iff.mp h).2)))
  y_strictMono hab := neg_lt_neg (D.y_strictMono hab)
  edgeX _ _ h t := D.edgeX h.ofDual (-t)
  edgeX_continuousOn _ _ h := (D.edgeX_continuousOn h.ofDual).comp continuous_neg.continuousOn
    fun _ ht ↦ ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩
  edgeX_left _ _ h := by simpa using D.edgeX_right h.ofDual
  edgeX_right _ _ h := by simpa using D.edgeX_left h.ofDual
  vertex_not_on_edge_interior _ _ h w hw₁ hw₂ := by
    simpa using D.vertex_not_on_edge_interior h.ofDual (OrderDual.ofDual w)
      (neg_lt_neg_iff.mp hw₂) (neg_lt_neg_iff.mp hw₁)
  edges_disjoint_interior _ _ _ _ h h' hne t h₁ h₂ h₃ h₄ := by
    refine D.edges_disjoint_interior h.ofDual h'.ofDual (fun heq ↦ ?_) (-t)
      (lt_neg.mp h₂) (neg_lt.mp h₁) (lt_neg.mp h₄) (neg_lt.mp h₃)
    have hp := Prod.ext_iff.mp heq
    exact hne (Prod.ext (OrderDual.ofDual.injective hp.2) (OrderDual.ofDual.injective hp.1))

@[simp, grind =] theorem dual_x (D : PlanarOrderDiagram P) (a : Pᵒᵈ) :
    D.dual.x a = D.x (OrderDual.ofDual a) := rfl

@[simp, grind =] theorem dual_y (D : PlanarOrderDiagram P) (a : Pᵒᵈ) :
    D.dual.y a = -D.y (OrderDual.ofDual a) := rfl

@[simp, grind =] theorem dual_edgeX (D : PlanarOrderDiagram P) {u v : Pᵒᵈ} (h : u ⋖ v) (t : ℝ) :
    D.dual.edgeX h t = D.edgeX h.ofDual (-t) := rfl

end PlanarOrderDiagram

/-- Planar orderability is preserved under order duality `Pᵒᵈ`. -/
theorem IsPlanarOrder.dual {P : Type*} [PartialOrder P] (hP : IsPlanarOrder P) :
    IsPlanarOrder Pᵒᵈ := let ⟨D⟩ := hP; ⟨D.dual⟩

end Symmetries

/-! ### 4. Hasse Graph Planarity in `ℂ` -/

section HasseGraph

/-- The undirected Hasse graph of a partial order `P`, joining `u` and `v` iff `u ⋖ v` or
`v ⋖ u`. -/
@[expose]
def hasseGraph (P : Type*) [PartialOrder P] : SimpleGraph P := SimpleGraph.hasse P

/-- Definitional unfolding of `PaperLib.Order.hasseGraph`. -/
theorem hasseGraph_def (P : Type*) [PartialOrder P] : hasseGraph P = SimpleGraph.hasse P := rfl

/-- Adjacency characterization of `PaperLib.Order.hasseGraph`. -/
@[simp, grind =]
theorem hasseGraph_adj {P : Type*} [PartialOrder P] {u v : P} :
    (hasseGraph P).Adj u v ↔ u ⋖ v ∨ v ⋖ u := Iff.rfl

namespace PlanarOrderDiagram

variable {P : Type*} [PartialOrder P] (D : PlanarOrderDiagram P)

/-- Complex-plane vertex embedding `(D.x a, D.y a)` associated to a planar order diagram. -/
@[expose]
noncomputable def toComplex (a : P) : ℂ := ⟨D.x a, D.y a⟩

@[simp, grind =] theorem toComplex_re (a : P) : (D.toComplex a).re = D.x a := rfl

@[simp, grind =] theorem toComplex_im (a : P) : (D.toComplex a).im = D.y a := rfl

/-- The complex vertex placement `D.toComplex` is injective. -/
theorem injective_toComplex : Function.Injective D.toComplex := fun _ _ h ↦
  D.pos_inj (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))

/-- Continuous arc in `ℂ` tracing a covering edge `h : u ⋖ v` from `D.toComplex u` to
`D.toComplex v`. -/
@[expose]
noncomputable def edgePath ⦃u v : P⦄ (h : u ⋖ v) : Path (D.toComplex u) (D.toComplex v) where
  toFun t := ⟨D.edgeX h ((1 - (t : ℝ)) * D.y u + (t : ℝ) * D.y v),
    (1 - (t : ℝ)) * D.y u + (t : ℝ) * D.y v⟩
  continuous_toFun := by
    let phi : unitInterval → ℝ := fun t ↦ (1 - (t : ℝ)) * D.y u + (t : ℝ) * D.y v
    have hphi : Continuous phi := by dsimp [phi]; fun_prop
    have hmem : ∀ t : unitInterval, phi t ∈ Set.Icc (D.y u) (D.y v) := fun t ↦ by
      have hy : D.y u ≤ D.y v := (D.y_lt_y h.lt).le
      have h1 : 0 ≤ (t : ℝ) * (D.y v - D.y u) := mul_nonneg t.property.1 (sub_nonneg.mpr hy)
      have h2 : 0 ≤ (1 - (t : ℝ)) * (D.y v - D.y u) :=
        mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hy)
      exact ⟨by dsimp [phi]; linarith, by dsimp [phi]; linarith⟩
    have hx : Continuous fun t : unitInterval ↦ D.edgeX h (phi t) :=
      (D.edgeX_continuousOn h).comp_continuous hphi hmem
    refine Metric.continuous_iff.mpr fun t₀ ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuous_iff.mp hx t₀ (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuous_iff.mp hphi t₀ (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
    have hdx : |D.edgeX h (phi t) - D.edgeX h (phi t₀)| < ε / 2 :=
      Real.dist_eq _ _ ▸ hd₁ t (lt_of_lt_of_le ht (min_le_left _ _))
    have hdy : |phi t - phi t₀| < ε / 2 :=
      Real.dist_eq _ _ ▸ hd₂ t (lt_of_lt_of_le ht (min_le_right _ _))
    set dx := D.edgeX h (phi t) - D.edgeX h (phi t₀)
    set dy := phi t - phi t₀
    have hsqrt : √(dx * dx + dy * dy) ≤ |dx| + |dy| := Real.sqrt_le_iff.mpr ⟨by positivity, by
      have h0 : 0 ≤ 2 * |dx| * |dy| := by positivity
      have hx2 : dx * dx = |dx| ^ 2 := by rw [sq_abs, sq]
      have hy2 : dy * dy = |dy| ^ 2 := by rw [sq_abs, sq]
      linarith [show (|dx| + |dy|) ^ 2 = |dx| ^ 2 + |dy| ^ 2 + 2 * |dx| * |dy| by ring]⟩
    change dist (⟨D.edgeX h (phi t), phi t⟩ : ℂ) ⟨D.edgeX h (phi t₀), phi t₀⟩ < ε
    rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
    exact lt_of_le_of_lt (by simpa [dx, dy, phi] using hsqrt) (by linarith)
  source' := Complex.ext (by simpa using D.edgeX_left h) (by simp [toComplex])
  target' := Complex.ext (by simpa using D.edgeX_right h) (by simp [toComplex])

@[simp, grind =] theorem edgePath_re ⦃u v : P⦄ (h : u ⋖ v) (t : unitInterval) :
    (D.edgePath h t).re = D.edgeX h ((1 - (t : ℝ)) * D.y u + (t : ℝ) * D.y v) := rfl

@[simp, grind =] theorem edgePath_im ⦃u v : P⦄ (h : u ⋖ v) (t : unitInterval) :
    (D.edgePath h t).im = (1 - (t : ℝ)) * D.y u + (t : ℝ) * D.y v := rfl

/-- Each covering-edge path `D.edgePath h` is injective on `unitInterval`. -/
theorem injective_edgePath ⦃u v : P⦄ (h : u ⋖ v) : Function.Injective (D.edgePath h) := by
  intro s t hst
  have hy : D.y v - D.y u ≠ 0 := sub_ne_zero.mpr (D.y_lt_y h.lt).ne'
  have him := congrArg Complex.im hst
  have hdiff : ((s : ℝ) - (t : ℝ)) * (D.y v - D.y u) = 0 := by
    simp only [edgePath_im] at him; linarith
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hy))

/-- Continuous arc in `ℂ` associated to an undirected Hasse-graph edge
`h : (hasseGraph P).Adj u v`. -/
@[expose]
noncomputable def hassePath ⦃u v : P⦄ (h : (hasseGraph P).Adj u v) :
    Path (D.toComplex u) (D.toComplex v) := by
  classical
  exact if huv : u ⋖ v then D.edgePath huv else (D.edgePath (h.resolve_left huv)).symm

/-- On an upward covering edge `huv : u ⋖ v`, `D.hassePath h` coincides with `D.edgePath huv`. -/
theorem hassePath_of_covBy ⦃u v : P⦄ (h : (hasseGraph P).Adj u v) (huv : u ⋖ v) :
    D.hassePath h = D.edgePath huv := by
  classical
  unfold hassePath; split_ifs; rfl

/-- On a downward covering edge `hvu : v ⋖ u`, `D.hassePath h` coincides with
`(D.edgePath hvu).symm`. -/
theorem hassePath_of_covBy_symm ⦃u v : P⦄ (h : (hasseGraph P).Adj u v) (hvu : v ⋖ u) :
    D.hassePath h = (D.edgePath hvu).symm := by
  classical
  have hnot : ¬ u ⋖ v := fun huv ↦ lt_asymm huv.lt hvu.lt
  unfold hassePath; split_ifs; rfl

private lemma mem_edgePath_image_Ioo {u v : P} {h : u ⋖ v} {z : ℂ}
    (hz : z ∈ D.edgePath h '' Set.Ioo (0 : unitInterval) 1) :
    D.y u < z.im ∧ z.im < D.y v ∧ z.re = D.edgeX h z.im := by
  rcases hz with ⟨t, ht, rfl⟩
  have hy : D.y u < D.y v := D.y_lt_y h.lt
  have h1 : 0 < (t : ℝ) * (D.y v - D.y u) := mul_pos ht.1 (sub_pos.mpr hy)
  have h2 : 0 < (1 - (t : ℝ)) * (D.y v - D.y u) := mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hy)
  exact ⟨by simp only [edgePath_im]; linarith, by simp only [edgePath_im]; linarith, rfl⟩

private lemma hassePath_image_Ioo_exists {u v : P} (h : (hasseGraph P).Adj u v) {z : ℂ}
    (hz : z ∈ D.hassePath h '' Set.Ioo (0 : unitInterval) 1) :
    ∃ (a b : P) (hab : a ⋖ b), s(a, b) = s(u, v) ∧
      z ∈ D.edgePath hab '' Set.Ioo (0 : unitInterval) 1 := by
  by_cases huv : u ⋖ v
  · rw [D.hassePath_of_covBy h huv] at hz; exact ⟨u, v, huv, rfl, hz⟩
  · have hvu : v ⋖ u := h.resolve_left huv
    rw [D.hassePath_of_covBy_symm h hvu] at hz
    rcases hz with ⟨t, ht, rfl⟩
    refine ⟨v, u, hvu, Sym2.eq_swap, unitInterval.symm t, ?_, rfl⟩
    exact ⟨by simpa using unitInterval.strictAnti_symm ht.2,
      by simpa using unitInterval.strictAnti_symm ht.1⟩

/-- Every `PlanarOrderDiagram P` induces a topological planar drawing
`SimpleGraph.IsPlanarDrawing` of the Hasse graph `hasseGraph P` in `ℂ`. -/
theorem isPlanarDrawing_hasseGraph :
    (hasseGraph P).IsPlanarDrawing D.toComplex D.hassePath := by
  rw [SimpleGraph.isPlanarDrawing_iff]
  refine ⟨D.injective_toComplex, ?_, ?_, ?_, ?_⟩
  · intro u v h
    by_cases huv : u ⋖ v
    · rw [D.hassePath_of_covBy h huv]; exact D.injective_edgePath huv
    · have hvu : v ⋖ u := h.resolve_left huv
      rw [D.hassePath_of_covBy_symm h hvu]
      exact fun s t hst ↦ unitInterval.symm_bijective.injective (D.injective_edgePath hvu hst)
  · intro u v h
    by_cases huv : u ⋖ v
    · rw [D.hassePath_of_covBy h huv, D.hassePath_of_covBy_symm h.symm huv, Path.symm_range]
    · have hvu : v ⋖ u := h.resolve_left huv
      rw [D.hassePath_of_covBy_symm h hvu, D.hassePath_of_covBy h.symm hvu, Path.symm_range]
  · intro u v h w hz
    obtain ⟨a, b, hab, _, hioo⟩ := D.hassePath_image_Ioo_exists h hz
    obtain ⟨hlo, hhi, hre⟩ := D.mem_edgePath_image_Ioo hioo
    exact D.vertex_not_on_edge_interior hab w hlo hhi hre
  · intro u v u' v' h h' hne
    refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
    obtain ⟨a, b, hab, hsab, hioo⟩ := D.hassePath_image_Ioo_exists h hz
    obtain ⟨a', b', ha'b', hsa'b', hioo'⟩ := D.hassePath_image_Ioo_exists h' hz'
    obtain ⟨hlo, hhi, hre⟩ := D.mem_edgePath_image_Ioo hioo
    obtain ⟨hlo', hhi', hre'⟩ := D.mem_edgePath_image_Ioo hioo'
    have hpair_ne : (a, b) ≠ (a', b') := fun heq ↦ by
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
      exact hne (hsab.symm.trans hsa'b')
    exact D.edges_disjoint_interior hab ha'b' hpair_ne z.im hlo hhi hlo' hhi' (hre.symm.trans hre')

/-- The Hasse graph of any planar order is topologically planar in `ℂ`. -/
theorem isTopologicallyPlanar_hasseGraph (D : PlanarOrderDiagram P) :
    (hasseGraph P).IsTopologicallyPlanar :=
  (isPlanarDrawing_hasseGraph D).isTopologicallyPlanar

end PlanarOrderDiagram

end HasseGraph

/-! ### 5. Covering-Chain Curves and Fundamental Chain-Crossing Theorem -/

section ChainX

variable {P : Type*} [PartialOrder P]

private lemma chain_head_le_of_mem {a : P} {t : List P} (hl : (a :: t).IsChain (· ⋖ ·))
    {x : P} (hx : x ∈ a :: t) : a ≤ x := by
  rcases List.mem_cons.mp hx with rfl | hxt
  · exact le_rfl
  · exact ((hl.imp fun _ _ h ↦ CovBy.lt h).rel_cons hxt).le

private lemma chain_le_getLast_of_mem {l : List P} (hl : l.IsChain (· ⋖ ·)) (hne : l ≠ [])
    {x : P} (hx : x ∈ l) : x ≤ l.getLast hne :=
  (hl.imp fun _ _ h ↦ CovBy.le h).backwards_induction (· ≤ l.getLast hne) l
    (fun _ _ hxy hy ↦ hxy.trans hy) (fun _ ↦ le_rfl) x hx

private lemma chain_head_le_getLast {l : List P} (hl : l.IsChain (· ⋖ ·)) (hne : l ≠ []) :
    l.head hne ≤ l.getLast hne := chain_le_getLast_of_mem hl hne (List.head_mem hne)

private lemma edgeX_congr (D : PlanarOrderDiagram P) {u₁ v₁ u₂ v₂ : P} (hu : u₁ = u₂)
    (hv : v₁ = v₂) (h₁ : u₁ ⋖ v₁) (h₂ : u₂ ⋖ v₂) (t : ℝ) :
    D.edgeX h₁ t = D.edgeX h₂ t := by subst hu; subst hv; rfl

/-- Piecewise x-coordinate function along a covering chain `l : List P` (`hl : l.IsChain (· ⋖ ·)`),
tracing `D.edgeX` across each covering step `[u, v]` at height `t`. -/
@[expose]
noncomputable def chainX (D : PlanarOrderDiagram P) :
    (l : List P) → l.IsChain (· ⋖ ·) → ℝ → ℝ
  | [], _, _ => 0
  | [a], _, _ => D.x a
  | [a, b], hl, t => D.edgeX (u := a) (v := b) (List.isChain_pair.mp hl) t
  | a :: b :: c :: rest, hl, t =>
    if t ≤ D.y b then D.edgeX (u := a) (v := b) (List.isChain_cons_cons.mp hl).1 t
    else chainX D (b :: c :: rest) (List.isChain_cons_cons.mp hl).2 t

@[simp] theorem chainX_nil (D : PlanarOrderDiagram P) (hl : ([] : List P).IsChain (· ⋖ ·))
    (t : ℝ) : chainX D [] hl t = 0 := rfl

@[simp] theorem chainX_singleton (D : PlanarOrderDiagram P) (a : P)
    (hl : ([a] : List P).IsChain (· ⋖ ·)) (t : ℝ) : chainX D [a] hl t = D.x a := rfl

@[simp] theorem chainX_pair (D : PlanarOrderDiagram P) (a b : P)
    (hl : ([a, b] : List P).IsChain (· ⋖ ·)) (t : ℝ) :
    chainX D [a, b] hl t = D.edgeX (List.isChain_pair.mp hl) t := rfl

private lemma chainX_cons_of_le (D : PlanarOrderDiagram P) (a b : P) (rest : List P)
    (hl : (a :: b :: rest).IsChain (· ⋖ ·)) {t : ℝ} (ht : t ≤ D.y b) :
    chainX D (a :: b :: rest) hl t = D.edgeX (List.isChain_cons_cons.mp hl).1 t := by
  cases rest with | nil => rfl | cons _ _ => exact ite_eq_left ht

private lemma chainX_cons_of_ge (D : PlanarOrderDiagram P) (a b : P) (rest : List P)
    (hrest : rest ≠ []) (hl : (a :: b :: rest).IsChain (· ⋖ ·)) {t : ℝ} (ht : D.y b ≤ t) :
    chainX D (a :: b :: rest) hl t = chainX D (b :: rest) (List.isChain_cons_cons.mp hl).2 t := by
  cases rest with
  | nil => exact (hrest rfl).elim
  | cons c rest' =>
    have hcons := List.isChain_cons_cons.mp hl
    rcases ht.eq_or_lt with rfl | hlt
    · rw [chainX_cons_of_le D a b (c :: rest') hl le_rfl, chainX_cons_of_le D b c rest' hcons.2
        (D.y_lt_y (List.isChain_cons_cons.mp hcons.2).1.lt).le, D.edgeX_right hcons.1, D.edgeX_left]
    · exact ite_eq_right hlt.not_ge

/-- Continuity of `chainX D l hl` on the closed vertical span
`[D.y (l.head hne), D.y (l.getLast hne)]` of any nonempty covering chain `l`. -/
theorem continuousOn_chainX (D : PlanarOrderDiagram P) :
    ∀ (l : List P) (hl : l.IsChain (· ⋖ ·)) (hne : l ≠ []),
      ContinuousOn (chainX D l hl) (Set.Icc (D.y (l.head hne)) (D.y (l.getLast hne)))
  | [], _, hne => (hne rfl).elim
  | [a], _, _ => continuousOn_const
  | [a, b], hl, _ => D.edgeX_continuousOn (List.isChain_pair.mp hl)
  | a :: b :: c :: rest, hl, _ => by
    have hcons := List.isChain_cons_cons.mp hl
    have hyab : D.y a ≤ D.y b := (D.y_lt_y hcons.1.lt).le
    have hyblast : D.y b ≤ D.y ((b :: c :: rest).getLast (List.cons_ne_nil _ _)) :=
      D.y_le_y (chain_head_le_getLast hcons.2 (List.cons_ne_nil _ _))
    have hleft : ContinuousOn (chainX D (a :: b :: c :: rest) hl) (Set.Icc (D.y a) (D.y b)) :=
      (D.edgeX_continuousOn hcons.1).congr fun t ht ↦ chainX_cons_of_le D a b (c :: rest) hl ht.2
    have hright : ContinuousOn (chainX D (a :: b :: c :: rest) hl)
        (Set.Icc (D.y b) (D.y ((b :: c :: rest).getLast (List.cons_ne_nil _ _)))) :=
      (continuousOn_chainX D (b :: c :: rest) hcons.2 (List.cons_ne_nil _ _)).congr fun t ht ↦
        chainX_cons_of_ge D a b (c :: rest) (List.cons_ne_nil _ _) hl ht.1
    have hunion := hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
    rw [Set.Icc_union_Icc_eq_Icc hyab hyblast] at hunion
    simpa only [List.head_cons, List.getLast_cons_cons] using hunion

/-- Evaluating `chainX D l hl` at the vertical coordinate `D.y a` of any member `a ∈ l` recovers
the horizontal coordinate `D.x a`. -/
theorem chainX_mem (D : PlanarOrderDiagram P) :
    ∀ {l : List P} (hl : l.IsChain (· ⋖ ·)) {a : P}, a ∈ l → chainX D l hl (D.y a) = D.x a
  | [], _, _, ha => (List.not_mem_nil ha).elim
  | [_], _, _, ha => by obtain rfl := List.mem_singleton.mp ha; rfl
  | [_, _], hl, _, ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact D.edgeX_left (List.isChain_pair.mp hl)
    · obtain rfl := List.mem_singleton.mp ha'; exact D.edgeX_right (List.isChain_pair.mp hl)
  | x :: y :: z :: rest, hl, a, ha => by
    have hcons := List.isChain_cons_cons.mp hl
    rcases List.mem_cons.mp ha with hax | ha'
    · rw [hax, chainX_cons_of_le D x y (z :: rest) hl (D.y_lt_y hcons.1.lt).le]
      exact D.edgeX_left hcons.1
    · rw [chainX_cons_of_ge D x y (z :: rest) (List.cons_ne_nil _ _) hl
        (D.y_le_y (chain_head_le_of_mem hcons.2 ha'))]
      exact chainX_mem D hcons.2 ha'

/-- Horizontal reflection negates `chainX`. -/
theorem chainX_reflect (D : PlanarOrderDiagram P) :
    ∀ (l : List P) (hl : l.IsChain (· ⋖ ·)) (t : ℝ),
      chainX D.reflect l hl t = -chainX D l hl t
  | [], _, _ => neg_zero.symm
  | [_], _, _ | [_, _], _, _ => rfl
  | a :: b :: c :: rest, hl, t => by
    change (if t ≤ D.y b then -D.edgeX (List.isChain_cons_cons.mp hl).1 t
      else chainX D.reflect (b :: c :: rest) (List.isChain_cons_cons.mp hl).2 t) =
      -(if t ≤ D.y b then D.edgeX (List.isChain_cons_cons.mp hl).1 t
        else chainX D (b :: c :: rest) (List.isChain_cons_cons.mp hl).2 t)
    split_ifs <;> [rfl; exact chainX_reflect D (b :: c :: rest) (List.isChain_cons_cons.mp hl).2 t]

private lemma isChain_covBy_reverse_map_toDual {l : List P} (hl : l.IsChain (· ⋖ ·)) :
    (l.reverse.map OrderDual.toDual).IsChain (· ⋖ ·) := by
  rw [List.isChain_map, List.isChain_reverse]; simpa using hl

private lemma chainX_concat_le (D : PlanarOrderDiagram P) (v : P) :
    ∀ {l : List P} (hl : l.IsChain (· ⋖ ·)) (hlen : 2 ≤ l.length)
      (hlv : (l ++ [v]).IsChain (· ⋖ ·)) {t : ℝ},
      t ≤ D.y (l.getLast (List.ne_nil_of_length_pos (by omega))) →
      chainX D (l ++ [v]) hlv t = chainX D l hl t
  | [], _, hlen, _, _, _ | [_], _, hlen, _, _, _ => by simp at hlen
  | [a, b], _, _, hlv, t, ht => chainX_cons_of_le D a b [v] hlv ht
  | a :: b :: c :: rest, hl, _, hlv, t, ht => by
    have hcons := List.isChain_cons_cons.mp hl; have hconsv := List.isChain_cons_cons.mp hlv
    by_cases htb : t ≤ D.y b
    · exact (chainX_cons_of_le D a b (c :: (rest ++ [v])) hlv htb).trans
        (chainX_cons_of_le D a b (c :: rest) hl htb).symm
    · have ih := chainX_concat_le D v hcons.2 (by simp) hconsv.2 ht
      change (if t ≤ D.y b then D.edgeX hconsv.1 t
        else chainX D ((b :: c :: rest) ++ [v]) hconsv.2 t) =
        if t ≤ D.y b then D.edgeX hcons.1 t else chainX D (b :: c :: rest) hcons.2 t
      rw [ite_eq_right htb, ite_eq_right htb, ih]

private lemma chainX_concat_gt (D : PlanarOrderDiagram P) (v : P) :
    ∀ {l : List P} (hlen : 2 ≤ l.length) (hlv : (l ++ [v]).IsChain (· ⋖ ·))
      (hv : l.getLast (List.ne_nil_of_length_pos (by omega)) ⋖ v) {t : ℝ},
      D.y (l.getLast (List.ne_nil_of_length_pos (by omega))) < t →
      chainX D (l ++ [v]) hlv t = D.edgeX hv t
  | [], hlen, _, _, _, _ | [_], hlen, _, _, _, _ => by simp at hlen
  | [a, b], _, hlv, hv, t, ht => by
    have hconsv := List.isChain_cons_cons.mp hlv
    have htb : ¬ t ≤ D.y b := not_le_of_gt ht
    change (if t ≤ D.y b then D.edgeX hconsv.1 t
      else D.edgeX (List.isChain_pair.mp hconsv.2) t) = D.edgeX hv t
    rw [ite_eq_right htb]; rfl
  | a :: b :: c :: rest, _, hlv, hv, t, ht => by
    have hcons := List.isChain_cons_cons.mp (hlv.left_of_append)
    have hconsv := List.isChain_cons_cons.mp hlv
    have htb : ¬ t ≤ D.y b := not_le_of_gt (lt_of_le_of_lt
      (D.y_le_y (chain_head_le_getLast hcons.2 (List.cons_ne_nil _ _))) ht)
    have ih := chainX_concat_gt D v (l := b :: c :: rest) (by simp) hconsv.2 hv ht
    change (if t ≤ D.y b then D.edgeX hconsv.1 t
      else chainX D ((b :: c :: rest) ++ [v]) hconsv.2 t) = D.edgeX hv t
    rw [ite_eq_right htb]; exact ih

/-- Order-dual evaluation of `chainX` on the reversed dual chain. -/
theorem chainX_dual (D : PlanarOrderDiagram P) :
    ∀ {l : List P} (hl : l.IsChain (· ⋖ ·))
      (hl' : (l.reverse.map OrderDual.toDual).IsChain (· ⋖ ·)) (t : ℝ),
      chainX D.dual (l.reverse.map OrderDual.toDual) hl' t = chainX D l hl (-t)
  | [], _, _, _ => rfl
  | [_], _, _, _ => by simp
  | [_, _], _, _, _ => by simp [List.reverse_cons]
  | a :: b :: c :: rest, hl, hl', t => by
    have hcons := List.isChain_cons_cons.mp hl
    have hrev_len : 2 ≤ ((b :: c :: rest).reverse.map OrderDual.toDual).length := by simp
    have hrev_ne : (b :: c :: rest).reverse.map OrderDual.toDual ≠ [] :=
      List.ne_nil_of_length_pos (by omega)
    have hrev_chain := isChain_covBy_reverse_map_toDual hcons.2
    have hrev_app : (a :: b :: c :: rest).reverse.map OrderDual.toDual =
        (b :: c :: rest).reverse.map OrderDual.toDual ++ [OrderDual.toDual a] := by
      simp [List.reverse_cons]
    have hl'' : ((b :: c :: rest).reverse.map OrderDual.toDual ++
        [OrderDual.toDual a]).IsChain (· ⋖ ·) := hrev_app ▸ hl'
    have hlast_eq : ((b :: c :: rest).reverse.map OrderDual.toDual).getLast hrev_ne =
        OrderDual.toDual b := by rw [List.getLast_map (f := OrderDual.toDual) (by simp)]; simp
    have hcov_dual : ((b :: c :: rest).reverse.map OrderDual.toDual).getLast hrev_ne ⋖
        OrderDual.toDual a := hlast_eq ▸ hcons.1.toDual
    have ih := chainX_dual D hcons.2 hrev_chain t
    rw [show chainX D.dual ((a :: b :: c :: rest).reverse.map OrderDual.toDual) hl' t =
        chainX D.dual ((b :: c :: rest).reverse.map OrderDual.toDual ++
          [OrderDual.toDual a]) hl'' t by congr 1]
    by_cases ht : t ≤ -D.y b
    · rw [chainX_concat_le D.dual (OrderDual.toDual a) hrev_chain hrev_len hl''
          (hlast_eq ▸ ht), ih,
        chainX_cons_of_ge D a b (c :: rest) (List.cons_ne_nil _ _) hl (le_neg.mp ht)]
    · have hgt : -D.y b < t := lt_of_not_ge ht
      rw [chainX_concat_gt D.dual (OrderDual.toDual a) hrev_len hl'' hcov_dual
          (hlast_eq ▸ hgt),
        chainX_cons_of_le D a b (c :: rest) hl (neg_lt.mp hgt).le, PlanarOrderDiagram.dual_edgeX]
      exact edgeX_congr D rfl (congrArg OrderDual.ofDual hlast_eq) hcov_dual.ofDual hcons.1 (-t)

private lemma chainX_eq_edgeX_of_infix (D : PlanarOrderDiagram P) :
    ∀ {l : List P} (hl : l.IsChain (· ⋖ ·)) {u v : P} (huv : u ⋖ v),
      [u, v] <:+: l → ∀ s ∈ Set.Icc (D.y u) (D.y v), chainX D l hl s = D.edgeX huv s
  | [], _, _, _, _, ⟨_, _, hs⟩, _, _ => by simp at hs
  | [_], _, _, _, _, ⟨_, _, hs⟩, _, _ => by
    have hlen := congrArg List.length hs; simp at hlen; omega
  | [a, b], _, u, v, _, ⟨s₁, _, hs⟩, s, _ => by
    have hlen := congrArg List.length hs; simp at hlen
    have hs₁ : s₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs₁; rw [List.nil_append] at hs
    exact edgeX_congr D (List.cons.inj hs).1.symm (List.cons.inj (List.cons.inj hs).2).1.symm
      _ _ s
  | a :: b :: c :: rest, hl, u, v, huv, hinf, s, hs_mem => by
    have hcons := List.isChain_cons_cons.mp hl
    rcases eq_or_ne a u with rfl | hau
    · have hv : v = b := by
        obtain ⟨s₁, s₂, hs⟩ := hinf
        cases s₁ with
        | nil => rw [List.nil_append] at hs; exact (List.cons.inj (List.cons.inj hs).2).1
        | cons _ xs =>
          exfalso; rw [List.cons_append] at hs
          have hmem : a ∈ b :: c :: rest := by rw [← (List.cons.inj hs).2]; simp
          exact lt_irrefl a ((hl.imp fun _ _ h ↦ CovBy.lt h).rel_cons hmem)
      rw [chainX_cons_of_le D a b (c :: rest) hl (hv ▸ hs_mem.2)]
      exact edgeX_congr D rfl hv.symm hcons.1 huv s
    · have hinf_tail : [u, v] <:+: b :: c :: rest := by
        obtain ⟨s₁, s₂, hs⟩ := hinf
        cases s₁ with
        | nil => rw [List.nil_append] at hs; exact (hau (List.cons.inj hs).1.symm).elim
        | cons _ xs => rw [List.cons_append] at hs; exact ⟨xs, s₂, (List.cons.inj hs).2⟩
      have hbs : D.y b ≤ s :=
        (D.y_le_y (chain_head_le_of_mem hcons.2 (hinf_tail.subset (by simp)))).trans hs_mem.1
      rw [chainX_cons_of_ge D a b (c :: rest) (List.cons_ne_nil _ _) hl hbs]
      exact chainX_eq_edgeX_of_infix D hcons.2 huv hinf_tail s hs_mem

private lemma eq_or_exists_infix_of_mem_Icc (D : PlanarOrderDiagram P) :
    ∀ {l : List P} (hl : l.IsChain (· ⋖ ·)) (hne : l ≠ []) {t : ℝ},
      t ∈ Set.Icc (D.y (l.head hne)) (D.y (l.getLast hne)) →
      (∃ c ∈ l, D.y c = t) ∨
        ∃ (u v : P) (huv : u ⋖ v),
          [u, v] <:+: l ∧ D.y u < t ∧ t < D.y v ∧ chainX D l hl t = D.edgeX huv t
  | [], _, hne, _, _ => (hne rfl).elim
  | [a], _, _, _, ht => Or.inl ⟨a, List.mem_singleton_self a, le_antisymm ht.1 ht.2⟩
  | [a, b], hl, _, t, ht => by
    by_cases hta : t = D.y a
    · exact Or.inl ⟨a, by simp, hta.symm⟩
    · by_cases htb : t = D.y b
      · exact Or.inl ⟨b, by simp, htb.symm⟩
      · exact Or.inr ⟨a, b, List.isChain_pair.mp hl, ⟨[], [], rfl⟩,
          lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb, rfl⟩
  | a :: b :: c :: rest, hl, _, t, ht => by
    have hcons := List.isChain_cons_cons.mp hl
    by_cases htb : t ≤ D.y b
    · by_cases hta : t = D.y a
      · exact Or.inl ⟨a, by simp, hta.symm⟩
      · by_cases htbe : t = D.y b
        · exact Or.inl ⟨b, by simp, htbe.symm⟩
        · exact Or.inr ⟨a, b, hcons.1, ⟨[], c :: rest, rfl⟩,
            lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne htb htbe,
            chainX_cons_of_le D a b (c :: rest) hl htb⟩
    · have hgt : D.y b < t := lt_of_not_ge htb
      rcases eq_or_exists_infix_of_mem_Icc D hcons.2 (List.cons_ne_nil _ _) ⟨hgt.le, ht.2⟩ with
        ⟨d, hd, hdy⟩ | ⟨u, v, huv, hinf, hlo, hhi, hval⟩
      · exact Or.inl ⟨d, List.mem_cons_of_mem a hd, hdy⟩
      · rw [← chainX_cons_of_ge D a b (c :: rest) (List.cons_ne_nil _ _) hl hgt.le] at hval
        exact Or.inr ⟨u, v, huv, hinf.trans ⟨[a], [], by simp⟩, hlo, hhi, hval⟩

/-- **Chain-coincidence dichotomy**: if two covering chains have equal `chainX` values at a shared
height `t`, then either `t` is the height of a common vertex `c ∈ l₁ ∩ l₂` or `t` lies in the
open interior of a common covering edge `u ⋖ v` along which both chains agree. -/
theorem exists_mem_inter_of_chainX_eq (D : PlanarOrderDiagram P)
    {l₁ l₂ : List P} (hl₁ : l₁.IsChain (· ⋖ ·)) (hl₂ : l₂.IsChain (· ⋖ ·))
    (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ []) {t : ℝ}
    (ht₁ : t ∈ Set.Icc (D.y (l₁.head hne₁)) (D.y (l₁.getLast hne₁)))
    (ht₂ : t ∈ Set.Icc (D.y (l₂.head hne₂)) (D.y (l₂.getLast hne₂)))
    (heq : chainX D l₁ hl₁ t = chainX D l₂ hl₂ t) :
    (∃ c ∈ l₁, c ∈ l₂ ∧ D.y c = t) ∨
      ∃ (u v : P), u ∈ l₁ ∧ u ∈ l₂ ∧ v ∈ l₁ ∧ v ∈ l₂ ∧
        ∃ huv : u ⋖ v, D.y u < t ∧ t < D.y v ∧
          chainX D l₁ hl₁ (D.y u) = D.x u ∧
          ∀ s ∈ Set.Icc (D.y u) (D.y v),
            chainX D l₁ hl₁ s = D.edgeX huv s ∧ chainX D l₂ hl₂ s = D.edgeX huv s := by
  rcases eq_or_exists_infix_of_mem_Icc D hl₁ hne₁ ht₁ with
    ⟨c₁, hc₁, hy₁⟩ | ⟨u₁, v₁, hu₁v₁, hinf₁, hlo₁, hhi₁, hval₁⟩
  · rcases eq_or_exists_infix_of_mem_Icc D hl₂ hne₂ ht₂ with
      ⟨c₂, hc₂, hy₂⟩ | ⟨u₂, v₂, hu₂v₂, _, hlo₂, hhi₂, hval₂⟩
    · have hxc : D.x c₁ = D.x c₂ := by
        rw [← chainX_mem D hl₁ hc₁, hy₁, heq, ← hy₂, chainX_mem D hl₂ hc₂]
      obtain rfl := D.pos_inj (Prod.ext hxc (hy₁.trans hy₂.symm))
      exact Or.inl ⟨c₁, hc₁, hc₂, hy₁⟩
    · exact absurd (by rw [← chainX_mem D hl₁ hc₁, hy₁, heq, hval₂])
        (D.vertex_not_on_edge_interior hu₂v₂ c₁ (hy₁ ▸ hlo₂) (hy₁ ▸ hhi₂))
  · rcases eq_or_exists_infix_of_mem_Icc D hl₂ hne₂ ht₂ with
      ⟨c₂, hc₂, hy₂⟩ | ⟨u₂, v₂, hu₂v₂, hinf₂, hlo₂, hhi₂, hval₂⟩
    · exact absurd (by rw [← chainX_mem D hl₂ hc₂, hy₂, ← heq, hval₁])
        (D.vertex_not_on_edge_interior hu₁v₁ c₂ (hy₂ ▸ hlo₁) (hy₂ ▸ hhi₁))
    · have hpair : (u₁, v₁) = (u₂, v₂) := by
        by_contra hne
        exact D.edges_disjoint_interior hu₁v₁ hu₂v₂ hne t hlo₁ hhi₁ hlo₂ hhi₂
          (hval₁.symm.trans (heq.trans hval₂))
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
      refine Or.inr ⟨u₁, v₁, hinf₁.subset (by simp), hinf₂.subset (by simp),
        hinf₁.subset (by simp), hinf₂.subset (by simp), hu₁v₁, hlo₁, hhi₁,
        chainX_mem D hl₁ (hinf₁.subset (by simp)), fun s hs ↦
          ⟨chainX_eq_edgeX_of_infix D hl₁ hu₁v₁ hinf₁ s hs,
            chainX_eq_edgeX_of_infix D hl₂ hu₁v₁ hinf₂ s hs⟩⟩

/-- **Fundamental Chain-Crossing Theorem**: if two covering chains cross in horizontal coordinate
across `t₁ < t₂` inside their common vertical span, then they share a common element `c` with
`t₁ < D.y c < t₂`. -/
theorem exists_mem_inter_of_chainX_cross (D : PlanarOrderDiagram P)
    {l₁ l₂ : List P} (hl₁ : l₁.IsChain (· ⋖ ·)) (hl₂ : l₂.IsChain (· ⋖ ·))
    (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ []) {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂)
    (ht₁_mem₁ : t₁ ∈ Set.Icc (D.y (l₁.head hne₁)) (D.y (l₁.getLast hne₁)))
    (ht₂_mem₁ : t₂ ∈ Set.Icc (D.y (l₁.head hne₁)) (D.y (l₁.getLast hne₁)))
    (ht₁_mem₂ : t₁ ∈ Set.Icc (D.y (l₂.head hne₂)) (D.y (l₂.getLast hne₂)))
    (ht₂_mem₂ : t₂ ∈ Set.Icc (D.y (l₂.head hne₂)) (D.y (l₂.getLast hne₂)))
    (hcross₁ : chainX D l₁ hl₁ t₁ < chainX D l₂ hl₂ t₁)
    (hcross₂ : chainX D l₂ hl₂ t₂ < chainX D l₁ hl₁ t₂) :
    ∃ c ∈ l₁, c ∈ l₂ ∧ t₁ < D.y c ∧ D.y c < t₂ := by
  have hsub₁ := Set.Icc_subset_Icc ht₁_mem₁.1 ht₂_mem₁.2
  have hsub₂ := Set.Icc_subset_Icc ht₁_mem₂.1 ht₂_mem₂.2
  have hf_cont : ContinuousOn (fun s ↦ chainX D l₁ hl₁ s - chainX D l₂ hl₂ s) (Set.Icc t₁ t₂) :=
    ((continuousOn_chainX D l₁ hl₁ hne₁).mono hsub₁).sub
      ((continuousOn_chainX D l₂ hl₂ hne₂).mono hsub₂)
  obtain ⟨t, ht_mem, hft⟩ := intermediate_value_Icc ht₁₂.le hf_cont
    ⟨(sub_neg.mpr hcross₁).le, (sub_pos.mpr hcross₂).le⟩
  have heq : chainX D l₁ hl₁ t = chainX D l₂ hl₂ t := sub_eq_zero.mp hft
  have ht₁_lt : t₁ < t := lt_of_le_of_ne ht_mem.1 fun h ↦ hcross₁.ne (h ▸ heq)
  have ht₂_lt : t < t₂ := lt_of_le_of_ne ht_mem.2 fun h ↦ hcross₂.ne (h ▸ heq.symm)
  rcases exists_mem_inter_of_chainX_eq D hl₁ hl₂ hne₁ hne₂ (hsub₁ ht_mem) (hsub₂ ht_mem) heq with
    ⟨c, hc₁, hc₂, hyc⟩ | ⟨u, v, hu₁, hu₂, _, _, _, hlo, hhi, _, hagree⟩
  · exact ⟨c, hc₁, hc₂, hyc.symm ▸ ht₁_lt, hyc.symm ▸ ht₂_lt⟩
  · have htu : t₁ < D.y u := by
      by_contra hle
      have hmem₁ : t₁ ∈ Set.Icc (D.y u) (D.y v) := ⟨not_lt.mp hle, (ht₁_lt.trans hhi).le⟩
      exact hcross₁.ne ((hagree t₁ hmem₁).1.trans (hagree t₁ hmem₁).2.symm)
    exact ⟨u, hu₁, hu₂, htu, hlo.trans ht₂_lt⟩

/-- Any element `z` lying on the graph of `chainX D l hl` within the vertical span of `l` must
belong to `l`. -/
theorem mem_of_x_eq_chainX (D : PlanarOrderDiagram P) {l : List P} (hl : l.IsChain (· ⋖ ·))
    (hne : l ≠ []) {z : P}
    (hy_lo : D.y (l.head hne) ≤ D.y z) (hy_hi : D.y z ≤ D.y (l.getLast hne))
    (hx : D.x z = chainX D l hl (D.y z)) :
    z ∈ l := by
  rcases eq_or_exists_infix_of_mem_Icc D hl hne ⟨hy_lo, hy_hi⟩ with
    ⟨c, hc, hyc⟩ | ⟨u, v, huv, _, hlo, hhi, hedge⟩
  · have hxc : D.x z = D.x c := by rw [hx, ← hyc, chainX_mem D hl hc]
    obtain rfl := D.pos_inj (Prod.ext hxc hyc.symm)
    exact hc
  · exact absurd (hx.trans hedge) (D.vertex_not_on_edge_interior huv z hlo hhi)

end ChainX

/-! ### 6. Concrete Nontrivial Witness on `Fin 2 × Fin 2` -/

section Witness

private lemma fin2_eq_zero_or_one : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

private lemma fin2Prod_covBy {u v : Fin 2 × Fin 2} (h : u ⋖ v) :
    (u = (0, 0) ∧ v = (1, 0)) ∨ (u = (0, 0) ∧ v = (0, 1)) ∨
      (u = (1, 0) ∧ v = (1, 1)) ∨ (u = (0, 1) ∧ v = (1, 1)) := by
  rcases u with ⟨u₁, u₂⟩; rcases v with ⟨v₁, v₂⟩
  rcases fin2_eq_zero_or_one u₁ with rfl | rfl <;>
    rcases fin2_eq_zero_or_one u₂ with rfl | rfl <;>
    rcases fin2_eq_zero_or_one v₁ with rfl | rfl <;>
    rcases fin2_eq_zero_or_one v₂ with rfl | rfl <;>
    first
    | exact absurd (Prod.lt_iff.mp h.lt) (by decide)
    | exact absurd (h.2 (c := (1, 0)) (Prod.lt_iff.mpr (Or.inl ⟨by decide, by decide⟩))
        (Prod.lt_iff.mpr (Or.inr ⟨by decide, by decide⟩))) id
    | simp

/-- Concrete straight-line planar order diagram of the four-element diamond `Fin 2 × Fin 2`,
placing `(0, 0)` at `(0, 0)`, `(1, 0)` at `(-1, 1)`, `(0, 1)` at `(1, 1)`, and `(1, 1)` at
`(0, 2)`. -/
@[expose]
noncomputable def fin2ProdPlanarDiagram : PlanarOrderDiagram (Fin 2 × Fin 2) :=
  PlanarOrderDiagram.ofLinear (fun p : Fin 2 × Fin 2 ↦ (p.2 : ℝ) - (p.1 : ℝ))
    (fun p : Fin 2 × Fin 2 ↦ (p.1 : ℝ) + (p.2 : ℝ))
    (by intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        have hp := Prod.ext_iff.mp h
        exact Prod.ext
          (Fin.ext (Nat.cast_injective (R := ℝ) (by dsimp at hp; linarith [hp.1, hp.2])))
          (Fin.ext (Nat.cast_injective (R := ℝ) (by dsimp at hp; linarith [hp.1, hp.2]))))
    (by intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
        rcases fin2_eq_zero_or_one a₁ with rfl | rfl <;>
          rcases fin2_eq_zero_or_one b₁ with rfl | rfl <;>
          rcases fin2_eq_zero_or_one a₂ with rfl | rfl <;>
          rcases fin2_eq_zero_or_one b₂ with rfl | rfl <;>
          first | exact absurd (Prod.lt_iff.mp hab) (by decide) | norm_num)
    (by intro u v h w hw₁ hw₂
        rcases fin2Prod_covBy h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases w with ⟨w₁, w₂⟩ <;> rcases fin2_eq_zero_or_one w₁ with rfl | rfl <;>
          rcases fin2_eq_zero_or_one w₂ with rfl | rfl <;>
          (simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Nat.cast_zero,
            Nat.cast_one] at hw₁ hw₂; linarith))
    (by intro u v u' v' h h' hne t h₁ h₂ h₃ h₄
        rcases fin2Prod_covBy h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases fin2Prod_covBy h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first
          | exact absurd rfl hne
          | (simp only [linearEdgeX, Fin.isValue, Fin.val_zero, Fin.val_one,
              Nat.cast_zero, Nat.cast_one] at h₁ h₂ h₃ h₄ ⊢; linarith))

@[simp, grind =] theorem fin2ProdPlanarDiagram_x (p : Fin 2 × Fin 2) :
    fin2ProdPlanarDiagram.x p = (p.2 : ℝ) - (p.1 : ℝ) := rfl

@[simp, grind =] theorem fin2ProdPlanarDiagram_y (p : Fin 2 × Fin 2) :
    fin2ProdPlanarDiagram.y p = (p.1 : ℝ) + (p.2 : ℝ) := rfl

/-- The four-element diamond `Fin 2 × Fin 2` is a planar partial order. -/
theorem isPlanarOrder_fin2_prod : IsPlanarOrder (Fin 2 × Fin 2) := ⟨fin2ProdPlanarDiagram⟩

end Witness

end PaperLib.Order

end
